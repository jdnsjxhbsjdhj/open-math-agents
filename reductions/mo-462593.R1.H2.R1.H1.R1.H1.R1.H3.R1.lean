import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Recursive reduction `mo-462593.R1.H2.R1.H1.R1.H1.R1.H3.R1` of
`mo-462593.R1.H2.R1.H1.R1.H1.R1.H3` (Burger-Mozes 2000, Theorem 4.1 / Bader-Shalom 2006,
Theorem 0.1 Normal Subgroup Theorem for faithful cocompact color-preserving lattices on a
product of two locally finite trees of degrees at least 6 with non-discrete locally
2-transitive projections).

We decompose the Normal Subgroup Theorem into its three canonical structural pillars:
1. `H1`: Trivial quasi-center / non-free normal projection (Burger-Mozes 2000, Part I):
   for any nontrivial normal subgroup `N` of the lattice `G`, neither projection `ρ 0 (N)`
   nor `ρ 1 (N)` acts freely on its tree `T i`.
2. `H2`: Boundary factor theorem / amenability half (Bader-Shalom 2006, Theorem 2.13):
   given a finitely generated lattice `G` and a nontrivial normal subgroup `N` whose
   projections on both trees are non-discrete, transitive on a color class, and cocompact,
   the quotient `G ⧸ N` satisfies the Folner amenability condition.
3. `H3`: Kazhdan Property (T) / spectral-gap half (Shalom 2000, Theorem 0.1):
   under the same hypotheses on `(G, N)`, the left regular representation of `G ⧸ N` on
   `ell^2(G ⧸ N)` has a finite Kazhdan spectral-gap witness: almost-invariant finitely
   supported functions imply a nonzero square-summable invariant function.

Inside `theorem main`, we formally prove without extra assumptions:
- Svarc-Milnor finite generation for cocompact graph actions with finite vertex stabilizers
  (both for a single connected locally finite graph and for the Cartesian product `T 0 □ T 1`,
  yielding `Group.FG G`),
- color-class transitivity of locally 2-transitive color-preserving tree actions,
- rigidity of tree automorphisms fixing an entire color class of a tree of degree at least 2,
- the Burger-Mozes (2000, Prop. 1.2.1(iii)) local-to-global dichotomy: any normal subgroup
  with a nontrivial vertex-fixing element in `T i` acts transitively on an entire color class,
  cocompactly on `T i`, and non-discretely at every vertex of `T i` (via Svarc-Milnor,
  finite-ball stabilizer pigeonhole, and commutator centralizer rigidity),
- exact Folner-to-ell^2 almost-invariant vector construction using indicator functions, and
- finiteness of any discrete group having a nonzero square-summable invariant function.
-/

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Function Equiv Subgroup

/-- Svarc-Milnor finite generation for a group acting cocompactly on a connected locally
finite graph with finite vertex stabilizers. -/
private lemma svarc_milnor_fg_graph {M V : Type} [Group M] {T : SimpleGraph V}
    (hConn : T.Connected) (hLocFin : ∀ v : V, (T.neighborSet v).Finite)
    (α : M →* Perm V) (hAct : ∀ m u v, T.Adj u v → T.Adj (α m u) (α m v))
    (hFinStab : ∀ v : V, Finite { m : M | α m v = v })
    (E : Finset V) (hCoc : ∀ v : V, ∃ m : M, α m v ∈ E) :
    Group.FG M := by
  classical
  let E1 : Finset V := E ∪ E.biUnion (fun v => (hLocFin v).toFinset)
  let S_set : Set M := { m : M | ∃ u ∈ E, α m u ∈ E1 }
  have hS_fin : S_set.Finite := by
    have hpair : ∀ u w : V, ({ m : M | α m u = w }).Finite := by
      intro u w
      by_cases hne : ({ m : M | α m u = w }).Nonempty
      · rcases hne with ⟨m0, hm0⟩
        let f : { m : M | α m u = w } → { m : M | α m u = u } := fun m =>
          ⟨m0⁻¹ * m.1, by
            change α (m0⁻¹ * m.1) u = u
            rw [map_mul, map_inv, Perm.mul_apply, m.2, ← hm0]
            exact (α m0).symm_apply_apply u⟩
        have hf_inj : Injective f := fun a b hab =>
          Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
        have _ : Finite { m : M | α m u = w } := Finite.of_injective f hf_inj
        exact Set.toFinite _
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact Set.finite_empty
    have hsub : S_set ⊆ ⋃ u ∈ (E : Set V), ⋃ w ∈ (E1 : Set V), { m : M | α m u = w } := by
      intro m ⟨u, hu, hmu⟩
      exact Set.mem_biUnion hu (Set.mem_biUnion hmu rfl)
    exact (E.finite_toSet.biUnion fun u _ =>
      E1.finite_toSet.biUnion fun w _ => hpair u w).subset hsub
  let K : Subgroup M := Subgroup.closure S_set
  have hwalk : ∀ {x y : V} (_p : T.Walk x y) (g1 g2 : M),
      α g1 x ∈ E → α g2 y ∈ E → g2 * g1⁻¹ ∈ K := by
    intro x y p
    induction p with
    | nil =>
      intro g1 g2 hg1 hg2
      apply Subgroup.subset_closure
      refine ⟨α g1 _, hg1, Finset.mem_union_left _ ?_⟩
      simpa [map_mul, map_inv, Perm.mul_apply] using hg2
    | @cons a b d hab q ih =>
      intro g1 g2 hg1 hg2
      obtain ⟨gy, hgy⟩ := hCoc b
      have h1 : g2 * gy⁻¹ ∈ K := ih gy g2 hgy hg2
      have h2 : gy * g1⁻¹ ∈ K := by
        apply Subgroup.subset_closure
        refine ⟨α g1 a, hg1, Finset.mem_union_right _ ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨α gy b, hgy, ?_⟩
        rw [Set.Finite.mem_toFinset]
        have hadj : T.Adj (α gy b) (α gy a) := (hAct gy a b hab).symm
        simpa [map_mul, map_inv, Perm.mul_apply, SimpleGraph.mem_neighborSet] using hadj
      have hmul : g2 * g1⁻¹ = (g2 * gy⁻¹) * (gy * g1⁻¹) := by group
      rw [hmul]
      exact K.mul_mem h1 h2
  have htop : K = ⊤ := by
    rw [eq_top_iff]
    intro m _
    obtain ⟨v0⟩ := hConn.nonempty
    obtain ⟨m0, hm0⟩ := hCoc v0
    set e0 : V := α m0 v0
    obtain ⟨p⟩ := hConn e0 (α m e0)
    have hinv : m⁻¹ * (1 : M)⁻¹ ∈ K := by
      apply hwalk p 1 m⁻¹
      · simpa [e0] using hm0
      · simpa [map_inv, e0] using hm0
    have hminv : m⁻¹ ∈ K := by simpa using hinv
    simpa using K.inv_mem hminv
  refine ⟨⟨hS_fin.toFinset, ?_⟩⟩
  simpa [K, Set.Finite.coe_toFinset] using htop

/-- Svarc-Milnor finite generation for a cocompact lattice on a product of two connected
locally finite graphs with finite joint vertex stabilizers. -/
private lemma svarc_milnor_fg_product {G V0 V1 : Type} [Group G]
    {T0 : SimpleGraph V0} {T1 : SimpleGraph V1}
    (hConn0 : T0.Connected) (hConn1 : T1.Connected)
    (hLocFin0 : ∀ v, (T0.neighborSet v).Finite) (hLocFin1 : ∀ v, (T1.neighborSet v).Finite)
    (ρ0 : G →* Perm V0) (ρ1 : G →* Perm V1)
    (hAct0 : ∀ g u v, T0.Adj u v → T0.Adj (ρ0 g u) (ρ0 g v))
    (hAct1 : ∀ g u v, T1.Adj u v → T1.Adj (ρ1 g u) (ρ1 g v))
    (hFinStab : ∀ v0 v1, Finite { g : G | ρ0 g v0 = v0 ∧ ρ1 g v1 = v1 })
    (F : Finset (V0 × V1)) (hCoc : ∀ p : V0 × V1, ∃ g : G, (ρ0 g p.1, ρ1 g p.2) ∈ F) :
    Group.FG G := by
  let PGraph : SimpleGraph (V0 × V1) :=
    { Adj := fun p q => (T0.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ T1.Adj p.2 q.2)
      symm := ⟨by
        rintro ⟨a0, a1⟩ ⟨b0, b1⟩ (⟨h0, rfl⟩ | ⟨rfl, h1⟩)
        · exact Or.inl ⟨h0.symm, rfl⟩
        · exact Or.inr ⟨rfl, h1.symm⟩⟩
      loopless := ⟨by
        rintro ⟨a0, a1⟩ (⟨h0, _⟩ | ⟨_, h1⟩)
        · exact T0.loopless.irrefl a0 h0
        · exact T1.loopless.irrefl a1 h1⟩ }
  have hConnP : PGraph.Connected := by
    have _ : Nonempty (V0 × V1) := ⟨(hConn0.nonempty.some, hConn1.nonempty.some)⟩
    refine SimpleGraph.Connected.mk fun p q => ?_
    rcases p with ⟨a0, a1⟩
    rcases q with ⟨b0, b1⟩
    obtain ⟨w0⟩ := hConn0 a0 b0
    obtain ⟨w1⟩ := hConn1 a1 b1
    have lift0 : ∀ {x y : V0} (w : T0.Walk x y), PGraph.Reachable (x, a1) (y, a1) := by
      intro x y w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        have hadj : PGraph.Adj (u, a1) (v, a1) := Or.inl ⟨huv, rfl⟩
        exact hadj.reachable.trans ih
    have lift1 : ∀ {x y : V1} (w : T1.Walk x y), PGraph.Reachable (b0, x) (b0, y) := by
      intro x y w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        have hadj : PGraph.Adj (b0, u) (b0, v) := Or.inr ⟨rfl, huv⟩
        exact hadj.reachable.trans ih
    exact (lift0 w0).trans (lift1 w1)
  have hLocFinP : ∀ p : V0 × V1, (PGraph.neighborSet p).Finite := by
    rintro ⟨a0, a1⟩
    have hsub : PGraph.neighborSet (a0, a1) ⊆
        ((T0.neighborSet a0) ×ˢ ({a1} : Set V1)) ∪
        (({a0} : Set V0) ×ˢ (T1.neighborSet a1)) := by
      rintro ⟨b0, b1⟩ (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact Or.inl ⟨h0, h1.symm⟩
      · exact Or.inr ⟨h0.symm, h1⟩
    exact (((hLocFin0 a0).prod (Set.finite_singleton a1)).union
      ((Set.finite_singleton a0).prod (hLocFin1 a1))).subset hsub
  let α : G →* Perm (V0 × V1) :=
    { toFun := fun g => Equiv.prodCongr (ρ0 g) (ρ1 g)
      map_one' := by ext ⟨a0, a1⟩ <;> simp
      map_mul' := fun g1 g2 => by ext ⟨a0, a1⟩ <;> simp [map_mul] }
  have hActP : ∀ g p q, PGraph.Adj p q → PGraph.Adj (α g p) (α g q) := by
    rintro g ⟨a0, a1⟩ ⟨b0, b1⟩ (⟨h0, rfl⟩ | ⟨rfl, h1⟩)
    · exact Or.inl ⟨hAct0 g a0 b0 h0, rfl⟩
    · exact Or.inr ⟨rfl, hAct1 g a1 b1 h1⟩
  have hFinStabP : ∀ p : V0 × V1, Finite { g : G | α g p = p } := by
    rintro ⟨v0, v1⟩
    have heq : { g : G | α g (v0, v1) = (v0, v1) } = { g : G | ρ0 g v0 = v0 ∧ ρ1 g v1 = v1 } := by
      ext g
      simp [α, Prod.ext_iff]
    rw [heq]
    exact hFinStab v0 v1
  exact svarc_milnor_fg_graph hConnP hLocFinP α hActP hFinStabP F hCoc

/-- A locally 2-transitive color-preserving action on a connected 2-colored graph is
transitive on each color class. -/
private lemma color_transitive_of_loc2trans {G V : Type} [Group G]
    {T : SimpleGraph V} {c : V → Bool} (hConn : T.Connected)
    (hColAdj : ∀ u v, T.Adj u v → c u ≠ c v)
    (ρ : G →* Perm V)
    (h2t : ∀ v a b a' b', T.Adj v a → T.Adj v b → a ≠ b →
      T.Adj v a' → T.Adj v b' → a' ≠ b' →
      ∃ g, ρ g v = v ∧ ρ g a = a' ∧ ρ g b = b') :
    ∀ u v : V, c u = c v → ∃ g : G, ρ g u = v := by
  have haux : ∀ n : ℕ, ∀ u v : V, ∀ p : T.Walk u v, p.length ≤ n → c u = c v →
      ∃ g : G, ρ g u = v := by
    intro n
    induction n with
    | zero =>
      intro u v p hlen _
      cases p with
      | nil => exact ⟨1, by simp⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u v p hlen hcol
      cases p with
      | nil => exact ⟨1, by simp⟩
      | @cons _ b _ hab q =>
        cases q with
        | nil => exact False.elim (hColAdj u v hab hcol)
        | @cons _ d _ hbd r =>
          have hlen_r : r.length ≤ n := by
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          have hcol_dv : c d = c v := by
            have h1 := hColAdj u b hab
            have h2 := hColAdj b d hbd
            revert hcol h1 h2
            cases c u <;> cases c b <;> cases c d <;> cases c v <;> decide
          obtain ⟨g2, hg2⟩ := ih d v r hlen_r hcol_dv
          by_cases hud : u = d
          · subst hud
            exact ⟨g2, hg2⟩
          · obtain ⟨g1, _, hg1a, _⟩ := h2t b u d d u hab.symm hbd hud hbd hab.symm (Ne.symm hud)
            refine ⟨g2 * g1, ?_⟩
            rw [map_mul, Perm.mul_apply, hg1a, hg2]
  intro u v hcol
  obtain ⟨p⟩ := hConn u v
  exact haux p.length u v p le_rfl hcol

/-- On a 2-colored tree in which every vertex has at least 2 neighbors, any graph
automorphism fixing every vertex of one color class is the identity. -/
private lemma eq_one_of_fixes_color_class {V : Type} {T : SimpleGraph V} {c : V → Bool}
    (hTree : T.IsTree) (hColAdj : ∀ u v, T.Adj u v → c u ≠ c v)
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 2 ≤ Nat.card (T.neighborSet v))
    (π : Perm V) (hAdj : ∀ u v, T.Adj u v → T.Adj (π u) (π v))
    (b : Bool) (hfix : ∀ u : V, c u = b → π u = u) : π = 1 := by
  ext v
  by_cases hcv : c v = b
  · exact hfix v hcv
  · by_contra hne
    have hne' : π v ≠ v := by simpa using hne
    have hfin : (T.neighborSet v).Finite := (hDeg v).1
    have hcard : 2 ≤ Nat.card (T.neighborSet v) := (hDeg v).2
    have h2 : ∃ x y : V, T.Adj v x ∧ T.Adj v y ∧ x ≠ y := by
      classical
      let _ : Fintype (T.neighborSet v) := hfin.fintype
      have h1lt : 1 < Fintype.card (T.neighborSet v) := by
        rw [← Nat.card_eq_fintype_card]
        omega
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := Fintype.exists_pair_of_one_lt_card h1lt
      exact ⟨x, y, hx, hy, fun h => hxy (Subtype.ext h)⟩
    rcases h2 with ⟨x, y, hvx, hvy, hxy⟩
    have hcx : c x = b := by
      have h1 := hColAdj v x hvx
      revert hcv h1
      cases c v <;> cases c x <;> cases b <;> decide
    have hcy : c y = b := by
      have h1 := hColAdj v y hvy
      revert hcv h1
      cases c v <;> cases c y <;> cases b <;> decide
    have hpx : π x = x := hfix x hcx
    have hpy : π y = y := hfix y hcy
    have hpvx : T.Adj (π v) x := hpx ▸ hAdj v x hvx
    have hpvy : T.Adj (π v) y := hpy ▸ hAdj v y hvy
    let p1 : T.Walk v (π v) := SimpleGraph.Walk.cons hvx hpvx.symm.toWalk
    let p2 : T.Walk v (π v) := SimpleGraph.Walk.cons hvy hpvy.symm.toWalk
    have hp1 : p1.IsPath := by
      apply SimpleGraph.Walk.IsPath.mk'
      simp [p1, SimpleGraph.Adj.toWalk, hvx.ne, hpvx.ne.symm, hne'.symm]
    have hp2 : p2.IsPath := by
      apply SimpleGraph.Walk.IsPath.mk'
      simp [p2, SimpleGraph.Adj.toWalk, hvy.ne, hpvy.ne.symm, hne'.symm]
    have heq : p1 = p2 := (hTree.existsUnique_path v (π v)).unique hp1 hp2
    have hsup := congrArg SimpleGraph.Walk.support heq
    simp [p1, p2, SimpleGraph.Adj.toWalk] at hsup
    exact hxy hsup

/-- Every vertex of a graph of degree at least 6 has at least one neighbor. -/
private lemma exists_adj_of_deg_ge_six {V : Type} {T : SimpleGraph V}
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 6 ≤ Nat.card (T.neighborSet v))
    (v : V) : ∃ w : V, T.Adj v w := by
  by_contra hno
  push Not at hno
  have hempty : T.neighborSet v = ∅ := by
    ext w
    simp [SimpleGraph.mem_neighborSet, hno w]
  have h0 : Nat.card (T.neighborSet v) = 0 := by
    rw [hempty]
    simp
  have h6 := (hDeg v).2
  omega

/-- Finite ball of radius `r` around a vertex in a locally finite graph. -/
private noncomputable def graphBall {V : Type} {T : SimpleGraph V}
    (hLocFin : ∀ v : V, (T.neighborSet v).Finite) (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 =>
      let prev := graphBall hLocFin v r
      let _ := Classical.decEq V
      prev ∪ prev.biUnion (fun x => (hLocFin x).toFinset)

private lemma mem_graphBall_of_walk {V : Type} {T : SimpleGraph V}
    (hLocFin : ∀ v : V, (T.neighborSet v).Finite) {v x : V}
    (p : T.Walk v x) {r : ℕ} (hr : p.length ≤ r) : x ∈ graphBall hLocFin v r := by
  classical
  induction r generalizing x with
  | zero =>
    cases p with
    | nil => simp [graphBall]
    | cons _ _ => simp at hr
  | succ r ih =>
    cases hrev_eq : p.reverse with
    | nil =>
      exact Finset.mem_union_left _ (ih SimpleGraph.Walk.nil (Nat.zero_le r))
    | @cons _ y _ hxy q =>
      have hq_len : q.reverse.length ≤ r := by
        have hlen := congrArg SimpleGraph.Walk.length hrev_eq
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
        rw [SimpleGraph.Walk.length_reverse]
        omega
      have hy : y ∈ graphBall hLocFin v r := ih q.reverse hq_len
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨y, hy, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact hxy.symm

/-- Part 1 of the Burger-Mozes dichotomy: a normal subgroup with a nontrivial vertex-fixing
element acts transitively on an entire color class and cocompactly on the tree. -/
private lemma dichotomy_color_trans_and_coc {G V : Type} [Group G]
    {T : SimpleGraph V} {c : V → Bool} (ρ : G →* Perm V)
    (hTree : T.IsTree)
    (hColAdj : ∀ u v, T.Adj u v → c u ≠ c v)
    (hActAdj : ∀ g u v, T.Adj u v → T.Adj (ρ g u) (ρ g v))
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 6 ≤ Nat.card (T.neighborSet v))
    (h2t : ∀ v a b a' b', T.Adj v a → T.Adj v b → a ≠ b →
      T.Adj v a' → T.Adj v b' → a' ≠ b' →
      ∃ g, ρ g v = v ∧ ρ g a = a' ∧ ρ g b = b')
    (N : Subgroup G) (hN : N.Normal)
    (hNonFree : ∃ n ∈ N, ∃ v : V, ρ n v = v ∧ ρ n ≠ 1) :
    ∃ w' : V,
      (∀ u v : V, c u = c w' → c v = c w' → ∃ n ∈ N, ρ n u = v) ∧
      (∃ E : Finset V, ∀ v : V, ∃ n ∈ N, ρ n v ∈ E) := by
  classical
  have hLocFin : ∀ v : V, (T.neighborSet v).Finite := fun v => (hDeg v).1
  rcases hNonFree with ⟨n0, hn0, v0, hfix0, hne1⟩
  have hex_move : ∃ d : ℕ, ∃ y : V, ∃ p : T.Walk v0 y, p.length = d ∧ ρ n0 y ≠ y := by
    have hnotall : ¬ ∀ y : V, ρ n0 y = y := by
      intro hall
      exact hne1 (Perm.ext hall)
    push Not at hnotall
    rcases hnotall with ⟨y, hy⟩
    obtain ⟨p⟩ := hTree.connected v0 y
    exact ⟨p.length, y, p, rfl, hy⟩
  let dmin := Nat.find hex_move
  obtain ⟨y0, p0, hp0_len, hy0_ne⟩ := Nat.find_spec hex_move
  have hw_ex : ∃ w : V, T.Adj w y0 ∧ ρ n0 w = w := by
    cases hrev : p0.reverse with
    | nil =>
      exact False.elim (hy0_ne hfix0)
    | @cons _ w _ hyw q =>
      refine ⟨w, hyw.symm, ?_⟩
      by_contra hwne
      have hq_len : q.reverse.length < dmin := by
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
        rw [SimpleGraph.Walk.length_reverse]
        omega
      exact Nat.find_min hex_move hq_len ⟨w, q.reverse, rfl, hwne⟩
  rcases hw_ex with ⟨w, hwy0, hn0w⟩
  have hNw_trans : ∀ a b : V, T.Adj w a → T.Adj w b → ∃ n ∈ N, ρ n w = w ∧ ρ n a = b := by
    have hfrom_y0 : ∀ z : V, T.Adj w z → ∃ n ∈ N, ρ n w = w ∧ ρ n y0 = z := by
      intro z hwz
      by_cases hzy : z = y0
      · subst hzy
        exact ⟨1, N.one_mem, by simp, by simp⟩
      · set y1 : V := ρ n0 y0
        have hwy1 : T.Adj w y1 := hn0w ▸ hActAdj n0 w y0 hwy0
        have hy01 : y0 ≠ y1 := fun h => hy0_ne h.symm
        obtain ⟨g, hgw, hgy0, hgy1⟩ := h2t w y0 y1 y0 z hwy0 hwy1 hy01 hwy0 hwz (Ne.symm hzy)
        refine ⟨g * n0 * g⁻¹, hN.conj_mem n0 hn0 g, ?_, ?_⟩
        · have hgwinv : (ρ g)⁻¹ w = w := (ρ g).symm_apply_eq.mpr hgw.symm
          rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, hgwinv, hn0w, hgw]
        · have hgy0inv : (ρ g)⁻¹ y0 = y0 := (ρ g).symm_apply_eq.mpr hgy0.symm
          rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, hgy0inv, hgy1]
    intro a b hwa hwb
    obtain ⟨na, hna, hnaw, hnay⟩ := hfrom_y0 a hwa
    obtain ⟨nb, hnb, hnbw, hnby⟩ := hfrom_y0 b hwb
    refine ⟨nb * na⁻¹, N.mul_mem hnb (N.inv_mem hna), ?_, ?_⟩
    · have hnaw_inv : (ρ na)⁻¹ w = w := (ρ na).symm_apply_eq.mpr hnaw.symm
      rw [map_mul, map_inv, Perm.mul_apply, hnaw_inv, hnbw]
    · have hnay_inv : (ρ na)⁻¹ a = y0 := (ρ na).symm_apply_eq.mpr hnay.symm
      rw [map_mul, map_inv, Perm.mul_apply, hnay_inv, hnby]
  have hG_col : ∀ u v : V, c u = c v → ∃ g : G, ρ g u = v :=
    color_transitive_of_loc2trans hTree.connected hColAdj ρ h2t
  have hNu_trans : ∀ u : V, c u = c w →
      ∀ a b : V, T.Adj u a → T.Adj u b → ∃ n ∈ N, ρ n u = u ∧ ρ n a = b := by
    intro u hcu a b hua hub
    obtain ⟨g, hgw⟩ := hG_col w u hcu.symm
    have hginv_u : (ρ g)⁻¹ u = w := (ρ g).symm_apply_eq.mpr hgw.symm
    have hwa : T.Adj w ((ρ g)⁻¹ a) := by
      have := hActAdj g⁻¹ u a hua
      simpa [map_inv, hginv_u] using this
    have hwb : T.Adj w ((ρ g)⁻¹ b) := by
      have := hActAdj g⁻¹ u b hub
      simpa [map_inv, hginv_u] using this
    obtain ⟨n, hn, hnw, hnab⟩ := hNw_trans ((ρ g)⁻¹ a) ((ρ g)⁻¹ b) hwa hwb
    refine ⟨g * n * g⁻¹, hN.conj_mem n hn g, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, hginv_u, hnw, hgw]
    · rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, hnab]
      exact (ρ g).apply_symm_apply b
  set w' : V := y0
  have hcw' : c w' ≠ c w := (hColAdj w w' hwy0).symm
  have hN_from_w' : ∀ k : ℕ, ∀ z : V, ∀ p : T.Walk w' z, p.length ≤ k → c z = c w' →
      ∃ n ∈ N, ρ n w' = z := by
    intro k
    induction k with
    | zero =>
      intro z p hlen _
      cases p with
      | nil => exact ⟨1, N.one_mem, by simp⟩
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro z p hlen hcz
      cases hrev : p.reverse with
      | nil =>
        exact ⟨1, N.one_mem, by simp⟩
      | @cons _ y _ hzy q =>
        cases q with
        | nil => exact False.elim (hColAdj z w' hzy hcz)
        | @cons _ x _ hyx r =>
          have hcy : c y = c w := by
            have h1 := hColAdj z y hzy
            rw [hcz] at h1
            revert h1 hcw'
            cases c y <;> cases c w <;> cases c w' <;> decide
          have hcx : c x = c w' := by
            have h2 := hColAdj y x hyx
            rw [hcy] at h2
            revert h2 hcw'
            cases c x <;> cases c w <;> cases c w' <;> decide
          have hr_len : r.reverse.length ≤ k := by
            have hlen0 := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen0
            rw [SimpleGraph.Walk.length_reverse]
            omega
          obtain ⟨n1, hn1, hn1x⟩ := ih x r.reverse hr_len hcx
          obtain ⟨n2, hn2, _, hn2xz⟩ := hNu_trans y hcy x z hyx hzy.symm
          refine ⟨n2 * n1, N.mul_mem hn2 hn1, ?_⟩
          rw [map_mul, Perm.mul_apply, hn1x, hn2xz]
  have hN_col_trans : ∀ u v : V, c u = c w' → c v = c w' → ∃ n ∈ N, ρ n u = v := by
    intro u v hcu hcv
    obtain ⟨pu⟩ := hTree.connected w' u
    obtain ⟨pv⟩ := hTree.connected w' v
    obtain ⟨nu, hnu, hnu_eq⟩ := hN_from_w' pu.length u pu le_rfl hcu
    obtain ⟨nv, hnv, hnv_eq⟩ := hN_from_w' pv.length v pv le_rfl hcv
    refine ⟨nv * nu⁻¹, N.mul_mem hnv (N.inv_mem hnu), ?_⟩
    have hnu_inv : (ρ nu)⁻¹ u = w' := (ρ nu).symm_apply_eq.mpr hnu_eq.symm
    rw [map_mul, map_inv, Perm.mul_apply, hnu_inv, hnv_eq]
  let E : Finset V := insert w' (hLocFin w').toFinset
  have hN_coc : ∀ v : V, ∃ n ∈ N, ρ n v ∈ E := by
    intro v
    by_cases hcv : c v = c w'
    · obtain ⟨n, hn, hnv⟩ := hN_col_trans v w' hcv rfl
      exact ⟨n, hn, hnv ▸ Finset.mem_insert_self w' _⟩
    · obtain ⟨u, hvu⟩ := exists_adj_of_deg_ge_six hDeg v
      have hcu : c u = c w' := by
        have h1 := hColAdj v u hvu
        revert hcv h1
        cases c v <;> cases c u <;> cases c w' <;> decide
      obtain ⟨n, hn, hnu⟩ := hN_col_trans u w' hcu rfl
      refine ⟨n, hn, Finset.mem_insert_of_mem ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact hnu ▸ (hActAdj n v u hvu).symm
  exact ⟨w', hN_col_trans, E, hN_coc⟩

/-- Part 2 of the Burger-Mozes dichotomy: if `ρ(N)` acts transitively on the color class of
`w'` and cocompactly on `T`, then `ρ(N)` is non-discrete at `w'`. -/
private lemma dichotomy_nondisc_at_base {G V : Type} [Group G]
    {T : SimpleGraph V} {c : V → Bool} (ρ : G →* Perm V)
    (hTree : T.IsTree)
    (hColAdj : ∀ u v, T.Adj u v → c u ≠ c v)
    (hActAdj : ∀ g u v, T.Adj u v → T.Adj (ρ g u) (ρ g v))
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 6 ≤ Nat.card (T.neighborSet v))
    (hNonDisc : ∀ v, Infinite (Set.range (fun g : {g : G // ρ g v = v} => ρ g.1)))
    (N : Subgroup G) (hN : N.Normal) (w' : V)
    (hN_col_trans : ∀ u v : V, c u = c w' → c v = c w' → ∃ n ∈ N, ρ n u = v)
    (E : Finset V) (hN_coc : ∀ v : V, ∃ n ∈ N, ρ n v ∈ E) :
    Infinite (Set.range (fun n : {n : N // ρ n.1 w' = w'} => ρ n.1.1)) := by
  classical
  have hLocFin : ∀ v : V, (T.neighborSet v).Finite := fun v => (hDeg v).1
  by_contra hnotinf
  have _ : Finite (Set.range (fun n : {n : N // ρ n.1 w' = w'} => ρ n.1.1)) :=
    not_infinite_iff_finite.mp hnotinf
  let M : Subgroup (Perm V) := N.map ρ
  have hM_fin_w' : Finite { m : M | m.1 w' = w' } := by
    let f : { m : M | m.1 w' = w' } →
        Set.range (fun n : {n : N // ρ n.1 w' = w'} => ρ n.1.1) := fun x =>
      let hmem : ∃ n ∈ N, ρ n = x.1.1 := x.1.2
      ⟨x.1.1, ⟨⟨hmem.choose, hmem.choose_spec.1⟩, by rw [hmem.choose_spec.2]; exact x.2⟩,
        hmem.choose_spec.2⟩
    have hf_inj : Injective f := fun a b hab => by
      have h1 : (f a).1 = (f b).1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    exact Finite.of_injective f hf_inj
  have _ : Finite { m : M | m.1 w' = w' } := hM_fin_w'
  have hM_fin_col : ∀ u : V, c u = c w' → Finite { m : M | m.1 u = u } := by
    intro u hcu
    obtain ⟨n, hn, hnu⟩ := hN_col_trans w' u rfl hcu
    let m0 : M := ⟨ρ n, ⟨n, hn, rfl⟩⟩
    let f : { m : M | m.1 u = u } → { m : M | m.1 w' = w' } := fun x =>
      ⟨m0⁻¹ * x.1 * m0, by
        change (ρ n)⁻¹ (x.1.1 (ρ n w')) = w'
        rw [hnu, x.2]
        exact (ρ n).symm_apply_eq.mpr hnu.symm⟩
    have hf_inj : Injective f := by
      intro a b hab
      have h1 : m0⁻¹ * a.1 * m0 = m0⁻¹ * b.1 * m0 := congrArg Subtype.val hab
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    exact Finite.of_injective f hf_inj
  have hM_fin_all : ∀ v : V, Finite { m : M | m.1 v = v } := by
    intro v
    by_cases hcv : c v = c w'
    · exact hM_fin_col v hcv
    · obtain ⟨u, hvu⟩ := exists_adj_of_deg_ge_six hDeg v
      have hcu : c u = c w' := by
        have h1 := hColAdj v u hvu
        revert hcv h1
        cases c v <;> cases c u <;> cases c w' <;> decide
      have _ : Finite { m : M | m.1 u = u } := hM_fin_col u hcu
      have _ : Finite (T.neighborSet v) := (hLocFin v).to_subtype
      let g : { m : M | m.1 v = v } → T.neighborSet v := fun x =>
        ⟨x.1.1 u, by
          rcases x.1.2 with ⟨n, _, hne⟩
          have hadj := hActAdj n v u hvu
          rw [hne, x.2] at hadj
          exact hadj⟩
      have hfib : ∀ y : T.neighborSet v, Finite { x : { m : M | m.1 v = v } | g x = y } := by
        intro y
        by_cases hne : ({ x : { m : M | m.1 v = v } | g x = y }).Nonempty
        · rcases hne with ⟨x0, hx0⟩
          let inj : { x : { m : M | m.1 v = v } | g x = y } → { m : M | m.1 u = u } := fun x =>
            ⟨x0.1⁻¹ * x.1.1, by
              change (x0.1.1)⁻¹ (x.1.1.1 u) = u
              have hx1 : x.1.1.1 u = y.1 := congrArg Subtype.val x.2
              have hx01 : x0.1.1 u = y.1 := congrArg Subtype.val hx0
              rw [hx1, ← hx01]
              exact x0.1.1.symm_apply_apply u⟩
          have hinj : Injective inj := by
            intro a b hab
            have h1 : x0.1⁻¹ * a.1.1 = x0.1⁻¹ * b.1.1 := congrArg Subtype.val hab
            exact Subtype.ext (Subtype.ext (mul_left_cancel h1))
          exact Finite.of_injective inj hinj
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have _ : IsEmpty { x : { m : M | m.1 v = v } | g x = y } :=
            ⟨fun x => by
              have : x.1 ∈ (∅ : Set _) := hne ▸ x.2
              exact this⟩
          exact inferInstance
      have hunion : (Set.univ : Set { m : M | m.1 v = v }).Finite := by
        have hsub : (Set.univ : Set { m : M | m.1 v = v }) ⊆
            ⋃ y : T.neighborSet v, { x : { m : M | m.1 v = v } | g x = y } := by
          intro x _
          exact Set.mem_iUnion.mpr ⟨g x, rfl⟩
        exact (Set.finite_iUnion fun y => Set.toFinite _).subset hsub
      exact Set.finite_univ_iff.mp hunion
  have hM_act : ∀ m : M, ∀ u v : V, T.Adj u v → T.Adj (m.1 u) (m.1 v) := by
    intro m u v huv
    rcases m.2 with ⟨n, _, hne⟩
    rw [← hne]
    exact hActAdj n u v huv
  have hM_coc : ∀ v : V, ∃ m : M, m.1 v ∈ E := by
    intro v
    obtain ⟨n, hn, hnv⟩ := hN_coc v
    exact ⟨⟨ρ n, ⟨n, hn, rfl⟩⟩, hnv⟩
  have hFG_M : Group.FG M :=
    svarc_milnor_fg_graph hTree.connected hLocFin M.subtype hM_act hM_fin_all E hM_coc
  obtain ⟨SM, hSM_gen⟩ := hFG_M
  let D : ℕ := SM.sup (fun m => (hTree.connected w' (m.1 w')).some.length)
  let B : Finset V := graphBall hLocFin w' D
  have hw'_in_B : w' ∈ B := mem_graphBall_of_walk hLocFin SimpleGraph.Walk.nil (Nat.zero_le D)
  have hSM_in_B : ∀ m ∈ SM, m.1 w' ∈ B ∧ m.1⁻¹ w' ∈ B := by
    intro m hm
    let p := (hTree.connected w' (m.1 w')).some
    have hp_le : p.length ≤ D :=
      Finset.le_sup (f := fun m : M => (hTree.connected w' (m.1 w')).some.length) hm
    refine ⟨mem_graphBall_of_walk hLocFin p hp_le, ?_⟩
    have hmap_walk : ∀ {a b : V} (q : T.Walk a b),
        ∃ q' : T.Walk (m.1⁻¹ a) (m.1⁻¹ b), q'.length = q.length := by
      intro a b q
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y z hxy _ ih =>
        obtain ⟨q', hq'⟩ := ih
        have hxy' : T.Adj (m.1⁻¹ x) (m.1⁻¹ y) := hM_act m⁻¹ x y hxy
        exact ⟨SimpleGraph.Walk.cons hxy' q', by simp [hq']⟩
    obtain ⟨p', hp'⟩ := hmap_walk p
    have hm_inv_eq : m.1⁻¹ (m.1 w') = w' := by simp
    let p'' : T.Walk w' (m.1⁻¹ w') := p'.reverse.copy hm_inv_eq rfl
    have hp''_le : p''.length ≤ D := by
      simp only [p'', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, hp']
      exact hp_le
    exact mem_graphBall_of_walk hLocFin p'' hp''_le
  let Hstab := Set.range (fun g : {g : G // ρ g w' = w'} => ρ g.1)
  have _ : Infinite Hstab := hNonDisc w'
  have hstab_maps_B : ∀ π : Hstab, ∀ x ∈ B, π.1 x ∈ B := by
    intro π x hx
    rcases π.2 with ⟨⟨g, hgw'⟩, hπg⟩
    have hball_inv : ∀ r : ℕ, ∀ y ∈ graphBall hLocFin w' r, ρ g y ∈ graphBall hLocFin w' r := by
      intro r
      induction r with
      | zero =>
        intro y hy
        simp only [graphBall, Finset.mem_singleton] at hy ⊢
        subst hy
        exact hgw'
      | succ r ih =>
        intro y hy
        simp only [graphBall, Finset.mem_union, Finset.mem_biUnion,
          Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hy ⊢
        rcases hy with hy | ⟨z, hz, hzy⟩
        · exact Or.inl (ih y hy)
        · exact Or.inr ⟨ρ g z, ih z hz, hActAdj g z y hzy⟩
    simpa [B, ← hπg] using hball_inv D x hx
  let res : Hstab → (B → B) := fun π x => ⟨π.1 x.1, hstab_maps_B π x.1 x.2⟩
  have _ : Finite (B → B) := inferInstance
  obtain ⟨f0, hf0_inf⟩ := Finite.exists_infinite_fiber res
  have _ : Infinite (res ⁻¹' {f0}) := hf0_inf
  obtain ⟨⟨π0, hπ0⟩⟩ := (inferInstance : Nonempty (res ⁻¹' {f0}))
  let U := { π : Perm V // π ∈ ρ.range ∧ ∀ x ∈ B, π x = x }
  have _ : Infinite U := by
    let toU : (res ⁻¹' {f0}) → U := fun π =>
      ⟨π0.1⁻¹ * π.1.1,
        by
          rcases π0.2 with ⟨⟨g0, _⟩, hg0⟩
          rcases π.1.2 with ⟨⟨g1, _⟩, hg1⟩
          dsimp only at hg0 hg1
          refine ⟨g0⁻¹ * g1, ?_⟩
          rw [map_mul, map_inv, hg0, hg1],
        by
          intro x hx
          have h1 : res π.1 ⟨x, hx⟩ = f0 ⟨x, hx⟩ := congrFun π.2 ⟨x, hx⟩
          have h2 : res π0 ⟨x, hx⟩ = f0 ⟨x, hx⟩ := congrFun hπ0 ⟨x, hx⟩
          have h3 : π.1.1 x = π0.1 x := congrArg Subtype.val (h1.trans h2.symm)
          rw [Perm.mul_apply, h3]
          exact π0.1.symm_apply_apply x⟩
    have htoU_inj : Injective toU := by
      intro a b hab
      have h1 : π0.1⁻¹ * a.1.1 = π0.1⁻¹ * b.1.1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext (mul_left_cancel h1))
    exact Infinite.of_injective toU htoU_inj
  let φ : U → (SM → { m : M | m.1 w' = w' }) := fun u m =>
    ⟨⟨u.1 * m.1.1 * u.1⁻¹ * m.1.1⁻¹, by
        rcases u.2.1 with ⟨g, hg⟩
        rcases m.1.2 with ⟨n, hn, hmn⟩
        refine ⟨g * n * g⁻¹ * n⁻¹, N.mul_mem (hN.conj_mem n hn g) (N.inv_mem hn), ?_⟩
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg, hmn]⟩,
      by
        have hminv_B : m.1.1⁻¹ w' ∈ B := (hSM_in_B m.1 m.2).2
        have hu_minv : u.1⁻¹ (m.1.1⁻¹ w') = m.1.1⁻¹ w' :=
          u.1.symm_apply_eq.mpr (u.2.2 (m.1.1⁻¹ w') hminv_B).symm
        have hu_w' : u.1 w' = w' := u.2.2 w' hw'_in_B
        change (u.1 * m.1.1 * u.1⁻¹ * m.1.1⁻¹) w' = w'
        rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hu_minv]
        change u.1 (m.1.1 (m.1.1.symm w')) = w'
        rw [m.1.1.apply_symm_apply, hu_w']⟩
  have _ : Finite (SM → { m : M | m.1 w' = w' }) := inferInstance
  have hnotinj : ¬ Injective φ := not_injective_infinite_finite φ
  simp only [Injective, not_forall] at hnotinj
  rcases hnotinj with ⟨u1, u2, hφeq, hu12⟩
  let u : Perm V := u2.1⁻¹ * u1.1
  have hu_ne : u ≠ 1 := by
    intro h1
    apply hu12
    apply Subtype.ext
    have : u2.1 * (u2.1⁻¹ * u1.1) = u2.1 * 1 := congrArg (u2.1 * ·) h1
    simpa [mul_assoc] using this
  have hu_adj : ∀ a b, T.Adj a b → T.Adj (u a) (u b) := by
    rcases u1.2.1 with ⟨g1, hg1⟩
    rcases u2.2.1 with ⟨g2, hg2⟩
    intro a b hab
    have hu_eq : u = ρ (g2⁻¹ * g1) := by rw [map_mul, map_inv, hg1, hg2]
    rw [hu_eq]
    exact hActAdj (g2⁻¹ * g1) a b hab
  have hu_w' : u w' = w' := by
    have h1 := u1.2.2 w' hw'_in_B
    have h2 := u2.2.2 w' hw'_in_B
    have h2inv : u2.1⁻¹ w' = w' := u2.1.symm_apply_eq.mpr h2.symm
    rw [Perm.mul_apply, h1, h2inv]
  have hu_comm_SM : ∀ m ∈ SM, u * m.1 = m.1 * u := by
    intro m hm
    have h1 := congrArg (fun f => (f ⟨m, hm⟩).1.1) hφeq
    change u1.1 * m.1 * u1.1⁻¹ * m.1⁻¹ = u2.1 * m.1 * u2.1⁻¹ * m.1⁻¹ at h1
    have h2 : u1.1 * m.1 * u1.1⁻¹ = u2.1 * m.1 * u2.1⁻¹ := mul_right_cancel h1
    calc
      u * m.1 = u2.1⁻¹ * (u1.1 * m.1 * u1.1⁻¹) * u1.1 := by dsimp only [u]; group
      _ = u2.1⁻¹ * (u2.1 * m.1 * u2.1⁻¹) * u1.1 := by rw [h2]
      _ = m.1 * u := by simp [u, mul_assoc]
  have hu_comm_all : ∀ m : M, u * m.1 = m.1 * u := by
    let C : Subgroup M :=
      { carrier := { m : M | u * m.1 = m.1 * u }
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change u * (a.1 * b.1) = (a.1 * b.1) * u
          rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
        inv_mem' := by
          intro a ha
          change u * a.1⁻¹ = a.1⁻¹ * u
          calc
            u * a.1⁻¹ = a.1⁻¹ * (a.1 * u) * a.1⁻¹ := by group
            _ = a.1⁻¹ * (u * a.1) * a.1⁻¹ := by rw [← ha]
            _ = a.1⁻¹ * u := by group }
    have hle : Subgroup.closure (SM : Set M) ≤ C := (Subgroup.closure_le C).mpr hu_comm_SM
    rw [hSM_gen] at hle
    intro m
    exact hle (Subgroup.mem_top m)
  have hu_fix_col : ∀ z : V, c z = c w' → u z = z := by
    intro z hcz
    obtain ⟨n, hn, hnz⟩ := hN_col_trans w' z rfl hcz
    let m : M := ⟨ρ n, ⟨n, hn, rfl⟩⟩
    have hcm := hu_comm_all m
    have hcm_w' : u (m.1 w') = m.1 (u w') := by
      have := congrArg (fun π : Perm V => π w') hcm
      simpa [Perm.mul_apply] using this
    change u (ρ n w') = ρ n (u w') at hcm_w'
    rw [hnz, hu_w'] at hcm_w'
    exact hcm_w'.trans hnz
  have hu_one : u = 1 :=
    eq_one_of_fixes_color_class hTree hColAdj (fun v => ⟨(hDeg v).1, by have := (hDeg v).2; omega⟩)
      u hu_adj (c w') hu_fix_col
  exact hu_ne hu_one

/-- Burger-Mozes (2000, Proposition 1.2.1(iii)) local-to-global dichotomy. -/
private lemma burger_mozes_normal_dichotomy {G V : Type} [Group G]
    {T : SimpleGraph V} {c : V → Bool} (ρ : G →* Perm V)
    (hTree : T.IsTree)
    (hColAdj : ∀ u v, T.Adj u v → c u ≠ c v)
    (hActAdj : ∀ g u v, T.Adj u v → T.Adj (ρ g u) (ρ g v))
    (hDeg : ∀ v, (T.neighborSet v).Finite ∧ 6 ≤ Nat.card (T.neighborSet v))
    (hNonDisc : ∀ v, Infinite (Set.range (fun g : {g : G // ρ g v = v} => ρ g.1)))
    (h2t : ∀ v a b a' b', T.Adj v a → T.Adj v b → a ≠ b →
      T.Adj v a' → T.Adj v b' → a' ≠ b' →
      ∃ g, ρ g v = v ∧ ρ g a = a' ∧ ρ g b = b')
    (N : Subgroup G) (hN : N.Normal)
    (hNonFree : ∃ n ∈ N, ∃ v : V, ρ n v = v ∧ ρ n ≠ 1) :
    (∃ b : Bool, ∀ u v : V, c u = b → c v = b → ∃ n ∈ N, ρ n u = v) ∧
    (∃ E : Finset V, ∀ v : V, ∃ n ∈ N, ρ n v ∈ E) ∧
    (∀ v : V, Infinite (Set.range (fun n : {n : N // ρ n.1 v = v} => ρ n.1.1))) := by
  classical
  have hLocFin : ∀ v : V, (T.neighborSet v).Finite := fun v => (hDeg v).1
  obtain ⟨w', hN_col_trans, E, hN_coc⟩ :=
    dichotomy_color_trans_and_coc ρ hTree hColAdj hActAdj hDeg h2t N hN hNonFree
  have _ : Infinite (Set.range (fun n : {n : N // ρ n.1 w' = w'} => ρ n.1.1)) :=
    dichotomy_nondisc_at_base ρ hTree hColAdj hActAdj hDeg hNonDisc N hN w' hN_col_trans E hN_coc
  have hG_col : ∀ u v : V, c u = c v → ∃ g : G, ρ g u = v :=
    color_transitive_of_loc2trans hTree.connected hColAdj ρ h2t
  have hN_nondisc_col : ∀ u : V, c u = c w' →
      Infinite (Set.range (fun n : {n : N // ρ n.1 u = u} => ρ n.1.1)) := by
    intro u hcu
    obtain ⟨g, hgu⟩ := hG_col w' u hcu.symm
    let toU : Set.range (fun n : {n : N // ρ n.1 w' = w'} => ρ n.1.1) →
        Set.range (fun n : {n : N // ρ n.1 u = u} => ρ n.1.1) := fun π =>
      ⟨ρ g * π.1 * (ρ g)⁻¹, by
        rcases π.2 with ⟨⟨n, hnw'⟩, hπn⟩
        dsimp only at hπn
        have hginv : (ρ g)⁻¹ u = w' := (ρ g).symm_apply_eq.mpr hgu.symm
        refine ⟨⟨⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩, ?_⟩, ?_⟩
        · rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, hginv, hnw', hgu]
        · change ρ (g * n.1 * g⁻¹) = ρ g * π.1 * (ρ g)⁻¹
          rw [map_mul, map_mul, map_inv, hπn]⟩
    have hinj : Injective toU := by
      intro a b hab
      have h1 : ρ g * a.1 * (ρ g)⁻¹ = ρ g * b.1 * (ρ g)⁻¹ := congrArg Subtype.val hab
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    exact Infinite.of_injective toU hinj
  have hN_nondisc_all : ∀ v : V,
      Infinite (Set.range (fun n : {n : N // ρ n.1 v = v} => ρ n.1.1)) := by
    intro v
    by_cases hcv : c v = c w'
    · exact hN_nondisc_col v hcv
    · obtain ⟨u, hvu⟩ := exists_adj_of_deg_ge_six hDeg v
      have hcu : c u = c w' := by
        have h1 := hColAdj v u hvu
        revert hcv h1
        cases c v <;> cases c u <;> cases c w' <;> decide
      have _ : Infinite (Set.range (fun n : {n : N // ρ n.1 u = u} => ρ n.1.1)) :=
        hN_nondisc_col u hcu
      have _ : Finite (T.neighborSet u) := (hLocFin u).to_subtype
      let ev : Set.range (fun n : {n : N // ρ n.1 u = u} => ρ n.1.1) → T.neighborSet u := fun π =>
        ⟨π.1 v, by
          rcases π.2 with ⟨⟨n, hnu⟩, hπn⟩
          dsimp only at hπn
          have hadj := hActAdj n.1 u v hvu.symm
          rw [hnu, hπn] at hadj
          exact hadj⟩
      obtain ⟨y0, hy0_inf⟩ := Finite.exists_infinite_fiber ev
      have _ : Infinite (ev ⁻¹' {y0}) := hy0_inf
      obtain ⟨⟨π0, hπ0⟩⟩ := (inferInstance : Nonempty (ev ⁻¹' {y0}))
      let toV : (ev ⁻¹' {y0}) → Set.range (fun n : {n : N // ρ n.1 v = v} => ρ n.1.1) := fun π =>
        ⟨π0.1⁻¹ * π.1.1, by
          rcases π0.2 with ⟨⟨n0, _⟩, hn0⟩
          rcases π.1.2 with ⟨⟨n1, _⟩, hn1⟩
          dsimp only at hn0 hn1
          have h1 : π.1.1 v = y0.1 := congrArg Subtype.val π.2
          have h2 : π0.1 v = y0.1 := congrArg Subtype.val hπ0
          refine ⟨⟨⟨n0.1⁻¹ * n1.1, N.mul_mem (N.inv_mem n0.2) n1.2⟩, ?_⟩, ?_⟩
          · rw [map_mul, map_inv, Perm.mul_apply, hn0, hn1, h1, ← h2]
            exact π0.1.symm_apply_apply v
          · change ρ (n0.1⁻¹ * n1.1) = π0.1⁻¹ * π.1.1
            rw [map_mul, map_inv, hn0, hn1]⟩
      have hinj : Injective toV := by
        intro a b hab
        have h1 : π0.1⁻¹ * a.1.1 = π0.1⁻¹ * b.1.1 := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext (mul_left_cancel h1))
      exact Infinite.of_injective toV hinj
  exact ⟨⟨c w', hN_col_trans⟩, ⟨E, hN_coc⟩, hN_nondisc_all⟩

/-- Folner amenability implies the existence of arbitrarily almost-invariant nonzero finitely
supported functions in `ell^2(Q)` via indicator functions. -/
private lemma ell2_almost_invariant_of_folner {Q : Type} [Group Q] [DecidableEq Q]
    (hFol : ∀ (S : Finset Q) (k : ℕ), 0 < k →
      ∃ A : Finset Q, A.Nonempty ∧ ∀ s ∈ S, k * (A \ A.image (s * ·)).card < A.card) :
    ∀ (K : Finset Q) (ε : ℝ), 0 < ε →
      ∃ f : Q →₀ ℝ, f ≠ 0 ∧
        ∀ s ∈ K, ∑ x ∈ f.support ∪ f.support.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 <
          ε * ∑ x ∈ f.support, (f x) ^ 2 := by
  intro K ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk_pos : 0 < k := by
    have h0 : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
    have : (0 : ℝ) < (k : ℝ) := lt_trans h0 hk
    exact Nat.cast_pos.mp this
  obtain ⟨A, hAne, hA⟩ := hFol K k hk_pos
  let f : Q →₀ ℝ := Finsupp.indicator A (fun _ _ => (1 : ℝ))
  have hf_apply : ∀ x : Q, f x = if x ∈ A then (1 : ℝ) else 0 := fun x => by
    simp [f, Finsupp.indicator_apply]
  have hf_supp : f.support = A := by
    ext x
    simp [hf_apply]
  have hf_ne : f ≠ 0 := by
    intro h0
    have : f.support = ∅ := by simp [h0]
    rw [hf_supp] at this
    exact hAne.ne_empty this
  have hnorm : ∑ x ∈ f.support, (f x) ^ 2 = (A.card : ℝ) := by
    rw [hf_supp]
    have : ∑ x ∈ A, (f x) ^ 2 = ∑ _x ∈ A, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [hf_apply, hx]
    rw [this]
    simp
  refine ⟨f, hf_ne, fun s hs => ?_⟩
  rw [hnorm, hf_supp]
  have hmem_img : ∀ x : Q, s⁻¹ * x ∈ A ↔ x ∈ A.image (s * ·) := by
    intro x
    simp only [Finset.mem_image]
    constructor
    · intro hx
      exact ⟨s⁻¹ * x, hx, by group⟩
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
  have hsum_eq : ∑ x ∈ A ∪ A.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 =
      ((A \ A.image (s * ·)).card : ℝ) + ((A.image (s * ·) \ A).card : ℝ) := by
    have hdisj1 : Disjoint (A \ A.image (s * ·)) (A.image (s * ·) \ A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hdisj2 : Disjoint ((A \ A.image (s * ·)) ∪ (A.image (s * ·) \ A)) (A ∩ A.image (s * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx1 hx2
      rcases hx1 with ⟨_, hna⟩ | ⟨_, hna⟩
      · exact hna hx2.2
      · exact hna hx2.1
    have hunion : A ∪ A.image (s * ·) =
        ((A \ A.image (s * ·)) ∪ (A.image (s * ·) \ A)) ∪ (A ∩ A.image (s * ·)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hs1 : ∑ x ∈ A \ A.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 = ((A \ A.image (s * ·)).card : ℝ) := by
      have : ∑ x ∈ A \ A.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 =
          ∑ _x ∈ A \ A.image (s * ·), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_sdiff] at hx
        have hns : s⁻¹ * x ∉ A := mt (hmem_img x).mp hx.2
        simp [hf_apply, hx.1, hns]
      rw [this]
      simp
    have hs2 : ∑ x ∈ A.image (s * ·) \ A, (f (s⁻¹ * x) - f x) ^ 2 = ((A.image (s * ·) \ A).card : ℝ) := by
      have : ∑ x ∈ A.image (s * ·) \ A, (f (s⁻¹ * x) - f x) ^ 2 =
          ∑ _x ∈ A.image (s * ·) \ A, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_sdiff] at hx
        have hys : s⁻¹ * x ∈ A := (hmem_img x).mpr hx.1
        simp [hf_apply, hx.2, hys]
      rw [this]
      simp
    have hs3 : ∑ x ∈ A ∩ A.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_inter] at hx
      have hys : s⁻¹ * x ∈ A := (hmem_img x).mpr hx.2
      simp [hf_apply, hx.1, hys]
    rw [hs1, hs2, hs3, add_zero]
  have hcard_img : (A.image (s * ·)).card = A.card :=
    Finset.card_image_of_injective A (mul_right_injective s)
  have hcard_symm : (A.image (s * ·) \ A).card = (A \ A.image (s * ·)).card := by
    have h1 : (A \ A.image (s * ·)).card + (A ∩ A.image (s * ·)).card = A.card :=
      Finset.card_sdiff_add_card_inter A (A.image (s * ·))
    have h2 : (A.image (s * ·) \ A).card + (A.image (s * ·) ∩ A).card = (A.image (s * ·)).card :=
      Finset.card_sdiff_add_card_inter (A.image (s * ·)) A
    rw [Finset.inter_comm, hcard_img] at h2
    omega
  rw [hsum_eq, hcard_symm]
  have hfol_s : (k : ℝ) * ((A \ A.image (s * ·)).card : ℝ) < (A.card : ℝ) := by
    exact_mod_cast hA s hs
  have h2lt : (2 : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hcard_nonneg : (0 : ℝ) ≤ ((A \ A.image (s * ·)).card : ℝ) := Nat.cast_nonneg _
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  nlinarith

/-- Any discrete group having a nonzero square-summable left-invariant function is finite. -/
private lemma finite_of_ell2_invariant {Q : Type} [Group Q]
    (v : Q → ℝ) (hv_ne : v ≠ 0) (hsumm : Summable (fun x : Q => (v x) ^ 2))
    (hinv : ∀ q x : Q, v (q * x) = v x) : Finite Q := by
  classical
  by_contra hnotfin
  have _ : Infinite Q := not_finite_iff_infinite.mp hnotfin
  have hex : ∃ x0 : Q, v x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hex with ⟨x0, hx0⟩
  have hconst : ∀ y : Q, v y = v x0 := by
    intro y
    have h := hinv (y * x0⁻¹) x0
    simpa [mul_assoc] using h
  set c : ℝ := (v x0) ^ 2
  have hc_pos : 0 < c := sq_pos_of_ne_zero hx0
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑' x : Q, (v x) ^ 2) / c)
  obtain ⟨A, hAcard⟩ := Infinite.exists_subset_card_eq Q n
  have hsum_le : ∑ x ∈ A, (v x) ^ 2 ≤ ∑' x : Q, (v x) ^ 2 :=
    hsumm.sum_le_tsum A (fun x _ => sq_nonneg (v x))
  have hsum_eq : ∑ x ∈ A, (v x) ^ 2 = (n : ℝ) * c := by
    have : ∑ x ∈ A, (v x) ^ 2 = ∑ _x ∈ A, c := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hconst x]
    rw [this, Finset.sum_const, hAcard, nsmul_eq_mul]
  have hlt : ∑' x : Q, (v x) ^ 2 < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hn
  linarith

/-- `H1`: Burger-Mozes trivial quasi-center / non-free normal projection:
for any nontrivial normal subgroup `N` of a faithful cocompact color-preserving lattice `G`
on a product of two locally finite trees of degree at least 6 with non-discrete locally
2-transitive projections, neither projection `ρ i (N)` acts freely on `T i`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i))
    (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Perm (V i)),
    (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
      (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
      (∀ g u, c i (ρ i g u) = c i u) ∧
      (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
      (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
      (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
        (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
        ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) →
    (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1}) →
    (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) →
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ →
      ∀ i : Fin 2, ∃ n ∈ N, ∃ v : V i, ρ i n v = v ∧ ρ i n ≠ 1

/-- `H2`: Bader-Shalom / Burger-Mozes Factor Theorem (amenability half):
for a finitely generated lattice `G` as above and a nontrivial normal subgroup `N` whose
projections on both trees are non-discrete, color-class transitive, and cocompact, the
quotient `G ⧸ N` satisfies the Folner amenability condition. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i))
    (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Perm (V i)),
    (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
      (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
      (∀ g u, c i (ρ i g u) = c i u) ∧
      (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
      (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
      (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
        (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
        ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) →
    (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1}) →
    (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
    (∀ i : Fin 2,
      (∃ b : Bool, ∀ u v : V i, c i u = b → c i v = b → ∃ n ∈ N, ρ i n u = v) ∧
      (∃ E : Finset (V i), ∀ v : V i, ∃ n ∈ N, ρ i n v ∈ E) ∧
      (∀ v : V i, Infinite (Set.range (fun n : {n : N // ρ i n.1 v = v} => ρ i n.1.1)))) →
    ∀ [DecidableEq (G ⧸ N)] (S : Finset (G ⧸ N)) (k : ℕ), 0 < k →
      ∃ A : Finset (G ⧸ N), A.Nonempty ∧ ∀ s ∈ S, k * (A \ A.image (s * ·)).card < A.card

/-- `H3`: Shalom (2000, Theorem 0.1) Kazhdan Property (T) / spectral-gap half:
for a finitely generated lattice `G` as above and a nontrivial normal subgroup `N` whose
projections on both trees are non-discrete, color-class transitive, and cocompact, the left
regular representation of `G ⧸ N` on `ell^2(G ⧸ N)` has a finite Kazhdan pair. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i))
    (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Perm (V i)),
    (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
      (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
      (∀ g u, c i (ρ i g u) = c i u) ∧
      (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
      (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
      (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
        (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
        ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) →
    (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1}) →
    (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
    (∀ i : Fin 2,
      (∃ b : Bool, ∀ u v : V i, c i u = b → c i v = b → ∃ n ∈ N, ρ i n u = v) ∧
      (∃ E : Finset (V i), ∀ v : V i, ∃ n ∈ N, ρ i n v ∈ E) ∧
      (∀ v : V i, Infinite (Set.range (fun n : {n : N // ρ i n.1 v = v} => ρ i n.1.1)))) →
    ∀ [DecidableEq (G ⧸ N)],
    ∃ (K : Finset (G ⧸ N)) (ε : ℝ), 0 < ε ∧
      ((∃ f : (G ⧸ N) →₀ ℝ, f ≠ 0 ∧
        ∀ s ∈ K, ∑ x ∈ f.support ∪ f.support.image (s * ·), (f (s⁻¹ * x) - f x) ^ 2 <
          ε * ∑ x ∈ f.support, (f x) ^ 2) →
      ∃ v : (G ⧸ N) → ℝ, v ≠ 0 ∧ Summable (fun x => (v x) ^ 2) ∧ ∀ q x, v (q * x) = v x)

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3 G hG V T c ρ hTrees hFaith hFinStab hCoc N hN_norm hN_ne
  rcases hCoc with ⟨F, hF⟩
  have hFG : Group.FG G :=
    svarc_milnor_fg_product (hTrees 0).1.connected (hTrees 1).1.connected
      (fun v => ((hTrees 0).2.2.2.2.1 v).1) (fun v => ((hTrees 1).2.2.2.2.1 v).1)
      (ρ 0) (ρ 1) (hTrees 0).2.2.1 (hTrees 1).2.2.1 hFinStab F hF
  have hNonFree : ∀ i : Fin 2, ∃ n ∈ N, ∃ v : V i, ρ i n v = v ∧ ρ i n ≠ 1 :=
    h1 G V T c ρ hTrees hFaith hFinStab ⟨F, hF⟩ N hN_norm hN_ne
  have hN_global : ∀ i : Fin 2,
      (∃ b : Bool, ∀ u v : V i, c i u = b → c i v = b → ∃ n ∈ N, ρ i n u = v) ∧
      (∃ E : Finset (V i), ∀ v : V i, ∃ n ∈ N, ρ i n v ∈ E) ∧
      (∀ v : V i, Infinite (Set.range (fun n : {n : N // ρ i n.1 v = v} => ρ i n.1.1))) := by
    intro i
    exact burger_mozes_normal_dichotomy (ρ i) (hTrees i).1 (hTrees i).2.1 (hTrees i).2.2.1
      (hTrees i).2.2.2.2.1 (hTrees i).2.2.2.2.2.1 (hTrees i).2.2.2.2.2.2
      N hN_norm (hNonFree i)
  have hFol : ∀ (S : Finset (G ⧸ N)) (k : ℕ), 0 < k →
      ∃ A : Finset (G ⧸ N), A.Nonempty ∧ ∀ s ∈ S, k * (A \ A.image (s * ·)).card < A.card :=
    fun S k hk => @h2 G hG hFG V T c ρ hTrees hFaith hFinStab ⟨F, hF⟩ N hN_norm hN_ne hN_global _ S k hk
  obtain ⟨K, ε, hε, hGap⟩ :=
    @h3 G hG hFG V T c ρ hTrees hFaith hFinStab ⟨F, hF⟩ N hN_norm hN_ne hN_global _
  have hAlmost := ell2_almost_invariant_of_folner hFol K ε hε
  obtain ⟨v, hv_ne, hsumm, hinv⟩ := hGap hAlmost
  have _ : Finite (G ⧸ N) := finite_of_ell2_invariant v hv_ne hsumm hinv
  exact Subgroup.finiteIndex_of_finite_quotient

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1
