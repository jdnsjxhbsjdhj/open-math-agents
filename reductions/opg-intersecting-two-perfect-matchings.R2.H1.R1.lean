import OMAReductions.R_opg_intersecting_two_perfect_matchings_R2
import Mathlib

-- Credit: @qixingyiguan
-- Source: https://www.openproblemgarden.org/op/intersecting_two_perfect_matchings
-- Use the one-matching, two-postman-join formulation as a starting point.
namespace OMA.R_opg_intersecting_two_perfect_matchings_R2_H1_R1

open OMA.S_opg_intersecting_two_perfect_matchings Relation

/-- Seed: one perfect matching and two odd subgraphs with empty triple intersection.
In a cubic graph an odd row is either a singleton or the entire row. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ (∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
        M₁.edgeSet ∩ M₂.edgeSet = ∅) →
  let Join := fun J : G.Subgraph => ∀ u, (∃! v, J.Adj u v) ∨ ∀ v, G.Adj u v → J.Adj u v
  let Good := fun M A B : G.Subgraph => M.IsPerfectMatching ∧ Join A ∧ Join B ∧
    ∀ u v, M.Adj u v → A.Adj u v → B.Adj u v → False
  ∃ M A B, Good M A B

/-- Separation problem. If a component of the disagreement graph contains
branching vertices of both kinds, break at least one such connection
without introducing any new ordered pair of connected opposite defects.
The replacement is allowed to change all three subgraphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ (∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
        M₁.edgeSet ∩ M₂.edgeSet = ∅) →
  let Join := fun J : G.Subgraph => ∀ u, (∃! v, J.Adj u v) ∨ ∀ v, G.Adj u v → J.Adj u v
  let Good := fun M A B : G.Subgraph => M.IsPerfectMatching ∧ Join A ∧ Join B ∧
    ∀ u v, M.Adj u v → A.Adj u v → B.Adj u v → False
  let mixed := fun A B : G.Subgraph =>
    {p : V × V | (¬ ∃! v, A.Adj p.1 v) ∧ (¬ ∃! v, B.Adj p.2 v) ∧
      ReflTransGen (fun u v => ¬ (A.Adj u v ↔ B.Adj u v)) p.1 p.2}
  ∀ M A B, Good M A B → (mixed A B).Nonempty →
    ∃ M' A' B', Good M' A' B' ∧ mixed A' B' ⊂ mixed A B

/-- Cut parity, independent of the existence and separation problems.
The edges outside J have even degree at every vertex. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 →
    ∀ J : G.Subgraph, (∀ u, (∃! v, J.Adj u v) ∨ ∀ v, G.Adj u v → J.Adj u v) →
    ∀ S : Set V, Odd (edgeCut G S).ncard → (edgeCut G S ∩ J.edgeSet).Nonempty

/-- Pick whole rows of two subgraphs. Different choices at the ends of
an edge are harmless precisely when the two rows agree on that edge. -/
lemma splice {V : Type} {G : SimpleGraph V} (A B : G.Subgraph) (s : Set V)
    (closed : ∀ u v, (¬ (A.Adj u v ↔ B.Adj u v)) → (u ∈ s ↔ v ∈ s)) :
    ∃ N : G.Subgraph, ∀ u v,
      N.Adj u v ↔ (u ∈ s ∧ A.Adj u v) ∨ (u ∉ s ∧ B.Adj u v) := by
  refine ⟨{ verts := Set.univ
            Adj := fun u v => (u ∈ s ∧ A.Adj u v) ∨ (u ∉ s ∧ B.Adj u v)
            adj_sub := ?_
            edge_vert := fun _ => Set.mem_univ _
            symm := ⟨?_⟩ }, fun _ _ => Iff.rfl⟩
  · rintro u v (h | h)
    · exact A.adj_sub h.2
    · exact B.adj_sub h.2
  · rintro u v (⟨hu, ha⟩ | ⟨hu, hb⟩)
    · by_cases hv : v ∈ s
      · exact Or.inl ⟨hv, ha.symm⟩
      · have he : A.Adj u v ↔ B.Adj u v := by
          by_contra hn
          exact hv ((closed u v hn).mp hu)
        exact Or.inr ⟨hv, (he.mp ha).symm⟩
    · by_cases hv : v ∈ s
      · have he : A.Adj u v ↔ B.Adj u v := by
          by_contra hn
          exact hu ((closed u v hn).mpr hv)
        exact Or.inl ⟨hv, (he.mpr hb).symm⟩
      · exact Or.inr ⟨hv, hb.symm⟩

theorem main : H1 → H2 → H3 → OMA.R_opg_intersecting_two_perfect_matchings_R2.H1 := by
  classical
  intro seed improve parity V _ G _ reg br nd
  let Join := fun J : G.Subgraph => ∀ u, (∃! v, J.Adj u v) ∨ ∀ v, G.Adj u v → J.Adj u v
  let Good := fun M A B : G.Subgraph => M.IsPerfectMatching ∧ Join A ∧ Join B ∧
    ∀ u v, M.Adj u v → A.Adj u v → B.Adj u v → False
  let mixed := fun A B : G.Subgraph =>
    {p : V × V | (¬ ∃! v, A.Adj p.1 v) ∧ (¬ ∃! v, B.Adj p.2 v) ∧
      ReflTransGen (fun u v => ¬ (A.Adj u v ↔ B.Adj u v)) p.1 p.2}
  let family : Set (Set (V × V)) := {t | ∃ M A B, Good M A B ∧ mixed A B = t}
  have hf : family.Nonempty := by
    obtain ⟨M, A, B, h⟩ := seed V G reg br nd
    exact ⟨mixed A B, M, A, B, h, rfl⟩
  obtain ⟨t, ⟨M, A, B, h, ht⟩, hmin⟩ :=
    Set.exists_min_image family (fun t => t.ncard) (Set.toFinite _) hf
  subst t
  have sep : ¬ (mixed A B).Nonempty := by
    intro hp
    obtain ⟨M', A', B', h', hlt⟩ := improve V G reg br nd M A B h hp
    exact (Set.ncard_lt_ncard hlt).not_ge
      (hmin (mixed A' B') ⟨M', A', B', h', rfl⟩)
  obtain ⟨hm, ha, hb, disj⟩ := h
  let D := fun u v => ¬ (A.Adj u v ↔ B.Adj u v)
  let s : Set V := {v | ∃ u, (¬ ∃! w, A.Adj u w) ∧ ReflTransGen D u v}
  have closed (u v : V) (hd : D u v) : u ∈ s ↔ v ∈ s := by
    have rev : D v u := by
      intro eq
      exact hd ((A.adj_comm u v).trans (eq.trans (B.adj_comm v u)))
    constructor
    · rintro ⟨x, hx, path⟩
      exact ⟨x, hx, path.tail hd⟩
    · rintro ⟨x, hx, path⟩
      exact ⟨x, hx, path.tail rev⟩
  obtain ⟨N, hn⟩ := splice B A s (fun u v hd => closed u v (fun he => hd he.symm))
  obtain ⟨J, hj⟩ := splice A B s closed
  have pm : N.IsPerfectMatching := by
    apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    intro u
    by_cases hu : u ∈ s
    · have hbu : ∃! v, B.Adj u v := by
        by_contra hbad
        obtain ⟨x, hx, path⟩ := hu
        exact sep ⟨(x, u), hx, hbad, path⟩
      simpa only [hn, hu, true_and, not_true_eq_false, false_and, or_false] using hbu
    · have hau : ∃! v, A.Adj u v := by
        by_contra hbad
        exact hu ⟨u, hbad, .refl⟩
      simpa only [hn, hu, false_and, not_false_eq_true, true_and, false_or] using hau
  have post : Join J := by
    intro u
    by_cases hu : u ∈ s
    · simpa only [hj, hu, true_and, not_true_eq_false, false_and, or_false] using ha u
    · simpa only [hj, hu, false_and, not_false_eq_true, true_and, false_or] using hb u
  refine ⟨M, N, hm, pm, ?_⟩
  rintro ⟨S, hsub, ho⟩
  obtain ⟨e, he, heJ⟩ := parity V G reg J post S ho
  obtain ⟨heM, heN⟩ := hsub he
  obtain ⟨_, u, v, rfl, _, _⟩ := he
  rcases (hn u v).mp heN with ⟨hu, eb⟩ | ⟨hu, ea⟩
  · exact disj u v heM (((hj u v).mp heJ).resolve_right (fun h => h.1 hu)).2 eb
  · exact disj u v heM ea (((hj u v).mp heJ).resolve_left (fun h => hu h.1)).2

end OMA.R_opg_intersecting_two_perfect_matchings_R2_H1_R1
