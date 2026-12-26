import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1
import Mathlib

/-!
Pass to an inclusion-maximal matching. Separate the search for a spanning path
from the problem of controlling its last vertex. For a path written as
A, xy, B with last vertex z, a cube edge xz lets us replace xy by xz and
traverse B backwards. The new last vertex is y. This move keeps the matching
whenever xy is unprescribed.

The second hypothesis is a sufficient expansion condition on the attainable
endpoints at a fixed start. It may be stronger than necessary. Both hypotheses
are open obligations. The rotation, maximal extension and cycle closure are
proved below.
-/

namespace OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1_H2_R1

open SimpleGraph SimpleGraph.Walk
open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
open scoped Classical

private abbrev Vertex (d : ℕ) := Fin d → Bool

private def eligible {d : ℕ} (M : (hypercube d).Subgraph) : Prop :=
  M.IsMatching ∧ (∀ N : (hypercube d).Subgraph, N.IsMatching → M ≤ N → N ≤ M) ∧
  (¬ ∃ P : (hypercube d).Subgraph, P.IsPerfectMatching ∧ M ≤ P) ∧
  ¬ ∃ S : Finset (Fin d), S.card ≤ 3 ∧ ∀ x y, M.Adj x y → ∀ i, x i ≠ y i → i ∈ S

private def carries {d : ℕ} (M : (hypercube d).Subgraph)
    {r z : Vertex d} (p : (hypercube d).Walk r z) : Prop :=
  p.IsHamiltonian ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges

private def endsAt {d : ℕ} (M : (hypercube d).Subgraph) (r z : Vertex d) : Prop :=
  ∃ p : (hypercube d).Walk r z, carries M p

private lemma rotate {d : ℕ} {M : (hypercube d).Subgraph} {r x y z : Vertex d}
    (a : (hypercube d).Walk r x) (b : (hypercube d).Walk y z)
    (h : (hypercube d).Adj x y) (hp : carries M (a.append (.cons h b)))
    (hf : s(x,y) ∉ M.edgeSet) (hx : (hypercube d).Adj x z) :
    endsAt M r y := by
  refine ⟨a.append (.cons hx b.reverse), ?_, ?_⟩
  · intro v
    have hc := hp.1 v
    simp only [support_append, support_cons, List.tail_cons, support_reverse] at hc ⊢
    exact ((List.reverse_perm b.support).append_left a.support).count_eq v |>.trans hc
  · intro e he
    have hm := hp.2 e he
    simp only [edges_append, edges_cons, edges_reverse, List.mem_append,
      List.mem_cons, List.mem_reverse] at hm ⊢
    rcases hm with ha | eq | hb
    · exact Or.inl ha
    · exact (hf (eq ▸ he)).elim
    · exact Or.inr (Or.inr hb)

private lemma closePath {d : ℕ} (hd : 2 ≤ d) {r z : Vertex d}
    {p : (hypercube d).Walk r z} (hp : p.IsHamiltonian)
    (h : (hypercube d).Adj z r) : (cons h p).IsHamiltonianCycle := by
  have hall : p.support.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact List.count_pos_iff.mp (by rw [hp v]; decide)
  have hsize : 3 ≤ Fintype.card (Vertex d) := by
    simp only [Vertex, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
  have hlen : 3 ≤ (cons h p).length := by
    have hle := p.support.toFinset_card_le
    rw [hall, Finset.card_univ, length_support] at hle
    simpa only [length_cons] using hsize.trans hle
  refine ⟨isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, ?_⟩
  · simpa using hp.isPath
  · intro v
    simpa using hp v

/-- Find a spanning path with an uncovered start. The other endpoint is unrestricted. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, eligible M →
    ∃ r : Vertex d, r ∉ M.verts ∧ ∃ z, endsAt M r z

/-- Every nonempty family of attainable endpoints avoiding the neighbors of the
start has an outward pivot on at least one witnessing path. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, eligible M →
    ∀ r : Vertex d, r ∉ M.verts → ∀ S : Set (Vertex d), S.Nonempty →
    (∀ z ∈ S, endsAt M r z) → (∀ z ∈ S, ¬ (hypercube d).Adj z r) →
    ∃ z ∈ S, ∃ x y : Vertex d, ∃ (a : (hypercube d).Walk r x)
      (b : (hypercube d).Walk y z) (h : (hypercube d).Adj x y),
      carries M (a.append (.cons h b)) ∧ s(x,y) ∉ M.edgeSet ∧
      (hypercube d).Adj x z ∧ y ∉ S

theorem main : H1 → H2 →
    OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1.H2 := by
  intro seed escape d hd M hm hn hs
  let T := {N : (hypercube d).Subgraph | N.IsMatching ∧ M ≤ N}
  obtain ⟨N, ⟨hN, hMN⟩, hmax⟩ :=
    Set.Finite.exists_maximalFor id T (Set.toFinite T) ⟨M, hm, le_rfl⟩
  have hel : eligible N := by
    refine ⟨hN, ?_, ?_, ?_⟩
    · intro P hP hNP
      exact hmax ⟨hP, hMN.trans hNP⟩ hNP
    · rintro ⟨P, hP, hNP⟩
      exact hn ⟨P, hP, hMN.trans hNP⟩
    · rintro ⟨S, hS, hdir⟩
      exact hs ⟨S, hS, fun x y hxy => hdir x y (hMN.2 hxy)⟩
  obtain ⟨r, hr, z, hz⟩ := seed d hd N hel
  have hex : ∃ w, endsAt N r w ∧ (hypercube d).Adj w r := by
    by_contra hnone
    obtain ⟨w, _, x, y, a, b, h, hp, hf, hx, hy⟩ :=
      escape d hd N hel r hr {w | endsAt N r w} ⟨z, hz⟩ (fun _ hw => hw)
        (fun w hw hadj => hnone ⟨w, hw, hadj⟩)
    exact hy (rotate a b h hp hf hx)
  obtain ⟨w, ⟨p, hp, hcover⟩, hw⟩ := hex
  refine ⟨w, cons hw p, closePath hd hp hw, ?_⟩
  intro e he
  rw [edges_cons]
  exact List.mem_cons_of_mem _ (hcover e (Subgraph.edgeSet_mono hMN he))

end OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1_H2_R1

