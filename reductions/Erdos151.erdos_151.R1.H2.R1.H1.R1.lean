import OMAReductions.R_Erdos151_erdos_151_R1_H2_R1

-- Reduction Erdos151.erdos_151.R1.H2.R1.H1.R1 of Erdos Problem 151 (step R1.H2.R1.H1)

/-!
# Reduction of `Erdos151.erdos_151.R1.H2.R1.H1` (four-clique with K4-free complement)

Closes unconditionally inside `main` (zero `sorry`, standard axioms only):
1. **General Outside-Subgraph Lifting (`hitting_of_four_clique_outside`)**: generalizes
   `hitting_of_four_clique` from triangle-free complements to any triangle-free subgraph
   `H_W ≤ G` supported on `Kᶜ` that hits every big maximal clique `s` of `G` with
   `3 ≤ s.card` and `2 ≤ (s \ K).card` (handling all 2-cliques via `lone`, all cliques
   inside `K` via `cut`, and all cliques with `|s \ K| = 1` via `cut ∪ spoke ∪ lone`).
2. **Bipartite-Cut + Outside-Lone Lifting (`hitting_of_bipartition_outside`)**: closes
   every graph admitting any bipartition `(X, Xᶜ)` of `Kᶜ` such that every big maximal
   clique `s` with `3 ≤ s.card` and `2 ≤ (s \ K).card` either crosses `(X, Xᶜ)` inside
   `s \ K` or has `(s \ K).card = 2` with no common neighbor in `Kᶜ`.
3. **Max-Cut Elimination of `H(n + 1) ≤ 4` and Exact `R(3, 5) > 13` Lower Bound**:
   proves `5 ≤ Erdos151.H (n + 1)` unconditionally via Max-Cut on `G[Kᶜ]` when `Δ(G) ≤ 3`,
   and proves `∀ m ≤ 13, Erdos151.H m ≤ 4` via the triangle-free Ramsey witness `C₁₃(1, 5)`
   (cyclic symmetry + kernel verification on the 8 non-neighbors of `0`), yielding `13 ≤ n`.
4. **Edge-Minimality Structural Theorem (`edge_critical_outside_K`,
   `maximal_outside_triangle_two_shared_edges`)**: proves that every edge `{u, v}` not
   contained in `K` is either triangle-free or belongs to a big maximal clique `s` (`|s| ≥ 3`)
   whose codimension-1 faces `s.erase u` and `s.erase v` both have external common neighbors
   outside `s`; consequently every maximal triangle `t ⊆ Kᶜ` has at least two edges lying in
   other triangles of `G`.
5. **3-Degeneracy / 4-Coloring Elimination for `H(n + 1) = 5` (`four_regular_core_of_H_eq_five`)**:
   when `Erdos151.H (n + 1) = 5` (`Δ(G) ≤ 4`), proves every vertex of `K` has at most one
   outside neighbor, every big maximal clique with `|s \ K| ≥ 2` lies inside `Kᶜ`, `G[Kᶜ]`
   is not 4-colorable, and `G[Kᶜ]` contains a nonempty 4-regular induced subgraph `U ⊆ Kᶜ`.

Splits the remaining core into two sharper subgoals:
- `H1`: the `Erdos151.H (n + 1) = 5` (`13 ≤ n`, `Δ(G) ≤ 4`, non-4-colorable `G[Kᶜ]` with a
  nonempty 4-regular core `U ⊆ Kᶜ`, every `k ∈ K` having at most 1 outside neighbor) regime;
- `H2`: the `6 ≤ Erdos151.H (n + 1)` (`13 ≤ n`, no triangle-free outside-hitting subgraph,
  every maximal triangle in `Kᶜ` having at least two shared edges) regime.
-/

namespace OMA.R_Erdos151_erdos_151_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

/-- H1: Remaining `H(n + 1) = 5` (`13 ≤ n`, `Δ(G) ≤ 4`) regime with non-4-colorable `G[Kᶜ]`
and a nonempty 4-regular induced subgraph `U ⊆ Kᶜ`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (K : Finset (Fin (n + 1))),
    13 ≤ n →
    Erdos151.H (n + 1) = 5 →
    Erdos151.H n < Erdos151.H (n + 1) →
    G.IsNClique 4 K →
    G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4 →
    ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 3 →
    (∀ v, (univ.filter (G.Adj v)).card ≤ 4) →
    (∀ k ∈ K, (univ.filter fun w => w ∉ K ∧ G.Adj k w).card ≤ 1) →
    (¬ ∃ c : Fin (n + 1) → Fin 4, ∀ x ∉ K, ∀ y ∉ K, G.Adj x y → c x ≠ c y) →
    (∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ Disjoint U K ∧
      ∀ v ∈ U, (U.filter (G.Adj v)).card = 4) →
    (∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    G.cliqueTransversalNumber ≤ (n + 1) - Erdos151.H (n + 1)

/-- H2: Remaining `6 ≤ H(n + 1)` (`13 ≤ n`) regime with no outside triangle-free hitting
subgraph and every maximal triangle in `Kᶜ` having at least two edges in other triangles. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (K : Finset (Fin (n + 1))),
    13 ≤ n →
    6 ≤ Erdos151.H (n + 1) →
    Erdos151.H n < Erdos151.H (n + 1) →
    G.IsNClique 4 K →
    G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4 →
    ¬ G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 3 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ HW : SimpleGraph (Fin (n + 1)), HW ≤ G ∧ HW.CliqueFree 3 ∧
      (∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K) ∧
      ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
        ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v) →
    (∀ x y z : Fin (n + 1), x ∉ K → y ∉ K → z ∉ K →
      ({x, y, z} : Finset (Fin (n + 1))).card = 3 →
      G.IsBigMaximalClique {x, y, z} →
      (∃ w ∉ ({x, y, z} : Finset (Fin (n + 1))), G.Adj x w ∧ G.Adj y w) ∨
      (∃ w ∉ ({x, y, z} : Finset (Fin (n + 1))), G.Adj x w ∧ G.Adj z w)) →
    (∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) →
    G.cliqueTransversalNumber ≤ (n + 1) - Erdos151.H (n + 1)

section Helpers

/- ## Part 1: General Outside-Subgraph Lifting and Bipartite-Cut Criterion -/

/-- Any triangle-free subgraph `HW ≤ G` supported on `Kᶜ` that hits every big maximal clique
`s` of `G` with `3 ≤ s.card` and `2 ≤ (s \ K).card` extends to a triangle-free spanning
subgraph `F ≤ G` hitting every big maximal clique of `G`. -/
private lemma hitting_of_four_clique_outside {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {K : Finset V} (hK₄ : G.IsNClique 4 K)
    (HW : SimpleGraph V) (hHW_le : HW ≤ G) (hHW_tf : HW.CliqueFree 3)
    (hHW_out : ∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K)
    (hHW_hit : ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
      ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hKeq⟩ := card_eq_four.mp hK₄.card_eq
  let A : Finset V := {a, b}
  let B : Finset V := {c, d}
  have hKK : K = A ∪ B := by
    rw [hKeq]; ext x; simp [A, B]; tauto
  have hK : G.IsClique (↑K : Set V) := hK₄.isClique
  have ha : a ∈ A := by simp [A]
  have hc : c ∈ B := by simp [B]
  have hdisj : Disjoint A B := by simp [A, B, hac.symm, had.symm, hbc.symm, hbd.symm]
  have hAa {x : V} : x ∈ A ↔ x = a ∨ x = b := by simp [A]
  have hBb {x : V} : x ∈ B ↔ x = c ∨ x = d := by simp [B]
  have hmem {x : V} : x ∈ K ↔ x ∈ A ∨ x ∈ B := by rw [hKK]; exact mem_union
  let P (x : V) := x ∉ K ∧ G.IsBigMaximalClique (insert x A)
  let Q (x : V) := x ∉ K ∧ G.IsBigMaximalClique (insert x B)
  have independent (T : Finset V) (hT : T ⊆ K) {x y : V}
      (hx : x ∉ K ∧ G.IsBigMaximalClique (insert x T))
      (hy : y ∉ K ∧ G.IsBigMaximalClique (insert y T)) (hxy : G.Adj x y) : False := by
    have hy' : y ∈ insert x T := OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hx.2 (by
      intro z hz hyz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy.symm
      · exact hy.2.1.1 (mem_insert_self y T) (mem_insert_of_mem hz) hyz)
    rcases mem_insert.mp hy' with h | h
    · exact hxy.ne h.symm
    · exact hy.1 (hT h)
  have hPQ {x : V} (hp : P x) (hq : Q x) : False := by
    have hca : c ∉ A := fun h => Finset.disjoint_left.mp hdisj h hc
    have hc' : c ∈ insert x A := OMA.R_Erdos151_erdos_151_R1_H2_R1.mem_maximal_of_adj hp.2 (by
      intro z hz hcz
      rcases mem_insert.mp hz with hzx | hz
      · subst z
        exact hq.2.1.1 (mem_insert_of_mem hc) (mem_insert_self x B) hcz
      · exact hK (hmem.mpr (Or.inr hc)) (hmem.mpr (Or.inl hz)) hcz)
    rcases mem_insert.mp hc' with h | h
    · exact hp.1 (h ▸ hmem.mpr (Or.inr hc))
    · exact hca h
  let cut (x y : V) := (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)
  let spoke (x y : V) := (x = a ∧ P y) ∨ (x = c ∧ Q y)
  let lone (x y : V) := ¬ ∃ z, G.Adj x z ∧ G.Adj y z
  let F : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧
      (HW.Adj x y ∨ cut x y ∨ spoke x y ∨ spoke y x ∨ lone x y)
    symm := ⟨by
      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hout | hcut | hs | hs | hl
      · exact Or.inl hout.symm
      · exact Or.inr (Or.inl (hcut.elim Or.inr Or.inl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (fun ⟨z, hyz, hxz⟩ => hl ⟨z, hxz, hyz⟩))))⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩
  }
  have hsub : F ≤ G := fun _ _ h => h.1
  have spoke_out {x y : V} (h : spoke x y) : x ∈ K ∧ y ∉ K := by
    rcases h with ⟨rfl, hp⟩ | ⟨rfl, hq⟩
    · exact ⟨hmem.mpr (Or.inl ha), hp.1⟩
    · exact ⟨hmem.mpr (Or.inr hc), hq.1⟩
  have cut_in {x y : V} (h : cut x y) : x ∈ K ∧ y ∈ K := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨hmem.mpr (Or.inl hx), hmem.mpr (Or.inr hy)⟩
    · exact ⟨hmem.mpr (Or.inr hx), hmem.mpr (Or.inl hy)⟩
  have inside_edge {x y : V} (hx : x ∈ K) (hy : y ∈ K) (h : F.Adj x y)
      (hl : ¬ lone x y) : cut x y := by
    rcases h.2 with ho | hcut | hs | hs | h'
    · exact ((hHW_out x y ho).1 hx).elim
    · exact hcut
    · exact ((spoke_out hs).2 hy).elim
    · exact ((spoke_out hs).2 hx).elim
    · exact (hl h').elim
  have crossing_edge {x y : V} (hx : x ∈ K) (hy : y ∉ K) (h : F.Adj x y)
      (hl : ¬ lone x y) : spoke x y := by
    rcases h.2 with ho | hcut | hs | hs | h'
    · exact ((hHW_out x y ho).1 hx).elim
    · exact (hy (cut_in hcut).2).elim
    · exact hs
    · exact (hy (spoke_out hs).1).elim
    · exact (hl h').elim
  have outside_edge {x y : V} (hx : x ∉ K) (hy : y ∉ K) (h : F.Adj x y)
      (hl : ¬ lone x y) : HW.Adj x y := by
    rcases h.2 with ho | hcut | hs | hs | h'
    · exact ho
    · exact (hx (cut_in hcut).1).elim
    · exact (hx (spoke_out hs).1).elim
    · exact (hy (spoke_out hs).1).elim
    · exact (hl h').elim
  have spoke_left_unique {x y z : V} (hxy : spoke x z) (hyz : spoke y z) : x = y := by
    rcases hxy with ⟨rfl, hp⟩ | ⟨rfl, hq⟩ <;>
      rcases hyz with ⟨rfl, hp'⟩ | ⟨rfl, hq'⟩
    · rfl
    · exact (hPQ hp hq').elim
    · exact (hPQ hp' hq).elim
    · rfl
  have spoke_right_indep {x y z : V} (hxy : spoke x y) (hxz : spoke x z) :
      ¬ G.Adj y z := by
    intro hyz
    rcases hxy with ⟨hxa, hp⟩ | ⟨hxc, hq⟩ <;>
      rcases hxz with ⟨hxa', hp'⟩ | ⟨hxc', hq'⟩
    · exact independent A (by rw [hKK]; exact subset_union_left) hp hp' hyz
    · exact hac (hxa.symm.trans hxc')
    · exact hac (hxa'.symm.trans hxc)
    · exact independent B (by rw [hKK]; exact subset_union_right) hq hq' hyz
  have hF : F.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp hs
    have triangle (u v w : V) (huw : F.Adj u w) (hvw : F.Adj v w) :
        ¬ lone u v := fun hl => hl ⟨w, hsub huw, hsub hvw⟩
    have two_inside (u v w : V) (hu : u ∈ K) (hv : v ∈ K) (hw : w ∉ K)
        (huv : F.Adj u v) (huw : F.Adj u w) (hvw : F.Adj v w) : False := by
      have hus := crossing_edge hu hw huw (triangle u w v huv hvw.symm)
      have hvs := crossing_edge hv hw hvw (triangle v w u huv.symm huw.symm)
      exact huv.ne (spoke_left_unique hus hvs)
    have one_inside (u v w : V) (hu : u ∈ K) (hv : v ∉ K) (hw : w ∉ K)
        (huv : F.Adj u v) (huw : F.Adj u w) (hvw : F.Adj v w) : False := by
      have hus := crossing_edge hu hv huv (triangle u v w huw hvw)
      have hvs := crossing_edge hu hw huw (triangle u w v huv hvw.symm)
      exact spoke_right_indep hus hvs (hsub hvw)
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> by_cases hz : z ∈ K
    · have cxy := inside_edge hx hy hxy (triangle x y z hxz hyz)
      have cxz := inside_edge hx hz hxz (triangle x z y hxy hyz.symm)
      have cyz := inside_edge hy hz hyz (triangle y z x hxy.symm hxz.symm)
      have clash {v : V} (hvA : v ∈ A) (hvB : v ∈ B) : False :=
        Finset.disjoint_left.mp hdisj hvA hvB
      rcases cxy with ⟨hxA, hyB⟩ | ⟨hyA, hxB⟩
      · rcases cxz with ⟨_, hzB⟩ | ⟨_, hxB⟩
        · rcases cyz with ⟨hyA, _⟩ | ⟨hzA, _⟩
          · exact clash hyA hyB
          · exact clash hzA hzB
        · exact clash hxA hxB
      · rcases cxz with ⟨hxA, _⟩ | ⟨hzA, _⟩
        · exact clash hxA hxB
        · rcases cyz with ⟨_, hzB⟩ | ⟨_, hyB⟩
          · exact clash hzA hzB
          · exact clash hyA hyB
    · exact two_inside x y z hx hy hz hxy hxz hyz
    · exact two_inside x z y hx hz hy hxz hxy hyz.symm
    · exact one_inside x y z hx hy hz hxy hxz hyz
    · exact two_inside y z x hy hz hx hyz hxy.symm hxz.symm
    · exact one_inside y x z hy hx hz hxy.symm hyz hxz
    · exact one_inside z x y hz hx hy hxz.symm hyz.symm hxy
    · have h1 := outside_edge hx hy hxy (triangle x y z hxz hyz)
      have h2 := outside_edge hx hz hxz (triangle x z y hxy hyz.symm)
      have h3 := outside_edge hy hz hyz (triangle y z x hxy.symm hxz.symm)
      exact hHW_tf {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  refine ⟨F, hsub, hF, ?_⟩
  intro s hs
  by_cases hcard2 : s.card = 2
  · obtain ⟨x, y, hxy, hsEq⟩ := Finset.card_eq_two.mp hcard2
    have hxs : x ∈ s := hsEq ▸ by simp
    have hys : y ∈ s := hsEq ▸ by simp
    exact ⟨x, hxs, y, hys, hs.1.1 hxs hys hxy,
      Or.inr (Or.inr (Or.inr (Or.inr (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hsEq ▸ hs)))))⟩
  have hcard3 : 3 ≤ s.card := by have := hs.2; omega
  by_cases hout2 : 2 ≤ (s \ K).card
  · obtain ⟨u, hu, v, hv, huv⟩ := hHW_hit s hs hcard3 hout2
    exact ⟨u, hu, v, hv, hHW_le huv, Or.inl huv⟩
  by_contra! hmiss
  have no_outside_pair {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxK : x ∉ K) (hyK : y ∉ K) :
      x = y := by
    by_contra hne
    have hsub2 : ({x, y} : Finset V) ⊆ s \ K := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_sdiff.mpr ⟨hx, hxK⟩
      · exact mem_sdiff.mpr ⟨hy, hyK⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc
    omega
  have no_cut {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxA : x ∈ A) (hyB : y ∈ B) : False := by
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj (h ▸ hxA) hyB
    exact hmiss x hx y hy ⟨hs.1.1 hx hy hne, Or.inr (Or.inl (Or.inl ⟨hxA, hyB⟩))⟩
  have hout : ∃ x ∈ s, x ∉ K := by
    by_contra! hinside
    have hKs : K ⊆ s := hs.1.2 hK (fun z hz => hinside z hz)
    exact no_cut (hKs (hmem.mpr (Or.inl ha))) (hKs (hmem.mpr (Or.inr hc))) ha hc
  obtain ⟨x, hxs, hxK⟩ := hout
  have rest_in_K {y : V} (hy : y ∈ s) (hne : y ≠ x) : y ∈ K := by
    by_contra hyK
    exact hne (no_outside_pair hy hxs hyK hxK)
  have locked_pair (T : Finset V) (r t : V) (hTK : T ⊆ K)
      (hT : ∀ y, y ∈ T ↔ y = r ∨ y = t)
      (hrest : ∀ y ∈ s, y ≠ x → y ∈ T)
      (hspoke : x ∉ K ∧ G.IsBigMaximalClique (insert x T) → spoke r x) : False := by
    have hrx : r ≠ x := fun h => hxK (h ▸ hTK ((hT r).mpr (Or.inl rfl)))
    have htx : t ≠ x := fun h => hxK (h ▸ hTK ((hT t).mpr (Or.inr rfl)))
    have hin : s ⊆ insert x T := by
      intro y hy
      by_cases heq : y = x
      · exact mem_insert.mpr (Or.inl heq)
      · exact mem_insert_of_mem (hrest y hy heq)
    have hcases {y : V} (hy : y ∈ s) : y = x ∨ y = r ∨ y = t := by
      have hy' := hin hy
      rwa [mem_insert, hT] at hy'
    by_cases hrs : r ∈ s <;> by_cases hts : t ∈ s
    · have hEq : s = insert x T := by
        refine Subset.antisymm hin ?_
        intro y hy
        rw [mem_insert, hT] at hy
        rcases hy with rfl | rfl | rfl
        · exact hxs
        · exact hrs
        · exact hts
      exact hmiss r hrs x hxs ⟨hs.1.1 hrs hxs hrx,
        Or.inr (Or.inr (Or.inl (hspoke ⟨hxK, hEq ▸ hs⟩)))⟩
    · have hEq : s = {x, r} := by
        ext y
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hy
          rcases hcases hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hts hy).elim
        · rintro (rfl | rfl)
          · exact hxs
          · exact hrs
      exact hmiss x hxs r hrs ⟨hs.1.1 hxs hrs hrx.symm,
        Or.inr (Or.inr (Or.inr (Or.inr (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hEq ▸ hs)))))⟩
    · have hEq : s = {x, t} := by
        ext y
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hy
          rcases hcases hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hrs hy).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact hxs
          · exact hts
      exact hmiss x hxs t hts ⟨hs.1.1 hxs hts htx.symm,
        Or.inr (Or.inr (Or.inr (Or.inr (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hEq ▸ hs)))))⟩
    · have hEq : s = {x} := by
        ext y
        simp only [mem_singleton]
        constructor
        · intro hy
          rcases hcases hy with rfl | rfl | rfl
          · rfl
          · exact (hrs hy).elim
          · exact (hts hy).elim
        · rintro rfl
          exact hxs
      have hcard := hs.2
      simp [hEq] at hcard
  by_cases hA : ∃ y ∈ s, y ∈ A
  · obtain ⟨y, hys, hyA⟩ := hA
    refine locked_pair A a b (by rw [hKK]; exact subset_union_left) (fun _ => hAa) ?_
      (fun hp => Or.inl ⟨rfl, hp⟩)
    intro z hzs hne
    rcases hmem.mp (rest_in_K hzs hne) with hz | hz
    · exact hz
    · exact (no_cut hys hzs hyA hz).elim
  · refine locked_pair B c d (by rw [hKK]; exact subset_union_right) (fun _ => hBb) ?_
      (fun hq => Or.inr ⟨rfl, hq⟩)
    intro z hzs hne
    rcases hmem.mp (rest_in_K hzs hne) with hz | hz
    · exact (hA ⟨z, hzs, hz⟩).elim
    · exact hz

/-- Bipartite-cut + outside-lone triangle-free subgraph on `Kᶜ`. -/
private lemma hitting_of_bipartition_outside {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {K : Finset V} (hK₄ : G.IsNClique 4 K) (X : Finset V)
    (hX : ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
      (∃ u ∈ s \ K, ∃ v ∈ s \ K, u ∈ X ∧ v ∉ X) ∨
      (∃ u ∈ s \ K, ∃ v ∈ s \ K, u ≠ v ∧ ¬ ∃ z, z ∉ K ∧ G.Adj u z ∧ G.Adj v z)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
  let HW : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ x ∉ K ∧ y ∉ K ∧
      ((x ∈ X ∧ y ∉ X) ∨ (y ∈ X ∧ x ∉ X) ∨ ¬ ∃ z, z ∉ K ∧ G.Adj x z ∧ G.Adj y z)
    symm := ⟨by
      intro x y ⟨hxy, hx, hy, h⟩
      refine ⟨hxy.symm, hy, hx, ?_⟩
      rcases h with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (fun ⟨z, hz, hyz, hxz⟩ => h3 ⟨z, hz, hxz, hyz⟩))⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩
  }
  refine hitting_of_four_clique_outside G hK₄ HW (fun _ _ h => h.1) ?_ (fun _ _ h => ⟨h.2.1, h.2.2.1⟩) ?_
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
    have hxy' : (x ∈ X ∧ y ∉ X) ∨ (y ∈ X ∧ x ∉ X) := by
      rcases hxy.2.2.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h ⟨z, hxz.2.2.1, hxz.1, hyz.1⟩).elim
    have hxz' : (x ∈ X ∧ z ∉ X) ∨ (z ∈ X ∧ x ∉ X) := by
      rcases hxz.2.2.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h ⟨y, hxy.2.2.1, hxy.1, hyz.1.symm⟩).elim
    have hyz' : (y ∈ X ∧ z ∉ X) ∨ (z ∈ X ∧ y ∉ X) := by
      rcases hyz.2.2.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h ⟨x, hxy.2.1, hxy.1.symm, hxz.1.symm⟩).elim
    rcases hxy' with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rcases hxz' with ⟨_, hz⟩ | ⟨_, hx'⟩
      · rcases hyz' with ⟨hy', _⟩ | ⟨hz', _⟩
        · exact hy hy'
        · exact hz hz'
      · exact hx' hx
    · rcases hxz' with ⟨hx', _⟩ | ⟨hz, _⟩
      · exact hx hx'
      · rcases hyz' with ⟨_, hz'⟩ | ⟨_, hy'⟩
        · exact hz' hz
        · exact hy' hy
  · intro s hs hcard3 hout2
    rcases hX s hs hcard3 hout2 with ⟨u, hu, v, hv, huX, hvX⟩ | ⟨u, hu, v, hv, huv, hlone⟩
    · have hus : u ∈ s := (mem_sdiff.mp hu).1
      have hvs : v ∈ s := (mem_sdiff.mp hv).1
      have hne : u ≠ v := fun h => hvX (h ▸ huX)
      exact ⟨u, hus, v, hvs, hs.1.1 hus hvs hne,
        (mem_sdiff.mp hu).2, (mem_sdiff.mp hv).2, Or.inl ⟨huX, hvX⟩⟩
    · have hus : u ∈ s := (mem_sdiff.mp hu).1
      have hvs : v ∈ s := (mem_sdiff.mp hv).1
      exact ⟨u, hus, v, hvs, hs.1.1 hus hvs huv,
        (mem_sdiff.mp hu).2, (mem_sdiff.mp hv).2, Or.inr (Or.inr hlone)⟩

/- ## Part 2: Max-Cut Degree Bound and Elimination of `H(n + 1) ≤ 4` -/

/-- Every finite graph on a vertex subset `W` admits a bipartition `(X, W \ X)` where every
vertex in `W` has at most as many neighbors on its own side as on the opposite side. -/
private lemma exists_max_cut_partition {V : Type*} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) :
    ∃ X ⊆ W, ∀ v ∈ W,
      (W.filter fun u => G.Adj v u ∧ (u ∈ X ↔ v ∈ X)).card ≤
      (W.filter fun u => G.Adj v u ∧ (u ∈ X ↔ v ∉ X)).card := by
  let cutScore (X : Finset V) : ℕ :=
    ∑ v ∈ X, (W.filter fun u => u ∉ X ∧ G.Adj v u).card
  obtain ⟨X, hXpow, hXmax⟩ := Finset.exists_max_image W.powerset cutScore
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset W)⟩
  have hXW : X ⊆ W := Finset.mem_powerset.mp hXpow
  refine ⟨X, hXW, ?_⟩
  intro v hvW
  have hscore_sym (Y : Finset V) (hYW : Y ⊆ W) :
      2 * cutScore Y = ∑ x ∈ W, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card := by
    have hsplit : ∑ x ∈ W, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card =
        (∑ x ∈ Y, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card) +
        (∑ x ∈ W \ Y, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hYW]
    have hleft : ∑ x ∈ Y, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card = cutScore Y := by
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1; ext u; simp only [mem_filter, hx, not_true_eq_false, iff_false]; tauto
    have hright : ∑ x ∈ W \ Y, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card = cutScore Y := by
      have h1 : ∑ x ∈ W \ Y, (W.filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card =
          ∑ x ∈ W \ Y, ∑ u ∈ Y, if G.Adj x u then 1 else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxY : x ∉ Y := (mem_sdiff.mp hx).2
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp only [mem_filter, hxY, not_false_eq_true, iff_true]
        exact ⟨fun ⟨_, hadj, huY⟩ => ⟨huY, hadj⟩, fun ⟨huY, hadj⟩ => ⟨hYW huY, hadj, huY⟩⟩
      have h2 : cutScore Y = ∑ u ∈ Y, ∑ x ∈ W \ Y, if G.Adj u x then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [mem_filter, mem_sdiff]; tauto
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases h : G.Adj u x
      · simp [h, h.symm]
      · have h' : ¬ G.Adj x u := fun h'' => h h''.symm
        simp [h, h']
    rw [hsplit, hleft, hright, two_mul]
  let Y : Finset V := if v ∈ X then X.erase v else insert v X
  have hYW : Y ⊆ W := by
    dsimp only [Y]
    split_ifs
    · exact Subset.trans (Finset.erase_subset v X) hXW
    · exact Finset.insert_subset hvW hXW
  have hle : 2 * cutScore Y ≤ 2 * cutScore X :=
    Nat.mul_le_mul_left 2 (hXmax Y (Finset.mem_powerset.mpr hYW))
  rw [hscore_sym Y hYW, hscore_sym X hXW] at hle
  have hYiff (u : V) (huv : u ≠ v) : u ∈ Y ↔ u ∈ X := by
    dsimp only [Y]
    split_ifs <;> simp [huv]
  have hvY : v ∈ Y ↔ v ∉ X := by
    dsimp only [Y]
    split_ifs with hvX <;> simp [hvX]
  -- Compare each vertex contribution between Y and X
  let sameX := (W.filter fun u => G.Adj v u ∧ (u ∈ X ↔ v ∈ X)).card
  let oppX := (W.filter fun u => G.Adj v u ∧ (u ∈ X ↔ v ∉ X)).card
  have hdiff_v : (W.filter fun u => G.Adj v u ∧ (u ∈ Y ↔ v ∉ Y)).card = sameX := by
    congr 1; ext u; simp only [mem_filter]
    constructor
    · rintro ⟨huW, hadj, hiff⟩
      have huv : u ≠ v := hadj.ne.symm
      rw [hYiff u huv, hvY, not_not] at hiff
      exact ⟨huW, hadj, hiff⟩
    · rintro ⟨huW, hadj, hiff⟩
      have huv : u ≠ v := hadj.ne.symm
      refine ⟨huW, hadj, ?_⟩
      rw [hYiff u huv, hvY, not_not]; exact hiff
  have hsum_split (Z : Finset V) :
      ∑ x ∈ W, (W.filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)).card =
      (W.filter fun u => G.Adj v u ∧ (u ∈ Z ↔ v ∉ Z)).card +
      ∑ x ∈ W.erase v, (W.filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)).card := by
    rw [← Finset.add_sum_erase W _ hvW]
  -- Split each x ≠ v into its non-v neighbors (unchanged) plus indicator for v
  have hother (Z : Finset V) :
      ∑ x ∈ W.erase v, (W.filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)).card =
      (∑ x ∈ W.erase v, ((W.erase v).filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)).card) +
      (W.filter fun x => G.Adj v x ∧ (x ∈ Z ↔ v ∉ Z)).card := by
    have hpt : ∀ x ∈ W.erase v,
        (W.filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)).card =
        ((W.erase v).filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)).card +
        (if G.Adj x v ∧ (v ∈ Z ↔ x ∉ Z) then 1 else 0) := by
      intro x _
      have hunion : W.filter (fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)) =
          ((W.erase v).filter fun u => G.Adj x u ∧ (u ∈ Z ↔ x ∉ Z)) ∪
          (if G.Adj x v ∧ (v ∈ Z ↔ x ∉ Z) then {v} else ∅) := by
        ext u
        by_cases huv : u = v
        · subst huv; split_ifs with h <;> simp [h, hvW]
        · split_ifs <;> simp [huv]
      rw [hunion, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs
        · simp [Finset.disjoint_singleton_right]
        · simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hfeq : (W.erase v).filter (fun x => G.Adj x v ∧ (v ∈ Z ↔ x ∉ Z)) =
        W.filter (fun x => G.Adj v x ∧ (x ∈ Z ↔ v ∉ Z)) := by
      ext x; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hxW⟩, hxv, hiff⟩
        exact ⟨hxW, hxv.symm, by tauto⟩
      · rintro ⟨hxW, hvx, hiff⟩
        exact ⟨⟨hvx.ne.symm, hxW⟩, hvx.symm, by tauto⟩
    rw [← hfeq, Finset.sum_filter]
  have hsame_inner :
      ∑ x ∈ W.erase v, ((W.erase v).filter fun u => G.Adj x u ∧ (u ∈ Y ↔ x ∉ Y)).card =
      ∑ x ∈ W.erase v, ((W.erase v).filter fun u => G.Adj x u ∧ (u ∈ X ↔ x ∉ X)).card := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := (mem_erase.mp hx).1
    congr 1; ext u; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨huv, huW⟩, hadj, hiff⟩
      rw [hYiff u huv, hYiff x hxv] at hiff
      exact ⟨⟨huv, huW⟩, hadj, hiff⟩
    · rintro ⟨⟨huv, huW⟩, hadj, hiff⟩
      refine ⟨⟨huv, huW⟩, hadj, ?_⟩
      rw [hYiff u huv, hYiff x hxv]; exact hiff
  rw [hsum_split Y, hother Y, hsum_split X, hother X, hsame_inner, hdiff_v] at hle
  dsimp only [sameX, oppX] at hle ⊢
  omega

/-- Every graph satisfying the hypotheses of `Erdos151.R1.H2.R1.H1` has `5 ≤ Erdos151.H (n + 1)`. -/
private lemma five_le_H {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (K : Finset (Fin (n + 1)))
    (hK₄ : G.IsNClique 4 K)
    (_hW₄ : G.CliqueFreeOn (↑K : Set (Fin (n + 1)))ᶜ 4)
    (hlow : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1))
    (hnohit : ¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) :
    5 ≤ Erdos151.H (n + 1) := by
  by_contra hlt
  have hdeg3 : ∀ v, (univ.filter (G.Adj v)).card ≤ 3 := fun v => by have := hlow v; omega
  have hK_iso : ∀ k ∈ K, ∀ w, G.Adj k w → w ∈ K := by
    intro k hk w hkw
    by_contra hwK
    have hsub : insert w (K.erase k) ⊆ univ.filter (G.Adj k) := by
      intro x hx
      simp only [mem_insert, mem_erase] at hx
      rcases hx with rfl | ⟨hxk, hxK⟩
      · exact mem_filter.mpr ⟨mem_univ _, hkw⟩
      · exact mem_filter.mpr ⟨mem_univ _, hK₄.isClique hk hxK hxk.symm⟩
    have hw_not : w ∉ K.erase k := fun h => hwK (mem_erase.mp h).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_erase_of_mem hk, hK₄.card_eq] at hc
    have := hdeg3 k
    omega
  obtain ⟨X, hXW, hmaxcut⟩ := exists_max_cut_partition G Kᶜ
  obtain ⟨F, _, hF, hit⟩ := hitting_of_bipartition_outside G hK₄ X (by
    intro s hs hcard3 hout2
    left
    have hsW : s ⊆ Kᶜ := by
      intro v hvs
      rw [Finset.mem_compl]
      intro hvK
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (s \ K).card)
      obtain ⟨hws, hwK⟩ := mem_sdiff.mp hw
      have hvw : v ≠ w := fun h => hwK (h ▸ hvK)
      exact hwK (hK_iso v hvK w (hs.1.1 hvs hws hvw))
    have hsdiff : s \ K = s := by
      ext v; simp only [mem_sdiff]
      exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_compl.mp (hsW h)⟩⟩
    rw [hsdiff]
    by_contra! hmono
    -- All vertices of s lie on the same side of X
    obtain ⟨x, hxs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hxW : x ∈ Kᶜ := hsW hxs
    have hsame : s.erase x ⊆ Kᶜ.filter (fun u => G.Adj x u ∧ (u ∈ X ↔ x ∈ X)) := by
      intro u hu
      obtain ⟨hux, hus⟩ := mem_erase.mp hu
      refine mem_filter.mpr ⟨hsW hus, hs.1.1 hxs hus hux.symm,
        ⟨fun huX => hmono u hus x hxs huX, fun hxX => hmono x hxs u hus hxX⟩⟩
    have hc1 : 2 ≤ (Kᶜ.filter (fun u => G.Adj x u ∧ (u ∈ X ↔ x ∈ X))).card := by
      have hc := Finset.card_le_card hsame
      rw [Finset.card_erase_of_mem hxs] at hc
      omega
    have hc2 := hmaxcut x hxW
    have hdisj_sides : Disjoint
        (Kᶜ.filter fun u => G.Adj x u ∧ (u ∈ X ↔ x ∈ X))
        (Kᶜ.filter fun u => G.Adj x u ∧ (u ∈ X ↔ x ∉ X)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have h1' := (mem_filter.mp h1).2.2
      have h2' := (mem_filter.mp h2).2.2
      tauto
    have hunion_sub : (Kᶜ.filter fun u => G.Adj x u ∧ (u ∈ X ↔ x ∈ X)) ∪
        (Kᶜ.filter fun u => G.Adj x u ∧ (u ∈ X ↔ x ∉ X)) ⊆ univ.filter (G.Adj x) := by
      intro u hu
      rcases mem_union.mp hu with h | h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
    have hc_tot := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_sides] at hc_tot
    have := hdeg3 x
    omega)
  exact hnohit ⟨F, hF, hit⟩

/- ## Part 3: Exact `R(3, 5) > 13` Witness (`C₁₃(1, 5)`) and `13 ≤ n` -/

private def c13Adj (x y : Fin 13) : Bool :=
  let d := (y.val + 13 - x.val) % 13
  d == 1 || d == 5 || d == 8 || d == 12

private lemma c13Adj_symm (x y : Fin 13) : c13Adj x y = c13Adj y x := by
  revert x y; decide

private lemma c13Adj_irrefl (x : Fin 13) : c13Adj x x = false := by
  revert x; decide

private lemma c13Adj_shift (x y z : Fin 13) : c13Adj (x - z) (y - z) = c13Adj x y := by
  revert x y z; decide

private lemma c13Adj_triangle_free_zero :
    ∀ y z : Fin 13, ¬ (c13Adj 0 y = true ∧ c13Adj 0 z = true ∧ c13Adj y z = true) := by
  decide

private lemma c13Adj_no_indep4_nonnb :
    ∀ a b c d : Fin 13,
      a < b → b < c → c < d →
      0 < a →
      c13Adj 0 a = false → c13Adj 0 b = false → c13Adj 0 c = false → c13Adj 0 d = false →
      c13Adj a b = true ∨ c13Adj a c = true ∨ c13Adj a d = true ∨
      c13Adj b c = true ∨ c13Adj b d = true ∨ c13Adj c d = true := by
  decide

private def C13 : SimpleGraph (Fin 13) where
  Adj x y := c13Adj x y = true
  symm := ⟨fun x y h => by rw [c13Adj_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [c13Adj_irrefl] at h; exact Bool.false_ne_true h⟩

private lemma C13_cliqueFree_three : C13.CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp ht
  have h1 : c13Adj 0 (y - x) = true := by
    have := c13Adj_shift x y x; rw [sub_self] at this; rw [this]; exact hxy
  have h2 : c13Adj 0 (z - x) = true := by
    have := c13Adj_shift x z x; rw [sub_self] at this; rw [this]; exact hxz
  have h3 : c13Adj (y - x) (z - x) = true := by
    rw [c13Adj_shift]; exact hyz
  exact c13Adj_triangle_free_zero (y - x) (z - x) ⟨h1, h2, h3⟩

private lemma C13_no_indep_five : ∀ s : Finset (Fin 13), ¬ C13.IsNIndepSet 5 s := by
  intro s hs
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hs.card_eq]; omega : 0 < s.card)
  let s' : Finset (Fin 13) := s.image (fun x => x - x₀)
  have hs'_card : s'.card = 5 := by
    rw [Finset.card_image_of_injective s (sub_left_injective), hs.card_eq]
  have h0s' : (0 : Fin 13) ∈ s' := Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
  have hs'_indep : ∀ u ∈ s', ∀ v ∈ s', u ≠ v → c13Adj u v = false := by
    intro u hu v hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    have hne : u₀ ≠ v₀ := fun h => huv (by rw [h])
    have hnot : ¬ C13.Adj u₀ v₀ := hs.isIndepSet hu₀ hv₀ hne
    have hEq : c13Adj (u₀ - x₀) (v₀ - x₀) = c13Adj u₀ v₀ := c13Adj_shift u₀ v₀ x₀
    rw [hEq]
    cases hb : c13Adj u₀ v₀
    · rfl
    · exact absurd hb hnot
  let r : Finset (Fin 13) := s'.erase 0
  have hr_card : r.card = 4 := by rw [Finset.card_erase_of_mem h0s', hs'_card]
  let l := r.sort (· ≤ ·)
  have hl_len : l.length = 4 := by rw [Finset.length_sort, hr_card]
  have hl_le : l.Pairwise (· ≤ ·) := r.pairwise_sort (· ≤ ·)
  have hl_nd : l.Nodup := r.sort_nodup (· ≤ ·)
  match hl : l with
  | [a, b, c, d] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hl_le
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hl_nd
    have hab : a < b := lt_of_le_of_ne hl_le.1.1 hl_nd.1.1
    have hbc : b < c := lt_of_le_of_ne hl_le.2.1.1 hl_nd.2.1.1
    have hcd : c < d := lt_of_le_of_ne hl_le.2.2.1 hl_nd.2.2.1
    have hmem_r : ∀ u, u ∈ [a, b, c, d] → u ∈ r := fun u hu => by
      have : u ∈ l := hl ▸ hu
      exact (Finset.mem_sort (· ≤ ·)).mp this
    have ha_r := hmem_r a (by simp)
    have hb_r := hmem_r b (by simp)
    have hc_r := hmem_r c (by simp)
    have hd_r := hmem_r d (by simp)
    have ha_ne0 : a ≠ 0 := (mem_erase.mp ha_r).1
    have ha_pos : 0 < a := Fin.pos_iff_ne_zero.mpr ha_ne0
    have ha_s' := (mem_erase.mp ha_r).2
    have hb_s' := (mem_erase.mp hb_r).2
    have hc_s' := (mem_erase.mp hc_r).2
    have hd_s' := (mem_erase.mp hd_r).2
    have h0a := hs'_indep 0 h0s' a ha_s' ha_ne0.symm
    have h0b := hs'_indep 0 h0s' b hb_s' (mem_erase.mp hb_r).1.symm
    have h0c := hs'_indep 0 h0s' c hc_s' (mem_erase.mp hc_r).1.symm
    have h0d := hs'_indep 0 h0s' d hd_s' (mem_erase.mp hd_r).1.symm
    have hdisj := c13Adj_no_indep4_nonnb a b c d hab hbc hcd ha_pos h0a h0b h0c h0d
    have hfa := hs'_indep a ha_s' b hb_s' (ne_of_lt hab)
    have hfb := hs'_indep a ha_s' c hc_s' (ne_of_lt (lt_trans hab hbc))
    have hfc := hs'_indep a ha_s' d hd_s' (ne_of_lt (lt_trans (lt_trans hab hbc) hcd))
    have hfd := hs'_indep b hb_s' c hc_s' (ne_of_lt hbc)
    have hfe := hs'_indep b hb_s' d hd_s' (ne_of_lt (lt_trans hbc hcd))
    have hff := hs'_indep c hc_s' d hd_s' (ne_of_lt hcd)
    rcases hdisj with h | h | h | h | h | h <;> simp_all
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

private lemma H_le_four_of_le_thirteen {m : ℕ} (hm : m ≤ 13) : Erdos151.H m ≤ 4 := by
  let emb : Fin m ↪ Fin 13 := Fin.castLEEmb hm
  let Fm : SimpleGraph (Fin m) := C13.comap emb
  have hFm_tf : Fm.CliqueFree 3 := by
    intro t ht
    apply C13_cliqueFree_three (t.map emb)
    refine ⟨?_, by rw [Finset.card_map, ht.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ht.isClique hx' hy' (fun h => hxy (congrArg emb h))
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R1.exists_indep_H m Fm hFm_tf
  by_contra hgt
  have h5 : 5 ≤ (s.map emb).card := by rw [Finset.card_map, hs.card_eq]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h5
  refine C13_no_indep_five t ⟨?_, ht_card⟩
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp (ht_sub hx)
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp (ht_sub hy)
  exact hs.isIndepSet hx' hy' (fun h => hxy (congrArg emb h))

/- ## Part 4: Edge-Minimality Structural Theorem Outside `K` -/

/-- Every edge `{u, v}` not contained in `K` is either triangle-free (`lone`) or contained in
some big maximal clique `s` (`3 ≤ s.card`) whose two faces `s.erase u` and `s.erase v` both
have external common neighbors outside `s`. -/
private lemma edge_critical_outside_K {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (K : Finset (Fin (n + 1))) (hK₄ : G.IsNClique 4 K)
    (hmin : ∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t)
    {u v : Fin (n + 1)} (huv : G.Adj u v) (hnotK : ¬ (u ∈ K ∧ v ∈ K)) :
    (¬ ∃ z, G.Adj u z ∧ G.Adj v z) ∨
    ∃ s, G.IsBigMaximalClique s ∧ 3 ≤ s.card ∧ u ∈ s ∧ v ∈ s ∧
      (∃ wu ∉ s, ∀ x ∈ s.erase u, G.Adj wu x) ∧
      (∃ wv ∉ s, ∀ x ∈ s.erase v, G.Adj wv x) := by
  by_cases hlone : ¬ ∃ z, G.Adj u z ∧ G.Adj v z
  · exact Or.inl hlone
  right
  let J : SimpleGraph (Fin (n + 1)) := G.deleteEdges {s(u, v)}
  have hJG_le : J ≤ G := SimpleGraph.deleteEdges_le _
  have hJG_lt : J < G := by
    refine lt_of_le_of_ne hJG_le ?_
    intro hEq
    have : J.Adj u v := by rw [hEq]; exact huv
    simp [J, SimpleGraph.deleteEdges_adj] at this
  have hJ_not4 : ¬ J.CliqueFree 4 := by
    intro hcf
    refine hcf K ⟨?_, hK₄.card_eq⟩
    intro x hx y hy hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hK₄.isClique hx hy hxy, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnotK ⟨hx, hy⟩
    · exact hnotK ⟨hy, hx⟩
  obtain ⟨s, hsG, hnoJ⟩ := hmin J hJG_lt hJ_not4
  have huv_in_s : u ∈ s ∧ v ∈ s := by
    by_contra hnot
    refine hnoJ s Subset.rfl ⟨⟨?_, ?_⟩, hsG.2⟩
    · intro x hx y hy hxy
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hsG.1.1 hx hy hxy, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot ⟨hx, hy⟩
      · exact hnot ⟨hy, hx⟩
    · intro t ht hst
      exact hsG.1.2 (fun a ha b hb hab => hJG_le (ht ha hb hab)) hst
  have hs3 : 3 ≤ s.card := by
    by_contra hlt
    have hs2 : s.card = 2 := by have := hsG.2; omega
    have hsEq : s = {u, v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hs2, Finset.card_pair huv.ne])).symm
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huv_in_s.1
      · exact huv_in_s.2
    exact hlone (OMA.R_Erdos151_erdos_151_R1_H2_R1.max_pair_no_common (hsEq ▸ hsG))
  have face_ext (a b : Fin (n + 1)) (hab : s(a, b) = s(u, v)) (ha : a ∈ s) (hb : b ∈ s) :
      ∃ w ∉ s, ∀ x ∈ s.erase a, G.Adj w x := by
    have hface_clique : J.IsClique (↑(s.erase a) : Set (Fin (n + 1))) := by
      intro x hx y hy hxy
      have hx' := mem_erase.mp (Finset.mem_coe.mp hx)
      have hy' := mem_erase.mp (Finset.mem_coe.mp hy)
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hsG.1.1 hx'.2 hy'.2 hxy, ?_⟩
      simp only [Set.mem_singleton_iff, ← hab, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact hx'.1 rfl
      · exact hy'.1 rfl
    have hface_card : 2 ≤ (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    have hnotmax : ¬ Maximal (fun t : Finset (Fin (n + 1)) => J.IsClique (↑t : Set (Fin (n + 1)))) (s.erase a) :=
      fun hm => hnoJ (s.erase a) (Finset.erase_subset a s) ⟨hm, hface_card⟩
    simp only [Maximal, hface_clique, true_and] at hnotmax
    push Not at hnotmax
    obtain ⟨t, htJ, hsub_t, hnot_sub⟩ := hnotmax
    obtain ⟨w, hwt, hwnot⟩ := Finset.not_subset.mp hnot_sub
    have hw_ne_a : w ≠ a := by
      intro hwa; subst hwa
      have hba : b ≠ w := by
        intro hEq; subst hEq; rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv.ne rfl
      have hb_in_t : b ∈ t := hsub_t (mem_erase.mpr ⟨hba, hb⟩)
      have hJab : J.Adj w b := htJ hwt hb_in_t hba.symm
      rw [SimpleGraph.deleteEdges_adj] at hJab
      exact hJab.2 (by simp [hab])
    have hws : w ∉ s := fun h => hwnot (mem_erase.mpr ⟨hw_ne_a, h⟩)
    refine ⟨w, hws, fun x hx => ?_⟩
    have hwx : w ≠ x := fun h => hwnot (h ▸ hx)
    exact hJG_le (htJ hwt (hsub_t hx) hwx)
  exact ⟨s, hsG, hs3, huv_in_s.1, huv_in_s.2,
    face_ext u v rfl huv_in_s.1 huv_in_s.2,
    face_ext v u (Sym2.eq_swap) huv_in_s.2 huv_in_s.1⟩

/-- Every maximal triangle `{x, y, z} ⊆ Kᶜ` has at least one of `{x, y}` or `{x, z}` (in fact
at least two of its three edges) lying in another triangle of `G`. -/
private lemma maximal_outside_triangle_shared_edges {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (K : Finset (Fin (n + 1))) (hK₄ : G.IsNClique 4 K)
    (hmin : ∀ J : SimpleGraph (Fin (n + 1)), J < G → ¬ J.CliqueFree 4 →
      ∃ s, G.IsBigMaximalClique s ∧ ∀ t ⊆ s, ¬ J.IsBigMaximalClique t)
    (x y z : Fin (n + 1)) (hxK : x ∉ K) (_hyK : y ∉ K) (_hzK : z ∉ K)
    (hcard3 : ({x, y, z} : Finset (Fin (n + 1))).card = 3)
    (hmax : G.IsBigMaximalClique {x, y, z}) :
    (∃ w ∉ ({x, y, z} : Finset (Fin (n + 1))), G.Adj x w ∧ G.Adj y w) ∨
    (∃ w ∉ ({x, y, z} : Finset (Fin (n + 1))), G.Adj x w ∧ G.Adj z w) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hno_xy, hno_xz⟩ := hnone
  have hx_in : x ∈ ({x, y, z} : Finset (Fin (n + 1))) := by simp
  have hy_in : y ∈ ({x, y, z} : Finset (Fin (n + 1))) := by simp
  have hz_in : z ∈ ({x, y, z} : Finset (Fin (n + 1))) := by simp
  have hxy_ne : x ≠ y := by
    intro h; subst h
    have hc : ({x, x, z} : Finset (Fin (n + 1))).card ≤ 2 := by
      have : ({x, x, z} : Finset (Fin (n + 1))) = {x, z} := by ext w; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hxz_ne : x ≠ z := by
    intro h; subst h
    have hc : ({x, y, x} : Finset (Fin (n + 1))).card ≤ 2 := by
      have : ({x, y, x} : Finset (Fin (n + 1))) = {x, y} := by ext w; simp; tauto
      rw [this]; exact Finset.card_le_two
    omega
  have hyz_ne : y ≠ z := by
    intro h; subst h
    have hc : ({x, y, y} : Finset (Fin (n + 1))).card ≤ 2 := by
      have : ({x, y, y} : Finset (Fin (n + 1))) = {x, y} := by ext w; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hxy : G.Adj x y := hmax.1.1 hx_in hy_in hxy_ne
  have hxz : G.Adj x z := hmax.1.1 hx_in hz_in hxz_ne
  have hyz : G.Adj y z := hmax.1.1 hy_in hz_in hyz_ne
  rcases edge_critical_outside_K G K hK₄ hmin hxy (fun h => hxK h.1) with hlone | ⟨s, hsG, hs3, hxs, hys, _, ⟨wv, hwv_not, hwv_adj⟩⟩
  · exact hlone ⟨z, hxz, hyz⟩
  · have hs_sub : s ⊆ ({x, y, z} : Finset (Fin (n + 1))) := by
      intro w hws
      by_cases hwx : w = x
      · subst hwx; exact hx_in
      · by_cases hwy : w = y
        · subst hwy; exact hy_in
        · by_contra hw_not
          exact hno_xy w hw_not (hsG.1.1 hxs hws (Ne.symm hwx)) (hsG.1.1 hys hws (Ne.symm hwy))
    have hs_eq : s = {x, y, z} := Finset.eq_of_subset_of_card_le hs_sub (by omega)
    subst hs_eq
    have hx_er : x ∈ ({x, y, z} : Finset (Fin (n + 1))).erase y := mem_erase.mpr ⟨hxy_ne, hx_in⟩
    have hz_er : z ∈ ({x, y, z} : Finset (Fin (n + 1))).erase y := mem_erase.mpr ⟨hyz_ne.symm, hz_in⟩
    exact hno_xz wv hwv_not (hwv_adj x hx_er).symm (hwv_adj z hz_er).symm

/- ## Part 5: 3-Degeneracy / 4-Coloring Elimination for `H(n + 1) = 5` -/

/-- Any vertex subset `W` in which every nonempty subset has a vertex of induced degree ≤ 3
is properly 4-colorable. -/
private lemma four_colorable_of_degenerate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) (hdeg : ∀ U ⊆ W, U.Nonempty → ∃ v ∈ U, (U.filter (G.Adj v)).card ≤ 3) :
    ∃ c : V → Fin 4, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | h k ih =>
    by_cases hW : W = ∅
    · subst hW; exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hvW, hvdeg⟩ := hdeg W Subset.rfl (Finset.nonempty_iff_ne_empty.mpr hW)
    have hcard_lt : (W.erase v).card < k := by
      rw [Finset.card_erase_of_mem hvW, ← hn]
      exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hvW⟩) Nat.one_pos
    obtain ⟨c', hc'⟩ := ih (W.erase v).card hcard_lt (W.erase v)
      (fun U hU hne => hdeg U (Subset.trans hU (Finset.erase_subset v W)) hne) rfl
    let used : Finset (Fin 4) := (W.filter (G.Adj v)).image c'
    have hused_lt : used.card < (Finset.univ : Finset (Fin 4)).card := by
      have hle : used.card ≤ (W.filter (G.Adj v)).card := Finset.card_image_le
      have hu4 : (Finset.univ : Finset (Fin 4)).card = 4 := Fintype.card_fin 4
      omega
    obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨Function.update c' v col, ?_⟩
    intro x hx y hy hxy
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      rw [Function.update_self, Function.update_of_ne hyv]
      intro hEq
      exact hcol_not (Finset.mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, hEq.symm⟩)
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_of_ne hxv, Function.update_self]
        intro hEq
        exact hcol_not (Finset.mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩, hEq⟩)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc' x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy

private lemma fin4_not_all_same_half (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (((a = 0 ∨ a = 1) ↔ (b = 0 ∨ b = 1)) ∧ ((a = 0 ∨ a = 1) ↔ (c = 0 ∨ c = 1))) := by
  revert a b c; decide

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1_H2_R1.H1 := by
  intro h1 h2 n G K hjump hK₄ hW₄ hW₃ hlow hmin hnohit
  have h5 : 5 ≤ Erdos151.H (n + 1) := five_le_H G K hK₄ hW₄ hlow hnohit
  have h13 : 13 ≤ n := by
    by_contra hlt
    have hle4 := H_le_four_of_le_thirteen (by omega : n + 1 ≤ 13)
    omega
  have hnoHW : ¬ ∃ HW : SimpleGraph (Fin (n + 1)), HW ≤ G ∧ HW.CliqueFree 3 ∧
      (∀ x y, HW.Adj x y → x ∉ K ∧ y ∉ K) ∧
      ∀ s, G.IsBigMaximalClique s → 3 ≤ s.card → 2 ≤ (s \ K).card →
        ∃ u ∈ s, ∃ v ∈ s, HW.Adj u v := by
    rintro ⟨HW, hle, htf, hout, hhit⟩
    obtain ⟨F, _, hF, hit⟩ := hitting_of_four_clique_outside G hK₄ HW hle htf hout hhit
    exact hnohit ⟨F, hF, hit⟩
  by_cases hH5 : Erdos151.H (n + 1) = 5
  · have hdeg4 : ∀ v, (univ.filter (G.Adj v)).card ≤ 4 := fun v => by have := hlow v; omega
    have hK_out1 : ∀ k ∈ K, (univ.filter fun w => w ∉ K ∧ G.Adj k w).card ≤ 1 := by
      intro k hk
      have hdisj : Disjoint (K.erase k) (univ.filter fun w => w ∉ K ∧ G.Adj k w) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (mem_filter.mp hw2).2.1 (mem_erase.mp hw1).2
      have hsub : (K.erase k) ∪ (univ.filter fun w => w ∉ K ∧ G.Adj k w) ⊆ univ.filter (G.Adj k) := by
        intro w hw
        rcases mem_union.mp hw with h | h
        · obtain ⟨hwk, hwK⟩ := mem_erase.mp h
          exact mem_filter.mpr ⟨mem_univ _, hK₄.isClique hk hwK hwk.symm⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hk, hK₄.card_eq] at hc
      have := hdeg4 k
      omega
    have hno4col : ¬ ∃ c : Fin (n + 1) → Fin 4, ∀ x ∉ K, ∀ y ∉ K, G.Adj x y → c x ≠ c y := by
      rintro ⟨c, hc⟩
      let X : Finset (Fin (n + 1)) := univ.filter fun v => c v = 0 ∨ c v = 1
      obtain ⟨F, _, hF, hit⟩ := hitting_of_bipartition_outside G hK₄ X (by
        intro s hs hcard3 hout2
        left
        have hsW : s ⊆ Kᶜ := by
          intro v hvs
          rw [Finset.mem_compl]
          intro hvK
          have hsub : s \ K ⊆ univ.filter (fun w => w ∉ K ∧ G.Adj v w) := by
            intro w hw
            obtain ⟨hws, hwK⟩ := mem_sdiff.mp hw
            have hvw : v ≠ w := fun h => hwK (h ▸ hvK)
            exact mem_filter.mpr ⟨mem_univ _, hwK, hs.1.1 hvs hws hvw⟩
          have hc1 := Finset.card_le_card hsub
          have hc2 := hK_out1 v hvK
          omega
        have hsdiff : s \ K = s := by
          ext v; simp only [mem_sdiff]
          exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_compl.mp (hsW h)⟩⟩
        rw [hsdiff]
        obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq hcard3
        obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht3
        have hus : u ∈ s := hts (by simp)
        have hvs : v ∈ s := hts (by simp)
        have hws : w ∈ s := hts (by simp)
        have huK : u ∉ K := Finset.mem_compl.mp (hsW hus)
        have hvK : v ∉ K := Finset.mem_compl.mp (hsW hvs)
        have hwK : w ∉ K := Finset.mem_compl.mp (hsW hws)
        have hcuv : c u ≠ c v := hc u huK v hvK (hs.1.1 hus hvs huv)
        have hcuw : c u ≠ c w := hc u huK w hwK (hs.1.1 hus hws huw)
        have hcvw : c v ≠ c w := hc v hvK w hwK (hs.1.1 hvs hws hvw)
        by_contra! hmono
        have hmemX (a : Fin (n + 1)) : a ∈ X ↔ c a = 0 ∨ c a = 1 := by simp [X]
        have h1 : ∀ a ∈ ({u, v, w} : Finset (Fin (n + 1))), ∀ b ∈ ({u, v, w} : Finset (Fin (n + 1))),
            a ∈ X → b ∈ X := fun a ha b hb haX => hmono a (hts ha) b (hts hb) haX
        have hu_in : u ∈ ({u, v, w} : Finset (Fin (n + 1))) := by simp
        have hv_in : v ∈ ({u, v, w} : Finset (Fin (n + 1))) := by simp
        have hw_in : w ∈ ({u, v, w} : Finset (Fin (n + 1))) := by simp
        have hsame_uv : (c u = 0 ∨ c u = 1) ↔ (c v = 0 ∨ c v = 1) :=
          ⟨fun h => (hmemX v).mp (h1 u hu_in v hv_in ((hmemX u).mpr h)),
           fun h => (hmemX u).mp (h1 v hv_in u hu_in ((hmemX v).mpr h))⟩
        have hsame_uw : (c u = 0 ∨ c u = 1) ↔ (c w = 0 ∨ c w = 1) :=
          ⟨fun h => (hmemX w).mp (h1 u hu_in w hw_in ((hmemX u).mpr h)),
           fun h => (hmemX u).mp (h1 w hw_in u hu_in ((hmemX w).mpr h))⟩
        exact fin4_not_all_same_half (c u) (c v) (c w) hcuv hcuw hcvw ⟨hsame_uv, hsame_uw⟩)
      exact hnohit ⟨F, hF, hit⟩
    have h4reg : ∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ Disjoint U K ∧
        ∀ v ∈ U, (U.filter (G.Adj v)).card = 4 := by
      by_contra hnoU
      have hdeg_all : ∀ U ⊆ Kᶜ, U.Nonempty → ∃ v ∈ U, (U.filter (G.Adj v)).card ≤ 3 := by
        intro U hUK hUne
        by_contra hgt3
        push Not at hgt3
        refine hnoU ⟨U, hUne, Finset.disjoint_left.mpr (fun x hx => Finset.mem_compl.mp (hUK hx)), ?_⟩
        intro v hv
        have hge4 : 4 ≤ (U.filter (G.Adj v)).card := hgt3 v hv
        have hle4 : (U.filter (G.Adj v)).card ≤ 4 :=
          (Finset.card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)).trans (hdeg4 v)
        omega
      obtain ⟨c, hc⟩ := four_colorable_of_degenerate G Kᶜ hdeg_all
      exact hno4col ⟨c, fun x hx y hy hxy => hc x (Finset.mem_compl.mpr hx) y (Finset.mem_compl.mpr hy) hxy⟩
    exact h1 n G K h13 hH5 hjump hK₄ hW₄ hW₃ hdeg4 hK_out1 hno4col h4reg hmin hnohit
  · have h6 : 6 ≤ Erdos151.H (n + 1) := by omega
    exact h2 n G K h13 h6 hjump hK₄ hW₄ hW₃ hlow hnoHW
      (fun x y z hx hy hz hc3 hmax =>
        maximal_outside_triangle_shared_edges G K hK₄ hmin x y z hx hy hz hc3 hmax)
      hmin hnohit

end OMA.R_Erdos151_erdos_151_R1_H2_R1_H1_R1
