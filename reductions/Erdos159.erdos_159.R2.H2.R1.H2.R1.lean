import OMAReductions.R_Erdos159_erdos_159_R2_H2_R1

/-!
# Full second spheres and dense arrays of matchings

Credit: @ihor-sokoliuk

At a root v of degree d, the full second sphere has one row per neighbor u
of v. The row has degree(u) - 1 vertices. No edge stays in a row, and
the edges between any two rows form a matching. Thus the sum of degrees
inside the sphere has capacity (d-1) times the sphere size. Each edge
there closes a five-cycle through v.

H1 retains the ambient graph and requires every full second sphere to
use at most half of this capacity. Subsampling entries would change
the sphere and is not allowed. H2 discards the ambient graph and asks
for an independent set of leaves with enough entries beyond the first
in each used row. Unused rows contribute their parents. The large rows
and large row count follow from the minimum-degree condition. Turán's
theorem on the complement absorbs the finitely many small n.

The four-cycle obstruction uses the imported common_neighbor_unique
lemma from https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos159.erdos_159.R2.lean#L103-L128
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos159_erdos_159_R2_H2_R1_H2_R1

private lemma no_triangle {k : ℕ} {G : SimpleGraph (Fin k)} (h3 : G.CliqueFree 3)
    {x y z : Fin k} (hxy : G.Adj x y) (hxz : G.Adj x z) : ¬ G.Adj y z :=
  fun hyz => h3 {x,y,z} (is3Clique_iff.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩)

private lemma indep_lt {k n : ℕ} {G : SimpleGraph (Fin k)}
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) (S : Finset (Fin k))
    (hs : G.IsIndepSet (S : Set (Fin k))) : S.card < n := by
  by_contra! h
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq h
  apply hi
  apply (Gᶜ.not_cliqueFree_iff_top_isContained n).mp
  intro hc
  exact hc T ⟨((G.isClique_compl).mpr hs).subset hT,ht⟩

private lemma branch_lt {k n : ℕ} {G : SimpleGraph (Fin k)}
    (h3 : G.CliqueFree 3) (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) (v : Fin k) :
    (univ.filter (G.Adj v)).card < n := by
  apply indep_lt hi
  intro x hx y hy _
  exact no_triangle h3 (mem_filter.mp hx).2 (mem_filter.mp hy).2

/-- An independent family in the second sphere may be augmented by all
first-sphere vertices whose rows were missed. -/
theorem augment {k n : ℕ} (G : SimpleGraph (Fin k))
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    (v : Fin k) (S : Finset (Fin k)) (hne : ∀ x : S, x.1 ≠ v)
    (row : ↥S → ↥(univ.filter (G.Adj v))) (hr : ∀ x, G.Adj (row x).1 x.1)
    (U : Finset ↥S) (hu : (G.comap (fun x : S => x.1)).IsIndepSet (U : Set ↥S)) :
    U.card + (univ.filter (G.Adj v)).card < n + (U.image row).card := by
  let B := univ.filter (G.Adj v)
  let f : ↥S ↪ Fin k := ⟨fun x => x.1,fun _ _ h => Subtype.ext h⟩
  let g : ↥B ↪ Fin k := ⟨fun x => x.1,fun _ _ h => Subtype.ext h⟩
  let T := univ \ U.image row
  have hb (w : B) : G.Adj v (g w) := (mem_filter.mp w.2).2
  have hcross (x : S) (hx : x ∈ U) (w : B) (hw : w ∈ T) : ¬ G.Adj (f x) (g w) := by
    intro e
    have he : row x = w := Subtype.ext
      (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G h4 (hne x)
        (hr x).symm (hb (row x)) e (hb w))
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨x,hx,he⟩)
  have dis : Disjoint (U.map f) (T.map g) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzt
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    obtain ⟨w,_,he⟩ := mem_map.mp hzt
    exact no_triangle h3 (hb (row x)) (hb w) (by rw [he]; exact hr x)
  have hI : G.IsIndepSet (↑(U.map f ∪ T.map g) : Set (Fin k)) := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hy
      exact hu ha hb' (fun e => hxy (congrArg f e))
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hy
      exact hcross a ha b hb'
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hy
      exact fun e => hcross b hb' a ha e.symm
    · obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := mem_map.mp hy
      exact no_triangle h3 (hb a) (hb b)
  have hi' := indep_lt hi _ hI
  rw [card_union_of_disjoint dis,card_map,card_map] at hi'
  have ht : T.card = (univ.filter (G.Adj v)).card - (U.image row).card := by
    rw [show T = univ \ U.image row from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_coe]
  omega

/-- Applying Turán to the complement gives a lower bound on the total
size of the closed neighborhoods in every graph without an independent
n-set. -/
theorem closed_degree_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : 1 ≤ n) (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    Fintype.card V ^ 2 ≤ n * (∑ v, (G.degree v + 1)) := by
  have cf : Gᶜ.CliqueFree n := by
    by_contra h
    exact hi ((Gᶜ.not_cliqueFree_iff_top_isContained n).mp h)
  have ht : Gᶜ.edgeFinset.card ≤ (turanGraph (Fintype.card V) n).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact (cf.mono (Nat.le_succ n)).card_edgeFinset_le
  have hmul := (Nat.mul_le_mul_left (2*n) ht).trans mul_card_edgeFinset_turanGraph_le
  have hsum : (∑ v, Gᶜ.degree v) + (∑ v, (G.degree v + 1)) = Fintype.card V ^ 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, Fintype.card V := by
        apply Finset.sum_congr rfl
        intro x _
        rw [degree_compl]
        have h := degree_lt_card_verts (G := G) x
        omega
      _ = _ := by simp [sq]
  rw [sum_degrees_eq_twice_card_edges] at hsum
  have he : (n-1) * Fintype.card V^2 + Fintype.card V^2 = n * Fintype.card V^2 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
  nlinarith [congrArg (fun a => n * a) hsum]

private lemma triangle_free_size {k n : ℕ} (G : SimpleGraph (Fin k))
    (hn : 1 ≤ n) (h3 : G.CliqueFree 3) (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    k ≤ n^2 := by
  have hdeg (v : Fin k) : G.degree v + 1 ≤ n := by
    rw [← card_neighborFinset_eq_degree]
    apply indep_lt hi
    intro x hx y hy _
    exact no_triangle h3 (G.mem_neighborFinset v x |>.mp hx) (G.mem_neighborFinset v y |>.mp hy)
  have ht := closed_degree_bound G hn hi
  rw [Fintype.card_fin] at ht
  have hu : (∑ v, (G.degree v + 1)) ≤ k * n := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg i))
  by_cases hk : k = 0
  · simp [hk]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
  nlinarith [Nat.mul_le_mul_left n hu]

/-- The first case keeps the entire original graph, and bounds its size
assuming that every full second sphere uses at most half its possible
directed row links. No vertices can be removed from the sphere. -/
def H1 : Prop :=
  ∃ δ ε A : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 1 ≤ A ∧
  ∀ (n k : ℕ) (G : SimpleGraph (Fin k)), 1 ≤ n →
    ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    (∀ v : Fin k, (n : ℝ) ^ (1-δ) ≤ ((univ.filter (G.Adj v)).card : ℝ)) →
    (∀ (v : Fin k) (S : Finset (Fin k)),
        (∀ x, x ∈ S ↔ x ≠ v ∧ ∃ u, G.Adj v u ∧ G.Adj u x) →
        2 * (∑ x : S, (G.comap (fun y : S => y.1)).degree x) ≤
          ((univ.filter (G.Adj v)).card - 1) * S.card) →
    (k : ℝ) ≤ A * (n : ℝ) ^ (2-ε)

/-- The dense case is an independence problem purely on rows, without
an ambient graph. Above half capacity, find independent entries with
at least n minus the number of rows extra entries beyond the first in
each used row. Rows need not have the same length. -/
def H2 : Prop :=
  ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ δ ≤ 1/2 ∧
  ∀ (n : ℕ) (V W : Type) [Fintype V] [Fintype W] [DecidableEq W]
    (H : SimpleGraph V) (row : V → W), N ≤ n →
    ¬ (cycleGraph 4).IsContained H → H.CliqueFree 3 →
    (∀ x y, row x = row y → ¬ H.Adj x y) →
    (∀ x y z, row y = row z → H.Adj x y → H.Adj x z → y = z) →
    (n : ℝ) ^ (1-δ) ≤ (Fintype.card W : ℝ) →
    (∀ w, (n : ℝ) ^ (1-δ) ≤ (((univ.filter (fun x => row x = w)).card + 1 : ℕ) : ℝ)) →
    (Fintype.card W - 1) * Fintype.card V < 2 * (∑ x, H.degree x) →
    Fintype.card W < n →
    (∀ w, (univ.filter (fun x => row x = w)).card + 1 < n) →
    ∃ U : Finset V, H.IsIndepSet (U : Set V) ∧
      n + (U.image row).card ≤ U.card + Fintype.card W

/-- The row of a leaf is its unique neighbor in the first sphere.
Its fiber has exactly the degree of that neighbor minus one. -/
theorem sphere_rows {k : ℕ} (G : SimpleGraph (Fin k))
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (v : Fin k) (S : Finset (Fin k))
    (hs : ∀ x, x ∈ S ↔ x ≠ v ∧ ∃ u, G.Adj v u ∧ G.Adj u x) :
    ∃ row : ↥S → ↥(univ.filter (G.Adj v)),
      (∀ x, G.Adj (row x).1 x.1) ∧
      (∀ w, (univ.filter (fun x => row x = w)).card + 1 =
        (univ.filter (G.Adj w.1)).card) ∧
      (∀ x y, row x = row y → ¬ G.Adj x.1 y.1) ∧
      (∀ x y z : S, row y = row z → G.Adj x.1 y.1 → G.Adj x.1 z.1 → y = z) := by
  let B := univ.filter (G.Adj v)
  have hv (w : B) := (mem_filter.mp w.2).2
  have hne (x : S) := ((hs _).mp x.2).1
  have hex (x : S) : ∃ w : B, G.Adj w.1 x.1 := by
    obtain ⟨u,hu,hx⟩ := ((hs _).mp x.2).2
    exact ⟨⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,hx⟩
  choose row hrow using hex
  have row_eq {x : S} {w : B} (h : G.Adj w.1 x.1) : row x = w :=
    Subtype.ext (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G h4 (hne x)
      (hrow x).symm (hv (row x)) h.symm (hv w))
  refine ⟨row,hrow,?_,?_,?_⟩
  · intro w
    have hcard : (univ.filter (fun x => row x = w)).card =
        ((univ.filter (G.Adj w.1)).erase v).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        refine mem_erase.mpr ⟨hne x,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        rw [← (mem_filter.mp hx).2]
        exact hrow x
      · intro x _ y _ h
        exact Subtype.ext h
      · intro x hx
        obtain ⟨h1,h2⟩ := mem_erase.mp hx
        have h := (mem_filter.mp h2).2
        have hh := (hs x).mpr ⟨h1,w.1,hv w,h⟩
        exact ⟨⟨x,hh⟩,mem_filter.mpr ⟨mem_univ _,row_eq h⟩,rfl⟩
    have hvw : v ∈ univ.filter (G.Adj w.1) := mem_filter.mpr ⟨mem_univ _,(hv w).symm⟩
    rw [hcard,card_erase_of_mem hvw]
    have := Finset.card_pos.mpr ⟨v,hvw⟩
    omega
  · intro x y he
    exact no_triangle h3 (hrow x) (he.symm ▸ hrow y)
  · intro x y z he hxy hxz
    have hne' : x.1 ≠ (row y).1 := by
      intro h
      exact no_triangle h3 (hv (row x)) (hv (row y)) (h ▸ hrow x)
    exact Subtype.ext (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G h4 hne'
      hxy (hrow y) hxz (he.symm ▸ hrow z))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨δ,ε,A,hδ,hu,hε,he,hA,hsp⟩ := h1
  obtain ⟨γ,N,hγ,_,hde⟩ := h2
  refine ⟨min δ γ,ε,A+(N:ℝ)^2,lt_min hδ hγ,(min_le_left _ _).trans hu,hε,he,
    by nlinarith,?_⟩
  intro n k G hn h4 h3 hi hmin
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : 1 ≤ (n : ℝ) ^ (2-ε) := Real.one_le_rpow hn' (by linarith)
  by_cases hnN : N ≤ n
  · have hmind (v : Fin k) : (n : ℝ) ^ (1-δ) ≤ ((univ.filter (G.Adj v)).card : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn' (sub_le_sub_left (min_le_left δ γ) 1)).trans (hmin v)
    have hming (v : Fin k) : (n : ℝ) ^ (1-γ) ≤ ((univ.filter (G.Adj v)).card : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn' (sub_le_sub_left (min_le_right δ γ) 1)).trans (hmin v)
    refine le_trans (hsp n k G hn h4 h3 hi hmind ?_)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
    intro v S hs
    by_contra! hlarge
    obtain ⟨row,hr,hrow,hrow0,hrow1⟩ := sphere_rows G h4 h3 v S hs
    let f : ↥S ↪ Fin k := ⟨fun x => x.1,fun _ _ h => Subtype.ext h⟩
    have hsub : (G.comap f).IsContained G :=
      isContained_iff_exists_le_comap.mpr ⟨f,le_rfl⟩
    obtain ⟨U,hU,hle⟩ := hde n ↥S ↥(univ.filter (G.Adj v)) (G.comap f) row hnN
      (fun h => h4 (IsContained.trans h hsub)) (h3.comap hsub) hrow0 hrow1
      (by rw [Fintype.card_coe]; exact hming v)
      (fun w => by rw [hrow w]; exact hming w.1)
      (by rw [Fintype.card_coe,Fintype.card_coe]; exact hlarge)
      (by rw [Fintype.card_coe]; exact branch_lt h3 hi v)
      (fun w => by rw [hrow w]; exact branch_lt h3 hi w.1)
    rw [Fintype.card_coe] at hle
    exact (augment G h4 h3 hi v S (fun x => ((hs _).mp x.2).1) row hr U hU).not_ge hle
  · have hsmall : (k : ℝ) ≤ (N : ℝ)^2 := by
      exact_mod_cast (triangle_free_size G hn h3 hi).trans (Nat.pow_le_pow_left (by omega : n ≤ N) 2)
    exact hsmall.trans ((le_add_of_nonneg_left (by linarith : 0 ≤ A)).trans
      (le_mul_of_one_le_right (by nlinarith) hpow))

end OMA.R_Erdos159_erdos_159_R2_H2_R1_H2_R1
