import FormalConjectures.WrittenOnTheWallII.GraphConjecture133

/-!
# Deleting light vertices in WOWII 133

For a C4-free graph, charge v its neighborhood independence number plus
its number of incident edges outside triangles. This controls the loss
under deletion. A minimal counterexample can have low-charge vertices
only if their removal disconnects the graph, leaves a singleton, or
produces a private distance witness.
-/
-- Credit: @erubboli


namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R2

open SimpleGraph
open scoped Classical

-- Universe transfer and the independent-neighborhood API from R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/281cfeb0b5b1e82fe4cf1a051a2f8a7d63985504/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.lean#L23-L138 (via LTS Wiki)
-- Credit: @jagong-cmu
section transfer

variable {V W : Type*}
  {G : SimpleGraph V} {G' : SimpleGraph W}

lemma edist_hom_le (f : G →g G') (u v : V) : G'.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]
    exact le_top
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h
  calc G'.edist (f u) (f v) ≤ (p.map f).length := edist_le _
    _ = G.edist u v := by rw [Walk.length_map, hp]

lemma edist_iso (φ : G ≃g G') (u v : V) : G'.edist (φ u) (φ v) = G.edist u v := by
  apply le_antisymm (edist_hom_le φ.toHom u v)
  have := edist_hom_le φ.symm.toHom (φ u) (φ v)
  simpa using this

lemma radius_iso (φ : G ≃g G') : G'.radius = G.radius := by
  rw [radius_eq_iInf_iSup_edist, radius_eq_iInf_iSup_edist, ← φ.toEquiv.iInf_comp]
  congr 1
  funext u
  rw [← φ.toEquiv.iSup_comp]
  congr 1
  funext v
  exact edist_iso φ u v

lemma hasC4_iso (φ : G ≃g G') :
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d : W, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G'.Adj a b ∧ G'.Adj b c ∧ G'.Adj c d ∧ G'.Adj d a) := by
  rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨φ a, φ b, φ c, φ d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact fun h => by simp_all [φ.injective.eq_iff]
    | simpa [φ.map_adj_iff]

lemma card_le_indepNeighborsCard [Fintype V] (G : SimpleGraph V) (u : V) (S : Finset V)
    (hS : ∀ x ∈ S, G.Adj u x) (hI : G.IsIndepSet (S : Set V)) :
    S.card ≤ indepNeighborsCard G u := by
  classical
  unfold indepNeighborsCard
  let T : Finset (G.neighborSet u) := S.subtype (fun x => x ∈ G.neighborSet u)
  have hT : T.card = S.card := by
    rw [Finset.card_subtype]
    congr 1
    exact Finset.filter_true_of_mem (fun x hx => hS x hx)
  rw [← hT]
  apply IsIndepSet.card_le_indepNum
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
  simp only [comap_adj, Function.Embedding.subtype_apply]
  exact hI ha hb (fun h => hab (Subtype.ext h))

lemma exists_indepNeighbors (G : SimpleGraph V) (u : V) :
    ∃ S : Finset V, (∀ x ∈ S, G.Adj u x) ∧ G.IsIndepSet (S : Set V) ∧
      S.card = indepNeighborsCard G u := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet u)).exists_isNIndepSet_indepNum
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have := hs.isIndepSet ha' hb' (fun h => hab (by rw [h]))
    simpa [comap_adj] using this
  · rw [Finset.card_map, hs.card_eq]
    rfl

lemma indepNeighborsCard_le_iso [Fintype W] (φ : G ≃g G') (u : V) :
    indepNeighborsCard G u ≤ indepNeighborsCard G' (φ u) := by
  obtain ⟨S, hS, hI, hc⟩ := exists_indepNeighbors G u
  rw [← hc, ← Finset.card_map φ.toEquiv.toEmbedding]
  apply card_le_indepNeighborsCard
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa [φ.map_adj_iff] using hS y hy
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have := hI ha' hb' (fun h => hab (by rw [h]))
    simpa [φ.map_adj_iff] using this

variable [Fintype V] [Fintype W]

lemma indepNeighborsCard_iso (φ : G ≃g G') (u : V) :
    indepNeighborsCard G' (φ u) = indepNeighborsCard G u := by
  apply le_antisymm _ (indepNeighborsCard_le_iso φ u)
  have := indepNeighborsCard_le_iso φ.symm (φ u)
  simpa using this

lemma l_iso (φ : G ≃g G') : SimpleGraph.l G' = SimpleGraph.l G := by
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
  rw [Fintype.card_congr φ.toEquiv]
  congr 1
  symm
  apply Fintype.sum_equiv φ.toEquiv
  intro v
  simp [indepNeighborsCard_iso]

variable [DecidableEq V] [DecidableEq W]

lemma path_le_iso (φ : G ≃g G') : SimpleGraph.path G ≤ SimpleGraph.path G' := by
  apply path_le_of_isInducedPath_length_le G
  intro l hl
  have h2 : G'.isInducedPath (l.map φ) := by
    refine ⟨hl.1.map φ.injective, ?_⟩
    intro i j
    have := hl.2 ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
    simpa [List.get_eq_getElem, φ.map_adj_iff] using this
  have := length_le_path_of_isInducedPath G' _ h2
  simpa using this

lemma path_iso (φ : G ≃g G') : SimpleGraph.path G' = SimpleGraph.path G :=
  le_antisymm (path_le_iso φ.symm) (path_le_iso φ)

end transfer

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/281cfeb0b5b1e82fe4cf1a051a2f8a7d63985504/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H2.lean#L8-L65 (via LTS Wiki)
-- Credit: @ivillar
/-- In a shortest walk, two adjacent vertices at positions `i < j` are consecutive. -/
lemma geodesic_adj {α : Type} {G : SimpleGraph α} (hG : G.Connected) {u v : α}
    (q : G.Walk u v) (hq : q.length = G.dist u v) {i j : ℕ} (hij : i < j)
    (hj : j ≤ q.length) (hadj : G.Adj (q.getVert i) (q.getVert j)) : j = i + 1 := by
  have h1 : G.dist u (q.getVert i) ≤ i := by
    have := dist_le (q.take i)
    rw [Walk.take_length] at this
    exact this.trans inf_le_left
  have h2 : G.dist (q.getVert j) v ≤ q.length - j := by
    have := dist_le (q.drop j)
    rwa [Walk.drop_length] at this
  have h3 : G.dist (q.getVert i) (q.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
  have t1 := hG.dist_triangle (u := u) (v := q.getVert i) (w := v)
  have t2 := hG.dist_triangle (u := q.getVert i) (v := q.getVert j) (w := v)
  omega

/-- A connected finite graph has an induced path on at least `radius + 1` vertices:
a shortest walk from any vertex to a vertex realizing its eccentricity. -/
lemma radius_succ_le_path {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected) : G.radius.toNat + 1 ≤ SimpleGraph.path G := by
  classical
  obtain ⟨u⟩ : Nonempty α := inferInstance
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  let q := p.bypass
  have hqpath : q.IsPath := p.bypass_isPath
  have hqlen : q.length = G.dist u v :=
    le_antisymm (hp ▸ p.length_bypass_le_length) (dist_le q)
  have hrad : G.radius.toNat ≤ G.dist u v := by
    have hne : G.eccent u ≠ ⊤ := by
      rw [← hv]; exact edist_ne_top_iff_reachable.mpr (hG.preconnected u v)
    have := ENat.toNat_le_toNat (G.radius_le_eccent (u := u)) hne
    rw [← hv] at this
    exact this
  have hind : G.isInducedPath q.support := by
    refine ⟨hqpath.support_nodup, ?_⟩
    intro i j
    have hi : i.val ≤ q.length := by
      have := i.isLt; have := q.length_support; omega
    have hj : j.val ≤ q.length := by
      have := j.isLt; have := q.length_support; omega
    rw [List.get_eq_getElem, List.get_eq_getElem, Walk.support_getElem_eq_getVert,
      Walk.support_getElem_eq_getVert]
    constructor
    · intro hadj
      rcases lt_trichotomy i.val j.val with h | h | h
      · left; exact (geodesic_adj hG q hqlen h hj hadj).symm
      · exfalso; rw [h] at hadj; exact hadj.ne rfl
      · right; exact (geodesic_adj hG q hqlen h hi hadj.symm).symm
    · rintro (h | h)
      · rw [← h]; exact q.adj_getVert_succ (by omega)
      · rw [← h]; exact (q.adj_getVert_succ (by omega)).symm
  have hlen := length_le_path_of_isInducedPath G q.support hind
  rw [Walk.length_support] at hlen
  omega

variable {α : Type} [Fintype α] [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/281cfeb0b5b1e82fe4cf1a051a2f8a7d63985504/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.lean#L196-L206 (via LTS Wiki)
lemma path_induce_le (G : SimpleGraph α) (S : Set α) [Fintype S] :
    SimpleGraph.path (G.induce S) ≤ SimpleGraph.path G := by
  classical
  apply path_le_of_isInducedPath_length_le
  intro l hl
  have hmap : G.isInducedPath (l.map Subtype.val) := by
    refine ⟨hl.1.map Subtype.val_injective, ?_⟩
    intro i j
    simpa only [List.length_map, List.get_eq_getElem, List.getElem_map, induce_adj] using
      hl.2 ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
  simpa using length_le_path_of_isInducedPath G _ hmap

/-- Heavy regime. A vertex is charged once for each independent neighbor
and once for each incident edge not lying in a triangle. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    ¬ (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ v, G.path - G.radius.toNat < indepNeighborsCard G v +
      (Finset.univ.filter fun u => G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w).card) →
    ∑ v, indepNeighborsCard G v ≤ (G.path - G.radius.toNat) * Fintype.card V

/-- Fragile regime. Every light vertex whose deletion leaves a nontrivial
connected graph has a witness that sees every other vertex strictly inside
the old radius. Thus two such vertices cannot share a witness. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    ¬ (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ v, indepNeighborsCard G v +
      (Finset.univ.filter fun u => G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w).card ≤
      G.path - G.radius.toNat) →
    (∀ v, indepNeighborsCard G v +
      (Finset.univ.filter fun u => G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w).card ≤
      G.path - G.radius.toNat → Nontrivial {x : V // x ≠ v} →
      (G.induce {x | x ≠ v}).Connected →
      ∃ x, x ≠ v ∧ ∀ y, y ≠ v → G.dist x y < G.radius.toNat) →
    ∑ v, indepNeighborsCard G v ≤ (G.path - G.radius.toNat) * Fintype.card V

lemma surviving_set (G : SimpleGraph α) (v : α) (u : {x : α // x ≠ v})
    (S : Finset α) (miss : v ∉ S) (nbr : ∀ a ∈ S, G.Adj u.val a)
    (ind : G.IsIndepSet (S : Set α)) :
    S.card ≤ indepNeighborsCard (G.induce {x | x ≠ v}) u := by
  let T := S.subtype (fun x => x ≠ v)
  have size : T.card = S.card := by
    rw [Finset.card_subtype]
    exact congrArg Finset.card (Finset.filter_true_of_mem fun a ha e => miss (e ▸ ha))
  rw [← size]
  apply card_le_indepNeighborsCard
  · intro x hx
    exact nbr _ (Finset.mem_subtype.mp hx)
  · intro a ha b hb ne
    exact ind (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) (fun e => ne (Subtype.ext e))

lemma local_loss (G : SimpleGraph α)
    (no4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (v : α) (u : {x : α // x ≠ v}) :
    indepNeighborsCard G u.val ≤ indepNeighborsCard (G.induce {x | x ≠ v}) u +
      if G.Adj u.val v ∧ ¬ ∃ w, G.Adj u.val w ∧ G.Adj v w then 1 else 0 := by
  obtain ⟨S, nbr, ind, size⟩ := exists_indepNeighbors G u.val
  rw [← size]
  by_cases hv : v ∈ S
  · let T := S.erase v
    have avoid : v ∉ T := Finset.notMem_erase _ _
    have nt (x : α) (hx : x ∈ T) := nbr x (Finset.mem_of_mem_erase hx)
    have it : G.IsIndepSet (T : Set α) := fun _ ha _ hb ne =>
      ind (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) ne
    have ct : T.card + 1 = S.card := Finset.card_erase_add_one hv
    by_cases tri : ∃ w, G.Adj u.val w ∧ G.Adj v w
    · obtain ⟨w, uw, vw⟩ := tri
      have fresh : w ∉ T := fun hw => ind hv (Finset.mem_of_mem_erase hw) vw.ne vw
      have clean (x : α) (hx : x ∈ T) : ¬ G.Adj w x := by
        intro wx
        exact no4 ⟨u.val, v, w, x, u.prop, uw.ne, (nt x hx).ne, vw.ne,
          (Finset.mem_erase.mp hx).1.symm, wx.ne, nbr v hv, vw, wx, (nt x hx).symm⟩
      have extend : G.IsIndepSet (↑(insert w T) : Set α) := by
        intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with rfl|hold
        · exact clean b ((Finset.mem_insert.mp hb).resolve_left ne.symm)
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact fun h => clean a hold h.symm
        · exact it hold hb ne
      have keep := surviving_set G v u (insert w T)
        (fun h => avoid ((Finset.mem_insert.mp h).resolve_left vw.ne))
        (by intro a ha; rcases Finset.mem_insert.mp ha with rfl|ha; exact uw; exact nt _ ha) extend
      rw [Finset.card_insert_of_notMem fresh, ct] at keep
      exact keep.trans (Nat.le_add_right _ _)
    · rw [if_pos ⟨nbr v hv, tri⟩, ← ct]
      exact Nat.add_le_add_right (surviving_set G v u T avoid nt it) _
  · exact (surviving_set G v u S hv nbr ind).trans (Nat.le_add_right _ _)

lemma total_loss (G : SimpleGraph α)
    (no4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) (v : α) :
    ∑ u, indepNeighborsCard G u ≤
      (∑ u, indepNeighborsCard (G.induce {x | x ≠ v}) u) +
      (indepNeighborsCard G v + (Finset.univ.filter fun u =>
        G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w).card) := by
  let W : Set α := {x | x ≠ v}
  let bare (u : α) := G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w
  let f := indepNeighborsCard G
  have split : ∑ u, f u = (∑ u : ↥W, f u.val) + f v := by
    have h := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ v)
    rw [Finset.sum_subtype (p := fun u => u ∈ W) _ (by simp [W])] at h
    exact h.symm
  have b : (∑ u : ↥W, if bare u.val then 1 else 0 : ℕ) ≤ (Finset.univ.filter bare).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      Subtype.val_injective.injOn
  have bound : (∑ u : ↥W, f u.val) ≤ (∑ u, indepNeighborsCard (G.induce {x | x ≠ v}) u) +
      (∑ u : ↥W, if bare u.val then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => local_loss G no4 v u
  change (∑ u, f u) ≤ _ + (f v + (Finset.univ.filter bare).card)
  rw [split]
  omega

lemma witness_of_radius_drop {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    [Nontrivial {x : V // x ≠ v}] (hc : (G.induce {x | x ≠ v}).Connected)
    (drop : (G.induce {x | x ≠ v}).radius.toNat < G.radius.toNat) :
    ∃ x, x ≠ v ∧ ∀ y, y ≠ v → G.dist x y < G.radius.toNat := by
  let H := G.induce {x | x ≠ v}
  let _ : Nonempty ↥({x : V | x ≠ v}) := hc.nonempty
  obtain ⟨x, hx⟩ := H.exists_eccent_eq_radius
  refine ⟨x.val, x.prop, fun y hy => ?_⟩
  let z : {x : V // x ≠ v} := ⟨y,hy⟩
  have le : G.edist x.val y ≤ H.radius := by
    rw [← hx]
    exact (edist_hom_le (SimpleGraph.Embedding.induce {x | x ≠ v}).toHom x z).trans
      H.edist_le_eccent
  exact (ENat.toNat_le_toNat le (SimpleGraph.radius_ne_top_iff.mpr hc)).trans_lt drop

lemma core (heavy : H1) (fragile : H2) (N : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V),
      Fintype.card V = N → G.Connected →
      ¬ (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ∑ v, indepNeighborsCard G v ≤ (G.path - G.radius.toNat) * Fintype.card V := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ _ G size conn no4
    let cost (v : V) := indepNeighborsCard G v + (Finset.univ.filter fun u =>
      G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w).card
    let gap := G.path - G.radius.toNat
    by_cases light : ∃ v, cost v ≤ gap
    · by_contra fail
      apply fail
      apply fragile G conn no4 light
      intro v low hnt hc
      apply witness_of_radius_drop G v hc
      by_contra! hrad
      let S := {x : V | x ≠ v}
      let H := G.induce S
      let _ : Nontrivial ↥S := hnt
      have hsize : Fintype.card ↥S + 1 = Fintype.card V := by
        have h := Finset.card_erase_add_one (Finset.mem_univ v)
        have e : (Finset.univ.erase v).card = Fintype.card ↥S :=
          by simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using
            (Finset.sum_subtype (p := fun x => x ∈ S) (Finset.univ.erase v)
              (by simp [S]) (fun _ => (1 : ℕ)))
        simpa [e] using h
      have h4 : ¬ ∃ a b c d : ↥S, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a := by
        rintro ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e1,e2,e3,e4⟩
        exact no4 ⟨a,b,c,d,Subtype.val_injective.ne ab, Subtype.val_injective.ne ac,
          Subtype.val_injective.ne ad, Subtype.val_injective.ne bc, Subtype.val_injective.ne bd,
          Subtype.val_injective.ne cd, e1,e2,e3,e4⟩
      have smaller := ih _ (show Fintype.card ↥S < N by omega) H rfl hc h4
      have price : H.path - H.radius.toNat ≤ gap :=
        (Nat.sub_le_sub_right (path_induce_le G S) _).trans (Nat.sub_le_sub_left hrad _)
      have finish : (∑ u, indepNeighborsCard G u) ≤ gap * Fintype.card ↥S + gap :=
        (total_loss G no4 v).trans (Nat.add_le_add
          (smaller.trans (Nat.mul_le_mul_right _ price)) low)
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, hsize] at finish
      exact fail finish
    · exact heavy G conn no4 fun v => lt_of_not_ge fun le => light ⟨v, le⟩

lemma averaged [Nontrivial α] (G : SimpleGraph α) (h : G.Connected)
    (bound : ∑ v, indepNeighborsCard G v ≤ (G.path - G.radius.toNat) * Fintype.card α) :
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ) := by
  have hp := radius_succ_le_path G h
  have hn : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have cast : (∑ v, (indepNeighborsCard G v : ℝ)) ≤
      ((G.path - G.radius.toNat : ℕ) : ℝ) * Fintype.card α := by exact_mod_cast bound
  rw [Nat.cast_sub (by omega)] at cast
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
  exact (le_sub_iff_add_le'.mp ((div_le_iff₀ hn).mpr cast))

theorem main : H1 → H2 → type_of% @WrittenOnTheWallII.GraphConjecture133.conjecture133 := by
  intro h1 h2 α _ _ _ G _ hG
  classical
  let e := Fintype.equivFin α
  let φ := SimpleGraph.Iso.map e G
  have : Nontrivial (Fin (Fintype.card α)) := e.symm.nontrivial
  have hG' : (G.map e).Connected := φ.connected_iff.mp hG
  have hrad : (G.map e).radius.toNat = G.radius.toNat := by rw [radius_iso φ]
  have hpath : SimpleGraph.path (G.map e) = SimpleGraph.path G := path_iso φ
  have hl : SimpleGraph.l (G.map e) = SimpleGraph.l G := l_iso φ
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have : ((G.map e).radius.toNat : ℝ) + 1 ≤ ((G.map e).path : ℝ) := by
      exact_mod_cast radius_succ_le_path (G.map e) hG'
    rw [hrad, hpath] at this
    exact this
  · have hc : cC4 = 1 := if_neg hC
    rw [hc, pow_one]
    have hC' : ¬ (∃ a b c d : Fin (Fintype.card α), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        c ≠ d ∧ (G.map e).Adj a b ∧ (G.map e).Adj b c ∧
        (G.map e).Adj c d ∧ (G.map e).Adj d a) :=
      fun h => hC (hasC4_iso φ.symm h)
    have := averaged (G.map e) hG' (core h1 h2 _ _ rfl hG' hC')
    rw [hrad, hpath, hl] at this
    exact this

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R2
