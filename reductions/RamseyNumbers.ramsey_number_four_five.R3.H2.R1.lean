import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding

-- Credit: @MonMothma1ABY
-- Source: https://users.cecs.anu.edu.au/~bdm/papers/r45.pdf
-- Source: https://arxiv.org/abs/2404.01761

/-!
# R(4,5) at order 25 via minimal sets of cross edges

McKay and Radziszowski glue a neighborhood A to an antineighborhood B.
The parity observation of Gauthier and Brown, Section 3, leaves three sizes
for A. We restrict the gluing search twice.

First take an edge-minimal counterexample. Removing any edge at the root
creates an independent five-set. Thus every row of the incidence matrix
between A and B misses an independent triple in B.

Then keep an inclusion-minimal set of entries meeting every rectangle
S × T whose sides are independent and have total size at least five.
Each retained entry has a witness rectangle where it is the only entry.
Shrinking rows preserves the missing triples and cannot create a clique.

The three tasks are finite tests on the two smaller graphs. Each asks for
a complete rectangle between cliques of total size at least four. Since A
is triangle-free and B has no four-clique, the two sides must both be
nonempty. It suffices to find a triangle within a row or an edge shared by
two adjacent rows.
-/

open RamseyNumbers SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1

-- Degree bounds and the parity argument adapted from @TheWaler.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c3334f3ba519fab991ee915c5751c589551ced0/reductions/RamseyNumbers.ramsey_number_four_five.R1.lean (via LTS Wiki)

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m r : ℕ} (hr : IsGraphRamsey m r k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree r)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

lemma fourteen_works : IsGraphRamsey 14 3 5 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := nonneighbors_lt nine_works G hG hc 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma eighteen_works : IsGraphRamsey 18 4 4 := by
  classical
  rintro G ⟨ht, hi⟩
  have nine := (IsGraphRamsey.symm 9 3 4).mp nine_works
  have lo := nonneighbors_lt nine G ht hi 0
  have hi' := nonneighbors_lt nine Gᶜ hi (by simpa using ht : Gᶜᶜ.CliqueFree 4) 0
  rw [G.degree_compl, Fintype.card_fin] at lo
  rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at hi'
  omega

lemma evenRoot (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 4) (hi : Gᶜ.CliqueFree 5) :
    ∃ x, G.degree x = 8 ∨ G.degree x = 10 ∨ G.degree x = 12 := by
  have ex : ∃ v, Even (G.degree v) := by
    by_contra! h
    have allOdd (v : Fin 25) : Odd (G.degree v) := Nat.not_even_iff_odd.mp (h v)
    have par := G.even_card_odd_degree_vertices
    simp [allOdd] at par
    obtain ⟨k, hk⟩ := par
    omega
  obtain ⟨v, hv⟩ := ex
  have low := nonneighbors_lt eighteen_works G ht hi v
  have high := nonneighbors_lt ((IsGraphRamsey.symm 14 3 5).mp fourteen_works)
    Gᶜ hi (by simpa using ht : Gᶜᶜ.CliqueFree 4) v
  rw [G.degree_compl, Fintype.card_fin] at low
  rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at high
  refine ⟨v, ?_⟩
  obtain ⟨k, hk⟩ := hv
  omega

/-- Enlarge the complement maximally while avoiding a five-clique. Each
remaining edge of the original color must then complete such a clique. -/
lemma critical (h : ∃ G : SimpleGraph (Fin 25), G.CliqueFree 4 ∧ Gᶜ.CliqueFree 5) :
    ∃ G : SimpleGraph (Fin 25), G.CliqueFree 4 ∧ Gᶜ.CliqueFree 5 ∧
      ∀ v w, G.Adj v w → ∃ S : Finset (Fin 25), Gᶜ.IsNClique 3 S ∧
        ∀ u ∈ S, Gᶜ.Adj v u ∧ Gᶜ.Adj w u := by
  obtain ⟨A, h4, h5⟩ := h
  obtain ⟨H, hH, hm⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun D : SimpleGraph (Fin 25) => D.CliqueFree 5) Aᶜ h5
  have sub : Hᶜ ≤ A := by
    intro i j hij
    obtain ⟨hne, hn⟩ := (H.compl_adj _ _).mp hij
    by_contra ha
    exact hn (hH ((A.compl_adj _ _).mpr ⟨hne, ha⟩))
  refine ⟨Hᶜ, CliqueFree.anti sub h4, ?_⟩
  rw [compl_compl]
  refine ⟨hm.1, ?_⟩
  intro v w hvw
  obtain ⟨hne, hn⟩ := (H.compl_adj _ _).mp hvw
  obtain ⟨S, hv, hw, cv, cw⟩ := H.exists_of_maximal_cliqueFree_not_adj
    (n := 4) hm hne hn
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj hij
    exact cv.isClique (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
  · have hc := cv.card_eq
    rw [Finset.card_insert_of_notMem hv] at hc
    omega
  · intro u hu
    exact ⟨cv.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hu)
      (ne_of_mem_of_not_mem hu hv).symm,
      cw.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hu)
        (ne_of_mem_of_not_mem hu hw).symm⟩

/-- Label both open neighborhoods, recording coverage of the complement side. -/
lemma number {a b : ℕ} (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x : Fin 25)
    (ha : G.degree x = a) (hb : a + b = 24) :
    ∃ (f : Fin a ↪ Fin 25) (g : Fin b ↪ Fin 25),
      (∀ i, G.Adj x (f i)) ∧ (∀ j, Gᶜ.Adj x (g j)) ∧
      (∀ y, Gᶜ.Adj x y → ∃ j, g j = y) := by
  have hc : (G.neighborFinset x).card = a := (G.card_neighborFinset_eq_degree x).trans ha
  have hd : (Gᶜ.neighborFinset x).card = b := by
    rw [card_neighborFinset_eq_degree, degree_compl, Fintype.card_fin, ha]
    omega
  let p := (Finset.equivFinOfCardEq hc).symm
  let q := (Finset.equivFinOfCardEq hd).symm
  let f := p.toEmbedding.trans (Function.Embedding.subtype (· ∈ G.neighborFinset x))
  let g := q.toEmbedding.trans (Function.Embedding.subtype (· ∈ Gᶜ.neighborFinset x))
  refine ⟨f, g, fun i => (G.mem_neighborFinset x _).mp (p i).property,
    fun j => (Gᶜ.mem_neighborFinset x _).mp (q j).property, ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := q.surjective ⟨y, (Gᶜ.mem_neighborFinset x y).mpr hy⟩
  exact ⟨j, congrArg Subtype.val hj⟩

/-- A triangle in the complement whose vertices lie in the image of g
can be pulled back without changing the labels of its image. -/
lemma pull {b : ℕ} (G : SimpleGraph (Fin 25)) (g : Fin b ↪ Fin 25)
    (S : Finset (Fin 25)) (h : Gᶜ.IsNClique 3 S)
    (hr : ∀ y ∈ S, ∃ j, g j = y) :
    ∃ T : Finset (Fin b), (G.comap g)ᶜ.IsNClique 3 T ∧ T.map g = S := by
  let T := Finset.univ.filter (fun j => g j ∈ S)
  have mem (j : Fin b) : j ∈ T ↔ g j ∈ S := by simp [T]
  have he : T.map g = S := by
    ext y
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (mem j).mp hj
    · intro hy
      obtain ⟨j, rfl⟩ := hr y hy
      exact ⟨j, (mem j).mpr hy, rfl⟩
  refine ⟨T, ⟨?_, ?_⟩, he⟩
  · intro i hi j hj ne
    have edge := h.isClique ((mem i).mp hi) ((mem j).mp hj) (g.injective.ne ne)
    exact ⟨ne, edge.2⟩
  · rw [← Finset.card_map (f := g), he, h.card_eq]

/-- Each retained edge is the only edge in at least one required rectangle. -/
lemma tighten {a b : ℕ} (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b))
    (C : Fin a → Finset (Fin b))
    (ok : ∀ S T, Aᶜ.IsClique (↑(S : Finset (Fin a))) →
      Bᶜ.IsClique (↑(T : Finset (Fin b))) → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ C i) :
    ∃ D : Fin a → Finset (Fin b), D ≤ C ∧
      (∀ S T, Aᶜ.IsClique (↑(S : Finset (Fin a))) →
        Bᶜ.IsClique (↑(T : Finset (Fin b))) → 5 ≤ S.card + T.card →
        ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) ∧
      ∀ i, ∀ j ∈ D i, ∃ (S : Finset (Fin a)) (T : Finset (Fin b)),
        Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
        ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j := by
  let hits (E : Fin a → Finset (Fin b)) : Prop :=
    ∀ S T, Aᶜ.IsClique (↑(S : Finset (Fin a))) →
      Bᶜ.IsClique (↑(T : Finset (Fin b))) → 5 ≤ S.card + T.card →
      ∃ u ∈ S, ∃ v ∈ T, v ∈ E u
  obtain ⟨D, hDC, hD, hmin⟩ := exists_minimal_le_of_wellFoundedLT hits C ok
  refine ⟨D, hDC, hD, ?_⟩
  intro i j hj
  let E (k : Fin a) := if k = i then (D k).erase j else D k
  have sub : E ≤ D := by
    intro k
    by_cases h : k = i
    · simp only [E, if_pos h]
      exact Finset.erase_subset _ _
    · simp [E, h]
  have missed : ¬hits E := by
    intro h
    have hback : D ≤ E := hmin h sub
    have hmem : j ∈ E i := hback i hj
    simp [E] at hmem
  unfold hits at missed
  push Not at missed
  obtain ⟨S, T, hS, hT, hsize, free⟩ := missed
  have unique (u) (hu : u ∈ S) (v) (hv : v ∈ T) (h : v ∈ D u) : u = i ∧ v = j := by
    by_cases hrow : u = i
    · refine ⟨hrow, ?_⟩
      by_contra hcol
      apply free u hu v hv
      simp only [E, if_pos hrow]
      exact Finset.mem_erase.mpr ⟨hcol, h⟩
    · exact (free u hu v hv (by simpa only [E, if_neg hrow] using h)).elim
  obtain ⟨u, hu, v, hv, h⟩ := hD S T hS hT hsize
  obtain ⟨rfl, rfl⟩ := unique u hu v hv h
  exact ⟨S, T, hS, hT, hsize, hu, hv, unique⟩

/-- On the near side the root extends every clique by one. -/
lemma side {a k : ℕ} (G : SimpleGraph (Fin 25)) (f : Fin a ↪ Fin 25)
    (x : Fin 25) (hf : ∀ i, G.Adj x (f i)) (h : G.CliqueFree (k+1)) :
    (G.comap f).CliqueFree k := by
  intro S hs
  have ht : G.IsNClique k (S.map f) := by
    refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact hs.isClique hi hj (fun he => huv (congrArg f he))
  apply h _ (ht.insert (a := x) ?_)
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
  exact hf j

/-- Transport a clique across an embedding. -/
lemma send {a : ℕ} {L : SimpleGraph (Fin a)} {G : SimpleGraph (Fin 25)}
    (e : L ↪g G) {S : Finset (Fin a)} (h : L.IsClique ↑S) :
    G.IsClique (↑(S.map e.toEmbedding) : Set (Fin 25)) := by
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
  exact e.map_adj_iff.mpr (h hi hj (fun he => huv (congrArg e he)))

/-- Across disjoint labeled parts, a complete rectangle between cliques
would combine the cliques, with no loss in cardinality. -/
lemma mix {a b k : ℕ} (G : SimpleGraph (Fin 25)) (f : Fin a ↪ Fin 25) (g : Fin b ↪ Fin 25)
    (hd : ∀ i j, f i ≠ g j) (h : G.CliqueFree k) (S : Finset (Fin a)) (T : Finset (Fin b))
    (hs : G.IsClique (↑(S.map f) : Set (Fin 25))) (ht : G.IsClique (↑(T.map g) : Set (Fin 25)))
    (cross : ∀ i ∈ S, ∀ j ∈ T, G.Adj (f i) (g j)) : S.card + T.card < k := by
  have dis : Disjoint (S.map f) (T.map g) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp hv
    exact hd i j he.symm
  have edges : ∀ u ∈ S.map f, ∀ v ∈ T.map g, G.Adj u v := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact cross i hi j hj
  by_contra! hk
  apply h.mono hk (S.map f ∪ T.map g)
  refine ⟨?_, by rw [Finset.card_union_of_disjoint dis, Finset.card_map, Finset.card_map]⟩
  intro u hu v hv huv
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hs hu hv huv
  · exact edges u hu v hv
  · exact (edges v hv u hu).symm
  · exact ht hu hv huv

lemma noGluing {a b : ℕ} (size : a + b = 24)
    (test :
      ∀ (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b)) (D : Fin a → Finset (Fin b)),
        A.CliqueFree 3 → Aᶜ.CliqueFree 5 → B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
        (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i)) →
        (∀ (S : Finset (Fin a)) (T : Finset (Fin b)),
          Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
          ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) →
        (∀ i, ∀ j ∈ D i, ∃ (S : Finset (Fin a)) (T : Finset (Fin b)),
          Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
          ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j) →
        ∃ (S : Finset (Fin a)) (T : Finset (Fin b)),
          A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i)
    (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (h4 : G.CliqueFree 4) (h5 : Gᶜ.CliqueFree 5)
    (crit : ∀ v w, G.Adj v w → ∃ S : Finset (Fin 25), Gᶜ.IsNClique 3 S ∧
      ∀ u ∈ S, Gᶜ.Adj v u ∧ Gᶜ.Adj w u) (x : Fin 25) (hx : G.degree x = a) : False := by
  classical
  obtain ⟨f, g, hf, hg, cover⟩ := number G x hx size
  let A := G.comap f
  let B := G.comap g
  let C := fun i => Finset.univ.filter (fun j => G.Adj (f i) (g j))
  have mem (i) (j) : j ∈ C i ↔ G.Adj (f i) (g j) := by simp [C]
  have hd (i) (j) : f i ≠ g j := by
    intro he
    exact (hg j).2 (he ▸ hf i)
  let e : A ↪g G := SimpleGraph.Embedding.comap f G
  let r : B ↪g G := SimpleGraph.Embedding.comap g G
  let ec : Aᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  let rc : Bᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv r
  have ha : A.CliqueFree 3 := side G f x hf h4
  have hac : Aᶜ.CliqueFree 5 := CliqueFree.comap ec.isContained h5
  have hb : B.CliqueFree 4 := CliqueFree.comap r.isContained h4
  have hbc : Bᶜ.CliqueFree 4 := by
    have eq : Bᶜ = Gᶜ.comap g := by
      ext i j
      change (i ≠ j ∧ ¬ G.Adj (g i) (g j)) ↔ (g i ≠ g j ∧ ¬ G.Adj (g i) (g j))
      simp only [g.injective.ne_iff]
    rw [eq]
    exact side Gᶜ g x hg h5
  have hit (S : Finset (Fin a)) (T : Finset (Fin b))
      (hs : Aᶜ.IsClique ↑S) (ht : Bᶜ.IsClique ↑T) (hn : 5 ≤ S.card + T.card) :
      ∃ i ∈ S, ∃ j ∈ T, j ∈ C i := by
    by_contra! nope
    apply (Nat.not_lt_of_ge hn)
    apply mix Gᶜ f g hd h5 S T (send ec hs) (send rc ht)
    intro i hi j hj
    exact ⟨hd i j, fun h => nope i hi j hj ((mem i j).mpr h)⟩
  obtain ⟨D, sub, hits, tight⟩ := tighten A B C hit
  have misses (i) : ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i) := by
    obtain ⟨U, hu, avoid⟩ := crit x (f i) (hf i)
    obtain ⟨T, ht, he⟩ := pull G g U hu (fun y hy => cover y (avoid y hy).1)
    refine ⟨T, ht, Finset.disjoint_left.mpr ?_⟩
    intro j hj hj'
    have hy : g j ∈ U := he ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
    exact (avoid (g j) hy).2.2 ((mem i j).mp (sub i hj'))
  obtain ⟨S, T, hs, ht, hn, full⟩ := test A B D ha hac hb hbc misses hits tight
  apply (Nat.not_lt_of_ge hn)
  apply mix G f g hd h4 S T (send e hs) (send r ht)
  intro i hi j hj
  exact (mem i j).mp (sub i (full i hi hj))

def H1 : Prop :=
  ∀ (A : SimpleGraph (Fin 8)) (B : SimpleGraph (Fin 16)) (D : Fin 8 → Finset (Fin 16)),
    A.CliqueFree 3 → Aᶜ.CliqueFree 5 → B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i)) →
    (∀ (S : Finset (Fin 8)) (T : Finset (Fin 16)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) →
    (∀ i, ∀ j ∈ D i, ∃ (S : Finset (Fin 8)) (T : Finset (Fin 16)),
      Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
      ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j) →
    ∃ (S : Finset (Fin 8)) (T : Finset (Fin 16)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i

def H2 : Prop :=
  ∀ (A : SimpleGraph (Fin 10)) (B : SimpleGraph (Fin 14)) (D : Fin 10 → Finset (Fin 14)),
    A.CliqueFree 3 → Aᶜ.CliqueFree 5 → B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i)) →
    (∀ (S : Finset (Fin 10)) (T : Finset (Fin 14)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) →
    (∀ i, ∀ j ∈ D i, ∃ (S : Finset (Fin 10)) (T : Finset (Fin 14)),
      Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
      ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j) →
    ∃ (S : Finset (Fin 10)) (T : Finset (Fin 14)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i

def H3 : Prop :=
  ∀ (A : SimpleGraph (Fin 12)) (B : SimpleGraph (Fin 12)) (D : Fin 12 → Finset (Fin 12)),
    A.CliqueFree 3 → Aᶜ.CliqueFree 5 → B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    (∀ i, ∃ T, Bᶜ.IsNClique 3 T ∧ Disjoint T (D i)) →
    (∀ (S : Finset (Fin 12)) (T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S → Bᶜ.IsClique ↑T → 5 ≤ S.card + T.card →
      ∃ i ∈ S, ∃ j ∈ T, j ∈ D i) →
    (∀ i, ∀ j ∈ D i, ∃ (S : Finset (Fin 12)) (T : Finset (Fin 12)),
      Aᶜ.IsClique ↑S ∧ Bᶜ.IsClique ↑T ∧ 5 ≤ S.card + T.card ∧ i ∈ S ∧ j ∈ T ∧
      ∀ u ∈ S, ∀ v ∈ T, v ∈ D u → u = i ∧ v = j) →
    ∃ (S : Finset (Fin 12)) (T : Finset (Fin 12)),
      A.IsClique ↑S ∧ B.IsClique ↑T ∧ 4 ≤ S.card + T.card ∧ ∀ i ∈ S, T ⊆ D i

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3.H2 := by
  classical
  intro eight ten twelve F bad
  obtain ⟨G, h4, h5, crit⟩ := critical ⟨F, bad⟩
  obtain ⟨x, hx⟩ := evenRoot G h4 h5
  rcases hx with h | h | h
  · exact noGluing (a := 8) (b := 16) rfl eight G h4 h5 crit x h
  · exact noGluing (a := 10) (b := 14) rfl ten G h4 h5 crit x h
  · exact noGluing (a := 12) (b := 12) rfl twelve G h4 h5 crit x h

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1
