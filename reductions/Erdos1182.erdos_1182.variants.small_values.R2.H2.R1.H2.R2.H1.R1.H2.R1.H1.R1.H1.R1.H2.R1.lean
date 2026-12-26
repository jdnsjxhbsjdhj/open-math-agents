import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/365026
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# Reconstructing the three order-eighteen obstructions

This step in the order-ten calculation of Brandt, Brinkmann and Harmuth,
Table 2, uses the specific obstruction masks in the parent reduction.
Choose a vertex of maximum degree. If this is six, maximize also the number
of its neighbors of degree six. The other vertices split into the exterior
and an independent neighborhood. Each neighbor meets the exterior in a
distinct independent dominating set of size four or five.

Two finite tests remain. In H1 all degrees are five. Choose five distinct
maximal independent four-sets on the twelve exterior vertices and find a
placement of the ten labels. H2 has eleven exterior vertices. It asks only
for the exterior graph and the counts of the rows meeting each vertex.
The first integer of each profile has adjacency bits in positions 11*i+j.
The second has the frequency at vertex j in bits 3*j through 3*j+2.

We prove that these data force the entire graph. Check the 2048 possible
rows of each exterior. For suitable integer weights on its vertices exactly
six eligible rows score above the cutoff. Their total weight is prescribed
by the frequencies. Hence any realization uses precisely those six rows.
The last step checks a permutation to each original mask, whose upper
triangle is packed in the different order j*(j-1)/2+i for i < j.
-/

open SimpleGraph Finset
open scoped Classical
namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
namespace Fibres

/-- Number first the nonneighbors distinct from the center, then the center
and its neighbors. -/
lemma star (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj] (v : Fin 18)
    {n d : ℕ} (hv : P.degree v = d) (size : n + d + 1 = 18) :
    ∃ e : (Fin n ⊕ Option (Fin d)) ≃ Fin 18, e (.inr none) = v ∧
      (∀ i, ¬P.Adj v (e (.inl i))) ∧ (∀ i, P.Adj v (e (.inr (some i)))) := by
  let N := P.neighborFinset v
  let X := univ \ insert v N
  have cn : N.card = d := (P.card_neighborFinset_eq_degree v).trans hv
  have cx : X.card = n := by
    have out : v ∉ N := by simp [N]
    unfold X
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem out, cn,
      card_univ, Fintype.card_fin]
    omega
  let f := (equivFinOfCardEq cx).symm
  let g := (equivFinOfCardEq cn).symm
  let p : (Fin n ⊕ Option (Fin d)) → Fin 18 :=
    Sum.elim (fun i => (f i).val) (fun o => o.elim v (fun i => (g i).val))
  have onto : Function.Surjective p := by
    intro u
    by_cases he : u = v
    · exact ⟨.inr none, he.symm⟩
    by_cases hu : u ∈ N
    · obtain ⟨i, h⟩ := g.surjective ⟨u, hu⟩
      exact ⟨.inr (some i), congrArg Subtype.val h⟩
    have hX : u ∈ X := mem_sdiff.mpr ⟨mem_univ u, fun h =>
      (mem_insert.mp h).elim he hu⟩
    obtain ⟨i, h⟩ := f.surjective ⟨u, hX⟩
    exact ⟨.inl i, congrArg Subtype.val h⟩
  have bij := (Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨onto, by simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega⟩
  refine ⟨Equiv.ofBijective p bij, rfl, ?_, fun i => (P.mem_neighborFinset _ _).mp (g i).property⟩
  intro i h
  exact (mem_sdiff.mp (f i).property).2 (mem_insert_of_mem ((P.mem_neighborFinset _ _).mpr h))

/-- If a degree-six vertex exists, choose one with the most neighbors of
that same degree. -/
lemma center (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (lo : ∀ v, 5 ≤ P.degree v) (hi : ∀ v, P.degree v ≤ 6) :
    (∃ v, P.degree v = 6 ∧ ∀ u, P.degree u = 6 →
      ((P.neighborFinset u).filter (fun t => P.degree t = 6)).card ≤
      ((P.neighborFinset v).filter (fun t => P.degree t = 6)).card) ∨
    (∀ v, P.degree v = 5) := by
  by_cases six : ∃ x, P.degree x = 6
  · obtain ⟨x, hx⟩ := six
    let S := univ.filter (fun u => P.degree u = 6)
    let score (u : Fin 18) := ((P.neighborFinset u).filter (fun t => P.degree t = 6)).card
    obtain ⟨v, hv, best⟩ := exists_max_image S score
      ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
    exact Or.inl ⟨v, (mem_filter.mp hv).2, fun u hu => best u (mem_filter.mpr ⟨mem_univ u, hu⟩)⟩
  · right
    intro v
    have h : P.degree v ≠ 6 := fun h => six ⟨v, h⟩
    have := lo v
    have := hi v
    omega

/-- The neighbors of the center have distinct exterior supports. Each
support is independent and dominates the rest of the exterior. -/
lemma rows {n d : ℕ} (G : SimpleGraph (Fin n ⊕ Option (Fin d))) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (cm : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (tw : ∀ u v, (∀ x, G.Adj u x ↔ G.Adj v x) → u = v)
    (deg : ∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ d)
    (outside : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (inside : ∀ i, G.Adj (.inr none) (.inr (some i))) :
    let L := fun i => (Sum.inr (some i) : Fin n ⊕ Option (Fin d))
    let R := fun i => univ.filter (fun j => G.Adj (L i) (.inl j))
    (∀ i k, ¬G.Adj (L i) (L k)) ∧ Function.Injective R ∧
    (∀ i, 4 ≤ (R i).card ∧ (R i).card < d) ∧
    (∀ i, ∀ j ∈ R i, ∀ k ∈ R i, ¬G.Adj (.inl j) (.inl k)) ∧
    (∀ i j, j ∉ R i → ∃ k ∈ R i, G.Adj (.inl j) (.inl k)) ∧
    (∀ j, ∃ i, j ∈ R i) := by
  intro L R
  have mem (i j) : j ∈ R i ↔ G.Adj (L i) (.inl j) := by simp [R]
  have neg {v x y} (a : G.Adj v x) (b : G.Adj v y) : ¬G.Adj x y :=
    fun h => G.isIndepSet_neighborSet_of_triangleFree ht v a b h.ne h
  have sep (i k) : ¬G.Adj (L i) (L k) := neg (inside i) (inside k)
  refine ⟨sep, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k h
    have eq : L i = L k := by
      apply tw
      rintro (j | (_ | j))
      · rw [← mem, ← mem, h]
      · exact iff_of_true (inside i).symm (inside k).symm
      · exact iff_of_false (sep i j) (sep k j)
    exact Option.some.inj (Sum.inr.inj eq)
  · intro i
    let e : Fin n ↪ (Fin n ⊕ Option (Fin d)) := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
    have eq : G.neighborFinset (L i) = insert (.inr none) ((R i).map e) := by
      ext x
      rw [mem_neighborFinset]
      rcases x with j | (_ | j)
      · have app (k) : e k = .inl k := rfl
        simp [app, mem]
      · exact iff_of_true (inside i).symm (mem_insert_self _ _)
      · simp [e, show ¬G.Adj (L i) (.inr (some j)) from sep i j]
    have out : Sum.inr none ∉ (R i).map e := by simp [e]
    have hi := deg (L i)
    rw [← G.card_neighborFinset_eq_degree, eq, card_insert_of_notMem out, card_map] at hi
    omega
  · exact fun i j hj k hk => neg ((mem i j).mp hj) ((mem i k).mp hk)
  · intro i j hj
    obtain ⟨w, a, b⟩ := cm (L i) (.inl j) (by simp [L]) (mt (mem i j).mpr hj)
    rcases w with k | (_ | k)
    · exact ⟨k, (mem i k).mpr a, b⟩
    · exact (outside j b.symm).elim
    · exact (sep i k a).elim
  · intro j
    obtain ⟨w, a, b⟩ := cm (.inr none) (.inl j) (by simp) (outside j)
    rcases w with k | (_ | k)
    · exact (outside k a).elim
    · exact (a.ne rfl).elim
    · exact ⟨k, (mem k j).mpr b.symm⟩

/-- Transport the sparse independent sets and their singleton neighbors.
The ambient graphs are related by an arbitrary equivalence. -/
lemma data {V : Type} [Fintype V] [DecidableEq V]
    (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (no : ¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (f i) (f j))
    (ind : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 6)
    (tw : ∀ u v, (∀ x, P.Adj u x ↔ P.Adj v x) → u = v)
    (sing : ∀ S : Finset (Fin 18), S.card = 6 → P.IsIndepSet (S : Set (Fin 18)) →
      ((univ \ S).filter fun x => (S.filter (P.Adj x)).card = 1).card ≤ 3)
    (e : V ≃ Fin 18) :
    let G := P.comap e
    G.CliqueFree 3 ∧
    (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) ∧
    (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) ∧
    (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) ∧
    (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
      ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) ∧
    (∀ v, G.degree v = P.degree (e v)) ∧
    (∀ v, ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card =
      ((P.neighborFinset (e v)).filter (fun u => P.degree u = 6)).card) ∧
    ¬∃ f : Fin 10 ↪ V, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j) := by
  intro G
  have de (v) : G.degree v = P.degree (e v) := ((SimpleGraph.Iso.comap e P).degree_eq v).symm
  have send (S : Finset V) (h : G.IsIndepSet (S : Set V)) :
      P.IsIndepSet (↑(S.map e.toEmbedding) : Set (Fin 18)) := by
    intro i hi j hj ne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
    exact h hx hy (fun eq => ne (congrArg e eq))
  refine ⟨CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding P).isContained hm.1,
    ?_, ?_, ?_, ?_, de, ?_, ?_⟩
  · intro u v ne h
    obtain ⟨A, hu, hv, cu, cv⟩ :=
      P.exists_of_maximal_cliqueFree_not_adj (n := 2) hm (e.injective.ne ne) h
    have c := cu.card_eq
    rw [card_insert_of_notMem hu] at c
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨w, cu.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hu).symm,
      cv.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (ne_of_mem_of_not_mem hz hv).symm⟩
  · intro u v h
    apply e.injective
    apply tw
    intro x
    obtain ⟨t, rfl⟩ := e.surjective x
    exact h t
  · intro S h
    simpa only [card_map] using ind _ (send S h)
  · intro S c h
    apply le_trans _ (sing _ ((card_map _).trans c) (send S h))
    rw [← card_map (f := e.toEmbedding)]
    apply card_le_card
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    obtain ⟨vt, eq⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [mem_map_equiv, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
        (mem_sdiff.mp vt).2
    · rw [filter_map, card_map]
      exact eq
  · intro u
    have eq : ((G.neighborFinset u).filter (fun t => G.degree t = 6)).map e.toEmbedding =
        (P.neighborFinset (e u)).filter (fun t => P.degree t = 6) := by
      ext v
      obtain ⟨t, rfl⟩ := e.surjective v
      simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_filter, mem_neighborFinset, de]
      rfl
    rw [← eq, card_map]
  · rintro ⟨f, hf⟩
    exact no ⟨f.trans e.toEmbedding, hf⟩

/-- If the target tags all weigh strictly more than every available replacement,
a family of the same size and at least the target weight must be the target. -/
lemma force (R T : Finset (Finset (Fin 11))) (w : Fin 11 → ℤ) (b : ℤ)
    (sz : R.card = T.card)
    (lb : (∑ S ∈ T, ∑ j ∈ S, w j) ≤
      ∑ j : Fin 11, (((R.filter (fun S => j ∈ S)).card : ℤ) * w j))
    (hi : ∀ S ∈ T, b < ∑ j ∈ S, w j)
    (lo : ∀ S ∈ R, S ∉ T → (∑ j ∈ S, w j) ≤ b) : R = T := by
  let W (S : Finset (Fin 11)) := ∑ j ∈ S, w j
  have total : ∑ S ∈ T, W S ≤ ∑ S ∈ R, W S := by
    refine lb.trans_eq ?_
    calc
      _ = ∑ j : Fin 11, ∑ S ∈ R, if j ∈ S then w j else 0 := by
        apply sum_congr rfl
        intro j _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro S _
        rw [← sum_filter]
        simp [W]
  have equal : (R \ T).card = (T \ R).card := by
    rw [card_sdiff, card_sdiff, inter_comm T R, sz]
  by_contra ne
  obtain ⟨S, hS, out⟩ : ∃ S ∈ T, S ∉ R := by
    by_contra! h
    exact ne (eq_of_subset_of_card_le h sz.le).symm
  have less : ∑ S ∈ R \ T, W S < ∑ S ∈ T \ R, W S := by
    calc
      _ ≤ ∑ _S ∈ R \ T, b := sum_le_sum fun U h =>
        lo U (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
      _ = ∑ _S ∈ T \ R, b := by rw [sum_const, sum_const, equal]
      _ < _ := sum_lt_sum (fun U h => (hi U (mem_sdiff.mp h).1).le)
        ⟨S, mem_sdiff.mpr ⟨hS, out⟩, hi S hS⟩
  have left := sum_sdiff (s₁ := R ∩ T) (s₂ := R) inter_subset_left (f := W)
  have right := sum_sdiff (s₁ := R ∩ T) (s₂ := T) inter_subset_right (f := W)
  have eqR : R \ (R ∩ T) = R \ T := by ext; simp
  have eqT : T \ (R ∩ T) = T \ R := by ext; simp
  rw [eqR] at left
  rw [eqT] at right
  omega

open Finset SimpleGraph

/-- An independent dominating set has a one in precisely those positions
whose adjacency rows have no bit in common with the set. -/
private lemma bySupports (y : ℕ) (tags : Finset (Finset (Fin 11)))
    (check : ∀ l : Fin 32, ∀ h : Fin 64, let p := l.val + 32 * h.val
      (∀ i : Fin 11, p.testBit i.val = decide (p &&& (y >>> (11*i.val)) = 0)) →
      let T := univ.filter (fun i : Fin 11 => p.testBit i.val = true)
      T.card < 4 ∨ T ∈ tags)
    (S : Finset (Fin 11)) (hc : 4 ≤ S.card)
    (hi : ∀ i ∈ S, ∀ j ∈ S, y.testBit (11*i.val+j.val) = false)
    (hd : ∀ i, i ∉ S → ∃ j ∈ S, y.testBit (11*i.val+j.val) = true) : S ∈ tags := by
  let p := Nat.ofBits (fun i : Fin 11 => decide (i ∈ S))
  have bits (i : Fin 11) : p.testBit i.val = true ↔ i ∈ S := by simp [p, i.isLt]
  have row (i : Fin 11) :
      p.testBit i.val = decide (p &&& (y >>> (11*i.val)) = 0) := by
    rw [Bool.eq_iff_iff, bits, decide_eq_true_eq]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
      by_cases hj : j < 11
      · let k : Fin 11 := ⟨j, hj⟩
        by_cases hk : k ∈ S
        · rw [show y.testBit (11*i.val+j) = false from hi i h k hk, Bool.and_false]
        · have z : p.testBit j = false := Bool.eq_false_iff.mpr (fun e => hk ((bits k).mp e))
          rw [z, Bool.false_and]
      · simp only [p, Nat.testBit_ofBits, dif_neg hj, Bool.false_and]
    · intro z
      by_contra hn
      obtain ⟨j,hj,hbit⟩ := hd i hn
      have e := congrArg (fun x : ℕ => x.testBit j.val) z
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, (bits j).mpr hj,
        hbit, Bool.and_self, Nat.zero_testBit] at e
      contradiction
  have hp : p < 2048 := Nat.ofBits_lt_two_pow _
  have dec := check ⟨p%32, by omega⟩ ⟨p/32, by omega⟩
  dsimp only at dec
  rw [show p%32 + 32*(p/32) = p by omega] at dec
  have eq : univ.filter (fun i : Fin 11 => p.testBit i.val = true) = S := by
    ext i
    simp only [mem_filter, mem_univ, true_and, bits]
  have h := dec row
  rw [eq] at h
  exact h.resolve_left (not_lt.mpr hc)

set_option maxHeartbeats 2200000 in
lemma support0 (S : Finset (Fin 11)) (hc : 4 ≤ S.card)
    (hi : ∀ i ∈ S, ∀ j ∈ S, (292276065096782332756183954715051008 : ℕ).testBit (11*i.val+j.val) = false)
    (hd : ∀ i, i ∉ S → ∃ j ∈ S, (292276065096782332756183954715051008 : ℕ).testBit (11*i.val+j.val) = true) :
    S ∈ ({{0, 1, 2, 3, 4},
      {0, 1, 2, 5},
      {0, 5, 6, 7},
      {0, 1, 3, 6, 8},
      {0, 1, 5, 6, 8},
      {0, 2, 4, 7, 9},
      {0, 2, 5, 7, 9},
      {1, 2, 3, 4, 10},
      {1, 3, 8, 10},
      {2, 4, 9, 10}} : Finset (Finset (Fin 11))) := by
  refine bySupports _ _ ?_ S hc hi hd
  decide +kernel

set_option maxHeartbeats 2200000 in
lemma support2 (S : Finset (Fin 11)) (hc : 4 ≤ S.card)
    (hi : ∀ i ∈ S, ∀ j ∈ S, (19523137072434939938920509635822592 : ℕ).testBit (11*i.val+j.val) = false)
    (hd : ∀ i, i ∉ S → ∃ j ∈ S, (19523137072434939938920509635822592 : ℕ).testBit (11*i.val+j.val) = true) :
    S ∈ ({{0, 1, 2, 3},
      {0, 1, 2, 4, 5},
      {0, 1, 4, 6},
      {0, 1, 5, 7},
      {0, 1, 3, 6, 7},
      {0, 2, 4, 8},
      {0, 3, 6, 8},
      {0, 4, 6, 8},
      {0, 2, 5, 9},
      {0, 3, 7, 9},
      {0, 5, 7, 9},
      {0, 2, 3, 8, 9},
      {4, 6, 8, 10},
      {5, 7, 9, 10}} : Finset (Finset (Fin 11))) := by
  refine bySupports _ _ ?_ S hc hi hd
  decide +kernel

set_option maxHeartbeats 2200000 in
lemma support4 (S : Finset (Fin 11)) (hc : 4 ≤ S.card)
    (hi : ∀ i ∈ S, ∀ j ∈ S, (19664648474187145090135602617648640 : ℕ).testBit (11*i.val+j.val) = false)
    (hd : ∀ i, i ∉ S → ∃ j ∈ S, (19664648474187145090135602617648640 : ℕ).testBit (11*i.val+j.val) = true) :
    S ∈ ({{0, 1, 2, 3},
      {0, 1, 4, 5},
      {0, 1, 2, 4, 6},
      {0, 1, 3, 5, 7},
      {0, 1, 6, 7},
      {0, 2, 3, 8},
      {0, 2, 4, 8},
      {0, 3, 5, 8},
      {0, 4, 5, 8},
      {1, 2, 3, 9},
      {1, 2, 6, 9},
      {1, 3, 7, 9},
      {1, 6, 7, 9},
      {4, 5, 8, 10},
      {6, 7, 9, 10}} : Finset (Finset (Fin 11))) := by
  refine bySupports _ _ ?_ S hc hi hd
  decide +kernel

open Finset SimpleGraph

private lemma scoreBy (y c : ℕ) (R T U : Finset (Finset (Fin 11))) (w : Fin 11 → ℤ) (b : ℤ)
    (support : ∀ S : Finset (Fin 11), 4 ≤ S.card →
      (∀ i ∈ S, ∀ j ∈ S, y.testBit (11*i.val+j.val) = false) →
      (∀ i, i ∉ S → ∃ j ∈ S, y.testBit (11*i.val+j.val) = true) → S ∈ U)
    (sz : R.card = 6) (hc : ∀ S ∈ R, 4 ≤ S.card)
    (hi : ∀ S ∈ R, ∀ i ∈ S, ∀ j ∈ S, y.testBit (11*i.val+j.val) = false)
    (hd : ∀ S ∈ R, ∀ i, i ∉ S → ∃ j ∈ S, y.testBit (11*i.val+j.val) = true)
    (freq : ∀ j : Fin 11, (R.filter (fun S => j ∈ S)).card = (c >>> (3*j.val)) % 8)
    (six : T.card = 6)
    (lb : (∑ S ∈ T, ∑ j ∈ S, w j) ≤ ∑ j : Fin 11, (((c >>> (3*j.val)) % 8 : ℕ) : ℤ) * w j)
    (high : ∀ S ∈ T, b < ∑ j ∈ S, w j)
    (low : ∀ S ∈ U, S ∉ T → (∑ j ∈ S, w j) ≤ b) : R = T := by
  refine force R T w b (sz.trans six.symm) ?_ high ?_
  · simpa only [freq] using lb
  · intro S hS
    exact low S (support S (hc S hS) (hi S hS) (hd S hS))

lemma score0 (R : Finset (Finset (Fin 11))) (sz : R.card = 6)
    (hc : ∀ S ∈ R, 4 ≤ S.card)
    (hi : ∀ S ∈ R, ∀ i ∈ S, ∀ j ∈ S, (292276065096782332756183954715051008 : ℕ).testBit (11*i.val+j.val) = false)
    (hd : ∀ S ∈ R, ∀ i, i ∉ S → ∃ j ∈ S, (292276065096782332756183954715051008 : ℕ).testBit (11*i.val+j.val) = true)
    (freq : ∀ j : Fin 11, (R.filter (fun S => j ∈ S)).card = ((1380529957 : ℕ) >>> (3*j.val)) % 8) :
    R = ({{1, 2, 3, 4, 10},
      {0, 2, 5, 7, 9},
      {0, 2, 4, 7, 9},
      {0, 1, 5, 6, 8},
      {0, 1, 3, 6, 8},
      {0, 1, 2, 3, 4}} : Finset (Finset (Fin 11))) := by
  refine scoreBy _ _ R _ _ ![2, 1, 1, 2, 2, -1, 1, 0, 2, 2, -2] 3 support0
    sz hc hi hd freq ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma score2 (R : Finset (Finset (Fin 11))) (sz : R.card = 6)
    (hc : ∀ S ∈ R, 4 ≤ S.card)
    (hi : ∀ S ∈ R, ∀ i ∈ S, ∀ j ∈ S, (19523137072434939938920509635822592 : ℕ).testBit (11*i.val+j.val) = false)
    (hd : ∀ S ∈ R, ∀ i, i ∉ S → ∃ j ∈ S, (19523137072434939938920509635822592 : ℕ).testBit (11*i.val+j.val) = true)
    (freq : ∀ j : Fin 11, (R.filter (fun S => j ∈ S)).card = ((2454267612 : ℕ) >>> (3*j.val)) % 8) :
    R = ({{5, 7, 9, 10},
      {4, 6, 8, 10},
      {0, 2, 3, 8, 9},
      {0, 1, 3, 6, 7},
      {0, 1, 2, 4, 5},
      {0, 1, 2, 3}} : Finset (Finset (Fin 11))) := by
  refine scoreBy _ _ R _ _ ![-4, 3, 4, 4, 0, 2, 0, 1, -1, 0, 4] 2 support2
    sz hc hi hd freq ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma score4 (R : Finset (Finset (Fin 11))) (sz : R.card = 6)
    (hc : ∀ S ∈ R, 4 ≤ S.card)
    (hi : ∀ S ∈ R, ∀ i ∈ S, ∀ j ∈ S, (19664648474187145090135602617648640 : ℕ).testBit (11*i.val+j.val) = false)
    (hd : ∀ S ∈ R, ∀ i, i ∉ S → ∃ j ∈ S, (19664648474187145090135602617648640 : ℕ).testBit (11*i.val+j.val) = true)
    (freq : ∀ j : Fin 11, (R.filter (fun S => j ∈ S)).card = ((2454267611 : ℕ) >>> (3*j.val)) % 8) :
    R = ({{6, 7, 9, 10},
      {4, 5, 8, 10},
      {1, 2, 3, 9},
      {0, 2, 3, 8},
      {0, 1, 3, 5, 7},
      {0, 1, 2, 4, 6}} : Finset (Finset (Fin 11))) := by
  refine scoreBy _ _ R _ _ ![-2, -2, 5, 7, 5, 3, 5, 4, 0, 0, 4] 9 support4
    sz hc hi hd freq ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Given the family of rows, choose the permutation that identifies each row.
The finite certificate checks the edges separately on the two blocks. -/
lemma identify (G : SimpleGraph (Fin 11 ⊕ Option (Fin 6)))
    (out : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (ins : ∀ i, G.Adj (.inr none) (.inr (some i)))
    (free : ∀ i k, ¬G.Adj (.inr (some i)) (.inr (some k)))
    (z : Equiv.Perm (Fin 11)) (R : Fin 6 → Finset (Fin 11))
    (mr : ∀ i j, j ∈ R i ↔ G.Adj (.inr (some i)) (.inl (z j)))
    (m q : ℕ) (A : Fin 6 → Finset (Fin 11))
    (base : ∀ i j, G.Adj (.inl (z i)) (.inl (z j)) ↔ m.testBit (11*i.val+j.val) = true)
    (ha : ∀ i, A i ∈ univ.image R) (distinct : ∀ i j, A i = A j → i = j)
    (p : (Fin 11 ⊕ Option (Fin 6)) → Fin 18) (hp : ∀ i j, p i = p j → i = j)
    (h : let E := fun i j : Fin 18 => i.val ≠ j.val ∧ q.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val) = true
         (∀ i j : Fin 11, E (p (.inl i)) (p (.inl j)) ↔ m.testBit (11*i.val+j.val) = true) ∧
         (∀ i j, E (p (.inr (some i))) (p (.inl j)) ↔ j ∈ A i) ∧
         (∀ i k, ¬ E (p (.inr (some i))) (p (.inr (some k)))) ∧
         (∀ i, E (p (.inr none)) (p (.inr (some i)))) ∧
         (∀ j, ¬ E (p (.inr none)) (p (.inl j)))) :
    ∃ e : (Fin 11 ⊕ Option (Fin 6)) ≃ Fin 18, ∀ i j, G.Adj i j ↔ (e i).val ≠ (e j).val ∧
      q.testBit (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 +
        min (e i).val (e j).val) = true := by
  have hex (i) : ∃ k, R k = A i := by
    obtain ⟨k, _, hk⟩ := mem_image.mp (ha i)
    exact ⟨k, hk⟩
  choose k hk using hex
  have inj : Function.Injective k := fun i j h => distinct i j
    ((hk i).symm.trans ((congrArg R h).trans (hk j)))
  let t := Equiv.ofBijective k (Finite.injective_iff_bijective.mp inj)
  let f : Equiv.Perm (Fin 11 ⊕ Option (Fin 6)) := Equiv.sumCongr z (Equiv.optionCongr t)
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨fun {_ _} => hp _ _, by simp⟩)
  let E := fun i j : Fin 18 => i.val ≠ j.val ∧ q.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val) = true
  have symm (i j) : E i j ↔ E j i := by
    unfold E
    rw [ne_comm, max_comm i.val j.val, min_comm i.val j.val]
  obtain ⟨hY, hR, hN, hI, hO⟩ := h
  have row (i j) : G.Adj (f (.inr (some i))) (f (.inl j)) ↔
      E (p (.inr (some i))) (p (.inl j)) := by
    exact (mr (k i) j).symm.trans (by rw [hk i]; exact (hR i j).symm)
  refine ⟨f.symm.trans e, ?_⟩
  intro x y
  obtain ⟨i, rfl⟩ := f.surjective x
  obtain ⟨j, rfl⟩ := f.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change G.Adj (f i) (f j) ↔ E (p i) (p j)
  rcases i with i | (_ | i) <;> rcases j with j | (_ | j)
  · exact (base i j).trans (hY i j).symm
  · exact iff_of_false (fun h => out _ h.symm) (fun h => hO i ((symm _ _).mp h))
  · exact (G.adj_comm _ _).trans ((row j i).trans (symm _ _))
  · exact iff_of_false (out _) (hO j)
  · exact iff_of_false (fun e => e.ne rfl) (fun h => h.1 rfl)
  · exact iff_of_true (ins (k j)) (hI j)
  · exact row i j
  · exact iff_of_true (ins (k i)).symm ((symm _ _).mp (hI i))
  · exact iff_of_false (free _ _) (hN i j)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma finish0 (G : SimpleGraph (Fin 11 ⊕ Option (Fin 6)))
    (out : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (ins : ∀ i, G.Adj (.inr none) (.inr (some i)))
    (free : ∀ i k, ¬G.Adj (.inr (some i)) (.inr (some k)))
    (z : Equiv.Perm (Fin 11)) (R : Fin 6 → Finset (Fin 11))
    (mr : ∀ i j, j ∈ R i ↔ G.Adj (.inr (some i)) (.inl (z j)))
    (base : ∀ i j, G.Adj (.inl (z i)) (.inl (z j)) ↔
      (292276065096782332756183954715051008 : ℕ).testBit (11*i.val+j.val) = true)
    (eq : univ.image R = {{1,2,3,4,10}, {0,2,5,7,9}, {0,2,4,7,9}, {0,1,5,6,8}, {0,1,3,6,8}, {0,1,2,3,4}}) :
    ∃ q ∈ ([0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0x46194a2564640e115266142d14dc0303122121] : List ℕ),
      ∃ e : (Fin 11 ⊕ Option (Fin 6)) ≃ Fin 18, ∀ i j, G.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 + min (e i).val (e j).val)=true := by
  refine ⟨0x46194a2564640e115266142d14dc0303122121, by decide, identify G out ins free z R mr
    292276065096782332756183954715051008 0x46194a2564640e115266142d14dc0303122121
    ![{1,2,3,4,10}, {0,2,5,7,9}, {0,2,4,7,9}, {0,1,5,6,8}, {0,1,3,6,8}, {0,1,2,3,4}] base ?_ ?_ (Sum.elim ![10,4,6,12,16,0,14,15,9,8,1]
      (fun i => i.elim 3 ![11,13,5,17,7,2])) ?_ ?_⟩
  · rw [eq]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma finish2 (G : SimpleGraph (Fin 11 ⊕ Option (Fin 6)))
    (out : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (ins : ∀ i, G.Adj (.inr none) (.inr (some i)))
    (free : ∀ i k, ¬G.Adj (.inr (some i)) (.inr (some k)))
    (z : Equiv.Perm (Fin 11)) (R : Fin 6 → Finset (Fin 11))
    (mr : ∀ i j, j ∈ R i ↔ G.Adj (.inr (some i)) (.inl (z j)))
    (base : ∀ i j, G.Adj (.inl (z i)) (.inl (z j)) ↔
      (19523137072434939938920509635822592 : ℕ).testBit (11*i.val+j.val) = true)
    (eq : univ.image R = {{5,7,9,10}, {4,6,8,10}, {0,2,3,8,9}, {0,1,3,6,7}, {0,1,2,4,5}, {0,1,2,3}}) :
    ∃ q ∈ ([0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0x46194a2564640e115266142d14dc0303122121] : List ℕ),
      ∃ e : (Fin 11 ⊕ Option (Fin 6)) ≃ Fin 18, ∀ i j, G.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 + min (e i).val (e j).val)=true := by
  refine ⟨0x9a056606c244428c22514a45243c0186141121, by decide, identify G out ins free z R mr
    19523137072434939938920509635822592 0x9a056606c244428c22514a45243c0186141121
    ![{5,7,9,10}, {4,6,8,10}, {0,2,3,8,9}, {0,1,3,6,7}, {0,1,2,4,5}, {0,1,2,3}] base ?_ ?_ (Sum.elim ![0,11,12,15,5,8,4,6,3,7,17]
      (fun i => i.elim 16 ![9,2,13,14,10,1])) ?_ ?_⟩
  · rw [eq]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma finish4 (G : SimpleGraph (Fin 11 ⊕ Option (Fin 6)))
    (out : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (ins : ∀ i, G.Adj (.inr none) (.inr (some i)))
    (free : ∀ i k, ¬G.Adj (.inr (some i)) (.inr (some k)))
    (z : Equiv.Perm (Fin 11)) (R : Fin 6 → Finset (Fin 11))
    (mr : ∀ i j, j ∈ R i ↔ G.Adj (.inr (some i)) (.inl (z j)))
    (base : ∀ i j, G.Adj (.inl (z i)) (.inl (z j)) ↔
      (19664648474187145090135602617648640 : ℕ).testBit (11*i.val+j.val) = true)
    (eq : univ.image R = {{6,7,9,10}, {4,5,8,10}, {1,2,3,9}, {0,2,3,8}, {0,1,3,5,7}, {0,1,2,4,6}}) :
    ∃ q ∈ ([0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0x46194a2564640e115266142d14dc0303122121] : List ℕ),
      ∃ e : (Fin 11 ⊕ Option (Fin 6)) ≃ Fin 18, ∀ i j, G.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 + min (e i).val (e j).val)=true := by
  refine ⟨0x1026c0193542ab0d45282965528b8020808400c, by decide, identify G out ins free z R mr
    19664648474187145090135602617648640 0x1026c0193542ab0d45282965528b8020808400c
    ![{6,7,9,10}, {4,5,8,10}, {1,2,3,9}, {0,2,3,8}, {0,1,3,5,7}, {0,1,2,4,6}] base ?_ ?_ (Sum.elim ![2,0,11,13,6,5,8,7,16,17,15]
      (fun i => i.elim 14 ![9,4,3,1,12,10])) ?_ ?_⟩
  · rw [eq]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Relabel an exterior profile. The frequency counts carry over to the
set of rows because no two rows are equal. -/
lemma solve (G : SimpleGraph (Fin 11 ⊕ Option (Fin 6))) [DecidableRel G.Adj]
    (out : ∀ j, ¬G.Adj (.inr none) (.inl j))
    (ins : ∀ i, G.Adj (.inr none) (.inr (some i)))
    (free : ∀ i k, ¬G.Adj (.inr (some i)) (.inr (some k)))
    (B : Fin 6 → Finset (Fin 11))
    (mem : ∀ i j, j ∈ B i ↔ G.Adj (.inr (some i)) (.inl j))
    (inj : Function.Injective B)
    (size : ∀ i, 4 ≤ (B i).card ∧ (B i).card < 6)
    (ind : ∀ i, ∀ j ∈ B i, ∀ k ∈ B i, ¬G.Adj (.inl j) (.inl k))
    (dom : ∀ i j, j ∉ B i → ∃ k ∈ B i, G.Adj (.inl j) (.inl k))
    (p : ℕ × ℕ) (hp : p ∈ [(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)])
    (z : Equiv.Perm (Fin 11))
    (base : ∀ i j, G.Adj (.inl (z i)) (.inl (z j)) ↔ p.1.testBit (11*i.val+j.val) = true)
    (freq : ∀ j, (univ.filter (fun i => z j ∈ B i)).card = (p.2 >>> (3*j.val)) % 8) :
    ∃ q ∈ ([0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0x46194a2564640e115266142d14dc0303122121] : List ℕ),
      ∃ e : (Fin 11 ⊕ Option (Fin 6)) ≃ Fin 18, ∀ i j, G.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (max (e i).val (e j).val * (max (e i).val (e j).val - 1) / 2 + min (e i).val (e j).val)=true := by
  let R := fun i => (B i).map z.symm.toEmbedding
  have re (i j) : j ∈ R i ↔ z j ∈ B i := mem_map_equiv
  have mr (i j) : j ∈ R i ↔ G.Adj (.inr (some i)) (.inl (z j)) := (re i j).trans (mem _ _)
  have ir : Function.Injective R := by
    intro i j h
    apply inj
    ext x
    obtain ⟨u, rfl⟩ := z.surjective x
    rw [← re, ← re, h]
  let U := univ.image R
  have sz : U.card = 6 := (card_image_of_injective _ ir).trans (by simp)
  have hc : ∀ S ∈ U, 4 ≤ S.card := by
    intro S h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (size i).1.trans (card_map _).ge
  have hi : ∀ S ∈ U, ∀ i ∈ S, ∀ j ∈ S, p.1.testBit (11*i.val+j.val) = false := by
    intro S h i hi j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    exact Bool.eq_false_iff.mpr (fun ht =>
      ind k _ ((re _ _).mp hi) _ ((re _ _).mp hj) ((base i j).mpr ht))
  have hd : ∀ S ∈ U, ∀ i, i ∉ S → ∃ j ∈ S, p.1.testBit (11*i.val+j.val) = true := by
    intro S h i hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    obtain ⟨y, hy, e⟩ := dom k (z i) (fun e => hi ((re k i).mpr e))
    obtain ⟨j, rfl⟩ := z.surjective y
    exact ⟨j, (re k j).mpr hy, (base i j).mp e⟩
  have hf (j : Fin 11) : (U.filter (fun S => j ∈ S)).card = (p.2 >>> (3*j.val)) % 8 := by
    unfold U
    rw [filter_image, card_image_of_injective _ ir]
    simpa only [re] using freq j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact finish0 G out ins free z R mr base (score0 U sz hc hi hd hf)
  · exact finish2 G out ins free z R mr base (score2 U sz hc hi hd hf)
  · exact finish4 G out ins free z R mr base (score4 U sz hc hi hd hf)

end Fibres

open Fibres

def H1 : Prop :=
  let V := Fin 12 ⊕ Option (Fin 5)
  let o : V := .inr none
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let R := fun i => univ.filter (fun j => G.Adj (a i) (x j))
  (∀ j, ¬G.Adj o (x j)) → (∀ i, G.Adj o (a i)) →
  (∀ i k, ¬G.Adj (a i) (a k)) → Function.Injective R →
  (∀ i, 4 ≤ (R i).card ∧ (R i).card < 5) →
  (∀ i, ∀ j ∈ R i, ∀ k ∈ R i, ¬G.Adj (x j) (x k)) →
  (∀ i j, j ∉ R i → ∃ k ∈ R i, G.Adj (x j) (x k)) →
  (∀ j, ∃ i, j ∈ R i) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
    ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) →
  (∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 5) →
  ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)

def H2 : Prop :=
  let V := Fin 11 ⊕ Option (Fin 6)
  let o : V := .inr none
  let a := fun i => (Sum.inr (some i) : V)
  let x := fun j => (Sum.inl j : V)
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let R := fun i => univ.filter (fun j => G.Adj (a i) (x j))
  (∀ j, ¬G.Adj o (x j)) → (∀ i, G.Adj o (a i)) →
  (∀ i k, ¬G.Adj (a i) (a k)) → Function.Injective R →
  (∀ i, 4 ≤ (R i).card ∧ (R i).card < 6) →
  (∀ i, ∀ j ∈ R i, ∀ k ∈ R i, ¬G.Adj (x j) (x k)) →
  (∀ i j, j ∉ R i → ∃ k ∈ R i, G.Adj (x j) (x k)) →
  (∀ j, ∃ i, j ∈ R i) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ u v, (∀ t, G.Adj u t ↔ G.Adj v t) → u = v) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  (∀ S : Finset V, S.card = 6 → G.IsIndepSet (S : Set V) →
    ((univ \ S).filter fun v => (S.filter (G.Adj v)).card = 1).card ≤ 3) →
  (∀ u, 5 ≤ G.degree u ∧ G.degree u ≤ 6) →
  (∀ v, G.degree v = 6 → ((G.neighborFinset v).filter (fun u => G.degree u = 6)).card ≤
    ((G.neighborFinset o).filter (fun u => G.degree u = 6)).card) →
  (¬∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)) →
  ∃ p ∈ ([(292276065096782332756183954715051008,1380529957),
          (19523137072434939938920509635822592,2454267612),
          (19664648474187145090135602617648640,2454267611)] : List (ℕ × ℕ)),
    ∃ z : Equiv.Perm (Fin 11),
      (∀ i j, G.Adj (x (z i)) (x (z j)) ↔ p.1.testBit (11*i.val+j.val) = true) ∧
      ∀ j, (univ.filter (fun i => z j ∈ R i)).card = (p.2 >>> (3*j.val)) % 8

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro regular peak
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2
  intro c P hm no ind bounds tw lo sing _
  have hi (u) := (bounds u).2
  rcases center P lo hi with ⟨v, hv, best⟩ | allFive
  · obtain ⟨e, rfl, out, ins⟩ := star P v (n := 11) hv (by decide)
    let G := P.comap e
    obtain ⟨ht, cm, twin, small, single, de, count, avoid⟩ :=
      data P hm no ind tw sing e
    have deg (u) : 5 ≤ G.degree u ∧ G.degree u ≤ 6 := by
      rw [de]
      exact ⟨lo _, hi _⟩
    have top (u) (h : G.degree u = 6) :
        ((G.neighborFinset u).filter (fun t => G.degree t = 6)).card ≤
        ((G.neighborFinset (.inr none)).filter (fun t => G.degree t = 6)).card := by
      rw [count, count]
      exact best _ ((de u).symm.trans h)
    obtain ⟨free, inj, sizes, stable, dom, cover⟩ := rows G ht cm twin deg out ins
    obtain ⟨p, hp, z, base, freq⟩ :=
      peak G out ins free inj sizes stable dom cover ht cm twin small single deg top avoid
    let B := fun i => univ.filter (fun j => G.Adj (.inr (some i)) (.inl j))
    obtain ⟨q, hq, f, hf⟩ := solve G out ins free B (by simp [B]) inj sizes stable dom
      p hp z base freq
    refine ⟨q, hq, e.symm.trans f, ?_⟩
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact hf i j
  · obtain ⟨e, eo, out, ins⟩ := star P 0 (n := 12) (allFive 0) (by decide)
    rw [← eo] at out ins
    let G := P.comap e
    obtain ⟨ht, cm, twin, small, single, de, _, avoid⟩ :=
      data P hm no ind tw sing e
    have deg (u) : 5 ≤ G.degree u ∧ G.degree u ≤ 5 := by
      rw [de, allFive]
      exact ⟨le_rfl, le_rfl⟩
    obtain ⟨free, inj, sizes, stable, dom, cover⟩ := rows G ht cm twin deg out ins
    exact (avoid (regular G out ins free inj sizes stable dom cover ht cm twin small single deg)).elim

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
