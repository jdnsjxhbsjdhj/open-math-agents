import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374095
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# Sparse exterior graphs for the order-ten placement

Choose an independent seven-set of minimum degree sum and write X for
its eleven-vertex complement. A small support is a neighborhood in the
seven-set of cardinality at most two. For any three small supports the
sorted three-bit rows give a placement unless the supports are disjoint
pairs. This forces at least 29 cross edges, leaving at most 17 in X.

The four remaining searches concern X with 0–11, 12–13, 14–15 and 16–17
edges. For each X one can generate the maximal independent subsets as
candidate rows, keeping only rows that intersect pairwise. There is a
local compatibility test before enumerating seven rows. For each pair,
add its two independent vertices to X and discard the pair if this
thirteen-vertex graph already gives a placement. Equal rows are allowed.

The goals ask for specific incidence patterns of three vertices against
an independent seven-set. The last three searches use the original
seven-set. The first allows replacing it. For example take X with
adjacency masks 6,9,17,34,36,24,1408,576,576,384,64 and sorted row
masks 601,614,1420,1426,1441,1561,1574. Number X first starting at zero.
The seven-set 0,3,4,7,8,12,17 gives pattern 14356482 after reordering.
The eight pattern-to-placement maps are checked below. The searches
for these patterns remain separate hypotheses.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset

namespace Triples17

-- The missing edge of the exterior triple is opposite q. Common neighbors
-- in the seven-set exclude further edges. Labels 0..2 encode the triple,
-- and labels 3..9 encode the independent set, in increasing row order.
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
private lemma place (r : Fin 7 → ℕ) (lt : ∀ i, r i < 8) (hs : Monotone r)
    (h0 : r 0 = 0) (h1 : r 1 = 0)
    (size : ∀ i : Fin 3, let S := univ.filter (fun j => (r j).testBit i.val = true)
      1 ≤ S.card ∧ S.card ≤ 2) (q : Fin 3) :
    ∃ f : Fin 10 ↪ (Fin 3 ⊕ Fin 7), ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      ¬(match f i, f j with
        | .inl x, .inl y => (x = q ∨ y = q) ∧
          ∀ z, ¬ ((r z).testBit x.val = true ∧ (r z).testBit y.val = true)
        | .inl x, .inr z | .inr z, .inl x => (r z).testBit x.val = true
        | .inr _, .inr _ => False) := by
  let data : List (ℕ × ℕ × ℕ × ℕ) :=
    [
      (28672, 4387652910, 4387652910, 4387652910),
      (25088, 4376859210, 4376859210, 4376859210),
      (29184, 4376852910, 4376852910, 4376852910),
      (21504, 4387962510, 4387962510, 4387962510),
      (29696, 4387652910, 4387652910, 4387652910),
      (17920, 4376529810, 4376952810, 4397861520),
      (22016, 4376952810, 4376952810, 4376952810),
      (26112, 4376529810, 4376529810, 4376529810),
      (30208, 4376851920, 4376851920, 4376851920),
      (30720, 4376852910, 4376852910, 4376852910),
      (27136, 4376852910, 4376852910, 4376852910),
      (31232, 4376852910, 4376852910, 4376852910),
      (31744, 4372961850, 4372961850, 4372961850),
      (32256, 4372961850, 4372961850, 4372961850),
      (25152, 4365879210, 4365879210, 4365879210),
      (17472, 4389765210, 4389765210, 4389765210),
      (21568, 4386972510, 4386972510, 4386972510),
      (25664, 4386759210, 4386759210, 4386759210),
      (29760, 4386752910, 4386752910, 4386752910),
      (17984, 4365729810, 4365972810, 4396871520),
      (26176, 4365729810, 4365729810, 4365729810),
      (26688, 4368759210, 4368759210, 4368759210),
      (30784, 4365872910, 4365872910, 4365872910),
      (27200, 4365872910, 4365872910, 4365872910),
      (27712, 4369278150, 4369278150, 4369278150),
      (31808, 4362971850, 4362971850, 4362971850),
      (21632, 4386952710, 4386952710, 4386952710),
      (18048, 4376529810, 4376952810, 4396871520),
      (22144, 4376952810, 4376952810, 4376952810),
      (22656, 4376982510, 4376982510, 4376982510),
      (30848, 4376852910, 4376852910, 4376852910),
      (23168, 4376982510, 4376982510, 4376982510),
      (27264, 4376852910, 4376852910, 4376852910),
      (31360, 4376852910, 4376852910, 4376852910),
      (18112, 4396871520, 4396871520, 4396871520),
      (18624, 4369258710, 4365982710, 4396751820),
      (22720, 4365982710, 4365982710, 4365982710),
      (26816, 4368259710, 4368259710, 4368259710),
      (30912, 4386751920, 4386751920, 4386751920),
      (27328, 4362971850, 4362971850, 4362971850),
      (17480, 4389765210, 4389765210, 4389765210),
      (25672, 4385769210, 4385769210, 4385769210),
      (26696, 4358769210, 4358769210, 4358769210),
      (27720, 4359278160, 4359278160, 4359278160),
      (17544, 4389657210, 4389657210, 4389657210),
      (21640, 4385962710, 4385962710, 4385962710),
      (18056, 4375629810, 4375962810, 4395871620),
      (18568, 4379658210, 4379658210, 4379658210),
      (22664, 4375982610, 4375982610, 4375982610),
      (26760, 4378659210, 4378659210, 4378659210),
      (30856, 4375862910, 4375862910, 4375862910),
      (27272, 4375862910, 4375862910, 4375862910),
      (18632, 4359268710, 4395761820, 4395761820),
      (26824, 4358269710, 4358269710, 4358269710),
      (22672, 4375982610, 4375982610, 4375982610),
      (23184, 4375982610, 4375982610, 4375982610),
      (18640, 4369258710, 4365982710, 4395761820),
      (22736, 4365982710, 4365982710, 4365982710),
      (18648, 4395761820, 4395761820, 4395761820),
      (17545, 4389657210, 4389657210, 4389657210),
      (18569, 4379658210, 4379658210, 4379658210),
      (26761, 4378659210, 4378659210, 4378659210),
      (18577, 4379258610, 4359768201, 4359768201),
      (22673, 4372956810, 4358769201, 4358769201),
      (18641, 4369258710, 4359268701, 4356987102)]
  let assignment (s : Fin 7 → ℕ) (v : Fin 3) (i : Fin 10) : Fin 3 ⊕ Fin 7 :=
    let key := s 2 + 8*s 3 + 64*s 4 + 512*s 5 + 4096*s 6
    let cod := match data.lookup key with
      | none => 0
      | some (a,b,c) => if v = 0 then a else if v = 1 then b else c
    let t := cod / 10^i.val % 10
    if h : t < 3 then .inl ⟨t,h⟩ else .inr (Fin.ofNat 7 (t-3))
  let test (s : Fin 7 → ℕ) (v : Fin 3) :
      (Fin 3 ⊕ Fin 7) → (Fin 3 ⊕ Fin 7) → Bool
    | .inl x, .inl y => decide ((x = v ∨ y = v) ∧
        ∀ z, ¬ ((s z).testBit x.val = true ∧ (s z).testBit y.val = true))
    | .inl x, .inr z | .inr z, .inl x => (s z).testBit x.val
    | .inr _, .inr _ => false
  let good (s : Fin 7 → ℕ) (v : Fin 3) : Prop :=
    ∀ i j : Fin 10, i < j → assignment s v i ≠ assignment s v j ∧
      ((72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
       test s v (assignment s v i) (assignment s v j) ≠ true)
  have all : ∀ a b : Fin 8, a ≤ b → ∀ c : Fin 8, b ≤ c →
      ∀ d : Fin 8, c ≤ d → ∀ e : Fin 8, d ≤ e →
      let s : Fin 7 → ℕ := ![0,0,a.val,b.val,c.val,d.val,e.val]
      (∀ i : Fin 3, let S := univ.filter (fun j => (s j).testBit i.val = true)
        1 ≤ S.card ∧ S.card ≤ 2) → ∀ v, good s v := by
    unfold good test assignment data
    decide +kernel
  have eq : r = ![0,0,r 2,r 3,r 4,r 5,r 6] := by
    funext i
    fin_cases i <;> simp [h0,h1]
  have h := all ⟨r 2, lt _⟩ ⟨r 3, lt _⟩ (hs (by decide : (2 : Fin 7) ≤ 3))
    ⟨r 4, lt _⟩ (hs (by decide : (3 : Fin 7) ≤ 4))
    ⟨r 5, lt _⟩ (hs (by decide : (4 : Fin 7) ≤ 5))
    ⟨r 6, lt _⟩ (hs (by decide : (5 : Fin 7) ≤ 6))
  dsimp only at h
  rw [← eq] at h
  have pair := h size q
  have inj : Function.Injective (assignment r q) := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact ((pair i j h).1 e).elim
    · exact h
    · exact ((pair j i h).1 e.symm).elim
  refine ⟨⟨assignment r q, inj⟩, ?_⟩
  intro i j hij bit
  have no := (pair i j hij).2 bit
  simp only [Function.Embedding.coeFn_mk]
  generalize assignment r q i = x at no ⊢
  generalize assignment r q j = y at no ⊢
  rcases x with a | a <;> rcases y with b | b
  · exact fun h => no (decide_eq_true h)
  · exact no
  · exact no
  · exact fun h => h

lemma fit (P : SimpleGraph (Fin 3 ⊕ Fin 7)) [DecidableRel P.Adj]
    (ht : P.CliqueFree 3)
    (hind : ∀ i j : Fin 7, ¬P.Adj (.inr i) (.inr j))
    (bounds : ∀ i : Fin 3, let S := univ.filter (fun j : Fin 7 => P.Adj (.inl i) (.inr j))
      1 ≤ S.card ∧ S.card ≤ 2)
    (two : ∃ a b : Fin 7, a ≠ b ∧ ∀ i : Fin 3,
      ¬P.Adj (.inl i) (.inr a) ∧ ¬P.Adj (.inl i) (.inr b)) :
    ∃ f : Fin 10 ↪ (Fin 3 ⊕ Fin 7), ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      ¬P.Adj (f i) (f j) := by
  let tag (j : Fin 7) := Nat.ofBits (fun i : Fin 3 => decide (P.Adj (.inl i) (.inr j)))
  let t := Tuple.sort tag
  let r (j : Fin 7) := tag (t j)
  have mono : Monotone r := Tuple.monotone_sort tag
  have hr (i : Fin 3) (j : Fin 7) : (r j).testBit i.val = true ↔ P.Adj (.inl i) (.inr (t j)) := by
    simp [r,tag,i.isLt]
  have size (i : Fin 3) : let S := univ.filter (fun j => (r j).testBit i.val = true)
      1 ≤ S.card ∧ S.card ≤ 2 := by
    have eq : (univ.filter (fun j : Fin 7 => (r j).testBit i.val = true)).card =
        (univ.filter (fun j : Fin 7 => P.Adj (.inl i) (.inr j))).card := by
      apply Finset.card_equiv t
      intro j
      simp [hr]
    dsimp only
    rw [eq]
    exact bounds i
  obtain ⟨a,b,d,zero⟩ := two
  have z (j : Fin 7) (empty : ∀ i : Fin 3, ¬P.Adj (.inl i) (.inr j)) : r (t.symm j) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 3
    · exact Bool.eq_false_iff.mpr fun e =>
        empty ⟨k,hk⟩ (by simpa using (hr ⟨k,hk⟩ _).mp e)
    · exact Nat.testBit_lt_two_pow ((show r (t.symm j) < 2^3 from Nat.ofBits_lt_two_pow _).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
  have za := z a fun i => (zero i).1
  have zb := z b fun i => (zero i).2
  have z1 : r 1 = 0 := by
    have hneq := t.symm.injective.ne d
    by_cases h : (1 : Fin 7) ≤ t.symm a
    · exact Nat.eq_zero_of_le_zero ((mono h).trans_eq za)
    · exact Nat.eq_zero_of_le_zero ((mono (by omega : (1 : Fin 7) ≤ t.symm b)).trans_eq zb)
  have z0 : r 0 = 0 := Nat.eq_zero_of_le_zero ((mono (by decide : (0 : Fin 7) ≤ 1)).trans_eq z1)
  have star : ∃ q : Fin 3, ∀ x y : Fin 3, P.Adj (.inl x) (.inl y) → x = q ∨ y = q := by
    by_cases h01 : P.Adj (.inl 0) (.inl 1)
    · by_cases h02 : P.Adj (.inl 0) (.inl 2)
      · have h12 : ¬P.Adj (.inl 1) (.inl 2) :=
          fun e => ht _ (is3Clique_triple_iff.mpr ⟨h01,h02,e⟩)
        refine ⟨0,?_⟩
        intro x y e
        fin_cases x <;> fin_cases y <;>
          first | exact (e.ne rfl).elim | exact (h12 e).elim | exact (h12 e.symm).elim | decide
      · refine ⟨1,?_⟩
        intro x y e
        fin_cases x <;> fin_cases y <;>
          first | exact (e.ne rfl).elim | exact (h02 e).elim | exact (h02 e.symm).elim | decide
    · refine ⟨2,?_⟩
      intro x y e
      fin_cases x <;> fin_cases y <;>
        first | exact (e.ne rfl).elim | exact (h01 e).elim | exact (h01 e.symm).elim | decide
  obtain ⟨q,hq⟩ := star
  obtain ⟨f,hf⟩ := place r (fun j => Nat.ofBits_lt_two_pow _) mono z0 z1 size q
  let g := Equiv.sumCongr (Equiv.refl (Fin 3)) t
  refine ⟨f.trans g.toEmbedding, ?_⟩
  intro i j hij bit e
  have no := hf i j hij bit
  change P.Adj (g (f i)) (g (f j)) at e
  generalize f i = x at e no
  generalize f j = y at e no
  rcases x with a | a <;> rcases y with b | b
  · change P.Adj (.inl a) (.inl b) at e
    apply no
    refine ⟨hq a b e, ?_⟩
    rintro k ⟨ha,hb⟩
    exact ht _ (is3Clique_triple_iff.mpr ⟨e,(hr a k).mp ha,(hr b k).mp hb⟩)
  · exact no ((hr a b).mpr e)
  · exact no ((hr b a).mpr e.symm)
  · exact hind _ _ e

end Triples17

namespace Count17

/-- Among independent seven-sets choose one with minimum total incidence.
Number the exterior arbitrarily and sort the seven vertices by their rows. -/
lemma minimal (G : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel G.Adj]
    (ind : ∀ i j : Fin 7, ¬G.Adj (.inl i) (.inl j)) :
    ∃ e : (Fin 7 ⊕ Fin 11) ≃ (Fin 7 ⊕ Fin 11),
      let H := G.comap e
      let F := fun i : Fin 7 => univ.filter (fun j : Fin 11 => H.Adj (.inl i) (.inr j))
      (∀ i j : Fin 7, ¬H.Adj (.inl i) (.inl j)) ∧
      Monotone (fun i => ∑ j ∈ F i, (2:ℕ)^j.val) ∧
      ∀ a : Fin 7 ↪ (Fin 7 ⊕ Fin 11), (∀ i j, ¬H.Adj (a i) (a j)) →
        (∑ i : Fin 7, H.degree (.inl i)) ≤ ∑ i, H.degree (a i) := by
  classical
  let V := Fin 7 ⊕ Fin 11
  let score (a : Fin 7 ↪ V) := ∑ i, G.degree (a i)
  let I (m : ℕ) := ∃ a : Fin 7 ↪ V, (∀ i j, ¬G.Adj (a i) (a j)) ∧ score a = m
  let left : Fin 7 ↪ V := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  have ex : ∃ m, I m := ⟨score left, left, ind, rfl⟩
  obtain ⟨a, ha, best⟩ := Nat.find_spec ex
  let W := univ \ univ.map a
  have card : W.card = 11 := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _), card_map, card_univ, card_univ]
    simp [V]
  let z := (equivFinOfCardEq card).symm
  let row (i) := univ.filter (fun j => G.Adj (a i) (z j).val)
  let key (i) := ∑ j ∈ row i, (2:ℕ)^j.val
  let σ := Tuple.sort key
  let p : V → V := Sum.elim (fun i => a (σ i)) (fun j => (z j).val)
  have onto : Function.Surjective p := by
    intro v
    by_cases hv : v ∈ univ.map a
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hv
      obtain ⟨k, rfl⟩ := σ.surjective i
      exact ⟨.inl k, rfl⟩
    · obtain ⟨j, hj⟩ := z.surjective ⟨v, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩
      exact ⟨.inr j, congrArg Subtype.val hj⟩
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨onto, rfl⟩)
  have deg (v : V) : (G.comap e).degree v = G.degree (e v) :=
    ((SimpleGraph.Iso.comap e G).degree_eq v).symm
  refine ⟨e, fun i j => ha (σ i) (σ j), Tuple.monotone_sort key, ?_⟩
  intro b hb
  have ok : I (score (b.trans e.toEmbedding)) := ⟨b.trans e.toEmbedding, hb, rfl⟩
  simp only [deg]
  exact (Equiv.sum_comp σ (fun i => G.degree (a i))).trans_le
    (best.trans_le (Nat.find_min' ex ok))

end Count17

namespace Count17

lemma reindex (P : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel P.Adj]
    (ht : P.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬P.Adj u v → ∃ t, P.Adj u t ∧ P.Adj v t)
    (ha : ∀ S : Finset (Fin 7 ⊕ Fin 11), P.IsIndepSet (S : Set _) → S.card ≤ 7)
    (he : Nat.card P.edgeSet ≤ 46)
    (e : (Fin 7 ⊕ Fin 11) ≃ (Fin 7 ⊕ Fin 11)) :
    let G := P.comap e
    G.CliqueFree 3 ∧
    (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) ∧
    (∀ S : Finset (Fin 7 ⊕ Fin 11), G.IsIndepSet (S : Set _) → S.card ≤ 7) ∧
    Nat.card G.edgeSet ≤ 46 := by
  intro G
  refine ⟨CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding P).isContained ht,
    ?_, ?_, (Nat.card_congr (SimpleGraph.Iso.comap e P).mapEdgeSet).le.trans he⟩
  · intro u v ne h
    obtain ⟨z, hu, hv⟩ := hm _ _ (e.injective.ne ne) h
    obtain ⟨t, rfl⟩ := e.surjective z
    exact ⟨t, hu, hv⟩
  · intro S hs
    have ind : P.IsIndepSet (↑(S.map e.toEmbedding) : Set _) := by
      intro i hi j hj ne
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
      exact hs hx hy (fun eq => ne (congrArg e eq))
    simpa only [card_map] using ha _ ind

lemma rows (G : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel G.Adj]
    (ind : ∀ i j : Fin 7, ¬G.Adj (.inl i) (.inl j))
    (hm : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) :
    let F := fun i : Fin 7 => univ.filter (fun j : Fin 11 => G.Adj (.inl i) (.inr j))
    (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) ∧
    (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (.inr j) (.inr t)) := by
  intro F
  constructor
  · intro i l ne
    obtain ⟨k|j, hi, hl⟩ := hm _ _ (fun e => ne (Sum.inl.inj e)) (ind i l)
    · exact (ind _ _ hi).elim
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hi⟩, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
  · intro i j hj
    have h : ¬G.Adj (.inl i) (.inr j) := fun a => hj (mem_filter.mpr ⟨mem_univ _, a⟩)
    obtain ⟨k|t, hi, ht⟩ := hm _ _ (by simp) h
    · exact (ind _ _ hi).elim
    exact ⟨t, mem_filter.mpr ⟨mem_univ _,hi⟩, ht⟩

end Count17

namespace Count17

/-- Three exterior vertices of support at most two either expose a
placement or meet six distinct vertices of the seven-set. -/
lemma supports (G : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel G.Adj]
    (fit : ∀ (P : SimpleGraph (Fin 3 ⊕ Fin 7)) [DecidableRel P.Adj], P.CliqueFree 3 →
      (∀ i j : Fin 7, ¬P.Adj (.inr i) (.inr j)) →
      (∀ i : Fin 3, let S := univ.filter (fun j : Fin 7 => P.Adj (.inl i) (.inr j))
        1 ≤ S.card ∧ S.card ≤ 2) →
      (∃ a b : Fin 7, a ≠ b ∧ ∀ i : Fin 3, ¬P.Adj (.inl i) (.inr a) ∧ ¬P.Adj (.inl i) (.inr b)) →
      ∃ f : Fin 10 ↪ (Fin 3 ⊕ Fin 7), ∀ i j, i < j →
        (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (f i) (f j))
    (ind : ∀ i j : Fin 7, ¬G.Adj (.inl i) (.inl j))
    (ht : G.CliqueFree 3)
    (alpha : ∀ S : Finset (Fin 7 ⊕ Fin 11), G.IsIndepSet (S : Set _) → S.card ≤ 7)
    (no : ¬∃ f : Fin 10 ↪ (Fin 7 ⊕ Fin 11), ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)) :
    let S := fun j => univ.filter (fun i : Fin 7 => G.Adj (.inl i) (.inr j))
    (∀ j, (S j).Nonempty) ∧
    (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
      (S j).card = 2 ∧ Disjoint (S j) (S k)) := by
  intro S
  have pos (j) : (S j).Nonempty := by
    by_contra h
    have none (i : Fin 7) : ¬G.Adj (.inl i) (.inr j) :=
      fun a => h ⟨i, mem_filter.mpr ⟨mem_univ _,a⟩⟩
    let L : Fin 7 ↪ (Fin 7 ⊕ Fin 11) := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
    have out : Sum.inr j ∉ univ.map L := by simp [L]
    have c := alpha (insert (.inr j) (univ.map L)) (by
      intro u hu v hv ne a
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact ne rfl
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hv
        exact none i a.symm
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hu
        exact none i a
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hu
        obtain ⟨k,_,rfl⟩ := mem_map.mp hv
        exact ind i k a)
    rw [card_insert_of_notMem out, card_map, card_univ, Fintype.card_fin] at c
    omega
  refine ⟨pos, ?_⟩
  intro j k l jk jl kl cj ck cl
  let U := S j ∪ S k ∪ S l
  have lower : 6 ≤ U.card := by
    by_contra! small
    have rem : 1 < (univ \ U).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp rem
    let t : Fin 3 → Fin 11 := ![j,k,l]
    have inj : Function.Injective t := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [t, jk, jl, kl, Ne.symm jk, Ne.symm jl, Ne.symm kl]
    let e : (Fin 3 ⊕ Fin 7) ↪ (Fin 7 ⊕ Fin 11) :=
      ⟨Sum.elim (fun x => .inr (t x)) Sum.inl, by
        rintro (x|x) (y|y) h
        · exact congrArg Sum.inl (inj (Sum.inr.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inl.inj h)⟩
    let P := G.comap e
    have adj (x i) : P.Adj (.inl x) (.inr i) ↔ i ∈ S (t x) := by
      rw [show S (t x) = _ from rfl, mem_filter, and_iff_right (mem_univ _)]
      exact G.adj_comm _ _
    have avoid (i) (hi : i ∈ univ \ U) (x) : ¬P.Adj (.inl x) (.inr i) := by
      intro h
      have h' := (adj x i).mp h
      apply (mem_sdiff.mp hi).2
      simp only [U, mem_union]
      fin_cases x
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    have cb (x) : (S (t x)).card ≤ 2 := by fin_cases x <;> first | exact cj | exact ck | exact cl
    have bounds (x : Fin 3) :
        let A := univ.filter (fun i : Fin 7 => P.Adj (.inl x) (.inr i))
        1 ≤ A.card ∧ A.card ≤ 2 := by
      intro A
      have eq : A = S (t x) := by ext i; simp [A, adj]
      rw [eq]
      exact ⟨card_pos.mpr (pos _), cb x⟩
    obtain ⟨f, hf⟩ := fit P
      (CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained ht)
      (fun i k => ind i k) bounds ⟨a,b,ab,fun x => ⟨avoid a ha x,avoid b hb x⟩⟩
    exact no ⟨f.trans e, hf⟩
  have le := card_union_le (S j ∪ S k) (S l)
  have eq := card_union_add_card_inter (S j) (S k)
  change 6 ≤ (S j ∪ S k ∪ S l).card at lower
  exact ⟨by omega, Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

end Count17

namespace Count17

/-- Count the edges between the parts by the supports on the independent
seven-set. Three or more small supports have to be disjoint pairs, so there
can be at most three of them. With fewer small supports each saves at most
two from the baseline of three incidences per exterior vertex. -/
lemma count (G : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel G.Adj]
    (ind : ∀ i j : Fin 7, ¬G.Adj (.inl i) (.inl j)) (he : Nat.card G.edgeSet ≤ 46) :
    let S := fun j => univ.filter (fun i : Fin 7 => G.Adj (.inl i) (.inr j))
    let H := G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
    (∀ j, (S j).Nonempty) →
    (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
      (S j).card = 2 ∧ Disjoint (S j) (S k)) →
    Nat.card G.edgeSet = (∑ j, (S j).card) + Nat.card H.edgeSet ∧
    29 ≤ (∑ j, (S j).card) ∧ Nat.card H.edgeSet ≤ 17 := by
  intro S H pos triple
  have dg (x) : G.degree x = ∑ y, if G.Adj x y then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using G.degree_eq_sum_if_adj (R := ℕ) x
  have dh (j) : H.degree j = ∑ k, if H.Adj j k then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using H.degree_eq_sum_if_adj (R := ℕ) j
  have cross (j) : (∑ i, if G.Adj (.inl i) (.inr j) then (1 : ℕ) else 0) =
      (S j).card := by rw [sum_boole, Nat.cast_id]
  have left : (∑ i, G.degree (.inl i)) = ∑ j, (S j).card := by
    calc
      _ = ∑ i, ∑ j, if G.Adj (.inl i) (.inr j) then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        rw [dg, Fintype.sum_sum_type]
        simp only [ind, if_false, sum_const_zero, zero_add]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun j _ => cross j)
  have right (j) : G.degree (.inr j) = (S j).card + H.degree j := by
    rw [dg, Fintype.sum_sum_type, dh, ← cross]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [G.adj_comm (Sum.inr j) (Sum.inl i)]
  have total : Nat.card G.edgeSet = (∑ j, (S j).card) + Nat.card H.edgeSet := by
    have eq := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type, left] at eq
    simp only [right] at eq
    rw [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, edgeFinset_card,
      edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at eq
    omega
  let M := univ.filter (fun j => (S j).card ≤ 2)
  have big : (11 - M.card) * 3 ≤ ∑ j ∈ univ \ M, (S j).card := by
    calc
      _ = ∑ _j ∈ univ \ M, (3 : ℕ) := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact Nat.lt_of_not_ge (fun h => (mem_sdiff.mp hj).2
          (mem_filter.mpr ⟨mem_univ j, h⟩))
  have split := sum_sdiff (subset_univ M) (f := fun j => (S j).card)
  have enough : 29 ≤ ∑ j, (S j).card := by
    by_cases few : M.card ≤ 2
    · have m : M.card ≤ ∑ j ∈ M, (S j).card := by
        calc
          _ = ∑ _j ∈ M, (1 : ℕ) := by simp
          _ ≤ _ := sum_le_sum (fun j _ => card_pos.mpr (pos j))
      omega
    have pair (j) (hj : j ∈ M) (k) (hk : k ∈ M) (ne : j ≠ k) :
        (S j).card = 2 ∧ Disjoint (S j) (S k) := by
      have less : ({j,k} : Finset (Fin 11)).card < M.card := by
        rw [card_pair ne]
        omega
      obtain ⟨l, hl, hn⟩ := exists_mem_notMem_of_card_lt_card less
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact triple j k l ne (Ne.symm hn.1) (Ne.symm hn.2) (mem_filter.mp hj).2
        (mem_filter.mp hk).2 (mem_filter.mp hl).2
    have all : ∑ j ∈ M, (S j).card = M.card * 2 := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro j hj
      have less : ({j} : Finset (Fin 11)).card < M.card := by rw [card_singleton]; omega
      obtain ⟨k, hk, hn⟩ := exists_mem_notMem_of_card_lt_card less
      exact (pair j hj k hk (fun e => hn (mem_singleton.mpr e.symm))).1
    have dis : (M : Set (Fin 11)).PairwiseDisjoint S :=
      fun j hj k hk ne => (pair j hj k hk ne).2
    have cap := card_le_univ (M.biUnion S)
    rw [card_biUnion dis, Fintype.card_fin] at cap
    omega
  exact ⟨total, enough, by omega⟩

end Count17

namespace Count17

/- In a profile, the low three bits mark the edges 01, 02 and 12.
The next seven octal digits give incidences with the independent set.
A decimal permutation assigns the ten template labels to these vertices. -/
set_option maxHeartbeats 900000 in
lemma profile {V : Type} (G : SimpleGraph V)
    (h : ∃ (t : Fin 3 ↪ V) (s : Fin 7 ↪ V), (∀ i j, t i ≠ s j) ∧
    (∀ i j, ¬G.Adj (s i) (s j)) ∧
    ∃ c ∈ ([13471746,14004224,14029312,14033409,14356482,14372864,16388608,16470016] : List ℕ),
      (∀ i j, i < j → (G.Adj (t i) (t j) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (t i) (s j) ↔ c.testBit (3*(j.val+1)+i.val) = true)) :
    ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j) := by
  obtain ⟨t, s, sep, ind, c, hc, tri, cross⟩ := h
  let data : List (ℕ × ℕ) :=
    [(13471746,5469138207),(14004224,5432971860),(14029312,4367219508),
     (14033409,4376159820),(14356482,5463982701),(14372864,5430982671),
     (16388608,4367219508),(16470016,5430982671)]
  let y (d : ℕ) (i : Fin 10) : Fin 3 ⊕ Fin 7 :=
    let n := (data.lookup d).getD 0 / 10^i.val % 10
    if h : n < 3 then .inl ⟨n,h⟩ else .inr (Fin.ofNat 7 (n-3))
  let B (d : ℕ) : (Fin 3 ⊕ Fin 7) → (Fin 3 ⊕ Fin 7) → Bool
    | .inl i, .inl j => d.testBit (i.val+j.val-1)
    | .inl i, .inr j | .inr j, .inl i => d.testBit (3*(j.val+1)+i.val)
    | .inr _, .inr _ => false
  have ok : ∀ d ∈ ([13471746,14004224,14029312,14033409,14356482,14372864,16388608,16470016] : List ℕ),
      ∀ i j : Fin 10, i < j → y d i ≠ y d j ∧
        ((72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → B d (y d i) (y d j) = false) := by
    unfold B y data
    decide +kernel
  let e : (Fin 3 ⊕ Fin 7) ↪ V :=
    ⟨Sum.elim t s, by
      rintro (x|x) (z|z) eq
      · exact congrArg Sum.inl (t.injective eq)
      · exact (sep x z eq).elim
      · exact (sep z x eq.symm).elim
      · exact congrArg Sum.inr (s.injective eq)⟩
  have sub (x z) (a : G.Adj (e x) (e z)) : B c x z = true := by
    rcases x with i|i <;> rcases z with j|j
    · rcases lt_trichotomy i j with lt|eq|gt
      · exact (tri i j lt).mp a
      · subst j; exact (a.ne rfl).elim
      · have tr := (tri j i gt).mp a.symm
        rw [Nat.add_comm] at tr
        exact tr
    · exact (cross i j).mp a
    · exact (cross j i).mp a.symm
    · exact (ind i j a).elim
  have inj : Function.Injective (y c) := by
    intro i j eq
    rcases lt_trichotomy i j with lt|eq'|gt
    · exact ((ok c hc i j lt).1 eq).elim
    · exact eq'
    · exact ((ok c hc j i gt).1 eq.symm).elim
  refine ⟨(⟨y c, inj⟩ : Fin 10 ↪ _).trans e, ?_⟩
  intro i j lt bit a
  have ad := sub (y c i) (y c j) a
  rw [(ok c hc i j lt).2 bit] at ad
  contradiction

end Count17

open Count17

def H1 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let F := fun i => univ.filter (fun j => G.Adj (L i) (Z j))
  (∀ i j, ¬G.Adj (L i) (L j)) →
  Monotone (fun i => ∑ j ∈ F i, (2:ℕ)^j.val) →
  (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) →
  (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ a : Fin 7 ↪ V, (∀ i j, ¬G.Adj (a i) (a j)) →
    (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ j, (S j).Nonempty) →
  (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
    (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
    (S j).card = 2 ∧ Disjoint (S j) (S k)) →
  let m := Nat.card (G.comap Z).edgeSet
  Nat.card G.edgeSet = (∑ j, (S j).card) + m →
  29 ≤ (∑ j, (S j).card) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  m ≤ 11 →
  ∃ (t : Fin 3 ↪ V) (s : Fin 7 ↪ V), (∀ i j, t i ≠ s j) ∧
    (∀ i j, ¬G.Adj (s i) (s j)) ∧
    ∃ c ∈ ([13471746,14004224,14029312,14033409,14356482,14372864,16388608,16470016] : List ℕ),
      (∀ i j, i < j → (G.Adj (t i) (t j) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (t i) (s j) ↔ c.testBit (3*(j.val+1)+i.val) = true)

def H2 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let F := fun i => univ.filter (fun j => G.Adj (L i) (Z j))
  (∀ i j, ¬G.Adj (L i) (L j)) →
  Monotone (fun i => ∑ j ∈ F i, (2:ℕ)^j.val) →
  (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) →
  (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ a : Fin 7 ↪ V, (∀ i j, ¬G.Adj (a i) (a j)) →
    (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ j, (S j).Nonempty) →
  (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
    (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
    (S j).card = 2 ∧ Disjoint (S j) (S k)) →
  let m := Nat.card (G.comap Z).edgeSet
  Nat.card G.edgeSet = (∑ j, (S j).card) + m →
  29 ≤ (∑ j, (S j).card) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  12 ≤ m → m ≤ 13 →
  ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
    ∃ c ∈ ([13471746,14004224,14029312,14033409,14372864,16388608] : List ℕ),
      (∀ i j, i < j → (G.Adj (Z (t i)) (Z (t j)) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (Z (t i)) (L (s j)) ↔ c.testBit (3*(j.val+1)+i.val) = true)

def H3 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let F := fun i => univ.filter (fun j => G.Adj (L i) (Z j))
  (∀ i j, ¬G.Adj (L i) (L j)) →
  Monotone (fun i => ∑ j ∈ F i, (2:ℕ)^j.val) →
  (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) →
  (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ a : Fin 7 ↪ V, (∀ i j, ¬G.Adj (a i) (a j)) →
    (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ j, (S j).Nonempty) →
  (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
    (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
    (S j).card = 2 ∧ Disjoint (S j) (S k)) →
  let m := Nat.card (G.comap Z).edgeSet
  Nat.card G.edgeSet = (∑ j, (S j).card) + m →
  29 ≤ (∑ j, (S j).card) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  14 ≤ m → m ≤ 15 →
  ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
    ∃ c ∈ ([13471746,14004224,14029312,16388608] : List ℕ),
      (∀ i j, i < j → (G.Adj (Z (t i)) (Z (t j)) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (Z (t i)) (L (s j)) ↔ c.testBit (3*(j.val+1)+i.val) = true)

def H4 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let F := fun i => univ.filter (fun j => G.Adj (L i) (Z j))
  (∀ i j, ¬G.Adj (L i) (L j)) →
  Monotone (fun i => ∑ j ∈ F i, (2:ℕ)^j.val) →
  (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) →
  (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ a : Fin 7 ↪ V, (∀ i j, ¬G.Adj (a i) (a j)) →
    (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ j, (S j).Nonempty) →
  (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
    (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
    (S j).card = 2 ∧ Disjoint (S j) (S k)) →
  let m := Nat.card (G.comap Z).edgeSet
  Nat.card G.edgeSet = (∑ j, (S j).card) + m →
  29 ≤ (∑ j, (S j).card) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  16 ≤ m → m ≤ 17 →
  ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
    ∃ c ∈ ([13471746] : List ℕ),
      (∀ i j, i < j → (G.Adj (Z (t i)) (Z (t j)) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (Z (t i)) (L (s j)) ↔ c.testBit (3*(j.val+1)+i.val) = true)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1.H1
  intro V L Z P _ F independent _ _ _ pt pm pa pe
  obtain ⟨e, ind, sorted, best⟩ := minimal P independent
  let G := P.comap e
  obtain ⟨ht, hm, ha, he⟩ := reindex P pt pm pa pe e
  obtain ⟨overlap, dom⟩ := rows G ind hm
  suffices result : ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
      (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j) by
    obtain ⟨f, hf⟩ := result
    exact ⟨f.trans e.toEmbedding, hf⟩
  by_contra no
  obtain ⟨pos, pair⟩ := supports G (@Triples17.fit) ind ht ha no
  obtain ⟨total, low, high⟩ := count G ind he pos pair
  have test (a b) (f : Fin 10 ↪ V) (_ : ∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) :
      ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j) := by
    by_contra ban
    exact no ⟨f, fun i j lt bit edge => ban ⟨i, j, lt, bit, edge⟩⟩
  let m := Nat.card (G.comap Z).edgeSet
  change m ≤ 17 at high
  apply no
  apply profile G
  by_cases a : m ≤ 11
  · exact h1 G ind sorted overlap dom ht hm ha he best pos pair total low test a
  let right : Fin 11 ↪ V := ⟨Z, fun _ _ h => Sum.inr.inj h⟩
  let left : Fin 7 ↪ V := ⟨L, fun _ _ h => Sum.inl.inj h⟩
  by_cases b : m ≤ 13
  · obtain ⟨t, s, c, hc, adj, tag⟩ :=
      h2 G ind sorted overlap dom ht hm ha he best pos pair total low test (Nat.lt_of_not_ge a) b
    have incl : ∀ k ∈ ([13471746,14004224,14029312,14033409,14372864,16388608] : List ℕ),
        k ∈ ([13471746,14004224,14029312,14033409,14356482,14372864,16388608,16470016] : List ℕ) := by decide
    exact ⟨t.trans right, s.toEmbedding.trans left, fun _ _ h => (by cases h),
      fun i j => ind (s i) (s j), c, incl c hc, adj, tag⟩
  by_cases d : m ≤ 15
  · obtain ⟨t, s, c, hc, adj, tag⟩ :=
      h3 G ind sorted overlap dom ht hm ha he best pos pair total low test (Nat.lt_of_not_ge b) d
    have incl : ∀ k ∈ ([13471746,14004224,14029312,16388608] : List ℕ),
        k ∈ ([13471746,14004224,14029312,14033409,14356482,14372864,16388608,16470016] : List ℕ) := by decide
    exact ⟨t.trans right, s.toEmbedding.trans left, fun _ _ h => (by cases h),
      fun i j => ind (s i) (s j), c, incl c hc, adj, tag⟩
  · obtain ⟨t, s, c, hc, adj, tag⟩ :=
      h4 G ind sorted overlap dom ht hm ha he best pos pair total low test (Nat.lt_of_not_ge d) high
    have incl : ∀ k ∈ ([13471746] : List ℕ),
        k ∈ ([13471746,14004224,14029312,14033409,14356482,14372864,16388608,16470016] : List ℕ) := by decide
    exact ⟨t.trans right, s.toEmbedding.trans left, fun _ _ h => (by cases h),
      fun i j => ind (s i) (s j), c, incl c hc, adj, tag⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
