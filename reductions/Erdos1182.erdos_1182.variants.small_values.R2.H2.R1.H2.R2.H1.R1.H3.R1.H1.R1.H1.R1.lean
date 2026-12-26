import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/362439
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# The sparse eighteen-vertex obstruction for the second order-ten mask

For an independent seven-set, record the seven rows on the remaining
eleven vertices. These rows are pairwise intersecting maximal independent
sets. H1 uses them in nondecreasing order of their binary masks.

Otherwise every independent set has size at most six. A degree-three
vertex would need three independent sets of size at most five to cover its
fourteen exterior vertices. The private part of each set has size at most
four, since the other two neighbors could be added. This is impossible.

For the other cases use the two open neighborhoods of an edge. They are
independent and disjoint. A vertex on one side sees a vertex on the other
exactly when their supports in the remaining graph are disjoint. Indeed
any common neighbor must lie outside both sides. Each side has an empty
row for the endpoint on that side. Equal rows are allowed.

H2 chooses a vertex of degree four and a highest-degree neighbor over all
such vertices. The two-step count makes the second degree at least five.
Only eight or nine vertices remain. H3 uses the bound of 46 edges. With
minimum degree five, the total excess above five is zero or two. When
there are two vertices of degree six, use their edge if present, otherwise
use an edge from one to a common neighbor. This puts both exceptional
vertices on the two sides and leaves six to eight vertices of degree five
outside. The three finite tests remain to be formalized.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1

namespace Range14

/-- Sort the keys of an arbitrary labeling and compose with that permutation. -/
lemma sorted {n : ℕ} (S : Finset (Fin 18)) (h : S.card = n) (key : Fin 18 → ℕ) :
    ∃ f : Fin n ≃ (↑S : Set (Fin 18)), Monotone (fun i => key (f i).val) := by
  let f := (Finset.equivFinOfCardEq h).symm
  let a (i : Fin n) := key (f i).val
  exact ⟨(Tuple.sort a).trans f, Tuple.monotone_sort a⟩

end Range14

open SimpleGraph Finset

namespace Range14

/-- For an independent seven-set, label the other eleven vertices first,
then sort the seven rows by their incidence masks. Maximality gives common
neighbors outside the seven-set for every missing edge touching it. -/
lemma seven (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (S : Finset (Fin 18)) (card : S.card = 7) (hS : P.IsIndepSet (S : Set (Fin 18))) :
    ∃ (a : Fin 7 ↪ Fin 18) (z : Fin 11 ↪ Fin 18),
      (∀ i j, a i ≠ z j) ∧
      (∀ u, (∃ i, a i = u) ∨ (∃ j, z j = u)) ∧
      (∀ i j, ¬P.Adj (a i) (a j)) ∧
      (let F := fun i => univ.filter (fun j => P.Adj (a i) (z j))
       Monotone (fun i => ∑ j ∈ F i, (2:ℕ)^j.val) ∧
       (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) ∧
       (∀ i j, j ∉ F i → ∃ t ∈ F i, P.Adj (z j) (z t))) := by
  let T := univ \ S
  have hT : T.card = 11 := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card]
  let g := (equivFinOfCardEq hT).symm
  let z := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  have outside (u : Fin 18) (hu : u ∉ S) : ∃ j, z j = u := by
    obtain ⟨j, hj⟩ := g.surjective ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  have share (u v : Fin 18) (hu : u ∈ S) (hne : u ≠ v) (ha : ¬P.Adj u v) :
      ∃ j, P.Adj u (z j) ∧ P.Adj v (z j) := by
    obtain ⟨A, hu', hv', cu, cv⟩ :=
      P.exists_of_maximal_cliqueFree_not_adj (n := 2) hm hne ha
    have hA := cu.card_eq
    rw [card_insert_of_notMem hu'] at hA
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < A.card by omega)
    have uw : P.Adj u w := cu.isClique (mem_insert_self _ _) (mem_insert_of_mem hw)
      (ne_of_mem_of_not_mem hw hu').symm
    have vw : P.Adj v w := cv.isClique (mem_insert_self _ _) (mem_insert_of_mem hw)
      (ne_of_mem_of_not_mem hw hv').symm
    obtain ⟨j, hj⟩ := outside w (fun h => hS hu h uw.ne uw)
    exact ⟨j, by rw [hj]; exact ⟨uw, vw⟩⟩
  let key (u : Fin 18) := ∑ j ∈ univ.filter (fun j => P.Adj u (z j)), (2:ℕ)^j.val
  obtain ⟨f, mono⟩ := sorted S card key
  let a := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have inside (i) : a i ∈ S := (f i).property
  have dis (i j) : a i ≠ z j := by
    intro h
    have hz : z j ∈ S := h ▸ inside i
    exact (mem_sdiff.mp (g j).property).2 hz
  have ind (i l) : ¬P.Adj (a i) (a l) := fun e => hS (inside i) (inside l) e.ne e
  refine ⟨a, z, dis, ?_, ind, mono, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ S
    · obtain ⟨i, hi⟩ := f.surjective ⟨u, hu⟩
      exact Or.inl ⟨i, congrArg Subtype.val hi⟩
    · exact Or.inr (outside u hu)
  · intro i l h
    obtain ⟨j, hi, hl⟩ := share (a i) (a l) (inside i) (a.injective.ne h) (ind i l)
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hi⟩, mem_filter.mpr ⟨mem_univ j, hl⟩⟩
  · intro i j hj
    have ha : ¬P.Adj (a i) (z j) := fun e => hj (mem_filter.mpr ⟨mem_univ j, e⟩)
    obtain ⟨t, ht, h⟩ := share (a i) (z j) (inside i) (dis i j) ha
    exact ⟨t, mem_filter.mpr ⟨mem_univ t, ht⟩, h⟩

end Range14

open Finset SimpleGraph

namespace Range14

/-- Each neighborhood is independent. Maximality puts every other vertex
at distance at most two, so at most seven vertices per neighbor need counting. -/
theorem bounds (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hi : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 7) :
    ∀ v, 3 ≤ P.degree v ∧ P.degree v ≤ 7 := by
  have upper (i : Fin 18) : (P.neighborFinset i).card ≤ 7 := by
    apply hi
    rw [P.coe_neighborFinset]
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 i
  intro v
  refine ⟨?_, by rw [← P.card_neighborFinset_eq_degree]; exact upper v⟩
  let N := P.neighborFinset v
  let T (i : Fin 18) := insert i ((P.neighborFinset i).erase v)
  have cap : (N.biUnion T).card ≤ N.card * 7 := by
    apply card_biUnion_le_card_mul
    intro i h
    have hv : v ∈ P.neighborFinset i :=
      (P.mem_neighborFinset i v).mpr ((P.mem_neighborFinset v i).mp h).symm
    have hle := card_insert_le i ((P.neighborFinset i).erase v)
    rw [card_erase_of_mem hv] at hle
    have hi' := upper i
    unfold T
    omega
  have cover : (univ : Finset (Fin 18)) ⊆ insert v (N.biUnion T) := by
    intro u _
    by_cases he : u = v
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ?_))
    by_cases ha : P.Adj v u
    · exact ⟨u, (P.mem_neighborFinset _ _).mpr ha, mem_insert_self _ _⟩
    obtain ⟨A, hv, hu, hv', hu'⟩ :=
      P.exists_of_maximal_cliqueFree_not_adj (n := 2) hm (Ne.symm he) ha
    have hA := hv'.card_eq
    rw [card_insert_of_notMem hv] at hA
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
    have hvz : P.Adj v z := hv'.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hv).symm
    have huz : P.Adj u z := hu'.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hu).symm
    exact ⟨z, (P.mem_neighborFinset _ _).mpr hvz, mem_insert_of_mem
      (mem_erase.mpr ⟨he, (P.mem_neighborFinset _ _).mpr huz.symm⟩)⟩
  have h := (card_le_card cover).trans (card_insert_le v (N.biUnion T))
  rw [card_univ, Fintype.card_fin] at h
  change (N.biUnion T).card ≤ (P.neighborFinset v).card * 7 at cap
  rw [P.card_neighborFinset_eq_degree] at cap
  omega

/-- Above minimum degree four the excess over five is even and at most two. -/
theorem classify (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hi : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 7)
    (he : Nat.card P.edgeSet ≤ 46) :
    (∃ v, P.degree v = 3 ∨ P.degree v = 4) ∨
    (∀ v, 5 ≤ P.degree v) ∧
    ((∀ v, P.degree v = 5) ∨
     (∃ v, P.degree v = 7 ∧ ∀ w, w ≠ v → P.degree w = 5) ∨
     (∃ v w, v ≠ w ∧ P.degree v = 6 ∧ P.degree w = 6 ∧
       ∀ u, u ≠ v → u ≠ w → P.degree u = 5)) := by
  by_cases lo : ∃ v, P.degree v = 3 ∨ P.degree v = 4
  · exact Or.inl lo
  have five (v : Fin 18) : 5 ≤ P.degree v := by
    have h := (bounds P hm hi v).1
    have h' : ¬ (P.degree v = 3 ∨ P.degree v = 4) := fun H => lo ⟨v, H⟩
    omega
  refine Or.inr ⟨five, ?_⟩
  by_cases reg : ∀ v, P.degree v = 5
  · exact Or.inl reg
  push Not at reg
  obtain ⟨v, hv⟩ := reg
  let e (u : Fin 18) := P.degree u - 5
  have deg (u : Fin 18) : P.degree u = 5 + e u := by
    have := five u
    unfold e
    omega
  have total : 90 + ∑ u, e u = 2 * Nat.card P.edgeSet := by
    calc
      _ = ∑ u, (5 + e u) := by rw [sum_add_distrib]; simp
      _ = ∑ u, P.degree u := sum_congr rfl (fun u _ => (deg u).symm)
      _ = _ := by rw [P.sum_degrees_eq_twice_card_edges, edgeFinset_card,
        ← Nat.card_eq_fintype_card]
  have hpos := deg v
  have split := add_sum_erase univ e (mem_univ v)
  let R := (univ : Finset (Fin 18)).erase v
  have two : e v + ∑ u ∈ R, e u = 2 := by
    unfold R
    omega
  right
  by_cases all : ∀ w ∈ R, e w = 0
  · rw [sum_eq_zero all] at two
    refine Or.inl ⟨v, by omega, ?_⟩
    intro w hw
    rw [deg w, all w (mem_erase.mpr ⟨hw, mem_univ w⟩)]
  push Not at all
  obtain ⟨w, hw, hw'⟩ := all
  have hne := (mem_erase.mp hw).1
  have hrest := add_sum_erase R e hw
  have hdeg := deg w
  refine Or.inr ⟨v, w, hne.symm, by omega, by omega, ?_⟩
  intro u huv huw
  have hu : u ∈ R.erase w := mem_erase.mpr ⟨huw, mem_erase.mpr ⟨huv, mem_univ u⟩⟩
  have small : e u ≤ ∑ t ∈ R.erase w, e t :=
    single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hu
  have := deg u
  omega

end Range14

open Finset SimpleGraph

namespace Range14

/-- Among edges from a vertex of minimum degree maximize the opposite degree.
Every other vertex lies within two steps, forcing the degree product to be at least 17. -/
lemma chooseEdge (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hi : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 7)
    (he : Nat.card P.edgeSet ≤ 46) :
    ∃ x y, P.Adj x y ∧ (∀ z, P.degree x ≤ P.degree z ∧ P.degree z ≤ 7) ∧
      (∀ z w, P.degree z = P.degree x → P.Adj z w → P.degree w ≤ P.degree y) ∧
      ((P.degree x = 3 ∧ P.degree y ∈ ({6,7} : Finset ℕ)) ∨
       (P.degree x = 4 ∧ P.degree y ∈ ({5,6,7} : Finset ℕ)) ∨
       (P.degree x = 5 ∧ P.degree y ∈ ({5,6,7} : Finset ℕ))) := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun i : Fin 18 => P.degree i) univ_nonempty
  have low (i : Fin 18) := hx i (mem_univ i)
  have upper (i : Fin 18) : P.degree i ≤ 7 := by
    rw [← P.card_neighborFinset_eq_degree]
    apply hi
    rw [P.coe_neighborFinset]
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 i
  have avg : 18 * P.degree x ≤ 2 * Nat.card P.edgeSet := by
    calc
      _ = ∑ _ : Fin 18, P.degree x := by simp
      _ ≤ ∑ u, P.degree u := sum_le_sum hx
      _ = _ := by rw [P.sum_degrees_eq_twice_card_edges, edgeFinset_card,
        ← Nat.card_eq_fintype_card]
  let N := P.neighborFinset x
  let T (i : Fin 18) := insert i ((P.neighborFinset i).erase x)
  have cover : (univ : Finset (Fin 18)) ⊆ insert x (N.biUnion T) := by
    intro u _
    by_cases h : u = x
    · exact mem_insert.mpr (Or.inl h)
    refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ?_))
    by_cases ha : P.Adj x u
    · exact ⟨u, (P.mem_neighborFinset _ _).mpr ha, mem_insert_self _ _⟩
    obtain ⟨A, hx', hu, cx, cu⟩ :=
      P.exists_of_maximal_cliqueFree_not_adj (n := 2) hm (Ne.symm h) ha
    have hA := cx.card_eq
    rw [card_insert_of_notMem hx'] at hA
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
    have hxz : P.Adj x z := cx.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hx').symm
    have huz : P.Adj u z := cu.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hu).symm
    exact ⟨z, (P.mem_neighborFinset _ _).mpr hxz, mem_insert_of_mem
      (mem_erase.mpr ⟨h, (P.mem_neighborFinset _ _).mpr huz.symm⟩)⟩
  have bound (d : ℕ) (hd : ∀ i ∈ N, P.degree i ≤ d) : 17 ≤ P.degree x * d := by
    have cap : (N.biUnion T).card ≤ N.card * d := by
      apply card_biUnion_le_card_mul
      intro i h
      have hv : x ∈ P.neighborFinset i :=
        (P.mem_neighborFinset i x).mpr ((P.mem_neighborFinset x i).mp h).symm
      have hle := card_insert_le i ((P.neighborFinset i).erase x)
      have hpos := card_pos.mpr (show (P.neighborFinset i).Nonempty from ⟨x, hv⟩)
      have hi' := hd i h
      rw [← P.card_neighborFinset_eq_degree] at hi'
      rw [card_erase_of_mem hv] at hle
      unfold T
      omega
    have h := (card_le_card cover).trans (card_insert_le x (N.biUnion T))
    rw [card_univ, Fintype.card_fin] at h
    rw [← P.card_neighborFinset_eq_degree]
    change 17 ≤ N.card * d
    omega
  have bx := bound 7 (fun i _ => upper i)
  have hn : N.Nonempty := card_pos.mp (show 0 < P.degree x by omega)
  obtain ⟨v, hv⟩ := hn
  let M := univ.filter (fun w => ∃ z, P.degree z = P.degree x ∧ P.Adj z w)
  have hM : M.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, x, rfl,
    (P.mem_neighborFinset x v).mp hv⟩⟩
  obtain ⟨y, hy, high⟩ := exists_max_image M (fun i => P.degree i) hM
  obtain ⟨u, hu, e⟩ := (mem_filter.mp hy).2
  have best (z w) (h : P.degree z = P.degree x) (a : P.Adj z w) : P.degree w ≤ P.degree y :=
    high w (mem_filter.mpr ⟨mem_univ w, z, h, a⟩)
  refine ⟨u, y, e, fun i => ⟨hu.trans_le (low i), upper i⟩,
    fun z w h => best z w (h.trans hu), ?_⟩
  rw [hu]
  have prod := bound (P.degree y) (fun i h => best x i rfl ((P.mem_neighborFinset _ _).mp h))
  have ly := low y
  have uy := upper y
  have cases : P.degree x = 3 ∨ P.degree x = 4 ∨ P.degree x = 5 := by omega
  simp only [mem_insert, mem_singleton]
  rcases cases with h | h | h <;> rw [h] at prod <;> omega

end Range14

open SimpleGraph Finset
namespace Three14

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean
-- The argument for packed_maximal_common by @kumagi applies on eighteen vertices as well.
/-- Diameter two follows from maximality. -/
private lemma common (Q : SimpleGraph (Fin 18))
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) Q)
    {v u : Fin 18} (hne : v ≠ u) (hn : ¬ Q.Adj v u) :
    ∃ z, Q.Adj v z ∧ Q.Adj u z := by
  obtain ⟨s, hv, hu, hvf, huf⟩ := Q.exists_of_maximal_cliqueFree_not_adj (n := 2) hm hne hn
  have hs := hvf.card_eq
  rw [card_insert_of_notMem hv] at hs
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < s.card by omega)
  have link (x : Fin 18) (hx : x ∉ s) (h : Q.IsNClique 2 (insert x s)) : Q.Adj x z :=
    h.isClique (mem_insert_self _ _) (mem_insert_of_mem hz) (ne_of_mem_of_not_mem hz hx).symm
  exact ⟨z, link v hv hvf, link u hu huf⟩

private lemma countThree (A B C : Finset (Fin 18))
    (hA : A.card ≤ 5) (hB : B.card ≤ 5) (hC : C.card ≤ 5)
    (pA : (A \ (B ∪ C)).card ≤ 4) (pB : (B \ (A ∪ C)).card ≤ 4)
    (pC : (C \ (A ∪ B)).card ≤ 4) (h : 14 ≤ (A ∪ (B ∪ C)).card) : False := by
  have hb : 14 ≤ (B ∪ (A ∪ C)).card := by simpa only [union_left_comm B A C] using h
  have hc : 14 ≤ (C ∪ (A ∪ B)).card := by
    rw [union_comm C, union_assoc]
    exact h
  have bound (D E : Finset (Fin 18)) (h₁ : (D \ E).card ≤ 4)
      (h₂ : 14 ≤ (D ∪ E).card) : 10 ≤ E.card := by
    have := card_union_add_card_inter D E
    have := card_sdiff_add_card_inter D E
    omega
  have ab := bound C _ pC hc
  have ac := bound B _ pB hb
  have hab : Disjoint A B := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have := card_union_add_card_inter A B
    omega
  have hac : Disjoint A C := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have := card_union_add_card_inter A C
    omega
  have hd := disjoint_union_right.mpr ⟨hab, hac⟩
  rw [sdiff_eq_self_of_disjoint hd] at pA
  have := card_union_le A B
  omega

lemma noThree (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hi : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 6)
    (x : Fin 18) (hx : P.degree x = 3) : False := by
  have hn : (P.neighborFinset x).card = 3 := (P.card_neighborFinset_eq_degree x).trans hx
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := card_eq_three.mp hn
  have ha : P.Adj x a := (P.mem_neighborFinset _ _).mp (by simp [hs])
  have hb : P.Adj x b := (P.mem_neighborFinset _ _).mp (by simp [hs])
  have hc : P.Adj x c := (P.mem_neighborFinset _ _).mp (by simp [hs])
  let T := fun i => (P.neighborFinset i).erase x
  have ban {i j k : Fin 18} (h : P.Adj i j) (g : P.Adj i k) : ¬ P.Adj j k :=
    fun e => hm.1 _ (is3Clique_triple_iff.mpr ⟨h,g,e⟩)
  have small (i : Fin 18) (h : P.Adj x i) : (T i).card ≤ 5 := by
    have h6 := hi (P.neighborFinset i) (by
      intro y hy z hz _
      exact ban ((P.mem_neighborFinset i y).mp hy) ((P.mem_neighborFinset i z).mp hz))
    dsimp only [T]
    rw [card_erase_of_mem ((P.mem_neighborFinset i x).mpr h.symm)]
    omega
  have priv (i j k : Fin 18) (ij : j ≠ k)
      (h : P.Adj x i) (g : P.Adj x j) (q : P.Adj x k) :
      (T i \ (T j ∪ T k)).card ≤ 4 := by
    let D := T i \ (T j ∪ T k)
    have mem {u : Fin 18} (hu : u ∈ D) :
        P.Adj i u ∧ ¬P.Adj j u ∧ ¬P.Adj k u := by
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
      obtain ⟨hne,he⟩ := mem_erase.mp hu
      exact ⟨(P.mem_neighborFinset _ _).mp he,
        fun hj => hn (mem_union.mpr (Or.inl (mem_erase.mpr ⟨hne,(P.mem_neighborFinset _ _).mpr hj⟩))),
        fun hk => hn (mem_union.mpr (Or.inr (mem_erase.mpr ⟨hne,(P.mem_neighborFinset _ _).mpr hk⟩)))⟩
    have hj : j ∉ D := fun hj => ban h g (mem hj).1
    have hk : k ∉ D := fun hk => ban h q (mem hk).1
    have hw := hi (insert j (insert k D)) (by
      intro u hu v hv ne
      change u ∈ insert j (insert k D) at hu
      change v ∈ insert j (insert k D) at hv
      simp only [mem_insert] at hu hv
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      · exact fun e => ne rfl
      · exact ban g q
      · exact (mem hv).2.1
      · exact ban q g
      · exact fun e => ne rfl
      · exact (mem hv).2.2
      · exact fun e => (mem hu).2.1 e.symm
      · exact fun e => (mem hu).2.2 e.symm
      · exact ban (mem hu).1 (mem hv).1)
    rw [card_insert_of_notMem (by simp [ij,hj]), card_insert_of_notMem hk] at hw
    change D.card ≤ 4
    omega
  apply countThree (T a) (T b) (T c) (small _ ha) (small _ hb) (small _ hc)
    (priv _ _ _ hbc ha hb hc) (priv _ _ _ hac hb ha hc) (priv _ _ _ hab hc ha hb)
  let W := T a ∪ (T b ∪ T c)
  have cov : (univ : Finset (Fin 18)) ⊆ insert x (P.neighborFinset x ∪ W) := by
    intro y _
    by_cases hy : y = x
    · exact mem_insert.mpr (Or.inl hy)
    by_cases he : P.Adj x y
    · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl ((P.mem_neighborFinset x y).mpr he))))
    obtain ⟨z,hz,hu⟩ := common P hm (Ne.symm hy) he
    have ht : y ∈ T z := mem_erase.mpr ⟨hy,(P.mem_neighborFinset _ _).mpr hu.symm⟩
    have hmz := (P.mem_neighborFinset _ _).mpr hz
    rw [hs] at hmz
    simp only [mem_insert,mem_singleton] at hmz
    refine mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr ?_)))
    rcases hmz with rfl | rfl | rfl <;> simp [W,ht]
  have hlen := card_le_card cov
  rw [card_univ, Fintype.card_fin] at hlen
  have hst := card_insert_le x (P.neighborFinset x ∪ W)
  have hup := card_union_le (P.neighborFinset x) W
  change 14 ≤ W.card
  omega

end Three14

open SimpleGraph Finset

namespace Transport14

/-- Relabel a maximal triangle-free graph and retain its numerical bounds
and a common neighbor for every missing edge. -/
lemma data {V : Type} [Fintype V] [DecidableEq V] (P : SimpleGraph (Fin 18))
    [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    {q : ℕ} (hi : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ q)
    (he : Nat.card P.edgeSet ≤ 46) (f : V ≃ Fin 18) :
    let G := P.comap f
    G.CliqueFree 3 ∧
      (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) ∧
      (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ q) ∧
      Nat.card G.edgeSet ≤ 46 ∧ ∀ v, G.degree v = P.degree (f v) := by
  let e := SimpleGraph.Iso.comap f P
  refine ⟨SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f.toEmbedding P).isContained hm.1,
    ?_, ?_, (Nat.card_congr e.mapEdgeSet).le.trans he, fun v => (e.degree_eq v).symm⟩
  · intro u v huv h
    obtain ⟨A, hu, hv, cu, cv⟩ :=
      P.exists_of_maximal_cliqueFree_not_adj (n := 2) hm (f.injective.ne huv) h
    have hc := cu.card_eq
    rw [card_insert_of_notMem hu] at hc
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨t, rfl⟩ := f.surjective z
    exact ⟨t, cu.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hu).symm,
      cv.isClique (mem_insert_self _ _) (mem_insert_of_mem hz)
      (ne_of_mem_of_not_mem hz hv).symm⟩
  · intro S hs
    have ind : P.IsIndepSet (↑(S.map f.toEmbedding) : Set (Fin 18)) := by
      intro i h₁ j h₂ ne
      obtain ⟨a, ha, rfl⟩ := mem_map.mp h₁
      obtain ⟨b, hb, rfl⟩ := mem_map.mp h₂
      exact hs ha hb (fun eq => ne (congrArg f eq))
    simpa only [card_map] using hi _ ind

end Transport14

open SimpleGraph Finset
open scoped Classical

namespace Range14

lemma noEdge (P : SimpleGraph (Fin 18)) (ht : P.CliqueFree 3)
    {v u w : Fin 18} (hu : P.Adj v u) (hw : P.Adj v w) : ¬P.Adj u w := by
  intro a
  exact (P.isIndepSet_neighborSet_of_triangleFree ht v) hu hw a.ne a

/-- Each edge yields two disjoint neighborhoods. The supports of their
vertices on the remaining graph determine every cross edge. -/
lemma edgeForm (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    {x y : Fin 18} (xy : P.Adj x y) {a b k : ℕ}
    (ha : P.degree x = a) (hb : P.degree y = b) (hk : a + b + k = 18) :
    ∃ f : (Fin a ⊕ Fin b ⊕ Fin k) ≃ Fin 18,
    (∀ j : Fin k, ¬P.Adj x (f (.inr (.inr j))) ∧ ¬P.Adj y (f (.inr (.inr j)))) ∧
    let G := P.comap f
    let V := Fin a ⊕ Fin b ⊕ Fin k
    let L : Fin a → V := Sum.inl
    let R : Fin b → V := fun i => .inr (.inl i)
    let Z : Fin k → V := fun i => .inr (.inr i)
    let F := fun v => Finset.univ.filter (fun j => G.Adj v (Z j))
    let key := fun v => ∑ j ∈ F v, (2:ℕ)^j.val
    (∀ i j, ¬G.Adj (L i) (L j)) ∧ (∀ i j, ¬G.Adj (R i) (R j)) ∧
    (∀ i j, G.Adj (L i) (R j) ↔ Disjoint (F (L i)) (F (R j))) ∧
    Monotone (fun i => key (L i)) ∧ Monotone (fun i => key (R i)) ∧
    (∃ i, F (L i) = ∅) ∧ (∃ j, F (R j) = ∅) := by
  classical
  let A := P.neighborFinset x
  let B := P.neighborFinset y
  have ca : A.card = a := (P.card_neighborFinset_eq_degree _).trans ha
  have cb : B.card = b := (P.card_neighborFinset_eq_degree _).trans hb
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact noEdge P hm.1 xy ((P.mem_neighborFinset _ _).mp hv) ((P.mem_neighborFinset _ _).mp hv')
  let W := univ \ (A ∪ B)
  have cw : W.card = k := by
    unfold W
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint sep, ca, cb,
      card_univ, Fintype.card_fin]
    omega
  let z := (equivFinOfCardEq cw).symm
  let row (v : Fin 18) := univ.filter (fun j : Fin k => P.Adj v (z j).val)
  let K := fun v => ∑ j ∈ row v, (2:ℕ)^j.val
  obtain ⟨l, hl⟩ := sorted A ca K
  obtain ⟨r, hr⟩ := sorted B cb K
  have hlx (i) : P.Adj x (l i).val := (P.mem_neighborFinset _ _).mp (l i).property
  have hry (j) : P.Adj y (r j).val := (P.mem_neighborFinset _ _).mp (r j).property
  have outside (u) : u ∈ W ↔ ¬P.Adj x u ∧ ¬P.Adj y u := by simp [W,A,B]
  let p : (Fin a ⊕ Fin b ⊕ Fin k) → Fin 18 :=
    Sum.elim (fun i => (l i).val) (Sum.elim (fun j => (r j).val) (fun u => (z u).val))
  have onto : Function.Surjective p := by
    intro v
    by_cases h : v ∈ A
    · obtain ⟨i, hi⟩ := l.surjective ⟨v,h⟩
      exact ⟨.inl i, congrArg Subtype.val hi⟩
    by_cases t : v ∈ B
    · obtain ⟨j, hj⟩ := r.surjective ⟨v,t⟩
      exact ⟨.inr (.inl j), congrArg Subtype.val hj⟩
    have hv : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun e => (mem_union.mp e).elim h t⟩
    obtain ⟨u, hu⟩ := z.surjective ⟨v,hv⟩
    exact ⟨.inr (.inr u), congrArg Subtype.val hu⟩
  have bij := (Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨onto, by simp only [Fintype.card_sum,Fintype.card_fin]; omega⟩
  refine ⟨Equiv.ofBijective p bij, fun j => (outside _).mp (z j).property, ?_⟩
  refine ⟨fun i j => noEdge P hm.1 (hlx i) (hlx j),
    fun i j => noEdge P hm.1 (hry i) (hry j), ?_, hl, hr, ?_, ?_⟩
  · intro i j
    change P.Adj (l i).val (r j).val ↔ Disjoint (row (l i).val) (row (r j).val)
    rw [Finset.disjoint_left]
    constructor
    · intro he u hu hv
      exact noEdge P hm.1 he (mem_filter.mp hu).2 (mem_filter.mp hv).2
    · intro dis
      by_contra h
      have ne : (l i).val ≠ (r j).val := by
        intro eq
        exact Finset.disjoint_left.mp sep (l i).property (eq.symm ▸ (r j).property)
      obtain ⟨w, hw, hw'⟩ := Three14.common P hm ne h
      have hwW : w ∈ W := (outside w).mpr
        ⟨fun t => noEdge P hm.1 (hlx i) t hw, fun t => noEdge P hm.1 (hry j) t hw'⟩
      obtain ⟨u, hu⟩ := z.surjective ⟨w,hwW⟩
      have hu' : (z u).val = w := congrArg Subtype.val hu
      exact dis (a := u) (mem_filter.mpr ⟨mem_univ _, hu'.symm ▸ hw⟩)
        (mem_filter.mpr ⟨mem_univ _, hu'.symm ▸ hw'⟩)
  · obtain ⟨i, hi⟩ := l.surjective ⟨y,(P.mem_neighborFinset _ _).mpr xy⟩
    refine ⟨i, ?_⟩
    change row (l i).val = ∅
    rw [hi]
    exact eq_empty_of_forall_notMem fun u hu =>
      ((outside _).mp (z u).property).2 (mem_filter.mp hu).2
  · obtain ⟨j, hj⟩ := r.surjective ⟨x,(P.mem_neighborFinset _ _).mpr xy.symm⟩
    refine ⟨j, ?_⟩
    change row (r j).val = ∅
    rw [hj]
    exact eq_empty_of_forall_notMem fun u hu =>
      ((outside _).mp (z u).property).1 (mem_filter.mp hu).2

end Range14

open Range14

lemma high (P : SimpleGraph (Fin 18)) [DecidableRel P.Adj]
    (hm : Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P)
    (hi : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 6)
    (he : Nat.card P.edgeSet ≤ 46) (lo : ∀ v, 5 ≤ P.degree v) :
    ∃ x y, P.Adj x y ∧ ((P.degree x = 5 ∧ P.degree y = 5) ∨
        (P.degree x = 6 ∧ P.degree y = 5) ∨ (P.degree x = 6 ∧ P.degree y = 6)) ∧
      (P.degree x = 5 → ∀ w, P.degree w = 5) ∧
      (P.degree x = 6 → P.degree y = 5 → ∃ u v, u ≠ v ∧
        P.degree u = 6 ∧ P.degree v = 6 ∧ ¬P.Adj u v) ∧
      ∀ u, ¬P.Adj x u → ¬P.Adj y u → P.degree u = 5 := by
  have cap (v : Fin 18) : P.degree v ≤ 6 := by
    rw [← P.card_neighborFinset_eq_degree]
    apply hi
    rw [P.coe_neighborFinset]
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 v
  rcases classify P hm (fun S h => (hi S h).trans (by decide)) he with
    ⟨u, h⟩ | ⟨_, reg | ⟨v, h, _⟩ | ⟨v,w,ne,dv,dw,rest⟩⟩
  · have := lo u
    omega
  · have pos : 0 < (P.neighborFinset 0).card := by
      rw [card_neighborFinset_eq_degree, reg]
      decide
    obtain ⟨y, hy⟩ := card_pos.mp pos
    refine ⟨0, y, (P.mem_neighborFinset _ _).mp hy, .inl ⟨reg _, reg _⟩,
      fun _ => reg, ?_, fun u _ _ => reg u⟩
    intro h
    have := reg 0
    omega
  · have := cap v
    omega
  · by_cases h : P.Adj v w
    · refine ⟨v, w, h, .inr (.inr ⟨dv,dw⟩), ?_, ?_, fun u hu hw => rest u ?_ ?_⟩
      · intro bad
        omega
      · intro _ bad
        omega
      · rintro rfl
        exact hw h.symm
      · rintro rfl
        exact hu h
    · obtain ⟨t, vt, wt⟩ := Three14.common P hm ne h
      have dt := rest t vt.ne.symm wt.ne.symm
      refine ⟨v, t, vt, .inr (.inl ⟨dv,dt⟩), ?_,
        fun _ _ => ⟨v,w,ne,dv,dw,h⟩, fun u _ hu => rest u ?_ ?_⟩
      · intro bad
        omega
      · rintro rfl
        exact hu vt.symm
      · rintro rfl
        exact hu wt.symm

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
  ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)

def H2 : Prop :=
  ∀ a b k : ℕ, a = 4 → b ∈ ({5,6} : Finset ℕ) → a+b+k = 18 →
  let V := Fin a ⊕ Fin b ⊕ Fin k
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let L : Fin a → V := Sum.inl
  let R : Fin b → V := fun i => .inr (.inl i)
  let Z : Fin k → V := fun i => .inr (.inr i)
  let F := fun v => Finset.univ.filter (fun j => G.Adj v (Z j))
  let key := fun v => ∑ j ∈ F v, (2:ℕ)^j.val
  ((∀ i j, ¬G.Adj (L i) (L j)) ∧ (∀ i j, ¬G.Adj (R i) (R j)) ∧
  (∀ i j, G.Adj (L i) (R j) ↔ Disjoint (F (L i)) (F (R j))) ∧
  Monotone (fun i => key (L i)) ∧ Monotone (fun i => key (R i)) ∧
  (∃ i, F (L i) = ∅) ∧ (∃ j, F (R j) = ∅)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 6) →
  (∀ v w, G.degree v = 4 → G.Adj v w → G.degree w ≤ b) →
  ∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)

def H3 : Prop :=
  ∀ a b k : ℕ, ((a=5 ∧ b=5) ∨ (a=6 ∧ b=5) ∨ (a=6 ∧ b=6)) → a+b+k = 18 →
  let V := Fin a ⊕ Fin b ⊕ Fin k
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let L : Fin a → V := Sum.inl
  let R : Fin b → V := fun i => .inr (.inl i)
  let Z : Fin k → V := fun i => .inr (.inr i)
  let F := fun v => Finset.univ.filter (fun j => G.Adj v (Z j))
  let key := fun v => ∑ j ∈ F v, (2:ℕ)^j.val
  ((∀ i j, ¬G.Adj (L i) (L j)) ∧ (∀ i j, ¬G.Adj (R i) (R j)) ∧
  (∀ i j, G.Adj (L i) (R j) ↔ Disjoint (F (L i)) (F (R j))) ∧
  Monotone (fun i => key (L i)) ∧ Monotone (fun i => key (R i)) ∧
  (∃ i, F (L i) = ∅) ∧ (∃ j, F (R j) = ∅)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 6) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ v, 5 ≤ G.degree v ∧ G.degree v ≤ 6) →
  (a = 5 → ∀ v, G.degree v = 5) →
  (a = 6 → b = 5 → ∃ u v, u ≠ v ∧ G.degree u = 6 ∧ G.degree v = 6 ∧ ¬G.Adj u v) →
  (∀ j, G.degree (Z j) = 5) →
  (¬∃ f : Fin 10 ↪ V, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)) →
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∃ e : V ≃ Fin 18, ∀ i j, G.Adj i j ↔ (e i).val ≠ (e j).val ∧
    (0x102780187c2148488a90d11556a2002080105a8 : ℕ).testBit (c (e i).val (e j).val) = true

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ h₃
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1
  intro c P hm hn hi he
  have blocks {V : Type} (f : V ≃ Fin 18) :
      ¬∃ g : Fin 10 ↪ V, ∀ i j : Fin 10, i < j →
        (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
        ¬(P.comap f).Adj (g i) (g j) := by
    rintro ⟨g,hg⟩
    exact hn ⟨g.trans f.toEmbedding,hg⟩
  have small : ∀ S : Finset (Fin 18), P.IsIndepSet (S : Set (Fin 18)) → S.card ≤ 6 := by
    intro S hs
    by_contra! h
    have size : S.card = 7 := by have := hi S hs; omega
    obtain ⟨a,z,_,cover,ind,sort,inter,maxi⟩ := seven P hm S size hs
    let p : Fin 7 ⊕ Fin 11 → Fin 18 := Sum.elim a z
    have onto : Function.Surjective p := by
      intro u
      rcases cover u with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
    let f := Equiv.ofBijective p
      ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨onto,by simp⟩)
    obtain ⟨t,c,i,e,_⟩ := Transport14.data P hm hi he f
    exact blocks f (h₁ (P.comap f) ind sort inter maxi t c i e)
  have cap (v : Fin 18) : P.degree v ≤ 6 := by
    rw [← P.card_neighborFinset_eq_degree]
    apply small
    rw [P.coe_neighborFinset]
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 v
  obtain ⟨x,y,xy,lo,best,cases⟩ := chooseEdge P hm hi he
  have five : ∀ v, 5 ≤ P.degree v := by
    intro v
    apply le_trans _ (lo v).1
    rcases cases with ⟨dx,_⟩ | ⟨dx,dy⟩ | ⟨dx,_⟩
    · exact (Three14.noThree P hm small x dx).elim
    · exfalso
      have by' : P.degree y ∈ ({5,6} : Finset ℕ) := by
        have := cap y
        simp only [mem_insert, mem_singleton] at dy ⊢
        omega
      let k := 18 - (4 + P.degree y)
      have hsize : 4 + P.degree y + k = 18 := by have := cap y; unfold k; omega
      obtain ⟨f,_,forms⟩ := edgeForm P hm xy dx rfl hsize
      obtain ⟨t,c,i,e,deg⟩ := Transport14.data P hm small he f
      apply blocks f
      apply h₂ 4 (P.degree y) k rfl by' hsize (P.comap f) forms t c i e
      · intro u
        rw [deg]
        exact ⟨dx.ge.trans (lo (f u)).1,cap _⟩
      · intro u w hu adj
        rw [deg] at hu ⊢
        exact best (f u) (f w) (hu.trans dx.symm) adj
    · exact dx.ge
  obtain ⟨u,v,uv,ds,reg,splitSix,exterior⟩ := high P hm small he five
  let k := 18 - (P.degree u + P.degree v)
  have sz : P.degree u + P.degree v + k = 18 := by
    have := cap u
    have := cap v
    unfold k
    omega
  obtain ⟨f,out,forms⟩ := edgeForm P hm uv rfl rfl sz
  obtain ⟨t,c,i,e,deg⟩ := Transport14.data P hm small he f
  have limits (w) : 5 ≤ (P.comap f).degree w ∧ (P.comap f).degree w ≤ 6 := by
    rw [deg]
    exact ⟨five _,cap _⟩
  have outside (j : Fin k) : (P.comap f).degree (.inr (.inr j)) = 5 := by
    rw [deg]
    exact exterior _ (out j).1 (out j).2
  have reg' (h : P.degree u = 5) (w) : (P.comap f).degree w = 5 :=
    (deg w).trans (reg h _)
  have split' (h : P.degree u = 6) (l : P.degree v = 5) :
      ∃ r s, r ≠ s ∧ (P.comap f).degree r = 6 ∧ (P.comap f).degree s = 6 ∧
        ¬(P.comap f).Adj r s := by
    obtain ⟨r,s,ne,dr,ds',nadj⟩ := splitSix h l
    obtain ⟨r,rfl⟩ := f.surjective r
    obtain ⟨s,rfl⟩ := f.surjective s
    exact ⟨r,s,fun H => ne (congrArg f H),(deg r).trans dr,(deg s).trans ds',nadj⟩
  obtain ⟨q,hq⟩ := h₃ _ _ _ ds sz (P.comap f) forms t c i e limits reg' split' outside (blocks f)
  refine ⟨f.symm.trans q, ?_⟩
  intro r s
  have h := hq (f.symm r) (f.symm s)
  rw [SimpleGraph.comap_adj, f.apply_symm_apply, f.apply_symm_apply] at h
  exact h

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1
