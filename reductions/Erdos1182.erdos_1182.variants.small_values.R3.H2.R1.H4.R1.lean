import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/359188
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# The last two rows of the triangle-good tables

Brandt, Brinkmann and Harmuth, pages 7–8, 10 and 19, use just two
dense graphs at order 11 and four at order 12. Their f and g correspond
respectively to F and f here. Label the printed complement diagrams
counterclockwise from the right. For i < j, bit j*(j-1)/2+i specifies
a nonedge of the dense graph. We check the connectedness and cardinalities
of all six graphs and use a designated extremizer at each order.

H1 is a covering problem on exactly 23 edges. We can fill to that size
without losing any edges. H2 and H3 place the fixed templates into the
complements of restricted maximal triangle-free hosts. When a host has
an independent set of size n-1 we handle the sparse graph directly.
Either a vertex outside that set has enough non-neighbours for the
neighbours of a low-degree vertex, or every two outside vertices have
a common neighbour and hence are nonadjacent. We use the same argument
for the two designated extremizers.

H4 is a separate finite obstruction test. Retain a spanning tree and
discard edges down to exactly 42 or 50. The resulting graph would have
to embed into every listed host complement. These larger masks are
full adjacency matrices with entry (i,j) at bit (2*n-1)*i+j. To attack
H4 enumerate the n-vertex induced subgraphs of each host with at most
13 or 16 edges. Up to relabelling, one from each list would need to fit
in the same set of 13 or 16 nonedges. All matrices are checked below
for symmetry, looplessness and triangle-freeness.

We provide the six hosts of order 21 and the five of order 23 in
a useful test order. For each host, discard an induced subgraph from
the search for minimal patterns if it contains an already listed
spanning pattern up to relabelling. Fix the labels of the second
pattern and vary the first by adjacent transpositions. Our external
enumeration found that their union needs at most one more edge to
reach the budget whenever it fits. Adding that edge in every possible
way gives 3187 labelled candidates at order 11 and 11685 at order 12.
Checking successive pattern lists left 590, 128, 64, 0 candidates
and 943, 72, 0 candidates respectively. These counts are guidance for
the last step. Simultaneous exclusion remains an explicit hypothesis.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H4_R1

open Erdos1182 SimpleGraph Finset
open scoped Classical

/-- An independent set of the full size supplies every required edge in the complement. -/
private theorem full {n m : ℕ} (P : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n))
    (X : Finset (Fin m)) (hc : n ≤ X.card) (hi : P.IsIndepSet (X : Set _)) :
    G ⊑ Pᶜ := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let f : Fin n ↪ Fin m := e.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro i j hij
  have ne := f.injective.ne hij.ne
  exact (P.compl_adj _ _).mpr ⟨ne, hi (e i).property (e j).property ne⟩

/-- Send v to x and match its neighbors with the reserved subset T of S. -/
private theorem fill {n m : ℕ} (v : Fin n) (N : Finset (Fin n)) (hv : v ∉ N)
    (x : Fin m) (S T : Finset (Fin m)) (hx : x ∉ S)
    (hc : S.card = n-1) (ht : T ⊆ S) (he : T.card = N.card) :
    ∃ f : Fin n ↪ Fin m, f v = x ∧ (∀ i, i ≠ v → f i ∈ S) ∧
      ∀ i ∈ N, f i ∈ T := by
  let R := (univ : Finset (Fin n)) \ insert v N
  have ce : R.card = (S \ T).card := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hv,
      card_univ, Fintype.card_fin, card_sdiff_of_subset ht, hc, he]
    omega
  let e : N ≃ T := Fintype.equivOfCardEq (by simp [he])
  let u : R ≃ (S \ T : Finset (Fin m)) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using ce)
  let b (i : Fin n) : Fin m :=
    if h : i = v then x else if a : i ∈ N then (e ⟨i,a⟩).val
    else (u ⟨i, mem_sdiff.mpr ⟨mem_univ _, by simp [h, a]⟩⟩).val
  have bx : b v = x := by simp [b]
  have bn (i : Fin n) (h : i ∈ N) : b i = (e ⟨i,h⟩).val := by
    simp [b, ne_of_mem_of_not_mem h hv, h]
  have br (i : Fin n) (h : i ∈ R) : b i = (u ⟨i,h⟩).val := by
    have hh := (mem_sdiff.mp h).2
    rw [mem_insert, not_or] at hh
    simp [b, hh.1, hh.2]
  have bt (i : Fin n) (h : i ∈ N) : b i ∈ T := by
    rw [bn i h]
    exact (e _).property
  have bs (i : Fin n) (h : i ∈ R) : b i ∈ S \ T := by
    rw [br i h]
    exact (u _).property
  have split (i : Fin n) (h : i ≠ v) : i ∈ N ∨ i ∈ R := by
    by_cases z : i ∈ N
    · exact Or.inl z
    · exact Or.inr (by simp [R, h, z])
  have be (i : Fin n) (h : i ≠ v) : b i ∈ S := by
    rcases split i h with z | z
    · exact ht (bt _ z)
    · exact (mem_sdiff.mp (bs _ z)).1
  have inj : Function.Injective b := by
    intro i j h
    by_cases hi : i = v
    · subst i
      by_contra ne
      exact hx (bx ▸ h.symm ▸ be j (Ne.symm ne))
    by_cases hj : j = v
    · subst j
      exact (hx (bx ▸ h ▸ be i hi)).elim
    rcases split i hi with a | a <;> rcases split j hj with c | c
    · rw [bn i a, bn j c] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · exact ((mem_sdiff.mp (bs _ c)).2 (h ▸ bt _ a)).elim
    · exact ((mem_sdiff.mp (bs _ a)).2 (h.symm ▸ bt _ c)).elim
    · rw [br i a, br j c] at h
      exact congrArg Subtype.val (u.injective (Subtype.ext h))
  exact ⟨⟨b,inj⟩, bx, be, bt⟩

/-- Either an outside vertex misses enough vertices of the independent set,
or every pair outside has a common neighbor and hence is nonadjacent. -/
theorem largeIndependent {n : ℕ} (hn : 1 ≤ n) (P : SimpleGraph (Fin (2*n-1)))
    (hP : P.CliqueFree 3)
    (hS : ∃ S : Finset (Fin (2*n-1)), n-1 ≤ S.card ∧ P.IsIndepSet (S : Set _))
    (G : SimpleGraph (Fin n)) (hd : ∃ v : Fin n, 2 * G.degree v ≤ n) : G ⊑ Pᶜ := by
  obtain ⟨A, ca, ia⟩ := hS
  obtain ⟨S, sa, cs⟩ := exists_subset_card_eq ca
  have si : P.IsIndepSet (S : Set _) := fun _ hi _ hj => ia (sa hi) (sa hj)
  obtain ⟨v, dv⟩ := hd
  let miss (x : Fin (2*n-1)) := S.filter (fun y => ¬P.Adj x y)
  by_cases good : ∃ x, x ∉ S ∧ G.degree v ≤ (miss x).card
  · obtain ⟨x,hx,hc⟩ := good
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq hc
    obtain ⟨f,hf,fs,ft⟩ := fill v (G.neighborFinset v) (G.notMem_neighborFinset_self v)
      x S T hx cs (ht.trans (filter_subset _ _)) (ct.trans (G.card_neighborFinset_eq_degree v).symm)
    have side (i : Fin n) (hi : G.Adj v i) : ¬P.Adj (f v) (f i) := by
      rw [hf]
      exact (mem_filter.mp (ht (ft _ ((G.mem_neighborFinset _ _).mpr hi)))).2
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro i j hij
    have ne := f.injective.ne hij.ne
    refine (P.compl_adj _ _).mpr ⟨ne, ?_⟩
    by_cases hi : i = v
    · subst i
      exact side _ hij
    by_cases hj : j = v
    · subst j
      exact fun h => side _ hij.symm h.symm
    exact si (fs i hi) (fs j hj) ne
  · let X := (univ : Finset (Fin (2*n-1))) \ S
    have card : n ≤ X.card := by
      unfold X
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, cs]
      omega
    have small (x : Fin (2*n-1)) (hx : x ∈ X) : (miss x).card < G.degree v :=
      lt_of_not_ge (fun ge => good ⟨x, (mem_sdiff.mp hx).2, ge⟩)
    apply full P G X card
    intro i hi j hj hne
    have hu := card_union_le (miss i) (miss j)
    have ci := small _ hi
    have cj := small _ hj
    obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card
      (show (miss i ∪ miss j).card < S.card by omega)
    have hi' : P.Adj i z := by
      by_contra no
      exact hout (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,no⟩)))
    have hj' : P.Adj j z := by
      by_contra no
      exact hout (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,no⟩)))
    exact P.isIndepSet_neighborSet_of_triangleFree hP z hi'.symm hj'.symm hne

private theorem lowDegree {n : ℕ} (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard ≤ 23) (d : ℕ) (h : 46 < n * (d+1)) :
    ∃ v, G.degree v ≤ d := by
  by_contra! all
  have bound : n*(d+1) ≤ ∑ v, G.degree v := by
    calc
      _ = ∑ _v : Fin n, (d+1) := by simp
      _ ≤ _ := sum_le_sum (fun v _ => all v)
  rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card, Set.fintypeCard_eq_ncard] at bound
  omega

theorem large11 (P : SimpleGraph (Fin 21)) (hP : P.CliqueFree 3)
    (hS : ∃ S : Finset (Fin 21), 10 ≤ S.card ∧ P.IsIndepSet (S : Set _))
    (G : SimpleGraph (Fin 11)) (hd : ∃ v, G.degree v ≤ 4) : G ⊑ Pᶜ := by
  obtain ⟨v,hv⟩ := hd
  exact largeIndependent (n := 11) (by decide) P hP hS G ⟨v, by omega⟩

theorem large12 (P : SimpleGraph (Fin 23)) (hP : P.CliqueFree 3)
    (hS : ∃ S : Finset (Fin 23), 11 ≤ S.card ∧ P.IsIndepSet (S : Set _))
    (G : SimpleGraph (Fin 12)) (hd : ∃ v, G.degree v ≤ 3) : G ⊑ Pᶜ := by
  obtain ⟨v,hv⟩ := hd
  exact largeIndependent (n := 12) (by decide) P hP hS G ⟨v, by omega⟩

theorem sparse11 (P : SimpleGraph (Fin 21)) (hP : P.CliqueFree 3)
    (hS : ∃ S : Finset (Fin 21), 10 ≤ S.card ∧ P.IsIndepSet (S : Set _))
    (G : SimpleGraph (Fin 11)) (he : G.edgeSet.ncard ≤ 23) : G ⊑ Pᶜ :=
  large11 P hP hS G (lowDegree G he 4 (by decide))

theorem sparse12 (P : SimpleGraph (Fin 23)) (hP : P.CliqueFree 3)
    (hS : ∃ S : Finset (Fin 23), 11 ≤ S.card ∧ P.IsIndepSet (S : Set _))
    (G : SimpleGraph (Fin 12)) (he : G.edgeSet.ncard ≤ 23) : G ⊑ Pᶜ :=
  large12 P hP hS G (lowDegree G he 3 (by decide))

/-- The neighbors of v each account for themselves and their other neighbors.
Maximality ensures these sets cover every vertex except v. -/
private theorem radiusTwo {m : ℕ} (P : SimpleGraph (Fin m))
    (hm : Maximal (fun D : SimpleGraph (Fin m) => D.CliqueFree 3) P)
    (v : Fin m) (d : ℕ) (hd : ∀ i, P.degree i ≤ d) :
    m ≤ 1 + P.degree v * d := by
  let N := P.neighborFinset v
  let T (i : Fin m) := insert i ((P.neighborFinset i).erase v)
  have cap : (N.biUnion T).card ≤ N.card * d := by
    apply card_biUnion_le_card_mul
    intro i hi
    have hv : v ∈ P.neighborFinset i :=
      (P.mem_neighborFinset i v).mpr ((P.mem_neighborFinset v i).mp hi).symm
    have hle := card_insert_le i ((P.neighborFinset i).erase v)
    have hpos := card_pos.mpr (show (P.neighborFinset i).Nonempty from ⟨v,hv⟩)
    rw [card_erase_of_mem hv] at hle
    have hi' := hd i
    rw [← P.card_neighborFinset_eq_degree] at hi'
    unfold T
    omega
  have cover : (univ : Finset (Fin m)) ⊆ insert v (N.biUnion T) := by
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
  have bound := (card_le_card cover).trans (card_insert_le v (N.biUnion T))
  rw [card_univ, Fintype.card_fin] at bound
  change (N.biUnion T).card ≤ (P.neighborFinset v).card * d at cap
  rw [P.card_neighborFinset_eq_degree] at cap
  omega

theorem narrow {n : ℕ} (hn : 11 ≤ n) (P : SimpleGraph (Fin (2*n-1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (2*n-1)) => D.CliqueFree 3) P)
    (small : ∀ S : Finset (Fin (2*n-1)), P.IsIndepSet (S : Set _) → S.card ≤ n-2) :
    (∀ v, 3 ≤ P.degree v ∧ P.degree v ≤ n-2) ∧ (∃ v, 5 ≤ P.degree v) := by
  have upper (v : Fin (2*n-1)) : P.degree v ≤ n-2 := by
    rw [← P.card_neighborFinset_eq_degree]
    apply small
    intro i hi j hj hne
    exact P.isIndepSet_neighborSet_of_triangleFree hm.1 v
      ((P.mem_neighborFinset _ _).mp hi) ((P.mem_neighborFinset _ _).mp hj) hne
  constructor
  · intro v
    refine ⟨?_, upper v⟩
    by_contra! hv
    have hb := radiusTwo P hm v (n-2) upper
    have hp := Nat.mul_le_mul_right (n-2) (show P.degree v ≤ 2 by omega)
    omega
  · by_contra! low
    let v : Fin (2*n-1) := ⟨0, by omega⟩
    have hb := radiusTwo P hm v 4 (fun i => Nat.le_of_lt_succ (low i))
    have := low v
    omega

/-- The diagrams on p. 19 of Brandt, Brinkmann and Harmuth (1998)
encode nonedges. Vertex zero is the rightmost dot, then the labels
run counterclockwise. All six complements have diameter at most two. -/
theorem table_graph_sizes {n q : ℕ}
    (hq : (n = 11 ∧ q ∈ ([17635291972269, 2286572151] : List ℕ)) ∨
      (n = 12 ∧ q ∈ ([144686968567256749, 705096276267693, 284159010423,
        290499785474526071] : List ℕ))) :
    ∃ G : SimpleGraph (Fin n),
      (∀ i j : Fin n, i < j →
        (G.Adj i j ↔ q.testBit (j.val*(j.val-1)/2+i.val) = false)) ∧
      G.Connected ∧
      G.edgeSet.ncard = (if n = 11 then 41 else
        if q = 144686968567256749 ∨ q = 705096276267693 then 49 else 48) ∧
      (q = 2286572151 ∨ q = 144686968567256749 → ∃ v : Fin n, 2 * G.degree v ≤ n) := by
  let edge (i j : Fin n) : Bool :=
    decide (i ≠ j) && !(q.testBit (max i.val j.val * (max i.val j.val-1)/2 + min i.val j.val))
  let N (i : Fin n) := univ.filter (fun j => edge i j = true)
  have data :
      (∀ i j : Fin n, ∃ k, edge i k = true ∧ edge k j = true) ∧
      (∑ i, (N i).card) = 2 * (if n = 11 then 41 else
        if q = 144686968567256749 ∨ q = 705096276267693 then 49 else 48) ∧
      (q = 2286572151 ∨ q = 144686968567256749 → ∃ v : Fin n, 2 * (N v).card ≤ n) := by
    dsimp only [N, edge]
    rcases hq with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl <;> decide +kernel
    · rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => edge i j = true
      symm := ⟨by
        intro i j h
        simpa only [edge, max_comm j.val i.val, min_comm j.val i.val, ne_comm (a := j)] using h⟩
      loopless := ⟨by intro i; simp [edge]⟩ }
  have deg (i : Fin n) : G.degree i = (N i).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext j
    rw [mem_neighborFinset]
    simp only [N, mem_filter, mem_univ, true_and]
    rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro i j lt
    change edge i j = true ↔ _
    simp [edge, lt.ne, max_eq_right (Fin.le_def.mp lt.le), min_eq_left (Fin.le_def.mp lt.le)]
  · have hn : 0 < n := by rcases hq with h | h <;> omega
    let i : Fin n := ⟨0,hn⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨i, ?_⟩
    intro j
    obtain ⟨k, a, b⟩ := data.1 i j
    exact (show G.Adj i k from a).reachable.trans (show G.Adj k j from b).reachable
  · have count := G.sum_degrees_eq_twice_card_edges
    simp only [deg] at count
    have hcard : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    rw [hcard]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (count.symm.trans data.2.1)
  · intro h
    obtain ⟨v, hv⟩ := data.2.2 h
    have degH (H : SimpleGraph (Fin n)) (hH : ∀ i j, H.Adj i j ↔ edge i j = true) :
        H.degree v = (N v).card := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext j
      simp only [N, mem_neighborFinset, mem_filter, mem_univ, true_and, hH]
    exact ⟨v, by rwa [degH G (fun _ _ => Iff.rfl)]⟩

theorem table_graph {n q : ℕ}
    (hq : (n = 11 ∧ q ∈ ([17635291972269, 2286572151] : List ℕ)) ∨
      (n = 12 ∧ q ∈ ([144686968567256749, 705096276267693, 284159010423,
        290499785474526071] : List ℕ))) :
    ∃ G : SimpleGraph (Fin n),
      (∀ i j : Fin n, i < j →
        (G.Adj i j ↔ q.testBit (j.val*(j.val-1)/2+i.val) = false)) ∧
      G.Connected ∧ (q = 2286572151 → G.edgeSet.ncard = 41) ∧
      (q = 144686968567256749 → G.edgeSet.ncard = 49) ∧
      (q = 2286572151 ∨ q = 144686968567256749 → ∃ v : Fin n, 2 * G.degree v ≤ n) := by
  obtain ⟨G, he, hc, hs, hd⟩ := table_graph_sizes hq
  refine ⟨G, he, hc, ?_, ?_, hd⟩
  · rintro rfl
    simp at hq
    simpa [hq] using hs
  · rintro rfl
    simp at hq
    simpa [hq] using hs

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/359188
-- The Ramsey criterion and the spanning-tree interpolation argument below
-- use the parent reduction by @bigdegenenergy.

private theorem edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private theorem split_obstruction {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 * n - 1)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ R ∨ G ⊑ Rᶜ) := by
  intro R
  classical
  rintro (h | h)
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have h01 : ¬ ((e 0).val < n - 1 ↔ (e 1).val < n - 1) := he (show (0 : Fin 3) ≠ 1 by decide)
    have h02 : ¬ ((e 0).val < n - 1 ↔ (e 2).val < n - 1) := he (show (0 : Fin 3) ≠ 2 by decide)
    have h12 : ¬ ((e 1).val < n - 1 ↔ (e 2).val < n - 1) := he (show (1 : Fin 3) ≠ 2 by decide)
    tauto
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have step {i j : Fin n} (hij : G.Adj i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      not_not.mp ((he hij : Rᶜ.Adj (e i) (e j)).2)
    have path {i j : Fin n} (w : G.Walk i j) : ((e i).val < n - 1 ↔ (e j).val < n - 1) := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (step h).trans ih
    have same (i j : Fin n) : ((e i).val < n - 1 ↔ (e j).val < n - 1) :=
      (hG.preconnected i j).elim path
    let g (i : Fin n) : Fin (n - 1) :=
      ⟨if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1), by
        have := (e i).isLt
        split <;> omega⟩
    have hg : Function.Injective g := by
      intro i j hij
      apply e.injective
      apply Fin.ext
      have hh := congrArg Fin.val hij
      change (if (e i).val < n - 1 then (e i).val else (e i).val - (n - 1)) =
        (if (e j).val < n - 1 then (e j).val else (e j).val - (n - 1)) at hh
      by_cases hi : (e i).val < n - 1
      · simpa [hi, (same i j).mp hi] using hh
      · have hj : ¬ (e j).val < n - 1 := fun hj => hi ((same i j).mpr hj)
        simp only [if_neg hi, if_neg hj] at hh
        omega
    have hcard := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hcard
    omega

private theorem good_iff {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    IsTriangleGood G ↔ ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 → G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 2 * n - 1 ↔ _
  constructor
  · intro h C ht
    have hne : S.Nonempty := by
      by_contra hs
      rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact (hmem C).resolve_left (by
      simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)
  · intro h
    have hm : 2 * n - 1 ∈ S := by
      intro C
      by_cases ht : C.CliqueFree 3
      · exact Or.inr (h C ht)
      · exact Or.inl (by
          simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
    apply le_antisymm (Nat.sInf_le hm)
    by_contra! hlt
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    let R : SimpleGraph (Fin (sInf S)) :=
      { Adj := fun i j => ¬ (i.val < n - 1 ↔ j.val < n - 1)
        symm := ⟨fun _ _ h k => h k.symm⟩
        loopless := ⟨fun _ h => h Iff.rfl⟩ }
    exact split_obstruction (by omega) hlt hG (hmem R)

private theorem le_f_of_good {n q : ℕ} (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard = q) (good : IsTriangleGood G) : q ≤ f n := by
  classical
  unfold f
  apply le_csSup
  · refine ⟨n.choose 2, ?_⟩
    rintro k ⟨H, _, rfl, _⟩
    rw [edgeNumber]
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
    simpa only [Fintype.card_fin] using h
  · exact ⟨G, gc, size, good⟩

private theorem triangle_free_of_all {h : ℕ} (C : SimpleGraph (Fin h))
    (ht : ∀ i j k, C.Adj i j → C.Adj i k → ¬ C.Adj j k) : C.CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact ht a b c hab hac hbc
private theorem intermediate {n q : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hq : n - 1 ≤ q) (hm : q ≤ G.edgeSet.ncard) :
    ∃ B : SimpleGraph (Fin n), B ≤ G ∧ B.Connected ∧ B.edgeSet.ncard = q := by
  classical
  obtain ⟨T, hTG, ht⟩ := hc.exists_isTree_le
  have hTcard : T.edgeFinset.card = n - 1 := by
    have h := ht.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  have hGcard : q ≤ G.edgeFinset.card := by rwa [← edgeNumber]
  obtain ⟨W, hTW, hWG, hw⟩ := Finset.exists_subsuperset_card_eq hsub (by omega) hGcard
  let B : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (W : Set (Sym2 (Fin n)))
  have hBedge : B.edgeSet = (W : Set (Sym2 (Fin n))) := by
    ext e
    simp only [B, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeFinset (hWG h)⟩⟩
  have hTB : T ≤ B := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hBedge]
    intro e he
    exact hTW (SimpleGraph.mem_edgeFinset.mpr he)
  have hBG : B ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hBedge]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (hWG he)
  refine ⟨B, hBG, ht.connected.mono hTB, ?_⟩
  rw [hBedge, Set.ncard_coe_finset, hw]

/-- Extend a sparse graph on the same labelled vertex set until it has exactly
23 edges. Keeping the original edges preserves connectedness. -/
private theorem pad {n : ℕ} (hn : 23 ≤ n.choose 2)
    {G : SimpleGraph (Fin n)} (hc : G.Connected) (he : G.edgeSet.ncard ≤ 23) :
    ∃ B : SimpleGraph (Fin n), G ≤ B ∧ B.Connected ∧ B.edgeSet.ncard = 23 := by
  classical
  let T : SimpleGraph (Fin n) := ⊤
  have ht : 23 ≤ T.edgeFinset.card := by
    unfold T
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact hn
  rw [edgeNumber] at he
  obtain ⟨W, hg, hw, c⟩ :=
    Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G ≤ T from le_top)) he ht
  let B := SimpleGraph.fromEdgeSet (W : Set (Sym2 (Fin n)))
  have hB : B.edgeSet = (W : Set (Sym2 (Fin n))) := by
    ext e
    simp only [B, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, T.not_isDiag_of_mem_edgeFinset (hw h)⟩⟩
  have hle : G ≤ B := by
    rw [← edgeSet_subset_edgeSet, hB]
    exact fun _ h => hg (mem_edgeFinset.mpr h)
  exact ⟨B, hle, hc.mono hle, by rw [hB, Set.ncard_coe_finset, c]⟩

/-- It suffices to test maximal triangle-free hosts whose independent sets
have size at most n−2. On larger independent sets use the low-degree lemma. -/
private theorem via_small {n : ℕ} (hn : 11 ≤ n) (G : SimpleGraph (Fin n))
    (hc : G.Connected)
    (large : ∀ P : SimpleGraph (Fin (2*n-1)), P.CliqueFree 3 →
      (∃ S : Finset (Fin (2*n-1)), n-1 ≤ S.card ∧ P.IsIndepSet (S : Set _)) → G ⊑ Pᶜ)
    (small : ∀ P : SimpleGraph (Fin (2*n-1)),
      Maximal (fun A => A.CliqueFree 3) P →
      (∀ S : Finset (Fin (2*n-1)), P.IsIndepSet (S : Set _) → S.card ≤ n-2) →
      (∀ v, 3 ≤ P.degree v ∧ P.degree v ≤ n-2) → (∃ v, 5 ≤ P.degree v) → G ⊑ Pᶜ) :
    IsTriangleGood G := by
  apply (good_iff (by omega) hc).mpr
  intro C ht
  let U := {P : SimpleGraph (Fin (2*n-1)) | C ≤ P ∧ P.CliqueFree 3}
  obtain ⟨P, ⟨hle,hp⟩, hm⟩ := U.toFinite.exists_maximal ⟨C, le_rfl, ht⟩
  have mx : Maximal (fun D : SimpleGraph (Fin (2*n-1)) => D.CliqueFree 3) P :=
    ⟨hp, fun _ hf h => hm ⟨hle.trans h, hf⟩ h⟩
  refine IsContained.mono_right ?_ (compl_le_compl hle)
  by_cases h : ∃ S : Finset (Fin (2*n-1)), n-1 ≤ S.card ∧ P.IsIndepSet (S : Set _)
  · exact large P hp h
  have low (S : Finset (Fin (2*n-1))) (hi : P.IsIndepSet (S : Set _)) : S.card ≤ n-2 := by
    by_contra! ht'
    exact h ⟨S, by omega, hi⟩
  obtain ⟨bounds, high⟩ := narrow hn P mx low
  exact small P mx low bounds high

/-- The sparse graph is labelled in template order. Compose its inverse
labelling with the placement of the same template into the host. -/
private theorem combine {n k q : ℕ} (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin k))
    (e : Fin n ≃ Fin n) (f : Fin n ↪ Fin k)
    (cov : ∀ i j : Fin n, i < j → G.Adj (e i) (e j) →
      q.testBit (j.val*(j.val-1)/2+i.val) = false)
    (fit : ∀ i j : Fin n, i < j → q.testBit (j.val*(j.val-1)/2+i.val) = false →
      ¬P.Adj (f i) (f j)) : G ⊑ Pᶜ := by
  let b := e.symm.toEmbedding.trans f
  refine isContained_iff_exists_le_comap.mpr ⟨b, ?_⟩
  intro i j h
  refine (P.compl_adj _ _).mpr ⟨b.injective.ne h.ne, ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  change ¬ P.Adj (f (e.symm (e x))) (f (e.symm (e y)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases lt_or_gt_of_ne (show x ≠ y from fun eq => h.ne (congrArg e eq)) with hxy | hyx
  · exact fit x y hxy (cov x y hxy h)
  · exact fun had => fit y x hyx (cov y x hyx h.symm) had.symm

/- Check looplessness, symmetry and triangle-freeness directly. -/
set_option maxHeartbeats 10000000 in
private theorem seed_ok (n : ℕ) (hn : n = 11 ∨ n = 12) :
    ∀ m ∈ (if n = 11 then [
        0xff0007f8003fc001fe000ff00007f8003fc001fe000fff8007fc003fe001ff000fff8007fc003fe001ff00007f8003fc001fe000ff00,
        0x7210339081e342131a1098c848383181c18c303060626480934203640c1b207806d0304940444901c1860e10c0884998214f00c598062c,
        0xa1085a84212a1086a8420aa1082a8420aa1082a8430aa1042a8410aa1042a8410aa1842a8210aa0842a8210aa0842ac210a90842b4210a,
        0x4703820703ee070086858452322340cc614125050530841448d02903412429044a132160690589a61083185049414129034124290891a0,
        0xf0000854214150861443105184528c216a1094a8425a2184205c108350421c4180710c700a11c208560821d0210c228610a90842a4218a,
        0xc0c0f990c84c49818181ec0c0f030b2824a691341446505990c84c49808ca0a89a0a4243292126890934848659b0b04e4a426c2c139290]
      else [
        0x7fc000ff8001ff0003fe0007fc0000ff8001ff0003fe0007fc000fffc000ff8001ff0003fe0007ffe000ffc001ff8003ff0007fe00007fc000ff8001ff0003fe00,
        0x40003cf8000600f0040829680a0b500a0f20828702b0502290502294102a1412901a44903848903c1810b4025a1020781024381024b019d05011d0502594104d1410,
        0xf1c0021c0e0408a998418d9041cc942109a4280d60284d0831b208399408a9932a204338204b182224280d60284ca1084c6704096304432a204270e4035464131560,
        0xff8001ff0003fe0000ff8001ff0003fe0000ff0001fe0003ff8000ff0001fe0003ff8000ff0001fe0003ff8001ff0003fe0000ff8001ff0003fe0000ff8001ff00,
        0x81c01ee070021606341622a894238212b0901394109195521c42d05444d0c6041622a8942390b0318b480a0b48424a485090942094842094a03343182a43885a0a88] : List ℕ),
    let e := fun (i j : Fin (2*n-1)) => m.testBit (i.val*(2*n-1)+j.val) = true
    (∀ i, ¬ e i i) ∧ (∀ i j, e i j → e j i) ∧
      (∀ i j, e i j → ∀ k, e i k → ¬ e j k) := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- Test only connected graphs with exactly 23 edges, against the two
or four dense templates of BBH98, page 19. A set bit is a nonedge. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 11 ∨ n = 12 → ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard = 23 →
    ∃ q ∈ (if n = 11 then [17635291972269, 2286572151] else
      [144686968567256749, 705096276267693, 284159010423, 290499785474526071] : List ℕ),
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, i < j → G.Adj (e i) (e j) →
      q.testBit (j.val*(j.val-1)/2+i.val) = false

/-- Place each of the order-11 templates in the complement of a
maximal triangle-free host of small independence number. -/
def H2 : Prop :=
  ∀ P : SimpleGraph (Fin 21),
    Maximal (fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) P →
    (∀ S : Finset (Fin 21), P.IsIndepSet (S : Set _) → S.card ≤ 9) →
    (∀ v, 3 ≤ P.degree v ∧ P.degree v ≤ 9) → (∃ v, 5 ≤ P.degree v) →
    ∀ q ∈ ([17635291972269, 2286572151] : List ℕ),
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i < j →
      q.testBit (j.val*(j.val-1)/2+i.val) = false → ¬ P.Adj (f i) (f j)

/-- Place each of the order-12 templates in the complement of a
maximal triangle-free host of small independence number. -/
def H3 : Prop :=
  ∀ P : SimpleGraph (Fin 23),
    Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) P →
    (∀ S : Finset (Fin 23), P.IsIndepSet (S : Set _) → S.card ≤ 10) →
    (∀ v, 3 ≤ P.degree v ∧ P.degree v ≤ 10) → (∃ v, 5 ≤ P.degree v) →
    ∀ q ∈ ([144686968567256749, 705096276267693, 284159010423, 290499785474526071] : List ℕ),
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j : Fin 12, i < j →
      q.testBit (j.val*(j.val-1)/2+i.val) = false → ¬ P.Adj (f i) (f j)

/-- No connected graph of the first excluded edge count embeds
in the complements of all the indicated triangle-free hosts.
Each integer is a symmetric adjacency matrix, with full rows including
the diagonal, least significant bit first. -/
def H4 : Prop :=
  ∀ n : ℕ, n = 11 ∨ n = 12 → ∀ G : SimpleGraph (Fin n), G.Connected →
    G.edgeSet.ncard = (if n = 11 then 42 else 50) →
    (∀ m ∈ (if n = 11 then [
        0xff0007f8003fc001fe000ff00007f8003fc001fe000fff8007fc003fe001ff000fff8007fc003fe001ff00007f8003fc001fe000ff00,
        0x7210339081e342131a1098c848383181c18c303060626480934203640c1b207806d0304940444901c1860e10c0884998214f00c598062c,
        0xa1085a84212a1086a8420aa1082a8420aa1082a8430aa1042a8410aa1042a8410aa1842a8210aa0842a8210aa0842ac210a90842b4210a,
        0x4703820703ee070086858452322340cc614125050530841448d02903412429044a132160690589a61083185049414129034124290891a0,
        0xf0000854214150861443105184528c216a1094a8425a2184205c108350421c4180710c700a11c208560821d0210c228610a90842a4218a,
        0xc0c0f990c84c49818181ec0c0f030b2824a691341446505990c84c49808ca0a89a0a4243292126890934848659b0b04e4a426c2c139290]
      else [
        0x7fc000ff8001ff0003fe0007fc0000ff8001ff0003fe0007fc000fffc000ff8001ff0003fe0007ffe000ffc001ff8003ff0007fe00007fc000ff8001ff0003fe00,
        0x40003cf8000600f0040829680a0b500a0f20828702b0502290502294102a1412901a44903848903c1810b4025a1020781024381024b019d05011d0502594104d1410,
        0xf1c0021c0e0408a998418d9041cc942109a4280d60284d0831b208399408a9932a204338204b182224280d60284ca1084c6704096304432a204270e4035464131560,
        0xff8001ff0003fe0000ff8001ff0003fe0000ff0001fe0003ff8000ff0001fe0003ff8000ff0001fe0003ff8001ff0003fe0000ff8001ff0003fe0000ff8001ff00,
        0x81c01ee070021606341622a894238212b0901394109195521c42d05444d0c6041622a8942390b0318b480a0b48424a485090942094842094a03343182a43885a0a88] : List ℕ),
      ∃ a : Fin n ↪ Fin (2*n-1), ∀ i j, G.Adj i j →
        m.testBit ((a i).val*(2*n-1)+(a j).val) = false) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H4 := by
  intro cov p11 p12 block
  have lower11 (cover : H1) (place : H2) :
      23 ≤ F 11 ∧ 41 ≤ f 11 := by
    constructor
    · apply le_F (by decide)
      intro G hc he
      apply via_small (by decide) G hc
      · exact fun P ht hS => sparse11 P ht hS G he
      intro P hm small bounds high
      obtain ⟨B, sub, bc, count⟩ := pad (by decide) hc he
      obtain ⟨q,hq,e,cov⟩ := cover 11 (Or.inl rfl) B bc count
      obtain ⟨a,ha⟩ := place P hm small bounds high q hq
      exact IsContained.mono_left sub (combine B P e a cov ha)
    · obtain ⟨G, spec, hc, s, t, hd⟩ :=
        table_graph (n := 11) (q := 2286572151) (Or.inl ⟨rfl, by decide⟩)
      apply le_f_of_good G hc (s rfl)
      apply via_small (by decide) G hc
      · exact fun P ht hS => largeIndependent (n := 11) (by decide)
          P ht hS G (hd (Or.inl rfl))
      intro P hm small bounds high
      obtain ⟨a,ha⟩ := place P hm small bounds high 2286572151 (by decide)
      exact combine G P (Equiv.refl _) a (fun i j h => (spec i j h).mp) ha

  have lower12 (cover : H1) (place : H3) :
      23 ≤ F 12 ∧ 49 ≤ f 12 := by
    constructor
    · apply le_F (by decide)
      intro G hc he
      apply via_small (by decide) G hc
      · exact fun P ht hS => sparse12 P ht hS G he
      intro P hm small bounds high
      obtain ⟨B, sub, bc, count⟩ := pad (by decide) hc he
      obtain ⟨q,hq,e,cov⟩ := cover 12 (Or.inr rfl) B bc count
      obtain ⟨a,ha⟩ := place P hm small bounds high q hq
      exact IsContained.mono_left sub (combine B P e a cov ha)
    · obtain ⟨G, spec, hc, s, t, hd⟩ :=
        table_graph (n := 12) (q := 144686968567256749) (Or.inr ⟨rfl, by decide⟩)
      apply le_f_of_good G hc (t rfl)
      apply via_small (by decide) G hc
      · exact fun P ht hS => largeIndependent (n := 12) (by decide)
          P ht hS G (hd (Or.inr rfl))
      intro P hm small bounds high
      obtain ⟨a,ha⟩ := place P hm small bounds high 144686968567256749 (by decide)
      exact combine G P (Equiv.refl _) a (fun i j h => (spec i j h).mp) ha

  have upper (block : H4) (n : ℕ) (hn : n = 11 ∨ n = 12) :
      f n ≤ (if n = 11 then 41 else 49) := by
    let q : ℕ := if n = 11 then 42 else 50
    have hn' : 2 ≤ n := by omega
    unfold f
    apply csSup_le'
    rintro z ⟨A, ac, rfl, good⟩
    by_contra! h
    have lower : n - 1 ≤ q := by unfold q; split <;> omega
    have hq : q ≤ A.edgeSet.ncard := by unfold q; split_ifs at * <;> omega
    obtain ⟨G, sub, gc, count⟩ := intermediate ac lower hq
    have always (P : SimpleGraph (Fin (2*n-1))) (ht : P.CliqueFree 3) : G ⊑ Pᶜ :=
      IsContained.mono_left sub ((good_iff hn' ac).mp good P ht)
    apply block n hn G gc count
    intro m hm
    obtain ⟨irr, sym, tri⟩ := seed_ok n hn m hm
    let P : SimpleGraph (Fin (2*n-1)) :=
      { Adj := fun i j => m.testBit (i.val*(2*n-1)+j.val) = true
        symm := ⟨sym⟩
        loopless := ⟨irr⟩ }
    have ht : P.CliqueFree 3 := triangle_free_of_all P (fun i j k e => tri i j e k)
    obtain ⟨e,he⟩ := isContained_iff_exists_le_comap.mp (always P ht)
    refine ⟨e, ?_⟩
    intro i j hij
    exact Bool.eq_false_iff.mpr ((P.compl_adj (e i) (e j)).mp (he hij)).2
  obtain ⟨a,b⟩ := lower11 cov p11
  obtain ⟨c,d⟩ := lower12 cov p12
  exact ⟨a, le_antisymm (upper block 11 (Or.inl rfl)) b,
    c, le_antisymm (upper block 12 (Or.inr rfl)) d⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H4_R1
