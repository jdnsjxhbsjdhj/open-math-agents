import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2
import Mathlib

-- Credit: @rpwr021
-- Formalization: gpt-6.3-astra (count, witnesses, embedding and integration)
-- and claude-opus-5-6 (Ramsey transport and graph bounds).
-- The 13 vertices outside the first six have internal degree four. Count
-- each private neighbor twice to force a four-neighbor row with a private
-- neighbor. Its other three neighbors give distinct secondary labels.

-- Ramsey bound: among_neighbors through independent_four, from Erdos23NineOutside
-- in the proof by @Digital-ZEL (PR #50313).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0a723747191a53c100bc8de114dc15dbe94e76e/proofs/Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H1.lean#L1026-L1115 (via LTS Wiki)
-- That file also credits PR #36975 for the small-quotient lemmas.

namespace E1182Candidate
open Finset SimpleGraph
open scoped Classical

namespace GraphAux

private lemma among_neighbors {V : Type*} [DecidableEq V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (S : Finset V) (v : V) {k : ℕ} (h : k≤(S.filter (G.Adj v)).card) :
    ∃ T⊆S,T.card=k ∧ ∀ a∈T,∀ b∈T,¬G.Adj a b := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq h
  refine ⟨T,fun _ ha => (mem_filter.mp (sub ha)).1,card,?_⟩
  intro a ha b hb ab
  exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp (sub ha)).2,(mem_filter.mp (sub hb)).2,ab⟩)

private lemma nonneighbors {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {v : V} (hv : v∈S) :
    ∃ B⊆S,B.card+(S.filter (G.Adj v)).card+1=S.card ∧ ∀ i∈B,i≠v ∧ ¬G.Adj v i := by
  let A := S.filter (G.Adj v)
  let B := S.erase v \ A
  have sub : A ⊆ S.erase v := by
    intro i hi
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨he.ne.symm,hs⟩
  have rem := card_sdiff_add_card_eq_card sub
  have n := card_erase_of_mem hv
  refine ⟨B,fun _ h => (mem_erase.mp (mem_sdiff.mp h).1).2,?_,?_⟩
  · change (S.erase v \ A).card+A.card+1=S.card
    rw [rem,n]; have := card_pos.mpr ⟨v,hv⟩; omega
  · intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact ⟨(mem_erase.mp hs).1,fun e => hn (mem_filter.mpr ⟨(mem_erase.mp hs).2,e⟩)⟩

private lemma add_independent {V : Type*} [DecidableEq V] (G : SimpleGraph V) {v : V} {T : Finset V}
    (free : ∀ a∈T,∀ b∈T,¬G.Adj a b) (away : ∀ i∈T,i≠v ∧ ¬G.Adj v i) :
    (insert v T).card=T.card+1 ∧ ∀ a∈insert v T,∀ b∈insert v T,¬G.Adj a b := by
  refine ⟨card_insert_of_notMem (fun h => (away v h).1 rfl),?_⟩
  intro a ha b hb
  rcases mem_insert.mp ha with ea|ha <;> rcases mem_insert.mp hb with eb|hb
  · rw [ea,eb]; exact G.loopless.irrefl _
  · rw [ea]; exact (away _ hb).2
  · rw [eb]; exact fun e => (away _ ha).2 e.symm
  · exact free _ ha _ hb

private lemma stable_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (S : Finset V) (n : 3≤S.card) :
    ∃ T⊆S,T.card=2 ∧ ∀ a∈T,∀ b∈T,¬G.Adj a b := by
  have ex : ∃ a∈S,∃ b∈S,a≠b ∧ ¬G.Adj a b := by
    by_contra! complete
    obtain ⟨U,sub,card⟩ := exists_subset_card_eq n
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp card
    have ha : a∈S := sub (by simp)
    have hb : b∈S := sub (by simp)
    have hc : c∈S := sub (by simp)
    exact tri _ (is3Clique_triple_iff.mpr ⟨complete a ha b hb ab,complete a ha c hc ac,complete b hb c hc bc⟩)
  obtain ⟨a,ha,b,hb,ne,missing⟩ := ex
  have one : ∀ x∈({b} : Finset V),∀ y∈({b} : Finset V),¬G.Adj x y := by simp
  have z := add_independent (v:=a) G one (by simpa using And.intro ne.symm missing)
  exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),by simpa using z.1,z.2⟩

private lemma stable_three {V : Type*} [DecidableEq V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (S : Finset V) (n : 6≤S.card) :
    ∃ T⊆S,T.card=3 ∧ ∀ a∈T,∀ b∈T,¬G.Adj a b := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<S.card by omega)
  by_cases big : 3≤(S.filter (G.Adj v)).card
  · exact among_neighbors G tri S v big
  obtain ⟨B,sub,count,away⟩ := nonneighbors G hv
  obtain ⟨T,small,card,free⟩ := stable_pair G tri B (by omega)
  have z := add_independent G free (fun i h => away i (small h))
  exact ⟨insert v T,insert_subset hv (small.trans sub),by omega,z.2⟩

/-- The Ramsey bound R(3,4) ≤ 9. A graph on nine vertices cannot be cubic.
A vertex of degree at most two leaves six nonneighbors, which contain
an independent triple. -/
lemma independent_four (G : SimpleGraph (Fin 9)) (tri : G.CliqueFree 3) :
    ∃ T : Finset (Fin 9),T.card=4 ∧ ∀ a∈T,∀ b∈T,¬G.Adj a b := by
  classical
  have deg (v) : (univ.filter (G.Adj v)).card=G.degree v := by
    rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  by_cases big : ∃ v,4≤G.degree v
  · obtain ⟨v,hv⟩ := big
    obtain ⟨T,_,h,ht⟩ := among_neighbors G tri univ v (by simpa only [deg] using hv)
    exact ⟨T,h,ht⟩
  have low : ∃ v,G.degree v≤2 := by
    by_contra! h
    have cubic (v) : G.degree v=3 := by have := h v; have h' : ¬4≤G.degree v := fun z => big ⟨v,z⟩; omega
    have total := G.sum_degrees_eq_twice_card_edges
    simp only [cubic,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
    omega
  obtain ⟨v,hv⟩ := low
  obtain ⟨B,_,count,away⟩ := nonneighbors G (mem_univ v)
  rw [deg,card_univ,Fintype.card_fin] at count
  obtain ⟨T,sub,card,free⟩ := stable_three G tri B (by omega)
  have z := add_independent G free (fun i h => away i (sub h))
  exact ⟨insert v T,by omega,z.2⟩

/-- R(3,4) ≤ 9 inside a vertex set, by pulling the graph back to `Fin 9`. -/
private lemma four_in (C : SimpleGraph (Fin 19)) (tri : C.CliqueFree 3)
    (S : Finset (Fin 19)) (n : 9 ≤ S.card) :
    ∃ T ⊆ S, T.card = 4 ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ C.Adj a b := by
  obtain ⟨U, sub, card⟩ := exists_subset_card_eq n
  let e : Fin 9 ↪ Fin 19 := (U.orderEmbOfFin card).toEmbedding
  obtain ⟨T, hT, free⟩ := independent_four (C.comap e) (tri.comap ⟨(Embedding.comap e C).toCopy⟩)
  refine ⟨T.map e, ?_, by rw [card_map, hT], ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact sub (U.orderEmbOfFin_mem card i)
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact free i hi j hj

private lemma indep {C : SimpleGraph (Fin 19)} {T : Finset (Fin 19)}
    (free : ∀ a ∈ T, ∀ b ∈ T, ¬ C.Adj a b) : C.IsIndepSet (T : Set (Fin 19)) :=
  fun a ha b hb _ => free a (mem_coe.mp ha) b (mem_coe.mp hb)

end GraphAux

open GraphAux in
theorem graph_bounds (C : SimpleGraph (Fin 19)) (A B : Finset (Fin 19))
    (ha : A.card = 6) (hb : B.card = 13) (dis : Disjoint A B) (tri : C.CliqueFree 3)
    (deg : ∀ v, C.degree v ≤ 6)
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (indA : C.IsIndepSet (A : Set (Fin 19)))
    (pos : ∀ b ∈ B, 1 ≤ (A.filter (C.Adj b)).card)
    (no5 : ∀ I : Finset (Fin 19), I ⊆ B → I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 19))) :
    (∀ b ∈ B, (A.filter (C.Adj · b)).card = 1 ∨ (A.filter (C.Adj · b)).card = 2) ∧
    (∀ a ∈ A, (B.filter (C.Adj a)).card ≤ 4) ∧
    (∀ a ∈ A, ((B.filter (C.Adj a)).filter
      (fun b => (A.filter (C.Adj · b)).card = 1)).card ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hbB
    have flip : A.filter (C.Adj · b) = A.filter (C.Adj b) :=
      filter_congr fun _ _ => C.adj_comm _ _
    have inner : 4 ≤ (B.filter (C.Adj b)).card := by
      by_contra small
      obtain ⟨S, sub, count, away⟩ := nonneighbors C hbB
      obtain ⟨T, hT, card, free⟩ := four_in C tri S (by omega)
      have z := add_independent C free (fun i h => away i (hT h))
      exact no5 (insert b T) (insert_subset hbB (hT.trans sub)) (by omega) (indep z.2)
    have total : (A.filter (C.Adj b)).card + (B.filter (C.Adj b)).card ≤ C.degree b := by
      rw [← card_union_of_disjoint (disjoint_filter_filter dis),
        ← C.card_neighborFinset_eq_degree, C.neighborFinset_eq_filter]
      rw [← filter_union]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have h1 := pos b hbB
    have h2 := deg b
    rw [flip]
    omega
  · intro a _
    by_contra big
    obtain ⟨T, sub, card, free⟩ := among_neighbors C tri B a (k := 5) (by omega)
    exact no5 T sub card (indep free)
  · intro a haA
    by_contra big
    obtain ⟨T, sub, card⟩ := exists_subset_card_eq (n := 2) (by omega :
      2 ≤ ((B.filter (C.Adj a)).filter (fun b => (A.filter (C.Adj · b)).card = 1)).card)
    have info (b) (h : b ∈ T) : b ∈ B ∧ C.Adj a b ∧ (A.filter (C.Adj · b)).card = 1 := by
      simpa only [mem_filter, and_assoc] using sub h
    -- A private neighbor of `a` has no other neighbor in `A`.
    have cross (x) (hx : x ∈ A.erase a) (b) (h : b ∈ T) : ¬ C.Adj x b := by
      intro e
      obtain ⟨ne, hxA⟩ := mem_erase.mp hx
      obtain ⟨_, eab, one⟩ := info b h
      exact ne (card_le_one.mp one.le x (mem_filter.mpr ⟨hxA, e⟩) a (mem_filter.mpr ⟨haA, eab⟩))
    have dj : Disjoint (A.erase a) T :=
      dis.mono (erase_subset _ _) fun b h => (info b h).1
    have size : (A.erase a ∪ T).card = 7 := by
      rw [card_union_of_disjoint dj, card_erase_of_mem haA, ha, card]
    apply no7 _ size
    apply indep
    intro x hx y hy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact indA (mem_coe.mpr (mem_of_mem_erase hx)) (mem_coe.mpr (mem_of_mem_erase hy)) e.ne e
    · exact cross x hx y hy e
    · exact cross y hy x hx e.symm
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(info x hx).2.1, (info y hy).2.1, e⟩)

end E1182Candidate

namespace E1182Candidate
open Finset

/-- Counting on the bipartite cut only. In the graph application, two private
neighbors of the same vertex would form an independent seven with the other
five vertices on the left. -/
theorem saturated_row {V : Type} (A B : Finset V) (R : V → V → Prop)
    [DecidableRel R] (ha : A.card = 6) (hb : B.card = 13)
    (col : ∀ b ∈ B, (A.filter (R · b)).card = 1 ∨ (A.filter (R · b)).card = 2)
    (row : ∀ a ∈ A, (B.filter (R a)).card ≤ 4)
    (priv : ∀ a ∈ A, ((B.filter (R a)).filter (fun b => (A.filter (R · b)).card = 1)).card ≤ 1) :
    ∃ a ∈ A, (B.filter (R a)).card = 4 ∧
      ((B.filter (R a)).filter (fun b => (A.filter (R · b)).card = 1)).card = 1 := by
  let d (b : V) := (A.filter (R · b)).card
  let w (a b : V) : ℕ := if R a b then 1 + (if d b = 1 then 1 else 0) else 0
  have hw (b) (h : b ∈ B) : ∑ a ∈ A, w a b = 2 := by
    change (∑ a ∈ A, if R a b then 1 + (if d b = 1 then 1 else 0) else 0) = 2
    rw [← sum_filter, sum_const, smul_eq_mul]
    change d b * (1 + (if d b = 1 then 1 else 0)) = 2
    have hd : d b = 1 ∨ d b = 2 := col b h
    rcases hd with h1|h2 <;> simp [*]
  by_contra hn
  have bound (a) (h : a ∈ A) : ∑ b ∈ B, w a b ≤ 4 := by
    change (∑ b ∈ B, if R a b then 1 + (if d b = 1 then 1 else 0) else 0) ≤ 4
    rw [← sum_filter, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
    change (B.filter (R a)).card +
      ((B.filter (R a)).filter (fun b => (A.filter (R · b)).card = 1)).card ≤ 4
    have h1 := row a h
    have h2 := priv a h
    by_cases h4 : (B.filter (R a)).card = 4
    · have h3 : ((B.filter (R a)).filter (fun b => (A.filter (R · b)).card = 1)).card ≠ 1 :=
        fun he => hn ⟨a,h,h4,he⟩
      omega
    · omega
  have bad : (∑ a ∈ A, ∑ b ∈ B, w a b) ≤ ∑ _a ∈ A, (4 : ℕ) := sum_le_sum bound
  rw [sum_comm, sum_congr rfl hw, sum_const, sum_const, smul_eq_mul, smul_eq_mul, ha, hb] at bad
  omega

end E1182Candidate

namespace E1182Candidate
open Finset SimpleGraph
open scoped Classical

-- Three untouched vertices together with the four neighbors would be independent.
private theorem extract_untouched_bound (C : SimpleGraph (Fin 19)) (T N : Finset (Fin 19))
    (dis : Disjoint T N) (hN : N.card = 4)
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (indT : C.IsIndepSet (T : Set (Fin 19))) (indN : C.IsIndepSet (N : Set (Fin 19)))
    (cross : ∀ i ∈ T, ∀ j ∈ N, ¬ C.Adj i j) : T.card ≤ 2 := by
  by_contra! h
  obtain ⟨S, hS, h3⟩ := exists_subset_card_eq (show 3 ≤ T.card from h)
  apply no7 (S ∪ N)
  · rw [card_union_of_disjoint (dis.mono_left hS), h3, hN]
  intro i hi j hj hij e
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact indT (hS hi) (hS hj) hij e
  · exact cross i (hS hi) j hj e
  · exact cross j (hS hj) i hi e.symm
  · exact indN hi hj hij e

private theorem extract_nodup_of_card (l : List (Fin 19)) (h : l.toFinset.card = l.length) :
    l.Nodup := by
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset (Fin 19)))).mp h

theorem extract (C : SimpleGraph (Fin 19)) (A B : Finset (Fin 19)) (ha : A.card = 6)
    (dis : Disjoint A B) (tri : C.CliqueFree 3)
    (no7 : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (indA : C.IsIndepSet (A : Set (Fin 19)))
    (col : ∀ b ∈ B, (A.filter (C.Adj · b)).card = 1 ∨ (A.filter (C.Adj · b)).card = 2)
    (a : Fin 19) (haA : a ∈ A) (h4 : (B.filter (C.Adj a)).card = 4)
    (h1 : ((B.filter (C.Adj a)).filter (fun b => (A.filter (C.Adj · b)).card = 1)).card = 1) :
    ∃ x y p u z r q v w : Fin 19, ([a,x,y,p,u,z,r,q,v,w] : List (Fin 19)).Nodup ∧
      C.IsIndepSet (↑({a,p,q,r,v,w} : Finset (Fin 19)) : Set (Fin 19)) ∧
      C.IsIndepSet (↑({x,y,u,z} : Finset (Fin 19)) : Set (Fin 19)) ∧
      (∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i x → i = a ∨ i = p) ∧
      (∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i y → i = a ∨ i = q) ∧
      (∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i u → i = a) ∧
      (∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i z → i = a ∨ i = r) := by
  let N := B.filter (C.Adj a)
  change N.card = 4 at h4
  change (N.filter (fun b => (A.filter (C.Adj · b)).card = 1)).card = 1 at h1
  have disN : Disjoint A N := dis.mono_right (filter_subset _ _)
  have indN : C.IsIndepSet (N : Set (Fin 19)) := by
    apply Set.Pairwise.mono _ (C.isIndepSet_neighborSet_of_triangleFree tri a)
    exact fun _ hi => (mem_filter.mp hi).2
  obtain ⟨u, hu⟩ := card_eq_one.mp h1
  have hu' : u ∈ N.filter (fun b => (A.filter (C.Adj · b)).card = 1) := by simp [hu]
  obtain ⟨huN, hu1⟩ := mem_filter.mp hu'
  have only_u : ∀ i ∈ A, C.Adj i u → i = a := by
    have hau : a ∈ A.filter (C.Adj · u) := mem_filter.mpr ⟨haA, (mem_filter.mp huN).2⟩
    exact fun i hi e => card_le_one.mp hu1.le i (mem_filter.mpr ⟨hi, e⟩) a hau
  have other : ∀ b ∈ N.erase u, ∃ d ∈ A, ∀ i ∈ A, C.Adj i b → i = a ∨ i = d := by
    intro b hb
    obtain ⟨hbu, hbN⟩ := mem_erase.mp hb
    obtain ⟨hbB, hab⟩ := mem_filter.mp hbN
    have h2 : (A.filter (C.Adj · b)).card = 2 := by
      refine (col b hbB).resolve_left fun h => hbu ?_
      have hm : b ∈ N.filter (fun j => (A.filter (C.Adj · j)).card = 1) :=
        mem_filter.mpr ⟨hbN, h⟩
      rwa [hu, mem_singleton] at hm
    have ham : a ∈ A.filter (C.Adj · b) := mem_filter.mpr ⟨haA, hab⟩
    obtain ⟨d, hd⟩ := card_eq_one.mp (show ((A.filter (C.Adj · b)).erase a).card = 1 by
      rw [card_erase_of_mem ham, h2])
    have habd : A.filter (C.Adj · b) = {a,d} := by
      rw [← hd, insert_erase ham]
    refine ⟨d, ?_, fun i hi e => ?_⟩
    · have hm : d ∈ A.filter (C.Adj · b) := by simp [habd]
      exact (mem_filter.mp hm).1
    · have hm : i ∈ A.filter (C.Adj · b) := mem_filter.mpr ⟨hi, e⟩
      simpa only [habd, mem_insert, mem_singleton] using hm
  obtain ⟨x, y, z, _, _, _, hxyz⟩ := card_eq_three.mp (show (N.erase u).card = 3 by
    rw [card_erase_of_mem huN, h4])
  obtain ⟨p, hp, only_x⟩ := other x (by simp [hxyz])
  obtain ⟨q, hq, only_y⟩ := other y (by simp [hxyz])
  obtain ⟨r, hr, only_z⟩ := other z (by simp [hxyz])
  have labelsN : ({x,y,u,z} : Finset (Fin 19)) = N := by
    rw [insert_comm y u, insert_comm x u, ← hxyz, insert_erase huN]
  let D : Finset (Fin 19) := {a,p,q,r}
  have sub : D ⊆ A := by simp [D, insert_subset_iff, haA, hp, hq, hr]
  have rem : A \ D ⊆ A := sdiff_subset
  have upper : (A \ D).card ≤ 2 := by
    apply extract_untouched_bound C _ N (disN.mono_left rem) h4 no7
      (Set.Pairwise.mono (coe_subset.mpr rem) indA) indN
    intro i hi j hj e
    obtain ⟨hiA, hiD⟩ := mem_sdiff.mp hi
    apply hiD
    rw [← labelsN] at hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [D, mem_insert, mem_singleton]
    rcases hj with rfl | rfl | rfl | rfl
    · exact (only_x i hiA e).imp_right Or.inl
    · exact (only_y i hiA e).imp_right (fun h => Or.inr (Or.inl h))
    · exact Or.inl (only_u i hiA e)
    · exact (only_z i hiA e).imp_right (fun h => Or.inr (Or.inr h))
  have small : D.card ≤ 4 := by
    simpa [D] using (List.toFinset_card_le (l := [a,p,q,r]))
  have hrem : (A \ D).card = 2 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨v, w, _, hvw⟩ := card_eq_two.mp hrem
  have labelsA : ({a,p,q,r,v,w} : Finset (Fin 19)) = A := by
    have h := union_sdiff_of_subset sub
    rw [hvw] at h
    simpa only [D, insert_union, singleton_union] using h
  refine ⟨x,y,p,u,z,r,q,v,w, ?_⟩
  rw [labelsA, labelsN]
  refine ⟨?_, indA, indN, only_x, only_y, only_u, only_z⟩
  apply extract_nodup_of_card
  have all_labels : [a,x,y,p,u,z,r,q,v,w].toFinset = A ∪ N := by
    rw [← labelsA, ← labelsN]
    ext i
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, false_or, mem_union,
      mem_insert, mem_singleton, or_left_comm, or_comm]
  rw [all_labels, card_union_of_disjoint disN, ha, h4]
  rfl

end E1182Candidate

namespace E1182Candidate

/-- The seven possible edges in the selected ten vertices, in increasing order. -/
def allowed (i j : Fin 10) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5)) ∨
  (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 7) ∨ (i = 5 ∧ j = 6)

set_option maxRecDepth 4096 in
lemma fits : ∀ i j : Fin 10, allowed i j →
    (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = true := by
  intro i j h
  rcases h with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem embed (C : SimpleGraph (Fin 19)) (f : Fin 10 ↪ Fin 19)
    (h : ∀ i j, i < j → C.Adj (f i) (f j) → allowed i j) :
    ∃ g : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (g i) (g j) := by
  refine ⟨f, ?_⟩
  intro i j hij hbit hadj
  have ht := fits i j (h i j hij hadj)
  rw [hbit] at ht
  contradiction

end E1182Candidate

namespace E1182Candidate
open Finset SimpleGraph

set_option maxHeartbeats 900000 in
lemma label (C : SimpleGraph (Fin 19)) (a x y p u z r q v w : Fin 19)
    (nd : ([a,x,y,p,u,z,r,q,v,w] : List (Fin 19)).Nodup)
    (hA : C.IsIndepSet (↑({a,p,q,r,v,w} : Finset (Fin 19)) : Set (Fin 19)))
    (hB : C.IsIndepSet (↑({x,y,u,z} : Finset (Fin 19)) : Set (Fin 19)))
    (hx : ∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i x → i = a ∨ i = p)
    (hy : ∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i y → i = a ∨ i = q)
    (hu : ∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i u → i = a)
    (hz : ∀ i ∈ ({a,p,q,r,v,w} : Finset (Fin 19)), C.Adj i z → i = a ∨ i = r) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  let f : Fin 10 ↪ Fin 19 := ⟨[a,x,y,p,u,z,r,q,v,w].get, List.nodup_iff_injective_get.mp nd⟩
  let L : Finset (Fin 19) := {a,p,q,r,v,w}
  let R : Finset (Fin 19) := {x,y,u,z}
  have split (i : Fin 10) : f i ∈ L ∨ (f i ∈ R ∧ (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5)) := by
    fin_cases i <;> simp [f, L, R]
  have cross (i j : Fin 10) (hi : f i ∈ L) (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5)
      (hadj : C.Adj (f i) (f j)) : allowed i j ∨ allowed j i := by
    rcases hj with rfl | rfl | rfl | rfl
    · have h : f i = f 0 ∨ f i = f 3 := hx _ hi hadj
      simp only [f.injective.eq_iff] at h
      rcases h with rfl | rfl <;> unfold allowed <;> decide
    · have h : f i = f 0 ∨ f i = f 7 := hy _ hi hadj
      simp only [f.injective.eq_iff] at h
      rcases h with rfl | rfl <;> unfold allowed <;> decide
    · have h : f i = f 0 := hu _ hi hadj
      have := f.injective h
      subst i
      unfold allowed
      decide
    · have h : f i = f 0 ∨ f i = f 6 := hz _ hi hadj
      simp only [f.injective.eq_iff] at h
      rcases h with rfl | rfl <;> unfold allowed <;> decide
  have ordered : ∀ i j : Fin 10, allowed i j → i < j := by
    intro i j h
    rcases h with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  apply embed C f
  intro i j hij hadj
  have notrev : ¬ allowed j i := fun h => (not_lt_of_ge hij.le) (ordered j i h)
  rcases split i with hi | ⟨hi, si⟩ <;> rcases split j with hj | ⟨hj, sj⟩
  · exact (hA hi hj hadj.ne hadj).elim
  · exact (cross i j hi sj hadj).resolve_right notrev
  · exact (cross j i hj si hadj.symm).resolve_left notrev
  · exact (hB hi hj hadj.ne hadj).elim

end E1182Candidate

open Finset E1182Candidate
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2.H3 := by
  intro C tri deg no7 independent _ pos _ no5
  let A := univ.filter (fun i : Fin 19 => i.val < 6)
  let B := Aᶜ
  have ha : A.card = 6 := rfl
  have hb : B.card = 13 := by
    rw [show B = Aᶜ from rfl, card_compl, ha, Fintype.card_fin]
  have dis : Disjoint A B := disjoint_compl_right
  have indA : C.IsIndepSet (A : Set (Fin 19)) := by
    intro i hi j hj _
    exact independent i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have small : ∀ I : Finset (Fin 19), I ⊆ B → I.card = 5 → ¬ C.IsIndepSet (I : Set (Fin 19)) := by
    intro I sub card free
    refine no5 ⟨I, card, ?_, free⟩
    intro b h
    exact le_of_not_gt fun lt => (mem_compl.mp (sub h)) (mem_filter.mpr ⟨mem_univ b, lt⟩)
  obtain ⟨col, row, priv⟩ := graph_bounds C A B ha hb dis tri deg no7 indA pos small
  obtain ⟨a, haA, h4, h1⟩ := saturated_row A B C.Adj ha hb col row priv
  obtain ⟨x,y,p,u,z,r,q,v,w,nd,hA,hB,hx,hy,hu,hz⟩ :=
    extract C A B ha dis tri no7 indA col a haA h4 h1
  exact label C a x y p u z r q v w nd hA hB hx hy hu hz
