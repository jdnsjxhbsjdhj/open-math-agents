import OMAStatements.S_mo_157308
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Data.Finset.Lattice.Union

open OMA.S_mo_157308
open scoped Topology
namespace Proof_S_mo_157308

universe u v
variable {X : Type u} {I : Type v} {L : I → (X → Bool) → Prop} {K : Set (X → Bool)}

private lemma ordinary (H E : Set X) (K : Set (X → Bool)) :
    Ordinary H E K ↔ ((∃ p, Separates H E p) ↔ ∃ p ∈ K, Separates H E p) := by
  constructor
  · intro h
    constructor
    · rintro ⟨p,⟨x,hx,hp⟩,he⟩
      apply h
      intro hsub
      have := he x (hsub hx)
      simp [hp] at this
    · exact fun ⟨p,_,hp⟩ => ⟨p,hp⟩
  · intro h hs
    obtain ⟨x,hx,hxe⟩ := Set.not_subset.mp hs
    classical
    apply h.mp
    refine ⟨fun y => decide (y = x),⟨x,hx,by simp⟩,?_⟩
    intro y hy
    have hne : y ≠ x := fun e => hxe (e ▸ hy)
    simp [hne]

private lemma common (h : ByPredicate L K) : ByProof L K := by
  obtain ⟨f,hf⟩ := h
  exact fun p i hi => ⟨f p,hf p i hi⟩

private lemma finite_iff (h : Bundle L) : ByProof L K ↔ FiniteTransfer L K := by
  classical
  constructor
  · intro h₁ p hp s hs
    have aux : ∃ k, L k p ∧ ∀ q, L k q → ∀ i ∈ s, L i q := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨k,hk⟩ := hp
        exact ⟨k,hk,by simp⟩
      | @insert i s _ ih =>
        obtain ⟨j,hj,hsub⟩ := ih (fun l hl => hs l (Finset.mem_insert_of_mem hl))
        obtain ⟨k,hk,hboth⟩ := h p i j (hs _ (Finset.mem_insert_self _ _)) hj
        refine ⟨k,hk,?_⟩
        intro q hq l hl
        obtain ⟨hi,hj'⟩ := hboth q hq
        rcases Finset.mem_insert.mp hl with rfl | hmem
        · exact hi
        · exact hsub q hj' l hmem
    obtain ⟨k,hk,hq⟩ := aux
    obtain ⟨q,hK,hkq⟩ := h₁ p k hk
    exact ⟨q,hK,hq q hkq⟩
  · intro hf p i hi
    obtain ⟨q,hq,hqi⟩ := hf p ⟨i,hi⟩ {i} (by simpa using hi)
    exact ⟨q,hq,hqi _ (Finset.mem_singleton_self _)⟩

private lemma compact (h : Bundle L) (hk : IsCompact K) (hc : ∀ i, IsClosed {p | L i p}) :
    ByProof L K ↔ ByPredicate L K := by
  classical
  refine ⟨?_,common⟩
  intro ha
  have available (p : X → Bool) : ∃ q, ∀ i, L i p → q ∈ K ∧ L i q := by
    by_cases hp : p ∈ Proved L
    · let t (i : I) := {q | L i p → L i q}
      have ht (i : I) : IsClosed (t i) := by
        by_cases hi : L i p
        · simpa [t,hi] using hc i
        · simp [t,hi]
      have hf (s : Finset I) : (K ∩ ⋂ i ∈ s, t i).Nonempty := by
        obtain ⟨q,hq,hsub⟩ := (finite_iff h).mp ha p hp (s.filter (fun i => L i p))
          (fun _ hi => (Finset.mem_filter.mp hi).2)
        refine ⟨q,hq,Set.mem_iInter₂.mpr ?_⟩
        exact fun i hi hip => hsub i (Finset.mem_filter.mpr ⟨hi,hip⟩)
      obtain ⟨q,hq,hqa⟩ := hk.inter_iInter_nonempty t ht hf
      exact ⟨q,fun i hi => ⟨hq,Set.mem_iInter.mp hqa i hi⟩⟩
    · exact ⟨p,fun i hi => (hp ⟨i,hi⟩).elim⟩
  choose f hf using available
  exact ⟨f,hf⟩

private lemma uniform_iff (h : AppendFact L) : ByPredicate L K ↔ Proved L ⊆ K := by
  constructor
  · rintro ⟨f,hf⟩ p ⟨i,hi⟩
    have he : f p = p := by
      funext x
      obtain ⟨j,hj,ht⟩ := h p i hi x
      exact (ht _ (hf p j hj).2).2
    exact he ▸ (hf p i hi).1
  · exact fun hs => ⟨id,fun _ i hi => ⟨hs ⟨i,hi⟩,hi⟩⟩

-- Adding finitely many facts one at a time yields a single proof testing them all.
private lemma force (h : AppendFact L) {p : X → Bool} (hp : p ∈ Proved L) (s : Finset X) :
    ∃ i, L i p ∧ ∀ q, L i q → ∀ x ∈ s, q x = p x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,hi,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨i,hi,hs⟩ := ih
    obtain ⟨j,hj,ht⟩ := h p i hi x
    refine ⟨j,hj,?_⟩
    intro q hq y hy
    obtain ⟨hqi,hx⟩ := ht _ hq
    rcases Finset.mem_insert.mp hy with rfl | hm
    · exact hx
    · exact hs q hqi y hm

private lemma transfer_iff (h : AppendFact L) (hl : LocalChecks L) :
    ByProof L K ↔ Proved L ⊆ closure (K ∩ Proved L) := by
  constructor
  · intro ha p hp
    rw [mem_closure_iff_nhds]
    intro u hu
    rw [nhds_pi,Filter.mem_pi'] at hu
    obtain ⟨s,t,ht,hsub⟩ := hu
    obtain ⟨i,hi,hs⟩ := force h hp s
    obtain ⟨q,hk,hq⟩ := ha p i hi
    refine ⟨q,hsub ?_,hk,i,hq⟩
    intro x hx
    rw [hs _ hq x hx]
    exact mem_of_mem_nhds (ht x)
  · intro hd p i hi
    obtain ⟨s,hs⟩ := hl p i hi
    let t : X → Set Bool := fun x => {p x}
    have hn : Set.pi (s : Set X) t ∈ 𝓝 p := by
      rw [nhds_pi]
      apply Filter.pi_mem_pi s.finite_toSet
      intro x _
      exact (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
    obtain ⟨q,hq,hk,hprov⟩ := mem_closure_iff_nhds.mp (hd ⟨i,hi⟩) _ hn
    exact ⟨q,hk,hs q hprov (fun x hx => hq x hx)⟩

private lemma valid : Proved Check = {p | Separates {0} {1} p} := by
  ext p
  constructor
  · rintro ⟨s,hz,ho,_⟩
    refine ⟨⟨0,rfl,hz⟩,?_⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ho
  · rintro ⟨⟨x,hx,hz⟩,ho⟩
    rw [Set.mem_singleton_iff.mp hx] at hz
    exact ⟨∅,hz,ho 1 rfl,by simp⟩

private lemma bundles : Bundle Check := by
  rintro p s t ⟨a,b,hs⟩ ⟨_,_,ht⟩
  refine ⟨s ∪ t,⟨a,b,?_⟩,?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hs x) (ht x)
  · rintro q ⟨c,d,hq⟩
    exact ⟨⟨c,d,fun x hx => hq _ (Finset.mem_union_left _ hx)⟩,
      ⟨c,d,fun x hx => hq _ (Finset.mem_union_right _ hx)⟩⟩

private lemma appendable : AppendFact Check := by
  rintro p s ⟨a,b,hs⟩ x
  refine ⟨insert (x,p x) s,⟨a,b,?_⟩,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · rfl
    · exact hs _ h
  · rintro q ⟨c,d,hq⟩
    exact ⟨⟨c,d,fun _ h => hq _ (Finset.mem_insert_of_mem h)⟩,
      hq _ (Finset.mem_insert_self _ _)⟩

private lemma locality : LocalChecks Check := by
  rintro p s ⟨_,_,hs⟩
  refine ⟨s.image Prod.fst,?_⟩
  rintro q ⟨t,hz,ho,_⟩ heq
  exact ⟨hz,ho,fun a ha => (heq _ (Finset.mem_image_of_mem _ ha)).trans (hs _ ha)⟩

private lemma singleton_works : Ordinary {0} {1} SingletonOnly := by
  intro _
  refine ⟨fun x => decide (x = 0),?_,⟨0,rfl,rfl⟩,?_⟩
  · exact fun _ h => of_decide_eq_true h
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    rfl

private def allExceptOne (x : ℕ) : Bool := decide (x ≠ 1)

private lemma singleton_fails : ¬ ByProof Check SingletonOnly := by
  intro h
  have hv : Check {(2,true)} allExceptOne := by
    refine ⟨rfl,rfl,?_⟩
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    rfl
  obtain ⟨q,hq,_,_,ht⟩ := h _ _ hv
  have eq : (2 : ℕ) = 0 := hq _ (ht (2,true) (Finset.mem_singleton_self _))
  exact (by decide : (2 : ℕ) ≠ 0) eq

-- Keep exactly the original answers at the witness and the queried points,
-- returning false elsewhere. This gives a direct proof-dependent substitution.
private lemma tables_work : ByProof Check Tables := by
  rintro p s ⟨hz,ho,hs⟩
  let t := insert 0 (s.image Prod.fst)
  let q (x : ℕ) := if x ∈ t then p x else false
  refine ⟨q,?_,?_,?_,?_⟩
  · apply t.finite_toSet.subset
    intro x hx
    by_contra h
    change q x = true at hx
    simp [q,show x ∉ t from h] at hx
  · simp [q,t,hz]
  · simp [q,ho]
  · intro a ha
    have hm : a.1 ∈ t := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    exact (if_pos hm).trans (hs _ ha)

private lemma tables_fail : ¬ ByPredicate Check Tables := by
  intro h
  have hp : allExceptOne ∈ Proved Check := ⟨∅,rfl,rfl,by simp⟩
  have hfin : {x | allExceptOne x = true}.Finite := (uniform_iff appendable).mp h hp
  apply (Set.finite_singleton (1 : ℕ)).infinite_compl
  exact hfin.subset (fun x hx => decide_eq_true (show x ≠ 1 from hx))

end Proof_S_mo_157308

open Proof_S_mo_157308

theorem OMA.solution : type_of% @OMA.S_mo_157308.main := by
  refine ⟨?_,valid,bundles,appendable,locality,singleton_works,singleton_fails,
    tables_work,tables_fail⟩
  intro X I H E L K
  refine ⟨ordinary H E K,?_,common,fun b => ⟨finite_iff b,compact b⟩,
    fun a => ⟨uniform_iff a,transfer_iff a⟩⟩
  intro sound enough h hs
  obtain ⟨p,i,hi⟩ := enough hs
  obtain ⟨q,hq,hqi⟩ := h p i hi
  exact ⟨q,hq,sound q ⟨i,hqi⟩⟩
