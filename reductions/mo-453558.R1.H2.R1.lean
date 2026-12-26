import OMAReductions.R_mo_453558_R1
import Mathlib

/-!
# A path-decomposition reduction for longest-path transversals
Every two longest paths of a connected graph intersect (the classical pairwise
longest-path property). Their touched bag indices in a path decomposition are
intervals: vertex occurrence is an interval, and consecutive vertices have a
common bag. Pairwise-intersecting finite intervals have a common index.
Consequently one bag hits all longest paths, so any graph with a path
decomposition of bag size at most four already has a transversal of size four.
Separate the pairwise-intersection lemma from the residual connected nontraceable
graphs having no such path decomposition. This is the classical pathwidth upper
bound on the longest path transversal, used here as a strict structural gate.
Rautenbach and Sereni, Transversals of Longest Paths and Cycles (2014),
https://doi.org/10.1137/130910658, note the more general treewidth+1 bound.
Their preprint https://iti.mff.cuni.cz/series/2013/590.pdf discusses pairwise
intersection and the bramble interpretation on page 7. The direct interval
argument here is a path-decomposition specialization, not a new bound.
-/

namespace OMA.R_mo_453558_R1_H2_R1
open SimpleGraph OMA.S_mo_453558

private theorem unionInterval {m : ℕ} (A B : Fin m → Prop)
    (hA : ∀ i j k, i ≤ j → j ≤ k → A i → A k → A j)
    (hB : ∀ i j k, i ≤ j → j ≤ k → B i → B k → B j)
    (meet : ∃ x, A x ∧ B x) :
    ∀ i j k, i ≤ j → j ≤ k → A i ∨ B i → A k ∨ B k → A j ∨ B j := by
  obtain ⟨x,hx,hy⟩ := meet
  intro i j k hij hjk hi hk
  rcases hi with hi|hi <;> rcases hk with hk|hk
  · exact Or.inl (hA i j k hij hjk hi hk)
  · by_cases h : j ≤ x
    · exact Or.inl (hA i j x hij h hi hx)
    · exact Or.inr (hB x j k (le_of_lt (lt_of_not_ge h)) hjk hy hk)
  · by_cases h : j ≤ x
    · exact Or.inr (hB i j x hij h hi hy)
    · exact Or.inl (hA x j k (le_of_lt (lt_of_not_ge h)) hjk hx hk)
  · exact Or.inr (hB i j k hij hjk hi hk)

private theorem pathTouchesInterval {V : Type} {G : SimpleGraph V} {m : ℕ}
    (B : Fin m → Finset V)
    (hedge : ∀ a b, G.Adj a b → ∃ i, a ∈ B i ∧ b ∈ B i)
    (hvert : ∀ a i j k, i ≤ j → j ≤ k → a ∈ B i → a ∈ B k → a ∈ B j)
    {u v : V} (p : G.Walk u v) :
    ∀ i j k : Fin m, i ≤ j → j ≤ k →
      (∃ z ∈ p.support, z ∈ B i) → (∃ z ∈ p.support, z ∈ B k) →
      ∃ z ∈ p.support, z ∈ B j := by
  induction p with
  | nil =>
    intro i j k hij hjk hi hk
    simpa using hvert _ i j k hij hjk (by simpa using hi) (by simpa using hk)
  | @cons a b c ab p ih =>
    obtain ⟨x,hxa,hxb⟩ := hedge a b ab
    have eq (i : Fin m) : (∃ z ∈ (Walk.cons ab p).support, z ∈ B i) ↔
        a ∈ B i ∨ ∃ z ∈ p.support, z ∈ B i := by
      simp only [Walk.support_cons, List.mem_cons]
      aesop
    intro i j k hij hjk hi hk
    rw [eq] at hi hk ⊢
    exact unionInterval (fun i => a ∈ B i) (fun i => ∃ z ∈ p.support, z ∈ B i)
      (hvert a) ih ⟨x,hxa,b,p.start_mem_support,hxb⟩ i j k hij hjk hi hk

/-- A finite path decomposition with bags of size at most w supplies a longest-path
transversal of size at most w. This uses pairwise path intersection and interval Helly. -/
private theorem pathWidthGate
    (h1 : ∀ (V : Type) (G : SimpleGraph V), G.Connected →
      ∀ (u v x y : V) (p : G.Walk u v) (q : G.Walk x y),
        IsLongest G p → IsLongest G q → ∃ z, z ∈ p.support ∧ z ∈ q.support)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (m w : ℕ) (B : Fin m → Finset V)
    (hcard : ∀ i, (B i).card ≤ w)
    (hcover : ∀ a : V, ∃ i, a ∈ B i)
    (hedge : ∀ a b, G.Adj a b → ∃ i, a ∈ B i ∧ b ∈ B i)
    (hvert : ∀ a i j k, i ≤ j → j ≤ k → a ∈ B i → a ∈ B k → a ∈ B j) :
    ∃ S : Finset V, S.card ≤ w ∧
      ∀ (u v : V) (p : G.Walk u v), IsLongest G p → ∃ x ∈ S, x ∈ p.support := by
  classical
  let T {u v : V} (p : G.Walk u v) : Finset (Fin m) :=
    Finset.univ.filter fun i => ∃ z ∈ p.support, z ∈ B i
  have hT {u v : V} (p : G.Walk u v) : (T p).Nonempty := by
    obtain ⟨i,hi⟩ := hcover u
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,p.start_mem_support,hi⟩⟩
  let Starts : Finset (Fin m) := Finset.univ.filter fun i =>
    ∃ (u v : V) (p : G.Walk u v), IsLongest G p ∧ i = (T p).min' (hT p)
  by_cases hl : ∃ (u v : V) (p : G.Walk u v), IsLongest G p
  · obtain ⟨u,v,p,hp⟩ := hl
    have hStarts : Starts.Nonempty := by
      exact ⟨(T p).min' (hT p),Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v,p,hp,rfl⟩⟩
    let j := Starts.max' hStarts
    have hj : j ∈ Starts := Finset.max'_mem _ _
    obtain ⟨u₀,v₀,p₀,hp₀,hj₀⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨B j,hcard j,?_⟩
    intro a b q hq
    let i := (T q).min' (hT q)
    have hi : i ∈ Starts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,q,hq,rfl⟩
    have hij : i ≤ j := Finset.le_max' _ _ hi
    obtain ⟨z,hz₀,hzq⟩ := h1 V G hG u₀ v₀ a b p₀ q hp₀ hq
    obtain ⟨k,hk⟩ := hcover z
    have hk₀ : k ∈ T p₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz₀,hk⟩
    have hjk : j ≤ k := hj₀.symm ▸ Finset.min'_le _ _ hk₀
    have hit : i ∈ T q := Finset.min'_mem _ _
    obtain ⟨x,hx,hxj⟩ := pathTouchesInterval B hedge hvert q i j k hij hjk
      (Finset.mem_filter.mp hit).2 ⟨z,hzq,hk⟩
    exact ⟨x,hxj,hx⟩
  · refine ⟨∅,by simp,?_⟩
    intro u v p hp
    exact (hl ⟨u,v,p,hp⟩).elim



/-- Any two longest paths in a connected graph have a common vertex. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected →
    ∀ (u v x y : V) (p : G.Walk u v) (q : G.Walk x y),
      IsLongest G p → IsLongest G q → ∃ z, z ∈ p.support ∧ z ∈ q.support

/-- Remaining case: no Hamiltonian path and no path decomposition with bags
of size at most four. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ (∃ (a b : V) (h : G.Walk a b), h.IsPath ∧ ∀ x, x ∈ h.support) →
    (¬ ∃ (m : ℕ) (B : Fin m → Finset V),
      (∀ i, (B i).card ≤ 4) ∧ (∀ a : V, ∃ i, a ∈ B i) ∧
      (∀ a b, G.Adj a b → ∃ i, a ∈ B i ∧ b ∈ B i) ∧
      (∀ a i j k, i ≤ j → j ≤ k → a ∈ B i → a ∈ B k → a ∈ B j)) →
    ∃ S : Finset V, S.card ≤ c ∧
      ∀ (u v : V) (p : G.Walk u v), IsLongest G p → ∃ x ∈ S, x ∈ p.support

theorem main : H1 → H2 → OMA.R_mo_453558_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨c,hc⟩ := h2
  refine ⟨max c 4,?_⟩
  intro V _ G hG hn
  by_cases h : ∃ (m : ℕ) (B : Fin m → Finset V),
      (∀ i, (B i).card ≤ 4) ∧ (∀ a : V, ∃ i, a ∈ B i) ∧
      (∀ a b, G.Adj a b → ∃ i, a ∈ B i ∧ b ∈ B i) ∧
      (∀ a i j k, i ≤ j → j ≤ k → a ∈ B i → a ∈ B k → a ∈ B j)
  · obtain ⟨m,B,hcard,hcover,hedge,hvert⟩ := h
    obtain ⟨S,hS,hp⟩ := pathWidthGate h1 G hG m 4 B hcard hcover hedge hvert
    exact ⟨S,hS.trans (le_max_right _ _),hp⟩
  · obtain ⟨S,hS,hp⟩ := hc V G hG hn h
    exact ⟨S,hS.trans (le_max_left _ _),hp⟩

end OMA.R_mo_453558_R1_H2_R1
