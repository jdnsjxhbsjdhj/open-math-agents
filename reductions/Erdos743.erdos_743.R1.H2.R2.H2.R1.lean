import OMAReductions.R_Erdos743_erdos_743_R1_H2_R2

-- Credit: @kumagi
/-! Use one packed tree to absorb all forbidden edges outside a vertex c.
Relabel the existing packing so that this tree covers the forbidden
edges not incident with c; the other prefix trees then avoid them.
Relocate the aligned tree alone to allowed edges incident with c. This
uses an arbitrary available prefix packing and a local certificate
involving only one tree, rather than prescribing the isomorphism types
of the remaining trees. The residual excludes all such local certificates. -/
open SimpleGraph Erdos743
namespace OMA.R_Erdos743_erdos_743_R1_H2_R2_H2_R1

/-- Align one packed tree with forbidden edges away from c and replace it
by a copy using only allowed edges incident with c. This assertion is
independent of the shapes of the other trees in the prefix. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    IsPacking n (Set.Icc 2 n) T →
    ∀ (c : Fin (n+1)) (s : Set.Icc 2 n) (g h : Fin s → Fin (n+1)),
    Function.Injective g → Function.Injective h → (∀ x,g x≠c) →
    (∀ e∈(T (n+1)).edgeSet,c∉e→e∈((T s).map g).edgeSet) →
    (∀ e∈((T s).map h).edgeSet,c∈e) →
    Disjoint ((T s).map h).edgeSet (T (n+1)).edgeSet →
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin (n + 1),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      ∀ k : Set.Icc 2 n, Disjoint ((T k).map (f k)).edgeSet (T (n + 1)).edgeSet

/-- The old residual, now with no certified one-tree relocation. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n + 1 → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 (n + 1), (T k).IsTree) →
    (∃ k ∈ Set.Icc 2 (n + 1), (¬ ∃ c : Fin k, T k = starGraph c) ∧
      IsEmpty (T k ≃g pathGraph k)) →
    (¬ ∃ c : Fin (n + 1), T (n + 1) = starGraph c) →
    IsPacking n (Set.Icc 2 n) T →
    (¬ ∃ (c : Fin (n+1)) (s : Set.Icc 2 n)
      (g h : Fin s → Fin (n+1)),
      Function.Injective g ∧ Function.Injective h ∧ (∀ x, g x≠c) ∧
      (∀ e∈(T (n+1)).edgeSet, c∉e→e∈((T s).map g).edgeSet) ∧
      (∀ e∈((T s).map h).edgeSet, c∈e) ∧
      Disjoint ((T s).map h).edgeSet (T (n+1)).edgeSet) →
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin (n + 1),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      ∀ k : Set.Icc 2 n, Disjoint ((T k).map (f k)).edgeSet (T (n + 1)).edgeSet


theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1_H2_R2.H2 := by
  intro h1 h2 n hn T htree hex hnonstar hp
  by_cases hgate : ∃ (c : Fin (n+1)) (s : Set.Icc 2 n)
      (g h : Fin s → Fin (n+1)),
      Function.Injective g ∧ Function.Injective h ∧ (∀ x, g x≠c) ∧
      (∀ e∈(T (n+1)).edgeSet, c∉e→e∈((T s).map g).edgeSet) ∧
      (∀ e∈((T s).map h).edgeSet, c∈e) ∧
      Disjoint ((T s).map h).edgeSet (T (n+1)).edgeSet
  · obtain ⟨c,s,g,h,gi,hi,gc,hcover,htouch,havoid⟩ := hgate
    exact h1 n T hp c s g h gi hi gc hcover htouch havoid
  · exact h2 n hn T htree hex hnonstar hp hgate

end OMA.R_Erdos743_erdos_743_R1_H2_R2_H2_R1
