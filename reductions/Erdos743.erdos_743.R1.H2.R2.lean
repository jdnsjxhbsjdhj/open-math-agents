import OMAReductions.R_Erdos743_erdos_743_R1

namespace OMA.R_Erdos743_erdos_743_R1_H2_R2

open SimpleGraph Erdos743

/-!
Strip terminal stars by adjoining a fresh vertex. The first prefix without an exceptional
tree is covered by the stars-or-paths theorem. For a non-star last tree, the remaining
problem concerns only the smaller trees in a prescribed host, the complement of that tree.
The previous packing is available as input and may be rearranged arbitrarily.
-/

/-- The stars-or-paths theorem for prefixes, excluding the elementary all-star case. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) →
    (∃ k ∈ Set.Icc 2 n, ¬ ∃ c : Fin k, T k = starGraph c) →
    IsPacking n (Set.Icc 2 n) T

/-- Repack a decomposed clique in the complement of a prescribed non-star tree
on one more vertex, in the case of an exceptional tree in the enlarged family. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n + 1 → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 (n + 1), (T k).IsTree) →
    (∃ k ∈ Set.Icc 2 (n + 1), (¬ ∃ c : Fin k, T k = starGraph c) ∧
      IsEmpty (T k ≃g pathGraph k)) →
    (¬ ∃ c : Fin (n + 1), T (n + 1) = starGraph c) →
    IsPacking n (Set.Icc 2 n) T →
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin (n + 1),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      ∀ k : Set.Icc 2 n, Disjoint ((T k).map (f k)).edgeSet (T (n + 1)).edgeSet

lemma avoidStar (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (c : Fin (n + 1)) (hc : T (n + 1) = starGraph c)
    (hp : IsPacking n (Set.Icc 2 n) T) :
    ∃ f : (k : Set.Icc 2 n) → Fin k → Fin (n + 1),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      ∀ k : Set.Icc 2 n, Disjoint ((T k).map (f k)).edgeSet (T (n + 1)).edgeSet := by
  obtain ⟨g, gi, gd⟩ := hp
  let p : Fin n → Fin (n + 1) := fun x => Equiv.swap (Fin.last n) c x.castSucc
  have pi : Function.Injective p :=
    (Equiv.swap (Fin.last n) c).injective.comp (Fin.castSucc_injective n)
  have pc (x : Fin n) : p x ≠ c := by
    intro h
    exact Fin.castSucc_ne_last x ((Equiv.swap (Fin.last n) c).injective
      (h.trans (Equiv.swap_apply_left _ _).symm))
  refine ⟨fun k => p ∘ g k, fun k => pi.comp (gi k), ?_, ?_⟩
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro e he hf
    induction e using Sym2.ind with
    | _ a b =>
    rw [mem_edgeSet, map_adj'] at he hf
    obtain ⟨-, x, y, hxy, rfl, rfl⟩ := he
    obtain ⟨-, u, v, huv, hu, hv⟩ := hf
    refine (Set.disjoint_left.mp (gd k l hkl)) (a := s(g k x, g k y)) ?_ ?_
    · rw [mem_edgeSet, map_adj']
      exact ⟨gi k |>.ne hxy.ne, x, y, hxy, rfl, rfl⟩
    · rw [mem_edgeSet, map_adj']
      exact ⟨(gi k).ne hxy.ne, u, v, huv, pi hu, pi hv⟩
  · intro k
    apply Set.disjoint_left.mpr
    intro e he hf
    induction e using Sym2.ind with
    | _ a b =>
    rw [mem_edgeSet, map_adj'] at he
    obtain ⟨-, x, y, hxy, rfl, rfl⟩ := he
    rw [hc, mem_edgeSet, starGraph_adj] at hf
    exact hf.2.elim (pc _) (pc _)

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1.H2 := by
  intro h₁ h₂ n T
  induction n with
  | zero =>
    rintro _ ⟨k, ⟨hk, hk'⟩, _⟩
    omega
  | succ n ih =>
    intro ht hex
    have hn : 2 ≤ n + 1 := by
      obtain ⟨k, hk, _⟩ := hex
      exact hk.1.trans hk.2
    have hp : IsPacking n (Set.Icc 2 n) T := by
      have ht' : ∀ k ∈ Set.Icc 2 n, (T k).IsTree :=
        fun k hk => ht k ⟨hk.1, Nat.le.step hk.2⟩
      by_cases hs : ∀ k ∈ Set.Icc 2 n, ∃ c : Fin k, T k = starGraph c
      · exact R_Erdos743_erdos_743_R1.stars_pack n T hs
      push Not at hs
      by_cases ha : ∀ k ∈ Set.Icc 2 n,
          (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)
      · exact h₁ n T (fun k hk => ⟨ht' k hk, ha k hk⟩) (by simpa using hs)
      push Not at ha
      obtain ⟨k, hk, hns, hnp⟩ := ha
      exact ih ht' ⟨k, hk, by simpa using hns, hnp⟩
    have hr := h₂ n hn T ht hex
    have hav := Classical.byCases
      (p := ∃ c : Fin (n + 1), T (n + 1) = starGraph c)
      (fun h => h.elim fun c hc => avoidStar n T c hc hp)
      (fun h => hr h hp)
    obtain ⟨f, fi, fd, fa⟩ := hav
    let g (k : Set.Icc 2 (n + 1)) : Fin k → Fin (n + 1) :=
      if h : k.val ≤ n then f ⟨k, k.2.1, h⟩ else Fin.castLE k.2.2
    refine ⟨g, ?_, ?_⟩
    · intro k
      unfold g
      split
      · exact fi _
      · exact Fin.castLE_injective _
    · intro k l hkl
      have hk : k.val ≤ n := by have := l.2.2; omega
      unfold g
      rw [dif_pos hk]
      by_cases hl : l.val ≤ n
      · rw [dif_pos hl]
        exact fd _ _ hkl
      rw [dif_neg hl]
      obtain ⟨l, hl₁, hl₂⟩ := l
      have he : l = n + 1 := by simp only at hl; omega
      subst l
      simpa using fa ⟨k, k.2.1, hk⟩

end OMA.R_Erdos743_erdos_743_R1_H2_R2
