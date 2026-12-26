/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1
import Mathlib

/-!
Split of m1 (alpha <= 7, all degrees in {6, 7}) into 3 ranges by the directed edge count of a maximal triangle-free supergraph D on the 14 non-neighbours of a degree-6 vertex v.
-/

section
namespace E1182M1D6Split

open SimpleGraph
open scoped Classical

private lemma exists_deg6 (C : SimpleGraph (Fin 21)) (h7 : ∀ v, C.degree v ≤ 7) (h6 : ∀ v, 6 ≤ C.degree v) :
    ∃ v : Fin 21, C.degree v = 6 := by
  by_contra hno
  push Not at hno
  have hall : ∀ v : Fin 21, C.degree v = 7 := fun v => by
    have := h7 v; have := h6 v; have := hno v; omega
  have hsum := C.sum_degrees_eq_twice_card_edges
  have h147 : ∑ v : Fin 21, C.degree v = 147 := by
    simp [hall]
  omega

private lemma exists_maxTF_on_nonN (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3) (v : Fin 21) :
    let W := Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x
    ∃ D : SimpleGraph (Fin 21),
      D.CliqueFree 3 ∧
      (∀ u ∈ W, ∀ w ∈ W, C.Adj u w → D.Adj u w) ∧
      (∀ u w, D.Adj u w → u ∈ W ∧ w ∈ W) ∧
      (∀ u ∈ W, ∀ w ∈ W, u ≠ w → ¬ D.Adj u w → ∃ z ∈ W, D.Adj u z ∧ D.Adj w z) := by
  classical
  intro W
  have step : ∀ k (D : SimpleGraph (Fin 21)),
      D.CliqueFree 3 →
      (∀ u ∈ W, ∀ w ∈ W, C.Adj u w → D.Adj u w) →
      (∀ u w, D.Adj u w → u ∈ W ∧ w ∈ W) →
      ((W ×ˢ W).filter (fun p => ¬ D.Adj p.1 p.2)).card ≤ k →
      ∃ D' : SimpleGraph (Fin 21),
        D'.CliqueFree 3 ∧
        (∀ u ∈ W, ∀ w ∈ W, C.Adj u w → D'.Adj u w) ∧
        (∀ u w, D'.Adj u w → u ∈ W ∧ w ∈ W) ∧
        (∀ u ∈ W, ∀ w ∈ W, u ≠ w → ¬ D'.Adj u w → ∃ z ∈ W, D'.Adj u z ∧ D'.Adj w z) := by
    intro k
    induction k with
    | zero =>
      intro D htf hle hsupp hk
      refine ⟨D, htf, hle, hsupp, fun u hu w hw huw hna => ?_⟩
      have hmem : (u, w) ∈ (W ×ˢ W).filter (fun p => ¬ D.Adj p.1 p.2) := by simp [hu, hw, hna]
      have hpos := Finset.card_pos.mpr ⟨(u, w), hmem⟩
      omega
    | succ k ih =>
      intro D htf hle hsupp hk
      by_cases hmax : ∀ u ∈ W, ∀ w ∈ W, u ≠ w → ¬ D.Adj u w → ∃ z ∈ W, D.Adj u z ∧ D.Adj w z
      · exact ⟨D, htf, hle, hsupp, hmax⟩
      push Not at hmax
      obtain ⟨u, hu, w, hw, huw, hna, hno⟩ := hmax
      let D' : SimpleGraph (Fin 21) := {
        Adj := fun a b => D.Adj a b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)
        symm := ⟨fun a b h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact D.loopless.irrefl _ h
          · exact huw h
          · exact huw h.symm⟩
      }
      have htf' : D'.CliqueFree 3 := by
        intro t ⟨hcl, hcard⟩
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
        have h1 := hcl (by simp) (by simp) hab
        have h2 := hcl (by simp) (by simp) hac
        have h3 := hcl (by simp) (by simp) hbc
        have chk : ∀ x y z : Fin 21, D'.Adj x y → D'.Adj x z → D'.Adj y z →
            x ≠ y → x ≠ z → y ≠ z → False := by
          intro x y z hxy hxz hyz h12 h13 h23
          rcases hxy with hxy | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          rcases hxz with hxz | ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
          rcases hyz with hyz | ⟨e5, e6⟩ | ⟨e5, e6⟩
          · exact htf {x, y, z} ⟨by
              intro p hp q hq hpq
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
              rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
                first | exact absurd rfl hpq | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm,
              by rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                  Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]⟩
          · subst e5 e6; exact hno x (hsupp _ _ hxy).1 hxy.symm hxz.symm
          · subst e5 e6; exact hno x (hsupp _ _ hxy).1 hxz.symm hxy.symm
          · subst e3 e4; exact hno y (hsupp _ _ hxy).2 hxy hyz.symm
          all_goals first
            | (subst e3 e4; exact hno y (hsupp _ _ hxy).2 hyz.symm hxy)
            | (subst e1 e2; exact hno z (hsupp _ _ hxz).2 hxz hyz)
            | (subst e1 e2; exact hno z (hsupp _ _ hxz).2 hyz hxz)
            | grind
        exact chk a b c h1 h2 h3 hab hac hbc
      have hlt : ((W ×ˢ W).filter (fun p => ¬ D'.Adj p.1 p.2)).card <
          ((W ×ˢ W).filter (fun p => ¬ D.Adj p.1 p.2)).card := by
        refine Finset.card_lt_card ⟨fun p hp => ?_, ?_⟩
        · simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
        · intro hsub
          have hmem : (u, w) ∈ (W ×ˢ W).filter (fun p => ¬ D.Adj p.1 p.2) := by simp [hu, hw, hna]
          exact (Finset.mem_filter.mp (hsub hmem)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact ih D' htf' (fun a ha b hb h => Or.inl (hle a ha b hb h))
        (fun a b h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsupp a b h; exact ⟨hu, hw⟩; exact ⟨hw, hu⟩)
        (by convert Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hk))
  let D0 : SimpleGraph (Fin 21) := {
    Adj := fun u w => u ∈ W ∧ w ∈ W ∧ C.Adj u w
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
    loopless := ⟨fun _ ⟨_, _, h3⟩ => C.loopless.irrefl _ h3⟩
  }
  have htf0 : D0.CliqueFree 3 := fun t ht => hC t ⟨fun x hx y hy hxy => (ht.1 hx hy hxy).2.2, ht.2⟩
  exact step _ D0 htf0 (fun u hu w hw h => ⟨hu, hw, h⟩) (fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) le_rfl


end E1182M1D6Split
end

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H3_R1

/-- Template m1, alpha <= 7, min degree 6, maximal TF supergraph on nonN(v) has 2|E(D)| <= 66. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    (∀ v, 6 ≤ C.degree v) →
    ∀ v : Fin 21, C.degree v = 6 →
    let W := Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x
    ∀ D : SimpleGraph (Fin 21),
      D.CliqueFree 3 →
      (∀ u ∈ W, ∀ w ∈ W, C.Adj u w → D.Adj u w) →
      (∀ u w, D.Adj u w → u ∈ W ∧ w ∈ W) →
      (∀ u ∈ W, ∀ w ∈ W, u ≠ w → ¬ D.Adj u w → ∃ z ∈ W, D.Adj u z ∧ D.Adj w z) →
      0 ≤ ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card →
      ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ 66 →
      ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
        (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Template m1, alpha <= 7, min degree 6, maximal TF supergraph on nonN(v) has 67 <= 2|E(D)| <= 72. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    (∀ v, 6 ≤ C.degree v) →
    ∀ v : Fin 21, C.degree v = 6 →
    let W := Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x
    ∀ D : SimpleGraph (Fin 21),
      D.CliqueFree 3 →
      (∀ u ∈ W, ∀ w ∈ W, C.Adj u w → D.Adj u w) →
      (∀ u w, D.Adj u w → u ∈ W ∧ w ∈ W) →
      (∀ u ∈ W, ∀ w ∈ W, u ≠ w → ¬ D.Adj u w → ∃ z ∈ W, D.Adj u z ∧ D.Adj w z) →
      67 ≤ ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card →
      ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ 72 →
      ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
        (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Template m1, alpha <= 7, min degree 6, maximal TF supergraph on nonN(v) has 2|E(D)| >= 73. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    (∀ v, 6 ≤ C.degree v) →
    ∀ v : Fin 21, C.degree v = 6 →
    let W := Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x
    ∀ D : SimpleGraph (Fin 21),
      D.CliqueFree 3 →
      (∀ u ∈ W, ∀ w ∈ W, C.Adj u w → D.Adj u w) →
      (∀ u w, D.Adj u w → u ∈ W ∧ w ∈ W) →
      (∀ u ∈ W, ∀ w ∈ W, u ≠ w → ¬ D.Adj u w → ∃ z ∈ W, D.Adj u z ∧ D.Adj w z) →
      73 ≤ ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card →
      ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ 999 →
      ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
        (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 C hC hm h7 ha h6
  obtain ⟨v, hv⟩ := E1182M1D6Split.exists_deg6 C h7 h6
  obtain ⟨D, hDtf, hCD, hDsupp, hDmax⟩ := E1182M1D6Split.exists_maxTF_on_nonN C hC v
  set W := Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x
  by_cases hle1 : ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ 66
  · exact h1 C hC hm h7 ha h6 v hv D hDtf hCD hDsupp hDmax (Nat.zero_le _) hle1
  · by_cases hle2 : ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ 72
    · have hge1 : 67 ≤ ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card := by omega
      exact h2 C hC hm h7 ha h6 v hv D hDtf hCD hDsupp hDmax hge1 hle2
    · have hge : 73 ≤ ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card := by omega
      have hub : ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ 999 := by
        have : ((W ×ˢ W).filter (fun p => D.Adj p.1 p.2)).card ≤ (W ×ˢ W).card := Finset.card_filter_le _ _
        have hWc : W.card ≤ 21 := Finset.card_le_univ W
        rw [Finset.card_product] at this
        have := Nat.mul_le_mul hWc hWc
        omega
      exact h3 C hC hm h7 ha h6 v hv D hDtf hCD hDsupp hDmax hge hub

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H3_R1
