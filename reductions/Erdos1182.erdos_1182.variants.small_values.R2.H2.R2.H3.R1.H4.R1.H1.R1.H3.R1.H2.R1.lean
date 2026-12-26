/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! ### 2-way chained split of Case T2 via common neighbour `w₂` of `x` and `B`, branching on `C.Adj w w₂` -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-- Case T2a: `C.Adj w w₂`. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    (∀ J : Finset (Fin 21), ∀ u v : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
        (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
        2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) →
    (∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card ≠ 1) →
    ∀ I : Finset (Fin 21), ∀ x y w w₂ : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
    (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card ≤ 1 →
    C.Adj x w₂ → 1 ≤ (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z ∧ C.Adj w₂ z).card →
    C.Adj w w₂ →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Case T2b (assuming no T1 and no T2a): `¬ C.Adj w w₂`. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    (∀ J : Finset (Fin 21), ∀ u v : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
        (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
        2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) →
    (∀ J : Finset (Fin 21), ∀ u v w₁ : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w₁ →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card ≠ 1 ∧
      ((J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card = 2 →
       (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card ≤ 1 →
       ∀ w₂ : Fin 21, C.Adj u w₂ →
       1 ≤ (J.filter fun z => C.Adj v z ∧ ¬ C.Adj u z ∧ C.Adj w₂ z).card → ¬ C.Adj w₁ w₂)) →
    ∀ I : Finset (Fin 21), ∀ x y w w₂ : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
    (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card ≤ 1 →
    C.Adj x w₂ → 1 ≤ (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z ∧ C.Adj w₂ z).card →
    ¬ C.Adj w w₂ →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 C hC hM hmax hK hno1 I x y w hI hi ox oy oxy nxy hp hq hc hyw hAw hDw
  have hB_pos : 0 < (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z).card := by
    have hsplit : (I.filter (C.Adj y)) =
        (I.filter (C.Adj x) ∩ I.filter (C.Adj y)) ∪ (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]; tauto
    have hdisj : Disjoint (I.filter (C.Adj x) ∩ I.filter (C.Adj y))
        (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_inter, Finset.mem_filter] at hz1 hz2; exact hz2.2.2 hz1.1.2
    have := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at this; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hB_pos
  simp only [Finset.mem_filter] at hb
  have hbx_ne : b ≠ x := fun h => ox (h ▸ hb.1)
  have hbx_na : ¬ C.Adj b x := fun h => hb.2.2 h.symm
  obtain ⟨w₂, hbw2, hxw2⟩ := hM b x hbx_ne hbx_na
  have hBw2 : 1 ≤ (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z ∧ C.Adj w₂ z).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2, hbw2.symm⟩⟩
  by_contra hE
  have hforb : ∀ J : Finset (Fin 21), ∀ u v w₁ : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w₁ →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card ≠ 1 ∧
      ((J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card = 2 →
       (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card ≤ 1 →
       ∀ w₂' : Fin 21, C.Adj u w₂' →
       1 ≤ (J.filter fun z => C.Adj v z ∧ ¬ C.Adj u z ∧ C.Adj w₂' z).card → ¬ C.Adj w₁ w₂') := by
    intro J u v w₁ hJ hJi hu hv huv nuv hu3 hv3 hcu hv1
    refine ⟨hno1 J u v w₁ hJ hJi hu hv huv nuv hu3 hv3 hcu hv1, ?_⟩
    intro hA2 hD1 w₂' hu2 hB2 hadj
    exact hE (h1 C hC hM hmax hK hno1 J u v w₁ w₂' hJ hJi hu hv huv nuv hu3 hv3 hcu hv1 hA2 hD1 hu2 hB2 hadj)
  have hna : ¬ C.Adj w w₂ := (hforb I x y w hI hi ox oy oxy nxy hp hq hc hyw).2 hAw hDw w₂ hxw2 hBw2
  exact hE (h2 C hC hM hmax hK hforb I x y w w₂ hI hi ox oy oxy nxy hp hq hc hyw hAw hDw hxw2 hBw2 hna)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
