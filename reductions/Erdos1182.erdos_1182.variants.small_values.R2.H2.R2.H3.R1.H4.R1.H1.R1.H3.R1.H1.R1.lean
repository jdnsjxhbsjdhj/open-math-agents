/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! ### 2-way chained split of Case T1 (`|N(w) ∩ A| = 1`) via a common neighbour `w₂` of `y` and the other vertex in `A` -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1

/-- Case T1a: `w₂` is adjacent to `y` and only the second vertex of `A`. -/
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
    ∀ I : Finset (Fin 21), ∀ x y w w₂ : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w → C.Adj y w₂ →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 1 →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card = 1 →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z ∧ C.Adj w₂ z).card = 0 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Case T1b (assuming no T1a): `w₂` is adjacent to `y` and both vertices of `A`. -/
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
    (∀ J : Finset (Fin 21), ∀ u v w₁ w₂ : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w₁ → C.Adj v w₂ →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card = 1 →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card = 1 →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z ∧ C.Adj w₂ z).card = 1) →
    ∀ I : Finset (Fin 21), ∀ x y w w₂ : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w → C.Adj y w₂ →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 1 →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card = 2 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 C hC hM hmax hK I x y w hI hi ox oy oxy nxy hp hq hc hyw hAw
  have hA_card : ∀ (J : Finset (Fin 21)) (u v : Fin 21),
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z).card = 2 := by
    intro J u v hu hcu
    have hsplit : (J.filter (C.Adj u)) =
        (J.filter (C.Adj u) ∩ J.filter (C.Adj v)) ∪ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]; tauto
    have hdisj : Disjoint (J.filter (C.Adj u) ∩ J.filter (C.Adj v))
        (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_inter, Finset.mem_filter] at hz1 hz2; exact hz2.2.2 hz1.2.2
    have := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at this; omega
  by_contra hE
  have hno1a : ∀ J : Finset (Fin 21), ∀ u v w₁ w₂ : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w₁ → C.Adj v w₂ →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z).card = 1 →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card = 1 →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z ∧ C.Adj w₂ z).card = 1 := by
    intro J u v w₁ w₂ hJ hJi hu hv huv nuv hu3 hv3 hcu hv1 hv2 h1c h2c
    have hle1 : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z ∧ C.Adj w₂ z).card ≤ 1 := by
      have hsub : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z ∧ C.Adj w₂ z) ⊆
          (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₁ z) :=
        fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
      exact (Finset.card_le_card hsub).trans_eq h1c
    by_contra hne1
    exact hE (h1 C hC hM hmax hK J u v w₁ w₂ hJ hJi hu hv huv nuv hu3 hv3 hcu hv1 hv2 h1c h2c (by omega))
  have hB_pos : 0 < (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w z).card := by
    have hsplit : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) =
        (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z) ∪
        (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z)
        (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w z) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter] at hz1 hz2; exact hz2.2.2.2 hz1.2.2.2
    have h2c := hA_card I x y hp hc
    have := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at this; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hB_pos
  simp only [Finset.mem_filter] at hb
  have hby_ne : b ≠ y := fun h => oy (h ▸ hb.1)
  have hby_na : ¬ C.Adj b y := fun h => hb.2.2.1 h.symm
  obtain ⟨w₂, hbw2, hyw2⟩ := hM b y hby_ne hby_na
  have hAw2_ge1 : 1 ≤ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1, hbw2.symm⟩⟩
  have hAw2_le2 : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card ≤ 2 := by
    have hsub : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z) ⊆
        (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) :=
      fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
    exact (Finset.card_le_card hsub).trans_eq (hA_card I x y hp hc)
  by_cases h1c : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card = 1
  · have hboth := hno1a I x y w w₂ hI hi ox oy oxy nxy hp hq hc hyw hyw2 hAw h1c
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z ∧ C.Adj w₂ z).card)
    simp only [Finset.mem_filter] at hz
    have hzb : z = b := by
      have hmem1 : b ∈ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z) :=
        Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1, hbw2.symm⟩
      have hmem2 : z ∈ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z) :=
        Finset.mem_filter.mpr ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.2⟩
      obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp h1c
      rw [hc0, Finset.mem_singleton] at hmem1 hmem2
      exact hmem2.trans hmem1.symm
    exact hb.2.2.2 (hzb ▸ hz.2.2.2.1)
  · exact hE (h2 C hC hM hmax hK hno1a I x y w w₂ hI hi ox oy oxy nxy hp hq hc hyw hyw2 hAw (by omega))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
