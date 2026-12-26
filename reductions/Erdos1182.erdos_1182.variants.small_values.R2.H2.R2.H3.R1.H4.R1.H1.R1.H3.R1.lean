/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1
import Mathlib

/-! ### Symmetry-chained 4-way split of the unique `(3, 3, 1)` key (`5822 <= key < 5824`) for template `m1` -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1

/-- Case T1: common neighbour `w` of `y` and `x`-only part `A` has `|N(w) ∩ A| = 1`. -/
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
    ∀ I : Finset (Fin 21), ∀ x y w : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 1 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Case T2 (assuming no T1): `|N(w) ∩ A| = 2` and `|N(w) ∩ D| ≤ 1`. -/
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
    (∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card ≠ 1) →
    ∀ I : Finset (Fin 21), ∀ x y w : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
    (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card ≤ 1 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Case T3 (assuming no T1, T2): `|N(w) ∩ A| = 2` and `|N(w) ∩ D| ≤ 2`. -/
def H3 : Prop :=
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
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      2 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card) →
    ∀ I : Finset (Fin 21), ∀ x y w : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
    (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card ≤ 2 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

/-- Case T4 (assuming no T1, T2, T3): `|N(w) ∩ A| = 2` and `|N(w) ∩ D| = 3`. -/
def H4 : Prop :=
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
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3) →
    ∀ I : Finset (Fin 21), ∀ x y w : Fin 21, I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
    (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
    (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
    (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
    (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 3 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 C hC hM _hd I x y hI hi hmax ox oy oxy nxy hle hq hmin hlo hhi
  have hc_le : (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card ≤ (I.filter (C.Adj x)).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hpqc : (I.filter (C.Adj x)).card = 3 ∧ (I.filter (C.Adj y)).card = 3 ∧
      (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 := by
    set p := (I.filter (C.Adj x)).card
    set q := (I.filter (C.Adj y)).card
    set c := (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card
    have hp4 : p ≤ 4 := hle.trans hq
    interval_cases p <;> interval_cases q <;> omega
  have hK : ∀ J : Finset (Fin 21), ∀ u v : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
        (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
        2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card :=
    fun J u v hJ hJi hu hv huv nuv hu4 hv4 => hlo.trans (hmin J u v hJ hJi hu hv huv nuv hu4 hv4)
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
  have hD_card : ∀ (J : Finset (Fin 21)) (u v : Fin 21), J.card = 8 →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 →
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z).card = 3 := by
    intro J u v hJ hu hv hcu
    have hsplit : J = (J.filter (C.Adj u) ∪ J.filter (C.Adj v)) ∪
        (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (J.filter (C.Adj u) ∪ J.filter (C.Adj v))
        (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_union, Finset.mem_filter] at hz1 hz2; tauto
    have hcu_u := Finset.card_union_add_card_inter (J.filter (C.Adj u)) (J.filter (C.Adj v))
    have := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at this; omega
  by_contra hE
  have hno1 : ∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card ≠ 1 := by
    intro J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw h1c
    exact hE (h1 C hC hM hmax hK J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw h1c)
  have hno12 : ∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      2 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card := by
    intro J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw hge1
    have hAle : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card ≤ 2 := by
      have := hA_card J u v hu3 hcu
      have hsub : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z) ⊆
          (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z) :=
        fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
      exact (Finset.card_le_card hsub).trans_eq this
    have hne1 := hno1 J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw
    have hA2 : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 := by omega
    refine ⟨hA2, ?_⟩
    by_contra hlt
    exact hE (h2 C hC hM hmax hK hno1 J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw hA2 (by omega))
  have hno123 : ∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3 := by
    intro J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw hge1
    obtain ⟨hA2, hDge⟩ := hno12 J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw hge1
    have hDle : (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card ≤ 3 := by
      have := hD_card J u v hJ hu3 hv3 hcu
      have hsub : (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z) ⊆
          (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z) :=
        fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
      exact (Finset.card_le_card hsub).trans_eq this
    refine ⟨hA2, ?_⟩
    by_contra hne3
    exact hE (h3 C hC hM hmax hK hno12 J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hvw hA2 (by omega))
  have hA2_pos : 0 < (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z).card := by
    rw [hA_card I x y hpqc.1 hpqc.2.2]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hA2_pos
  simp only [Finset.mem_filter] at ha
  have hay_ne : a ≠ y := fun h => oy (h ▸ ha.1)
  have hay_na : ¬ C.Adj a y := fun h => ha.2.2 h.symm
  obtain ⟨w, haw, hyw⟩ := hM a y hay_ne hay_na
  have hAw_ge1 : 1 ≤ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha.1, ha.2.1, ha.2.2, haw.symm⟩⟩
  obtain ⟨hAw2, hDw3⟩ := hno123 I x y w hI hi ox oy oxy nxy hpqc.1 hpqc.2.1 hpqc.2.2 hyw hAw_ge1
  exact hE (h4 C hC hM hmax hK hno123 I x y w hI hi ox oy oxy nxy hpqc.1 hpqc.2.1 hpqc.2.2 hyw hAw2 hDw3)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1
