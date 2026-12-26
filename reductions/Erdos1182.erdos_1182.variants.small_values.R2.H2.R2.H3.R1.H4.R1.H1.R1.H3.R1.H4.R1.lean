/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! ### 3-way chained split of Case T4 via common neighbour `w₂` of `v₀` and `D`, branching on `|N(w₂) ∩ A| ∈ {0, 1, 2}` -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1

/-- Case T4a0: `|N(w₂) ∩ A| = 0`. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 21), C.IsIndepSet ↑J → J.card ≤ 8) →
  (∀ (J : Finset (Fin 21)) u v, J.card = 8 → C.IsIndepSet ↑J →
    u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
    5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
      (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
      2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) →
  (∀ (J : Finset (Fin 21)) u v w', J.card = 8 → C.IsIndepSet ↑J →
    u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
    (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
    1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
    (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
    (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3) →
  ∀ (I : Finset (Fin 21)) x y w w₂, I.card = 8 → C.IsIndepSet ↑I →
  x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
  (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
  (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
  (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 3 →
  (∀ z ∈ I, C.Adj x z → C.Adj y z → C.Adj w₂ z) →
  1 ≤ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card →
  (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card = 0 →
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈ ([(0,1),(0,2),(0,4),(1,2),(1,3),(1,7),(2,3),(2,5),(2,6),(3,4),(3,8),(4,5),(4,6),(6,7)] : List (ℕ × ℕ))

/-- Case T4a1 (assuming no T4a0): `|N(w₂) ∩ A| = 1`. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 21), C.IsIndepSet ↑J → J.card ≤ 8) →
  (∀ (J : Finset (Fin 21)) u v, J.card = 8 → C.IsIndepSet ↑J →
    u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
    5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
      (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
      2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) →
  (∀ (J : Finset (Fin 21)) u v w', J.card = 8 → C.IsIndepSet ↑J →
    u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
    (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
    1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
    (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
    (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3 ∧
    ∀ w₂, (∀ z ∈ J, C.Adj u z → C.Adj v z → C.Adj w₂ z) →
    1 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card → 1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card) →
  ∀ (I : Finset (Fin 21)) x y w w₂, I.card = 8 → C.IsIndepSet ↑I →
  x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
  (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
  (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
  (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 3 →
  (∀ z ∈ I, C.Adj x z → C.Adj y z → C.Adj w₂ z) →
  1 ≤ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card →
  (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card = 1 →
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈ ([(0,1),(0,2),(0,4),(1,2),(1,3),(1,7),(2,3),(2,5),(2,6),(3,4),(3,8),(4,5),(4,6),(6,7)] : List (ℕ × ℕ))

/-- Case T4a2 (assuming no T4a0, T4a1): `|N(w₂) ∩ A| = 2`. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 21), C.IsIndepSet ↑J → J.card ≤ 8) →
  (∀ (J : Finset (Fin 21)) u v, J.card = 8 → C.IsIndepSet ↑J →
    u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
    5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
      (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
      2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) →
  (∀ (J : Finset (Fin 21)) u v w', J.card = 8 → C.IsIndepSet ↑J →
    u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
    (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
    1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
    (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
    (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3 ∧
    ∀ w₂, (∀ z ∈ J, C.Adj u z → C.Adj v z → C.Adj w₂ z) →
    1 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card → (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card = 2) →
  ∀ (I : Finset (Fin 21)) x y w w₂, I.card = 8 → C.IsIndepSet ↑I →
  x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y → (I.filter (C.Adj x)).card = 3 → (I.filter (C.Adj y)).card = 3 →
  (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card = 1 → C.Adj y w →
  (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 2 →
  (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card = 3 →
  (∀ z ∈ I, C.Adj x z → C.Adj y z → C.Adj w₂ z) →
  1 ≤ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card →
  (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card = 2 →
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈ ([(0,1),(0,2),(0,4),(1,2),(1,3),(1,7),(2,3),(2,5),(2,6),(3,4),(3,8),(4,5),(4,6),(6,7)] : List (ℕ × ℕ))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 C hC hM hmax hK hno123 I x y w hI hi ox oy oxy nxy hp hq hc hyw hAw hDw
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
  have hforb0 : ∀ (J : Finset (Fin 21)) u v w', J.card = 8 → C.IsIndepSet ↑J →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3 ∧
      ∀ w₂, (∀ z ∈ J, C.Adj u z → C.Adj v z → C.Adj w₂ z) →
      1 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card := by
    intro J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hv' hge1
    obtain ⟨hA2, hD3⟩ := hno123 J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hv' hge1
    refine ⟨hA2, hD3, fun w₂ hw0 hD2 => ?_⟩
    by_contra hlt
    exact hE (h1 C hC hM hmax hK hno123 J u v w' w₂ hJ hJi hu hv huv nuv hu3 hv3 hcu hv' hA2 hD3 hw0 hD2 (by omega))
  have hforb01 : ∀ (J : Finset (Fin 21)) u v w', J.card = 8 → C.IsIndepSet ↑J →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3 ∧
      ∀ w₂, (∀ z ∈ J, C.Adj u z → C.Adj v z → C.Adj w₂ z) →
      1 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card = 2 := by
    intro J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hv' hge1
    obtain ⟨hA2, hD3, hge⟩ := hforb0 J u v w' hJ hJi hu hv huv nuv hu3 hv3 hcu hv' hge1
    refine ⟨hA2, hD3, fun w₂ hw0 hD2 => ?_⟩
    have hge1' := hge w₂ hw0 hD2
    have hle2 : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card ≤ 2 := by
      have hsub : (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z) ⊆
          (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z) :=
        fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
      exact (Finset.card_le_card hsub).trans_eq (hA_card J u v hu3 hcu)
    by_contra hne2
    exact hE (h2 C hC hM hmax hK hforb0 J u v w' w₂ hJ hJi hu hv huv nuv hu3 hv3 hcu hv' hA2 hD3 hw0 hD2 (by omega))
  obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hc
  have hv0_mem : v0 ∈ I ∧ C.Adj x v0 ∧ C.Adj y v0 := by
    have : v0 ∈ I.filter (C.Adj x) ∩ I.filter (C.Adj y) := hv0_eq ▸ Finset.mem_singleton_self v0
    simp only [Finset.mem_inter, Finset.mem_filter] at this; exact ⟨this.1.1, this.1.2, this.2.2⟩
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z).card)
  simp only [Finset.mem_filter] at hd
  have hv0d_ne : v0 ≠ d := fun h => hd.2.1 (h ▸ hv0_mem.2.1)
  have hv0d_na : ¬ C.Adj v0 d := hi (Finset.mem_coe.mpr hv0_mem.1) (Finset.mem_coe.mpr hd.1) hv0d_ne
  obtain ⟨w₂, hw2_v0, hw2_d⟩ := hM v0 d hv0d_ne hv0d_na
  have hw2_0 : ∀ z ∈ I, C.Adj x z → C.Adj y z → C.Adj w₂ z := by
    intro z hz hxz hyz
    have hzm : z ∈ I.filter (C.Adj x) ∩ I.filter (C.Adj y) := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hz, hxz⟩, Finset.mem_filter.mpr ⟨hz, hyz⟩⟩
    rw [hv0_eq, Finset.mem_singleton] at hzm
    exact hzm ▸ hw2_v0.symm
  have hw2_D : 1 ≤ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card :=
    Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd.1, hd.2.1, hd.2.2.1, hw2_d.symm⟩⟩
  have hAw2_eq2 := (hforb01 I x y w hI hi ox oy oxy nxy hp hq hc hyw (by omega)).2.2 w₂ hw2_0 hw2_D
  exact hE (h3 C hC hM hmax hK hforb01 I x y w w₂ hI hi ox oy oxy nxy hp hq hc hyw hAw hDw hw2_0 hw2_D hAw2_eq2)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
