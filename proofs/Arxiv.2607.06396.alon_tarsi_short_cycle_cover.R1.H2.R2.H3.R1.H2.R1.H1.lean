import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open scoped Classical

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H1

private lemma ite_triple_eq {α : Type*} [DecidableEq α] (z a b c : α)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (if z = a ∨ z = b ∨ z = c then 1 else 0) =
      (if z = a then 1 else 0) + (if z = b then 1 else 0) + (if z = c then 1 else 0) := by
  by_cases ha : z = a
  · subst ha; simp [hab, hca.symm]
  by_cases hb : z = b
  · subst hb; simp [hab.symm, hbc]
  by_cases hc : z = c
  · subst hc; simp [hca, hbc.symm]
  simp [ha, hb, hc]

/-- Finite multigraph with vertex type `V` and edge index type `E`. -/
structure MGraph (V E : Type) where
  src : E → V
  dst : E → V

def halfDeg {V E : Type} [DecidableEq V] (M : MGraph V E) (e : E) (x : V) : ℕ :=
  (if M.src e = x then 1 else 0) + (if M.dst e = x then 1 else 0)

def deg {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) (x : V) : ℕ :=
  ∑ e : E, halfDeg M e x

def cutEdges {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (M.src e ∈ S) ≠ (M.dst e ∈ S))

def NoCutOne {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) : Prop :=
  ∀ S : Finset V, (cutEdges M S).card ≠ 1

def incCount {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E)
    (P : E → Prop) [DecidablePred P] (x : V) : ℕ :=
  ∑ e : E, if P e then halfDeg M e x else 0

def IsFourFlow {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) (c : E → Fin 3) : Prop :=
  (∀ x : V, Even (incCount M (fun e => c e ≠ 2) x)) ∧
  (∀ x : V, Even (incCount M (fun e => c e ≠ 0) x))

/-!  Basic `MGraph` lemmas -/

private lemma halfDeg_le_two {V E : Type} [DecidableEq V] (M : MGraph V E) (e : E) (x : V) :
    halfDeg M e x ≤ 2 := by
  unfold halfDeg; split_ifs <;> omega

private lemma halfDeg_eq_if_of_ne {V E : Type} [DecidableEq V] (M : MGraph V E) (e : E) (x : V)
    (hne : M.src e ≠ M.dst e) :
    halfDeg M e x = if M.src e = x ∨ M.dst e = x then 1 else 0 := by
  unfold halfDeg
  by_cases h1 : M.src e = x <;> by_cases h2 : M.dst e = x
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma halfDeg_le_one_of_ne {V E : Type} [DecidableEq V] (M : MGraph V E) (e : E) (x : V)
    (hne : M.src e ≠ M.dst e) : halfDeg M e x ≤ 1 := by
  rw [halfDeg_eq_if_of_ne M e x hne]; split_ifs <;> omega

private lemma sum_halfDeg_eq_two {V E : Type} [Fintype V] [DecidableEq V] (M : MGraph V E) (e : E) :
    ∑ x : V, halfDeg M e x = 2 := by
  simp only [halfDeg, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

private lemma sum_deg_eq_two_mul {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (M : MGraph V E) : ∑ x : V, deg M x = 2 * Fintype.card E := by
  simp only [deg]
  rw [sum_comm]
  simp [sum_halfDeg_eq_two, mul_comm]

private lemma halfDeg_pos_iff {V E : Type} [DecidableEq V] (M : MGraph V E) (e : E) (x : V) :
    0 < halfDeg M e x ↔ M.src e = x ∨ M.dst e = x := by
  unfold halfDeg; split_ifs <;> simp_all

private lemma halfDeg_eq_zero_iff {V E : Type} [DecidableEq V] (M : MGraph V E) (e : E) (x : V) :
    halfDeg M e x = 0 ↔ M.src e ≠ x ∧ M.dst e ≠ x := by
  unfold halfDeg; split_ifs <;> simp_all

private lemma deg_eq_card_inc_of_loopless {V E : Type} [Fintype E] [DecidableEq V]
    (M : MGraph V E) (hnl : ∀ e, M.src e ≠ M.dst e) (x : V) :
    deg M x = (Finset.univ.filter (fun e : E => M.src e = x ∨ M.dst e = x)).card := by
  rw [deg, card_filter]
  apply sum_congr rfl
  intro e _
  exact halfDeg_eq_if_of_ne M e x (hnl e)

private lemma even_card_deg3 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (M : MGraph V E) (hdeg : ∀ x, deg M x = 0 ∨ deg M x = 3) :
    Even (Finset.univ.filter (fun x : V => deg M x = 3)).card := by
  have h1 : ∑ x : V, deg M x = 3 * (Finset.univ.filter (fun x : V => deg M x = 3)).card := by
    rw [card_filter, mul_sum]
    apply sum_congr rfl
    intro x _
    rcases hdeg x with h | h <;> simp [h]
  have h2 := sum_deg_eq_two_mul M
  rw [Nat.even_iff]
  omega

/-!  Finite `n = 8` triangle-free simple 3-regular graph 3-edge-coloring -/

private def pair4 : Fin 6 → Fin 8 × Fin 8
  | 0 => (4, 5) | 1 => (4, 6) | 2 => (4, 7)
  | 3 => (5, 6) | 4 => (5, 7) | 5 => (6, 7)

private def hasBit6 (m : Fin 64) (i : Fin 6) : Bool :=
  (m.val >>> i.val) % 2 == 1

private def n8Adj (i2 i3 : Fin 6) (mask : Fin 64) (a b : Fin 8) : Bool :=
  let (x, y) := if a.val ≤ b.val then (a, b) else (b, a)
  if x == y then false
  else if x == 0 then y == 1 || y == 2 || y == 3
  else if x == 1 then y == 4 || y == 5
  else if x == 2 then y == (pair4 i2).1 || y == (pair4 i2).2
  else if x == 3 then y == (pair4 i3).1 || y == (pair4 i3).2
  else
    (x == 4 && y == 5 && hasBit6 mask 0) ||
    (x == 4 && y == 6 && hasBit6 mask 1) ||
    (x == 4 && y == 7 && hasBit6 mask 2) ||
    (x == 5 && y == 6 && hasBit6 mask 3) ||
    (x == 5 && y == 7 && hasBit6 mask 4) ||
    (x == 6 && y == 7 && hasBit6 mask 5)

private def n8Deg (i2 i3 : Fin 6) (mask : Fin 64) (a : Fin 8) : ℕ :=
  (List.finRange 8).countP (fun b => n8Adj i2 i3 mask a b)

private def n8IsValid (i2 i3 : Fin 6) (mask : Fin 64) : Bool :=
  (List.finRange 8).all (fun a => n8Deg i2 i3 mask a == 3) &&
  (List.finRange 8).all (fun a =>
    (List.finRange 8).all (fun b =>
      !(n8Adj i2 i3 mask a b) ||
      (List.finRange 8).all (fun c => !(n8Adj i2 i3 mask a c && n8Adj i2 i3 mask b c))))

private def lookupCol (l : List (Fin 8 × Fin 8 × Fin 3)) (a b : Fin 8) : Fin 3 :=
  let (x, y) := if a.val ≤ b.val then (a, b) else (b, a)
  match l.find? (fun t => t.1 == x && t.2.1 == y) with
  | some t => t.2.2
  | none => 0

private def n8WitnessList (i2 i3 : Fin 6) (mask : Fin 64) : List (Fin 8 × Fin 8 × Fin 3) :=
  match i2.val, i3.val, mask.val with
  | 1, 3, 52 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,4,0),(2,6,2),(3,5,0),(3,6,1),(4,7,2),(5,7,1),(6,7,0)]
  | 1, 4, 44 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,4,0),(2,6,2),(3,5,0),(3,7,1),(4,7,2),(5,6,1),(6,7,0)]
  | 1, 5, 28 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,4,0),(2,6,2),(3,6,0),(3,7,1),(4,7,2),(5,6,1),(5,7,0)]
  | 2, 3, 50 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,4,0),(2,7,2),(3,5,0),(3,6,1),(4,6,2),(5,7,1),(6,7,0)]
  | 2, 4, 42 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,4,0),(2,7,2),(3,5,0),(3,7,1),(4,6,2),(5,6,1),(6,7,0)]
  | 2, 5, 26 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,4,0),(2,7,2),(3,6,0),(3,7,1),(4,6,2),(5,6,1),(5,7,0)]
  | 3, 1, 52 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,5,0),(2,6,2),(3,4,0),(3,6,1),(4,7,2),(5,7,1),(6,7,0)]
  | 3, 2, 50 => [(0,1,0),(0,2,1),(0,3,2),(1,4,2),(1,5,1),(2,5,0),(2,6,2),(3,4,0),(3,7,1),(4,6,1),(5,7,2),(6,7,0)]
  | 3, 5, 22 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,5,0),(2,6,2),(3,6,1),(3,7,0),(4,6,0),(4,7,2),(5,7,1)]
  | 4, 1, 44 => [(0,1,0),(0,2,1),(0,3,2),(1,4,2),(1,5,1),(2,5,0),(2,7,2),(3,4,0),(3,6,1),(4,7,1),(5,6,2),(6,7,0)]
  | 4, 2, 42 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,5,0),(2,7,2),(3,4,0),(3,7,1),(4,6,2),(5,6,1),(6,7,0)]
  | 4, 5, 14 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,5,0),(2,7,2),(3,6,0),(3,7,1),(4,6,2),(4,7,0),(5,6,1)]
  | 5, 1, 28 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,6,2),(2,7,0),(3,4,0),(3,6,1),(4,7,2),(5,6,0),(5,7,1)]
  | 5, 2, 26 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,6,0),(2,7,2),(3,4,0),(3,7,1),(4,6,2),(5,6,1),(5,7,0)]
  | 5, 3, 22 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,6,0),(2,7,2),(3,5,0),(3,6,1),(4,6,2),(4,7,0),(5,7,1)]
  | 5, 4, 14 => [(0,1,0),(0,2,1),(0,3,2),(1,4,1),(1,5,2),(2,6,0),(2,7,2),(3,5,0),(3,7,1),(4,6,2),(4,7,0),(5,6,1)]
  | _, _, _  => []

private def n8Col (i2 i3 : Fin 6) (mask : Fin 64) (a b : Fin 8) : Fin 3 :=
  lookupCol (n8WitnessList i2 i3 mask) a b

private def n8ColOk (i2 i3 : Fin 6) (mask : Fin 64) : Bool :=
  !(n8IsValid i2 i3 mask) ||
  ((List.finRange 8).all (fun a =>
    ((List.finRange 8).countP (fun b => n8Adj i2 i3 mask a b && n8Col i2 i3 mask a b != 2)) % 2 == 0 &&
    ((List.finRange 8).countP (fun b => n8Adj i2 i3 mask a b && n8Col i2 i3 mask a b != 0)) % 2 == 0))

private lemma n8ColOk_0 : ∀ (i3 : Fin 6) (m : Fin 64), n8ColOk 0 i3 m = true := by decide +kernel
private lemma n8ColOk_1 : ∀ (i3 : Fin 6) (m : Fin 64), n8ColOk 1 i3 m = true := by decide +kernel
private lemma n8ColOk_2 : ∀ (i3 : Fin 6) (m : Fin 64), n8ColOk 2 i3 m = true := by decide +kernel
private lemma n8ColOk_3 : ∀ (i3 : Fin 6) (m : Fin 64), n8ColOk 3 i3 m = true := by decide +kernel
private lemma n8ColOk_4 : ∀ (i3 : Fin 6) (m : Fin 64), n8ColOk 4 i3 m = true := by decide +kernel
private lemma n8ColOk_5 : ∀ (i3 : Fin 6) (m : Fin 64), n8ColOk 5 i3 m = true := by decide +kernel

private lemma n8ColOk_all (i2 i3 : Fin 6) (m : Fin 64) : n8ColOk i2 i3 m = true := by
  fin_cases i2
  · exact n8ColOk_0 i3 m
  · exact n8ColOk_1 i3 m
  · exact n8ColOk_2 i3 m
  · exact n8ColOk_3 i3 m
  · exact n8ColOk_4 i3 m
  · exact n8ColOk_5 i3 m

private lemma n8Col_symm (i2 i3 : Fin 6) (m : Fin 64) (a b : Fin 8) :
    n8Col i2 i3 m a b = n8Col i2 i3 m b a := by
  unfold n8Col lookupCol
  split_ifs with h1 h2
  · have : a = b := Fin.ext (le_antisymm h1 h2)
    subst this; rfl
  · rfl
  · rfl
  · omega

/-!  Reduction step 1: Loop deletion -/

private lemma step_loop {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hnc : NoCutOne M)
    (hdeg : ∀ x, deg M x = 0 ∨ deg M x = 2 ∨ deg M x = 3)
    (h8 : (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8)
    (e₀ : E) (hloop : M.src e₀ = M.dst e₀)
    (ih : ∀ (E' : Type) [Fintype E'] [DecidableEq E'] (M' : MGraph V E'),
      Fintype.card E' < Fintype.card E → NoCutOne M' →
      (∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3) →
      (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 →
      ∃ c : E' → Fin 3, IsFourFlow M' c) :
    ∃ c : E → Fin 3, IsFourFlow M c := by
  set x₀ := M.src e₀
  have hhd0 : halfDeg M e₀ x₀ = 2 := by simp [halfDeg, x₀, hloop]
  have hdeg_ge2 : 2 ≤ deg M x₀ := by
    calc 2 = halfDeg M e₀ x₀ := hhd0.symm
      _ ≤ ∑ e : E, halfDeg M e x₀ :=
          Finset.single_le_sum (f := fun e => halfDeg M e x₀) (fun _ _ => Nat.zero_le _) (mem_univ e₀)
  have hdeg_ne3 : deg M x₀ ≠ 3 := by
    intro h3
    have hrest : ∑ e ∈ univ.erase e₀, halfDeg M e x₀ = 1 := by
      have hadd := Finset.add_sum_erase univ (fun e => halfDeg M e x₀) (mem_univ e₀)
      rw [hhd0] at hadd
      change 2 + ∑ e ∈ univ.erase e₀, halfDeg M e x₀ = deg M x₀ at hadd
      omega
    have hex1 : ∃ e₁ ∈ univ.erase e₀, halfDeg M e₁ x₀ = 1 := by
      by_contra hno
      push Not at hno
      have hne1 : ∀ e ∈ univ.erase e₀, halfDeg M e x₀ = 0 := by
        intro e he
        have hle : halfDeg M e x₀ ≤ 1 := by
          have := Finset.single_le_sum (f := fun e => halfDeg M e x₀) (fun _ _ => Nat.zero_le _) he
          omega
        have := hno e he
        omega
      rw [Finset.sum_eq_zero hne1] at hrest
      omega
    obtain ⟨e₁, he₁, hhd1⟩ := hex1
    have hcut : cutEdges M {x₀} = {e₁} := by
      ext e
      simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton]
      have hiff : ((M.src e = x₀) ≠ (M.dst e = x₀)) ↔ halfDeg M e x₀ = 1 := by
        unfold halfDeg
        split_ifs <;> simp_all
      rw [hiff]
      constructor
      · intro h1
        by_contra hne
        have he_mem : e ∈ univ.erase e₀ := mem_erase.mpr ⟨by intro h; subst h; omega, mem_univ _⟩
        have hpair : {e, e₁} ⊆ univ.erase e₀ := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hsum2 : halfDeg M e x₀ + halfDeg M e₁ x₀ ≤ ∑ z ∈ univ.erase e₀, halfDeg M z x₀ := by
          have hsp := Finset.sum_pair (f := fun z => halfDeg M z x₀) hne
          rw [← hsp]
          exact Finset.sum_le_sum_of_subset hpair
        omega
      · rintro rfl; exact hhd1
    have hcard : (cutEdges M {x₀}).card = 1 := by rw [hcut, card_singleton]
    exact hnc {x₀} hcard
  have hdeg2 : deg M x₀ = 2 := by
    rcases hdeg x₀ with h | h | h <;> omega
  let E' := {e : E // e ≠ e₀}
  let M' : MGraph V E' := ⟨fun e => M.src e.1, fun e => M.dst e.1⟩
  have hcard' : Fintype.card E' < Fintype.card E := by
    have hsub1 : Fintype.card E' + 1 = Fintype.card E := by
      have h1 : (univ.filter (fun e : E => e ≠ e₀)).card = (univ.erase e₀).card := by
        congr 1; ext e; simp
      rw [Fintype.card_subtype, h1, card_erase_of_mem (mem_univ e₀), card_univ]
      have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
      omega
    omega
  have hdeg_eq : ∀ x : V, deg M' x + halfDeg M e₀ x = deg M x := by
    intro x
    unfold deg M'
    have hsum_sub : ∑ e : E', halfDeg M e.1 x = ∑ e ∈ univ.erase e₀, halfDeg M e x := by
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact mem_erase.mpr ⟨e.2, mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (mem_erase.mp he).1⟩, mem_univ _, rfl⟩
      · intro e _; rfl
    change ∑ e : E', halfDeg M e.1 x + halfDeg M e₀ x = ∑ e : E, halfDeg M e x
    rw [hsum_sub, add_comm]
    exact Finset.add_sum_erase univ (fun e => halfDeg M e x) (mem_univ e₀)
  have hdeg' : ∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3 := by
    intro x
    have heq := hdeg_eq x
    by_cases hx : x = x₀
    · subst hx; left; omega
    · have hz : halfDeg M e₀ x = 0 := by simp [halfDeg, x₀, ← hloop, Ne.symm hx]
      rw [hz, add_zero] at heq; rw [heq]; exact hdeg x
  have h8' : (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 := by
    refine le_trans (card_le_card ?_) h8
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have heq := hdeg_eq x
    by_cases hx0 : x = x₀
    · subst hx0; omega
    · have hz : halfDeg M e₀ x = 0 := by simp [halfDeg, x₀, ← hloop, Ne.symm hx0]
      omega
  have hnc' : NoCutOne M' := by
    intro S
    have hcb : (cutEdges M' S).card = (cutEdges M S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
        exact he
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        simp only [cutEdges, mem_filter, mem_univ, true_and] at he
        have hne : e ≠ e₀ := by
          intro h; rw [h] at he
          exact he (by rw [show M.src e₀ = M.dst e₀ from hloop])
        exact ⟨⟨e, hne⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    rw [hcb]
    exact hnc S
  obtain ⟨c', hc'⟩ := ih E' M' hcard' hnc' hdeg' h8'
  refine ⟨fun e => if h : e = e₀ then 0 else c' ⟨e, h⟩, ?_, ?_⟩
  · intro x
    have hsum : incCount M (fun e => (if h : e = e₀ then (0 : Fin 3) else c' ⟨e, h⟩) ≠ 2) x =
        incCount M' (fun e => c' e ≠ 2) x + halfDeg M e₀ x := by
      unfold incCount
      rw [← Finset.add_sum_erase univ _ (mem_univ e₀), add_comm]
      congr 1
      · symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact mem_erase.mpr ⟨e.2, mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (mem_erase.mp he).1⟩, mem_univ _, rfl⟩
        · intro e _; simp [e.2, M', halfDeg]
      · simp
    rw [hsum]
    have hev0 : Even (halfDeg M e₀ x) := by
      unfold halfDeg; rw [show M.src e₀ = M.dst e₀ from hloop]; split_ifs <;> simp
    exact (hc'.1 x).add hev0
  · intro x
    have hsum : incCount M (fun e => (if h : e = e₀ then (0 : Fin 3) else c' ⟨e, h⟩) ≠ 0) x =
        incCount M' (fun e => c' e ≠ 0) x := by
      unfold incCount
      rw [← Finset.add_sum_erase univ _ (mem_univ e₀)]
      simp only [↓reduceDIte, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      symm
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact mem_erase.mpr ⟨e.2, mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (mem_erase.mp he).1⟩, mem_univ _, rfl⟩
      · intro e _; simp [e.2, M', halfDeg]
    rw [hsum]
    exact hc'.2 x

/-!  Reduction step 2: Degree-2 vertex suppression -/

private lemma step_deg2 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hnc : NoCutOne M) (hnl : ∀ e, M.src e ≠ M.dst e)
    (hdeg : ∀ x, deg M x = 0 ∨ deg M x = 2 ∨ deg M x = 3)
    (h8 : (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8)
    (v : V) (hv : deg M v = 2)
    (ih : ∀ (E' : Type) [Fintype E'] [DecidableEq E'] (M' : MGraph V E'),
      Fintype.card E' < Fintype.card E → NoCutOne M' →
      (∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3) →
      (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 →
      ∃ c : E' → Fin 3, IsFourFlow M' c) :
    ∃ c : E → Fin 3, IsFourFlow M c := by
  have hinc2 : (univ.filter (fun e : E => M.src e = v ∨ M.dst e = v)).card = 2 := by
    rw [← deg_eq_card_inc_of_loopless M hnl v]; exact hv
  obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp hinc2
  have hmem : ∀ e : E, (M.src e = v ∨ M.dst e = v) ↔ e = e₁ ∨ e = e₂ := by
    intro e
    have := Finset.ext_iff.mp hset e
    simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using this
  have hv1 : M.src e₁ = v ∨ M.dst e₁ = v := (hmem e₁).mpr (Or.inl rfl)
  have hv2 : M.src e₂ = v ∨ M.dst e₂ = v := (hmem e₂).mpr (Or.inr rfl)
  set u₁ := if M.src e₁ = v then M.dst e₁ else M.src e₁
  set u₂ := if M.src e₂ = v then M.dst e₂ else M.src e₂
  have hu1_ne : u₁ ≠ v := by
    dsimp only [u₁]; split_ifs with h
    · exact fun h2 => hnl e₁ (h.trans h2.symm)
    · rcases hv1 with h1 | h1
      · exact absurd h1 h
      · exact fun h2 => hnl e₁ (h2.trans h1.symm)
  have hu2_ne : u₂ ≠ v := by
    dsimp only [u₂]; split_ifs with h
    · exact fun h2 => hnl e₂ (h.trans h2.symm)
    · rcases hv2 with h1 | h1
      · exact absurd h1 h
      · exact fun h2 => hnl e₂ (h2.trans h1.symm)
  have hpair1 : ∀ x, halfDeg M e₁ x = (if v = x then 1 else 0) + (if u₁ = x then 1 else 0) := by
    intro x; unfold halfDeg; dsimp only [u₁]
    rcases hv1 with h | h
    · simp [h]
    · by_cases hs : M.src e₁ = v
      · exact absurd (hs.trans h.symm) (hnl e₁)
      · simp [h, hs, add_comm]
  have hpair2 : ∀ x, halfDeg M e₂ x = (if v = x then 1 else 0) + (if u₂ = x then 1 else 0) := by
    intro x; unfold halfDeg; dsimp only [u₂]
    rcases hv2 with h | h
    · simp [h]
    · by_cases hs : M.src e₂ = v
      · exact absurd (hs.trans h.symm) (hnl e₂)
      · simp [h, hs, add_comm]
  let E' := {e : E // e ≠ e₁ ∧ e ≠ e₂} ⊕ Unit
  let M' : MGraph V E' :=
    ⟨fun e => match e with | Sum.inl e => M.src e.1 | Sum.inr () => u₁,
     fun e => match e with | Sum.inl e => M.dst e.1 | Sum.inr () => u₂⟩
  have hcard_sub : Fintype.card {e : E // e ≠ e₁ ∧ e ≠ e₂} + 2 = Fintype.card E := by
    have h1 : (univ.filter (fun e : E => e ≠ e₁ ∧ e ≠ e₂)).card =
        (univ \ ({e₁, e₂} : Finset E)).card := by
      congr 1; ext e; simp [not_or]
    rw [Fintype.card_subtype, h1, card_sdiff_of_subset (subset_univ _), card_univ, card_pair he12]
    have h2 : 2 ≤ Fintype.card E := by
      rw [← card_pair he12]; exact card_le_univ _
    omega
  have hcard' : Fintype.card E' < Fintype.card E := by
    simp only [E', Fintype.card_sum, Fintype.card_unit]
    omega
  have hsum_split : ∀ (f : E → ℕ),
      ∑ e : E, f e = (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, f e.1) + f e₁ + f e₂ := by
    intro f
    have h1 : ∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, f e.1 =
        ∑ e ∈ (univ.erase e₁).erase e₂, f e := by
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; simp [e.2.1, e.2.2]
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        simp only [mem_erase, mem_univ, and_true] at he
        exact ⟨⟨e, he.2, he.1⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [h1]
    have he2m : e₂ ∈ univ.erase e₁ := mem_erase.mpr ⟨he12.symm, mem_univ _⟩
    have ha := Finset.add_sum_erase (univ.erase e₁) f he2m
    have hb := Finset.add_sum_erase univ f (mem_univ e₁)
    omega
  have hdeg_v : deg M' v = 0 := by
    unfold deg M'
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have h0 : ∀ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, halfDeg M e.1 v = 0 := by
      intro e
      rw [halfDeg_eq_zero_iff]
      constructor
      · intro h; exact ((hmem e.1).mp (Or.inl h)).elim e.2.1 e.2.2
      · intro h; exact ((hmem e.1).mp (Or.inr h)).elim e.2.1 e.2.2
    have h0' : ∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
        ((if M.src e.1 = v then 1 else 0) + (if M.dst e.1 = v then 1 else 0)) = 0 := by
      exact Finset.sum_eq_zero (fun e _ => h0 e)
    simp [halfDeg, h0', hu1_ne, hu2_ne]
  have hdeg_ne : ∀ x, x ≠ v → deg M' x = deg M x := by
    intro x hx
    unfold deg
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), hsum_split (fun e => halfDeg M e x)]
    have h1 := hpair1 x
    have h2 := hpair2 x
    have hxv : v ≠ x := hx.symm
    simp only [hxv, ↓reduceIte, zero_add] at h1 h2
    simp only [M', halfDeg] at h1 h2 ⊢
    omega
  have hdeg' : ∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3 := by
    intro x
    by_cases hx : x = v
    · subst hx; left; exact hdeg_v
    · rw [hdeg_ne x hx]; exact hdeg x
  have h8' : (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 := by
    refine le_trans (card_le_card ?_) h8
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_cases hxv : x = v
    · subst x; omega
    · rwa [← hdeg_ne x hxv]
  have hnc' : NoCutOne M' := by
    intro S'
    set S : Finset V := if u₁ ∈ S' then insert v S' else S'.erase v
    have hmemS : ∀ x, x ≠ v → (x ∈ S ↔ x ∈ S') := by
      intro x hx
      dsimp only [S]
      split_ifs <;> simp [hx]
    have hvS : v ∈ S ↔ u₁ ∈ S' := by
      dsimp only [S]
      split_ifs with h <;> simp [h]
    have hnot1 : e₁ ∉ cutEdges M S := by
      simp only [cutEdges, mem_filter, mem_univ, true_and, not_not]
      have h1 : (M.src e₁ ∈ S ↔ M.dst e₁ ∈ S) := by
        dsimp only [u₁] at hvS hu1_ne
        rcases hv1 with h | h
        · simp only [h, ↓reduceIte] at hvS hu1_ne
          rw [h, hvS, hmemS (M.dst e₁) hu1_ne]
        · have hs : M.src e₁ ≠ v := fun h2 => hnl e₁ (h2.trans h.symm)
          simp only [hs, ↓reduceIte] at hvS hu1_ne
          rw [h, hvS, hmemS (M.src e₁) hu1_ne]
      exact propext h1
    have he2iff : e₂ ∈ cutEdges M S ↔ (Sum.inr () : E') ∈ cutEdges M' S' := by
      simp only [cutEdges, mem_filter, mem_univ, true_and, M']
      rcases hv2 with h | h
      · have hu2eq : u₂ = M.dst e₂ := by simp [u₂, h]
        rw [h, hvS, hu2eq, hmemS (M.dst e₂) (hu2eq ▸ hu2_ne)]
      · have hs : M.src e₂ ≠ v := fun h2 => hnl e₂ (h2.trans h.symm)
        have hu2eq : u₂ = M.src e₂ := by simp [u₂, hs]
        rw [h, hvS, hu2eq, hmemS (M.src e₂) (hu2eq ▸ hu2_ne), ne_comm]
    have hcb : (cutEdges M' S').card = (cutEdges M S).card := by
      refine Finset.card_bij
        (fun e _ => match e with | Sum.inl x => x.1 | Sum.inr () => e₂) ?_ ?_ ?_
      · intro e he
        rcases e with x | ⟨⟩
        · simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
          have hne_s : M.src x.1 ≠ v := fun hs =>
            ((hmem x.1).mp (Or.inl hs)).elim x.2.1 x.2.2
          have hne_d : M.dst x.1 ≠ v := fun hd =>
            ((hmem x.1).mp (Or.inr hd)).elim x.2.1 x.2.2
          rw [hmemS _ hne_s, hmemS _ hne_d]
          exact he
        · exact he2iff.mpr he
      · intro a _ b _ h
        rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact absurd h x.2.2
        · exact absurd h.symm y.2.2
        · rfl
      · intro e he
        by_cases h1 : e = e₁
        · subst h1; exact absurd he hnot1
        by_cases h2 : e = e₂
        · subst h2; exact ⟨Sum.inr (), he2iff.mp he, rfl⟩
        · refine ⟨Sum.inl ⟨e, h1, h2⟩, ?_, rfl⟩
          simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
          have hne_s : M.src e ≠ v := fun hs => ((hmem e).mp (Or.inl hs)).elim h1 h2
          have hne_d : M.dst e ≠ v := fun hd => ((hmem e).mp (Or.inr hd)).elim h1 h2
          rwa [← hmemS _ hne_s, ← hmemS _ hne_d]
    rw [hcb]
    exact hnc S
  obtain ⟨c', hc'⟩ := ih E' M' hcard' hnc' hdeg' h8'
  let c : E → Fin 3 := fun e => if h : e ≠ e₁ ∧ e ≠ e₂ then c' (Sum.inl ⟨e, h⟩) else c' (Sum.inr ())
  have hflow_pred : ∀ (k : Fin 3),
      (∀ x, Even (incCount M' (fun e => c' e ≠ k) x)) →
      (∀ x, Even (incCount M (fun e => c e ≠ k) x)) := by
    intro k hk x
    unfold incCount
    rw [hsum_split (fun e => if c e ≠ k then halfDeg M e x else 0)]
    have hc1 : c e₁ = c' (Sum.inr ()) := by simp [c]
    have hc2 : c e₂ = c' (Sum.inr ()) := by simp [c]
    have hcinl : ∀ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, c e.1 = c' (Sum.inl e) := fun e => by
      simp [c, e.2]
    by_cases hxv : x = v
    · subst x
      have h0 : ∀ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, halfDeg M e.1 v = 0 := by
        intro e; rw [halfDeg_eq_zero_iff]
        constructor
        · intro h; exact ((hmem e.1).mp (Or.inl h)).elim e.2.1 e.2.2
        · intro h; exact ((hmem e.1).mp (Or.inr h)).elim e.2.1 e.2.2
      have hsum0 : ∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          (if c e.1 ≠ k then halfDeg M e.1 v else 0) = 0 :=
        Finset.sum_eq_zero (fun e _ => by simp [h0 e])
      have h1 : halfDeg M e₁ v = 1 := by rw [hpair1]; simp [hu1_ne]
      have h2 : halfDeg M e₂ v = 1 := by rw [hpair2]; simp [hu2_ne]
      rw [hsum0, zero_add, hc1, hc2, h1, h2]
      split_ifs <;> simp
    · have heq : (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, if c e.1 ≠ k then halfDeg M e.1 x else 0) +
          (if c e₁ ≠ k then halfDeg M e₁ x else 0) +
          (if c e₂ ≠ k then halfDeg M e₂ x else 0) =
          incCount M' (fun e => c' e ≠ k) x := by
        unfold incCount
        rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have h1 := hpair1 x
        have h2 := hpair2 x
        have hvn : v ≠ x := Ne.symm hxv
        simp only [hvn, ↓reduceIte, zero_add] at h1 h2
        have hcinl' : (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, if c e.1 ≠ k then halfDeg M e.1 x else 0) =
            ∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, if c' (Sum.inl e) ≠ k then halfDeg M' (Sum.inl e) x else 0 := by
          apply sum_congr rfl; intro e _; rw [hcinl e]; rfl
        rw [hcinl', hc1, hc2, h1, h2]
        change _ + _ + _ = _ + (if c' (Sum.inr ()) ≠ k then (if u₁ = x then 1 else 0) + (if u₂ = x then 1 else 0) else 0)
        by_cases hck : c' (Sum.inr ()) ≠ k <;> simp [hck] <;> omega
      rw [heq]
      exact hk x
  exact ⟨c, hflow_pred 2 hc'.1, hflow_pred 0 hc'.2⟩

/-!  Reduction step 3: Parallel edges -/

private lemma fin3_inc_ne2 (k : Fin 3) :
    (if k ≠ 2 then 1 else 0) + (if k + 1 ≠ 2 then 1 else 0) + (if k + 2 ≠ 2 then 1 else 0) = 2 := by
  fin_cases k <;> decide

private lemma fin3_inc_ne0 (k : Fin 3) :
    (if k ≠ 0 then 1 else 0) + (if k + 1 ≠ 0 then 1 else 0) + (if k + 2 ≠ 0 then 1 else 0) = 2 := by
  fin_cases k <;> decide

set_option maxHeartbeats 800000 in
private lemma step_parallel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hnc : NoCutOne M) (hnl : ∀ e, M.src e ≠ M.dst e)
    (hdeg : ∀ x, deg M x = 0 ∨ deg M x = 3)
    (h8 : (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8)
    (e₁ e₂ : E) (he12 : e₁ ≠ e₂) (hpar : s(M.src e₁, M.dst e₁) = s(M.src e₂, M.dst e₂))
    (ih : ∀ (E' : Type) [Fintype E'] [DecidableEq E'] (M' : MGraph V E'),
      Fintype.card E' < Fintype.card E → NoCutOne M' →
      (∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3) →
      (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 →
      ∃ c : E' → Fin 3, IsFourFlow M' c) :
    ∃ c : E → Fin 3, IsFourFlow M c := by
  set u := M.src e₁
  set v := M.dst e₁
  have huv : u ≠ v := hnl e₁
  have hhd1 : ∀ x, halfDeg M e₁ x = (if u = x then 1 else 0) + (if v = x then 1 else 0) := fun _ => rfl
  have hhd2 : ∀ x, halfDeg M e₂ x = (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
    intro x; unfold halfDeg
    rcases Sym2.eq_iff.mp hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [u, v, ← h1, ← h2]
    · simp [u, v, ← h1, ← h2, add_comm]
  have hdu3 : deg M u = 3 := by
    have hge : 2 ≤ deg M u := by
      have hle := Finset.sum_le_sum_of_subset (f := fun e => halfDeg M e u) (subset_univ {e₁, e₂})
      rw [Finset.sum_pair he12, hhd1, hhd2] at hle
      simp only [↓reduceIte, huv.symm] at hle
      exact le_trans (by omega) hle
    rcases hdeg u with h | h <;> omega
  have hdv3 : deg M v = 3 := by
    have hge : 2 ≤ deg M v := by
      have hle := Finset.sum_le_sum_of_subset (f := fun e => halfDeg M e v) (subset_univ {e₁, e₂})
      rw [Finset.sum_pair he12, hhd1, hhd2] at hle
      simp only [↓reduceIte, huv] at hle
      exact le_trans (by omega) hle
    rcases hdeg v with h | h <;> omega
  have hinc_u : (univ.filter (fun e : E => M.src e = u ∨ M.dst e = u)).card = 3 := by
    rw [← deg_eq_card_inc_of_loopless M hnl u]; exact hdu3
  have hinc_v : (univ.filter (fun e : E => M.src e = v ∨ M.dst e = v)).card = 3 := by
    rw [← deg_eq_card_inc_of_loopless M hnl v]; exact hdv3
  have hu12_sub : ({e₁, e₂} : Finset E) ⊆ univ.filter (fun e : E => M.src e = u ∨ M.dst e = u) := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    simp only [mem_filter, mem_univ, true_and]
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact (halfDeg_pos_iff M e u).mp (by rw [hhd2]; simp)
  have hv12_sub : ({e₁, e₂} : Finset E) ⊆ univ.filter (fun e : E => M.src e = v ∨ M.dst e = v) := by
    intro e he; simp only [mem_insert, mem_singleton] at he
    simp only [mem_filter, mem_univ, true_and]
    rcases he with rfl | rfl
    · exact Or.inr rfl
    · exact (halfDeg_pos_iff M e v).mp (by rw [hhd2]; simp)
  have hu_diff : ((univ.filter (fun e : E => M.src e = u ∨ M.dst e = u)) \ {e₁, e₂}).card = 1 := by
    rw [card_sdiff_of_subset hu12_sub, hinc_u, card_pair he12]
  have hv_diff : ((univ.filter (fun e : E => M.src e = v ∨ M.dst e = v)) \ {e₁, e₂}).card = 1 := by
    rw [card_sdiff_of_subset hv12_sub, hinc_v, card_pair he12]
  obtain ⟨eu, heu_eq⟩ := Finset.card_eq_one.mp hu_diff
  obtain ⟨ev, hev_eq⟩ := Finset.card_eq_one.mp hv_diff
  have heu_mem : eu ∈ (univ.filter (fun e : E => M.src e = u ∨ M.dst e = u)) \ {e₁, e₂} := by
    rw [heu_eq]; exact mem_singleton_self _
  have hev_mem : ev ∈ (univ.filter (fun e : E => M.src e = v ∨ M.dst e = v)) \ {e₁, e₂} := by
    rw [hev_eq]; exact mem_singleton_self _
  have heu_inc : M.src eu = u ∨ M.dst eu = u := (mem_filter.mp (mem_sdiff.mp heu_mem).1).2
  have hev_inc : M.src ev = v ∨ M.dst ev = v := (mem_filter.mp (mem_sdiff.mp hev_mem).1).2
  have heu_ne1 : eu ≠ e₁ := fun h => (mem_sdiff.mp heu_mem).2 (by simp [h])
  have heu_ne2 : eu ≠ e₂ := fun h => (mem_sdiff.mp heu_mem).2 (by simp [h])
  have hev_ne1 : ev ≠ e₁ := fun h => (mem_sdiff.mp hev_mem).2 (by simp [h])
  have hev_ne2 : ev ≠ e₂ := fun h => (mem_sdiff.mp hev_mem).2 (by simp [h])
  have hmem_u : ∀ e : E, (M.src e = u ∨ M.dst e = u) ↔ e = e₁ ∨ e = e₂ ∨ e = eu := by
    intro e
    have h1 := Finset.ext_iff.mp heu_eq e
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at h1
    constructor
    · intro h
      by_cases h12 : e = e₁ ∨ e = e₂
      · tauto
      · right; right; exact h1.mp ⟨h, h12⟩
    · rintro (rfl | rfl | rfl)
      · exact (mem_filter.mp (hu12_sub (by simp))).2
      · exact (mem_filter.mp (hu12_sub (by simp))).2
      · exact heu_inc
  have hmem_v : ∀ e : E, (M.src e = v ∨ M.dst e = v) ↔ e = e₁ ∨ e = e₂ ∨ e = ev := by
    intro e
    have h1 := Finset.ext_iff.mp hev_eq e
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at h1
    constructor
    · intro h
      by_cases h12 : e = e₁ ∨ e = e₂
      · tauto
      · right; right; exact h1.mp ⟨h, h12⟩
    · rintro (rfl | rfl | rfl)
      · exact (mem_filter.mp (hv12_sub (by simp))).2
      · exact (mem_filter.mp (hv12_sub (by simp))).2
      · exact hev_inc
  by_cases heuv : eu = ev
  · -- Subcase 3a: Triple edge between u and v
    subst heuv
    have hhd3 : ∀ x, halfDeg M eu x = (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
      intro x; unfold halfDeg
      rcases heu_inc with h1 | h1 <;> rcases hev_inc with h2 | h2
      · exact absurd (h1.symm.trans h2) huv
      · simp [h1, h2]
      · simp [h1, h2, add_comm]
      · exact absurd (h1.symm.trans h2) huv
    let E' := {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu}
    let M' : MGraph V E' := ⟨fun e => M.src e.1, fun e => M.dst e.1⟩
    have hcard_3 : ({e₁, e₂, eu} : Finset E).card = 3 := by
      rw [card_insert_of_notMem (by simp [he12, heu_ne1.symm]), card_pair heu_ne2.symm]
    have hcard' : Fintype.card E' < Fintype.card E := by
      have h1 : (univ.filter (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu)).card =
          (univ \ ({e₁, e₂, eu} : Finset E)).card := by
        congr 1; ext e
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
      rw [Fintype.card_subtype, h1, card_sdiff_of_subset (subset_univ _), card_univ, hcard_3]
      have hge3 : 3 ≤ Fintype.card E := by
        rw [← hcard_3]; exact card_le_univ _
      omega
    have hsum_split : ∀ (f : E → ℕ),
        ∑ e : E, f e = (∑ e : E', f e.1) + f e₁ + f e₂ + f eu := by
      intro f
      have h1 : ∑ e : E', f e.1 = ∑ e ∈ univ \ ({e₁, e₂, eu} : Finset E), f e := by
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; simp [e.2.1, e.2.2.1, e.2.2.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at he
          exact ⟨⟨e, he.1, he.2.1, he.2.2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      have hadd := Finset.sum_sdiff (f := f) (subset_univ ({e₁, e₂, eu} : Finset E))
      rw [Finset.sum_insert (by simp [he12, heu_ne1.symm]),
        Finset.sum_pair heu_ne2.symm] at hadd
      omega
    have hdeg_uv : deg M' u = 0 ∧ deg M' v = 0 := by
      constructor
      · exact Finset.sum_eq_zero (fun e _ => by
          rw [halfDeg_eq_zero_iff]; constructor <;> intro h
          · rcases (hmem_u e.1).mp (Or.inl h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
          · rcases (hmem_u e.1).mp (Or.inr h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3])
      · exact Finset.sum_eq_zero (fun e _ => by
          rw [halfDeg_eq_zero_iff]; constructor <;> intro h
          · rcases (hmem_v e.1).mp (Or.inl h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
          · rcases (hmem_v e.1).mp (Or.inr h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3])
    have hdeg_other : ∀ x, x ≠ u → x ≠ v → deg M' x = deg M x := by
      intro x hxu hxv
      have hs := hsum_split (fun e => halfDeg M e x)
      rw [hhd1, hhd2, hhd3] at hs
      simp only [hxu.symm, hxv.symm, ↓reduceIte, add_zero] at hs
      change ∑ e : E', halfDeg M e.1 x = ∑ e : E, halfDeg M e x
      omega
    have hdeg' : ∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3 := by
      intro x
      by_cases hxu : x = u
      · subst hxu; left; exact hdeg_uv.1
      by_cases hxv : x = v
      · subst hxv; left; exact hdeg_uv.2
      · rw [hdeg_other x hxu hxv]; rcases hdeg x with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
    have h8' : (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 := by
      refine le_trans (card_le_card ?_) h8
      intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      by_cases hxu : x = u
      · subst hxu; omega
      by_cases hxv : x = v
      · subst hxv; omega
      · rwa [← hdeg_other x hxu hxv]
    have hnc' : NoCutOne M' := by
      intro S'
      set S := (S'.erase u).erase v
      have hcb : (cutEdges M' S').card = (cutEdges M S).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
          have hsu : M.src e.1 ≠ u := fun h => by
            rcases (hmem_u e.1).mp (Or.inl h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
          have hdu : M.dst e.1 ≠ u := fun h => by
            rcases (hmem_u e.1).mp (Or.inr h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
          have hsv : M.src e.1 ≠ v := fun h => by
            rcases (hmem_v e.1).mp (Or.inl h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
          have hdv : M.dst e.1 ≠ v := fun h => by
            rcases (hmem_v e.1).mp (Or.inr h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
          simpa only [S, mem_erase, hsu, hdu, hsv, hdv, ne_eq, not_false_eq_true, true_and] using he
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          simp only [cutEdges, mem_filter, mem_univ, true_and] at he
          have hne1 : e ≠ e₁ := by intro h; subst h; simp [S, u, v] at he
          have hne2 : e ≠ e₂ := by
            intro h; subst h
            rcases Sym2.eq_iff.mp hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [S, u, v, ← h1, ← h2] at he
          have hne3 : e ≠ eu := by
            intro h; subst h
            rcases heu_inc with h1 | h1 <;> rcases hev_inc with h2 | h2
            · exact absurd (h1.symm.trans h2) huv
            · simp [S, h1, h2] at he
            · simp [S, h1, h2] at he
            · exact absurd (h1.symm.trans h2) huv
          refine ⟨⟨e, hne1, hne2, hne3⟩, ?_, rfl⟩
          simp only [cutEdges, mem_filter, mem_univ, true_and, M']
          have hsu : M.src e ≠ u := fun h => by
            rcases (hmem_u e).mp (Or.inl h) with h1 | h2 | h3 <;> [exact hne1 h1; exact hne2 h2; exact hne3 h3]
          have hdu : M.dst e ≠ u := fun h => by
            rcases (hmem_u e).mp (Or.inr h) with h1 | h2 | h3 <;> [exact hne1 h1; exact hne2 h2; exact hne3 h3]
          have hsv : M.src e ≠ v := fun h => by
            rcases (hmem_v e).mp (Or.inl h) with h1 | h2 | h3 <;> [exact hne1 h1; exact hne2 h2; exact hne3 h3]
          have hdv : M.dst e ≠ v := fun h => by
            rcases (hmem_v e).mp (Or.inr h) with h1 | h2 | h3 <;> [exact hne1 h1; exact hne2 h2; exact hne3 h3]
          simpa only [S, mem_erase, hsu, hdu, hsv, hdv, ne_eq, not_false_eq_true, true_and] using he
      rw [hcb]; exact hnc S
    obtain ⟨c', hc'⟩ := ih E' M' hcard' hnc' hdeg' h8'
    let c : E → Fin 3 := fun e =>
      if h : e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu then c' ⟨e, h⟩
      else if e = e₁ then 0 else if e = e₂ then 1 else 2
    have hpred : ∀ (k : Fin 3), (k = 2 ∨ k = 0) →
        (∀ x, Even (incCount M' (fun e => c' e ≠ k) x)) →
        (∀ x, Even (incCount M (fun e => c e ≠ k) x)) := by
      intro k hk hck x
      unfold incCount
      rw [hsum_split (fun e => if c e ≠ k then halfDeg M e x else 0)]
      have hc1 : c e₁ = 0 := by simp [c]
      have hc2 : c e₂ = 1 := by simp [c, he12.symm]
      have hc3 : c eu = 2 := by simp [c, heu_ne1, heu_ne2]
      have hce : ∀ e : E', c e.1 = c' e := fun e => by simp [c, e.2]
      by_cases hxu : x = u
      · subst hxu
        have h0 : ∑ e : E', (if c e.1 ≠ k then halfDeg M e.1 u else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by
            have : halfDeg M e.1 u = 0 := by
              rw [halfDeg_eq_zero_iff]; constructor <;> intro h
              · rcases (hmem_u e.1).mp (Or.inl h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
              · rcases (hmem_u e.1).mp (Or.inr h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
            simp [this])
        rw [h0, zero_add, hc1, hc2, hc3, hhd1, hhd2, hhd3]
        simp only [↓reduceIte, huv.symm, add_zero]
        rcases hk with rfl | rfl <;> decide
      by_cases hxv : x = v
      · subst hxv
        have h0 : ∑ e : E', (if c e.1 ≠ k then halfDeg M e.1 v else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by
            have : halfDeg M e.1 v = 0 := by
              rw [halfDeg_eq_zero_iff]; constructor <;> intro h
              · rcases (hmem_v e.1).mp (Or.inl h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
              · rcases (hmem_v e.1).mp (Or.inr h) with h1 | h2 | h3 <;> [exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3]
            simp [this])
        rw [h0, zero_add, hc1, hc2, hc3, hhd1, hhd2, hhd3]
        simp only [↓reduceIte, huv, zero_add]
        rcases hk with rfl | rfl <;> decide
      · rw [hhd1, hhd2, hhd3]
        have hxun : u ≠ x := Ne.symm hxu
        have hxvn : v ≠ x := Ne.symm hxv
        simp only [hxun, hxvn, ↓reduceIte, add_zero, ite_self, hce]
        exact hck x
    exact ⟨c, hpred 2 (Or.inl rfl) hc'.1, hpred 0 (Or.inr rfl) hc'.2⟩
  · -- Subcase 3b: eu ≠ ev (genuine digon with outside neighbors a, b)
    set a := if M.src eu = u then M.dst eu else M.src eu
    set b := if M.src ev = v then M.dst ev else M.src ev
    have hau : a ≠ u := by
      dsimp only [a]; split_ifs with h
      · exact fun h2 => hnl eu (h.trans h2.symm)
      · rcases heu_inc with h1 | h1
        · exact absurd h1 h
        · exact fun h2 => hnl eu (h2.trans h1.symm)
    have hbv : b ≠ v := by
      dsimp only [b]; split_ifs with h
      · exact fun h2 => hnl ev (h.trans h2.symm)
      · rcases hev_inc with h1 | h1
        · exact absurd h1 h
        · exact fun h2 => hnl ev (h2.trans h1.symm)
    have hhd_eu : ∀ x, halfDeg M eu x = (if u = x then 1 else 0) + (if a = x then 1 else 0) := by
      intro x; unfold halfDeg; dsimp only [a]
      rcases heu_inc with h | h
      · simp [h]
      · by_cases hs : M.src eu = u
        · exact absurd (hs.trans h.symm) (hnl eu)
        · simp [h, hs, add_comm]
    have hhd_ev : ∀ x, halfDeg M ev x = (if v = x then 1 else 0) + (if b = x then 1 else 0) := by
      intro x; unfold halfDeg; dsimp only [b]
      rcases hev_inc with h | h
      · simp [h]
      · by_cases hs : M.src ev = v
        · exact absurd (hs.trans h.symm) (hnl ev)
        · simp [h, hs, add_comm]
    have hav : a ≠ v := by
      intro h
      have hv_eu : M.src eu = v ∨ M.dst eu = v := by
        have := hhd_eu v; rw [h, halfDeg_eq_if_of_ne M eu v (hnl eu)] at this
        by_contra h1; rw [if_neg h1] at this; simp [huv] at this
      rcases (hmem_v eu).mp hv_eu with h1 | h2 | h3
      · exact heu_ne1 h1
      · exact heu_ne2 h2
      · exact heuv h3
    have hbu : b ≠ u := by
      intro h
      have hu_ev : M.src ev = u ∨ M.dst ev = u := by
        have := hhd_ev u; rw [h, halfDeg_eq_if_of_ne M ev u (hnl ev)] at this
        by_contra h1; rw [if_neg h1] at this; simp [huv.symm] at this
      rcases (hmem_u ev).mp hu_ev with h1 | h2 | h3
      · exact hev_ne1 h1
      · exact hev_ne2 h2
      · exact heuv h3.symm
    have hab : a ≠ b := by
      intro heq
      set S : Finset V := {u, v, a}
      have hda3 : deg M a = 3 := by
        have hpos : 0 < deg M a := by
          calc 0 < halfDeg M eu a := by rw [hhd_eu]; simp
            _ ≤ deg M a :=
                Finset.single_le_sum (f := fun e => halfDeg M e a) (fun _ _ => Nat.zero_le _) (mem_univ eu)
        rcases hdeg a with h | h <;> omega
      have heq_f : ∀ e : E, ((if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0)) =
          halfDeg M e u + halfDeg M e v + halfDeg M e a := by
        intro e; unfold halfDeg
        simp only [S, mem_insert, mem_singleton]
        rw [ite_triple_eq (M.src e) u v a huv hav.symm hau,
          ite_triple_eq (M.dst e) u v a huv hav.symm hau]
        omega
      have hsumS : ∑ e : E, ((if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0)) = 9 := by
        simp_rw [heq_f, sum_add_distrib]
        change deg M u + deg M v + deg M a = 9
        omega
      set F4 : Finset E := {e₁, e₂, eu, ev}
      have hF4_sum : ∑ e ∈ F4, ((if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0)) = 8 := by
        have h1 : e₁ ∉ ({e₂, eu, ev} : Finset E) := by simp [he12, heu_ne1.symm, hev_ne1.symm]
        have h2 : e₂ ∉ ({eu, ev} : Finset E) := by simp [heu_ne2.symm, hev_ne2.symm]
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair heuv]
        rw [heq_f e₁, heq_f e₂, heq_f eu, heq_f ev, hhd1, hhd1, hhd1, hhd2, hhd2, hhd2, hhd_eu, hhd_eu, hhd_eu,
          hhd_ev, hhd_ev, hhd_ev, ← heq]
        simp [huv, huv.symm, hau, hau.symm, hav, hav.symm]
      have hrest : ∑ e ∈ univ \ F4, ((if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0)) = 1 := by
        have := Finset.sum_sdiff (f := fun e => (if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0))
          (subset_univ F4)
        omega
      have hex1 : ∃ e₀ ∈ univ \ F4, ((if M.src e₀ ∈ S then 1 else 0) + (if M.dst e₀ ∈ S then 1 else 0)) = 1 := by
        by_contra hno; push Not at hno
        have hz : ∀ e ∈ univ \ F4, ((if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0)) = 0 := by
          intro e he
          have hle := Finset.single_le_sum
            (f := fun e => (if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0))
            (fun _ _ => Nat.zero_le _) he
          have := hno e he; omega
        rw [Finset.sum_eq_zero hz] at hrest; omega
      obtain ⟨e₀, he₀, he₀1⟩ := hex1
      have hcutS : cutEdges M S = {e₀} := by
        ext e
        simp only [cutEdges, mem_filter, mem_univ, true_and, mem_singleton]
        have hiff : ((M.src e ∈ S) ≠ (M.dst e ∈ S)) ↔
            ((if M.src e ∈ S then 1 else 0) + (if M.dst e ∈ S then 1 else 0)) = 1 := by
          split_ifs <;> simp_all
        rw [hiff]
        constructor
        · intro h1
          have he_not : e ∉ F4 := by
            intro hm
            rw [heq_f e] at h1
            simp only [F4, mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · rw [hhd1, hhd1, hhd1] at h1; simp [huv, huv.symm, hau.symm, hav.symm] at h1
            · rw [hhd2, hhd2, hhd2] at h1; simp [huv, huv.symm, hau.symm, hav.symm] at h1
            · rw [hhd_eu, hhd_eu, hhd_eu] at h1; simp [huv, huv.symm, hau, hau.symm, hav, hav.symm] at h1
            · rw [hhd_ev, hhd_ev, hhd_ev, ← heq] at h1; simp [huv, huv.symm, hau, hau.symm, hav, hav.symm] at h1
          by_contra hne
          have hpair : {e, e₀} ⊆ univ \ F4 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_sdiff.mpr ⟨mem_univ _, he_not⟩
            · exact he₀
          have hle := Finset.sum_le_sum_of_subset
            (f := fun z => (if M.src z ∈ S then 1 else 0) + (if M.dst z ∈ S then 1 else 0)) hpair
          rw [Finset.sum_pair hne] at hle
          omega
        · rintro rfl; exact he₀1
      exact hnc S (by rw [hcutS, card_singleton])
    -- Now a ≠ b: replace {e₁, e₂, eu, ev} by one edge (a, b)
    set F4 : Finset E := {e₁, e₂, eu, ev}
    have hF4_card : F4.card = 4 := by
      rw [card_insert_of_notMem (by simp [he12, heu_ne1.symm, hev_ne1.symm]),
        card_insert_of_notMem (by simp [heu_ne2.symm, hev_ne2.symm]), card_pair heuv]
    let E' := {e : E // e ∉ F4} ⊕ Unit
    let M' : MGraph V E' :=
      ⟨fun e => match e with | Sum.inl x => M.src x.1 | Sum.inr () => a,
       fun e => match e with | Sum.inl x => M.dst x.1 | Sum.inr () => b⟩
    have hcard' : Fintype.card E' < Fintype.card E := by
      have h1 : (univ.filter (fun e : E => e ∉ F4)).card = (univ \ F4).card := by
        congr 1; ext e; simp
      simp only [E', Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype]
      rw [h1, card_sdiff_of_subset (subset_univ F4), card_univ, hF4_card]
      have hge4 : 4 ≤ Fintype.card E := by rw [← hF4_card]; exact card_le_univ F4
      omega
    have hsum_split : ∀ (f : E → ℕ),
        ∑ e : E, f e = (∑ e : {e : E // e ∉ F4}, f e.1) + f e₁ + f e₂ + f eu + f ev := by
      intro f
      have h1 : ∑ e : {e : E // e ∉ F4}, f e.1 = ∑ e ∈ univ \ F4, f e := by
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact mem_sdiff.mpr ⟨mem_univ _, e.2⟩
        · intro x _ y _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (mem_sdiff.mp he).2⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      have hadd := Finset.sum_sdiff (f := f) (subset_univ F4)
      rw [Finset.sum_insert (by simp [he12, heu_ne1.symm, hev_ne1.symm]),
        Finset.sum_insert (by simp [heu_ne2.symm, hev_ne2.symm]),
        Finset.sum_pair heuv] at hadd
      omega
    have hnot_uv : ∀ e : {e : E // e ∉ F4}, M.src e.1 ≠ u ∧ M.dst e.1 ≠ u ∧ M.src e.1 ≠ v ∧ M.dst e.1 ≠ v := by
      intro e
      have h1 : e.1 ≠ e₁ := fun h => e.2 (by simp [F4, h])
      have h2 : e.1 ≠ e₂ := fun h => e.2 (by simp [F4, h])
      have h3 : e.1 ≠ eu := fun h => e.2 (by simp [F4, h])
      have h4 : e.1 ≠ ev := fun h => e.2 (by simp [F4, h])
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; rcases (hmem_u e.1).mp (Or.inl h) with r | r | r <;> [exact h1 r; exact h2 r; exact h3 r]
      · intro h; rcases (hmem_u e.1).mp (Or.inr h) with r | r | r <;> [exact h1 r; exact h2 r; exact h3 r]
      · intro h; rcases (hmem_v e.1).mp (Or.inl h) with r | r | r <;> [exact h1 r; exact h2 r; exact h4 r]
      · intro h; rcases (hmem_v e.1).mp (Or.inr h) with r | r | r <;> [exact h1 r; exact h2 r; exact h4 r]
    have hdeg_uv : deg M' u = 0 ∧ deg M' v = 0 := by
      constructor
      · unfold deg M'; rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have h0 : ∑ e : {e : E // e ∉ F4}, halfDeg M e.1 u = 0 :=
          Finset.sum_eq_zero (fun e _ => by rw [halfDeg_eq_zero_iff]; exact ⟨(hnot_uv e).1, (hnot_uv e).2.1⟩)
        change ∑ e : {e : E // e ∉ F4}, halfDeg M e.1 u + ((if a = u then 1 else 0) + (if b = u then 1 else 0)) = 0
        rw [h0]; simp [hau, hbu]
      · unfold deg M'; rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
        have h0 : ∑ e : {e : E // e ∉ F4}, halfDeg M e.1 v = 0 :=
          Finset.sum_eq_zero (fun e _ => by rw [halfDeg_eq_zero_iff]; exact ⟨(hnot_uv e).2.2.1, (hnot_uv e).2.2.2⟩)
        change ∑ e : {e : E // e ∉ F4}, halfDeg M e.1 v + ((if a = v then 1 else 0) + (if b = v then 1 else 0)) = 0
        rw [h0]; simp [hav, hbv]
    have hdeg_other : ∀ x, x ≠ u → x ≠ v → deg M' x = deg M x := by
      intro x hxu hxv
      unfold deg
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), hsum_split (fun e => halfDeg M e x)]
      rw [hhd1, hhd2, hhd_eu, hhd_ev]
      simp only [hxu.symm, hxv.symm, ↓reduceIte, zero_add, add_zero, M', halfDeg]
      omega
    have hdeg' : ∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3 := by
      intro x
      by_cases hxu : x = u
      · subst hxu; left; exact hdeg_uv.1
      by_cases hxv : x = v
      · subst hxv; left; exact hdeg_uv.2
      · rw [hdeg_other x hxu hxv]; rcases hdeg x with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
    have h8' : (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 := by
      refine le_trans (card_le_card ?_) h8
      intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      by_cases hxu : x = u
      · subst hxu; omega
      by_cases hxv : x = v
      · subst hxv; omega
      · rwa [← hdeg_other x hxu hxv]
    have hnc' : NoCutOne M' := by
      intro S'
      set S : Finset V := if a ∈ S' then insert u (insert v S') else (S'.erase u).erase v
      have hmemS : ∀ x, x ≠ u → x ≠ v → (x ∈ S ↔ x ∈ S') := by
        intro x hxu hxv; dsimp only [S]; split_ifs <;> simp [hxu, hxv]
      have huS : u ∈ S ↔ a ∈ S' := by dsimp only [S]; split_ifs with h <;> simp [h, huv]
      have hvS : v ∈ S ↔ a ∈ S' := by dsimp only [S]; split_ifs with h <;> simp [h, huv.symm]
      have hnot1 : e₁ ∉ cutEdges M S := by
        simp only [cutEdges, mem_filter, mem_univ, true_and, not_not]
        exact propext (by rw [show M.src e₁ = u from rfl, show M.dst e₁ = v from rfl, huS, hvS])
      have hnot2 : e₂ ∉ cutEdges M S := by
        simp only [cutEdges, mem_filter, mem_univ, true_and, not_not]
        rcases Sym2.eq_iff.mp hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact propext (by rw [← h1, ← h2, huS, hvS])
        · exact propext (by rw [← h1, ← h2, huS, hvS])
      have hnoteu : eu ∉ cutEdges M S := by
        simp only [cutEdges, mem_filter, mem_univ, true_and, not_not]
        dsimp only [a] at huS hau hav
        rcases heu_inc with h | h
        · simp only [h, ↓reduceIte] at huS hau hav
          exact propext (by rw [h, huS, hmemS (M.dst eu) hau hav])
        · have hs : M.src eu ≠ u := fun h2 => hnl eu (h2.trans h.symm)
          simp only [hs, ↓reduceIte] at huS hau hav
          exact propext (by rw [h, huS, hmemS (M.src eu) hau hav])
      have hev_iff : ev ∈ cutEdges M S ↔ (Sum.inr () : E') ∈ cutEdges M' S' := by
        simp only [cutEdges, mem_filter, mem_univ, true_and, M']
        rcases hev_inc with h | h
        · have hbeq : b = M.dst ev := by simp [b, h]
          rw [h, hvS, hbeq, hmemS (M.dst ev) (hbeq ▸ hbu) (hbeq ▸ hbv)]
        · have hs : M.src ev ≠ v := fun h2 => hnl ev (h2.trans h.symm)
          have hbeq : b = M.src ev := by simp [b, hs]
          rw [h, hvS, hbeq, hmemS (M.src ev) (hbeq ▸ hbu) (hbeq ▸ hbv), ne_comm]
      have hcb : (cutEdges M' S').card = (cutEdges M S).card := by
        refine Finset.card_bij
          (fun e _ => match e with | Sum.inl x => x.1 | Sum.inr () => ev) ?_ ?_ ?_
        · intro e he
          rcases e with x | ⟨⟩
          · simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
            have hnu := hnot_uv x
            rwa [hmemS _ hnu.1 hnu.2.2.1, hmemS _ hnu.2.1 hnu.2.2.2]
          · exact hev_iff.mpr he
        · intro x _ y _ h
          rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
          · exact congrArg Sum.inl (Subtype.ext h)
          · exact absurd h (fun hh => x.2 (by simp [F4, hh]))
          · exact absurd h.symm (fun hh => y.2 (by simp [F4, hh]))
          · rfl
        · intro e he
          by_cases h1 : e = e₁
          · subst h1; exact absurd he hnot1
          by_cases h2 : e = e₂
          · subst h2; exact absurd he hnot2
          by_cases h3 : e = eu
          · subst h3; exact absurd he hnoteu
          by_cases h4 : e = ev
          · subst h4; exact ⟨Sum.inr (), hev_iff.mp he, rfl⟩
          · have hnf : e ∉ F4 := by simp [F4, h1, h2, h3, h4]
            refine ⟨Sum.inl ⟨e, hnf⟩, ?_, rfl⟩
            simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
            have hnu := hnot_uv ⟨e, hnf⟩
            rwa [← hmemS _ hnu.1 hnu.2.2.1, ← hmemS _ hnu.2.1 hnu.2.2.2]
      rw [hcb]; exact hnc S
    obtain ⟨c', hc'⟩ := ih E' M' hcard' hnc' hdeg' h8'
    set k0 := c' (Sum.inr ())
    let c : E → Fin 3 := fun e =>
      if h : e ∉ F4 then c' (Sum.inl ⟨e, h⟩)
      else if e = e₁ then k0 + 1
      else if e = e₂ then k0 + 2
      else k0
    have hc1 : c e₁ = k0 + 1 := by simp [c, F4]
    have hc2 : c e₂ = k0 + 2 := by simp [c, F4, he12.symm]
    have hceu : c eu = k0 := by simp [c, F4, heu_ne1, heu_ne2]
    have hcev : c ev = k0 := by simp [c, F4, hev_ne1, hev_ne2]
    have hce : ∀ e : {e : E // e ∉ F4}, c e.1 = c' (Sum.inl e) := fun e => by simp [c, e.2]
    have hpred : ∀ (t : Fin 3), (t = 2 ∨ t = 0) →
        (∀ x, Even (incCount M' (fun e => c' e ≠ t) x)) →
        (∀ x, Even (incCount M (fun e => c e ≠ t) x)) := by
      intro t ht hct x
      unfold incCount
      rw [hsum_split (fun e => if c e ≠ t then halfDeg M e x else 0)]
      by_cases hxu : x = u
      · subst hxu
        have h0 : ∑ e : {e : E // e ∉ F4}, (if c e.1 ≠ t then halfDeg M e.1 u else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by
            have : halfDeg M e.1 u = 0 := by
              rw [halfDeg_eq_zero_iff]; exact ⟨(hnot_uv e).1, (hnot_uv e).2.1⟩
            simp [this])
        rw [h0, zero_add, hc1, hc2, hceu, hcev, hhd1, hhd2, hhd_eu, hhd_ev]
        simp only [↓reduceIte, huv.symm, hau, hbu, add_zero, zero_add, ite_self]
        rcases ht with rfl | rfl
        · have h2 := fin3_inc_ne2 k0; exact ⟨1, by omega⟩
        · have h2 := fin3_inc_ne0 k0; exact ⟨1, by omega⟩
      by_cases hxv : x = v
      · subst hxv
        have h0 : ∑ e : {e : E // e ∉ F4}, (if c e.1 ≠ t then halfDeg M e.1 v else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by
            have : halfDeg M e.1 v = 0 := by
              rw [halfDeg_eq_zero_iff]; exact ⟨(hnot_uv e).2.2.1, (hnot_uv e).2.2.2⟩
            simp [this])
        rw [h0, zero_add, hc1, hc2, hceu, hcev, hhd1, hhd2, hhd_eu, hhd_ev]
        simp only [↓reduceIte, huv, hav, hbv, add_zero, zero_add, ite_self]
        rcases ht with rfl | rfl
        · have h2 := fin3_inc_ne2 k0; exact ⟨1, by omega⟩
        · have h2 := fin3_inc_ne0 k0; exact ⟨1, by omega⟩
      · have heq : (∑ e : {e : E // e ∉ F4}, if c e.1 ≠ t then halfDeg M e.1 x else 0) +
            (if c e₁ ≠ t then halfDeg M e₁ x else 0) +
            (if c e₂ ≠ t then halfDeg M e₂ x else 0) +
            (if c eu ≠ t then halfDeg M eu x else 0) +
            (if c ev ≠ t then halfDeg M ev x else 0) =
            incCount M' (fun e => c' e ≠ t) x := by
          unfold incCount
          rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
          have hxun : u ≠ x := Ne.symm hxu
          have hxvn : v ≠ x := Ne.symm hxv
          have hce' : (∑ e : {e : E // e ∉ F4}, if c e.1 ≠ t then halfDeg M e.1 x else 0) =
              ∑ e : {e : E // e ∉ F4}, if c' (Sum.inl e) ≠ t then halfDeg M' (Sum.inl e) x else 0 := by
            apply sum_congr rfl; intro e _; rw [hce e]; rfl
          rw [hce', hc1, hc2, hceu, hcev, hhd1, hhd2, hhd_eu, hhd_ev]
          simp only [hxun, hxvn, ↓reduceIte, add_zero, zero_add, ite_self]
          change _ + _ + _ = _ + (if k0 ≠ t then (if a = x then 1 else 0) + (if b = x then 1 else 0) else 0)
          by_cases hkt : k0 ≠ t <;> simp [hkt] <;> omega
        rw [heq]; exact hct x
    exact ⟨c, hpred 2 (Or.inl rfl) hc'.1, hpred 0 (Or.inr rfl) hc'.2⟩

/-!  Reduction step 4: Triangle contraction -/

private lemma step_triangle {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hnc : NoCutOne M) (hnl : ∀ e, M.src e ≠ M.dst e)
    (hnp : ∀ e₁ e₂ : E, s(M.src e₁, M.dst e₁) = s(M.src e₂, M.dst e₂) → e₁ = e₂)
    (hdeg : ∀ x, deg M x = 0 ∨ deg M x = 3)
    (h8 : (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (eab ebc eca : E)
    (heab : s(M.src eab, M.dst eab) = s(a, b))
    (hebc : s(M.src ebc, M.dst ebc) = s(b, c))
    (heca : s(M.src eca, M.dst eca) = s(c, a))
    (ih : ∀ (E' : Type) [Fintype E'] [DecidableEq E'] (M' : MGraph V E'),
      Fintype.card E' < Fintype.card E → NoCutOne M' →
      (∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3) →
      (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 →
      ∃ col : E' → Fin 3, IsFourFlow M' col) :
    ∃ col : E → Fin 3, IsFourFlow M col := by
  have hhd_ab : ∀ x, halfDeg M eab x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
    intro x; unfold halfDeg
    rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
  have hhd_bc : ∀ x, halfDeg M ebc x = (if b = x then 1 else 0) + (if c = x then 1 else 0) := by
    intro x; unfold halfDeg
    rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
  have hhd_ca : ∀ x, halfDeg M eca x = (if c = x then 1 else 0) + (if a = x then 1 else 0) := by
    intro x; unfold halfDeg
    rcases Sym2.eq_iff.mp heca with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
  have hne_ab_bc : eab ≠ ebc := by
    intro h; subst h; rw [heab] at hebc
    rcases Sym2.eq_iff.mp hebc with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hab h1
    · exact hca h1.symm
  have hne_bc_ca : ebc ≠ eca := by
    intro h; subst h; rw [hebc] at heca
    rcases Sym2.eq_iff.mp heca with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hbc h1
    · exact hab h1.symm
  have hne_ca_ab : eca ≠ eab := by
    intro h; subst h; rw [heca] at heab
    rcases Sym2.eq_iff.mp heab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hca h1
    · exact hbc h1.symm
  have hda3 : deg M a = 3 := by
    have hpos : 0 < deg M a := by
      calc 0 < halfDeg M eab a := by rw [hhd_ab]; simp
        _ ≤ deg M a := Finset.single_le_sum (f := fun e => halfDeg M e a) (fun _ _ => Nat.zero_le _) (mem_univ eab)
    rcases hdeg a with h | h <;> omega
  have hdb3 : deg M b = 3 := by
    have hpos : 0 < deg M b := by
      calc 0 < halfDeg M eab b := by rw [hhd_ab]; simp
        _ ≤ deg M b := Finset.single_le_sum (f := fun e => halfDeg M e b) (fun _ _ => Nat.zero_le _) (mem_univ eab)
    rcases hdeg b with h | h <;> omega
  have hdc3 : deg M c = 3 := by
    have hpos : 0 < deg M c := by
      calc 0 < halfDeg M ebc c := by rw [hhd_bc]; simp
        _ ≤ deg M c := Finset.single_le_sum (f := fun e => halfDeg M e c) (fun _ _ => Nat.zero_le _) (mem_univ ebc)
    rcases hdeg c with h | h <;> omega
  -- Find the unique outside edges ea, eb, ec
  have get_third : ∀ (x : V) (e₁ e₂ : E), deg M x = 3 → e₁ ≠ e₂ →
      halfDeg M e₁ x = 1 → halfDeg M e₂ x = 1 →
      ∃ e₃ : E, e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧ halfDeg M e₃ x = 1 ∧
        ∀ e : E, halfDeg M e x = 1 ↔ e = e₁ ∨ e = e₂ ∨ e = e₃ := by
    intro x e₁ e₂ hdx h12 hh1 hh2
    have hcard3 : (univ.filter (fun e : E => M.src e = x ∨ M.dst e = x)).card = 3 := by
      rw [← deg_eq_card_inc_of_loopless M hnl x]; exact hdx
    have hsub : ({e₁, e₂} : Finset E) ⊆ univ.filter (fun e : E => M.src e = x ∨ M.dst e = x) := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      simp only [mem_filter, mem_univ, true_and]
      rcases he with rfl | rfl
      · exact (halfDeg_pos_iff M e x).mp (by omega)
      · exact (halfDeg_pos_iff M e x).mp (by omega)
    have hdiff : ((univ.filter (fun e : E => M.src e = x ∨ M.dst e = x)) \ {e₁, e₂}).card = 1 := by
      rw [card_sdiff_of_subset hsub, hcard3, card_pair h12]
    obtain ⟨e₃, he₃⟩ := Finset.card_eq_one.mp hdiff
    have hm : e₃ ∈ (univ.filter (fun e : E => M.src e = x ∨ M.dst e = x)) \ {e₁, e₂} := by
      rw [he₃]; exact mem_singleton_self _
    have hne1 : e₃ ≠ e₁ := fun h => (mem_sdiff.mp hm).2 (by simp [h])
    have hne2 : e₃ ≠ e₂ := fun h => (mem_sdiff.mp hm).2 (by simp [h])
    have hh3 : halfDeg M e₃ x = 1 := by
      rw [halfDeg_eq_if_of_ne M e₃ x (hnl e₃)]
      simp [(mem_filter.mp (mem_sdiff.mp hm).1).2]
    refine ⟨e₃, hne1, hne2, hh3, fun e => ?_⟩
    have h1 := Finset.ext_iff.mp he₃ e
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at h1
    constructor
    · intro h
      have hinc : M.src e = x ∨ M.dst e = x := (halfDeg_pos_iff M e x).mp (by omega)
      by_cases h12' : e = e₁ ∨ e = e₂
      · tauto
      · right; right; exact h1.mp ⟨hinc, h12'⟩
    · rintro (rfl | rfl | rfl)
      · exact hh1
      · exact hh2
      · exact hh3
  obtain ⟨ea, hea1, hea2, hha, hma⟩ := get_third a eab eca hda3 hne_ca_ab.symm
    (by rw [hhd_ab]; simp [hab.symm]) (by rw [hhd_ca]; simp [hca])
  obtain ⟨eb, heb1, heb2, hhb, hmb⟩ := get_third b eab ebc hdb3 hne_ab_bc
    (by rw [hhd_ab]; simp [hab]) (by rw [hhd_bc]; simp [hbc.symm])
  obtain ⟨ec, hec1, hec2, hhc, hmc⟩ := get_third c ebc eca hdc3 hne_bc_ca
    (by rw [hhd_bc]; simp [hbc]) (by rw [hhd_ca]; simp [hca.symm])
  -- Check ea, eb, ec are outside {eab, ebc, eca} and pairwise distinct
  have hea_ne_bc : ea ≠ ebc := by
    intro h; subst h; rw [hhd_bc] at hha; simp [hab.symm, hca] at hha
  have heb_ne_ca : eb ≠ eca := by
    intro h; subst h; rw [hhd_ca] at hhb; simp [hbc.symm, hab] at hhb
  have hec_ne_ab : ec ≠ eab := by
    intro h; subst h; rw [hhd_ab] at hhc; simp [hca.symm, hbc] at hhc
  have hea_b : halfDeg M ea b = 0 := by
    by_contra h
    have h1 : halfDeg M ea b = 1 := by have := halfDeg_le_one_of_ne M ea b (hnl ea); omega
    have hpa : s(M.src ea, M.dst ea) = s(a, b) := by
      have ha' := (halfDeg_pos_iff M ea a).mp (by omega)
      have hb' := (halfDeg_pos_iff M ea b).mp (by omega)
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact absurd (h1.symm.trans h2) hab
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact absurd (h1.symm.trans h2) hab
    exact hea1 (hnp ea eab (hpa.trans heab.symm))
  have hea_c : halfDeg M ea c = 0 := by
    by_contra h
    have h1 : halfDeg M ea c = 1 := by have := halfDeg_le_one_of_ne M ea c (hnl ea); omega
    have hpa : s(M.src ea, M.dst ea) = s(c, a) := by
      have ha' := (halfDeg_pos_iff M ea a).mp (by omega)
      have hc' := (halfDeg_pos_iff M ea c).mp (by omega)
      rcases ha' with h1 | h1 <;> rcases hc' with h2 | h2
      · exact absurd (h2.symm.trans h1) hca
      · rw [h1, h2, Sym2.eq_swap]
      · rw [h1, h2]
      · exact absurd (h2.symm.trans h1) hca
    exact hea2 (hnp ea eca (hpa.trans heca.symm))
  have heb_a : halfDeg M eb a = 0 := by
    by_contra h
    have h1 : halfDeg M eb a = 1 := by have := halfDeg_le_one_of_ne M eb a (hnl eb); omega
    rcases (hma eb).mp h1 with rfl | rfl | rfl
    · exact heb1 rfl
    · exact heb_ne_ca rfl
    · omega
  have heb_c : halfDeg M eb c = 0 := by
    by_contra h
    have h1 : halfDeg M eb c = 1 := by have := halfDeg_le_one_of_ne M eb c (hnl eb); omega
    have hpb : s(M.src eb, M.dst eb) = s(b, c) := by
      have hb' := (halfDeg_pos_iff M eb b).mp (by omega)
      have hc' := (halfDeg_pos_iff M eb c).mp (by omega)
      rcases hb' with h1 | h1 <;> rcases hc' with h2 | h2
      · exact absurd (h1.symm.trans h2) hbc
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact absurd (h1.symm.trans h2) hbc
    exact heb2 (hnp eb ebc (hpb.trans hebc.symm))
  have hec_a : halfDeg M ec a = 0 := by
    by_contra h
    have h1 : halfDeg M ec a = 1 := by have := halfDeg_le_one_of_ne M ec a (hnl ec); omega
    rcases (hma ec).mp h1 with rfl | rfl | rfl
    · exact hec_ne_ab rfl
    · exact hec2 rfl
    · omega
  have hec_b : halfDeg M ec b = 0 := by
    by_contra h
    have h1 : halfDeg M ec b = 1 := by have := halfDeg_le_one_of_ne M ec b (hnl ec); omega
    rcases (hmb ec).mp h1 with rfl | rfl | rfl
    · exact hec_ne_ab rfl
    · exact hec1 rfl
    · omega
  have hne_ea_eb : ea ≠ eb := fun h => by subst h; omega
  have hne_eb_ec : eb ≠ ec := fun h => by subst h; omega
  have hne_ec_ea : ec ≠ ea := fun h => by subst h; omega
  -- Contract {a, b, c} to a via redir
  set F3 : Finset E := {eab, ebc, eca}
  have hF3_card : F3.card = 3 := by
    rw [card_insert_of_notMem (by simp [hne_ab_bc, hne_ca_ab.symm]), card_pair hne_bc_ca]
  let redir : V → V := fun x => if x = b ∨ x = c then a else x
  let E' := {e : E // e ∉ F3}
  let M' : MGraph V E' := ⟨fun e => redir (M.src e.1), fun e => redir (M.dst e.1)⟩
  have hcard' : Fintype.card E' < Fintype.card E := by
    have h1 : (univ.filter (fun e : E => e ∉ F3)).card = (univ \ F3).card := by
      congr 1; ext e; simp
    rw [Fintype.card_subtype, h1, card_sdiff_of_subset (subset_univ F3), card_univ, hF3_card]
    have hge3 : 3 ≤ Fintype.card E := by rw [← hF3_card]; exact card_le_univ F3
    omega
  have hsum_split : ∀ (f : E → ℕ),
      ∑ e : E, f e = (∑ e : E', f e.1) + f eab + f ebc + f eca := by
    intro f
    have h1 : ∑ e : E', f e.1 = ∑ e ∈ univ \ F3, f e := by
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact mem_sdiff.mpr ⟨mem_univ _, e.2⟩
      · intro x _ y _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (mem_sdiff.mp he).2⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [h1]
    have hadd := Finset.sum_sdiff (f := f) (subset_univ F3)
    rw [Finset.sum_insert (by simp [hne_ab_bc, hne_ca_ab.symm]),
      Finset.sum_pair hne_bc_ca] at hadd
    omega
  have hhd'_a : ∀ e : E', halfDeg M' e a = halfDeg M e.1 a + halfDeg M e.1 b + halfDeg M e.1 c := by
    intro e; unfold halfDeg M'
    have hred : ∀ z : V, (redir z = a) ↔ (z = a ∨ z = b ∨ z = c) := by
      intro z; dsimp only [redir]; split_ifs with h <;> tauto
    simp_rw [hred]
    rw [ite_triple_eq (M.src e.1) a b c hab hbc hca, ite_triple_eq (M.dst e.1) a b c hab hbc hca]
    omega
  have hdeg'_b : deg M' b = 0 := by
    have hnb : ∀ z : V, redir z ≠ b := fun z => by
      dsimp only [redir]; split_ifs with h
      · exact hab
      · intro hb; exact h (Or.inl hb)
    exact Finset.sum_eq_zero (fun e _ => by simp [halfDeg, M', hnb])
  have hdeg'_c : deg M' c = 0 := by
    have hnc_v : ∀ z : V, redir z ≠ c := fun z => by
      dsimp only [redir]; split_ifs with h
      · exact hca.symm
      · intro hc; exact h (Or.inr hc)
    exact Finset.sum_eq_zero (fun e _ => by simp [halfDeg, M', hnc_v])
  have hdeg'_a : deg M' a = 3 := by
    unfold deg
    simp_rw [hhd'_a]
    have hs := hsum_split (fun e => halfDeg M e a + halfDeg M e b + halfDeg M e c)
    rw [sum_add_distrib, sum_add_distrib] at hs
    rw [hhd_ab, hhd_ab, hhd_ab, hhd_bc, hhd_bc, hhd_bc, hhd_ca, hhd_ca, hhd_ca] at hs
    simp only [↓reduceIte, hab, hab.symm, hbc, hbc.symm, hca, hca.symm, add_zero, zero_add] at hs
    change deg M a + deg M b + deg M c = _ at hs
    omega
  have hhd'_other : ∀ x, x ≠ a → x ≠ b → x ≠ c → ∀ e : E', halfDeg M' e x = halfDeg M e.1 x := by
    intro x hxa hxb hxc e
    have hrx : ∀ z : V, (redir z = x) ↔ (z = x) := fun z => by
      dsimp only [redir]
      by_cases h : z = b ∨ z = c
      · rw [if_pos h]; constructor
        · intro ha; exact absurd ha.symm hxa
        · intro hz; rcases h with rfl | rfl <;> [exact absurd hz.symm hxb; exact absurd hz.symm hxc]
      · rw [if_neg h]
    unfold halfDeg M'
    simp only [hrx]
  have hdeg'_other : ∀ x, x ≠ a → x ≠ b → x ≠ c → deg M' x = deg M x := by
    intro x hxa hxb hxc
    unfold deg
    simp_rw [hhd'_other x hxa hxb hxc]
    have hs := hsum_split (fun e => halfDeg M e x)
    rw [hhd_ab, hhd_bc, hhd_ca] at hs
    simp only [hxa.symm, hxb.symm, hxc.symm, ↓reduceIte, add_zero] at hs
    omega
  have hdeg' : ∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3 := by
    intro x
    by_cases hxa : x = a
    · subst hxa; right; right; exact hdeg'_a
    by_cases hxb : x = b
    · subst hxb; left; exact hdeg'_b
    by_cases hxc : x = c
    · subst hxc; left; exact hdeg'_c
    · rw [hdeg'_other x hxa hxb hxc]; rcases hdeg x with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
  have h8' : (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 := by
    refine le_trans (card_le_card ?_) h8
    intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; exact hda3
    by_cases hxb : x = b
    · subst hxb; omega
    by_cases hxc : x = c
    · subst hxc; omega
    · rwa [← hdeg'_other x hxa hxb hxc]
  have hnc' : NoCutOne M' := by
    intro S'
    set S : Finset V := if a ∈ S' then insert b (insert c S') else (S'.erase b).erase c
    have hiff : ∀ x, x ∈ S ↔ redir x ∈ S' := by
      intro x; dsimp only [S, redir]
      by_cases hxb : x = b
      · subst x; by_cases haS : a ∈ S' <;> simp [haS, hbc]
      by_cases hxc : x = c
      · subst x; by_cases haS : a ∈ S' <;> simp [haS, hbc.symm]
      · simp only [hxb, hxc, or_self, ↓reduceIte]
        split_ifs <;> simp [hxb, hxc]
    have hnotF3 : ∀ e ∈ F3, e ∉ cutEdges M S := by
      intro e he
      simp only [cutEdges, mem_filter, mem_univ, true_and, not_not]
      rw [hiff, hiff]
      simp only [F3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, redir]
      · rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, redir]
      · rcases Sym2.eq_iff.mp heca with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, redir]
    have hcb : (cutEdges M' S').card = (cutEdges M S).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
        rwa [hiff, hiff]
      · intro x _ y _ h; exact Subtype.ext h
      · intro e he
        have hnf : e ∉ F3 := fun hm => hnotF3 e hm he
        refine ⟨⟨e, hnf⟩, ?_, rfl⟩
        simp only [cutEdges, mem_filter, mem_univ, true_and, M'] at he ⊢
        rwa [← hiff, ← hiff]
    rw [hcb]; exact hnc S
  obtain ⟨c', hc'⟩ := ih E' M' hcard' hnc' hdeg' h8'
  have hea_nf : ea ∉ F3 := by simp [F3, hea1, hea_ne_bc, hea2]
  have heb_nf : eb ∉ F3 := by simp [F3, heb1, heb2, heb_ne_ca]
  have hec_nf : ec ∉ F3 := by simp [F3, hec_ne_ab, hec1, hec2]
  set ea' : E' := ⟨ea, hea_nf⟩
  set eb' : E' := ⟨eb, heb_nf⟩
  set ec' : E' := ⟨ec, hec_nf⟩
  have hca' : ∀ (t : Fin 3),
      incCount M' (fun e => c' e ≠ t) a =
        (if c' ea' ≠ t then 1 else 0) + (if c' eb' ≠ t then 1 else 0) + (if c' ec' ≠ t then 1 else 0) := by
    intro t
    unfold incCount
    have hzero : ∀ e : E', e ∉ ({ea', eb', ec'} : Finset E') → halfDeg M' e a = 0 := by
      intro e he
      rw [hhd'_a]
      simp only [mem_insert, mem_singleton, not_or] at he
      have hne_a : e.1 ≠ ea := fun h => he.1 (Subtype.ext h)
      have hne_b : e.1 ≠ eb := fun h => he.2.1 (Subtype.ext h)
      have hne_c : e.1 ≠ ec := fun h => he.2.2 (Subtype.ext h)
      have hnf1 : e.1 ≠ eab := fun h => e.2 (by simp [F3, h])
      have hnf2 : e.1 ≠ ebc := fun h => e.2 (by simp [F3, h])
      have hnf3 : e.1 ≠ eca := fun h => e.2 (by simp [F3, h])
      have za : halfDeg M e.1 a = 0 := by
        by_contra hz
        have h1 : halfDeg M e.1 a = 1 := by have := halfDeg_le_one_of_ne M e.1 a (hnl e.1); omega
        rcases (hma e.1).mp h1 with r | r | r <;> [exact hnf1 r; exact hnf3 r; exact hne_a r]
      have zb : halfDeg M e.1 b = 0 := by
        by_contra hz
        have h1 : halfDeg M e.1 b = 1 := by have := halfDeg_le_one_of_ne M e.1 b (hnl e.1); omega
        rcases (hmb e.1).mp h1 with r | r | r <;> [exact hnf1 r; exact hnf2 r; exact hne_b r]
      have zc : halfDeg M e.1 c = 0 := by
        by_contra hz
        have h1 : halfDeg M e.1 c = 1 := by have := halfDeg_le_one_of_ne M e.1 c (hnl e.1); omega
        rcases (hmc e.1).mp h1 with r | r | r <;> [exact hnf2 r; exact hnf3 r; exact hne_c r]
      omega
    rw [← Finset.sum_subset (subset_univ ({ea', eb', ec'} : Finset E'))
      (fun e _ he => by simp [hzero e he])]
    have h12 : ea' ≠ eb' := fun h => hne_ea_eb (congrArg Subtype.val h)
    have h23 : eb' ≠ ec' := fun h => hne_eb_ec (congrArg Subtype.val h)
    have h31 : ec' ≠ ea' := fun h => hne_ec_ea (congrArg Subtype.val h)
    rw [Finset.sum_insert (by simp [h12, h31.symm]), Finset.sum_pair h23]
    have ha1 : halfDeg M' ea' a = 1 := by rw [hhd'_a]; dsimp only [ea']; omega
    have hb1 : halfDeg M' eb' a = 1 := by rw [hhd'_a]; dsimp only [eb']; omega
    have hc1 : halfDeg M' ec' a = 1 := by rw [hhd'_a]; dsimp only [ec']; omega
    rw [ha1, hb1, hc1]; dsimp only; omega
  let col : E → Fin 3 := fun e =>
    if h : e ∉ F3 then c' ⟨e, h⟩
    else if e = ebc then c' ea'
    else if e = eca then c' eb'
    else c' ec'
  have hcol_e : ∀ e : E', col e.1 = c' e := fun e => by simp [col, e.2]
  have hcol_ea : col ea = c' ea' := hcol_e ea'
  have hcol_eb : col eb = c' eb' := hcol_e eb'
  have hcol_ec : col ec = c' ec' := hcol_e ec'
  have hcol_bc : col ebc = c' ea' := by simp [col, F3]
  have hcol_ca : col eca = c' eb' := by simp [col, F3, hne_bc_ca.symm]
  have hcol_ab : col eab = c' ec' := by simp [col, F3, hne_ab_bc, hne_ca_ab.symm]
  have hpred : ∀ (t : Fin 3),
      (∀ x, Even (incCount M' (fun e => c' e ≠ t) x)) →
      (∀ x, Even (incCount M (fun e => col e ≠ t) x)) := by
    intro t hct x
    by_cases hxa : x = a
    · subst x
      have heq : incCount M (fun e => col e ≠ t) a = incCount M' (fun e => c' e ≠ t) a := by
        rw [hca' t]
        unfold incCount
        have hzero : ∀ e : E, e ∉ ({eab, eca, ea} : Finset E) → halfDeg M e a = 0 := by
          intro e he; by_contra hz
          have h1 : halfDeg M e a = 1 := by have := halfDeg_le_one_of_ne M e a (hnl e); omega
          rcases (hma e).mp h1 with rfl | rfl | rfl <;> simp at he
        rw [← Finset.sum_subset (subset_univ ({eab, eca, ea} : Finset E))
          (fun e _ he => by simp [hzero e he])]
        rw [Finset.sum_insert (by simp [hne_ca_ab.symm, hea1.symm]), Finset.sum_pair hea2.symm]
        simp only [hcol_ab, hcol_ca, hcol_ea, hhd_ab, hhd_ca, hha,
          ↓reduceIte, hab.symm, hca, add_zero, zero_add]
        omega
      rw [heq]; exact hct a
    by_cases hxb : x = b
    · subst x
      have heq : incCount M (fun e => col e ≠ t) b = incCount M' (fun e => c' e ≠ t) a := by
        rw [hca' t]
        unfold incCount
        have hzero : ∀ e : E, e ∉ ({eab, ebc, eb} : Finset E) → halfDeg M e b = 0 := by
          intro e he; by_contra hz
          have h1 : halfDeg M e b = 1 := by have := halfDeg_le_one_of_ne M e b (hnl e); omega
          rcases (hmb e).mp h1 with rfl | rfl | rfl <;> simp at he
        rw [← Finset.sum_subset (subset_univ ({eab, ebc, eb} : Finset E))
          (fun e _ he => by simp [hzero e he])]
        rw [Finset.sum_insert (by simp [hne_ab_bc, heb1.symm]), Finset.sum_pair heb2.symm]
        simp only [hcol_ab, hcol_bc, hcol_eb, hhd_ab, hhd_bc, hhb,
          ↓reduceIte, hab, hbc.symm, add_zero, zero_add]
        omega
      rw [heq]; exact hct a
    by_cases hxc : x = c
    · subst x
      have heq : incCount M (fun e => col e ≠ t) c = incCount M' (fun e => c' e ≠ t) a := by
        rw [hca' t]
        unfold incCount
        have hzero : ∀ e : E, e ∉ ({ebc, eca, ec} : Finset E) → halfDeg M e c = 0 := by
          intro e he; by_contra hz
          have h1 : halfDeg M e c = 1 := by have := halfDeg_le_one_of_ne M e c (hnl e); omega
          rcases (hmc e).mp h1 with rfl | rfl | rfl <;> simp at he
        rw [← Finset.sum_subset (subset_univ ({ebc, eca, ec} : Finset E))
          (fun e _ he => by simp [hzero e he])]
        rw [Finset.sum_insert (by simp [hne_bc_ca, hec1.symm]), Finset.sum_pair hec2.symm]
        simp only [hcol_bc, hcol_ca, hcol_ec, hhd_bc, hhd_ca, hhc,
          ↓reduceIte, hbc, hca.symm, add_zero, zero_add]
        omega
      rw [heq]; exact hct a
    · have heq : incCount M (fun e => col e ≠ t) x = incCount M' (fun e => c' e ≠ t) x := by
        unfold incCount
        rw [hsum_split (fun e => if col e ≠ t then halfDeg M e x else 0)]
        rw [hhd_ab, hhd_bc, hhd_ca]
        have hxan : a ≠ x := Ne.symm hxa
        have hxbn : b ≠ x := Ne.symm hxb
        have hxcn : c ≠ x := Ne.symm hxc
        simp only [hxan, hxbn, hxcn, ↓reduceIte, add_zero, ite_self, hcol_e]
        simp_rw [hhd'_other x hxa hxb hxc]
      rw [heq]; exact hct x
  exact ⟨col, hpred 2 hc'.1, hpred 0 hc'.2⟩

/-!  Base case: Simple, triangle-free, 3-regular on `V₃` with `|V₃| ≤ 8` -/

private lemma find_pair4_idx {a b : Fin 8} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b) :
    ∃ i : Fin 6, (pair4 i).1 = a ∧ (pair4 i).2 = b ∨ (pair4 i).1 = b ∧ (pair4 i).2 = a := by
  fin_cases a <;> fin_cases b <;> simp_all [pair4] <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
            exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩

set_option maxHeartbeats 800000 in
private lemma step_base {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hnl : ∀ e, M.src e ≠ M.dst e)
    (hnp : ∀ e₁ e₂ : E, s(M.src e₁, M.dst e₁) = s(M.src e₂, M.dst e₂) → e₁ = e₂)
    (htf : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
      (∃ e : E, s(M.src e, M.dst e) = s(a, b)) →
      (∃ e : E, s(M.src e, M.dst e) = s(b, c)) →
      ¬ ∃ e : E, s(M.src e, M.dst e) = s(c, a))
    (hdeg : ∀ x, deg M x = 0 ∨ deg M x = 3)
    (h8 : (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8) :
    ∃ c : E → Fin 3, IsFourFlow M c := by
  set V3 := Finset.univ.filter (fun x : V => deg M x = 3)
  by_cases hV3_empty : V3 = ∅
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x
      have hx0 : deg M x = 0 := by
        rcases hdeg x with h | h
        · exact h
        · exfalso; have : x ∈ V3 := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hV3_empty] at this; exact notMem_empty x this
      have hle : incCount M (fun _ => (0 : Fin 3) ≠ 2) x ≤ deg M x :=
        Finset.sum_le_sum (fun e _ => by split_ifs <;> omega)
      have : incCount M (fun _ => (0 : Fin 3) ≠ 2) x = 0 := by omega
      rw [this]; exact Even.zero
    · intro x; simp [incCount]
  -- Define adjacency relation for simple graph M
  let adj : V → V → Prop := fun x y => ∃ e : E, s(M.src e, M.dst e) = s(x, y)
  have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩
  have hadj_ne : ∀ x y, adj x y → x ≠ y := by
    intro x y ⟨e, he⟩ hxy; subst hxy
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hnl e (h1.trans h2.symm)
  have hadj_V3 : ∀ x y, adj x y → x ∈ V3 := by
    intro x y ⟨e, he⟩
    have hpos : 0 < deg M x := by
      have hh : 0 < halfDeg M e x := by
        rw [halfDeg_pos_iff]
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      exact lt_of_lt_of_le hh
        (Finset.single_le_sum (f := fun e => halfDeg M e x) (fun _ _ => Nat.zero_le _) (mem_univ e))
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rcases hdeg x with h | h <;> omega
  have hnbr_card : ∀ x ∈ V3, (V3.filter (fun y => adj x y)).card = 3 := by
    intro x hx
    have hdx : deg M x = 3 := (mem_filter.mp hx).2
    rw [deg_eq_card_inc_of_loopless M hnl x] at hdx
    rw [← hdx]
    symm
    refine Finset.card_bij (fun e _ => if M.src e = x then M.dst e else M.src e) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      have hadj : adj x (if M.src e = x then M.dst e else M.src e) := by
        refine ⟨e, ?_⟩
        rcases he with h | h
        · simp [h]
        · by_cases hs : M.src e = x
          · exact absurd (hs.trans h.symm) (hnl e)
          · simp [h, hs, Sym2.eq_swap]
      exact ⟨hadj_V3 _ x (hadj_symm _ _ hadj), hadj⟩
    · intro e₁ h₁ e₂ h₂ h
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      have hs1 : s(M.src e₁, M.dst e₁) = s(x, if M.src e₁ = x then M.dst e₁ else M.src e₁) := by
        rcases h₁ with h1 | h1
        · simp [h1]
        · by_cases hs : M.src e₁ = x
          · exact absurd (hs.trans h1.symm) (hnl e₁)
          · simp [h1, hs, Sym2.eq_swap]
      have hs2 : s(M.src e₂, M.dst e₂) = s(x, if M.src e₂ = x then M.dst e₂ else M.src e₂) := by
        rcases h₂ with h2 | h2
        · simp [h2]
        · by_cases hs : M.src e₂ = x
          · exact absurd (hs.trans h2.symm) (hnl e₂)
          · simp [h2, hs, Sym2.eq_swap]
      exact hnp e₁ e₂ (hs1.trans ((congrArg (s(x, ·)) h).trans hs2.symm))
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨e, he⟩ := hy.2
      refine ⟨e, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hs : M.src e ≠ x := fun hs => hnl e (hs.trans h2.symm)
          rw [if_neg hs, h1]
  -- Pick v0 ∈ V3 and its 3 neighbors v1, v2, v3
  obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hV3_empty
  obtain ⟨v1, v2, v3, h12, h13, h23, hN0⟩ := Finset.card_eq_three.mp (hnbr_card v0 hv0)
  have hmemN0 : ∀ y, (y ∈ V3 ∧ adj v0 y) ↔ y = v1 ∨ y = v2 ∨ y = v3 := by
    intro y; have := Finset.ext_iff.mp hN0 y
    simpa only [mem_filter, mem_insert, mem_singleton] using this
  have hv1V3 : v1 ∈ V3 := ((hmemN0 v1).mpr (Or.inl rfl)).1
  have hv2V3 : v2 ∈ V3 := ((hmemN0 v2).mpr (Or.inr (Or.inl rfl))).1
  have hv3V3 : v3 ∈ V3 := ((hmemN0 v3).mpr (Or.inr (Or.inr rfl))).1
  have ha01 : adj v0 v1 := ((hmemN0 v1).mpr (Or.inl rfl)).2
  have ha02 : adj v0 v2 := ((hmemN0 v2).mpr (Or.inr (Or.inl rfl))).2
  have ha03 : adj v0 v3 := ((hmemN0 v3).mpr (Or.inr (Or.inr rfl))).2
  have h01 : v0 ≠ v1 := hadj_ne _ _ ha01
  have h02 : v0 ≠ v2 := hadj_ne _ _ ha02
  have h03 : v0 ≠ v3 := hadj_ne _ _ ha03
  have hna12 : ¬ adj v1 v2 := fun h => htf v0 v1 v2 h01 h12 h02.symm ha01 h (hadj_symm _ _ ha02)
  have hna13 : ¬ adj v1 v3 := fun h => htf v0 v1 v3 h01 h13 h03.symm ha01 h (hadj_symm _ _ ha03)
  have hna23 : ¬ adj v2 v3 := fun h => htf v0 v2 v3 h02 h23 h03.symm ha02 h (hadj_symm _ _ ha03)
  -- Pick v1's other 2 neighbors v4, v5
  have hv0N1 : v0 ∈ V3.filter (fun y => adj v1 y) := mem_filter.mpr ⟨hv0, hadj_symm _ _ ha01⟩
  have hN1_er : ((V3.filter (fun y => adj v1 y)).erase v0).card = 2 := by
    rw [card_erase_of_mem hv0N1, hnbr_card v1 hv1V3]
  obtain ⟨v4, v5, h45, hN1⟩ := Finset.card_eq_two.mp hN1_er
  have hmemN1 : ∀ y, (y ∈ V3 ∧ adj v1 y) ↔ y = v0 ∨ y = v4 ∨ y = v5 := by
    intro y
    have h1 := Finset.ext_iff.mp hN1 y
    simp only [mem_erase, mem_filter, mem_insert, mem_singleton] at h1
    constructor
    · intro h
      by_cases hy0 : y = v0
      · exact Or.inl hy0
      · right; exact h1.mp ⟨hy0, h⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨hv0, hadj_symm _ _ ha01⟩
      · exact (h1.mpr (Or.inl rfl)).2
      · exact (h1.mpr (Or.inr rfl)).2
  have hv4V3 : v4 ∈ V3 := ((hmemN1 v4).mpr (Or.inr (Or.inl rfl))).1
  have hv5V3 : v5 ∈ V3 := ((hmemN1 v5).mpr (Or.inr (Or.inr rfl))).1
  have ha14 : adj v1 v4 := ((hmemN1 v4).mpr (Or.inr (Or.inl rfl))).2
  have ha15 : adj v1 v5 := ((hmemN1 v5).mpr (Or.inr (Or.inr rfl))).2
  have h04 : v0 ≠ v4 := fun h => by
    have : v4 ∈ (V3.filter (fun y => adj v1 y)).erase v0 := by rw [hN1]; simp
    exact (mem_erase.mp this).1 h.symm
  have h05 : v0 ≠ v5 := fun h => by
    have : v5 ∈ (V3.filter (fun y => adj v1 y)).erase v0 := by rw [hN1]; simp
    exact (mem_erase.mp this).1 h.symm
  have h14 : v1 ≠ v4 := hadj_ne _ _ ha14
  have h15 : v1 ≠ v5 := hadj_ne _ _ ha15
  have h24 : v2 ≠ v4 := fun h => hna12 (h ▸ ha14)
  have h25 : v2 ≠ v5 := fun h => hna12 (h ▸ ha15)
  have h34 : v3 ≠ v4 := fun h => hna13 (h ▸ ha14)
  have h35 : v3 ≠ v5 := fun h => hna13 (h ▸ ha15)
  set S6 : Finset V := {v0, v1, v2, v3, v4, v5}
  have hS6_sub : S6 ⊆ V3 := by
    intro x hx; simp only [S6, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS6_card : S6.card = 6 := by
    rw [card_insert_of_notMem (by simp [h01, h02, h03, h04, h05]),
      card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      card_insert_of_notMem (by simp [h23, h24, h25]),
      card_insert_of_notMem (by simp [h34, h35]), card_pair h45]
  have hV3_ge6 : 6 ≤ V3.card := by rw [← hS6_card]; exact card_le_card hS6_sub
  have hV3_even : Even V3.card := even_card_deg3 M hdeg
  have h6or8 : V3.card = 6 ∨ V3.card = 8 := by rcases hV3_even with ⟨k, hk⟩; omega
  rcases h6or8 with hV3_6 | hV3_8
  · -- Subcase |V3| = 6: K_{3,3} between A = {v0, v4, v5} and B = {v1, v2, v3}
    have hS6_eq : S6 = V3 := Finset.eq_of_subset_of_card_le hS6_sub (by omega)
    set A : Finset V := {v0, v4, v5}
    set B : Finset V := {v1, v2, v3}
    have hA_card : A.card = 3 := by
      rw [card_insert_of_notMem (by simp [h04, h05]), card_pair h45]
    have hB_card : B.card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    have hN_B : ∀ b ∈ B, V3.filter (fun y => adj b y) = A := by
      intro b hb
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyV, hyb⟩ := mem_filter.mp hy
        rw [← hS6_eq] at hyV
        have hnotB : y ∉ B := by
          intro hyB
          simp only [B, mem_insert, mem_singleton] at hb hyB
          rcases hb with rfl | rfl | rfl
          · rcases hyB with rfl | rfl | rfl
            · exact hadj_ne _ _ hyb rfl
            · exact hna12 hyb
            · exact hna13 hyb
          · rcases hyB with rfl | rfl | rfl
            · exact hna12 (hadj_symm _ _ hyb)
            · exact hadj_ne _ _ hyb rfl
            · exact hna23 hyb
          · rcases hyB with rfl | rfl | rfl
            · exact hna13 (hadj_symm _ _ hyb)
            · exact hna23 (hadj_symm _ _ hyb)
            · exact hadj_ne _ _ hyb rfl
        simp only [S6, A, B, mem_insert, mem_singleton, not_or] at hyV hnotB ⊢
        rcases hyV with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hnotB.1
        · exact absurd rfl hnotB.2.1
        · exact absurd rfl hnotB.2.2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rw [hA_card, hnbr_card b (by
          simp only [B, mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl <;> assumption)]
    have hN_A : ∀ a ∈ A, V3.filter (fun y => adj a y) = B := by
      intro a ha
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyV, hya⟩ := mem_filter.mp hy
        by_contra hyB
        -- Actually B ⊆ V3.filter (adj a), and both have card 3!
        have hBsub : B ⊆ V3.filter (fun z => adj a z) := by
          intro b hb
          have haNb : a ∈ V3.filter (fun z => adj b z) := by rw [hN_B b hb]; exact ha
          exact mem_filter.mpr ⟨by
            simp only [B, mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl <;> assumption, hadj_symm _ _ (mem_filter.mp haNb).2⟩
        have hBeq : B = V3.filter (fun z => adj a z) :=
          Finset.eq_of_subset_of_card_le hBsub (by
            rw [hB_card, hnbr_card a (by
              simp only [A, mem_insert, mem_singleton] at ha
              rcases ha with rfl | rfl | rfl <;> assumption)])
        exact hyB (hBeq.symm ▸ hy)
      · rw [hB_card, hnbr_card a (by
          simp only [A, mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption)]
    let idxA : V → Fin 3 := fun x => if x = v0 then 0 else if x = v4 then 1 else 2
    let idxB : V → Fin 3 := fun x => if x = v1 then 0 else if x = v2 then 1 else 2
    let col : E → Fin 3 := fun e =>
      if M.src e ∈ A then idxA (M.src e) + idxB (M.dst e) else idxA (M.dst e) + idxB (M.src e)
    have hcol_ab : ∀ (e : E) (a b : V), a ∈ A → b ∈ B → s(M.src e, M.dst e) = s(a, b) →
        col e = idxA a + idxB b := by
      intro e a b ha hb hs
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro z hzA hzB
        simp only [A, B, mem_insert, mem_singleton] at hzA hzB
        rcases hzA with rfl | rfl | rfl <;> rcases hzB with h | h | h
        all_goals first | exact h01 h | exact h02 h | exact h03 h |
          exact h14 h.symm | exact h24 h.symm | exact h34 h.symm |
          exact h15 h.symm | exact h25 h.symm | exact h35 h.symm
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [col, h1, h2, ha]
      · have hnb : b ∉ A := Finset.disjoint_right.mp hdisj hb
        simp [col, h1, h2, hnb]
    have hpred : ∀ (t : Fin 3), (t = 2 ∨ t = 0) →
        ∀ x : V, Even (incCount M (fun e => col e ≠ t) x) := by
      intro t ht x
      by_cases hxV : x ∈ V3
      · have hcount_eq : ∀ (x : V) (S : Finset V) (fcol : V → Fin 3),
            V3.filter (fun y => adj x y) = S →
            (∀ e : E, M.src e = x ∨ M.dst e = x →
              col e = fcol (if M.src e = x then M.dst e else M.src e)) →
            incCount M (fun e => col e ≠ t) x = (S.filter (fun y => fcol y ≠ t)).card := by
          intro x S fcol hSx hfcol
          unfold incCount
          have h1 : ∑ e : E, (if col e ≠ t then halfDeg M e x else 0) =
              (univ.filter (fun e : E => (M.src e = x ∨ M.dst e = x) ∧ col e ≠ t)).card := by
            rw [card_filter]
            apply sum_congr rfl; intro e _
            rw [halfDeg_eq_if_of_ne M e x (hnl e)]
            by_cases hc : col e ≠ t <;> by_cases hi : M.src e = x ∨ M.dst e = x <;> simp [hc, hi]
          rw [h1]
          refine Finset.card_bij (fun e _ => if M.src e = x then M.dst e else M.src e) ?_ ?_ ?_
          · intro e he
            simp only [mem_filter, mem_univ, true_and] at he ⊢
            have hadj : adj x (if M.src e = x then M.dst e else M.src e) := by
              refine ⟨e, ?_⟩
              rcases he.1 with h | h
              · simp [h]
              · by_cases hs : M.src e = x
                · exact absurd (hs.trans h.symm) (hnl e)
                · simp [h, hs, Sym2.eq_swap]
            refine ⟨?_, ?_⟩
            · rw [← hSx]; exact mem_filter.mpr ⟨hadj_V3 _ x (hadj_symm _ _ hadj), hadj⟩
            · rw [← hfcol e he.1]; exact he.2
          · intro e₁ h₁ e₂ h₂ h
            simp only [mem_filter, mem_univ, true_and] at h₁ h₂
            have hs1 : s(M.src e₁, M.dst e₁) = s(x, if M.src e₁ = x then M.dst e₁ else M.src e₁) := by
              rcases h₁.1 with h1 | h1
              · simp [h1]
              · by_cases hs : M.src e₁ = x
                · exact absurd (hs.trans h1.symm) (hnl e₁)
                · simp [h1, hs, Sym2.eq_swap]
            have hs2 : s(M.src e₂, M.dst e₂) = s(x, if M.src e₂ = x then M.dst e₂ else M.src e₂) := by
              rcases h₂.1 with h2 | h2
              · simp [h2]
              · by_cases hs : M.src e₂ = x
                · exact absurd (hs.trans h2.symm) (hnl e₂)
                · simp [h2, hs, Sym2.eq_swap]
            exact hnp e₁ e₂ (hs1.trans ((congrArg (s(x, ·)) h).trans hs2.symm))
          · intro y hy
            simp only [mem_filter] at hy
            have hyN : y ∈ V3.filter (fun z => adj x z) := by rw [hSx]; exact hy.1
            obtain ⟨e, he⟩ := (mem_filter.mp hyN).2
            have hinc : M.src e = x ∨ M.dst e = x := by
              rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
            have hoth : (if M.src e = x then M.dst e else M.src e) = y := by
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [h1, h2]
              · have hs : M.src e ≠ x := fun hs => hnl e (hs.trans h2.symm)
                rw [if_neg hs, h1]
            refine ⟨e, ?_, hoth⟩
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨hinc, ?_⟩
            rw [hfcol e hinc, hoth]; exact hy.2
        by_cases hxA : x ∈ A
        · rw [hcount_eq x B (fun y => idxA x + idxB y) (hN_A x hxA) (fun e he => by
            have hyB : (if M.src e = x then M.dst e else M.src e) ∈ B := by
              rw [← hN_A x hxA]
              have hadj : adj x (if M.src e = x then M.dst e else M.src e) := by
                refine ⟨e, ?_⟩
                rcases he with h | h
                · simp [h]
                · by_cases hs : M.src e = x
                  · exact absurd (hs.trans h.symm) (hnl e)
                  · simp [h, hs, Sym2.eq_swap]
              exact mem_filter.mpr ⟨hadj_V3 _ x (hadj_symm _ _ hadj), hadj⟩
            have hs : s(M.src e, M.dst e) = s(x, if M.src e = x then M.dst e else M.src e) := by
              rcases he with h | h
              · simp [h]
              · by_cases hs : M.src e = x
                · exact absurd (hs.trans h.symm) (hnl e)
                · simp [h, hs, Sym2.eq_swap]
            exact hcol_ab e x _ hxA hyB hs)]
          rw [card_filter, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
          have hi1 : idxB v1 = 0 := by simp [idxB]
          have hi2 : idxB v2 = 1 := by simp [idxB, h12.symm]
          have hi3 : idxB v3 = 2 := by simp [idxB, h13.symm, h23.symm]
          rw [hi1, hi2, hi3, add_zero]
          rcases ht with rfl | rfl
          · have h2 := fin3_inc_ne2 (idxA x); exact ⟨1, by omega⟩
          · have h2 := fin3_inc_ne0 (idxA x); exact ⟨1, by omega⟩
        · have hxB : x ∈ B := by
            rw [← hS6_eq] at hxV
            simp only [S6, A, B, mem_insert, mem_singleton] at hxV hxA ⊢
            tauto
          rw [hcount_eq x A (fun y => idxA y + idxB x) (hN_B x hxB) (fun e he => by
            have hyA : (if M.src e = x then M.dst e else M.src e) ∈ A := by
              rw [← hN_B x hxB]
              have hadj : adj x (if M.src e = x then M.dst e else M.src e) := by
                refine ⟨e, ?_⟩
                rcases he with h | h
                · simp [h]
                · by_cases hs : M.src e = x
                  · exact absurd (hs.trans h.symm) (hnl e)
                  · simp [h, hs, Sym2.eq_swap]
              exact mem_filter.mpr ⟨hadj_V3 _ x (hadj_symm _ _ hadj), hadj⟩
            have hs : s(M.src e, M.dst e) = s(if M.src e = x then M.dst e else M.src e, x) := by
              rcases he with h | h
              · simp [h, Sym2.eq_swap]
              · by_cases hs : M.src e = x
                · exact absurd (hs.trans h.symm) (hnl e)
                · simp [h, hs]
            exact hcol_ab e _ x hyA hxB hs)]
          rw [card_filter, Finset.sum_insert (by simp [h04, h05]), Finset.sum_pair h45]
          have hi0 : idxA v0 = 0 := by simp [idxA]
          have hi4 : idxA v4 = 1 := by simp [idxA, h04.symm]
          have hi5 : idxA v5 = 2 := by simp [idxA, h05.symm, h45.symm]
          rw [hi0, hi4, hi5, zero_add]
          rcases ht with rfl | rfl
          · have h2 := fin3_inc_ne2 (idxB x)
            rw [add_comm (1 : Fin 3) (idxB x), add_comm (2 : Fin 3) (idxB x)]
            exact ⟨1, by omega⟩
          · have h2 := fin3_inc_ne0 (idxB x)
            rw [add_comm (1 : Fin 3) (idxB x), add_comm (2 : Fin 3) (idxB x)]
            exact ⟨1, by omega⟩
      · have hx0 : deg M x = 0 := by
          rcases hdeg x with h | h
          · exact h
          · exact absurd (mem_filter.mpr ⟨mem_univ x, h⟩) hxV
        have hle : incCount M (fun e => col e ≠ t) x ≤ deg M x :=
          Finset.sum_le_sum (fun e _ => by split_ifs <;> omega)
        have hz : incCount M (fun e => col e ≠ t) x = 0 := by omega
        rw [hz]; exact Even.zero
    exact ⟨col, hpred 2 (Or.inl rfl), hpred 0 (Or.inr rfl)⟩
  · -- Subcase |V3| = 8: reduce to Fin 8 witness table
    have hdiff2 : (V3 \ S6).card = 2 := by rw [card_sdiff_of_subset hS6_sub, hV3_8, hS6_card]
    obtain ⟨v6, v7, h67, hdiff⟩ := Finset.card_eq_two.mp hdiff2
    have hv6m : v6 ∈ V3 \ S6 := by rw [hdiff]; simp
    have hv7m : v7 ∈ V3 \ S6 := by rw [hdiff]; simp
    have hv6V3 : v6 ∈ V3 := (mem_sdiff.mp hv6m).1
    have hv7V3 : v7 ∈ V3 := (mem_sdiff.mp hv7m).1
    have hv6n : v6 ∉ S6 := (mem_sdiff.mp hv6m).2
    have hv7n : v7 ∉ S6 := (mem_sdiff.mp hv7m).2
    let f : Fin 8 → V
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
      | 4 => v4 | 5 => v5 | 6 => v6 | 7 => v7
    have hf_V3 : ∀ i : Fin 8, f i ∈ V3 := by
      intro i; fin_cases i <;> assumption
    have hf_inj : Function.Injective f := by
      have h6ne : ∀ x ∈ S6, x ≠ v6 := fun x hx h => hv6n (h ▸ hx)
      have h7ne : ∀ x ∈ S6, x ≠ v7 := fun x hx h => hv7n (h ▸ hx)
      intro a b hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals exfalso; change _ = _ at hab
      all_goals first
        | exact h01 hab | exact h01 hab.symm | exact h02 hab | exact h02 hab.symm
        | exact h03 hab | exact h03 hab.symm | exact h04 hab | exact h04 hab.symm
        | exact h05 hab | exact h05 hab.symm | exact h12 hab | exact h12 hab.symm
        | exact h13 hab | exact h13 hab.symm | exact h14 hab | exact h14 hab.symm
        | exact h15 hab | exact h15 hab.symm | exact h23 hab | exact h23 hab.symm
        | exact h24 hab | exact h24 hab.symm | exact h25 hab | exact h25 hab.symm
        | exact h34 hab | exact h34 hab.symm | exact h35 hab | exact h35 hab.symm
        | exact h45 hab | exact h45 hab.symm | exact h67 hab | exact h67 hab.symm
        | exact h6ne _ (by simp [S6, f]) hab | exact h6ne _ (by simp [S6, f]) hab.symm
        | exact h7ne _ (by simp [S6, f]) hab | exact h7ne _ (by simp [S6, f]) hab.symm
    have hf_surj : ∀ x ∈ V3, ∃ i : Fin 8, f i = x := by
      intro x hx
      by_cases hxs : x ∈ S6
      · simp only [S6, mem_insert, mem_singleton] at hxs
        rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · have hxd : x ∈ V3 \ S6 := mem_sdiff.mpr ⟨hx, hxs⟩
        rw [hdiff] at hxd; simp only [mem_insert, mem_singleton] at hxd
        rcases hxd with rfl | rfl
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
    -- Extract i2 and i3 for neighbors of v2 and v3 in {4, 5, 6, 7}
    have get_pair4_nbr : ∀ (k : Fin 8), (k = 2 ∨ k = 3) →
        ∃ i : Fin 6, ∀ b : Fin 8, 4 ≤ b.val → (adj (f k) (f b) ↔ b = (pair4 i).1 ∨ b = (pair4 i).2) := by
      intro k hk
      have hv0Nk : v0 ∈ V3.filter (fun y => adj (f k) y) := by
        refine mem_filter.mpr ⟨hv0, hadj_symm _ _ ?_⟩
        rcases hk with rfl | rfl <;> assumption
      have hcard2 : ((V3.filter (fun y => adj (f k) y)).erase v0).card = 2 := by
        rw [card_erase_of_mem hv0Nk, hnbr_card (f k) (hf_V3 k)]
      obtain ⟨w1, w2, hw12, hwk⟩ := Finset.card_eq_two.mp hcard2
      have hw1m : w1 ∈ (V3.filter (fun y => adj (f k) y)).erase v0 := by rw [hwk]; simp
      have hw2m : w2 ∈ (V3.filter (fun y => adj (f k) y)).erase v0 := by rw [hwk]; simp
      obtain ⟨a1, ha1⟩ := hf_surj w1 (mem_filter.mp (mem_erase.mp hw1m).2).1
      obtain ⟨a2, ha2⟩ := hf_surj w2 (mem_filter.mp (mem_erase.mp hw2m).2).1
      have ha12 : a1 ≠ a2 := fun h => hw12 (ha1.symm.trans ((congrArg f h).trans ha2))
      have hge4 : ∀ a : Fin 8, adj (f k) (f a) → a ≠ 0 → 4 ≤ a.val := by
        intro a ha ha0
        by_contra hlt
        have ha_small : a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases hk with rfl | rfl <;> rcases ha_small with rfl | rfl | rfl
        · exact hna12 (hadj_symm _ _ ha)
        · exact hadj_ne _ _ ha rfl
        · exact hna23 ha
        · exact hna13 (hadj_symm _ _ ha)
        · exact hna23 (hadj_symm _ _ ha)
        · exact hadj_ne _ _ ha rfl
      have ha1_ge4 : 4 ≤ a1.val := hge4 a1 (ha1.symm ▸ (mem_filter.mp (mem_erase.mp hw1m).2).2)
        (fun h => (mem_erase.mp hw1m).1 (ha1.symm.trans (by rw [h])))
      have ha2_ge4 : 4 ≤ a2.val := hge4 a2 (ha2.symm ▸ (mem_filter.mp (mem_erase.mp hw2m).2).2)
        (fun h => (mem_erase.mp hw2m).1 (ha2.symm.trans (by rw [h])))
      obtain ⟨i, hi⟩ := find_pair4_idx ha1_ge4 ha2_ge4 ha12
      refine ⟨i, fun b hb4 => ?_⟩
      have hb0 : f b ≠ v0 := fun h => by
        have : b = 0 := hf_inj h
        omega
      have hiff : adj (f k) (f b) ↔ f b = w1 ∨ f b = w2 := by
        have h1 := Finset.ext_iff.mp hwk (f b)
        simp only [mem_erase, mem_filter, mem_insert, mem_singleton, hb0, hf_V3 b,
          ne_eq, not_false_eq_true, true_and] at h1
        exact h1
      rw [hiff, ← ha1, ← ha2]
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · rintro (h | h) <;> [left; right] <;> [rw [h1]; rw [h2]] <;> exact hf_inj h
        · rintro (rfl | rfl) <;> [left; right] <;> [rw [h1]; rw [h2]]
      · constructor
        · rintro (h | h) <;> [right; left] <;> [rw [h2]; rw [h1]] <;> exact hf_inj h
        · rintro (rfl | rfl) <;> [right; left] <;> [rw [h1]; rw [h2]]
    obtain ⟨i2, hi2⟩ := get_pair4_nbr 2 (Or.inl rfl)
    obtain ⟨i3, hi3⟩ := get_pair4_nbr 3 (Or.inr rfl)
    -- Encode edges inside {4, 5, 6, 7} into mask : Fin 64
    let b0 : ℕ := if adj (f 4) (f 5) then 1 else 0
    let b1 : ℕ := if adj (f 4) (f 6) then 2 else 0
    let b2 : ℕ := if adj (f 4) (f 7) then 4 else 0
    let b3 : ℕ := if adj (f 5) (f 6) then 8 else 0
    let b4 : ℕ := if adj (f 5) (f 7) then 16 else 0
    let b5 : ℕ := if adj (f 6) (f 7) then 32 else 0
    let mask : Fin 64 := ⟨b0 + b1 + b2 + b3 + b4 + b5, by
      dsimp only [b0, b1, b2, b3, b4, b5]; split_ifs <;> omega⟩
    have hbit0 : hasBit6 mask 0 = true ↔ adj (f 4) (f 5) := by
      have hb0 : b0 < 2 := by dsimp only [b0]; split_ifs <;> omega
      have hdiv : (b0 + b1 + b2 + b3 + b4 + b5) % 2 = b0 := by
        dsimp only [b0, b1, b2, b3, b4, b5]; split_ifs <;> omega
      change ((b0 + b1 + b2 + b3 + b4 + b5) >>> 0) % 2 == 1 ↔ adj (f 4) (f 5)
      rw [Nat.shiftRight_zero, hdiv]
      dsimp only [b0]; by_cases h : adj (f 4) (f 5) <;> simp [h]
    have hbit1 : hasBit6 mask 1 = true ↔ adj (f 4) (f 6) := by
      unfold hasBit6; dsimp only [mask]; rw [Nat.shiftRight_eq_div_pow]
      change ((b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 1 % 2 == 1) = true ↔ adj (f 4) (f 6)
      have hb0 : b0 ≤ 1 := by dsimp only [b0]; split_ifs <;> omega
      have hrem : (b2 + b3 + b4 + b5) % 4 = 0 := by
        dsimp only [b2, b3, b4, b5]; split_ifs <;> omega
      by_cases h : adj (f 4) (f 6)
      · have hb1 : b1 = 2 := by simp [b1, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 1 % 2 = 1 := by omega
        rw [hq]; simp [h]
      · have hb1 : b1 = 0 := by simp [b1, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 1 % 2 = 0 := by omega
        rw [hq]; simp [h]
    have hbit2 : hasBit6 mask 2 = true ↔ adj (f 4) (f 7) := by
      unfold hasBit6; dsimp only [mask]; rw [Nat.shiftRight_eq_div_pow]
      change ((b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 2 % 2 == 1) = true ↔ adj (f 4) (f 7)
      have hlo : b0 + b1 ≤ 3 := by dsimp only [b0, b1]; split_ifs <;> omega
      have hhi : (b3 + b4 + b5) % 8 = 0 := by dsimp only [b3, b4, b5]; split_ifs <;> omega
      by_cases h : adj (f 4) (f 7)
      · have hb2 : b2 = 4 := by simp [b2, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 2 % 2 = 1 := by omega
        rw [hq]; simp [h]
      · have hb2 : b2 = 0 := by simp [b2, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 2 % 2 = 0 := by omega
        rw [hq]; simp [h]
    have hbit3 : hasBit6 mask 3 = true ↔ adj (f 5) (f 6) := by
      unfold hasBit6; dsimp only [mask]; rw [Nat.shiftRight_eq_div_pow]
      change ((b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 3 % 2 == 1) = true ↔ adj (f 5) (f 6)
      have hlo : b0 + b1 + b2 ≤ 7 := by dsimp only [b0, b1, b2]; split_ifs <;> omega
      have hhi : (b4 + b5) % 16 = 0 := by dsimp only [b4, b5]; split_ifs <;> omega
      by_cases h : adj (f 5) (f 6)
      · have hb3 : b3 = 8 := by simp [b3, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 3 % 2 = 1 := by omega
        rw [hq]; simp [h]
      · have hb3 : b3 = 0 := by simp [b3, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 3 % 2 = 0 := by omega
        rw [hq]; simp [h]
    have hbit4 : hasBit6 mask 4 = true ↔ adj (f 5) (f 7) := by
      unfold hasBit6; dsimp only [mask]; rw [Nat.shiftRight_eq_div_pow]
      change ((b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 4 % 2 == 1) = true ↔ adj (f 5) (f 7)
      have hlo : b0 + b1 + b2 + b3 ≤ 15 := by dsimp only [b0, b1, b2, b3]; split_ifs <;> omega
      have hhi : b5 % 32 = 0 := by dsimp only [b5]; split_ifs <;> omega
      by_cases h : adj (f 5) (f 7)
      · have hb4 : b4 = 16 := by simp [b4, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 4 % 2 = 1 := by omega
        rw [hq]; simp [h]
      · have hb4 : b4 = 0 := by simp [b4, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 4 % 2 = 0 := by omega
        rw [hq]; simp [h]
    have hbit5 : hasBit6 mask 5 = true ↔ adj (f 6) (f 7) := by
      unfold hasBit6; dsimp only [mask]; rw [Nat.shiftRight_eq_div_pow]
      change ((b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 5 % 2 == 1) = true ↔ adj (f 6) (f 7)
      have hlo : b0 + b1 + b2 + b3 + b4 ≤ 31 := by dsimp only [b0, b1, b2, b3, b4]; split_ifs <;> omega
      by_cases h : adj (f 6) (f 7)
      · have hb5 : b5 = 32 := by simp [b5, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 5 % 2 = 1 := by omega
        rw [hq]; simp [h]
      · have hb5 : b5 = 0 := by simp [b5, h]
        have hq : (b0 + b1 + b2 + b3 + b4 + b5) / 2 ^ 5 % 2 = 0 := by omega
        rw [hq]; simp [h]
    have hadj_eq_le : ∀ a b : Fin 8, a.val ≤ b.val → (n8Adj i2 i3 mask a b = true ↔ adj (f a) (f b)) := by
      intro a b hle
      by_cases hab : a = b
      · subst hab; simp [n8Adj]; exact fun h => hadj_ne _ _ h rfl
      have hlt : a.val < b.val := by omega
      fin_cases a
      · -- a = 0
        have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
          rcases b with ⟨bv, hbv⟩
          have : bv = 1 ∨ bv = 2 ∨ bv = 3 ∨ bv = 4 ∨ bv = 5 ∨ bv = 6 ∨ bv = 7 := by dsimp only at hlt; omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [n8Adj, f, ha01]
        · simp [n8Adj, f, ha02]
        · simp [n8Adj, f, ha03]
        · simp only [n8Adj, f]; constructor
          · intro h; simp at h
          · intro h; rcases (hmemN0 v4).mp ⟨hv4V3, h⟩ with r | r | r
            · exact absurd r.symm h14
            · exact absurd r.symm h24
            · exact absurd r.symm h34
        · simp only [n8Adj, f]; constructor
          · intro h; simp at h
          · intro h; rcases (hmemN0 v5).mp ⟨hv5V3, h⟩ with r | r | r
            · exact absurd r.symm h15
            · exact absurd r.symm h25
            · exact absurd r.symm h35
        · simp only [n8Adj, f]; constructor
          · intro h; simp at h
          · intro h; exfalso; rcases (hmemN0 v6).mp ⟨hv6V3, h⟩ with r | r | r <;> (apply hv6n; simp [S6, r])
        · simp only [n8Adj, f]; constructor
          · intro h; simp at h
          · intro h; exfalso; rcases (hmemN0 v7).mp ⟨hv7V3, h⟩ with r | r | r <;> (apply hv7n; simp [S6, r])
      · -- a = 1
        have hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
          rcases b with ⟨bv, hbv⟩
          have : bv = 2 ∨ bv = 3 ∨ bv = 4 ∨ bv = 5 ∨ bv = 6 ∨ bv = 7 := by dsimp only at hlt; omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [n8Adj, f, hna12]
        · simp [n8Adj, f, hna13]
        · simp [n8Adj, f, ha14]
        · simp [n8Adj, f, ha15]
        · simp only [n8Adj, f]; constructor
          · intro h; simp at h
          · intro h; exfalso; rcases (hmemN1 v6).mp ⟨hv6V3, h⟩ with r | r | r <;> (apply hv6n; simp [S6, r])
        · simp only [n8Adj, f]; constructor
          · intro h; simp at h
          · intro h; exfalso; rcases (hmemN1 v7).mp ⟨hv7V3, h⟩ with r | r | r <;> (apply hv7n; simp [S6, r])
      · -- a = 2
        change n8Adj i2 i3 mask 2 b = true ↔ adj (f 2) (f b)
        by_cases hb3 : b = 3
        · subst hb3
          have hp2 : (pair4 i2).1 ≠ 3 ∧ (pair4 i2).2 ≠ 3 := by fin_cases i2 <;> decide
          simp [n8Adj, f, hna23, hp2.1.symm, hp2.2.symm]
        · have hb4 : 4 ≤ b.val := by
            have hne3 : b.val ≠ 3 := fun h => hb3 (Fin.ext h)
            dsimp only at hlt; omega
          have hne2b : (2 : Fin 8) ≠ b := hab
          have h1 : n8Adj i2 i3 mask 2 b = (b == (pair4 i2).1 || b == (pair4 i2).2) := by
            unfold n8Adj; simp [hle, hne2b]
          rw [h1, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, ← hi2 b hb4]
      · -- a = 3
        change n8Adj i2 i3 mask 3 b = true ↔ adj (f 3) (f b)
        have hb4 : 4 ≤ b.val := by dsimp only at hlt; omega
        have hne3b : (3 : Fin 8) ≠ b := hab
        have h1 : n8Adj i2 i3 mask 3 b = (b == (pair4 i3).1 || b == (pair4 i3).2) := by
          unfold n8Adj; simp [hle, hne3b]
        rw [h1, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, ← hi3 b hb4]
      · -- a = 4
        have hb : b = 5 ∨ b = 6 ∨ b = 7 := by
          rcases b with ⟨bv, hbv⟩
          have : bv = 5 ∨ bv = 6 ∨ bv = 7 := by dsimp only at hlt; omega
          rcases this with rfl | rfl | rfl <;> simp
        rcases hb with rfl | rfl | rfl
        · simp [n8Adj, hbit0]
        · simp [n8Adj, hbit1]
        · simp [n8Adj, hbit2]
      · -- a = 5
        have hb : b = 6 ∨ b = 7 := by
          rcases b with ⟨bv, hbv⟩
          have : bv = 6 ∨ bv = 7 := by dsimp only at hlt; omega
          rcases this with rfl | rfl <;> simp
        rcases hb with rfl | rfl
        · simp [n8Adj, hbit3]
        · simp [n8Adj, hbit4]
      · -- a = 6
        have hb : b = 7 := by
          rcases b with ⟨bv, hbv⟩
          have : bv = 7 := by dsimp only at hlt; omega
          subst this; rfl
        subst hb; simp [n8Adj, hbit5]
      · -- a = 7
        rcases b with ⟨bv, hbv⟩; dsimp only at hlt; omega
    have hadj_eq : ∀ a b : Fin 8, n8Adj i2 i3 mask a b = true ↔ adj (f a) (f b) := by
      intro a b
      by_cases hle : a.val ≤ b.val
      · exact hadj_eq_le a b hle
      · have hge : b.val ≤ a.val := by omega
        have hsym : n8Adj i2 i3 mask a b = n8Adj i2 i3 mask b a := by
          unfold n8Adj; simp only [hle, hge, ↓reduceIte]
        rw [hsym, hadj_eq_le b a hge]
        exact ⟨hadj_symm _ _, hadj_symm _ _⟩
    -- Prove n8IsValid i2 i3 mask = true
    have hcountP_eq : ∀ (p : Fin 8 → Bool),
        (List.finRange 8).countP p = (Finset.univ.filter (fun b : Fin 8 => p b = true)).card := by
      intro p
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
      congr 1; ext b; simp
    have hdeg8 : ∀ a : Fin 8, n8Deg i2 i3 mask a = 3 := by
      intro a
      unfold n8Deg
      rw [hcountP_eq, ← hnbr_card (f a) (hf_V3 a)]
      refine Finset.card_bij (fun b _ => f b) ?_ ?_ ?_
      · intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        exact ⟨hf_V3 b, (hadj_eq a b).mp hb⟩
      · intro x _ y _ h; exact hf_inj h
      · intro y hy
        simp only [mem_filter] at hy
        obtain ⟨b, rfl⟩ := hf_surj y hy.1
        exact ⟨b, mem_filter.mpr ⟨mem_univ _, (hadj_eq a b).mpr hy.2⟩, rfl⟩
    have hvalid : n8IsValid i2 i3 mask = true := by
      unfold n8IsValid
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨fun a _ => by simp [hdeg8 a], fun a _ => ?_⟩
      rw [List.all_eq_true]; intro b _
      rw [Bool.or_eq_true]
      by_cases hab : n8Adj i2 i3 mask a b = true
      · right
        rw [List.all_eq_true]; intro c _
        rw [Bool.not_eq_true']
        by_contra hboth
        rw [Bool.not_eq_false] at hboth
        obtain ⟨h2b, h3b⟩ := Bool.and_eq_true_iff.mp hboth
        have h1 := (hadj_eq a b).mp hab
        have h2 := (hadj_eq a c).mp h2b
        have h3 := (hadj_eq b c).mp h3b
        exact htf (f a) (f b) (f c) (hadj_ne _ _ h1) (hadj_ne _ _ h3) (hadj_ne _ _ h2).symm
          h1 h3 (hadj_symm _ _ h2)
      · left; simp [Bool.eq_false_iff.mpr hab]
    have hok := n8ColOk_all i2 i3 mask
    unfold n8ColOk at hok
    rw [hvalid] at hok
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    -- Pull back coloring to E
    let g : V → Fin 8 := fun x => if h : x ∈ V3 then Classical.choose (hf_surj x h) else 0
    have hfg : ∀ x ∈ V3, f (g x) = x := fun x hx => by
      dsimp only [g]; rw [dif_pos hx]; exact Classical.choose_spec (hf_surj x hx)
    have hgf : ∀ a : Fin 8, g (f a) = a := fun a => hf_inj (hfg (f a) (hf_V3 a))
    let col : E → Fin 3 := fun e => n8Col i2 i3 mask (g (M.src e)) (g (M.dst e))
    have hpred : ∀ (t : Fin 3),
        (∀ a : Fin 8, Even ((Finset.univ.filter (fun b : Fin 8 =>
          n8Adj i2 i3 mask a b = true ∧ n8Col i2 i3 mask a b ≠ t)).card)) →
        (∀ x : V, Even (incCount M (fun e => col e ≠ t) x)) := by
      intro t ht x
      by_cases hxV : x ∈ V3
      · obtain ⟨a, rfl⟩ := hf_surj x hxV
        have heq : incCount M (fun e => col e ≠ t) (f a) =
            (Finset.univ.filter (fun b : Fin 8 =>
              n8Adj i2 i3 mask a b = true ∧ n8Col i2 i3 mask a b ≠ t)).card := by
          unfold incCount
          have h1 : ∑ e : E, (if col e ≠ t then halfDeg M e (f a) else 0) =
              (univ.filter (fun e : E => (M.src e = f a ∨ M.dst e = f a) ∧ col e ≠ t)).card := by
            rw [card_filter]
            apply sum_congr rfl; intro e _
            rw [halfDeg_eq_if_of_ne M e (f a) (hnl e)]
            by_cases hc : col e ≠ t <;> by_cases hi : M.src e = f a ∨ M.dst e = f a <;> simp [hc, hi]
          rw [h1]
          refine Finset.card_bij
            (fun e _ => g (if M.src e = f a then M.dst e else M.src e)) ?_ ?_ ?_
          · intro e he
            simp only [mem_filter, mem_univ, true_and] at he ⊢
            set y := if M.src e = f a then M.dst e else M.src e
            have hy_adj : adj (f a) y := by
              refine ⟨e, ?_⟩
              rcases he.1 with h | h
              · simp [y, h]
              · by_cases hs : M.src e = f a
                · exact absurd (hs.trans h.symm) (hnl e)
                · simp [y, h, hs, Sym2.eq_swap]
            have hyV : y ∈ V3 := hadj_V3 y (f a) (hadj_symm _ _ hy_adj)
            have hcol_eq : col e = n8Col i2 i3 mask a (g y) := by
              dsimp only [col]
              rcases he.1 with h | h
              · simp [y, h, hgf]
              · by_cases hs : M.src e = f a
                · exact absurd (hs.trans h.symm) (hnl e)
                · simp only [y, hs, ↓reduceIte]
                  rw [h, hgf, n8Col_symm]
            refine ⟨(hadj_eq a (g y)).mpr (by rw [hfg y hyV]; exact hy_adj), ?_⟩
            rw [← hcol_eq]; exact he.2
          · intro e₁ h₁ e₂ h₂ h
            simp only [mem_filter, mem_univ, true_and] at h₁ h₂
            set y₁ := if M.src e₁ = f a then M.dst e₁ else M.src e₁
            set y₂ := if M.src e₂ = f a then M.dst e₂ else M.src e₂
            have hs1 : s(M.src e₁, M.dst e₁) = s(f a, y₁) := by
              rcases h₁.1 with h1 | h1
              · simp [y₁, h1]
              · by_cases hs : M.src e₁ = f a
                · exact absurd (hs.trans h1.symm) (hnl e₁)
                · simp [y₁, h1, hs, Sym2.eq_swap]
            have hs2 : s(M.src e₂, M.dst e₂) = s(f a, y₂) := by
              rcases h₂.1 with h2 | h2
              · simp [y₂, h2]
              · by_cases hs : M.src e₂ = f a
                · exact absurd (hs.trans h2.symm) (hnl e₂)
                · simp [y₂, h2, hs, Sym2.eq_swap]
            have hy1V : y₁ ∈ V3 := hadj_V3 y₁ (f a) ⟨e₁, hs1.trans Sym2.eq_swap⟩
            have hy2V : y₂ ∈ V3 := hadj_V3 y₂ (f a) ⟨e₂, hs2.trans Sym2.eq_swap⟩
            have hy_eq : y₁ = y₂ := by
              rw [← hfg y₁ hy1V, ← hfg y₂ hy2V, h]
            exact hnp e₁ e₂ (hs1.trans ((congrArg (s(f a, ·)) hy_eq).trans hs2.symm))
          · intro b hb
            simp only [mem_filter, mem_univ, true_and] at hb
            obtain ⟨e, he⟩ := (hadj_eq a b).mp hb.1
            have hinc : M.src e = f a ∨ M.dst e = f a := by
              rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
            have hoth : (if M.src e = f a then M.dst e else M.src e) = f b := by
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [h1, h2]
              · have hs : M.src e ≠ f a := fun hs => hnl e (hs.trans h2.symm)
                rw [if_neg hs, h1]
            have hcol_eq : col e = n8Col i2 i3 mask a b := by
              dsimp only [col]
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2, hgf, hgf]
              · rw [h1, h2, hgf, hgf, n8Col_symm]
            refine ⟨e, ?_, by rw [hoth, hgf]⟩
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨hinc, hcol_eq ▸ hb.2⟩
        rw [heq]; exact ht a
      · have hx0 : deg M x = 0 := by
          rcases hdeg x with h | h
          · exact h
          · exact absurd (mem_filter.mpr ⟨mem_univ x, h⟩) hxV
        have hle : incCount M (fun e => col e ≠ t) x ≤ deg M x :=
          Finset.sum_le_sum (fun e _ => by split_ifs <;> omega)
        have hz : incCount M (fun e => col e ≠ t) x = 0 := by omega
        rw [hz]; exact Even.zero
    refine ⟨col, hpred 2 (fun a => ?_), hpred 0 (fun a => ?_)⟩
    · have ha := (hok a (List.mem_finRange a)).1
      rw [hcountP_eq] at ha
      rw [Nat.even_iff]
      convert ha using 3
      ext b; simp [Bool.and_eq_true]
    · have ha := (hok a (List.mem_finRange a)).2
      rw [hcountP_eq] at ha
      rw [Nat.even_iff]
      convert ha using 3
      ext b; simp [Bool.and_eq_true]

/-!  Main strong induction on `Fintype.card E` -/

private theorem exists_fourFlow {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (E : Type) [Fintype E] [DecidableEq E] (M : MGraph V E),
      Fintype.card E = m →
      NoCutOne M →
      (∀ x, deg M x = 0 ∨ deg M x = 2 ∨ deg M x = 3) →
      (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8 →
      ∃ c : E → Fin 3, IsFourFlow M c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro E _ _ M hm hnc hdeg h8
  have ih' : ∀ (E' : Type) [Fintype E'] [DecidableEq E'] (M' : MGraph V E'),
      Fintype.card E' < Fintype.card E → NoCutOne M' →
      (∀ x, deg M' x = 0 ∨ deg M' x = 2 ∨ deg M' x = 3) →
      (Finset.univ.filter (fun x => deg M' x = 3)).card ≤ 8 →
      ∃ c : E' → Fin 3, IsFourFlow M' c :=
    fun E' _ _ M' hlt => ih (Fintype.card E') (hm ▸ hlt) E' M' rfl
  by_cases hloop : ∃ e₀ : E, M.src e₀ = M.dst e₀
  · obtain ⟨e₀, he₀⟩ := hloop
    exact step_loop M hnc hdeg h8 e₀ he₀ ih'
  push Not at hloop
  by_cases hd2 : ∃ v : V, deg M v = 2
  · obtain ⟨v, hv⟩ := hd2
    exact step_deg2 M hnc hloop hdeg h8 v hv ih'
  push Not at hd2
  have hdeg03 : ∀ x, deg M x = 0 ∨ deg M x = 3 := fun x => by
    rcases hdeg x with h | h | h
    · exact Or.inl h
    · exact absurd h (hd2 x)
    · exact Or.inr h
  by_cases hpar : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ s(M.src e₁, M.dst e₁) = s(M.src e₂, M.dst e₂)
  · obtain ⟨e₁, e₂, he12, hp⟩ := hpar
    exact step_parallel M hnc hloop hdeg03 h8 e₁ e₂ he12 hp ih'
  push Not at hpar
  have hnp : ∀ e₁ e₂ : E, s(M.src e₁, M.dst e₁) = s(M.src e₂, M.dst e₂) → e₁ = e₂ := fun e₁ e₂ h => by
    by_contra hne; exact hpar e₁ e₂ hne h
  by_cases htri : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      (∃ e : E, s(M.src e, M.dst e) = s(a, b)) ∧
      (∃ e : E, s(M.src e, M.dst e) = s(b, c)) ∧
      (∃ e : E, s(M.src e, M.dst e) = s(c, a))
  · obtain ⟨a, b, c, hab, hbc, hca, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨eca, heca⟩⟩ := htri
    exact step_triangle M hnc hloop hnp hdeg03 h8 a b c hab hbc hca eab ebc eca heab hebc heca ih'
  push Not at htri
  exact step_base M hloop hnp
    (fun a b c hab hbc hca h1 h2 ⟨e, he⟩ => htri a b c hab hbc hca h1 h2 e he) hdeg03 h8

/-!  Bridge from `SimpleGraph` to `MGraph` -/

private lemma cross_walk {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) :
    u ∈ S → v ∉ S → ∃ e ∈ p.edges, ∃ x ∈ S, ∃ y, y ∉ S ∧ e = s(x, y) := by
  induction p with
  | nil => intro hu hv; exact absurd hu hv
  | @cons u w v huw p ih =>
    intro hu hv
    by_cases hw : w ∈ S
    · obtain ⟨e, he, hc⟩ := ih hw hv
      exact ⟨e, by simp [Walk.edges_cons, he], hc⟩
    · exact ⟨s(u, w), by simp [Walk.edges_cons], u, hu, w, hw, rfl⟩

theorem fourFlow_of_subcubic_le_8
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbr : G.IsBridgeless) (_hconn : G.Connected)
    (hmin : ∀ v, 2 ≤ G.degree v) (hsub : ∀ v, G.degree v ≤ 3)
    (_h2conn : ∀ v, (G.induce {u | u ≠ v}).Connected)
    (h8 : (Finset.univ.filter (fun v => Odd (G.degree v))).card ≤ 8) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let M : MGraph V E := ⟨fun e => e.1.out.1, fun e => e.1.out.2⟩
  have hgetPair : ∀ e : E, s(M.src e, M.dst e) = e.1 := fun e => Quot.out_eq e.1
  have hnl : ∀ e : E, M.src e ≠ M.dst e := by
    intro e heq
    have hadj : G.Adj (M.src e) (M.dst e) := by
      have hm := mem_edgeFinset.mp e.2
      rw [← hgetPair e] at hm
      exact hm
    exact hadj.ne heq
  have hhd_mem : ∀ (e : E) (x : V), halfDeg M e x = if x ∈ e.1 then 1 else 0 := by
    intro e x
    rw [halfDeg_eq_if_of_ne M e x (hnl e), ← hgetPair e]
    simp [Sym2.mem_iff, eq_comm]
  have hdeg_eq : ∀ x : V, deg M x = G.degree x := by
    intro x
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, deg]
    have h1 : (G.edgeFinset.filter (x ∈ ·)).card =
        (Finset.univ.filter (fun e : E => x ∈ e.1)).card := by
      refine Finset.card_bij (fun e he => ⟨e, (mem_filter.mp he).1⟩) ?_ ?_ ?_
      · intro e he; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro e he; exact ⟨e.1, mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩, Subtype.ext rfl⟩
    rw [h1, card_filter]
    apply sum_congr rfl; intro e _
    exact hhd_mem e x
  have hdeg023 : ∀ x, deg M x = 0 ∨ deg M x = 2 ∨ deg M x = 3 := by
    intro x; rw [hdeg_eq x]; have := hmin x; have := hsub x; omega
  have h8M : (Finset.univ.filter (fun x => deg M x = 3)).card ≤ 8 := by
    refine le_trans (card_le_card ?_) h8
    intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [hdeg_eq x] at hx; rw [hx]; exact ⟨1, rfl⟩
  have hnc : NoCutOne M := by
    intro S hcard1
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
    have he0m : e0 ∈ cutEdges M S := by rw [he0]; exact mem_singleton_self _
    have hdiff := (mem_filter.mp he0m).2
    have hadj : G.Adj (M.src e0) (M.dst e0) := by
      have hm := mem_edgeFinset.mp e0.2; rw [← hgetPair e0] at hm; exact hm
    have hnb : ¬ G.IsBridge s(M.src e0, M.dst e0) := hbr s(M.src e0, M.dst e0) hadj
    rw [isBridge_iff_forall_walk_mem_edges] at hnb
    push Not at hnb
    obtain ⟨p, hp⟩ := hnb
    have hcross : ∃ e ∈ p.edges, ∃ x ∈ S, ∃ y, y ∉ S ∧ e = s(x, y) := by
      by_cases hs : M.src e0 ∈ S
      · have hd : M.dst e0 ∉ S := fun hd => hdiff (propext ⟨fun _ => hd, fun _ => hs⟩)
        exact cross_walk S p hs hd
      · have hd : M.dst e0 ∈ S := by
          by_contra hd; exact hdiff (propext ⟨fun h => absurd h hs, fun h => absurd h hd⟩)
        obtain ⟨e, he, x, hx, y, hy, rfl⟩ := cross_walk S p.reverse hd hs
        exact ⟨s(x, y), by rwa [Walk.edges_reverse, List.mem_reverse] at he, x, hx, y, hy, rfl⟩
    obtain ⟨e, he_walk, x, hxS, y, hyS, rfl⟩ := hcross
    have he_mem : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr (p.edges_subset_edgeSet he_walk)
    set e' : E := ⟨s(x, y), he_mem⟩
    have he'_cut : e' ∈ cutEdges M S := by
      simp only [cutEdges, mem_filter, mem_univ, true_and]
      have hp' := hgetPair e'
      rcases Sym2.eq_iff.mp hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro h; exact hyS (h2 ▸ (of_eq_true (h ▸ eq_true (h1 ▸ hxS))))
      · intro h; exact hyS (h1 ▸ (of_eq_true (h.symm ▸ eq_true (h2 ▸ hxS))))
    rw [he0, mem_singleton] at he'_cut
    have heq : s(x, y) = s(M.src e0, M.dst e0) := by
      calc s(x, y) = e'.1 := rfl
        _ = e0.1 := congrArg Subtype.val he'_cut
        _ = s(M.src e0, M.dst e0) := (hgetPair e0).symm
    exact hp (heq ▸ he_walk)
  obtain ⟨c, hc2, hc0⟩ := exists_fourFlow (Fintype.card E) E M rfl hnc hdeg023 h8M
  let S : Finset (Sym2 V) :=
    (Finset.univ.filter (fun e : E => c e ≠ 2)).image Subtype.val
  let T : Finset (Sym2 V) :=
    (Finset.univ.filter (fun e : E => c e ≠ 0)).image Subtype.val
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨x, _, rfl⟩ := mem_image.mp he; exact x.2
  · intro e he; obtain ⟨x, _, rfl⟩ := mem_image.mp he; exact x.2
  · ext e
    simp only [S, T, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.2
    · intro he
      have hc3 : c ⟨e, he⟩ ≠ 2 ∨ c ⟨e, he⟩ ≠ 0 := by
        generalize c ⟨e, he⟩ = k; fin_cases k <;> decide
      rcases hc3 with h | h
      · exact Or.inl ⟨⟨e, he⟩, h, rfl⟩
      · exact Or.inr ⟨⟨e, he⟩, h, rfl⟩
  · intro x
    have heq : (S.filter (x ∈ ·)).card = incCount M (fun e => c e ≠ 2) x := by
      unfold incCount
      have h1 : (S.filter (x ∈ ·)).card =
          (Finset.univ.filter (fun e : E => c e ≠ 2 ∧ x ∈ e.1)).card := by
        refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
        · obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact y.2
        · intro e he
          obtain ⟨hS, hx⟩ := mem_filter.mp he
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hS
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, hx⟩
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro e he
          obtain ⟨hc, hx⟩ := (mem_filter.mp he).2
          exact ⟨e.1, mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩, hx⟩, Subtype.ext rfl⟩
      rw [h1, card_filter]
      apply sum_congr rfl; intro e _
      rw [hhd_mem e x]
      split_ifs <;> simp_all
    rw [heq]; exact hc2 x
  · intro x
    have heq : (T.filter (x ∈ ·)).card = incCount M (fun e => c e ≠ 0) x := by
      unfold incCount
      have h1 : (T.filter (x ∈ ·)).card =
          (Finset.univ.filter (fun e : E => c e ≠ 0 ∧ x ∈ e.1)).card := by
        refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
        · obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_filter.mp he).1; exact y.2
        · intro e he
          obtain ⟨hT, hx⟩ := mem_filter.mp he
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hT
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, hx⟩
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro e he
          obtain ⟨hc, hx⟩ := (mem_filter.mp he).2
          exact ⟨e.1, mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩, hx⟩, Subtype.ext rfl⟩
      rw [h1, card_filter]
      apply sum_congr rfl; intro e _
      rw [hhd_mem e x]
      split_ifs <;> simp_all
    rw [heq]; exact hc0 x

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ hbr hconn hmin hsub h2conn h8
  exact OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H1.fourFlow_of_subcubic_le_8
    V G hbr hconn hmin hsub h2conn h8
