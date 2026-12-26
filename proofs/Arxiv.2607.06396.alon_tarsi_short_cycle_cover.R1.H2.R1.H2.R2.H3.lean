import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2

-- Averaging argument from the Petersen reduction by @sovrana.
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

private theorem pullback_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pcov : Fin 10 → Fin 4 → Finset (Fin 15))
    (pcov_cover : ∀ j x, ∃ i, x ∈ pcov j i)
    (pcov_uniform : ∀ x, ∑ j, (univ.filter (fun i => x ∈ pcov j i)).card = 14)
    (φ : Sym2 V → Fin 15)
    (hev : ∀ j i v, Even ((G.edgeFinset.filter (fun e => φ e ∈ pcov j i)).filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      5 * Arxiv.«2607.06396».totalLength C ≤ 7 * G.edgeFinset.card := by
  classical
  set n : Fin 15 → ℕ := fun x => (G.edgeFinset.filter (fun e => φ e = x)).card with hn
  set F : Fin 10 → Fin 4 → Finset (Sym2 V) :=
    fun j i => G.edgeFinset.filter (fun e => φ e ∈ pcov j i) with hF
  have hFsub : ∀ j i, F j i ⊆ G.edgeFinset := fun j i => filter_subset _ _
  have hFev : ∀ j i v, Even ((F j i).filter (v ∈ ·)).card :=
    fun j i => hev j i
  have hFcard : ∀ j i, (F j i).card = ∑ x, if x ∈ pcov j i then n x else 0 := by
    intro j i
    rw [card_eq_sum_card_fiberwise (s := F j i) (f := φ) (t := pcov j i)
      (fun e he => by simpa using (mem_filter.mp he).2),
      ← sum_filter, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro x hx
    simp only [hn, hF]; congr 1; ext e; simp only [mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hx⟩, b⟩
  have hcovj : ∀ j, ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      Arxiv.«2607.06396».totalLength C ≤ ∑ i, (F j i).card := by
    intro j
    obtain ⟨C0, c0, l0⟩ := even_set_cover G (F j 0) (hFsub j 0) (hFev j 0)
    obtain ⟨C1, c1, l1⟩ := even_set_cover G (F j 1) (hFsub j 1) (hFev j 1)
    obtain ⟨C2, c2, l2⟩ := even_set_cover G (F j 2) (hFsub j 2) (hFev j 2)
    obtain ⟨C3, c3, l3⟩ := even_set_cover G (F j 3) (hFsub j 3) (hFev j 3)
    refine ⟨C0 + C1 + C2 + C3, ?_, ?_⟩
    · intro e he
      obtain ⟨i, hi⟩ := pcov_cover j (φ e)
      have hei : e ∈ F j i := mem_filter.mpr ⟨he, hi⟩
      fin_cases i
      · obtain ⟨c, hc, hce⟩ := c0 e hei; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := c1 e hei; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := c2 e hei; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := c3 e hei; exact ⟨c, by simp [hc], hce⟩
    · simp only [Arxiv.«2607.06396».totalLength_add, Fin.sum_univ_four]
      omega
  have hx : ∀ x, ∑ j : Fin 10, ∑ i : Fin 4, (if x ∈ pcov j i then n x else 0) = n x * 14 := by
    intro x
    rw [← pcov_uniform x, mul_sum]
    apply sum_congr rfl; intro j _
    rw [card_filter, mul_sum]
    apply sum_congr rfl; intro i _
    split_ifs <;> simp
  have hE : ∑ x, n x = G.edgeFinset.card :=
    (card_eq_sum_card_fiberwise (s := G.edgeFinset) (f := φ) (t := univ)
    (fun e _ => by simp)).symm
  have hsum : ∑ j, ∑ i, (F j i).card = 14 * G.edgeFinset.card := by
    simp only [hFcard]
    rw [sum_congr rfl (fun j _ => sum_comm), sum_comm]
    simp only [hx]
    rw [← sum_mul, hE, mul_comm]
  choose C hC hL using hcovj
  by_contra hno
  push Not at hno
  have hlt : ∀ j ∈ (univ : Finset (Fin 10)), 7 * G.edgeFinset.card < 5 * ∑ i, (F j i).card :=
    fun j _ => lt_of_lt_of_le (hno (C j) (hC j)) (Nat.mul_le_mul_left 5 (hL j))
  have := sum_lt_sum_of_nonempty univ_nonempty hlt
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, hsum] at this
  omega

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2.H3 := by
  intro V _ _ G _ T φ hcover hbalance hparity
  exact pullback_cover G T hcover hbalance φ hparity
