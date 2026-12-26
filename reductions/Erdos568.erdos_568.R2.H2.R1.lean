import OMAReductions.R_Erdos568_erdos_568_R2
import Mathlib

/-!
A quadratic Ramsey bound closes every sufficiently small high minimum-degree
core, not only the cores removed by bounded-degree greedy restoration.
The restoration and induced degree calculations are from the parent
(see the parent reduction). The remaining core must exceed
the quadratic Ramsey size threshold.
-/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos568_erdos_568_R2_H2_R1
open OMA.R_Erdos568_erdos_568_R2

/-- The numerical Ramsey bound applies to arbitrary finite vertex types,
and a blue complete graph contains any target of that order. -/
def H1 : Prop :=
  ∀ (V U W : Type) [Fintype V] [Fintype U] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph U) (R : SimpleGraph W),
    graphRamsey G (completeGraph (Fin (Fintype.card U))) ≤ Fintype.card W →
    G.IsContained R ∨ H.IsContained Rᶜ

/-- Only cores beyond the quadratic Ramsey threshold remain. The constant
and the threshold can be chosen before the edge budget is specified. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a : ℝ),
    0 < a →
    (∀ n : ℕ, (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ a * (n : ℝ) ^ 2) →
    ∀ L : ℕ, ∃ t ≥ max L 1, ∀ (m : ℕ) (U W : Type) [Fintype U] [Fintype W]
        (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      (∑ x, H.degree x) ≤ m →
      (∀ x, t ≤ H.degree x) →
      (t + 1) * m ≤ Fintype.card W →
      (∀ x, R.degree x ≤ m) →
      (Fintype.card W : ℝ) < a * (Fintype.card U : ℝ) ^ 2 →
      G.IsContained R ∨ H.IsContained Rᶜ

theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R2.H2 := by
  intro h1 h2 V _ G hK L
  obtain ⟨a, ha, hb⟩ := hK
  obtain ⟨t, ht, hc⟩ := h2 V G a ha hb L
  refine ⟨t, (le_max_left L 1).trans ht, ?_⟩
  intro m U W _ _ H R _ _ hsum hdeg hN hR
  by_cases hg : G.IsContained R
  · exact Or.inl hg
  right
  have tpos : 1 ≤ t := (le_max_right L 1).trans ht
  have hu : Fintype.card U ≤ m := calc
    _ = ∑ _x : U, 1 := by simp
    _ ≤ ∑ x, H.degree x := sum_le_sum fun x _ => tpos.trans (hdeg x)
    _ ≤ m := hsum
  by_cases hm : m = 0
  · have hzero : Fintype.card U = 0 := by omega
    have hn : graphRamsey G (completeGraph (Fin (Fintype.card U))) ≤ Fintype.card W := by
      rw [hzero]
      have hh := hb 0
      have hh' : (graphRamsey G (completeGraph (Fin 0)) : ℝ) ≤ 0 := by simpa using hh
      exact (by exact_mod_cast hh' : graphRamsey G (completeGraph (Fin 0)) ≤ 0).trans (Nat.zero_le _)
    exact (h1 V U W G H R hn).resolve_left hg
  refine embed_core H R (Nat.pos_of_ne_zero hm) hu hN hR ?_
  intro s hs
  by_cases hsmall : a * (Fintype.card (s : Set U) : ℝ) ^ 2 ≤ (Fintype.card W : ℝ)
  · have hh := (hb (Fintype.card (s : Set U))).trans hsmall
    exact (h1 V (s : Set U) W G (H.induce (s : Set U)) R (by exact_mod_cast hh)).resolve_left hg
  · exact (hc m (s : Set U) W (H.induce (s : Set U)) R
      ((restrict_sum H s).trans hsum)
      (fun x => by rw [restrict_degree]; exact hs x.val x.property)
      hN hR (lt_of_not_ge hsmall)).resolve_left hg

end OMA.R_Erdos568_erdos_568_R2_H2_R1
