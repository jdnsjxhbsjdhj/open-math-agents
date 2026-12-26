import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1
import Mathlib

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R2.H3.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
# Alon-Tarsi subcubic core with a degree-2 vertex: Petersen flows, sharpened near-4-flows, and odd-vertex lower bound

Starting from `R1.H2.R2.H3.R1.H2`, we prove directly:
* Petersen cycle-space pullback (`cover_of_petersen_flow`, Jaeger averaging over ten 21-covers
  using each Petersen edge exactly 14 times): any edge map `φ : Sym2 V → Fin 15` pulling back
  the 6 basis cycles of the Petersen graph to even edge sets of `G` yields a cycle cover of
  total length at most `7/5 |E(G)|`.
* Sharpened near-4-flow bound (`cover_of_sharp_near_two_even`): even sets `S`, `T` and cycles `D`
  covering `E \ (S ∪ T)` with `15 * totalLength D ≤ |E| + 20 * |E \ (S ∪ T)|`.
* Short three-even-subgraph bound (`cover_of_three_even`): three even sets covering `E` of total
  size at most `7/5 |E|`.

We split the remaining work into:
* `H1`: classical and provable: every bridgeless, connected, 2-vertex-connected subcubic graph
  with at most 8 odd-degree vertices admits a 4-flow.
* `H2`: the tightened open core with at least 10 odd-degree vertices and excluding Petersen
  flows, sharpened near-4-flows, and short three-even-subgraph covers.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1

/-- Classical (provable): every bridgeless, connected, 2-vertex-connected subcubic graph with
at most 8 odd-degree vertices admits a 4-flow (two even edge sets covering all edges). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ 3) →
    (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (Finset.univ.filter (fun v => Odd (G.degree v))).card ≤ 8 →
      ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

/-- Tightened open core: subcubic non-supereulerian 2-connected bridgeless graphs with a degree-2
vertex, at least 10 odd-degree vertices, no sharpened near-4-flow, no short three-even-subgraph
cover, and no Petersen cycle-space flow. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ 3) →
    (∃ v, G.degree v = 2) → (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
    10 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    (¬ ∃ S₁ S₂ S₃ : Finset (Sym2 V),
      S₁ ⊆ G.edgeFinset ∧ S₂ ⊆ G.edgeFinset ∧ S₃ ⊆ G.edgeFinset ∧
      S₁ ∪ S₂ ∪ S₃ = G.edgeFinset ∧
      (∀ v, Even (S₁.filter (v ∈ ·)).card) ∧ (∀ v, Even (S₂.filter (v ∈ ·)).card) ∧
      (∀ v, Even (S₃.filter (v ∈ ·)).card) ∧
      5 * (#S₁ + #S₂ + #S₃) ≤ 7 * #G.edgeFinset) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ b)).filter (v ∈ ·)).card) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

lemma even_xor_filter {α : Type*} [DecidableEq α] (U : Finset α)
    (p q : α → Bool)
    (hp : Even (U.filter (fun x => p x = true)).card)
    (hq : Even (U.filter (fun x => q x = true)).card) :
    Even (U.filter (fun x => xor (p x) (q x) = true)).card := by
  set A := U.filter (fun x => p x = true)
  set B := U.filter (fun x => q x = true)
  set Z := U.filter (fun x => xor (p x) (q x) = true)
  have hZ : Z = (A \ B) ∪ (B \ A) := by
    ext x
    simp only [Z, A, B, mem_filter, mem_union, mem_sdiff]
    cases p x <;> cases q x <;> simp
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_sdiff] at h1 h2
    exact h1.2 h2.1
  have h1 : A.card = (A \ B).card + (A ∩ B).card := (card_sdiff_add_card_inter A B).symm
  have h2 : B.card = (B \ A).card + (A ∩ B).card := by
    rw [inter_comm]; exact (card_sdiff_add_card_inter B A).symm
  have h3 : Z.card = (A \ B).card + (B \ A).card := by
    rw [hZ, card_union_of_disjoint hdisj]
  rcases hp with ⟨a, ha⟩
  rcases hq with ⟨b, hb⟩
  exact ⟨a + b - (A ∩ B).card, by omega⟩

lemma petersen_kernel_ok :
    let pBasis : Fin 6 → Fin 15 → Bool
      | 0, e => e ∈ ([10, 11, 12, 13, 14] : List (Fin 15))
      | 1, e => e ∈ ([5, 6, 8, 10, 11] : List (Fin 15))
      | 2, e => e ∈ ([7, 8, 9, 10, 11, 14] : List (Fin 15))
      | 3, e => e ∈ ([1, 2, 9, 10, 14] : List (Fin 15))
      | 4, e => e ∈ ([0, 2, 3, 6, 10] : List (Fin 15))
      | 5, e => e ∈ ([0, 2, 4, 10, 13, 14] : List (Fin 15))
    let pSpan : Fin 64 → Fin 15 → Bool := fun m e =>
      (List.finRange 6).foldl
        (fun acc i => xor acc (((m.val >>> i.val) % 2 == 1) && pBasis i e)) false
    let pCombo : Fin 10 → Fin 4 → Fin 64
      | 0, 0 => 30 | 0, 1 => 33 | 0, 2 => 8  | 0, 3 => 3
      | 1, 0 => 30 | 1, 1 => 9  | 1, 2 => 48 | 1, 3 => 2
      | 2, 0 => 24 | 2, 1 => 33 | 2, 2 => 2  | 2, 3 => 5
      | 3, 0 => 45 | 3, 1 => 16 | 3, 2 => 6  | 3, 3 => 1
      | 4, 0 => 40 | 4, 1 => 16 | 4, 2 => 51 | 4, 3 => 4
      | 5, 0 => 40 | 5, 1 => 14 | 5, 2 => 51 | 5, 3 => 1
      | 6, 0 => 40 | 6, 1 => 12 | 6, 2 => 49 | 6, 3 => 6
      | 7, 0 => 18 | 7, 1 => 8  | 7, 2 => 48 | 7, 3 => 5
      | 8, 0 => 16 | 8, 1 => 12 | 8, 2 => 54 | 8, 3 => 1
      | 9, 0 => 32 | 9, 1 => 12 | 9, 2 => 51 | 9, 3 => 6
    (∀ (k : Fin 10) (e : Fin 15), ∃ j : Fin 4, pSpan (pCombo k j) e = true) ∧
    (∀ e : Fin 15,
      (∑ k : Fin 10, ∑ j : Fin 4, if pSpan (pCombo k j) e = true then 1 else 0) = 14) := by
  decide +kernel

lemma cover_of_petersen_flow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : Sym2 V → Fin 15)
    (hφ_list : ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ b)).filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  let pBasis : Fin 6 → Fin 15 → Bool
    | 0, e => e ∈ ([10, 11, 12, 13, 14] : List (Fin 15))
    | 1, e => e ∈ ([5, 6, 8, 10, 11] : List (Fin 15))
    | 2, e => e ∈ ([7, 8, 9, 10, 11, 14] : List (Fin 15))
    | 3, e => e ∈ ([1, 2, 9, 10, 14] : List (Fin 15))
    | 4, e => e ∈ ([0, 2, 3, 6, 10] : List (Fin 15))
    | 5, e => e ∈ ([0, 2, 4, 10, 13, 14] : List (Fin 15))
  let pSpan : Fin 64 → Fin 15 → Bool := fun m e =>
    (List.finRange 6).foldl
      (fun acc i => xor acc (((m.val >>> i.val) % 2 == 1) && pBasis i e)) false
  let pCombo : Fin 10 → Fin 4 → Fin 64
    | 0, 0 => 30 | 0, 1 => 33 | 0, 2 => 8  | 0, 3 => 3
    | 1, 0 => 30 | 1, 1 => 9  | 1, 2 => 48 | 1, 3 => 2
    | 2, 0 => 24 | 2, 1 => 33 | 2, 2 => 2  | 2, 3 => 5
    | 3, 0 => 45 | 3, 1 => 16 | 3, 2 => 6  | 3, 3 => 1
    | 4, 0 => 40 | 4, 1 => 16 | 4, 2 => 51 | 4, 3 => 4
    | 5, 0 => 40 | 5, 1 => 14 | 5, 2 => 51 | 5, 3 => 1
    | 6, 0 => 40 | 6, 1 => 12 | 6, 2 => 49 | 6, 3 => 6
    | 7, 0 => 18 | 7, 1 => 8  | 7, 2 => 48 | 7, 3 => 5
    | 8, 0 => 16 | 8, 1 => 12 | 8, 2 => 54 | 8, 3 => 1
    | 9, 0 => 32 | 9, 1 => 12 | 9, 2 => 51 | 9, 3 => 6
  obtain ⟨hcov_k, hmult_k⟩ := petersen_kernel_ok
  have hφ : ∀ (i : Fin 6) (v : V),
      Even ((G.edgeFinset.filter (fun e => pBasis i (φ e) = true)).filter (v ∈ ·)).card := by
    intro i v
    fin_cases i
    · simpa only [pBasis, decide_eq_true_eq] using hφ_list [10,11,12,13,14] (by simp) v
    · simpa only [pBasis, decide_eq_true_eq] using hφ_list [5,6,8,10,11] (by simp) v
    · simpa only [pBasis, decide_eq_true_eq] using hφ_list [7,8,9,10,11,14] (by simp) v
    · simpa only [pBasis, decide_eq_true_eq] using hφ_list [1,2,9,10,14] (by simp) v
    · simpa only [pBasis, decide_eq_true_eq] using hφ_list [0,2,3,6,10] (by simp) v
    · simpa only [pBasis, decide_eq_true_eq] using hφ_list [0,2,4,10,13,14] (by simp) v
  have hfold : ∀ (m : Fin 64) (l : List (Fin 6)) (init : Sym2 V → Bool),
      (∀ v : V, Even ((G.edgeFinset.filter (v ∈ ·)).filter (fun e => init e = true)).card) →
      ∀ v : V, Even ((G.edgeFinset.filter (v ∈ ·)).filter
        (fun e => l.foldl
          (fun acc i => xor acc (((m.val >>> i.val) % 2 == 1) && pBasis i (φ e)))
          (init e) = true)).card := by
    intro m l
    induction l with
    | nil => intro init hinit v; exact hinit v
    | cons i tl ih =>
      intro init hinit v
      apply ih (fun e => xor (init e) (((m.val >>> i.val) % 2 == 1) && pBasis i (φ e))) _ v
      intro w
      apply even_xor_filter (G.edgeFinset.filter (w ∈ ·)) init
        (fun e => ((m.val >>> i.val) % 2 == 1) && pBasis i (φ e)) (hinit w)
      by_cases hbit : ((m.val >>> i.val) % 2 == 1) = true
      · simp only [hbit, Bool.true_and]
        have hcomm : (G.edgeFinset.filter (w ∈ ·)).filter (fun e => pBasis i (φ e) = true) =
            (G.edgeFinset.filter (fun e => pBasis i (φ e) = true)).filter (w ∈ ·) := by
          ext e; simp only [mem_filter]; tauto
        rw [hcomm]; exact hφ i w
      · have hf : ((m.val >>> i.val) % 2 == 1) = false := Bool.eq_false_iff.mpr hbit
        simp [hf]
  let S : Fin 10 → Fin 4 → Finset (Sym2 V) :=
    fun k j => G.edgeFinset.filter (fun e => pSpan (pCombo k j) (φ e) = true)
  have hsub : ∀ k j, S k j ⊆ G.edgeFinset := fun k j => filter_subset _ _
  have hev : ∀ k j v, Even ((S k j).filter (v ∈ ·)).card := by
    intro k j v
    have hcomm : (S k j).filter (v ∈ ·) =
        (G.edgeFinset.filter (v ∈ ·)).filter (fun e => pSpan (pCombo k j) (φ e) = true) := by
      ext e; simp only [S, mem_filter]; tauto
    rw [hcomm]
    exact hfold (pCombo k j) (List.finRange 6) (fun _ => false) (fun _ => by simp) v
  have hex : ∀ k : Fin 10, ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      Arxiv.«2607.06396».totalLength C ≤ ∑ j : Fin 4, (S k j).card := by
    intro k
    obtain ⟨C0, h0, l0⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover
        G (S k 0) (hsub k 0) (hev k 0)
    obtain ⟨C1, h1, l1⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover
        G (S k 1) (hsub k 1) (hev k 1)
    obtain ⟨C2, h2, l2⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover
        G (S k 2) (hsub k 2) (hev k 2)
    obtain ⟨C3, h3, l3⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover
        G (S k 3) (hsub k 3) (hev k 3)
    refine ⟨C0 + C1 + C2 + C3, ?_, ?_⟩
    · intro e he
      obtain ⟨j, hj⟩ := hcov_k k (φ e)
      have hes : e ∈ S k j := mem_filter.mpr ⟨he, hj⟩
      fin_cases j
      · obtain ⟨c, hc, hce⟩ := h0 e hes; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := h1 e hes; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := h2 e hes; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := h3 e hes; exact ⟨c, by simp [hc], hce⟩
    · simp only [Arxiv.«2607.06396».totalLength_add, Fin.sum_univ_four]
      omega
  choose Cov hCov hlen using hex
  have hsum : ∑ k : Fin 10, Arxiv.«2607.06396».totalLength (Cov k) ≤ 14 * #G.edgeFinset := by
    calc ∑ k : Fin 10, Arxiv.«2607.06396».totalLength (Cov k)
        ≤ ∑ k : Fin 10, ∑ j : Fin 4, (S k j).card := sum_le_sum (fun k _ => hlen k)
      _ = ∑ k : Fin 10, ∑ j : Fin 4, ∑ e ∈ G.edgeFinset,
            if pSpan (pCombo k j) (φ e) = true then 1 else 0 := by
          apply sum_congr rfl; intro k _
          apply sum_congr rfl; intro j _
          exact card_filter _ _
      _ = ∑ k : Fin 10, ∑ e ∈ G.edgeFinset, ∑ j : Fin 4,
            if pSpan (pCombo k j) (φ e) = true then 1 else 0 := by
          apply sum_congr rfl; intro k _
          exact sum_comm
      _ = ∑ e ∈ G.edgeFinset, ∑ k : Fin 10, ∑ j : Fin 4,
            if pSpan (pCombo k j) (φ e) = true then 1 else 0 := sum_comm
      _ = ∑ _e ∈ G.edgeFinset, 14 := by
          apply sum_congr rfl; intro e _
          exact hmult_k (φ e)
      _ = 14 * #G.edgeFinset := by
          rw [sum_const, smul_eq_mul, mul_comm]
  have hmin : ∃ k : Fin 10, 10 * Arxiv.«2607.06396».totalLength (Cov k) ≤ 14 * #G.edgeFinset := by
    by_contra hall
    push Not at hall
    have hgt : ∑ _k : Fin 10, 14 * #G.edgeFinset <
        ∑ k : Fin 10, 10 * Arxiv.«2607.06396».totalLength (Cov k) := by
      apply Finset.sum_lt_sum_of_nonempty univ_nonempty
      intro k _
      exact hall k
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hgt
    omega
  obtain ⟨k, hk⟩ := hmin
  refine ⟨Cov k, hCov k, ?_⟩
  have h57 : 5 * Arxiv.«2607.06396».totalLength (Cov k) ≤ 7 * #G.edgeFinset := by omega
  exact (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G (Cov k)).mpr h57

lemma cover_of_sharp_near_two_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset (Sym2 V)) (D : Multiset (Cycle G))
    (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hSe : ∀ v, Even (S.filter (v ∈ ·)).card) (hTe : ∀ v, Even (T.filter (v ∈ ·)).card)
    (hD : ∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges)
    (hbound : 15 * Arxiv.«2607.06396».totalLength D ≤
      #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  obtain ⟨C, hC, hl⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.cover_of_near_two_even
      G S T hS hT hSe hTe D hD
  have hUsub : S ∪ T ⊆ G.edgeFinset := union_subset hS hT
  have hpart : #(S ∪ T) + #(G.edgeFinset \ (S ∪ T)) = #G.edgeFinset := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card hUsub
  have h57 : 5 * Arxiv.«2607.06396».totalLength C ≤ 7 * #G.edgeFinset := by omega
  exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G C).mpr h57⟩

lemma cover_of_three_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₁ S₂ S₃ : Finset (Sym2 V))
    (h1 : S₁ ⊆ G.edgeFinset) (h2 : S₂ ⊆ G.edgeFinset) (h3 : S₃ ⊆ G.edgeFinset)
    (hU : S₁ ∪ S₂ ∪ S₃ = G.edgeFinset)
    (he1 : ∀ v, Even (S₁.filter (v ∈ ·)).card)
    (he2 : ∀ v, Even (S₂.filter (v ∈ ·)).card)
    (he3 : ∀ v, Even (S₃.filter (v ∈ ·)).card)
    (hsz : 5 * (#S₁ + #S₂ + #S₃) ≤ 7 * #G.edgeFinset) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  obtain ⟨C1, hc1, l1⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₁ h1 he1
  obtain ⟨C2, hc2, l2⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₂ h2 he2
  obtain ⟨C3, hc3, l3⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₃ h3 he3
  refine ⟨C1 + C2 + C3, ?_, ?_⟩
  · intro e he
    rw [← hU, mem_union, mem_union] at he
    rcases he with (he | he) | he
    · obtain ⟨c, hc, hce⟩ := hc1 e he; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc2 e he; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc3 e he; exact ⟨c, by simp [hc], hce⟩
  · have h57 : 5 * Arxiv.«2607.06396».totalLength (C1 + C2 + C3) ≤ 7 * #G.edgeFinset := by
      simp only [Arxiv.«2607.06396».totalLength_add]
      omega
    exact (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G (C1 + C2 + C3)).mpr h57

lemma even_card_odd_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Even (Finset.univ.filter (fun v => Odd (G.degree v))).card := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hmod : (∑ v : V, G.degree v) % 2 = (Finset.univ.filter (fun v => Odd (G.degree v))).card % 2 := by
    have h1 : ∀ s : Finset V, (∑ v ∈ s, G.degree v) % 2 =
        (s.filter (fun v => Odd (G.degree v))).card % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, filter_insert]
        by_cases ho : Odd (G.degree a)
        · rw [if_pos ho, card_insert_of_notMem (by simp [ha])]
          rcases ho with ⟨k, hk⟩
          omega
        · rw [if_neg ho]
          have hev : Even (G.degree a) := Nat.not_odd_iff_even.mp ho
          rcases hev with ⟨k, hk⟩
          omega
    exact h1 Finset.univ
  rw [Nat.even_iff] at hsum ⊢
  omega

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 V _ _ G _ hbr hconn hmin hsub hdeg2 h2conn _hind hnsup _h4odd hno4 _hnonear
  by_cases hpf : ∃ φ : Sym2 V → Fin 15, ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ b)).filter (v ∈ ·)).card
  · obtain ⟨φ, hφ⟩ := hpf
    exact cover_of_petersen_flow G φ hφ
  by_cases hsharp : ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))
  · obtain ⟨S, T, D, hS, hT, hSe, hTe, hD, hb⟩ := hsharp
    exact cover_of_sharp_near_two_even G S T D hS hT hSe hTe hD hb
  by_cases h3e : ∃ S₁ S₂ S₃ : Finset (Sym2 V),
      S₁ ⊆ G.edgeFinset ∧ S₂ ⊆ G.edgeFinset ∧ S₃ ⊆ G.edgeFinset ∧
      S₁ ∪ S₂ ∪ S₃ = G.edgeFinset ∧
      (∀ v, Even (S₁.filter (v ∈ ·)).card) ∧ (∀ v, Even (S₂.filter (v ∈ ·)).card) ∧
      (∀ v, Even (S₃.filter (v ∈ ·)).card) ∧
      5 * (#S₁ + #S₂ + #S₃) ≤ 7 * #G.edgeFinset
  · obtain ⟨S₁, S₂, S₃, hs1, hs2, hs3, hU, he1, he2, he3, hsz⟩ := h3e
    exact cover_of_three_even G S₁ S₂ S₃ hs1 hs2 hs3 hU he1 he2 he3 hsz
  have hgt8 : ¬ (Finset.univ.filter (fun v => Odd (G.degree v))).card ≤ 8 := fun hle =>
    hno4 (h1 V G hbr hconn hmin hsub h2conn hle)
  have h10odd : 10 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card := by
    rcases even_card_odd_degree G with ⟨m, hm⟩
    omega
  exact h2 V G hbr hconn hmin hsub hdeg2 h2conn hnsup h10odd hsharp h3e hpf

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1
