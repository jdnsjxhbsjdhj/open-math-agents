import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2
import Mathlib

/-! Correct parity with a sparse deletion, then trim to the exact packing budget. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

open Finset SimpleGraph
open scoped Classical

/-- Exact packing in an almost regular dense host with controlled codegrees. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1 / 1000 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
        (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
        S ⊆ Icc 2 n → 7 * n / 8 ≤ S.card →
        (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
        (∑ k ∈ S, (k - 1)) = H.edgeFinset.card →
        ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
        (∀ v : Fin n, |(H.degree v : ℝ) - a * n| ≤ 8 * η * n) →
        (∀ u v : Fin n, u ≠ v →
          |((univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) -
            a ^ 2 * n| ≤ 20 * η * n) →
        ∃ f : (k : S) → Fin k → Fin n,
          (∀ k : S, Function.Injective (f k)) ∧
          (∀ k l : S, (k : ℕ) < (l : ℕ) →
            Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
          (⨆ k : S, (T k).map (f k)) = H

/-- Delete a graph of maximum degree three to make the complement even. -/
def H2 : Prop :=
  ∀ (n : ℕ), 40 ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ v : Fin n, 9 * n ≤ 10 * G.degree v) →
    ∃ B : SimpleGraph (Fin n), B ≤ G ∧ B.edgeFinset.card ≤ n ∧
      (∀ v : Fin n, B.degree v ≤ 3) ∧ (∀ v : Fin n, Even ((G \ B)ᶜ.degree v))

/-- Extend the deletion to the exact edge budget while preserving parity. -/
def H3 : Prop :=
  ∀ (n c m : ℕ), 40 ≤ n → 4 ≤ c → 20 * c ≤ n → 8 * m ≤ (c - 1) * n →
    ∀ G B : SimpleGraph (Fin n), B ≤ G →
      (∀ v : Fin n, 9 * n ≤ 10 * G.degree v) →
      (∀ v : Fin n, B.degree v ≤ c) →
      (∀ v : Fin n, Even ((G \ B)ᶜ.degree v)) →
      B.edgeFinset.card + 3 ≤ m →
      ∃ L : SimpleGraph (Fin n), L ≤ G ∧ L.edgeFinset.card = m ∧
        (∀ v : Fin n, L.degree v ≤ c) ∧ (∀ v : Fin n, Even ((G \ L)ᶜ.degree v))

lemma degree_congr {n : ℕ} {G B : SimpleGraph (Fin n)} (v : Fin n)
    {fg : Fintype (G.neighborSet v)} {fb : Fintype (B.neighborSet v)} (h : G = B) :
    @SimpleGraph.degree _ G v fg = @SimpleGraph.degree _ B v fb := by
  cases h
  rw [show fg = fb from Subsingleton.elim fg fb]

lemma edge_count_congr {n : ℕ} {G B : SimpleGraph (Fin n)}
    {fg : Fintype G.edgeSet} {fb : Fintype B.edgeSet} (h : G = B) :
    (@SimpleGraph.edgeFinset _ G fg).card = (@SimpleGraph.edgeFinset _ B fb).card := by
  cases h
  rw [show fg = fb from Subsingleton.elim fg fb]

lemma degree_union {n : ℕ} {G B : SimpleGraph (Fin n)} (h : Disjoint G B) (v : Fin n)
    [Fintype (G.neighborSet v)] [Fintype (B.neighborSet v)]
    [Fintype ((G ⊔ B).neighborSet v)] :
    (G ⊔ B).degree v = G.degree v + B.degree v := by
  simp only [← card_neighborFinset_eq_degree]
  rw [neighborFinset_sup_of_disjoint (v := v) h, card_disjUnion]

lemma edge_count_union {n : ℕ} {G B : SimpleGraph (Fin n)} (h : Disjoint G B)
    [Fintype G.edgeSet] [Fintype B.edgeSet] [Fintype (G ⊔ B).edgeSet] :
    (G ⊔ B).edgeFinset.card = G.edgeFinset.card + B.edgeFinset.card := by
  rw [edgeFinset_sup, card_union_of_disjoint (disjoint_edgeFinset.mpr h)]

lemma compl_difference {n : ℕ} {G B : SimpleGraph (Fin n)} (h : B ≤ G) :
    (G \ B)ᶜ = Gᶜ ⊔ B := by
  ext u v
  change (u ≠ v ∧ ¬ (G.Adj u v ∧ ¬ B.Adj u v)) ↔ (u ≠ v ∧ ¬ G.Adj u v) ∨ B.Adj u v
  by_cases h₁ : G.Adj u v <;> by_cases h₂ : B.Adj u v
  · simp [h₁, h₂, h₂.ne]
  · simp [h₁, h₂]
  · exact False.elim (h₁ (h h₂))
  · simp [h₁, h₂]

lemma compl_disjoint_subgraph {n : ℕ} {G B : SimpleGraph (Fin n)} (h : B ≤ G) :
    Disjoint Gᶜ B := by
  rw [← disjoint_edgeSet, Set.disjoint_left, Sym2.forall]
  intro u v hu hv
  exact hu.2 (h hv)

lemma degree_compl_difference {n : ℕ} {G B : SimpleGraph (Fin n)} (h : B ≤ G) (v : Fin n)
    [Fintype (Gᶜ.neighborSet v)] [Fintype (B.neighborSet v)]
    [Fintype ((G \ B)ᶜ.neighborSet v)] :
    (G \ B)ᶜ.degree v = Gᶜ.degree v + B.degree v :=
  calc
    _ = (Gᶜ ⊔ B).degree v := degree_congr v (compl_difference h)
    _ = _ := degree_union (compl_disjoint_subgraph h) v

lemma fresh_vertex {n : ℕ} (G : SimpleGraph (Fin n)) (A bad : Finset (Fin n))
    (h : bad.card + ∑ u ∈ A, (n - G.degree u) < n) :
    ∃ w : Fin n, w ∉ bad ∧ ∀ u ∈ A, G.Adj u w := by
  let forbidden := A.biUnion fun u => univ \ G.neighborFinset u
  have hc : forbidden.card ≤ ∑ u ∈ A, (n - G.degree u) := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro u _
    rw [card_sdiff_of_subset (subset_univ _)]
    simp
  have hlt : (bad ∪ forbidden).card < (univ : Finset (Fin n)).card := by
    simp only [card_univ, Fintype.card_fin]
    exact (card_union_le (s := bad) (t := forbidden)).trans_lt (by omega)
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨w, fun hb => hw (mem_union_left _ hb), fun u hu => ?_⟩
  rw [← mem_neighborFinset G u w]
  by_contra hn
  exact hw (mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨mem_univ _, hn⟩⟩))

lemma degree_difference {n : ℕ} {G L : SimpleGraph (Fin n)} (h : L ≤ G) (v : Fin n) :
    (G \ L).degree v + L.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card (fun w hw => (mem_neighborFinset G v w).mpr (h ((mem_neighborFinset L v w).mp hw)))

private lemma edge_difference {n : ℕ} {G L : SimpleGraph (Fin n)} (h : L ≤ G) :
    (G \ L).edgeFinset.card + L.edgeFinset.card = G.edgeFinset.card := by
  rw [edgeFinset_sdiff]
  exact card_sdiff_add_card_eq_card ((edgeFinset_subset_edgeFinset).mpr h)

private lemma codegree_drop {n : ℕ} (G L : SimpleGraph (Fin n)) (u v : Fin n) :
    let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
    let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
    D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v := by
  dsimp only
  let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
  let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
  change D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v
  have hsub : D ⊆ C := by
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, h.1.1, h.2.1⟩
  refine ⟨card_le_card hsub, ?_⟩
  have hcover : C \ D ⊆ L.neighborFinset u ∪ L.neighborFinset v := by
    intro w hw
    obtain ⟨hwC, hwD⟩ := mem_sdiff.mp hw
    obtain ⟨hu, hv⟩ := (mem_filter.mp hwC).2
    simp only [mem_union, mem_neighborFinset]
    by_contra! hab
    exact hwD (mem_filter.mpr ⟨mem_univ _, ⟨hu, hab.1⟩, ⟨hv, hab.2⟩⟩)
  have hh := (card_le_card hcover).trans (card_union_le (s := L.neighborFinset u)
    (t := L.neighborFinset v))
  simp only [card_neighborFinset_eq_degree] at hh
  have he := card_sdiff_add_card_eq_card hsub
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H1 := by
  classical
  intro pack seed fill d hd η hη hηmax
  obtain ⟨N, hN⟩ := pack d hd η hη hηmax
  obtain ⟨K, hK⟩ := exists_nat_gt (100 / η)
  refine ⟨max 40 (max N K), fun n hn G S T hS hSc hT => ?_⟩
  have hn40 : 40 ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hnK : K ≤ n := by omega
  have hnR : (40 : ℝ) ≤ n := by exact_mod_cast hn40
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hscale : 100 < η * (n : ℝ) := by
    have h := (div_lt_iff₀ hη).mp (hK.trans_le (show (K : ℝ) ≤ n by exact_mod_cast hnK))
    linarith
  let s := ∑ k ∈ S, (k - 1)
  let e := G.edgeFinset.card
  let p : ℝ := ((n.choose 2 - s : ℕ) : ℝ) / (n.choose 2 : ℝ)
  let a : ℝ := 1 - p
  let q : ℝ := a + (3 / 2 : ℝ) * η
  change (1 / 40 : ℝ) ≤ p → p ≤ 1 / 10 → _ → _ → _
  intro hp hp' hdeg hcod
  change ∀ v : Fin n, |(G.degree v : ℝ) - q * n| ≤ η ^ 2 * n at hdeg
  change ∀ u v : Fin n, u ≠ v →
    |((univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)).card : ℝ) -
      q ^ 2 * n| ≤ η ^ 2 * n at hcod
  have ha : (9 / 10 : ℝ) ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 39 / 40 := by dsimp [a]; linarith
  have hsmall : η ^ 2 ≤ η / 1000 := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hηmax)]
  have hsmallN := mul_le_mul_of_nonneg_right hsmall hn0
  have hmin (v : Fin n) : 9 * n ≤ 10 * G.degree v := by
    have h := (abs_le.mp (hdeg v)).1
    have hlow := mul_le_mul_of_nonneg_right ha hn0
    dsimp only [q] at h
    exact_mod_cast (show (9 : ℝ) * n ≤ 10 * G.degree v by linarith)
  have hchoose0 : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hh := Nat.add_one_mul_choose_eq (n - 1) 1
    rw [Nat.choose_one_right, show n - 1 + 1 = n by omega] at hh
    have hc : 2 * n.choose 2 = n * (n - 1) := by simpa [Nat.mul_comm] using hh.symm
    rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast hc
  have hsle : s ≤ n.choose 2 := by
    by_contra! h
    have hz : p = 0 := by simp [p, Nat.sub_eq_zero_of_le h.le]
    linarith
  have hs : 2 * (s : ℝ) = a * n * ((n : ℝ) - 1) := by
    have heq : (1 - a) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) - s := by
      have hpos : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast hchoose0.ne'
      simp only [a, sub_sub_cancel, p, div_mul_cancel₀ _ hpos, Nat.cast_sub hsle]
    calc
      2 * (s : ℝ) = a * (2 * (n.choose 2 : ℝ)) := by linarith [show
        (1 - a) * (n.choose 2 : ℝ) = (n.choose 2 : ℝ) - a * (n.choose 2 : ℝ) by ring]
      _ = a * n * ((n : ℝ) - 1) := by rw [hchoose]; ring
  have hsum : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (e : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have heLo : (q - η ^ 2) * (n : ℝ) ^ 2 ≤ 2 * (e : ℝ) := by
    rw [← hsum]
    calc
      _ = ∑ _v : Fin n, (q - η ^ 2) * (n : ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun v _ => by linarith [(abs_le.mp (hdeg v)).1]
  have heHi : 2 * (e : ℝ) ≤ (q + η ^ 2) * (n : ℝ) ^ 2 := by
    rw [← hsum]
    calc
      _ ≤ ∑ _v : Fin n, (q + η ^ 2) * (n : ℝ) :=
        sum_le_sum fun v _ => by linarith [(abs_le.mp (hdeg v)).2]
      _ = _ := by simp; ring
  have hsmallNN := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (n : ℝ))
  have haN := mul_le_mul_of_nonneg_right ha hn0
  have haN' := mul_le_mul_of_nonneg_right ha' hn0
  have hslack : η * (n : ℝ) ^ 2 ≤ 2 * ((e : ℝ) - s) := by
    dsimp only [q] at heLo
    nlinarith only [heLo, hs, hsmallNN, haN, mul_nonneg hη.le (sq_nonneg (n : ℝ)), hn0]
  have hslack' : 2 * ((e : ℝ) - s) ≤ (8 / 5 : ℝ) * η * (n : ℝ) ^ 2 + n := by
    dsimp only [q] at heHi
    nlinarith only [heHi, hs, hsmallNN, haN', mul_nonneg hη.le (sq_nonneg (n : ℝ)), hn0]
  have hse : s ≤ e := by
    exact_mod_cast (show (s : ℝ) ≤ e by nlinarith only [hslack, mul_nonneg hη.le (sq_nonneg (n : ℝ))])
  let m := e - s
  let c := ⌊8 * η * (n : ℝ)⌋₊
  have hm : (m : ℝ) = (e : ℝ) - s := Nat.cast_sub hse
  have hc : (c : ℝ) ≤ 8 * η * (n : ℝ) := Nat.floor_le (by positivity)
  have hc' : 8 * η * (n : ℝ) < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hc4 : 4 ≤ c := by exact_mod_cast (show (4 : ℝ) ≤ c by linarith)
  have hc20 : 20 * c ≤ n := by
    have hηn := mul_le_mul_of_nonneg_right hηmax hn0
    exact_mod_cast (show (20 : ℝ) * c ≤ n by linarith)
  have hbudget : 8 * m ≤ (c - 1) * n := by
    have h := mul_le_mul_of_nonneg_right hc'.le hn0
    have h' := mul_le_mul_of_nonneg_right hscale.le hn0
    have hh : (8 : ℝ) * m ≤ ((c : ℝ) - 1) * n := by nlinarith only [h, h', hslack', hm, hn0]
    exact_mod_cast (show (8 : ℝ) * m ≤ ((c - 1 : ℕ) : ℝ) * n by
      rwa [Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_one])
  have hm3 : n + 3 ≤ m := by
    have h := mul_le_mul_of_nonneg_right hscale.le hn0
    exact_mod_cast (show (n : ℝ) + 3 ≤ m by nlinarith only [h, hslack, hm, hnR])
  obtain ⟨B, hBG, hBn, hBd, hBe⟩ := seed n hn40 G hmin
  obtain ⟨L, hLG, hLm, hLd, hLe⟩ :=
    fill n c m hn40 hc4 hc20 hbudget G B hBG hmin
      (fun v => (hBd v).trans (by omega)) hBe (by omega)
  let H := G \ L
  have hHedges : s = H.edgeFinset.card := by
    have heq := edge_difference hLG
    change H.edgeFinset.card + L.edgeFinset.card = e at heq
    dsimp only [m] at hLm
    omega
  have hldR (v : Fin n) : (L.degree v : ℝ) ≤ 8 * η * n :=
    (by exact_mod_cast hLd v : (L.degree v : ℝ) ≤ c).trans hc
  have hHd (v : Fin n) : |(H.degree v : ℝ) - a * n| ≤ 8 * η * n := by
    have h := abs_le.mp (hdeg v)
    have heq : (H.degree v : ℝ) + L.degree v = G.degree v := by exact_mod_cast degree_difference hLG v
    have hpv : (0 : ℝ) ≤ L.degree v := by positivity
    have hηn : 0 ≤ η * (n : ℝ) := by positivity
    dsimp only [q] at h
    exact abs_le.mpr ⟨by linarith [h.1, hldR v], by linarith [h.2]⟩
  have hHc (u v : Fin n) (huv : u ≠ v) :
      |((univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) -
        a ^ 2 * n| ≤ 20 * η * n := by
    obtain ⟨hlo, hhi⟩ := codegree_drop G L u v
    let C := (univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)).card
    let D := (univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card
    have hdc : (D : ℝ) ≤ C := by exact_mod_cast hlo
    have hcd : (C : ℝ) ≤ (D : ℝ) + L.degree u + L.degree v := by exact_mod_cast hhi
    have h₀ : 0 ≤ q ^ 2 - a ^ 2 := by
      have hqa : a ≤ q := by dsimp [q]; linarith
      have hqa' : 0 ≤ q + a := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hqa) hqa']
    have h₁ : q ^ 2 - a ^ 2 ≤ (7 / 2 : ℝ) * η := by
      have hs : 0 ≤ 2 * (1 - a) * η := mul_nonneg (by linarith) hη.le
      dsimp only [q]
      nlinarith only [hs, hsmall, hη]
    have h₀n := mul_nonneg h₀ hn0
    have h₁n := mul_le_mul_of_nonneg_right h₁ hn0
    have h := abs_le.mp (hcod u v huv)
    change - (η ^ 2 * n) ≤ (C : ℝ) - q ^ 2 * n ∧ (C : ℝ) - q ^ 2 * n ≤ η ^ 2 * n at h
    change |(D : ℝ) - a ^ 2 * n| ≤ 20 * η * n
    have hηn : 0 ≤ η * (n : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith [h.1, hldR u, hldR v], by linarith [h.2]⟩
  obtain ⟨f, hinj, hdisj, hP⟩ := hN n hnN H S T hS hSc hT (by convert hHedges using 1 <;> exact edge_count_congr rfl) a ha ha' hHd hHc
  refine ⟨f, hinj, hdisj, ?_⟩
  dsimp only
  rw [hP]
  refine ⟨by exact sdiff_le, ?_, fun v => by convert hLe v using 1 <;> exact degree_congr v rfl⟩
  intro v
  have hh : G \ H = L := by
    ext u w
    change (G.Adj u w ∧ ¬ (G.Adj u w ∧ ¬ L.Adj u w)) ↔ L.Adj u w
    constructor
    · exact fun h => by by_contra hnL; exact h.2 ⟨h.1, hnL⟩
    · exact fun h => ⟨hLG h, fun hh => hh.2 h⟩
  convert hldR v using 2
  norm_cast
  exact degree_congr v hh

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2
