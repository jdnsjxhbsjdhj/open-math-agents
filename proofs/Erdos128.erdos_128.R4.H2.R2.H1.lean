import OMAReductions.R_Erdos128_erdos_128_R4_H2_R2
import Mathlib

-- Step Erdos128.erdos_128.R4.H2.R2.H1: hypothesis H1 of reduction Erdos128.erdos_128.R4.H2.R2
-- Credit: @mattdax
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],  G.CliqueFree 3 → Even (Fintype.card V) →  (∀u v : V, u ≠ v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z) →  (∀ R : Finset V, R.card < Fintype.card V → ∃ S : Finset V, S ⊆ R ∧ 2*S.card+1 ≥ R.card ∧    50*(G.induce (S : Set V)).edgeSet.ncard ≤ R.card^2) →  (∀ S : Finset V, 2*S.card = Fintype.card V → Fintype.card V^2 < 50*(G.induce (S : Set V)).edgeSet.ncard) →  let cross (A B : Finset V) : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card  let dev (A : Finset V) (c : ℕ) : ℕ := ∑ x ∈ A, Nat.dist ((A.filter (G.Adj x)).card) c  (∀ (A B : Finset V) (m k : ℕ), Disjoint A B → A ∪ B = Finset.univ →    A.card = 2*m → B.card = 2*k → 0 < m → 0 < k →    A.card*B.card < 25*cross A B ∧ ∀c d:ℕ, 4*(A.card*B.card) < 25*(cross A B+dev A c+dev B d)) ∧  (∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ → 0 < A.card → A.card ≤ B.card →   let k := A.card/2   let pay := if A.card%2=0 then 0 else k/2   A.card*B.card+25*(k-pay) < 25*cross A B)

/-!
# Sparse halves and edges across a cut

We count each edge of an induced graph twice. Two sparse halves give a lower bound on
the edges between them. For even shores we add the four bounds obtained by taking a
half or its complement on either shore. For odd shores, triangle-freeness controls the
cost of taking an extra vertex, and maximality forces further edges outside the chosen cut.

The cut estimates were proposed by @damred. We use @faddat's R4 reduction, including
the induced edge count identity originally due to @iskamag.
-/

namespace Erdos128CutEstimates

open Finset OMA.R_Erdos128_erdos_128_R4

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

private def cross (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private def dev (A : Finset V) (c : ℕ) : ℕ :=
  ∑ x ∈ A, Nat.dist #(A.filter (G.Adj x)) c

private theorem cross_comm (A B : Finset V) : cross G A B = cross G B A := by
  simp only [cross, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]

private theorem cross_mono {X Y A B : Finset V} (hx : X ⊆ A) (hy : Y ⊆ B) :
    cross G X Y ≤ cross G A B := by
  calc
    cross G X Y ≤ cross G X B :=
      sum_le_sum fun x _ ↦ card_le_card (filter_subset_filter _ hy)
    _ ≤ cross G A B := sum_le_sum_of_subset hx

private theorem cross_zero {S : Finset V} (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    cross G S S = 0 := by
  apply sum_eq_zero
  intro x hx
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (hi x hx))

variable [DecidableEq V]

private theorem cross_union_left {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cross G (A ∪ B) C = cross G A C + cross G B C :=
  sum_union h

private theorem cross_union_right {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cross G C (A ∪ B) = cross G C A + cross G C B := by
  rw [cross_comm, cross_union_left G h, cross_comm G A, cross_comm G B]

private theorem cross_union_self {A B : Finset V} (h : Disjoint A B) :
    cross G (A ∪ B) (A ∪ B) = cross G A A + cross G B B + 2 * cross G A B := by
  rw [cross_union_left G h, cross_union_right G h, cross_union_right G h,
    cross_comm G B A]
  omega

private theorem cross_split_left {A X : Finset V} (hx : X ⊆ A) (B : Finset V) :
    cross G A B = cross G X B + cross G (A \ X) B := by
  rw [← cross_union_left G (Disjoint.symm sdiff_disjoint), union_sdiff_of_subset hx]

private theorem cross_split_right {A X : Finset V} (hx : X ⊆ A) (B : Finset V) :
    cross G B A = cross G B X + cross G B (A \ X) := by
  rw [← cross_union_right G (Disjoint.symm sdiff_disjoint), union_sdiff_of_subset hx]

private theorem cross_self_edges (S : Finset V) :
    cross G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

/-- When two pieces have equal size, their internal counts differ by at most the
total deviation of the degrees on the whole shore from any fixed value. -/
private theorem complement_bound {X A : Finset V} (hx : X ⊆ A) (hs : #(A \ X) = #X) (c : ℕ) :
    cross G (A \ X) (A \ X) ≤ cross G X X + dev G A c := by
  let d := fun x ↦ #(A.filter (G.Adj x))
  let e := fun x ↦ Nat.dist (d x) c
  have hu : cross G (A \ X) A ≤ #(A \ X) * c + ∑ x ∈ A \ X, e x := by
    calc
      cross G (A \ X) A ≤ ∑ x ∈ A \ X, (c + e x) :=
        sum_le_sum fun x _ ↦ Nat.dist_tri_right' (d x) c
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hl : #X * c ≤ cross G X A + ∑ x ∈ X, e x := by
    calc
      #X * c = ∑ _ ∈ X, c := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, (d x + e x) := sum_le_sum fun x _ ↦ Nat.dist_tri_right (d x) c
      _ = _ := sum_add_distrib
  have he : dev G A c = (∑ x ∈ X, e x) + ∑ x ∈ A \ X, e x := by
    rw [← sum_union (Disjoint.symm sdiff_disjoint), union_sdiff_of_subset hx]
    rfl
  rw [hs, cross_split_right G hx, cross_comm G (A \ X) X] at hu
  rw [cross_split_right G hx] at hl
  omega

/-- One end of an edge has at most half of a given set as neighbors, since the
two ends have disjoint neighborhoods in a triangle-free graph. -/
private theorem cheap_endpoint (ht : G.CliqueFree 3) {u v : V} (huv : G.Adj u v)
    (S : Finset V) :
    #(S.filter (G.Adj u)) ≤ #S / 2 ∨ #(S.filter (G.Adj v)) ≤ #S / 2 := by
  have h : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact not_adj_of_cliqueFree_three ht huv (mem_filter.mp hw').2 (mem_filter.mp hw).2
  have hs : S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card hs
  rw [card_union_of_disjoint h] at hc
  omega

private theorem add_vertex {A S : Finset V} (hs : S ⊆ A) {x : V} (hx : x ∈ A \ S)
    (hcost : #(S.filter (G.Adj x)) ≤ #S / 2) :
    ∃ X ⊆ A, #X = #S + 1 ∧ cross G X X ≤ cross G S S + 2 * (#S / 2) := by
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
  have h : Disjoint ({x} : Finset V) S := disjoint_singleton_left.mpr hn
  refine ⟨{x} ∪ S, union_subset (singleton_subset_iff.mpr ha) hs, ?_, ?_⟩
  · rw [card_union_of_disjoint h, card_singleton, add_comm]
  · have h₀ : cross G {x} {x} = 0 := by simp [cross]
    have h₁ : cross G {x} S = #(S.filter (G.Adj x)) := by simp [cross]
    rw [cross_union_self G h, h₀, h₁]
    omega

private theorem extra_left {A B X Y : Finset V}
    (h : ∀ x ∈ A, 0 < #(B.filter (G.Adj x))) (hx : X ⊆ A) (hy : Y ⊆ B) :
    cross G X Y + #(A \ X) ≤ cross G A B := by
  have h₁ : #(A \ X) ≤ cross G (A \ X) B := by
    calc
      #(A \ X) = ∑ _ ∈ A \ X, 1 := by simp
      _ ≤ cross G (A \ X) B := sum_le_sum fun x hmem ↦ h x (mem_sdiff.mp hmem).1
  rw [cross_split_left G hx]
  exact Nat.add_le_add (cross_mono G (Subset.refl X) hy) h₁

variable [Fintype V]

private def SparseProper : Prop :=
  ∀ A : Finset V, #A < Fintype.card V →
    ∃ X ⊆ A, #X = #A / 2 ∧ 25 * cross G X X ≤ #A ^ 2

private def DenseHalves : Prop :=
  ∀ X : Finset V, 2 * #X = Fintype.card V → Fintype.card V ^ 2 < 25 * cross G X X

private theorem sparse_proper
    (h : ∀ R : Finset V, #R < Fintype.card V →
      ∃ S ⊆ R, 2 * #S + 1 ≥ #R ∧ 50 * (G.induce (S : Set V)).edgeSet.ncard ≤ #R ^ 2) :
    SparseProper G := by
  intro A ha
  obtain ⟨S, hs, hsize, hbound⟩ := h A ha
  obtain ⟨X, hx, he⟩ := exists_subset_card_eq (show #A / 2 ≤ #S by omega)
  refine ⟨X, hx.trans hs, he, ?_⟩
  have hmono := cross_mono G hx hx
  rw [cross_self_edges G S] at hmono
  omega

private theorem dense_halves
    (h : ∀ S : Finset V, 2 * #S = Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce (S : Set V)).edgeSet.ncard) :
    DenseHalves G := by
  intro X hx
  rw [cross_self_edges]
  have := h X hx
  omega

private theorem half_bound (hd : DenseHalves G) {X Y : Finset V} (h : Disjoint X Y)
    (hs : 2 * (#X + #Y) = Fintype.card V) :
    Fintype.card V ^ 2 < 25 * (cross G X X + cross G Y Y + 2 * cross G X Y) := by
  rw [← cross_union_self G h]
  exact hd (X ∪ Y) (by rwa [card_union_of_disjoint h])

private theorem cut_card {A B : Finset V} (h : Disjoint A B) (hu : A ∪ B = univ) :
    #A + #B = Fintype.card V := by
  rw [← card_union_of_disjoint h, hu, card_univ]

/-- A bound uniform in the amount spent rounding up the first half. -/
private theorem half_cross_bound (hd : DenseHalves G) {A B X Y : Finset V} {pay : ℕ}
    (h : Disjoint A B) (hu : A ∪ B = univ) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hs : 2 * (#X + #Y) = Fintype.card V)
    (hX : 25 * cross G X X ≤ #A ^ 2 + 50 * pay) (hY : 25 * cross G Y Y ≤ #B ^ 2) :
    #A * #B < 25 * (cross G X Y + pay) := by
  have he := half_bound G hd (h.mono hx hy) hs
  rw [← cut_card h hu, add_sq, mul_assoc] at he
  omega

private theorem four_halves (hd : DenseHalves G) {A B X Y : Finset V}
    (h : Disjoint A B) (hu : A ∪ B = univ) (hx : X ⊆ A) (hy : Y ⊆ B)
    (ha : #A = 2 * #X) (hb : #B = 2 * #Y)
    (hX : 25 * cross G X X ≤ #A ^ 2) (hY : 25 * cross G Y Y ≤ #B ^ 2) (c d : ℕ) :
    4 * (#A * #B) < 25 * (cross G A B + dev G A c + dev G B d) := by
  have hn := cut_card h hu
  have ha' : #(A \ X) = #X := by
    rw [card_sdiff_of_subset hx]
    omega
  have hb' : #(B \ Y) = #Y := by
    rw [card_sdiff_of_subset hy]
    omega
  have h₁ := half_bound G hd (h.mono hx hy) (by omega)
  have h₂ := half_bound G hd (h.mono hx (show B \ Y ⊆ B from sdiff_subset)) (by omega)
  have h₃ := half_bound G hd (h.mono (show A \ X ⊆ A from sdiff_subset) hy) (by omega)
  have h₄ := half_bound G hd
    (h.mono (show A \ X ⊆ A from sdiff_subset) (show B \ Y ⊆ B from sdiff_subset)) (by omega)
  have hdevA := complement_bound G hx ha' c
  have hdevB := complement_bound G hy hb' d
  have hs : Fintype.card V ^ 2 = #A ^ 2 + 2 * (#A * #B) + #B ^ 2 := by
    rw [← hn, add_sq, mul_assoc]
  rw [cross_split_left G hx, cross_split_right G hy, cross_split_right G hy]
  omega

private theorem even_cut (hp : SparseProper G) (hd : DenseHalves G)
    (A B : Finset V) (m k : ℕ) (h : Disjoint A B) (hu : A ∪ B = univ)
    (ha : #A = 2 * m) (hb : #B = 2 * k) (hm : 0 < m) (hk : 0 < k) :
    #A * #B < 25 * cross G A B ∧
    ∀ c d : ℕ, 4 * (#A * #B) < 25 * (cross G A B + dev G A c + dev G B d) := by
  have hn := cut_card h hu
  obtain ⟨X, hx, hxs, hxe⟩ := hp A (by omega)
  obtain ⟨Y, hy, hys, hye⟩ := hp B (by omega)
  constructor
  · have hxy := half_cross_bound G hd (pay := 0) h hu hx hy (by omega) (by omega) hye
    have := cross_mono G hx hy
    omega
  · exact four_halves G hd h hu hx hy (by omega) (by omega) hxe hye

/-- On an odd shore, either the larger part is independent or we can add a cheap
endpoint of an edge in it to the smaller part. -/
private theorem sparse_ceil (ht : G.CliqueFree 3) (hp : SparseProper G) {A : Finset V}
    (ha : #A < Fintype.card V) :
    ∃ X ⊆ A, #X = (#A + 1) / 2 ∧
      25 * cross G X X ≤ #A ^ 2 + 50 * (if #A % 2 = 0 then 0 else #A / 2 / 2) := by
  obtain ⟨S, hs, hsize, hbound⟩ := hp A ha
  by_cases he : #A % 2 = 0
  · rw [if_pos he]
    exact ⟨S, hs, by omega, by omega⟩
  rw [if_neg he]
  by_cases hed : ∃ u ∈ A \ S, ∃ v ∈ A \ S, G.Adj u v
  · obtain ⟨u, hu, v, hv, huv⟩ := hed
    have hc : ∃ x ∈ A \ S, #(S.filter (G.Adj x)) ≤ #S / 2 := by
      rcases cheap_endpoint G ht huv S with h | h
      · exact ⟨u, hu, h⟩
      · exact ⟨v, hv, h⟩
    obtain ⟨x, hx, hcost⟩ := hc
    obtain ⟨X, hX, hXsize, hXbound⟩ := add_vertex G hs hx hcost
    exact ⟨X, hX, by omega, by omega⟩
  · have hi : ∀ x ∈ A \ S, ∀ y ∈ A \ S, ¬ G.Adj x y :=
      fun x hx y hy hxy ↦ hed ⟨x, hx, y, hy, hxy⟩
    refine ⟨A \ S, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset hs]
      omega
    · rw [cross_zero G hi]
      omega

/-- If some vertex of the first shore misses the other shore, every vertex of
the latter has a common neighbor with it, necessarily in the first shore. -/
private theorem cut_neighbors
    (hm : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    {A B : Finset V} (h : Disjoint A B) (hu : A ∪ B = univ) :
    (∀ x ∈ A, 0 < #(B.filter (G.Adj x))) ∨ (∀ y ∈ B, 0 < #(A.filter (G.Adj y))) := by
  by_cases h₀ : ∃ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y
  · right
    obtain ⟨x, hx, hxy⟩ := h₀
    intro y hy
    have hne : x ≠ y := fun he ↦ Finset.disjoint_left.mp h hx (he.symm ▸ hy)
    obtain ⟨z, hxz, hyz⟩ := hm x y hne (hxy y hy)
    have hz : z ∈ A ∪ B := hu.symm ▸ mem_univ z
    have hza := (mem_union.mp hz).resolve_right (fun hzb ↦ hxy z hzb hxz)
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hza, hyz⟩⟩
  · left
    intro x hx
    by_contra hzero
    apply h₀
    refine ⟨x, hx, ?_⟩
    intro y hy hxy
    exact hzero (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩)

/-- Beyond the selected half of each shore, one side contributes an edge for
every remaining vertex. Either side has at least the smaller floor-half left. -/
private theorem cut_extra
    (hm : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    {A B X Y : Finset V} (h : Disjoint A B) (hu : A ∪ B = univ) (hab : #A ≤ #B)
    (hx : X ⊆ A) (hy : Y ⊆ B) (hxs : #X = (#A + 1) / 2) (hys : #Y = #B / 2) :
    cross G X Y + #A / 2 ≤ cross G A B := by
  rcases cut_neighbors G hm h hu with h₁ | h₂
  · have hs := extra_left G h₁ hx hy
    rw [card_sdiff_of_subset hx] at hs
    omega
  · have hs := extra_left G h₂ hy hx
    rw [cross_comm G Y X, cross_comm G B A, card_sdiff_of_subset hy] at hs
    omega

private theorem arbitrary_cut (ht : G.CliqueFree 3) (he : Even (Fintype.card V))
    (hm : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hp : SparseProper G) (hd : DenseHalves G)
    (A B : Finset V) (h : Disjoint A B) (hu : A ∪ B = univ)
    (ha : 0 < #A) (hab : #A ≤ #B) :
    #A * #B + 25 * (#A / 2 - (if #A % 2 = 0 then 0 else #A / 2 / 2)) <
      25 * cross G A B := by
  have hn := cut_card h hu
  obtain ⟨X, hx, hxs, hxe⟩ := sparse_ceil G ht hp (A := A) (by omega)
  obtain ⟨Y, hy, hys, hye⟩ := hp B (by omega)
  obtain ⟨m, hm'⟩ := he
  have hs : 2 * (#X + #Y) = Fintype.card V := by omega
  have hbound := half_cross_bound G hd h hu hx hy hs hxe hye
  have hextra := cut_extra G hm h hu hab hx hy hxs hys
  by_cases he : #A % 2 = 0
  · rw [if_pos he] at hbound ⊢
    omega
  · rw [if_neg he] at hbound ⊢
    omega

end Erdos128CutEstimates

open Erdos128CutEstimates

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R2.H1 := by
  intro V _ _ G _ ht he hm hp hd
  have hproper := sparse_proper G hp
  have hdense := dense_halves G hd
  exact ⟨even_cut G hproper hdense, arbitrary_cut G ht he hm hproper hdense⟩
