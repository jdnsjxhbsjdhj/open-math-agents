import OMAReductions.R_Erdos1087_erdos_1087_R2

/-!
# Isosceles triples via rich perpendicular bisectors

For each distinct bisector L let a(L) count points on it and b(L) count ordered
bases across it. We bound the sum of a(L)b(L) by summing joint tail counts over
two integer thresholds k and m. This costs two harmonic factors.

H1 is the classical Szemerédi–Trotter rich-line bound restricted to bisectors.
H2 asks for a count of distinct lines only in the exceptional range
n^δ < k and k² n^δ < m ≤ n. Thus k < n^((1-δ)/2) there. For k ≤ n^δ we
use the fact that every ordered pair contributes to exactly one bisector.
-/

open Finset Erdos1087 AffineSubspace EuclideanGeometry
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R3

/-- The usual O(n²/k³ + n/k) bound, with denominators cleared. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (P : Finset ℝ²) (k : ℕ), 2 ≤ k →
    let axis := fun p : ℝ² × ℝ² => perpBisector p.1 p.2
    let axes := P.offDiag.image axis
    let hits := fun L : AffineSubspace ℝ ℝ² => (P.filter fun x => x ∈ L).card
    let rich := axes.filter fun L => k ≤ hits L
    (k : ℝ) * min ((k : ℝ)^2) (P.card : ℝ) * rich.card ≤ A * (P.card : ℝ)^2

/-- Exceptional lines supporting both k points and many reflected pairs. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (P : Finset ℝ²) (k m : ℕ),
    (P.card : ℝ)^δ < (k : ℝ) → m ≤ P.card → (k : ℝ)^2 * (P.card : ℝ)^δ < (m : ℝ) →
    let axis := fun p : ℝ² × ℝ² => perpBisector p.1 p.2
    let axes := P.offDiag.image axis
    let hits := fun L : AffineSubspace ℝ ℝ² => (P.filter fun x => x ∈ L).card
    let weight := fun L : AffineSubspace ℝ ℝ² => (P.offDiag.filter fun p => axis p = L).card
    let rich := axes.filter fun L => k ≤ hits L
    let joint := rich.filter fun L => m ≤ weight L
    (k : ℝ) * m * joint.card ≤ B * (P.card : ℝ)^(2 + δ)

/-- A fixed endpoint and bisector determine the opposite endpoint.
Apply the median identity at both midpoints. -/
lemma unique_end (x y z : ℝ²) (h : perpBisector x y = perpBisector x z) : y = z := by
  have h₁ := midpoint_mem_perpBisector x y
  have h₂ := midpoint_mem_perpBisector x z
  rw [h, mem_perpBisector_iff_dist_eq'] at h₁
  rw [← h, mem_perpBisector_iff_dist_eq'] at h₂
  have aux := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (P := ℝ²)
  have e₁ := aux z x y
  have e₂ := aux y x z
  rw [← h₁, dist_comm z x, dist_comm z y] at e₁
  rw [← h₂, dist_comm y x] at e₂
  have e₃ := aux x x y
  have e₄ := aux x x z
  rw [dist_self] at e₃ e₄
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := y) (y := z)]

lemma weight_le (P : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    let axis := fun p : ℝ² × ℝ² => perpBisector p.1 p.2
    (P.offDiag.filter fun p => axis p = L).card ≤ P.card := by
  intro axis
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_offDiag.mp (mem_filter.mp hp).1).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (unique_end x y z ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))

lemma mass (P : Finset ℝ²) :
    let axis := fun p : ℝ² × ℝ² => perpBisector p.1 p.2
    let axes := P.offDiag.image axis
    let weight := fun L : AffineSubspace ℝ ℝ² => (P.offDiag.filter fun p => axis p = L).card
    ∑ L ∈ axes, weight L ≤ P.card ^ 2 := by
  intro axis axes weight
  have h : Set.MapsTo axis (P.offDiag : Set (ℝ² × ℝ²)) axes :=
    fun _ hp => mem_image_of_mem axis hp
  unfold weight
  rw [← card_eq_sum_card_fiberwise h, sq, ← card_product]
  apply card_le_card
  intro p hp
  exact mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩

lemma cover (P : Finset ℝ²) :
    let axis := fun p : ℝ² × ℝ² => perpBisector p.1 p.2
    let axes := P.offDiag.image axis
    let hits := fun L : AffineSubspace ℝ ℝ² => (P.filter fun x => x ∈ L).card
    let weight := fun L : AffineSubspace ℝ ℝ² => (P.offDiag.filter fun p => axis p = L).card
    ((P.powersetCard 3).filter HasRepeatedDistance).card ≤
      ∑ L ∈ axes, hits L * weight L := by
  intro axis axes hits weight
  let T := fun L : AffineSubspace ℝ ℝ² =>
    ((P.filter fun x => x ∈ L) ×ˢ (P.offDiag.filter fun p => axis p = L)).image
      (fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²))
  have sub : (P.powersetCard 3).filter HasRepeatedDistance ⊆ axes.biUnion T := by
    intro Q hQ
    rw [mem_filter, mem_powersetCard] at hQ
    obtain ⟨⟨hs,hc⟩,hr⟩ := hQ
    have put (x y z : ℝ²) (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
        (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : dist x y = dist x z) :
        Q ∈ axes.biUnion T := by
      have hp : (y,z) ∈ P.offDiag := mem_offDiag.mpr ⟨hs hy, hs hz, hyz⟩
      refine mem_biUnion.mpr ⟨axis (y,z), mem_image_of_mem axis hp,
        mem_image.mpr ⟨(x,y,z), mem_product.mpr ⟨mem_filter.mpr ⟨hs hx,
          mem_perpBisector_iff_dist_eq.mpr he⟩, mem_filter.mpr ⟨hp,rfl⟩⟩, ?_⟩⟩
      exact eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
        (by rw [hc, (OMA.R_Erdos1087_erdos_1087_R2.iso_of_apex hxy hxz hyz he).1])
    obtain ⟨a,ha,b,hb,c,hc',d,hd,hab,hcd,he,h₁,h₂⟩ :=
      OMA.R_Erdos1087_erdos_1087_R2.pair_of_repeated Q hr
    by_cases hac : a = c
    · subst c
      exact put a b d ha hb hd hab hcd (fun e => h₁ ⟨rfl,e⟩) he
    by_cases had : a = d
    · subst d
      exact put a b c ha hb hc' hab hac (fun e => h₂ ⟨rfl,e⟩) (by rw [he, dist_comm])
    by_cases hbc : b = c
    · subst c
      exact put b a d hb ha hd hab.symm hcd had (by rw [dist_comm, he])
    by_cases hbd : b = d
    · subst d
      exact put b a c hb ha hc' hab.symm hbc hac (by rw [dist_comm, he, dist_comm])
    have hsub : ({a,b,c,d} : Finset ℝ²) ⊆ Q :=
      insert_subset ha (insert_subset hb (insert_subset hc' (singleton_subset_iff.mpr hd)))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab,hac,had]),
        card_insert_of_notMem (by simp [hbc,hbd]), card_pair hcd, hc] at hle
    omega
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun L _ => ?_))
  unfold T
  exact card_image_le.trans (card_product _ _).le

/-- Write a weighted sum as a sum over integer superlevel sets. -/
lemma layers {α : Type} (s : Finset α) (a b : α → ℕ) (n : ℕ)
    (ha : ∀ x ∈ s, a x ≤ n) :
    ∑ x ∈ s, a x * b x =
      ∑ k ∈ Icc 1 n, ∑ x ∈ s with k ≤ a x, b x := by
  simp_rw [sum_filter]
  rw [sum_comm (s := Icc 1 n)]
  apply sum_congr rfl
  intro x hx
  have hf : (Icc 1 n).filter (fun k => k ≤ a x) = Icc 1 (a x) := by
    ext k
    simp only [mem_filter, mem_Icc]
    have := ha x hx
    omega
  rw [← sum_filter, hf, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

lemma double_layers {α : Type} (s : Finset α) (a b : α → ℕ) (n : ℕ)
    (ha : ∀ x ∈ s, a x ≤ n) (hb : ∀ x ∈ s, b x ≤ n) :
    ∑ x ∈ s, a x * b x =
      ∑ k ∈ Icc 1 n, ∑ m ∈ Icc 1 n,
        ((s.filter fun x => k ≤ a x).filter fun x => m ≤ b x).card := by
  rw [layers s a b n ha]
  apply sum_congr rfl
  intro k _
  simpa using layers (s.filter fun x => k ≤ a x) b (fun _ => 1) n
    (fun x hx => hb x (mem_filter.mp hx).1)

/-- Summing a two-parameter tail bound costs just the square of a harmonic sum. -/
lemma sum_tail (n : ℕ) (f : ℕ → ℕ → ℕ) (D : ℝ)
    (h : ∀ k ∈ Icc 1 n, ∀ m ∈ Icc 1 n, (k : ℝ) * m * f k m ≤ D) :
    ((∑ k ∈ Icc 1 n, ∑ m ∈ Icc 1 n, f k m : ℕ) : ℝ) ≤ D * (harmonic n : ℝ)^2 := by
  simp only [Nat.cast_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [sq, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro m hm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  rw [← div_eq_mul_inv, le_div_iff₀ hk', ← div_eq_mul_inv, le_div_iff₀ hm']
  calc
    _ = (k : ℝ) * m * f k m := by ring
    _ ≤ D := h k hk m hm

lemma harmonic_bound (n : ℕ) (hn : 1 ≤ (n : ℝ)) (δ : ℝ) (hd : 0 < δ) :
    (harmonic n : ℝ) ≤ (1 + 1 / δ) * (n : ℝ)^δ := by
  refine (harmonic_le_one_add_log n).trans ?_
  calc
    _ ≤ (n : ℝ)^δ + (n : ℝ)^δ / δ :=
      add_le_add (Real.one_le_rpow hn hd.le) (Real.log_le_rpow_div (by positivity) hd)
    _ = _ := by ring

/-- Outside the exceptional range, cap the weight threshold using both
the richness threshold and the number of available endpoints. -/
lemma ordinary (k m n r j : ℕ) (A δ : ℝ) (hn : 1 ≤ (n : ℝ)) (hd : 0 < δ)
    (hm : m ≤ n) (hj : j ≤ r) (hsmall : (m : ℝ) ≤ (k : ℝ)^2 * (n : ℝ)^δ)
    (hst : (k : ℝ) * min ((k : ℝ)^2) (n : ℝ) * r ≤ A * (n : ℝ)^2) :
    (k : ℝ) * m * j ≤ A * (n : ℝ)^(2 + δ) := by
  have hpos : 0 < (n : ℝ) := by linarith
  have hb : (m : ℝ) ≤ min ((k : ℝ)^2) (n : ℝ) * (n : ℝ)^δ := by
    rcases le_total ((k : ℝ)^2) (n : ℝ) with h | h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    exact (Nat.cast_le.mpr hm).trans
      (le_mul_of_one_le_right hpos.le (Real.one_le_rpow hn hd.le))
  rw [Real.rpow_add hpos, Real.rpow_two]
  calc
    _ ≤ (k : ℝ) * (min ((k : ℝ)^2) (n : ℝ) * (n : ℝ)^δ) * r := by gcongr
    _ = (k : ℝ) * min ((k : ℝ)^2) (n : ℝ) * r * (n : ℝ)^δ := by ring
    _ ≤ A * (n : ℝ)^2 * (n : ℝ)^δ := mul_le_mul_of_nonneg_right hst (by positivity)
    _ = _ := mul_assoc _ _ _

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2.H2 := by
  rintro ⟨A,hA,st⟩ exc ε hε
  let δ := ε / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,heavy⟩ := exc δ hd
  let C := 1 + A + B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C * (1 + 1 / δ)^2, by positivity, ?_⟩
  intro P
  by_cases hempty : P.card = 0
  · have hzero : ((P.powersetCard 3).filter HasRepeatedDistance).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (card_filter_le _ _).trans (by rw [card_powersetCard, hempty]; decide)
    rw [hzero, Nat.cast_zero]
    positivity
  have hn : 1 ≤ (P.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hempty
  have hp : 0 < (P.card : ℝ) := by linarith
  let axis := fun p : ℝ² × ℝ² => perpBisector p.1 p.2
  let axes := P.offDiag.image axis
  let hits := fun L : AffineSubspace ℝ ℝ² => (P.filter fun x => x ∈ L).card
  let weight := fun L : AffineSubspace ℝ ℝ² => (P.offDiag.filter fun p => axis p = L).card
  let rich := fun k : ℕ => axes.filter fun L => k ≤ hits L
  let joint := fun k m : ℕ => (rich k).filter fun L => m ≤ weight L
  have htail : ∀ k ∈ Icc 1 P.card, ∀ m ∈ Icc 1 P.card,
      (k : ℝ) * m * (joint k m).card ≤ C * (P.card : ℝ)^(2 + δ) := by
    intro k _hk m hm
    have hm' := (mem_Icc.mp hm).2
    by_cases hlarge : (P.card : ℝ)^δ < (k : ℝ)
    · have hk2 : 2 ≤ k := by
        have hlt : (1 : ℝ) < k := (Real.one_le_rpow hn hd.le).trans_lt hlarge
        exact (show 1 < k from by exact_mod_cast hlt)
      by_cases hbig : (k : ℝ)^2 * (P.card : ℝ)^δ < (m : ℝ)
      · exact (heavy P k m hlarge hm' hbig).trans
          (mul_le_mul_of_nonneg_right (show B ≤ C by unfold C; linarith) (by positivity))
      · exact (ordinary k m P.card (rich k).card (joint k m).card A δ hn hd hm'
          (card_filter_le _ _) (le_of_not_gt hbig) (st P k hk2)).trans
          (mul_le_mul_of_nonneg_right (show A ≤ C by unfold C; linarith) (by positivity))
    have hkUpper := le_of_not_gt hlarge
    have bound : m * (joint k m).card ≤ P.card ^ 2 := by
      calc
        _ = ∑ _L ∈ joint k m, m := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ L ∈ joint k m, weight L := sum_le_sum fun L hL => (mem_filter.mp hL).2
        _ ≤ ∑ L ∈ axes, weight L :=
          sum_le_sum_of_subset ((filter_subset _ (rich k)).trans (filter_subset _ axes))
        _ ≤ _ := mass P
    have hb : (m : ℝ) * (joint k m).card ≤ (P.card : ℝ)^2 := by exact_mod_cast bound
    rw [Real.rpow_add hp, Real.rpow_two, mul_assoc]
    calc
      _ ≤ (P.card : ℝ)^δ * (P.card : ℝ)^2 := by gcongr
      _ = (P.card : ℝ)^2 * (P.card : ℝ)^δ := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by unfold C; linarith)
  have hcount : ((P.powersetCard 3).filter HasRepeatedDistance).card ≤
      ∑ k ∈ Icc 1 P.card, ∑ m ∈ Icc 1 P.card, (joint k m).card :=
    (cover P).trans (double_layers axes hits weight P.card (fun _ _ => card_filter_le _ _)
      (fun L _ => weight_le P L)).le
  have hhar : 0 ≤ (harmonic P.card : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  refine (Nat.cast_le.mpr hcount).trans ((sum_tail P.card (fun k m => (joint k m).card)
    (C * (P.card : ℝ)^(2 + δ)) htail).trans ?_)
  calc
    _ ≤ C * (P.card : ℝ)^(2 + δ) * ((1 + 1 / δ) * (P.card : ℝ)^δ)^2 := by
      have := harmonic_bound P.card hn δ hd
      gcongr
    _ = C * (1 + 1 / δ)^2 * (P.card : ℝ)^((2 + δ) + δ + δ) := by
      rw [Real.rpow_add hp (2 + δ + δ), Real.rpow_add hp (2 + δ)]
      ring
    _ = _ := by rw [show (2 + δ) + δ + δ = 2 + ε by unfold δ; ring]

end OMA.R_Erdos1087_erdos_1087_R2_H2_R3
