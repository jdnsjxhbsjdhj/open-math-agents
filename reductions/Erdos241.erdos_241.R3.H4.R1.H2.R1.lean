import OMAReductions.R_Erdos241_erdos_241_R3_H4_R1

namespace OMA.R_Erdos241_erdos_241_R3_H4_R1_H2_R1

open Filter Finset
open scoped Asymptotics

/-- Packing the external signed sums, with the internal triples charged to energy. -/
def H1 : Prop :=
  ∀ B : Finset ℕ,
    ((B ×ˢ B ×ˢ B ×ˢ B).filter
      (fun q ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = 0)).card =
      2 * B.card ^ 2 - B.card →
    (∀ u : ℤ, (∀ x ∈ B, u ≠ (x : ℤ)) →
      ((B ×ˢ B ×ˢ B).filter (fun t ↦ (t.1 : ℤ) + t.2.1 - t.2.2 = u)).card ≤ 2) →
    B.card ^ 3 ≤ 2 * ((((B ×ˢ B ×ˢ B).image (fun t : ℕ × ℕ × ℕ ↦ (t.1 : ℤ) + t.2.1 - t.2.2)) \ B.image Nat.cast)).card + 2 * B.card ^ 2 - B.card

theorem packing : H1 := by
  intro B he hc
  let shift := (fun t : ℕ × ℕ × ℕ ↦ (t.1 : ℤ) + t.2.1 - t.2.2)
  let S := (((B ×ˢ B ×ˢ B).image shift) \ B.image Nat.cast)
  let T := B ×ˢ B ×ˢ B
  let E := T.filter (fun t ↦ shift t ∈ S)
  have hout : E.card ≤ 2 * (S).card := by
    have hm : Set.MapsTo shift (E : Set _) (S : Set _) :=
      fun t ht ↦ (mem_filter.mp ht).2
    rw [card_eq_sum_card_fiberwise hm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun u hu ↦ le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) ?_
    exact hc u fun x hx h ↦ (mem_sdiff.mp hu).2 (h.symm ▸ mem_image_of_mem Nat.cast hx)
  have hin : (T \ E).card ≤ 2 * B.card ^ 2 - B.card := by
    rw [← he]
    refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.1, t.2.2, (shift t).toNat)) ?_ ?_
    · intro t ht
      obtain ⟨hm, hn⟩ := mem_sdiff.mp ht
      have hi : shift t ∈ B.image Nat.cast := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hm, mem_sdiff.mpr ⟨mem_image_of_mem shift hm, h⟩⟩)
      obtain ⟨x, hx, heq⟩ := mem_image.mp hi
      simp only [T, mem_product] at hm
      simp only [mem_coe, mem_filter, mem_product, ← heq, Int.toNat_natCast]
      exact ⟨⟨hm.1, hm.2.1, hm.2.2, hx⟩, by unfold shift at heq; omega⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2.1)
  have htotal := card_sdiff_add_card_eq_card (show E ⊆ T from filter_subset _ _)
  have ht : T.card = B.card ^ 3 := by simp [T, pow_succ, mul_assoc]
  have hpos : B.card ≤ 2 * B.card ^ 2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) B.card]
  change B.card ^ 3 ≤ 2 * S.card + 2 * B.card ^ 2 - B.card
  omega

/-- Only sets occupying more than half a cube of external signed sums remain. -/
def H2 : Prop :=
  (∀ (B : Finset ℕ),
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
      a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
      a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
      a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) →
    ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = 0)).card =
      2 * B.card ^ 2 - B.card ∧
    ∀ S : Finset ℤ, (0 : ℤ) ∉ S →
      ∑ t ∈ S, ((B ×ˢ B ×ˢ B ×ˢ B).filter
          (fun q ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card ≤
        (4 * B.card - 4) *
          (S ∩ ((B.image Nat.cast ×ˢ B.image Nat.cast).image (fun p ↦ p.1 - p.2))).card +
        (2 * B.card - 2) *
          (S \ ((B.image Nat.cast ×ˢ B.image Nat.cast).image (fun p ↦ p.1 - p.2))).card) →
  ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ p, 0 ≤ ε p) ∧
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∀ B : Finset ℕ, 0 ∈ B → B ⊆ Finset.Icc 0 (p ^ 3) →
        (∃ d ∈ B, p ^ 3 / 24 < d) →
        2 * (∑ x ∈ B, x) ≤ B.card * p ^ 3 →
        (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
          a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
          a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
          a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) →
        (∀ u : ℤ, (∀ x ∈ B, u ≠ (x : ℤ)) →
          ((B ×ˢ B ×ˢ B).filter (fun t ↦ (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ) = u)).card ≤ 2) →
        p ^ 3 < 2 * ((((B ×ˢ B ×ˢ B).image (fun t : ℕ × ℕ × ℕ ↦ (t.1 : ℤ) + t.2.1 - t.2.2)) \ B.image Nat.cast)).card →
        (B.card : ℝ) ≤ (1 + ε p) * (p : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R3_H4_R1.H2 := by
  intro hp ho h
  obtain ⟨e, he, hn, hb⟩ := ho h
  have hl : Tendsto (fun p : ℕ ↦ (2 : ℝ) / p) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨fun p ↦ e p + 2 / p, he.add ((Asymptotics.isLittleO_one_iff ℝ).mpr hl),
    fun p ↦ add_nonneg (hn p) (by positivity), ?_⟩
  filter_upwards [hb] with p hbound
  intro hprime B hz hs hw hm hu hc
  have pp : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  by_cases big : p ^ 3 < 2 * ((((B ×ˢ B ×ˢ B).image (fun t : ℕ × ℕ × ℕ ↦ (t.1 : ℤ) + t.2.1 - t.2.2)) \ B.image Nat.cast)).card
  · exact (hbound hprime B hz hs hw hm hu hc big).trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact le_add_of_nonneg_right (by positivity)) pp.le)
  have pack := hp B (h B hu).1 hc
  have small : B.card ≤ p + 2 := by
    by_contra! hh
    have hh' : (p + 2) * B.card ^ 2 < B.card * B.card ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hh (pow_pos (by omega) 2)
    have hs' : p * p ^ 2 ≤ p * B.card ^ 2 := by gcongr; omega
    have upper : B.card ^ 3 ≤ p ^ 3 + 2 * B.card ^ 2 :=
      pack.trans ((Nat.sub_le _ _).trans (Nat.add_le_add_right (le_of_not_gt big) _))
    nlinarith only [upper, hh', hs']
  have sm : (B.card : ℝ) ≤ (p : ℝ) + 2 := by exact_mod_cast small
  rw [← add_assoc, add_mul, div_mul_cancel₀ _ pp.ne']
  nlinarith [mul_nonneg (hn p) pp.le]

end OMA.R_Erdos241_erdos_241_R3_H4_R1_H2_R1
