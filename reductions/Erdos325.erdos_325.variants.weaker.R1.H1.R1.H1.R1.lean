import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1

/-!
Use the support of the signed differences of distinct powers. H1 is a
two-variable divisor estimate. For a fixed nonzero difference the absolute
gap divides its magnitude, and each gap determines at most one pair by
strict increase of the power increment. H2 asks for an unweighted count
of Schur triples in the support. Reversing the third pair gives the sum
of the first two differences, so only two labels need to be counted.
-/

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C ≥ (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
    let pairs := (Icc 1 B ×ˢ Icc 1 B).filter fun p => p.1 ≠ p.2
    let diff := fun p : ℕ × ℕ => (↑(p.1 ^ k : ℕ) : ℤ) - ↑(p.2 ^ k : ℕ)
    ∀ z : ℤ, ((pairs.filter fun p => diff p = z).card : ℝ) ≤ C * (B : ℝ) ^ ε

def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C ≥ (0 : ℝ), ∀ B : ℕ, 1 ≤ B →
    let pairs := (Icc 1 B ×ˢ Icc 1 B).filter fun p => p.1 ≠ p.2
    let diff := fun p : ℕ × ℕ => (↑(p.1 ^ k : ℕ) : ℤ) - ↑(p.2 ^ k : ℕ)
    let D := pairs.image diff
    let sums := (D ×ˢ D).filter fun p => p.1 + p.2 ∈ D
    (sums.card : ℝ) ≤ C * (B : ℝ) ^ 3 * (B : ℝ) ^ ε

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1.H1 := by
  intro h₁ h₂ δ hδ k hk hk'
  let ε := δ / 4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C, hC, hc⟩ := h₁ ε he k hk hk'
  obtain ⟨A, hA, ha⟩ := h₂ ε he k hk hk'
  refine ⟨A * C ^ 3, by positivity, ?_⟩
  intro B hB S f digits E
  let pairs := (Icc 1 B ×ˢ Icc 1 B).filter fun p => p.1 ≠ p.2
  let diff := fun p : ℕ × ℕ => (↑(p.1 ^ k : ℕ) : ℤ) - ↑(p.2 ^ k : ℕ)
  let D := pairs.image diff
  let sums := (D ×ˢ D).filter fun p => p.1 + p.2 ∈ D
  let reps := fun z : ℤ => pairs.filter fun p => diff p = z
  let T := E.filter fun p => Disjoint (digits p.1) (digits p.2)
  let label := fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
    (diff (p.1.1, p.2.1), diff (p.1.2.1, p.2.2.1))
  have info : ∀ p ∈ T, (p.1.1, p.2.1) ∈ pairs ∧
      (p.1.2.1, p.2.2.1) ∈ pairs ∧ (p.2.2.2, p.1.2.2) ∈ pairs ∧
      diff (p.2.2.2, p.1.2.2) = (label p).1 + (label p).2 := by
    rintro ⟨⟨a,b,c⟩,d,e,g⟩ hp
    simp only [T, E, S, mem_filter, mem_product, f, digits] at hp
    rcases hp with ⟨⟨⟨⟨ha',hb,hc'⟩,hd,he',hg⟩,eq⟩,dis⟩
    have ne := Finset.disjoint_left.mp dis
    simp only [pairs, mem_filter, mem_product, label, diff]
    refine ⟨⟨⟨ha',hd⟩, ?_⟩, ⟨⟨hb,he'⟩, ?_⟩, ⟨⟨hg,hc'⟩, ?_⟩, ?_⟩
    · intro h; subst d; exact ne (a := a) (by simp) (by simp)
    · intro h; subst e; exact ne (a := b) (by simp) (by simp)
    · intro h; subst g; exact ne (a := c) (by simp) (by simp)
    · omega
  have maps : ∀ p ∈ T, label p ∈ sums := by
    intro p hp
    obtain ⟨hx,hy,hz,eq⟩ := info p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩,
      mem_image.mpr ⟨_,hz,eq⟩⟩
  have fiber (q : ℤ × ℤ) :
      ((T.filter fun p => label p = q).card : ℝ) ≤ (C * (B : ℝ) ^ ε) ^ 3 := by
    let U := reps q.1 ×ˢ reps q.2 ×ˢ reps (q.1 + q.2)
    have bound : (T.filter fun p => label p = q).card ≤ U.card := by
      apply card_le_card_of_injOn (fun p => ((p.1.1,p.2.1),(p.1.2.1,p.2.2.1),(p.2.2.2,p.1.2.2)))
      · intro p hp
        obtain ⟨ht,rfl⟩ := mem_filter.mp hp
        obtain ⟨hx,hy,hz,eq⟩ := info p ht
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩, mem_product.mpr
          ⟨mem_filter.mpr ⟨hy,rfl⟩,mem_filter.mpr ⟨hz,eq⟩⟩⟩
      · rintro ⟨⟨a,b,c⟩,d,e,g⟩ _ ⟨⟨u,v,w⟩,x,y,z⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        tauto
    refine (Nat.cast_le.mpr bound).trans ?_
    simp only [U, card_product, Nat.cast_mul]
    rw [show (C * (B : ℝ) ^ ε) ^ 3 = C * (B : ℝ) ^ ε *
      (C * (B : ℝ) ^ ε * (C * (B : ℝ) ^ ε)) by ring]
    exact mul_le_mul (hc B hB _) (mul_le_mul (hc B hB _) (hc B hB _)
      (by positivity) (by positivity)) (by positivity) (by positivity)
  change (T.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ sums, (C * (B : ℝ) ^ ε) ^ 3 :=
      sum_le_sum fun q _ => fiber q
    _ = ((sums).card : ℝ) * (C * (B : ℝ) ^ ε) ^ 3 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ A * (B : ℝ) ^ 3 * (B : ℝ) ^ ε * (C * (B : ℝ) ^ ε) ^ 3 :=
      mul_le_mul_of_nonneg_right (ha B hB) (by positivity)
    _ = _ := by
      have pow : (B : ℝ) ^ δ = ((B : ℝ) ^ ε) ^ 4 := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        congr 1
        unfold ε
        norm_num
        <;> ring
      rw [pow]
      ring

end OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1_H1_R1
