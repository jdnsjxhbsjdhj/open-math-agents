import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R2

namespace OMA.R_Erdos824_erdos_824_variants_squarefree_R2_H2_R1

open Filter Finset
open scoped ArithmeticFunction.sigma

/-- Find a large squarefree family with a small set of divisor sums.
The same subpower factor bounds both the density loss and the image size. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ x : ℕ in atTop, ∃ (t : ℕ) (s : Finset ℕ),
    2 ≤ t ∧ t ^ k ≤ x ∧ x < t * s.card ∧
    (∀ a ∈ s, a ∈ Ico 1 x ∧ Squarefree a) ∧ (s.image (σ 1)).card ≤ t

/-- Count both orientations of the distinct pairs in a single fiber. -/
def H2 : Prop :=
  ∀ (x y : ℕ) (s : Finset ℕ),
    (∀ a ∈ s, a ∈ Ico 1 x ∧ Squarefree a ∧ σ 1 a = y) →
    s.card * s.card - s.card ≤ 2 * Erdos824.hSquarefree x

theorem count_pairs : H2 := by
  intro x y s hs
  let p := ((Ico 1 x ×ˢ Ico 1 x).filter fun (a, b) ↦
    a < b ∧ Squarefree a ∧ Squarefree b ∧ σ 1 a = σ 1 b)
  have sub : s.offDiag ⊆ p ∪ p.image Prod.swap := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    obtain ⟨ia,sa,ea⟩ := hs a ha
    obtain ⟨ib,sb,eb⟩ := hs b hb
    rcases lt_or_gt_of_ne hne with h|h
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨ia,ib⟩, h, sa, sb, ea.trans eb.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a), mem_filter.mpr
        ⟨mem_product.mpr ⟨ib,ia⟩, h, sb, sa, eb.trans ea.symm⟩, rfl⟩)
  rw [← offDiag_card, two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

theorem main : H1 → H2 → OMA.R_Erdos824_erdos_824_variants_squarefree_R2.H2 := by
  intro families pairs j hj
  filter_upwards [families (6*j) (by omega)] with x hx
  obtain ⟨t,s,ht,hx,hs,ha,hi⟩ := hx
  have ht2 : 0 < t*t := by positivity
  have hn : (s.image (σ 1)).card * (x / (t*t)) < s.card := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hi)
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    rw [← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_div_le x (t*t)) hs
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (f := σ 1) (fun a h => mem_image_of_mem _ h) hn
  let u := s.filter fun a => σ 1 a = y
  have hu : x < u.card * (t*t) := (Nat.div_lt_iff_lt_mul ht2).mp hy
  have hc := pairs x y u (by
    intro a h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    exact ⟨(ha a hm).1, (ha a hm).2, he⟩)
  have ht4 : 4 ≤ t^2 := by nlinarith
  have hl : 2 * (t*t) ≤ x := calc
    _ ≤ t^2 * t^2 := Nat.mul_le_mul (by omega) (by rw [sq])
    _ = t^4 := by ring
    _ ≤ t^(6*j) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ x := hx
  have hm : 2 ≤ u.card := le_of_lt (Nat.lt_of_mul_lt_mul_right (hl.trans_lt hu))
  have hb : u.card^2 ≤ 4 * Erdos824.hSquarefree x := by
    have hd : 2 * u.card ≤ u.card * u.card := Nat.mul_le_mul_right _ hm
    rw [sq]
    omega
  have hsq : x^2 < Erdos824.hSquarefree x * t^6 := calc
    _ < (u.card * (t*t))^2 := Nat.pow_lt_pow_left hu (by decide)
    _ = u.card^2 * t^4 := by ring
    _ ≤ (4 * Erdos824.hSquarefree x) * t^4 := Nat.mul_le_mul_right _ hb
    _ ≤ (t^2 * Erdos824.hSquarefree x) * t^4 := by gcongr
    _ = _ := by ring
  rw [pow_mul]
  refine (Nat.pow_lt_pow_left hsq hj.ne').trans_le ?_
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ hx

end OMA.R_Erdos824_erdos_824_variants_squarefree_R2_H2_R1
