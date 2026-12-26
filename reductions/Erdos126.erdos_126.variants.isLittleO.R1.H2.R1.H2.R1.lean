import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A Chebyshev upper bound at a fixed fraction of the dyadic scale. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C K : ℕ, 1 ≤ C ∧ 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    2 * (m * k) * (((range (2 ^ k / C + 1)).filter Nat.Prime).card) ≤ 2 ^ k

/-- For any fixed cutoff fraction, construct a pool of twice the needed size
in which every matching of pairs labelled by distinct large prime divisors
of their sums is small. Triples record the two endpoints and the label. -/
def H2 : Prop :=
  ∀ m C : ℕ, 1 ≤ m → 1 ≤ C → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ B : Finset ℕ, 2 * 2 ^ k ≤ B.card ∧
      ∀ T : Finset (ℕ × ℕ × ℕ),
        (∀ t ∈ T, t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.1 ≠ t.2.1 ∧
          Nat.Prime t.2.2 ∧ 2 ^ k / C < t.2.2 ∧ t.2.2 ∣ t.1 + t.2.1) →
        (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
          s.1 ≠ t.1 ∧ s.1 ≠ t.2.1 ∧ s.2.1 ≠ t.1 ∧ s.2.1 ≠ t.2.1 ∧ s.2.2 ≠ t.2.2) →
        2 * (m * k) * T.card ≤ 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm
  obtain ⟨C, L, hC, hL, small⟩ := h₁ m hm
  obtain ⟨K, large⟩ := h₂ m C hm hC
  refine ⟨max L K, le_max_of_le_left hL, ?_⟩
  intro k hk
  obtain ⟨hl, hr⟩ := max_le_iff.mp hk
  obtain ⟨B, hb, bound⟩ := large k hr
  let good := fun T : Finset (ℕ × ℕ × ℕ) =>
    (∀ t ∈ T, t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.1 ≠ t.2.1 ∧
      Nat.Prime t.2.2 ∧ 2 ^ k / C < t.2.2 ∧ t.2.2 ∣ t.1 + t.2.1) ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      s.1 ≠ t.1 ∧ s.1 ≠ t.2.1 ∧ s.2.1 ≠ t.1 ∧ s.2.1 ≠ t.2.1 ∧ s.2.2 ≠ t.2.2)
  have hmk : 1 ≤ m * k := Nat.mul_pos hm (hL.trans hl)
  have size : ∀ T, good T → 2 * T.card ≤ 2 ^ k := by
    intro T ht
    exact le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * (m * k))) (bound T ht.1 ht.2)
  let sizes := (range (2 ^ k + 1)).filter fun n => ∃ T, good T ∧ T.card = n
  have mem : ∀ T, good T → T.card ∈ sizes := by
    intro T ht
    have := size T ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), T, ht, rfl⟩
  obtain ⟨n, hn, hmax⟩ := exists_max_image sizes id ⟨_, mem ∅ (by simp [good])⟩
  obtain ⟨T, ht, rfl⟩ := (mem_filter.mp hn).2
  let X := T.image fun t => t.1
  let Y := T.image fun t => t.2.1
  let P := T.image fun t => t.2.2
  have enough : 2 ^ k ≤ (B \ (X ∪ Y)).card := by
    have hx : X.card ≤ T.card := card_image_le
    have hy : Y.card ≤ T.card := card_image_le
    have := size T ht
    have := card_union_le X Y
    apply le_trans _ (le_card_sdiff (X ∪ Y) B)
    omega
  obtain ⟨A, ha, ha'⟩ := exists_subset_card_eq enough
  refine ⟨A, ha', ?_⟩
  let S := (range (2 ^ k / C + 1)).filter Nat.Prime
  have cover : (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors ⊆ S ∪ P := by
    intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases low : q ≤ 2 ^ k / C
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
    apply mem_union_right
    by_contra fresh
    obtain ⟨⟨x,y⟩, hxy, hd'⟩ := (hp.prime.dvd_finsetProd_iff
      (fun p : ℕ × ℕ => p.1 + p.2)).mp hd
    obtain ⟨ax, ay, ne⟩ := mem_offDiag.mp hxy
    obtain ⟨bx, nx⟩ := mem_sdiff.mp (ha ax)
    obtain ⟨by', ny⟩ := mem_sdiff.mp (ha ay)
    let u := (x,y,q)
    have sep : ∀ t ∈ T, t.1 ≠ x ∧ t.1 ≠ y ∧ t.2.1 ≠ x ∧ t.2.1 ≠ y ∧ t.2.2 ≠ q := by
      intro t h
      exact ⟨fun e => nx (mem_union_left _ (mem_image.mpr ⟨t,h,e⟩)),
        fun e => ny (mem_union_left _ (mem_image.mpr ⟨t,h,e⟩)),
        fun e => nx (mem_union_right _ (mem_image.mpr ⟨t,h,e⟩)),
        fun e => ny (mem_union_right _ (mem_image.mpr ⟨t,h,e⟩)),
        fun e => fresh (mem_image.mpr ⟨t,h,e⟩)⟩
    have hu : good (insert u T) := by
      constructor
      · intro t h
        rcases mem_insert.mp h with rfl | h
        · exact ⟨bx, by', ne, hp, lt_of_not_ge low, hd'⟩
        · exact ht.1 t h
      · intro s hs t hst hne
        rcases mem_insert.mp hs with hs | hs <;> rcases mem_insert.mp hst with he | he
        · exact (hne (hs.trans he.symm)).elim
        · subst s
          obtain ⟨a,b,c,d,e⟩ := sep t he
          exact ⟨a.symm,c.symm,b.symm,d.symm,e.symm⟩
        · subst t
          exact sep s hs
        · exact ht.2 s hs t he hne
    have hn' : u ∉ T := fun h => (sep u h).1 rfl
    have bad : (insert u T).card ≤ T.card := hmax _ (mem _ hu)
    rw [card_insert_of_notMem hn'] at bad
    omega
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le S P)))
  have hs : 2 * (m * k) * S.card ≤ 2 ^ k := small k hl
  have hp : P.card ≤ T.card := card_image_le
  have ht' := bound T ht.1 ht.2
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at hs ht'
  have := Nat.mul_le_mul_left (m * k) hp
  omega

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1
