import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R3

open Filter

/-- A finite family of forbidden relations costs at most one vertex per edge. -/
def H1 : Prop :=
  ∀ (B T : Finset ℕ) (E : ℕ → Finset (ℕ × ℕ)) (n : ℕ),
    n + (∑ q ∈ T, (E q).card) ≤ B.card →
    ∃ A ⊆ B, A.card = n ∧ ∀ q ∈ T, ∀ x ∈ A, ∀ y ∈ A, (x,y) ∉ E q

theorem deletion : H1 := by
  intro B T E n h
  let D := (T.biUnion E).image Prod.fst
  have hd : D.card ≤ ∑ q ∈ T, (E q).card :=
    Finset.card_image_le.trans Finset.card_biUnion_le
  have hn : n ≤ (B \ D).card :=
    le_trans (by omega : n ≤ B.card - D.card) (Finset.le_card_sdiff D B)
  obtain ⟨A, ha, hc⟩ := Finset.exists_subset_card_eq hn
  refine ⟨A, ha.trans Finset.sdiff_subset, hc, ?_⟩
  intro q hq x hx y _ he
  exact (Finset.mem_sdiff.mp (ha hx)).2
    (Finset.mem_image.mpr ⟨(x,y), Finset.mem_biUnion.mpr ⟨q,hq,he⟩, rfl⟩)

/-- Seek a large pool with a small set S of unrestricted moduli. Outside S,
only the total number of collisions matters. T can include every prime up to
twice the maximum of B outside S. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ B S T : Finset ℕ,
      (S.card : ℝ) ≤ ε * (2 ^ k : ℝ) / (k : ℝ) ∧
      2 ^ k + (∑ q ∈ T, (B.offDiag.filter fun e => e.1 < e.2 ∧ q ∣ e.1 + e.2).card) ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ q : ℕ, q.Prime → q ≤ x + y → q ∉ S → q ∈ T

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H2 := by
  intro del pool ε hε
  filter_upwards [pool ε hε] with k hk
  obtain ⟨B,S,T,hs,hb,ht⟩ := hk
  obtain ⟨A,ha,hc,avoid⟩ := del B T (fun q => B.offDiag.filter fun e => e.1 < e.2 ∧ q ∣ e.1 + e.2) (2 ^ k) hb
  refine ⟨A,hc,le_trans ?_ hs⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨⟨x,y⟩,hxy,hdv⟩ := (Prime.dvd_finsetProd_iff hp.prime
    (fun e : ℕ × ℕ => e.1 + e.2)).mp hd
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
  change q ∣ x + y at hdv
  change x ≠ y at hne
  by_contra hnot
  have hqt := ht x (ha hx) y (ha hy) q hp (Nat.le_of_dvd (by omega) hdv) hnot
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact avoid q hqt x hx y hy (Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨ha hx, ha hy, hne⟩, hl, hdv⟩)
  · exact avoid q hqt y hy x hx (Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨ha hy, ha hx, hne.symm⟩, hl, by simpa [add_comm] using hdv⟩)

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R3
