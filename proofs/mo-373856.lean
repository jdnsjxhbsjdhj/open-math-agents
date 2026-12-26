import OMAStatements.S_mo_373856

/-!
# Proof for torsion reduction bounds and endomorphism-ring rank constraints

Source: https://mathoverflow.net/questions/373856
Credit: @Kay0k1
-/

private lemma card_dvd_of_injective_hom {G H : Type} [CommGroup G] [Fintype G]
    [CommGroup H] [Fintype H] (f : G →* H) (hf : Function.Injective f) :
    Fintype.card G ∣ Fintype.card H := by
  have heq : Fintype.card G = Nat.card f.range := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective (f.rangeRestrict)
      ⟨fun a b hab => hf (congrArg Subtype.val hab), f.rangeRestrict_surjective⟩))
  rw [heq, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card f.range

theorem OMA.solution : type_of% @OMA.S_mo_373856.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Good-reduction divisibility across two primes
    intro G H1 H2 _ _ _ _ _ _ red1 red2 h1 h2
    exact Nat.dvd_gcd (card_dvd_of_injective_hom red1 h1) (card_dvd_of_injective_hom red2 h2)
  · -- (2) Prime-order rigidity
    intro G H1 H2 _ _ _ _ _ _ red1 red2 P l h1 h2 hl hord hgcd
    have hdvd_l : Fintype.card G ∣ l := by
      rw [← hgcd]
      exact Nat.dvd_gcd (card_dvd_of_injective_hom red1 h1) (card_dvd_of_injective_hom red2 h2)
    have hl_dvd : l ∣ Fintype.card G := by
      rw [← hord]; exact orderOf_dvd_card
    have hcard : Fintype.card G = l := Nat.dvd_antisymm hdvd_l hl_dvd
    refine ⟨hcard, ?_⟩
    have hsub_card : Nat.card (Subgroup.zpowers P) = Fintype.card G := by
      rw [Nat.card_zpowers, hord, hcard]
    have htop : Subgroup.zpowers P = ⊤ :=
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers P) (by simpa [Nat.card_eq_fintype_card] using hsub_card)
    intro Q
    rw [htop]; trivial
  · -- (3) Endomorphism-field rank divisibility
    intro K M _ _ _ _ _ _ _ _
    have hmul : Module.finrank ℚ M = Module.finrank ℚ K * Module.finrank K M :=
      (Module.finrank_mul_finrank ℚ K M).symm
    refine ⟨⟨Module.finrank K M, hmul⟩, ?_⟩
    intro hlt
    by_cases hpos : Module.finrank K M = 0
    · rw [hmul, hpos, mul_zero]
    · have h1 : 1 ≤ Module.finrank K M := Nat.pos_of_ne_zero hpos
      have hge : Module.finrank ℚ K ≤ Module.finrank ℚ M := by
        rw [hmul]
        exact Nat.le_mul_of_pos_right _ h1
      omega
  · -- (4) Exact annihilator preservation under R-linear reduction
    intro R G H _ _ _ _ _ red hred x r
    constructor
    · intro h
      rw [← map_smul, h, map_zero]
    · intro h
      rw [← map_smul] at h
      exact hred (by simpa using h)
