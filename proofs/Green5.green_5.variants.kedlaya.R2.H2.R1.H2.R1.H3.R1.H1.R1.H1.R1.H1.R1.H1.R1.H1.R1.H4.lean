import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Map a Sylow subgroup of a normal nilpotent Hall subgroup into the maximal
subgroup and then into the ambient simple group. Frattini's argument gives
normality in the maximal subgroup. The Sylow index congruence gives the
ambient Sylow property.
-/

-- Credit: @bigdegenenergy

open Subgroup

namespace OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4
private theorem hall_normalizer {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : IsCoatom M) (K : Subgroup M) (hK : K ≠ ⊥)
    [K.Normal] [Group.IsNilpotent K] (hc : (Nat.card K).Coprime K.index) :
    ∃ p, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S, M = normalizer (P : Set S) := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hK)
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p K := default
  let Q : Subgroup M := (P : Subgroup K).map K.subtype
  have hQindex : ¬ p ∣ Q.index := by
    rw [show Q.index = (P : Subgroup K).index * K.index from index_map_subtype _]
    exact hp.not_dvd_mul P.not_dvd_index (fun hd =>
      hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpd hd))
  have hQnormal : Q.Normal := by
    have hle : K ≤ normalizer (Q : Set M) := by
      have h := (P : Subgroup K).le_normalizer_map K.subtype
      rw [normalizer_eq_top_iff.mpr (inferInstance : (P : Subgroup K).Normal),
        ← K.subtype.range_eq_map, K.range_subtype] at h
      exact h
    exact normalizer_eq_top_iff.mp (by
      have hf : normalizer (Q : Set M) ⊔ K = ⊤ := P.normalizer_sup_eq_top
      rwa [sup_of_le_left hle] at hf)
  let R : Subgroup S := Q.map M.subtype
  have hRM : R ≤ M := map_subtype_le Q
  have hN : M = normalizer (R : Set S) := by
    have hle := Q.le_normalizer_map M.subtype
    rw [normalizer_eq_top_iff.mpr hQnormal, ← M.subtype.range_eq_map, M.range_subtype] at hle
    refine ((hM.le_iff_eq ?_).mp hle).symm
    intro htop
    have hn : R.Normal := normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R hn with hR | hR
    · have hcardR : Nat.card R = Nat.card (P : Subgroup K) := by
        rw [show R = Q.map M.subtype from rfl, card_map_of_injective M.subtype_injective,
          show Q = (P : Subgroup K).map K.subtype from rfl, card_map_of_injective K.subtype_injective]
      have hd := P.dvd_card_of_dvd_card hpd
      rw [← hcardR, hR, card_bot] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    · exact hM.ne_top (top_le_iff.mp (hR ▸ hRM))
  have hRp : IsPGroup p R := (P.isPGroup'.map K.subtype).map M.subtype
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hRp
  have hrel : R.relIndex M = Q.index := by
    rw [show R = Q.map M.subtype from rfl]
    exact congrArg index (comap_map_eq_self_of_injective M.subtype_injective Q)
  have hRindex : ¬ p ∣ R.index := by
    intro hd
    have hmod := Sylow.card_quotient_normalizer_modEq_card_quotient hk
    change R.relIndex (normalizer (R : Set S)) ≡ R.index [MOD p] at hmod
    rw [← hN, hrel] at hmod
    exact hQindex (Nat.modEq_zero_iff_dvd.mp (hmod.trans hd.modEq_zero_nat))
  exact ⟨p, hp, hpd.trans ((card_subgroup_dvd_card K).trans (card_subgroup_dvd_card M)),
    hRp.toSylow hRindex, hN⟩

end OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro S _ _ _ M hM
  rintro ⟨K, hK, hKn, hnil, hc⟩
  exact OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.hall_normalizer hM K hK hc
