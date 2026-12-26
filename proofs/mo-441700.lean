import OMAStatements.S_mo_441700
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_441700

lemma dvd_part : (X ^ 6 : Polynomial ℤ) ∣ (e4Poly ^ 3 - e6Poly ^ 2 - C 1728 * deltaPoly) := by
  refine ⟨C (-18748800) * X ^ 0 + C (3957458688) * X ^ 1 + C (132289046208) * X ^ 2 + C (1090744862976) * X ^ 3 + C (5279651414784) * X ^ 4 + C (17809569792000) * X ^ 5 + C (32665185792000) * X ^ 6 + C (46282005504000) * X ^ 7 + C (48063891456000) * X ^ 8 + C (27653197824000) * X ^ 9, ?_⟩
  unfold e4Poly e6Poly deltaPoly
  simp only [map_ofNat, map_neg]
  ring

lemma dim_part (k : ℕ) (hk : k % 2 = 0) :
    dimMk k = if k % 12 = 2 then k / 12 else k / 12 + 1 := by
  unfold dimMk
  symm
  rw [← Finset.card_range (if k % 12 = 2 then k / 12 else k / 12 + 1)]
  refine Finset.card_bij
    (fun j _ => ((k / 2 - 3 * (k / 2 % 2)) / 2 - 3 * j, k / 2 % 2 + 2 * j)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_range]
      split_ifs at hj <;> omega
    · simp only [Finset.mem_range]
      split_ifs at hj <;> omega
    · dsimp only
      split_ifs at hj <;> omega
  · intro a _ b _ h
    have := congrArg Prod.snd h
    dsimp only at this
    omega
  · rintro ⟨a, b⟩ h
    have h2 := (Finset.mem_filter.1 h).2
    dsimp only at h2
    refine ⟨b / 2, ?_, ?_⟩
    · rw [Finset.mem_range]
      split_ifs <;> omega
    · refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_441700.main := by
  refine ⟨OMA_Helpers.dvd_part, OMA_Helpers.dim_part, ?_, ?_, ?_, ?_⟩
  · rw [OMA_Helpers.dim_part 8 (by norm_num)]; norm_num
  · rw [OMA_Helpers.dim_part 12 (by norm_num)]; norm_num
  · rw [OMA_Helpers.dim_part 16 (by norm_num)]; norm_num
  · rw [OMA_Helpers.dim_part 36 (by norm_num)]; norm_num
