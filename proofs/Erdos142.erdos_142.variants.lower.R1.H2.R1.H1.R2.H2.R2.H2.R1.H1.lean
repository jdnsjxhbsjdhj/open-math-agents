import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H2_R1
open Real
open Finset

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R2.H2.R1.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H2.R2.H2.R1.H1 on main.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H2_R1.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  obtain ⟨T, hTsub, hTcard, hTfree⟩ := addRothNumber_spec (s := range N)
  have hbound := Behrend.roth_lower_bound (N := N)
  have hS1 : T.image (fun x => x + 1) ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := mem_range.1 (hTsub hy)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hScard : (T.image (fun x => x + 1)).card = T.card :=
    card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)
  have hSfree : ((T.image (fun x => x + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have h0 : a ∈ t := by
      rw [heq]
      exact ⟨0, by exact_mod_cast (by norm_num : (0 : ℕ) < 3), by simp⟩
    have h1 : a + d ∈ t := by
      rw [heq]
      exact ⟨1, by exact_mod_cast (by norm_num : (1 : ℕ) < 3), by simp⟩
    have h2 : a + 2 * d ∈ t := by
      rw [heq]
      exact ⟨2, by exact_mod_cast (by norm_num : (2 : ℕ) < 3), by simp⟩
    have hd : d ≠ 0 := by
      rintro rfl
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, _, rfl⟩
          simp
        · intro hx
          exact ⟨0, by exact_mod_cast (by norm_num : (0 : ℕ) < 3), by simpa using hx.symm⟩
      rw [ht1] at hcard
      simp at hcard
    obtain ⟨x, hx, hxa⟩ := mem_image.1 (mem_coe.1 (ht h0))
    obtain ⟨y, hy, hya⟩ := mem_image.1 (mem_coe.1 (ht h1))
    obtain ⟨z, hz, hza⟩ := mem_image.1 (mem_coe.1 (ht h2))
    have hxa' : x + 1 = a := hxa
    have hya' : y + 1 = a + d := hya
    have hza' : z + 1 = a + 2 * d := hza
    have hxy : x = y := hTfree (mem_coe.2 hx) (mem_coe.2 hy) (mem_coe.2 hz) (by omega)
    omega
  have hle : T.card ≤ Erdos142.r 3 N := by
    rw [← hScard]
    show (T.image (fun x => x + 1)).card ≤
      sSup {card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞))}
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro m ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    · exact ⟨T.image (fun x => x + 1), hS1, hSfree, rfl⟩
  calc (N : ℝ) * exp (-4 * sqrt (log (N : ℝ))) ≤ (rothNumberNat N : ℝ) := hbound
    _ = (T.card : ℝ) := by rw [rothNumberNat_def, hTcard]
    _ ≤ (Erdos142.r 3 N : ℝ) := mod_cast hle
