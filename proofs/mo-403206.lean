import OMAStatements.S_mo_403206
import Mathlib

namespace OMA.P_mo_403206

private lemma part_pd (d : ℕ) (H Hc : ℕ → Type u)
    [∀ i, AddCommGroup (H i)] [∀ i, AddCommGroup (Hc i)]
    (hdual : ∀ j ≤ 2 * d, Nonempty (H j ≃+ Hc (2 * d - j)))
    (hvan : ∀ j > 2 * d, Subsingleton (H j))
    (hZ : Nonempty (Hc (2 * d) ≃+ ℤ))
    (hcv : ∀ i, i ≠ 2 * d → Subsingleton (Hc i)) :
    Nonempty (H 0 ≃+ ℤ) ∧ ∀ j, j ≠ 0 → Subsingleton (H j) := by
  obtain ⟨eZ⟩ := hZ
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e0⟩ := hdual 0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at e0
    exact ⟨e0.trans eZ⟩
  · by_cases hle : j ≤ 2 * d
    · obtain ⟨ej⟩ := hdual j hle
      have hne : 2 * d - j ≠ 2 * d := by omega
      have : Subsingleton (Hc (2 * d - j)) := hcv (2 * d - j) hne
      exact ej.toEquiv.subsingleton
    · exact hvan j (by omega)

private def Hwit : ℕ → Type
  | 0 => ℤ
  | 1 => ℤ
  | _ + 2 => PUnit

private def Hcwit : ℕ → Type
  | 4 => ℤ
  | _ => PUnit

private def instHwit : ∀ i, AddCommGroup (Hwit i)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 1 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

private def instHcwit : ∀ i, AddCommGroup (Hcwit i)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | 2 => inferInstanceAs (AddCommGroup PUnit)
  | 3 => inferInstanceAs (AddCommGroup PUnit)
  | 4 => inferInstanceAs (AddCommGroup ℤ)
  | _ + 5 => inferInstanceAs (AddCommGroup PUnit)

private lemma hcwit_sub : ∀ i, i ≠ 4 → @Subsingleton (Hcwit i)
  | 0, _ => inferInstanceAs (Subsingleton PUnit)
  | 1, _ => inferInstanceAs (Subsingleton PUnit)
  | 2, _ => inferInstanceAs (Subsingleton PUnit)
  | 3, _ => inferInstanceAs (Subsingleton PUnit)
  | 4, h => absurd rfl h
  | _ + 5, _ => inferInstanceAs (Subsingleton PUnit)

end OMA.P_mo_403206

theorem OMA.solution : type_of% @OMA.S_mo_403206.main := by
  refine ⟨OMA.P_mo_403206.part_pd, OMA.P_mo_403206.part_pd 2, ?_, ?_⟩
  · intro n b bc hdu
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [hdu j (by omega), ← mul_assoc, ← pow_add]
      have hsign : (-1 : ℤ) ^ j = (-1 : ℤ) ^ (n + (n - j)) := by
        have h1 : n + (n - j) = 2 * (n - j) + j := by omega
        rw [h1, pow_add, pow_mul]
        norm_num
      rw [hsign]
  · refine ⟨OMA.P_mo_403206.Hwit, OMA.P_mo_403206.Hcwit,
      OMA.P_mo_403206.instHwit, OMA.P_mo_403206.instHcwit,
      ⟨AddEquiv.refl ℤ⟩, OMA.P_mo_403206.hcwit_sub, ⟨AddEquiv.refl ℤ⟩, ?_⟩
    intro hsub
    have h01 : (0 : ℤ) = 1 := @Subsingleton.elim ℤ hsub 0 1
    exact zero_ne_one h01
