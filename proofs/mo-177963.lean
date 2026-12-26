import OMAStatements.S_mo_177963

/-!
Source: https://mathoverflow.net/questions/177963
Credit: @Kay0k1

Degree-one comparison via additive characters. For a surjection to the component group with p-divisible kernel, pullback bijects all characters into any abelian group killed by p. This models the degree-one dual comparison only. The component hypothesis and identification with classifying-space cohomology are external.
-/

open OMA.S_mo_177963

theorem OMA.solution : type_of% @OMA.S_mo_177963.main := by
  intro G Q V _ _ _ p π onto roots tors χ mul
  have one : χ 1 = 0 := by
    have h := mul 1 1
    rw [one_mul] at h
    exact add_left_cancel (show χ 1 + χ 1 = χ 1 + 0 by rw [add_zero]; exact h.symm)
  have pow (g : G) (n : ℕ) : χ (g^n) = n • χ g := by
    induction n with
    | zero => simp [one]
    | succ n ih => rw [pow_succ, mul, ih, succ_nsmul]
  have same (g h : G) (e : π g = π h) : χ g = χ h := by
    obtain ⟨z, hz⟩ := roots (g*h⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
    calc
      χ g = χ ((g*h⁻¹)*h) := by simp
      _ = χ h := by rw [mul, ← hz, pow, tors, zero_add]
  choose s hs using onto
  refine ⟨fun q => χ (s q), ⟨?_, fun g => same _ _ (hs _)⟩, ?_⟩
  · intro x y
    rw [← mul]
    exact same _ _ (by rw [hs, map_mul, hs, hs])
  · intro ψ h
    funext q
    exact (congrArg ψ (hs q)).symm.trans (h.2 _)
