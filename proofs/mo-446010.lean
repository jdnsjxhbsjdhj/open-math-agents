import OMAStatements.S_mo_446010

open OMA.S_mo_446010

theorem OMA.solution : type_of% @OMA.S_mo_446010.main := by
  have closed (g k : ℚ) :
      chiFano g k = (g - 1) * k * (k + 1) * (2 * k + 1) / 6 + 2 * k + 1 := by
    unfold chiFano
    ring
  have one (g : ℚ) : chiFano g 1 = g + 2 := by
    unfold chiFano
    ring
  refine ⟨closed, ?_, ?_, ?_, ?_⟩
  · intro g k
    refine ⟨?_, ?_, ?_, one g⟩ <;> unfold chiFano <;> ring
  · intro g hg
    rw [one]
    constructor <;> linarith
  · intro g k
    constructor <;> unfold chiFano <;> ring
  · intro g k
    let q : ℤ := k / 6
    let r : ℤ := k % 6
    have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
    have hr₆ : r < 6 := Int.emod_lt_of_pos _ (by norm_num)
    have hk : k = 6 * q + r := by
      dsimp [q, r]
      omega
    have hd : ∃ n : ℤ, r * (r + 1) * (2 * r + 1) = 6 * n := by
      refine ⟨r * (r + 1) * (2 * r + 1) / 6, ?_⟩
      interval_cases r <;> norm_num
    obtain ⟨n, hn⟩ := hd
    let t : ℤ := 72 * q ^ 3 + (36 * r + 18) * q ^ 2 +
      (6 * r ^ 2 + 6 * r + 1) * q + n
    have ht : k * (k + 1) * (2 * k + 1) = 6 * t := by
      dsimp [t]
      rw [hk]
      linear_combination hn
    have hcast : (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) = 6 * (t : ℚ) := by
      exact_mod_cast ht
    refine ⟨(g - 1) * t + 2 * k + 1, ?_⟩
    rw [closed]
    push_cast
    linear_combination ((g : ℚ) - 1) / 6 * hcast
