import OMAStatements.S_mo_309415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309415.main := by
  intro K _ v
  classical
  constructor
  · intro hna n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact le_trans (hna _ _) (max_le ih (if h1 : (1 : K) = 0 then by rw [h1, v.map_zero]; norm_num else by have : Nontrivial K := ⟨⟨1, 0, h1⟩⟩; rw [v.map_one]))
  · intro hbd x y
    let M : ℝ := max (v x) (v y)
    have hM0 : 0 ≤ M := le_trans (v.nonneg x) (le_max_left _ _)
    by_cases hMz : M = 0
    · have hvx : v x = 0 := le_antisymm (hMz ▸ le_max_left _ _) (v.nonneg x)
      have hvy : v y = 0 := le_antisymm (hMz ▸ le_max_right _ _) (v.nonneg y)
      have hx : x = 0 := v.eq_zero.mp hvx
      have hy : y = 0 := v.eq_zero.mp hvy
      simp [hx, hy]
    · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
      have : Nontrivial K := by
        by_cases hx : x = 0
        · refine ⟨⟨y, 0, fun hy ↦ ?_⟩⟩
          have : M = 0 := by simp [M, hx, hy]
          exact hMz this
        · exact ⟨⟨x, 0, hx⟩⟩
      by_contra hgt
      push Not at hgt
      let ε : ℝ := v (x + y) / M - 1
      have hε : 0 < ε := by
        have h1 : 1 < v (x + y) / M := (one_lt_div hMpos).mpr hgt
        linarith
      have hpow_le : ∀ m : ℕ, (1 + ε) ^ m ≤ (m : ℝ) + 1 := by
        intro m
        have h1e : (1 + ε) * M = v (x + y) := by
          dsimp only [ε]; field_simp [hMpos.ne']; ring
        have hsum_le : v ((x + y) ^ m) ≤ ((m : ℝ) + 1) * M ^ m := by
          rw [add_pow]
          have htri : ∀ (s : Finset ℕ) (F : ℕ → K), v (∑ k ∈ s, F k) ≤ ∑ k ∈ s, v (F k) := by
            intro s F
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              exact le_trans (v.add_le _ _) (add_le_add le_rfl ih)
          calc v (∑ k ∈ Finset.range (m + 1), x ^ k * y ^ (m - k) * (m.choose k : K))
              ≤ ∑ k ∈ Finset.range (m + 1), v (x ^ k * y ^ (m - k) * (m.choose k : K)) := htri _ _
            _ ≤ ∑ _k ∈ Finset.range (m + 1), M ^ m := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
                rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
                have hxM : v x ^ k ≤ M ^ k := pow_le_pow_left₀ (v.nonneg x) (le_max_left _ _) k
                have hyM : v y ^ (m - k) ≤ M ^ (m - k) := pow_le_pow_left₀ (v.nonneg y) (le_max_right _ _) _
                have hc : v (m.choose k : K) ≤ 1 := hbd _
                calc v x ^ k * v y ^ (m - k) * v (m.choose k : K)
                    ≤ M ^ k * M ^ (m - k) * 1 := by
                      have hprod := mul_le_mul hxM hyM (pow_nonneg (v.nonneg y) _) (pow_nonneg hM0 _)
                      exact mul_le_mul hprod hc (v.nonneg _) (mul_nonneg (pow_nonneg hM0 _) (pow_nonneg hM0 _))
                  _ = M ^ m := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hkm]
            _ = ((m : ℝ) + 1) * M ^ m := by simp [Finset.sum_const, Finset.card_range]
        rw [v.map_pow, ← h1e, mul_pow] at hsum_le
        exact le_of_mul_le_mul_right hsum_le (pow_pos hMpos m)
      let m : ℕ := Nat.ceil (4 / ε ^ 2) + 3
      have hm_ge : 4 / ε ^ 2 ≤ (m : ℝ) - 3 := by
        have h1 : 4 / ε ^ 2 ≤ (Nat.ceil (4 / ε ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (m : ℝ) = (Nat.ceil (4 / ε ^ 2) : ℝ) + 3 := by push_cast [m]; rfl
        linarith
      have hquad : (m.choose 2 : ℝ) * ε ^ 2 ≤ (1 + ε) ^ m := by
        rw [add_pow]
        have hmem : 2 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hmem' : m - 2 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hterm' := Finset.single_le_sum (f := fun k ↦ (1 : ℝ) ^ k * ε ^ (m - k) * (m.choose k : ℝ))
          (fun k _ ↦ by positivity) hmem'
        have hsub : m - (m - 2) = 2 := by omega
        have hch : m.choose (m - 2) = m.choose 2 := Nat.choose_symm (by omega)
        rw [one_pow, one_mul, hsub, hch, mul_comm] at hterm'
        exact hterm'
      have hch2 : (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hnat : 2 * m.choose 2 = m * (m - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
        have hm1 : 1 ≤ m := by omega
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm1
        rw [← hcast]
        exact_mod_cast hnat
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hm_mul : 4 ≤ ((m : ℝ) - 3) * ε ^ 2 := (div_le_iff₀ hε2).mp hm_ge
      have hbd_m := hpow_le m
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
      have hbig : (m : ℝ) + 1 < (m.choose 2 : ℝ) * ε ^ 2 := by
        nlinarith
      linarith
