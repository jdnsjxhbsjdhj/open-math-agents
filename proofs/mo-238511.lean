import OMAStatements.S_mo_238511

open OMA.S_mo_238511

theorem OMA.solution : type_of% @OMA.S_mo_238511.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g n hg hn
    unfold coverGenus
    have hnat : 2 * g - 2 = 2 * (g - 1) := by omega
    have hp : 1 ≤ n ^ (2 * g) := one_le_pow₀ hn
    refine ⟨?_, ?_, ?_⟩
    · rw [hnat]
      have ht : 2 * (1 + n ^ (2 * g) * (g - 1)) - 2 =
          2 * (n ^ (2 * g) * (g - 1)) := by omega
      rw [ht]
      ac_rfl
    · have hm := Nat.mul_le_mul_right (g - 1) hp
      simp only [one_mul] at hm
      omega
    · intro hn'
      have hp' : 1 < n ^ (2 * g) :=
        one_lt_pow₀ (show 1 < n by omega) (show 2 * g ≠ 0 by omega)
      have hm := Nat.mul_lt_mul_of_pos_right hp' (show 0 < g - 1 by omega)
      simp only [one_mul] at hm
      omega
  · intro b g hb hg
    have h₂ : 2 ≤ 2 * b - 2 := by omega
    have h₄ : 4 ≤ 2 * g - 2 := by omega
    exact Nat.mul_le_mul h₂ h₄
  · intro y hy
    have hy₀ : y ≠ 0 := ne_of_gt hy
    have hfun : (fun s : ℝ => Real.log (s ^ (-2 : ℤ))) =
        (fun s : ℝ => (-2 : ℝ) * Real.log s) := by
      funext s
      rw [Real.log_zpow]
      norm_num
    have hfirst (s : ℝ) (hs : s ≠ 0) :
        deriv (fun t : ℝ => (-2 : ℝ) * Real.log t) s = (-2 : ℝ) * s⁻¹ :=
      ((Real.hasDerivAt_log hs).const_mul (-2)).deriv
    have hnear : deriv (fun t : ℝ => (-2 : ℝ) * Real.log t) =ᶠ[nhds y]
        (fun s : ℝ => (-2 : ℝ) * s⁻¹) := by
      filter_upwards [lt_mem_nhds hy] with s hs
      exact hfirst s (ne_of_gt hs)
    rw [hfun, hnear.deriv_eq]
    have hsecond : deriv (fun s : ℝ => (-2 : ℝ) * s⁻¹) y =
        (-2 : ℝ) * (-1 / y ^ 2) := by
      simpa only [Pi.inv_apply, id_eq] using (((hasDerivAt_id y).inv hy₀).const_mul (-2)).deriv
    rw [hsecond]
    field_simp
    <;> ring
  · intro m w H hw hH hm
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hp : 0 < ∑ i : Fin m, -(w i * H i) :=
      Finset.sum_pos (fun i _ => neg_pos.mpr (mul_neg_of_pos_of_neg (hw i) (hH i))) hne
    rw [Finset.sum_neg_distrib] at hp
    exact neg_pos.mp hp
  · intro Hamb r II h
    have hs : 0 ≤ ∑ i : Fin r, (II i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (II i)
    constructor <;> linarith
  · intro K1 K2 a b h₁ h₂ ha hb hab
    have hd : 0 < (a + b) ^ 2 := pow_pos hab _
    have hM : max K1 K2 < 0 := max_lt h₁ h₂
    have hsum : 0 < a ^ 2 + b ^ 2 := by
      rcases lt_or_ge 0 a with h | h
      · linarith [pow_pos h 2, sq_nonneg b]
      · have hb' : 0 < b := by linarith
        linarith [pow_pos hb' 2, sq_nonneg a]
    have hbound : a ^ 2 * K1 + b ^ 2 * K2 ≤ (a ^ 2 + b ^ 2) * max K1 K2 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left K1 K2) (sq_nonneg a),
        mul_le_mul_of_nonneg_left (le_max_right K1 K2) (sq_nonneg b)]
    constructor
    · exact div_neg_of_neg_of_pos (lt_of_le_of_lt hbound (mul_neg_of_pos_of_neg hsum hM)) hd
    · apply (div_le_iff₀ hd).2
      apply hbound.trans
      have hs : (1 / 2 : ℝ) * (a + b)^2 ≤ a^2 + b^2 := by
        nlinarith [sq_nonneg (a - b)]
      calc
        _ ≤ ((1 / 2 : ℝ) * (a + b)^2) * max K1 K2 :=
          mul_le_mul_of_nonpos_right hs hM.le
        _ = _ := by ring
