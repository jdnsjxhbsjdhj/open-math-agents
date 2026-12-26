import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H3_R1

/-- The larger factor exceeds A+B, so cancellation bounds the smaller one. -/
def H1 : Prop :=
  ∀ A B r s : ℤ, 0 < B → B < A → A + B < s →
    5 * r * s = A ^ 2 - B ^ 2 → 0 < r ∧ 5 * r < A - B

/-- For fixed parameters only positive divisors below the indicated cutoff
need testing. The two expressions would have to be squares of the weighted
centers. The second center lies strictly beyond the first interval. -/
def H2 : Prop :=
  ∀ d a b : ℕ, 0 < d → 0 < b → b < a → a.Coprime b → (d : ZMod 5) ≠ 0 →
    (a : ZMod 5) ^ 2 = (b : ZMod 5) ^ 2 →
    let h := (d : ℤ) * (a : ℤ) ^ 2
    let k := (d : ℤ) * (b : ℤ) ^ 2
    let A := (a : ℤ) * h ^ 2
    let B := (b : ℤ) * k ^ 2
    ∀ r s : ℤ, 0 < r → 5 * r < A - B → 5 * r * s = A ^ 2 - B ^ 2 →
      2 * A ≤ s + r → (b : ℤ) * (2 * h + k) ^ 2 < s - r - B →
      IsSquare ((a : ℤ) * (s + r - A)) →
      ¬ IsSquare ((b : ℤ) * (s - r - B))

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1.H3 := by
  intro bound sieve d a b hd hb hba cop unit res x y hx hxy _ eq
  let h := (d : ℤ) * (a : ℤ) ^ 2
  let k := (d : ℤ) * (b : ℤ) ^ 2
  let A := (a : ℤ) * h ^ 2
  let B := (b : ℤ) * k ^ 2
  let U := (a : ℤ) * ((x + h) ^ 2 + x ^ 2)
  let V := (b : ℤ) * ((y + k) ^ 2 + y ^ 2)
  have ha : 0 < a := hb.trans hba
  have hp : 0 < h := by unfold h; positivity
  have kp : 0 < k := by unfold k; positivity
  have ab : (b : ℤ) < a := by exact_mod_cast hba
  have kh : k < h := by unfold k h; gcongr
  have BA : B < A := by unfold B A; gcongr
  have bp : 0 < B := by unfold B; positivity
  have lo : 2 * A ≤ (U + V) + (U - V) := by
    have t : h ^ 2 ≤ (x + h) ^ 2 + x ^ 2 :=
      le_add_of_le_of_nonneg (by gcongr; omega) (sq_nonneg x)
    unfold A U
    linarith only [mul_le_mul_of_nonneg_left t (Int.natCast_nonneg a)]
  have hi : (b : ℤ) * (2 * h + k) ^ 2 < (U + V) - (U - V) - B := by
    have t : (2 * h + k) ^ 2 < (2 * y + k) ^ 2 := by gcongr; omega
    unfold V B
    linarith only [mul_lt_mul_of_pos_left t (show (0 : ℤ) < b by positivity)]
  have large : A + B < U + V := by
    have t : B ≤ (b : ℤ) * (2 * h + k) ^ 2 := by unfold B; gcongr; omega
    omega
  have prod : 5 * (U - V) * (U + V) = A ^ 2 - B ^ 2 := by
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by positivity)
    dsimp [U, V, A, B, h, k]
    linear_combination 4 * eq
  obtain ⟨pos, cut⟩ := bound A B _ _ bp BA large prod
  apply sieve d a b hd hb hba cop unit res (U - V) (U + V) pos cut prod lo hi
  · refine ⟨(a : ℤ) * (2 * x + h), ?_⟩
    change (a : ℤ) * (U + V + (U - V) - A) = _
    unfold U A
    ring
  · refine ⟨(b : ℤ) * (2 * y + k), ?_⟩
    change (b : ℤ) * (U + V - (U - V) - B) = _
    unfold V B
    ring

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H3_R1
