import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @remuonageru

private lemma twice_triangle (n : ℕ) :
    2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (n + 1) := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

/-- A Bézout certificate for the odd coefficient. The inverse of 1+36r
modulo 32 truncates after its quadratic term, since 32 divides 36³. -/
private lemma cancel_odd (r x y : ℤ) (h : 32 * y = 243 * (36 * r + 1) * x) :
    32 ∣ x := by
  let a := 27 * (1 - 36 * r + (36 * r) ^ 2)
  refine ⟨a * y - (205 + 6561 * 1458 * r ^ 3) * x, ?_⟩
  dsimp [a]
  linear_combination -27 * (1 - 36 * r + (36 * r) ^ 2) * h

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro r s t h
  let c := 2 * r + s
  let p := c * (c + 1) / 2
  let q := 18 * r ^ 2 + 15 * r
  let M := 9 * (r : ℤ) + 1 + 81 * t
  let D : ℤ := ((36 * r + 1 : ℕ) : ℤ)
  let C : ℤ := ((5103 * r ^ 3 + 4104 * r ^ 2 + 297 * (r * (r + 1) / 2) + 1 : ℕ) : ℤ)
  change p % 32 = q % 32 ∧ M ^ 3 = C + 243 * D * (((p : ℤ) - q) / 32)
  have eq : 32 * (M ^ 3 - C) = 243 * D * ((p : ℤ) - q) := by
    have hc := twice_triangle c
    have hr := twice_triangle r
    zify at h
    dsimp [M, C, D, p, q, c] at hc ⊢
    push_cast at hc hr ⊢
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination 243 * h - 243 * (36 * (r : ℤ) + 1) * hc - 9504 * hr
  have hd : 32 ∣ (p : ℤ) - q := by
    unfold D at eq
    push_cast at eq
    exact cancel_odd r _ _ eq
  constructor
  · omega
  · have hx := Int.mul_ediv_cancel' hd
    apply mul_left_cancel₀ (show (32 : ℤ) ≠ 0 by decide)
    linear_combination eq - 243 * D * hx
