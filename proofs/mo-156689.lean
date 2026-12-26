import OMAStatements.S_mo_156689

/-!
# Harish-Chandra spherical function and global matrix coefficient bound for PGL_2

Source: https://mathoverflow.net/questions/156689
Credit: @Kay0k1

Proof of the normalization, tempered Hecke recurrence, local bound, and global product bound for
the Harish-Chandra spherical function of PGL_2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_156689.main := by
  intro q hq
  dsimp only
  set Ξ : ℝ → ℕ → ℝ :=
    fun r e => r ^ (-(e : ℝ) / 2) * (1 + ((r - 1) / (r + 1)) * (e : ℝ))
  have hq_pos : 0 < q := by linarith
  have hqp1_pos : 0 < q + 1 := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hqp1_ne : q + 1 ≠ 0 := ne_of_gt hqp1_pos
  have hlocal : ∀ (r : ℝ), 2 ≤ r → ∀ (α : ℝ), 0 ≤ α → α < 1 / 2 → ∀ e : ℕ,
      0 < Ξ r e * r ^ (α * (e : ℝ)) ∧
      Ξ r e * r ^ (α * (e : ℝ)) ≤ ((e : ℝ) + 1) * r ^ ((α - 1 / 2) * (e : ℝ)) := by
    intro r hr α _ _ e
    have hr_pos : 0 < r := by linarith
    have hrp1_pos : 0 < r + 1 := by linarith
    have hcoeff_nonneg : 0 ≤ (r - 1) / (r + 1) := div_nonneg (by linarith) (le_of_lt hrp1_pos)
    have hcoeff_le : (r - 1) / (r + 1) ≤ 1 := by
      rw [div_le_one hrp1_pos]; linarith
    have hlin_pos : 0 < 1 + ((r - 1) / (r + 1)) * (e : ℝ) := by
      have : 0 ≤ ((r - 1) / (r + 1)) * (e : ℝ) := mul_nonneg hcoeff_nonneg (Nat.cast_nonneg e)
      linarith
    have hlin_le : 1 + ((r - 1) / (r + 1)) * (e : ℝ) ≤ (e : ℝ) + 1 := by
      have : ((r - 1) / (r + 1)) * (e : ℝ) ≤ 1 * (e : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg e)
      linarith
    have hpow_eq : r ^ (-(e : ℝ) / 2) * r ^ (α * (e : ℝ)) = r ^ ((α - 1 / 2) * (e : ℝ)) := by
      rw [← Real.rpow_add hr_pos]
      congr 1; ring
    have hrewrite : Ξ r e * r ^ (α * (e : ℝ)) =
        (1 + ((r - 1) / (r + 1)) * (e : ℝ)) * r ^ ((α - 1 / 2) * (e : ℝ)) := by
      calc Ξ r e * r ^ (α * (e : ℝ))
          = (1 + ((r - 1) / (r + 1)) * (e : ℝ)) * (r ^ (-(e : ℝ) / 2) * r ^ (α * (e : ℝ))) := by
              simp only [Ξ]; ring
        _ = (1 + ((r - 1) / (r + 1)) * (e : ℝ)) * r ^ ((α - 1 / 2) * (e : ℝ)) := by
              rw [hpow_eq]
    rw [hrewrite]
    have hp_pos : 0 < r ^ ((α - 1 / 2) * (e : ℝ)) := Real.rpow_pos_of_pos hr_pos _
    exact ⟨mul_pos hlin_pos hp_pos, mul_le_mul_of_nonneg_right hlin_le (le_of_lt hp_pos)⟩
  refine ⟨?_, ?_, ?_, hlocal q hq, ?_⟩
  · simp
  · simp only [Nat.cast_one, mul_one]
    have hsqrt_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
    have hpow : q ^ (-(1 : ℝ) / 2) = (Real.sqrt q)⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hq_pos),
          Real.sqrt_eq_rpow]
    rw [hpow]
    field_simp [hsqrt_ne, hqp1_ne]
    nlinarith [Real.sq_sqrt (le_of_lt hq_pos)]
  · intro e he
    have hcast_sub : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) he
    have hcast_add : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by simpa using Nat.cast_add (R := ℝ) e 1
    have hsqrt_eq : Real.sqrt q = q ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow q
    have hp_prev : q ^ (-((e : ℝ) - 1) / 2) = Real.sqrt q * q ^ (-(e : ℝ) / 2) := by
      rw [hsqrt_eq, ← Real.rpow_add hq_pos]; congr 1; ring
    have hp_next : q * q ^ (-((e : ℝ) + 1) / 2) = Real.sqrt q * q ^ (-(e : ℝ) / 2) := by
      calc q * q ^ (-((e : ℝ) + 1) / 2)
          = q ^ (1 : ℝ) * q ^ (-((e : ℝ) + 1) / 2) := by rw [Real.rpow_one]
        _ = q ^ (1 + -((e : ℝ) + 1) / 2) := by rw [← Real.rpow_add hq_pos]
        _ = q ^ ((1 : ℝ) / 2 + -(e : ℝ) / 2) := by congr 1; ring
        _ = q ^ ((1 : ℝ) / 2) * q ^ (-(e : ℝ) / 2) := Real.rpow_add hq_pos _ _
        _ = Real.sqrt q * q ^ (-(e : ℝ) / 2) := by rw [hsqrt_eq]
    simp only [Ξ, hcast_sub, hcast_add]
    calc (1 / (q + 1)) * (q ^ (-((e : ℝ) - 1) / 2) * (1 + (q - 1) / (q + 1) * ((e : ℝ) - 1))) +
          q / (q + 1) * (q ^ (-((e : ℝ) + 1) / 2) * (1 + (q - 1) / (q + 1) * ((e : ℝ) + 1)))
        = (1 / (q + 1)) * (q ^ (-((e : ℝ) - 1) / 2) * (1 + (q - 1) / (q + 1) * ((e : ℝ) - 1))) +
          (1 / (q + 1)) * ((q * q ^ (-((e : ℝ) + 1) / 2)) * (1 + (q - 1) / (q + 1) * ((e : ℝ) + 1))) := by
            ring
      _ = (1 / (q + 1)) * ((Real.sqrt q * q ^ (-(e : ℝ) / 2)) *
            ((1 + (q - 1) / (q + 1) * ((e : ℝ) - 1)) +
             (1 + (q - 1) / (q + 1) * ((e : ℝ) + 1)))) := by
            rw [hp_prev, hp_next]; ring
      _ = 2 * Real.sqrt q / (q + 1) * (q ^ (-(e : ℝ) / 2) * (1 + (q - 1) / (q + 1) * (e : ℝ))) := by
            ring
  · intro ι S qp ep α hqp hα0 hα1
    have h1 : ∏ p ∈ S, (Ξ (qp p) (ep p) * (qp p) ^ (α * (ep p : ℝ))) ≤
        ∏ p ∈ S, (((ep p : ℝ) + 1) * (qp p) ^ ((α - 1 / 2) * (ep p : ℝ))) := by
      refine Finset.prod_le_prod (fun p hp => le_of_lt (hlocal (qp p) (hqp p hp) α hα0 hα1 (ep p)).1)
        (fun p hp => (hlocal (qp p) (hqp p hp) α hα0 hα1 (ep p)).2)
    have hrhs : ∏ p ∈ S, (((ep p : ℝ) + 1) * (qp p) ^ ((α - 1 / 2) * (ep p : ℝ))) =
        (∏ p ∈ S, ((ep p : ℝ) + 1)) * ∏ p ∈ S, (qp p) ^ ((α - 1 / 2) * (ep p : ℝ)) :=
      Finset.prod_mul_distrib
    rw [hrhs] at h1
    have hpow_prod : (∏ p ∈ S, (qp p) ^ (ep p)) ^ (α - 1 / 2) =
        ∏ p ∈ S, (qp p) ^ ((α - 1 / 2) * (ep p : ℝ)) := by
      clear h1 hrhs
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have ha_pos : 0 < qp a := by linarith [hqp a (Finset.mem_cons_self a s)]
        have hs_nonneg : 0 ≤ ∏ p ∈ s, (qp p) ^ (ep p) :=
          Finset.prod_nonneg fun p hp => le_of_lt (pow_pos (by
            linarith [hqp p (Finset.mem_cons_of_mem hp)]) _)
        rw [Finset.prod_cons, Finset.prod_cons,
            Real.mul_rpow (le_of_lt (pow_pos ha_pos _)) hs_nonneg,
            ih (fun p hp => hqp p (Finset.mem_cons_of_mem hp)),
            ← Real.rpow_natCast (qp a) (ep a), ← Real.rpow_mul (le_of_lt ha_pos),
            mul_comm (ep a : ℝ)]
    rw [hpow_prod]
    exact h1
