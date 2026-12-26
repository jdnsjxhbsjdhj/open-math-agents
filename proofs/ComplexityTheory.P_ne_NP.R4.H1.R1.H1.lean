import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R1.H1`

Proves Yao's averaging principle for probabilistic one-way function inverters by fiberwise
summation (`Fintype.sum_prod_type_right`) over fixed coin strings `r : Fin m → Bool` and strict
inequality summation over the nonempty finite space `Fin m → Bool`.
-/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H1 := by
  intro f invert n m q hdet
  rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n + m))]
  have hc :
      ((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin m → Bool) =>
        let y := f (List.ofFn sample.1)
        f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) =
      ∑ r : Fin m → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, List.ofFn r)) = y).card : ℚ) := by
    rw [← Nat.cast_sum, Nat.cast_inj]
    simp only [Finset.card_filter]
    exact Fintype.sum_prod_type_right _
  rw [hc]
  calc
    _ < ∑ _r : Fin m → Bool, q * (2 : ℚ) ^ n := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro r _
      exact (div_lt_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ n)).mp (hdet r)
    _ = q * (2 : ℚ) ^ (n + m) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      ring
