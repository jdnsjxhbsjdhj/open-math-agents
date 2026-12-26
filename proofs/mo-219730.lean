import OMAStatements.S_mo_219730

section
open OMA.S_mo_219730 Polynomial Matrix

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ}
  (A : Matrix (Fin n) (Fin n) K[X])

theorem conn_add_aux : Function.Semiconj₂ (conn A) (· + ·) (· + ·) := by
  intro u v
  ext
  simp [conn, mulVec_add]
  abel

theorem conn_smul_aux (f : K[X]) (v : Fin n → K[X]) :
    conn A (f • v) = f • conn A v + derivative f • v := by
  funext i
  simp [conn, mulVec_smul]
  ring

theorem iter_X_aux (m : ℕ) (v : Fin n → K[X]) :
    (conn A)^[m + 1] (X (R := K) • v) =
      X (R := K) • (conn A)^[m + 1] v + C ((m + 1 : ℕ) : K) • (conn A)^[m] v := by
  induction m with
  | zero => simpa using conn_smul_aux A X v
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, conn_add_aux, conn_smul_aux, conn_smul_aux]
    simp only [derivative_X, derivative_C, one_smul, zero_smul, add_zero,
      ← Function.iterate_succ_apply']
    simp only [Nat.cast_succ, map_add, map_one, add_smul, one_smul]
    abel

theorem iter_linear_aux (f : K[X]) (v : Fin n → K[X]) :
    (conn A)^[p] (f • v) = f • (conn A)^[p] v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.1.ne_zero
  induction f using Polynomial.induction_on with
  | C c => exact Function.Commute.iterate_left (fun w => by simp [conn_smul_aux]) _ v
  | add f g hf hg => rw [add_smul, add_smul, (conn_add_aux A).iterate, hf, hg]
  | monomial k c ih =>
    rw [pow_succ', mul_left_comm, mul_smul X, mul_smul X, iter_X_aux, CharP.cast_eq_zero, map_zero,
      zero_smul, add_zero, ih]

theorem OMA.solution : type_of% @OMA.S_mo_219730.main := by
  intro K p _ hp _
  refine ⟨fun f => ⟨fun hf k hk => ?_, fun hf => ?_⟩, fun f => ?_, fun _ => iter_linear_aux p, ?_⟩
  · rw [← expand_contract p hf hp.1.ne_zero, coeff_expand hp.1.pos, if_neg hk]
  · ext k
    rw [coeff_derivative, coeff_zero, ← Nat.cast_add_one, mul_eq_zero, CharP.cast_eq_zero_iff K p]
    exact or_iff_not_imp_right.2 (hf _)
  · ext m
    simp [coeff_iterate_derivative, (CharP.cast_eq_zero_iff K p _).2
      ((hp.1.dvd_factorial.2 le_rfl).trans (Nat.factorial_dvd_descFactorial _ _))]
  · intro n A Y hY hcol w
    have hz := Function.iterate_fixed (show conn A 0 = 0 by ext; simp [conn])
    have hh (u : Fin n → K[X]) : (conn A)^[p] (Y *ᵥ u) = 0 := by
      rw [show Y *ᵥ u = ∑ j, u j • fun i => Y i j by
        ext
        simp [mulVec, dotProduct, mul_comm]]
      exact Finset.sum_induction _ (fun v => (conn A)^[p] v = 0)
        (fun a b ha hb => ((conn_add_aux A).iterate p a b).trans (by simp [ha, hb])) (hz p)
        fun j _ => by
          rw [iter_linear_aux, ← Nat.succ_pred_prime hp.1, Function.iterate_succ_apply, hcol, hz,
            smul_zero]
    simpa [hY, funext_iff, mul_adjugate, smul_mulVec, iter_linear_aux] using hh (adjugate Y *ᵥ w)

end
