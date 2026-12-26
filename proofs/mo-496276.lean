import OMAStatements.S_mo_496276

open OMA.S_mo_496276
open PowerSeries

namespace OMA.P_mo_496276

def geom : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1

lemma geom_integralComputable (p : ℕ) : integralComputable p geom := by
  constructor
  · intro n
    by_cases hn : n = 0 <;> simp [geom, hn]
  · have hzero : PrimrecPred (fun n : ℕ => n = 0) :=
      Primrec.eq.comp Primrec.id (Primrec.const 0)
    exact (Primrec.ite hzero (Primrec.const (Encodable.encode (0 : ℚ)))
      (Primrec.const (Encodable.encode (1 : ℚ)))).to_comp.of_eq
        (fun n => by by_cases hn : n = 0 <;> simp [geom, hn])

lemma zero_integralComputable (p : ℕ) : integralComputable p 0 := by
  constructor
  · intro n
    simp
  · exact (Computable.const (Encodable.encode (0 : ℚ))).of_eq (fun n => by simp)

lemma zero_boundedAt (p : ℕ) (r : ℝ) : boundedAt p 0 r :=
  ⟨0, fun n => by simp⟩

lemma geom_not_beyondUnit (p : ℕ) : ¬ beyondUnit p geom := by
  rintro ⟨r, hr, C, hC⟩
  obtain ⟨n, hn, hpow⟩ :=
    ((Filter.eventually_gt_atTop (0 : ℕ)).and
      ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop C)).exists
  have hle : r ^ n ≤ C := by simpa [geom, hn.ne'] using hC n
  exact (not_lt_of_ge hle) hpow

noncomputable def equation (i : Fin 2) : Polynomial ℤ :=
  if i = 0 then Polynomial.X - Polynomial.X ^ 2 else 1

lemma equation_nonzero : equation 0 ≠ 0 := by
  intro h
  have hCoeff := congrArg (fun P : Polynomial ℤ => P.coeff 1) h
  norm_num [equation, Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hCoeff

lemma solves_equation_iff (f : PowerSeries ℚ) :
    solves (d := 1) equation f ↔ (X - X ^ 2) * derivative ℚ f = f := by
  simp [solves, equation]

lemma geom_solves : solves (d := 1) equation geom := by
  rw [solves_equation_iff, sub_mul]
  ext n
  rcases n with _ | _ | n
  · simp [geom, map_sub, coeff_zero_X_mul, coeff_X_pow_mul']
  · simp [geom, map_sub, coeff_succ_X_mul, coeff_X_pow_mul', coeff_derivative]
  · rw [map_sub, coeff_X_pow_mul (derivative ℚ geom) 2 n]
    simp [geom, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ] <;> ring

end OMA.P_mo_496276

open OMA.P_mo_496276

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496276.main) := by
  intro h
  have hzero : solves (d := 1) equation (0 : PowerSeries ℚ) := by
    rw [solves_equation_iff]
    simp
  have hagree : ∀ i : Fin 1,
      constantCoeff ((derivative ℚ)^[i.val] (0 : PowerSeries ℚ)) =
      constantCoeff ((derivative ℚ)^[i.val] geom) := by
    intro i
    fin_cases i
    simp [geom, constantCoeff_mk]
  have hsame := h 2 Nat.prime_two 2 (by norm_num) 1 (by omega)
    equation equation_nonzero 0 geom
    (zero_integralComputable 2) (geom_integralComputable 2)
    (Or.inr (fun r _ _ => zero_boundedAt 2 r)) (Or.inl (geom_not_beyondUnit 2))
    hzero geom_solves hagree
  exact geom_not_beyondUnit 2 (hsame.mp ⟨2, by norm_num, zero_boundedAt 2 2⟩)
