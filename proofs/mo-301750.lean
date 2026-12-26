import OMAStatements.S_mo_301750

open OMA.S_mo_301750 Complex

theorem OMA.solution : type_of% @OMA.S_mo_301750.main := by
  intro n q v t b
  have hd (x : ℂ) : (if b then cosh else fun _ => 1) (x * I) = (if b then cos else fun _ => 1) x := by
    cases b <;> simp [cosh_mul_I]
  have hr (f : ℂ → ℂ) (a : ℂ) : HasDerivAt (fun z => f z * I) (a * I) t ↔ HasDerivAt f a t :=
    ⟨fun h => by simpa [mul_assoc] using h.mul_const (-I), fun h => h.mul_const I⟩
  have ha (i) : acceleration sinh (if b then cosh else fun _ => 1) (fun j => q j t * I) (fun j => v j t * I) i = acceleration sin (if b then cos else fun _ => 1) (fun j => q j t) (fun j => v j t) i * I := by
    simp only [acceleration, Finset.sum_mul, ← sub_mul, sinh_mul_I, hd]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [div_eq_mul_inv, mul_inv, inv_I]
    ring_nf
    simp
  simp only [solvesAt, ← sub_mul, sinh_mul_I, mul_ne_zero_iff_right I_ne_zero, ha, hr]
