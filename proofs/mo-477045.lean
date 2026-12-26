import OMAStatements.S_mo_477045
import Mathlib

open OMA.S_mo_477045

namespace OMA_Helpers

theorem det_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A) : A.det • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨A.adjugate.mulVec v, ?_⟩
    simp [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem natAbs_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A) :
    A.det.natAbs • x = 0 := by
  have h := det_smul A x
  rcases Int.natAbs_eq A.det with e | e
  · rw [e] at h; exact_mod_cast h
  · rw [e, neg_smul, neg_eq_zero] at h; exact_mod_cast h

theorem det_bd {n M : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j : Fin n, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ Nat.factorial n * M ^ n := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (M : ℤ)) (fun i j => by
    have := h i j
    simp only [AbsoluteValue.abs_apply]
    rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at this
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem det_bd2 {n M : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j : Fin n, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ (n * M) ^ n := by
  refine (det_bd A h).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)

theorem order_facts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : matCoker A) (hA : A.det ≠ 0) :
    0 < addOrderOf x ∧ addOrderOf x ∣ A.det.natAbs ∧ addOrderOf x ≤ A.det.natAbs := by
  have hd : addOrderOf x ∣ A.det.natAbs := addOrderOf_dvd_of_nsmul_eq_zero (natAbs_smul A x)
  have hp : 0 < A.det.natAbs := Int.natAbs_pos.mpr hA
  refine ⟨?_, hd, Nat.le_of_dvd hp hd⟩
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_dvd_iff] at hd; omega)

noncomputable def cokEquiv (d : ℕ) :
    matCoker (Matrix.of fun (_ _ : Fin 1) => (d : ℤ)) ≃ₗ[ℤ] ZMod d := by
  let f : (Fin 1 → ℤ) →ₗ[ℤ] ZMod d :=
    { toFun := fun v => ((v 0 : ℤ) : ZMod d)
      map_add' := by intro a b; simp
      map_smul' := by intro a b; simp }
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨c, hc⟩ := ZMod.intCast_surjective z
    exact ⟨fun _ => c, hc⟩
  have hk : LinearMap.ker f = LinearMap.range (Matrix.of fun (_ _ : Fin 1) => (d : ℤ)).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
    change ((v 0 : ℤ) : ZMod d) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun _ => c, ?_⟩
      funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, hc]
    · rintro ⟨w, hw⟩
      refine ⟨w 0, ?_⟩
      rw [← hw]
      simp [Matrix.mulVec, dotProduct]
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hs)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_477045.main := by
  refine ⟨fun n A x => ⟨det_smul A x, natAbs_smul A x⟩, fun n A x hA => order_facts A x hA,
    fun n M A h => ⟨det_bd A h, det_bd2 A h⟩, fun n M A hA h x => ?_,
    fun d _ => ⟨cokEquiv d⟩⟩
  exact ((order_facts A x hA).2.2).trans (det_bd2 A h)
