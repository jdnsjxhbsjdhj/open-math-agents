import OMAStatements.S_mo_342890
import Mathlib

open OMA.S_mo_342890

theorem OMA.solution : type_of% @OMA.S_mo_342890.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ a b s h2 hs hb hsq
    constructor
    · constructor
      · intro x y hxy
        have h00 : x.re + s * x.imI = y.re + s * y.imI := congrFun (congrFun hxy 0) 0
        have h01 : b * (x.imJ + s * x.imK) = b * (y.imJ + s * y.imK) :=
          congrFun (congrFun hxy 0) 1
        have h10 : x.imJ - s * x.imK = y.imJ - s * y.imK := congrFun (congrFun hxy 1) 0
        have h11 : x.re - s * x.imI = y.re - s * y.imI := congrFun (congrFun hxy 1) 1
        have h01' : x.imJ + s * x.imK = y.imJ + s * y.imK := mul_left_cancel₀ hb h01
        have hre : x.re = y.re := by
          have : (2 : F) * (x.re - y.re) = 0 := by linear_combination h00 + h11
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
        have himI : x.imI = y.imI := by
          have : (2 : F) * s * (x.imI - y.imI) = 0 := by linear_combination h00 - h11
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hs))
        have himJ : x.imJ = y.imJ := by
          have : (2 : F) * (x.imJ - y.imJ) = 0 := by linear_combination h01' + h10
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
        have himK : x.imK = y.imK := by
          have : (2 : F) * s * (x.imK - y.imK) = 0 := by linear_combination h01' - h10
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hs))
        cases x; cases y; dsimp only at hre himI himJ himK; congr
      · intro M
        refine ⟨⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s),
                 (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩, ?_⟩
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp only [qSplit, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          field_simp [h2, hs, hb] <;> ring
    · intro x
      rw [Matrix.det_fin_two]
      change (x.re + s * x.imI) * (x.re - s * x.imI) -
        (b * (x.imJ + s * x.imK)) * (x.imJ - s * x.imK) =
        x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2
      cases x; dsimp only; rw [← hsq]; ring
  · intro F _ a b x y
    unfold qNrd
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  · intro F _ a b
    refine ⟨{
      carrier := {u | qNrd a b u.val = 1}
      mul_mem' := fun {u v} hu hv => by
        change qNrd a b (u.val * v.val) = 1
        have hmul : qNrd a b (u.val * v.val) = qNrd a b u.val * qNrd a b v.val := by
          unfold qNrd
          simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
          ring
        rw [hmul, hu, hv, mul_one]
      one_mem' := by
        change qNrd a b 1 = 1
        unfold qNrd
        simp
      inv_mem' := fun {u} hu => by
        change qNrd a b u.inv = 1
        have hmul : qNrd a b (u.val * u.inv) = qNrd a b u.val * qNrd a b u.inv := by
          unfold qNrd
          simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
          ring
        have h1 : qNrd a b (u.val * u.inv) = 1 := by
          rw [u.val_inv]; unfold qNrd; simp
        rw [h1, hu, one_mul] at hmul
        exact hmul.symm
    }, fun _ => Iff.rfl⟩
  · intro r V _ _ Δ lam c v heig
    rw [LinearMap.sum_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro i _
    rw [LinearMap.smul_apply, heig i, smul_smul]
