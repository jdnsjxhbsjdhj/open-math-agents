import OMAStatements.S_mo_371724
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  open Polynomial S_mo_371724 in
  intro K _
  have h (n : ℕ) (p : K[X]) : p ∈ Ideal.span {X ^ n} ↔ ∀ i < n, p.coeff i = 0 := by
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
  have h' (f : Module.Dual K K) (a : K) : f a = a * f 1 := by simpa using f.map_smul a 1
  refine ⟨fun B _ _ _ => ⟨by simp [two_mul], { Prod.instAddCommGroup with
      mul := trivialExtMul
      one := (1, 0)
      mul_assoc x y z := show trivialExtMul (trivialExtMul x y) z = trivialExtMul x (trivialExtMul y z) by
        ext <;> simp [trivialExtMul, mul_assoc, add_assoc]
      one_mul x := show trivialExtMul (1, 0) x = x by ext <;> simp [trivialExtMul]
      mul_one x := show trivialExtMul x (1, 0) = x by ext <;> simp [trivialExtMul]
      left_distrib x y z := show trivialExtMul x (y + z) = trivialExtMul x y + trivialExtMul x z by
        ext <;> simp [trivialExtMul, mul_add, add_mul]; abel
      right_distrib x y z := show trivialExtMul (x + y) z = trivialExtMul x z + trivialExtMul y z by
        ext <;> simp [trivialExtMul, mul_add, add_mul]; abel
      zero_mul x := show trivialExtMul 0 x = 0 by ext <;> simp [trivialExtMul]
      mul_zero x := show trivialExtMul x 0 = 0 by ext <;> simp [trivialExtMul] }, rfl, rfl,
      fun _ _ => rfl⟩,
    ⟨({ toLinearMap := ((Ideal.span {(X : K[X]) ^ 2}).restrictScalars K).liftQ
          ((lcoeff K 0).prod ((lcoeff K 1).smulRight LinearMap.id)) fun p hp => by simp [(h 2 p).1 hp]
        invFun x := Ideal.Quotient.mk _ (C x.1 + C (x.2 1) * X)
        left_inv q := by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk _ (C (p.coeff 0) + C (p.coeff 1 * 1) * X) = _
          rw [Ideal.Quotient.eq, h]
          intro i hi
          interval_cases i <;> simp [coeff_X, coeff_C]
        right_inv x := Prod.ext (show (C x.1 + C (x.2 1) * X).coeff 0 = x.1 by simp)
          (LinearMap.ext_ring (show (C x.1 + C (x.2 1) * X).coeff 1 * 1 = x.2 1 by
            simp [coeff_C])) } :
        (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2}) ≃ₗ[K] (K × Module.Dual K K)).symm, by show Ideal.Quotient.mk _ _ = _; simp,
      fun x y => ?_⟩, fun B _ _ _ => ⟨fun e => ?_⟩⟩
  · change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-(C (x.2 1) * C (y.2 1)), by simp [trivialExtMul, h' y.2 x.1, h' x.2 y.1]; ring⟩
  · let f := LinearMap.pi fun i : Fin 3 => lcoeff K i
    have hk : LinearMap.ker f = (Ideal.span {(X : K[X]) ^ 3}).restrictScalars K := by
      ext p; simp [f, h, funext_iff, Fin.forall_iff]
    have := (f.quotKerEquivOfSurjective fun v => ⟨C (v 0) + C (v 1) * X + C (v 2) * X ^ 2, by
      ext i; fin_cases i <;> simp [f, coeff_X, coeff_C]⟩).finrank_eq
    rw [hk, Module.finrank_fin_fun] at this
    have := e.finrank_eq.trans this
    simp at this; omega
