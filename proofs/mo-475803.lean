import OMAStatements.S_mo_475803
import Mathlib

open OMA.S_mo_475803

theorem OMA.solution : type_of% @OMA.S_mo_475803.main := by
  refine ⟨?_, ?_⟩
  · intro R _ p f₁ g₁ f₂ g₂ r m
    have hdsq : w1Diff (w1Diff p) = 0 := by
      simp [w1Diff]
    have hleib_even : w1Diff (w1Mul (f₁, 0) (f₂, g₂)) =
        w1Mul (w1Diff (f₁, 0)) (f₂, g₂) + w1Mul (f₁, 0) (w1Diff (f₂, g₂)) := by
      apply Prod.ext <;> dsimp [w1Diff, w1Mul] <;> ring
    have hleib_odd : w1Diff (w1Mul (0, g₁) (f₂, g₂)) =
        w1Mul (w1Diff (0, g₁)) (f₂, g₂) - w1Mul (0, g₁) (w1Diff (f₂, g₂)) := by
      apply Prod.ext <;> dsimp [w1Diff, w1Mul] <;> ring
    have hhtpy : w1Diff (w1Hom p) + w1Hom (w1Diff p) = p - w1Inc (w1Aug p) := by
      apply Prod.ext
      · dsimp [w1Diff, w1Hom, w1Inc, w1Aug]
        have hx : Polynomial.X * p.1.divX + Polynomial.C (p.1.coeff 0) = p.1 :=
          Polynomial.X_mul_divX_add p.1
        have : Polynomial.X * p.1.divX = p.1 - Polynomial.C (p.1.coeff 0) :=
          eq_sub_of_add_eq hx
        simpa using this
      · dsimp [w1Diff, w1Hom, w1Inc, w1Aug]
        ext k
        rw [zero_add, sub_zero, Polynomial.coeff_divX, Polynomial.coeff_X_mul]
    have haug_inc : w1Aug (w1Inc r) = r := by
      simp [w1Aug, w1Inc]
    have haug_d : w1Aug (w1Diff p) = 0 := by
      simp [w1Aug, w1Diff]
    have hd_inc : w1Diff (w1Inc r) = 0 := by
      simp [w1Diff, w1Inc]
    have hexact : w1Diff p = 0 → w1Aug p = 0 → ∃ q : Weil1 R, w1Diff q = p := by
      intro hd ha
      refine ⟨w1Hom p, ?_⟩
      have := hhtpy
      rw [hd, ha, map_zero, map_zero, add_zero, sub_zero] at this
      exact this
    have hdeg : w1Diff ((0 : Polynomial R), Polynomial.X ^ m) =
        (Polynomial.X ^ (m + 1), (0 : Polynomial R)) := by
      apply Prod.ext
      · dsimp [w1Diff]; rw [pow_succ']
      · rfl
    exact ⟨hdsq, hleib_even, hleib_odd, hhtpy, haug_inc, haug_d, hd_inc, hexact, hdeg⟩
  · intro R _ C _ _ D _ _ c e
    let d1 : TensorProduct R C D →ₗ[R] TensorProduct R C D :=
      TensorProduct.map c.d LinearMap.id
    let d2 : TensorProduct R C D →ₗ[R] TensorProduct R C D :=
      TensorProduct.map c.parity e.d
    let dCD : TensorProduct R C D →ₗ[R] TensorProduct R C D := d1 + d2
    let πC : C →ₗ[R] C := c.inc.comp c.aug
    let h1 : TensorProduct R C D →ₗ[R] TensorProduct R C D :=
      TensorProduct.map c.h LinearMap.id
    let h2 : TensorProduct R C D →ₗ[R] TensorProduct R C D :=
      TensorProduct.map πC e.h
    let hCD : TensorProduct R C D →ₗ[R] TensorProduct R C D := h1 + h2
    refine ⟨dCD, hCD, ?_, ?_⟩
    · intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp [dCD, d1, d2, TensorProduct.map_tmul, map_add, c.d_sq, e.d_sq, c.parity_d,
          TensorProduct.neg_tmul]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    · intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have hπ_d : πC (c.d x) = 0 := by simp [πC, c.aug_d]
        have hd_π : c.d (πC x) = 0 := by simp [πC, c.d_inc]
        have hp_π : c.parity (πC x) = πC x := by simp [πC, c.parity_inc]
        have hcancel : TensorProduct.tmul R (c.parity (c.h x)) (e.d y) +
            TensorProduct.tmul R (c.h (c.parity x)) (e.d y) = 0 := by
          rw [c.parity_h, TensorProduct.neg_tmul, neg_add_cancel]
        have he_htpy : e.d (e.h y) + e.h (e.d y) = y - e.inc (e.aug y) := e.htpy y
        have hC_htpy : c.d (c.h x) + c.h (c.d x) = x - πC x := c.htpy x
        have hstep1 : dCD (hCD (TensorProduct.tmul R x y)) =
            TensorProduct.tmul R (c.d (c.h x)) y +
            TensorProduct.tmul R (c.parity (c.h x)) (e.d y) +
            TensorProduct.tmul R (πC x) (e.d (e.h y)) := by
          simp [dCD, hCD, d1, d2, h1, h2, TensorProduct.map_tmul, map_add, hd_π, hp_π, add_assoc]
        have hstep2 : hCD (dCD (TensorProduct.tmul R x y)) =
            TensorProduct.tmul R (c.h (c.d x)) y +
            TensorProduct.tmul R (c.h (c.parity x)) (e.d y) +
            TensorProduct.tmul R (πC (c.parity x)) (e.h (e.d y)) := by
          simp [dCD, hCD, d1, d2, h1, h2, TensorProduct.map_tmul, map_add, hπ_d, add_assoc]
        have hπ_par : πC (c.parity x) = πC x := by
          simp [πC, c.aug_parity]
        rw [hstep1, hstep2, hπ_par]
        have hsum1 : TensorProduct.tmul R (c.d (c.h x)) y + TensorProduct.tmul R (c.h (c.d x)) y =
            TensorProduct.tmul R (x - πC x) y := by
          rw [← TensorProduct.add_tmul, hC_htpy]
        have hsum2 : TensorProduct.tmul R (πC x) (e.d (e.h y)) +
            TensorProduct.tmul R (πC x) (e.h (e.d y)) =
            TensorProduct.tmul R (πC x) (y - e.inc (e.aug y)) := by
          rw [← TensorProduct.tmul_add, he_htpy]
        calc (TensorProduct.tmul R (c.d (c.h x)) y + TensorProduct.tmul R (c.parity (c.h x)) (e.d y) +
              TensorProduct.tmul R (πC x) (e.d (e.h y))) +
             (TensorProduct.tmul R (c.h (c.d x)) y + TensorProduct.tmul R (c.h (c.parity x)) (e.d y) +
              TensorProduct.tmul R (πC x) (e.h (e.d y)))
            = (TensorProduct.tmul R (c.d (c.h x)) y + TensorProduct.tmul R (c.h (c.d x)) y) +
              (TensorProduct.tmul R (c.parity (c.h x)) (e.d y) + TensorProduct.tmul R (c.h (c.parity x)) (e.d y)) +
              (TensorProduct.tmul R (πC x) (e.d (e.h y)) + TensorProduct.tmul R (πC x) (e.h (e.d y))) := by abel
          _ = TensorProduct.tmul R (x - πC x) y + 0 +
              TensorProduct.tmul R (πC x) (y - e.inc (e.aug y)) := by
                rw [hsum1, hcancel, hsum2]
          _ = TensorProduct.tmul R x y - TensorProduct.tmul R (πC x) (e.inc (e.aug y)) := by
                rw [add_zero, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
                abel
          _ = _ := by
                simp [πC]
      | add t₁ t₂ ht₁ ht₂ =>
        simp only [map_add] at ht₁ ht₂ ⊢
        calc (dCD (hCD t₁) + dCD (hCD t₂)) + (hCD (dCD t₁) + hCD (dCD t₂))
            = (dCD (hCD t₁) + hCD (dCD t₁)) + (dCD (hCD t₂) + hCD (dCD t₂)) := by abel
          _ = (t₁ - _) + (t₂ - _) := by rw [ht₁, ht₂]
          _ = _ := by abel
