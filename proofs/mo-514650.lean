import OMAStatements.S_mo_514650
import Mathlib

namespace Mo514650Proof

open MvPolynomial OMA.S_mo_514650

private lemma X_sub_X_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (X i - X j : Poly n) ≠ 0 :=
  sub_ne_zero.2 (X_injective.ne hij)

@[simp] private lemma swapPoly_invol {n : ℕ} (i j : Fin n) (f : Poly n) :
    swapPoly i j (swapPoly i j f) = f := by
  simp [swapPoly, ← Equiv.Perm.coe_mul]

@[simp] private lemma swapPoly_X {n : ℕ} (i j k : Fin n) :
    swapPoly i j (X k) = X (Equiv.swap i j k) :=
  rename_X _ _

private lemma mul_isobOp {n : ℕ} (i j : Fin n) (f : Poly n) :
    (X i - X j) * isobOp i j f =
      (1 + C Polynomial.X * X j) * f - (1 + C Polynomial.X * X i) * swapPoly i j f := by
  unfold isobOp divDiff
  generalize_proofs h
  rw [Classical.choose_spec h]
  simp

private lemma isobOp_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Poly n) :
    swapPoly i j (isobOp i j f) = isobOp i j f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  have h := congrArg (swapPoly i j) (mul_isobOp i j f)
  simp at h
  linear_combination -h - mul_isobOp i j f

private lemma isobOp_quad {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Poly n) :
    isobOp i j (isobOp i j f) = -(C Polynomial.X) * isobOp i j f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [mul_isobOp, isobOp_symm hij f]
  ring

private lemma swapPoly_comm {n : ℕ} {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Poly n) :
    swapPoly i j (swapPoly k l f) = swapPoly k l (swapPoly i j f) := by
  simp only [swapPoly, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply]
  grind

private lemma isobOp_comm {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Poly n) :
    isobOp i j (isobOp k l f) = isobOp k l (isobOp i j f) := by
  apply mul_left_cancel₀ (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hkl))
  have e3 := congrArg (swapPoly i j) (mul_isobOp k l f)
  have e6 := congrArg (swapPoly k l) (mul_isobOp i j f)
  simp [Equiv.swap_apply_of_ne_of_ne, hik, hil, hjk, hjl, hik.symm, hil.symm, hjk.symm, hjl.symm,
    swapPoly_comm hik hil hjk hjl] at e3 e6
  linear_combination (X k - X l) * mul_isobOp i j (isobOp k l f)
    + (1 + C Polynomial.X * X j) * mul_isobOp k l f - (1 + C Polynomial.X * X i) * e3
    - (X i - X j) * mul_isobOp k l (isobOp i j f)
    - (1 + C Polynomial.X * X l) * mul_isobOp i j f + (1 + C Polynomial.X * X k) * e6

private lemma swap_braid {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Poly n) :
    swapPoly i j (swapPoly j k (swapPoly i j f)) =
      swapPoly j k (swapPoly i j (swapPoly j k f)) := by
  simp only [swapPoly, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply]
  grind

private lemma isobOp_braid {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Poly n) :
    isobOp i j (isobOp j k (isobOp i j f)) = isobOp j k (isobOp i j (isobOp j k f)) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hik))
    (X_sub_X_ne_zero hjk))
  have E1 := mul_isobOp i j f
  have E2 := mul_isobOp j k (isobOp i j f)
  have E3 := mul_isobOp i j (isobOp j k (isobOp i j f))
  have F1 := mul_isobOp j k f
  have F2 := mul_isobOp i j (isobOp j k f)
  have F3 := mul_isobOp j k (isobOp i j (isobOp j k f))
  have tE1 := congrArg (swapPoly j k) E1
  have stE1 := congrArg (swapPoly i j) tE1
  have sE2 := congrArg (swapPoly i j) E2
  have sF1 := congrArg (swapPoly i j) F1
  have tsF1 := congrArg (swapPoly j k) sF1
  have tF2 := congrArg (swapPoly j k) F2
  simp [Equiv.swap_apply_of_ne_of_ne, hij, hik, hik.symm, hjk.symm,
    isobOp_symm hij, isobOp_symm hjk, swap_braid hij hjk hik] at tE1 stE1 sE2 sF1 tsF1 tF2
  generalize (C Polynomial.X : Poly n) = β at *
  linear_combination (X i - X k) * (X j - X k) * E3 + (X i - X k) * (1 + β * X j) * E2
    - (X j - X k) * (1 + β * X i) * sE2 + (1 + β * X k) ^ 2 * E1
    - (1 + β * X j) ^ 2 * tE1 + (1 + β * X i) ^ 2 * stE1
    - (X i - X j) * (X i - X k) * F3 - (X i - X k) * (1 + β * X k) * F2
    + (X i - X j) * (1 + β * X j) * tF2 - (1 + β * X j) * (1 + β * X k) * F1
    + (1 + β * X i) * (1 + β * X k) * sF1 - (1 + β * X i) * (1 + β * X j) * tsF1

end Mo514650Proof

theorem OMA.solution : type_of% @OMA.S_mo_514650.main := by
  refine fun n => ⟨fun i hi f => Mo514650Proof.isobOp_quad ?_ f,
    fun i j hi hj hij f => Mo514650Proof.isobOp_comm ?_ ?_ ?_ ?_ ?_ ?_ f,
    fun i hi f => Mo514650Proof.isobOp_braid ?_ ?_ ?_ f⟩ <;> simp <;> omega
