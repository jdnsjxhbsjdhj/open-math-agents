import OMAStatements.S_mo_209580

namespace BinomialMatrixProof

open OMA.S_mo_209580

private theorem binomInt_natIndex (n k : ℕ) :
    binomInt n (k : ℤ) = (Nat.choose n k : ℤ) := by
  simp only [binomInt, if_pos (Int.natCast_nonneg k), Int.toNat_natCast]

private theorem binomMat_diag {t : ℕ} (a : Fin t → ℕ) (c : ℕ) (i : Fin t) :
    binomMat a c i i = (Nat.choose (a i + c) (a i) : ℤ) := by
  simp only [binomMat, Matrix.of_apply, Int.sub_add_cancel, binomInt_natIndex]

private theorem det_zero_parameter (t : ℕ) (a : Fin t → ℕ) :
    (binomMat a 0).det = 1 := by
  have htri : (binomMat a 0).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
    have hindex : (a i : ℤ) - (i.val : ℤ) + (j.val : ℤ) =
        ((a i + (j.val - i.val) : ℕ) : ℤ) := by
      rw [Int.natCast_add, Int.ofNat_sub (Nat.le_of_lt hlt)]
      omega
    have hchoose : Nat.choose (a i) (a i + (j.val - i.val)) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp only [binomMat, Matrix.of_apply, Nat.add_zero, hindex, binomInt_natIndex,
      hchoose, Int.natCast_zero]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [binomMat_diag, Nat.add_zero, Nat.choose_self, Int.natCast_one,
    Finset.prod_const_one]

private theorem choose_succ_mul_int (n k d : ℕ) (h : n - k = d) :
    (Nat.choose n (k + 1) : ℤ) * (k + 1 : ℤ) =
      (Nat.choose n k : ℤ) * (d : ℤ) := by
  have hNat := Nat.choose_succ_right_eq n k
  rw [h] at hNat
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using
    congrArg (fun x : ℕ => (x : ℤ)) hNat

private theorem det_two_formula (a₁ a₂ c : ℕ) (ha₂ : 1 ≤ a₂) :
    ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a₁, a₂] c).det =
      ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
        ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a₂ = k + 1 := ⟨a₂ - 1, by omega⟩
  have h01 : binomMat ![a₁, k + 1] c 0 1 = (Nat.choose (a₁ + c) (a₁ + 1) : ℤ) := by
    change binomInt (a₁ + c) ((a₁ : ℤ) - 0 + 1) = _
    have hindex : (a₁ : ℤ) - 0 + 1 = ((a₁ + 1 : ℕ) : ℤ) := by omega
    rw [hindex, binomInt_natIndex]
  have h10 : binomMat ![a₁, k + 1] c 1 0 = (Nat.choose (k + 1 + c) k : ℤ) := by
    change binomInt (k + 1 + c) (((k + 1 : ℕ) : ℤ) - 1 + 0) = _
    have hindex : ((k + 1 : ℕ) : ℤ) - 1 + 0 = (k : ℤ) := by omega
    rw [hindex, binomInt_natIndex]
  have hfirst := choose_succ_mul_int (a₁ + c) a₁ c (Nat.add_sub_cancel_left a₁ c)
  have hsecond := choose_succ_mul_int (k + 1 + c) k (c + 1) (by omega)
  have hcross := congrArg₂ (fun x y : ℤ => x * y) hfirst hsecond.symm
  simp only [Int.natCast_add, Int.natCast_one] at hcross
  simp only [Matrix.det_fin_two, h01, h10, binomMat_diag, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.natCast_add, Int.natCast_one]
  linear_combination -hcross

theorem main_proof :
    (∀ (t : ℕ) (a : Fin t → ℕ), (binomMat a 0).det = 1) ∧
    (∀ (a₁ a₂ c : ℕ), 1 ≤ a₂ →
      ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a₁, a₂] c).det =
        ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
          ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ))) ∧
    (∀ (a c : ℕ), 1 ≤ a →
      ((a + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a, a] c).det =
        ((Nat.choose (a + c) a : ℤ) ^ 2) * ((a + c + 1 : ℤ))) := by
  refine ⟨det_zero_parameter, det_two_formula, ?_⟩
  intro a c ha
  rw [det_two_formula a a c ha]
  ring

end BinomialMatrixProof

theorem OMA.solution : type_of% @OMA.S_mo_209580.main := BinomialMatrixProof.main_proof

namespace OMA.S_mo_209580.Shift

open BinomialMatrixProof Polynomial

theorem det_slice (u v : ℕ) (hv : 0 < v) :
    D u v = (2 * (v : ℤ) + 1) * u - (v : ℤ)^2 + v + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  let M := binomMat ![u, k+1, 1] 1
  have h01 : M 0 1 = 1 := by
    change binomInt (u+1) ((u : ℤ) - 0 + 1) = 1
    rw [show (u : ℤ) - 0 + 1 = ((u + 1 : ℕ) : ℤ) by omega, binomInt_natIndex]
    simp
  have h02 : M 0 2 = 0 := by
    change binomInt (u+1) ((u : ℤ) - 0 + 2) = 0
    rw [show (u : ℤ) - 0 + 2 = ((u + 2 : ℕ) : ℤ) by omega, binomInt_natIndex,
      Nat.choose_eq_zero_of_lt (by omega), Int.natCast_zero]
  have h10 : M 1 0 = (Nat.choose (k+1+1) k : ℤ) := by
    change binomInt (k+1+1) (((k+1 : ℕ) : ℤ) - 1 + 0) = _
    rw [show ((k+1 : ℕ) : ℤ) - 1 + 0 = (k : ℤ) by omega, binomInt_natIndex]
  have h12 : M 1 2 = 1 := by
    change binomInt (k+1+1) (((k+1 : ℕ) : ℤ) - 1 + 2) = _
    rw [show ((k+1 : ℕ) : ℤ) - 1 + 2 = ((k+1+1 : ℕ) : ℤ) by omega, binomInt_natIndex]
    simp
  have h20 : M 2 0 = 0 := rfl
  have h21 : M 2 1 = 1 := rfl
  have hc := choose_succ_mul_int (k+1+1) k 2 (by omega)
  rw [Nat.choose_succ_self_right] at hc
  push_cast at hc
  change M.det = _
  rw [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21]
  simp only [M, binomMat_diag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Nat.choose_succ_self_right, Int.natCast_add, Int.natCast_one]
  linear_combination hc

private theorem grid (p q : ℂ[X]) (h : ∀ n : ℕ, 0 < n → p.eval (n : ℂ) = q.eval (n : ℂ)) : p = q := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℂ)) := by
    intro a b hab
    exact Nat.succ.inj (Nat.cast_injective hab)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact h (n+1) (Nat.succ_pos _)

private noncomputable def curve (l : Form) : ℂ[X] :=
  C l.a * (X^2 - X - 1) + (C l.b * X + C l.c) * (2 * X + 1)

private theorem curve_ne {l : Form} (hl : l.Nontrivial) : curve l ≠ 0 := by
  intro he
  have h (t : ℂ) := congrArg (Polynomial.eval t) he
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [curve] at h₀ h₁ h₂
  rcases hl with ha | hb | hc
  · apply ha
    linear_combination (norm := ring) (-15 * h₀ + 10 * h₁ - 3 * h₂) / 2
  · apply hb
    linear_combination 4 * h₀ - 3 * h₁ + h₂
  · apply hc
    linear_combination (-13 * h₀ + 10 * h₁ - 3 * h₂) / 2

private noncomputable def line (l : Form) (v : ℂ) : ℂ[X] :=
  C l.a * X + C (l.b * v + l.c)

private noncomputable def poly (v : ℂ) : ℂ[X] :=
  C (2*v+1) * X - C (v^2) + C v + 1

/-- Even on the positive lattice, the shift quotient cannot be a quotient
of products of affine forms. Cross multiplication also allows zeros of D. -/
theorem no_shift_product {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Form) (B : J → Form) (hB : ∀ j, (B j).Nontrivial) :
    ¬ ∀ u v : ℕ, 0 < u → 0 < v →
      (D (u+1) v : ℂ) * ∏ j, (B j).atPoint u v =
      (D u v : ℂ) * ∏ i, (A i).atPoint u v := by
  intro h
  have hpoly (v : ℕ) (hv : 0 < v) :
      (poly v + C (2*(v : ℂ)+1)) * ∏ j, line (B j) v =
      poly v * ∏ i, line (A i) v := by
    apply grid
    intro u hu
    have e := h u v hu hv
    rw [det_slice _ _ hv, det_slice _ _ hv] at e
    push_cast at e
    simp only [poly, line, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_prod]
    unfold Form.atPoint at e
    convert e using 2
    · ring
    · apply Finset.prod_congr rfl
      intro j _
      ring
    · apply Finset.prod_congr rfl
      intro i _
      ring
  have hz : (∏ j, curve (B j)) = 0 := by
    apply grid
    intro v hv
    let z : ℂ := v
    have hn : 2 * z + 1 ≠ 0 := by
      change 2 * (v : ℂ) + 1 ≠ 0
      exact_mod_cast (show (2 : ℕ) * v + 1 ≠ 0 by omega)
    let t := (z^2 - z - 1) / (2*z+1)
    have he : (poly z).eval t = 0 := by
      simp only [poly, eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one, t]
      field_simp
      ring
    have e := congrArg (Polynomial.eval t) (hpoly v hv)
    change eval t ((poly z + C (2*z+1)) * _) = eval t (poly z * _) at e
    rw [eval_mul, eval_add, he, zero_add, eval_C, eval_mul, he, zero_mul, eval_prod] at e
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hn)
    rw [eval_prod, eval_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [line, eval_add, eval_mul, eval_C, eval_X, t] at hj
    change (B j).a * ((z^2-z-1) / (2*z+1)) + ((B j).b * z + (B j).c) = 0 at hj
    rw [← mul_div_assoc, ← eq_neg_iff_add_eq_zero, div_eq_iff hn] at hj
    change eval z (curve (B j)) = 0
    simp [curve]
    linear_combination hj
  exact (Finset.prod_ne_zero_iff.mpr fun j _ => curve_ne (hB j)) hz

end OMA.S_mo_209580.Shift
