import OMAStatements.S_mo_378709

open OMA.S_mo_378709 LaurentPolynomial
open scoped BigOperators

private theorem monomial_coeff (a : ℤ) (j k : ℤ) :
    (C a * T j : LaurentPolynomial ℤ).coeff k = if j = k then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_apply

private theorem shift_coeff (f : LaurentPolynomial ℤ) (j k : ℤ) :
    (T j * f).coeff k = f.coeff (k - j) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    show -j + k = k - j by omega]

private theorem scale_coeff (a : ℤ) (f : LaurentPolynomial ℤ) (k : ℤ) :
    (C a * f).coeff k = a * f.coeff k := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

private theorem gv_step (g : ℕ) (k : ℤ) :
    (gvElem (g + 1)).coeff k =
      (gvElem g).coeff (k - 1) - 2 * (gvElem g).coeff k +
        (gvElem g).coeff (k + 1) := by
  have h : (2 : LaurentPolynomial ℤ) = C 2 := by norm_num
  rw [show gvElem (g + 1) = (T 1 - 2 + T (-1)) * gvElem g by
    exact pow_succ' _ _]
  rw [add_mul, sub_mul, h]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, shift_coeff, scale_coeff, sub_neg_eq_add]

private theorem gv_data (g : ℕ) :
    (∀ k : ℤ, g < k.natAbs → (gvElem g).coeff k = 0) ∧
    (gvElem g).coeff (g : ℤ) = 1 ∧
    (∀ k : ℤ, (gvElem g).coeff (-k) = (gvElem g).coeff k) := by
  induction g with
  | zero =>
    have h (k : ℤ) : (gvElem 0).coeff k = if 0 = k then 1 else 0 := by
      simpa [gvElem] using monomial_coeff 1 0 k
    refine ⟨?_, by simp [h], ?_⟩
    · intro k hk
      rw [h, if_neg (by omega)]
    · intro k
      simp [h, eq_comm]
  | succ g ih =>
    obtain ⟨hb, ht, hs⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [gv_step, hb (k - 1) (by omega), hb k (by omega), hb (k + 1) (by omega)]
      ring
    · rw [gv_step, show ((g + 1 : ℕ) : ℤ) - 1 = g by omega, ht,
        hb _ (by omega), hb _ (by omega)]
      ring
    · intro k
      rw [gv_step, gv_step, show -k - 1 = -(k + 1) by omega,
        show -k + 1 = -(k - 1) by omega, hs, hs, hs]
      ring

private theorem sym_coeff (d : ℕ) (c : ℕ → ℤ) (k : ℤ) :
    (symLaurent d c).coeff k = if k.natAbs ≤ d then c k.natAbs else 0 := by
  rw [symLaurent]
  have hC : (C (c 0) : LaurentPolynomial ℤ).coeff k = if 0 = k then c 0 else 0 := by
    simpa using monomial_coeff (c 0) 0 k
  simp only [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply,
    Finsupp.finsetSum_apply, hC,
    monomial_coeff]
  by_cases hz : k = 0
  · subst k
    simp only [Int.natAbs_zero, Nat.zero_le, if_true]
    rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      have := (Finset.mem_Icc.mp hi).1
      rw [if_neg (by omega), if_neg (by omega)]
      ring
  · rw [if_neg (Ne.symm hz), zero_add]
    by_cases hd : k.natAbs ≤ d
    · rw [if_pos hd, Finset.sum_eq_single k.natAbs]
      · by_cases hk : 0 < k
        · rw [if_pos (by omega), if_neg (by omega), add_zero]
        · rw [if_neg (by omega), if_pos (by omega), zero_add]
      · intro i hi hne
        rw [if_neg (by omega), if_neg (by omega)]
        ring
      · intro hn
        exact (hn (Finset.mem_Icc.mpr ⟨by omega, hd⟩)).elim
    · rw [if_neg hd, Finset.sum_eq_zero]
      intro i hi
      have := (Finset.mem_Icc.mp hi).2
      rw [if_neg (by omega), if_neg (by omega)]
      ring

private theorem expansion (d : ℕ) (c : ℕ → ℤ) :
    ∃ n : Fin (d + 1) → ℤ, symLaurent d c = ∑ g, C (n g) * gvElem g.val ∧
      n ⟨d, by omega⟩ = c d := by
  induction d generalizing c with
  | zero =>
    refine ⟨fun _ => c 0, ?_, rfl⟩
    simp [symLaurent, gvElem]
  | succ d ih =>
    let f := symLaurent (d + 1) c - C (c (d + 1)) * gvElem (d + 1)
    let b : ℕ → ℤ := fun i => f.coeff i
    obtain ⟨n, hn, _⟩ := ih b
    refine ⟨Fin.snoc n (c (d + 1)), ?_, Fin.snoc_last _ _⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hn]
    have hf : symLaurent d b = f := by
      ext k
      rw [sym_coeff]
      have hs (k : ℤ) : f.coeff (-k) = f.coeff k := by
        simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sym_coeff, scale_coeff,
          Int.natAbs_neg, (gv_data (d + 1)).2.2]
      have hb (k : ℤ) (hk : d < k.natAbs) : f.coeff k = 0 := by
        by_cases h : k.natAbs ≤ d + 1
        · have he : k.natAbs = d + 1 := by omega
          have hh : (gvElem (d + 1)).coeff k = 1 := by
            rcases (show k = (d + 1 : ℕ) ∨ k = -((d + 1 : ℕ) : ℤ) by omega) with h | h
            · rw [h, (gv_data (d + 1)).2.1]
            · rw [h, (gv_data (d + 1)).2.2, (gv_data (d + 1)).2.1]
          simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sym_coeff, scale_coeff,
            he, if_pos le_rfl, hh, mul_one, sub_self]
        · simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sym_coeff, scale_coeff,
            if_neg h, (gv_data (d + 1)).1 k (by omega), mul_zero, sub_zero]
      split_ifs with h
      · change f.coeff (k.natAbs : ℤ) = f.coeff k
        rcases (show (k.natAbs : ℤ) = k ∨ (k.natAbs : ℤ) = -k by omega) with he | he
        · rw [he]
        · rw [he, hs]
      · symm
        exact hb k (by omega)
    rw [hf]
    exact (sub_add_cancel _ _).symm

private theorem expansion_inj (d : ℕ) (n1 n2 : Fin (d + 1) → ℤ)
    (h : (∑ g, C (n1 g) * gvElem g.val) = ∑ g, C (n2 g) * gvElem g.val) :
    n1 = n2 := by
  have top (d : ℕ) (n : Fin (d + 1) → ℤ) :
      (∑ g, C (n g) * gvElem g.val : LaurentPolynomial ℤ).coeff (d : ℤ) =
        n (Fin.last d) := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (Fin.last d)]
    · simp only [scale_coeff, Fin.val_last, (gv_data d).2.1, mul_one]
    · intro i _ hi
      rw [scale_coeff, (gv_data i.val).1 _ (by
        have := i.isLt
        have : i.val ≠ d := fun e => hi (Fin.ext e)
        omega), mul_zero]
    · simp
  have topEq (d : ℕ) (n1 n2 : Fin (d + 1) → ℤ)
      (h : (∑ g, C (n1 g) * gvElem g.val) = ∑ g, C (n2 g) * gvElem g.val) :
      n1 (Fin.last d) = n2 (Fin.last d) :=
    (top d n1).symm.trans ((congrArg (fun f : LaurentPolynomial ℤ => f.coeff (d : ℤ)) h).trans
      (top d n2))
  induction d with
  | zero =>
    funext i
    have : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
    simpa [this] using topEq 0 n1 n2 h
  | succ d ih =>
    have he := topEq (d + 1) n1 n2 h
    have split (n : Fin (d + 1 + 1) → ℤ) :
        (∑ g, C (n g) * gvElem g.val) =
          (∑ g : Fin (d + 1), C (n g.castSucc) * gvElem g.val) +
            C (n (Fin.last (d + 1))) * gvElem (d + 1) :=
      Fin.sum_univ_castSucc (fun g => C (n g) * gvElem g.val)
    rw [split n1, split n2, he] at h
    have h' := ih (fun i => n1 i.castSucc) (fun i => n2 i.castSucc) (add_right_cancel h)
    funext i
    refine Fin.lastCases he (fun j => congrFun h' j) i

private theorem eval_gv (d : ℕ) (n : Fin (d + 1) → ℤ) :
    evalOne (∑ g, C (n g) * gvElem g.val) = n ⟨0, by omega⟩ := by
  have hs (j a : ℤ) : evalOne (.single j a) = a := by
    unfold evalOne
    change AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)
      (.single j a) = a
    rw [AddMonoidAlgebra.lift_single]
    simp
  have hc (a : ℤ) : evalOne (C a) = a := hs 0 a
  have ht (j : ℤ) : evalOne (T j) = 1 := hs j 1
  have hw : evalOne (T 1 - 2 + T (-1)) = 0 := by
    rw [map_add, map_sub, ht, ht, show (2 : LaurentPolynomial ℤ) = C 2 by norm_num, hc]
    decide
  rw [map_sum, Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp [hc, gvElem]
  · intro g _ hg
    have hp : g.val ≠ 0 := fun h => hg (Fin.ext h)
    rw [map_mul, gvElem, map_pow, hw, zero_pow hp, mul_zero]
  · simp

private theorem low_cases (c0 c1 c2 : ℤ) :
    symLaurent 0 (fun _ => c0) = C c0 * gvElem 0 ∧
    symLaurent 1 (fun k => if k = 1 then c1 else c0) =
      C (c0 + 2 * c1) * gvElem 0 + C c1 * gvElem 1 ∧
    symLaurent 2 (fun k => if k = 0 then c0 else if k = 1 then c1 else c2) =
      C (c0 + 2 * c1 + 2 * c2) * gvElem 0 +
          C (c1 + 4 * c2) * gvElem 1 + C c2 * gvElem 2 := by
  have h1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have htp : (T 1 : LaurentPolynomial ℤ) ^ 2 = T 2 := by rw [pow_two, ← T_add]; rfl
  have htn : (T (-1) : LaurentPolynomial ℤ) ^ 2 = T (-2) := by rw [pow_two, ← T_add]; rfl
  have htm : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; simp
  refine ⟨by simp [symLaurent, gvElem], ?_, ?_⟩
  · norm_num [symLaurent, gvElem, h1, map_add, map_mul]
    ring
  · norm_num [symLaurent, gvElem, h2, map_add, map_mul]
    rw [← htp, ← htn]
    linear_combination -(c2 : LaurentPolynomial ℤ) * htm * 2

theorem OMA.solution : type_of% @OMA.S_mo_378709.main :=
  ⟨gv_data, expansion, expansion_inj, eval_gv, low_cases⟩
