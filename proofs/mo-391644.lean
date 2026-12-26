import OMAStatements.S_mo_391644
import Mathlib

namespace OMA.P_mo_391644

open OMA.S_mo_391644

private lemma det_prepend_tridiag {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (a : ℤ)
    (h00 : M 0 0 = a) (h01 : M 0 1 = 1) (h0r : ∀ j : Fin (n + 2), 2 ≤ j.val → M 0 j = 0)
    (h10 : M 1 0 = 1) (hr0 : ∀ i : Fin (n + 2), 2 ≤ i.val → M i 0 = 0) :
    M.det = a * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin n, (-1 : ℤ) ^ x.succ.succ.val * M 0 x.succ.succ *
      (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [h0r x.succ.succ (by simp)]
    ring
  rw [htail, add_zero]
  have h0 : (-1 : ℤ) ^ (0 : Fin (n + 2)).val * M 0 0 *
      (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      a * (M.submatrix Fin.succ Fin.succ).det := by
    simp [h00, Fin.succAbove_zero]
  have h1 : (-1 : ℤ) ^ (1 : Fin (n + 2)).val * M 0 1 *
      (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    have hval1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
    rw [hval1, pow_one, h01, mul_one, neg_one_mul]
    congr 1
    rw [Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have htail2 : ∑ i : Fin n, (-1 : ℤ) ^ i.succ.val *
        (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 *
        ((M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.submatrix_apply, Fin.one_succAbove_zero, hr0 i.succ.succ (by simp)]
      ring
    rw [htail2, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.one_succAbove_zero, h10, Fin.succAbove_zero]
    exact congrArg Matrix.det (by ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, Fin.one_succAbove_succ])
  rw [Fin.succ_zero_eq_one, h0, h1]
  ring

private def T (d : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then d i else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

private lemma T_sub (d : ℕ → ℤ) (n : ℕ) :
    (T d (n + 1)).submatrix Fin.succ Fin.succ = T (fun i => d (i + 1)) n := by
  ext i j; simp [T]

private lemma T_det (d : ℕ → ℤ) (n : ℕ) : (T d (n + 2)).det =
    d 0 * (T (fun i => d (i + 1)) (n + 1)).det - (T (fun i => d (i + 1 + 1)) n).det := by
  rw [det_prepend_tridiag _ (d 0) (by simp [T]) (by simp [T])
    (fun j hj => by dsimp only [T]; rw [if_neg (by rintro rfl; simp at hj), if_neg (by dsimp; omega)])
    (by simp [T])
    (fun j hj => by dsimp only [T]; rw [if_neg (by rintro rfl; simp at hj), if_neg (by dsimp; omega)]),
    ← Matrix.submatrix_submatrix, T_sub, T_sub]

private lemma A_det : ∀ n, (T (fun _ => -2) n).det = (-1 : ℤ) ^ n * (n + 1 : ℤ)
  | 0 => by simp
  | 1 => by simp [T]
  | n + 2 => by rw [T_det, A_det n, A_det (n + 1)]; push_cast; ring

private lemma X_det : ∀ p, (T (fun i => if i = 0 then -1 else -2) p).det = (-1 : ℤ) ^ p
  | 0 => by simp
  | 1 => by simp [T]
  | p + 2 => by rw [T_det]; simp [A_det] <;> ring

private lemma XK_det : ∀ (p : ℕ) (k : ℤ), (chainXK p k).det = (-1 : ℤ) ^ p * (k + p)
  | 0, k => by simp [chainXK]
  | p + 1, k => (T_det (fun i => if i = 0 then k else if i = 1 then -1 else -2) p).trans
      (by simp [X_det, A_det] <;> ring)

private lemma mulVec_negCartanA {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    (negCartanA n).mulVec x j =
      (if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0) -
        2 * x j +
        (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, negCartanA]
  have hsplit : ∀ k : Fin n,
      (if j = k then (-2 : ℤ)
       else if j.val + 1 = k.val ∨ k.val + 1 = j.val then 1
       else 0) * x k =
      (if k = j then -2 * x j else 0) +
      (if k.val + 1 = j.val then x k else 0) +
      (if j.val + 1 = k.val then x k else 0) := by
    intro k
    by_cases h1 : k = j
    · subst h1; simp
    · have hne : j ≠ k := Ne.symm h1
      by_cases h2 : k.val + 1 = j.val
      · simp [h1, hne, h2, show ¬(j.val + 1 = k.val) by omega]
      · by_cases h3 : j.val + 1 = k.val <;> simp [h1, hne, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs0 : ∑ k : Fin n, (if k = j then -2 * x j else 0) = -2 * x j := by simp
  have hs1 : ∑ k : Fin n, (if k.val + 1 = j.val then x k else 0) =
      if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0 := by
    split_ifs with h
    · have huniq : ∀ k : Fin n, k.val + 1 = j.val ↔ k = ⟨j.val - 1, by omega⟩ := by
        intro k; simp only [Fin.ext_iff]; omega
      simp_rw [huniq]; simp
    · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  have hs2 : ∑ k : Fin n, (if j.val + 1 = k.val then x k else 0) =
      if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 0 := by
    split_ifs with h
    · have huniq : ∀ k : Fin n, j.val + 1 = k.val ↔ k = ⟨j.val + 1, h⟩ := by
        intro k; simp only [Fin.ext_iff]; omega
      simp_rw [huniq]; simp
    · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  rw [hs0, hs1, hs2]
  ring

private def cokerHom (n : ℕ) : (Fin n → ℤ) →+ ZMod (n + 1) where
  toFun v := ∑ i : Fin n, ((i.val + 1 : ℕ) : ZMod (n + 1)) * (v i : ZMod (n + 1))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma negCartanA_coker (n : ℕ) :
    Nonempty (((Fin n → ℤ) ⧸ LinearMap.range (negCartanA n).mulVecLin) ≃+ ZMod (n + 1)) := by
  have hsurj : Function.Surjective (cokerHom n) := by
    match n with
    | 0 =>
      intro z
      refine ⟨0, ?_⟩
      change (0 : ZMod 1) = z
      fin_cases z; rfl
    | m + 1 =>
      intro z
      refine ⟨Pi.single 0 (z.val : ℤ), ?_⟩
      simp only [cokerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
  have hker : (LinearMap.range (negCartanA n).mulVecLin).toAddSubgroup = (cokerHom n).ker := by
    ext v
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply,
      AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      simp only [cokerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mulVec_negCartanA]
      have hterm : ∀ j : Fin n,
          ((j.val + 1 : ℕ) : ZMod (n + 1)) *
            (((if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0) - 2 * x j +
              (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 0) : ℤ) : ZMod (n + 1)) =
          (if h : 0 < j.val then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val - 1, by omega⟩ : ZMod (n + 1)) else 0) -
            2 * ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x j : ZMod (n + 1)) +
            (if h : j.val + 1 < n then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val + 1, h⟩ : ZMod (n + 1)) else 0) := by
        intro j
        split_ifs <;> push_cast <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ j : Fin n,
          (if h : 0 < j.val then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val - 1, by omega⟩ : ZMod (n + 1)) else 0) =
          ∑ i : Fin n, (if i.val + 1 < n then ((i.val + 2 : ℕ) : ZMod (n + 1)) * (x i : ZMod (n + 1)) else 0) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          rw [dif_neg (by simp : ¬(0 < (0 : Fin (m + 1)).val)), zero_add,
              if_neg (by simp [Fin.val_last] : ¬((Fin.last m).val + 1 < m + 1)), add_zero]
          apply Finset.sum_congr rfl
          intro k _
          have hk : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
          rw [dif_pos (by simp [Fin.val_succ]), if_pos (by simpa [Fin.val_castSucc] using hk)]
          congr 2
      have hB : ∑ j : Fin n,
          (if h : j.val + 1 < n then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val + 1, h⟩ : ZMod (n + 1)) else 0) =
          ∑ i : Fin n, (if 0 < i.val then ((i.val : ℕ) : ZMod (n + 1)) * (x i : ZMod (n + 1)) else 0) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          rw [dif_neg (by simp [Fin.val_last] : ¬((Fin.last m).val + 1 < m + 1)), add_zero,
              if_neg (by simp : ¬(0 < (0 : Fin (m + 1)).val)), zero_add]
          apply Finset.sum_congr rfl
          intro k _
          have hk : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
          rw [dif_pos (by simpa [Fin.val_castSucc] using hk), if_pos (by simp [Fin.val_succ])]
          congr 2
      rw [hA, hB]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h0 : i.val = 0
      · by_cases h1 : i.val + 1 < n
        · rw [if_pos h1, if_neg (by omega : ¬(0 < i.val)), h0]
          push_cast; ring
        · have hn1 : n = 1 := by omega
          subst hn1
          rw [if_neg h1, if_neg (by omega : ¬(0 < i.val)), h0]
          push_cast
          simp [show (2 : ZMod 2) = 0 by decide]
      · by_cases h1 : i.val + 1 < n
        · simp only [h1, ite_true, show 0 < i.val by omega]
          push_cast; ring
        · have hi_eq : i.val + 1 = n := by omega
          simp only [h1, ite_false, show 0 < i.val by omega, ite_true]
          have : ((i.val + 2 : ℕ) : ZMod (n + 1)) = 0 := by
            have : i.val + 2 = n + 1 := by omega
            rw [this]; exact ZMod.natCast_self (n + 1)
          push_cast at this ⊢
          linear_combination -this * (x i : ZMod (n + 1))
    · intro hv
      let y : ℕ → ℤ := fun k => ∑ i : Fin n, if i.val < k then ((k - i.val : ℕ) : ℤ) * v i else 0
      have hyn_mod : ((y n : ℤ) : ZMod (n + 1)) = -(cokerHom n v) := by
        simp only [y, cokerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [if_pos i.isLt]
        have hneg : ((n - i.val : ℕ) : ZMod (n + 1)) = -((i.val + 1 : ℕ) : ZMod (n + 1)) :=
          eq_neg_of_add_eq_zero_left (by
            rw [← Nat.cast_add, show n - i.val + (i.val + 1) = n + 1 by omega]
            exact ZMod.natCast_self (n + 1))
        rw [Int.cast_mul, Int.cast_natCast, hneg]; ring
      rw [hv, neg_zero] at hyn_mod
      have hdvd : ((n + 1 : ℕ) : ℤ) ∣ y n :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (y n) (n + 1)).mp hyn_mod
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨fun j => y j.val - ((j.val + 1 : ℕ) : ℤ) * c, ?_⟩
      ext j
      rw [mulVec_negCartanA]
      have hleft : (if h : 0 < j.val then y (j.val - 1) - ((j.val - 1 + 1 : ℕ) : ℤ) * c else 0) =
          y (j.val - 1) - (j.val : ℤ) * c := by
        split_ifs with h
        · rw [show j.val - 1 + 1 = j.val by omega]
        · have hj0 : j.val = 0 := by omega
          rw [hj0]
          simp [y]
      have hright : (if h : j.val + 1 < n then y (j.val + 1) - ((j.val + 1 + 1 : ℕ) : ℤ) * c else 0) =
          y (j.val + 1) - ((j.val + 2 : ℕ) : ℤ) * c := by
        split_ifs with h
        · rfl
        · have hjn : j.val + 1 = n := by omega
          rw [hjn, show j.val + 2 = n + 1 by omega, hc]
          ring
      rw [hleft, hright]
      have hy_diff : y (j.val - 1) - 2 * y j.val + y (j.val + 1) = v j := by
        simp only [y, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        rw [Finset.sum_eq_single j]
        · simp [show ¬(j.val < j.val - 1) by omega]
        · intro i _ hij
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          by_cases hlt : i.val < j.val
          · have h3 : i.val < j.val + 1 := by omega
            by_cases hlt1 : i.val < j.val - 1
            · rw [if_pos hlt1, if_pos hlt, if_pos h3]
              have hcast : ((j.val - 1 - i.val : ℕ) : ℤ) - 2 * ((j.val - i.val : ℕ) : ℤ) +
                  ((j.val + 1 - i.val : ℕ) : ℤ) = 0 := by omega
              linear_combination hcast * v i
            · rw [if_neg hlt1, if_pos hlt, if_pos h3]
              have hcast : 0 - 2 * ((j.val - i.val : ℕ) : ℤ) +
                  ((j.val + 1 - i.val : ℕ) : ℤ) = 0 := by omega
              linear_combination hcast * v i
          · simp [hlt, show ¬(i.val < j.val - 1) by omega, show ¬(i.val < j.val + 1) by omega]
        · simp
      push_cast
      linarith
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)⟩

end OMA.P_mo_391644

open OMA.P_mo_391644 OMA.S_mo_391644 in
theorem OMA.solution : type_of% @OMA.S_mo_391644.main := by
  have hZ (p f₀ : ℤ) : (gluedZ p f₀).det = f₀ * p - 1 := (Matrix.det_fin_two _).trans (by simp [gluedZ])
  refine ⟨A_det, negCartanA_coker, fun p => ?_, XK_det, hZ, fun p f₀ hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p k => ?_, fun p k hp hk => ?_⟩
  · have h : (chainX p).det = (-1) ^ p := X_det p
    simp [h]
  · rw [hZ, abs_eq (by norm_num)]
    constructor
    · rintro (h | h) <;> by_cases hf : f₀ ≤ 0 <;> nlinarith
    · rintro rfl; norm_num
  · rw [hZ, ne_eq, abs_eq (by norm_num)]; omega
  · rw [hZ, ne_eq, abs_eq (by norm_num)]; omega
  · have h : (gluedZK p 0 k).det = -(k + p) := (Matrix.det_fin_three _).trans (by simp [gluedZK] <;> ring)
    exact ⟨h, by rw [h, XK_det, abs_neg, abs_mul]; simp⟩
  · have h : (gluedZK p (-1) k).det = -(k * (p + 1) + p) :=
      (Matrix.det_fin_three _).trans (by simp [gluedZK] <;> ring)
    rw [h, XK_det, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ne_eq, abs_eq_abs]
    have : (3 : ℤ) ≤ p := by exact_mod_cast hp
    rintro (h | h)
    · rcases mul_eq_zero.mp (by linarith : k * (p : ℤ) = 0) with h | h <;> omega
    · rcases (by omega : k ≤ -2 ∨ -1 ≤ k) with h | h <;> nlinarith
