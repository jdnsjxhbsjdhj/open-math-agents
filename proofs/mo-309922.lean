import OMAStatements.S_mo_309922
import Mathlib

open OMA.S_mo_309922

theorem OMA.solution : type_of% @OMA.S_mo_309922.main := by
  refine ⟨?_, ?_⟩
  · intro K _ χ n e he
    have hdiag : ∀ i : Fin n, χ (e i) (e i) = 1 := he.1
    have hvan : ∀ i j : Fin n, j < i → χ (e i) (e j) = 0 := he.2
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      let i0 : Fin n := ⟨i, by omega⟩
      let i1 : Fin n := ⟨i + 1, hi⟩
      have h00 : χ (e i0) (e i0) = 1 := hdiag i0
      have h11 : χ (e i1) (e i1) = 1 := hdiag i1
      have h10 : χ (e i1) (e i0) = 0 := hvan i1 i0 (by change i < i + 1; omega)
      let x : ℤ := χ (e i0) (e i1)
      have hx : χ (e i0) (e i1) = x := rfl
      have hL : ∀ k : Fin n, leftMut χ i hi e k =
          if k.val = i then e i1 - x • e i0
          else if k.val = i + 1 then e i0
          else e k := fun _ => rfl
      have hR : ∀ k : Fin n, rightMut χ i hi e k =
          if k.val = i then e i1
          else if k.val = i + 1 then e i0 - x • e i1
          else e k := fun _ => rfl
      have hL_exc : IsExcColl χ (leftMut χ i hi e) := by
        refine ⟨?_, ?_⟩
        · intro k
          rw [hL k]
          split_ifs with h1 h2
          · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
              h11, h10, h00, hx]
            ring
          · exact h00
          · exact hdiag k
        · intro a b hba
          have hlt : b.val < a.val := hba
          rw [hL a, hL b]
          by_cases ha0 : a.val = i <;> by_cases ha1 : a.val = i + 1 <;>
            by_cases hb0 : b.val = i <;> by_cases hb1 : b.val = i + 1
          all_goals try omega
          all_goals simp only [ha0, ha1, hb0, hb1, ite_true, ite_false]
          · have hb_lt0 : b < i0 := by change b.val < i; omega
            have hb_lt1 : b < i1 := by change b.val < i + 1; omega
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              hvan i1 b hb_lt1, hvan i0 b hb_lt0, smul_zero, sub_self]
          · simp only [map_sub, map_smul, smul_eq_mul, h00, mul_one,
              show ¬ (i + 1 = i) by omega, ite_false]
            exact sub_eq_zero.mpr hx
          · have hb_lt0 : b < i0 := by change b.val < i; omega
            simp only [show ¬ (i + 1 = i) by omega, ite_false]
            exact hvan i0 b hb_lt0
          · have ha_gt1 : i1 < a := by change i + 1 < a.val; omega
            have ha_gt0 : i0 < a := by change i < a.val; omega
            simp only [map_sub, map_smul, hvan a i1 ha_gt1, hvan a i0 ha_gt0, smul_zero, sub_self]
          · have ha_gt0 : i0 < a := by change i < a.val; omega
            simp only [show ¬ (i + 1 = i) by omega, ite_false]
            exact hvan a i0 ha_gt0
          · exact hvan a b hba
      have hR_exc : IsExcColl χ (rightMut χ i hi e) := by
        refine ⟨?_, ?_⟩
        · intro k
          rw [hR k]
          split_ifs with h1 h2
          · exact h11
          · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
              h00, h10, h11, hx]
            ring
          · exact hdiag k
        · intro a b hba
          have hlt : b.val < a.val := hba
          rw [hR a, hR b]
          by_cases ha0 : a.val = i <;> by_cases ha1 : a.val = i + 1 <;>
            by_cases hb0 : b.val = i <;> by_cases hb1 : b.val = i + 1
          all_goals try omega
          all_goals simp only [ha0, ha1, hb0, hb1, ite_true, ite_false]
          · have hb_lt1 : b < i1 := by change b.val < i + 1; omega
            exact hvan i1 b hb_lt1
          · simp only [show ¬ (i + 1 = i) by omega, ite_false,
              map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
              h11, h10, mul_one, hx, sub_self]
          · have hb_lt0 : b < i0 := by change b.val < i; omega
            have hb_lt1 : b < i1 := by change b.val < i + 1; omega
            simp only [show ¬ (i + 1 = i) by omega, ite_false,
              map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              hvan i0 b hb_lt0, hvan i1 b hb_lt1, smul_zero, sub_self]
          · have ha_gt1 : i1 < a := by change i + 1 < a.val; omega
            exact hvan a i1 ha_gt1
          · have ha_gt0 : i0 < a := by change i < a.val; omega
            have ha_gt1 : i1 < a := by change i + 1 < a.val; omega
            simp only [show ¬ (i + 1 = i) by omega, ite_false,
              map_sub, map_smul, hvan a i0 ha_gt0, hvan a i1 ha_gt1, smul_zero, sub_self]
          · exact hvan a b hba
      have hRL : rightMut χ i hi (leftMut χ i hi e) = e := by
        funext k
        unfold rightMut
        have hχL : χ (leftMut χ i hi e i0) (leftMut χ i hi e i1) = -x := by
          rw [hL i0, hL i1]
          simp only [i0, i1, ite_true, show ¬ (i + 1 = i) by omega, ite_false,
            map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            h10, h00, hx]
          ring
        split_ifs with h1 h2
        · rw [hL i1]; simp only [i1, show ¬ (i + 1 = i) by omega, ite_false, ite_true]
          exact congrArg e (Fin.ext (by dsimp [i0]; omega))
        · rw [hχL, hL i0, hL i1]
          simp only [i0, i1, ite_true, show ¬ (i + 1 = i) by omega, ite_false, neg_smul, sub_neg_eq_add]
          rw [sub_add_cancel]
          exact congrArg e (Fin.ext (by dsimp [i1]; omega))
        · rw [hL k]; simp [h1, h2]
      have hLR : leftMut χ i hi (rightMut χ i hi e) = e := by
        funext k
        unfold leftMut
        have hχR : χ (rightMut χ i hi e i0) (rightMut χ i hi e i1) = -x := by
          rw [hR i0, hR i1]
          simp only [i0, i1, ite_true, show ¬ (i + 1 = i) by omega, ite_false,
            map_sub, map_smul, smul_eq_mul, h10, h11, hx]
          ring
        split_ifs with h1 h2
        · rw [hχR, hR i0, hR i1]
          simp only [i0, i1, ite_true, show ¬ (i + 1 = i) by omega, ite_false, neg_smul, sub_neg_eq_add]
          rw [sub_add_cancel]
          exact congrArg e (Fin.ext (by dsimp [i0]; omega))
        · rw [hR i0]; simp only [i0, ite_true]
          exact congrArg e (Fin.ext (by dsimp [i1]; omega))
        · rw [hR k]; simp [h1, h2]
      exact ⟨hL_exc, hR_exc, hRL, hLR⟩
    · intro i j hi hj hfar
      funext k
      unfold leftMut
      have h_i0 : (⟨i, by omega⟩ : Fin n).val ≠ j ∧ (⟨i, by omega⟩ : Fin n).val ≠ j + 1 := by
        constructor <;> (dsimp; omega)
      have h_i1 : (⟨i + 1, hi⟩ : Fin n).val ≠ j ∧ (⟨i + 1, hi⟩ : Fin n).val ≠ j + 1 := by
        constructor <;> (dsimp; omega)
      have h_j0 : (⟨j, by omega⟩ : Fin n).val ≠ i ∧ (⟨j, by omega⟩ : Fin n).val ≠ i + 1 := by
        constructor <;> (dsimp; omega)
      have h_j1 : (⟨j + 1, hj⟩ : Fin n).val ≠ i ∧ (⟨j + 1, hj⟩ : Fin n).val ≠ i + 1 := by
        constructor <;> (dsimp; omega)
      by_cases hki : k.val = i
      · simp [hki, h_i0.1, h_i0.2, h_i1.1]
      · by_cases hki1 : k.val = i + 1
        · simp [hki1, h_i0.1, h_i0.2, show i + 1 ≠ j by omega]
        · by_cases hkj : k.val = j
          · simp [hkj, h_j0.1, h_j0.2, h_j1.1]
          · by_cases hkj1 : k.val = j + 1
            · simp [hkj1, h_j0.1, h_j0.2, show j + 1 ≠ i by omega]
            · simp [hki, hki1, hkj, hkj1]
    · intro i hi
      let i0 : Fin n := ⟨i, by omega⟩
      let i1 : Fin n := ⟨i + 1, by omega⟩
      let i2 : Fin n := ⟨i + 2, hi⟩
      let a := e i0
      let b := e i1
      let c := e i2
      let x := χ a b
      let y := χ b c
      let z := χ a c
      have haa : χ a a = 1 := hdiag i0
      have hba : χ b a = 0 := hvan i1 i0 (by change i < i + 1; omega)
      have hca : χ c a = 0 := hvan i2 i0 (by change i < i + 2; omega)
      have hcb : χ c b = 0 := hvan i2 i1 (by change i + 1 < i + 2; omega)
      have hχ1 : χ (b - x • a) (c - z • a) = y := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hba, haa, mul_one]
        change y - x * z - z * (0 - x) = y
        ring
      have hχ2 : χ a (c - y • b) = z - x * y := by
        simp only [map_sub, map_smul, smul_eq_mul]
        change z - y * x = z - x * y
        ring
      funext k
      have hne1 : i + 1 ≠ i := by omega
      have hne2 : i + 2 ≠ i := by omega
      have hne3 : i + 2 ≠ i + 1 := by omega
      have hne4 : i ≠ i + 1 := by omega
      have hne5 : i ≠ i + 2 := by omega
      have hne6 : i + 1 ≠ i + 2 := by omega
      have hadd2 : i + 1 + 1 = i + 2 := by omega
      by_cases h0 : k.val = i
      · simp only [leftMut, h0, hne1, hne2, hne3, hne4, hne5, hne6, hadd2, ite_true, ite_false]
        change (c - z • a) - χ (b - x • a) (c - z • a) • (b - x • a) =
          (c - y • b) - χ a (c - y • b) • a
        rw [hχ1, hχ2]
        module
      · by_cases h1 : k.val = i + 1
        · simp only [leftMut, h1, hne1, hne2, hne3, hne4, hne5, hne6, hadd2, ite_true, ite_false]
        · by_cases h2 : k.val = i + 2
          · simp only [leftMut, h2, hne1, hne2, hne3, hne4, hne5, hne6, hadd2, ite_true, ite_false]
          · simp only [leftMut, h0, h1, h2, ite_false]
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [p1Euler, p1Coll]
    · intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [p1Euler, p1Coll]
    · intro k
      induction k with
      | zero =>
        funext i; fin_cases i <;> simp [p1Coll]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hs : (-1 : ℤ) ^ ((k + 1 + 1) / 2) = -((-1 : ℤ) ^ (k / 2)) := by
          rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega, pow_succ]; ring
        have hsq : (-1 : ℤ) ^ ((k + 1) / 2) * (-1 : ℤ) ^ ((k + 1) / 2) = 1 := by
          rw [← mul_pow]; norm_num
        have h01 : (⟨0 + 1, by omega⟩ : Fin 2) = 1 := rfl
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, leftMut, ite_true, h01,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, p1Euler, hs]
          ext
          · dsimp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
            linear_combination -((-1 : ℤ) ^ (k / 2)) * 2 * hsq
          · dsimp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
            push_cast
            linear_combination (2 * (k : ℤ) * (-1 : ℤ) ^ (k / 2)) * hsq
        · simp only [Fin.mk_one, Fin.isValue, leftMut, show ¬ (1 = 0) by omega,
            ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
            Nat.cast_add, Nat.cast_one]
          ext <;> dsimp <;> ring
