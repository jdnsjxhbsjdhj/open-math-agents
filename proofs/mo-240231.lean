import OMAStatements.S_mo_240231
import Mathlib

-- ID: mo-240231
-- UTC: 2026-12-25T07:32:36Z
-- SHA: 1848c007a1a07f9f6ae782e597fb24ecb8d300e9
-- Model: GPT-6

open OMA.S_mo_240231

set_option maxHeartbeats 8000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240231.main) := by
  rintro (h | h)
  · let a : Fin 12 → ℕ := ![23, 20, 18, 15, 14, 12, 11, 10, 7, 3, 2, 1]
    let b : Fin 12 → ℕ := ![22, 21, 18, 17, 13, 11, 10, 9, 8, 5, 2, 0]
    have ha : StrictAnti a := by
      change ∀ i j : Fin 12, i < j → a j < a i
      decide +kernel
    have hb : StrictAnti b := by
      change ∀ i j : Fin 12, i < j → b j < b i
      decide +kernel
    have hs : ∀ r ≤ 4, powerSum a r = powerSum b r := by
      intro r hr
      interval_cases r <;> decide +kernel
    have hg : gapMultiset a = gapMultiset b := by
      have hh : ∀ i : Fin 24, (gapMultiset a).count i.val = (gapMultiset b).count i.val := by
        decide +kernel
      apply Multiset.ext.mpr
      intro i
      by_cases hi : i < 24
      · exact hh ⟨i, hi⟩
      have hn (x : Fin 12 → ℕ) (hx : ∀ j, x j < 24) : i ∉ gapMultiset x := by
        intro hmem
        obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hmem
        have := hx p.1
        omega
      rw [Multiset.count_eq_zero.mpr (hn a (by decide +kernel)),
        Multiset.count_eq_zero.mpr (hn b (by decide +kernel))]
    have he := h 12 (by decide) a b ha hb hs hg 2
    let f : ℤ →+* ZMod 29 := Int.castRingHom _
    let M (x : Fin 12 → ℕ) : Matrix (Fin 12) (Fin 12) (ZMod 29) :=
      Matrix.of fun i j => 2 ^ (x i * x j)
    have hm (x : Fin 12 → ℕ) : f (hopfDet x 2) = (M x).det := by
      refine (RingHom.map_det f (Matrix.of fun i j => (2 : ℤ) ^ (x i * x j))).trans ?_
      apply congrArg Matrix.det
      apply Matrix.ext
      intro i j
      change f ((2 : ℤ) ^ (x i * x j)) = (2 : ZMod 29) ^ (x i * x j)
      rw [map_pow, map_ofNat]
    have cert (L U D : Matrix (Fin 12) (Fin 12) (ZMod 29))
        (hl : decide (∀ i j : Fin 12, i < j → (L i j).val = 0) = true)
        (hu : decide (∀ i j : Fin 12, j < i → (U i j).val = 0) = true)
        (hp : decide (∀ i j : Fin 12, (D i j).val = ((L * U) i j).val) = true) :
        D.det = (∏ i, L i i) * (∏ i, U i i) := by
      have lo : L.IsLowerTriangular := by
        intro i j hij
        exact (ZMod.val_eq_zero ..).mp (of_decide_eq_true hl i j hij)
      have up : U.IsUpperTriangular := by
        intro i j hij
        exact (ZMod.val_eq_zero ..).mp (of_decide_eq_true hu i j hij)
      have eq : D = L * U := Matrix.ext fun i j => ZMod.val_injective 29 (of_decide_eq_true hp i j)
      refine (congrArg Matrix.det eq).trans ((Matrix.det_mul L U).trans ?_)
      exact congrArg₂ (· * ·) (Matrix.det_of_isLowerTriangular L lo)
        (Matrix.det_of_isUpperTriangular up)
    have hda : (M a).det = 14 := by
      let L : Matrix (Fin 12) (Fin 12) (ZMod 29) := Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![27, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![11, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![7, 10, 23, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![21, 16, 21, 19, 1, 0, 0, 0, 0, 0, 0, 0],
      ![15, 4, 4, 15, 12, 1, 0, 0, 0, 0, 0, 0],
      ![16, 22, 7, 27, 6, 17, 1, 0, 0, 0, 0, 0],
      ![19, 16, 24, 25, 1, 12, 5, 1, 0, 0, 0, 0],
      ![20, 20, 19, 21, 24, 16, 5, 7, 1, 0, 0, 0],
      ![25, 21, 13, 26, 19, 8, 26, 23, 7, 1, 0, 0],
      ![17, 23, 6, 16, 26, 17, 0, 26, 21, 2, 1, 0],
      ![22, 8, 22, 6, 6, 9, 25, 9, 25, 6, 15, 1]]
      let U : Matrix (Fin 12) (Fin 12) (ZMod 29) := Matrix.of ![![11, 7, 5, 19, 28, 20, 2, 6, 17, 14, 13, 10],
      ![0, 9, 1, 3, 28, 7, 24, 28, 6, 15, 4, 14],
      ![0, 0, 15, 26, 25, 2, 18, 12, 24, 21, 3, 11],
      ![0, 0, 0, 24, 21, 12, 10, 20, 11, 15, 7, 28],
      ![0, 0, 0, 0, 13, 11, 20, 13, 22, 15, 19, 20],
      ![0, 0, 0, 0, 0, 6, 15, 14, 9, 19, 15, 25],
      ![0, 0, 0, 0, 0, 0, 22, 23, 23, 21, 0, 28],
      ![0, 0, 0, 0, 0, 0, 0, 3, 21, 11, 20, 27],
      ![0, 0, 0, 0, 0, 0, 0, 0, 24, 23, 11, 20],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 11, 4],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 26],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]]
      refine (cert L U (M a) ?_ ?_ ?_).trans ?_ <;> decide +kernel
    have hdb : (M b).det = 7 := by
      let L : Matrix (Fin 12) (Fin 12) (ZMod 29) := Matrix.of ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![20, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![4, 11, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![22, 8, 28, 25, 1, 0, 0, 0, 0, 0, 0, 0],
      ![9, 11, 14, 17, 8, 1, 0, 0, 0, 0, 0, 0],
      ![25, 25, 1, 22, 14, 21, 1, 0, 0, 0, 0, 0],
      ![5, 6, 7, 3, 21, 26, 2, 1, 0, 0, 0, 0],
      ![1, 19, 8, 15, 10, 7, 18, 8, 1, 0, 0, 0],
      ![13, 24, 19, 25, 4, 12, 17, 6, 12, 1, 0, 0],
      ![24, 1, 28, 24, 28, 25, 12, 10, 2, 26, 1, 0],
      ![23, 25, 14, 11, 24, 20, 17, 4, 22, 16, 21, 1]]
      let U : Matrix (Fin 12) (Fin 12) (ZMod 29) := Matrix.of ![![24, 28, 16, 9, 6, 13, 20, 4, 24, 22, 25, 1],
      ![0, 23, 19, 21, 10, 21, 24, 22, 2, 1, 23, 24],
      ![0, 0, 2, 10, 27, 28, 2, 14, 16, 9, 27, 28],
      ![0, 0, 0, 21, 3, 9, 27, 5, 25, 3, 11, 28],
      ![0, 0, 0, 0, 3, 24, 13, 5, 1, 12, 26, 14],
      ![0, 0, 0, 0, 0, 7, 2, 8, 20, 26, 1, 24],
      ![0, 0, 0, 0, 0, 0, 19, 9, 23, 4, 25, 4],
      ![0, 0, 0, 0, 0, 0, 0, 24, 18, 28, 8, 9],
      ![0, 0, 0, 0, 0, 0, 0, 0, 27, 5, 25, 14],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 11],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 11],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
      refine (cert L U (M b) ?_ ?_ ?_).trans ?_ <;> decide +kernel
    have e := hda.symm.trans ((hm a).symm.trans ((congrArg f he).trans ((hm b).trans hdb)))
    exact (by decide : (14 : ZMod 29) ≠ 7) e
  · obtain ⟨P, hP⟩ := h 2 (by norm_num)
    let X (m : ℕ) : Fin 2 → ℝ := ![qdimSL2 2 m, qcasSL2 2 m]
    have hi (m : ℕ) : (2 : ℝ) ^ (- (m : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hx (m : ℕ) (hm : 1 ≤ m) (i : Fin 2) : |X m i| ≤ (2 : ℝ) ^ (m * 2) := by
      have ht : 2 ≤ (2 : ℝ) ^ m := by
        simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hm
      have hn : 0 < (2 : ℝ) ^ (- (m : ℤ)) := by positivity
      have hu := hi m
      rw [mul_two, pow_add]
      fin_cases i
      · change |qdimSL2 2 m| ≤ _
        unfold qdimSL2
        rw [zpow_natCast, zpow_neg_one]
        apply abs_le.mpr
        rw [show (2 : ℝ) - 2⁻¹ = 3 / 2 by norm_num]
        constructor <;> nlinarith
      · change |qcasSL2 2 m| ≤ _
        unfold qcasSL2
        rw [zpow_natCast]
        apply abs_le.mpr
        constructor <;> nlinarith
    have bd (Q : MvPolynomial (Fin 2) ℝ) :
        ∃ k : ℕ, ∀ m : ℕ, 1 ≤ m → |Q.eval (X m)| ≤ (2 : ℝ) ^ (m * k) := by
      induction Q using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |a| (show (1 : ℝ) < 2 by norm_num)
        refine ⟨k, fun m hm => ?_⟩
        rw [MvPolynomial.eval_C]
        exact hk.le.trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
      | add A B hA hB =>
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        refine ⟨a + b + 1, fun m hm => ?_⟩
        rw [map_add]
        have h1 := (ha m hm).trans (pow_le_pow_right₀ (by norm_num)
          (show m * a ≤ m * (a + b) by nlinarith))
        have h2 := (hb m hm).trans (pow_le_pow_right₀ (by norm_num)
          (show m * b ≤ m * (a + b) by nlinarith))
        apply (abs_add_le _ _).trans
        apply (add_le_add h1 h2).trans
        rw [← mul_two, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      | mul_X A i hA =>
        obtain ⟨a, ha⟩ := hA
        refine ⟨a + 2, fun m hm => ?_⟩
        rw [map_mul, MvPolynomial.eval_X, abs_mul, Nat.mul_add, pow_add]
        exact mul_le_mul (ha m hm) (hx m hm i) (abs_nonneg _) (by positivity)
    obtain ⟨k, hk⟩ := bd P
    let m := k + 2
    have hm : 1 ≤ m := by unfold m; omega
    have hu := (le_abs_self _).trans (hk m hm)
    unfold X at hu
    rw [hP m hm] at hu
    unfold hopfSL2 at hu
    rw [zpow_natCast, zpow_neg_one] at hu
    have hl : (2 : ℝ) ^ (m * k + 2) ≤ 2 ^ (m ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by unfold m; nlinarith)
    rw [pow_add] at hl
    have hone : (1 : ℝ) ≤ 2 ^ (m * k) := one_le_pow₀ (by norm_num)
    rw [show (2 : ℝ) - 2⁻¹ = 3 / 2 by norm_num] at hu
    linarith [hi (m ^ 2)]
