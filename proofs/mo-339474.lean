import OMAStatements.S_mo_339474
import Mathlib

namespace OMA.P_mo_339474

open OMA.S_mo_339474

private lemma finrank_sd : Module.finrank ℝ selfDualSub = 3 := by
  let e : selfDualSub ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i => x.1 ⟨i.1, by omega⟩
      invFun := fun v => ⟨![v 0, v 1, v 2, v 0, v 1, v 2], by
        change hodgeStar _ = _
        funext i; fin_cases i <;> simp [hodgeStar]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨α, hα⟩ => Subtype.ext (funext fun i => by
        have h := fun k => congrFun hα k
        fin_cases i
        · rfl
        · rfl
        · rfl
        · simpa [hodgeStar] using (h 0).symm
        · simpa [hodgeStar] using (h 1).symm
        · simpa [hodgeStar] using (h 2).symm)
      right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_asd : Module.finrank ℝ antiSelfDualSub = 3 := by
  let e : antiSelfDualSub ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i => x.1 ⟨i.1, by omega⟩
      invFun := fun v => ⟨![v 0, v 1, v 2, -v 0, -v 1, -v 2], by
        change hodgeStar _ = _
        funext i; fin_cases i <;> simp [hodgeStar]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨α, hα⟩ => Subtype.ext (funext fun i => by
        have h := fun k => congrFun hα k
        fin_cases i
        · rfl
        · rfl
        · rfl
        · have h0 : α 3 = -α 0 := h 0; change -α 0 = α 3; linarith
        · have h1 : α 4 = -α 1 := h 1; change -α 1 = α 4; linarith
        · have h2 : α 5 = -α 2 := h 2; change -α 2 = α 5; linarith)
      right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma hcomm_eta_etaBar (a b : Fin 3) :
    eta a * etaBar b - etaBar b * eta a = 0 := by
  let etaZ : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
    | 0 => Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    | 1 => Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]]
    | 2 => Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]
  let etaBarZ : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
    | 0 => Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]
    | 1 => Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
    | 2 => Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]]
  have hcast1 : eta a = (etaZ a).map (Int.castRingHom ℝ) := by
    fin_cases a <;> (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [eta, etaZ])
  have hcast2 : etaBar b = (etaBarZ b).map (Int.castRingHom ℝ) := by
    fin_cases b <;> (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [etaBar, etaBarZ])
  rw [hcast1, hcast2, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [show (etaZ a * etaBarZ b).map (Int.castRingHom ℝ) -
      (etaBarZ b * etaZ a).map (Int.castRingHom ℝ) =
      (etaZ a * etaBarZ b - etaBarZ b * etaZ a).map (Int.castRingHom ℝ) by
        apply Matrix.ext; intro i j; simp [Matrix.map_apply, map_sub]]
  have hz : etaZ a * etaBarZ b - etaBarZ b * etaZ a = 0 := by
    fin_cases a <;> fin_cases b <;>
      (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four];
         change _ = 0; simp only [etaZ, etaBarZ, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
           Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
         norm_num))
  rw [hz]; apply Matrix.ext; intro i j; simp

private lemma tr_star_block6 (Wp Wm : Matrix (Fin 3) (Fin 3) ℝ)
    (hWp : Wp.IsSymm) (hWm : Wm.IsSymm) :
    (starDiag6 * (block6 Wp Wm * block6 Wp Wm)).trace =
      (∑ i : Fin 3, ∑ j : Fin 3, Wp i j ^ 2) - (∑ i : Fin 3, ∑ j : Fin 3, Wm i j ^ 2) := by
  have hWp_s : ∀ i j, Wp j i = Wp i j := fun i j => (hWp.apply j i).symm
  have hWm_s : ∀ i j, Wm j i = Wm i j := fun i j => (hWm.apply j i).symm
  have htr_diag : ∀ M : Matrix (Fin 6) (Fin 6) ℝ,
      (starDiag6 * M).trace = M 0 0 + M 1 1 + M 2 2 - M 3 3 - M 4 4 - M 5 5 := by
    intro M; rw [Matrix.trace]
    have hterm : ∀ i : Fin 6, (starDiag6 * M).diag i =
        (![1, 1, 1, -1, -1, -1] : Fin 6 → ℝ) i * M i i := fun i => by
      change (starDiag6 * M) i i = _
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [starDiag6]
      · intro j _ hji; simp [starDiag6, Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hterm]; rw [Fin.sum_univ_six]
    change 1 * M 0 0 + 1 * M 1 1 + 1 * M 2 2 + -1 * M 3 3 + -1 * M 4 4 + -1 * M 5 5 = _
    ring
  rw [htr_diag]
  have hblk_z1 : ∀ i j : Fin 6, i.1 < 3 → 3 ≤ j.1 → block6 Wp Wm i j = 0 := fun i j hi hj => by
    simp [block6, hi, show ¬(j.1 < 3) by omega]
  have hblk_z2 : ∀ i j : Fin 6, 3 ≤ i.1 → j.1 < 3 → block6 Wp Wm i j = 0 := fun i j hi hj => by
    simp [block6, show ¬(i.1 < 3) by omega, hj]
  have hlt : ∀ (i j : Fin 3), block6 Wp Wm ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = Wp i j := fun i j => by
    simp [block6, i.isLt, j.isLt]
  have hge : ∀ (i j : Fin 3), block6 Wp Wm ⟨i.1 + 3, by omega⟩ ⟨j.1 + 3, by omega⟩ = Wm i j := fun i j => by
    simp [block6, show ¬(i.1 + 3 < 3) by omega, show ¬(j.1 + 3 < 3) by omega]
  have hd0 : (block6 Wp Wm * block6 Wp Wm) 0 0 = Wp 0 0 ^ 2 + Wp 0 1 ^ 2 + Wp 0 2 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_six,
      show block6 Wp Wm 0 0 = Wp 0 0 from hlt 0 0, show block6 Wp Wm 0 1 = Wp 0 1 from hlt 0 1,
      show block6 Wp Wm 1 0 = Wp 1 0 from hlt 1 0, show block6 Wp Wm 0 2 = Wp 0 2 from hlt 0 2,
      show block6 Wp Wm 2 0 = Wp 2 0 from hlt 2 0,
      hblk_z1 0 3 (by decide) (by decide), hblk_z1 0 4 (by decide) (by decide),
      hblk_z1 0 5 (by decide) (by decide), hWp_s 0 1, hWp_s 0 2]; ring
  have hd1 : (block6 Wp Wm * block6 Wp Wm) 1 1 = Wp 1 0 ^ 2 + Wp 1 1 ^ 2 + Wp 1 2 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_six,
      show block6 Wp Wm 1 0 = Wp 1 0 from hlt 1 0, show block6 Wp Wm 0 1 = Wp 0 1 from hlt 0 1,
      show block6 Wp Wm 1 1 = Wp 1 1 from hlt 1 1, show block6 Wp Wm 1 2 = Wp 1 2 from hlt 1 2,
      show block6 Wp Wm 2 1 = Wp 2 1 from hlt 2 1,
      hblk_z1 1 3 (by decide) (by decide), hblk_z1 1 4 (by decide) (by decide),
      hblk_z1 1 5 (by decide) (by decide), hWp_s 1 0, hWp_s 1 2]; ring
  have hd2 : (block6 Wp Wm * block6 Wp Wm) 2 2 = Wp 2 0 ^ 2 + Wp 2 1 ^ 2 + Wp 2 2 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_six,
      show block6 Wp Wm 2 0 = Wp 2 0 from hlt 2 0, show block6 Wp Wm 0 2 = Wp 0 2 from hlt 0 2,
      show block6 Wp Wm 2 1 = Wp 2 1 from hlt 2 1, show block6 Wp Wm 1 2 = Wp 1 2 from hlt 1 2,
      show block6 Wp Wm 2 2 = Wp 2 2 from hlt 2 2,
      hblk_z1 2 3 (by decide) (by decide), hblk_z1 2 4 (by decide) (by decide),
      hblk_z1 2 5 (by decide) (by decide), hWp_s 2 0, hWp_s 2 1]; ring
  have hd3 : (block6 Wp Wm * block6 Wp Wm) 3 3 = Wm 0 0 ^ 2 + Wm 0 1 ^ 2 + Wm 0 2 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_six,
      show block6 Wp Wm 3 3 = Wm 0 0 from hge 0 0, show block6 Wp Wm 3 4 = Wm 0 1 from hge 0 1,
      show block6 Wp Wm 4 3 = Wm 1 0 from hge 1 0, show block6 Wp Wm 3 5 = Wm 0 2 from hge 0 2,
      show block6 Wp Wm 5 3 = Wm 2 0 from hge 2 0,
      hblk_z2 3 0 (by decide) (by decide), hblk_z2 3 1 (by decide) (by decide),
      hblk_z2 3 2 (by decide) (by decide), hWm_s 0 1, hWm_s 0 2]; ring
  have hd4 : (block6 Wp Wm * block6 Wp Wm) 4 4 = Wm 1 0 ^ 2 + Wm 1 1 ^ 2 + Wm 1 2 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_six,
      show block6 Wp Wm 4 3 = Wm 1 0 from hge 1 0, show block6 Wp Wm 3 4 = Wm 0 1 from hge 0 1,
      show block6 Wp Wm 4 4 = Wm 1 1 from hge 1 1, show block6 Wp Wm 4 5 = Wm 1 2 from hge 1 2,
      show block6 Wp Wm 5 4 = Wm 2 1 from hge 2 1,
      hblk_z2 4 0 (by decide) (by decide), hblk_z2 4 1 (by decide) (by decide),
      hblk_z2 4 2 (by decide) (by decide), hWm_s 1 0, hWm_s 1 2]; ring
  have hd5 : (block6 Wp Wm * block6 Wp Wm) 5 5 = Wm 2 0 ^ 2 + Wm 2 1 ^ 2 + Wm 2 2 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_six,
      show block6 Wp Wm 5 3 = Wm 2 0 from hge 2 0, show block6 Wp Wm 3 5 = Wm 0 2 from hge 0 2,
      show block6 Wp Wm 5 4 = Wm 2 1 from hge 2 1, show block6 Wp Wm 4 5 = Wm 1 2 from hge 1 2,
      show block6 Wp Wm 5 5 = Wm 2 2 from hge 2 2,
      hblk_z2 5 0 (by decide) (by decide), hblk_z2 5 1 (by decide) (by decide),
      hblk_z2 5 2 (by decide) (by decide), hWm_s 2 0, hWm_s 2 1]; ring
  rw [hd0, hd1, hd2, hd3, hd4, hd5, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  ring

private lemma pfaff_trace_split (x y : Fin 3 → ℝ) :
    let A := ∑ a : Fin 3, x a • eta a + ∑ a : Fin 3, y a • etaBar a
    pfaff4 A = (∑ a : Fin 3, x a ^ 2) - (∑ a : Fin 3, y a ^ 2) ∧
    (A.transpose * A).trace = 4 * ((∑ a : Fin 3, x a ^ 2) + (∑ a : Fin 3, y a ^ 2)) := by
  intro A
  have hsx : (∑ a : Fin 3, x a ^ 2) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Fin.sum_univ_three _
  have hsy : (∑ a : Fin 3, y a ^ 2) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := Fin.sum_univ_three _
  rw [hsx, hsy]
  have hA01 : A 0 1 = x 0 + y 0 := by simp [A, Fin.sum_univ_three, eta, etaBar]
  have hA02 : A 0 2 = x 1 + y 1 := by simp [A, Fin.sum_univ_three, eta, etaBar]
  have hA03 : A 0 3 = x 2 + y 2 := by simp [A, Fin.sum_univ_three, eta, etaBar]
  have hA12 : A 1 2 = x 2 - y 2 := by simp [A, Fin.sum_univ_three, eta, etaBar]; ring
  have hA13 : A 1 3 = -x 1 + y 1 := by simp [A, Fin.sum_univ_three, eta, etaBar]
  have hA23 : A 2 3 = x 0 - y 0 := by simp [A, Fin.sum_univ_three, eta, etaBar]; ring
  have hskew : ∀ i j, A j i = -A i j := by
    intro i j
    have htr : A.transpose = -A := by
      simp only [A, Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul]
      have h1 : ∀ a : Fin 3, (eta a).transpose = -eta a := fun a => by
        fin_cases a <;> (apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
          simp [eta, Matrix.transpose_apply])
      have h2 : ∀ a : Fin 3, (etaBar a).transpose = -etaBar a := fun a => by
        fin_cases a <;> (apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
          simp [etaBar, Matrix.transpose_apply])
      simp_rw [h1, h2, smul_neg, Finset.sum_neg_distrib]; abel
    exact congrFun (congrFun htr i) j
  have hgen : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
      M 0 1 = x 0 + y 0 → M 0 2 = x 1 + y 1 → M 0 3 = x 2 + y 2 →
      M 1 2 = x 2 - y 2 → M 1 3 = -x 1 + y 1 → M 2 3 = x 0 - y 0 →
      (∀ i j, M j i = -M i j) →
      pfaff4 M = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ∧
      (M.transpose * M).trace = 4 * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) := by
    intro M m01 m02 m03 m12 m13 m23 hsk
    have hdiag : ∀ i : Fin 4, M i i = 0 := fun i => by linarith [hsk i i]
    constructor
    · unfold pfaff4; rw [m01, m02, m03, m12, m13, m23]; ring
    · rw [Matrix.trace, Fin.sum_univ_four]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
          hsk 0 1, hsk 0 2, hsk 0 3, hsk 1 2, hsk 1 3, hsk 2 3,
          m01, m02, m03, m12, m13, m23]
      ring
  exact hgen A hA01 hA02 hA03 hA12 hA13 hA23 hskew

end OMA.P_mo_339474

open OMA.P_mo_339474 OMA.S_mo_339474 in
theorem OMA.solution : type_of% @OMA.S_mo_339474.main := by
  refine ⟨?_, ⟨finrank_sd, finrank_asd, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro α; funext i; fin_cases i <;> simp [hodgeStar]
  · intro α hα β hβ
    have h0 : α 3 = α 0 := by simpa [hodgeStar] using congrFun hα 0
    have h1 : α 4 = α 1 := by simpa [hodgeStar] using congrFun hα 1
    have h2 : α 5 = α 2 := by simpa [hodgeStar] using congrFun hα 2
    have k0 : β 3 = -β 0 := by have := congrFun hβ 0; simp [hodgeStar] at this; linarith
    have k1 : β 4 = -β 1 := by have := congrFun hβ 1; simp [hodgeStar] at this; linarith
    have k2 : β 5 = -β 2 := by have := congrFun hβ 2; simp [hodgeStar] at this; linarith
    constructor
    · unfold wedgePair; rw [h0, h1, h2, k0, k1, k2]; ring
    · unfold euclPair; rw [Fin.sum_univ_six, h0, h1, h2, k0, k1, k2]; ring
  · intro α hα hne
    have h0 : α 3 = α 0 := by simpa [hodgeStar] using congrFun hα 0
    have h1 : α 4 = α 1 := by simpa [hodgeStar] using congrFun hα 1
    have h2 : α 5 = α 2 := by simpa [hodgeStar] using congrFun hα 2
    unfold wedgePair; rw [h0, h1, h2]
    have hsum : α 0 * α 0 + α 1 * α 1 + α 2 * α 2 + α 0 * α 0 + α 1 * α 1 + α 2 * α 2 =
        2 * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) := by ring
    rw [hsum]
    by_contra hc; push Not at hc
    have hz : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    apply hne; funext i; fin_cases i <;> simp [h0, h1, h2, hz.1, hz.2.1, hz.2.2]
  · intro α hα hne
    have h0 : α 3 = -α 0 := by have := congrFun hα 0; simp [hodgeStar] at this; linarith
    have h1 : α 4 = -α 1 := by have := congrFun hα 1; simp [hodgeStar] at this; linarith
    have h2 : α 5 = -α 2 := by have := congrFun hα 2; simp [hodgeStar] at this; linarith
    unfold wedgePair; rw [h0, h1, h2]
    have hsum : α 0 * -α 0 + α 1 * -α 1 + α 2 * -α 2 + -α 0 * α 0 + -α 1 * α 1 + -α 2 * α 2 =
        -2 * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) := by ring
    rw [hsum]
    by_contra hc; push Not at hc
    have hz : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    apply hne; funext i; fin_cases i <;> simp [h0, h1, h2, hz.1, hz.2.1, hz.2.2]
  · intro α
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · change hodgeStar _ = _
      funext i; fin_cases i
      · change (1 / 2 : ℝ) * (α 3 + α 0) = (1 / 2 : ℝ) * (α 0 + α 3); ring
      · change (1 / 2 : ℝ) * (α 4 + α 1) = (1 / 2 : ℝ) * (α 1 + α 4); ring
      · change (1 / 2 : ℝ) * (α 5 + α 2) = (1 / 2 : ℝ) * (α 2 + α 5); ring
      · change (1 / 2 : ℝ) * (α 0 + α 3) = (1 / 2 : ℝ) * (α 3 + α 0); ring
      · change (1 / 2 : ℝ) * (α 1 + α 4) = (1 / 2 : ℝ) * (α 4 + α 1); ring
      · change (1 / 2 : ℝ) * (α 2 + α 5) = (1 / 2 : ℝ) * (α 5 + α 2); ring
    · change hodgeStar _ = _
      funext i; fin_cases i
      · change (1 / 2 : ℝ) * (α 3 - α 0) = -((1 / 2 : ℝ) * (α 0 - α 3)); ring
      · change (1 / 2 : ℝ) * (α 4 - α 1) = -((1 / 2 : ℝ) * (α 1 - α 4)); ring
      · change (1 / 2 : ℝ) * (α 5 - α 2) = -((1 / 2 : ℝ) * (α 2 - α 5)); ring
      · change (1 / 2 : ℝ) * (α 0 - α 3) = -((1 / 2 : ℝ) * (α 3 - α 0)); ring
      · change (1 / 2 : ℝ) * (α 1 - α 4) = -((1 / 2 : ℝ) * (α 4 - α 1)); ring
      · change (1 / 2 : ℝ) * (α 2 - α 5) = -((1 / 2 : ℝ) * (α 5 - α 2)); ring
    · funext i; fin_cases i
      · change α 0 = (1 / 2 : ℝ) * (α 0 + α 3) + (1 / 2 : ℝ) * (α 0 - α 3); ring
      · change α 1 = (1 / 2 : ℝ) * (α 1 + α 4) + (1 / 2 : ℝ) * (α 1 - α 4); ring
      · change α 2 = (1 / 2 : ℝ) * (α 2 + α 5) + (1 / 2 : ℝ) * (α 2 - α 5); ring
      · change α 3 = (1 / 2 : ℝ) * (α 3 + α 0) + (1 / 2 : ℝ) * (α 3 - α 0); ring
      · change α 4 = (1 / 2 : ℝ) * (α 4 + α 1) + (1 / 2 : ℝ) * (α 4 - α 1); ring
      · change α 5 = (1 / 2 : ℝ) * (α 5 + α 2) + (1 / 2 : ℝ) * (α 5 - α 2); ring
    · unfold wedgePair euclPair
      rw [Fin.sum_univ_six, Fin.sum_univ_six]
      change α 0 * α 3 + α 1 * α 4 + α 2 * α 5 + α 3 * α 0 + α 4 * α 1 + α 5 * α 2 =
        (((1 / 2 : ℝ) * (α 0 + α 3)) * ((1 / 2 : ℝ) * (α 0 + α 3)) +
         ((1 / 2 : ℝ) * (α 1 + α 4)) * ((1 / 2 : ℝ) * (α 1 + α 4)) +
         ((1 / 2 : ℝ) * (α 2 + α 5)) * ((1 / 2 : ℝ) * (α 2 + α 5)) +
         ((1 / 2 : ℝ) * (α 3 + α 0)) * ((1 / 2 : ℝ) * (α 3 + α 0)) +
         ((1 / 2 : ℝ) * (α 4 + α 1)) * ((1 / 2 : ℝ) * (α 4 + α 1)) +
         ((1 / 2 : ℝ) * (α 5 + α 2)) * ((1 / 2 : ℝ) * (α 5 + α 2))) -
        (((1 / 2 : ℝ) * (α 0 - α 3)) * ((1 / 2 : ℝ) * (α 0 - α 3)) +
         ((1 / 2 : ℝ) * (α 1 - α 4)) * ((1 / 2 : ℝ) * (α 1 - α 4)) +
         ((1 / 2 : ℝ) * (α 2 - α 5)) * ((1 / 2 : ℝ) * (α 2 - α 5)) +
         ((1 / 2 : ℝ) * (α 3 - α 0)) * ((1 / 2 : ℝ) * (α 3 - α 0)) +
         ((1 / 2 : ℝ) * (α 4 - α 1)) * ((1 / 2 : ℝ) * (α 4 - α 1)) +
         ((1 / 2 : ℝ) * (α 5 - α 2)) * ((1 / 2 : ℝ) * (α 5 - α 2)))
      ring
  · intro a; fin_cases a <;>
      (constructor <;> (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [eta, etaBar, Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]))
  · refine ⟨?_, ?_, ?_⟩ <;>
      (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four];
         simp [eta, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; try norm_num))
  · refine ⟨?_, ?_, ?_⟩ <;>
      (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four];
         simp [etaBar, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; try norm_num))
  · exact hcomm_eta_etaBar
  · exact pfaff_trace_split
  · exact tr_star_block6
  · dsimp only
    exact ⟨by norm_num, fun m => by ring, by norm_num⟩
