import OMAStatements.S_mo_349582
import Mathlib

namespace OMA.P_mo_349582

open OMA.S_mo_349582

private lemma card_quarticExp : Fintype.card QuarticExp = 15 := by
  decide

private def subAvoid (k : Type*) [Field k] (S : Finset QuarticExp) : Submodule k (QuarticSpace k) where
  carrier := {f | ∀ e ∈ S, f e = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb e he => by simp [ha e he, hb e he]
  smul_mem' := fun c _ ha e he => by simp [ha e he]

private lemma finrank_sub_avoid {k : Type*} [Field k] (S : Finset QuarticExp) :
    Module.finrank k (subAvoid k S) = 15 - S.card := by
  let eLin : subAvoid k S ≃ₗ[k] ({e : QuarticExp // e ∉ S} → k) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g => ⟨fun e => if h : e ∈ S then 0 else g ⟨e, h⟩, fun e he => dif_pos he⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun e => by
        by_cases h : e ∈ S
        · simp [h, hf e h]
        · simp [h])
      right_inv := fun g => funext fun ⟨e, he⟩ => by simp [he] }
  rw [eLin.finrank_eq, Module.finrank_pi]
  have hcompl : Fintype.card {e : QuarticExp // e ∉ S} = Fintype.card QuarticExp - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcompl, card_quarticExp]

private lemma restrictZ0_eq {k : Type*} [Field k] (f : QuarticSpace k) (t : k) :
    restrictZ0 f t =
      f ⟨![4, 0, 0], by decide⟩ +
      f ⟨![3, 1, 0], by decide⟩ * t +
      f ⟨![2, 2, 0], by decide⟩ * t ^ 2 +
      f ⟨![1, 3, 0], by decide⟩ * t ^ 3 +
      f ⟨![0, 4, 0], by decide⟩ * t ^ 4 := by
  unfold restrictZ0 evalQuartic
  let e40 : QuarticExp := ⟨![4, 0, 0], by decide⟩
  let e31 : QuarticExp := ⟨![3, 1, 0], by decide⟩
  let e22 : QuarticExp := ⟨![2, 2, 0], by decide⟩
  let e13 : QuarticExp := ⟨![1, 3, 0], by decide⟩
  let e04 : QuarticExp := ⟨![0, 4, 0], by decide⟩
  let T : Finset QuarticExp := {e40, e31, e22, e13, e04}
  have hsum : ∑ e : QuarticExp, f e * (1 ^ (e.1 0).1 * t ^ (e.1 1).1 * (0 : k) ^ (e.1 2).1) =
      ∑ e ∈ T, f e * (1 ^ (e.1 0).1 * t ^ (e.1 1).1 * (0 : k) ^ (e.1 2).1) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro e _ heT
    have hz : (e.1 2).1 ≠ 0 := by
      intro h0
      apply heT
      have hs : (e.1 0).1 + (e.1 1).1 = 4 := by have := e.2; omega
      have h0le : (e.1 0).1 ≤ 4 := by omega
      interval_cases h0v : (e.1 0).1
      · have h1v : (e.1 1).1 = 4 := by omega
        have : e = e04 := Subtype.ext (funext fun i => Fin.ext (by fin_cases i <;> simp [e04, h0v, h1v, h0]))
        simp [T, this]
      · have h1v : (e.1 1).1 = 3 := by omega
        have : e = e13 := Subtype.ext (funext fun i => Fin.ext (by fin_cases i <;> simp [e13, h0v, h1v, h0]))
        simp [T, this]
      · have h1v : (e.1 1).1 = 2 := by omega
        have : e = e22 := Subtype.ext (funext fun i => Fin.ext (by fin_cases i <;> simp [e22, h0v, h1v, h0]))
        simp [T, this]
      · have h1v : (e.1 1).1 = 1 := by omega
        have : e = e31 := Subtype.ext (funext fun i => Fin.ext (by fin_cases i <;> simp [e31, h0v, h1v, h0]))
        simp [T, this]
      · have h1v : (e.1 1).1 = 0 := by omega
        have : e = e40 := Subtype.ext (funext fun i => Fin.ext (by fin_cases i <;> simp [e40, h0v, h1v, h0]))
        simp [T, this]
    simp [zero_pow hz]
  rw [hsum]
  have hdisj : e40 ∉ ({e31, e22, e13, e04} : Finset QuarticExp) ∧
      e31 ∉ ({e22, e13, e04} : Finset QuarticExp) ∧
      e22 ∉ ({e13, e04} : Finset QuarticExp) ∧
      e13 ≠ e04 := by decide
  simp only [T, Finset.sum_insert hdisj.1, Finset.sum_insert hdisj.2.1,
    Finset.sum_insert hdisj.2.2.1, Finset.sum_pair hdisj.2.2.2]
  simp only [e40, e31, e22, e13, e04, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, pow_zero, pow_one,
    mul_one, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
  ring

private lemma poly4_zero_coeffs {k : Type*} [Field k] [CharZero k] {a b c d : k}
    (h : ∀ t : k, a + b * t + c * t ^ 2 + d * t ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have ha : a = 0 := by linear_combination h0
  subst ha
  have hc : c = 0 := by
    have : 2 * c = 0 := by linear_combination h1 + hm1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  subst hc
  have hd : d = 0 := by
    have : 6 * d = 0 := by linear_combination h2 - 2 * h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  subst hd
  have hb : b = 0 := by linear_combination h1
  exact ⟨rfl, hb, rfl, rfl⟩

private lemma pgl3_four_points {k : Type*} [Field k]
    (p : Fin 4 → (Fin 3 → k))
    (hgp : ∀ i : Fin 4, LinearIndependent k (fun j : Fin 3 => p (i.succAbove j))) :
    (∃ M : Matrix (Fin 3) (Fin 3) k, IsUnit M.det ∧ ∃ c : Fin 4 → k, (∀ i, c i ≠ 0) ∧
      M.mulVec (p 0) = c 0 • ![1, 0, 0] ∧
      M.mulVec (p 1) = c 1 • ![0, 1, 0] ∧
      M.mulVec (p 2) = c 2 • ![0, 0, 1] ∧
      M.mulVec (p 3) = c 3 • ![1, 1, 1]) ∧
    (∀ M₁ M₂ : Matrix (Fin 3) (Fin 3) k, IsUnit M₁.det → IsUnit M₂.det →
      (∀ i : Fin 4, ∃ c : k, c ≠ 0 ∧ M₁.mulVec (p i) = c • M₂.mulVec (p i)) →
      ∃ lam : k, lam ≠ 0 ∧ M₁ = lam • M₂) := by
  let A : Matrix (Fin 3) (Fin 3) k := fun i j => p j.castSucc i
  have hli3 : LinearIndependent k (fun j : Fin 3 => p j.castSucc) := by
    convert hgp 3 using 1; ext j; congr 1
    fin_cases j <;> decide
  have hA_det : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hcols : LinearIndependent k A.col := hli3
    have hne : A.det ≠ 0 := by
      have hspan : LinearIndependent k (fun j : Fin 3 => fun i : Fin 3 => A i j) := hli3
      have := Matrix.linearIndependent_cols_iff_isUnit.mp hspan
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp this)
    exact hne h0
  let B : Matrix (Fin 3) (Fin 3) k := A⁻¹
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hBp : ∀ j : Fin 3, B.mulVec (p j.castSucc) = Pi.single j 1 := by
    intro j
    funext i
    have := congrFun (congrFun hBA i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.mulVec, dotProduct, A, Pi.single_apply, eq_comm] using this
  let α : Fin 3 → k := B.mulVec (p 3)
  have hα_ne : ∀ j : Fin 3, α j ≠ 0 := by
    intro j h0
    have hdep : ¬LinearIndependent k (fun m : Fin 3 => p (j.castSucc.succAbove m)) := by
      rw [Fintype.not_linearIndependent_iff]
      have hp3_eq : p 3 = ∑ r : Fin 3, α r • p r.castSucc := by
        have h1 : A.mulVec α = p 3 := by
          dsimp only [α]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
        funext i
        have := congrFun h1 i
        simpa [Matrix.mulVec, dotProduct, A, mul_comm] using this.symm
      have hc0 : (0 : Fin 3).castSucc = 0 := rfl
      have hc1 : (1 : Fin 3).castSucc = 1 := rfl
      have hc2 : (2 : Fin 3).castSucc = 2 := rfl
      rw [Fin.sum_univ_three, hc0, hc1, hc2] at hp3_eq
      fin_cases j
      · refine ⟨![α 1, α 2, -1], ?_, ⟨2, by simp⟩⟩
        funext i
        have hi := congrFun hp3_eq i
        simp only [Fin.zero_eta, Fin.isValue, Fin.succAbove_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Fin.sum_univ_three, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi h0 ⊢
        rw [h0, zero_mul, zero_add] at hi
        change α 1 * p 1 i + α 2 * p 2 i + (-1) * p 3 i = 0
        linear_combination -hi
      · refine ⟨![α 0, α 2, -1], ?_, ⟨2, by simp⟩⟩
        funext i
        have hi := congrFun hp3_eq i
        simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_three, Pi.zero_apply,
          Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi h0 ⊢
        rw [h0, zero_mul, add_zero] at hi
        have h0s : (1 : Fin 4).succAbove 0 = 0 := by decide
        have h1s : (1 : Fin 4).succAbove 1 = 2 := by decide
        have h2s : (1 : Fin 4).succAbove 2 = 3 := by decide
        simp only [h0s, h1s, h2s, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        change α 0 * p 0 i + α 2 * p 2 i + (-1) * p 3 i = 0
        linear_combination -hi
      · refine ⟨![α 0, α 1, -1], ?_, ⟨2, by simp⟩⟩
        funext i
        have hi := congrFun hp3_eq i
        simp only [Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three, Pi.zero_apply,
          Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi h0 ⊢
        rw [h0, zero_mul, add_zero] at hi
        have h0s : (2 : Fin 4).succAbove 0 = 0 := by decide
        have h1s : (2 : Fin 4).succAbove 1 = 1 := by decide
        have h2s : (2 : Fin 4).succAbove 2 = 3 := by decide
        simp only [h0s, h1s, h2s, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        change α 0 * p 0 i + α 1 * p 1 i + (-1) * p 3 i = 0
        linear_combination -hi
    exact hdep (hgp j.castSucc)
  constructor
  · let D : Matrix (Fin 3) (Fin 3) k := Matrix.diagonal (fun i => (α i)⁻¹)
    let M : Matrix (Fin 3) (Fin 3) k := D * B
    have hB_det : IsUnit B.det := by
      have h := congrArg Matrix.det hBA
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [h]; exact one_ne_zero))
    have hD_det : IsUnit D.det := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      exact isUnit_iff_ne_zero.mpr (by
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hα_ne 0)) (inv_ne_zero (hα_ne 1)))
          (inv_ne_zero (hα_ne 2)))
    have hM_det : IsUnit M.det := by rw [Matrix.det_mul]; exact hD_det.mul hB_det
    refine ⟨M, hM_det, ![(α 0)⁻¹, (α 1)⁻¹, (α 2)⁻¹, 1], ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact inv_ne_zero (hα_ne 0)
      · exact inv_ne_zero (hα_ne 1)
      · exact inv_ne_zero (hα_ne 2)
      · exact one_ne_zero
    · funext i
      dsimp only [M]; rw [← Matrix.mulVec_mulVec]
      rw [show p 0 = p (0 : Fin 3).castSucc from rfl, hBp 0]
      fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
    · funext i
      dsimp only [M]; rw [← Matrix.mulVec_mulVec]
      rw [show p 1 = p (1 : Fin 3).castSucc from rfl, hBp 1]
      fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
    · funext i
      dsimp only [M]; rw [← Matrix.mulVec_mulVec]
      rw [show p 2 = p (2 : Fin 3).castSucc from rfl, hBp 2]
      fin_cases i <;> simp [D, Matrix.mulVec_diagonal]
    · funext i
      dsimp only [M]; rw [← Matrix.mulVec_mulVec]
      change (D.mulVec α) i = _
      fin_cases i <;> simp [D, Matrix.mulVec_diagonal, inv_mul_cancel₀ (hα_ne _)]
  · intro M₁ M₂ _ hM₂ hsc
    let N : Matrix (Fin 3) (Fin 3) k := M₁ * M₂⁻¹
    have hN_sc : ∀ i : Fin 4, ∃ c : k, c ≠ 0 ∧ N.mulVec (M₂.mulVec (p i)) = c • M₂.mulVec (p i) := by
      intro i
      obtain ⟨c, hc, hci⟩ := hsc i
      refine ⟨c, hc, ?_⟩
      rw [show N.mulVec (M₂.mulVec (p i)) = M₁.mulVec (p i) by
        dsimp only [N]; rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul M₂ hM₂, mul_one]]
      exact hci
    have hq_li : ∀ i : Fin 4, LinearIndependent k (fun j : Fin 3 => M₂.mulVec (p (i.succAbove j))) := by
      intro i
      refine LinearIndependent.of_comp M₂⁻¹.mulVecLin ?_
      have heq : (M₂⁻¹.mulVecLin ∘ fun j : Fin 3 => M₂.mulVec (p (i.succAbove j))) =
          fun j : Fin 3 => p (i.succAbove j) := by
        funext j; dsimp [Function.comp]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₂ hM₂, Matrix.one_mulVec]
      rw [heq]; exact hgp i
    let Q : Matrix (Fin 3) (Fin 3) k := M₂ * A
    have hQ_det : IsUnit Q.det := by rw [Matrix.det_mul]; exact hM₂.mul hA_det
    let d : Fin 4 → k := fun i => (hsc i).choose
    have hd : ∀ i : Fin 4, d i ≠ 0 ∧ M₁.mulVec (p i) = d i • M₂.mulVec (p i) :=
      fun i => (hsc i).choose_spec
    have hNQ : N * Q = Q * Matrix.diagonal (fun j : Fin 3 => d j.castSucc) := by
      apply Matrix.ext; intro i j
      have hcol : N.mulVec (M₂.mulVec (p j.castSucc)) = d j.castSucc • M₂.mulVec (p j.castSucc) := by
        dsimp only [N]; rw [Matrix.mulVec_mulVec, mul_assoc,
          Matrix.nonsing_inv_mul M₂ hM₂, mul_one]; exact (hd j.castSucc).2
      have := congrFun hcol i
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hl : ∑ k_1 : Fin 3, N i k_1 * Q k_1 j = (N.mulVec (M₂.mulVec (p j.castSucc))) i := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl; intro x _; dsimp only [Q]; rw [Matrix.mul_apply]
      rw [hl, this, Pi.smul_apply, smul_eq_mul, mul_comm]
      simp only [Matrix.mulVec, dotProduct]
      dsimp only [Q]; rw [Matrix.mul_apply]
    have hp3_eq : p 3 = ∑ r : Fin 3, α r • p r.castSucc := by
      have h1 : A.mulVec α = p 3 := by
        dsimp only [α]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
      funext i
      have := congrFun h1 i
      simpa [Matrix.mulVec, dotProduct, A, mul_comm] using this.symm
    have hdeq : ∀ j : Fin 3, d j.castSucc = d 3 := by
      have hsum1 : ∑ r : Fin 3, (d r.castSucc * α r) • p r.castSucc =
          ∑ r : Fin 3, (d 3 * α r) • p r.castSucc := by
        have hl : M₁.mulVec (p 3) = ∑ r : Fin 3, (d r.castSucc * α r) • M₂.mulVec (p r.castSucc) := by
          rw [hp3_eq, Matrix.mulVec_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Matrix.mulVec_smul, (hd r.castSucc).2, smul_smul, mul_comm]
        have hr : M₁.mulVec (p 3) = ∑ r : Fin 3, (d 3 * α r) • M₂.mulVec (p r.castSucc) := by
          rw [(hd 3).2, hp3_eq, Matrix.mulVec_sum, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Matrix.mulVec_smul, smul_smul]
        have hM2_eq := congrArg M₂⁻¹.mulVec (hl.symm.trans hr)
        rw [Matrix.mulVec_sum, Matrix.mulVec_sum] at hM2_eq
        simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₂ hM₂,
          Matrix.one_mulVec] using hM2_eq
      have hsub : ∑ r : Fin 3, (d r.castSucc * α r - d 3 * α r) • p r.castSucc = 0 := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hsum1
        convert hsum1 using 2; rw [sub_smul]
      have hcoeff := Fintype.linearIndependent_iff.mp hli3 (fun r => d r.castSucc * α r - d 3 * α r) hsub
      intro j
      have := hcoeff j
      exact mul_right_cancel₀ (hα_ne j) (sub_eq_zero.mp this)
    have hN_eq : N = d 3 • 1 := by
      have h1 : Q * Matrix.diagonal (fun j : Fin 3 => d j.castSucc) = Q * (d 3 • 1) := by
        congr 1; ext i j
        simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hdeq]
        split_ifs <;> ring
      rw [h1, Matrix.mul_smul, Matrix.mul_one] at hNQ
      have h2 := congrArg (fun X => X * Q⁻¹) hNQ
      simpa [mul_assoc, Matrix.mul_nonsing_inv Q hQ_det, Matrix.smul_mul] using h2
    refine ⟨d 3, (hd 3).1, ?_⟩
    have h1 := congrArg (fun X => X * M₂) hN_eq
    simpa [N, mul_assoc, Matrix.nonsing_inv_mul M₂ hM₂, Matrix.smul_mul] using h1

end OMA.P_mo_349582

open OMA.P_mo_349582 OMA.S_mo_349582 in
theorem OMA.solution : type_of% @OMA.S_mo_349582.main := by
  intro k _ _
  refine ⟨⟨card_quarticExp, ?_, ?_, ?_, ?_⟩, ?_, ?_, pgl3_four_points, ?_, ?_⟩
  · rw [Module.finrank_pi, card_quarticExp]
  · let S : Finset QuarticExp := {⟨![4, 0, 0], by decide⟩, ⟨![3, 1, 0], by decide⟩, ⟨![2, 2, 0], by decide⟩}
    have hcard : S.card = 3 := by decide
    let e : flexSubspace k ≃ₗ[k] subAvoid k S :=
      { toFun := fun ⟨f, hf⟩ => ⟨f, fun x hx => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> [exact hf.1; exact hf.2.1; exact hf.2.2]⟩
        invFun := fun ⟨f, hf⟩ => ⟨f, ⟨hf _ (by simp [S]), hf _ (by simp [S]), hf _ (by simp [S])⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_sub_avoid S, hcard]
  · let S : Finset QuarticExp :=
      {⟨![4, 0, 0], by decide⟩, ⟨![3, 1, 0], by decide⟩, ⟨![2, 2, 0], by decide⟩, ⟨![1, 3, 0], by decide⟩}
    have hcard : S.card = 4 := by decide
    let e : hyperflexSubspace k ≃ₗ[k] subAvoid k S :=
      { toFun := fun ⟨f, hf⟩ => ⟨f, fun x hx => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            [exact hf.1; exact hf.2.1; exact hf.2.2.1; exact hf.2.2.2]⟩
        invFun := fun ⟨f, hf⟩ => ⟨f, ⟨hf _ (by simp [S]), hf _ (by simp [S]),
          hf _ (by simp [S]), hf _ (by simp [S])⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_sub_avoid S, hcard]
  · let S : Finset QuarticExp :=
      {⟨![4, 0, 0], by decide⟩, ⟨![3, 1, 0], by decide⟩, ⟨![1, 3, 0], by decide⟩, ⟨![0, 4, 0], by decide⟩}
    have hcard : S.card = 4 := by decide
    let e : bitangentSubspace k ≃ₗ[k] subAvoid k S :=
      { toFun := fun ⟨f, hf⟩ => ⟨f, fun x hx => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;>
            [exact hf.1; exact hf.2.1; exact hf.2.2.1; exact hf.2.2.2]⟩
        invFun := fun ⟨f, hf⟩ => ⟨f, ⟨hf _ (by simp [S]), hf _ (by simp [S]),
          hf _ (by simp [S]), hf _ (by simp [S])⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_sub_avoid S, hcard]
  · intro f
    constructor
    · intro h
      have hz : ∀ t : k, f ⟨![4, 0, 0], by decide⟩ + f ⟨![3, 1, 0], by decide⟩ * t +
          f ⟨![2, 2, 0], by decide⟩ * t ^ 2 + f ⟨![1, 3, 0], by decide⟩ * t ^ 3 = 0 := fun t => by
        have ht := h t; rw [restrictZ0_eq] at ht; linear_combination ht
      exact poly4_zero_coeffs hz
    · rintro ⟨h4, h3, h2, h1⟩ t
      rw [restrictZ0_eq, h4, h3, h2, h1]; ring
  · intro f
    constructor
    · intro h
      have h0 := h 0; rw [restrictZ0_eq] at h0
      have hc4 : f ⟨![4, 0, 0], by decide⟩ = 0 := by linear_combination h0
      have hnz : ∀ t : k, t ≠ 0 → f ⟨![3, 1, 0], by decide⟩ +
          f ⟨![1, 3, 0], by decide⟩ * t ^ 2 + f ⟨![0, 4, 0], by decide⟩ * t ^ 3 = 0 := fun t ht => by
        have := h t; rw [restrictZ0_eq, hc4] at this
        exact mul_left_cancel₀ ht (by linear_combination this)
      have h1 := hnz 1 one_ne_zero
      have hm1 := hnz (-1) (by norm_num)
      have h2 := hnz 2 (by norm_num)
      have hm2 := hnz (-2) (by norm_num)
      have hc0 : f ⟨![0, 4, 0], by decide⟩ = 0 := by
        have : 12 * f ⟨![0, 4, 0], by decide⟩ = 0 := by
          linear_combination h2 - hm2 - 2 * (h1 - hm1)
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hc1 : f ⟨![1, 3, 0], by decide⟩ = 0 := by
        have : 6 * f ⟨![1, 3, 0], by decide⟩ = 0 := by
          linear_combination h2 + hm2 - (h1 + hm1)
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hc3 : f ⟨![3, 1, 0], by decide⟩ = 0 := by
        rw [hc0, hc1] at h1; linear_combination h1
      exact ⟨hc4, hc3, hc1, hc0⟩
    · rintro ⟨h4, h3, h1, h0⟩ t
      rw [restrictZ0_eq, h4, h3, h1, h0]; ring
  · intro σ
    constructor
    · funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h1 : ∑ j : Fin 3, (if i = σ j then (1 : k) else 0) * (![1, 1, 1] : Fin 3 → k) j =
          ∑ j : Fin 3, if i = σ j then (1 : k) else 0 :=
        Finset.sum_congr rfl fun j _ => by
          fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
      rw [h1, Finset.sum_eq_single (σ.symm i)]
      · fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
      · intro j _ hne; simp [show i ≠ σ j from fun h => hne (by rw [h]; simp)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro f x
      unfold evalQuartic permAct
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let g : QuarticExp ≃ QuarticExp :=
        { toFun := fun e => ⟨e.1 ∘ σ.symm, by
            have h := Equiv.sum_comp σ.symm (fun i => (e.1 i).1)
            rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
            simpa [Function.comp] using h.trans e.2⟩
          invFun := fun e => ⟨e.1 ∘ σ, by
            have h := Equiv.sum_comp σ (fun i => (e.1 i).1)
            rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
            simpa [Function.comp] using h.trans e.2⟩
          left_inv := fun e => Subtype.ext (funext fun i => by simp [Function.comp])
          right_inv := fun e => Subtype.ext (funext fun i => by simp [Function.comp]) }
      rw [← Equiv.sum_comp g]
      apply Finset.sum_congr rfl; intro e _
      have heq : (∏ i : Fin 3, x i ^ ((g e).1 i).1) = ∏ i : Fin 3, x (σ i) ^ (e.1 i).1 := by
        rw [← Equiv.prod_comp σ]
        apply Finset.prod_congr rfl; intro i _; simp [g, Function.comp]
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at heq
      have hf : f ⟨(g e).1 ∘ σ, by
          have h := Equiv.sum_comp σ (fun i => ((g e).1 i).1)
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
          simpa [Function.comp] using h.trans (g e).2⟩ = f e :=
        congrArg f (Subtype.ext (funext fun i => by simp [g, Function.comp]))
      rw [hf]
      exact congrArg (f e * ·) heq
  · intro x y z
    refine ⟨fun hxyz a ha hlin => ?_, fun t => by ring⟩
    have hy : y = a * x := by linear_combination y * ha - a * hlin
    have hz4 : z ^ 4 = 0 := by rw [hy] at hxyz; linear_combination hxyz - x ^ 4 * ha
    exact ⟨eq_zero_of_pow_eq_zero hz4, hy⟩
