import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2

/-! Counting independent representatives by successive row replacements. -/

open scoped BigOperators Classical
open Finset

private lemma average_update {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    (i : I) (f : (I → D) → ℕ) :
    ∑ t : I → D, ∑ b : D, f (Function.update t i b) =
      (∑ t : I → D, f t) * Fintype.card D := by
  classical
  let e : ((I → D) × D) ≃ ((I → D) × D) :=
    { toFun := fun x => (Function.update x.1 i x.2, x.1 i)
      invFun := fun x => (Function.update x.1 i x.2, x.1 i)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp }
  have h := e.sum_comp (fun x => f x.1)
  simpa [Fintype.sum_prod_type, e, Finset.sum_mul, Nat.mul_comm] using h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2.H2 := by
  classical
  intro I α β _ _ _ B a v ρ _ hbad
  let T (w : I → ℝ) := B.filter (fun b => ∀ p, a b p → ∑ j, w j * v p j = 0)
  let S := B.powerset.filter (fun t => ∃ w ≠ (0 : I → ℝ), t = T w)
  have mem (w : I → ℝ) (hw : w ≠ 0) : T w ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), w, hw, rfl⟩
  obtain ⟨t, ht, hm⟩ := S.exists_max_image Finset.card ⟨_, mem 1 one_ne_zero⟩
  obtain ⟨w, hw, rfl⟩ := (mem_filter.mp ht).2
  refine ⟨w, hw, ?_⟩
  let C := (T w).card
  by_cases hB : B.card = 0
  · simp [hB]
  let G (s : Finset I) (t : I → ↥B) := ∃ M : Matrix I I ℝ, M.det ≠ 0 ∧
    ∀ i ∈ s, ∃ p, a (t i).val p ∧ M i = v p
  let f (s : Finset I) (t : I → ↥B) : ℕ := if G s t then 0 else 1
  have bound (s : Finset I) :
      (∑ t, f s t) * B.card ≤ s.card * C * Fintype.card (I → ↥B) := by
    induction s using Finset.induction_on with
    | empty =>
      have h (t : I → ↥B) : G ∅ t := ⟨1, by simp, by simp⟩
      simp [f, h]
    | @insert i s hi ih =>
      have fiber (t : I → ↥B) :
          ∑ b : ↥B, f (insert i s) (Function.update t i b) ≤ f s t * B.card + C := by
        by_cases hg : G s t
        · obtain ⟨M, hM, hr⟩ := hg
          let u := M.transpose.adjugate i
          have det (r : I → ℝ) : (M.updateRow i r).det = ∑ j, u j * r j := by
            rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
            rfl
          have hu : u ≠ 0 := by
            intro h
            exact hM (by simpa [h] using det (M i))
          have hf (b : ↥B) : f (insert i s) (Function.update t i b) ≤
              if b.val ∈ T u then 1 else 0 := by
            split_ifs with hb
            · unfold f
              split <;> omega
            · simp only [T, mem_filter, b.property, true_and] at hb
              push Not at hb
              obtain ⟨p, hp, hd⟩ := hb
              have he : G (insert i s) (Function.update t i b) := by
                refine ⟨M.updateRow i (v p), by rwa [det], ?_⟩
                intro j hj
                rcases mem_insert.mp hj with rfl | hj
                · exact ⟨p, by simpa using hp, by simp⟩
                · have hji : j ≠ i := by grind
                  simpa only [Matrix.updateRow_ne hji, Function.update_of_ne hji] using hr j hj
              simp [f, he]
          refine (sum_le_sum fun b _ => hf b).trans ?_
          rw [sum_boole]
          exact (card_le_card_of_injOn Subtype.val
            (fun b hb => (mem_filter.mp hb).2) Subtype.val_injective.injOn).trans
            ((hm _ (mem u hu)).trans (Nat.le_add_left ..))
        · have h (b : ↥B) : f (insert i s) (Function.update t i b) ≤ 1 := by
            unfold f
            split <;> omega
          exact (sum_le_sum fun b _ => h b).trans (by simp [f, hg])
      have H := sum_le_sum (s := univ) fun t _ => fiber t
      rw [average_update] at H
      simp only [Fintype.card_coe, sum_add_distrib, ← sum_mul, sum_const, card_univ,
        nsmul_eq_mul] at H
      rw [card_insert_of_notMem hi]
      nlinarith only [H, ih]
  have compare : (univ.filter (fun t : I → ↥B => ∀ p : I → β,
      (∀ i, a (t i).val (p i)) → ¬ LinearIndependent ℝ (fun i => v (p i)))).card ≤
      ∑ t, f univ t := by
    rw [card_filter]
    apply sum_le_sum
    intro t _
    unfold f
    split_ifs with ht hg hg
    · obtain ⟨M, hM, hr⟩ := hg
      choose p hp he using fun i => hr i (mem_univ i)
      have h : LinearIndependent ℝ (fun i => M i) :=
        Matrix.linearIndependent_rows_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hM))
      exact (ht p hp (by simpa only [he] using h)).elim
    all_goals omega
  have H := (Nat.mul_le_mul_right B.card compare).trans (bound univ)
  simp only [card_univ, Fintype.card_fun, Fintype.card_coe] at H
  have R := (Nat.cast_le (α := ℝ)).mpr H
  push_cast at R
  have hp : (0 : ℝ) < B.card := by positivity
  have hd : (0 : ℝ) < Fintype.card I := by positivity
  change ρ / _ * _ ≤ (C : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  apply le_of_mul_le_mul_right (a := (B.card : ℝ) ^ Fintype.card I) _ (by positivity)
  nlinarith only [R, mul_le_mul_of_nonneg_right hbad hp.le]
