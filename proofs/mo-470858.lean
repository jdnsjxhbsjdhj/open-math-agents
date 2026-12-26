import OMAStatements.S_mo_470858
import Mathlib

open OMA.S_mo_470858

theorem OMA.solution : type_of% @OMA.S_mo_470858.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ I J d
    have hpow : (I * J) ^ d = I ^ d * J ^ d := mul_pow I J d
    have hle1 : reesSubalgebra R (I * J) ≤ reesSubalgebra R I := fun p hp k => by
      have hk : p.coeff k ∈ I ^ k * J ^ k := by rw [← mul_pow]; exact hp k
      exact (Ideal.mul_le_left : I ^ k * J ^ k ≤ I ^ k) hk
    have hle2 : reesSubalgebra R (I * J) ≤ reesSubalgebra R J := fun p hp k => by
      have hk : p.coeff k ∈ I ^ k * J ^ k := by rw [← mul_pow]; exact hp k
      exact (Ideal.mul_le_right : I ^ k * J ^ k ≤ J ^ k) hk
    exact ⟨hpow, hle1, hle2⟩
  · intro k _ d
    let inc : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d ⊕ Fin d) k :=
      MvPolynomial.aeval (fun i => MvPolynomial.X (Sum.inl i))
    have hmod : ∀ p : MvPolynomial (Fin d ⊕ Fin d) k,
        p - inc (diagEval k d p) ∈ diagIdeal k d := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => simp [inc, diagEval]
      | add p q ihp ihq =>
        have heq : p + q - inc (diagEval k d (p + q)) =
            (p - inc (diagEval k d p)) + (q - inc (diagEval k d q)) := by
          simp only [map_add]; ring
        rw [heq]
        exact (diagIdeal k d).add_mem ihp ihq
      | mul_X p s ihp =>
        cases s with
        | inl i =>
          have heq : p * MvPolynomial.X (Sum.inl i) -
              inc (diagEval k d (p * MvPolynomial.X (Sum.inl i))) =
              (p - inc (diagEval k d p)) * MvPolynomial.X (Sum.inl i) := by
            simp only [map_mul, inc, diagEval, MvPolynomial.aeval_X, Sum.elim_inl]; ring
          rw [heq]
          exact Ideal.mul_mem_right _ _ ihp
        | inr i =>
          have hdiff : MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i) ∈ diagIdeal k d := by
            have hgen : MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i) ∈ diagIdeal k d :=
              Ideal.subset_span ⟨i, rfl⟩
            have hneg := (diagIdeal k d).neg_mem hgen
            simpa [neg_sub] using hneg
          have heq : p * MvPolynomial.X (Sum.inr i) -
              inc (diagEval k d (p * MvPolynomial.X (Sum.inr i))) =
              (p - inc (diagEval k d p)) * MvPolynomial.X (Sum.inl i) +
                p * (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i)) := by
            simp only [map_mul, inc, diagEval, MvPolynomial.aeval_X, Sum.elim_inr]; ring
          rw [heq]
          exact (diagIdeal k d).add_mem
            (Ideal.mul_mem_right _ _ ihp)
            (Ideal.mul_mem_left _ _ hdiff)
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simp [diagEval, RingHom.mem_ker]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have h0 : diagEval k d p = 0 := hp
      have h := hmod p
      rw [h0, map_zero, sub_zero] at h
      exact h
  · intro n
    let s01 : Finset (Finset (Fin n)) :=
      insert ∅ (Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))))
    have hnot : (∅ : Finset (Fin n)) ∉ Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
      simp [Finset.singleton_ne_empty]
    have hs01_card : s01.card = n + 1 := by
      dsimp only [s01]
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
        Finset.card_fin]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => 2 ≤ S.card) =
        Finset.univ \ s01 := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        s01, Finset.mem_insert, Finset.mem_image, not_or, not_exists]
      constructor
      · intro h2
        refine ⟨by intro h; subst h; simp at h2, ?_⟩
        intro i hi; subst hi; simp at h2
      · rintro ⟨hne0, hne1⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
        by_contra hlt
        have hc1 : S.card = 1 := by omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
        exact hne1 i hi.symm
    have htot : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    unfold diagCount
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, htot, hs01_card]
    have hle : n + 1 ≤ 2 ^ n := by
      rw [← htot, ← hs01_card]
      exact Finset.card_le_card (Finset.subset_univ s01)
    omega
  · decide
  · intro R _ x₀ x₁ y₀ y₁; ring
