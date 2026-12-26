import OMAStatements.S_mo_130371
import Mathlib

open OMA.S_mo_130371

private lemma regNilp_pow_apply {k : Type*} [CommRing k] (n r : ℕ) (i j : Fin n) :
    (regNilp k n ^ r) i j = if i.1 + r = j.1 then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
      simp [h, hne]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hlt : i.1 + r < n
    · let m : Fin n := ⟨i.1 + r, hlt⟩
      rw [Finset.sum_eq_single m]
      · rw [ih i m]
        have hm : i.1 + r = m.1 := rfl
        simp only [hm, ↓reduceIte, one_mul, regNilp, Matrix.of_apply]
        have hiff : m.1 + 1 = j.1 ↔ i.1 + (r + 1) = j.1 := by dsimp [m]; omega
        simp [hiff]
      · intro l _ hlm
        rw [ih i l]
        have hne : i.1 + r ≠ l.1 := fun heq => hlm (Fin.ext heq.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ m) hnot
    · have hzero : ∀ l : Fin n, (regNilp k n ^ r) i l = 0 := by
        intro l; rw [ih i l]; have := l.2; simp [show i.1 + r ≠ l.1 by omega]
      have hne : i.1 + (r + 1) ≠ j.1 := by have := j.2; omega
      simp [hzero, hne]

theorem OMA.solution : type_of% @OMA.S_mo_130371.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ n
    have hnil : regNilp k n ^ n = 0 := by
      ext i j; rw [regNilp_pow_apply]; have := j.2; simp [show i.1 + n ≠ j.1 by omega]
    have hne : 1 ≤ n → regNilp k n ^ (n - 1) ≠ 0 := by
      intro hn h0
      have h := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      rw [regNilp_pow_apply] at h
      simp at h
    have hker : 1 ≤ n → Module.finrank k (LinearMap.ker (regNilp k n).mulVecLin) = 1 := by
      intro hn
      let e0 : Fin n → k := fun i => if i.1 = 0 then 1 else 0
      have hmem : ∀ v : Fin n → k, v ∈ LinearMap.ker (regNilp k n).mulVecLin ↔
          ∃ c : k, v = c • e0 := by
        intro v
        constructor
        · intro hv
          rw [LinearMap.mem_ker] at hv
          refine ⟨v ⟨0, by omega⟩, ?_⟩
          funext i
          by_cases hi : i.1 = 0
          · have hEq : i = ⟨0, by omega⟩ := Fin.ext hi
            rw [hEq]; simp [e0]
          · have hprev : i.1 - 1 < n := by have := i.2; omega
            have hrow := congrFun hv ⟨i.1 - 1, hprev⟩
            change ∑ j : Fin n, (regNilp k n) ⟨i.1 - 1, hprev⟩ j * v j = 0 at hrow
            rw [Finset.sum_eq_single i] at hrow
            · simp only [regNilp, Matrix.of_apply, show i.1 - 1 + 1 = i.1 by omega,
                ↓reduceIte, one_mul] at hrow
              simp [e0, hi, hrow]
            · intro j _ hji
              simp only [regNilp, Matrix.of_apply]
              have : i.1 - 1 + 1 ≠ j.1 := fun heq => hji (Fin.ext (by omega))
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
        · rintro ⟨c, rfl⟩
          rw [LinearMap.mem_ker]
          funext i
          change ∑ j : Fin n, (regNilp k n) i j * (c * e0 j) = 0
          apply Finset.sum_eq_zero; intro j _
          simp only [regNilp, Matrix.of_apply, e0]
          by_cases h1 : i.1 + 1 = j.1
          · simp [h1, show j.1 ≠ 0 by omega]
          · simp [h1]
      let e : LinearMap.ker (regNilp k n).mulVecLin ≃ₗ[k] k :=
        { toFun := fun x => x.1 ⟨0, by omega⟩
          invFun := fun c => ⟨c • e0, (hmem _).mpr ⟨c, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun x => by
            apply Subtype.ext
            obtain ⟨c, hc⟩ := (hmem x.1).mp x.2
            have hc0 : x.1 ⟨0, by omega⟩ = c := by rw [hc]; simp [e0]
            change x.1 ⟨0, by omega⟩ • e0 = x.1
            rw [hc0]; exact hc.symm
          right_inv := fun c => by simp [e0] }
      exact e.finrank_eq.trans (Module.finrank_self k)
    exact ⟨hnil, hne, hker⟩
  · intro _ _ _; exact le_top
  · intro k _ v hv
    have hNv : (regNilp k 3).mulVec v = ![v 1, v 2, 0] := by
      funext i; fin_cases i <;> simp [regNilp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    let w : Fin 3 → k := (regNilp k 3).mulVec v
    have hli : LinearIndependent k ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, hNv] at h0 h1 h2
      rcases hv with hv1 | hv2
      · by_cases hv2' : v 2 = 0
        · rw [hv2', mul_zero, zero_add] at h2
          have hc0 : c 0 = 0 := by
            have : c 0 * v 1 + c 1 * 0 = 0 := by simpa [hv2'] using h1
            exact (mul_eq_zero.mp (by simpa using this)).resolve_right hv1
          have hc1 : c 1 = 0 := by
            rw [hc0, zero_mul, zero_add] at h0
            exact (mul_eq_zero.mp h0).resolve_right hv1
          intro i; fin_cases i <;> assumption
        · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa using h2)).resolve_right hv2'
          have hc1 : c 1 = 0 := by
            rw [hc0, zero_mul, zero_add] at h1
            exact (mul_eq_zero.mp h1).resolve_right hv2'
          intro i; fin_cases i <;> assumption
      · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa using h2)).resolve_right hv2
        have hc1 : c 1 = 0 := by
          rw [hc0, zero_mul, zero_add] at h1
          exact (mul_eq_zero.mp h1).resolve_right hv2
        intro i; fin_cases i <;> assumption
    let S : Submodule k (Fin 3 → k) := Submodule.span k (Set.range ![v, w])
    have hdimS : Module.finrank k S = 2 := by
      have := finrank_span_eq_card hli
      simpa [S] using this
    have hpetS : IsPet3 (regNilp k 3) v S :=
      ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩, hdimS⟩
    refine ⟨S, hpetS, ?_⟩
    rintro F₂ ⟨hvF, hwF, hdimF⟩
    have hle : S ≤ F₂ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdimS.trans hdimF.symm)).symm
  · intro k _ F₂ hdim
    have hN0 : (regNilp k 3).mulVec ![1, 0, 0] = 0 := by
      funext i; fin_cases i <;> simp [regNilp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    constructor
    · intro hmem; exact ⟨hmem, by rw [hN0]; exact F₂.zero_mem, hdim⟩
    · intro hp; exact hp.1
  · intro dimX
    unfold IsSemismall IsSmall
    exact ⟨by omega, fun h => by omega, by omega, by omega⟩
  · intro n hn
    have hdiv1 : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) := by
      rcases Int.even_or_odd (n : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * ((n : ℤ) - 1), by rw [ht]; ring⟩
      · exact ⟨(n : ℤ) * t, by rw [ht]; ring⟩
    have hdiv2 : (2 : ℤ) ∣ ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
      rcases Int.even_or_odd ((n : ℤ) - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * ((n : ℤ) - 2), by rw [ht]; ring⟩
      · have hn2 : (n : ℤ) - 2 = 2 * t := by omega
        exact ⟨((n : ℤ) - 1) * t, by rw [hn2]; ring⟩
    obtain ⟨q1, hq1⟩ := hdiv1
    obtain ⟨q2, hq2⟩ := hdiv2
    rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]
    nlinarith
