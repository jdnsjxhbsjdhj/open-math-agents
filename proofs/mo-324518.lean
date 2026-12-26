import OMAStatements.S_mo_324518

/-!
# Handle slides cancel the algebra of a simply connected h-cobordism

Source: https://mathoverflow.net/questions/324518
Credit: @Kay0k1
-/

open OMA.S_mo_324518
open Matrix

namespace HandleProof

variable {n : ℕ}

def Reach (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ L : List (TransvectionStruct (Fin n) ℤ), (L.map TransvectionStruct.toMatrix).prod * A = B

lemma Reach.refl (A : Matrix (Fin n) (Fin n) ℤ) : Reach A A := ⟨[], by simp⟩

lemma Reach.trans {A B C : Matrix (Fin n) (Fin n) ℤ} (h : Reach A B) (h' : Reach B C) :
    Reach A C := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨L', hL'⟩ := h'
  exact ⟨L' ++ L, by rw [List.map_append, List.prod_append, Matrix.mul_assoc, hL, hL']⟩

lemma Reach.slide {i j : Fin n} (h : i ≠ j) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Reach A (transvection i j c * A) :=
  ⟨[⟨i, j, h, c⟩], by simp [TransvectionStruct.toMatrix_mk]⟩

lemma Reach.det {A B : Matrix (Fin n) (Fin n) ℤ} (h : Reach A B) : B.det = A.det := by
  obtain ⟨L, rfl⟩ := h
  rw [det_mul, TransvectionStruct.det_toMatrix_prod, one_mul]

/-- The first `k` columns are done. -/
def Inv (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ j : Fin n, j.val < k → ∃ u : ℤˣ, ∀ i, A i j = if i = j then (u : ℤ) else 0

lemma Inv.slide {k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : Inv k A) (i : Fin n) {j : Fin n}
    (hj : k ≤ j.val) (c : ℤ) : Inv k (transvection i j c * A) := by
  intro b hb
  obtain ⟨u, hu⟩ := h b hb
  refine ⟨u, fun a => ?_⟩
  have h0 : A j b = 0 := by
    rw [hu j, if_neg]
    rintro rfl
    omega
  by_cases ha : a = i
  · subst ha
    rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hu]
  · rw [transvection_mul_apply_of_ne _ _ _ _ ha, hu]

lemma euclid {k : ℕ} (hk : k < n) : ∀ (m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), Inv k A →
    (∑ i : Fin n, if k ≤ i.val then (A i ⟨k, hk⟩).natAbs else 0) = m →
    ∃ B, Reach A B ∧ Inv k B ∧
      ∃ i : Fin n, k ≤ i.val ∧ ∀ a : Fin n, k ≤ a.val → a ≠ i → B a ⟨k, hk⟩ = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hA hm
    by_cases hex : ∃ i j : Fin n, i ≠ j ∧ k ≤ i.val ∧ k ≤ j.val ∧ A i ⟨k, hk⟩ ≠ 0 ∧
        (A i ⟨k, hk⟩).natAbs ≤ (A j ⟨k, hk⟩).natAbs
    · obtain ⟨i, j, hij, hi, hj, hi0, hle⟩ := hex
      set c : ℤ := -(A j ⟨k, hk⟩ / A i ⟨k, hk⟩) with hc
      have hnew : (transvection j i c * A) j ⟨k, hk⟩ = A j ⟨k, hk⟩ % A i ⟨k, hk⟩ := by
        rw [transvection_mul_apply_same, hc, Int.emod_def]; ring
      have hlt : ((transvection j i c * A) j ⟨k, hk⟩).natAbs < (A j ⟨k, hk⟩).natAbs := by
        rw [hnew]
        have h1 := Int.emod_nonneg (A j ⟨k, hk⟩) hi0
        have h2 := Int.emod_lt_abs (A j ⟨k, hk⟩) hi0
        rw [Int.abs_eq_natAbs] at h2
        omega
      obtain ⟨B, hB, hrest⟩ := ih _ (by
        rw [← hm]
        refine Finset.sum_lt_sum (fun a _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · by_cases ha : a = j
          · subst ha
            rw [if_pos hj, if_pos hj]; exact hlt.le
          · rw [transvection_mul_apply_of_ne _ _ _ _ ha]
        · rw [if_pos hj, if_pos hj]; exact hlt) (transvection j i c * A) (hA.slide j hi c) rfl
      exact ⟨B, (Reach.slide hij.symm c A).trans hB, hrest⟩
    · push_neg at hex
      refine ⟨A, Reach.refl A, hA, ?_⟩
      by_cases h0 : ∃ i : Fin n, k ≤ i.val ∧ A i ⟨k, hk⟩ ≠ 0
      · obtain ⟨i, hi, hi0⟩ := h0
        refine ⟨i, hi, fun a ha hai => ?_⟩
        by_contra hne
        have h1 := hex i a hai.symm hi ha hi0
        have h2 := hex a i hai ha hi hne
        omega
      · push_neg at h0
        exact ⟨⟨k, hk⟩, le_rfl, fun a ha _ => h0 a ha⟩

lemma pivot_unit {k : ℕ} (hk : k < n) {B : Matrix (Fin n) (Fin n) ℤ} (hB : Inv k B)
    (hdet : IsUnit B.det) {i : Fin n}
    (hi : ∀ a : Fin n, k ≤ a.val → a ≠ i → B a ⟨k, hk⟩ = 0) : IsUnit (B i ⟨k, hk⟩) := by
  have h1 : B⁻¹ * B = 1 := nonsing_inv_mul B hdet
  have h2 : ∀ a : Fin n, a.val < k → B⁻¹ ⟨k, hk⟩ a = 0 := by
    intro a ha
    obtain ⟨u, hu⟩ := hB a ha
    have h3 := congrFun (congrFun h1 ⟨k, hk⟩) a
    rw [mul_apply, one_apply_ne (by rintro rfl; simp at ha)] at h3
    simp only [hu, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    exact (mul_eq_zero.1 h3).resolve_right u.ne_zero
  have h4 := congrFun (congrFun h1 ⟨k, hk⟩) ⟨k, hk⟩
  rw [mul_apply, one_apply_eq, Finset.sum_eq_single i] at h4
  · exact IsUnit.of_mul_eq_one_right _ h4
  · intro a _ hai
    by_cases ha : k ≤ a.val
    · rw [hi a ha hai, mul_zero]
    · rw [h2 a (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma clear {k : ℕ} (hk : k < n) {C : Matrix (Fin n) (Fin n) ℤ} (hC : Inv k C) {u : ℤˣ}
    (hu : C ⟨k, hk⟩ ⟨k, hk⟩ = u) (s : Finset (Fin n)) : (⟨k, hk⟩ : Fin n) ∉ s →
    ∃ D, Reach C D ∧ Inv k D ∧ D ⟨k, hk⟩ ⟨k, hk⟩ = u ∧ ∀ a ∈ s, D a ⟨k, hk⟩ = 0 := by
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨C, Reach.refl C, hC, hu, by simp⟩
  | insert b s hb ih =>
    intro hks
    rw [Finset.mem_insert, not_or] at hks
    obtain ⟨D, hD, hDi, hDu, hDs⟩ := ih hks.2
    set c : ℤ := -(D b ⟨k, hk⟩ * ((u⁻¹ : ℤˣ) : ℤ)) with hc
    refine ⟨transvection b ⟨k, hk⟩ c * D, hD.trans (Reach.slide (Ne.symm hks.1) c D),
      hDi.slide b le_rfl c, ?_, ?_⟩
    · rw [transvection_mul_apply_of_ne _ _ _ _ hks.1, hDu]
    · intro a ha
      by_cases hab : a = b
      · subst hab
        rw [transvection_mul_apply_same, hDu, hc, neg_mul, mul_assoc, Units.inv_mul, mul_one,
          add_neg_cancel]
      · rw [transvection_mul_apply_of_ne _ _ _ _ hab]
        exact hDs a ((Finset.mem_insert.1 ha).resolve_left hab)

lemma column {k : ℕ} (hk : k < n) {A : Matrix (Fin n) (Fin n) ℤ} (hA : Inv k A)
    (hdet : IsUnit A.det) : ∃ D, Reach A D ∧ Inv (k + 1) D := by
  obtain ⟨B, hAB, hB, i, hik, hi⟩ := euclid hk _ A hA rfl
  obtain ⟨u, hu⟩ := pivot_unit hk hB (by rw [hAB.det]; exact hdet) hi
  obtain ⟨C, hBC, hC, hCu⟩ : ∃ C, Reach B C ∧ Inv k C ∧ C ⟨k, hk⟩ ⟨k, hk⟩ = u := by
    by_cases h : i = ⟨k, hk⟩
    · subst h
      exact ⟨B, Reach.refl B, hB, hu.symm⟩
    · refine ⟨transvection ⟨k, hk⟩ i 1 * B, Reach.slide (Ne.symm h) 1 B, hB.slide _ hik 1, ?_⟩
      rw [transvection_mul_apply_same, hi _ le_rfl (Ne.symm h), hu]; ring
  obtain ⟨D, hCD, hD, hDu, hDs⟩ := clear hk hC hCu (Finset.univ.erase ⟨k, hk⟩) (by simp)
  refine ⟨D, (hAB.trans hBC).trans hCD, fun j hj => ?_⟩
  by_cases hjk : j.val < k
  · exact hD j hjk
  · obtain rfl : j = ⟨k, hk⟩ := Fin.ext (by simp only; omega)
    refine ⟨u, fun a => ?_⟩
    by_cases ha : a = ⟨k, hk⟩
    · rw [if_pos ha, ha, hDu]
    · rw [if_neg ha]
      exact hDs a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩)

lemma all {A : Matrix (Fin n) (Fin n) ℤ} (hdet : IsUnit A.det) :
    ∀ k ≤ n, ∃ D, Reach A D ∧ Inv k D := by
  intro k
  induction k with
  | zero => intro _; exact ⟨A, Reach.refl A, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨D, hD, hDi⟩ := ih (by omega)
    obtain ⟨E, hE, hEi⟩ := column (by omega) hDi (by rw [hD.det]; exact hdet)
    exact ⟨E, hD.trans hE, hEi⟩

end HandleProof

open HandleProof in
theorem OMA.solution : type_of% @OMA.S_mo_324518.main := by
  intro n A
  constructor
  · intro h
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 (mulVec_surjective_iff_isUnit.1 h.2)
    obtain ⟨D, ⟨L, hL⟩, hD⟩ := all hdet n le_rfl
    choose e he using fun j : Fin n => hD j j.isLt
    refine ⟨L, e, ?_⟩
    rw [hL]
    ext i j
    rw [he j i, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · rintro ⟨L, e, h⟩
    have h1 : A.det = ∏ i, ((e i : ℤˣ) : ℤ) := by
      have := congrArg Matrix.det h
      rwa [det_mul, TransvectionStruct.det_toMatrix_prod, one_mul, det_diagonal] at this
    have hdet : IsUnit A.det := by
      rw [h1, ← Units.coe_prod]
      exact Units.isUnit _
    have hu : IsUnit A := (isUnit_iff_isUnit_det A).2 hdet
    exact ⟨mulVec_injective_of_isUnit hu, mulVec_surjective_iff_isUnit.2 hu⟩
