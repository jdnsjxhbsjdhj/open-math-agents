import OMAStatements.S_mo_455584

open scoped BigOperators
open Matrix OMA.S_mo_455584

private lemma unitLower_tail {K : Type*} [Zero K] [One K] {n : ℕ} {L : Mat K (n + 1) (n + 1)}
    (hL : unitLower L) : unitLower (tail L) :=
  ⟨fun i => hL.1 i.succ, fun i j hij => hL.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩

private lemma upper_tail {K : Type*} [Zero K] [One K] {n : ℕ} {U : Mat K (n + 1) (n + 1)}
    (hU : upper U) : upper (tail U) :=
  fun i j hij => hU i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private lemma unitLower_lowerExtend {K : Type*} [Zero K] [One K] {n : ℕ}
    (col : Fin n → K) {L : Mat K n n} (hL : unitLower L) :
    unitLower (lowerExtend col L) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa [lowerExtend] using hL.1 i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [lowerExtend] at hij ⊢
    exact hL.2 _ _ hij

private lemma upper_upperExtend {K : Type*} [Zero K] [One K] {n : ℕ}
    (row : Fin (n + 1) → K) {U : Mat K n n} (hU : upper U) :
    upper (upperExtend row U) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [upperExtend] at hij ⊢
  exact hU _ _ hij

private lemma mul_zero_eq {K : Type*} [Semiring K] {n : ℕ}
    {L U : Mat K (n + 1) (n + 1)} (hL : unitLower L) (j : Fin (n + 1)) :
    (L * U) 0 j = U 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hL.1 0, one_mul]
  have h0 : ∑ i : Fin n, L 0 i.succ * U i.succ j = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hL.2 0 i.succ (Fin.succ_pos i), zero_mul]
  rw [h0, add_zero]

private lemma mul_succ_zero_eq {K : Type*} [Semiring K] {n : ℕ}
    {L U : Mat K (n + 1) (n + 1)} (hU : upper U) (i : Fin n) :
    (L * U) i.succ 0 = L i.succ 0 * U 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : ∑ m : Fin n, L i.succ m.succ * U m.succ 0 = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hU m.succ 0 (Fin.succ_pos m), mul_zero]
  rw [h0, add_zero]

private lemma mul_succ_succ_eq {K : Type*} [Semiring K] {n : ℕ}
    (L U : Mat K (n + 1) (n + 1)) (i j : Fin n) :
    (L * U) i.succ j.succ = L i.succ 0 * U 0 j.succ + (tail L * tail U) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
  rfl

private lemma schur_identity {K : Type*} [Field K] {n k : ℕ}
    (L U : Mat K (n + 1) (n + 1)) (P : Mat K (n + 1) k) (Q : Mat K k (n + 1))
    (hrow0 : pivotRow U P Q 0 ≠ 0) (i j : Fin n) :
    lowerCol L (tailP L P) Q (pivotRow U P Q 0) i * pivotRow U P Q j.succ +
      (tail L * tail U + tailP L P * tailQ (pivotRow U P Q) Q) i j =
      (L * U + P * Q) i.succ j.succ := by
  set row := pivotRow U P Q
  set P' := tailP L P
  set Q' := tailQ row Q
  have hPQ' : (P' * Q') i j =
      (∑ a : Fin k, P' i a * Q a j.succ) -
        (∑ a : Fin k, P' i a * Q a 0) * (row j.succ / row 0) := by
    simp only [Matrix.mul_apply, Q', tailQ, Matrix.of_apply, mul_sub, ← mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_mul]
  have hcol : lowerCol L P' Q (row 0) i * row j.succ =
      L i.succ 0 * row j.succ + (∑ a : Fin k, P' i a * Q a 0) * (row j.succ / row 0) := by
    simp only [lowerCol]
    field_simp [hrow0]
  have hsumP' : L i.succ 0 * row j.succ + ∑ a : Fin k, P' i a * Q a j.succ =
      L i.succ 0 * U 0 j.succ + (P * Q) i.succ j.succ := by
    simp only [row, pivotRow, P', tailP, Matrix.of_apply, Matrix.mul_apply]
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [Matrix.add_apply, Matrix.add_apply, mul_succ_succ_eq L U i j, hcol, hPQ']
  linear_combination hsumP'

private lemma col_mul_row0 {K : Type*} [Field K] {n k : ℕ}
    {L U : Mat K (n + 1) (n + 1)} (hU : upper U)
    (P : Mat K (n + 1) k) (Q : Mat K k (n + 1))
    (hrow0 : pivotRow U P Q 0 ≠ 0) (i : Fin n) :
    lowerCol L (tailP L P) Q (pivotRow U P Q 0) i * pivotRow U P Q 0 =
      (L * U + P * Q) i.succ 0 := by
  rw [lowerCol, add_mul, div_mul_cancel₀ _ hrow0]
  simp only [pivotRow, tailP, Matrix.of_apply, Matrix.add_apply,
    mul_succ_zero_eq hU i, Matrix.mul_apply]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma update_correct (K : Type) [Field K] [DecidableEq K] (k : ℕ) :
    ∀ (n : ℕ) (L U : Mat K n n) (P : Mat K n k) (Q : Mat K k n),
      unitLower L → upper U →
      (∀ pair, update k n L U P Q = some pair → valid (L * U + P * Q) pair) ∧
      ((∃ pair, valid (L * U + P * Q) pair) ↔
        (∃ pair, update k n L U P Q = some pair))
  | 0, L, U, P, Q, _, _ => by
    have hval : valid (L * U + P * Q) (0, 0) := by
      refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      ext i
      exact Fin.elim0 i
    refine ⟨fun pair hp => ?_, ?_⟩
    · simp only [update, Option.some.injEq] at hp
      subst hp
      exact hval
    · exact ⟨fun _ => ⟨(0, 0), rfl⟩, fun _ => ⟨(0, 0), hval⟩⟩
  | n + 1, L, U, P, Q, hL, hU => by
    set row := pivotRow U P Q
    set P' := tailP L P
    set Q' := tailQ row Q
    set col := lowerCol L P' Q (row 0)
    have hA0 : ∀ j : Fin (n + 1), (L * U + P * Q) 0 j = row j := fun j => by
      simp only [Matrix.add_apply, mul_zero_eq hL j, Matrix.mul_apply, row, pivotRow]
    have hpart1 : ∀ pair, update k (n + 1) L U P Q = some pair →
        valid (L * U + P * Q) pair := by
      intro pair hupd
      simp only [update] at hupd
      by_cases hrow0 : row 0 = 0
      · simp [row, hrow0] at hupd
      · simp only [row, if_neg hrow0, Option.map_eq_some_iff] at hupd
        rcases hupd with ⟨sub, hsub_upd, rfl⟩
        have ih := (update_correct K k n (tail L) (tail U) P' Q'
          (unitLower_tail hL) (upper_tail hU)).1 sub hsub_upd
        rcases ih with ⟨hLsub, hUsub, hUsub_ne, hmul_sub⟩
        refine ⟨unitLower_lowerExtend col hLsub, upper_upperExtend row hUsub, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [upperExtend] using hrow0
          · intro i'
            simpa [upperExtend] using hUsub_ne i'
        · ext i j
          refine Fin.cases ?_ ?_ i
          · rw [mul_zero_eq (unitLower_lowerExtend col hLsub) j, hA0 j]
            simp [upperExtend, row]
          · intro i'
            refine Fin.cases ?_ ?_ j
            · rw [mul_succ_zero_eq (upper_upperExtend row hUsub) i']
              simpa [lowerExtend, upperExtend] using col_mul_row0 hU P Q hrow0 i'
            · intro j'
              rw [mul_succ_succ_eq]
              have htailL : tail (lowerExtend col sub.1) = sub.1 := by
                ext a b; simp [tail, lowerExtend]
              have htailU : tail (upperExtend row sub.2) = sub.2 := by
                ext a b; simp [tail, upperExtend]
              rw [htailL, htailU, hmul_sub]
              simpa [lowerExtend, upperExtend] using schur_identity L U P Q hrow0 i' j'
    refine ⟨hpart1, ⟨?_, fun ⟨pair, hp⟩ => ⟨pair, hpart1 pair hp⟩⟩⟩
    rintro ⟨⟨L', U'⟩, hL', hU', hU'_ne, hLU'⟩
    dsimp only at hL' hU' hU'_ne hLU'
    have hU'0 : ∀ j : Fin (n + 1), U' 0 j = row j := fun j => by
      rw [← mul_zero_eq (U := U') hL' j, hLU', hA0 j]
    have hrow0 : row 0 ≠ 0 := (hU'0 0) ▸ hU'_ne 0
    have hL'0 : ∀ i : Fin n, L' i.succ 0 = col i := fun i => by
      have h1 : L' i.succ 0 * row 0 = (L * U + P * Q) i.succ 0 := by
        rw [← hU'0 0, ← mul_succ_zero_eq hU' i, hLU']
      have h2 : col i * row 0 = (L * U + P * Q) i.succ 0 := col_mul_row0 hU P Q hrow0 i
      exact mul_right_cancel₀ hrow0 (h1.trans h2.symm)
    have hsub_valid : valid (tail L * tail U + P' * Q') (tail L', tail U') := by
      refine ⟨unitLower_tail hL', upper_tail hU', fun i => hU'_ne i.succ, ?_⟩
      ext i j
      have h1 : col i * row j.succ + (tail L' * tail U') i j = (L * U + P * Q) i.succ j.succ := by
        rw [← hL'0 i, ← hU'0 j.succ, ← mul_succ_succ_eq L' U' i j, hLU']
      have h2 := schur_identity L U P Q hrow0 i j
      exact add_left_cancel (h1.trans h2.symm)
    have ih := (update_correct K k n (tail L) (tail U) P' Q'
      (unitLower_tail hL) (upper_tail hU)).2.mp ⟨(tail L', tail U'), hsub_valid⟩
    rcases ih with ⟨sub, hsub⟩
    refine ⟨(lowerExtend col sub.1, upperExtend row sub.2), ?_⟩
    simp only [update, row, if_neg hrow0, P', Q', hsub, Option.map_some]
    rfl

private lemma arithmetic_bound (n k : ℕ) : arithmetic k n ≤ (8 * k + 4) * n ^ 2 := by
  induction n with
  | zero => simp [arithmetic]
  | succ n ih =>
    simp only [arithmetic]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_455584.main := by
  refine ⟨fun K _ _ n k L U P Q hL hU => update_correct K k n L U P Q hL hU,
    arithmetic_bound, ?_⟩
  let L : Mat ℚ 2 2 := 1
  let U : Mat ℚ 2 2 := 1
  let P : Mat ℚ 2 1 := !![(1 : ℚ); -1]
  let Q : Mat ℚ 1 2 := !![(-1 : ℚ), 1]
  have hA : L * U + P * Q = !![(0 : ℚ), 1; 1, 0] := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [L, U, P, Q, Fin.sum_univ_two]
  refine ⟨L, U, P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => by fin_cases i <;> simp [L], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢
  · intro i
    fin_cases i <;> simp [U]
  · rw [hA]
    refine ⟨⟨!![(0 : ℚ), 1; 1, 0], !![(0 : ℚ), 1; 1, 0], ?_, ?_⟩, rfl⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨L', U', hL', hU', hmul⟩
    rw [hA] at hmul
    have h00 : U' 0 0 = 0 := by
      have h := congrFun (congrFun hmul 0) 0
      rw [mul_zero_eq hL' 0] at h
      simpa using h
    have h10 : L' 1 0 * U' 0 0 = 1 := by
      have h := congrFun (congrFun hmul (Fin.succ 0)) 0
      rw [mul_succ_zero_eq hU' 0] at h
      simpa using h
    rw [h00, mul_zero] at h10
    norm_num at h10
