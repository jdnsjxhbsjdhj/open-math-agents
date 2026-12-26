import OMAStatements.S_mo_263644

open scoped BigOperators

private theorem chain_sum (n : ℕ) (v : Fin (n + 1) → ℝ) :
    2 * (∑ i, v i ^ 2) - 2 * (∑ i : Fin n, v i.castSucc * v i.succ) =
      v 0 ^ 2 + (∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2) +
        v (Fin.last n) ^ 2 := by
  have hl := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => v i ^ 2)
  have hr := Fin.sum_univ_succ (fun i : Fin (n + 1) => v i ^ 2)
  have h (i : Fin n) :
      (v i.castSucc - v i.succ) ^ 2 =
        (v i.castSucc ^ 2 + v i.succ ^ 2) - 2 * (v i.castSucc * v i.succ) := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private theorem chain_zero (n : ℕ) (v : Fin (n + 1) → ℝ)
    (h : (∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2) = 0)
    (hl : v (Fin.last n) = 0) : v = 0 := by
  have he (i : Fin n) : v i.castSucc = v i.succ := by
    have hb := Finset.single_le_sum
      (f := fun j : Fin n => (v j.castSucc - v j.succ) ^ 2)
      (fun j _ => sq_nonneg (v j.castSucc - v j.succ)) (Finset.mem_univ i)
    rw [h] at hb
    nlinarith [sq_nonneg (v i.castSucc - v i.succ)]
  have hc (k : ℕ) (hk : k < n + 1) : v ⟨k, hk⟩ = v 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hn : k < n := by omega
      exact (he ⟨k, hn⟩).symm.trans (ih (by omega))
  have hz : v 0 = 0 := (hc n (by omega)).symm.trans hl
  funext i
  exact (hc i.val i.isLt).trans hz

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_263644.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro n v
    dsimp only
    have h := chain_sum n v
    refine ⟨by linarith, ?_⟩
    intro hv
    by_contra! hq
    have hs : 0 ≤ ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hlast : v (Fin.last n) = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n))]
    apply hv
    apply chain_zero n v _ hlast
    nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n))]
  · intro m v
    dsimp only
    let w : Fin (m + 2) → ℝ := fun i => v ⟨i.val + 2, by omega⟩
    have ht : (∑ i : Fin (m + 4), v i ^ 2) =
        v ⟨0, by omega⟩ ^ 2 + v ⟨1, by omega⟩ ^ 2 + ∑ i, w i ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change v ⟨0, by omega⟩ ^ 2 + (v ⟨1, by omega⟩ ^ 2 + ∑ i, w i ^ 2) = _
      ring
    have h := chain_sum (m + 1) w
    change 2 * (∑ i, w i ^ 2) -
        2 * (∑ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ * v ⟨k.val + 3, by omega⟩) =
      v ⟨2, by omega⟩ ^ 2 +
        (∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2) +
        v (Fin.last (m + 3)) ^ 2 at h
    rw [ht]
    constructor
    · linear_combination h
    · intro hv
      by_contra! hq
      have hs : 0 ≤ ∑ i : Fin (m + 1), (w i.castSucc - w i.succ) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have he :
          2 * ((v ⟨0, by omega⟩) ^ 2 + (v ⟨1, by omega⟩) ^ 2 + ∑ i, w i ^ 2 -
            v ⟨0, by omega⟩ * v ⟨2, by omega⟩ -
            v ⟨1, by omega⟩ * v ⟨2, by omega⟩ -
            ∑ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ * v ⟨k.val + 3, by omega⟩) =
          2 * (v ⟨0, by omega⟩ - w 0 / 2) ^ 2 +
            2 * (v ⟨1, by omega⟩ - w 0 / 2) ^ 2 +
            (∑ i : Fin (m + 1), (w i.castSucc - w i.succ) ^ 2) +
            w (Fin.last (m + 1)) ^ 2 := by
        change _ = 2 * (v ⟨0, by omega⟩ - v ⟨2, by omega⟩ / 2) ^ 2 +
          2 * (v ⟨1, by omega⟩ - v ⟨2, by omega⟩ / 2) ^ 2 +
          (∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2) +
          v (Fin.last (m + 3)) ^ 2
        linear_combination h
      have h0 := sq_nonneg (v ⟨0, by omega⟩ - w 0 / 2)
      have h1 := sq_nonneg (v ⟨1, by omega⟩ - w 0 / 2)
      have hl := sq_nonneg (w (Fin.last (m + 1)))
      have hnon : 2 * (v ⟨0, by omega⟩ - w 0 / 2) ^ 2 +
          2 * (v ⟨1, by omega⟩ - w 0 / 2) ^ 2 +
          (∑ i : Fin (m + 1), (w i.castSucc - w i.succ) ^ 2) +
          w (Fin.last (m + 1)) ^ 2 ≤ 0 := by
        rw [← he]
        linarith
      have hw : w = 0 := chain_zero (m + 1) w (by linarith) (by nlinarith)
      have hw0 : w 0 = 0 := by rw [hw]; rfl
      have ha : v ⟨0, by omega⟩ = 0 := by nlinarith
      have hb : v ⟨1, by omega⟩ = 0 := by nlinarith
      apply hv
      funext i
      change v i = 0
      refine Fin.cases ha (fun j => ?_) i
      refine Fin.cases hb (fun k => ?_) j
      change w k = 0
      rw [hw]
      rfl
  · intro v
    dsimp only
    have he :
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 -
          (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 2 * v 5) =
        (v 0 - v 1 / 2) ^ 2 + 3 / 4 * (v 1 - 2 / 3 * v 2) ^ 2 +
          (v 4 - v 3 / 2) ^ 2 + 3 / 4 * (v 3 - 2 / 3 * v 2) ^ 2 +
          (v 5 - v 2 / 2) ^ 2 + 1 / 12 * v 2 ^ 2 := by ring
    refine ⟨he, ?_⟩
    rw [he]
    intro hv
    by_contra! h
    have h0 := sq_nonneg (v 0 - v 1 / 2)
    have h1 := sq_nonneg (v 1 - 2 / 3 * v 2)
    have h2 := sq_nonneg (v 2)
    have h3 := sq_nonneg (v 3 - 2 / 3 * v 2)
    have h4 := sq_nonneg (v 4 - v 3 / 2)
    have h5 := sq_nonneg (v 5 - v 2 / 2)
    have z2 : v 2 = 0 := by nlinarith
    have z1 : v 1 = 0 := by nlinarith
    have z3 : v 3 = 0 := by nlinarith
    have z0 : v 0 = 0 := by nlinarith
    have z4 : v 4 = 0 := by nlinarith
    have z5 : v 5 = 0 := by nlinarith
    apply hv
    funext i
    fin_cases i <;> assumption
  · constructor
    · intro i
      fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
    · norm_num [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      change 8 - (2 + 2 * (1 : ℝ) + 2 * 1 + 2 * 1) = 0
      norm_num
  · intro n
    simp
