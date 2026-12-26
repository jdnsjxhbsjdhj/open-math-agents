import OMAStatements.S_oeis_a000247

-- Jeffery's identity, statement by @willperacchio.
-- Track only the first three nonzero diagonals of the lost walk counts.
open scoped Matrix
open Finset OMA.S_oeis_a000247

private def loss (k i : ℕ) :=
  if k ≤ i then 0 else if k = i+1 then 1 else if k = i+2 then 2 else k+2

set_option maxHeartbeats 600000 in
private theorem loss_step (k i n : ℕ) (hn : 2 < n) (hk : k < n) (hi : k ≤ i+2) :
    loss (k+1) i = (if i = 0 then 2^k else loss k (i-1)) + loss k (min (i+1) (n-1)) := by
  by_cases h : i = 0
  · subst i
    have hr : min (0+1) (n-1) = 1 := by omega
    rw [hr]
    have hk2 : k ≤ 2 := hi
    interval_cases k <;> decide
  · rw [if_neg h]
    unfold loss
    split_ifs <;> omega

private theorem strip {n : ℕ} (hn : 2 < n) (k : ℕ) (hk : k ≤ n) (i : Fin n)
    (hi : k ≤ i.val+3) :
    ((unitPrimitiveMatrix n ^ k) *ᵥ (fun _ => 1)) i + loss k i.val = 2^k := by
  induction k generalizing i with
  | zero => simp [loss]
  | succ k ih =>
    let l : Fin n := ⟨i.val-1, by omega⟩
    let r : Fin n := ⟨min (i.val+1) (n-1), by omega⟩
    have row (v : Fin n → ℕ) :
        (unitPrimitiveMatrix n *ᵥ v) i = (if i.val = 0 then 0 else v l) + v r := by
      have e (j : Fin n) : unitPrimitiveMatrix n i j * v j =
          (if j = l ∧ i.val ≠ 0 then v j else 0) + (if j = r then v j else 0) := by
        simp only [unitPrimitiveMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Fin.ext_iff, l, r]
        split_ifs <;> omega
      change (∑ j, unitPrimitiveMatrix n i j * v j) = _
      simp_rw [e, sum_add_distrib]
      by_cases h : i.val = 0 <;> simp [h]
    have hl := ih (by omega) l (by dsimp [l]; omega)
    have hr := ih (by omega) r (by dsimp [r]; omega)
    rw [pow_succ', ← Matrix.mulVec_mulVec, row, pow_succ,
      loss_step k i.val n hn (by omega) (by omega)]
    change (if i.val = 0 then 0 else _) + _ +
      ((if i.val = 0 then 2^k else loss k l.val) + loss k r.val) = _
    by_cases h : i.val = 0
    · rw [if_pos h, if_pos h]
      omega
    · rw [if_neg h, if_neg h]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a000247.main := by
  refine ⟨rfl, ?_⟩
  intro n hn
  have h := strip hn n le_rfl ⟨n-3, by omega⟩ (by change n ≤ n-3+3; omega)
  have e : loss n (n-3) = n+2 := by unfold loss; split_ifs <;> omega
  rw [e] at h
  unfold a
  omega
