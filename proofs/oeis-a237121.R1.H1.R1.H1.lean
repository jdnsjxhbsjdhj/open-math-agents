import OMAReductions.R_oeis_a237121_R1_H1_R1

-- Step oeis-a237121.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a237121.R1.H1.R1
-- Credit: @xmx-114514
-- H1 := ∀ p r : ℕ, p ≤ 300 → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →     p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →     ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧       ¬ IsSquare ((partitionNumber q : ℕ) : ZMod p) ∧ ((partitionNumber q : ℕ) : ZMod p) ≠ -1

open OMA.S_oeis_a237121 OMA.R_oeis_a237121_R1

-- Restrict the multiplicity of each part by its contribution to the sum.
private theorem bounded_card (n : ℕ) : partitionNumber n =
    ((Finset.univ : Finset ((i : Fin n) → Fin (n / (i.val+1) + 1))).filter
      (fun v => ∑ i : Fin n, (i.val + 1) * (v i).val = n)).card := by
  rw [card_eq]
  symm
  let liftV := fun (v : (i : Fin n) → Fin (n / (i.val+1) + 1)) (i : Fin n) =>
    (⟨(v i).val, lt_of_lt_of_le (v i).isLt (Nat.succ_le_succ (Nat.div_le_self _ _))⟩ : Fin (n+1))
  apply Finset.card_bij (fun v _ => liftV v)
  · intro v hv
    simpa [liftV] using (show ∑ i : Fin n, (i.val + 1) * (v i).val = n from
      (Finset.mem_filter.mp hv).2)
  · intro v _ w _ h
    funext i
    have heq := congrArg (fun x : Fin (n+1) => x.val) (congrFun h i)
    exact Fin.ext heq
  · intro w hw
    have hs := (Finset.mem_filter.mp hw).2
    have bound (i : Fin n) : (w i).val ≤ n / (i.val + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [Nat.mul_comm]
      exact (Finset.single_le_sum (f := fun j : Fin n => (j.val+1) * (w j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    exact ⟨fun i => ⟨(w i).val, Nat.lt_succ_of_le (bound i)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

private theorem pSeven : partitionNumber 7 = 15 := by
  rw [bounded_card]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a237121_R1_H1_R1.H1 := by
  intro p r hp hprime hr hpr h7 h8 h1 h2 h4
  have classify : ∀ t : Fin 150, let s := 2 * t.val + 1
      t.val.Prime → s.Prime → 7 < s → s % 8 = 7 →
      s % 7 ≠ 1 → s % 7 ≠ 2 → s % 7 ≠ 4 → s = 47 ∨ s = 167 := by
    decide +kernel
  refine ⟨7, by decide, ?_⟩
  rw [pSeven]
  subst p
  rcases classify ⟨r, by omega⟩ hr hprime h7 h8 h1 h2 h4 with h | h <;>
    change 2*r + 1 = _ at h <;> rw [h] <;> unfold IsSquare <;> decide +kernel
