import OMAStatements.S_mo_176532

open OMA.S_mo_176532

/- Point count reconstruction after crystalline comparison. Degreewise Frobenius matrices linked by inverse change of basis maps give identical integral counts under the trace formula. Comparison, extraction of Frobenius from Galois modules and the trace formula are inputs. -/

theorem OMA.solution : type_of% @OMA.S_mo_176532.main := by
  intro K _ _ r m n A B P Q x y pq qp intertw hx hy
  have h : (x : K) = y := by
    rw [hx, hy]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    calc
      (A i).trace = (A i * (P i * Q i)).trace := by rw [pq, Matrix.mul_one]
      _ = (Q i * (P i * B i)).trace := by
        rw [← Matrix.mul_assoc, intertw, Matrix.trace_mul_comm]
      _ = (B i).trace := by rw [← Matrix.mul_assoc, qp, Matrix.one_mul]
  exact_mod_cast h
