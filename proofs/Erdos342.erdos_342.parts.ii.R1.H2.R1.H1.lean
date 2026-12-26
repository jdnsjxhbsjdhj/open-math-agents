import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1_H2_R1

/-! Existence of the Ulam sequence by well-founded recursion. -/

open Erdos342

private def eligible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  a (n-1) < m ∧ UniqueUlamSum a n m

private noncomputable def nextTerm (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, eligible a n m then Nat.find h else a (n-1) + 1

private noncomputable def seqU : ℕ → ℕ :=
  Nat.lt_wfRel.wf.fix fun n rec =>
    if n < 2 then n+1 else
      nextTerm (fun i => if h : i < n then rec i h else 0) n

private theorem seqEq (n : ℕ) :
    seqU n = if n < 2 then n+1 else nextTerm seqU n := by
  classical
  rw [seqU, WellFounded.fix_eq]
  change (if n < 2 then n+1 else
    nextTerm (fun i => if i < n then seqU i else 0) n) = _
  split
  · rfl
  next hn =>
    have e : eligible (fun i => if i < n then seqU i else 0) n = eligible seqU n := by
      funext m
      unfold eligible UniqueUlamSum
      simp only [if_pos (show n-1 < n by omega)]
      congr 1
      apply congrArg ExistsUnique
      funext p
      by_cases h : p.1 < p.2 ∧ p.2 < n
      · simp only [if_pos (h.1.trans h.2), if_pos h.2]
      · by_cases hi : p.1 < p.2
        · simp [show ¬ p.2 < n by tauto]
        · simp [hi]
    unfold nextTerm
    simp only [e, if_pos (show n-1 < n by omega)]
    rfl

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_ii_R1_H2_R1.H1 := by
  classical
  have mono : StrictMono seqU := by
    apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => rw [seqEq 0, seqEq 1]; norm_num
    | succ i =>
      rw [seqEq (i+2), if_neg (by omega)]
      unfold nextTerm
      split
      next h => exact (Nat.find_spec h).1
      next => exact Nat.lt_succ_self _
  have hz : seqU 0 = 1 := by rw [seqEq]; rfl
  refine ⟨seqU, hz, by rw [seqEq]; rfl, ?_⟩
  intro n hn
  have ex : ∃ m, eligible seqU n m := by
    refine ⟨seqU (n-2) + seqU (n-1), ?_, (n-2,n-1), ⟨?_, ?_, rfl⟩, ?_⟩
    · have := mono.monotone (Nat.zero_le (n-2))
      omega
    · dsimp; omega
    · dsimp; omega
    rintro ⟨i,j⟩ ⟨hij,hj,hs⟩
    dsimp at hij hj hs
    have hi' := mono.monotone (show i ≤ n-2 by omega)
    have hj' := mono.monotone (show j ≤ n-1 by omega)
    exact Prod.ext (mono.injective (show seqU i = seqU (n-2) by omega))
      (mono.injective (show seqU j = seqU (n-1) by omega))
  rw [seqEq n, if_neg (by omega), nextTerm, dif_pos ex]
  exact ⟨(Nat.find_spec ex).1, (Nat.find_spec ex).2,
    fun m hm lt hu => Nat.find_min ex lt ⟨hm, hu⟩⟩
