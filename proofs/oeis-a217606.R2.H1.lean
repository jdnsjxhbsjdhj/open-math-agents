import OMAReductions.R_oeis_a217606_R2

-- Step oeis-a217606.R2.H1: hypothesis H1 of reduction oeis-a217606.R2
-- Credit: @Brian-Otten
-- H1 := ∀ p : ℕ, p.Prime → p % 12 = 1 → p < 200 → ∃ n : ℕ, a n = p

-- Sequence and conjecture from OEIS A217606 (OEIS Foundation, CC BY-SA 4.0).
-- https://oeis.org/A217606. Verify all candidates below each chosen value.
open OMA.S_oeis_a217606

private theorem nextTerm {n : ℕ} {l : List ℕ} (h : terms n = l) (x : ℕ)
    (hx : x.Prime ∧ 3 < x ∧ x ∉ l ∧ ((x + l.getLastD 0) / 2).Prime)
    (least : ∀ q : Fin x, ¬ (q.val.Prime ∧ 3 < q.val ∧ q.val ∉ l ∧
        ((q.val + l.getLastD 0) / 2).Prime)) : terms (n+1) = l ++ [x] := by
  let S := {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ l ∧ ((p + l.getLastD 0) / 2).Prime}
  have e : sInf S = x := by
    refine le_antisymm (Nat.sInf_le (show x ∈ S from hx)) (le_of_not_gt ?_)
    intro ht
    exact least ⟨sInf S, ht⟩ (Nat.sInf_mem (show S.Nonempty from ⟨x, hx⟩))
  rw [terms, h]
  exact congrArg (fun y => l ++ [y]) e

private theorem occurs {p n : ℕ} (h : p ∈ terms n) : ∃ i, a i = p := by
  induction n with
  | zero =>
    exact ⟨0, (List.mem_singleton.mp (show p ∈ [13] from h)).symm⟩
  | succ n ih =>
    rw [terms] at h
    rcases List.mem_append.mp h with old | last
    · exact ih old
    · refine ⟨n+1, ?_⟩
      unfold a
      rw [terms]
      exact (List.getLastD_concat ..).trans (List.mem_singleton.mp last).symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a217606_R2.H1 := by
  intro p hp hr hb
  have t0 : terms 0 = [13] := rfl
  have t1 : terms 1 = [13, 61] := nextTerm t0 61 (by decide) (by decide +kernel)
  have t2 : terms 2 = [13, 61, 73] := nextTerm t1 73 (by decide) (by decide +kernel)
  have t3 : terms 3 = [13, 61, 73, 181] := nextTerm t2 181 (by decide) (by decide +kernel)
  have t4 : terms 4 = [13, 61, 73, 181, 37] := nextTerm t3 37 (by decide) (by decide +kernel)
  have t5 : terms 5 = [13, 61, 73, 181, 37, 97] := nextTerm t4 97 (by decide) (by decide +kernel)
  have t6 : terms 6 = [13, 61, 73, 181, 37, 97, 109] := nextTerm t5 109 (by decide) (by decide +kernel)
  have t7 : terms 7 = [13, 61, 73, 181, 37, 97, 109, 193] := nextTerm t6 193 (by decide) (by decide +kernel)
  have t8 : terms 8 = [13, 61, 73, 181, 37, 97, 109, 193, 229] := nextTerm t7 229 (by decide) (by decide +kernel)
  have t9 : terms 9 = [13, 61, 73, 181, 37, 97, 109, 193, 229, 157] := nextTerm t8 157 (by decide) (by decide +kernel)
  have cover : ∀ q : Fin 200, q.val.Prime → q.val % 12 = 1 →
      q.val ∈ [13, 61, 73, 181, 37, 97, 109, 193, 229, 157] := by decide +kernel
  apply occurs (n := 9)
  rw [t9]
  exact cover ⟨p,hb⟩ hp hr
