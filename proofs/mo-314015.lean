import OMAStatements.S_mo_314015
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

-- Formal proof history in #60280, #82797, #224667.
-- One formula for the four masks gives the same disjointness argument.
-- Perplexity Claude Opus 5.6 High drafted the shortening.
-- Codex GPT-6.3 Astra independently checked this version.
open Finset OMA.S_mo_314015

theorem OMA.solution : type_of% @OMA.S_mo_314015.main := by
  intro n w hw _ hp
  -- Any two of these four masks differ on two of the three parts.
  let m (u : Fin 4) (k : Fin 3) : Bool := u != 0 && u != k.succ
  have d : ∀ u v, u ≠ v → ∃ i j, i ≠ j ∧ m u i ≠ m v i ∧ m u j ≠ m v j := by decide
  let b (j : Fin 4) : Finset (Fin n → Bool) := {x | sideSum (w j) (desiredSide j) x < 1}
  -- So the four translates of a bad set are disjoint.
  have c j : 4 * #(b j) ≤ Fintype.card (Fin n → Bool) := by
    obtain ⟨p, hp⟩ := hp j
    simpa using Fintype.card_le_of_injective
      (fun (z : Fin 4 × b j) l => z.2.1 l ^^ m z.1 (p l)) fun ⟨u, x⟩ ⟨v, y⟩ e => by
        have e l : (x.1 l ^^ m u (p l)) = (y.1 l ^^ m v (p l)) := congrFun e l
        by_cases h : u = v
        · subst h
          exact congrArg _ (Subtype.ext (funext fun l => by simpa using e l))
        obtain ⟨i, k, q, r, t⟩ := d u v h
        have s : ∑ l, (if p l = i then w j l else 0) + ∑ l, (if p l = k then w j l else 0) ≤
            sideSum (w j) (desiredSide j) x.1 + sideSum (w j) (desiredSide j) y.1 := by
          rw [sideSum, sideSum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_le_sum fun l _ => ?_
          have := hw j l
          have := e l
          grind
        rw [hp, hp] at s
        linarith [(mem_filter.1 x.2).2, (mem_filter.1 y.2).2]
  have z : 0 < #(b 0 ∩ b 1) := card_pos.2 ⟨fun _ => false, by simp [b, sideSum, desiredSide]⟩
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
      (s := b 0 ∪ b 1 ∪ (b 2 ∪ b 3)) (t := univ) (by
    have := card_union_add_card_inter (b 0) (b 1)
    have := card_union_le (b 2) (b 3)
    have := card_union_le (b 0 ∪ b 1) (b 2 ∪ b 3)
    rw [card_univ]
    linarith [c 0, c 1, c 2, c 3])
  exact ⟨x, by simpa [b, Fin.forall_fin_succ, and_assoc] using hx⟩
