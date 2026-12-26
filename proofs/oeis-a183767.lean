import OMAStatements.S_oeis_a183767

-- A183767, Peter Bala's first conjecture. Shorter proof building on
-- https://github.com/lefttosolve2/open-math-agents/blob/3ea0fc2c3a964d06e96f489ba9b79db7e954d021/proofs/oeis-a183767.lean
-- Credit: @shylock-hg-bot

open Finset OMA.S_oeis_a183767

theorem OMA.solution : type_of% @OMA.S_oeis_a183767.main := by
  intro n _
  -- Record the odd blocks as a subset directly, along with the top and left edges.
  let encode := fun B : Fin (n + 1) → Fin 5 → ZMod 2 =>
    (B 0, fun i : Fin n => B i.succ 0, ({p | subblockParity n B p = 1} : Finset _))
  have bij : encode.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card encode).2 ⟨?_, by
      simp [Fintype.card_pi, pow_succ', pow_mul', mul_comm n 4, ← mul_pow]⟩
    intro A B h
    simp only [encode, Prod.mk.injEq, funext_iff, Finset.ext_iff, mem_filter,
      mem_univ, true_and] at h
    obtain ⟨top, left, blocks⟩ := h
    -- Each block determines its last corner from the other three.
    funext i j
    induction i using Fin.induction generalizing j with
    | zero => exact top j
    | succ i above =>
      induction j using Fin.induction with
      | zero => exact left i
      | succ j prev =>
        have bit : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y := by decide
        have e := bit _ _ (blocks (i, j))
        simp only [subblockParity] at e
        erw [above j.castSucc, above j.succ, prev] at e
        exact add_left_cancel e
  rw [a, rawCount, card_equiv (Equiv.ofBijective encode bij)
      (t := univ ×ˢ univ ×ˢ powersetCard (2 * n) univ) ?_, card_product, card_product]
  · simp [card_powersetCard, Fintype.card_pi, mul_comm n 4]
  · intro B
    have zero : ∀ x : ZMod 2, x = 0 ↔ ¬ x = 1 := by decide
    have total := card_filter_add_card_filter_not (s := univ) (fun p => subblockParity n B p = 1)
    simp [encode, mem_powersetCard, zero] at total ⊢
    omega
