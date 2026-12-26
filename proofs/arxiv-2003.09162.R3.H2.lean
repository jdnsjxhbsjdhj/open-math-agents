import OMAReductions.R_arxiv_2003_09162_R3

-- Credit: @jacobtop-tcg

/-!
# Counting modular orientations by character orthogonality

Each edge weight `2` (monochromatic) or `-1` equals `ψ x + ψ (-x)` for the standard additive
character `ψ` of `ZMod 3`, where `x` is the colour difference along the edge. Expanding the
product over edges gives a sum over orientations `o : E → Bool` of `ψ (L o c)`, with `L o` an
additive function of the colouring. Summing over colourings gives `3 ^ |V|` when `L o` vanishes
and `0` otherwise.
-/

open Finset

namespace OMA.P_arxiv_2003_09162_R3_H2

/-- The standard additive character of `ZMod 3`. -/
noncomputable abbrev ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar (N := 3)

theorem psi_ne_one_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) : ψ a ≠ 1 := by
  intro h
  apply ha
  rw [← (ψ).map_zero_eq_one] at h
  exact ZMod.injective_stdAddChar h

theorem psi_ne : ψ ≠ 1 := by
  intro h
  exact psi_ne_one_of_ne_zero (a := 1) one_ne_zero (by rw [h, AddChar.one_apply])

theorem psi_sum_zero : ∑ a : ZMod 3, ψ a = 0 :=
  AddChar.sum_eq_zero_of_ne_one psi_ne

theorem pair_sum {x : ZMod 3} (hx : x ≠ 0) : ψ x + ψ (-x) = -1 := by
  have h0 := psi_sum_zero
  have key : (univ : Finset (ZMod 3)) = insert 0 (insert x {-x}) ∧
      (0 : ZMod 3) ∉ insert x ({-x} : Finset (ZMod 3)) ∧ x ∉ ({-x} : Finset (ZMod 3)) := by
    revert x
    decide
  obtain ⟨hu, h1, h2⟩ := key
  rw [hu, sum_insert h1, sum_insert h2, sum_singleton, AddChar.map_zero_eq_one] at h0
  linear_combination h0

theorem weight (x : ZMod 3) :
    (((if x = 0 then (2 : ℤ) else -1 : ℤ)) : ℂ) =
      ∑ b : Bool, ψ ((if b then (1 : ZMod 3) else -1) * x) := by
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  by_cases hx : x = 0
  · subst hx
    simp only [if_true, neg_zero, AddChar.map_zero_eq_one]
    norm_num
  · rw [if_neg hx, pair_sum hx]
    push_cast
    ring

theorem psum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 3) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem expand {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) :
    ((∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1 : ℤ) : ℂ) =
      ∑ c : V → ZMod 3, ∑ o : E → Bool,
        ψ (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) := by
  push_cast
  refine sum_congr rfl fun c _ => ?_
  have hw : ∀ e, (if c (tail e) = c (head e) then (2 : ℂ) else -1) =
      ∑ b : Bool, ψ ((if b then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) := by
    intro e
    rw [← weight]
    by_cases h : c (tail e) = c (head e) <;> simp [h, sub_eq_zero]
  rw [prod_congr rfl fun e _ => hw e, Fintype.prod_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [psum]

theorem orth {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (o : E → Bool) :
    ∑ c : V → ZMod 3, ψ (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) =
      if (∀ c : V → ZMod 3,
          (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0)
      then (3 ^ Fintype.card V : ℂ) else 0 := by
  split_ifs with hP
  · simp only [hP, AddChar.map_zero_eq_one, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  · push_neg at hP
    obtain ⟨c0, hc0⟩ := hP
    set L : (V → ZMod 3) → ZMod 3 :=
      fun c => ∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)) with hL
    have hadd : ∀ c, L (c + c0) = L c + L c0 := by
      intro c
      simp only [hL, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    have hS : ∑ c, ψ (L c) = ψ (L c0) * ∑ c, ψ (L c) := by
      rw [mul_sum]
      calc ∑ c, ψ (L c) = ∑ c, ψ (L (c + c0)) :=
            (Fintype.sum_equiv (Equiv.addRight c0) (fun c => ψ (L (c + c0)))
              (fun c => ψ (L c)) (fun c => rfl)).symm
        _ = ∑ c, ψ (L c0) * ψ (L c) :=
            sum_congr rfl fun c _ => by rw [hadd, AddChar.map_add_eq_mul, mul_comm]
    have hne : ψ (L c0) ≠ 1 := psi_ne_one_of_ne_zero hc0
    have hz : (1 - ψ (L c0)) * ∑ c, ψ (L c) = 0 := by
      rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd (sub_eq_zero.mp h).symm hne
    · exact h

end OMA.P_arxiv_2003_09162_R3_H2

open OMA.P_arxiv_2003_09162_R3_H2 in
theorem OMA.solution : OMA.R_arxiv_2003_09162_R3.H2 := by
  intro V E _ _ _ _ tail head
  apply Int.cast_injective (α := ℂ)
  rw [expand, sum_comm]
  simp only [orth]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  push_cast
  ring
