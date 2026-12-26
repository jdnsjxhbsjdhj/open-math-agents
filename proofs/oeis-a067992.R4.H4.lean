import OMAReductions.R_oeis_a067992_R4
import Mathlib

/-!
# Balance bounds for arbitrary symmetric initial segments of coprime edges

Codex d6d80914 with Codex 4e1cd5b1 and Antigravity 62c1c436.

A row is inactive if it has no high departure. The low balance freezes
just before the first high departure. It controls both early arrivals
and the sharper budget on inactive rows, where only the last vertex can
contribute a deficit. Symmetry gives global cancellation.
-/

namespace GreedyBudget
open Finset

theorem budgets : OMA.R_oeis_a067992_R4.H4 := by
  intro w n _ hp hc hu hg B L d hs hb hd S F A D E T
  have bal : ∑ x ∈ S, D x = 0 := by
    have units (a b : ℕ) (ha : 0 < a) :
        ∑ x ∈ S, (if a = x ∧ L x b then 1 else 0 : ℕ) = if L a b then 1 else 0 := by
      simp_rw [ite_and, sum_ite_eq]
      by_cases h : L a b
      · rw [if_pos (mem_Icc.2 ⟨ha, hb _ _ h⟩)]
      · simp [h]
    simp only [D, sum_sub_distrib, sub_eq_zero, ← Nat.cast_sum, Nat.cast_inj, card_filter]
    rw [sum_comm, sum_comm (s := S)]
    refine sum_congr rfl fun i hi => ?_
    rw [units _ _ (hp i (mem_range.1 hi).le), units _ _ (hp (i+1) (mem_range.1 hi))]
    exact if_congr ⟨hs _ _, hs _ _⟩ rfl rfl
  let G := fun x => (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i)).card
  have key (x : ℕ) : (E x : ℤ) ≤ D x + 1 ∧
      (x ∈ T → (G x : ℤ) ≤ D x + (if w n = x then 1 else 0)) := by
    have hex : ∃ k, k = n ∨ A x k := ⟨n, .inl rfl⟩
    classical
    let k := Nat.find hex
    have hk : k = n ∨ A x k := Nat.find_spec hex
    have minimal (i : ℕ) (h : i < k) : ¬ (i = n ∨ A x i) := Nat.find_min hex h
    have kn : k ≤ n := Nat.find_min' hex (.inl rfl)
    have frozen (i : ℕ) (hi : i < n)
        (h : (w i = x ∧ L x (w (i+1))) ∨ (w (i+1) = x ∧ L x (w i))) : i < k := by
      by_contra! hki
      obtain ⟨he, hL⟩ := hk.resolve_left (by omega)
      have force (t : ℕ) (ht : 0 < t) (hl : L x t) :=
        hg k (by omega) t ht (not_le.1 fun h => hL (h.eq_or_lt.elim (· ▸ hl) (hd _ _ _ · hl)))
      have c := hc i hi
      have c' := c.symm
      rw [← he] at h force
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at c c' <;>
        obtain ⟨j, hj, h⟩ := force _ (hp _ (by omega)) h2 ‹_› <;>
        exact hu j i (by omega) hi (by omega)
    have out : (F.filter fun i => w i = x ∧ L x (w (i+1))) = (range k).filter (w · = x) := by
      ext i
      simp only [F, mem_filter, mem_range]
      exact ⟨fun h => ⟨frozen i h.1 (.inl h.2), h.2.1⟩,
        fun h => ⟨by omega, h.2, not_not.1 fun hl => minimal i h.1 (.inr ⟨h.2, hl⟩)⟩⟩
    have inp : (F.filter fun i => w (i+1) = x ∧ L x (w i)) =
        (range k).filter fun i => w (i+1) = x ∧ L x (w i) := by
      ext i
      simp only [F, mem_filter, mem_range]
      exact ⟨fun h => ⟨frozen i h.1 (.inr h.2), h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    have inc : (F.filter fun i => w (i+1) = x ∧ ¬ L x (w i) ∧ ∀ j ∈ range i.succ, ¬ A x j) =
        (range k).filter fun i => w (i+1) = x ∧ ¬ L x (w i) := by
      ext i
      simp only [F, mem_filter, mem_range]
      exact ⟨fun ⟨hi, he, hL, h⟩ =>
          ⟨not_le.1 fun hki => h k (by omega) (hk.resolve_left (by omega)), he, hL⟩,
        fun ⟨hi, he, hL⟩ => ⟨by omega, he, hL, fun j hj ha => minimal j (by omega) (.inr ha)⟩⟩
    have parts := card_filter_add_card_filter_not
      (s := (range k).filter fun i => w (i+1) = x) fun i => L x (w i)
    simp only [filter_filter] at parts
    have tel := sum_range_sub' (fun i => if w i = x then (1:ℤ) else 0) k
    simp only [sum_sub_distrib, ← natCast_card_filter] at tel
    have eq : (E x : ℤ) ≤ D x + if w k = x then 1 else 0 := by
      dsimp only [E, D]
      rw [inc, out, inp]
      split_ifs at tel ⊢ <;> omega
    refine ⟨by split_ifs at eq <;> omega, fun ht => ?_⟩
    have hkn : k = n := kn.lt_or_eq.resolve_left fun h =>
      filter_eq_empty_iff.1 (card_eq_zero.1 (mem_filter.1 ht).2) (mem_range.2 h)
        (hk.resolve_left h.ne)
    have e : E x = G x := by
      dsimp only [E, G, F]
      rw [inc, hkn]
    rwa [e, hkn] at eq
  refine ⟨bal, fun x => (key x).1, ?_, ?_⟩
  · have := sum_le_sum (s := S) fun x _ => (key x).1
    rw [← Nat.cast_sum, sum_add_distrib, bal, sum_const, Nat.card_Icc, nsmul_eq_mul] at this
    omega
  · let Q := fun x => D x + (if w n = x then 1 else 0) + if x ∉ T then 1 else 0
    have total : ∑ x ∈ S, Q x ≤ ((S \ T).card : ℤ) + 1 := by
      simp only [Q, sum_add_distrib, bal, sum_ite_eq, sum_boole, ← sdiff_eq_filter]
      split <;> omega
    have pos (x : ℕ) : max (D x) 0 ≤ Q x := by
      have := (key x).1
      dsimp only [Q]
      by_cases ht : x ∈ T
      · have := (key x).2 ht
        split_ifs at this ⊢ <;> omega
      split_ifs <;> omega
    have g (x : ℕ) (hx : x ∈ T) : (G x : ℤ) ≤ Q x := by
      have := (key x).2 hx
      dsimp only [Q]
      split_ifs at this ⊢ <;> omega
    refine ⟨(sum_le_sum fun x _ => pos x).trans total, ?_⟩
    exact_mod_cast (sum_le_sum g).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun x _ _ => (le_max_right _ _).trans (pos x)).trans total)

end GreedyBudget

theorem OMA.solution : OMA.R_oeis_a067992_R4.H4 := GreedyBudget.budgets
