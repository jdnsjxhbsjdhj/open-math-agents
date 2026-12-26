import OMAStatements.S_oeis_a000188

open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a000188.main := by
  intro n hn
  let P (x : ℕ) := x * x % n = 0
  have hs : ((range n).filter P).card = ((Icc 1 n).filter P).card := by
    refine card_equiv (Equiv.swap 0 n) fun x => ?_
    simp [Equiv.swap_apply_def, P]
    split_ifs <;> simp_all <;> omega
  have hb {x k : ℕ} (h : n * k = x * x) : (1 ≤ x ∧ x ≤ n) ↔ (1 ≤ k ∧ k ≤ n) := by
    have e : k ≤ n ↔ x ≤ n := (Nat.mul_le_mul_left_iff hn).symm.trans (by rw [h, Nat.mul_self_le_mul_self_iff])
    have z := congrArg (· = 0) h
    simp [show n ≠ 0 by omega] at z
    omega
  have hd {x : ℕ} (hx : P x) : n * (x * x / n) = x * x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)
  change ((range n).filter P).card = _
  rw [hs]
  refine card_bij (fun x _ => x * x / n) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    exact ⟨(hb (hd hx.2)).mp hx.1, x, hd hx.2⟩
  · intro x hx y hy e
    apply Nat.pow_left_injective two_ne_zero
    simpa only [pow_two] using (hd (mem_filter.mp hx).2).symm.trans (e ▸ hd (mem_filter.mp hy).2)
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨x, hx⟩ := hk.2
    exact ⟨x, mem_filter.mpr ⟨mem_Icc.mpr ((hb hx).mpr hk.1), by simp [P, ← hx]⟩,
      by rw [← hx, Nat.mul_div_cancel_left _ hn]⟩
