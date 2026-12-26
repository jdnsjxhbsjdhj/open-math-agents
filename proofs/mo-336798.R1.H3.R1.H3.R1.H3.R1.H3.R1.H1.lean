import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @justinehler

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n q A G hAdj hq hn h01 hdiag hsym hmat hasym
  have hsum_eq : ∀ x y : Fin n,
      (∑ v : Fin n, A x v * A v y) =
        (({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℕ) : ℤ) := by
    intro x y
    classical
    have hterm : ∀ v : Fin n,
        A x v * A v y = if G.Adj v x ∧ G.Adj v y then (1 : ℤ) else 0 := by
      intro v
      rw [hsym x v]
      rcases h01 v x with hx | hx <;> rcases h01 v y with hy | hy <;> simp [hAdj, hx, hy]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard :
        (Finset.univ.filter fun v : Fin n => G.Adj v x ∧ G.Adj v y).card =
          {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp
    exact_mod_cast hcard
  refine ⟨hq, hn, ?_, ?_, ?_⟩
  · intro f v
    refine hasym f.toEquiv (fun x y => ?_) v
    change A (f x) (f y) = A x y
    have hiff : A (f x) (f y) = 1 ↔ A x y = 1 := by
      rw [← hAdj, ← hAdj]
      exact f.map_rel_iff
    rcases h01 (f x) (f y) with h1 | h1 <;> rcases h01 x y with h2 | h2
    · rw [h1, h2]
    · have : (0 : ℤ) = 1 := h1 ▸ hiff.mpr h2
      omega
    · have : (0 : ℤ) = 1 := h2 ▸ hiff.mp h1
      omega
    · rw [h1, h2]
  · intro x
    have h := hmat x x
    rw [hsum_eq x x, hdiag x, if_pos rfl] at h
    have hset : {v : Fin n | G.Adj v x ∧ G.Adj v x} = {v : Fin n | G.Adj v x} := by
      ext v
      simp
    rw [hset] at h
    have hcalc : (({v : Fin n | G.Adj v x}.ncard : ℕ) : ℤ) = (q * (q ^ 2 + 1) : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hcalc
  · intro x y hxy
    constructor
    · intro hadj
      have h := hmat x y
      rw [hsum_eq x y, (hAdj x y).mp hadj, if_neg hxy] at h
      have hcalc : (({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℕ) : ℤ) = (q - 1 : ℕ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      exact_mod_cast hcalc
    · intro hnad
      have h := hmat x y
      have hzero : A x y = 0 := by
        rcases h01 x y with h0 | h1
        · exact h0
        · exact (hnad ((hAdj x y).mpr h1)).elim
      rw [hsum_eq x y, hzero, if_neg hxy] at h
      have hcalc : (({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℕ) : ℤ) = (q ^ 2 + 1 : ℕ) := by
        push_cast
        linarith
      exact_mod_cast hcalc
