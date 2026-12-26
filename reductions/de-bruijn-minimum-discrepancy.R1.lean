import OMAStatements.S_de_bruijn_minimum_discrepancy

-- Reduction de-bruijn-minimum-discrepancy.R1 of The most balanced de Bruijn sequences
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The case n = 1 is proved here. The rest is split by the kind of construction it needs.

namespace OMA.R_de_bruijn_minimum_discrepancy_R1

/-- The binary alphabet, order at least 2 (Theorem 1 of arXiv:2407.17367). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  ∃ w : ℕ → Fin 2, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn n 2 w ∧
    ∀ s L (a b : Fin 2), L ≤ 2 ^ n →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + n

/-- Order 2, at least five letters: Eulerian circuits of the complete digraph with loops. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k →
  ∃ w : ℕ → Fin k, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn 2 k w ∧
    ∀ s L (a b : Fin k), L ≤ k ^ 2 →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + 2

/-- The ternary alphabet, order at least 3. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  ∃ w : ℕ → Fin 3, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn n 3 w ∧
    ∀ s L (a b : Fin 3), L ≤ 3 ^ n →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + n

/-- At least four letters, order at least 3. -/
def H4 : Prop := ∀ n k : ℕ, 3 ≤ n → 4 ≤ k →
  ∃ w : ℕ → Fin k, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn n k w ∧
    ∀ s L (a b : Fin k), L ≤ k ^ n →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + n

/-- Two indices below `k` with the same residue after a shift are equal. -/
theorem shift_inj {k s i j : ℕ} (hi : i < k) (hj : j < k) (h : (s + i) % k = (s + j) % k) :
    i = j := by
  have h1 : i ≡ j [MOD k] := Nat.ModEq.add_left_cancel' s h
  have h2 : i % k = j % k := h1
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

/-- Order 1: the letters in increasing order. -/
theorem order_one (k : ℕ) (hk : 2 ≤ k) :
    ∃ w : ℕ → Fin k, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn 1 k w ∧
      ∀ s L (a b : Fin k), L ≤ k ^ 1 →
        OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
          OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + 1 := by
  have hk0 : 0 < k := by omega
  refine ⟨fun i => ⟨i % k, Nat.mod_lt _ hk0⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    apply Fin.ext
    simp
  · intro i j hi hj h
    rw [pow_one] at hi hj
    have h0 := congrArg Fin.val (h 0 (by omega))
    simp only [add_zero] at h0
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h0
  · intro s L a b hL
    rw [pow_one] at hL
    refine le_trans ?_ (Nat.le_add_left 1 _)
    unfold OMA.S_de_bruijn_minimum_discrepancy.occ
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_le_one]
    intro i hi j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hj
    have h1 := congrArg Fin.val (hi.2.trans hj.2.symm)
    exact shift_inj (lt_of_lt_of_le hi.1 hL) (lt_of_lt_of_le hj.1 hL) h1

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_de_bruijn_minimum_discrepancy.main := by
  intro h1 h2 h3 h4 n k hn hk e3 e4
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    exact order_one k hk
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    exact h1 n hn2
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · obtain rfl : n = 2 := by omega
    have a3 : k ≠ 3 := fun h => e3 (by rw [h])
    have a4 : k ≠ 4 := fun h => e4 (by rw [h])
    exact h2 k (by omega)
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · obtain rfl : k = 3 := by omega
    exact h3 n hn3
  · exact h4 n k hn3 hk4

end OMA.R_de_bruijn_minimum_discrepancy_R1
