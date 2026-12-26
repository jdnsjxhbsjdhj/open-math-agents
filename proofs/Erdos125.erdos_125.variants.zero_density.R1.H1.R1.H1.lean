import OMAReductions.R_Erdos125_erdos_125_variants_zero_density_R1_H1_R1

open Nat Finset

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_zero_density_R1_H1_R1.H1 := by
  intro b n hb
  let block (m : ℕ) := (range m).filter fun x => (digits b x).toFinset ⊆ {0, 1}
  have bound (k : ℕ) : (block (b ^ k)).card ≤ 2 ^ k := by
    induction k with
    | zero =>
      exact (card_filter_le _ _).trans (by simp)
    | succ k ih =>
      -- Separate the least significant digit from the remaining word.
      calc
        _ ≤ (({0, 1} : Finset ℕ) ×ˢ block (b ^ k)).card := by
          apply card_le_card_of_injOn (fun x : ℕ => (x % b, x / b))
          · intro x hx
            obtain ⟨hr, hd⟩ := mem_filter.mp hx
            rw [mem_range, pow_succ] at hr
            have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hr
            apply mem_product.mpr
            by_cases hz : x = 0
            · subst x
              simp [block]
              <;> positivity
            rw [digits_def' hb (by omega : 0 < x), List.toFinset_cons] at hd
            exact ⟨hd (mem_insert_self _ _), mem_filter.mpr
              ⟨mem_range.mpr hq, fun _ h => hd (mem_insert_of_mem h)⟩⟩
          · intro x _ y _ he
            change (x % b, x / b) = (y % b, y / b) at he
            obtain ⟨hm, hq⟩ := Prod.mk.inj he
            calc
              x = x % b + b * (x / b) := (Nat.mod_add_div _ _).symm
              _ = y := by rw [hm, hq, Nat.mod_add_div]
        _ ≤ 2 ^ (k + 1) := by
          rw [card_product, pow_succ', show ({0, 1} : Finset ℕ).card = 2 by decide]
          exact Nat.mul_le_mul_left _ ih
  apply le_trans _ (bound (Nat.log b n + 1))
  apply card_le_card
  intro x hx
  obtain ⟨hr, hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans
    (Nat.lt_pow_succ_log_self hb n)), hd⟩
