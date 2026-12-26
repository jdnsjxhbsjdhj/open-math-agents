import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2

open Nat

theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.H1
  intro block b k hb
  have pos : 0 < b := by omega
  induction k with
  | zero => simp [block, Finset.filter_singleton]
  | succ k ih =>
    let pairs := block b k ×ˢ Finset.range 2
    have split (x : ℕ) : x ∈ block b (k + 1) ↔ (x / b, x % b) ∈ pairs := by
      simp only [pairs, block, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        pow_succ, Nat.div_lt_iff_lt_mul pos]
      by_cases hx : x = 0
      · simp [hx]
      rw [digits_def' hb (Nat.pos_of_ne_zero hx)]
      simp only [List.toFinset_cons, Finset.insert_subset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      rw [show (x % b = 0 ∨ x % b = 1) ↔ x % b < 2 by omega]
      tauto
    calc
      _ = pairs.card := by
        apply Finset.card_bij (fun x _ => (x / b, x % b))
        · exact fun x hx => (split x).mp hx
        · intro x _ y _ h
          obtain ⟨hd, hm⟩ := Prod.mk.inj h
          calc
            x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
            _ = y := by rw [hd, hm, Nat.mod_add_div]
        · rintro ⟨q, r⟩ hp
          have hr : r < b := lt_of_lt_of_le
            (Finset.mem_range.mp (Finset.mem_product.mp hp).2) hb
          have eq : ((r + b * q) / b, (r + b * q) % b) = (q, r) := by
            simp [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
          exact ⟨r + b * q, (split _).mpr (eq.symm ▸ hp), eq⟩
      _ = _ := by rw [Finset.card_product, Finset.card_range, ih, pow_succ]
