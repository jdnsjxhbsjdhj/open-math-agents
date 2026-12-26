import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R2

namespace OMA.R_Erdos1065_erdos_1065_parts_ii_R2_H2_R1

open scoped Classical

/-- Lower sieve estimate along arbitrarily large scales. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ x : ℕ, N < x ∧ x ^ 3 / 2 < (let exps := Finset.range (Nat.log 2 x + 1);
     (exps ×ˢ (exps ×ˢ Finset.range (x ^ 3 + 1))).filter fun t =>
       x < t.2.2 ∧ (∀ d : ℕ, 1 < d → d ∣ t.2.2 → x < d) ∧
       Nat.Prime (2 ^ t.1 * 3 ^ t.2.1 * t.2.2 + 1)).card

/-- Upper estimate for the bilinear contribution. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ x : ℕ, N < x → ((let exps := Finset.range (Nat.log 2 x + 1);
     (exps ×ˢ (exps ×ˢ Finset.range (x ^ 3 + 1))).filter fun t =>
       x < t.2.2 ∧ (∀ d : ℕ, 1 < d → d ∣ t.2.2 → x < d) ∧
       Nat.Prime (2 ^ t.1 * 3 ^ t.2.1 * t.2.2 + 1)).filter (fun t : ℕ × ℕ × ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ t.2.2 = a * b)).card ≤ x ^ 3 / 2

/-- Three nonunit factors would exceed the cubic cutoff. -/
def H3 : Prop :=
  ∀ x n : ℕ, 1 < n → n ≤ x ^ 3 → (∀ d : ℕ, 1 < d → d ∣ n → x < d) → ¬ n.Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b

lemma factor_bound : H3 := by
  intro x n hn hcut hr hnp
  obtain ⟨a, ha, b, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hb : 1 < b := by
    by_contra! h
    interval_cases b <;> simp_all
  refine ⟨a, b, ha, ?_, rfl⟩
  by_contra hbp
  obtain ⟨c, hc, d, rfl⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hd : 1 < d := by
    by_contra! h
    interval_cases d <;> simp_all
  have hax := hr a ha.one_lt (dvd_mul_right _ _)
  have hcx := hr c hc.one_lt (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hdx := hr d hd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hlt := Nat.mul_lt_mul_of_lt_of_lt hax (Nat.mul_lt_mul_of_lt_of_lt hcx hdx)
  exact (not_lt_of_ge hcut) (by simpa [pow_succ, mul_assoc] using hlt)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1065_erdos_1065_parts_ii_R2.H2 := by
  classical
  intro lower upper factor p _
  obtain ⟨N, hN⟩ := upper
  obtain ⟨x, hx, hcount⟩ := lower (max N (max p 1))
  let C := (let exps := Finset.range (Nat.log 2 x + 1);
     (exps ×ˢ (exps ×ˢ Finset.range (x ^ 3 + 1))).filter fun t =>
       x < t.2.2 ∧ (∀ d : ℕ, 1 < d → d ∣ t.2.2 → x < d) ∧
       Nat.Prime (2 ^ t.1 * 3 ^ t.2.1 * t.2.2 + 1))
  let P := C.filter (fun t : ℕ × ℕ × ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ t.2.2 = a * b)
  have hcard : P.card < C.card := lt_of_le_of_lt (hN x (by omega)) hcount
  obtain ⟨⟨k, l, n⟩, ht, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hbox, hnx, hr, hp⟩ := Finset.mem_filter.mp ht
  change x < n at hnx
  have hcut : n ≤ x ^ 3 := by
    simpa using (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).2
  have hn : n.Prime := by
    by_contra h
    exact hout (Finset.mem_filter.mpr ⟨ht, factor x n (by omega) hcut hr h⟩)
  refine ⟨2 ^ k * 3 ^ l * n + 1, ⟨n, k, l, hp, hn, rfl⟩, ?_⟩
  have hle : n ≤ 2 ^ k * 3 ^ l * n := Nat.le_mul_of_pos_left n (by positivity)
  omega

end OMA.R_Erdos1065_erdos_1065_parts_ii_R2_H2_R1
