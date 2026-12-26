import OMAReductions.R_Erdos145_erdos_145_R2_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R2_H2_R1.H1 := by
  intro a k h
  let B (d : ℕ) := (Ioo 0 k).filter fun i => d^2 ∣ a+i
  have count (d : ℕ) (hd : 0 < d) :
      ((B d).card : ℝ) ≤ (k : ℝ) / (d : ℝ)^2 + 1 := by
    let q := d^2
    have hq : 0 < q := by unfold q; positivity
    have hc : (B d).card ≤ (Ioc (a/q) ((a+k)/q)).card := by
      apply card_le_card_of_injOn (fun i => (a+i)/q)
      · intro i hi
        have hi' := (mem_Ioo.mp (mem_filter.mp hi).1).2
        have eq : q*((a+i)/q) = a+i := Nat.mul_div_cancel' (mem_filter.mp hi).2
        have pos := (mem_Ioo.mp (mem_filter.mp hi).1).1
        refine mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
        by_contra! hn
        have := (Nat.mul_le_mul_left q hn).trans (Nat.mul_div_le a q)
        omega
      · intro i hi j hj e
        change (a+i)/q = (a+j)/q at e
        have eq := congrArg (fun t => q*t) e
        rw [Nat.mul_div_cancel' (show q ∣ a+i from (mem_filter.mp hi).2),
          Nat.mul_div_cancel' (show q ∣ a+j from (mem_filter.mp hj).2)] at eq
        omega
    rw [Nat.card_Ioc] at hc
    have mono : a/q ≤ (a+k)/q := Nat.div_le_div_right (by omega)
    have mul := Nat.mul_le_mul_left q
      (show (B d).card + a/q ≤ (a+k)/q by omega)
    rw [Nat.mul_add] at mul
    have bound : (B d).card * q ≤ k + q := by
      have := Nat.mod_add_div a q
      have := Nat.mod_lt a hq
      have up := Nat.mul_div_le (a+k) q
      rw [Nat.mul_comm]
      omega
    have cast : ((B d).card : ℝ) * (d : ℝ)^2 ≤ k + (d : ℝ)^2 := by
      unfold q at bound
      exact_mod_cast bound
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith
  have cover (n : ℕ) : ∃ S : Finset ℕ,
      (∀ d : ℕ, 2 ≤ d → d ≤ n+2 → B d ⊆ S) ∧
      (S.card : ℝ) + k / ((n : ℝ)+2) ≤ 3*(k : ℝ)/4 + n + 1 := by
    induction n with
    | zero =>
      refine ⟨B 2, ?_, ?_⟩
      · intro d hd he
        have : d = 2 := by omega
        rw [this]
      have c := count 2 (by decide)
      norm_num at c ⊢
      linarith
    | succ n ih =>
      obtain ⟨S, hs, hb⟩ := ih
      refine ⟨S ∪ B (n+3), ?_, ?_⟩
      · intro d hd he
        by_cases e : d = n+3
        · subst d
          exact subset_union_right
        exact (hs d hd (by omega)).trans subset_union_left
      have u := Nat.cast_le (α := ℝ) |>.mpr (card_union_le S (B (n+3)))
      have c := count (n+3) (by omega)
      push_cast at u c ⊢
      have step : (k : ℝ) / ((n : ℝ)+3)^2 + k / ((n : ℝ)+3) ≤ k / ((n : ℝ)+2) := by
        field_simp
        nlinarith
      rw [show (n : ℝ)+1+2 = n+3 by ring]
      linarith
  obtain ⟨S, hs, hb⟩ := cover (k.sqrt - 2)
  let L := (Ioo 0 k).filter fun i => ∃ d : ℕ, k < d^2 ∧ d^2 ∣ a+i
  have sub : Ioo 0 k ⊆ S ∪ L := by
    intro i hi
    obtain ⟨hp, hk⟩ := mem_Ioo.mp hi
    have bad := h i hp hk
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨d, hd, div⟩ := bad
    rw [← pow_two] at div
    by_cases e : k < d^2
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, d, e, div⟩)
    have := Nat.le_sqrt'.mpr (le_of_not_gt e)
    exact mem_union_left _ (hs d hd.two_le (by omega) (mem_filter.mpr ⟨hi, div⟩))
  have cg := (card_le_card sub).trans (card_union_le S L)
  rw [Nat.card_Ioo] at cg
  change k ≤ 8 * L.card + 32
  by_cases hk : k ≤ 32
  · omega
  have g : (k : ℝ) ≤ S.card + (L.card : ℝ) + 1 := by exact_mod_cast (show k ≤ S.card + L.card + 1 by omega)
  have sq : (k.sqrt : ℝ)^2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
  have t : ((k.sqrt - 2 : ℕ) : ℝ) ≤ k.sqrt := by exact_mod_cast Nat.sub_le k.sqrt 2
  have p : (0 : ℝ) ≤ k / (((k.sqrt - 2 : ℕ) : ℝ)+2) := by positivity
  suffices (k : ℝ) ≤ 8 * (L.card : ℝ) + 32 by exact_mod_cast this
  nlinarith [sq_nonneg ((k.sqrt : ℝ) - 4)]
