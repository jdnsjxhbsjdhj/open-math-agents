import OMAReductions.R_Erdos422_erdos_422_R2

namespace OMA.R_Erdos422_erdos_422_R2_H1_R1

/-- Finite computation through term 14, keeping only the lower bounds needed
to control the sum of two small terms. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ i : ℕ+, (i : ℕ) ≤ 14 →
      f i ≠ 7 ∧
      (if (i : ℕ) ≤ 2 then 1 else if (i : ℕ) ≤ 3 then 2 else
       if (i : ℕ) ≤ 5 then 3 else if (i : ℕ) ≤ 6 then 4 else
       if (i : ℕ) ≤ 8 then 5 else if (i : ℕ) ≤ 11 then 6 else 8) ≤ (f i : ℕ)

/-- Adjacent terms cannot both approach the diagonal too closely.
Only their sum matters, and only up to the first drop below eight. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ n : ℕ+, 15 ≤ (n : ℕ) →
      (∀ i : ℕ+, 12 ≤ (i : ℕ) → i < n → 8 ≤ (f i : ℕ)) →
      (f (n - 1) : ℕ) + (f (n - 2) : ℕ) + 14 ≤ 2 * (n : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R2.H1 := by
  intro initial bound f hf
  have hp := initial f hf
  have tail (k : ℕ) (n : ℕ+) (hn : (n : ℕ) = k) (h12 : 12 ≤ k) :
      8 ≤ (f n : ℕ) := by
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      by_cases small : k ≤ 14
      · have h := (hp n (by omega)).2
        split_ifs at h <;> omega
      have prev (i : ℕ+) (hi : 12 ≤ (i : ℕ)) (hlt : i < n) : 8 ≤ (f i : ℕ) :=
        ih i (by rw [← hn]; exact hlt) i rfl hi
      have gap := bound f hf n (by omega) prev
      obtain ⟨ha, hb, eq⟩ := hf.2.2 n (by rw [← PNat.coe_lt_coe]; push_cast; omega)
      have indices (x : ℕ+) (hx : x < n) :
          n - x < n ∧ ((n - x : ℕ+) : ℕ) + x = (n : ℕ) := by
        rw [← PNat.coe_lt_coe, PNat.sub_coe, if_pos hx]
        have := x.pos
        rw [← PNat.coe_lt_coe] at hx
        omega
      obtain ⟨la, ea⟩ := indices _ ha
      obtain ⟨lb, eb⟩ := indices _ hb
      have low (i : ℕ+) (hi : i < n) :
          (1 ≤ (f i : ℕ)) ∧
          (2 < (i : ℕ) → 2 ≤ (f i : ℕ)) ∧
          (3 < (i : ℕ) → 3 ≤ (f i : ℕ)) ∧
          (5 < (i : ℕ) → 4 ≤ (f i : ℕ)) ∧
          (6 < (i : ℕ) → 5 ≤ (f i : ℕ)) ∧
          (8 < (i : ℕ) → 6 ≤ (f i : ℕ)) ∧
          (11 < (i : ℕ) → 8 ≤ (f i : ℕ)) := by
        by_cases h : (i : ℕ) ≤ 11
        · have hl := (hp i (by omega)).2
          split_ifs at hl <;> omega
        · have := prev i (by omega) hi
          omega
      have left := low _ la
      have right := low _ lb
      rw [eq, PNat.add_coe]
      omega
  refine ⟨7, ?_⟩
  intro i
  by_cases h : (i : ℕ) ≤ 14
  · exact (hp i h).1
  · have hi := tail i i rfl (by omega)
    intro he
    rw [he] at hi
    exact (by decide : ¬ 8 ≤ ((7 : ℕ+) : ℕ)) hi

end OMA.R_Erdos422_erdos_422_R2_H1_R1
