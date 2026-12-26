import OMAReductions.R_Erdos1108_erdos_1108_parts_ii_R1

namespace OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H2_R2

/-- The standard square times squarefree cube decomposition of powerful numbers. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → a.Powerful → ∃ x b : ℕ, Squarefree b ∧ a = x^2 * b^3

/-- Bound the squarefree cube factors in the two admissible classes modulo 15. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b x : ℕ, Squarefree b → (b % 15 = 2 ∨ b % 15 = 8) →
    (∃ T : Finset ℕ, (∀ n ∈ T, 5 ≤ n) ∧
      ((x^2 * b^3) = 8 + ∑ n ∈ T, n.factorial ∨ (x^2 * b^3) = 32 + ∑ n ∈ T, n.factorial)) → b ≤ B

/-- For each fixed admissible factor, only finitely many square roots occur. -/
def H3 : Prop :=
  ∀ b : ℕ, Squarefree b → (b % 15 = 2 ∨ b % 15 = 8) →
    Set.Finite {x : ℕ | (∃ T : Finset ℕ, (∀ n ∈ T, 5 ≤ n) ∧
      ((x^2 * b^3) = 8 + ∑ n ∈ T, n.factorial ∨ (x^2 * b^3) = 32 + ∑ n ∈ T, n.factorial))}

lemma classes (x b : ℕ) (h : (∃ T : Finset ℕ, (∀ n ∈ T, 5 ≤ n) ∧
      ((x^2 * b^3) = 8 + ∑ n ∈ T, n.factorial ∨ (x^2 * b^3) = 32 + ∑ n ∈ T, n.factorial))) : b % 15 = 2 ∨ b % 15 = 8 := by
  obtain ⟨T, ht, he⟩ := h
  have hd : 15 ∣ ∑ n ∈ T, n.factorial := by
    apply Finset.dvd_sum
    intro n hn
    exact dvd_trans (show 15 ∣ Nat.factorial 5 by decide)
      (Nat.factorial_dvd_factorial (ht n hn))
  have hm : (x^2 * b^3) % 15 = 8 ∨ (x^2 * b^3) % 15 = 2 := by omega
  have key : ∀ u v : Fin 15, ((u.val^2 * v.val^3) % 15 = 8 ∨
      (u.val^2 * v.val^3) % 15 = 2) → v.val = 2 ∨ v.val = 8 := by decide
  apply key ⟨x % 15, by omega⟩ ⟨b % 15, by omega⟩
  simpa only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using hm

lemma tail_of_sum (S : Finset ℕ) (hp : ∀ n ∈ S, 0 < n)
    (h1 : 1 ∉ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) : (∃ T : Finset ℕ, (∀ n ∈ T, 5 ≤ n) ∧
      ((∑ n ∈ S, n.factorial) = 8 + ∑ n ∈ T, n.factorial ∨ (∑ n ∈ S, n.factorial) = 32 + ∑ n ∈ T, n.factorial)) := by
  refine ⟨S.filter (fun n => ¬ n < 5), fun n hn =>
    Nat.le_of_not_lt (Finset.mem_filter.mp hn).2, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n < 5)]
  have low : ∀ n ∈ S, n < 5 → n = 2 ∨ n = 3 ∨ n = 4 := by
    intro n hn hl
    have := hp n hn
    have : n ≠ 1 := by rintro rfl; contradiction
    omega
  by_cases h4 : 4 ∈ S
  · have hs : S.filter (fun n => n < 5) = {2, 3, 4} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => low n h.1 h.2, ?_⟩
      rintro (rfl | rfl | rfl) <;> simp [h2, h3, h4]
    right
    rw [hs, show (∑ n ∈ ({2, 3, 4} : Finset ℕ), n.factorial) = 32 by decide]
  · have hs : S.filter (fun n => n < 5) = {2, 3} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, hl⟩
        rcases low n hn hl with h | h | rfl
        · exact Or.inl h
        · exact Or.inr h
        · contradiction
      · rintro (rfl | rfl) <;> simp [h2, h3]
    left
    rw [hs, show (∑ n ∈ ({2, 3} : Finset ℕ), n.factorial) = 8 by decide]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1108_erdos_1108_parts_ii_R1.H2 := by
  rintro dec ⟨B, bound⟩ fixed
  let D := {b : ℕ | b ≤ B ∧ Squarefree b ∧ (b % 15 = 2 ∨ b % 15 = 8)}
  have fin : D.Finite := (Set.finite_Iic B).subset (fun _ h => h.1)
  refine (fin.biUnion (fun b hb => (fixed b hb.2.1 hb.2.2).image
    (fun x : ℕ => x^2 * b^3))).subset ?_
  rintro a ⟨S, hp, h1, h2, h3, rfl, ha⟩
  have ht := tail_of_sum S hp h1 h2 h3
  have pos : 0 < ∑ n ∈ S, n.factorial := by
    obtain ⟨T, _, he⟩ := ht
    omega
  obtain ⟨x, b, sf, he⟩ := dec _ pos ha
  rw [he] at ht ⊢
  have hc := classes x b ht
  exact Set.mem_iUnion₂.mpr ⟨b, ⟨bound b x sf hc ht, sf, hc⟩, x, ht, rfl⟩

end OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H2_R2
