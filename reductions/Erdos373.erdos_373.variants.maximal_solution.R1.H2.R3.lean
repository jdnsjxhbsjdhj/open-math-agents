import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3

open scoped Nat

/-- Every prime in a product of factorials brings its entire factorial with it. -/
lemma prime_block (l : List ℕ) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ (l.map Nat.factorial).prod) :
    p ! ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons] at hd ⊢
    rcases hp.dvd_mul.mp hd with ha | hl
    · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp ha)) _
    · exact dvd_mul_of_dvd_right (ih hl) _

lemma prime_bound (l : List ℕ) (m : ℕ) (h : ∀ a ∈ l, m ≥ a)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ (l.map Nat.factorial).prod) : p ≤ m := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | hl
    · exact le_trans (hp.dvd_factorial.mp ha) (h a (by simp))
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) hl

/-- Classify consecutive products passing the prime factorial divisibility test.
The exceptional products come from the pairs ending at 25, 81 and 225. -/
def H1 : Prop := ∀ n a : ℕ, 16 < n → a < n - 1 →
  (∀ p : ℕ, p.Prime → p ∣ n ! / a ! → p ≤ a ∧ p ! ∣ n ! / a !) →
  n ! / a ! = 600 ∨ n ! / a ! = 6480 ∨ n ! / a ! = 50400

/-- Exclude the three exceptional products. This is a finite search because
each factor is at least two and no argument can exceed eight. -/
def H2 : Prop := ∀ l : List ℕ, (∀ b ∈ l, 1 < b) →
  (l.map Nat.factorial).prod ≠ 600 ∧
  (l.map Nat.factorial).prod ≠ 6480 ∧
  (l.map Nat.factorial).prod ≠ 50400

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1.H2 := by
  intro classify exclude
  rintro ⟨n, l⟩ hs
  change n ≤ 16
  by_contra! hn
  cases l with
  | nil =>
    have he : n ! = 1 := hs.1
    have hd := Nat.dvd_factorial (show 0 < n by omega) (le_refl n)
    rw [he] at hd
    exact absurd (Nat.le_of_dvd Nat.one_pos hd) (by omega)
  | cons a l =>
    obtain ⟨he, hsort, ha, hmin⟩ := hs
    change a < n - 1 at ha
    change n ! = a ! * (l.map Nat.factorial).prod at he
    have eq : n ! / a ! = (l.map Nat.factorial).prod := by
      rw [he, Nat.mul_div_cancel_left _ (Nat.factorial_pos a)]
    obtain ⟨hab, _⟩ := List.pairwise_cons.mp hsort
    have hx := classify n a hn ha (by
      rw [eq]
      intro p hp hd
      exact ⟨prime_bound l a hab p hp hd, prime_block l p hp hd⟩)
    rw [eq] at hx
    obtain ⟨h₁, h₂, h₃⟩ := exclude l (fun b hb => hmin b (List.mem_cons_of_mem _ hb))
    exact hx.elim h₁ (fun h => h.elim h₂ h₃)

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3
