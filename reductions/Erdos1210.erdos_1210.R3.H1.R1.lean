import OMAReductions.R_Erdos1210_erdos_1210_R3

namespace OMA.R_Erdos1210_erdos_1210_R3_H1_R1

open Finset
/-- Each dyadic block contributes at most 1/(j+1)^2, even over all integers. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∑ p ∈ range N, 1 / ((p * (Nat.log 2 p + 1)^2 : ℕ) : ℝ) ≤ C

/- A deterministic shifted sieve sum. Each surviving a avoids all primes
with threshold at most its distance from n. -/
open Classical in
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    ∑ a ∈ (range n).filter (fun a => 1 ≤ a ∧ (n-a)^2 ≤ n ∧
      ∀ p : ℕ, p.Prime → p ∣ a → n-a < (p * (Nat.log 2 p + 1)^2 : ℕ)),
      1 / ((n : ℝ) - a) ≤
      (∑ p ∈ (range n).filter Prime, 1 / (p : ℝ)) + C

open Classical in
theorem main : H1 → H2 → OMA.R_Erdos1210_erdos_1210_R3.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨C + B, ?_⟩
  intro n A hA hcop
  let P := fun a : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ (p * (Nat.log 2 p + 1)^2 : ℕ) ≤ n-a
  let F := A.filter P
  let g := fun a : ℕ => if h : P a then h.choose else 0
  have hg : ∀ a ∈ F, (g a).Prime ∧ g a ∣ a ∧ (g a * (Nat.log 2 (g a) + 1)^2 : ℕ) ≤ n-a := by
    intro a ha
    have h : P a := (mem_filter.mp ha).2
    simp only [g, dif_pos h]
    exact h.choose_spec
  have inj : Set.InjOn g F := by
    intro a ha b hb e
    by_contra ne
    have hc := hcop a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne
    obtain ⟨hp, da, -⟩ := hg a ha
    have db := (hg b hb).2.1
    rw [← e] at db
    have d := Nat.dvd_gcd da db
    rw [hc.gcd_eq_one] at d
    exact hp.not_dvd_one d
  have small : ∑ a ∈ F, 1 / ((n : ℝ) - a) ≤ B := by
    calc
      _ ≤ ∑ a ∈ F, 1 / ((g a * (Nat.log 2 (g a) + 1)^2 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hp, -, ht⟩ := hg a ha
        have lt := (hA a (mem_filter.mp ha).1).2.1
        rw [← Nat.cast_sub lt.le]
        have pos := hp.pos
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht)
      _ = ∑ p ∈ F.image g, 1 / ((p * (Nat.log 2 p + 1)^2 : ℕ) : ℝ) := by
        rw [sum_image (fun _ ha _ hb e => inj ha hb e)]
      _ ≤ ∑ p ∈ range n, 1 / ((p * (Nat.log 2 p + 1)^2 : ℕ) : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
          obtain ⟨pos, lt, -⟩ := hA a (mem_filter.mp ha).1
          exact mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd pos (hg a ha).2.1) lt)
        · intros; positivity
      _ ≤ B := hB n
  rw [← sum_filter_add_sum_filter_not A P, ← add_assoc, add_comm _ B]
  refine add_le_add small (le_trans ?_ (hC n))
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    obtain ⟨pos, lt, sq, -⟩ := hA a ha
    exact mem_filter.mpr ⟨mem_range.mpr lt, pos, sq, fun p hp hd =>
      lt_of_not_ge (fun he => h ⟨p, hp, hd, he⟩)⟩
  · intro a ha _
    have lt : (a : ℝ) < n := by exact_mod_cast mem_range.mp (mem_filter.mp ha).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr lt.le)

end OMA.R_Erdos1210_erdos_1210_R3_H1_R1
