import OMAReductions.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1

open Finset
open scoped Classical
namespace OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R2

/-- Evaluate the signed area of the fixed twelve-block pattern. -/
def H1 : Prop :=
  let pattern (w x : ℕ) : Bool :=
    let b := (x - 1) / (2*w)
    b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520)
  let spin (b : Bool) : ℝ := if b then -1 else 1
  let edges (n : ℕ) : Finset (ℕ × ℕ) :=
    ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
        p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1 + n)
  let energy (n : ℕ) (f : ℕ → ℝ) : ℝ :=
    ∑ p ∈ edges n, f p.1 * f p.2
  let base (w x : ℕ) : ℝ := spin (pattern w x)
  ∀ w : ℕ, 1 ≤ w →
  energy (1096*w) (base w) ≤ -43840 * (w : ℝ)^2

/-- One-sided box-constrained quadratic bound. Fractional spins are allowed. -/
def H2 : Prop :=
  let pattern (w x : ℕ) : Bool :=
    let b := (x - 1) / (2*w)
    b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520)
  let spin (b : Bool) : ℝ := if b then -1 else 1
  let edges (n : ℕ) : Finset (ℕ × ℕ) :=
    ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
        p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1 + n)
  let energy (n : ℕ) (f : ℕ → ℝ) : ℝ :=
    ∑ p ∈ edges n, f p.1 * f p.2
  let base (w x : ℕ) : ℝ := spin (pattern w x)
  ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℕ, 1 ≤ w → ∀ f : ℕ → ℝ,
  (∀ x : ℕ, |f x| ≤ 1) →
  (1096*w : ℕ) ≤ 5 * ∑ x ∈ Icc 1 (1096*w), base w x * f x →
  -43840 * (w : ℝ)^2 - K * (1096*w : ℕ) ≤ energy (1096*w) f

theorem main : H1 → H2 → OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1.H1 := by
  let pattern (w x : ℕ) : Bool :=
    let b := (x - 1) / (2*w)
    b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520)
  let spin (b : Bool) : ℝ := if b then -1 else 1
  let edges (n : ℕ) : Finset (ℕ × ℕ) :=
    ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
        p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1 + n)
  let energy (n : ℕ) (f : ℕ → ℝ) : ℝ :=
    ∑ p ∈ edges n, f p.1 * f p.2
  let base (w x : ℕ) : ℝ := spin (pattern w x)
  have unit : ∀ b : Bool, |spin b| = 1 := by intro b; cases b <;> simp [spin]
  intro href hbound
  obtain ⟨K, hK, bound⟩ := hbound
  refine ⟨K/2, by positivity, ?_⟩
  intro w hw d
  let n := 1096*w
  let t := ((Icc 1 n).filter fun x => d x = true).card
  change 5 * min t (n-t) ≤ 2*n → _
  intro h
  let f := fun x => base w x * spin (d x)
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    simp [f, base, abs_mul, unit]
  have corr : (∑ x ∈ Icc 1 n, base w x * f x) = (n : ℝ) - 2*t := by
    calc
      _ = ∑ x ∈ Icc 1 n, ((1 : ℝ) - 2 * (if d x then 1 else 0)) := by
        apply sum_congr rfl
        intro x _
        unfold f base
        cases pattern w x <;> cases d x <;> norm_num [spin]
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, sum_boole]
        simp [t, Nat.card_Icc]
  have low : -43840 * (w : ℝ)^2 - K * n ≤ energy n f := by
    rcases le_total t (n-t) with ht | ht
    · rw [min_eq_left ht] at h
      have hh : 5 * (t : ℝ) ≤ 2*n := by exact_mod_cast h
      apply bound w hw f hf
      rw [corr]
      linarith
    · have hh : 3 * (n : ℝ) ≤ 5*t := by
        exact_mod_cast (show 3*n ≤ 5*t by omega)
      have he : energy n (fun x => -f x) = energy n f := by simp [energy]
      rw [← he]
      apply bound w hw (fun x => -f x) (by simpa using hf)
      simp only [mul_neg, sum_neg_distrib, corr]
      linarith
  have hi : energy n (base w) ≤ -43840 * (w : ℝ)^2 := href w hw
  have hd : energy n (base w) - energy n f =
      2 * ((∑ p ∈ edges n, (if d p.1 = d p.2 then 0 else
        if pattern w p.1 = pattern w p.2 then 1 else -1 : ℤ) : ℤ) : ℝ) := by
    unfold energy f base
    rw [← sum_sub_distrib, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p _
    cases d p.1 <;> cases d p.2 <;> cases pattern w p.1 <;> cases pattern w p.2 <;>
      norm_num [spin]
  apply (show ∀ a : ℝ, 2*a ≤ K*n → a ≤ K/2*n from fun a ha => by linarith)
  rw [← hd]
  linarith

end OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R2
