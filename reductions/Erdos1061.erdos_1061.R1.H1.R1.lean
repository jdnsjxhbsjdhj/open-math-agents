import OMAReductions.R_Erdos1061_erdos_1061_R1

namespace OMA.R_Erdos1061_erdos_1061_R1_H1_R1

open Filter Erdos1061
open scoped ArithmeticFunction.sigma

/-- Strip all common factors that are coprime to the remaining triple.
Multiplicativity of σ preserves the equation under such scaling.
Exact partition by seed, with the multiplier bounded by the available size. -/
def H1 : Prop :=
  let Seed := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧
      σ 1 p.1 + σ 1 p.2 = σ 1 (p.1 + p.2) ∧
      ∀ d a b : ℕ, p.1 = d * a → p.2 = d * b → Nat.Coprime d (a * b * (a + b)) → d = 1}
  let size (p : Seed) : ℕ := p.val.1 + p.val.2
  let period (p : Seed) : ℕ := p.val.1 * p.val.2 * size p
  let count (m : ℕ) (y : ℝ) : ℝ :=
    ((Finset.Icc 1 ⌊y⌋₊).filter fun d => Nat.Coprime d m).card
  ∀ x : ℝ, 0 < x → S x = ∑' p : Seed, count (period p) (x / size p)

/-- The arithmetic sparsity estimate, independent of the multiplier counts. -/
def H2 : Prop :=
  let Seed := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧
      σ 1 p.1 + σ 1 p.2 = σ 1 (p.1 + p.2) ∧
      ∀ d a b : ℕ, p.1 = d * a → p.2 = d * b → Nat.Coprime d (a * b * (a + b)) → d = 1}
  let size (p : Seed) : ℕ := p.val.1 + p.val.2
  Summable (fun p : Seed => 1 / (size p : ℝ))

/-- Elementary periodic counting for a single fixed modulus. -/
def H3 : Prop :=
  let count (m : ℕ) (y : ℝ) : ℝ :=
    ((Finset.Icc 1 ⌊y⌋₊).filter fun d => Nat.Coprime d m).card
  ∀ m : ℕ, 0 < m → Tendsto (fun y : ℝ => count m y / y) atTop
    (nhds ((Nat.totient m : ℝ) / m))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1061_erdos_1061_R1.H1 := by
  intro partition sparse periodic
  let Seed := {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧
      σ 1 p.1 + σ 1 p.2 = σ 1 (p.1 + p.2) ∧
      ∀ d a b : ℕ, p.1 = d * a → p.2 = d * b → Nat.Coprime d (a * b * (a + b)) → d = 1}
  let size (p : Seed) : ℕ := p.val.1 + p.val.2
  let period (p : Seed) : ℕ := p.val.1 * p.val.2 * size p
  let count (m : ℕ) (y : ℝ) : ℝ :=
    ((Finset.Icc 1 ⌊y⌋₊).filter fun d => Nat.Coprime d m).card
  have size_pos (p : Seed) : 0 < (size p : ℝ) := by
    have h : 0 < size p := Nat.add_pos_left p.property.1 _
    exact_mod_cast h
  have count_le (m : ℕ) (y : ℝ) (hy : 0 ≤ y) : count m y ≤ y := by
    apply le_trans _ (Nat.floor_le hy)
    unfold count
    norm_cast
    apply le_trans (Finset.card_filter_le _ _)
    simp [Nat.card_Icc]
  let f (x : ℝ) (p : Seed) := count (period p) (x / size p) / x
  let g (p : Seed) := ((Nat.totient (period p) : ℝ) / period p) / size p
  have pointwise : ∀ p : Seed, Tendsto (fun x => f x p) atTop (nhds (g p)) := by
    intro p
    have ha := p.property.1
    have hb := p.property.2.1
    have hm : 0 < period p := by
      unfold period size
      positivity
    have hs := size_pos p
    have ht : Tendsto (fun x : ℝ => x / size p) atTop atTop :=
      tendsto_id.atTop_div_const hs
    refine (((periodic _ hm).comp ht).div_const (size p : ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change count (period p) (x / size p) / (x / size p) / size p = f x p
    rw [div_div, div_mul_cancel₀ _ hs.ne']
  have bound : ∀ᶠ x : ℝ in atTop, ∀ p : Seed, ‖f x p‖ ≤ 1 / (size p : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    intro p
    have hs := size_pos p
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold count; positivity)]
    refine (div_le_div_of_nonneg_right (count_le _ _ (by positivity)) hx.le).trans ?_
    rw [div_right_comm, div_self hx.ne']
  refine ⟨∑' p, g p, (tendsto_tsum_of_dominated_convergence
    (f := f) sparse pointwise bound).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [f]
  rw [tsum_div_const, partition x hx]

end OMA.R_Erdos1061_erdos_1061_R1_H1_R1
