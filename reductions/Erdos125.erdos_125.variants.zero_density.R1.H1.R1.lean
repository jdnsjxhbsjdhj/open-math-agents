import OMAReductions.R_Erdos125_erdos_125_variants_zero_density_R1

namespace OMA.R_Erdos125_erdos_125_variants_zero_density_R1_H1_R1

open Nat Pointwise Filter
open scoped Topology

/-- Count the possible binary words up to the maximum digit length. -/
def H1 : Prop :=
  ∀ b n : ℕ, 2 ≤ b → ((Finset.range n).filter fun x => (digits b x).toFinset ⊆ {0, 1}).card ≤ 2 ^ (Nat.log b n + 1)

/-- For each fixed multiple of the mean representation budget, the positive
fibres below that cutoff occupy a vanishing fraction of the interval. -/
def H2 : Prop :=
  let block (b n : ℕ) : Finset ℕ :=
    (Finset.range n).filter fun x => (digits b x).toFinset ⊆ {0, 1}
  let pairs (n : ℕ) := (block 3 n) ×ˢ (block 4 n)
  let reps (n x : ℕ) : ℕ :=
    ((pairs n).filter fun p => p.1 + p.2 = x).card
  let budget (n : ℕ) : ℕ :=
    2 ^ (Nat.log 3 n + 1) * 2 ^ (Nat.log 4 n + 1)
  let light (n : ℕ) (c : ℝ) : Finset ℕ :=
    (Finset.range n).filter fun x => 0 < reps n x ∧
      c * n * reps n x ≤ (budget n : ℝ)
  ∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ((light n c).card : ℝ) ≤ δ * n

theorem main : H1 → H2 → OMA.R_Erdos125_erdos_125_variants_zero_density_R1.H1 := by
  intro h₁ h₂
  let block (b n : ℕ) : Finset ℕ :=
    (Finset.range n).filter fun x => (digits b x).toFinset ⊆ {0, 1}
  let pairs (n : ℕ) := (block 3 n) ×ˢ (block 4 n)
  let reps (n x : ℕ) : ℕ :=
    ((pairs n).filter fun p => p.1 + p.2 = x).card
  let budget (n : ℕ) : ℕ :=
    2 ^ (Nat.log 3 n + 1) * 2 ^ (Nat.log 4 n + 1)
  let light (n : ℕ) (c : ℝ) : Finset ℕ :=
    (Finset.range n).filter fun x => 0 < reps n x ∧
      c * n * reps n x ≤ (budget n : ℝ)
  let S : Set ℕ := {x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}} +
    {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}
  suffices Tendsto (fun n => S.partialDensity Set.univ n) atTop (𝓝 0) from
    this.limsup_eq
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (by unfold Set.partialDensity; positivity)
  intro ε hε
  let c := ε / 3
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [h₂ c hc c hc, eventually_gt_atTop 0] with n hl hn
  let T := (Finset.range n).filter fun x => (budget n : ℝ) < c * n * reps n x
  have hsum : ∑ x ∈ T, reps n x ≤ budget n := by
    unfold reps
    rw [Finset.sum_card_fiberwise_eq_card_filter (pairs n) T (fun p => p.1 + p.2)]
    refine Finset.card_filter_le _ _ |>.trans ?_
    unfold pairs budget
    rw [Finset.card_product]
    exact Nat.mul_le_mul (h₁ 3 n (by decide)) (h₁ 4 n (by decide))
  have ht : (T.card : ℝ) ≤ c * n := by
    have hb : (0 : ℝ) < budget n := by unfold budget; positivity
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = ∑ _x ∈ T, (budget n : ℝ) := by simp
      _ ≤ ∑ x ∈ T, c * n * reps n x := by
        exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)
  have sub : S ∩ Set.Iio n ⊆ (↑(light n c ∪ T) : Set ℕ) := by
    rintro x ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
    change a + b < n at hx
    have hp : 0 < reps n (a + b) := by
      apply Finset.card_pos.mpr
      refine ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩
    apply Finset.mem_union.mpr
    rcases le_or_gt (c * n * reps n (a + b)) (budget n : ℝ) with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hp, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h⟩)
  have bound := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at bound
  have hcard : ((S ∩ Set.Iio n).ncard : ℝ) ≤ (light n c).card + (T.card : ℝ) := by
    exact_mod_cast bound.trans (Finset.card_union_le _ _)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr
  exact hcard.trans_lt ((add_le_add hl ht).trans_lt (by unfold c; nlinarith [show 0 < ε * n by positivity]))

end OMA.R_Erdos125_erdos_125_variants_zero_density_R1_H1_R1
