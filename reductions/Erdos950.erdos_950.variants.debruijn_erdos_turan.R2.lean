import FormalConjectures.ErdosProblems.«950»
import Mathlib.NumberTheory.Chebyshev

/-! Reduction by splitting at a fixed lag cutoff. Credit: @bigdegenenergy. -/
namespace OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R2

open Filter Finset Asymptotics
open scoped BigOperators Topology

/-- For each fixed positive lag cutoff, both normalized short-lag moments vanish. -/
def H1 : Prop :=
  ∀ B : ℕ, 0 < B →
    let b : ℕ → ℝ := fun n ↦
      ∑ p ∈ (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B), 1 / ((n : ℝ) - p)
    Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n) / (x : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n ^ 2) / (x : ℝ)) atTop (𝓝 0)

/-- Beyond each fixed positive lag cutoff, the normalized first moment tends to one. -/
def H2 : Prop :=
  ∀ B : ℕ, 0 < B →
    let g : ℕ → ℝ := fun n ↦ Erdos950.f n -
      ∑ p ∈ (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B), 1 / ((n : ℝ) - p)
    Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, g n) / (x : ℝ)) atTop (𝓝 1)

/-- One-sided second moment for the long lags (limsup at most one). -/
def H3 : Prop :=
  ∀ B : ℕ, 0 < B →
    let g : ℕ → ℝ := fun n ↦ Erdos950.f n -
      ∑ p ∈ (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B), 1 / ((n : ℝ) - p)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (∑ n ∈ range x, g n ^ 2) / (x : ℝ) ≤ 1 + ε

lemma prime_density_zero :
    Tendsto (fun x : ℕ ↦ (x.primesBelow.card : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hlog := (Real.tendsto_log_atTop.comp hcast).inv_tendsto_atTop.const_mul (Real.log 4 + 1)
  simp only [mul_zero] at hlog
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ hlog
  filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with x hx hx0
  have hc : (0 : ℝ) < x := by exact_mod_cast hx0
  have hp : x.primesBelow.card ≤ x.primeCounting := by
    rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.monotone_primeCounting' (Nat.le_succ x)
  have hbound : (x.primeCounting : ℝ) ≤ (Real.log 4 + 1) * (x : ℝ) / Real.log x := by
    simpa only [Function.comp_apply, Nat.floor_natCast] using hx
  apply (div_le_iff₀ hc).2
  calc
    (x.primesBelow.card : ℝ) ≤ (x.primeCounting : ℝ) := by exact_mod_cast hp
    _ ≤ (Real.log 4 + 1) * (x : ℝ) / Real.log x := hbound
    _ = ((Real.log 4 + 1) * (Real.log x)⁻¹) * (x : ℝ) := by
      rw [div_eq_mul_inv]
      ring

/-- Chebyshev's prime-counting bound proves the fixed-cutoff special case. -/
theorem bounded_lag : H1 := by
  intro B _
  let b : ℕ → ℝ := fun n ↦
    ∑ p ∈ (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B), 1 / ((n : ℝ) - p)
  change Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n) / (x : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n ^ 2) / (x : ℝ)) atTop (𝓝 0)
  have hw (n p : ℕ) (hp : p < n) :
      0 ≤ 1 / ((n : ℝ) - p) ∧ 1 / ((n : ℝ) - p) ≤ 1 := by
    have h : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hp
    have hden : 0 < (n : ℝ) - p := by linarith
    exact ⟨by positivity, (div_le_iff₀ hden).2 (by linarith)⟩
  have hb0 (n : ℕ) : 0 ≤ b n := by
    apply sum_nonneg
    intro p hp
    exact (hw n p (Nat.lt_of_mem_primesBelow (mem_filter.mp hp).1)).1
  have hbB (n : ℕ) : b n ≤ (B : ℝ) := by
    let s := (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B)
    have hs (p : ℕ) (hp : p ∈ s) : p < n ∧ n - p ≤ B :=
      ⟨Nat.lt_of_mem_primesBelow (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    have hcard : s.card ≤ (range B).card := by
      refine card_le_card_of_injOn (fun p ↦ n - p - 1) ?_ ?_
      · intro p hp
        have hh := hs p hp
        change n - p - 1 ∈ range B
        rw [mem_range]
        omega
      · intro p hp q hq heq
        have hh := hs p hp
        have hh' := hs q hq
        dsimp at heq
        omega
    calc
      b n ≤ ∑ p ∈ s, (1 : ℝ) := sum_le_sum fun p hp ↦ (hw n p (hs p hp).1).2
      _ = (s.card : ℝ) := by simp
      _ ≤ (B : ℝ) := by exact_mod_cast (card_range B ▸ hcard)
  have hsum (x : ℕ) : (∑ n ∈ range x, b n) ≤ (B : ℝ) * x.primesBelow.card := by
    let w : ℕ → ℕ → ℝ := fun n p ↦ if p < n ∧ n - p ≤ B then 1 else 0
    have hrow (n : ℕ) (hn : n ∈ range x) : b n ≤ ∑ p ∈ x.primesBelow, w n p := by
      let s := (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B)
      have hs : s ⊆ x.primesBelow :=
        (filter_subset ..).trans (Nat.primesBelow_mono (mem_range.mp hn).le)
      calc
        b n ≤ ∑ p ∈ s, w n p := by
          apply sum_le_sum
          intro p hp
          have hpn := Nat.lt_of_mem_primesBelow (mem_filter.mp hp).1
          have hc : p < n ∧ n - p ≤ B := ⟨hpn, (mem_filter.mp hp).2⟩
          rw [show w n p = 1 from if_pos hc]
          exact (hw n p hpn).2
        _ ≤ ∑ p ∈ x.primesBelow, w n p := by
          apply sum_le_sum_of_subset_of_nonneg hs
          intro p _ _
          dsimp [w]
          split <;> positivity
    have hcol (p : ℕ) : (∑ n ∈ range x, w n p) ≤ (B : ℝ) := by
      let s := (range x).filter (fun n ↦ p < n ∧ n - p ≤ B)
      have hs (n : ℕ) (hn : n ∈ s) : p < n ∧ n - p ≤ B := (mem_filter.mp hn).2
      have hcard : s.card ≤ (range B).card := by
        refine card_le_card_of_injOn (fun n ↦ n - p - 1) ?_ ?_
        · intro n hn
          have hh := hs n hn
          change n - p - 1 ∈ range B
          rw [mem_range]
          omega
        · intro n hn m hm heq
          have hh := hs n hn
          have hh' := hs m hm
          dsimp at heq
          omega
      have heq : (∑ n ∈ range x, w n p) = (s.card : ℝ) := by
        simp only [w, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, s]
      rw [heq]
      exact_mod_cast (card_range B ▸ hcard)
    calc
      (∑ n ∈ range x, b n) ≤ ∑ n ∈ range x, ∑ p ∈ x.primesBelow, w n p := sum_le_sum hrow
      _ = ∑ p ∈ x.primesBelow, ∑ n ∈ range x, w n p := sum_comm
      _ ≤ ∑ p ∈ x.primesBelow, (B : ℝ) := sum_le_sum fun p _ ↦ hcol p
      _ = (B : ℝ) * x.primesBelow.card := by simp [mul_comm]
  have hlim := prime_density_zero.const_mul (B : ℝ)
  simp only [mul_zero] at hlim
  have hmean : Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n) / (x : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun x ↦ div_nonneg (sum_nonneg fun n _ ↦ hb0 n) (by positivity))
      (fun x ↦ ?_) hlim
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hsum x) (by positivity)
  refine ⟨hmean, ?_⟩
  have hlim2 := hmean.const_mul (B : ℝ)
  simp only [mul_zero] at hlim2
  refine squeeze_zero (fun x ↦ by positivity) (fun x ↦ ?_) hlim2
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun n _ ↦ by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hbB n) (hb0 n)

lemma centered_moment (u : ℕ → ℝ) (x : ℕ) (hx : 0 < x) :
    (∑ n ∈ range x, (u n - 1) ^ 2) / (x : ℝ) =
      (∑ n ∈ range x, u n ^ 2) / (x : ℝ) -
        2 * ((∑ n ∈ range x, u n) / (x : ℝ)) + 1 := by
  have hcast : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [sub_sq, one_pow, mul_one, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- Centering at one makes the second-moment comparison a sum of nonnegative squares. -/
theorem main : H1 → H2 → H3 → type_of% @Erdos950.erdos_950.variants.debruijn_erdos_turan := by
  intro h1 h2 h3
  let B : ℕ := 4
  have hB : 0 < B := by decide
  let b : ℕ → ℝ := fun n ↦
    ∑ p ∈ (Nat.primesBelow n).filter (fun p ↦ n - p ≤ B), 1 / ((n : ℝ) - p)
  let g : ℕ → ℝ := fun n ↦ Erdos950.f n - b n
  obtain ⟨hb, hb2⟩ :
      Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n) / (x : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, b n ^ 2) / (x : ℝ)) atTop (𝓝 0) := h1 B hB
  have hg : Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, g n) / (x : ℝ)) atTop (𝓝 1) := h2 B hB
  have hg2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (∑ n ∈ range x, g n ^ 2) / (x : ℝ) ≤ 1 + ε := h3 B hB
  have hf : ∀ n, Erdos950.f n = g n + b n := fun n ↦ (sub_add_cancel _ _).symm
  have hpos : ∀ᶠ x : ℕ in atTop, 0 < x := eventually_gt_atTop 0
  have hm : Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, Erdos950.f n) / (x : ℝ)) atTop (𝓝 1) := by
    rw [← add_zero (1 : ℝ)]
    apply (hg.add hb).congr
    intro x
    simp only [hf, sum_add_distrib, add_div]
  have hgc : Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, (g n - 1) ^ 2) / (x : ℝ)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun x ↦ ha.trans_le (by positivity)
    · intro a ha
      have hl := (tendsto_order.1 hg).1 (1 - a / 4) (by linarith)
      filter_upwards [hpos, hg2 (a / 2) (by positivity), hl] with x hx hu hlx
      rw [centered_moment g x hx]
      linarith
  have hc : Tendsto (fun x : ℕ ↦ (∑ n ∈ range x, (Erdos950.f n - 1) ^ 2) / (x : ℝ))
      atTop (𝓝 0) := by
    have hlim := (hgc.const_mul 2).add (hb2.const_mul 2)
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero (fun x ↦ by positivity) (fun x ↦ ?_) hlim
    simp only [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [hf n]
    nlinarith [sq_nonneg (g n - 1 - b n)]
  have hz : ∀ᶠ x : ℕ in atTop, (x : ℝ) ≠ 0 := hpos.mono fun _ hx ↦ by exact_mod_cast hx.ne'
  constructor
  · exact (isEquivalent_iff_tendsto_one hz).2 hm
  · apply (isEquivalent_iff_tendsto_one hz).2
    have hl := (hc.add (hm.const_mul 2)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at hl
    refine hl.congr' ?_
    filter_upwards [hpos] with x hx
    rw [centered_moment _ x hx]
    simp only [Pi.div_apply]
    ring

end OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R2
