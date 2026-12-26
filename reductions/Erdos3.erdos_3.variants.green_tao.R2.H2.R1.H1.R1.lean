import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1
import Mathlib

-- Reduction Erdos3.erdos_3.variants.green_tao.R2.H2.R1.H1.R1 of step R2.H2.R1.H1

/-!
# Gowers `U³` Norm Lower Bound, Zero-Mean Energy Identity, and Density-Regime Split for Green–Tao (`R2.H2.R1.H1`, Even `N`)

Reduces `OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1.H1` (`$5,000` Erdős #3 Green–Tao
`U³`-nonuniform 4-AP-free bound for even `N`) cleanly to two density regimes, each enriched with
unconditionally proved balanced-function and Gowers `U³` structural invariants:
- `H1`: Dense regime `1 / 4 ≤ (S.card : ℝ) / N` (constant-density 4-AP-free sets with explicit
  constant-order `U³` norm lower bound).
- `H2`: Sparse regime `0 < (S.card : ℝ) / N < 1 / 4` (equipped with exact zero mean, `L²` energy
  identity, full `U³` lower bound `(κ α^K / 6)² N^4 ≤ ∑_{a,b} (∑_x f(x)f(x+a)f(x+b)f(x+a+b))²`,
  and an explicit nonzero popular shift `a ≠ 0`).

Unconditionally proved inside this file (zero `sorry`, standard axioms only):
1. **Zero-Mean Identity (`sum_balanced_eq_zero`)**: `∑ x ∈ Icc (1 : ℤ) N, f x = 0`.
2. **Exact `L²` Energy Identity (`sum_sq_balanced_eq`)**:
   `∑ x ∈ Icc (1 : ℤ) N, (f x) ^ 2 = (S.card : ℝ) * (1 - (S.card : ℝ) / N)`.
3. **Full Gowers `U³` Lower Bound (`u3_sum_lower_bound`)**: summing the popular-shift hypothesis
   over `a ∈ Icc (-N) N` yields `(κ * α ^ K / 6) ^ 2 * N ^ 4 ≤ ∑_a ∑_b (∑_x Δ_{a,b} f(x)) ^ 2`.
4. **Nonzero Popular-Shift Extraction (`exists_nonzero_popular_shift`)**: whenever
   `1 < κ * α ^ K * N / 6`, extracts an explicit nonzero shift `a ∈ Icc (-N) N` (`a ≠ 0`) with
   `κ * α ^ K * N ^ 3 / 6 ≤ ∑_b (∑_x f(x) f(x+a) f(x+b) f(x+a+b)) ^ 2`.
-/

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1_H1_R1

open Finset Filter Real
open scoped Classical

/-- H1: Dense regime (`1 / 4 ≤ |S| / N`) of the Green–Tao `U³`-nonuniform 4-AP-free bound for
even `N`, enriched with exact zero-mean and Gowers `U³` lower bound. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → Even N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (1 : ℝ) / 4 ≤ (S.card : ℝ) / N →
      (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∈ S → a + 3 * d ∈ S → False) →
      (let f : ℤ → ℝ := fun x => (if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
          (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0)
       (∑ x ∈ Finset.Icc (1 : ℤ) N, f x = 0) ∧
       (κ * ((S.card : ℝ) / N) ^ K / 6) ^ 2 * (N : ℝ) ^ 4 ≤
         ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
           (∑ x ∈ Finset.Icc (1 : ℤ) N, f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2) →
      (S.card : ℝ) ≤ C * ((N : ℝ) * Real.log N ^ (-c))

/-- H2: Sparse regime (`0 < |S| / N < 1 / 4`) of the Green–Tao `U³`-nonuniform 4-AP-free bound for
even `N`, enriched with exact zero-mean, `L²` energy identity, full `U³` lower bound, and an
explicit nonzero popular shift `a ≠ 0`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → Even N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      0 < (S.card : ℝ) / N → (S.card : ℝ) / N < (1 : ℝ) / 4 →
      (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∈ S → a + 3 * d ∈ S → False) →
      (let f : ℤ → ℝ := fun x => (if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
          (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0)
       (∑ x ∈ Finset.Icc (1 : ℤ) N, f x = 0) ∧
       (∑ x ∈ Finset.Icc (1 : ℤ) N, (f x) ^ 2 = (S.card : ℝ) * (1 - (S.card : ℝ) / N)) ∧
       ((κ * ((S.card : ℝ) / N) ^ K / 6) ^ 2 * (N : ℝ) ^ 4 ≤
         ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
           (∑ x ∈ Finset.Icc (1 : ℤ) N, f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2) ∧
       (∃ a ∈ Finset.Icc (-(N : ℤ)) N, a ≠ 0 ∧
         κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) ^ 3 / 6 ≤
           ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
             f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2)) →
      (S.card : ℝ) ≤ C * ((N : ℝ) * Real.log N ^ (-c))

section Helpers

private lemma card_filter_S_eq {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    ((Finset.Icc (1 : ℤ) N).filter (fun x => 0 < x ∧ x.toNat ∈ S)).card = S.card := by
  refine Finset.card_bij (fun x _ => x.toNat) ?_ ?_ ?_
  · intro x hx
    exact (mem_filter.mp hx).2.2
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : 0 ≤ x₁ := le_of_lt (mem_filter.mp hx₁).2.1
    have h2 : 0 ≤ x₂ := le_of_lt (mem_filter.mp hx₂).2.1
    omega
  · intro a ha
    have haI := mem_Icc.mp (hS ha)
    refine ⟨(a : ℤ), mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by simpa using ha⟩,
      by simp⟩

private lemma card_Icc_one_int (N : ℕ) : (Finset.Icc (1 : ℤ) N).card = N := by
  rw [Int.card_Icc]
  omega

private lemma sum_balanced_eq_zero {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    ∑ x ∈ Finset.Icc (1 : ℤ) N,
      ((if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
        (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x ∈ Finset.Icc (1 : ℤ) N, if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_S_eq hS]
  have h2 : (∑ x ∈ Finset.Icc (1 : ℤ) N,
      if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0) = (S.card : ℝ) := by
    have hcongr : ∑ x ∈ Finset.Icc (1 : ℤ) N,
        (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0) =
        ∑ _x ∈ Finset.Icc (1 : ℤ) N, ((S.card : ℝ) / N) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := mem_Icc.mp hx
      rw [if_pos ⟨by omega, hx'.2⟩]
    rw [hcongr, Finset.sum_const, card_Icc_one_int, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hN))]
  rw [h1, h2, sub_self]

private lemma sum_sq_balanced_eq {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    ∑ x ∈ Finset.Icc (1 : ℤ) N,
      ((if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
        (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0)) ^ 2 =
      (S.card : ℝ) * (1 - (S.card : ℝ) / N) := by
  let α : ℝ := (S.card : ℝ) / N
  have hcongr : ∑ x ∈ Finset.Icc (1 : ℤ) N,
      ((if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
        (if 0 < x ∧ x ≤ (N : ℤ) then α else 0)) ^ 2 =
      ∑ x ∈ Finset.Icc (1 : ℤ) N,
        ((if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) - 2 * α *
          (if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) + α ^ 2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := mem_Icc.mp hx
    have hcond : 0 < x ∧ x ≤ (N : ℤ) := ⟨by omega, hx'.2⟩
    by_cases hp : x.toNat ∈ S <;> simp [hcond, hp] <;> ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ x ∈ Finset.Icc (1 : ℤ) N, if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_S_eq hS]
  have h2 : ∑ _x ∈ Finset.Icc (1 : ℤ) N, α ^ 2 = (N : ℝ) * α ^ 2 := by
    rw [Finset.sum_const, card_Icc_one_int, nsmul_eq_mul]
  rw [h1, h2]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  dsimp only [α]
  field_simp [hNne]
  ring

private lemma u3_sum_lower_bound {N K : ℕ} {κ : ℝ} (hκ : 0 < κ) {S : Finset ℕ}
    {f : ℤ → ℝ}
    (hpop : κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) / 6 ≤
      (((Finset.Icc (-(N : ℤ)) N).filter (fun a => κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) ^ 3 / 6 ≤
        ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
          f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2)).card : ℝ)) :
    (κ * ((S.card : ℝ) / N) ^ K / 6) ^ 2 * (N : ℝ) ^ 4 ≤
      ∑ a ∈ Finset.Icc (-(N : ℤ)) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
        (∑ x ∈ Finset.Icc (1 : ℤ) N, f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2 := by
  let g (a : ℤ) : ℝ := ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
    (∑ x ∈ Finset.Icc (1 : ℤ) N, f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2
  let θ : ℝ := κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) ^ 3 / 6
  let P := (Finset.Icc (-(N : ℤ)) N).filter (fun a => θ ≤ g a)
  have hθ_nn : 0 ≤ θ := by positivity
  have hg_nn : ∀ a : ℤ, 0 ≤ g a := fun a => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (P.card : ℝ) * θ ≤ ∑ a ∈ P, g a := by
    calc (P.card : ℝ) * θ = ∑ _a ∈ P, θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ P, g a := Finset.sum_le_sum fun a ha => (mem_filter.mp ha).2
  have h2 : ∑ a ∈ P, g a ≤ ∑ a ∈ Finset.Icc (-(N : ℤ)) N, g a :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hg_nn a
  have h3 : (κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) / 6) * θ ≤ (P.card : ℝ) * θ :=
    mul_le_mul_of_nonneg_right hpop hθ_nn
  have heq : (κ * ((S.card : ℝ) / N) ^ K / 6) ^ 2 * (N : ℝ) ^ 4 =
      (κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) / 6) * θ := by
    dsimp only [θ]; ring
  rw [heq]
  exact h3.trans (h1.trans h2)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1.H1 := by
  intro h1 h2 K κ hκ
  obtain ⟨c₁, hc₁, C₁, hC₁, N₁, hdense⟩ := h1 K κ hκ
  obtain ⟨c₂, hc₂, C₂, hC₂, N₂, hsparse⟩ := h2 K κ hκ
  let c : ℝ := min (min c₁ c₂) (1 / (2 * ((K : ℝ) + 1)))
  have hc_pos : 0 < c := by
    have hKpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
    exact lt_min (lt_min hc₁ hc₂) (by positivity)
  have hc_le1 : c ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le2 : c ≤ c₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_leK : c ≤ 1 / (2 * ((K : ℝ) + 1)) := min_le_right _ _
  let C : ℝ := max (max C₁ C₂) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_ge1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_ge2 : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_one : 1 ≤ C := le_max_right _ _
  -- Eventually for large N: 6 / κ < N * (log N) ^ (-(K * c))
  have hN_large : ∀ᶠ N : ℕ in atTop,
      (6 : ℝ) / κ < (N : ℝ) * (Real.log N) ^ (-(K : ℝ) * c) := by
    have hpow_lt : (K : ℝ) * c ≤ 1 / 2 := by
      have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      calc (K : ℝ) * c ≤ (K : ℝ) * (1 / (2 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hc_leK hKnn
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hlog_le : ∀ᶠ N : ℕ in atTop, (Real.log N) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      filter_upwards [eventually_ge_atTop 3] with N hN3
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      exact Real.rpow_le_rpow hlog_nn (Real.log_le_self hNpos.le) (by norm_num)
    have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_gt_atTop ((6 : ℝ) / κ)),
      hlog_le, eventually_ge_atTop 3] with N hNgt hlog hN3
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog1 : 1 ≤ Real.log N := by
      have h3 : Real.exp 1 ≤ (N : ℝ) := by
        have := Real.exp_one_lt_d9
        have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) h3
    have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
    have hrpow_ge : (Real.log N) ^ (-(1 : ℝ) / 2) ≤ (Real.log N) ^ (-(K : ℝ) * c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hinv_le : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (Real.log N) ^ (-(1 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hNpos.le, Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hlog
    have hprod : (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hNpos.le (by norm_num)]
      norm_num
    calc (6 : ℝ) / κ < (N : ℝ) ^ ((1 : ℝ) / 2) := hNgt
      _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := hprod
      _ ≤ (N : ℝ) * (Real.log N) ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hinv_le hNpos.le
      _ ≤ (N : ℝ) * (Real.log N) ^ (-(K : ℝ) * c) := mul_le_mul_of_nonneg_left hrpow_ge hNpos.le
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hN_large
  refine ⟨c, hc_pos, C, hC_pos, max (max N₁ N₂) (max N₃ 3), ?_⟩
  intro N hN hEven S hS hno4AP hpop
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNge3 : 3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hNge3
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) h3
  by_contra hgt
  push Not at hgt
  let f : ℤ → ℝ := fun x => (if 0 < x ∧ x.toNat ∈ S then (1 : ℝ) else 0) -
      (if 0 < x ∧ x ≤ (N : ℤ) then (S.card : ℝ) / N else 0)
  have hzero : ∑ x ∈ Finset.Icc (1 : ℤ) N, f x = 0 := sum_balanced_eq_zero hNpos hS
  have hl2 : ∑ x ∈ Finset.Icc (1 : ℤ) N, (f x) ^ 2 = (S.card : ℝ) * (1 - (S.card : ℝ) / N) :=
    sum_sq_balanced_eq hNpos hS
  have hu3 := u3_sum_lower_bound hκ (f := f) hpop
  by_cases hdens : (1 : ℝ) / 4 ≤ (S.card : ℝ) / N
  · have hbound := hdense N hN1 hEven S hS hdens hno4AP ⟨hzero, hu3⟩
    have hlog_mono : (Real.log N) ^ (-c₁) ≤ (Real.log N) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hle : (S.card : ℝ) ≤ C * ((N : ℝ) * (Real.log N) ^ (-c)) := by
      calc (S.card : ℝ) ≤ C₁ * ((N : ℝ) * (Real.log N) ^ (-c₁)) := hbound
        _ ≤ C * ((N : ℝ) * (Real.log N) ^ (-c)) := by
            apply mul_le_mul hC_ge1
            · exact mul_le_mul_of_nonneg_left hlog_mono hNposR.le
            · positivity
            · exact hC_pos.le
    linarith
  · push Not at hdens
    have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog1
    have hα_gt : (Real.log N) ^ (-c) < (S.card : ℝ) / N := by
      have h1 : (N : ℝ) * (Real.log N) ^ (-c) ≤ C * ((N : ℝ) * (Real.log N) ^ (-c)) :=
        le_mul_of_one_le_left (by positivity) hC_one
      have h2 : (N : ℝ) * (Real.log N) ^ (-c) < (S.card : ℝ) := lt_of_le_of_lt h1 hgt
      exact (lt_div_iff₀ hNposR).mpr (by linarith)
    have hα_pos : 0 < (S.card : ℝ) / N := lt_trans (Real.rpow_pos_of_pos hlog_pos _) hα_gt
    have hpop_gt_one : (1 : ℝ) < κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) / 6 := by
      have hpow_le : (Real.log N) ^ (-(K : ℝ) * c) ≤ ((S.card : ℝ) / N) ^ K := by
        have h1 : ((Real.log N) ^ (-c)) ^ K ≤ ((S.card : ℝ) / N) ^ K :=
          pow_le_pow_left₀ (Real.rpow_pos_of_pos hlog_pos _).le hα_gt.le K
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le] at h1
        have heq : -c * (K : ℝ) = -(K : ℝ) * c := by ring
        rwa [heq] at h1
      have hbig := hN₃ N hN3
      have hmul : (6 : ℝ) < κ * ((N : ℝ) * (Real.log N) ^ (-(K : ℝ) * c)) :=
        (div_lt_iff₀' hκ).mp hbig
      have h2 : κ * ((N : ℝ) * (Real.log N) ^ (-(K : ℝ) * c)) ≤
          κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) := by
        calc κ * ((N : ℝ) * (Real.log N) ^ (-(K : ℝ) * c))
            = κ * (Real.log N) ^ (-(K : ℝ) * c) * (N : ℝ) := by ring
          _ ≤ κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hκ.le) hNposR.le
      linarith
    have hnz : ∃ a ∈ Finset.Icc (-(N : ℤ)) N, a ≠ 0 ∧
        κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) ^ 3 / 6 ≤
          ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
            f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2 := by
      let P := (Finset.Icc (-(N : ℤ)) N).filter (fun a =>
        κ * ((S.card : ℝ) / N) ^ K * (N : ℝ) ^ 3 / 6 ≤
          ∑ b ∈ Finset.Icc (-(N : ℤ)) N, (∑ x ∈ Finset.Icc (1 : ℤ) N,
            f x * f (x + a) * f (x + b) * f (x + a + b)) ^ 2)
      have hP2 : 2 ≤ P.card := by
        have h1 : (1 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le hpop_gt_one hpop
        have h2 : 1 < P.card := by exact_mod_cast h1
        omega
      obtain ⟨a, haP, ha0⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) (0 : ℤ)
      exact ⟨a, (mem_filter.mp haP).1, ha0, (mem_filter.mp haP).2⟩
    have hbound := hsparse N hN2 hEven S hS hα_pos hdens hno4AP ⟨hzero, hl2, hu3, hnz⟩
    have hlog_mono : (Real.log N) ^ (-c₂) ≤ (Real.log N) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hle : (S.card : ℝ) ≤ C * ((N : ℝ) * (Real.log N) ^ (-c)) := by
      calc (S.card : ℝ) ≤ C₂ * ((N : ℝ) * (Real.log N) ^ (-c₂)) := hbound
        _ ≤ C * ((N : ℝ) * (Real.log N) ^ (-c)) := by
            apply mul_le_mul hC_ge2
            · exact mul_le_mul_of_nonneg_left hlog_mono hNposR.le
            · positivity
            · exact hC_pos.le
    linarith

end OMA.R_Erdos3_erdos_3_variants_green_tao_R2_H2_R1_H1_R1
