import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2

import Mathlib.Tactic

-- Reduction ERH.extended_riemann_hypothesis.R1.H2.R2.H2.R3 of step ERH.extended_riemann_hypothesis.R1.H2.R2.H2
-- Credit: @JuanARoig

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R3

open NumberField Finset

-- Separate the ordinary Taylor convergence problem from nonvanishing.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    let P := fun (l : ℕ) (w : ℂ) => ∑ j ∈ Finset.range l, a j*w^j
    ∀ m : ℕ, let r := (m:ℝ)/(m+1)
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        ∀ w : ℂ, ‖w‖ ≤ r → ‖P i w - P j w‖ < ε

-- At arbitrarily large, unrelated section lengths, ask for finite approximate
-- inverses with bounded weighted norm. Only the first t and 2t entries of
-- q and e matter. The identity is polynomial, and the residual need not vanish.
-- There is no compatibility requirement on the inverses across sections.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d * ((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    let P := fun (l : ℕ) (w : ℂ) => ∑ j ∈ Finset.range l, a j*w^j
    ∀ m : ℕ, let r := (m:ℝ)/(m+1)
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ t ≥ N, ∃ q e : ℕ → ℂ,
        (∀ w : ℂ, P t w * (∑ i ∈ range t, q i * w^i) - 1 =
          ∑ i ∈ range (2*t), e i * w^i) ∧
        (∑ i ∈ range t, ‖q i‖ * r^i) ≤ C ∧
        (∑ i ∈ range (2*t), ‖e i‖ * r^i) ≤ 1/2



theorem disk_estimate (c : ℕ → ℂ) (t : ℕ) (r : ℝ) (w : ℂ) (hw : ‖w‖ ≤ r) :
    ‖∑ i ∈ range t, c i * w^i‖ ≤ ∑ i ∈ range t, ‖c i‖ * r^i := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw i) (norm_nonneg _)

theorem stable_section (P : ℕ → ℂ → ℂ) (r C : ℝ) (hc : 0 < C)
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      ∀ w : ℂ, ‖w‖ ≤ r → ‖P i w - P j w‖ < ε)
    (hcert : ∀ N : ℕ, ∃ t ≥ N, ∃ q e : ℕ → ℂ,
      (∀ w : ℂ, P t w * (∑ i ∈ range t, q i * w^i) - 1 =
        ∑ i ∈ range (2*t), e i * w^i) ∧
      (∑ i ∈ range t, ‖q i‖ * r^i) ≤ C ∧
      (∑ i ∈ range (2*t), ‖e i‖ * r^i) ≤ 1/2) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ w : ℂ, ‖w‖ ≤ r → 1/(4*C) < ‖P j w‖ := by
  obtain ⟨N,hN⟩ := hclose (1/(4*C)) (by positivity)
  obtain ⟨t,ht,q,e,he,hq,he'⟩ := hcert N
  refine ⟨N, ?_⟩
  intro j hj w hw
  let Q := ∑ i ∈ range t, q i * w^i
  have qbound : ‖Q‖ ≤ C := (disk_estimate q t r w hw).trans hq
  have err : ‖P t w * Q - 1‖ ≤ 1/2 := by
    unfold Q
    rw [he]
    exact (disk_estimate e (2*t) r w hw).trans he'
  have lb : 1/(2*C) ≤ ‖P t w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (P t w * Q)
    rw [norm_one, norm_sub_rev, norm_mul] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left qbound (norm_nonneg (P t w))]
  have hh : 1/(2*C) = 1/(4*C) + 1/(4*C) := by field_simp; ring
  linarith [hN t ht j hj w hw, norm_sub_norm_le (P t w) (P j w)]

theorem mesh_choice (C B : ℝ) (hc : 0 < C) (n : ℕ) (hn : 8*C < (n:ℝ)) :
    ∃ D : ℕ, 0 < D ∧ 1/((n:ℝ)+1) + 2*B/(D:ℝ) < 1/(4*C) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max 0 (16*C*B))
  have hd := lt_of_le_of_lt (le_max_left _ _) hD
  have hdb := lt_of_le_of_lt (le_max_right _ _) hD
  refine ⟨D, by exact_mod_cast hd, ?_⟩
  have h1 : 1/((n:ℝ)+1) < 1/(8*C) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2 : 2*B/(D:ℝ) < 1/(8*C) := by
    rw [div_lt_div_iff₀ hd (by positivity)]
    linarith
  have hh : 1/(4*C) = 1/(8*C) + 1/(8*C) := by field_simp; ring
  linarith


theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2.H2 := by
  intro h1 h2 K _ _
  intro T d F a P m L
  let r := (m:ℝ)/(m+1)
  obtain ⟨C,hc,cert⟩ := h2 K m
  obtain ⟨N,hN⟩ := stable_section P r C hc (h1 K m) cert
  obtain ⟨k,hk⟩ := exists_nat_gt (8*C)
  let n := max k (max L N)
  have hn : 8*C < (n:ℝ) := hk.trans_le (by exact_mod_cast (show k ≤ n from le_max_left _ _))
  have hl : L ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNn : N ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  let l := (n+1)^2+2
  have hNl : N ≤ l := by unfold l; nlinarith
  let B := ∑ j ∈ range l, ‖a j‖*(j:ℝ)
  obtain ⟨D,hD,margin⟩ := mesh_choice C B hc n hn
  refine ⟨n,D,hl,hD,?_⟩
  intro _ _ j hj k' hk' _ hv
  exact margin.trans (hN l hNl _ hv)

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R3
