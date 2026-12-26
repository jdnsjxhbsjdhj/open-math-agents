import OMAReductions.R_mo_291908_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-291908.R1.H3.R1.H3`:
Decomposes `OMA.R_mo_291908_R1_H3_R1.H3` into three clean components:
- `H1`: Unbounded growth of the sieved set `U(w, k)` and automatic lower bound `M0 <= n`
  for any covering translate `n` divisible by `Q(w)` once `k` exceeds a prime larger than `max w M0`.
- `H2`: Elementary lower bound comparing `exp ((1 + alpha / 2) * s * log s)` against
  `Q(w) * (prod_{i < s} q_i^2) / (s!)^(1 - alpha)` for `0 < alpha <= 1 / 2` and large `s`.
- `H3`: Core `M0`-free, prime-list-free existence of a covering translate `n` divisible by `Q(w)`
  satisfying `n <= exp ((1 + eps) * |U| * log |U|)`.
-/

namespace OMA.R_mo_291908_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ w M₀ S₀ : ℕ, 2 ≤ w →
    ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k →
      let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
      S₀ ≤ U.card ∧
      ∀ n : ℕ, (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) ∣ n →
        (∀ m ∈ U, ¬ Squarefree (n + m)) → M₀ ≤ n

def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 / 2 → ∀ w : ℕ, 2 ≤ w →
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∀ s : ℕ, S₀ ≤ s →
      Real.exp ((1 + α / 2) * (s : ℝ) * Real.log (s : ℝ)) ≤
        (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
          ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
        ((Nat.factorial s : ℝ) ^ (1 - α))

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ w K₀ : ℕ, 2 ≤ w →
    ∃ k n : ℕ, K₀ ≤ k ∧
      (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) ∣ n ∧
      let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
      (∀ m ∈ U, ¬ Squarefree (n + m)) ∧
      (n : ℝ) ≤ Real.exp ((1 + ε) * (U.card : ℝ) * Real.log (U.card : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_mo_291908_R1_H3_R1.H3 := by
  intro h1 h2 h3 η hη w M₀ K₀ hw
  let α : ℝ := min η (1 / 2)
  have hα_pos : 0 < α := lt_min hη (by norm_num)
  have hα_le : α ≤ 1 / 2 := min_le_right η (1 / 2)
  obtain ⟨S₀, _, hS₀⟩ := h2 α hα_pos hα_le w hw
  obtain ⟨K₁, hK₁⟩ := h1 w M₀ S₀ hw
  have hε : 0 < α / 2 := by linarith
  obtain ⟨k, n, hk_ge, hQ_dvd, hnsqf, hn_le⟩ := h3 (α / 2) hε w (max K₀ K₁) hw
  have hk0 : K₀ ≤ k := le_trans (le_max_left K₀ K₁) hk_ge
  have hk1 : K₁ ≤ k := le_trans (le_max_right K₀ K₁) hk_ge
  obtain ⟨hs_ge, hn_ge_M₀⟩ := hK₁ k hk1
  have hn_ge : M₀ ≤ n := hn_ge_M₀ n hQ_dvd hnsqf
  have hbound := hS₀ _ hs_ge
  have hM₀_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
  refine ⟨k, n, hk0, hn_ge, hQ_dvd, hnsqf, ?_⟩
  change (n : ℝ) ≤ (M₀ : ℝ) +
    (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
      ∏ i ∈ Finset.range ((Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)).card,
        (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
    ((Nat.factorial ((Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)).card : ℝ) ^
      (1 - α))
  linarith

end OMA.R_mo_291908_R1_H3_R1_H3_R1
