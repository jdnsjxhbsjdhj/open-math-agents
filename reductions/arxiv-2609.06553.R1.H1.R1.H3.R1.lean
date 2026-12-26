import OMAReductions.R_arxiv_2609_06553_R1_H1_R1
import Mathlib.Tactic

open Matrix
open OMA.S_arxiv_2609_06553

namespace OMA.R_arxiv_2609_06553_R1_H1_R1_H3_R1

-- Balanced 4-way partition of the canonical H3 domain along K 2 3 (edge k5):
--   H1: K 2 3 <= 3/2           (no orbit; ~109k leaves in the Dec 12 tree)
--   H2: 3/2 <= K 2 3 <= 7/4    (Orbit 1;  ~85k leaves)
--   H3: 7/4 <= K 2 3 <= 15/8   (Orbit 3;  ~73k leaves)
--   H4: 15/8 <= K 2 3          (Orbit 2;  ~75k leaves)

def H1 : Prop :=
  ∀ (K : FaceMatrix), K 2 3 ≤ (3 : ℝ) / 2 → Kᵀ = K → (∀ i, K i i = 1) →
  (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
  (normalGram K).PosSemidef → (normalGram K).rank = 3 →
  ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
  (∀ i, 0 < d i) →
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
  (∀ i j, i ≠ j → K i j ≤ K 0 1) →
  (K 0 3 ≤ K 0 2 ∧ K 1 2 ≤ K 0 2 ∧ K 1 3 ≤ K 0 2) →
  (∀ i j, i ≠ j → 2 * (d i + d j) ^ 2 ≤ K i j + 2) →
  (4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
  ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s = 4) →
  (∀ i, ∃ j, j ≠ i ∧ (989 : ℝ) / 571 < K i j) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 1 3 ∧
  (127 : ℝ) / 64 ≤ K 2 3 ∧ K 0 3 ≤ (65 : ℝ) / 64 ∧ K 1 2 ≤ (65 : ℝ) / 64) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 0 3 ∧
  K 1 2 ≤ (65 : ℝ) / 64 ∧ K 1 3 ≤ (65 : ℝ) / 64 ∧ K 2 3 ≤ (65 : ℝ) / 64) →
  (let rk : ℝ := 1 / 4096
  let rd : ℝ := 1 / 8192
  let c1 : ℝ := 7737937 / 4194304
  let a2 : ℝ := 31859589 / 16777216
  let b2 : ℝ := 7043619 / 4194304
  let d1a : ℝ := 11702751 / 16777216
  let d1b : ℝ := 11330409 / 16777216
  (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
  |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
  |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
  (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
  |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
  (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
  ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
  (∀ i, |d i - 11614491 / 16777216| ≤ rd)))

def H2 : Prop :=
  ∀ (K : FaceMatrix), (3 : ℝ) / 2 ≤ K 2 3 → K 2 3 ≤ (7 : ℝ) / 4 → Kᵀ = K → (∀ i, K i i = 1) →
  (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
  (normalGram K).PosSemidef → (normalGram K).rank = 3 →
  ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
  (∀ i, 0 < d i) →
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
  (∀ i j, i ≠ j → K i j ≤ K 0 1) →
  (K 0 3 ≤ K 0 2 ∧ K 1 2 ≤ K 0 2 ∧ K 1 3 ≤ K 0 2) →
  (∀ i j, i ≠ j → 2 * (d i + d j) ^ 2 ≤ K i j + 2) →
  (4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
  ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s = 4) →
  (∀ i, ∃ j, j ≠ i ∧ (989 : ℝ) / 571 < K i j) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 1 3 ∧
  (127 : ℝ) / 64 ≤ K 2 3 ∧ K 0 3 ≤ (65 : ℝ) / 64 ∧ K 1 2 ≤ (65 : ℝ) / 64) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 0 3 ∧
  K 1 2 ≤ (65 : ℝ) / 64 ∧ K 1 3 ≤ (65 : ℝ) / 64 ∧ K 2 3 ≤ (65 : ℝ) / 64) →
  (let rk : ℝ := 1 / 4096
  let rd : ℝ := 1 / 8192
  let c1 : ℝ := 7737937 / 4194304
  let a2 : ℝ := 31859589 / 16777216
  let b2 : ℝ := 7043619 / 4194304
  let d1a : ℝ := 11702751 / 16777216
  let d1b : ℝ := 11330409 / 16777216
  (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
  |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
  |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
  (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
  |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
  (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
  ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
  (∀ i, |d i - 11614491 / 16777216| ≤ rd)))

def H3 : Prop :=
  ∀ (K : FaceMatrix), (7 : ℝ) / 4 ≤ K 2 3 → K 2 3 ≤ (15 : ℝ) / 8 → Kᵀ = K → (∀ i, K i i = 1) →
  (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
  (normalGram K).PosSemidef → (normalGram K).rank = 3 →
  ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
  (∀ i, 0 < d i) →
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
  (∀ i j, i ≠ j → K i j ≤ K 0 1) →
  (K 0 3 ≤ K 0 2 ∧ K 1 2 ≤ K 0 2 ∧ K 1 3 ≤ K 0 2) →
  (∀ i j, i ≠ j → 2 * (d i + d j) ^ 2 ≤ K i j + 2) →
  (4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
  ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s = 4) →
  (∀ i, ∃ j, j ≠ i ∧ (989 : ℝ) / 571 < K i j) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 1 3 ∧
  (127 : ℝ) / 64 ≤ K 2 3 ∧ K 0 3 ≤ (65 : ℝ) / 64 ∧ K 1 2 ≤ (65 : ℝ) / 64) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 0 3 ∧
  K 1 2 ≤ (65 : ℝ) / 64 ∧ K 1 3 ≤ (65 : ℝ) / 64 ∧ K 2 3 ≤ (65 : ℝ) / 64) →
  (let rk : ℝ := 1 / 4096
  let rd : ℝ := 1 / 8192
  let c1 : ℝ := 7737937 / 4194304
  let a2 : ℝ := 31859589 / 16777216
  let b2 : ℝ := 7043619 / 4194304
  let d1a : ℝ := 11702751 / 16777216
  let d1b : ℝ := 11330409 / 16777216
  (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
  |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
  |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
  (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
  |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
  (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
  ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
  (∀ i, |d i - 11614491 / 16777216| ≤ rd)))

def H4 : Prop :=
  ∀ (K : FaceMatrix), (15 : ℝ) / 8 ≤ K 2 3 → Kᵀ = K → (∀ i, K i i = 1) →
  (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
  (normalGram K).PosSemidef → (normalGram K).rank = 3 →
  ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
  (∀ i, 0 < d i) →
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
  (∀ i j, i ≠ j → K i j ≤ K 0 1) →
  (K 0 3 ≤ K 0 2 ∧ K 1 2 ≤ K 0 2 ∧ K 1 3 ≤ K 0 2) →
  (∀ i j, i ≠ j → 2 * (d i + d j) ^ 2 ≤ K i j + 2) →
  (4 * (∑ r : Fin 4, (∑ t : Fin 4, K r t ^ 2) * d r ^ 2) -
  ∑ r : Fin 4, ∑ s : Fin 4, (∑ t : Fin 4, K r t * K t s) * d r * d s = 4) →
  (∀ i, ∃ j, j ≠ i ∧ (989 : ℝ) / 571 < K i j) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 1 3 ∧
  (127 : ℝ) / 64 ≤ K 2 3 ∧ K 0 3 ≤ (65 : ℝ) / 64 ∧ K 1 2 ≤ (65 : ℝ) / 64) →
  ¬ ((127 : ℝ) / 64 ≤ K 0 1 ∧ (127 : ℝ) / 64 ≤ K 0 2 ∧ (127 : ℝ) / 64 ≤ K 0 3 ∧
  K 1 2 ≤ (65 : ℝ) / 64 ∧ K 1 3 ≤ (65 : ℝ) / 64 ∧ K 2 3 ≤ (65 : ℝ) / 64) →
  (let rk : ℝ := 1 / 4096
  let rd : ℝ := 1 / 8192
  let c1 : ℝ := 7737937 / 4194304
  let a2 : ℝ := 31859589 / 16777216
  let b2 : ℝ := 7043619 / 4194304
  let d1a : ℝ := 11702751 / 16777216
  let d1b : ℝ := 11330409 / 16777216
  (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
  |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
  |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
  (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
  |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
  (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
  ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
  (∀ i, |d i - 11614491 / 16777216| ≤ rd)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_06553_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 K hs hd ho hp hr S d hS hker hd_pos hreg hmax hord huniv htr hrow hc22 hc13
  by_cases ha : K 2 3 ≤ (3 : ℝ) / 2
  · exact h1 K ha hs hd ho hp hr S d hS hker hd_pos hreg hmax hord huniv htr hrow hc22 hc13
  · by_cases hb : K 2 3 ≤ (7 : ℝ) / 4
    · exact h2 K (le_of_not_ge ha) hb hs hd ho hp hr S d hS hker hd_pos hreg hmax hord huniv htr hrow hc22 hc13
    · by_cases hc : K 2 3 ≤ (15 : ℝ) / 8
      · exact h3 K (le_of_not_ge hb) hc hs hd ho hp hr S d hS hker hd_pos hreg hmax hord huniv htr hrow hc22 hc13
      · exact h4 K (le_of_not_ge hc) hs hd ho hp hr S d hS hker hd_pos hreg hmax hord huniv htr hrow hc22 hc13

end OMA.R_arxiv_2609_06553_R1_H1_R1_H3_R1
