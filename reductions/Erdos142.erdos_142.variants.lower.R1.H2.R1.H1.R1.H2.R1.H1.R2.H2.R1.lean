import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R2.H2

/-!
# Dense pigeonhole `k`-AP closure (`α > 1 - 1/k`) and `k = 5` vs `k ≥ 6` split for local polynomial-phase correlation

The target step `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2.H2` asks that
for every `k ≥ 5` and `C₁, C₂ > 0`, there exist `A > 1` and `c > 0` such that every prime `P` large
enough and every `S ⊆ ZMod P` of size `> P * exp(-c * (log log P)^A)` whose balanced function
correlates with a degree-`(k - 2)` local polynomial phase contains a nontrivial `k`-AP.

Inside this reduction we prove unconditionally:
1. **Union-bound pigeonhole `k`-AP existence** (`pigeonhole_k_ap_in_zmod`): for every prime `P ≥ 2`,
   every `k ≥ 1`, and every `S : Finset (ZMod P)` with `(k - 1) * P < k * S.card` (i.e., density
   `α > 1 - 1/k`), the union of the `k` shifted complement sets `{x | x + i ∉ S}` has size at most
   `k * (P - |S|) < P`, yielding `x : ZMod P` such that `∀ i < k, x + i * 1 ∈ S`.

This closes the entire dense regime `α > 1 - 1/k` unconditionally and splits the remaining regime
`k * S.card ≤ (k - 1) * P` cleanly into:
- `H1`: `k = 5` (5-AP existence from local cubic-phase correlation with `5 * S.card ≤ 4 * P`).
- `H2`: `6 ≤ k` (`k`-AP existence from local degree-`(k - 2)` phase correlation with
  `k * S.card ≤ (k - 1) * P`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1

open Finset BigOperators Filter Real

/-- Super-polylogarithmic 5-AP existence in `ZMod P` from local cubic-phase correlation when
`5 * S.card ≤ 4 * P`. -/
def H1 : Prop :=
  ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ P : ℕ in Filter.atTop, ∀ [Fact P.Prime],
      ∀ S : Finset (ZMod P), 5 * S.card ≤ 4 * P →
        let α : ℝ := (S.card : ℝ) / (P : ℝ)
        let δ : ℝ := α ^ 5 / (2 * ((4 : ℕ) : ℝ))
        let f : ZMod P → ℝ := fun x ↦ (if x ∈ S then (1 : ℝ) else 0) - α
        (P : ℝ) * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A) < (S.card : ℝ) →
        (∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ 3 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖) →
        ∃ x d : ZMod P, d ≠ 0 ∧ ∀ i < (5 : ℕ), x + (i : ZMod P) * d ∈ S

/-- Super-polylogarithmic `k`-AP existence in `ZMod P` (`k ≥ 6`) from local degree-`(k - 2)`
polynomial-phase correlation when `k * S.card ≤ (k - 1) * P`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ P : ℕ in Filter.atTop, ∀ [Fact P.Prime],
      ∀ S : Finset (ZMod P), k * S.card ≤ (k - 1) * P →
        let α : ℝ := (S.card : ℝ) / (P : ℝ)
        let δ : ℝ := α ^ k / (2 * ((k - 1 : ℕ) : ℝ))
        let f : ZMod P → ℝ := fun x ↦ (if x ∈ S then (1 : ℝ) else 0) - α
        (P : ℝ) * Real.exp (-c * Real.log (Real.log (P : ℝ)) ^ A) < (S.card : ℝ) →
        (∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖) →
        ∃ x d : ZMod P, d ≠ 0 ∧ ∀ i < k, x + (i : ZMod P) * d ∈ S

section Proof

private lemma pigeonhole_k_ap_in_zmod {P k : ℕ} [Fact P.Prime] (hk : 1 ≤ k)
    {S : Finset (ZMod P)} (hdense : (k - 1) * P < k * S.card) :
    ∃ x d : ZMod P, d ≠ 0 ∧ ∀ i < k, x + (i : ZMod P) * d ∈ S := by
  classical
  have hP2 : 2 ≤ P := (Fact.out : P.Prime).two_le
  have h1ne0 : (1 : ZMod P) ≠ 0 := by
    have : Nontrivial (ZMod P) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  let B : ℕ → Finset (ZMod P) := fun i => Finset.univ.filter (fun x : ZMod P => x + (i : ZMod P) ∉ S)
  have hB_card : ∀ i : ℕ, (B i).card = P - S.card := by
    intro i
    have hbij : B i = (Finset.univ \ S).image (fun y => y - (i : ZMod P)) := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_sdiff]
      constructor
      · intro hx
        exact ⟨x + (i : ZMod P), hx, by ring⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [sub_add_cancel] using hy
    rw [hbij, Finset.card_image_of_injOn (fun a _ b _ h => sub_left_inj.mp h),
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, ZMod.card]
  let U : Finset (ZMod P) := (Finset.range k).biUnion B
  have hU_lt : U.card < (Finset.univ : Finset (ZMod P)).card := by
    have hS_le : S.card ≤ P := by simpa [ZMod.card] using S.card_le_univ
    calc U.card ≤ ∑ i ∈ Finset.range k, (B i).card := Finset.card_biUnion_le
      _ = ∑ _i ∈ Finset.range k, (P - S.card) := Finset.sum_congr rfl fun i _ => hB_card i
      _ = k * (P - S.card) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ < P := by
          zify [hS_le, hk] at hdense ⊢
          nlinarith
      _ = (Finset.univ : Finset (ZMod P)).card := by rw [Finset.card_univ, ZMod.card]
  have hne : (Finset.univ \ U).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U)]
    omega
  obtain ⟨x, hx⟩ := hne
  have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, 1, h1ne0, fun i hi => ?_⟩
  rw [mul_one]
  by_contra hnot
  apply hxU
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot⟩⟩

end Proof

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 k hk C₁ C₂ hC₁ hC₂
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨A, c, hA, hc, hev⟩ := h1 C₁ C₂ hC₁ hC₂
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with P hP
    intro _ S
    dsimp only
    intro hcard hcorr
    by_cases hdense : 4 * P < 5 * S.card
    · exact pigeonhole_k_ap_in_zmod (by norm_num) hdense
    · exact hP S (le_of_not_gt hdense) hcard hcorr
  · have hk6 : 6 ≤ k := by omega
    obtain ⟨A, c, hA, hc, hev⟩ := h2 k hk6 C₁ C₂ hC₁ hC₂
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with P hP
    intro _ S
    dsimp only
    intro hcard hcorr
    by_cases hdense : (k - 1) * P < k * S.card
    · exact pigeonhole_k_ap_in_zmod (by omega) hdense
    · exact hP S (le_of_not_gt hdense) hcard hcorr

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
