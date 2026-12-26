import OMAStatements.S_two_ququint_maximal_stabilizer_entropy
import Mathlib

/-!
Reduction of `two-ququint-maximal-stabilizer-entropy` by proving global-phase
invariance, the unconditional lower bound `purity ψ ≥ 1 / 25` from the
`(u, v) = (0, 0)` Weyl term, and the exact computational-basis case (a single
nonzero amplitude, where `purity ψ ≥ 1 ≥ 49 / 625`), then partitioning all
remaining normalized states into three support-size regimes:
* `H1`: sparse states (between 2 and 5 nonzero amplitudes);
* `H2`: intermediate-support states (between 6 and 15 nonzero amplitudes);
* `H3`: dense states (at least 16 nonzero amplitudes).
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma purity_global_phase (c : ℂ) (hc : ‖c‖ = 1) (ψ : F2 → ℂ) :
    purity (fun x => c * ψ x) = purity ψ := by
  unfold purity
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hinner :
      (∑ x : F2, star (c * ψ (x + u)) * ω ^ (dot v x).val * (c * ψ x)) =
        ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcc : star c * c = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    calc star (c * ψ (x + u)) * ω ^ (dot v x).val * (c * ψ x)
        = (star c * c) * (star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) := by
          rw [star_mul]; ring
      _ = star (ψ (x + u)) * ω ^ (dot v x).val * ψ x := by rw [hcc, one_mul]
  rw [hinner]

private lemma purity_ge_one_div_25 (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (1 / 25 : ℝ) ≤ purity ψ := by
  unfold purity
  have h00 :
      ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x‖ ^ 4 = 1 := by
    have hd : ∀ x : F2, dot 0 x = 0 := fun x => by simp [dot]
    have hsum :
        (∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x) = 1 := by
      have hterm : ∀ x : F2,
          star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        rw [add_zero, hd x, ZMod.val_zero, pow_zero, mul_one, mul_comm,
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      exact_mod_cast hψ
    rw [hsum]; norm_num
  have hterm_le :
      (1 : ℝ) ≤ ∑ u : F2, ∑ v : F2,
        ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 := by
    have hinner :
        ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x‖ ^ 4 ≤
          ∑ v : F2, ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 4 :=
      Finset.single_le_sum
        (f := fun v : F2 => ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 4)
        (fun v _ => pow_nonneg (norm_nonneg _) 4) (Finset.mem_univ 0)
    have houter :
        (∑ v : F2, ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 4) ≤
          ∑ u : F2, ∑ v : F2,
            ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 :=
      Finset.single_le_sum
        (f := fun u : F2 => ∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4)
        (fun u _ => Finset.sum_nonneg fun v _ => pow_nonneg (norm_nonneg _) 4)
        (Finset.mem_univ 0)
    linarith
  linarith

private lemma support_card_pos (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card := by
  by_contra h
  have hzero : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  have hall : ∀ x : F2, ψ x = 0 := fun x => not_not.mp (hzero (Finset.mem_univ x))
  unfold IsNormalized at hψ
  simp [hall] at hψ

private lemma purity_support_one (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h1 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 1) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
  have hother : ∀ x : F2, x ≠ x0 → ψ x = 0 := by
    intro x hne
    by_contra hnz
    have hmem : x ∈ Finset.univ.filter (fun y : F2 => ψ y ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩
    rw [hx0, Finset.mem_singleton] at hmem
    exact hne hmem
  have hnorm0 : ‖ψ x0‖ ^ 2 = 1 := by
    unfold IsNormalized at hψ
    rw [Finset.sum_eq_single x0] at hψ
    · exact hψ
    · intro x _ hne; simp [hother x hne]
    · intro h; exact absurd (Finset.mem_univ x0) h
  have hu0 :
      (∑ v : F2, ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 4) = 25 := by
    have hv : ∀ v : F2,
        ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 4 = 1 := by
      intro v
      rw [Finset.sum_eq_single x0]
      · rw [add_zero, norm_mul, norm_mul, norm_star, norm_pow, norm_omega, one_pow, mul_one]
        have : ‖ψ x0‖ * ‖ψ x0‖ = ‖ψ x0‖ ^ 2 := by ring
        rw [this, hnorm0, one_pow]
      · intro x _ hne; simp [hother x hne]
      · intro h; exact absurd (Finset.mem_univ x0) h
    simp_rw [hv]
    simp [F2]
  unfold purity
  have houter :
      (∑ v : F2, ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot v x).val * ψ x‖ ^ 4) ≤
        ∑ u : F2, ∑ v : F2,
          ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 :=
    Finset.single_le_sum
      (f := fun u : F2 => ∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4)
      (fun u _ => Finset.sum_nonneg fun v _ => pow_nonneg (norm_nonneg _) 4)
      (Finset.mem_univ 0)
  rw [hu0] at houter
  linarith

open Classical in
/-- Sparse normalized two-ququint states (2 to 5 nonzero amplitudes). -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    2 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 5 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Intermediate-support normalized two-ququint states (6 to 15 nonzero amplitudes). -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    6 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 15 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Dense normalized two-ququint states (at least 16 nonzero amplitudes). -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    16 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_two_ququint_maximal_stabilizer_entropy.main := by
  classical
  intro h1 h2 h3 ψ hψ
  have _ : (1 / 25 : ℝ) ≤ purity ψ := purity_ge_one_div_25 ψ hψ
  have _ := purity_global_phase
  have hpos := support_card_pos ψ hψ
  by_cases hs1 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 1
  · exact purity_support_one ψ hψ hs1
  · by_cases hs5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 5
    · exact h1 ψ hψ (by omega) hs5
    · by_cases hs15 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 15
      · exact h2 ψ hψ (by omega) hs15
      · exact h3 ψ hψ (by omega)

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1
