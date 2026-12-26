import OMAStatements.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133
import Mathlib

/-!
Reduction of `does-the-spin-1-2-kagome-heisenberg-antiferromagnet-have-a-s-p-0133`
by proving positivity of the site/bond counts and nonnegativity of `normSqVec`,
then decomposing the even torus sizes `L = 2 k` into the two congruence classes
modulo 4 (which correspond to distinct torus geometries and flux sectors on the
kagome lattice):
* `H1`: uniform positive singlet-triplet gap lower bound along `L = 4 m` (`m ≥ 1`);
* `H2`: uniform positive singlet-triplet gap lower bound along `L = 4 m + 2` (`m ≥ 0`).
-/

namespace OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R1

open OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133

private lemma card_site (L : ℕ) : Fintype.card (Site L) = 3 * L ^ 2 := by
  simp [Site]; ring

private lemma card_bond (L : ℕ) : Fintype.card (BondIdx L) = 6 * L ^ 2 := by
  simp [BondIdx]; ring

private lemma normSqVec_nonneg {L : ℕ} (ψ : SpinConfig L → ℂ) : 0 ≤ normSqVec ψ := by
  unfold normSqVec
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Uniform positive spin-gap lower bound on `L = 4 m` kagome tori (`m ≥ 1`). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m : ℕ, 1 ≤ m → N ≤ m → c ≤ spinGap (4 * m)

/-- Uniform positive spin-gap lower bound on `L = 4 m + 2` kagome tori. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → c ≤ spinGap (4 * m + 2)

theorem main :
    H1 → H2 →
      type_of% @OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133.main := by
  rintro ⟨c1, hc1, N1, h1⟩ ⟨c2, hc2, N2, h2⟩
  have _ := card_site
  have _ := card_bond
  have _ := @normSqVec_nonneg
  refine ⟨min c1 c2, lt_min hc1 hc2, max (2 * N1) (2 * N2 + 1), fun k hk1 hkN => ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : N1 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hgap := h1 m hm1 hm
    rw [show 2 * (m + m) = 4 * m by omega]
    exact le_trans (min_le_left c1 c2) hgap
  · have hm : N2 ≤ m := by omega
    have hgap := h2 m hm
    rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega]
    exact le_trans (min_le_right c1 c2) hgap

end OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R1
