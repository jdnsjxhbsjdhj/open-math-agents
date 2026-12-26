import OMAStatements.S_flagged_hesse_ququart_projective_simulability
import Mathlib

/-!
Reduction of `flagged-hesse-ququart-projective-simulability` by proving the
exact `v = 0` depolarized case (using the trivial projective simulation
`P j a = δ_{ja} I₄` with weights `Tr(E a) / 4`) and the exact `N = 1` case
(`E 0 = I₄`), then splitting the remaining regime (`0 < v ≤ 1`, `2 ≤ N`) into:
* `H1`: full visibility `v = 1`;
* `H2`: partial visibility `0 < v < 1` with `2 ≤ N ≤ 16` outcomes;
* `H3`: partial visibility `0 < v < 1` with `17 ≤ N` outcomes.
-/

namespace OMA.R_flagged_hesse_ququart_projective_simulability_R1

open OMA.S_flagged_hesse_ququart_projective_simulability
open Matrix
open scoped ComplexOrder

private lemma base_v_zero {N : ℕ} (hN : 1 ≤ N) (E : Fin N → M4) (hE : IsPOVM E) :
    IsProjSimulable (depolarize 0 E) := by
  obtain ⟨hpsd, hsum⟩ := hE
  let p : Fin N → ℝ := fun a => ((E a).trace).re / 4
  let P : Fin N → Fin N → M4 := fun j a => if j = a then 1 else 0
  have htr_nonneg : ∀ a, 0 ≤ ((E a).trace).re := fun a => by
    have hnn : 0 ≤ (E a).trace := (hpsd a).trace_nonneg
    exact (Complex.nonneg_iff.mp hnn).1
  have htr_real : ∀ a, (E a).trace = (((E a).trace).re : ℂ) := fun a => by
    have hnn : 0 ≤ (E a).trace := (hpsd a).trace_nonneg
    have him : ((E a).trace).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    exact Complex.ext rfl (by simpa using him)
  have hsum_tr : ∑ a : Fin N, (E a).trace = 4 := by
    calc ∑ a : Fin N, (E a).trace = (∑ a : Fin N, E a).trace := by rw [← Matrix.trace_sum]
      _ = (1 : M4).trace := by rw [hsum]
      _ = 4 := by simp [Matrix.trace_one]
  refine ⟨N, p, P, by omega, fun a => div_nonneg (htr_nonneg a) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · have hre : ∑ a : Fin N, ((E a).trace).re = 4 := by
      have := congrArg Complex.re hsum_tr
      simpa using this
    dsimp only [p]
    rw [← Finset.sum_div, hre]
    norm_num
  · intro j a
    dsimp only [P]
    split_ifs <;> simp
  · intro j a b hab
    dsimp only [P]
    by_cases hja : j = a
    · subst hja; simp [hab]
    · simp [hja]
  · intro j
    dsimp only [P]
    simp
  · intro a
    unfold depolarize
    simp only [Complex.ofReal_zero, zero_smul, zero_add, sub_zero, Complex.ofReal_one, one_smul]
    rw [htr_real a]
    have hrhs : ∑ j : Fin N, (p j : ℂ) • P j a = (p a : ℂ) • (1 : M4) := by
      rw [Finset.sum_eq_single a]
      · simp [P]
      · intro j _ hne; simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hrhs]
    congr 1
    dsimp only [p]
    push_cast
    ring

private lemma base_N_one (v : ℝ) (E : Fin 1 → M4) (hE : IsPOVM E) :
    IsProjSimulable (depolarize v E) := by
  have hE0 : E 0 = 1 := by simpa using hE.2
  refine ⟨1, fun _ => 1, fun _ _ => 1, by omega, fun _ => by norm_num, by simp, ?_, ?_, ?_, ?_⟩
  · intro _ _; simp
  · intro _ a b hab; exact absurd (Subsingleton.elim a b) hab
  · intro _; simp
  · intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    unfold depolarize
    rw [hE0]
    have htr : ((1 : M4).trace / 4) = 1 := by simp [Matrix.trace_one]
    rw [htr, one_smul, ← add_smul]
    simp

/-- Full visibility case (`v = 1`, `2 ≤ N`). -/
def H1 : Prop :=
  IsProjSimulable (depolarize 1 flaggedHesse) →
    ∀ (N : ℕ), 2 ≤ N → ∀ E : Fin N → M4, IsPOVM E → IsProjSimulable (depolarize 1 E)

/-- Partial visibility (`0 < v < 1`) with `2 ≤ N ≤ 16` outcomes. -/
def H2 : Prop :=
  ∀ v : ℝ, 0 < v → v < 1 → IsProjSimulable (depolarize v flaggedHesse) →
    ∀ (N : ℕ), 2 ≤ N → N ≤ 16 → ∀ E : Fin N → M4, IsPOVM E → IsProjSimulable (depolarize v E)

/-- Partial visibility (`0 < v < 1`) with `17 ≤ N` outcomes. -/
def H3 : Prop :=
  ∀ v : ℝ, 0 < v → v < 1 → IsProjSimulable (depolarize v flaggedHesse) →
    ∀ (N : ℕ), 17 ≤ N → ∀ E : Fin N → M4, IsPOVM E → IsProjSimulable (depolarize v E)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_flagged_hesse_ququart_projective_simulability.main := by
  intro h1 h2 h3 v hv0 hv1 hF N hN E hE
  by_cases hN1 : N = 1
  · subst hN1; exact base_N_one v E hE
  · by_cases hvz : v = 0
    · subst hvz; exact base_v_zero hN E hE
    · by_cases hvo : v = 1
      · subst hvo; exact h1 hF N (by omega) E hE
      · have hpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
        have hlt : v < 1 := lt_of_le_of_ne hv1 hvo
        by_cases hN16 : N ≤ 16
        · exact h2 v hpos hlt hF N (by omega) hN16 E hE
        · exact h3 v hpos hlt hF N (by omega) E hE

end OMA.R_flagged_hesse_ququart_projective_simulability_R1
