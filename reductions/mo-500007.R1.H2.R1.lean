import OMAReductions.R_mo_500007_R1
import Mathlib

-- Credit: @bigdegenenergy

open ArithmeticFunction Filter
open scoped Topology

namespace OMA.R_mo_500007_R1_H2_R1

private theorem term_nonneg (x : ℝ) (n : ℕ) : 0 ≤ vonMangoldt n / (n : ℝ) ^ x :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)

private theorem term_summable {x : ℝ} (hx : 1 < x) : Summable (fun n : ℕ ↦ vonMangoldt n / (n : ℝ) ^ x) := by
  have h := LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (vonMangoldt.abscissaOfAbsConv_residueClass_le_one (0 : ZMod 1)).trans_lt
      (by exact_mod_cast hx)
  simpa only [vonMangoldt.residueClass, Subsingleton.elim _ (0 : ZMod 1),
    Set.ofPred_true, Set.indicator_univ] using h

-- The weighted mass at exponent one is small along unbounded finite cutoffs.
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ m ≥ N,
    (∑ n ∈ Finset.range m, {p : ℕ | p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.indicator
      (fun p ↦ vonMangoldt p / (p : ℝ)) n) ≤ η * Real.log m

-- The full von Mangoldt series has a bounded scaled tail near one.
def H2 : Prop :=
  ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ x ∈ Set.Ioo (1 : ℝ) (1 + d),
    (x - 1) * (∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ x) ≤ B

private theorem compare_terms {n : ℕ} {x y : ℝ} (hn : 0 < n) :
    vonMangoldt n / (n : ℝ) ^ x = (n : ℝ) ^ (y - x) * (vonMangoldt n / (n : ℝ) ^ y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_sub hn']
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hn' x), ne_of_gt (Real.rpow_pos_of_pos hn' y)]

theorem main : H1 → H2 → OMA.R_mo_500007_R1.H2 := by
  classical
  intro hfinite htotal a ha ε δ hε hδ
  let w : Set ℕ := {p | p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}
  let term (x : ℝ) (n : ℕ) : ℝ := vonMangoldt n / (n : ℝ) ^ x
  obtain ⟨B, d, hB, hd, htotal⟩ := htotal
  have hsmall : 0 < ε / (4 * B) := by positivity
  obtain ⟨u, hu, hu'⟩ := ((eventually_lt_atBot (0 : ℝ)).and
    (Real.tendsto_exp_atBot.eventually (gt_mem_nhds hsmall))).exists
  let A := -2 * u
  have hA : 0 < A := by dsimp [A]; linarith
  have htail : Real.exp (-A / 2) * (2 * B) < ε / 2 := by
    rw [show -A / 2 = u by dsimp [A]; ring]
    have := (lt_div_iff₀ (show 0 < 4 * B by positivity)).mp hu'
    nlinarith
  -- At exponent x the terms beyond m have an exponential discount relative to y.
  let ρ := min δ d
  have hρ : 0 < ρ := lt_min hδ hd
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.eventually_gt_atTop (A / ρ))
  obtain ⟨m, hm, hmass'⟩ := hfinite a ha (ε / (2 * A)) (by positivity) N
  have hmass : (∑ n ∈ Finset.range m, w.indicator (term 1) n) ≤
      ε / (2 * A) * Real.log m := by
    simpa only [w, term, Real.rpow_one] using hmass'
  have hmlog : A / ρ < Real.log m := hN m hm
  have hlogpos : 0 < Real.log m := (div_pos hA hρ).trans hmlog
  let t : ℝ := A / Real.log m
  have ht : 0 < t := div_pos hA hlogpos
  have htlog : t * Real.log m = A := div_mul_cancel₀ _ hlogpos.ne'
  have htρ : t < ρ := by
    apply (div_lt_iff₀ hlogpos).mpr
    linarith [(div_lt_iff₀ hρ).mp hmlog]
  let x : ℝ := 1 + t
  let y : ℝ := 1 + t / 2
  have hx : 1 < x := by dsimp [x]; linarith
  have hy : 1 < y := by dsimp [y]; linarith
  have hy' : y < 1 + d := by
    dsimp [y]
    linarith [htρ.trans_le (min_le_right δ d)]
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · dsimp [x]
    linarith [htρ.trans_le (min_le_left δ d)]
  let low := (↑(Finset.range m) : Set ℕ).indicator (w.indicator (term 1))
  let high (n : ℕ) := Real.exp (-A / 2) * term y n
  have hlow : Summable low := by
    apply summable_of_hasFiniteSupport
    exact (Finset.range m).finite_toSet.subset Set.support_indicator_subset
  have hhigh : Summable high := (term_summable hy).mul_left _
  have hcomp : ∀ n, w.indicator (term x) n ≤ low n + high n := by
    intro n
    have hhigh_nonneg : 0 ≤ high n := mul_nonneg (Real.exp_pos _).le (term_nonneg _ _)
    have hlow_nonneg : 0 ≤ low n := Set.indicator_apply_nonneg fun _ ↦
      Set.indicator_apply_nonneg fun _ ↦ term_nonneg _ _
    by_cases hw : n ∈ w
    · have hp : n.Prime := hw.1
      rw [Set.indicator_of_mem hw]
      by_cases hn : n < m
      · have hl : low n = term 1 n := by
          simp [low, hn, hw]
        rw [hl]
        apply le_trans _ (le_add_of_nonneg_right hhigh_nonneg)
        dsimp only [term]
        rw [compare_terms (y := 1) hp.pos]
        refine mul_le_of_le_one_left (term_nonneg _ _) ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
          (by linarith)
      · apply le_trans _ (le_add_of_nonneg_left hlow_nonneg)
        dsimp only [term]
        rw [compare_terms (y := y) hp.pos]
        apply mul_le_mul_of_nonneg_right _ (term_nonneg _ _)
        have hnp : (0 : ℝ) < n := by exact_mod_cast hp.pos
        have hmp : (0 : ℝ) < m := lt_of_not_ge fun h ↦ by
          have hz : (m : ℝ) = 0 := le_antisymm h m.cast_nonneg
          simp [hz] at hlogpos
        have hlogs := Real.log_le_log hmp (show (m : ℝ) ≤ n by exact_mod_cast le_of_not_gt hn)
        rw [Real.rpow_def_of_pos hnp]
        apply Real.exp_le_exp.mpr
        rw [show y - x = -t / 2 by dsimp [x, y]; ring]
        nlinarith [mul_le_mul_of_nonneg_left hlogs ht.le]
    · rw [Set.indicator_of_notMem hw]
      exact add_nonneg hlow_nonneg hhigh_nonneg
  have hseries := ((term_summable hx).indicator w).tsum_le_tsum hcomp (hlow.add hhigh)
  rw [hlow.tsum_add hhigh] at hseries
  have hl : (∑' n, low n) = ∑ n ∈ Finset.range m, w.indicator (term 1) n := by
    exact (sum_eq_tsum_indicator _ _).symm
  have hh : (∑' n, high n) = Real.exp (-A / 2) * ∑' n, term y n := tsum_mul_left
  have hlε : t * (∑' n, low n) ≤ ε / 2 := by
    rw [hl]
    calc
      _ ≤ t * (ε / (2 * A) * Real.log m) := mul_le_mul_of_nonneg_left hmass ht.le
      _ = ε / 2 := by
        rw [show t * (ε / (2 * A) * Real.log m) =
          ε / (2 * A) * (t * Real.log m) by ring, htlog]
        field_simp [hA.ne']
  have htB : t * (∑' n, term y n) ≤ 2 * B := by
    have h := htotal y ⟨hy, hy'⟩
    rw [show y - 1 = t / 2 by dsimp [y]; ring] at h
    linarith
  have hhε : t * (∑' n, high n) ≤ ε / 2 := by
    rw [hh, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left htB (Real.exp_pos _).le).trans htail.le
  change (x - 1) * (∑' n, w.indicator (term x) n) ≤ ε
  rw [show x - 1 = t by dsimp [x]; ring]
  exact (mul_le_mul_of_nonneg_left hseries ht.le).trans (by linarith [hlε, hhε])

end OMA.R_mo_500007_R1_H2_R1
