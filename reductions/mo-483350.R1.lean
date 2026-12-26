import OMAStatements.S_mo_483350
import Mathlib.Data.Set.Finite.Basic

namespace OMA.R_mo_483350_R1

open OMA.S_mo_483350 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

private abbrev Path := ℕ → ℤ

private def evaluation (j : ℕ) (w : Path) : ℤ := w j

/-- There are infinitely many lower members of twin-prime pairs. -/
def H1 : Prop := {q : ℕ | q.Prime ∧ (q + 2).Prime}.Infinite

/-- The trajectories of the biased walk tend to positive infinity almost surely. -/
def H2 : Prop :=
  ∀ (μ : Measure Path) [IsProbabilityMeasure μ] (p : ℝ≥0∞),
    1 / 2 < p → p < 1 → iIndepFun evaluation μ →
    (∀ j, ∀ᵐ w ∂μ, w j = 1 ∨ w j = -1) →
    (∀ j, μ {w | w j = 1} = p) →
    ∀ᵐ w ∂μ, Tendsto (fun n => position evaluation n w) atTop atTop

private theorem crosses (f : ℕ → ℤ) (hstep : ∀ n, f (n + 1) ≤ f n + 1)
    (hdiv : Tendsto f atTop atTop) (N : ℕ) (q : ℤ) (hN : f N ≤ q) :
    ∃ n ≥ N, f n = q := by
  classical
  have hex : ∃ n, N ≤ n ∧ q ≤ f n :=
    ((eventually_ge_atTop N).and ((tendsto_atTop.1 hdiv) q)).exists
  let n := Nat.find hex
  have hn : N ≤ n ∧ q ≤ f n := Nat.find_spec hex
  refine ⟨n, hn.1, le_antisymm ?_ hn.2⟩
  by_cases he : n = N
  · simpa only [he] using hN
  · have hprev : ¬ (N ≤ n - 1 ∧ q ≤ f (n - 1)) :=
      Nat.find_min hex (show n - 1 < n by omega)
    have hlt : f (n - 1) < q := by omega
    have hu := hstep (n - 1)
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc] at hu
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_483350.main := by
  intro twins drift Ω _ μ _ step p hp hp' hmeas hindep hsign hfreq
  let path : Ω → Path := fun ω j => step j ω
  let ν := Measure.map path μ
  have hpath : Measurable path := measurable_pi_lambda path hmeas
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hpath.aemeasurable
  have heval (j : ℕ) : Measurable (evaluation j) := measurable_pi_apply j
  have hνindep : iIndepFun evaluation ν := by
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
    intro S sets hsets
    have hInter : MeasurableSet (⋂ j ∈ S, evaluation j ⁻¹' sets j) :=
      MeasurableSet.biInter S.finite_toSet.countable (fun j hj => heval j (hsets j hj))
    have hmap (j : ℕ) (hj : j ∈ S) : ν (evaluation j ⁻¹' sets j) = μ (step j ⁻¹' sets j) :=
      Measure.map_apply hpath (heval j (hsets j hj))
    rw [Finset.prod_congr rfl hmap]
    change Measure.map path μ _ = _
    rw [Measure.map_apply hpath hInter]
    simpa only [Set.preimage_iInter, Set.preimage_preimage, Function.comp_def, evaluation, path] using
      hindep.measure_inter_preimage_eq_mul S hsets
  have hνsign (j : ℕ) : ∀ᵐ w ∂ν, w j = 1 ∨ w j = -1 := by
    have hset : MeasurableSet {w : Path | w j = 1 ∨ w j = -1} :=
      (heval j (measurableSet_singleton (1 : ℤ))).union
        (heval j (measurableSet_singleton (-1 : ℤ)))
    exact (ae_map_iff hpath.aemeasurable hset).2 (hsign j)
  have hνfreq (j : ℕ) : ν {w : Path | w j = 1} = p := by
    change Measure.map path μ (evaluation j ⁻¹' {1}) = p
    rw [Measure.map_apply hpath (heval j (measurableSet_singleton (1 : ℤ)))]
    exact hfreq j
  have hdiv : ∀ᵐ ω ∂μ, Tendsto (fun n => position step n ω) atTop atTop :=
    ae_of_ae_map hpath.aemeasurable (drift ν p hp hp' hνindep hνsign hνfreq)
  have signs : ∀ᵐ ω ∂μ, ∀ j, step j ω = 1 ∨ step j ω = -1 := ae_all_iff.2 hsign
  filter_upwards [signs, hdiv] with ω hs hωdiv
  intro N
  let f := fun n => position step n ω
  have inc (j : ℕ) : f (j + 1) ≤ f j + 1 := by
    simp only [f, position, Finset.sum_range_succ]
    rcases hs j with h | h <;> omega
  obtain ⟨q, hq, hlarge⟩ :=
    twins.exists_notMem_finset (Finset.range ((f N).toNat + 1))
  have hN : f N ≤ (q : ℤ) := by
    rw [Finset.mem_range] at hlarge
    omega
  obtain ⟨n, hn, hfn⟩ := crosses f inc hωdiv N q hN
  refine ⟨n, hn, ?_⟩
  change (f n).toNat.Prime ∧ (f n + 2).toNat.Prime
  rw [hfn]
  have hsum : ((q : ℤ) + 2).toNat = q + 2 := by omega
  rw [Int.toNat_natCast, hsum]
  exact hq

end OMA.R_mo_483350_R1
