import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Secondary major-arc refinement, Parseval phase-balance stripping, and deep minor-arc
energy sharpening for mo-365621.R1.H3.R1.H2.R1.H3.

We refine the mid-energy minor-arc integral
  ∫ α in minorMid n, (bulkCosSum n α ^ 2 - bulkSinSum n α ^ 2) = o(2 * n)
by introducing the squared secondary cutoff Q2(N) = floor(N^(1/8)) and half-width
W2(N) = Q2(N) / N, partitioning minorMid n into five measurable sets:
  1. intermLow n: α in secondary major arcs with E_bulk <= (2 * n)^(3/2),
     eliminated unconditionally by volume(secMajorArcs) <= 2 * Q2^3 / N <= 2 * N^(-5/8);
  2. intermPeak n: α in secondary major arcs with E_bulk > (2 * n)^(3/2) (Hypothesis H1);
  3. deepHigh n: α outside secondary major arcs with E_bulk > (2 * n)^(61/32),
     eliminated via Dirichlet approximation at scale Q2(2 * n) from Hypothesis H2;
  4. deepBalanced n: α outside secondary major arcs with E_bulk <= (2 * n)^(61/32) and
     |C^2 - S^2| <= E_bulk / (Nat.log 2 (2 * n) + 1)^3, eliminated unconditionally via
     exact Parseval orthogonality ∫_0^1 E_bulk = ∑ log(p)^2 <= (2 * n) * (log (2 * n))^2;
  5. deepCore n: remaining deep unbalanced minor-arc core (Hypothesis H3).
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1

open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private def majorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (arcCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth N) ((a : ℝ) / (q : ℝ) + arcWidth N)

private def minorHalf (N : ℕ) : Set ℝ :=
  Set.Ioo (arcWidth N) (1 / 2 : ℝ) \ majorArcs N

private def secCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt N))

private noncomputable def secWidth (N : ℕ) : ℝ :=
  (secCutoff N : ℝ) / (N : ℝ)

private def secMajorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (secCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)

private def bulkPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime

private noncomputable def bulkCosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ bulkPrimes n,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkSinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ bulkPrimes n,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkEnergy (n : ℕ) (α : ℝ) : ℝ :=
  (bulkCosSum n α) ^ 2 + (bulkSinSum n α) ^ 2

private noncomputable def bulkDiff (n : ℕ) (α : ℝ) : ℝ :=
  (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2

private noncomputable def lowEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)

private noncomputable def highEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32)

private noncomputable def intermEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ ((3 : ℝ) / 2)

private noncomputable def deepHighEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 32)

private noncomputable def balFactor (n : ℕ) : ℝ :=
  ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ^ 3

private def minorMid (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) | lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n}

private def intermLow (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) |
    lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n ∧
    α ∈ secMajorArcs (2 * n) ∧ bulkEnergy n α ≤ intermEnergy n}

private def intermPeak (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) |
    lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n ∧
    α ∈ secMajorArcs (2 * n) ∧ intermEnergy n < bulkEnergy n α}

private def deepHigh (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) |
    lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n ∧
    α ∉ secMajorArcs (2 * n) ∧ deepHighEnergy n < bulkEnergy n α}

private def deepBalanced (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) |
    lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n ∧
    α ∉ secMajorArcs (2 * n) ∧ bulkEnergy n α ≤ deepHighEnergy n ∧
    |bulkDiff n α| ≤ bulkEnergy n α / balFactor n}

private def deepCore (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) |
    lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n ∧
    α ∉ secMajorArcs (2 * n) ∧ bulkEnergy n α ≤ deepHighEnergy n ∧
    bulkEnergy n α / balFactor n < |bulkDiff n α|}

/-- Hypothesis 1: secondary major-arc peak contribution at scale Q2(2 * n) = floor((2 * n)^(1/8))
and energy above (2 * n)^(3/2) is o(2 * n). -/
def H1 : Prop :=
  (fun n : ℕ =>
    let N := 2 * n
    let Q1 := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))
    let W1 : ℝ := (Q1 : ℝ) / (N : ℝ)
    let Q2 := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
    let W2 : ℝ := (Q2 : ℝ) / (N : ℝ)
    let P := (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime
    let C (α : ℝ) := ∑ p ∈ P, Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)
    let S (α : ℝ) := ∑ p ∈ P, Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)
    let E (α : ℝ) := C α ^ 2 + S α ^ 2
    let M1 : Set ℝ := ⋃ q ∈ Finset.Icc 1 Q1, ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - W1) ((a : ℝ) / (q : ℝ) + W1)
    let M2 : Set ℝ := ⋃ q ∈ Finset.Icc 1 Q2, ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - W2) ((a : ℝ) / (q : ℝ) + W2)
    ∫ α in {α ∈ Set.Ioo W1 (1 / 2 : ℝ) \ M1 |
        (N : ℝ) / ((Nat.log 2 N + 1 : ℕ) : ℝ) < E α ∧ E α ≤ (N : ℝ) ^ ((63 : ℝ) / 32) ∧
        α ∈ M2 ∧ (N : ℝ) ^ ((3 : ℝ) / 2) < E α},
      (C α ^ 2 - S α ^ 2))
    =o[Filter.atTop]
  (fun n : ℕ => ((2 * n : ℕ) : ℝ))

/-- Hypothesis 2: sharpened Vinogradov-Vaughan L^infty bound at the squared cutoff
Q2(2 * n) = floor((2 * n)^(1/8)), lowering the bulk energy ceiling to (2 * n)^(61/32). -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let N := 2 * n
    let Q2 := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
    let P := (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime
    ∀ (α : ℝ) (q a : ℕ), Q2 < q → q ≤ N / Q2 → Nat.Coprime a q → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ p ∈ P, Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 +
      (∑ p ∈ P, Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 ≤
      (N : ℝ) ^ ((61 : ℝ) / 32)

/-- Hypothesis 3: deep unbalanced minor-arc core cancellation outside secondary major arcs
at scale Q2(2 * n), with energy in ((2 * n) / (Nat.log 2 (2 * n) + 1), (2 * n)^(61/32)]
and phase imbalance |C^2 - S^2| > E_bulk / (Nat.log 2 (2 * n) + 1)^3. -/
def H3 : Prop :=
  (fun n : ℕ =>
    let N := 2 * n
    let Q1 := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))
    let W1 : ℝ := (Q1 : ℝ) / (N : ℝ)
    let Q2 := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
    let W2 : ℝ := (Q2 : ℝ) / (N : ℝ)
    let P := (Finset.Icc (max 3 (Nat.sqrt N)) (N - Nat.sqrt N)).filter Nat.Prime
    let C (α : ℝ) := ∑ p ∈ P, Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)
    let S (α : ℝ) := ∑ p ∈ P, Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)
    let E (α : ℝ) := C α ^ 2 + S α ^ 2
    let M1 : Set ℝ := ⋃ q ∈ Finset.Icc 1 Q1, ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - W1) ((a : ℝ) / (q : ℝ) + W1)
    let M2 : Set ℝ := ⋃ q ∈ Finset.Icc 1 Q2, ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - W2) ((a : ℝ) / (q : ℝ) + W2)
    ∫ α in {α ∈ Set.Ioo W1 (1 / 2 : ℝ) \ M1 |
        (N : ℝ) / ((Nat.log 2 N + 1 : ℕ) : ℝ) < E α ∧ E α ≤ (N : ℝ) ^ ((63 : ℝ) / 32) ∧
        α ∉ M2 ∧ E α ≤ (N : ℝ) ^ ((61 : ℝ) / 32) ∧
        E α / (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 3) < |C α ^ 2 - S α ^ 2|},
      (C α ^ 2 - S α ^ 2))
    =o[Filter.atTop]
  (fun n : ℕ => ((2 * n : ℕ) : ℝ))

section Helpers

private lemma one_le_arcCutoff (N : ℕ) (hN : 1 ≤ N) : 1 ≤ arcCutoff N := by
  unfold arcCutoff
  have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma one_le_secCutoff (N : ℕ) (hN : 1 ≤ N) : 1 ≤ secCutoff N := by
  unfold secCutoff
  have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma secCutoff_le_sqrt (N : ℕ) : secCutoff N ≤ Nat.sqrt N := by
  unfold secCutoff
  exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)

private lemma secCutoff_pow_eight_le (N : ℕ) : (secCutoff N) ^ 8 ≤ N := by
  unfold secCutoff
  set s1 : ℕ := Nat.sqrt N
  set s2 : ℕ := Nat.sqrt s1
  set s3 : ℕ := Nat.sqrt s2
  have h3 : s3 ^ 2 ≤ s2 := by simpa [sq] using Nat.sqrt_le s2
  have h2 : s2 ^ 2 ≤ s1 := by simpa [sq] using Nat.sqrt_le s1
  have h1 : s1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h4 : s3 ^ 4 ≤ s1 := by
    calc s3 ^ 4 = (s3 ^ 2) ^ 2 := by ring
      _ ≤ s2 ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ s1 := h2
  calc s3 ^ 8 = (s3 ^ 4) ^ 2 := by ring
    _ ≤ s1 ^ 2 := Nat.pow_le_pow_left h4 2
    _ ≤ N := h1

private lemma arcWidth_nonneg (N : ℕ) : 0 ≤ arcWidth N := by
  unfold arcWidth
  positivity

private lemma secWidth_nonneg (N : ℕ) : 0 ≤ secWidth N := by
  unfold secWidth
  positivity

private lemma secWidth_lt_half (N : ℕ) (hN : 5 ≤ N) : secWidth N < 1 / 2 := by
  unfold secWidth
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [div_lt_iff₀ hNpos]
  have hle : secCutoff N ≤ Nat.sqrt N := secCutoff_le_sqrt N
  have hsq : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h2lt : 2 * Nat.sqrt N < N := by nlinarith
  have h2Q : 2 * secCutoff N < N := by omega
  have h2Qr : (2 : ℝ) * (secCutoff N : ℝ) < (N : ℝ) := by exact_mod_cast h2Q
  linarith

private lemma minorHalf_subset_Icc (N : ℕ) :
    minorHalf N ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := by
  intro α hα
  have hW : 0 ≤ arcWidth N := arcWidth_nonneg N
  exact ⟨le_trans hW (le_of_lt hα.1.1), le_of_lt hα.1.2⟩

private lemma minorMid_subset_Icc (n : ℕ) :
    minorMid n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
  fun _ hα => minorHalf_subset_Icc (2 * n) hα.1

private lemma continuous_bulkCosSum (n : ℕ) : Continuous (bulkCosSum n) := by
  unfold bulkCosSum
  fun_prop

private lemma continuous_bulkSinSum (n : ℕ) : Continuous (bulkSinSum n) := by
  unfold bulkSinSum
  fun_prop

private lemma continuous_bulkEnergy (n : ℕ) : Continuous (bulkEnergy n) := by
  unfold bulkEnergy
  exact ((continuous_bulkCosSum n).pow 2).add ((continuous_bulkSinSum n).pow 2)

private lemma continuous_bulkDiff (n : ℕ) : Continuous (bulkDiff n) := by
  unfold bulkDiff
  exact ((continuous_bulkCosSum n).pow 2).sub ((continuous_bulkSinSum n).pow 2)

private lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  refine Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

private lemma measurableSet_secMajorArcs (N : ℕ) : MeasurableSet (secMajorArcs N) := by
  unfold secMajorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  refine Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

private lemma measurableSet_minorHalf (N : ℕ) : MeasurableSet (minorHalf N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma measurableSet_minorMid (n : ℕ) : MeasurableSet (minorMid n) := by
  have heq : minorMid n = minorHalf (2 * n) ∩ (bulkEnergy n) ⁻¹' Set.Ioc (lowEnergy n) (highEnergy n) := rfl
  rw [heq]
  exact (measurableSet_minorHalf (2 * n)).inter
    (measurableSet_Ioc.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_intermLow (n : ℕ) : MeasurableSet (intermLow n) := by
  have heq : intermLow n = (minorMid n ∩ secMajorArcs (2 * n)) ∩
      (bulkEnergy n) ⁻¹' Set.Iic (intermEnergy n) := by
    ext α; simp only [intermLow, minorMid, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
      Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((measurableSet_minorMid n).inter (measurableSet_secMajorArcs (2 * n))).inter
    (measurableSet_Iic.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_intermPeak (n : ℕ) : MeasurableSet (intermPeak n) := by
  have heq : intermPeak n = (minorMid n ∩ secMajorArcs (2 * n)) ∩
      (bulkEnergy n) ⁻¹' Set.Ioi (intermEnergy n) := by
    ext α; simp only [intermPeak, minorMid, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((measurableSet_minorMid n).inter (measurableSet_secMajorArcs (2 * n))).inter
    (measurableSet_Ioi.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_deepHigh (n : ℕ) : MeasurableSet (deepHigh n) := by
  have heq : deepHigh n = (minorMid n \ secMajorArcs (2 * n)) ∩
      (bulkEnergy n) ⁻¹' Set.Ioi (deepHighEnergy n) := by
    ext α; simp only [deepHigh, minorMid, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage,
      Set.mem_Ioi, Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((measurableSet_minorMid n).diff (measurableSet_secMajorArcs (2 * n))).inter
    (measurableSet_Ioi.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_deepBalanced (n : ℕ) : MeasurableSet (deepBalanced n) := by
  have hcont_sub : Continuous (fun α : ℝ => |bulkDiff n α| - bulkEnergy n α / balFactor n) :=
    ((continuous_bulkDiff n).abs).sub ((continuous_bulkEnergy n).div_const _)
  have heq : deepBalanced n = ((minorMid n \ secMajorArcs (2 * n)) ∩
      (bulkEnergy n) ⁻¹' Set.Iic (deepHighEnergy n)) ∩
      (fun α : ℝ => |bulkDiff n α| - bulkEnergy n α / balFactor n) ⁻¹' Set.Iic 0 := by
    ext α
    simp only [deepBalanced, minorMid, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic,
      Set.mem_ofPred_eq, sub_nonpos]
    tauto
  rw [heq]
  exact (((measurableSet_minorMid n).diff (measurableSet_secMajorArcs (2 * n))).inter
    (measurableSet_Iic.preimage (continuous_bulkEnergy n).measurable)).inter
    (measurableSet_Iic.preimage hcont_sub.measurable)

private lemma measurableSet_deepCore (n : ℕ) : MeasurableSet (deepCore n) := by
  have hcont_sub : Continuous (fun α : ℝ => |bulkDiff n α| - bulkEnergy n α / balFactor n) :=
    ((continuous_bulkDiff n).abs).sub ((continuous_bulkEnergy n).div_const _)
  have heq : deepCore n = ((minorMid n \ secMajorArcs (2 * n)) ∩
      (bulkEnergy n) ⁻¹' Set.Iic (deepHighEnergy n)) ∩
      (fun α : ℝ => |bulkDiff n α| - bulkEnergy n α / balFactor n) ⁻¹' Set.Ioi 0 := by
    ext α
    simp only [deepCore, minorMid, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic,
      Set.mem_Ioi, Set.mem_ofPred_eq, sub_pos]
    tauto
  rw [heq]
  exact (((measurableSet_minorMid n).diff (measurableSet_secMajorArcs (2 * n))).inter
    (measurableSet_Iic.preimage (continuous_bulkEnergy n).measurable)).inter
    (measurableSet_Ioi.preimage hcont_sub.measurable)

private lemma abs_bulkDiff_le_bulkEnergy (n : ℕ) (α : ℝ) :
    |bulkDiff n α| ≤ bulkEnergy n α := by
  unfold bulkDiff bulkEnergy
  have h1 : 0 ≤ (bulkCosSum n α) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (bulkSinSum n α) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

private lemma bulkEnergy_nonneg (n : ℕ) (α : ℝ) : 0 ≤ bulkEnergy n α := by
  unfold bulkEnergy
  positivity

private lemma volume_secMajorArcs_le (N : ℕ) :
    volume (secMajorArcs N) ≤ ENNReal.ofReal ((secCutoff N : ℝ) ^ 2 * (2 * secWidth N)) := by
  unfold secMajorArcs
  have h1 : volume (⋃ q ∈ Finset.Icc 1 (secCutoff N),
      ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) ≤
      ∑ q ∈ Finset.Icc 1 (secCutoff N),
        volume (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) :=
    measure_biUnion_finset_le _ _
  have h2 : ∀ q ∈ Finset.Icc 1 (secCutoff N),
      volume (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) ≤
      (secCutoff N : ENNReal) * ENNReal.ofReal (2 * secWidth N) := by
    intro q hq
    have hqle : q ≤ secCutoff N := (Finset.mem_Icc.mp hq).2
    have hu : volume (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) ≤
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          volume (Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) :=
      measure_biUnion_finset_le _ _
    have heach : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        volume (Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) =
        ENNReal.ofReal (2 * secWidth N) := by
      intro a _
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at hu
    have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card ≤ secCutoff N :=
      le_trans (Finset.card_filter_le _ _) (by simpa [Finset.card_range] using hqle)
    have hcard' : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ENNReal) ≤
        (secCutoff N : ENNReal) := Nat.cast_le.mpr hcard
    exact le_trans hu (by gcongr)
  have h3 : ∑ q ∈ Finset.Icc 1 (secCutoff N),
      volume (⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - secWidth N) ((a : ℝ) / (q : ℝ) + secWidth N)) ≤
      ∑ _q ∈ Finset.Icc 1 (secCutoff N),
        (secCutoff N : ENNReal) * ENNReal.ofReal (2 * secWidth N) :=
    Finset.sum_le_sum h2
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h3
  have hcardQ : (secCutoff N + 1 - 1 : ℕ) = secCutoff N := by omega
  rw [hcardQ] at h3
  have hcast : (secCutoff N : ENNReal) * ((secCutoff N : ENNReal) * ENNReal.ofReal (2 * secWidth N)) =
      ENNReal.ofReal ((secCutoff N : ℝ) ^ 2 * (2 * secWidth N)) := by
    rw [← mul_assoc]
    have hsq_nn : (0 : ℝ) ≤ (secCutoff N : ℝ) ^ 2 := sq_nonneg _
    rw [ENNReal.ofReal_mul hsq_nn, sq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcast] at h3
  exact le_trans h1 h3

private lemma intermLow_integral_isLittleO :
    (fun n : ℕ => ∫ α in intermLow n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
  have h2n_atTop : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨M, fun n hn => ?_⟩
    have : (M : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * n)
    linarith
  have hrpow_zero : Tendsto (fun n : ℕ => 2 * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 8))
      Filter.atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 8)) Filter.atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
    have h1 := (h0.comp h2n_atTop).const_mul (2 : ℝ)
    simpa using h1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤ c := by
    have hball := (Metric.tendsto_atTop.mp hrpow_zero) c hc
    obtain ⟨N₁, hN₁⟩ := hball
    refine Filter.eventually_atTop.mpr ⟨max 1 N₁, fun n hn => ?_⟩
    have hdist := hN₁ n (le_trans (le_max_right 1 N₁) hn)
    have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_left 1 N₁) hn
      exact_mod_cast (by omega : 0 < 2 * n)
    have hnn : 0 ≤ 2 * ((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact le_of_lt hdist
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hge
  set N : ℕ := 2 * n
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsub_Icc : intermLow n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
    fun _ hα => minorHalf_subset_Icc (2 * n) hα.1
  have hsub_sec : intermLow n ⊆ secMajorArcs N := fun _ hα => hα.2.2.2.1
  have hvol_le : volume (intermLow n) ≤ ENNReal.ofReal ((secCutoff N : ℝ) ^ 2 * (2 * secWidth N)) :=
    le_trans (measure_mono hsub_sec) (volume_secMajorArcs_le N)
  have hvol_fin : volume (intermLow n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le
  have htoReal_le : (volume (intermLow n)).toReal ≤ (secCutoff N : ℝ) ^ 2 * (2 * secWidth N) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    have hnn : 0 ≤ (secCutoff N : ℝ) ^ 2 * (2 * secWidth N) := by
      have := secWidth_nonneg N
      positivity
    rw [ENNReal.toReal_ofReal hnn] at h1
    exact h1
  have hQ3_le : (secCutoff N : ℝ) ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 8) := by
    have hpow8_nat : (secCutoff N) ^ 8 ≤ N := secCutoff_pow_eight_le N
    have hpow8 : (secCutoff N : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hpow8_nat
    have h1 : ((secCutoff N : ℝ) ^ 8) ^ ((3 : ℝ) / 8) ≤ (N : ℝ) ^ ((3 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) hpow8 (by norm_num)
    have h2 : ((secCutoff N : ℝ) ^ 8) ^ ((3 : ℝ) / 8) = (secCutoff N : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (secCutoff N : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [h2] at h1
    exact h1
  have hvol_rpow : (volume (intermLow n)).toReal ≤ 2 * (N : ℝ) ^ (-(5 : ℝ) / 8) := by
    have hrew : (secCutoff N : ℝ) ^ 2 * (2 * secWidth N) = 2 * ((secCutoff N : ℝ) ^ 3 / (N : ℝ)) := by
      unfold secWidth
      ring
    have hdiv : (secCutoff N : ℝ) ^ 3 / (N : ℝ) ≤ (N : ℝ) ^ (-(5 : ℝ) / 8) := by
      calc (secCutoff N : ℝ) ^ 3 / (N : ℝ)
          ≤ (N : ℝ) ^ ((3 : ℝ) / 8) / (N : ℝ) := div_le_div_of_nonneg_right hQ3_le (le_of_lt hNpos)
        _ = (N : ℝ) ^ ((3 : ℝ) / 8) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((3 : ℝ) / 8 - 1) := (Real.rpow_sub hNpos _ _).symm
        _ = (N : ℝ) ^ (-(5 : ℝ) / 8) := by norm_num
    linarith
  have hint_norm : IntegrableOn (fun α : ℝ => ‖bulkDiff n α‖) (intermLow n) volume :=
    ((continuous_bulkDiff n).norm).integrableOn_Icc.mono_set hsub_Icc
  have hint_const : IntegrableOn (fun _α : ℝ => intermEnergy n) (intermLow n) volume :=
    integrableOn_const (hs := hvol_fin)
  have hbound1 : ‖∫ α in intermLow n, bulkDiff n α‖ ≤ ∫ α in intermLow n, ‖bulkDiff n α‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hbound2 : ∫ α in intermLow n, ‖bulkDiff n α‖ ≤ ∫ _α in intermLow n, intermEnergy n := by
    refine MeasureTheory.setIntegral_mono_on hint_norm hint_const (measurableSet_intermLow n) fun α hα => ?_
    rw [Real.norm_eq_abs]
    exact le_trans (abs_bulkDiff_le_bulkEnergy n α) hα.2.2.2.2
  have hconst_eq : ∫ _α in intermLow n, intermEnergy n = (volume (intermLow n)).toReal * intermEnergy n := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    rfl
  have hinterm_nn : 0 ≤ intermEnergy n := by
    unfold intermEnergy
    positivity
  have hprod : (2 * (N : ℝ) ^ (-(5 : ℝ) / 8)) * intermEnergy n =
      (2 * (N : ℝ) ^ (-(1 : ℝ) / 8)) * (N : ℝ) := by
    unfold intermEnergy
    have hmul1 : (N : ℝ) ^ (-(5 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 2) =
        (N : ℝ) ^ (-(5 : ℝ) / 8 + (3 : ℝ) / 2) := (Real.rpow_add hNpos _ _).symm
    have hmul2 : (N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ) =
        (N : ℝ) ^ (-(1 : ℝ) / 8 + (1 : ℝ)) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    have hexp : (-(5 : ℝ) / 8 + (3 : ℝ) / 2) = (-(1 : ℝ) / 8 + (1 : ℝ)) := by norm_num
    calc (2 * (N : ℝ) ^ (-(5 : ℝ) / 8)) * (N : ℝ) ^ ((3 : ℝ) / 2)
        = 2 * ((N : ℝ) ^ (-(5 : ℝ) / 8) * (N : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ = 2 * (N : ℝ) ^ (-(5 : ℝ) / 8 + (3 : ℝ) / 2) := by rw [hmul1]
      _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 8 + (1 : ℝ)) := by rw [hexp]
      _ = 2 * ((N : ℝ) ^ (-(1 : ℝ) / 8) * (N : ℝ)) := by rw [← hmul2]
      _ = (2 * (N : ℝ) ^ (-(1 : ℝ) / 8)) * (N : ℝ) := by ring
  have hnormN : ‖(N : ℝ)‖ = (N : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hnormN]
  calc ‖∫ α in intermLow n, bulkDiff n α‖
      ≤ (volume (intermLow n)).toReal * intermEnergy n := by linarith [hbound1, hbound2, hconst_eq]
    _ ≤ (2 * (N : ℝ) ^ (-(5 : ℝ) / 8)) * intermEnergy n :=
        mul_le_mul_of_nonneg_right hvol_rpow hinterm_nn
    _ = (2 * (N : ℝ) ^ (-(1 : ℝ) / 8)) * (N : ℝ) := hprod
    _ ≤ c * (N : ℝ) := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

private lemma integral_cos_int_two_pi (k : ℤ) :
    ∫ α in (0 : ℝ)..(1 : ℝ), Real.cos (2 * Real.pi * (k : ℝ) * α) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hck : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      have hk_r : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      positivity
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 : ℝ),
        HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
          (Real.cos (2 * Real.pi * (k : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * t))
          (Real.cos (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ))) x :=
        (Real.hasDerivAt_sin _).comp x h1
      have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
      have hsimp : Real.cos (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ)) /
          (2 * Real.pi * (k : ℝ)) = Real.cos (2 * Real.pi * (k : ℝ) * x) :=
        mul_div_cancel_right₀ _ hck
      rwa [hsimp] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * t))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin (2 * Real.pi * (k : ℝ) * 1) = 0 := by
      have heq : 2 * Real.pi * (k : ℝ) * 1 = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    rw [hsin1]
    simp

private lemma bulkEnergy_eq_double_sum (n : ℕ) (α : ℝ) :
    bulkEnergy n α =
      ∑ p ∈ bulkPrimes n, ∑ q ∈ bulkPrimes n,
        (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) := by
  unfold bulkEnergy bulkCosSum bulkSinSum
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have htrig :
      Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) *
        Real.cos (2 * Real.pi * ((q : ℝ) - (n : ℝ)) * α) +
      Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) *
        Real.sin (2 * Real.pi * ((q : ℝ) - (n : ℝ)) * α) =
      Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) := by
    rw [← Real.cos_sub]
    congr 1
    push_cast
    ring
  calc Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) *
          (Real.log (q : ℝ) * Real.cos (2 * Real.pi * ((q : ℝ) - (n : ℝ)) * α)) +
        Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) *
          (Real.log (q : ℝ) * Real.sin (2 * Real.pi * ((q : ℝ) - (n : ℝ)) * α))
      = (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          (Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) *
            Real.cos (2 * Real.pi * ((q : ℝ) - (n : ℝ)) * α) +
           Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) *
            Real.sin (2 * Real.pi * ((q : ℝ) - (n : ℝ)) * α)) := by ring
    _ = (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) := by rw [htrig]

private lemma parseval_bulkEnergy (n : ℕ) :
    ∫ α in Set.Icc (0 : ℝ) (1 : ℝ), bulkEnergy n α =
      ∑ p ∈ bulkPrimes n, (Real.log (p : ℝ)) ^ 2 := by
  have hae : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) (1 : ℝ) :=
    MeasureTheory.Ioc_ae_eq_Icc.symm
  rw [MeasureTheory.setIntegral_congr_set hae,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hfun : (fun α : ℝ => bulkEnergy n α) =
      (fun α : ℝ => ∑ p ∈ bulkPrimes n, ∑ q ∈ bulkPrimes n,
        (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)) := by
    ext α
    exact bulkEnergy_eq_double_sum n α
  rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ q ∈ bulkPrimes n,
          (∫ α in (0 : ℝ)..(1 : ℝ), (Real.log (p : ℝ) * Real.log (q : ℝ)) *
            Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)) =
          if q = p then (Real.log (p : ℝ)) ^ 2 else 0 := by
        intro q _
        rw [intervalIntegral.integral_const_mul, integral_cos_int_two_pi ((p : ℤ) - (q : ℤ))]
        by_cases hqp : q = p
        · subst hqp
          simp [sq]
        · have hne : ((p : ℤ) - (q : ℤ)) ≠ 0 := by omega
          simp [hqp, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (bulkPrimes n) p]
      simp [hp]
    · intro q _
      exact (by fun_prop : Continuous fun α : ℝ =>
        (Real.log (p : ℝ) * Real.log (q : ℝ)) *
          Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1
  · intro p _
    exact (by fun_prop : Continuous fun α : ℝ => ∑ q ∈ bulkPrimes n,
      (Real.log (p : ℝ) * Real.log (q : ℝ)) *
        Real.cos (2 * Real.pi * (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1

private lemma parseval_bulkEnergy_le (n : ℕ) (hn : 1 ≤ n) :
    ∫ α in Set.Icc (0 : ℝ) (1 : ℝ), bulkEnergy n α ≤
      ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 := by
  rw [parseval_bulkEnergy n]
  have hsub : bulkPrimes n ⊆ Finset.Icc 1 (2 * n) := by
    intro p hp
    unfold bulkPrimes at hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    omega
  have hcard : (bulkPrimes n).card ≤ 2 * n := by
    have h1 := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using h1
  have hterm : ∀ p ∈ bulkPrimes n, (Real.log (p : ℝ)) ^ 2 ≤ (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 := by
    intro p hp
    have hpmem := hsub hp
    simp only [Finset.mem_Icc] at hpmem
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpmem.1
    have hpN : (p : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hpmem.2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have hlog_le : Real.log (p : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hpN
    nlinarith
  calc ∑ p ∈ bulkPrimes n, (Real.log (p : ℝ)) ^ 2
      ≤ ∑ _p ∈ bulkPrimes n, (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ = ((bulkPrimes n).card : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

private lemma deepBalanced_integral_isLittleO :
    (fun n : ℕ => ∫ α in deepBalanced n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
  have hlog_atTop : Tendsto (fun n : ℕ => ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨2 ^ M, fun n hn => ?_⟩
    have hle : M ≤ Nat.log 2 (2 * n) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hMr : (M : ℝ) ≤ ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ Nat.log 2 (2 * n) + 1)
    linarith
  have hratio_zero : Tendsto (fun n : ℕ => (Real.log 2) ^ 2 / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log 2) ^ 2 / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ≤ c := by
    have hball := (Metric.tendsto_atTop.mp hratio_zero) c hc
    obtain ⟨N₁, hN₁⟩ := hball
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    have hdist := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact le_of_lt hdist
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hge
  have hsub_half : deepBalanced n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
    fun _ hα => minorHalf_subset_Icc (2 * n) hα.1
  have hsub_unit : deepBalanced n ⊆ Set.Icc (0 : ℝ) (1 : ℝ) :=
    fun α hα => ⟨(hsub_half hα).1, le_trans (hsub_half hα).2 (by norm_num)⟩
  have hbal_pos : 0 < balFactor n := by
    unfold balFactor
    positivity
  have hint_norm : IntegrableOn (fun α : ℝ => ‖bulkDiff n α‖) (deepBalanced n) volume :=
    ((continuous_bulkDiff n).norm).integrableOn_Icc.mono_set hsub_unit
  have hint_en_div : IntegrableOn (fun α : ℝ => bulkEnergy n α / balFactor n) (deepBalanced n) volume :=
    ((continuous_bulkEnergy n).div_const _).integrableOn_Icc.mono_set hsub_unit
  have hint_en_unit : IntegrableOn (bulkEnergy n) (Set.Icc (0 : ℝ) (1 : ℝ)) volume :=
    (continuous_bulkEnergy n).integrableOn_Icc
  have hbound1 : ‖∫ α in deepBalanced n, bulkDiff n α‖ ≤ ∫ α in deepBalanced n, ‖bulkDiff n α‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hbound2 : ∫ α in deepBalanced n, ‖bulkDiff n α‖ ≤
      ∫ α in deepBalanced n, (bulkEnergy n α / balFactor n) := by
    refine MeasureTheory.setIntegral_mono_on hint_norm hint_en_div (measurableSet_deepBalanced n)
      fun α hα => ?_
    rw [Real.norm_eq_abs]
    exact hα.2.2.2.2.2
  have hbound3 : ∫ α in deepBalanced n, (bulkEnergy n α / balFactor n) =
      (∫ α in deepBalanced n, bulkEnergy n α) / balFactor n :=
    MeasureTheory.integral_div _ _
  have hbound4 : ∫ α in deepBalanced n, bulkEnergy n α ≤
      ∫ α in Set.Icc (0 : ℝ) (1 : ℝ), bulkEnergy n α :=
    MeasureTheory.setIntegral_mono_set hint_en_unit
      (Eventually.of_forall fun α => bulkEnergy_nonneg n α)
      (Eventually.of_forall hsub_unit)
  have hbound5 : ∫ α in Set.Icc (0 : ℝ) (1 : ℝ), bulkEnergy n α ≤
      ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 :=
    parseval_bulkEnergy_le n hge
  have hlog_le : Real.log ((2 * n : ℕ) : ℝ) ≤
      ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hlt_nat : 2 * n < 2 ^ (Nat.log 2 (2 * n) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (2 * n)
    have hlt_r : ((2 * n : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 (2 * n) + 1)) := by
      exact_mod_cast le_of_lt hlt_nat
    have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    calc Real.log ((2 * n : ℕ) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (2 * n) + 1)) := Real.log_le_log hNpos hlt_r
      _ = ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hlog_nn : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
  have hlog_sq : (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 ≤
      (((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ^ 2) * (Real.log 2) ^ 2 := by
    have hsq := mul_le_mul hlog_le hlog_le hlog_nn (by positivity)
    linarith [show (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 =
        Real.log ((2 * n : ℕ) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) by ring,
      show (((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) * Real.log 2) *
        (((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) * Real.log 2) =
        (((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ^ 2) * (Real.log 2) ^ 2 by ring]
  have hnormN : ‖((2 * n : ℕ) : ℝ)‖ = ((2 * n : ℕ) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hnormN]
  have hLpos : (0 : ℝ) < ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) := by positivity
  have hfrac_le : (Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / balFactor n ≤
      (Real.log 2) ^ 2 / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) := by
    unfold balFactor
    rw [div_le_div_iff₀ (by positivity) hLpos]
    nlinarith
  calc ‖∫ α in deepBalanced n, bulkDiff n α‖
      ≤ (∫ α in deepBalanced n, bulkEnergy n α) / balFactor n := by linarith [hbound1, hbound2, hbound3]
    _ ≤ (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ 2) / balFactor n :=
        div_le_div_of_nonneg_right (le_trans hbound4 hbound5) (le_of_lt hbal_pos)
    _ = ((Real.log ((2 * n : ℕ) : ℝ)) ^ 2 / balFactor n) * ((2 * n : ℕ) : ℝ) := by ring
    _ ≤ ((Real.log 2) ^ 2 / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)) * ((2 * n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac_le (Nat.cast_nonneg _)
    _ ≤ c * ((2 * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

private lemma dirichlet_minorDeep (n : ℕ) (hn : 8 ≤ n) {α : ℝ}
    (hα : α ∈ minorHalf (2 * n)) (hnot : α ∉ secMajorArcs (2 * n)) :
    ∃ q a : ℕ,
      secCutoff (2 * n) < q ∧
      q ≤ (2 * n) / secCutoff (2 * n) ∧
      Nat.Coprime a q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  set N : ℕ := 2 * n
  set Q : ℕ := secCutoff N
  set R : ℕ := N / Q
  have hN16 : 16 ≤ N := by omega
  have hQ1 : 1 ≤ Q := one_le_secCutoff N (by omega)
  have hQle : Q ≤ Nat.sqrt N := secCutoff_le_sqrt N
  have hsqrt_le : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have hQleN : Q ≤ N := le_trans hQle hsqrt_le
  have hRpos : 0 < R := Nat.div_pos hQleN (by omega)
  have hWlt : secWidth N < 1 / 2 := secWidth_lt_half N (by omega)
  have hW_lt_α : secWidth N < α := by
    by_contra hle
    have hle' : α ≤ secWidth N := not_lt.mp hle
    have hα_pos : 0 < α := lt_of_le_of_lt (arcWidth_nonneg N) hα.1.1
    have hmem : α ∈ secMajorArcs N := by
      unfold secMajorArcs
      refine Set.mem_biUnion (show (1 : ℕ) ∈ Finset.Icc 1 Q by
        simp only [Finset.mem_Icc]; exact ⟨le_rfl, hQ1⟩) ?_
      refine Set.mem_biUnion (show (0 : ℕ) ∈ (Finset.range 1).filter (fun x => Nat.Coprime x 1) by
        simp) ?_
      have hWnn : 0 ≤ secWidth N := secWidth_nonneg N
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, zero_add, Set.mem_Icc]
      exact ⟨by linarith, hle'⟩
    exact hnot hmem
  obtain ⟨r, hr_dist, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hRpos
  have hNqR : N < Q * (R + 1) := by
    have hdiv : Q * R + N % Q = N := Nat.div_add_mod N Q
    have hmod : N % Q < Q := Nat.mod_lt N (by omega)
    nlinarith
  have hNqR_r : (N : ℝ) < (Q : ℝ) * ((R : ℝ) + 1) := by exact_mod_cast hNqR
  have hNpos_r : (0 : ℝ) < (N : ℝ) := by positivity
  have hR1pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hqpos : 0 < r.den := r.pos
  have hqpos_r : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hqpos
  have hq1_r : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hqpos
  have hdist_le_W : |α - (r : ℝ)| ≤ secWidth N := by
    have h1 : 1 / (((R : ℝ) + 1) * (r.den : ℝ)) ≤ 1 / ((R : ℝ) + 1) := by
      rw [one_div_le_one_div (by positivity) hR1pos]
      nlinarith
    have h2 : 1 / ((R : ℝ) + 1) ≤ secWidth N := by
      unfold secWidth
      rw [div_le_div_iff₀ hR1pos hNpos_r]
      linarith
    exact le_trans hr_dist (le_trans h1 h2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have h2 : α - (r : ℝ) ≤ secWidth N := (abs_sub_le_iff.mp hdist_le_W).1
    linarith
  have hr_lt_one : (r : ℝ) < 1 := by
    have h1 : α < 1 / 2 := hα.1.2
    have h2 : (r : ℝ) - α ≤ secWidth N := (abs_sub_le_iff.mp hdist_le_W).2
    linarith
  have hr_num_pos : 0 < r.num := by
    have hq_rat : (0 : ℚ) < r := by exact_mod_cast hr_pos
    exact Rat.num_pos.mpr hq_rat
  have hr_num_lt_den : r.num < (r.den : ℤ) := by
    have hq_rat : r < (1 : ℚ) := by exact_mod_cast hr_lt_one
    have hmul : (r.num : ℚ) < (r.den : ℚ) := by
      have hcast : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
      rw [← hcast] at hq_rat
      exact (div_lt_one (by exact_mod_cast hqpos : (0 : ℚ) < (r.den : ℚ))).mp hq_rat
    exact_mod_cast hmul
  set a : ℕ := r.num.natAbs
  set q : ℕ := r.den
  have ha_cast : (a : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hr_num_pos)
  have ha_lt_q : a < q := by omega
  have hcop : Nat.Coprime a q := r.reduced
  have hr_eq : (r : ℝ) = (a : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]
    have hnum_r : (r.num : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast.symm
    rw [hnum_r]
  have hQlt : Q < q := by
    by_contra hnotQ
    have hqleQ : q ≤ Q := not_lt.mp hnotQ
    have hmem : α ∈ secMajorArcs N := by
      unfold secMajorArcs
      refine Set.mem_biUnion (show q ∈ Finset.Icc 1 Q by
        simp only [Finset.mem_Icc]; exact ⟨hqpos, hqleQ⟩) ?_
      refine Set.mem_biUnion (show a ∈ (Finset.range q).filter (fun x => Nat.Coprime x q) by
        simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨ha_lt_q, hcop⟩) ?_
      rw [hr_eq] at hdist_le_W
      have habs := abs_sub_le_iff.mp hdist_le_W
      exact ⟨by linarith, by linarith⟩
    exact hnot hmem
  have hdist_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [← hr_eq]
    have hqleR1 : (q : ℝ) ≤ (R : ℝ) + 1 := by
      have : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_den
      linarith
    have hsq_le : (q : ℝ) ^ 2 ≤ ((R : ℝ) + 1) * (q : ℝ) := by nlinarith
    have hinv : 1 / (((R : ℝ) + 1) * (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact hsq_le
    exact le_trans hr_dist hinv
  exact ⟨q, a, hQlt, hr_den, hcop, hdist_sq⟩

private lemma deepHigh_empty_of_H2 (h2 : H2) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → deepHigh n = ∅ := by
  obtain ⟨N₀, hN₀⟩ := h2
  refine ⟨max 8 N₀, fun n hn => ?_⟩
  ext α
  simp only [deepHigh, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hhalf _ _ hnot
  obtain ⟨q, a, hQlt, hqle, hcop, hdist⟩ :=
    dirichlet_minorDeep n (le_trans (le_max_left 8 N₀) hn) hhalf hnot
  exact hN₀ n (le_trans (le_max_right 8 N₀) hn) α q a hQlt hqle hcop hdist

private lemma minorMid_eq_union (n : ℕ) :
    minorMid n =
      (intermLow n ∪ intermPeak n) ∪ (deepHigh n ∪ (deepBalanced n ∪ deepCore n)) := by
  ext α
  simp only [Set.mem_union, minorMid, intermLow, intermPeak, deepHigh, deepBalanced, deepCore,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hhalf, hlo, hhi⟩
    by_cases hsec : α ∈ secMajorArcs (2 * n)
    · by_cases hi : bulkEnergy n α ≤ intermEnergy n
      · exact Or.inl (Or.inl ⟨hhalf, hlo, hhi, hsec, hi⟩)
      · exact Or.inl (Or.inr ⟨hhalf, hlo, hhi, hsec, lt_of_not_ge hi⟩)
    · by_cases hdh : deepHighEnergy n < bulkEnergy n α
      · exact Or.inr (Or.inl ⟨hhalf, hlo, hhi, hsec, hdh⟩)
      · by_cases hbal : |bulkDiff n α| ≤ bulkEnergy n α / balFactor n
        · exact Or.inr (Or.inr (Or.inl ⟨hhalf, hlo, hhi, hsec, le_of_not_gt hdh, hbal⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hhalf, hlo, hhi, hsec, le_of_not_gt hdh, lt_of_not_ge hbal⟩))
  · rintro ((⟨hhalf, hlo, hhi, _⟩ | ⟨hhalf, hlo, hhi, _⟩) |
      (⟨hhalf, hlo, hhi, _⟩ | (⟨hhalf, hlo, hhi, _⟩ | ⟨hhalf, hlo, hhi, _⟩))) <;>
    exact ⟨hhalf, hlo, hhi⟩

private lemma minorMid_split_eq (n : ℕ) :
    ∫ α in minorMid n, bulkDiff n α =
      ((∫ α in intermLow n, bulkDiff n α) + (∫ α in intermPeak n, bulkDiff n α)) +
      ((∫ α in deepHigh n, bulkDiff n α) +
        ((∫ α in deepBalanced n, bulkDiff n α) + (∫ α in deepCore n, bulkDiff n α))) := by
  have hi_il : IntegrableOn (bulkDiff n) (intermLow n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => minorHalf_subset_Icc (2 * n) h.1)
  have hi_ip : IntegrableOn (bulkDiff n) (intermPeak n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => minorHalf_subset_Icc (2 * n) h.1)
  have hi_dh : IntegrableOn (bulkDiff n) (deepHigh n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => minorHalf_subset_Icc (2 * n) h.1)
  have hi_db : IntegrableOn (bulkDiff n) (deepBalanced n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => minorHalf_subset_Icc (2 * n) h.1)
  have hi_dc : IntegrableOn (bulkDiff n) (deepCore n) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set (fun _ h => minorHalf_subset_Icc (2 * n) h.1)
  have hdisj_il_ip : Disjoint (intermLow n) (intermPeak n) := by
    rw [Set.disjoint_left]; intro α h1 h2; linarith [h1.2.2.2.2, h2.2.2.2.2]
  have hdisj_db_dc : Disjoint (deepBalanced n) (deepCore n) := by
    rw [Set.disjoint_left]; intro α h1 h2; linarith [h1.2.2.2.2.2, h2.2.2.2.2.2]
  have hdisj_dh_dbc : Disjoint (deepHigh n) (deepBalanced n ∪ deepCore n) := by
    rw [Set.disjoint_left]; intro α h1 h2
    rcases h2 with h2 | h2 <;> linarith [h1.2.2.2.2, h2.2.2.2.2.1]
  have hdisj_i_d : Disjoint (intermLow n ∪ intermPeak n)
      (deepHigh n ∪ (deepBalanced n ∪ deepCore n)) := by
    rw [Set.disjoint_left]; intro α h1 h2
    have hsec : α ∈ secMajorArcs (2 * n) := by rcases h1 with h1 | h1 <;> exact h1.2.2.2.1
    have hnot : α ∉ secMajorArcs (2 * n) := by
      rcases h2 with h2 | (h2 | h2) <;> exact h2.2.2.2.1
    exact hnot hsec
  have hm_dbc : MeasurableSet (deepBalanced n ∪ deepCore n) :=
    (measurableSet_deepBalanced n).union (measurableSet_deepCore n)
  have hm_d : MeasurableSet (deepHigh n ∪ (deepBalanced n ∪ deepCore n)) :=
    (measurableSet_deepHigh n).union hm_dbc
  rw [minorMid_eq_union n,
    MeasureTheory.setIntegral_union hdisj_i_d hm_d (hi_il.union hi_ip) (hi_dh.union (hi_db.union hi_dc)),
    MeasureTheory.setIntegral_union hdisj_il_ip (measurableSet_intermPeak n) hi_il hi_ip,
    MeasureTheory.setIntegral_union hdisj_dh_dbc hm_dbc hi_dh (hi_db.union hi_dc),
    MeasureTheory.setIntegral_union hdisj_db_dc (measurableSet_deepCore n) hi_db hi_dc]

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_365621_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3
  change (fun n : ℕ => ∫ α in minorMid n, bulkDiff n α)
    =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ))
  have h1' : (fun n : ℕ => ∫ α in intermPeak n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := h1
  have h3' : (fun n : ℕ => ∫ α in deepCore n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := h3
  have hilow : (fun n : ℕ => ∫ α in intermLow n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := intermLow_integral_isLittleO
  have hdbal : (fun n : ℕ => ∫ α in deepBalanced n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := deepBalanced_integral_isLittleO
  obtain ⟨N₁, hdh_empty⟩ := deepHigh_empty_of_H2 h2
  have hdhigh : (fun n : ℕ => ∫ α in deepHigh n, bulkDiff n α)
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
    refine (Asymptotics.isLittleO_zero (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
    rw [hdh_empty n hn, MeasureTheory.setIntegral_empty]
  have hsum := (hilow.add h1').add (hdhigh.add (hdbal.add h3'))
  exact hsum.congr (fun n => (minorMid_split_eq n).symm) (fun _ => rfl)

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1
