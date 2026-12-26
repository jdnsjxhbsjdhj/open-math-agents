import OMAReductions.R_mo_365621_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Boundary-prime stripping and three-band energy decomposition for mo-365621.R1.H3.R1.H2.

We reduce the half-minor-arc cosine-vs-sine energy balance
  ∫ α in minorHalf (2 * n), (cosSum n α ^ 2 - sinSum n α ^ 2) = o(2 * n)
at cutoff Q(N) = floor(N^(1/16)) and half-width W(N) = Q(N) / N to three hypotheses:
  H1: stripping boundary primes outside [max 3 (sqrt (2 * n)), 2 * n - sqrt (2 * n)]
      changes the half-minor-arc integral by o(2 * n);
  H2: Vinogradov-Vaughan minor-arc L^infty bound for the bulk odd-prime exponential sum
      at every Dirichlet approximation a / q with Q(2 * n) < q <= (2 * n) / Q(2 * n),
      gcd(a, q) = 1, and |α - a / q| <= 1 / q^2;
  H3: mid-energy band cancellation for the bulk odd-prime cosine-vs-sine energy difference
      on {α ∈ minorHalf (2 * n) | (2 * n) / (Nat.log 2 (2 * n) + 1) < E_bulk(n, α) <= (2 * n)^(63/32)}.

Inside this reduction we prove:
  1. Dirichlet minor-arc approximation: every α ∈ minorHalf (2 * n) (for n >= 8) admits a
     reduced fraction a / q with Q(2 * n) < q <= (2 * n) / Q(2 * n) and |α - a / q| <= 1 / q^2.
  2. Unconditional elimination of the low-energy band E_bulk(n, α) <= (2 * n) / (Nat.log 2 (2 * n) + 1)
     by measure-times-supremum decay O((2 * n) / (Nat.log 2 (2 * n) + 1)) = o(2 * n).
  3. Eventual emptiness of the peak-energy band E_bulk(n, α) > (2 * n)^(63/32) from H2 and Dirichlet.
  4. Measurable three-way partition of minorHalf (2 * n) and combination of H1, H2, H3 into
     OMA.R_mo_365621_R1_H3_R1.H2.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1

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

private noncomputable def cosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def sinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkCosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkSinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def bulkEnergy (n : ℕ) (α : ℝ) : ℝ :=
  (bulkCosSum n α) ^ 2 + (bulkSinSum n α) ^ 2

private noncomputable def lowEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)

private noncomputable def highEnergy (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32)

private def minorLow (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) | bulkEnergy n α ≤ lowEnergy n}

private def minorMid (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) | lowEnergy n < bulkEnergy n α ∧ bulkEnergy n α ≤ highEnergy n}

private def minorPeak (n : ℕ) : Set ℝ :=
  {α ∈ minorHalf (2 * n) | highEnergy n < bulkEnergy n α}

/-- Hypothesis 1: stripping boundary primes outside [max 3 (sqrt (2 * n)), 2 * n - sqrt (2 * n)]
on the half-minor arcs changes the cosine-vs-sine integral by o(2 * n). -/
def H1 : Prop :=
  (fun n : ℕ =>
    ∫ α in (Set.Ioo
          ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
          (1 / 2 : ℝ) \
        (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
          ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Set.Icc
              ((a : ℝ) / (q : ℝ) - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
              ((a : ℝ) / (q : ℝ) + (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))),
      (((∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
            Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 -
          (∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
            Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2) -
        ((∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
            Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 -
          (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
            Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2)))
    =o[Filter.atTop]
  (fun n : ℕ => ((2 * n : ℕ) : ℝ))

/-- Hypothesis 2: Vinogradov-Vaughan minor-arc L^infty bound for the bulk odd-prime exponential sum
at every Dirichlet rational approximation with intermediate denominator. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ (α : ℝ) (q a : ℕ),
      Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) < q →
      q ≤ (2 * n) / Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) →
      Nat.Coprime a q →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
          Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 +
      (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
          Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 ≤
      ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32)

/-- Hypothesis 3: mid-energy band cosine-vs-sine energy balance for bulk odd primes is o(2 * n). -/
def H3 : Prop :=
  (fun n : ℕ =>
    ∫ α in {α ∈ (Set.Ioo
          ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
          (1 / 2 : ℝ) \
        (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
          ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Set.Icc
              ((a : ℝ) / (q : ℝ) - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
              ((a : ℝ) / (q : ℝ) + (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))) |
      ((2 * n : ℕ) : ℝ) / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) <
        (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
            Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 +
        (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
            Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 ∧
      (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
          Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 +
      (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
          Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 ≤
        ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32)},
      ((∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
          Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 -
        (∑ p ∈ (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime,
          Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2))
    =o[Filter.atTop]
  (fun n : ℕ => ((2 * n : ℕ) : ℝ))

section Helpers

private lemma one_le_arcCutoff (N : ℕ) (hN : 1 ≤ N) : 1 ≤ arcCutoff N := by
  unfold arcCutoff
  have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma arcCutoff_le_sqrt (N : ℕ) : arcCutoff N ≤ Nat.sqrt N := by
  unfold arcCutoff
  exact le_trans (Nat.sqrt_le_self _) (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _))

private lemma arcWidth_nonneg (N : ℕ) : 0 ≤ arcWidth N := by
  unfold arcWidth
  positivity

private lemma arcWidth_lt_half (N : ℕ) (hN : 5 ≤ N) : arcWidth N < 1 / 2 := by
  unfold arcWidth
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [div_lt_iff₀ hNpos]
  have hle : arcCutoff N ≤ Nat.sqrt N := arcCutoff_le_sqrt N
  have hsq : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h2lt : 2 * Nat.sqrt N < N := by nlinarith
  have h2Q : 2 * arcCutoff N < N := by omega
  have h2Qr : (2 : ℝ) * (arcCutoff N : ℝ) < (N : ℝ) := by exact_mod_cast h2Q
  linarith

private lemma minorHalf_subset_Icc (N : ℕ) :
    minorHalf N ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := by
  intro α hα
  have hW : 0 ≤ arcWidth N := arcWidth_nonneg N
  exact ⟨le_trans hW (le_of_lt hα.1.1), le_of_lt hα.1.2⟩

private lemma continuous_cosSum (n : ℕ) : Continuous (cosSum n) := by
  unfold cosSum
  fun_prop

private lemma continuous_sinSum (n : ℕ) : Continuous (sinSum n) := by
  unfold sinSum
  fun_prop

private lemma continuous_bulkCosSum (n : ℕ) : Continuous (bulkCosSum n) := by
  unfold bulkCosSum
  fun_prop

private lemma continuous_bulkSinSum (n : ℕ) : Continuous (bulkSinSum n) := by
  unfold bulkSinSum
  fun_prop

private lemma continuous_bulkEnergy (n : ℕ) : Continuous (bulkEnergy n) := by
  unfold bulkEnergy
  exact ((continuous_bulkCosSum n).pow 2).add ((continuous_bulkSinSum n).pow 2)

private lemma continuous_bulkDiff (n : ℕ) :
    Continuous (fun α : ℝ => (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2) :=
  ((continuous_bulkCosSum n).pow 2).sub ((continuous_bulkSinSum n).pow 2)

private lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  refine Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

private lemma measurableSet_minorHalf (N : ℕ) : MeasurableSet (minorHalf N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma measurableSet_minorLow (n : ℕ) : MeasurableSet (minorLow n) := by
  have heq : minorLow n = minorHalf (2 * n) ∩ (bulkEnergy n) ⁻¹' Set.Iic (lowEnergy n) := rfl
  rw [heq]
  exact (measurableSet_minorHalf (2 * n)).inter
    (measurableSet_Iic.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_minorMid (n : ℕ) : MeasurableSet (minorMid n) := by
  have heq : minorMid n = minorHalf (2 * n) ∩ (bulkEnergy n) ⁻¹' Set.Ioc (lowEnergy n) (highEnergy n) := rfl
  rw [heq]
  exact (measurableSet_minorHalf (2 * n)).inter
    (measurableSet_Ioc.preimage (continuous_bulkEnergy n).measurable)

private lemma measurableSet_minorPeak (n : ℕ) : MeasurableSet (minorPeak n) := by
  have heq : minorPeak n = minorHalf (2 * n) ∩ (bulkEnergy n) ⁻¹' Set.Ioi (highEnergy n) := rfl
  rw [heq]
  exact (measurableSet_minorHalf (2 * n)).inter
    (measurableSet_Ioi.preimage (continuous_bulkEnergy n).measurable)

private lemma lowEnergy_le_highEnergy (n : ℕ) (hn : 1 ≤ n) :
    lowEnergy n ≤ highEnergy n := by
  unfold lowEnergy highEnergy
  have hN1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hden1 : (1 : ℝ) ≤ ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
  have h1 : ((2 * n : ℕ) : ℝ) / ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) :=
    div_le_self (by linarith) hden1
  have h2 : ((2 * n : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((63 : ℝ) / 32) := by
    conv_lhs => rw [← Real.rpow_one ((2 * n : ℕ) : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  exact le_trans h1 h2

private lemma disjoint_minorLow_minorMid (n : ℕ) : Disjoint (minorLow n) (minorMid n) := by
  rw [Set.disjoint_left]
  intro α h1 h2
  linarith [h1.2, h2.2.1]

private lemma disjoint_minorLow_minorPeak (n : ℕ) (hn : 1 ≤ n) :
    Disjoint (minorLow n) (minorPeak n) := by
  rw [Set.disjoint_left]
  intro α h1 h2
  have hle := lowEnergy_le_highEnergy n hn
  linarith [h1.2, h2.2]

private lemma disjoint_minorMid_minorPeak (n : ℕ) : Disjoint (minorMid n) (minorPeak n) := by
  rw [Set.disjoint_left]
  intro α h1 h2
  linarith [h1.2.2, h2.2]

private lemma minorHalf_eq_union (n : ℕ) :
    minorHalf (2 * n) = (minorLow n ∪ minorMid n) ∪ minorPeak n := by
  ext α
  simp only [Set.mem_union, minorLow, minorMid, minorPeak, Set.mem_ofPred_eq]
  constructor
  · intro hα
    by_cases hlow : bulkEnergy n α ≤ lowEnergy n
    · exact Or.inl (Or.inl ⟨hα, hlow⟩)
    · by_cases hhi : bulkEnergy n α ≤ highEnergy n
      · exact Or.inl (Or.inr ⟨hα, lt_of_not_ge hlow, hhi⟩)
      · exact Or.inr ⟨hα, lt_of_not_ge hhi⟩
  · rintro ((⟨hα, _⟩ | ⟨hα, _⟩) | ⟨hα, _⟩) <;> exact hα

private lemma dirichlet_minorHalf (n : ℕ) (hn : 8 ≤ n) {α : ℝ} (hα : α ∈ minorHalf (2 * n)) :
    ∃ q a : ℕ,
      arcCutoff (2 * n) < q ∧
      q ≤ (2 * n) / arcCutoff (2 * n) ∧
      Nat.Coprime a q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
  set N : ℕ := 2 * n
  set Q : ℕ := arcCutoff N
  set R : ℕ := N / Q
  have hN16 : 16 ≤ N := by omega
  have hQ1 : 1 ≤ Q := one_le_arcCutoff N (by omega)
  have hQle : Q ≤ Nat.sqrt N := arcCutoff_le_sqrt N
  have hsqrt_le : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have hQleN : Q ≤ N := le_trans hQle hsqrt_le
  have hRpos : 0 < R := Nat.div_pos hQleN (by omega)
  have hWlt : arcWidth N < 1 / 2 := arcWidth_lt_half N (by omega)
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
  have hdist_le_W : |α - (r : ℝ)| ≤ arcWidth N := by
    have h1 : 1 / (((R : ℝ) + 1) * (r.den : ℝ)) ≤ 1 / ((R : ℝ) + 1) := by
      rw [one_div_le_one_div (by positivity) hR1pos]
      nlinarith
    have h2 : 1 / ((R : ℝ) + 1) ≤ arcWidth N := by
      unfold arcWidth
      rw [div_le_div_iff₀ hR1pos hNpos_r]
      linarith
    exact le_trans hr_dist (le_trans h1 h2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have h1 : arcWidth N < α := hα.1.1
    have h2 : α - (r : ℝ) ≤ arcWidth N := (abs_sub_le_iff.mp hdist_le_W).1
    linarith
  have hr_lt_one : (r : ℝ) < 1 := by
    have h1 : α < 1 / 2 := hα.1.2
    have h2 : (r : ℝ) - α ≤ arcWidth N := (abs_sub_le_iff.mp hdist_le_W).2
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
    by_contra hnot
    have hqleQ : q ≤ Q := not_lt.mp hnot
    have hmem : α ∈ majorArcs N := by
      unfold majorArcs
      refine Set.mem_biUnion (show q ∈ Finset.Icc 1 Q by
        simp only [Finset.mem_Icc]; exact ⟨hqpos, hqleQ⟩) ?_
      refine Set.mem_biUnion (show a ∈ (Finset.range q).filter (fun x => Nat.Coprime x q) by
        simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨ha_lt_q, hcop⟩) ?_
      rw [hr_eq] at hdist_le_W
      have habs := abs_sub_le_iff.mp hdist_le_W
      exact ⟨by linarith, by linarith⟩
    exact hα.2 hmem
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

private lemma minorLow_integral_isLittleO :
    (fun n : ℕ => ∫ α in minorLow n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))
      =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
  have hlog_atTop : Tendsto (fun n : ℕ => ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨2 ^ M, fun n hn => ?_⟩
    have hle : M ≤ Nat.log 2 (2 * n) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hMr : (M : ℝ) ≤ ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ Nat.log 2 (2 * n) + 1)
    linarith
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop := hlog_atTop.const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / (2 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ)) ≤ c := by
    have hball := (Metric.tendsto_atTop.mp hinv_zero) c hc
    obtain ⟨N₁, hN₁⟩ := hball
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    have hdist := hN₁ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact le_of_lt hdist
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hge
  have hsub : minorLow n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
    fun α hα => minorHalf_subset_Icc (2 * n) hα.1
  have hvol_le : volume (minorLow n) ≤ volume (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :=
    measure_mono hsub
  have hvol_Icc : volume (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [Real.volume_Icc]
    norm_num
  have hvol_fin : volume (minorLow n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvol_Icc]; exact ENNReal.ofReal_ne_top) hvol_le
  have htoReal_le : (volume (minorLow n)).toReal ≤ 1 / 2 := by
    have h1 := ENNReal.toReal_mono (by rw [hvol_Icc]; exact ENNReal.ofReal_ne_top) hvol_le
    rw [hvol_Icc, ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  have hint_norm : IntegrableOn (fun α : ℝ => ‖(bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2‖)
      (minorLow n) volume :=
    ((continuous_bulkDiff n).norm).integrableOn_Icc.mono_set hsub
  have hint_const : IntegrableOn (fun _α : ℝ => lowEnergy n) (minorLow n) volume :=
    integrableOn_const (hs := hvol_fin)
  have hlow_nn : 0 ≤ lowEnergy n := by
    unfold lowEnergy
    positivity
  have hbound1 : ‖∫ α in minorLow n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)‖ ≤
      ∫ α in minorLow n, ‖(bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hbound2 : ∫ α in minorLow n, ‖(bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2‖ ≤
      ∫ _α in minorLow n, lowEnergy n := by
    refine MeasureTheory.setIntegral_mono_on hint_norm hint_const (measurableSet_minorLow n) fun α hα => ?_
    rw [Real.norm_eq_abs]
    have hsq1 : 0 ≤ (bulkCosSum n α) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (bulkSinSum n α) ^ 2 := sq_nonneg _
    have habs : |(bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2| ≤ bulkEnergy n α := by
      unfold bulkEnergy
      rw [abs_le]
      constructor <;> linarith
    exact le_trans habs hα.2
  have hconst_eq : ∫ _α in minorLow n, lowEnergy n = (volume (minorLow n)).toReal * lowEnergy n := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    rfl
  have hnormN : ‖((2 * n : ℕ) : ℝ)‖ = ((2 * n : ℕ) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hnormN]
  have hcalc : (1 / 2 : ℝ) * lowEnergy n =
      ((1 : ℝ) / (2 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ))) * ((2 * n : ℕ) : ℝ) := by
    unfold lowEnergy
    ring
  calc ‖∫ α in minorLow n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)‖
      ≤ (volume (minorLow n)).toReal * lowEnergy n := by linarith [hbound1, hbound2, hconst_eq]
    _ ≤ (1 / 2 : ℝ) * lowEnergy n := mul_le_mul_of_nonneg_right htoReal_le hlow_nn
    _ = ((1 : ℝ) / (2 * ((Nat.log 2 (2 * n) + 1 : ℕ) : ℝ))) * ((2 * n : ℕ) : ℝ) := hcalc
    _ ≤ c * ((2 * n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

private lemma minorPeak_empty_of_H2 (h2 : H2) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → minorPeak n = ∅ := by
  obtain ⟨N₀, hN₀⟩ := h2
  refine ⟨max 8 N₀, fun n hn => ?_⟩
  ext α
  simp only [minorPeak, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hα
  obtain ⟨q, a, hQlt, hqle, hcop, hdist⟩ := dirichlet_minorHalf n (le_trans (le_max_left 8 N₀) hn) hα
  exact hN₀ n (le_trans (le_max_right 8 N₀) hn) α q a hQlt hqle hcop hdist

private lemma bulk_split_eq (n : ℕ) (hn : 1 ≤ n) :
    ∫ α in minorHalf (2 * n), ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2) =
      (∫ α in minorLow n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)) +
      (∫ α in minorMid n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)) +
      (∫ α in minorPeak n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)) := by
  have hsub_low : minorLow n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
    fun α hα => minorHalf_subset_Icc (2 * n) hα.1
  have hsub_mid : minorMid n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
    fun α hα => minorHalf_subset_Icc (2 * n) hα.1
  have hsub_peak : minorPeak n ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
    fun α hα => minorHalf_subset_Icc (2 * n) hα.1
  have hi_low : IntegrableOn (fun α : ℝ => (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)
      (minorLow n) volume := (continuous_bulkDiff n).integrableOn_Icc.mono_set hsub_low
  have hi_mid : IntegrableOn (fun α : ℝ => (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)
      (minorMid n) volume := (continuous_bulkDiff n).integrableOn_Icc.mono_set hsub_mid
  have hi_peak : IntegrableOn (fun α : ℝ => (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)
      (minorPeak n) volume := (continuous_bulkDiff n).integrableOn_Icc.mono_set hsub_peak
  have hi_lm : IntegrableOn (fun α : ℝ => (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)
      (minorLow n ∪ minorMid n) volume := hi_low.union hi_mid
  have hdisj_lm_p : Disjoint (minorLow n ∪ minorMid n) (minorPeak n) :=
    Set.disjoint_union_left.mpr ⟨disjoint_minorLow_minorPeak n hn, disjoint_minorMid_minorPeak n⟩
  rw [minorHalf_eq_union n,
    MeasureTheory.setIntegral_union hdisj_lm_p (measurableSet_minorPeak n) hi_lm hi_peak,
    MeasureTheory.setIntegral_union (disjoint_minorLow_minorMid n) (measurableSet_minorMid n) hi_low hi_mid]

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_365621_R1_H3_R1.H2 := by
  intro h1 h2 h3
  change (fun n : ℕ => ∫ α in minorHalf (2 * n), ((cosSum n α) ^ 2 - (sinSum n α) ^ 2))
    =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ))
  have h1' :
      (fun n : ℕ =>
        ∫ α in minorHalf (2 * n),
          (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
            ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := h1
  have h3' :
      (fun n : ℕ =>
        ∫ α in minorMid n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := h3
  have hlow :
      (fun n : ℕ =>
        ∫ α in minorLow n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) :=
    minorLow_integral_isLittleO
  obtain ⟨N₁, hpeak_empty⟩ := minorPeak_empty_of_H2 h2
  have hpeak :
      (fun n : ℕ =>
        ∫ α in minorPeak n, ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
    refine (Asymptotics.isLittleO_zero (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
    rw [hpeak_empty n hn, MeasureTheory.setIntegral_empty]
  have hbulk :
      (fun n : ℕ =>
        ∫ α in minorHalf (2 * n), ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := by
    have hsum := (hlow.add h3').add hpeak
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (bulk_split_eq n hn).symm
  have htotal := h1'.add hbulk
  refine htotal.congr (fun n => ?_) (fun _ => rfl)
  have hsub : minorHalf (2 * n) ⊆ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := minorHalf_subset_Icc (2 * n)
  have hc1 : Continuous (fun α : ℝ =>
      (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
        ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))) :=
    (((continuous_cosSum n).pow 2).sub ((continuous_sinSum n).pow 2)).sub (continuous_bulkDiff n)
  have hi1 : IntegrableOn (fun α : ℝ =>
      (((cosSum n α) ^ 2 - (sinSum n α) ^ 2) -
        ((bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2))) (minorHalf (2 * n)) volume :=
    hc1.integrableOn_Icc.mono_set hsub
  have hi2 : IntegrableOn (fun α : ℝ => (bulkCosSum n α) ^ 2 - (bulkSinSum n α) ^ 2)
      (minorHalf (2 * n)) volume :=
    (continuous_bulkDiff n).integrableOn_Icc.mono_set hsub
  rw [← MeasureTheory.integral_add hi1 hi2]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_minorHalf (2 * n)) fun α _ => ?_
  ring

end OMA.R_mo_365621_R1_H3_R1_H2_R1
