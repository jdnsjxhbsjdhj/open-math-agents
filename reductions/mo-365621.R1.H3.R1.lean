import OMAReductions.R_mo_365621_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Minor-arc odd-prime reduction and reflection symmetry for mo-365621.R1.H3.

We reduce the minor-arc asymptotic
  ∫ α in minorArcs (2 * n), S(2 * n, α)^2 e(-2 * n * α) = o(singularSeries (2 * n) * (2 * n))
at cutoff Q(N) = floor(N^(1/16)) and half-width W(N) = Q(N) / N to two hypotheses:
  H1: stripping proper prime powers and p = 2 from S(2 * n, α)^2 on minorArcs (2 * n)
      changes the minor-arc integral by o(2 * n);
  H2: on the half-minor arcs (W(2 * n), 1 / 2) \ majorArcs (2 * n), the real cosine-vs-sine
      energy difference ∫ (A_n(α)^2 - B_n(α)^2) dα is o(2 * n), where
        A_n(α) = ∑_{3 ≤ p ≤ 2n, p prime} log(p) * cos(2 * π * (p - n) * α),
        B_n(α) = ∑_{3 ≤ p ≤ 2n, p prime} log(p) * sin(2 * π * (p - n) * α).

Inside this reduction we prove:
  1. Positivity of twinPrimeConstant and uniform lower bound singularSeries (2 * n) ≥ 2 * C2.
  2. Exact factorization P_odd(2 * n, α)^2 * e(-2 * n * α) = (A_n^2 - B_n^2) + (2 * A_n * B_n) * I.
  3. Exact reflection symmetry of minorArcs (2 * n) under α ↦ 1 - α up to measure-zero endpoints.
  4. Cancellation of the imaginary part and exact half-interval folding to
     2 * ∫ α in minorHalf (2 * n), (A_n(α)^2 - B_n(α)^2).
  5. Combination of H1 and H2 into OMA.R_mo_365621_R1.H3.
-/

namespace OMA.R_mo_365621_R1_H3_R1

open OMA.S_mo_365621 Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private noncomputable def expSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt m : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

private noncomputable def oddPrimeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ))

private noncomputable def cosSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def sinSum (n : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
    Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)

private noncomputable def goldbachIntegrand (N : ℕ) (α : ℝ) : ℂ :=
  expSum N α ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))

private noncomputable def oddPrimeIntegrand (n : ℕ) (α : ℝ) : ℂ :=
  oddPrimeSum (2 * n) α ^ 2 *
    Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ)))

private def majorArcs (N : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (arcCutoff N),
    ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth N) ((a : ℝ) / (q : ℝ) + arcWidth N)

private def minorArcs (N : ℕ) : Set ℝ :=
  Set.Icc (-arcWidth N) (1 - arcWidth N) \ majorArcs N

private def minorOpen (N : ℕ) : Set ℝ :=
  Set.Ioo (arcWidth N) (1 - arcWidth N) \ majorArcs N

private def minorHalf (N : ℕ) : Set ℝ :=
  Set.Ioo (arcWidth N) (1 / 2 : ℝ) \ majorArcs N

private def minorUpper (N : ℕ) : Set ℝ :=
  Set.Ioo (1 / 2 : ℝ) (1 - arcWidth N) \ majorArcs N

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConstant *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Hypothesis 1: proper prime-power and p = 2 stripping on minor arcs is o(2 * n). -/
def H1 : Prop :=
  (fun n : ℕ =>
    ∫ α in (Set.Icc
          (-((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))
          (1 - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)) \
        (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
          ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Set.Icc
              ((a : ℝ) / (q : ℝ) - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
              ((a : ℝ) / (q : ℝ) + (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))),
      ((∑ m ∈ Finset.Icc 1 (2 * n),
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) ^ 2 -
        (∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ))) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ))))
    =o[Filter.atTop]
  (fun n : ℕ => ((2 * n : ℕ) : ℂ))

/-- Hypothesis 2: real half-interval cosine-vs-sine energy balance for odd primes is o(2 * n). -/
def H2 : Prop :=
  (fun n : ℕ =>
    ∫ α in (Set.Ioo
          ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
          (1 / 2 : ℝ) \
        (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))),
          ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Set.Icc
              ((a : ℝ) / (q : ℝ) - (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ))
              ((a : ℝ) / (q : ℝ) + (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n)))) : ℝ) / ((2 * n : ℕ) : ℝ)))),
      ((∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
          Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 -
        (∑ p ∈ (Finset.Icc 3 (2 * n)).filter Nat.Prime,
          Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2))
    =o[Filter.atTop]
  (fun n : ℕ => ((2 * n : ℕ) : ℝ))

section Positivity

private lemma twinPrimeFactor_pos (p : {p : ℕ // p.Prime ∧ 2 < p}) :
    0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
  have hp : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.2
  have h2 : (4 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
  have h3 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    exact h2
  linarith

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1 : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp
    ring
  have hlog : -Real.log (1 - x) = Real.log (1 + x / (1 - x)) := by
    rw [← Real.log_inv, hinv]
  rw [hlog]
  have hle : Real.log (1 + x / (1 - x)) ≤ x / (1 - x) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / (1 - x))
    linarith
  have hle2 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

private lemma twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  unfold twinPrimeConstant
  have hpos : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, 0 < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 :=
    twinPrimeFactor_pos
  have hsum_nat : Summable (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) ^ 2))) := by
    simpa [one_div] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 2
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => p.val - 1) := by
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    have ha : 2 < a.val := a.property.2
    have hb : 2 < b.val := b.property.2
    omega
  have hsum_dom : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) :=
    hsum_nat.comp_injective hinj
  have hsum_log : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
        (2 : ℝ) * (1 / ((p.val - 1 : ℕ) : ℝ) ^ 2)) hsum_dom ?_
    intro p
    have hp3 : 3 ≤ p.val := p.property.2
    have hp3r : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp3
    have hcast : ((p.val - 1 : ℕ) : ℝ) = (p.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hx0 : 0 ≤ 1 / ((p.val : ℝ) - 1) ^ 2 := by positivity
    have hx1 : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      exact hsq
    have hlog_le0 : Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt (hpos p)) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_le0, hcast]
    exact neg_log_one_sub_le_two_mul hx0 hx1
  rw [← Real.rexp_tsum_eq_tprod hpos hsum_log]
  exact Real.exp_pos _

private lemma prod_singular_ge_one (N : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  refine Finset.one_le_prod fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
  rw [one_le_div (by linarith)]
  linarith

private lemma singularSeries_ge (N : ℕ) :
    2 * twinPrimeConstant ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := prod_singular_ge_one N
  nlinarith

end Positivity

section Symmetry

private lemma one_le_arcCutoff (N : ℕ) (hN : 1 ≤ N) : 1 ≤ arcCutoff N := by
  unfold arcCutoff
  have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 1 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma arcCutoff_le_sqrt (N : ℕ) : arcCutoff N ≤ Nat.sqrt N := by
  unfold arcCutoff
  exact le_trans (Nat.sqrt_le_self _) (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _))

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

private lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  refine Finset.measurableSet_biUnion _ fun a _ => ?_
  exact measurableSet_Icc

private lemma measurableSet_minorArcs (N : ℕ) : MeasurableSet (minorArcs N) :=
  measurableSet_Icc.diff (measurableSet_majorArcs N)

private lemma measurableSet_minorOpen (N : ℕ) : MeasurableSet (minorOpen N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma measurableSet_minorHalf (N : ℕ) : MeasurableSet (minorHalf N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma measurableSet_minorUpper (N : ℕ) : MeasurableSet (minorUpper N) :=
  measurableSet_Ioo.diff (measurableSet_majorArcs N)

private lemma zero_arc_subset_majorArcs (N : ℕ) (hN : 1 ≤ N) :
    Set.Icc (-arcWidth N) (arcWidth N) ⊆ majorArcs N := by
  intro x hx
  unfold majorArcs
  simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, Set.mem_Icc]
  refine ⟨1, ⟨le_rfl, one_le_arcCutoff N hN⟩, 0, ⟨by omega, (Nat.coprime_zero_left 1).mpr rfl⟩, ?_⟩
  simpa using hx

private lemma minorArcs_ae_eq_minorOpen (N : ℕ) (hN : 1 ≤ N) :
    minorArcs N =ᵐ[volume] minorOpen N := by
  have hsub : minorOpen N ⊆ minorArcs N := by
    intro x hx
    have hW0 : (0 : ℝ) ≤ arcWidth N := by unfold arcWidth; positivity
    exact ⟨⟨by linarith [hx.1.1], le_of_lt hx.1.2⟩, hx.2⟩
  have hdiff : minorArcs N \ minorOpen N ⊆ ({1 - arcWidth N} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_sdiff, minorArcs, minorOpen, Set.mem_Icc, Set.mem_Ioo,
      not_and, not_not, Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨⟨hxl, hxr⟩, hnotM⟩, hnotO⟩
    have hgt : arcWidth N < x := by
      by_contra hle
      push Not at hle
      exact hnotM (zero_arc_subset_majorArcs N hN ⟨hxl, hle⟩)
    have hge : 1 - arcWidth N ≤ x := by
      by_contra hlt
      push Not at hlt
      exact hnotM (hnotO ⟨hgt, hlt⟩)
    linarith
  have hmeas_zero : volume (minorArcs N \ minorOpen N) = 0 :=
    measure_mono_null hdiff (measure_singleton _)
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(minorArcs N \ minorOpen N)ᶜ, by
      rw [mem_ae_iff, compl_compl]; exact hmeas_zero, fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx
      exact propext ⟨hx, fun h => hsub h⟩⟩

private lemma minorOpen_ae_eq_union (N : ℕ) (hN : 5 ≤ N) :
    minorOpen N =ᵐ[volume] ((minorHalf N ∪ minorUpper N) : Set ℝ) := by
  have hW : arcWidth N < 1 / 2 := arcWidth_lt_half N hN
  have hsub : minorHalf N ∪ minorUpper N ⊆ minorOpen N := by
    intro x hx
    rcases hx with ⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩
    · exact ⟨⟨h1, by linarith⟩, hnot⟩
    · exact ⟨⟨by linarith, h2⟩, hnot⟩
  have hdiff : minorOpen N \ (minorHalf N ∪ minorUpper N) ⊆ ({(1 / 2 : ℝ)} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_union, minorOpen, minorHalf, minorUpper,
      Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨⟨h1, h2⟩, hnot⟩, hneither⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hneither (Or.inl ⟨⟨h1, hlt⟩, hnot⟩)
    · exact hneither (Or.inr ⟨⟨hgt, h2⟩, hnot⟩)
  have hmeas_zero : volume (minorOpen N \ (minorHalf N ∪ minorUpper N)) = 0 :=
    measure_mono_null hdiff (measure_singleton _)
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(minorOpen N \ (minorHalf N ∪ minorUpper N))ᶜ, by
      rw [mem_ae_iff, compl_compl]; exact hmeas_zero, fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx
      exact propext ⟨hx, fun h => hsub h⟩⟩

private lemma disjoint_minorHalf_minorUpper (N : ℕ) :
    Disjoint (minorHalf N) (minorUpper N) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  linarith [hx1.1.2, hx2.1.1]

private lemma coprime_sub_self_left {a q : ℕ} (haq : a ≤ q) (hcop : Nat.Coprime a q) :
    Nat.Coprime (q - a) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (q - a) q ∣ q - a := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (q - a) q ∣ q := Nat.gcd_dvd_right _ _
  have hda : Nat.gcd (q - a) q ∣ a := by
    have h1 : Nat.gcd (q - a) q ∣ q - (q - a) := Nat.dvd_sub hd2 hd1
    rwa [Nat.sub_sub_self haq] at h1
  have hdg : Nat.gcd (q - a) q ∣ Nat.gcd a q := Nat.dvd_gcd hda hd2
  rw [hcop.gcd_eq_one] at hdg
  exact Nat.eq_one_of_dvd_one hdg

private lemma mem_majorArcs_one_sub_of_mem {N : ℕ} {α : ℝ}
    (hlo : arcWidth N < α) (hmem : α ∈ majorArcs N) :
    1 - α ∈ majorArcs N := by
  unfold majorArcs at hmem ⊢
  simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
    Set.mem_Icc] at hmem ⊢
  obtain ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hxl, hxr⟩ := hmem
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Nat.cast_zero, zero_div, zero_add] at hxr
    linarith
  refine ⟨q, ⟨hq1, hqQ⟩, q - a, ⟨by omega, coprime_sub_self_left (by omega) hcop⟩, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hfrac : ((q - a : ℕ) : ℝ) / (q : ℝ) = 1 - (a : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ q)]
    field_simp [hqpos.ne']
  rw [hfrac]
  constructor <;> linarith

private lemma preimage_one_sub_minorUpper (N : ℕ) :
    (fun α : ℝ => 1 - α) ⁻¹' minorUpper N = minorHalf N := by
  ext α
  simp only [Set.mem_preimage, minorUpper, minorHalf, Set.mem_sdiff, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnotM⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro hM
    exact hnotM (mem_majorArcs_one_sub_of_mem (by linarith) hM)
  · rintro ⟨⟨h1, h2⟩, hnotM⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro hM
    have hM' := mem_majorArcs_one_sub_of_mem (by linarith) hM
    have h11 : 1 - (1 - α) = α := by ring
    rw [h11] at hM'
    exact hnotM hM'

private lemma setIntegral_minorUpper_eq (N : ℕ) (f : ℝ → ℂ) :
    ∫ α in minorUpper N, f α = ∫ α in minorHalf N, f (1 - α) := by
  have hmp : MeasurePreserving (MeasurableEquiv.subLeft (1 : ℝ)) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  rw [← MeasureTheory.integral_indicator (measurableSet_minorUpper N)]
  rw [← hmp.integral_comp' ((minorUpper N).indicator f)]
  have hind : (fun x : ℝ => (minorUpper N).indicator f (MeasurableEquiv.subLeft (1 : ℝ) x)) =
      (minorHalf N).indicator (fun x : ℝ => f (1 - x)) := by
    ext x
    have hmem : 1 - x ∈ minorUpper N ↔ x ∈ minorHalf N := by
      rw [← preimage_one_sub_minorUpper N]
      rfl
    change (minorUpper N).indicator f (1 - x) = (minorHalf N).indicator (fun y => f (1 - y)) x
    simp only [Set.indicator]
    by_cases hx : x ∈ minorHalf N
    · rw [if_pos (hmem.mpr hx), if_pos hx]
    · rw [if_neg (fun h => hx (hmem.mp h)), if_neg hx]
  rw [hind, MeasureTheory.integral_indicator (measurableSet_minorHalf N)]

private lemma oddPrimeSum_mul_shift (n : ℕ) (α : ℝ) :
    oddPrimeSum (2 * n) α * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) =
      (cosSum n α : ℂ) + (sinSum n α : ℂ) * Complex.I := by
  unfold oddPrimeSum cosSum sinSum
  rw [Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) =
      Complex.exp (((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (Real.log (p : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)))
      = (Real.log (p : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (α : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)))) := by ring
    _ = (Real.log (p : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]
    _ = (Real.log (p : ℝ) : ℂ) *
          (Complex.cos ((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) +
            Complex.sin ((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I]
    _ = (Real.log (p : ℝ) : ℂ) * (Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) +
          (Real.log (p : ℝ) : ℂ) * (Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) * Complex.I := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          ring

private lemma oddPrimeIntegrand_eq (n : ℕ) (α : ℝ) :
    oddPrimeIntegrand n α =
      (((cosSum n α) ^ 2 - (sinSum n α) ^ 2 : ℝ) : ℂ) +
        ((2 * cosSum n α * sinSum n α : ℝ) : ℂ) * Complex.I := by
  have hsq : oddPrimeIntegrand n α =
      (oddPrimeSum (2 * n) α * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)))) ^ 2 := by
    unfold oddPrimeIntegrand
    rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsq, oddPrimeSum_mul_shift]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma cosSum_one_sub (n : ℕ) (α : ℝ) : cosSum n (1 - α) = cosSum n α := by
  unfold cosSum
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  set k : ℤ := (p : ℤ) - (n : ℤ)
  have hk : ((p : ℝ) - (n : ℝ)) = (k : ℝ) := by
    simp only [k, Int.cast_sub, Int.cast_natCast]
  rw [hk]
  have hang : 2 * Real.pi * (k : ℝ) * (1 - α) = -(2 * Real.pi * (k : ℝ) * α) + (k : ℝ) * (2 * Real.pi) := by
    ring
  rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma sinSum_one_sub (n : ℕ) (α : ℝ) : sinSum n (1 - α) = -sinSum n α := by
  unfold sinSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_neg]
  congr 1
  set k : ℤ := (p : ℤ) - (n : ℤ)
  have hk : ((p : ℝ) - (n : ℝ)) = (k : ℝ) := by
    simp only [k, Int.cast_sub, Int.cast_natCast]
  rw [hk]
  have hang : 2 * Real.pi * (k : ℝ) * (1 - α) = -(2 * Real.pi * (k : ℝ) * α) + (k : ℝ) * (2 * Real.pi) := by
    ring
  rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]

private lemma oddPrimeIntegrand_add_one_sub (n : ℕ) (α : ℝ) :
    oddPrimeIntegrand n α + oddPrimeIntegrand n (1 - α) =
      ((2 * ((cosSum n α) ^ 2 - (sinSum n α) ^ 2) : ℝ) : ℂ) := by
  rw [oddPrimeIntegrand_eq n α, oddPrimeIntegrand_eq n (1 - α), cosSum_one_sub, sinSum_one_sub]
  push_cast
  ring

private lemma continuous_oddPrimeIntegrand (n : ℕ) : Continuous (oddPrimeIntegrand n) := by
  unfold oddPrimeIntegrand oddPrimeSum
  fun_prop

private lemma oddPrime_minorIntegral_eq (n : ℕ) (hn : 3 ≤ n) :
    ∫ α in minorArcs (2 * n), oddPrimeIntegrand n α =
      ((2 * ∫ α in minorHalf (2 * n), ((cosSum n α) ^ 2 - (sinSum n α) ^ 2) : ℝ) : ℂ) := by
  have hN5 : 5 ≤ 2 * n := by omega
  have hN1 : 1 ≤ 2 * n := by omega
  have hW : arcWidth (2 * n) < 1 / 2 := arcWidth_lt_half (2 * n) hN5
  have hint_half : IntegrableOn (oddPrimeIntegrand n) (minorHalf (2 * n)) volume := by
    have hsub : minorHalf (2 * n) ⊆ Set.Icc (arcWidth (2 * n)) (1 / 2 : ℝ) :=
      fun x hx => Set.Ioo_subset_Icc_self hx.1
    exact (continuous_oddPrimeIntegrand n).integrableOn_Icc.mono_set hsub
  have hint_upper : IntegrableOn (oddPrimeIntegrand n) (minorUpper (2 * n)) volume := by
    have hsub : minorUpper (2 * n) ⊆ Set.Icc (1 / 2 : ℝ) (1 - arcWidth (2 * n)) :=
      fun x hx => Set.Ioo_subset_Icc_self hx.1
    exact (continuous_oddPrimeIntegrand n).integrableOn_Icc.mono_set hsub
  have hint_half_ref : IntegrableOn (fun α : ℝ => oddPrimeIntegrand n (1 - α)) (minorHalf (2 * n)) volume := by
    have hcont : Continuous (fun α : ℝ => oddPrimeIntegrand n (1 - α)) :=
      (continuous_oddPrimeIntegrand n).comp (continuous_const.sub continuous_id)
    have hsub : minorHalf (2 * n) ⊆ Set.Icc (arcWidth (2 * n)) (1 / 2 : ℝ) :=
      fun x hx => Set.Ioo_subset_Icc_self hx.1
    exact hcont.integrableOn_Icc.mono_set hsub
  calc ∫ α in minorArcs (2 * n), oddPrimeIntegrand n α
      = ∫ α in minorOpen (2 * n), oddPrimeIntegrand n α :=
        MeasureTheory.setIntegral_congr_set (minorArcs_ae_eq_minorOpen (2 * n) hN1)
    _ = ∫ α in (minorHalf (2 * n) ∪ minorUpper (2 * n)), oddPrimeIntegrand n α :=
        MeasureTheory.setIntegral_congr_set (minorOpen_ae_eq_union (2 * n) hN5)
    _ = (∫ α in minorHalf (2 * n), oddPrimeIntegrand n α) +
        (∫ α in minorUpper (2 * n), oddPrimeIntegrand n α) :=
        MeasureTheory.setIntegral_union (disjoint_minorHalf_minorUpper (2 * n))
          (measurableSet_minorUpper (2 * n)) hint_half hint_upper
    _ = (∫ α in minorHalf (2 * n), oddPrimeIntegrand n α) +
        (∫ α in minorHalf (2 * n), oddPrimeIntegrand n (1 - α)) := by
        rw [setIntegral_minorUpper_eq (2 * n) (oddPrimeIntegrand n)]
    _ = ∫ α in minorHalf (2 * n), (oddPrimeIntegrand n α + oddPrimeIntegrand n (1 - α)) :=
        (MeasureTheory.integral_add hint_half hint_half_ref).symm
    _ = ∫ α in minorHalf (2 * n), ((2 * ((cosSum n α) ^ 2 - (sinSum n α) ^ 2) : ℝ) : ℂ) := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_minorHalf (2 * n)) fun α _ => ?_
        exact oddPrimeIntegrand_add_one_sub n α
    _ = ((∫ α in minorHalf (2 * n), 2 * ((cosSum n α) ^ 2 - (sinSum n α) ^ 2) : ℝ) : ℂ) :=
        integral_complex_ofReal
    _ = ((2 * ∫ α in minorHalf (2 * n), ((cosSum n α) ^ 2 - (sinSum n α) ^ 2) : ℝ) : ℂ) := by
        rw [MeasureTheory.integral_const_mul]

end Symmetry

theorem main : H1 → H2 → OMA.R_mo_365621_R1.H3 := by
  intro h1 h2
  change (fun n : ℕ => ∫ α in minorArcs (2 * n), goldbachIntegrand (2 * n) α)
    =o[Filter.atTop]
    (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ))
  have h1' :
      (fun n : ℕ =>
        ∫ α in minorArcs (2 * n),
          (expSum (2 * n) α ^ 2 - oddPrimeSum (2 * n) α ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ))))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℂ)) := h1
  have h2' :
      (fun n : ℕ => ∫ α in minorHalf (2 * n), ((cosSum n α) ^ 2 - (sinSum n α) ^ 2))
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℝ)) := h2
  have h2_cplx :
      (fun n : ℕ => ∫ α in minorArcs (2 * n), oddPrimeIntegrand n α)
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℂ)) := by
    rw [Asymptotics.isLittleO_iff] at h2' ⊢
    intro c hc
    have hc2 : 0 < c / 2 := by linarith
    filter_upwards [h2' hc2, Filter.eventually_ge_atTop 3] with n hn hge
    rw [oddPrime_minorIntegral_eq n hge, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnormNr : ‖((2 * n : ℕ) : ℝ)‖ = ((2 * n : ℕ) : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnormNr, Real.norm_eq_abs] at hn
    have hnormN : ‖((2 * n : ℕ) : ℂ)‖ = ((2 * n : ℕ) : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hnormN]
    linarith
  have hsplit_eq : ∀ n : ℕ,
      ∫ α in minorArcs (2 * n), goldbachIntegrand (2 * n) α =
        (∫ α in minorArcs (2 * n),
          (expSum (2 * n) α ^ 2 - oddPrimeSum (2 * n) α ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ)))) +
        (∫ α in minorArcs (2 * n), oddPrimeIntegrand n α) := by
    intro n
    have hsub : minorArcs (2 * n) ⊆ Set.Icc (-arcWidth (2 * n)) (1 - arcWidth (2 * n)) :=
      Set.sdiff_subset
    have hc1 : Continuous (fun α : ℝ =>
        (expSum (2 * n) α ^ 2 - oddPrimeSum (2 * n) α ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ)))) := by
      unfold expSum oddPrimeSum; fun_prop
    have hi1 : IntegrableOn (fun α : ℝ =>
        (expSum (2 * n) α ^ 2 - oddPrimeSum (2 * n) α ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((2 * n : ℕ) : ℂ) * (α : ℂ))))
        (minorArcs (2 * n)) volume := hc1.integrableOn_Icc.mono_set hsub
    have hi2 : IntegrableOn (oddPrimeIntegrand n) (minorArcs (2 * n)) volume :=
      (continuous_oddPrimeIntegrand n).integrableOn_Icc.mono_set hsub
    rw [← MeasureTheory.integral_add hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_minorArcs (2 * n)) fun α _ => ?_
    unfold goldbachIntegrand oddPrimeIntegrand
    ring
  have htotal_2n :
      (fun n : ℕ => ∫ α in minorArcs (2 * n), goldbachIntegrand (2 * n) α)
        =o[Filter.atTop] (fun n : ℕ => ((2 * n : ℕ) : ℂ)) := by
    have hsum := h1'.add h2_cplx
    refine hsum.congr (fun n => (hsplit_eq n).symm) (fun _ => rfl)
  have hbig :
      (fun n : ℕ => ((2 * n : ℕ) : ℂ))
        =O[Filter.atTop]
      (fun n : ℕ => ((singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    rw [Asymptotics.isBigO_iff]
    have hC : 0 < twinPrimeConstant := twinPrimeConstant_pos
    refine ⟨(2 * twinPrimeConstant)⁻¹, Eventually.of_forall fun n => ?_⟩
    have hS : 2 * twinPrimeConstant ≤ singularSeries (2 * n) := singularSeries_ge (2 * n)
    have hSpos : 0 < singularSeries (2 * n) := by linarith
    have hNnn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (le_of_lt hSpos) hNnn)]
    have hle : (2 * twinPrimeConstant) * ((2 * n : ℕ) : ℝ) ≤
        singularSeries (2 * n) * ((2 * n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hS hNnn
    have h2Cpos : 0 < 2 * twinPrimeConstant := by linarith
    calc ((2 * n : ℕ) : ℝ)
        = (2 * twinPrimeConstant)⁻¹ * ((2 * twinPrimeConstant) * ((2 * n : ℕ) : ℝ)) := by
          field_simp [h2Cpos.ne']
      _ ≤ (2 * twinPrimeConstant)⁻¹ * (singularSeries (2 * n) * ((2 * n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  exact htotal_2n.trans_isBigO hbig

end OMA.R_mo_365621_R1_H3_R1
