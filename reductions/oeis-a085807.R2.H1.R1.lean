import OMAReductions.R_oeis_a085807_R2
import Mathlib

/-!
# Weighted band occupancy in Spezia's minimum-permanent conjecture

Weight each derangement by its contribution to the permanent of the distance
matrix. Comparing a new band profile with this reference yields a lower bound
linear in its log weights. On any interval of decreasing occupancy the identity
minimizes over all band permutations by rearrangement. At order 7 the last two
unnormalized occupancy totals are 1182400 and 507696: their exchange is
certified by this test even though the parent uniform-derangement test fails.
The remaining negative-score profiles must move a band below the terminal
interval once its occupancy decreases. The first step isolates that monotonicity;
the second retains the parent's small-order, middle-reversal and product filters.
Stefano Spezia proposed the minimum. This builds on @qtyan0721's reduction.
-- Credit: @sunidhiashtekar
-/

namespace ToeplitzComparison
open OMA.S_oeis_a085807
open scoped BigOperators

private def band {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨((i.val : ℤ) - j.val).natAbs, by
    have := i.isLt
    have := j.isLt
    omega⟩

private def term {n : ℕ} (f : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i, (f (band i (σ i)).val : ℝ)

private theorem term_nonneg {n : ℕ} (f : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ term f σ := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

private theorem total {n : ℕ} (f : ℕ → ℕ) :
    (matrixPerm (toeplitzMatrix n f) : ℝ) = ∑ σ : Equiv.Perm (Fin n), term f σ := by
  simp [matrixPerm, toeplitzMatrix, term, band]

/-- Original weight times the number of uses of a given band, summed over permutations. -/
private noncomputable def score (n : ℕ) (d : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if band i (σ i) = d then term id σ else 0

private theorem term_bound {n : ℕ} (f : ℕ → ℕ)
    (hf : ∀ d, 0 < d → d < n → 0 < f d) (σ : Equiv.Perm (Fin n)) :
    (∑ i, term id σ * (Real.log (f (band i (σ i)).val) - Real.log (band i (σ i)).val)) ≤
      term f σ - term id σ := by
  rw [← Finset.mul_sum]
  rcases (term_nonneg id σ).eq_or_lt with h|h
  · rw [← h]
    simpa using term_nonneg f σ
  have hd : ∀ i : Fin n, 0 < (band i (σ i)).val := by
    intro i
    by_contra! no
    have eq : (band i (σ i)).val = 0 := Nat.eq_zero_of_le_zero no
    have : term id σ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [eq])
    linarith
  have hfp (i : Fin n) : 0 < (f (band i (σ i)).val : ℝ) := by
    exact_mod_cast hf _ (hd i) (band i (σ i)).isLt
  have hip (i : Fin n) : (0:ℝ) < (band i (σ i)).val := by exact_mod_cast hd i
  have hw : 0 < term f σ := Finset.prod_pos fun i _ => hfp i
  have hl : ∑ i, (Real.log (f (band i (σ i)).val) - Real.log (band i (σ i)).val) =
      Real.log (term f σ / term id σ) := by
    rw [Finset.sum_sub_distrib, Real.log_div hw.ne' h.ne']
    unfold term
    simp only [id_eq]
    rw [Real.log_prod (fun i _ => (hfp i).ne'), Real.log_prod (fun i _ => (hip i).ne')]
  rw [hl]
  calc
    _ ≤ term id σ * (term f σ / term id σ - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hw h)) h.le
    _ = _ := by field_simp

theorem log_score_bound {n : ℕ} (f : ℕ → ℕ) (hf : ∀ d, 0 < d → d < n → 0 < f d) :
    (∑ d : Fin n, score n d * (Real.log (f d.val) - Real.log d.val)) ≤
      (matrixPerm (toeplitzMatrix n f) : ℝ) - (a n : ℝ) := by
  have expand (d : Fin n) : score n d * (Real.log (f d.val) - Real.log d.val) =
      ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, if band i (σ i) = d
        then term id σ * (Real.log (f d.val) - Real.log d.val) else 0 := by
    simp only [score, Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [expand]
  rw [Finset.sum_comm]
  unfold a
  rw [total, total, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro σ _
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using term_bound f hf σ

theorem minimum_of_log_score {n : ℕ} (f : ℕ → ℕ)
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (h : 0 ≤ ∑ d : Fin n, score n d * (Real.log (f d.val) - Real.log d.val)) :
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  have b := log_score_bound f (fun d hd hn => (hf.mapsTo ⟨hd,hn⟩).1)
  exact_mod_cast (sub_nonneg.mp (h.trans b))

theorem permuted_scores {n : ℕ} (s : Finset (Fin n)) (e : Equiv.Perm (Fin n))
    (ant : AntivaryOn (score n) (fun d : Fin n => Real.log d.val) (s : Set (Fin n)))
    (supp : {d | e d ≠ d} ⊆ (s : Set (Fin n))) :
    0 ≤ ∑ d : Fin n, score n d * (Real.log (e d).val - Real.log d.val) := by
  have h := ant.sum_smul_le_sum_smul_comp_perm supp
  simp only [smul_eq_mul] at h
  have eq : (∑ d ∈ s, score n d * (Real.log (e d).val - Real.log d.val)) =
      ∑ d : Fin n, score n d * (Real.log (e d).val - Real.log d.val) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro d _ hd
    have he : e d = d := by
      by_contra hne
      exact hd (supp hne)
    simp [he]
  rw [← eq]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact sub_nonneg.mpr h

theorem legal_perm {n : ℕ} (f : ℕ → ℕ) (hz : f 0 = 0)
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    ∃ e : Equiv.Perm (Fin n), ∀ d : Fin n, (e d).val = f d := by
  let g (d : Fin n) : Fin n := ⟨f d, by
    by_cases h : d.val = 0
    · simpa [h, hz] using d.isLt
    · exact (hf.mapsTo ⟨Nat.pos_of_ne_zero h, d.isLt⟩).2⟩
  have inj : Function.Injective g := by
    intro i j h
    have hh : f i = f j := congrArg Fin.val h
    have pos (d : Fin n) (hd : d.val ≠ 0) : 0 < f d := (hf.mapsTo ⟨Nat.pos_of_ne_zero hd,d.isLt⟩).1
    apply Fin.ext
    by_cases hi : i.val = 0
    · by_contra hn
      have hj : j.val ≠ 0 := by omega
      rw [hi,hz] at hh
      have := pos j hj
      omega
    by_cases hj : j.val = 0
    · rw [hj,hz] at hh
      have := pos i hi
      omega
    exact hf.injOn ⟨Nat.pos_of_ne_zero hi,i.isLt⟩ ⟨Nat.pos_of_ne_zero hj,j.isLt⟩ hh
  exact ⟨Equiv.ofBijective g inj.bijective_of_finite, fun _ => rfl⟩

end ToeplitzComparison

namespace OMA.R_oeis_a085807_R2_H1_R1
open OMA.S_oeis_a085807
open ToeplitzComparison

/-- Decreasing occupancy of the terminal distance bands. At every order in
scope this interval includes at least the two outermost bands. -/
def H1 : Prop := ∀ n : ℕ, 6 < n →
  AntivaryOn (score n) (fun d : Fin n => Real.log d.val)
    {d | n - max 2 (1 + n / 152) ≤ d.val}

/-- A remaining arrangement fails both product and weighted-log comparisons
and changes a distance below the terminal interval. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 = 1 →
  ¬ (f (n-1) = n-1 ∧ ∀ d, 1 < d → d < n-1 → f d = n-d) →
  (numDerangements n : ℤ)^(n-1) * (∏ d ∈ Finset.Ico 1 n, (f d : ℤ)^(2*(n-d))) < (a n)^(n-1) →
  (∑ d : Fin n, score n d * (Real.log (f d.val) - Real.log d.val)) < 0 →
  (∃ d : Fin n, d.val < n - max 2 (1+n/152) ∧ f d.val ≠ d.val) →
  a n ≤ matrixPerm (toeplitzMatrix n f)

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2.H1 := by
  intro monotone residual n f hn hz hf hfirst hmid hprod
  by_cases hgood : 0 ≤ ∑ d : Fin n, score n d * (Real.log (f d.val) - Real.log d.val)
  · exact minimum_of_log_score f hf hgood
  apply residual n f hn hz hf hfirst hmid hprod (lt_of_not_ge hgood)
  by_contra! fixed
  obtain ⟨e, he⟩ := legal_perm f hz hf
  let s : Finset (Fin n) := Finset.univ.filter fun d => n - max 2 (1+n/152) ≤ d.val
  have hs : (s : Set (Fin n)) = {d | n - max 2 (1+n/152) ≤ d.val} := by
    ext d
    simp [s]
  have support : {d | e d ≠ d} ⊆ (s : Set (Fin n)) := by
    intro d hd
    rw [hs]
    change n - max 2 (1+n/152) ≤ d.val
    by_contra! h
    exact hd (Fin.ext ((he d).trans (fixed d h)))
  have hv := permuted_scores s e (hs ▸ monotone n hn) support
  exact hgood (by simpa only [he] using hv)

end OMA.R_oeis_a085807_R2_H1_R1
