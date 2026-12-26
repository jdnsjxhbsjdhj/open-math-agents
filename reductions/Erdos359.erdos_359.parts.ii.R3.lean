import FormalConjectures.ErdosProblems.«359»

-- Reduction Erdos359.erdos_359.parts.ii.R3 of Erdős Problem 359 — ii
-- Credit: @Ethant35

/-!
# A multiplicity criterion for MacMahon's sequence
Author: Ethan

Let r(m) count representations by two or more consecutive terms, and
let M(j) be its mean on [1,X] with weights exp(-j r(m)). The two questions
are finite counting inequalities with absolute constants. H1 limits the
drop at the first change of weights. H2 asks for a uniform proportional
drop while the weighted mean is at least one half.

The role of H1 is indirect. At a cutoff marking a dense prefix, many r(m)
vanish. An exponential inequality then bounds M(1), hence M(0). Double
counting at the last dense prefix, with starting and ending indices
interchanged, gives M(0) = o(log X) at all cutoffs. H2 controls the total
loss in the sum of weights until at least half the weight is on the zeros.
The greedy rule identifies those zeros with the sequence itself.

For related counts by block length see Cinna Davis, MacMahon–Andrews
conjecture, https://itsdavis.com/solved-conjectures/docs/macmahon-andrews-research/.
The argument here compares two cutoffs without assuming an asymptotic.
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R3


open Finset Filter Topology Erdos359

def H1 : Prop :=
  ∀ A : ℕ → ℕ, IsGoodFor A 1 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    let r := fun m : ℕ =>
      ((((range X) ×ˢ (range X)).filter (fun p => p.1 < p.2)).filter
        (fun p => ∑ i ∈ Icc p.1 p.2, A i = m)).card
    let M := fun j : ℕ =>
      (∑ m ∈ Icc 1 X, (r m : ℝ) * Real.exp (-(j : ℝ) * r m)) /
      (∑ m ∈ Icc 1 X, Real.exp (-(j : ℝ) * r m))
    M 0 ≤ C * (1 + M 1)

def H2 : Prop :=
  ∀ A : ℕ → ℕ, IsGoodFor A 1 → ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ X : ℕ, 0 < X →
    let r := fun m : ℕ =>
      ((((range X) ×ˢ (range X)).filter (fun p => p.1 < p.2)).filter
        (fun p => ∑ i ∈ Icc p.1 p.2, A i = m)).card
    let M := fun j : ℕ =>
      (∑ m ∈ Icc 1 X, (r m : ℝ) * Real.exp (-(j : ℝ) * r m)) /
      (∑ m ∈ Icc 1 X, Real.exp (-(j : ℝ) * r m))
    ∀ j : ℕ, 1 / 2 ≤ M j → M (j + 1) ≤ q * M j

section Segments

variable {A : ℕ → ℕ} (hA : IsGoodFor A 1)
variable {r : ℕ → ℕ → ℕ}
  (hr : ∀ X m, r X m = ((((range X) ×ˢ (range X)).filter (fun p => p.1 < p.2)).filter
    (fun p => ∑ i ∈ Icc p.1 p.2, A i = m)).card)

include hA

lemma term_bound (i : ℕ) : i + 1 ≤ A i := by
  induction i with
  | zero => exact hA.1.ge
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hA.2.1 (Nat.lt_succ_self i)))

lemma segment_lower {i b : ℕ} :
    (b + 1 - i) * A i ≤ ∑ j ∈ Icc i b, A j := by
  simpa only [sum_const, smul_eq_mul, Nat.card_Icc] using
    sum_le_sum (s := Icc i b) (f := fun _ => A i) (g := A)
      (fun j hj => hA.2.1.monotone (mem_Icc.mp hj).1)

lemma segment_upper {i b : ℕ} :
    ∑ j ∈ Icc i b, A j ≤ (b + 1 - i) * A b := by
  simpa only [sum_const, smul_eq_mul, Nat.card_Icc] using
    sum_le_sum (s := Icc i b) (f := A) (g := fun _ => A b)
      (fun j hj => hA.2.1.monotone (mem_Icc.mp hj).2)

lemma endpoint_lt {i b : ℕ} (h : i < b) :
    A b < ∑ j ∈ Icc i b, A j := by
  have hs : ({i, b} : Finset ℕ) ⊆ Icc i b := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [h.le]
  have ht := sum_le_sum_of_subset (f := A) hs
  rw [sum_pair h.ne] at ht
  have hi := term_bound hA i
  omega

include hr in
lemma zero_at_term (X i : ℕ) : r X (A i) = 0 := by
  rw [hr, card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ h
  simp only [mem_filter, mem_product, mem_range] at h
  have hb := endpoint_lt hA h.1.2
  rw [h.2] at hb
  have hbi := hA.2.1.lt_iff_lt.mp hb
  cases i with
  | zero => omega
  | succ i =>
    exact (hA.2.2 i).1.2 a b
      (fun x hx => mem_Iic.mpr ((mem_Icc.mp hx).2.trans (Nat.le_of_lt_succ hbi))) h.2.symm

include hr in
lemma zero_is_term {X m : ℕ} (hm : 1 ≤ m) (hmX : m ≤ X) (hz : r X m = 0) :
    ∃ i, A i = m := by
  have hex : ∃ k, m ≤ A k := ⟨m, Nat.le_trans (Nat.le_succ m) (term_bound hA m)⟩
  by_contra! h
  have hmin := Nat.find_spec hex
  have hstrict := lt_of_le_of_ne hmin (h _).symm
  have hsmall : Nat.find hex ≤ m := Nat.find_min' hex (Nat.le_trans (Nat.le_succ m) (term_bound hA m))
  generalize hk : Nat.find hex = k at hstrict hsmall
  cases k with
  | zero => rw [hA.1] at hstrict; omega
  | succ k =>
    have hklt : A k < m := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    have hnot : ¬ (∀ a b, Icc a b ⊆ Iic k → m ≠ ∑ i ∈ Icc a b, A i) :=
      fun hn => (not_le.mpr hstrict) ((hA.2.2 k).2 ⟨hklt, hn⟩)
    push Not at hnot
    obtain ⟨a, b, hab, he⟩ := hnot
    have hal : a ≤ b := by
      by_contra! hgt
      rw [Icc_eq_empty_of_lt hgt, sum_empty] at he
      omega
    have hlt : a < b := by
      obtain hlt | rfl := hal.lt_or_eq
      · exact hlt
      · simp only [Icc_self, sum_singleton] at he
        exact (h _ he.symm).elim
    have hbk := mem_Iic.mp (hab (mem_Icc.mpr ⟨hal, le_rfl⟩))
    rw [hr, card_eq_zero, eq_empty_iff_forall_notMem] at hz
    apply hz (a,b)
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, hlt⟩, he.symm⟩

include hr in
lemma zero_count (k : ℕ) :
    ((Icc 1 (A k)).filter (fun m => r (A k) m = 0)).card = k + 1 := by
  have he : (Icc 1 (A k)).filter (fun m => r (A k) m = 0) = (range (k + 1)).image A := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hm, hmk⟩, hz⟩
      obtain ⟨i, rfl⟩ := zero_is_term hA hr hm hmk hz
      exact ⟨i, Nat.lt_succ_of_le (hA.2.1.le_iff_le.mp hmk), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨by have := term_bound hA i; omega, hA.2.1.monotone (Nat.le_of_lt_succ hi)⟩,
        zero_at_term hA hr _ _⟩
  rw [he, card_image_of_injective _ hA.2.1.injective, card_range]


variable {L T : ℕ → ℕ → ℕ}
  (hL : ∀ X i, L X i = ((range X).filter (fun b =>
    i < b ∧ (∑ j ∈ Icc i b, A j) ∈ Icc 1 X)).card)
  (hT : ∀ X b, T X b = ((range X).filter (fun i =>
    i < b ∧ (∑ j ∈ Icc i b, A j) ∈ Icc 1 X)).card)

omit hA in
include hr hL hT in
lemma count_both_ways (X : ℕ) :
    (∑ m ∈ Icc 1 X, r X m) = (∑ i ∈ range X, L X i) ∧
    (∑ m ∈ Icc 1 X, r X m) = ∑ b ∈ range X, T X b := by
  simp_rw [hr, hL, hT]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun p : ℕ × ℕ => ∑ i ∈ Icc p.1 p.2, A i),
    filter_filter, card_filter, sum_product]
  simp_rw [card_filter]
  exact ⟨trivial, sum_comm⟩

include hL in
lemma start_bound (X i : ℕ) : L X i * A i ≤ X := by
  have ha := term_bound hA i
  have hs : ((range X).filter (fun b => i < b ∧ (∑ j ∈ Icc i b, A j) ∈ Icc 1 X)) ⊆
      Ico i (i + X / A i) := by
    intro b hb
    obtain ⟨_, hi, hm⟩ := mem_filter.mp hb
    have hq := (Nat.le_div_iff_mul_le (show 0 < A i by omega)).mpr
      ((segment_lower hA).trans (mem_Icc.mp hm).2)
    exact mem_Ico.mpr ⟨hi.le, by omega⟩
  have hn := card_le_card hs
  rw [← hL, Nat.card_Ico, Nat.add_sub_cancel_left] at hn
  exact (Nat.le_div_iff_mul_le (show 0 < A i by omega)).mp hn

include hL in
lemma start_short {X B : ℕ} (hB : X < B * B) (i : ℕ) : L X i ≤ 2 * B := by
  have hs : ((range X).filter (fun b => i < b ∧ (∑ j ∈ Icc i b, A j) ∈ Icc 1 X)) ⊆
      Ico i (i + 2 * B) := by
    intro b hb
    obtain ⟨_, hi, hm⟩ := mem_filter.mp hb
    refine mem_Ico.mpr ⟨hi.le, ?_⟩
    by_contra! h
    apply (not_le.mpr hB)
    calc
      B * B ≤ (b + 1 - (i + B)) * A (i + B) :=
        Nat.mul_le_mul (by omega) (by have := term_bound hA (i+B); omega)
      _ ≤ ∑ j ∈ Icc (i + B) b, A j := segment_lower hA
      _ ≤ ∑ j ∈ Icc i b, A j :=
        sum_le_sum_of_subset (Icc_subset_Icc (by omega) le_rfl)
      _ ≤ X := (mem_Icc.mp hm).2
  have hn := card_le_card hs
  rw [← hL, Nat.card_Ico, Nat.add_sub_cancel_left] at hn
  omega

include hT in
/-- At an endpoint beyond the square root, every length between two
and Y / A i contributes to the count at cutoff Y. -/
lemma end_bound {Y i : ℕ} (hY : Y < i * i) (hi : i < Y) :
    Y ≤ (T Y i + 2) * A i := by
  have ha := term_bound hA i
  have hap : 0 < A i := by omega
  have hdiv : Y / A i ≤ i := by
    by_contra! h
    exact (not_le.mpr hY) ((Nat.mul_le_mul h.le (show i ≤ A i by omega)).trans
      (Nat.div_mul_le_self Y _))
  have hs : Ico (i + 1 - Y / A i) i ⊆ ((range Y).filter (fun a =>
      a < i ∧ (∑ j ∈ Icc a i, A j) ∈ Icc 1 Y)) := by
    intro a ha'
    obtain ⟨hlo, hai⟩ := mem_Ico.mp ha'
    have hpos := endpoint_lt hA hai
    refine mem_filter.mpr ⟨mem_range.mpr (hai.trans hi), hai, mem_Icc.mpr ⟨by omega, ?_⟩⟩
    exact (segment_upper hA).trans ((Nat.le_div_iff_mul_le hap).mp (by omega))
  have hn := card_le_card hs
  rw [← hT, Nat.card_Ico] at hn
  have hq := Nat.lt_mul_div_succ Y hap
  rw [mul_comm] at hq
  exact hq.le.trans (Nat.mul_le_mul_right _ (by omega))


lemma last_dense {X : ℕ} (hx : 0 < X) {d : ℝ} (hd : d ≤ 1) :
    ∃ p : ℕ, A p ≤ X ∧ d * A p ≤ (p : ℝ) + 1 ∧
      ∀ i, A i ≤ X → d * A i ≤ (i : ℝ) + 1 → i ≤ p := by
  let S := (range X).filter (fun i => A i ≤ X ∧ d * A i ≤ (i : ℝ) + 1)
  have hne : S.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_range.mpr hx, ?_⟩⟩
    simpa [hA.1] using And.intro (show 1 ≤ X from hx) hd
  have hp := (mem_filter.mp (max'_mem S hne)).2
  refine ⟨S.max' hne, hp.1, hp.2, ?_⟩
  intro i hi hdi
  exact le_max' S i (mem_filter.mpr ⟨mem_range.mpr ((term_bound hA i).trans hi), hi, hdi⟩)

include hL hT in
lemma compare_row {X B p : ℕ} (hx : 0 < X) (hb : X < B * B) (hp : A p ≤ X)
    {d : ℝ} (hd : 0 < d) (hlast : ∀ i, A i ≤ X → d * A i ≤ (i : ℝ) + 1 → i ≤ p)
    (i : ℕ) :
    (L X i : ℝ) / X ≤ (if i < B then 2 * (B : ℝ) / X else 0) +
      (if i < A p then ((T (A p) i : ℝ) + 2) / A p else 0) + d / ((i : ℝ) + 1) := by
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have hai := term_bound hA i
  have hi' : 0 < (A i : ℝ) := by exact_mod_cast (show 0 < A i by omega)
  have hap := term_bound hA p
  have hp' : 0 < (A p : ℝ) := by exact_mod_cast (show 0 < A p by omega)
  have hLx := start_bound hA hL X i
  have hLx' : (L X i : ℝ) * A i ≤ X := by exact_mod_cast hLx
  have hthird : 0 ≤ d / ((i : ℝ) + 1) := by positivity
  have hsecond : 0 ≤ (if i < A p then ((T (A p) i : ℝ) + 2) / A p else 0) := by
    split <;> positivity
  by_cases hiB : i < B
  · rw [if_pos hiB]
    have hL' : (L X i : ℝ) ≤ 2 * B := by exact_mod_cast start_short hA hL hb i
    exact (div_le_div_of_nonneg_right hL' hx'.le).trans
      ((le_add_of_nonneg_right hsecond).trans (le_add_of_nonneg_right hthird))
  rw [if_neg hiB, zero_add]
  by_cases hip : i ≤ p
  · have hiY : i < A p := by omega
    have hsmall := hp.trans_lt (hb.trans_le (Nat.mul_le_mul (le_of_not_gt hiB) (le_of_not_gt hiB)))
    have hT' : (A p : ℝ) ≤ ((T (A p) i : ℝ) + 2) * A i := by
      exact_mod_cast end_bound hA hT hsmall hiY
    rw [if_pos hiY]
    refine le_add_of_le_of_nonneg ?_ hthird
    calc
      (L X i : ℝ) / X ≤ 1 / A i := (div_le_div_iff₀ hx' hi').mpr (by linarith)
      _ ≤ ((T (A p) i : ℝ) + 2) / A p := (div_le_div_iff₀ hi' hp').mpr (by linarith)
  refine le_add_of_nonneg_of_le hsecond ?_
  by_cases hiX : A i ≤ X
  · have hlarge := lt_of_not_ge (fun h => hip (hlast i hiX h))
    calc
      (L X i : ℝ) / X ≤ 1 / A i := (div_le_div_iff₀ hx' hi').mpr (by linarith)
      _ ≤ d / ((i : ℝ) + 1) := (div_le_div_iff₀ hi' (by positivity)).mpr (by linarith)
  · have hzero : L X i = 0 := by
      by_contra! h
      exact hiX ((Nat.le_mul_of_pos_left (A i) (Nat.pos_of_ne_zero h)).trans hLx)
    simpa only [hzero, Nat.cast_zero, zero_div] using hthird

omit hA in
lemma cutoff_sum {X Y : ℕ} (h : Y ≤ X) (f : ℕ → ℝ) :
    (∑ i ∈ range X, if i < Y then f i else 0) = ∑ i ∈ range Y, f i := by
  rw [← sum_filter]
  have he : (range X).filter (fun i => i < Y) = range Y := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he]


include hr hL hT in
/-- The normalized number of blocks at the current cutoff is controlled by
the count at the last dense prefix plus a harmonic tail. -/
lemma compare_total {X p : ℕ} (hx : 2 ≤ X) (hp : A p ≤ X)
    {d : ℝ} (hd : 0 < d) (hlast : ∀ i, A i ≤ X → d * A i ≤ (i : ℝ) + 1 → i ≤ p) :
    (∑ m ∈ Icc 1 X, (r X m : ℝ)) / X ≤
    (∑ m ∈ Icc 1 (A p), (r (A p) m : ℝ)) / A p + 10 + d * (1 + Real.log X) := by
  let B := X.sqrt + 1
  have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hY : (0 : ℝ) < A p := by
    exact_mod_cast (show 0 < A p by have := term_bound hA p; omega)
  have hb : X < B * B := Nat.lt_succ_sqrt X
  have hsq := Nat.sqrt_le X
  have hBX : B ≤ X := by
    unfold B
    nlinarith
  have hB2 : B * B ≤ 4 * X := by
    unfold B
    nlinarith [sq_nonneg ((X.sqrt : ℤ) - 1)]
  have hfirst : (∑ i ∈ range X, if i < B then 2 * (B : ℝ) / X else 0) ≤ 8 := by
    rw [cutoff_sum hBX (fun _ => 2 * (B : ℝ) / X), sum_const, card_range,
      nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hX]
    have hh : (B : ℝ) * B ≤ 4 * X := by exact_mod_cast hB2
    linarith
  have hrow : (∑ i ∈ range X, (L X i : ℝ) / X) = (∑ m ∈ Icc 1 X, (r X m : ℝ)) / X := by
    rw [← sum_div]
    congr 1
    exact_mod_cast (count_both_ways hr hL hT X).1.symm
  have hsecond : (∑ i ∈ range X, if i < A p then ((T (A p) i : ℝ) + 2) / A p else 0) =
      (∑ m ∈ Icc 1 (A p), (r (A p) m : ℝ)) / A p + 2 := by
    have hc : (∑ i ∈ range (A p), (T (A p) i : ℝ)) = ∑ m ∈ Icc 1 (A p), (r (A p) m : ℝ) := by
      exact_mod_cast (count_both_ways hr hL hT (A p)).2.symm
    rw [cutoff_sum hp (fun i => ((T (A p) i : ℝ) + 2) / A p), ← sum_div, sum_add_distrib,
      sum_const, card_range, nsmul_eq_mul, hc, add_div, mul_div_cancel_left₀ _ hY.ne']
  have hthird : (∑ i ∈ range X, d / ((i : ℝ) + 1)) ≤ d * (1 + Real.log X) := by
    have he : (∑ i ∈ range X, d / ((i : ℝ) + 1)) = d * (harmonic X : ℝ) := by
      unfold harmonic
      push_cast
      simp only [div_eq_mul_inv, mul_sum]
    rw [he]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) hd.le
  have ht := sum_le_sum (s := range X)
    (fun i _ => compare_row hA hL hT (by omega : 0 < X) hb hp hd hlast i)
  rw [hrow, sum_add_distrib, sum_add_distrib, hsecond] at ht
  linarith

end Segments

section Weights

variable {X : ℕ} {s : ℕ → ℕ} {Z M : ℕ → ℝ} (hx : 0 < X)
  (hZ : ∀ j : ℕ, Z j = ∑ m ∈ Icc 1 X, Real.exp (-(j : ℝ) * s m))
  (hM : ∀ j : ℕ, M j = (∑ m ∈ Icc 1 X,
    (s m : ℝ) * Real.exp (-(j : ℝ) * s m)) / Z j)

include hZ

lemma weight_zero : Z 0 = X := by
  rw [hZ]
  simp [Nat.card_Icc]

include hx in
lemma weight_pos (j : ℕ) : 0 < Z j := by
  rw [hZ]
  exact sum_pos (fun _ _ => Real.exp_pos _) ⟨1, mem_Icc.mpr ⟨le_rfl, hx⟩⟩

lemma zeros_le_weight (j : ℕ) :
    (↑((Icc 1 X).filter (fun m => s m = 0)).card : ℝ) ≤ Z j := by
  rw [hZ, card_filter]
  push_cast
  apply sum_le_sum
  intro m _
  by_cases h : s m = 0
  · simp [h]
  · simp only [if_neg h]
    exact (Real.exp_pos _).le

include hM

lemma mean_zero :
    M 0 = (∑ m ∈ Icc 1 X, (s m : ℝ)) / X := by
  rw [hM, weight_zero hZ]
  simp

include hx

lemma mean_times_weight (j : ℕ) :
    M j * Z j = ∑ m ∈ Icc 1 X, (s m : ℝ) * Real.exp (-(j : ℝ) * s m) := by
  rw [hM, div_mul_cancel₀ _ (weight_pos hx hZ j).ne']

/-- The supporting line inequality for the log of the sum of weights,
proved by summing the elementary inequality u + 1 ≤ exp u. -/
lemma log_weight_tangent (i j : ℕ) :
    Real.log (Z j) ≤ Real.log (Z i) + ((i : ℝ) - j) * M j := by
  let d : ℝ := (i : ℝ) - j
  have ht : Z j ≤ Z i * Real.exp (d * M j) := by
    calc
      Z j = (d * M j + 1) * Z j - d * (M j * Z j) := by ring
      _ ≤ Z i * Real.exp (d * M j) := by
        rw [mean_times_weight hx hZ hM, hZ, hZ, mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
        apply sum_le_sum
        intro m _
        have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d * (M j - s m)))
          (Real.exp_pos (-(j : ℝ) * s m)).le
        rw [← Real.exp_add] at he ⊢
        have eqn : -(j : ℝ) * s m + d * (M j - s m) = -(i : ℝ) * s m + d * M j := by
          unfold d
          ring
        rw [eqn] at he
        linarith
  have h := Real.log_le_log (weight_pos hx hZ j) ht
  rw [Real.log_mul (weight_pos hx hZ i).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  exact h

lemma mean_dense_prefix {d C : ℝ} (hd : 0 < d) (hC : 0 < C)
    (h : M 0 ≤ C * (1 + M 1))
    (hdense : d * X ≤ (↑((Icc 1 X).filter (fun m => s m = 0)).card : ℝ)) :
    M 0 ≤ C * (1 - Real.log d) := by
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have hlog := Real.log_le_log (mul_pos hd hx') (hdense.trans (zeros_le_weight hZ 1))
  rw [Real.log_mul hd.ne' hx'.ne'] at hlog
  have ht := log_weight_tangent hx hZ hM 0 1
  rw [weight_zero hZ, Nat.cast_zero, Nat.cast_one] at ht
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)

lemma small_mean (j : ℕ) (hj : M j < 1 / 2) :
    Z j ≤ 2 * (↑((Icc 1 X).filter (fun m => s m = 0)).card : ℝ) := by
  have hw : Z j ≤ (↑((Icc 1 X).filter (fun m => s m = 0)).card : ℝ) + M j * Z j := by
    rw [mean_times_weight hx hZ hM, hZ, card_filter]
    push_cast
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro m _
    by_cases he : s m = 0
    · simp [he]
    · simp only [if_neg he, zero_add]
      exact le_mul_of_one_le_left (Real.exp_pos _).le
        (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr he))
  linarith [mul_lt_mul_of_pos_right hj (weight_pos hx hZ j)]


/-- The quantity log Z(j) - M(j)/(1-q) cannot decrease before the
weighted mean becomes small. Geometric decay forces this to happen. -/
lemma mean_loss {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ j : ℕ, 1 / 2 ≤ M j → M (j + 1) ≤ q * M j) :
    Real.log X - M 0 / (1 - q) ≤
      Real.log (2 * (↑((Icc 1 X).filter (fun m => s m = 0)).card : ℝ)) := by
  let z : ℝ := ((Icc 1 X).filter (fun m => s m = 0)).card
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  by_contra! hbad
  have hstep (j : ℕ) (hj : Real.log (2*z) < Real.log (Z j) - M j / (1-q)) :
      1 / 2 ≤ M j := by
    by_contra! hm
    have hpos : 0 ≤ M j := by
      rw [hM]
      exact div_nonneg (sum_nonneg (fun _ _ => by positivity)) (weight_pos hx hZ _).le
    have hlog : Real.log (Z j) ≤ Real.log (2*z) :=
      Real.log_le_log (weight_pos hx hZ _) (small_mean hx hZ hM j hm)
    linarith [div_nonneg hpos hq1.le]
  have hind (j : ℕ) :
      Real.log (2*z) < Real.log (Z j) - M j / (1-q) ∧ M j ≤ q^j * M 0 := by
    induction j with
    | zero => rw [weight_zero hZ, pow_zero, one_mul]; exact ⟨hbad, le_rfl⟩
    | succ j ih =>
      have hm := h j (hstep j ih.1)
      have ht := log_weight_tangent hx hZ hM (j+1) j
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at ht
      have he : M (j+1) / (1-q) ≤ M j / (1-q) - M j := by
        field_simp
        linarith
      constructor
      · linarith [ih.1]
      · rw [pow_succ', mul_assoc]
        exact hm.trans (mul_le_mul_of_nonneg_left ih.2 hq.1.le)
  have ht : Tendsto (fun j : ℕ => q^j * M 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).mul_const (M 0)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists
  exact (not_lt.mpr (hstep j (hind j).1)) ((hind j).2.trans_lt hj)

end Weights


/-- A logarithmic inequality with an arbitrarily small loss in its slope
gives the stated limit, after setting aside half the exponent. -/
lemma rate_of_log_bound {A : ℕ → ℕ} (hA : IsGoodFor A 1) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1)
    (h : ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
      (u - d) * Real.log (A k) ≤ u * Real.log (2 * ((k : ℝ) + 1)) + K)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ) ^ (1 + c)) atTop (𝓝 0) := by
  let v := 1 + c / 2
  have hv : 1 < v := by unfold v; linarith
  have hv0 := zero_lt_one.trans hv
  let w := u / v
  have hw : 0 < w := div_pos hu hv0
  have hw' : w < u := div_lt_self hu hv
  obtain ⟨K, hK⟩ := h (u - w) (sub_pos.mpr hw') (by linarith)
  let E := (u * Real.log 4 + K) / w
  have he : w * E = u * Real.log 4 + K := mul_div_cancel₀ _ hw.ne'
  have hwv : w * v = u := div_mul_cancel₀ _ hv0.ne'
  have ht : Tendsto (fun k : ℕ => Real.exp E * (k : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop).const_mul
        (Real.exp E)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := by linarith
  have hAp : 0 < (A k : ℝ) := by
    exact_mod_cast (show 0 < A k by have := term_bound hA k; omega)
  have hl := Real.log_le_log (by positivity : 0 < 2 * ((k : ℝ) + 1))
    (show 2 * ((k : ℝ) + 1) ≤ 4 * k by linarith)
  rw [Real.log_mul (by norm_num) hkp.ne'] at hl
  have hh := hK k hk
  rw [sub_sub_cancel] at hh
  have hAk : (A k : ℝ) ≤ Real.exp E * (k : ℝ)^v := by
    rw [← Real.log_le_log_iff hAp (by positivity),
      Real.log_mul (Real.exp_pos E).ne' (by positivity), Real.log_exp, Real.log_rpow hkp]
    apply le_of_mul_le_mul_left _ hw
    rw [mul_add, he, ← mul_assoc, hwv]
    linarith [mul_le_mul_of_nonneg_left hl hu.le]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)^(1+c)), mul_assoc,
    ← Real.rpow_add hkp, show -(c/2) + (1+c) = v by unfold v; ring]
  exact hAk


theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.parts.ii := by
  intro h1 h2 A hA c hc
  obtain ⟨C, hC, hbound⟩ := h1 A hA
  obtain ⟨q, hq, hcontract⟩ := h2 A hA
  let r := fun X m : ℕ =>
    ((((range X) ×ˢ (range X)).filter (fun p => p.1 < p.2)).filter
      (fun p => ∑ i ∈ Icc p.1 p.2, A i = m)).card
  have hr : ∀ X m, r X m = ((((range X) ×ˢ (range X)).filter (fun p => p.1 < p.2)).filter
      (fun p => ∑ i ∈ Icc p.1 p.2, A i = m)).card := fun _ _ => rfl
  let Z := fun X j : ℕ => ∑ m ∈ Icc 1 X, Real.exp (-(j : ℝ) * r X m)
  let M := fun X j : ℕ =>
    (∑ m ∈ Icc 1 X, (r X m : ℝ) * Real.exp (-(j : ℝ) * r X m)) / Z X j
  have hZ (X : ℕ) : ∀ j, Z X j = ∑ m ∈ Icc 1 X, Real.exp (-(j : ℝ) * r X m) := fun _ => rfl
  have hM (X : ℕ) : ∀ j, M X j =
      (∑ m ∈ Icc 1 X, (r X m : ℝ) * Real.exp (-(j : ℝ) * r X m)) / Z X j := fun _ => rfl
  let L := fun X i : ℕ => ((range X).filter (fun b =>
    i < b ∧ (∑ j ∈ Icc i b, A j) ∈ Icc 1 X)).card
  let T := fun X b : ℕ => ((range X).filter (fun i =>
    i < b ∧ (∑ j ∈ Icc i b, A j) ∈ Icc 1 X)).card
  have hq1 := sub_pos.mpr hq.2
  refine rate_of_log_bound hA hq1 (sub_le_self _ hq.1.le) ?_ c hc
  intro d hd hd'
  refine ⟨C * (1 - Real.log d) + 10 + d, ?_⟩
  intro k hk
  have hx : 2 ≤ A k := (show 2 ≤ k + 1 by omega).trans (term_bound hA k)
  have hx0 : 0 < A k := by omega
  obtain ⟨p, hp, hdp, hlast⟩ := last_dense hA hx0 hd'
  have hp0 : 0 < A p := by have := term_bound hA p; omega
  have hdense : d * A p ≤
      (↑((Icc 1 (A p)).filter (fun m => r (A p) m = 0)).card : ℝ) := by
    rw [zero_count hA hr]
    push_cast
    exact hdp
  have hy := mean_dense_prefix hp0 (hZ _) (hM _) hd hC (hbound _ hp0) hdense
  have he := compare_total hA hr (L := L) (T := T) (fun _ _ => rfl) (fun _ _ => rfl)
    hx hp hd hlast
  rw [← mean_zero (hZ _) (hM _), ← mean_zero (hZ _) (hM _)] at he
  have hl := mean_loss hx0 (hZ _) (hM _) hq (hcontract _ hx0)
  rw [zero_count hA hr, Nat.cast_add, Nat.cast_one] at hl
  have ht := mul_le_mul_of_nonneg_left hl hq1.le
  rw [mul_sub, mul_div_cancel₀ _ hq1.ne'] at ht
  linarith

end OMA.R_Erdos359_erdos_359_parts_ii_R3
