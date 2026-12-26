import FormalConjectures.ErdosProblems.«153»

-- Reduction Erdos153.erdos_153.R2 of Erdős Problem 153
-- Credit: @Ethant35

/-!
# Rank comparisons between translates of a Sidon set
Author: Ethan

For b < c in A, the endpoints a+b and a+c have a fixed distance c-b
as a varies in A. Their rank distance in A+A can change. Compare two
such ranks. Their ratio is at most the average gap on the shorter run
of ranks. This gives one test per starting sum, with freely overlapping
runs. A finite one-sided maximal inequality controls the total of the
squared tests, without any loss for overlapping windows.

H1 is a question about the ordering of the addition table under a
quadratic diameter bound. H2 is the finite one-sided maximal inequality.
The wide-diameter case is dealt with directly below.
-/

namespace OMA.R_Erdos153_erdos_153_R2


open Finset Filter
open scoped Pointwise

def H1 : Prop :=
  ∀ D K : ℕ, ∃ N : ℕ, ∀ (A : Finset ℕ) (h : A.Nonempty),
    N ≤ A.card → IsSidon (A : Set ℕ) → A.max' h - A.min' h ≤ D * A.card^2 →
    let S := A + A
    let R := fun x : ℕ => (S.filter (fun y => y < x)).card
    ∃ w : ℕ → ℝ, (K : ℝ) * S.card ≤ ∑ x ∈ S, (w x)^2 ∧
      ∀ x ∈ S, 0 ≤ w x ∧ (w x = 0 ∨
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
          x = a + b ∧ b < c ∧
          w x * (↑(R (a+c) - R (a+b)) : ℝ) ≤ (↑(R (d+c) - R (d+b)) : ℝ))

/-- Finite maximal estimate. For a proof strategy enlarge w to the maximum
M of all forward averages. For t ≥ 0 put F(n)=0 and recursively set
F(i)=max 0 (g(i)-t+F(i+1)). Then F(i)>0 iff M(i)>t. The recursion gives
F(i)-F(i+1) ≤ (g(i)-t) 1_{M(i)>t}. Summing and integrating in t gives
∑ M² ≤ 2 ∑ g M, after which Cauchy–Schwarz suffices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (g w : ℕ → ℝ),
    (∀ i < n, 0 ≤ g i) →
    (∀ i < n, 0 ≤ w i ∧ (w i = 0 ∨
      ∃ j, i < j ∧ j ≤ n ∧ w i * (↑(j-i : ℕ) : ℝ) ≤ ∑ k ∈ Ico i j, g k)) →
    ∑ i ∈ range n, (w i)^2 ≤ 4 * ∑ i ∈ range n, (g i)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/proofs/Erdos153.erdos_153.R1.H1.lean#L7-L18 (via LTS Wiki)
lemma exists_sidon (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ IsSidon (A : Set ℕ) := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp [IsSidon]⟩
  | succ n ih =>
    obtain ⟨A, hA, hS⟩ := ih
    rcases A.eq_empty_or_nonempty with rfl | hne
    · refine ⟨{0}, by simp at hA ⊢; omega, ?_⟩
      simp [IsSidon]
    · obtain ⟨m, hm, hS'⟩ := Finset.IsSidon.exists_insert hne hS
      refine ⟨A ∪ {m}, ?_, by rw [Finset.coe_union, Finset.coe_singleton]; exact hS'⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hm),
        Finset.card_singleton, hA]

lemma rank_at (S : Finset ℕ) (i : Fin S.card) :
    (S.filter (fun y => y < (S.orderIsoOfFin rfl i : ℕ))).card = i.val := by
  let f := S.orderIsoOfFin rfl
  have he : (S.filter (fun y => y < (f i : ℕ))) =
      (Iio i).image (fun j => (f j : ℕ)) := by
    ext x
    simp only [mem_filter, mem_image, mem_Iio]
    constructor
    · rintro ⟨hx, hxi⟩
      obtain ⟨j, hj⟩ := f.surjective ⟨x, hx⟩
      have hxj : (f j : ℕ) = x := congrArg Subtype.val hj
      exact ⟨j, f.lt_iff_lt.mp (show (f j : ℕ) < f i by rwa [hxj]), hxj⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(f j).property, f.strictMono hj⟩
  change (S.filter (fun y => y < (f i : ℕ))).card = i.val
  rw [he, card_image_of_injective _ (show Function.Injective (fun j => (f j : ℕ)) from
    Subtype.val_injective.comp f.injective), Fin.card_Iio]

lemma rank_dist (S : Finset ℕ) {u v : ℕ} :
    (S.filter (fun y => y < v)).card - (S.filter (fun y => y < u)).card ≤ v-u := by
  have hs : S.filter (fun y => y < v) ⊆ S.filter (fun y => y < u) ∪ Ico u v := by
    intro x hx
    obtain ⟨hx, hv⟩ := mem_filter.mp hx
    rcases lt_or_ge x u with hu | hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hu⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨hu, hv⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hh
  omega

lemma sorted_rank {S : Finset ℕ} {s : ℕ → ℕ}
    (hs : ∀ i : Fin S.card, s i.val = (S.orderIsoOfFin rfl i : ℕ))
    {x : ℕ} (hx : x ∈ S) :
    (S.filter (fun y => y < x)).card < S.card ∧
      s (S.filter (fun y => y < x)).card = x := by
  obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨x, hx⟩
  have hi' : (S.orderIsoOfFin rfl i : ℕ) = x := congrArg Subtype.val hi
  rw [← hi', rank_at, hs]
  exact ⟨i.isLt, rfl⟩

lemma sorted_strict {S : Finset ℕ} {s : ℕ → ℕ}
    (hs : ∀ i : Fin S.card, s i.val = (S.orderIsoOfFin rfl i : ℕ))
    {i j : ℕ} (h : i < j) (hj : j < S.card) : s i < s j := by
  rw [hs ⟨i, h.trans hj⟩, hs ⟨j, hj⟩]
  exact (S.orderIsoOfFin rfl).strictMono h


/-- Translating an interval between two sums cannot create more distinct
integer ranks than the common length of the interval. -/
lemma translated_average {A : Finset ℕ} {s : ℕ → ℕ}
    (hs : ∀ i : Fin (A+A).card, s i.val = ((A+A).orderIsoOfFin rfl i : ℕ))
    {a b c d i : ℕ} {w : ℝ} (ha : a ∈ A) (hc : c ∈ A)
    (hi : i < (A+A).card) (he : s i = a + b) (hbc : b < c)
    (hw : w * (↑(((A+A).filter (fun y => y < a+c)).card -
        ((A+A).filter (fun y => y < a+b)).card) : ℝ) ≤
      (↑(((A+A).filter (fun y => y < d+c)).card -
        ((A+A).filter (fun y => y < d+b)).card) : ℝ)) :
    ∃ j, i < j ∧ j ≤ (A+A).card - 1 ∧
      w * (↑(j-i : ℕ) : ℝ) ≤ ∑ k ∈ Ico i j, ((s (k+1) : ℝ) - s k) := by
  let S := A + A
  let j := (S.filter (fun y => y < a+c)).card
  have hmem : a+c ∈ S := mem_add.mpr ⟨a, ha, c, hc, rfl⟩
  obtain ⟨hj, hj'⟩ := sorted_rank hs hmem
  change j < (A+A).card at hj
  change s j = a+c at hj'
  have hij : i < j := by
    by_contra! h
    rcases h.lt_or_eq with hlt | rfl
    · have hrev := sorted_strict hs hlt hi
      omega
    · omega
  have hir : ((A+A).filter (fun y => y < a+b)).card = i := by
    rw [← he, hs ⟨i, hi⟩, rank_at]
  rw [hir] at hw
  refine ⟨j, hij, by omega, ?_⟩
  rw [sum_Ico_sub (fun k => (s k : ℝ)) hij.le, hj', he]
  refine hw.trans ?_
  have hd := rank_dist (A+A) (u := d+b) (v := d+c)
  rw [Nat.add_sub_add_left] at hd
  have hh : (↑(((A+A).filter (fun y => y < d+c)).card -
        ((A+A).filter (fun y => y < d+b)).card) : ℝ) ≤ (↑(c - b) : ℝ) := by
    exact_mod_cast hd
  rw [Nat.cast_sub hbc.le] at hh
  push_cast
  linarith

lemma rank_sum {S : Finset ℕ} {s : ℕ → ℕ}
    (hs : ∀ i : Fin S.card, s i.val = (S.orderIsoOfFin rfl i : ℕ)) (f : ℕ → ℝ) :
    ∑ x ∈ S, f x = ∑ i ∈ range S.card, f (s i) := by
  rw [← sum_coe_sort S f, ← Fin.sum_univ_eq_sum_range (fun i => f (s i)) S.card]
  symm
  exact Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ (fun i => congrArg f (hs i))

lemma rank_test {A : Finset ℕ} {s : ℕ → ℕ} (h2 : H2) (h : A.Nonempty)
    (hs : ∀ i : Fin (A+A).card, s i.val = ((A+A).orderIsoOfFin rfl i : ℕ))
    (w : ℕ → ℝ) (hw : ∀ x ∈ A+A, 0 ≤ w x ∧ (w x = 0 ∨
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        x = a+b ∧ b < c ∧
        w x * (↑(((A+A).filter (fun y => y < a+c)).card -
          ((A+A).filter (fun y => y < a+b)).card) : ℝ) ≤
        (↑(((A+A).filter (fun y => y < d+c)).card -
          ((A+A).filter (fun y => y < d+b)).card) : ℝ))) :
    ∑ x ∈ A+A, (w x)^2 ≤ 4 * ∑ k ∈ range ((A+A).card-1), ((s (k+1) : ℝ) - s k)^2 := by
  let n := (A+A).card - 1
  have hpos : 0 < (A+A).card := card_pos.mpr (h.add h)
  have hlen : (A+A).card = n + 1 := by unfold n; omega
  have hmem (i : ℕ) (hi : i < (A+A).card) : s i ∈ A+A := by
    rw [hs ⟨i, hi⟩]
    exact ((A+A).orderIsoOfFin rfl ⟨i,hi⟩).property
  have hw' (i : ℕ) (hi : i < (A+A).card) :
      0 ≤ w (s i) ∧ (w (s i) = 0 ∨
        ∃ j, i < j ∧ j ≤ n ∧ w (s i) * (↑(j-i : ℕ) : ℝ) ≤
          ∑ k ∈ Ico i j, ((s (k+1) : ℝ) - s k)) := by
    obtain ⟨h0, hw0⟩ := hw _ (hmem i hi)
    refine ⟨h0, ?_⟩
    rcases hw0 with he | ⟨a, ha, b, _, c, hc, d, _, he, hbc, hv⟩
    · exact Or.inl he
    · exact Or.inr (translated_average hs ha hc hi he hbc hv)
  have hlast : w (s n) = 0 := by
    rcases (hw' n (by omega)).2 with e | ⟨j,hj,hj',_⟩
    · exact e
    · omega
  rw [rank_sum hs (fun x => (w x)^2), hlen, sum_range_succ, hlast, zero_pow (by decide : 2 ≠ 0),
    add_zero, Nat.add_sub_cancel]
  apply h2 n (fun i => (s (i+1) : ℝ) - s i) (fun i => w (s i))
  · intro i hi
    have hlt := sorted_strict hs (Nat.lt_succ_self i) (by omega)
    exact sub_nonneg.mpr (by exact_mod_cast hlt.le)
  · exact fun i hi => hw' i (by omega)


lemma span_cost {A : Finset ℕ} {s : ℕ → ℕ} (h : A.Nonempty)
    (hs : ∀ i : Fin (A+A).card, s i.val = ((A+A).orderIsoOfFin rfl i : ℕ)) :
    (↑(A.max' h - A.min' h) : ℝ)^2 ≤ ((A+A).card : ℝ) *
      ∑ k ∈ range ((A+A).card-1), ((s (k+1) : ℝ) - s k)^2 := by
  let n := (A+A).card-1
  have hpos : 0 < (A+A).card := card_pos.mpr (h.add h)
  have hn : n < (A+A).card := by unfold n; omega
  have hm : A.min' h + A.min' h ∈ A+A :=
    mem_add.mpr ⟨_, min'_mem A h, _, min'_mem A h, rfl⟩
  have hM : A.max' h + A.max' h ∈ A+A :=
    mem_add.mpr ⟨_, max'_mem A h, _, max'_mem A h, rfl⟩
  obtain ⟨hi, hi'⟩ := sorted_rank hs hm
  obtain ⟨hj, hj'⟩ := sorted_rank hs hM
  have hleft : s 0 ≤ A.min' h + A.min' h := by
    rcases (Nat.zero_le (((A+A).filter (fun y => y < A.min' h + A.min' h)).card)).eq_or_lt with
      he | he
    · exact he ▸ hi'.le
    · exact (sorted_strict hs he hi).le.trans hi'.le
  have hright : A.max' h + A.max' h ≤ s n := by
    have hle : ((A+A).filter (fun y => y < A.max' h + A.max' h)).card ≤ n := by
      unfold n
      omega
    rcases hle.eq_or_lt with he | he
    · rw [← he, hj']
    · exact hj'.ge.trans (sorted_strict hs he hn).le
  have hdiff : A.max' h - A.min' h + s 0 ≤ s n := by
    have := min'_le A (A.max' h) (max'_mem A h)
    omega
  have hspan : (↑(A.max' h - A.min' h) : ℝ) ≤ (s n : ℝ) - s 0 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hdiff
  let g := fun k : ℕ => (s (k+1) : ℝ) - s k
  have hcs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  have hg : ∑ k ∈ range n, g k = (s n : ℝ) - s 0 :=
    sum_range_sub (fun i => (s i : ℝ)) n
  rw [hg] at hcs
  refine (pow_le_pow_left₀ (by positivity) hspan 2).trans (hcs.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by positivity)

lemma cost_as_range {S : Finset ℕ} {s : ℕ → ℕ}
    (hs : ∀ i : Fin S.card, s i.val = (S.orderIsoOfFin rfl i : ℕ)) :
    (∑ i : Set.Ico 1 S.card,
      (((S.orderIsoOfFin rfl ⟨i, i.2.2⟩ : ℕ) : ℝ) -
        ((S.orderIsoOfFin rfl ⟨i - 1, by have := i.2.2; omega⟩ : ℕ) : ℝ))^2) =
    ∑ k ∈ range (S.card-1), ((s (k+1) : ℝ) - s k)^2 := by
  let f := fun i : ℕ => ((s i : ℝ) - s (i-1))^2
  calc
    _ = ∑ i : Set.Ico 1 S.card, f i := by
      apply Fintype.sum_congr
      intro i
      simp only [f, ← hs]
    _ = ∑ i ∈ Ico 1 S.card, f i :=
      (sum_subtype (Ico 1 S.card) (fun i => mem_Ico) f).symm
    _ = _ := by
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro k _
      simp only [f, add_comm 1 k, Nat.add_sub_cancel]

lemma cost_lower (h1 : H1) (h2 : H2) (M : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset ℕ) (h : A.Nonempty),
      N ≤ A.card → IsSidon (A : Set ℕ) →
      (M : ℝ) * (A+A).card ≤
        ∑ i : Set.Ico 1 (A+A).card,
          ((((A+A).orderIsoOfFin rfl ⟨i, i.2.2⟩ : ℕ) : ℝ) -
            (((A+A).orderIsoOfFin rfl ⟨i-1, by have := i.2.2; omega⟩ : ℕ) : ℝ))^2 := by
  obtain ⟨N, hN⟩ := h1 (M+1) (4*M)
  refine ⟨N, ?_⟩
  intro A h hn hSid
  let s := fun i : ℕ => if hi : i < (A+A).card then
    ((A+A).orderIsoOfFin rfl ⟨i, hi⟩ : ℕ) else 0
  have hs : ∀ i : Fin (A+A).card, s i.val = ((A+A).orderIsoOfFin rfl i : ℕ) := by
    intro i
    simp [s]
  rw [cost_as_range hs]
  by_cases hd : A.max' h - A.min' h ≤ (M+1) * A.card^2
  · obtain ⟨w, hw, hw'⟩ := hN A h hn hSid hd
    have hle := hw.trans (rank_test h2 h hs w hw')
    push_cast at hle
    linarith
  · have hcard : (A+A).card ≤ A.card^2 := by simpa [sq] using (card_add_le (s := A) (t := A))
    have hpos : 0 < ((A+A).card : ℝ) := by exact_mod_cast card_pos.mpr (h.add h)
    have hsize : ((M : ℝ)+1) * (A+A).card ≤ (↑(A.max' h - A.min' h) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (M+1) hcard).trans (le_of_not_ge hd)
    apply le_of_mul_le_mul_left _ hpos
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hsize 2).trans (span_cost h hs))
    nlinarith [mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg ((A+A).card : ℝ)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg ((A+A).card : ℝ))]


theorem main : H1 → H2 → type_of% @Erdos153.erdos_153 := by
  intro h1 h2
  rw [tendsto_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := cost_lower h1 h2 M
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
  obtain ⟨B, hb, hB⟩ := exists_sidon n
  have : Nonempty {A : Finset ℕ | A.card = n ∧ IsSidon (A : Set ℕ)} :=
    ⟨⟨B, hb, hB⟩⟩
  refine hM.trans ?_
  unfold Erdos153.f
  apply le_ciInf
  rintro ⟨A, ha, hA⟩
  have h : A.Nonempty := card_pos.mp (by omega)
  have ht : (0 : ℝ) < (A+A).card := by exact_mod_cast card_pos.mpr (h.add h)
  exact (le_div_iff₀ ht).mpr (hN A h (ha.symm ▸ hn) hA)

end OMA.R_Erdos153_erdos_153_R2
