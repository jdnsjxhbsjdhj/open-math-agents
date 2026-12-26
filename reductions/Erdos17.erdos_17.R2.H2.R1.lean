import OMAReductions.R_Erdos17_erdos_17_R2

namespace OMA.R_Erdos17_erdos_17_R2_H2_R1

/-- A second moment criterion for eliminating half of a finite set. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ),
    0 < ∑ i ∈ s, f i ^ 2 →
    s.card * (∑ i ∈ s, f i ^ 2) ≤ 2 * (∑ i ∈ s, f i) ^ 2 →
    2 * (s.filter fun i => f i = 0).card ≤ s.card

lemma half_from_moments : H1 := by
  intro s f hp hm
  let t := s.filter fun i => ¬ f i = 0
  have he : ∑ i ∈ t, f i = ∑ i ∈ s, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hs : (∑ i ∈ s, f i) ^ 2 ≤ t.card * (∑ i ∈ s, f i ^ 2) := by
    rw [← he]
    refine le_trans (sq_sum_le_card_mul_sum_sq (s := t) (f := f)) ?_
    simp only [Nat.cast_id]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have ht : s.card ≤ 2 * t.card := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact hm.trans (Nat.mul_le_mul_left 2 hs)
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun i => f i = 0)
  unfold t at ht
  omega

/-- On the differences missed so far, the next batch has positive
second moment and variance at most the square of its mean.
No estimate is needed once at most k differences remain. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let m := Nat.log2 (k ^ 4) + 1
    let hits := fun (j i : ℕ) =>
      ((Finset.Ioc (j * m ^ 2) ((j + 1) * m ^ 2)).filter
        fun r => r.Prime ∧ (2 * i + r).Prime).card
    let remaining : ℕ → Finset ℕ := Nat.rec
      ((Finset.range (k ^ 4 + 1)).filter fun i => k ^ 4 ≤ 2 * i + k ^ 2)
      (fun j s => s.filter fun i => hits j i = 0)
    ∀ j < m, k < (remaining j).card →
    0 < (∑ i ∈ remaining j, hits j i ^ 2) ∧
    (remaining j).card * (∑ i ∈ remaining j, hits j i ^ 2) ≤
      2 * (∑ i ∈ remaining j, hits j i) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R2.H2 := by
  rintro half ⟨K, hK⟩
  refine ⟨K + 1, ?_⟩
  intro k hk
  let m := Nat.log2 (k ^ 4) + 1
  let hits := fun (j i : ℕ) =>
    ((Finset.Ioc (j * m ^ 2) ((j + 1) * m ^ 2)).filter
      fun r => r.Prime ∧ (2 * i + r).Prime).card
  let remaining : ℕ → Finset ℕ := Nat.rec
    ((Finset.range (k ^ 4 + 1)).filter fun i => k ^ 4 ≤ 2 * i + k ^ 2)
    (fun j s => s.filter fun i => hits j i = 0)
  have bound (j : ℕ) (hj : j ≤ m) (hb : k < (remaining j).card) :
      2 ^ j * (remaining j).card ≤ k ^ 4 + 1 := by
    induction j with
    | zero =>
      simp only [pow_zero, one_mul]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    | succ j ih =>
      have sub : (remaining (j+1)).card ≤ (remaining j).card :=
        Finset.card_filter_le _ _
      have prev := hb.trans_le sub
      obtain ⟨hp, hm⟩ := hK k (by omega) j hj prev
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (half _ _ hp hm)).trans (ih (by omega) prev)
  have small : (remaining (m)).card ≤ k := by
    by_contra! h
    have b := bound _ le_rfl h
    have a : k ^ 4 < 2 ^ m := Nat.lt_log2_self
    have c := Nat.mul_le_mul_left (2 ^ m)
      (show 2 ≤ (remaining (m)).card by omega)
    omega
  refine ⟨(remaining (m)).image (fun i => (2 * i) / k ^ 2),
    Finset.card_image_le.trans small, ?_⟩
  intro i hi hlo hne
  by_contra h
  apply hne
  apply Finset.mem_image_of_mem
  suffices ∀ j ≤ m, i ∈ remaining j from this _ le_rfl
  intro j hj
  induction j with
  | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo⟩
  | succ j ih =>
    refine Finset.mem_filter.mpr ⟨ih (by omega), ?_⟩
    unfold hits
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hrange, hp, hpair⟩ := Finset.mem_filter.mp hr
    apply h
    refine ⟨r, hp, hpair, ?_⟩
    change r ≤ m ^ 3
    exact (Finset.mem_Ioc.mp hrange).2.trans
      ((Nat.mul_le_mul_right _ hj).trans_eq (by ring))

end OMA.R_Erdos17_erdos_17_R2_H2_R1
