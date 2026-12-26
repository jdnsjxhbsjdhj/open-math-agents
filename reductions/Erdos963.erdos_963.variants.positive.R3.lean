import FormalConjectures.ErdosProblems.«963»

-- Reduction Erdos963.erdos_963.variants.positive.R3 of Erdős Problem 963 — positive
-- Credit: @lee-pedri
-- Proves the exact positive signed-sum bound 2 * |A| + 1 <= 3 ^ |B| for a maximum-cardinality
-- dissociated subset B of A, settling all dimensions k <= 3 (and every set with |A| <= 31),
-- and reduces the remaining open dimensions k >= 4 into three orthogonal regimes:
--   H1: small dimensions 4 <= k <= 6
--   H2: intermediate finite dimensions 7 <= k <= 19
--   H3: large / asymptotic dimensions k >= 20

namespace OMA.R_Erdos963_erdos_963_variants_positive_R3

open Finset

/-- Small dimensions (4 <= k <= 6): every finite set of positive reals with no dissociated
subset of size greater than k has strictly fewer than 2^(k + 1) elements. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 6 →
    ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) →
      (∀ D ⊆ A, AddDissociated (D : Set ℝ) → D.card ≤ k) →
      A.card < 2 ^ (k + 1)

/-- Intermediate finite dimensions (7 <= k <= 19): every finite set of positive reals with no
dissociated subset of size greater than k has strictly fewer than 2^(k + 1) elements. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 19 →
    ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) →
      (∀ D ⊆ A, AddDissociated (D : Set ℝ) → D.card ≤ k) →
      A.card < 2 ^ (k + 1)

/-- Large / asymptotic dimensions (k >= 20): every finite set of positive reals with no
dissociated subset of size greater than k has strictly fewer than 2^(k + 1) elements. -/
def H3 : Prop :=
  ∀ k : ℕ, 20 ≤ k →
    ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) →
      (∀ D ⊆ A, AddDissociated (D : Set ℝ) → D.card ≤ k) →
      A.card < 2 ^ (k + 1)

/-- For any maximal dissociated subset B of a finite set A of positive reals, every element of A
is a strictly positive signed sum of B, and sign symmetry yields 2 * |A| + 1 <= 3 ^ |B|. -/
lemma two_mul_card_add_one_le_three_pow {A B : Finset ℝ}
    (hpos : ∀ a ∈ A, 0 < a) (hBA : B ⊆ A) (hdiss : AddDissociated (B : Set ℝ))
    (hmax : ∀ D ⊆ A, AddDissociated (D : Set ℝ) → D.card ≤ B.card) :
    2 * A.card + 1 ≤ 3 ^ B.card := by
  classical
  let T : Finset (B → ℝ) := Fintype.piFinset fun _ : B => ({-1, 0, 1} : Finset ℝ)
  have hTcard : T.card = 3 ^ B.card := by
    rw [Fintype.card_piFinset, prod_const]
    have h3 : ({-1, 0, 1} : Finset ℝ).card = 3 := by norm_num
    simp [h3]
  let Spos : Finset (B → ℝ) := T.filter fun ε => 0 < ∑ b : B, ε b * (b : ℝ)
  let Sneg : Finset (B → ℝ) := T.filter fun ε => ∑ b : B, ε b * (b : ℝ) < 0
  have hzero_mem : (fun _ : B => (0 : ℝ)) ∈ T := Fintype.mem_piFinset.2 fun _ => by simp
  have hdisj : Disjoint Spos Sneg := disjoint_filter.2 fun _ _ h1 h2 => by linarith
  have hnot_pos : (fun _ : B => (0 : ℝ)) ∉ Spos := fun h => by
    have := (mem_filter.1 h).2
    simp at this
  have hnot_neg : (fun _ : B => (0 : ℝ)) ∉ Sneg := fun h => by
    have := (mem_filter.1 h).2
    simp at this
  have hsubT : insert (fun _ : B => (0 : ℝ)) (Spos ∪ Sneg) ⊆ T :=
    insert_subset hzero_mem (union_subset (filter_subset _ _) (filter_subset _ _))
  have hneg_card : Spos.card ≤ Sneg.card := by
    refine card_le_card_of_injOn (fun ε b => -ε b) (fun ε hε => ?_) (fun ε₁ _ ε₂ _ h => ?_)
    · obtain ⟨hεT, hε0⟩ := mem_filter.1 (mem_coe.1 hε)
      refine mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun b => ?_, ?_⟩)
      · rcases mem_insert.1 (Fintype.mem_piFinset.1 hεT b) with h | h
        · simp [h]
        · rcases mem_insert.1 h with h | h
          · simp [h]
          · simp [mem_singleton.1 h]
      · have hsum_neg : (∑ b : B, -ε b * (b : ℝ)) = -(∑ b : B, ε b * (b : ℝ)) := by
          simp [neg_mul, sum_neg_distrib]
        linarith
    · funext b
      exact neg_inj.1 (congrFun h b)
  have hsum_le : 1 + (Spos.card + Sneg.card) ≤ T.card := by
    have hnot_u : (fun _ : B => (0 : ℝ)) ∉ Spos ∪ Sneg :=
      mem_union.not.2 (not_or.2 ⟨hnot_pos, hnot_neg⟩)
    calc 1 + (Spos.card + Sneg.card)
        = (insert (fun _ : B => (0 : ℝ)) (Spos ∪ Sneg)).card := by
            rw [card_insert_of_notMem hnot_u, card_union_of_disjoint hdisj, add_comm 1]
      _ ≤ T.card := card_le_card hsubT
  have hA_sub : A ⊆ Spos.image (fun ε => ∑ b : B, ε b * (b : ℝ)) := by
    intro a ha
    have hapos : 0 < a := hpos a ha
    have hex : ∃ ε ∈ T, ∑ b : B, ε b * (b : ℝ) = a := by
      by_cases haB : a ∈ B
      · refine ⟨fun b => if (b : ℝ) = a then 1 else 0, Fintype.mem_piFinset.2 fun b => ?_, ?_⟩
        · split_ifs <;> simp
        · simp only [ite_mul, one_mul, zero_mul]
          rw [sum_coe_sort B (fun x => if x = a then x else 0), sum_ite_eq', if_pos haB]
      · have hnd : ¬ AddDissociated ((insert a B : Finset ℝ) : Set ℝ) := by
          intro h
          have hle := hmax (insert a B) (insert_subset ha hBA) h
          rw [card_insert_of_notMem haB] at hle
          omega
        obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
        rw [coe_subset] at ht hu
        have hdiff : ∀ {x y : Finset ℝ}, x ⊆ insert a B → y ⊆ insert a B →
            Disjoint x y → ∑ z ∈ x, z = ∑ z ∈ y, z → a ∈ x →
            ∃ ε ∈ T, ∑ b : B, ε b * (b : ℝ) = a := by
          intro x y hx hy hxy hxy_sum hax
          have hx' : x.erase a ⊆ B := subset_insert_iff.1 hx
          have hy' : y ⊆ B := (subset_insert_iff_of_notMem (disjoint_left.1 hxy hax)).1 hy
          refine ⟨fun b => (if (b : ℝ) ∈ y then 1 else 0) - (if (b : ℝ) ∈ x.erase a then 1 else 0),
            Fintype.mem_piFinset.2 fun b => by split_ifs <;> simp, ?_⟩
          simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
          rw [sum_coe_sort B (fun z => if z ∈ y then z else 0),
              sum_coe_sort B (fun z => if z ∈ x.erase a then z else 0),
              sum_ite_mem, sum_ite_mem, inter_eq_right.2 hy', inter_eq_right.2 hx',
              ← hxy_sum, ← add_sum_erase x _ hax, add_sub_cancel_right]
        by_cases hat : a ∈ t
        · exact hdiff ht hu htu hsum hat
        · by_cases hau : a ∈ u
          · exact hdiff hu ht htu.symm hsum.symm hau
          · have htB := (subset_insert_iff_of_notMem hat).1 ht
            have huB := (subset_insert_iff_of_notMem hau).1 hu
            exact absurd (hdiss (coe_subset.2 htB) (coe_subset.2 huB) hsum) hne
    obtain ⟨ε, hεT, hεa⟩ := hex
    exact mem_image.2 ⟨ε, mem_filter.2 ⟨hεT, hεa.symm ▸ hapos⟩, hεa⟩
  have hA_le : A.card ≤ Spos.card := (card_le_card hA_sub).trans card_image_le
  omega

/-- For k <= 3, the bound 2 * |A| + 1 <= 3 ^ k already implies |A| < 2 ^ (k + 1). -/
lemma card_lt_two_pow_of_le_three {k m : ℕ} (hk : k ≤ 3) (hm : 2 * m + 1 ≤ 3 ^ k) :
    m < 2 ^ (k + 1) := by
  interval_cases k <;> omega

theorem main : H1 → H2 → H3 → type_of% @Erdos963.erdos_963.variants.positive := by
  intro h1 h2 h3 A hpos
  classical
  let S : Finset (Finset ℝ) := A.powerset.filter fun B => AddDissociated (B : Set ℝ)
  have hSne : S.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset A, by simp⟩⟩
  obtain ⟨B, hBS, hBmax⟩ := exists_max_image S Finset.card hSne
  obtain ⟨hBpow, hBdiss⟩ := mem_filter.1 hBS
  have hBA : B ⊆ A := mem_powerset.1 hBpow
  have hmax : ∀ D ⊆ A, AddDissociated (D : Set ℝ) → D.card ≤ B.card := fun D hDA hDd =>
    hBmax D (mem_filter.2 ⟨mem_powerset.2 hDA, hDd⟩)
  refine ⟨B, hBA, ?_, hBdiss⟩
  have hcard_lt : A.card < 2 ^ (B.card + 1) := by
    by_cases hk3 : B.card ≤ 3
    · exact card_lt_two_pow_of_le_three hk3
        (two_mul_card_add_one_le_three_pow hpos hBA hBdiss hmax)
    · by_cases hk6 : B.card ≤ 6
      · exact h1 B.card (by omega) hk6 A hpos hmax
      · by_cases hk19 : B.card ≤ 19
        · exact h2 B.card (by omega) hk19 A hpos hmax
        · exact h3 B.card (by omega) A hpos hmax
  by_cases hA0 : A.card = 0
  · simp [hA0]
  · have hlt : Nat.log 2 A.card < B.card + 1 := Nat.log_lt_of_lt_pow hA0 hcard_lt
    omega

end OMA.R_Erdos963_erdos_963_variants_positive_R3
