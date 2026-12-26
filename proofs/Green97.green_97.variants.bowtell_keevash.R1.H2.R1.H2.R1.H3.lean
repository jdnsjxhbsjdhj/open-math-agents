import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Use the Bernoulli moments and the expected number of ordered conflicting pairs
to retain half the mass. Group the retained samples by isolated matching size.
Bound each fiber by the number of choices for its discarded edges.
-/

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H3
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private def wt (p : ℝ) (E S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

private lemma wt_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (E S : Finset α) :
    0 ≤ wt p E S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

private lemma split_insert (p : ℝ) (E : Finset α) {a : α} (ha : a ∉ E)
    (f : Finset α → ℝ) :
    ∑ S ∈ (insert a E).powerset, wt p (insert a E) S * f S =
      (1 - p) * (∑ S ∈ E.powerset, wt p E S * f S) +
      p * (∑ S ∈ E.powerset, wt p E S * f (insert a S)) := by
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hcard := card_le_card (mem_powerset.mp hS)
    rw [wt, wt, card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have haS : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
    rw [wt, wt, card_insert_of_notMem ha, card_insert_of_notMem haS,
      Nat.succ_sub_succ_eq_sub, pow_succ]
    ring

private lemma wt_total (p : ℝ) (E : Finset α) :
    ∑ S ∈ E.powerset, wt p E S = 1 := by
  induction E using Finset.induction_on with
  | empty => simp [wt]
  | insert a E ha ih =>
    simpa [ih] using split_insert p E ha (fun _ ↦ 1)

private lemma wt_contains (p : ℝ) (E T : Finset α) (hT : T ⊆ E) :
    ∑ S ∈ E.powerset, wt p E S * (if T ⊆ S then 1 else 0) = p ^ T.card := by
  induction E using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := subset_empty.mp hT
    subst T
    simp [wt]
  | insert a E ha ih =>
    rw [split_insert p E ha]
    by_cases haT : a ∈ T
    · have hzero : (∑ S ∈ E.powerset, wt p E S * (if T ⊆ S then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have : ¬ T ⊆ S := fun h ↦ ha (mem_powerset.mp hS (h haT))
        simp [this]
      have hErase : T.erase a ⊆ E := by
        intro b hb
        have hb' := mem_erase.mp hb
        exact (mem_insert.mp (hT hb'.2)).resolve_left hb'.1
      have hterm : (∑ S ∈ E.powerset, wt p E S * (if T ⊆ insert a S then 1 else 0)) =
          ∑ S ∈ E.powerset, wt p E S * (if T.erase a ⊆ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hiff : T ⊆ insert a S ↔ T.erase a ⊆ S := by
          constructor
          · intro h b hb
            have hb' := mem_erase.mp hb
            exact (mem_insert.mp (h hb'.2)).resolve_left hb'.1
          · intro h b hb
            by_cases hba : b = a
            · simp [hba]
            · exact mem_insert_of_mem (h (mem_erase.mpr ⟨hba, hb⟩))
        by_cases h : T ⊆ insert a S
        · simp only [if_pos h, if_pos (hiff.mp h)]
        · simp only [if_neg h, if_neg (fun hh ↦ h (hiff.mpr hh))]
      rw [hzero, hterm, ih _ hErase, mul_zero, zero_add, ← pow_succ']
      congr 1
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, haT⟩
      rw [card_erase_of_mem haT]
      omega
    · have hTE : T ⊆ E := by
        intro b hb
        exact (mem_insert.mp (hT hb)).resolve_left (fun h ↦ haT (h ▸ hb))
      have hterm : (∑ S ∈ E.powerset, wt p E S * (if T ⊆ insert a S then 1 else 0)) =
          ∑ S ∈ E.powerset, wt p E S * (if T ⊆ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hiff : T ⊆ insert a S ↔ T ⊆ S := by
          constructor
          · intro h b hb
            exact (mem_insert.mp (h hb)).resolve_left (fun hba ↦ haT (hba ▸ hb))
          · exact fun h ↦ h.trans (subset_insert _ _)
        by_cases h : T ⊆ insert a S
        · simp only [if_pos h, if_pos (hiff.mp h)]
        · simp only [if_neg h, if_neg (fun hh ↦ h (hiff.mpr hh))]
      rw [hterm, ih _ hTE]
      ring

private lemma wt_moments (p : ℝ) (E : Finset α) :
    (∑ S ∈ E.powerset, wt p E S * ((S.card : ℝ) - p * E.card)) = 0 ∧
    (∑ S ∈ E.powerset, wt p E S * ((S.card : ℝ) - p * E.card) ^ 2) =
      p * (1 - p) * E.card := by
  induction E using Finset.induction_on with
  | empty => simp [wt]
  | insert a E ha ih =>
    have hshift (b : ℝ) :
        (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + b)) = b := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ih.1, wt_total, one_mul,
        zero_add]
    have hshiftSq (b : ℝ) :
        (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + b) ^ 2) =
          p * (1 - p) * E.card + b ^ 2 := by
      calc
        _ = ∑ S ∈ E.powerset, (wt p E S * ((S.card : ℝ) - p * E.card)^2 +
            wt p E S * ((S.card : ℝ) - p * E.card) * (2*b) + wt p E S * b^2) := by
          apply sum_congr rfl
          intro S _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, ih.1, ih.2, wt_total]
          ring
    have hcard0 (S : Finset α) :
        (S.card : ℝ) - p * (insert a E).card = ((S.card : ℝ) - p * E.card) + (-p) := by
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    have hcard1 (S : Finset α) (hS : S ∈ E.powerset) :
        ((insert a S).card : ℝ) - p * (insert a E).card =
          ((S.card : ℝ) - p * E.card) + (1-p) := by
      rw [card_insert_of_notMem (fun h ↦ ha (mem_powerset.mp hS h)),
        card_insert_of_notMem ha, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    have hconvert (j : ℕ) :
        (∑ S ∈ (insert a E).powerset, wt p (insert a E) S *
          ((S.card : ℝ) - p * (insert a E).card)^j) =
          (1-p) * (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + (-p))^j) +
          p * (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + (1-p))^j) := by
      rw [split_insert p E ha]
      congr 1
      · congr 1
        exact sum_congr rfl fun S _ ↦ by rw [hcard0 S]
      · congr 1
        exact sum_congr rfl fun S hS ↦ by rw [hcard1 S hS]
    constructor
    · simpa only [pow_one, hshift, show (1-p)*(-p)+p*(1-p) = 0 by ring] using hconvert 1
    · rw [hconvert, hshiftSq, hshiftSq, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring


private def isolated (adj : α → α → Prop) [DecidableRel adj] (S : Finset α) : Finset α :=
  S.filter fun x ↦ ∀ y ∈ S, y ≠ x → ¬ adj x y

private lemma loss_le_pairs (adj : α → α → Prop) [DecidableRel adj]
    (S E : Finset α) (hSE : S ⊆ E) :
    ((S.card - (isolated adj S).card : ℕ) : ℝ) ≤
      ∑ x ∈ E, ∑ y ∈ (E.erase x).filter (adj x),
        (if ({x, y} : Finset α) ⊆ S then 1 else 0) := by
  let bad := S.filter fun x ↦ ¬ ∀ y ∈ S, y ≠ x → ¬ adj x y
  let pairs := fun x ↦ ∑ y ∈ (E.erase x).filter (adj x),
    (if ({x, y} : Finset α) ⊆ S then (1 : ℝ) else 0)
  have hiso : isolated adj S ⊆ S := by
    intro x hx
    simp only [isolated, mem_filter] at hx
    exact hx.1
  have hbad : S \ isolated adj S = bad := by
    ext x
    simp only [bad, mem_sdiff, isolated, mem_filter]
    tauto
  calc
    _ = (bad.card : ℝ) := by rw [← card_sdiff_of_subset hiso, hbad]
    _ = ∑ x ∈ bad, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ bad, pairs x := by
      apply sum_le_sum
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxBad := (mem_filter.mp hx).2
      push Not at hxBad
      obtain ⟨y, hy, hyx, hadj⟩ := hxBad
      have hyF : y ∈ (E.erase x).filter (adj x) := mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hSE hy⟩, hadj⟩
      have hyS : ({x,y} : Finset α) ⊆ S := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hxS
        · simpa only [mem_singleton.mp hz] using hy
      simpa only [pairs, if_pos hyS] using
        (single_le_sum (f := fun y ↦ if ({x,y} : Finset α) ⊆ S then (1 : ℝ) else 0)
          (fun y _ ↦ by split <;> norm_num) hyF)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hSE)
      fun x _ _ ↦ sum_nonneg fun y _ ↦ by split <;> norm_num

private lemma mean_loss_le {p B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (adj : α → α → Prop) [DecidableRel adj] (E : Finset α)
    (hB : ∀ x ∈ E, (((E.erase x).filter (adj x)).card : ℝ) ≤ B) :
    ∑ S ∈ E.powerset, wt p E S * ((S.card - (isolated adj S).card : ℕ) : ℝ) ≤
      E.card * B * p^2 := by
  calc
    _ ≤ ∑ S ∈ E.powerset, wt p E S *
        (∑ x ∈ E, ∑ y ∈ (E.erase x).filter (adj x),
          (if ({x,y} : Finset α) ⊆ S then 1 else 0)) :=
      sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
        (loss_le_pairs adj S E (mem_powerset.mp hS)) (wt_nn hp hp' E S)
    _ = ∑ x ∈ E, ∑ y ∈ (E.erase x).filter (adj x), p^2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro y hy
      have hy' := mem_erase.mp (mem_filter.mp hy).1
      have hxy : ({x,y} : Finset α) ⊆ E := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · exact mem_singleton.mp hz ▸ hy'.2
      rw [wt_contains p E _ hxy, card_insert_of_notMem, card_singleton]
      simpa using hy'.1.symm
    _ ≤ ∑ x ∈ E, B * p^2 := by
      apply sum_le_sum
      intro x hx
      simpa using mul_le_mul_of_nonneg_right (hB x hx) (sq_nonneg p)
    _ = _ := by simp; ring

private lemma filtered_mass_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E : Finset α) (f : Finset α → ℝ) (hf : ∀ S, 0 ≤ f S) {a b : ℝ}
    (ha : 0 < a) (hb : (∑ S ∈ E.powerset, wt p E S * f S) ≤ a*b) :
    (∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S) ≤ b := by
  apply le_of_mul_le_mul_left _ ha
  calc
    a * (∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S) =
        ∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S * a := by rw [mul_comm, sum_mul]
    _ ≤ ∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S * f S :=
      sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (mem_filter.mp hS).2.le (wt_nn hp hp' E S)
    _ ≤ ∑ S ∈ E.powerset, wt p E S * f S :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ ↦ mul_nonneg (wt_nn hp hp' E S) (hf S)
    _ ≤ _ := hb

private lemma trim_good {a b : ℝ}
    (E G : Finset (Finset α))
    (hGE : G ⊆ E)
    (f g : Finset α → ℝ) (w : Finset α → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hG : (3/4 : ℝ) ≤ ∑ S ∈ G, w S)
    (hf : (∑ S ∈ E.filter (fun S ↦ a < f S), w S) ≤ 1/8)
    (hg : (∑ S ∈ E.filter (fun S ↦ b < g S), w S) ≤ 1/8) :
    (1/2 : ℝ) ≤ ∑ S ∈ G.filter (fun S ↦ f S ≤ a ∧ g S ≤ b), w S := by
  have hsplit := sum_filter_add_sum_filter_not G (fun S ↦ f S ≤ a ∧ g S ≤ b) w
  have hsub : G.filter (fun S ↦ ¬ (f S ≤ a ∧ g S ≤ b)) ⊆
      E.filter (fun S ↦ a < f S) ∪ E.filter (fun S ↦ b < g S) := by
    intro S hS
    have hSE := hGE (mem_filter.mp hS).1
    have hb := (mem_filter.mp hS).2
    simp only [mem_union, mem_filter, hSE, true_and]
    push Not at hb
    by_cases h : a < f S
    · exact Or.inl h
    · exact Or.inr (hb (le_of_not_gt h))
  have hbad := sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ ↦ hw S)
  have hu := sum_union_inter (s₁ := E.filter (fun S ↦ a < f S))
    (s₂ := E.filter (fun S ↦ b < g S)) (f := w)
  have hi : 0 ≤ ∑ S ∈ E.filter (fun S ↦ a < f S) ∩ E.filter (fun S ↦ b < g S), w S :=
    sum_nonneg fun S _ ↦ hw S
  linarith only [hsplit, hbad, hu, hi, hG, hf, hg]


omit [DecidableEq α] in
private lemma wt_le_exp {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (E S : Finset α) {r : ℕ} (hr : r ≤ S.card) (hSE : S ⊆ E) :
    wt p E S ≤ p^r * Real.exp (-(p * E.card - p * r)) := by
  have hcard := card_le_card hSE
  have hpow : p ^ (S.card - r) ≤ (1-p) ^ (S.card - r) :=
    pow_le_pow_left₀ hp (by linarith) _
  calc
    wt p E S = p^r * (p^(S.card-r) * (1-p)^(E.card-S.card)) := by
      rw [wt, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    _ ≤ p^r * ((1-p)^(S.card-r) * (1-p)^(E.card-S.card)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith only [hp']) _))
        (pow_nonneg hp _)
    _ = p^r * (1-p)^(E.card-r) := by
      rw [← pow_add, show S.card-r+(E.card-S.card) = E.card-r by omega]
    _ ≤ p^r * Real.exp (-(p * E.card - p * r)) := by
      have hexp : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
      have hre : ((E.card-r : ℕ) : ℝ) * (-p) = -(p * E.card - p * r) := by
        rw [Nat.cast_sub (hr.trans hcard)]
        ring
      rw [← hre, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hexp _) (pow_nonneg hp _)

private lemma small_sets_card (E : Finset α) {t n : ℕ} (ht : t < n)
    (hE : E.card ≤ n^2) :
    (E.powerset.filter fun S ↦ S.card ≤ t).card ≤ n * n^(2*t) := by
  have hn : 1 ≤ n := by omega
  have heq : E.powerset.filter (fun S ↦ S.card ≤ t) =
      (range (t+1)).biUnion (fun k ↦ E.powersetCard k) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro h
      exact ⟨S.card, by omega, h.1, rfl⟩
    · rintro ⟨k, hk, hSE, rfl⟩
      exact ⟨hSE, by omega⟩
  rw [heq]
  calc
    _ ≤ ∑ k ∈ range (t+1), (E.powersetCard k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (t+1), n^(2*t) := by
      apply sum_le_sum
      intro k hk
      rw [card_powersetCard, pow_mul]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right (by positivity) (by
          have := mem_range.mp hk
          omega)))
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)

private lemma extract_images {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (E : Finset α) (K : Finset (Finset α)) (imageOf : Finset α → Finset α)
    {n t : ℕ} (ht : t < n) (hE : E.card ≤ n^2)
    (hK : K ⊆ E.powerset) (hmass : (1/2 : ℝ) ≤ ∑ S ∈ K, wt p E S)
    (hsub : ∀ S ∈ K, imageOf S ⊆ S)
    (hsize : ∀ S ∈ K, 1 ≤ (imageOf S).card ∧ (imageOf S).card ≤ n)
    (hloss : ∀ S ∈ K, S.card - (imageOf S).card ≤ t) :
    ∃ r : ℕ, ∃ F : Finset (Finset α),
      0 < F.card ∧ (∀ M ∈ F, ∃ S ∈ K, imageOf S = M) ∧
      (∀ M ∈ F, M.card = r) ∧
      -(r : ℝ) * Real.log p + p * E.card - p * r -
        (2*(t : ℝ)+2) * Real.log (n : ℝ) - 1 ≤ Real.log (F.card : ℝ) := by
  have hn : 0 < n := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let sizeOf := fun S : Finset α ↦ (imageOf S).card
  let sizes := Icc 1 n
  let mass := fun r ↦ ∑ S ∈ K.filter (fun S ↦ sizeOf S = r), wt p E S
  have hmap : (K : Set (Finset α)).MapsTo sizeOf sizes := by
    intro S hS
    exact mem_Icc.mpr (hsize S hS)
  have htotal : ∑ r ∈ sizes, mass r = ∑ S ∈ K, wt p E S :=
    sum_fiberwise_of_maps_to hmap _
  have havg : (∑ _r ∈ sizes, (1 / (2*(n : ℝ)))) ≤ ∑ r ∈ sizes, mass r := by
    rw [htotal]
    simpa only [sizes, Nat.card_Icc, Nat.add_sub_cancel, sum_const, nsmul_eq_mul,
      show (n : ℝ) * (1 / (2*(n : ℝ))) = 1/2 by field_simp] using hmass
  have hsizes : sizes.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨r, hr, hrmass⟩ := exists_le_of_sum_le hsizes havg
  let L := K.filter fun S ↦ sizeOf S = r
  let F := L.image imageOf
  have hLm : (1 / (2*(n : ℝ))) ≤ ∑ S ∈ L, wt p E S := hrmass
  have hLne : L.Nonempty := by
    by_contra h
    have h₀ := not_nonempty_iff_eq_empty.mp h
    rw [h₀, sum_empty] at hLm
    exact (not_le_of_gt (by positivity)) hLm
  have hFpos : 0 < F.card := card_pos.mpr (hLne.image _)
  refine ⟨r, F, hFpos, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨S, hS, hSM⟩ := mem_image.mp hM
    exact ⟨S, (mem_filter.mp hS).1, hSM⟩
  · intro M hM
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hM
    exact (mem_filter.mp hS).2
  have hLc : L.card ≤ F.card * (n * n^(2*t)) := by
    rw [card_eq_sum_card_image imageOf L]
    calc
      _ ≤ ∑ _M ∈ F, n * n^(2*t) := by
        apply sum_le_sum
        intro M _hM
        apply le_trans _ (small_sets_card E ht hE)
        apply card_le_card_of_injOn (fun S ↦ S \ M)
        · intro S hS
          obtain ⟨hSL, hEq⟩ := mem_filter.mp hS
          have hSK := (mem_filter.mp hSL).1
          refine mem_filter.mpr ⟨mem_powerset.mpr ((sdiff_subset).trans
            (mem_powerset.mp (hK hSK))), ?_⟩
          rw [← hEq, card_sdiff_of_subset (hsub S hSK)]
          exact hloss S hSK
        · intro A hA B hB hAB
          have hRA := mem_filter.mp hA
          have hRB := mem_filter.mp hB
          have hMA : M ⊆ A := hRA.2 ▸ hsub A (mem_filter.mp hRA.1).1
          have hMB : M ⊆ B := hRB.2 ▸ hsub B (mem_filter.mp hRB.1).1
          calc
            A = A \ M ∪ M := (sdiff_union_of_subset hMA).symm
            _ = B \ M ∪ M := by exact congrArg (fun T : Finset α ↦ T ∪ M) hAB
            _ = B := sdiff_union_of_subset hMB
      _ = _ := by simp [F]
  let w := p^r * Real.exp (-(p * E.card - p * r))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hmassUB : ∑ S ∈ L, wt p E S ≤ (F.card : ℝ) * ((n : ℝ) * (n : ℝ)^(2*t)) * w := by
    calc
      _ ≤ ∑ _S ∈ L, w := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hSK, hSr⟩ := mem_filter.mp hS
        apply wt_le_exp hp.le hp' E S _ (mem_powerset.mp (hK hSK))
        exact hSr ▸ card_le_card (hsub S hSK)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast hLc
  have hlarge : 1 ≤ 2*(n : ℝ) * ((F.card : ℝ) * ((n : ℝ) * (n : ℝ)^(2*t)) * w) :=
    (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).mp (hLm.trans hmassUB) |>.trans_eq (mul_comm _ _)
  have hl := Real.log_le_log (by norm_num) hlarge
  have hFr : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFpos
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hnPow : (n : ℝ)^(2*t) ≠ 0 := pow_ne_zero _ hnr.ne'
  have hC₀ := mul_ne_zero hnr.ne' hnPow
  have hC₁ := mul_ne_zero hFr.ne' hC₀
  have hw₀ : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne') (Real.exp_ne_zero _)
  rw [Real.log_one, Real.log_mul (mul_ne_zero htwo hnr.ne') (mul_ne_zero hC₁ hw₀),
    Real.log_mul htwo hnr.ne', Real.log_mul hC₁ hw₀, Real.log_mul hFr.ne' hC₀,
    Real.log_mul hnr.ne' hnPow] at hl
  dsimp only [w] at hl
  rw [Real.log_mul (pow_ne_zero _ hp.ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_pow, Real.log_exp, Nat.cast_mul, Nat.cast_ofNat] at hl
  linarith only [hl, hlog2]


private abbrev dm {n : ℕ} (x : Fin n × Fin n) : ZMod n :=
  (x.2.val : ZMod n) - (x.1.val : ZMod n)

private abbrev dp {n : ℕ} (x : Fin n × Fin n) : ZMod n :=
  (x.2.val : ZMod n) + (x.1.val : ZMod n)

private def adjacent {n : ℕ} (x y : Fin n × Fin n) : Prop :=
  x.1 = y.1 ∨ x.2 = y.2 ∨ dm x = dm y ∨ dp x = dp y

private instance {n : ℕ} : DecidableRel (@adjacent n) := fun x y ↦ by
  unfold adjacent
  infer_instance

private abbrev avail {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (x : Fin n × Fin n) : Prop :=
  x.1 ∉ R ∧ x.2 ∉ C ∧ dm x ∉ M ∧ dp x ∉ P

private lemma torus_degrees {n m : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    {D Δ : ℝ} (hr : R.card + m = n) (hc : C.card + m = n) (hm : 1 ≤ m)
    (hR : ∀ r ∉ R, D-Δ ≤ ((univ.filter fun c ↦ avail R C M P (r,c)).card : ℝ) ∧
      ((univ.filter fun c ↦ avail R C M P (r,c)).card : ℝ) ≤ D+Δ)
    (hC : ∀ c ∉ C, ((univ.filter fun r ↦ avail R C M P (r,c)).card : ℝ) ≤ D+Δ)
    (hM : ∀ a ∉ M, ((univ.filter fun x ↦ avail R C M P x ∧ dm x = a).card : ℝ) ≤ D+Δ)
    (hP : ∀ a ∉ P, ((univ.filter fun x ↦ avail R C M P x ∧ dp x = a).card : ℝ) ≤ D+Δ) :
    let E := univ.filter (avail R C M P)
    D-Δ ≤ (m : ℝ) ∧ (m : ℝ)*(D-Δ) ≤ (E.card : ℝ) ∧
      (E.card : ℝ) ≤ (m : ℝ)*(D+Δ) ∧
      ∀ x ∈ E, (((E.erase x).filter (adjacent x)).card : ℝ) ≤ 4*(D+Δ) := by
  classical
  dsimp only
  let E := univ.filter (avail R C M P)
  let rows := univ \ R
  let cols := univ \ C
  have hrows : rows.card = m := by simp [rows, card_sdiff_of_subset (subset_univ R)]; omega
  have hcols : cols.card = m := by simp [cols, card_sdiff_of_subset (subset_univ C)]; omega
  have hrow (r : Fin n) :
      (E.filter (fun x ↦ x.1 = r)).card = (univ.filter (fun c ↦ avail R C M P (r,c))).card := by
    symm
    apply card_bij (fun c _ ↦ (r,c))
    · intro c hc'
      simpa only [E, mem_filter, mem_univ, true_and, Prod.fst, and_true] using hc'
    · intro a ha b hb h
      exact congrArg Prod.snd h
    · rintro ⟨r',c⟩ hc'
      have hh : avail R C M P (r',c) ∧ r' = r := by simpa [E] using hc'
      rcases hh with ⟨hh,rfl⟩
      exact ⟨c, by simpa, rfl⟩
  have hcol (c : Fin n) :
      (E.filter (fun x ↦ x.2 = c)).card = (univ.filter (fun r ↦ avail R C M P (r,c))).card := by
    symm
    apply card_bij (fun r _ ↦ (r,c))
    · intro r hr'
      simpa only [E, mem_filter, mem_univ, true_and, Prod.snd, and_true] using hr'
    · intro a ha b hb h
      exact congrArg Prod.fst h
    · rintro ⟨r,c'⟩ hr'
      have hh : avail R C M P (r,c') ∧ c' = c := by simpa [E] using hr'
      rcases hh with ⟨hh,rfl⟩
      exact ⟨r, by simpa, rfl⟩
  have hE (x : Fin n × Fin n) (hx : x ∈ E) : avail R C M P x := (mem_filter.mp hx).2
  have hsum : (E.card : ℝ) = ∑ r ∈ rows, ((E.filter (fun x ↦ x.1 = r)).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := rows)
      fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, (hE x hx).1⟩)
  have hrowBounds (r : Fin n) (h : r ∈ rows) :
      D-Δ ≤ ((E.filter (fun x ↦ x.1 = r)).card : ℝ) ∧
      ((E.filter (fun x ↦ x.1 = r)).card : ℝ) ≤ D+Δ := by
    simpa only [hrow] using hR r (mem_sdiff.mp h).2
  have h1 : D-Δ ≤ (m : ℝ) := by
    obtain ⟨r, hr'⟩ := card_pos.mp (by omega : 0 < rows.card)
    refine (hrowBounds r hr').1.trans ?_
    rw [hrow, ← hcols, Nat.cast_le]
    exact card_le_card fun c hc' ↦ mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hc').2.2.1⟩
  have h2 : (m : ℝ)*(D-Δ) ≤ (E.card : ℝ) := by
    rw [hsum, ← hrows]
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := rows) fun r h ↦ (hrowBounds r h).1)
  have h3 : (E.card : ℝ) ≤ (m : ℝ)*(D+Δ) := by
    rw [hsum, ← hrows]
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := rows) fun r h ↦ (hrowBounds r h).2)
  refine ⟨h1, h2, h3, ?_⟩
  intro x hx
  let ER := E.filter fun y ↦ y.1 = x.1
  let EC := E.filter fun y ↦ y.2 = x.2
  let EM := E.filter fun y ↦ dm y = dm x
  let EP := E.filter fun y ↦ dp y = dp x
  have hs : (E.erase x).filter (adjacent x) ⊆ ((ER ∪ EC) ∪ EM) ∪ EP := by
    intro y hy
    have hyE := mem_of_mem_erase (mem_filter.mp hy).1
    have hadj : adjacent x y := (mem_filter.mp hy).2
    simpa [ER, EC, EM, EP, hyE, adjacent, eq_comm, or_assoc] using hadj
  have hdegs : (((E.erase x).filter (adjacent x)).card : ℝ) ≤
      (ER.card : ℝ)+(EC.card : ℝ)+(EM.card : ℝ)+(EP.card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hhR : (ER.card : ℝ) ≤ D+Δ := by
    dsimp only [ER]
    rw [hrow]
    exact (hR _ (hE x hx).1).2
  have hhC : (EC.card : ℝ) ≤ D+Δ := by
    dsimp only [EC]
    rw [hcol]
    exact hC _ (hE x hx).2.1
  have hhM : (EM.card : ℝ) ≤ D+Δ := by
    simpa only [EM, E, filter_filter, and_comm] using hM _ (hE x hx).2.2.1
  have hhP : (EP.card : ℝ) ≤ D+Δ := by
    simpa only [EP, E, filter_filter, and_comm] using hP _ (hE x hx).2.2.2
  linarith only [hdegs, hhR, hhC, hhM, hhP]


private lemma average_matching {n m : ℕ} {D Δ δ : ℝ}
    (E : Finset (Fin n × Fin n)) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10000) (hΔ : 0 ≤ Δ) (hΔ' : 10*Δ ≤ D) (hDn : D ≤ n)
    (hscale : (10 : ℝ)^12 * n ≤ δ^6 * D^2)
    (hDm : D-Δ ≤ m) (hlo : (m : ℝ)*(D-Δ) ≤ E.card) (hhi : (E.card : ℝ) ≤ (m : ℝ)*(D+Δ))
    (hdeg : ∀ x ∈ E, (((E.erase x).filter (adjacent x)).card : ℝ) ≤ 4*(D+Δ))
    (G : Finset (Finset (Fin n × Fin n))) (hGE : G ⊆ E.powerset)
    (hG : (3/4 : ℝ) ≤ ∑ S ∈ G, wt (δ/D) E S) :
    ∃ (r : ℕ) (F : Finset (Finset (Fin n × Fin n))),
      0 < F.card ∧ (∀ M ∈ F, ∃ S ∈ G, isolated adjacent S = M) ∧
      (∀ M ∈ F, M.card = r) ∧
      δ*(1-1000*δ-2*(Δ/D))*(m : ℝ) ≤ r ∧
      (r : ℝ) ≤ δ*(1+1000*δ+2*(Δ/D))*(m : ℝ) ∧
      (r : ℝ)*(Real.log D-Real.log δ+1-2048*δ*Real.log (n : ℝ)-4*(Δ/D)-4*δ) -
        3*Real.log (n : ℝ)-5 ≤ Real.log (F.card : ℝ) := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hD : 0 < D := by
    have hDn₀ : 0 ≤ D := by linarith only [hΔ, hΔ']
    by_contra! h
    have hh : D = 0 := le_antisymm h hDn₀
    rw [hh] at hscale
    linarith only [hscale, hn0]
  have hδ1 : δ ≤ 1 := by linarith only [hδ']
  have hpow : δ^6 * D ≤ D := by
    have hp := pow_le_pow_left₀ hδ.le hδ1 6
    exact mul_le_of_le_one_left hD.le (by simpa using hp)
  have hbig : (10 : ℝ)^12 ≤ δ^6 * D := by
    apply le_of_mul_le_mul_right _ hD
    calc
      _ ≤ (10 : ℝ)^12 * (n : ℝ) := mul_le_mul_of_nonneg_left hDn (by norm_num)
      _ ≤ _ := by nlinarith only [hscale]
  have hD1 : 1 ≤ D := by linarith only [hbig, hpow]
  have hδ3m : 16 ≤ δ^3 * (m : ℝ) := by
    have h3 : δ^6 ≤ δ^3 := by
      have h3' : δ^3 ≤ 1 := by simpa using pow_le_pow_left₀ hδ.le hδ1 3
      nlinarith only [mul_le_of_le_one_left (pow_nonneg hδ.le 3) h3']
    have hD' : (9/10 : ℝ)*D ≤ (m : ℝ) := by linarith only [hΔ', hDm]
    have hx := mul_le_mul_of_nonneg_right hD' (pow_nonneg hδ.le 3)
    have hy := mul_le_mul_of_nonneg_right h3 hD.le
    nlinarith only [hbig, hx, hy]
  let p := δ/D
  let η := Δ/D
  let μ := p*(E.card : ℝ)
  let a := δ^2*(m : ℝ)
  let b := 64*a
  let loss := fun S : Finset (Fin n × Fin n) ↦ ((S.card - (isolated adjacent S).card : ℕ) : ℝ)
  let sqdev := fun S : Finset (Fin n × Fin n) ↦ ((S.card : ℝ)-μ)^2
  let K := G.filter fun S ↦ sqdev S ≤ a^2 ∧ loss S ≤ b
  have hp : 0 < p := div_pos hδ hD
  have hpδ : p ≤ δ := div_le_self hδ.le hD1
  have hp' : p ≤ 1/2 := by linarith only [hpδ, hδ']
  have hp1 : p ≤ 1 := by linarith only [hp']
  have hη : 0 ≤ η := div_nonneg hΔ hD.le
  have hη' : η ≤ 1/10 := (div_le_iff₀ hD).mpr (by linarith only [hΔ'])
  have ha : 0 < a := mul_pos (pow_pos hδ _) hm0
  have hb : 0 < b := mul_pos (by norm_num) ha
  have hμlo : δ*(m : ℝ)*(1-η) ≤ μ := by
    have heq : δ*(m : ℝ)*(1-η) = p*((m : ℝ)*(D-Δ)) := by
      dsimp only [p, η]
      field_simp [hD.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hlo hp.le
  have hμhi : μ ≤ δ*(m : ℝ)*(1+η) := by
    have heq : δ*(m : ℝ)*(1+η) = p*((m : ℝ)*(D+Δ)) := by
      dsimp only [p, η]
      field_simp [hD.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hhi hp.le
  have hμ' : μ ≤ 2*δ*(m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hη'] : 1+η ≤ 2)
      (mul_nonneg hδ.le hm0.le)
    linarith only [hμhi, h]
  have hvar : (∑ S ∈ E.powerset, wt p E S * sqdev S) ≤ a^2*(1/8) := by
    simp only [sqdev, μ, (wt_moments p E).2]
    have h := mul_le_of_le_one_left (show 0 ≤ μ by dsimp [μ]; positivity)
      (show 1-p ≤ 1 by linarith only [hp])
    have hh := mul_le_mul_of_nonneg_left hδ3m (show 0 ≤ δ*(m : ℝ) by positivity)
    dsimp only [a, μ] at *
    nlinarith only [h, hμ', hh]
  have hloss : (∑ S ∈ E.powerset, wt p E S * loss S) ≤ b*(1/8) := by
    apply (mean_loss_le hp.le hp1 adjacent E hdeg).trans
    have hbound : p*(D+Δ) ≤ 11/10*δ := by
      have heq : p*(D+Δ) = δ*(1+η) := by
        dsimp only [p, η]
        field_simp
      rw [heq]
      have := mul_le_mul_of_nonneg_left hη' hδ.le
      linarith only [this]
    have hμtight : μ ≤ 11/10*δ*(m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hη' (mul_nonneg hδ.le hm0.le)
      linarith only [hμhi, h]
    have h1 := mul_le_mul hμtight hbound (by positivity : 0 ≤ p*(D+Δ))
      (by positivity : 0 ≤ 11/10*δ*(m : ℝ))
    dsimp only [μ, b, a] at *
    nlinarith only [h1, show 0 ≤ δ^2*(m : ℝ) by positivity]
  have hK : K ⊆ E.powerset := (filter_subset _ _).trans hGE
  have hmass : (1/2 : ℝ) ≤ ∑ S ∈ K, wt p E S :=
    trim_good E.powerset G hGE sqdev loss (wt p E) (wt_nn hp.le hp1 E) hG
      (filtered_mass_bound hp.le hp1 E sqdev (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ha) hvar)
      (filtered_mass_bound hp.le hp1 E loss (fun _ ↦ Nat.cast_nonneg _) hb hloss)
  have hsub (S : Finset (Fin n × Fin n)) : isolated adjacent S ⊆ S := by
    intro x hx
    simp only [isolated, mem_filter] at hx
    exact hx.1
  have hsz (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      |(S.card : ℝ)-μ| ≤ a ∧ loss S ≤ b := by
    obtain ⟨_, hs, hl⟩ := mem_filter.mp hS
    have ht : |(S.card : ℝ)-μ| ≤ a := by
      simpa only [abs_of_pos ha] using (sq_le_sq.mp hs)
    exact ⟨ht, hl⟩
  have hsc (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      (3/4 : ℝ)*δ*(m : ℝ) ≤ ((isolated adjacent S).card : ℝ) ∧
      ((isolated adjacent S).card : ℝ) ≤ μ+a ∧
      δ*(1-1000*δ-2*η)*(m : ℝ) ≤ ((isolated adjacent S).card : ℝ) ∧
      ((isolated adjacent S).card : ℝ) ≤ δ*(1+1000*δ+2*η)*(m : ℝ) := by
    obtain ⟨hs, hl⟩ := hsz S hS
    obtain ⟨hslo, hshi⟩ := abs_le.mp hs
    have hle := card_le_card (hsub S)
    have hle' : ((isolated adjacent S).card : ℝ) ≤ S.card := Nat.cast_le.mpr hle
    dsimp only [loss] at hl
    rw [Nat.cast_sub hle] at hl
    have hd := mul_le_mul_of_nonneg_left hδ' (mul_nonneg hδ.le hm0.le)
    have he := mul_le_mul_of_nonneg_left hη' (mul_nonneg hδ.le hm0.le)
    have he0 : 0 ≤ δ*(m : ℝ)*η := by positivity
    have ha0 : 0 ≤ δ^2*(m : ℝ) := by positivity
    dsimp only [a, b] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [hslo,hshi,hl,hle',hμlo,hμhi,hd,he,he0,ha0]
  have hsize (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      1 ≤ (isolated adjacent S).card ∧ (isolated adjacent S).card ≤ n := by
    constructor
    · have hh := (hsc S hS).1
      exact Nat.one_le_iff_ne_zero.mpr fun h ↦ by rw [h, Nat.cast_zero] at hh; exact
        (not_le_of_gt (by positivity : 0 < (3/4 : ℝ)*δ*(m : ℝ))) hh
    · apply le_trans _ (le_of_eq (Finset.card_fin n))
      apply card_le_card_of_injOn Prod.fst (t := (univ : Finset (Fin n))) (fun _ _ ↦ mem_univ _)
      intro x hx y hy h
      by_contra! hxy
      change x ∈ isolated adjacent S at hx
      change y ∈ isolated adjacent S at hy
      simp only [isolated, mem_filter] at hx hy
      exact hx.2 y hy.1 hxy.symm (Or.inl h)
  let t := ⌊b⌋₊
  have ht' : (t : ℝ) ≤ b := Nat.floor_le hb.le
  have htn : t < n := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hd : δ^2 ≤ (1/10000 : ℝ)^2 := pow_le_pow_left₀ hδ.le hδ' 2
    have hh := mul_le_mul_of_nonneg_right hd hm0.le
    dsimp only [b,a] at ht'
    nlinarith only [ht', hh, hmn', hn0]
  have hE : E.card ≤ n^2 := by
    simpa [pow_two] using card_le_card (subset_univ E)
  have htS (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      S.card - (isolated adjacent S).card ≤ t := Nat.le_floor (hsz S hS).2
  obtain ⟨r,F,hF,himage,huniform,hlog⟩ :=
    extract_images hp hp' E K (isolated adjacent) htn hE hK hmass (fun S _ ↦ hsub S) hsize htS
  obtain ⟨M,hM⟩ := card_pos.mp hF
  obtain ⟨S,hSK,hSM⟩ := himage M hM
  have hSr : (isolated adjacent S).card = r := hSM ▸ huniform M hM
  obtain ⟨hrlo,hrμ,hrlo',hrhi⟩ := hsc S hSK
  rw [hSr] at hrlo hrμ hrlo' hrhi
  refine ⟨r,F,hF,fun M hM ↦ ?_,huniform,hrlo',hrhi,?_⟩
  · obtain ⟨V,hV,hVM⟩ := himage M hM
    exact ⟨V,(mem_filter.mp hV).1,hVM⟩
  have hlogp : Real.log p = Real.log δ - Real.log D := Real.log_div hδ.ne' hD.ne'
  have hr1 : μ-p*(r : ℝ) ≥ (r : ℝ)*(1-4*η-4*δ) := by
    have h1 := mul_le_mul_of_nonneg_right hpδ (Nat.cast_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left hrlo hδ.le
    have h3 : 0 ≤ η*(r : ℝ) := by positivity
    dsimp only [a] at hrμ
    nlinarith only [hrμ, h1, h2, h3]
  have hrt : 2*(t : ℝ) ≤ 2048*δ*(r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hrlo hδ.le
    dsimp only [a,b] at ht'
    nlinarith only [ht', h, show 0 ≤ δ^2*(m : ℝ) by positivity]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hlogn := Real.log_nonneg hn1
  have hrt' := mul_le_mul_of_nonneg_right hrt hlogn
  rw [hlogp] at hlog
  change -(r : ℝ) * (Real.log δ - Real.log D) + μ - p * r -
    (2*(t : ℝ)+2) * Real.log (n : ℝ) - 1 ≤ Real.log (F.card : ℝ) at hlog
  nlinarith only [hlog, hr1, hrt', hlogn]


private theorem solution_aux :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H3 := by
  classical
  unfold OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H3
  dsimp only
  intro n m R C M P D Δ δ _hmOdd hm hr hc _hM _hP hδ hδ' hΔ hΔ' hDn hscale hdeg G hGE hG
  obtain ⟨hDm,hlo,hhi,hdegree⟩ := torus_degrees R C M P hr hc hm hdeg.1
    (fun c hc ↦ (hdeg.2.1 c hc).2)
    (fun a ha ↦ (hdeg.2.2.1 a ha).2)
    (fun a ha ↦ (hdeg.2.2.2 a ha).2)
  obtain ⟨r,F,hF,him,hsize,hlo',hhi',hlog⟩ :=
    average_matching _ hm (by omega) hδ hδ' hΔ hΔ' hDn hscale hDm hlo hhi hdegree G hGE hG
  refine ⟨r,F,hF,?_,hsize,hlo',hhi',hlog⟩
  intro A hA
  obtain ⟨S,hS,hSA⟩ := him A hA
  refine ⟨S,hS,?_⟩
  rw [← hSA]
  ext x
  simp only [isolated, Finset.mem_filter, adjacent, not_or]

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1_H3.solution_aux
