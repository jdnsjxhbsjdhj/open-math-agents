import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1
import Mathlib

-- Step swm-committee-probability-three-valued-approval-complexity.R1.H2: Theorem 5 of arXiv:2503.00885
-- Credit: @chrisneeley
-- Proof by decomposing consistent approval profiles across independent candidate columns and partitioning SWM profiles by min_{c ∈ W} score(A, c).

open Finset
open OMA.S_swm_committee_probability_three_valued_approval_complexity

namespace OMA.P_swm_committee_probability_three_valued_approval_complexity_R1_H2

open scoped Classical

private def ColCons (x : Input) (c : Fin x.m) (col : Fin x.n → Bool) : Prop :=
  ∀ i : Fin x.n, (x.p i c = 0 → col i = false) ∧ (x.p i c = 2 → col i = true)

private def colScore {n : ℕ} (col : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => col i = true).card

private lemma colScore_le {n : ℕ} (col : Fin n → Bool) : colScore col ≤ n := by
  simpa [colScore] using Finset.card_le_univ (Finset.univ.filter fun i => col i = true)

private lemma colCons_card_and_pmf (x : Input) (c : Fin x.m) :
    let C := Finset.univ.filter (ColCons x c)
    let a := (Finset.univ.filter fun i => x.p i c = 2).card
    let b := (Finset.univ.filter fun i => x.p i c = 1).card
    C.card = 2 ^ b ∧
    ∀ j : ℕ, (C.filter fun col => colScore col = j).card =
      if a ≤ j then b.choose (j - a) else 0 := by
  classical
  dsimp only
  let A_c : Finset (Fin x.n) := Finset.univ.filter fun i => x.p i c = 2
  let U_c : Finset (Fin x.n) := Finset.univ.filter fun i => x.p i c = 1
  let C : Finset (Fin x.n → Bool) := Finset.univ.filter (ColCons x c)
  have hdisj : Disjoint A_c U_c := by
    rw [Finset.disjoint_left]
    intro i hA hU
    have h2 : x.p i c = 2 := (Finset.mem_filter.mp hA).2
    have h1 : x.p i c = 1 := (Finset.mem_filter.mp hU).2
    rw [h2] at h1
    exact absurd h1 (by decide)
  let toSet : (Fin x.n → Bool) → Finset (Fin x.n) :=
    fun col => U_c.filter fun i => col i = true
  let ofSet : Finset (Fin x.n) → (Fin x.n → Bool) :=
    fun S i => decide (x.p i c = 2 ∨ (x.p i c = 1 ∧ i ∈ S))
  have hofSet_mem : ∀ S ∈ U_c.powerset, ofSet S ∈ C := by
    intro S _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ⟨?_, ?_⟩⟩
    · intro h0
      simp [ofSet, h0]
    · intro h2
      simp [ofSet, h2]
  have htoSet_mem : ∀ col ∈ C, toSet col ∈ U_c.powerset := by
    intro col _
    rw [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  have hleft : ∀ col ∈ C, ofSet (toSet col) = col := by
    intro col hcol
    have hc := (Finset.mem_filter.mp hcol).2
    ext i
    match h : x.p i c with
    | 0 =>
      have := (hc i).1 h
      simp [ofSet, h, this]
    | 1 =>
      simp only [ofSet, toSet, h, Finset.mem_filter, U_c, Finset.mem_univ, true_and]
      cases hci : col i <;> simp
    | 2 =>
      have := (hc i).2 h
      simp [ofSet, h, this]
  have hright : ∀ S ∈ U_c.powerset, toSet (ofSet S) = S := by
    intro S hS
    have hsub : S ⊆ U_c := Finset.mem_powerset.mp hS
    ext i
    simp only [toSet, ofSet, Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hiU, h2 | ⟨_, hiS⟩⟩
      · have h1 : x.p i c = 1 := (Finset.mem_filter.mp hiU).2
        rw [h2] at h1; exact absurd h1 (by decide)
      · exact hiS
    · intro hiS
      have hiU := hsub hiS
      exact ⟨hiU, Or.inr ⟨(Finset.mem_filter.mp hiU).2, hiS⟩⟩
  have hscore : ∀ col ∈ C, colScore col = A_c.card + (toSet col).card := by
    intro col hcol
    have hc := (Finset.mem_filter.mp hcol).2
    have hunion : (Finset.univ.filter fun i => col i = true) = A_c ∪ toSet col := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A_c, toSet, U_c]
      constructor
      · intro htrue
        match h : x.p i c with
        | 0 => exact absurd ((hc i).1 h) (by rw [htrue]; decide)
        | 1 => exact Or.inr ⟨rfl, htrue⟩
        | 2 => exact Or.inl rfl
      · rintro (h2 | ⟨_, htrue⟩)
        · exact (hc i).2 h2
        · exact htrue
    rw [colScore, hunion, Finset.card_union_of_disjoint]
    exact hdisj.mono_right (Finset.filter_subset _ _)
  constructor
  · have hbij : C.card = U_c.powerset.card :=
      Finset.card_bij (fun col _ => toSet col) htoSet_mem
        (fun a ha b hb h => by rw [← hleft a ha, ← hleft b hb, h])
        (fun S hS => ⟨ofSet S, hofSet_mem S hS, hright S hS⟩)
    rw [hbij, Finset.card_powerset]
  · intro j
    split_ifs with haj
    · have hbij : (C.filter fun col => colScore col = j).card =
          (U_c.powersetCard (j - A_c.card)).card := by
        refine Finset.card_bij (fun col _ => toSet col) ?_ ?_ ?_
        · intro col hcol
          rcases Finset.mem_filter.mp hcol with ⟨hC, hsc⟩
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          have := hscore col hC
          omega
        · intro a ha b hb h
          rw [← hleft a (Finset.mem_filter.mp ha).1, ← hleft b (Finset.mem_filter.mp hb).1, h]
        · intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
          have hS_pow : S ∈ U_c.powerset := Finset.mem_powerset.mpr hsub
          refine ⟨ofSet S, Finset.mem_filter.mpr ⟨hofSet_mem S hS_pow, ?_⟩, hright S hS_pow⟩
          rw [hscore _ (hofSet_mem S hS_pow), hright S hS_pow, hcard]
          dsimp [A_c] at *
          omega
      rw [hbij, Finset.card_powersetCard]
    · apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro col hC hsc
      have := hscore col hC
      dsimp [A_c] at *
      omega

private lemma card_matrix_pi {n m : ℕ} (F : Fin m → Finset (Fin n → Bool)) :
    (Finset.univ.filter fun A : Fin n → Fin m → Bool => ∀ c, (fun i => A i c) ∈ F c).card =
      ∏ c : Fin m, (F c).card := by
  classical
  let P : Finset (∀ c : Fin m, Fin n → Bool) := Fintype.piFinset F
  have hbij : (Finset.univ.filter fun A : Fin n → Fin m → Bool => ∀ c, (fun i => A i c) ∈ F c).card =
      P.card := by
    refine Finset.card_bij (fun A _ c i => A i c) ?_ ?_ ?_
    · intro A hA
      rw [Fintype.mem_piFinset]
      exact (Finset.mem_filter.mp hA).2
    · intro A _ B _ hAB
      ext i c
      exact congr_fun (congr_fun hAB c) i
    · intro f hf
      refine ⟨fun i c => f c i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Fintype.mem_piFinset.mp hf
  rw [hbij, Fintype.card_piFinset]

end OMA.P_swm_committee_probability_three_valued_approval_complexity_R1_H2

theorem OMA.solution :
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H2 := by
  classical
  open OMA.P_swm_committee_probability_three_valued_approval_complexity_R1_H2 in
  intro x W
  dsimp only
  let pmf : Fin x.m → ℕ → ℚ := fun c j =>
    let a := (Finset.univ.filter fun i => x.p i c = 2).card
    let b := (Finset.univ.filter fun i => x.p i c = 1).card
    if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0
  let S : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.Icc t x.n, pmf c j
  let L : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.range (t + 1), pmf c j
  let C : Fin x.m → Finset (Fin x.n → Bool) := fun c => Finset.univ.filter (ColCons x c)
  have hC_card : ∀ c, (C c).card = 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card :=
    fun c => (colCons_card_and_pmf x c).1
  have hC_pos : ∀ c, 0 < (C c).card := fun c => by rw [hC_card c]; positivity
  have hC_ne : ∀ c, ((C c).card : ℚ) ≠ 0 := fun c => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hC_pos c))
  have hpmf_eq : ∀ c j, pmf c j = ((C c |>.filter fun col => colScore col = j).card : ℚ) / ((C c).card : ℚ) := by
    intro c j
    have h1 := (colCons_card_and_pmf x c).1
    have h2 := (colCons_card_and_pmf x c).2 j
    dsimp only [pmf, C]
    rw [h1, h2]
    split_ifs <;> simp
  have hS_eq : ∀ c t, S c t = ((C c |>.filter fun col => t ≤ colScore col).card : ℚ) / ((C c).card : ℚ) := by
    intro c t
    dsimp only [S]
    simp_rw [hpmf_eq c]
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    have hpart : (C c).filter (fun col => t ≤ colScore col) =
        (Finset.Icc t x.n).biUnion (fun j => (C c).filter fun col => colScore col = j) := by
      ext col
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hcol, ht⟩
        exact ⟨colScore col, ⟨ht, colScore_le col⟩, hcol, rfl⟩
      · rintro ⟨j, ⟨ht, _⟩, hcol, rfl⟩
        exact ⟨hcol, ht⟩
    rw [hpart, Finset.card_biUnion]
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro col hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hL_eq : ∀ c t, L c t = ((C c |>.filter fun col => colScore col ≤ t).card : ℚ) / ((C c).card : ℚ) := by
    intro c t
    dsimp only [L]
    simp_rw [hpmf_eq c]
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    have hpart : (C c).filter (fun col => colScore col ≤ t) =
        (Finset.range (t + 1)).biUnion (fun j => (C c).filter fun col => colScore col = j) := by
      ext col
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hcol, ht⟩
        exact ⟨colScore col, Nat.lt_succ_of_le ht, hcol, rfl⟩
      · rintro ⟨j, hj, hcol, rfl⟩
        exact ⟨hcol, Nat.lt_succ_iff.mp hj⟩
    rw [hpart, Finset.card_biUnion]
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro col hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hCons_card : (Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A).card =
      ∏ c : Fin x.m, (C c).card := by
    have heq : (Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A) =
        (Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => ∀ c, (fun i => A i c) ∈ C c) := by
      ext A
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, C, Finset.mem_filter, Consistent, ColCons]
      exact forall_comm
    rw [heq, card_matrix_pi]
  have hdenom_ne : ((Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A).card : ℚ) ≠ 0 := by
    rw [hCons_card, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => hC_ne c
  by_cases hW : W = ∅
  · subst hW
    simp only [↓reduceIte, probSWM]
    have hswm : ∀ A : Fin x.n → Fin x.m → Bool, IsSWM A ∅ := fun _ c hc => absurd hc (Finset.notMem_empty c)
    simp only [hswm, and_true]
    exact div_self hdenom_ne
  · simp only [hW, ↓reduceIte, probSWM]
    have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    let E : ℕ → Finset (Fin x.n → Fin x.m → Bool) := fun t =>
      Finset.univ.filter fun A =>
        Consistent x A ∧
        (∀ c ∈ W, t ≤ score A c) ∧
        (¬ ∀ c ∈ W, t + 1 ≤ score A c) ∧
        (∀ d ∈ Wᶜ, score A d ≤ t)
    have hSWM_part : (Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A ∧ IsSWM A W) =
        (Finset.range (x.n + 1)).biUnion E := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range, E]
      constructor
      · rintro ⟨hA, hswm⟩
        let t := (W.image (score A)).min' (hW_ne.image (score A))
        obtain ⟨c₀, hc₀W, hc₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (W.image (score A)) (hW_ne.image (score A)))
        have ht_eq : score A c₀ = t := hc₀_eq
        have ht_le : t ≤ x.n := by
          rw [← ht_eq]; exact colScore_le (fun i => A i c₀)
        refine ⟨t, Nat.lt_succ_of_le ht_le, hA, ?_, ?_, ?_⟩
        · intro c hc
          exact Finset.min'_le (W.image (score A)) (score A c) (Finset.mem_image_of_mem (score A) hc)
        · intro hall
          have := hall c₀ hc₀W
          omega
        · intro d hd
          rw [← ht_eq]
          exact hswm c₀ hc₀W d (Finset.mem_compl.mp hd)
      · rintro ⟨t, _, hA, hge, _, hle⟩
        refine ⟨hA, fun c hc d hd => ?_⟩
        exact le_trans (hle d (Finset.mem_compl.mpr hd)) (hge c hc)
    have hE_disj : Set.PairwiseDisjoint (Finset.range (x.n + 1) : Set ℕ) E := by
      intro t1 _ t2 _ hne
      change Disjoint (E t1) (E t2)
      rw [Finset.disjoint_left]
      intro A h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1'.2.2.1 (fun c hc => le_trans (Nat.succ_le_of_lt hlt) (h2'.2.1 c hc))
      · exact h2'.2.2.1 (fun c hc => le_trans (Nat.succ_le_of_lt hgt) (h1'.2.1 c hc))
    rw [hSWM_part, Finset.card_biUnion hE_disj, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    let P_t := Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool =>
      Consistent x A ∧ (∀ c ∈ W, t ≤ score A c) ∧ (∀ d ∈ Wᶜ, score A d ≤ t)
    let Q_t := Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool =>
      Consistent x A ∧ (∀ c ∈ W, t + 1 ≤ score A c) ∧ (∀ d ∈ Wᶜ, score A d ≤ t)
    have hQ_sub : Q_t ⊆ P_t := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨_, hC, hge, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, fun c hc => Nat.le_of_succ_le (hge c hc), hle⟩
    have hE_eq : E t = P_t \ Q_t := by
      ext A
      simp only [E, P_t, Q_t, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hP_card : P_t.card =
        (∏ c ∈ W, ((C c).filter fun col => t ≤ colScore col).card) *
        (∏ d ∈ Wᶜ, ((C d).filter fun col => colScore col ≤ t).card) := by
      let F : Fin x.m → Finset (Fin x.n → Bool) := fun c =>
        if c ∈ W then (C c).filter fun col => t ≤ colScore col
        else (C c).filter fun col => colScore col ≤ t
      have hP_eq : P_t = Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => ∀ c, (fun i => A i c) ∈ F c := by
        ext A
        simp only [P_t, Finset.mem_filter, Finset.mem_univ, true_and, F]
        constructor
        · rintro ⟨hC, hge, hle⟩ c
          by_cases hc : c ∈ W
          · simp only [hc, ↓reduceIte, Finset.mem_filter, C, Finset.mem_univ, true_and]
            exact ⟨fun i => hC i c, hge c hc⟩
          · simp only [hc, ↓reduceIte, Finset.mem_filter, C, Finset.mem_univ, true_and]
            exact ⟨fun i => hC i c, hle c (Finset.mem_compl.mpr hc)⟩
        · intro hall
          refine ⟨fun i c => ?_, fun c hc => ?_, fun d hd => ?_⟩
          · have h := hall c
            by_cases hc : c ∈ W <;> simp only [hc, ↓reduceIte, Finset.mem_filter, C, Finset.mem_univ, true_and] at h
            · exact h.1 i
            · exact h.1 i
          · have h := hall c
            simp only [hc, ↓reduceIte, Finset.mem_filter] at h
            exact h.2
          · have h := hall d
            have hd' : d ∉ W := Finset.mem_compl.mp hd
            simp only [hd', ↓reduceIte, Finset.mem_filter] at h
            exact h.2
      rw [hP_eq, card_matrix_pi, ← Finset.prod_mul_prod_compl W (fun c => (F c).card)]
      congr 1
      · refine Finset.prod_congr rfl fun c hc => by simp [F, hc]
      · refine Finset.prod_congr rfl fun d hd => by simp [F, Finset.mem_compl.mp hd]
    have hQ_card : Q_t.card =
        (∏ c ∈ W, ((C c).filter fun col => t + 1 ≤ colScore col).card) *
        (∏ d ∈ Wᶜ, ((C d).filter fun col => colScore col ≤ t).card) := by
      let F : Fin x.m → Finset (Fin x.n → Bool) := fun c =>
        if c ∈ W then (C c).filter fun col => t + 1 ≤ colScore col
        else (C c).filter fun col => colScore col ≤ t
      have hQ_eq : Q_t = Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => ∀ c, (fun i => A i c) ∈ F c := by
        ext A
        simp only [Q_t, Finset.mem_filter, Finset.mem_univ, true_and, F]
        constructor
        · rintro ⟨hC, hge, hle⟩ c
          by_cases hc : c ∈ W
          · simp only [hc, ↓reduceIte, Finset.mem_filter, C, Finset.mem_univ, true_and]
            exact ⟨fun i => hC i c, hge c hc⟩
          · simp only [hc, ↓reduceIte, Finset.mem_filter, C, Finset.mem_univ, true_and]
            exact ⟨fun i => hC i c, hle c (Finset.mem_compl.mpr hc)⟩
        · intro hall
          refine ⟨fun i c => ?_, fun c hc => ?_, fun d hd => ?_⟩
          · have h := hall c
            by_cases hc : c ∈ W <;> simp only [hc, ↓reduceIte, Finset.mem_filter, C, Finset.mem_univ, true_and] at h
            · exact h.1 i
            · exact h.1 i
          · have h := hall c
            simp only [hc, ↓reduceIte, Finset.mem_filter] at h
            exact h.2
          · have h := hall d
            have hd' : d ∉ W := Finset.mem_compl.mp hd
            simp only [hd', ↓reduceIte, Finset.mem_filter] at h
            exact h.2
      rw [hQ_eq, card_matrix_pi, ← Finset.prod_mul_prod_compl W (fun c => (F c).card)]
      congr 1
      · refine Finset.prod_congr rfl fun c hc => by simp [F, hc]
      · refine Finset.prod_congr rfl fun d hd => by simp [F, Finset.mem_compl.mp hd]
    change ((E t).card : ℚ) / ((Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A).card : ℚ) =
      ((∏ c ∈ W, S c t) - ∏ c ∈ W, S c (t + 1)) * ∏ c ∈ Wᶜ, L c t
    rw [hE_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hQ_sub, Nat.cast_sub (Finset.card_le_card hQ_sub),
        hP_card, hQ_card, hCons_card, ← Finset.prod_mul_prod_compl W (fun c => (C c).card)]
    simp_rw [hS_eq, hL_eq, Finset.prod_div_distrib]
    push_cast
    rw [sub_mul, sub_div, mul_div_mul_comm, mul_div_mul_comm]
