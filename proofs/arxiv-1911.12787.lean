import OMAStatements.S_arxiv_1911_12787
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.SetTheory.Cardinal.Continuum

namespace OMA_arxiv_1911_12787

open OMA.S_arxiv_1911_12787
open MeasureTheory Complex Real Polynomial

/-! ### Basic partition & Young diagram lemmas -/

private lemma part_zero (μ : List ℕ) : part μ 0 = μ.getD 0 0 := rfl

private lemma part_nil (j : ℕ) : part [] j = 0 := by
  simp [part]

private lemma part_cons_one (a : ℕ) (rs : List ℕ) : part (a :: rs) 1 = a := by
  simp [part]

private lemma part_cons_succ (a : ℕ) (rs : List ℕ) {j : ℕ} (hj : 1 ≤ j) :
    part (a :: rs) (j + 1) = part rs j := by
  cases j with
  | zero => omega
  | succ m => simp [part]

private lemma part_eq_zero_of_gt {μ : List ℕ} {j : ℕ} (hj : μ.length < j) :
    part μ j = 0 := by
  unfold part
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private lemma part_pos_of_le {μ : List ℕ} (hμ : IsPartition μ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ μ.length) : 0 < part μ j := by
  unfold part
  have hlt : j - 1 < μ.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact hμ.2 μ[j - 1] (List.getElem_mem hlt)

private lemma part_anti {μ : List ℕ} (hμ : IsPartition μ) {j₁ j₂ : ℕ}
    (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) : part μ j₂ ≤ part μ j₁ := by
  by_cases h2 : j₂ ≤ μ.length
  · unfold part
    have hlt1 : j₁ - 1 < μ.length := by omega
    have hlt2 : j₂ - 1 < μ.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hμ.1 (j₁ - 1) (j₂ - 1) hlt1 hlt2 (by omega)
  · rw [part_eq_zero_of_gt (by omega)]
    exact Nat.zero_le _

private lemma part_le_part_one {μ : List ℕ} (hμ : IsPartition μ) {j : ℕ} (hj : 1 ≤ j) :
    part μ j ≤ part μ 1 :=
  part_anti hμ le_rfl hj

private lemma subPartition_iff {μ ν : List ℕ} (hμ : IsPartition μ) :
    SubPartition μ ν ↔ ∀ j : ℕ, 1 ≤ j → part μ j ≤ part ν j := by
  constructor
  · rintro ⟨hlen, hle⟩ j hj
    by_cases hjμ : j ≤ μ.length
    · exact hle j (Finset.mem_Icc.mpr ⟨hj, hjμ⟩)
    · rw [part_eq_zero_of_gt (by omega)]; exact Nat.zero_le _
  · intro h
    refine ⟨?_, fun j hj => h j (Finset.mem_Icc.mp hj).1⟩
    by_contra hgt
    have h1 : 1 ≤ μ.length := by omega
    have hpos : 0 < part μ μ.length := part_pos_of_le hμ h1 le_rfl
    have hzero : part ν μ.length = 0 := part_eq_zero_of_gt (by omega)
    have := h μ.length h1
    omega

private lemma mem_subPartitions_iff {ν : List ℕ} (hν : IsPartition ν) (μ : List ℕ) :
    μ ∈ subPartitions ν ↔ IsPartition μ ∧ SubPartition μ ν := by
  induction ν generalizing μ with
  | nil =>
    simp only [subPartitions, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩,
        le_rfl, fun _ h => by simp at h⟩
    · rintro ⟨_, hlen, _⟩
      cases μ with
      | nil => rfl
      | cons a tl => simp at hlen
  | cons r rs ih =>
    have hrs : IsPartition rs :=
      ⟨(List.pairwise_cons.mp hν.1).2, fun x hx => hν.2 x (List.mem_cons_of_mem r hx)⟩
    cases μ with
    | nil =>
      simp only [subPartitions, Finset.mem_union, Finset.mem_singleton, true_or, true_iff]
      exact ⟨⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩,
        Nat.zero_le _, fun _ h => by simp at h⟩
    | cons a tl =>
      simp only [subPartitions, Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or,
        Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a', ⟨ha1, har⟩, tl', ⟨htl_mem, hhd⟩, hcons⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        obtain ⟨htl_part, htl_sub⟩ := (ih hrs tl').mp htl_mem
        have hhd_all : ∀ x ∈ tl', x ≤ a' := by
          intro x hx
          cases tl' with
          | nil => cases hx
          | cons b bs =>
            simp only [List.headD_cons] at hhd
            rcases List.mem_cons.mp hx with rfl | hxb
            · exact hhd
            · exact le_trans ((List.pairwise_cons.mp htl_part.1).1 x hxb) hhd
        have hpart : IsPartition (a' :: tl') :=
          ⟨List.pairwise_cons.mpr ⟨hhd_all, htl_part.1⟩, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · exact htl_part.2 x hxt⟩
        refine ⟨hpart, (subPartition_iff hpart).mpr fun j hj => ?_⟩
        cases j with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simpa [part] using har
          | succ k =>
            rw [part_cons_succ a' tl' (by omega), part_cons_succ r rs (by omega)]
            exact (subPartition_iff htl_part).mp htl_sub (k + 1) (by omega)
      · rintro ⟨hpart, hsub⟩
        have hpw := List.pairwise_cons.mp hpart.1
        have htl_part : IsPartition tl :=
          ⟨hpw.2, fun x hx => hpart.2 x (List.mem_cons_of_mem a hx)⟩
        have ha1 : 1 ≤ a := hpart.2 a List.mem_cons_self
        have hsub' := (subPartition_iff hpart).mp hsub
        have har : a ≤ r := by simpa [part] using hsub' 1 le_rfl
        have htl_sub : SubPartition tl rs := by
          rw [subPartition_iff htl_part]
          intro j hj
          have := hsub' (j + 1) (by omega)
          rwa [part_cons_succ a tl hj, part_cons_succ r rs hj] at this
        have hhd : tl.headD 0 ≤ a := by
          cases tl with
          | nil => exact Nat.zero_le a
          | cons b bs => exact hpw.1 b List.mem_cons_self
        exact ⟨a, ⟨ha1, har⟩, tl, ⟨(ih hrs tl).mpr ⟨htl_part, htl_sub⟩, hhd⟩, rfl⟩

private lemma conjPart_eq_zero_of_gt {μ : List ℕ} (hμ : IsPartition μ) {i : ℕ}
    (hi : part μ 1 < i) : conjPart μ i = 0 := by
  unfold conjPart
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  have := part_le_part_one hμ (Finset.mem_Icc.mp hj).1
  omega

private lemma le_conjPart_iff {μ : List ℕ} (hμ : IsPartition μ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) : j ≤ conjPart μ i ↔ i ≤ part μ j := by
  have hfilter : (Finset.Icc 1 μ.length).filter (fun k => i ≤ part μ k) =
      Finset.Icc 1 (conjPart μ i) := by
    set S := (Finset.Icc 1 μ.length).filter fun k => i ≤ part μ k
    by_cases hS : S.Nonempty
    · set m := S.max' hS
      have hmS : m ∈ S := Finset.max'_mem S hS
      have hm_le : m ≤ μ.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).2
      have hm_part : i ≤ part μ m := (Finset.mem_filter.mp hmS).2
      have hSeq : S = Finset.Icc 1 m := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro hk
          exact ⟨hk.1.1, Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, hk.2⟩)⟩
        · rintro ⟨hk1, hkm⟩
          exact ⟨⟨hk1, le_trans hkm hm_le⟩, le_trans hm_part (part_anti hμ hk1 hkm)⟩
      have hcard : conjPart μ i = m := by
        change S.card = m
        rw [hSeq, Nat.card_Icc]
        omega
      rw [hcard, hSeq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hcard : conjPart μ i = 0 := by
        change S.card = 0
        rw [hS, Finset.card_empty]
      rw [hcard, hS]
      simp
  constructor
  · intro hjc
    have hmem : j ∈ Finset.Icc 1 (conjPart μ i) := Finset.mem_Icc.mpr ⟨hj, hjc⟩
    rw [← hfilter, Finset.mem_filter] at hmem
    exact hmem.2
  · intro hip
    have hjlen : j ≤ μ.length := by
      by_contra hgt
      have := part_eq_zero_of_gt (μ := μ) (j := j) (by omega)
      omega
    have hmem : j ∈ (Finset.Icc 1 μ.length).filter (fun k => i ≤ part μ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hjlen⟩, hip⟩
    rw [hfilter, Finset.mem_Icc] at hmem
    exact hmem.2

/-! ### Young diagram box set, addable corners, removable corners -/

private def boxes (μ : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 μ.length).biUnion fun j => (Finset.Icc 1 (part μ j)).image fun i => (i, j)

private lemma mem_boxes_iff (μ : List ℕ) (s : ℕ × ℕ) :
    s ∈ boxes μ ↔ 1 ≤ s.1 ∧ 1 ≤ s.2 ∧ s.1 ≤ part μ s.2 := by
  rcases s with ⟨i, j⟩
  simp only [boxes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j', ⟨hj1, _⟩, i', ⟨hi1, hip⟩, rfl, rfl⟩
    exact ⟨hi1, hj1, hip⟩
  · rintro ⟨hi1, hj1, hip⟩
    have hjlen : j ≤ μ.length := by
      by_contra hgt
      have := part_eq_zero_of_gt (μ := μ) (j := j) (by omega)
      omega
    exact ⟨j, ⟨hj1, hjlen⟩, i, ⟨hi1, hip⟩, rfl, rfl⟩

private lemma mem_boxes_iff_conj {μ : List ℕ} (hμ : IsPartition μ) (s : ℕ × ℕ) :
    s ∈ boxes μ ↔ 1 ≤ s.1 ∧ 1 ≤ s.2 ∧ s.2 ≤ conjPart μ s.1 := by
  rw [mem_boxes_iff]
  constructor
  · rintro ⟨hi, hj, hp⟩; exact ⟨hi, hj, (le_conjPart_iff hμ hi hj).mpr hp⟩
  · rintro ⟨hi, hj, hc⟩; exact ⟨hi, hj, (le_conjPart_iff hμ hi hj).mp hc⟩

private lemma boxes_down {μ : List ℕ} (hμ : IsPartition μ) {i₁ j₁ i₂ j₂ : ℕ}
    (hi1 : 1 ≤ i₁) (hj1 : 1 ≤ j₁) (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (h2 : (i₂, j₂) ∈ boxes μ) : (i₁, j₁) ∈ boxes μ := by
  rw [mem_boxes_iff] at h2 ⊢
  exact ⟨hi1, hj1, le_trans hi (le_trans h2.2.2 (part_anti hμ hj1 hj))⟩

private lemma boxes_subset_iff {μ ν : List ℕ} (hμ : IsPartition μ) :
    boxes μ ⊆ boxes ν ↔ SubPartition μ ν := by
  rw [subPartition_iff hμ]
  constructor
  · intro hsub j hj
    by_cases hp : 1 ≤ part μ j
    · have hm : (part μ j, j) ∈ boxes μ := (mem_boxes_iff μ _).mpr ⟨hp, hj, le_rfl⟩
      exact ((mem_boxes_iff ν _).mp (hsub hm)).2.2
    · omega
  · intro hle s hs
    rw [mem_boxes_iff] at hs ⊢
    exact ⟨hs.1, hs.2.1, le_trans hs.2.2 (hle s.2 hs.2.1)⟩

private lemma card_boxes (μ : List ℕ) : (boxes μ).card = μ.sum := by
  unfold boxes
  rw [Finset.card_biUnion]
  · have hsum : ∀ j ∈ Finset.Icc 1 μ.length,
        ((Finset.Icc 1 (part μ j)).image fun i => (i, j)).card = part μ j := by
      intro j _
      rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl hsum]
    clear hsum
    induction μ with
    | nil => simp
    | cons a rs ih =>
      have hsplit : Finset.Icc 1 (a :: rs).length =
          insert 1 ((Finset.Icc 1 rs.length).image (· + 1)) := by
        ext j
        simp only [List.length_cons, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp), part_cons_one,
        Finset.sum_image fun _ _ _ _ h => Nat.succ.inj h]
      simp only [List.sum_cons]
      congr 1
      rw [← ih]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact part_cons_succ a rs (Finset.mem_Icc.mp hj).1
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).2.symm

private def remRows (μ : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 μ.length).filter fun j => part μ (j + 1) < part μ j

private def remCorners (μ : List ℕ) : Finset (ℕ × ℕ) :=
  (remRows μ).image fun j => (part μ j, j)

private def addCorners (μ : List ℕ) : Finset (ℕ × ℕ) :=
  insert (part μ 1 + 1, 1) ((remRows μ).image fun j => (part μ (j + 1) + 1, j + 1))

private lemma mem_remCorners_iff {μ : List ℕ} (hμ : IsPartition μ) (s : ℕ × ℕ) :
    s ∈ remCorners μ ↔ s ∈ boxes μ ∧ (s.1 + 1, s.2) ∉ boxes μ ∧ (s.1, s.2 + 1) ∉ boxes μ := by
  rcases s with ⟨c, d⟩
  simp only [remCorners, remRows, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
    Prod.mk.injEq, mem_boxes_iff]
  constructor
  · rintro ⟨j, ⟨⟨hj1, hjlen⟩, hlt⟩, rfl, rfl⟩
    refine ⟨⟨part_pos_of_le hμ hj1 hjlen, hj1, le_rfl⟩, ?_, ?_⟩
    · intro ⟨_, _, h⟩; omega
    · intro ⟨_, _, h⟩; omega
  · rintro ⟨⟨hc1, hd1, hcp⟩, hnr, hnu⟩
    have hceq : c = part μ d := by
      by_contra hne
      exact hnr ⟨by omega, hd1, by omega⟩
    subst hceq
    have hdlen : d ≤ μ.length := by
      by_contra hgt
      have := part_eq_zero_of_gt (μ := μ) (j := d) (by omega)
      omega
    have hlt : part μ (d + 1) < part μ d := by
      by_contra hge
      exact hnu ⟨hc1, by omega, by omega⟩
    exact ⟨d, ⟨⟨hd1, hdlen⟩, hlt⟩, rfl, rfl⟩

/-- Decrement row `d` (1-indexed) of a partition, dropping it if it becomes `0` -/
private def decRow (μ : List ℕ) (d : ℕ) : List ℕ :=
  (μ.set (d - 1) (part μ d - 1)).filter (· ≠ 0)

private lemma decRow_spec {μ : List ℕ} (hμ : IsPartition μ) {s : ℕ × ℕ}
    (hs : s ∈ remCorners μ) :
    IsPartition (decRow μ s.2) ∧ boxes (decRow μ s.2) = (boxes μ).erase s := by
  rcases s with ⟨c, d⟩
  simp only [remCorners, remRows, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
    Prod.mk.injEq] at hs
  obtain ⟨d, ⟨⟨hd1, hdlen⟩, hlt⟩, rfl, rfl⟩ := hs
  have hpos : 0 < part μ d := part_pos_of_le hμ hd1 hdlen
  set L := μ.set (d - 1) (part μ d - 1)
  have hL_len : L.length = μ.length := List.length_set
  have hL_get : ∀ k (hk : k < μ.length),
      L[k]'(by omega) = if k = d - 1 then part μ d - 1 else μ[k] := by
    intro k hk
    simp only [L, List.getElem_set]
    by_cases hkd : k = d - 1
    · subst hkd; simp
    · rw [if_neg (Ne.symm hkd), if_neg hkd]
  have hpart_eq : ∀ k (hk : k < μ.length), part μ (k + 1) = μ[k] := by
    intro k hk
    simp [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hL_pw : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < μ.length := by omega
    have hb' : b < μ.length := by omega
    rw [hL_get a ha', hL_get b hb']
    split_ifs with h1 h2
    · omega
    · subst h1
      have hba : d + 1 ≤ b + 1 := by omega
      have h1' : part μ (b + 1) ≤ part μ (d + 1) := part_anti hμ (by omega) hba
      rw [hpart_eq b hb'] at h1'
      omega
    · have h1' : part μ d ≤ part μ (a + 1) := part_anti hμ (by omega) (by omega)
      rw [hpart_eq a ha'] at h1'
      omega
    · exact List.pairwise_iff_getElem.mp hμ.1 a b ha' hb' hab
  have hdec_part : IsPartition (decRow μ d) := by
    refine ⟨hL_pw.filter _, fun x hx => ?_⟩
    have hx' : x ≠ 0 := by simpa using (List.mem_filter.mp hx).2
    omega
  refine ⟨hdec_part, ?_⟩
  have hpart_dec : ∀ k : ℕ, 1 ≤ k →
      part (decRow μ d) k = if k = d then part μ d - 1 else part μ k := by
    by_cases h1 : part μ d = 1
    · have hd_eq : d = μ.length := by
        by_contra hne
        have hpos2 : 0 < part μ (d + 1) := part_pos_of_le hμ (by omega) (by omega)
        omega
      have hfilt : decRow μ d = μ.take (d - 1) := by
        change L.filter (· ≠ 0) = μ.take (d - 1)
        have hL_split : L = μ.take (d - 1) ++ [0] := by
          refine List.ext_getElem (by simp [hL_len, hd_eq]; omega) fun k hk1 hk2 => ?_
          have hkμ : k < μ.length := by rw [← hL_len]; exact hk1
          rw [hL_get k hkμ]
          by_cases hkd : k = d - 1
          · subst hkd
            simp [h1, List.getElem_append_right, show (μ.take (d - 1)).length = d - 1 by
              rw [List.length_take]; omega]
          · have hkl : k < d - 1 := by omega
            rw [if_neg hkd, List.getElem_append_left (by rw [List.length_take]; omega),
              List.getElem_take]
        rw [hL_split, List.filter_append]
        have hpos_take : (μ.take (d - 1)).filter (· ≠ 0) = μ.take (d - 1) :=
          List.filter_eq_self.mpr fun x hx => by
            have := hμ.2 x (List.mem_of_mem_take hx)
            simp; omega
        rw [hpos_take]
        simp
      intro k hk
      rw [hfilt]
      by_cases hkd : k = d
      · subst hkd
        rw [if_pos rfl, h1, Nat.sub_self, part_eq_zero_of_gt (by rw [List.length_take]; omega)]
      · rw [if_neg hkd]
        by_cases hkl : k < d
        · unfold part
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_take]; omega),
            List.getElem?_eq_getElem (by omega), List.getElem_take]
        · rw [part_eq_zero_of_gt (by rw [List.length_take]; omega),
            part_eq_zero_of_gt (by omega)]
    · have hfilt : decRow μ d = L :=
        List.filter_eq_self.mpr fun x hx => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          have hkμ : k < μ.length := by rw [← hL_len]; exact hk
          rw [hL_get k hkμ]
          split_ifs
          · simp; omega
          · have := hμ.2 μ[k] (List.getElem_mem hkμ); simp; omega
      intro k hk
      rw [hfilt]
      by_cases hkle : k ≤ μ.length
      · have hpk : part L k = L[k - 1]'(by omega) := by
          simp [part, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show k - 1 < L.length by omega)]
        rw [hpk, hL_get (k - 1) (by omega)]
        by_cases hkd : k = d
        · subst hkd; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hkd, if_neg (by omega), ← hpart_eq (k - 1) (by omega),
            show k - 1 + 1 = k by omega]
      · rw [if_neg (by omega), part_eq_zero_of_gt (by omega), part_eq_zero_of_gt (by omega)]
  ext ⟨i, k⟩
  simp only [mem_boxes_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hi, hk, hip⟩
    rw [hpart_dec k hk] at hip
    by_cases hkd : k = d
    · subst hkd
      rw [if_pos rfl] at hip
      exact ⟨fun h => by have := (Prod.mk.inj h).1; omega, hi, hk, by omega⟩
    · rw [if_neg hkd] at hip
      exact ⟨fun h => hkd (Prod.mk.inj h).2, hi, hk, hip⟩
  · rintro ⟨hne, hi, hk, hip⟩
    refine ⟨hi, hk, ?_⟩
    rw [hpart_dec k hk]
    by_cases hkd : k = d
    · subst hkd
      rw [if_pos rfl]
      have hne1 : i ≠ part μ k := fun h => hne (Prod.ext h rfl)
      omega
    · rw [if_neg hkd]; exact hip

/-! ### Exact box & corner product identities over any field -/

private lemma prod_Icc_telescope {F : Type*} [Field F] (f : ℤ → F) (a b : ℕ) (hab : a ≤ b)
    (hne : ∀ k ∈ Finset.Icc a b, f (k : ℤ) ≠ 0) :
    (∏ k ∈ Finset.Icc (a + 1) b, f ((k : ℤ) - 1) / f (k : ℤ)) = f (a : ℤ) / f (b : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero =>
    simp only [Nat.add_zero] at hne ⊢
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty,
      div_self (hne a (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))]
  | succ m ih =>
    have hsub : ∀ k ∈ Finset.Icc a (a + m), f (k : ℤ) ≠ 0 := fun k hk =>
      hne k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hsplit : Finset.Icc (a + 1) (a + (m + 1)) =
        insert (a + m + 1) (Finset.Icc (a + 1) (a + m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih (Nat.le_add_right a m) hsub]
    have hmid : f ((a + m : ℕ) : ℤ) ≠ 0 := hne (a + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hlast : f ((a + m + 1 : ℕ) : ℤ) ≠ 0 :=
      hne (a + m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcast : ((a + m + 1 : ℕ) : ℤ) - 1 = ((a + m : ℕ) : ℤ) := by omega
    rw [hcast, show a + (m + 1) = a + m + 1 by omega]
    field_simp [hmid, hlast]

private lemma prod_Icc_telescope_inv {F : Type*} [Field F] (f : ℤ → F) (a b : ℕ) (hab : a ≤ b)
    (hne : ∀ k ∈ Finset.Icc a b, f (k : ℤ) ≠ 0) :
    (∏ k ∈ Finset.Icc (a + 1) b, f (k : ℤ) / f ((k : ℤ) - 1)) = f (b : ℤ) / f (a : ℤ) := by
  have h := prod_Icc_telescope f a b hab hne
  have hinv : (∏ k ∈ Finset.Icc (a + 1) b, f (k : ℤ) / f ((k : ℤ) - 1)) =
      (∏ k ∈ Finset.Icc (a + 1) b, f ((k : ℤ) - 1) / f (k : ℤ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ => (inv_div _ _).symm
  rw [hinv, h, inv_div]

/-- Exact box-by-box factorization of a single `W_k` factor, for any field elements `q, t`
satisfying `q^a t^b ≠ 1` for all `(a, b) ≠ (0, 0)`. -/
private lemma factorWk_eq_box_prod {F : Type*} [Field F] {q t : F}
    (hgen : ∀ a b : ℤ, (a, b) ≠ (0, 0) → 1 - q ^ a * t ^ b ≠ 0)
    {μ₀ lam μ : List ℕ} (hμ₀ : IsPartition μ₀) (hlam : IsPartition lam) (hμ : IsPartition μ)
    (hlm : SubPartition lam μ) (hm0 : SubPartition μ μ₀) :
    (∏ i ∈ Finset.Icc 1 (part μ₀ 1),
      ∏ j ∈ Finset.Icc 1 μ₀.length,
        ((1 - q ^ ((i : ℤ) - (part μ j : ℤ)) * t ^ ((conjPart μ₀ i : ℤ) + 1 - (j : ℤ))) *
         (1 - q ^ ((i : ℤ) - (part lam j : ℤ)) * t ^ ((conjPart μ i : ℤ) + 1 - (j : ℤ)))) /
        ((1 - q ^ ((i : ℤ) - (part μ j : ℤ)) * t ^ ((conjPart μ i : ℤ) + 1 - (j : ℤ))) *
         (1 - q ^ ((i : ℤ) - (part lam j : ℤ)) * t ^ ((conjPart μ₀ i : ℤ) + 1 - (j : ℤ))))) =
    ∏ s ∈ boxes μ \ boxes lam,
      ∏ sp ∈ boxes μ₀ \ boxes μ,
        ((1 - q ^ ((sp.1 : ℤ) - (s.1 : ℤ) + 1) * t ^ ((sp.2 : ℤ) - (s.2 : ℤ))) *
         (1 - q ^ ((sp.1 : ℤ) - (s.1 : ℤ)) * t ^ ((sp.2 : ℤ) - (s.2 : ℤ) + 1))) /
        ((1 - q ^ ((sp.1 : ℤ) - (s.1 : ℤ)) * t ^ ((sp.2 : ℤ) - (s.2 : ℤ))) *
         (1 - q ^ ((sp.1 : ℤ) - (s.1 : ℤ) + 1) * t ^ ((sp.2 : ℤ) - (s.2 : ℤ) + 1))) := by
  have hsdiff1 : boxes μ \ boxes lam =
      (Finset.Icc 1 μ₀.length).biUnion fun j =>
        (Finset.Icc (part lam j + 1) (part μ j)).image fun i => (i, j) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, mem_boxes_iff, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj, him⟩, hn⟩
      have hj0 : j ≤ μ₀.length := by
        have him0 : i ≤ part μ₀ j := le_trans him ((subPartition_iff hμ).mp hm0 j hj)
        by_contra hgt
        have := part_eq_zero_of_gt (μ := μ₀) (j := j) (by omega); omega
      have hgt : part lam j < i := by
        by_contra hle; exact hn ⟨hi, hj, by omega⟩
      exact ⟨j, ⟨hj, hj0⟩, i, ⟨by omega, him⟩, rfl, rfl⟩
    · rintro ⟨j', ⟨hj, _⟩, i', ⟨hil, him⟩, rfl, rfl⟩
      exact ⟨⟨by omega, hj, him⟩, fun ⟨_, _, h⟩ => by omega⟩
  have hsdiff2 : boxes μ₀ \ boxes μ =
      (Finset.Icc 1 (part μ₀ 1)).biUnion fun ip =>
        (Finset.Icc (conjPart μ ip + 1) (conjPart μ₀ ip)).image fun jp => (ip, jp) := by
    ext ⟨ip, jp⟩
    simp only [Finset.mem_sdiff, mem_boxes_iff_conj hμ₀, mem_boxes_iff_conj hμ,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj, hc0⟩, hn⟩
      have hip1 : ip ≤ part μ₀ 1 :=
        le_trans ((le_conjPart_iff hμ₀ hi hj).mp hc0) (part_le_part_one hμ₀ hj)
      have hgt : conjPart μ ip < jp := by
        by_contra hle; exact hn ⟨hi, hj, by omega⟩
      exact ⟨ip, ⟨hi, hip1⟩, jp, ⟨by omega, hc0⟩, rfl, rfl⟩
    · rintro ⟨ip', ⟨hi, _⟩, jp', ⟨hcm, hc0⟩, rfl, rfl⟩
      exact ⟨⟨hi, by omega, hc0⟩, fun ⟨_, _, h⟩ => by omega⟩
  rw [hsdiff1, Finset.prod_biUnion]
  · simp_rw [Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).1]
    rw [Finset.prod_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 μ₀.length,
        (∏ x ∈ Finset.Icc (part lam j + 1) (part μ j),
          ∏ sp ∈ boxes μ₀ \ boxes μ,
            ((1 - q ^ ((sp.1 : ℤ) - (x : ℤ) + 1) * t ^ ((sp.2 : ℤ) - (j : ℤ))) *
             (1 - q ^ ((sp.1 : ℤ) - (x : ℤ)) * t ^ ((sp.2 : ℤ) - (j : ℤ) + 1))) /
            ((1 - q ^ ((sp.1 : ℤ) - (x : ℤ)) * t ^ ((sp.2 : ℤ) - (j : ℤ))) *
             (1 - q ^ ((sp.1 : ℤ) - (x : ℤ) + 1) * t ^ ((sp.2 : ℤ) - (j : ℤ) + 1)))) =
        ∏ ip ∈ Finset.Icc 1 (part μ₀ 1),
          ((1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((conjPart μ₀ ip : ℤ) + 1 - (j : ℤ))) *
           (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((conjPart μ ip : ℤ) + 1 - (j : ℤ)))) /
          ((1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((conjPart μ ip : ℤ) + 1 - (j : ℤ))) *
           (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((conjPart μ₀ ip : ℤ) + 1 - (j : ℤ)))) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hlmj : part lam j ≤ part μ j := (subPartition_iff hlam).mp hlm j hj1
      rw [Finset.prod_comm, hsdiff2, Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun ip hip => ?_
        have hip1 : 1 ≤ ip := (Finset.mem_Icc.mp hip).1
        rw [Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).2]
        have hcm0 : conjPart μ ip ≤ conjPart μ₀ ip := by
          by_cases hc : 1 ≤ conjPart μ ip
          · exact (le_conjPart_iff hμ₀ hip1 hc).mpr
              (le_trans ((le_conjPart_iff hμ hip1 hc).mp le_rfl)
                ((subPartition_iff hμ).mp hm0 (conjPart μ ip) hc))
          · omega
        -- For each jp ∈ Icc (conjPart μ ip + 1) (conjPart μ₀ ip), telescope over x
        have hstep_x : ∀ jp ∈ Finset.Icc (conjPart μ ip + 1) (conjPart μ₀ ip),
            (∏ x ∈ Finset.Icc (part lam j + 1) (part μ j),
              ((1 - q ^ ((ip : ℤ) - (x : ℤ) + 1) * t ^ ((jp : ℤ) - (j : ℤ))) *
               (1 - q ^ ((ip : ℤ) - (x : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1))) /
              ((1 - q ^ ((ip : ℤ) - (x : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ))) *
               (1 - q ^ ((ip : ℤ) - (x : ℤ) + 1) * t ^ ((jp : ℤ) - (j : ℤ) + 1)))) =
            ((1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ))) /
             (1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ)))) *
            ((1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1)) /
             (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1))) := by
          intro jp hjp
          have hjp1 : conjPart μ ip < jp := by have := (Finset.mem_Icc.mp hjp).1; omega
          have hne0 : ∀ k ∈ Finset.Icc (part lam j) (part μ j),
              1 - q ^ ((ip : ℤ) - (k : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ)) ≠ 0 := by
            intro k hk
            apply hgen
            intro heq
            have hki : k = ip := by have := (Prod.mk.inj heq).1; omega
            have hjpj : jp = j := by have := (Prod.mk.inj heq).2; omega
            have hpm : ip ≤ part μ j := by rw [← hki]; exact (Finset.mem_Icc.mp hk).2
            have := (le_conjPart_iff hμ hip1 hj1).mpr hpm
            omega
          have hne1 : ∀ k ∈ Finset.Icc (part lam j) (part μ j),
              1 - q ^ ((ip : ℤ) - (k : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1) ≠ 0 := by
            intro k hk
            apply hgen
            intro heq
            have hki : k = ip := by have := (Prod.mk.inj heq).1; omega
            have hjpj : jp + 1 = j := by have := (Prod.mk.inj heq).2; omega
            have hpm : ip ≤ part μ j := by rw [← hki]; exact (Finset.mem_Icc.mp hk).2
            have := (le_conjPart_iff hμ hip1 hj1).mpr hpm
            omega
          have hsplit_prod : ∀ x ∈ Finset.Icc (part lam j + 1) (part μ j),
              ((1 - q ^ ((ip : ℤ) - (x : ℤ) + 1) * t ^ ((jp : ℤ) - (j : ℤ))) *
               (1 - q ^ ((ip : ℤ) - (x : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1))) /
              ((1 - q ^ ((ip : ℤ) - (x : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ))) *
               (1 - q ^ ((ip : ℤ) - (x : ℤ) + 1) * t ^ ((jp : ℤ) - (j : ℤ) + 1))) =
              ((1 - q ^ ((ip : ℤ) - ((x : ℤ) - 1)) * t ^ ((jp : ℤ) - (j : ℤ))) /
               (1 - q ^ ((ip : ℤ) - (x : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ)))) *
              ((1 - q ^ ((ip : ℤ) - (x : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1)) /
               (1 - q ^ ((ip : ℤ) - ((x : ℤ) - 1)) * t ^ ((jp : ℤ) - (j : ℤ) + 1))) := by
            intro x _
            rw [show (ip : ℤ) - ((x : ℤ) - 1) = (ip : ℤ) - (x : ℤ) + 1 by ring, mul_div_mul_comm]
          rw [Finset.prod_congr rfl hsplit_prod, Finset.prod_mul_distrib,
            prod_Icc_telescope (fun z => 1 - q ^ ((ip : ℤ) - z) * t ^ ((jp : ℤ) - (j : ℤ)))
              (part lam j) (part μ j) hlmj hne0,
            prod_Icc_telescope_inv (fun z => 1 - q ^ ((ip : ℤ) - z) * t ^ ((jp : ℤ) - (j : ℤ) + 1))
              (part lam j) (part μ j) hlmj hne1]
        rw [Finset.prod_congr rfl hstep_x, Finset.prod_mul_distrib]
        -- Now telescope over jp ∈ Icc (conjPart μ ip + 1) (conjPart μ₀ ip)
        have hnej_lam : ∀ k ∈ Finset.Icc (conjPart μ ip) (conjPart μ₀ ip),
            1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((k : ℤ) + 1 - (j : ℤ)) ≠ 0 := by
          intro k hk
          apply hgen
          intro heq
          have hip_eq : ip = part lam j := by have := (Prod.mk.inj heq).1; omega
          have hk_eq : k + 1 = j := by have := (Prod.mk.inj heq).2; omega
          have hpm : ip ≤ part μ j := by omega
          have := (le_conjPart_iff hμ hip1 hj1).mpr hpm
          have := (Finset.mem_Icc.mp hk).1
          omega
        have hnej_mu : ∀ k ∈ Finset.Icc (conjPart μ ip) (conjPart μ₀ ip),
            1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((k : ℤ) + 1 - (j : ℤ)) ≠ 0 := by
          intro k hk
          apply hgen
          intro heq
          have hip_eq : ip = part μ j := by have := (Prod.mk.inj heq).1; omega
          have hk_eq : k + 1 = j := by have := (Prod.mk.inj heq).2; omega
          have := (le_conjPart_iff hμ hip1 hj1).mpr (le_of_eq hip_eq)
          have := (Finset.mem_Icc.mp hk).1
          omega
        have hrew1 : ∀ jp ∈ Finset.Icc (conjPart μ ip + 1) (conjPart μ₀ ip),
            (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ))) /
            (1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ))) * 1 =
            (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ (((jp : ℤ) - 1) + 1 - (j : ℤ))) /
            (1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ (((jp : ℤ) - 1) + 1 - (j : ℤ))) := by
          intro jp _; rw [mul_one, show (jp : ℤ) - 1 + 1 - (j : ℤ) = (jp : ℤ) - (j : ℤ) by ring]
        rw [← Finset.prod_mul_distrib]
        have hcomb : ∀ jp ∈ Finset.Icc (conjPart μ ip + 1) (conjPart μ₀ ip),
            ((1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ))) /
             (1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ)))) *
            ((1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1)) /
             (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ) + 1))) =
            ((1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ (((jp : ℤ) - 1) + 1 - (j : ℤ))) /
             (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((jp : ℤ) + 1 - (j : ℤ)))) *
            ((1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) + 1 - (j : ℤ))) /
             (1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ (((jp : ℤ) - 1) + 1 - (j : ℤ)))) := by
          intro jp _
          have e1 : (jp : ℤ) - 1 + 1 - (j : ℤ) = (jp : ℤ) - (j : ℤ) := by ring
          have e2 : (jp : ℤ) + 1 - (j : ℤ) = (jp : ℤ) - (j : ℤ) + 1 := by ring
          rw [e1, e2, div_mul_div_comm, div_mul_div_comm, mul_comm
            (1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ ((jp : ℤ) - (j : ℤ)))]
        rw [Finset.prod_congr rfl hcomb, Finset.prod_mul_distrib,
          prod_Icc_telescope
            (fun z => 1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ (z + 1 - (j : ℤ)))
            (conjPart μ ip) (conjPart μ₀ ip) hcm0 hnej_lam,
          prod_Icc_telescope_inv
            (fun z => 1 - q ^ ((ip : ℤ) - (part μ j : ℤ)) * t ^ (z + 1 - (j : ℤ)))
            (conjPart μ ip) (conjPart μ₀ ip) hcm0 hnej_mu,
          div_mul_div_comm, mul_comm
            (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((conjPart μ ip : ℤ) + 1 - (j : ℤ))),
          mul_comm
            (1 - q ^ ((ip : ℤ) - (part lam j : ℤ)) * t ^ ((conjPart μ₀ ip : ℤ) + 1 - (j : ℤ)))]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, h⟩ := h2
        exact hne (Prod.mk.inj h).1.symm
    rw [Finset.prod_comm, Finset.prod_congr rfl hinner, Finset.prod_comm]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).2.symm

/-- Corner product formula for `Ψ_lam(w)` -/
private lemma psi_eq_corner_prod {F : Type*} [Field F] {q t w : F} {lam : List ℕ}
    (hgen : ∀ a b : ℕ, (a = 0 ∨ b = 0 ∨ (a, b) ∈ boxes lam) →
      1 - q ^ (-(a : ℤ)) * t ^ (-(b : ℤ)) * w ≠ 0)
    (hlam : IsPartition lam) :
    (1 - w) *
      (∏ s ∈ boxes lam,
        ((1 - q ^ (1 - (s.1 : ℤ)) * t ^ (-(s.2 : ℤ)) * w) *
         (1 - q ^ (-(s.1 : ℤ)) * t ^ (1 - (s.2 : ℤ)) * w)) /
        ((1 - q ^ (-(s.1 : ℤ)) * t ^ (-(s.2 : ℤ)) * w) *
         (1 - q ^ (1 - (s.1 : ℤ)) * t ^ (1 - (s.2 : ℤ)) * w))) =
    (∏ a ∈ addCorners lam, (1 - q ^ (1 - (a.1 : ℤ)) * t ^ (1 - (a.2 : ℤ)) * w)) /
    (∏ c ∈ remCorners lam, (1 - q ^ (-(c.1 : ℤ)) * t ^ (-(c.2 : ℤ)) * w)) := by
  unfold boxes
  rw [Finset.prod_biUnion]
  · have hrow : ∀ j ∈ Finset.Icc 1 lam.length,
        (∏ s ∈ (Finset.Icc 1 (part lam j)).image (fun i => (i, j)),
          ((1 - q ^ (1 - (s.1 : ℤ)) * t ^ (-(s.2 : ℤ)) * w) *
           (1 - q ^ (-(s.1 : ℤ)) * t ^ (1 - (s.2 : ℤ)) * w)) /
          ((1 - q ^ (-(s.1 : ℤ)) * t ^ (-(s.2 : ℤ)) * w) *
           (1 - q ^ (1 - (s.1 : ℤ)) * t ^ (1 - (s.2 : ℤ)) * w))) =
        ((1 - t ^ (-(j : ℤ)) * w) / (1 - t ^ (1 - (j : ℤ)) * w)) *
        ((1 - q ^ (-(part lam j : ℤ)) * t ^ (1 - (j : ℤ)) * w) /
         (1 - q ^ (-(part lam j : ℤ)) * t ^ (-(j : ℤ)) * w)) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).1]
      have hrew : ∀ i ∈ Finset.Icc (0 + 1) (part lam j),
          ((1 - q ^ (1 - (i : ℤ)) * t ^ (-(j : ℤ)) * w) *
           (1 - q ^ (-(i : ℤ)) * t ^ (1 - (j : ℤ)) * w)) /
          ((1 - q ^ (-(i : ℤ)) * t ^ (-(j : ℤ)) * w) *
           (1 - q ^ (1 - (i : ℤ)) * t ^ (1 - (j : ℤ)) * w)) =
          ((1 - q ^ (-((i : ℤ) - 1)) * t ^ (-(j : ℤ)) * w) /
           (1 - q ^ (-(i : ℤ)) * t ^ (-(j : ℤ)) * w)) *
          ((1 - q ^ (-(i : ℤ)) * t ^ (1 - (j : ℤ)) * w) /
           (1 - q ^ (-((i : ℤ) - 1)) * t ^ (1 - (j : ℤ)) * w)) := by
        intro i _
        rw [show -((i : ℤ) - 1) = 1 - (i : ℤ) by ring, mul_div_mul_comm]
      change (∏ i ∈ Finset.Icc (0 + 1) (part lam j), _) = _
      rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib,
        prod_Icc_telescope (fun z => 1 - q ^ (-z) * t ^ (-(j : ℤ)) * w)
          0 (part lam j) (Nat.zero_le _) (fun k hk => hgen k j (by
            rcases Nat.eq_zero_or_pos k with rfl | hk1
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ((mem_boxes_iff lam (k, j)).mpr
                ⟨hk1, hj1, (Finset.mem_Icc.mp hk).2⟩)))),
        prod_Icc_telescope_inv (fun z => 1 - q ^ (-z) * t ^ (1 - (j : ℤ)) * w)
          0 (part lam j) (Nat.zero_le _) (fun k hk => by
            have he : 1 - (j : ℤ) = -((j - 1 : ℕ) : ℤ) := by omega
            rw [he]
            refine hgen k (j - 1) ?_
            rcases Nat.eq_zero_or_pos k with rfl | hk1
            · exact Or.inl rfl
            · rcases Nat.eq_zero_or_pos (j - 1) with hj0 | hjp
              · exact Or.inr (Or.inl hj0)
              · exact Or.inr (Or.inr ((mem_boxes_iff lam (k, j - 1)).mpr
                  ⟨hk1, hjp, le_trans (Finset.mem_Icc.mp hk).2
                    (part_anti hlam hjp (by omega))⟩)))]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
      rw [div_mul_div_comm, div_mul_div_comm,
        mul_comm (1 - t ^ (1 - (j : ℤ)) * w)]
    rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib, ← mul_assoc]
    -- Telescope first product over j ∈ Icc 1 lam.length
    have hcol1 : (1 - w) *
        (∏ j ∈ Finset.Icc 1 lam.length,
          (1 - t ^ (-(j : ℤ)) * w) / (1 - t ^ (1 - (j : ℤ)) * w)) =
        1 - t ^ (-(lam.length : ℤ)) * w := by
      have hrew : ∀ j ∈ Finset.Icc (0 + 1) lam.length,
          (1 - t ^ (-(j : ℤ)) * w) / (1 - t ^ (1 - (j : ℤ)) * w) =
          (1 - t ^ (-(j : ℤ)) * w) / (1 - t ^ (-((j : ℤ) - 1)) * w) := by
        intro j _; rw [show -((j : ℤ) - 1) = 1 - (j : ℤ) by ring]
      change (1 - w) * (∏ j ∈ Finset.Icc (0 + 1) lam.length, _) = _
      rw [Finset.prod_congr rfl hrew,
        prod_Icc_telescope_inv (fun z => 1 - t ^ (-z) * w) 0 lam.length (Nat.zero_le _)
          (fun k _ => by simpa using hgen 0 k (Or.inl rfl))]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
      have h1w : 1 - w ≠ 0 := by simpa using hgen 0 0 (Or.inl rfl)
      exact mul_div_cancel₀ _ h1w
    rw [hcol1]
    -- Shift numerator index in second product: j ↦ j+1
    unfold addCorners remCorners
    have hnot_in : (part lam 1 + 1, 1) ∉
        (remRows lam).image (fun j => (part lam (j + 1) + 1, j + 1)) := by
      simp only [remRows, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq]
      rintro ⟨j, ⟨⟨hj1, _⟩, _⟩, _, h⟩; omega
    rw [Finset.prod_insert hnot_in,
      Finset.prod_image fun _ _ _ _ h => Nat.succ.inj (Prod.mk.inj h).2,
      Finset.prod_image fun _ _ _ _ h => (Prod.mk.inj h).2]
    have hexp_top : 1 - ((part lam 1 + 1 : ℕ) : ℤ) = -(part lam 1 : ℤ) := by push_cast; ring
    rw [hexp_top]
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one]
    have hrem_rew :
        (∏ j ∈ remRows lam,
          (1 - q ^ (1 - ((part lam (j + 1) + 1 : ℕ) : ℤ)) *
            t ^ (1 - ((j + 1 : ℕ) : ℤ)) * w)) /
        (∏ j ∈ remRows lam, (1 - q ^ (-(part lam j : ℤ)) * t ^ (-(j : ℤ)) * w)) =
        ∏ j ∈ Finset.Icc 1 lam.length,
          (1 - q ^ (-(part lam (j + 1) : ℤ)) * t ^ (-(j : ℤ)) * w) /
          (1 - q ^ (-(part lam j : ℤ)) * t ^ (-(j : ℤ)) * w) := by
      rw [← Finset.prod_div_distrib]
      have hsimp : ∀ j ∈ remRows lam,
          (1 - q ^ (1 - ((part lam (j + 1) + 1 : ℕ) : ℤ)) *
            t ^ (1 - ((j + 1 : ℕ) : ℤ)) * w) /
          (1 - q ^ (-(part lam j : ℤ)) * t ^ (-(j : ℤ)) * w) =
          (1 - q ^ (-(part lam (j + 1) : ℤ)) * t ^ (-(j : ℤ)) * w) /
          (1 - q ^ (-(part lam j : ℤ)) * t ^ (-(j : ℤ)) * w) := by
        intro j _
        rw [show 1 - ((part lam (j + 1) + 1 : ℕ) : ℤ) = -(part lam (j + 1) : ℤ) by push_cast; ring,
          show 1 - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring]
      rw [Finset.prod_congr rfl hsimp]
      refine Finset.prod_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      simp only [remRows, Finset.mem_filter] at hnot
      have hge : part lam j ≤ part lam (j + 1) := by
        by_contra hlt; exact hnot ⟨hj, by omega⟩
      have hle : part lam (j + 1) ≤ part lam j :=
        part_anti hlam (Finset.mem_Icc.mp hj).1 (by omega)
      have heq : part lam (j + 1) = part lam j := le_antisymm hle hge
      rw [heq, div_self (hgen (part lam j) j (by
        rcases Nat.eq_zero_or_pos (part lam j) with h0 | hp
        · exact Or.inl h0
        · exact Or.inr (Or.inr ((mem_boxes_iff lam _).mpr
            ⟨hp, (Finset.mem_Icc.mp hj).1, le_rfl⟩))))]
    rw [mul_div_assoc, hrem_rew]
    rcases Nat.eq_zero_or_pos lam.length with hL0 | hLpos
    · have hp1 : part lam 1 = 0 := part_eq_zero_of_gt (by omega)
      simp [hL0, hp1]
    · rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hshift_num :
          (1 - t ^ (-(lam.length : ℤ)) * w) *
            (∏ j ∈ Finset.Icc 1 lam.length,
              (1 - q ^ (-(part lam j : ℤ)) * t ^ (1 - (j : ℤ)) * w)) =
          (1 - q ^ (-(part lam 1 : ℤ)) * w) *
            (∏ j ∈ Finset.Icc 1 lam.length,
              (1 - q ^ (-(part lam (j + 1) : ℤ)) * t ^ (-(j : ℤ)) * w)) := by
        set L := lam.length
        have h1 : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have himg : Finset.Icc 2 L = (Finset.Icc 1 (L - 1)).image (· + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_image]
          constructor
          · intro h; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        conv_lhs => rw [h1, Finset.prod_insert (by simp), himg,
          Finset.prod_image fun _ _ _ _ h => Nat.succ.inj h]
        conv_rhs => rw [h2, Finset.prod_insert (by simp; omega)]
        have hpL : part lam (L + 1) = 0 := part_eq_zero_of_gt (by omega)
        rw [hpL]
        simp only [Nat.cast_one, sub_self, zpow_zero, one_mul, Nat.cast_zero, neg_zero]
        have hmid : (∏ x ∈ Finset.Icc 1 (L - 1),
            (1 - q ^ (-(part lam (x + 1) : ℤ)) * t ^ (1 - ((x + 1 : ℕ) : ℤ)) * w)) =
            ∏ x ∈ Finset.Icc 1 (L - 1),
              (1 - q ^ (-(part lam (x + 1) : ℤ)) * t ^ (-(x : ℤ)) * w) :=
          Finset.prod_congr rfl fun x _ => by
            rw [show 1 - ((x + 1 : ℕ) : ℤ) = -(x : ℤ) by push_cast; ring]
        rw [hmid]
        ring
      rw [← mul_div_assoc, hshift_num, mul_div_assoc]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    exact hne (Prod.mk.inj h).2.symm

/-- Normalized circle average `(2π)⁻¹ ∫ θ in 0..2π, h (R * exp (i θ))` -/
private noncomputable def cExp (R θ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_cExp {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖cExp R θ‖ = R := by
  rw [cExp, norm_mul, Complex.norm_of_nonneg hR, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma cExp_ne_zero {R : ℝ} (hR : 0 < R) (θ : ℝ) : cExp R θ ≠ 0 := by
  intro h
  have := norm_cExp (le_of_lt hR) θ
  rw [h, norm_zero] at this
  linarith

private lemma cExp_periodic (R : ℝ) : cExp R (2 * Real.pi) = cExp R 0 := by
  simp [cExp, Complex.exp_two_pi_mul_I]

private lemma continuous_cExp_θ (R : ℝ) : Continuous (fun θ : ℝ => cExp R θ) := by
  unfold cExp
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const))

private lemma hasDerivAt_cExp_r (r θ : ℝ) :
    HasDerivAt (fun x : ℝ => cExp x θ) (Complex.exp ((θ : ℂ) * Complex.I)) r := by
  unfold cExp
  simpa using Complex.ofRealCLM.hasDerivAt.mul_const (Complex.exp ((θ : ℂ) * Complex.I))

private lemma hasDerivAt_cExp_θ (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => cExp r t) (cExp r θ * Complex.I) θ := by
  unfold cExp
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  have h2 := h1.cexp
  simpa [mul_assoc] using h2.const_mul (r : ℂ)

private noncomputable def circleAvg (R : ℝ) (h : ℂ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h (cExp R θ)

/-- Annulus invariance of `circleAvg`: if `h` is complex-differentiable on an open set
containing `{w : ℂ | R₁ ≤ ‖w‖ ∧ ‖w‖ ≤ R₂}` (with `0 < R₁ ≤ R₂`), then
`circleAvg R₂ h = circleAvg R₁ h`. -/
private lemma circleAvg_eq_of_diffOn {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U)
    (hdiff : DifferentiableOn ℂ h U) :
    circleAvg R₂ h = circleAvg R₁ h := by
  unfold circleAvg
  congr 1
  -- Show `r ↦ ∫ θ in 0..2π, h (cExp r θ)` has derivative 0 on `[R₁, R₂]`.
  have hderiv_zero : ∀ r ∈ Set.Icc R₁ R₂,
      HasDerivAt (fun x : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), h (cExp x θ)) 0 r := by
    intro r ⟨hr1, hr2⟩
    have hrpos : 0 < r := lt_of_lt_of_le hR₁ hr1
    -- Compact circle `{w | ‖w‖ = r}` sits inside open `U`; pick small width `δ > 0`.
    have hK : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
    have hKU : Metric.sphere (0 : ℂ) r ⊆ U := fun w hw => by
      rw [mem_sphere_zero_iff_norm] at hw
      exact hsub w (by linarith) (by linarith)
    obtain ⟨δ, hδpos, hthick⟩ := hK.exists_thickening_subset_open hU hKU
    set ε := min (δ / 2) (r / 2)
    have hεpos : 0 < ε := lt_min (half_pos hδpos) (half_pos hrpos)
    have hball_mem : ∀ x : ℝ, |x - r| ≤ ε → ∀ θ : ℝ, cExp x θ ∈ U := by
      intro x hx θ
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨cExp r θ, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_cExp (le_of_lt hrpos)]
      · rw [dist_eq_norm]
        have hsub_eq : cExp x θ - cExp r θ = ((x - r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          simp [cExp, sub_mul]
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have : ε ≤ δ / 2 := min_le_left _ _
        linarith
    have hdiff_deriv : ContinuousOn (deriv h) U :=
      (DifferentiableOn.deriv hdiff hU).continuousOn
    set A : Set ℂ := Metric.closedBall 0 (r + ε) ∩ (Metric.ball 0 (r - ε))ᶜ
    have hA_comp : IsCompact A :=
      (isCompact_closedBall 0 (r + ε)).inter_right Metric.isOpen_ball.isClosed_compl
    have hA_sub : A ⊆ U := by
      intro w ⟨hw1, hw2⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_compl_iff, Metric.mem_ball,
        not_lt] at hw1 hw2
      apply hthick
      rw [Metric.mem_thickening_iff]
      have hw_ne : w ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hw2
        have : ε ≤ r / 2 := min_le_right _ _; linarith
      refine ⟨((r / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hrpos (norm_pos_iff.mpr hw_ne)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
      · have heq : w - ((r / ‖w‖ : ℝ) : ℂ) * w = ((1 - r / ‖w‖ : ℝ) : ℂ) * w := by
          push_cast; ring
        rw [dist_eq_norm, heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          ← abs_of_pos (norm_pos_iff.mpr hw_ne), ← abs_mul, abs_of_pos (norm_pos_iff.mpr hw_ne),
          sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
        have : ε ≤ δ / 2 := min_le_left _ _
        rw [abs_lt]; constructor <;> linarith
    obtain ⟨B, hB⟩ := hA_comp.exists_bound_of_continuousOn (hdiff_deriv.mono hA_sub)
    have hF_deriv : ∀ x ∈ Metric.ball r ε, ∀ θ : ℝ,
        HasDerivAt (fun y : ℝ => h (cExp y θ))
          (deriv h (cExp x θ) * Complex.exp ((θ : ℂ) * I)) x := by
      intro x hx θ
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hmem : cExp x θ ∈ U := hball_mem x (le_of_lt hx) θ
      have hh : HasDerivAt h (deriv h (cExp x θ)) (cExp x θ) :=
        (hdiff.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
      exact hh.comp x (hasDerivAt_cExp_r x θ)
    have hmeas : ∀ᶠ x in nhds r,
        AEStronglyMeasurable (fun θ : ℝ => h (cExp x θ))
          (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds r hεpos) fun x hx => by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact (hdiff.continuousOn.comp (continuous_cExp_θ x).continuousOn
          fun θ _ => hball_mem x (le_of_lt hx) θ).aestronglyMeasurable measurableSet_uIoc
    have hF0 : IntervalIntegrable (fun θ : ℝ => h (cExp r θ)) volume 0 (2 * Real.pi) :=
      (hdiff.continuousOn.comp (continuous_cExp_θ r).continuousOn
        fun θ _ => hball_mem r (by simp [le_of_lt hεpos]) θ).intervalIntegrable
    have hF'0 : AEStronglyMeasurable
        (fun θ : ℝ => deriv h (cExp r θ) * Complex.exp ((θ : ℂ) * I))
        (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
      ((hdiff_deriv.comp (continuous_cExp_θ r).continuousOn
        fun θ _ => hball_mem r (by simp [le_of_lt hεpos]) θ).mul
          (Complex.continuous_exp.comp
            (continuous_ofReal.mul continuous_const)).continuousOn).aestronglyMeasurable
        measurableSet_uIoc
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => B)
      (Metric.ball_mem_nhds r hεpos) hmeas hF0 hF'0
      (Filter.Eventually.of_forall fun θ _ x hx => by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        apply hB (cExp x θ)
        have hxpos : 0 ≤ x := by
          have : ε ≤ r / 2 := min_le_right _ _
          rw [abs_lt] at hx; linarith
        refine ⟨?_, ?_⟩
        · simp only [Metric.mem_closedBall, dist_zero_right, norm_cExp hxpos]
          rw [abs_lt] at hx; linarith
        · simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, norm_cExp hxpos]
          rw [abs_lt] at hx; linarith)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ x hx => hF_deriv x hx θ)
    -- Show `∫ θ in 0..2π, deriv h (cExp r θ) * exp(i θ) = 0` by FTC in `θ`.
    have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv h (cExp r θ) * Complex.exp ((θ : ℂ) * I)) = 0 := by
      have hθ_deriv : ∀ θ : ℝ,
          HasDerivAt (fun t : ℝ => h (cExp r t) / ((r : ℂ) * I))
            (deriv h (cExp r θ) * Complex.exp ((θ : ℂ) * I)) θ := by
        intro θ
        have hmem : cExp r θ ∈ U := hball_mem r (by simp [le_of_lt hεpos]) θ
        have hh := (hdiff.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
        have hc := (hh.comp θ (hasDerivAt_cExp_θ r θ)).div_const ((r : ℂ) * I)
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
        have hce : (cExp r θ * I) / ((r : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
          simp only [cExp]
          field_simp [hr_ne, Complex.I_ne_zero]
        rw [← hce, ← mul_div_assoc]
        exact hc
      have hcont : IntervalIntegrable
          (fun θ : ℝ => deriv h (cExp r θ) * Complex.exp ((θ : ℂ) * I)) volume 0 (2 * Real.pi) :=
        (((hdiff_deriv.comp (continuous_cExp_θ r).continuousOn
          fun θ _ => hball_mem r (by simp [le_of_lt hεpos]) θ).mul
            (Complex.continuous_exp.comp
              (continuous_ofReal.mul continuous_const)).continuousOn).intervalIntegrable)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hθ_deriv θ) hcont,
        cExp_periodic, sub_self]
    rw [hint_eq] at hmain
    exact hmain.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), h (cExp x θ))
    (f' := fun _ => (0 : ℂ))
    (fun x hx => hderiv_zero x (by rwa [Set.uIcc_of_le hR] at hx))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Normalized circle average of `(1 - w / z₀)⁻¹` equals `1` if `R < ‖z₀‖` and `0` if `‖z₀‖ < R` -/
private lemma circleAvg_one_sub_div_lt {R : ℝ} (hR : 0 < R) {z₀ : ℂ} (h : R < ‖z₀‖) :
    circleAvg R (fun w => (1 - w / z₀)⁻¹) = 1 := by
  have hz0 : z₀ ≠ 0 := by intro h0; simp [h0] at h; linarith
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (1 - w / z₀)⁻¹) (Metric.ball 0 ‖z₀‖) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hne : 1 - w / z₀ ≠ 0 := by
      intro heq
      have : w / z₀ = 1 := (sub_eq_zero.mp heq).symm
      have := congr_arg norm this
      rw [norm_div, norm_one, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hz0)] at this
      linarith
    have hd : DifferentiableAt ℂ (fun x : ℂ => 1 - x / z₀) w :=
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const z₀)
    exact (hd.inv hne).differentiableWithinAt
  have heq : ∀ ε : ℝ, 0 < ε → ε ≤ R →
      circleAvg R (fun w => (1 - w / z₀)⁻¹) = circleAvg ε (fun w => (1 - w / z₀)⁻¹) :=
    fun ε hε hεR => circleAvg_eq_of_diffOn hε hεR Metric.isOpen_ball
      (fun w _ hw => by rw [Metric.mem_ball, dist_zero_right]; linarith) hdiff
  apply eq_of_forall_dist_le
  intro δ hδ
  have hcont0 : ContinuousAt (fun w : ℂ => (1 - w / z₀)⁻¹) 0 :=
    (continuousAt_const.sub (continuousAt_id.div_const z₀)).inv₀ (by simp)
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨η, hηpos, hη⟩ := hcont0 δ hδ
  set ε := min R (η / 2)
  have hεpos : 0 < ε := lt_min hR (half_pos hηpos)
  rw [heq ε hεpos (min_le_left _ _), dist_eq_norm]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiff_eq : circleAvg ε (fun w => (1 - w / z₀)⁻¹) - 1 =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 - cExp ε θ / z₀)⁻¹ - 1) := by
    have hi : IntervalIntegrable (fun θ : ℝ => (1 - cExp ε θ / z₀)⁻¹)
        volume 0 (2 * Real.pi) := by
      refine (ContinuousOn.inv₀ ?_ ?_).intervalIntegrable
      · exact continuousOn_const.sub ((continuous_cExp_θ ε).continuousOn.div_const z₀)
      · intro θ _ heq0
        have := congr_arg norm (sub_eq_zero.mp heq0).symm
        rw [norm_div, norm_cExp (le_of_lt hεpos), norm_one,
          div_eq_one_iff_eq (norm_ne_zero_iff.mpr hz0)] at this
        have : ε ≤ R := min_le_left _ _; linarith
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, mul_sub]
    unfold circleAvg
    congr 1
    have hpic : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpi)
    simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    exact (inv_mul_cancel₀ hpic).symm
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_of_nonneg (le_of_lt hpi)]
  have hbound : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ((1 - cExp ε θ / z₀)⁻¹ - 1)‖ ≤
      δ * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    have hd : dist (cExp ε θ) 0 < η := by
      rw [dist_zero_right, norm_cExp (le_of_lt hεpos)]
      have : ε ≤ η / 2 := min_le_right _ _; linarith
    have := hη hd
    simp only [zero_div, sub_zero, inv_one, dist_eq_norm] at this
    exact le_of_lt this
  rw [sub_zero, abs_of_pos hpi] at hbound
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ((1 - cExp ε θ / z₀)⁻¹ - 1)‖
      ≤ (2 * Real.pi)⁻¹ * (δ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hpi))
    _ = δ := by field_simp [ne_of_gt hpi]

private lemma circleAvg_one_sub_div_gt {R : ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) (h : ‖z₀‖ < R) :
    circleAvg R (fun w => (1 - w / z₀)⁻¹) = 0 := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg z₀) h
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (1 - w / z₀)⁻¹) (Metric.closedBall 0 ‖z₀‖)ᶜ := by
    intro w hw
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
    have hne : 1 - w / z₀ ≠ 0 := by
      intro heq
      have := congr_arg norm (sub_eq_zero.mp heq).symm
      rw [norm_div, norm_one, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hz)] at this; linarith
    have hd : DifferentiableAt ℂ (fun x : ℂ => 1 - x / z₀) w :=
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const z₀)
    exact (hd.inv hne).differentiableWithinAt
  apply eq_of_forall_dist_le
  intro δ hδ
  set M := max R (‖z₀‖ * (1 + δ⁻¹))
  have hMR : R ≤ M := le_max_left _ _
  have hMgt : ‖z₀‖ * (1 + δ⁻¹) ≤ M := le_max_right _ _
  rw [← circleAvg_eq_of_diffOn hR hMR Metric.isClosed_closedBall.isOpen_compl
    (fun w hw _ => by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)
    hdiff, dist_zero_right, circleAvg, norm_mul]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [norm_inv, Complex.norm_of_nonneg (le_of_lt hpi)]
  have hbound : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - cExp M θ / z₀)⁻¹‖ ≤
      δ * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_inv]
    have hzpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz
    have hlow : δ⁻¹ ≤ ‖1 - cExp M θ / z₀‖ := by
      have htri : ‖cExp M θ / z₀‖ - ‖(1 : ℂ)‖ ≤ ‖1 - cExp M θ / z₀‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [norm_div, norm_cExp (le_of_lt (lt_of_lt_of_le hR hMR)), norm_one] at htri
      have : 1 + δ⁻¹ ≤ M / ‖z₀‖ := (le_div_iff₀ hzpos).mpr (by linarith)
      linarith
    rw [← inv_inv δ]
    exact inv_anti₀ (inv_pos.mpr hδ) hlow
  rw [sub_zero, abs_of_pos hpi] at hbound
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - cExp M θ / z₀)⁻¹‖
      ≤ (2 * Real.pi)⁻¹ * (δ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hpi))
    _ = δ := by field_simp [ne_of_gt hpi]

/-- Single-simple-pole annulus residue formula: if `R₁ < ‖z₀‖ < R₂` (`0 < R₁`) and `g` is
complex-differentiable on an open set `U` containing `{w | R₁ ≤ ‖w‖ ∧ ‖w‖ ≤ R₂}`, then
`circleAvg R₂ (fun w => g w / (1 - w / z₀)) = circleAvg R₁ (fun w => g w / (1 - w / z₀)) - g z₀`. -/
private lemma circleAvg_simple_pole {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {z₀ : ℂ}
    (h1 : R₁ < ‖z₀‖) (h2 : ‖z₀‖ < R₂) {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U)
    (hdiff : DifferentiableOn ℂ g U) :
    circleAvg R₂ (fun w => g w / (1 - w / z₀)) =
      circleAvg R₁ (fun w => g w / (1 - w / z₀)) - g z₀ := by
  have hz0 : z₀ ≠ 0 := by intro h0; simp [h0] at h1; linarith
  have hzU : z₀ ∈ U := hsub z₀ (le_of_lt h1) (le_of_lt h2)
  set q : ℂ → ℂ := fun w => -z₀ * dslope g z₀ w
  have hq_diff : DifferentiableOn ℂ q U :=
    (differentiableOn_const (-z₀)).mul
      ((Complex.differentiableOn_dslope (hU.mem_nhds hzU)).mpr hdiff)
  have hq_eq : ∀ w : ℂ, w ≠ z₀ → g w / (1 - w / z₀) = q w + g z₀ * (1 - w / z₀)⁻¹ := by
    intro w hw
    simp only [q, dslope_of_ne g hw, slope_def_field]
    have h1w : 1 - w / z₀ ≠ 0 := by
      intro heq; apply hw
      exact (div_eq_one_iff_eq hz0).mp (sub_eq_zero.mp heq).symm
    have hsub_ne : w - z₀ ≠ 0 := sub_ne_zero.mpr hw
    field_simp [hz0, h1w, hsub_ne]
    ring
  have hsplit : ∀ R : ℝ, 0 < R → R ∈ Set.Icc R₁ R₂ → R ≠ ‖z₀‖ →
      circleAvg R (fun w => g w / (1 - w / z₀)) =
        circleAvg R q + g z₀ * circleAvg R (fun w => (1 - w / z₀)⁻¹) := by
    intro R hRpos ⟨ha, hb⟩ hRne
    have hcongr : ∀ θ : ℝ, g (cExp R θ) / (1 - cExp R θ / z₀) =
        q (cExp R θ) + g z₀ * (1 - cExp R θ / z₀)⁻¹ := fun θ =>
      hq_eq _ fun heq => hRne (by rw [← heq, norm_cExp (le_of_lt hRpos)])
    unfold circleAvg
    simp_rw [hcongr]
    have hi1 : IntervalIntegrable (fun θ : ℝ => q (cExp R θ)) volume 0 (2 * Real.pi) :=
      (hq_diff.continuousOn.comp (continuous_cExp_θ R).continuousOn fun θ _ =>
        hsub _ (by rw [norm_cExp (le_of_lt hRpos)]; exact ha)
          (by rw [norm_cExp (le_of_lt hRpos)]; exact hb)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun θ : ℝ => g z₀ * (1 - cExp R θ / z₀)⁻¹)
        volume 0 (2 * Real.pi) :=
      (continuousOn_const.mul (ContinuousOn.inv₀
        (continuousOn_const.sub ((continuous_cExp_θ R).continuousOn.div_const z₀))
        fun θ _ heq => hRne (by
          have h0 : 1 - cExp R θ / z₀ = 0 := heq
          have := (div_eq_one_iff_eq hz0).mp (sub_eq_zero.mp h0).symm
          rw [← this, norm_cExp (le_of_lt hRpos)]))).intervalIntegrable
    rw [intervalIntegral.integral_add hi1 hi2, mul_add]
    congr 1
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
  have hR₂pos : 0 < R₂ := by linarith
  have hR12 : R₁ ≤ R₂ := by linarith
  rw [hsplit R₂ hR₂pos ⟨hR12, le_rfl⟩ (ne_of_gt h2),
    hsplit R₁ hR₁ ⟨le_rfl, hR12⟩ (ne_of_lt h1),
    circleAvg_eq_of_diffOn hR₁ hR12 hU hsub hq_diff,
    circleAvg_one_sub_div_gt hz0 h2, circleAvg_one_sub_div_lt hR₁ h1]
  ring

/-- Iterated normalized torus average over `[0, 2π]^k` -/
private noncomputable def torusAvg : (k : ℕ) → ((Fin k → ℝ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | k + 1, F => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), torusAvg k (fun rest => F (Fin.cons θ rest))

private lemma continuous_torusAvg_param {α : Type*} [TopologicalSpace α] :
    ∀ (k : ℕ) {F : α → (Fin k → ℝ) → ℂ},
      Continuous (fun p : α × (Fin k → ℝ) => F p.1 p.2) →
      Continuous (fun a : α => torusAvg k (F a))
  | 0, F, hF => by
    simp only [torusAvg]
    exact hF.comp (Continuous.prodMk continuous_id continuous_const)
  | k + 1, F, hF => by
    simp only [torusAvg]
    have hinner : Continuous (fun p : (α × ℝ) × (Fin k → ℝ) => F p.1.1 (Fin.cons p.1.2 p.2)) := by
      refine hF.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_snd.comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hc := continuous_torusAvg_param k
      (F := fun (a : α × ℝ) (r : Fin k → ℝ) => F a.1 (Fin.cons a.2 r)) hinner
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a θ => torusAvg k (fun rest => F a (Fin.cons θ rest))) hc 0 (2 * Real.pi))

private lemma torusAvg_congr : ∀ {k : ℕ} {F₁ F₂ : (Fin k → ℝ) → ℂ},
    (∀ θ, F₁ θ = F₂ θ) → torusAvg k F₁ = torusAvg k F₂
  | 0, _, _, h => h Fin.elim0
  | k + 1, _, _, h => by
    simp only [torusAvg]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => torusAvg_congr fun rest => h _

private lemma torusAvg_add : ∀ (k : ℕ) {F₁ F₂ : (Fin k → ℝ) → ℂ},
    Continuous F₁ → Continuous F₂ →
    torusAvg k (fun θ => F₁ θ + F₂ θ) = torusAvg k F₁ + torusAvg k F₂
  | 0, _, _, _, _ => rfl
  | k + 1, F₁, F₂, h1, h2 => by
    simp only [torusAvg]
    have hcons : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := by
      rw [continuous_pi_iff]; intro i
      exact Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
    have hc1 : Continuous (fun θ : ℝ => torusAvg k (fun rest => F₁ (Fin.cons θ rest))) :=
      continuous_torusAvg_param k (h1.comp hcons)
    have hc2 : Continuous (fun θ : ℝ => torusAvg k (fun rest => F₂ (Fin.cons θ rest))) :=
      continuous_torusAvg_param k (h2.comp hcons)
    have hstep : ∀ θ : ℝ, torusAvg k (fun rest => F₁ (Fin.cons θ rest) + F₂ (Fin.cons θ rest)) =
        torusAvg k (fun rest => F₁ (Fin.cons θ rest)) +
        torusAvg k (fun rest => F₂ (Fin.cons θ rest)) := fun θ =>
      torusAvg_add k (h1.comp (hcons.comp (Continuous.prodMk continuous_const continuous_id)))
        (h2.comp (hcons.comp (Continuous.prodMk continuous_const continuous_id)))
    simp_rw [hstep]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      mul_add]

private lemma torusAvg_const_mul : ∀ (k : ℕ) (c : ℂ) (F : (Fin k → ℝ) → ℂ),
    torusAvg k (fun θ => c * F θ) = c * torusAvg k F
  | 0, _, _ => rfl
  | k + 1, c, F => by
    simp only [torusAvg, torusAvg_const_mul k c, intervalIntegral.integral_const_mul,
      mul_left_comm]

private lemma torusAvg_sum : ∀ (k : ℕ) {ι : Type*} (s : Finset ι) (F : ι → (Fin k → ℝ) → ℂ),
    (∀ i ∈ s, Continuous (F i)) →
    torusAvg k (fun θ => ∑ i ∈ s, F i θ) = ∑ i ∈ s, torusAvg k (F i) := by
  classical
  intro k ι s F hF
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ m : ℕ, torusAvg m (fun _ => (0 : ℂ)) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [torusAvg, ih]
    simpa using h0 k
  | insert a s ha ih =>
    have hcont_s : Continuous (fun θ => ∑ i ∈ s, F i θ) :=
      continuous_finsetSum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [torusAvg_add k (hF a (Finset.mem_insert_self a s)) hcont_s,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

private lemma norm_torusAvg_le : ∀ (k : ℕ) {F : (Fin k → ℝ) → ℂ} {B : ℝ},
    0 ≤ B → (∀ θ, ‖F θ‖ ≤ B) → ‖torusAvg k F‖ ≤ B
  | 0, _, _, _, h => h Fin.elim0
  | k + 1, F, B, hB, h => by
    simp only [torusAvg, norm_mul, norm_inv]
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [Complex.norm_of_nonneg (le_of_lt hpi)]
    have hb : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), torusAvg k (fun rest => F (Fin.cons θ rest))‖ ≤
        B * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ =>
        norm_torusAvg_le k hB fun rest => h _
    rw [sub_zero, abs_of_pos hpi] at hb
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          torusAvg k (fun rest => F (Fin.cons θ rest))‖
        ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hpi))
      _ = B := by field_simp [ne_of_gt hpi]

/-- Pull coordinate `j : Fin (k + 1)` out to the innermost integral (Fubini) -/
private lemma torusAvg_extract : ∀ (k : ℕ) (j : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℂ},
    Continuous F →
    torusAvg (k + 1) F = torusAvg k (fun rest =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), F (j.insertNth φ rest))
  | 0, j, F, _ => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp only [torusAvg]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    congr 1; ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
  | k + 1, j, F, hF => by
    have hcons_cont : ∀ (m : ℕ), Continuous
        (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)) := fun m => by
      rw [continuous_pi_iff]; intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · exact continuous_fst
      · exact (continuous_apply l).comp continuous_snd
    refine Fin.cases ?_ (fun j' => ?_) j
    · have hswap : ∀ (m : ℕ) {H : ℝ → (Fin m → ℝ) → ℂ},
          Continuous (fun p : ℝ × (Fin m → ℝ) => H p.1 p.2) →
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), torusAvg m (H φ)) =
          torusAvg m (fun rest => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), H φ rest) := by
        intro m
        induction m with
        | zero => intro H _; rfl
        | succ m ih =>
          intro H hH
          simp only [torusAvg]
          rw [intervalIntegral.integral_const_mul, ← mul_assoc]
          have h2d : Continuous (fun p : ℝ × ℝ =>
              torusAvg m (fun r => H p.1 (Fin.cons p.2 r))) :=
            continuous_torusAvg_param m (hH.comp
              (Continuous.prodMk (continuous_fst.comp continuous_fst)
                ((hcons_cont m).comp (Continuous.prodMk (continuous_snd.comp continuous_fst)
                  continuous_snd))))
          have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
          have hswap2 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi),
              torusAvg m (fun r => H φ (Fin.cons θ r))) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
                torusAvg m (fun r => H φ (Fin.cons θ r)) := by
            simp only [intervalIntegral.integral_of_le hpi0]
            have hint : IntegrableOn (fun p : ℝ × ℝ =>
                torusAvg m (fun r => H p.1 (Fin.cons p.2 r)))
                (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))
                (volume.prod volume) :=
              (h2d.continuousOn.integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            rw [IntegrableOn, ← Measure.prod_restrict] at hint
            exact MeasureTheory.integral_integral_swap hint
          rw [hswap2]
          have hpull : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
                torusAvg m (fun r => H φ (Fin.cons θ r))) =
              ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  torusAvg m (fun r => H φ (Fin.cons θ r)) := by
            rw [intervalIntegral.integral_const_mul, mul_assoc]
          rw [hpull]
          congr 1
          refine intervalIntegral.integral_congr fun θ _ =>
            ih (H := fun φ r => H φ (Fin.cons θ r)) (hH.comp (Continuous.prodMk continuous_fst
              ((hcons_cont m).comp (Continuous.prodMk continuous_const continuous_snd))))
      have hFc : Continuous (fun p : ℝ × (Fin (k + 1) → ℝ) => F (Fin.cons p.1 p.2)) :=
        hF.comp (hcons_cont (k + 1))
      simpa [torusAvg] using hswap (k + 1) (H := fun φ r => F (Fin.cons φ r)) hFc
    · simp only [torusAvg]
      congr 1
      refine intervalIntegral.integral_congr fun θ₀ _ => ?_
      have hsub : Continuous (fun rest : Fin (k + 1) → ℝ => F (Fin.cons θ₀ rest)) :=
        hF.comp ((hcons_cont (k + 1)).comp (Continuous.prodMk continuous_const continuous_id))
      have hih := torusAvg_extract k j' hsub
      simpa only [torusAvg] using hih.trans (torusAvg_congr fun rest => by
        congr 1
        refine intervalIntegral.integral_congr fun φ _ => ?_
        congr 1; ext i
        refine Fin.cases rfl (fun l => ?_) i
        refine j'.succAboveCases (by simp) (fun m => ?_) l
        rw [Fin.cons_succ, Fin.insertNth_apply_succAbove, ← Fin.succ_succAbove_succ,
          Fin.insertNth_apply_succAbove, Fin.cons_succ])

/-- Split `torusAvg (k₁ + k₂)` into nested `torusAvg k₁` and `torusAvg k₂` -/
private lemma torusAvg_append (k₁ k₂ : ℕ) : ∀ (F : (Fin (k₁ + k₂) → ℝ) → ℂ),
    torusAvg (k₁ + k₂) F =
      torusAvg k₁ (fun θ₁ => torusAvg k₂ (fun θ₂ => F (Fin.append θ₁ θ₂))) := by
  induction k₁ with
  | zero =>
    intro F
    have hcast : ∀ (m m' : ℕ) (hm : m = m') (G : (Fin m → ℝ) → ℂ),
        torusAvg m G = torusAvg m' (fun x => G (x ∘ Fin.cast hm)) := by
      rintro m _ rfl G; rfl
    rw [hcast (0 + k₂) k₂ (Nat.zero_add k₂) F]
    refine torusAvg_congr fun θ₂ => ?_
    congr 1; ext i; simp [Fin.append, Fin.addCases]
  | succ k₁ ih =>
    intro F
    have hcast : ∀ (m m' : ℕ) (hm : m = m') (G : (Fin m → ℝ) → ℂ),
        torusAvg m G = torusAvg m' (fun x => G (x ∘ Fin.cast hm)) := by
      rintro m _ rfl G; rfl
    rw [hcast (k₁ + 1 + k₂) ((k₁ + k₂) + 1) (Nat.succ_add k₁ k₂) F]
    simp only [torusAvg]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [ih]
    refine torusAvg_congr fun θ₁ => torusAvg_congr fun θ₂ => ?_
    congr 1; ext ⟨i, hi⟩
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h1 : i < k₁ + 1
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hlt : m < k₁ := by omega
        have hm1 : m + 1 < (k₁ + k₂) + 1 := by omega
        change Fin.append θ₁ θ₂ ⟨m, by omega⟩ = Fin.append (Fin.cons θ θ₁) θ₂ ⟨m + 1, hi⟩
        have hf1 : (⟨m, by omega⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨m, hlt⟩ := rfl
        have hf2 : (⟨m + 1, hi⟩ : Fin (k₁ + 1 + k₂)) =
            Fin.castAdd k₂ (Fin.succ ⟨m, hlt⟩) := rfl
        rw [hf1, hf2, Fin.append_left, Fin.append_left, Fin.cons_succ]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hge : k₁ ≤ m := by omega
        have hlt2 : m - k₁ < k₂ := by omega
        change Fin.append θ₁ θ₂ ⟨m, by omega⟩ = Fin.append (Fin.cons θ θ₁) θ₂ ⟨m + 1, hi⟩
        have hf1 : (⟨m, by omega⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ ⟨m - k₁, hlt2⟩ :=
          Fin.ext (by change m = k₁ + (m - k₁); omega)
        have hf2 : (⟨m + 1, hi⟩ : Fin (k₁ + 1 + k₂)) = Fin.natAdd (k₁ + 1) ⟨m - k₁, hlt2⟩ :=
          Fin.ext (by change m + 1 = k₁ + 1 + (m - k₁); omega)
        rw [hf1, hf2, Fin.append_right, Fin.append_right]

private abbrev PolyQT : Type := MvPolynomial (Fin 2) ℤ

private noncomputable abbrev pQ : PolyQT := MvPolynomial.X 0
private noncomputable abbrev pT : PolyQT := MvPolynomial.X 1
private noncomputable abbrev toRat (P : PolyQT) : RatFuncQT := algebraMap PolyQT RatFuncQT P
private noncomputable def lMon (a b : ℤ) : RatFuncQT := varQ ^ a * varT ^ b

private lemma toRat_ne_zero {P : PolyQT} (hP : P ≠ 0) : toRat P ≠ 0 :=
  by simpa only [map_zero] using (IsFractionRing.injective PolyQT RatFuncQT).ne hP

private lemma pQ_ne_zero : pQ ≠ 0 := MvPolynomial.X_ne_zero 0
private lemma pT_ne_zero : pT ≠ 0 := MvPolynomial.X_ne_zero 1
private lemma varQ_ne_zero : varQ ≠ 0 := toRat_ne_zero pQ_ne_zero
private lemma varT_ne_zero : varT ≠ 0 := toRat_ne_zero pT_ne_zero

private lemma lMon_ne_one {a b : ℤ} (hab : (a, b) ≠ (0, 0)) : 1 - lMon a b ≠ 0 := by
  intro heq
  have h1 : varQ ^ a * varT ^ b = 1 := (sub_eq_zero.mp heq).symm
  -- Clear negative exponents: `pQ ^ a₊ * pT ^ b₊ = pQ ^ a₋ * pT ^ b₋` in `PolyQT`
  set ap := a.toNat; set am := (-a).toNat
  set bp := b.toNat; set bm := (-b).toNat
  have ha : a = (ap : ℤ) - (am : ℤ) := by omega
  have hb : b = (bp : ℤ) - (bm : ℤ) := by omega
  rw [ha, hb, zpow_sub₀ varQ_ne_zero, zpow_sub₀ varT_ne_zero, zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_natCast, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ varQ_ne_zero) (pow_ne_zero _ varT_ne_zero))] at h1
  have hpoly : pQ ^ ap * pT ^ bp = pQ ^ am * pT ^ bm :=
    IsFractionRing.injective PolyQT RatFuncQT (by simpa [varQ, varT, toRat, map_mul, map_pow] using h1)
  have hmon : ∀ u v : ℕ, pQ ^ u * pT ^ v =
      MvPolynomial.monomial (Finsupp.single 0 u + Finsupp.single 1 v) 1 := by
    intro u v
    simp only [pQ, pT, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  rw [hmon, hmon] at hpoly
  have hdeg : (Finsupp.single (0 : Fin 2) ap + Finsupp.single 1 bp : Fin 2 →₀ ℕ) =
      Finsupp.single (0 : Fin 2) am + Finsupp.single 1 bm := by
    have hc := congr_arg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) ap + Finsupp.single 1 bp)) hpoly
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
    split_ifs at hc with h
    · exact h.symm
    · omega
  have hap : ap = am := by simpa using congr_arg (fun d => d 0) hdeg
  have hbp : bp = bm := by simpa using congr_arg (fun d => d 1) hdeg
  exact hab (Prod.ext (by omega) (by omega))

/-- Subring of `Frac(ℤ[q, t])` allowing denominators `q^{e₁} t^{e₂} ∏ (q^a - t^b)` (`a, b ≥ 1`) -/
private def MixedLoc (x : RatFuncQT) : Prop :=
  ∃ (A : PolyQT) (e₁ e₂ : ℕ) (S : List (ℕ × ℕ)),
    (∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
    x * toRat (pQ ^ e₁ * pT ^ e₂ * (S.map fun p => pQ ^ p.1 - pT ^ p.2).prod) = toRat A

private lemma mixedLoc_of_poly (A : PolyQT) : MixedLoc (toRat A) :=
  ⟨A, 0, 0, [], fun _ h => False.elim (List.not_mem_nil h), by simp [toRat]⟩

private lemma mixedLoc_one : MixedLoc 1 := by
  simpa [toRat] using mixedLoc_of_poly 1

private lemma mixedLoc_mul {x y : RatFuncQT} (hx : MixedLoc x) (hy : MixedLoc y) :
    MixedLoc (x * y) := by
  obtain ⟨Ax, ex1, ex2, Sx, hSx, hxeq⟩ := hx
  obtain ⟨Ay, ey1, ey2, Sy, hSy, hyeq⟩ := hy
  refine ⟨Ax * Ay, ex1 + ey1, ex2 + ey2, Sx ++ Sy, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hSx p h
    · exact hSy p h
  · rw [List.map_append, List.prod_append, pow_add, pow_add]
    have hsplit : pQ ^ ex1 * pQ ^ ey1 * (pT ^ ex2 * pT ^ ey2) *
        ((Sx.map fun p => pQ ^ p.1 - pT ^ p.2).prod *
         (Sy.map fun p => pQ ^ p.1 - pT ^ p.2).prod) =
        (pQ ^ ex1 * pT ^ ex2 * (Sx.map fun p => pQ ^ p.1 - pT ^ p.2).prod) *
        (pQ ^ ey1 * pT ^ ey2 * (Sy.map fun p => pQ ^ p.1 - pT ^ p.2).prod) := by ring
    rw [hsplit, show toRat _ = toRat _ * toRat _ from map_mul _ _ _,
      mul_mul_mul_comm, hxeq, hyeq, ← map_mul]

private lemma mixedLoc_prod {ι : Type*} (s : Finset ι) (f : ι → RatFuncQT)
    (hf : ∀ i ∈ s, MixedLoc (f i)) : MixedLoc (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mixedLoc_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mixedLoc_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mixedLoc_add {x y : RatFuncQT} (hx : MixedLoc x) (hy : MixedLoc y) :
    MixedLoc (x + y) := by
  obtain ⟨Ax, ex1, ex2, Sx, hSx, hxeq⟩ := hx
  obtain ⟨Ay, ey1, ey2, Sy, hSy, hyeq⟩ := hy
  set Dx := pQ ^ ex1 * pT ^ ex2 * (Sx.map fun p => pQ ^ p.1 - pT ^ p.2).prod
  set Dy := pQ ^ ey1 * pT ^ ey2 * (Sy.map fun p => pQ ^ p.1 - pT ^ p.2).prod
  refine ⟨Ax * Dy + Ay * Dx, ex1 + ey1, ex2 + ey2, Sx ++ Sy, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hSx p h
    · exact hSy p h
  · rw [List.map_append, List.prod_append, pow_add, pow_add]
    have hsplit : pQ ^ ex1 * pQ ^ ey1 * (pT ^ ex2 * pT ^ ey2) *
        ((Sx.map fun p => pQ ^ p.1 - pT ^ p.2).prod *
         (Sy.map fun p => pQ ^ p.1 - pT ^ p.2).prod) = Dx * Dy := by
      simp only [Dx, Dy]; ring
    rw [hsplit, show toRat (Dx * Dy) = toRat Dx * toRat Dy from map_mul _ _ _,
      add_mul, ← mul_assoc x, hxeq,
      show y * (toRat Dx * toRat Dy) = (y * toRat Dy) * toRat Dx by ring, hyeq]
    simp only [toRat, map_add, map_mul]

private lemma mixedLoc_sum {ι : Type*} (s : Finset ι) (f : ι → RatFuncQT)
    (hf : ∀ i ∈ s, MixedLoc (f i)) : MixedLoc (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [toRat] using mixedLoc_of_poly 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mixedLoc_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mixedLoc_one_sub_lMon (a b : ℤ) : MixedLoc (1 - lMon a b) := by
  set ap := a.toNat; set am := (-a).toNat
  set bp := b.toNat; set bm := (-b).toNat
  have ha : a = (ap : ℤ) - (am : ℤ) := by omega
  have hb : b = (bp : ℤ) - (bm : ℤ) := by omega
  refine ⟨pQ ^ am * pT ^ bm - pQ ^ ap * pT ^ bp, am, bm, [],
    fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  simp only [List.map_nil, List.prod_nil, mul_one, lMon, ha, hb,
    zpow_sub₀ varQ_ne_zero, zpow_sub₀ varT_ne_zero, zpow_natCast, sub_mul, one_mul,
    div_mul_div_comm]
  have hden : varQ ^ am * varT ^ bm ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ varQ_ne_zero) (pow_ne_zero _ varT_ne_zero)
  have hcast : toRat (pQ ^ am * pT ^ bm) = varQ ^ am * varT ^ bm := by
    simp [toRat, varQ, varT]
  rw [hcast, div_mul_cancel₀ _ hden]
  simp [toRat, varQ, varT]

private lemma mixedLoc_inv_one_sub_lMon_mixed {a b : ℤ} (h : a * b < 0) :
    MixedLoc (1 - lMon a b)⁻¹ := by
  by_cases ha : 0 < a
  · have hb : b < 0 := by nlinarith
    set u := a.toNat; set v := (-b).toNat
    have hau : a = (u : ℤ) := by omega
    have hbv : b = -(v : ℤ) := by omega
    have h1sub : 1 - lMon a b = -toRat (pQ ^ u - pT ^ v) / varT ^ v := by
      rw [lMon, hau, hbv, zpow_natCast, zpow_neg, zpow_natCast]
      have htv : varT ^ v ≠ 0 := pow_ne_zero _ varT_ne_zero
      have hcast : toRat (pQ ^ u - pT ^ v) = varQ ^ u - varT ^ v := by
        simp [toRat, varQ, varT]
      rw [hcast]; field_simp [htv]; ring
    have hne : 1 - lMon a b ≠ 0 := lMon_ne_one (by intro hh; have := (Prod.mk.inj hh).1; omega)
    refine ⟨-pT ^ v, 0, 0, [(u, v)], ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨by omega, by omega⟩
    · simp only [pow_zero, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
      have hpne : toRat (pQ ^ u - pT ^ v) ≠ 0 := fun h0 => hne (by rw [h1sub, h0]; simp)
      rw [h1sub, inv_div, div_neg, neg_mul, div_mul_cancel₀ _ hpne]
      simp [toRat, varT]
  · have ha' : a < 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt ha) with hlt | rfl
      · exact hlt
      · simp at h
    have hb : 0 < b := by nlinarith
    set u := (-a).toNat; set v := b.toNat
    have hau : a = -(u : ℤ) := by omega
    have hbv : b = (v : ℤ) := by omega
    have h1sub : 1 - lMon a b = toRat (pQ ^ u - pT ^ v) / varQ ^ u := by
      rw [lMon, hau, hbv, zpow_neg, zpow_natCast, zpow_natCast]
      have hqu : varQ ^ u ≠ 0 := pow_ne_zero _ varQ_ne_zero
      have hcast : toRat (pQ ^ u - pT ^ v) = varQ ^ u - varT ^ v := by
        simp [toRat, varQ, varT]
      rw [hcast]; field_simp [hqu]
    have hne : 1 - lMon a b ≠ 0 := lMon_ne_one (by intro hh; have := (Prod.mk.inj hh).1; omega)
    refine ⟨pQ ^ u, 0, 0, [(u, v)], ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨by omega, by omega⟩
    · simp only [pow_zero, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
      have hpne : toRat (pQ ^ u - pT ^ v) ≠ 0 := fun h0 => hne (by rw [h1sub, h0]; simp)
      rw [h1sub, inv_div, div_mul_cancel₀ _ hpne]
      simp [toRat, varQ]

/-- Gaussian binomial polynomial `qBinom h k X = ∏_{u=1}^k (1 - X^{h+u}) / ∏_{u=1}^k (1 - X^u)` -/
private noncomputable def qBinom (X : PolyQT) : ℕ → ℕ → PolyQT
  | _, 0 => 1
  | 0, _ + 1 => 1
  | h + 1, k + 1 => qBinom X h (k + 1) + X ^ (h + 1) * qBinom X (h + 1) k

private lemma qBinom_spec (X : PolyQT) : ∀ (h k : ℕ),
    (∏ u ∈ Finset.Icc 1 k, (1 - X ^ u)) * qBinom X h k =
      ∏ u ∈ Finset.Icc 1 k, (1 - X ^ (h + u))
  | h, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom]
  | h + 1, k + 1 => by
    have ih1 := qBinom_spec X h (k + 1)
    have ih2 := qBinom_spec X (h + 1) k
    have hsplit_k : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_1 : Finset.Icc 1 (k + 1) = insert 1 ((Finset.Icc 1 k).image (· + 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hu
        rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨u - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨v, hv, rfl⟩) <;> omega
    have hshift : (∏ u ∈ Finset.Icc 1 (k + 1), (1 - X ^ (h + u))) =
        (1 - X ^ (h + 1)) * ∏ v ∈ Finset.Icc 1 k, (1 - X ^ (h + 1 + v)) := by
      rw [hsplit_1, Finset.prod_insert (by simp),
        Finset.prod_image fun _ _ _ _ he => Nat.succ.inj he]
      congr 1
      exact Finset.prod_congr rfl fun v _ => by rw [show h + (v + 1) = h + 1 + v by omega]
    simp only [qBinom, mul_add]
    rw [ih1, hshift]
    conv_lhs =>
      arg 2
      rw [hsplit_k, Finset.prod_insert (by simp),
        show (1 - X ^ (k + 1)) * (∏ u ∈ Finset.Icc 1 k, (1 - X ^ u)) *
            (X ^ (h + 1) * qBinom X (h + 1) k) =
          (1 - X ^ (k + 1)) * X ^ (h + 1) *
            ((∏ u ∈ Finset.Icc 1 k, (1 - X ^ u)) * qBinom X (h + 1) k) by ring,
        ih2]
    conv_rhs => rw [hsplit_k, Finset.prod_insert (by simp)]
    have hpow : X ^ (k + 1) * X ^ (h + 1) = X ^ (h + 1 + (k + 1)) := by
      rw [← pow_add, show k + 1 + (h + 1) = h + 1 + (k + 1) by omega]
    calc (1 - X ^ (h + 1)) * (∏ v ∈ Finset.Icc 1 k, (1 - X ^ (h + 1 + v))) +
          (1 - X ^ (k + 1)) * X ^ (h + 1) * (∏ u ∈ Finset.Icc 1 k, (1 - X ^ (h + 1 + u)))
        = (1 - X ^ (k + 1) * X ^ (h + 1)) *
            (∏ u ∈ Finset.Icc 1 k, (1 - X ^ (h + 1 + u))) := by ring
      _ = (1 - X ^ (h + 1 + (k + 1))) *
            (∏ u ∈ Finset.Icc 1 k, (1 - X ^ (h + 1 + u))) := by rw [hpow]

private lemma mixedLoc_axis_Q (h k : ℕ) :
    MixedLoc ((∏ u ∈ Finset.Icc 1 k, (1 - lMon ((h + u : ℕ) : ℤ) 0)) /
      (∏ u ∈ Finset.Icc 1 k, (1 - lMon (u : ℤ) 0))) := by
  have hden : (∏ u ∈ Finset.Icc 1 k, (1 - lMon (u : ℤ) 0)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => lMon_ne_one fun heq => by
      have := (Finset.mem_Icc.mp hu).1; have := (Prod.mk.inj heq).1; omega
  have heq : (∏ u ∈ Finset.Icc 1 k, (1 - lMon ((h + u : ℕ) : ℤ) 0)) /
      (∏ u ∈ Finset.Icc 1 k, (1 - lMon (u : ℤ) 0)) = toRat (qBinom pQ h k) := by
    rw [div_eq_iff hden, mul_comm]
    have hsp := (congr_arg (algebraMap PolyQT RatFuncQT) (qBinom_spec pQ h k)).symm
    simp only [map_mul, map_prod, map_sub, map_one, map_pow] at hsp
    simpa only [lMon, zpow_natCast, zpow_zero, mul_one, pQ, varQ, toRat] using hsp
  rw [heq]; exact mixedLoc_of_poly _

private lemma mixedLoc_axis_T (h k : ℕ) :
    MixedLoc ((∏ u ∈ Finset.Icc 1 k, (1 - lMon 0 ((h + u : ℕ) : ℤ))) /
      (∏ u ∈ Finset.Icc 1 k, (1 - lMon 0 (u : ℤ)))) := by
  have hden : (∏ u ∈ Finset.Icc 1 k, (1 - lMon 0 (u : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => lMon_ne_one fun heq => by
      have := (Finset.mem_Icc.mp hu).1; have := (Prod.mk.inj heq).2; omega
  have heq : (∏ u ∈ Finset.Icc 1 k, (1 - lMon 0 ((h + u : ℕ) : ℤ))) /
      (∏ u ∈ Finset.Icc 1 k, (1 - lMon 0 (u : ℤ))) = toRat (qBinom pT h k) := by
    rw [div_eq_iff hden, mul_comm]
    have hsp := (congr_arg (algebraMap PolyQT RatFuncQT) (qBinom_spec pT h k)).symm
    simp only [map_mul, map_prod, map_sub, map_one, map_pow] at hsp
    simpa only [lMon, zpow_natCast, zpow_zero, one_mul, pT, varT, toRat] using hsp
  rw [heq]; exact mixedLoc_of_poly _

/-! ### Section 3A-cont: Single-step skew product belongs to `MixedLoc` -/

private lemma col_next_addCorner {lam : List ℕ} (hlam : IsPartition lam) {c : ℕ × ℕ}
    (hc : c ∈ remCorners lam) :
    (c.1 + 1, conjPart lam (c.1 + 1) + 1) ∈ addCorners lam := by
  have hc' := (mem_remCorners_iff hlam c).mp hc
  have hcb := (mem_boxes_iff lam c).mp hc'.1
  set j₀ := conjPart lam (c.1 + 1)
  rcases Nat.eq_zero_or_pos j₀ with hj0 | hjpos
  · have hlt : part lam 1 < c.1 + 1 := by
      by_contra hge
      have : 1 ≤ j₀ := (le_conjPart_iff hlam (by omega) le_rfl).mpr (by omega)
      omega
    have hle : c.1 ≤ part lam 1 := le_trans hcb.2.2 (part_le_part_one hlam hcb.2.1)
    have heq : c.1 = part lam 1 := by omega
    rw [hj0, zero_add, heq]
    exact Finset.mem_insert_self _ _
  · have hp_ge : c.1 + 1 ≤ part lam j₀ := (le_conjPart_iff hlam (by omega) hjpos).mp le_rfl
    have hp_lt : part lam (j₀ + 1) < c.1 + 1 := by
      by_contra hge
      have : j₀ + 1 ≤ j₀ := (le_conjPart_iff hlam (by omega) (by omega)).mpr (by omega)
      omega
    have hj_lt : j₀ < c.2 := by
      by_contra hge
      exact hc'.2.1 ((mem_boxes_iff_conj hlam (c.1 + 1, c.2)).mpr ⟨by dsimp; omega, hcb.2.1, by dsimp; omega⟩)
    have hp_ge2 : c.1 ≤ part lam (j₀ + 1) :=
      le_trans hcb.2.2 (part_anti hlam (by omega) (by omega))
    have hp_eq : part lam (j₀ + 1) = c.1 := by omega
    have hjlen : j₀ ≤ lam.length := by
      by_contra hgt
      have := part_eq_zero_of_gt (μ := lam) (j := j₀) (by omega); omega
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j₀, ?_, by rw [hp_eq]⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjpos, hjlen⟩, by omega⟩

private lemma row_next_addCorner {lam : List ℕ} {c : ℕ × ℕ} (hc : c ∈ remCorners lam) :
    (part lam (c.2 + 1) + 1, c.2 + 1) ∈ addCorners lam := by
  obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp hc
  have hj2 : c.2 = j := (Prod.mk.inj hcj).2.symm
  rw [hj2]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

private lemma remCorner_fst {lam : List ℕ} {c : ℕ × ℕ} (hc : c ∈ remCorners lam) :
    c.1 = part lam c.2 ∧ part lam (c.2 + 1) < c.1 := by
  obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp hc
  obtain ⟨hc1, hc2⟩ := Prod.mk.inj hcj
  rw [← hc1, ← hc2]
  exact ⟨rfl, (Finset.mem_filter.mp hj).2⟩

private lemma remCorner_snd {lam : List ℕ} (hlam : IsPartition lam) {c : ℕ × ℕ}
    (hc : c ∈ remCorners lam) :
    c.2 = conjPart lam c.1 ∧ conjPart lam (c.1 + 1) < c.2 := by
  have hc' := (mem_remCorners_iff hlam c).mp hc
  have hcb := (mem_boxes_iff_conj hlam c).mp hc'.1
  have h1 : c.2 = conjPart lam c.1 := by
    by_contra hne
    exact hc'.2.2 ((mem_boxes_iff_conj hlam (c.1, c.2 + 1)).mpr ⟨hcb.1, by dsimp; omega, by dsimp; omega⟩)
  have h2 : conjPart lam (c.1 + 1) < c.2 := by
    by_contra hge
    exact hc'.2.1 ((mem_boxes_iff_conj hlam (c.1 + 1, c.2)).mpr ⟨by dsimp; omega, hcb.2.1, by dsimp; omega⟩)
  exact ⟨h1, h2⟩

private lemma skewProd_mixedLoc {lam μ : List ℕ} (hlam : IsPartition lam) (hμ : IsPartition μ) :
    MixedLoc (∏ sp ∈ boxes μ \ boxes lam,
      (∏ a ∈ addCorners lam,
        (1 - lMon ((sp.1 : ℤ) + 1 - (a.1 : ℤ)) ((sp.2 : ℤ) + 1 - (a.2 : ℤ)))) /
      (∏ c ∈ remCorners lam,
        (1 - lMon ((sp.1 : ℤ) - (c.1 : ℤ)) ((sp.2 : ℤ) - (c.2 : ℤ))))) := by
  set D := boxes μ \ boxes lam
  set Nset := addCorners lam ×ˢ D
  set Mset := remCorners lam ×ˢ D
  set fn : (ℕ × ℕ) × (ℕ × ℕ) → RatFuncQT := fun p =>
    1 - lMon ((p.2.1 : ℤ) + 1 - (p.1.1 : ℤ)) ((p.2.2 : ℤ) + 1 - (p.1.2 : ℤ))
  set fd : (ℕ × ℕ) × (ℕ × ℕ) → RatFuncQT := fun p =>
    1 - lMon ((p.2.1 : ℤ) - (p.1.1 : ℤ)) ((p.2.2 : ℤ) - (p.1.2 : ℤ))
  have hrew : (∏ sp ∈ D, (∏ a ∈ addCorners lam, fn (a, sp)) /
      (∏ c ∈ remCorners lam, fd (c, sp))) =
      (∏ p ∈ Nset, fn p) / (∏ p ∈ Mset, fd p) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · rw [Finset.prod_product, Finset.prod_comm]
    · rw [Finset.prod_product, Finset.prod_comm]
  rw [hrew]
  have hfd_ne : ∀ p ∈ Mset, fd p ≠ 0 := by
    intro ⟨c, sp⟩ hp
    apply lMon_ne_one
    intro heq
    have hc : c ∈ boxes lam := ((mem_remCorners_iff hlam c).mp (Finset.mem_product.mp hp).1).1
    have hsp : sp ∉ boxes lam := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    dsimp only at heq
    have heq' : sp = c := Prod.ext (by have := (Prod.mk.inj heq).1; omega)
      (by have := (Prod.mk.inj heq).2; omega)
    exact hsp (heq' ▸ hc)
  -- Partition `Mset` into 4 subsets: positive quadrant `Mpos`, row `Mrow`, col `Mcol`, mixed `Mmix`
  set Mpos := Mset.filter fun p => p.1.1 < p.2.1 ∧ p.1.2 < p.2.2
  set Mrow := Mset.filter fun p => p.2.2 = p.1.2
  set Mcol := Mset.filter fun p => p.2.1 = p.1.1
  set Mmix := ((Mset \ Mpos) \ Mrow) \ Mcol
  -- Corresponding 3 disjoint subsets of `Nset`
  let φpos : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    ((part lam (p.1.2 + 1) + 1, p.1.2 + 1), (p.2.1 - p.1.1 + part lam (p.1.2 + 1), p.2.2))
  set Npos := Mpos.image φpos
  set Nrow := (remCorners lam).biUnion fun c =>
    (Finset.Icc (c.1 + 1) (part μ c.2)).image fun ip =>
      ((part lam (c.2 + 1) + 1, c.2 + 1), (ip, c.2))
  set Ncol := (remCorners lam).biUnion fun c =>
    (Finset.Icc (c.2 + 1) (conjPart μ c.1)).image fun jp =>
      ((c.1 + 1, conjPart lam (c.1 + 1) + 1), (c.1, jp))
  have hφ_maps : ∀ p ∈ Mpos, φpos p ∈ Nset ∧ fn (φpos p) = fd p ∧
      0 < (φpos p).2.1 + 1 - (φpos p).1.1 ∧ 0 < (φpos p).2.2 + 1 - (φpos p).1.2 := by
    intro ⟨c, sp⟩ hp
    obtain ⟨hm, h1, h2⟩ := Finset.mem_filter.mp hp
    dsimp only at h1 h2
    obtain ⟨hc, hsp⟩ := Finset.mem_product.mp hm
    obtain ⟨hc_eq, hc_lt⟩ := remCorner_fst hc
    dsimp only at hc_eq hc_lt
    have hsp_b := (mem_boxes_iff μ sp).mp (Finset.mem_sdiff.mp hsp).1
    have hnew_in : (sp.1 - c.1 + part lam (c.2 + 1), sp.2) ∈ D := by
      refine Finset.mem_sdiff.mpr ⟨(mem_boxes_iff μ _).mpr ⟨by dsimp; omega, hsp_b.2.1, by dsimp; omega⟩, ?_⟩
      rw [mem_boxes_iff]
      intro ⟨_, _, hle⟩
      dsimp only at hle
      have hanti : part lam sp.2 ≤ part lam (c.2 + 1) := part_anti hlam (by omega) (by omega)
      omega
    refine ⟨Finset.mem_product.mpr ⟨row_next_addCorner hc, hnew_in⟩, ?_, by dsimp [φpos]; omega, by dsimp [φpos]; omega⟩
    simp only [fn, fd, φpos]
    congr 2 <;> omega
  have hφ_inj : Set.InjOn φpos Mpos := by
    intro ⟨c₁, s₁⟩ h1 ⟨c₂, s₂⟩ h2 heq
    dsimp only [φpos] at heq
    obtain ⟨ha, hs⟩ := Prod.mk.inj heq
    have hd : c₁.2 = c₂.2 := by have := (Prod.mk.inj ha).2; omega
    have hc1 : c₁.1 = c₂.1 := by
      rw [(remCorner_fst (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1,
        (remCorner_fst (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).1, hd]
    have hlt1 := (Finset.mem_filter.mp h1).2.1
    have hlt2 := (Finset.mem_filter.mp h2).2.1
    have hs2 : s₁.2 = s₂.2 := (Prod.mk.inj hs).2
    have hs1 : s₁.1 = s₂.1 := by
      have h1 : s₁.1 - c₁.1 + part lam (c₁.2 + 1) = s₂.1 - c₂.1 + part lam (c₂.2 + 1) := (Prod.mk.inj hs).1
      rw [hd, hc1] at h1; dsimp only at hlt1 hlt2; omega
    exact Prod.ext (Prod.ext hc1 hd) (Prod.ext hs1 hs2)
  have hNpos_sub : Npos ⊆ Nset := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact (hφ_maps p hp).1
  have hNrow_sub : Nrow ⊆ Nset := by
    intro q hq
    simp only [Nrow, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hq
    obtain ⟨c, hc, ip, ⟨hip1, hip2⟩, rfl⟩ := hq
    obtain ⟨hc1, _⟩ := remCorner_fst hc
    have hcb := (mem_boxes_iff lam c).mp ((mem_remCorners_iff hlam c).mp hc).1
    refine Finset.mem_product.mpr ⟨row_next_addCorner hc, Finset.mem_sdiff.mpr ?_⟩
    exact ⟨(mem_boxes_iff μ _).mpr ⟨by dsimp; omega, hcb.2.1, hip2⟩,
      fun hb => by have := ((mem_boxes_iff lam _).mp hb).2.2; dsimp only at this; dsimp only at *; omega⟩
  have hNcol_sub : Ncol ⊆ Nset := by
    intro q hq
    simp only [Ncol, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hq
    obtain ⟨c, hc, jp, ⟨hjp1, hjp2⟩, rfl⟩ := hq
    obtain ⟨hc2, _⟩ := remCorner_snd hlam hc
    have hcb := (mem_boxes_iff_conj hlam c).mp ((mem_remCorners_iff hlam c).mp hc).1
    refine Finset.mem_product.mpr ⟨col_next_addCorner hlam hc, Finset.mem_sdiff.mpr ?_⟩
    exact ⟨(mem_boxes_iff_conj hμ _).mpr ⟨hcb.1, by dsimp; omega, hjp2⟩,
      fun hb => by have := ((mem_boxes_iff_conj hlam _).mp hb).2.2; dsimp only at this; dsimp only at *; omega⟩
  -- Pairwise disjointness of `Npos`, `Nrow`, `Ncol` by exponent signs.
  have hdisj_pr : Disjoint Npos Nrow := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    have hpos2 := (hφ_maps p hp).2.2.2
    simp only [Nrow, Finset.mem_biUnion, Finset.mem_image] at h2
    obtain ⟨c, _, ip, _, heq⟩ := h2
    rw [← heq] at hpos2; simp at hpos2
  have hdisj_pc : Disjoint Npos Ncol := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    have hpos1 := (hφ_maps p hp).2.2.1
    simp only [Ncol, Finset.mem_biUnion, Finset.mem_image] at h2
    obtain ⟨c, _, jp, _, heq⟩ := h2
    rw [← heq] at hpos1; simp at hpos1
  have hdisj_rc : Disjoint Nrow Ncol := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Nrow, Ncol, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at h1 h2
    obtain ⟨c₁, hc₁, ip, ⟨hip1, _⟩, rfl⟩ := h1
    obtain ⟨c₂, _, jp, _, heq⟩ := h2
    have hlt := (remCorner_fst hc₁).2
    have ha1 := (Prod.mk.inj (Prod.mk.inj heq).1).1
    have hs1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
    omega
  -- Pairwise disjointness of `Mpos`, `Mrow`, `Mcol`
  have hM_pr : Disjoint Mpos Mrow := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
  have hM_pc : Disjoint Mpos Mcol := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hM_rc : Disjoint Mrow Mcol := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases p with ⟨c, sp⟩
    have hr : sp.2 = c.2 := (Finset.mem_filter.mp h1).2
    have hcc : sp.1 = c.1 := (Finset.mem_filter.mp h2).2
    have hm := (Finset.mem_filter.mp h1).1
    have heq : sp = c := Prod.ext hcc hr
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hm).2).2
      (heq ▸ ((mem_remCorners_iff hlam c).mp (Finset.mem_product.mp hm).1).1)
  -- Split numerator and denominator products.
  set Nrem := ((Nset \ Npos) \ Nrow) \ Ncol
  have hN_prod : (∏ p ∈ Nset, fn p) =
      (∏ p ∈ Npos, fn p) * (∏ p ∈ Nrow, fn p) * (∏ p ∈ Ncol, fn p) * (∏ p ∈ Nrem, fn p) := by
    have h1 : Npos ∪ Nrow ∪ Ncol ⊆ Nset :=
      Finset.union_subset (Finset.union_subset hNpos_sub hNrow_sub) hNcol_sub
    have hrem : Nrem = Nset \ (Npos ∪ Nrow ∪ Ncol) := by
      ext x; simp only [Nrem, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
    rw [hrem, ← Finset.prod_union hdisj_pr,
      ← Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_pc, hdisj_rc⟩),
      ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h1]
  have hM_prod : (∏ p ∈ Mset, fd p) =
      (∏ p ∈ Mpos, fd p) * (∏ p ∈ Mrow, fd p) * (∏ p ∈ Mcol, fd p) * (∏ p ∈ Mmix, fd p) := by
    have h1 : Mpos ∪ Mrow ∪ Mcol ⊆ Mset :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hrem : Mmix = Mset \ (Mpos ∪ Mrow ∪ Mcol) := by
      ext x; simp only [Mmix, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
    rw [hrem, ← Finset.prod_union hM_pr,
      ← Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hM_pc, hM_rc⟩),
      ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h1]
  rw [hN_prod, hM_prod]
  have hsplit4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : RatFuncQT,
      (a1 * a2 * a3 * a4) / (b1 * b2 * b3 * b4) =
        (a1 / b1) * (a2 / b2) * (a3 / b3) * a4 * b4⁻¹ := by
    intros; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hsplit4]
  refine mixedLoc_mul (mixedLoc_mul (mixedLoc_mul (mixedLoc_mul ?_ ?_) ?_) ?_) ?_
  · -- 1) Positive quadrant: exact 1-to-1 cancellation = 1.
    have heq : (∏ p ∈ Npos, fn p) = ∏ p ∈ Mpos, fd p := by
      rw [Finset.prod_image hφ_inj]
      exact Finset.prod_congr rfl fun p hp => (hφ_maps p hp).2.1
    have hne : (∏ p ∈ Mpos, fd p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => hfd_ne p (Finset.filter_subset _ _ hp)
    rw [heq, div_self hne]; exact mixedLoc_one
  · -- 2) Row axis: product of `qBinom` in `q`.
    have hMrow_eq : Mrow = (remCorners lam).biUnion fun c =>
        (Finset.Icc (c.1 + 1) (part μ c.2)).image fun ip => (c, (ip, c.2)) := by
      ext ⟨c, ⟨ip, jp⟩⟩
      simp only [Mrow, Mset, D, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hc, hμb, hlamb⟩, rfl⟩
        have hc1 := (remCorner_fst hc).1
        have hmb := (mem_boxes_iff μ _).mp hμb
        have hgt : c.1 < ip := by
          by_contra hle; exact hlamb ((mem_boxes_iff lam _).mpr ⟨hmb.1, hmb.2.1, show ip ≤ part lam c.2 by omega⟩)
        exact ⟨c, hc, ip, ⟨by omega, hmb.2.2⟩, rfl, rfl, rfl⟩
      · rintro ⟨c', hc, ip', ⟨hip1, hip2⟩, rfl, rfl, rfl⟩
        have hc1 := (remCorner_fst hc).1
        have hcb := (mem_boxes_iff lam c').mp ((mem_remCorners_iff hlam c').mp hc).1
        exact ⟨⟨hc, (mem_boxes_iff μ _).mpr ⟨by omega, hcb.2.1, hip2⟩,
          fun hb => by have : ip' ≤ part lam c'.2 := ((mem_boxes_iff lam _).mp hb).2.2; omega⟩, rfl⟩
    rw [Finset.prod_biUnion (by
        intro c₁ hc₁ c₂ hc₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro q h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
        have hd : c₁.2 = c₂.2 := by have := (Prod.mk.inj (Prod.mk.inj he).1).2; omega
        exact hne (Prod.ext (by rw [(remCorner_fst hc₁).1, (remCorner_fst hc₂).1, hd]) hd)),
      hMrow_eq, Finset.prod_biUnion (by
        intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro q h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
        exact hne (Prod.mk.inj he).1.symm),
      ← Finset.prod_div_distrib]
    refine mixedLoc_prod _ _ fun c hc => ?_
    rw [Finset.prod_image fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).1,
      Finset.prod_image fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).1]
    set h := c.1 - part lam (c.2 + 1)
    set k := part μ c.2 - c.1
    have hlt := (remCorner_fst hc).2
    have himg : Finset.Icc (c.1 + 1) (part μ c.2) = (Finset.Icc 1 k).image (c.1 + ·) := by
      ext ip; simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hi; exact ⟨ip - c.1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨u, hu, rfl⟩; omega
    rw [himg, Finset.prod_image fun _ _ _ _ he => Nat.add_left_cancel he,
      Finset.prod_image fun _ _ _ _ he => Nat.add_left_cancel he]
    have hn_eq : ∀ u ∈ Finset.Icc 1 k,
        fn ((part lam (c.2 + 1) + 1, c.2 + 1), (c.1 + u, c.2)) =
          1 - lMon ((h + u : ℕ) : ℤ) 0 := fun u _ => by
      simp only [fn]; congr 2 <;> omega
    have hd_eq : ∀ u ∈ Finset.Icc 1 k, fd (c, (c.1 + u, c.2)) = 1 - lMon (u : ℤ) 0 :=
      fun u _ => by simp only [fd]; congr 2 <;> omega
    rw [Finset.prod_congr rfl hn_eq, Finset.prod_congr rfl hd_eq]
    exact mixedLoc_axis_Q h k
  · -- 3) Column axis: product of `qBinom` in `t`.
    have hMcol_eq : Mcol = (remCorners lam).biUnion fun c =>
        (Finset.Icc (c.2 + 1) (conjPart μ c.1)).image fun jp => (c, (c.1, jp)) := by
      ext ⟨c, ⟨ip, jp⟩⟩
      simp only [Mcol, Mset, D, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hc, hμb, hlamb⟩, rfl⟩
        have hc2 := (remCorner_snd hlam hc).1
        have hmb := (mem_boxes_iff_conj hμ _).mp hμb
        have hgt : c.2 < jp := by
          by_contra hle; exact hlamb ((mem_boxes_iff_conj hlam _).mpr ⟨hmb.1, hmb.2.1, show jp ≤ conjPart lam c.1 by omega⟩)
        exact ⟨c, hc, jp, ⟨by omega, hmb.2.2⟩, rfl, rfl, rfl⟩
      · rintro ⟨c', hc, jp', ⟨hjp1, hjp2⟩, rfl, rfl, rfl⟩
        have hc2 := (remCorner_snd hlam hc).1
        have hcb := (mem_boxes_iff_conj hlam c').mp ((mem_remCorners_iff hlam c').mp hc).1
        exact ⟨⟨hc, (mem_boxes_iff_conj hμ _).mpr ⟨hcb.1, by omega, hjp2⟩,
          fun hb => by have : jp' ≤ conjPart lam c'.1 := ((mem_boxes_iff_conj hlam _).mp hb).2.2; omega⟩, rfl⟩
    rw [Finset.prod_biUnion (by
        intro c₁ hc₁ c₂ hc₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro q h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
        have hi : c₁.1 = c₂.1 := by have := (Prod.mk.inj (Prod.mk.inj he).1).1; omega
        exact hne (Prod.ext hi (by
          rw [(remCorner_snd hlam hc₁).1, (remCorner_snd hlam hc₂).1, hi]))),
      hMcol_eq, Finset.prod_biUnion (by
        intro c₁ _ c₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro q h1 h2; simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
        exact hne (Prod.mk.inj he).1.symm),
      ← Finset.prod_div_distrib]
    refine mixedLoc_prod _ _ fun c hc => ?_
    rw [Finset.prod_image fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2,
      Finset.prod_image fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2]
    set h := c.2 - conjPart lam (c.1 + 1)
    set k := conjPart μ c.1 - c.2
    have hlt := (remCorner_snd hlam hc).2
    have himg : Finset.Icc (c.2 + 1) (conjPart μ c.1) = (Finset.Icc 1 k).image (c.2 + ·) := by
      ext jp; simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hj; exact ⟨jp - c.2, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨u, hu, rfl⟩; omega
    rw [himg, Finset.prod_image fun _ _ _ _ he => Nat.add_left_cancel he,
      Finset.prod_image fun _ _ _ _ he => Nat.add_left_cancel he]
    have hn_eq : ∀ u ∈ Finset.Icc 1 k,
        fn ((c.1 + 1, conjPart lam (c.1 + 1) + 1), (c.1, c.2 + u)) =
          1 - lMon 0 ((h + u : ℕ) : ℤ) := fun u _ => by
      simp only [fn]; congr 2 <;> omega
    have hd_eq : ∀ u ∈ Finset.Icc 1 k, fd (c, (c.1, c.2 + u)) = 1 - lMon 0 (u : ℤ) :=
      fun u _ => by simp only [fd]; congr 2 <;> omega
    rw [Finset.prod_congr rfl hn_eq, Finset.prod_congr rfl hd_eq]
    exact mixedLoc_axis_T h k
  · -- 4) Remaining numerator factors
    exact mixedLoc_prod _ _ fun _ _ => mixedLoc_one_sub_lMon _ _
  · -- 5) Remaining denominator factors: strictly mixed signs.
    rw [← Finset.prod_inv_distrib]
    refine mixedLoc_prod _ _ fun p hp => ?_
    rcases p with ⟨c, sp⟩
    simp only [Mmix, Mpos, Mrow, Mcol, Finset.mem_sdiff, Finset.mem_filter] at hp
    obtain ⟨⟨⟨hm, hnpos⟩, hnrow⟩, hncol⟩ := hp
    have hcb : c ∈ boxes lam := ((mem_remCorners_iff hlam c).mp (Finset.mem_product.mp hm).1).1
    obtain ⟨hsp_μ, hsp_nlam⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hm).2
    have hspb := (mem_boxes_iff μ sp).mp hsp_μ
    have hnot_le : ¬ (sp.1 ≤ c.1 ∧ sp.2 ≤ c.2) := fun ⟨h1, h2⟩ =>
      hsp_nlam (boxes_down hlam hspb.1 hspb.2.1 h1 h2 hcb)
    dsimp only [fd]
    apply mixedLoc_inv_one_sub_lMon_mixed
    by_cases h1 : c.1 < sp.1
    · have h2 : sp.2 < c.2 := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
        · exact hnrow ⟨hm, heq.symm⟩
        · exact hnpos ⟨hm, h1, hlt⟩
      exact mul_neg_of_pos_of_neg (show (0 : ℤ) < (sp.1 : ℤ) - (c.1 : ℤ) by omega) (show (sp.2 : ℤ) - (c.2 : ℤ) < 0 by omega)
    · have h1' : sp.1 < c.1 := by
        rcases eq_or_lt_of_le (Nat.le_of_not_lt h1) with heq | hlt
        · exact False.elim (hncol ⟨hm, heq⟩)
        · exact hlt
      have h2' : c.2 < sp.2 := by
        by_contra hle
        exact hnot_le ⟨le_of_lt h1', Nat.le_of_not_lt hle⟩
      exact mul_neg_of_neg_of_pos (show (sp.1 : ℤ) - (c.1 : ℤ) < 0 by omega) (show (0 : ℤ) < (sp.2 : ℤ) - (c.2 : ℤ) by omega)

/-- Evaluate `P ∈ ℤ[q, t]` at `(z₁, z₂) ∈ ℂ²` -/
private noncomputable def evalC (P : PolyQT) (z₁ z₂ : ℂ) : ℂ :=
  MvPolynomial.aeval (![z₁, z₂]) P

private lemma evalC_add (P Q : PolyQT) (z₁ z₂ : ℂ) :
    evalC (P + Q) z₁ z₂ = evalC P z₁ z₂ + evalC Q z₁ z₂ := map_add _ P Q

private lemma evalC_mul (P Q : PolyQT) (z₁ z₂ : ℂ) :
    evalC (P * Q) z₁ z₂ = evalC P z₁ z₂ * evalC Q z₁ z₂ := map_mul _ P Q

private lemma evalC_pQ (z₁ z₂ : ℂ) : evalC pQ z₁ z₂ = z₁ := by simp [evalC, pQ]
private lemma evalC_pT (z₁ z₂ : ℂ) : evalC pT z₁ z₂ = z₂ := by simp [evalC, pT]

private lemma evalC_eq_sum (P : PolyQT) (z₁ z₂ : ℂ) :
    evalC P z₁ z₂ = ∑ d ∈ P.support, ((MvPolynomial.coeff d P : ℤ) : ℂ) * z₁ ^ d 0 * z₂ ^ d 1 := by
  unfold evalC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  simp [mul_assoc]

/-- Homogenized polynomial `V^D * f(U / V) = ∑_{i=0}^D f.coeff i * U^i * V^{D - i}` -/
private noncomputable def homogPoly (f : ℤ[X]) (U V : PolyQT) : PolyQT :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    MvPolynomial.C (f.coeff i) * U ^ i * V ^ (f.natDegree - i)

private lemma evalC_homogPoly (f : ℤ[X]) (U V : PolyQT) (z₁ z₂ : ℂ) (hv : evalC V z₁ z₂ ≠ 0) :
    evalC (homogPoly f U V) z₁ z₂ =
      evalC V z₁ z₂ ^ f.natDegree *
        Polynomial.aeval (evalC U z₁ z₂ / evalC V z₁ z₂) f := by
  unfold homogPoly evalC
  simp only [map_sum, map_mul, map_pow]
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  set u : ℂ := MvPolynomial.aeval (![z₁, z₂]) U
  set v : ℂ := MvPolynomial.aeval (![z₁, z₂]) V
  have hc : MvPolynomial.aeval (![z₁, z₂]) (MvPolynomial.C (f.coeff i) : PolyQT) =
      ((f.coeff i : ℤ) : ℂ) := by simp
  rw [hc, zsmul_eq_mul]
  have hv_split : v ^ f.natDegree = v ^ i * v ^ (f.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [div_pow, hv_split]
  have hvi : v ^ i ≠ 0 := pow_ne_zero i hv
  field_simp [hvi]

private lemma homogPoly_mul (f g : ℤ[X]) (hf : f ≠ 0) (hg : g ≠ 0) (U V : PolyQT) :
    homogPoly (f * g) U V = homogPoly f U V * homogPoly g U V := by
  -- Both sides equal `∑_{i, j} f_i g_j U^{i+j} V^{deg f + deg g - (i+j)}`
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := Polynomial.natDegree_mul hf hg
  unfold homogPoly
  rw [hdeg, Finset.sum_mul_sum]
  symm
  calc ∑ i ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (g.natDegree + 1),
        (MvPolynomial.C (f.coeff i) * U ^ i * V ^ (f.natDegree - i)) *
        (MvPolynomial.C (g.coeff j) * U ^ j * V ^ (g.natDegree - j))
      = ∑ p ∈ Finset.range (f.natDegree + 1) ×ˢ Finset.range (g.natDegree + 1),
          MvPolynomial.C (f.coeff p.1 * g.coeff p.2) * U ^ (p.1 + p.2) *
            V ^ (f.natDegree + g.natDegree - (p.1 + p.2)) := by
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun ⟨i, j⟩ hp => ?_
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hsub : (f.natDegree - i) + (g.natDegree - j) =
            f.natDegree + g.natDegree - (i + j) := by omega
        rw [map_mul, pow_add, ← hsub, pow_add]
        ring
    _ = ∑ k ∈ Finset.range (f.natDegree + g.natDegree + 1),
          MvPolynomial.C ((f * g).coeff k) * U ^ k * V ^ (f.natDegree + g.natDegree - k) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
          (t := Finset.range (f.natDegree + g.natDegree + 1))
          (fun ⟨i, j⟩ hp => by
            simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hcoeff : (f * g).coeff k =
            ∑ p ∈ (Finset.range (f.natDegree + 1) ×ˢ Finset.range (g.natDegree + 1)).filter
              (fun p => p.1 + p.2 = k), f.coeff p.1 * g.coeff p.2 := by
          rw [Polynomial.coeff_mul]
          symm
          refine Finset.sum_subset (fun ⟨i, j⟩ hp => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            exact Finset.mem_antidiagonal.mpr hp.2) fun ⟨i, j⟩ hij hnot => ?_
          rw [Finset.mem_antidiagonal] at hij
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hij, and_true] at hnot
          by_cases hi : i < f.natDegree + 1
          · have hj : g.natDegree < j := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
          · have hi' : f.natDegree < i := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi', zero_mul]
        rw [hcoeff, map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ hp => ?_
        have heq : i + j = k := (Finset.mem_filter.mp hp).2
        rw [heq]

/-- `U^g - V^g = ∏_{m ∈ g.divisors} homogPoly (cyclotomic m ℤ) U V` for `g ≥ 1` -/
private lemma pow_sub_pow_eq_prod_homog_cyclotomic {g : ℕ} (hg : 1 ≤ g) (U V : PolyQT) :
    U ^ g - V ^ g = ∏ m ∈ g.divisors, homogPoly (Polynomial.cyclotomic m ℤ) U V := by
  have hprod : (∏ m ∈ g.divisors, Polynomial.cyclotomic m ℤ) = X ^ g - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hg ℤ
  have hmul : ∀ (s : Finset ℕ), (∀ m ∈ s, Polynomial.cyclotomic m ℤ ≠ 0) →
      homogPoly (∏ m ∈ s, Polynomial.cyclotomic m ℤ) U V =
        ∏ m ∈ s, homogPoly (Polynomial.cyclotomic m ℤ) U V := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [homogPoly]
    | insert a s ha ih =>
      have hne_a : Polynomial.cyclotomic a ℤ ≠ 0 := hs a (Finset.mem_insert_self a s)
      have hne_s : (∏ m ∈ s, Polynomial.cyclotomic m ℤ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm => hs m (Finset.mem_insert_of_mem hm)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, homogPoly_mul _ _ hne_a hne_s,
        ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))]
  rw [← hmul g.divisors fun m _ => (Polynomial.cyclotomic.monic m ℤ).ne_zero, hprod]
  -- Compute `homogPoly (X^g - 1) U V = U^g - V^g`
  have hdeg : (X ^ g - (1 : ℤ[X])).natDegree = g := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow g
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
  unfold homogPoly
  rw [hdeg]
  have hsplit : Finset.range (g + 1) = insert g (insert 0 (Finset.Icc 1 (g - 1))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hmid : ∑ i ∈ Finset.Icc 1 (g - 1),
      MvPolynomial.C ((X ^ g - (1 : ℤ[X])).coeff i) * U ^ i * V ^ (g - i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hi2 := (Finset.mem_Icc.mp hi).2
      have hc : (X ^ g - (1 : ℤ[X])).coeff i = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
          if_neg (by omega), if_neg (by omega), sub_zero]
      simp [hc]
  rw [hmid, add_zero, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_one,
    if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]
  simp [sub_eq_add_neg]

/-- If `f ∈ ℤ[X]` vanishes at `ζ_m = exp(2pri / m)` (`m ≥ 1`), then `cyclotomic m ℤ ∣ f` -/
private lemma cyclotomic_dvd_of_eval_zeta {m : ℕ} (hm : 1 ≤ m) {f : ℤ[X]}
    (hf : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) f = 0) :
    Polynomial.cyclotomic m ℤ ∣ f := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic m ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hprim (by omega)).symm
  have haeval_q : Polynomial.aeval ζ (Polynomial.map (algebraMap ℤ ℚ) f) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hf
  have hdvd_q : Polynomial.cyclotomic m ℚ ∣ Polynomial.map (algebraMap ℤ ℚ) f := by
    rw [← hmin]; exact minpoly.dvd ℚ ζ haeval_q
  obtain ⟨gq, hgq⟩ := hdvd_q
  exact (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (Polynomial.cyclotomic m ℤ) f
    (Polynomial.cyclotomic.monic m ℤ).isPrimitive).mpr ⟨gq, by simpa using hgq⟩

/-- Divisibility along the curve `(q(ρ), t(ρ)) = (ζ_m^y ρ^{-b₀}, ζ_m^x ρ^{-a₀})` where
`a₀, b₀ ≥ 1`, `a₀ * y - b₀ * x = 1`, `m ≥ 1`: if `P ∈ ℤ[q, t]` vanishes on `(0, 1)` along
this curve, then `homogPoly (cyclotomic m ℤ) (q^{a₀}) (t^{b₀}) ∣ P` in `ℤ[q, t]`. -/
private lemma homog_cyclotomic_dvd_of_curve_zero {a₀ b₀ m : ℕ} (ha : 1 ≤ a₀) (hb : 1 ≤ b₀)
    (hm : 1 ≤ m) {x y : ℤ} (hbez : (a₀ : ℤ) * y - (b₀ : ℤ) * x = 1) {P : PolyQT}
    (hzero : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      evalC P (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ y * ((ρ : ℂ) ^ b₀)⁻¹)
        (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ x * ((ρ : ℂ) ^ a₀)⁻¹) = 0) :
    homogPoly (Polynomial.cyclotomic m ℤ) (pQ ^ a₀) (pT ^ b₀) ∣ P := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  -- Step 1: Univariate polynomial in `u = ρ⁻¹` vanishes for all `u > 1`, so each weighted
  -- homogeneous coefficient `k = b₀ * d 0 + a₀ * d 1` vanishes.
  have hslice : ∀ k : ℕ,
      (∑ d ∈ P.support.filter (fun d => b₀ * d 0 + a₀ * d 1 = k),
        ((P.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ))) = 0 := by
    let wt : (Fin 2 →₀ ℕ) → ℕ := fun d => b₀ * d 0 + a₀ * d 1
    set K := P.support.sup wt
    set g : ℂ[X] := ∑ k ∈ Finset.range (K + 1),
      Polynomial.C (∑ d ∈ P.support.filter (fun d => wt d = k),
        ((P.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ))) * X ^ k
    have hg_eval : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → g.eval ((ρ : ℂ)⁻¹) = 0 := by
      intro ρ hρ0 hρ1
      rw [Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Finset.sum_mul]
      rw [← hzero ρ hρ0 hρ1, evalC_eq_sum,
        ← Finset.sum_fiberwise_of_maps_to (g := wt)
          (t := Finset.range (K + 1)) (fun d hd =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := wt) hd)))]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d hd => ?_
      have hdk : b₀ * d 0 + a₀ * d 1 = k := (Finset.mem_filter.mp hd).2
      have hz1 : (ζ ^ y * ((ρ : ℂ) ^ b₀)⁻¹) ^ d 0 =
          ζ ^ (y * (d 0 : ℤ)) * ((ρ : ℂ) ^ (b₀ * d 0))⁻¹ := by
        rw [mul_pow, ← zpow_natCast (ζ ^ y), ← zpow_mul, inv_pow, ← pow_mul]
      have hz2 : (ζ ^ x * ((ρ : ℂ) ^ a₀)⁻¹) ^ d 1 =
          ζ ^ (x * (d 1 : ℤ)) * ((ρ : ℂ) ^ (a₀ * d 1))⁻¹ := by
        rw [mul_pow, ← zpow_natCast (ζ ^ x), ← zpow_mul, inv_pow, ← pow_mul]
      have hrpow : ((ρ : ℂ) ^ (b₀ * d 0))⁻¹ * ((ρ : ℂ) ^ (a₀ * d 1))⁻¹ = ((ρ : ℂ)⁻¹) ^ k := by
        rw [← mul_inv, ← pow_add, hdk, inv_pow]
      symm
      calc ((P.coeff d : ℤ) : ℂ) * (ζ ^ y * ((ρ : ℂ) ^ b₀)⁻¹) ^ d 0 *
            (ζ ^ x * ((ρ : ℂ) ^ a₀)⁻¹) ^ d 1
          = ((P.coeff d : ℤ) : ℂ) * (ζ ^ (y * (d 0 : ℤ)) * ζ ^ (x * (d 1 : ℤ))) *
              (((ρ : ℂ) ^ (b₀ * d 0))⁻¹ * ((ρ : ℂ) ^ (a₀ * d 1))⁻¹) := by
            rw [hz1, hz2]; ring
        _ = ((P.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ)) * ((ρ : ℂ)⁻¹) ^ k := by
            rw [← zpow_add₀ hζ_ne, hrpow]
    have hg_zero : g = 0 := by
      by_contra hne
      have hinf : Set.Infinite ((fun n : ℕ => (((n + 2 : ℕ) : ℝ) : ℂ)) '' Set.univ) :=
        Set.infinite_univ.image fun a _ b _ h => by
          have h1 : ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) := Complex.ofReal_injective h
          exact Nat.add_right_cancel (Nat.cast_injective h1)
      refine hinf ((g.roots.toFinset.finite_toSet).subset ?_)
      rintro _ ⟨n, _, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hlt1 : (((n + 2 : ℕ) : ℝ))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
      simpa using hg_eval (((n + 2 : ℕ) : ℝ)⁻¹) hpos hlt1
    intro k
    by_cases hk : k < K + 1
    · have hc : g.coeff k = 0 := by rw [hg_zero, Polynomial.coeff_zero]
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte] at hc
      exact hc
    · have hemp : P.support.filter (fun d => b₀ * d 0 + a₀ * d 1 = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd heq
        have := Finset.le_sup (f := wt) hd
        change b₀ * d 0 + a₀ * d 1 ≤ K at this
        omega
      rw [hemp, Finset.sum_empty]
  let wt : (Fin 2 →₀ ℕ) → ℕ := fun d => b₀ * d 0 + a₀ * d 1
  set K := P.support.sup wt
  have hP_decomp : P = ∑ k ∈ Finset.range (K + 1),
      ∑ d ∈ P.support.filter (fun d => wt d = k),
        MvPolynomial.C (P.coeff d) * pQ ^ d 0 * pT ^ d 1 := by
    conv_lhs => rw [P.as_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt)
      (t := Finset.range (K + 1)) (fun d hd =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := wt) hd)))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    have hsub : d.support ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.prod_subset hsub (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fin.prod_univ_two, mul_assoc]
  rw [hP_decomp]
  refine Finset.dvd_sum fun k _ => ?_
  set Sk := P.support.filter fun d => wt d = k
  by_cases hSk : Sk.Nonempty
  · have hcop : Nat.Coprime a₀ b₀ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : ((Nat.gcd a₀ b₀ : ℕ) : ℤ) ∣ (a₀ : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a₀ b₀)
      have hd2 : ((Nat.gcd a₀ b₀ : ℕ) : ℤ) ∣ (b₀ : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a₀ b₀)
      have hd : ((Nat.gcd a₀ b₀ : ℕ) : ℤ) ∣ 1 := by
        rw [← hbez]; exact dvd_sub (hd1.mul_right y) (hd2.mul_right x)
      exact_mod_cast Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hd
    set i₀ := (Sk.image (fun d : Fin 2 →₀ ℕ => d 0)).min' (hSk.image _)
    obtain ⟨d₀, hd₀, hi₀_eq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Sk.image fun d : Fin 2 →₀ ℕ => d 0) (hSk.image _))
    set j₀ := d₀ 1
    have hd₀_k : b₀ * i₀ + a₀ * j₀ = k := by
      have hk0 : b₀ * d₀ 0 + a₀ * d₀ 1 = k := (Finset.mem_filter.mp hd₀).2
      have hi₀' : d₀ 0 = i₀ := hi₀_eq
      rw [← hi₀']; exact hk0
    have hparam : ∀ d ∈ Sk, ∃ r : ℕ, r * b₀ ≤ j₀ ∧ d 0 = i₀ + r * a₀ ∧ d 1 = j₀ - r * b₀ := by
      intro d hd
      have hdk : b₀ * d 0 + a₀ * d 1 = k := (Finset.mem_filter.mp hd).2
      have hge : i₀ ≤ d 0 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem (fun d : Fin 2 →₀ ℕ => d 0) hd)
      have hle_j : d 1 ≤ j₀ := by
        by_contra hgt
        have : b₀ * i₀ + a₀ * j₀ < b₀ * d 0 + a₀ * d 1 := by nlinarith
        omega
      have heq_mul : b₀ * (d 0 - i₀) = a₀ * (j₀ - d 1) := by
        rw [Nat.mul_sub, Nat.mul_sub]; omega
      have hdvd : a₀ ∣ d 0 - i₀ := hcop.dvd_of_dvd_mul_left ⟨j₀ - d 1, heq_mul⟩
      obtain ⟨r, hr⟩ := hdvd
      have hj : j₀ - d 1 = r * b₀ := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < a₀ by omega)
        calc a₀ * (j₀ - d 1) = b₀ * (a₀ * r) := by rw [← heq_mul, hr]
          _ = a₀ * (r * b₀) := by ring
      have hr' : d 0 - i₀ = r * a₀ := by rw [hr, mul_comm]
      exact ⟨r, by omega, by omega, by omega⟩
    set Rmax := j₀ / b₀
    set f : ℤ[X] := ∑ r ∈ Finset.range (Rmax + 1),
      Polynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm ![i₀ + r * a₀, j₀ - r * b₀])) * X ^ r
    have hrewrite : (∑ d ∈ Sk, MvPolynomial.C (P.coeff d) * pQ ^ d 0 * pT ^ d 1) =
        pQ ^ i₀ * pT ^ (j₀ - f.natDegree * b₀) * homogPoly f (pQ ^ a₀) (pT ^ b₀) := by
      have hf_deg : f.natDegree ≤ Rmax := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
        have hr' : r ≤ Rmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ r) hr'
      have hf_mul_le : f.natDegree * b₀ ≤ j₀ :=
        le_trans (Nat.mul_le_mul_right b₀ hf_deg) (Nat.div_mul_le_self j₀ b₀)
      have hf_coeff : ∀ r : ℕ, f.coeff r =
          if r ≤ Rmax then
            P.coeff (Finsupp.equivFunOnFinite.symm ![i₀ + r * a₀, j₀ - r * b₀])
          else 0 := by
        intro r
        simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
      unfold homogPoly
      rw [Finset.mul_sum]
      -- Rewrite RHS sum to range (Rmax + 1)
      have hrhs_ext : (∑ r ∈ Finset.range (f.natDegree + 1),
          pQ ^ i₀ * pT ^ (j₀ - f.natDegree * b₀) *
            (MvPolynomial.C (f.coeff r) * (pQ ^ a₀) ^ r * (pT ^ b₀) ^ (f.natDegree - r))) =
          ∑ r ∈ Finset.range (Rmax + 1),
            MvPolynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm ![i₀ + r * a₀, j₀ - r * b₀])) *
              pQ ^ (i₀ + r * a₀) * pT ^ (j₀ - r * b₀) := by
        have h1 : ∀ r ∈ Finset.range (f.natDegree + 1),
            pQ ^ i₀ * pT ^ (j₀ - f.natDegree * b₀) *
              (MvPolynomial.C (f.coeff r) * (pQ ^ a₀) ^ r * (pT ^ b₀) ^ (f.natDegree - r)) =
            MvPolynomial.C (f.coeff r) * pQ ^ (i₀ + r * a₀) * pT ^ (j₀ - r * b₀) := by
          intro r hr
          have hrle : r ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have htexp : (j₀ - f.natDegree * b₀) + b₀ * (f.natDegree - r) = j₀ - r * b₀ := by
            have : b₀ * (f.natDegree - r) = f.natDegree * b₀ - r * b₀ := by
              rw [Nat.mul_sub, mul_comm b₀, mul_comm b₀]
            have : r * b₀ ≤ f.natDegree * b₀ := Nat.mul_le_mul_right b₀ hrle
            omega
          rw [← pow_mul, ← pow_mul, show a₀ * r = r * a₀ by ring]
          calc pQ ^ i₀ * pT ^ (j₀ - f.natDegree * b₀) *
                (MvPolynomial.C (f.coeff r) * pQ ^ (r * a₀) * pT ^ (b₀ * (f.natDegree - r)))
              = MvPolynomial.C (f.coeff r) * (pQ ^ i₀ * pQ ^ (r * a₀)) *
                (pT ^ (j₀ - f.natDegree * b₀) * pT ^ (b₀ * (f.natDegree - r))) := by ring
            _ = MvPolynomial.C (f.coeff r) * pQ ^ (i₀ + r * a₀) * pT ^ (j₀ - r * b₀) := by
                rw [← pow_add, ← pow_add, htexp]
        rw [Finset.sum_congr rfl h1]
        have hsub_r : Finset.range (f.natDegree + 1) ⊆ Finset.range (Rmax + 1) :=
          Finset.range_mono (by omega)
        rw [Finset.sum_subset hsub_r fun r _ hnot => by
          have hgt : f.natDegree < r := by simp at hnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul, zero_mul]]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hf_coeff r, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      rw [hrhs_ext]
      -- Match `Sk` with `range (Rmax + 1)` via `r ↦ .[i₀ + r * a₀, j₀ - r * b₀]`
      set mkD : ℕ → (Fin 2 →₀ ℕ) :=
        fun r => Finsupp.equivFunOnFinite.symm ![i₀ + r * a₀, j₀ - r * b₀]
      have hmkD_0 : ∀ r : ℕ, mkD r 0 = i₀ + r * a₀ := fun _ => rfl
      have hmkD_1 : ∀ r : ℕ, mkD r 1 = j₀ - r * b₀ := fun _ => rfl
      have hmkD_inj : Function.Injective mkD := by
        intro r₁ r₂ h
        have h0 : i₀ + r₁ * a₀ = i₀ + r₂ * a₀ := congr_arg (fun d => d 0) h
        exact Nat.eq_of_mul_eq_mul_right (show 0 < a₀ by omega) (Nat.add_left_cancel h0)
      have hrw_mk : (∑ r ∈ Finset.range (Rmax + 1),
          MvPolynomial.C (P.coeff (mkD r)) * pQ ^ (i₀ + r * a₀) * pT ^ (j₀ - r * b₀)) =
          ∑ d ∈ (Finset.range (Rmax + 1)).image mkD,
            MvPolynomial.C (P.coeff d) * pQ ^ d 0 * pT ^ d 1 := by
        rw [Finset.sum_image (fun r₁ _ r₂ _ h => hmkD_inj h)]
        exact Finset.sum_congr rfl fun r _ => by rw [hmkD_0, hmkD_1]
      change _ = ∑ r ∈ Finset.range (Rmax + 1),
        MvPolynomial.C (P.coeff (mkD r)) * pQ ^ (i₀ + r * a₀) * pT ^ (j₀ - r * b₀)
      rw [hrw_mk]
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        obtain ⟨r, hrb, hd0, hd1⟩ := hparam d hd
        refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le (show 0 < b₀ by omega)).mpr hrb)), ?_⟩
        ext i; fin_cases i <;> simp [mkD, hd0, hd1]
      · intro d hd hnot
        by_cases hsupp : d ∈ P.support
        · exfalso; apply hnot
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
          have hrb : r * b₀ ≤ j₀ :=
            (Nat.le_div_iff_mul_le (show 0 < b₀ by omega)).mp
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          refine Finset.mem_filter.mpr ⟨hsupp, ?_⟩
          change b₀ * mkD r 0 + a₀ * mkD r 1 = k
          rw [hmkD_0, hmkD_1]
          have : a₀ * (j₀ - r * b₀) = a₀ * j₀ - a₀ * (r * b₀) := Nat.mul_sub a₀ j₀ (r * b₀)
          have : b₀ * (i₀ + r * a₀) = b₀ * i₀ + a₀ * (r * b₀) := by ring
          have : a₀ * (r * b₀) ≤ a₀ * j₀ := Nat.mul_le_mul_left a₀ hrb
          omega
        · rw [MvPolynomial.notMem_support_iff.mp hsupp, map_zero, zero_mul, zero_mul]
    have hf_zeta : Polynomial.aeval ζ f = 0 := by
      have hsl := hslice k
      set mkD : ℕ → (Fin 2 →₀ ℕ) :=
        fun r => Finsupp.equivFunOnFinite.symm ![i₀ + r * a₀, j₀ - r * b₀]
      have hmkD_0 : ∀ r : ℕ, mkD r 0 = i₀ + r * a₀ := fun _ => rfl
      have hmkD_1 : ∀ r : ℕ, mkD r 1 = j₀ - r * b₀ := fun _ => rfl
      have hmkD_inj : Function.Injective mkD := by
        intro r₁ r₂ h
        have h0 : i₀ + r₁ * a₀ = i₀ + r₂ * a₀ := congr_arg (fun d => d 0) h
        exact Nat.eq_of_mul_eq_mul_right (show 0 < a₀ by omega) (Nat.add_left_cancel h0)
      have hsl_eq : (∑ d ∈ Sk, ((P.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ))) =
          ζ ^ (y * (i₀ : ℤ) + x * (j₀ : ℤ)) * Polynomial.aeval ζ f := by
        have haev : Polynomial.aeval ζ f = ∑ r ∈ Finset.range (Rmax + 1),
            ((P.coeff (mkD r) : ℤ) : ℂ) * ζ ^ r := by
          simp only [f, map_sum, map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast]
          rfl
        have hsub_sum :
            (∑ d ∈ Sk, ((P.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ))) =
            (∑ d ∈ (Finset.range (Rmax + 1)).image mkD,
              ((P.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ))) :=
          Finset.sum_subset
            (fun d hd => by
              obtain ⟨r, hrb, hd0, hd1⟩ := hparam d hd
              refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le
                ((Nat.le_div_iff_mul_le (show 0 < b₀ by omega)).mpr hrb)), ?_⟩
              ext i; fin_cases i <;> simp [mkD, hd0, hd1])
            (fun d hd hnot => by
              by_cases hsupp : d ∈ P.support
              · exfalso; apply hnot
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
                have hrb : r * b₀ ≤ j₀ :=
                  (Nat.le_div_iff_mul_le (show 0 < b₀ by omega)).mp
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
                refine Finset.mem_filter.mpr ⟨hsupp, ?_⟩
                change b₀ * mkD r 0 + a₀ * mkD r 1 = k
                rw [hmkD_0, hmkD_1]
                have : a₀ * (j₀ - r * b₀) = a₀ * j₀ - a₀ * (r * b₀) :=
                  Nat.mul_sub a₀ j₀ (r * b₀)
                have : b₀ * (i₀ + r * a₀) = b₀ * i₀ + a₀ * (r * b₀) := by ring
                have : a₀ * (r * b₀) ≤ a₀ * j₀ := Nat.mul_le_mul_left a₀ hrb
                omega
              · simp only [MvPolynomial.notMem_support_iff.mp hsupp, Int.cast_zero, zero_mul])
        rw [haev, Finset.mul_sum, hsub_sum,
          Finset.sum_image (fun r₁ _ r₂ _ h => hmkD_inj h)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrb : r * b₀ ≤ j₀ :=
          (Nat.le_div_iff_mul_le (show 0 < b₀ by omega)).mp
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        rw [hmkD_0, hmkD_1]
        have hexp : y * ((i₀ + r * a₀ : ℕ) : ℤ) + x * ((j₀ - r * b₀ : ℕ) : ℤ) =
            (y * (i₀ : ℤ) + x * (j₀ : ℤ)) + (r : ℤ) := by
          rw [Nat.cast_add, Nat.cast_sub hrb, Nat.cast_mul, Nat.cast_mul]
          calc y * ((i₀ : ℤ) + (r : ℤ) * (a₀ : ℤ)) + x * ((j₀ : ℤ) - (r : ℤ) * (b₀ : ℤ))
              = (y * (i₀ : ℤ) + x * (j₀ : ℤ)) + (r : ℤ) * ((a₀ : ℤ) * y - (b₀ : ℤ) * x) := by ring
            _ = (y * (i₀ : ℤ) + x * (j₀ : ℤ)) + (r : ℤ) := by rw [hbez, mul_one]
        rw [hexp, zpow_add₀ hζ_ne, zpow_natCast]
        ring
      rw [hsl_eq] at hsl
      exact (mul_eq_zero.mp hsl).resolve_left (zpow_ne_zero _ hζ_ne)
    by_cases hf0 : f = 0
    · rw [hrewrite, hf0]
      simp [homogPoly]
    · obtain ⟨q, hfq⟩ := cyclotomic_dvd_of_eval_zeta hm hf_zeta
      have hq0 : q ≠ 0 := fun h => hf0 (by rw [hfq, h, mul_zero])
      rw [hrewrite, hfq, homogPoly_mul _ _ (Polynomial.cyclotomic.monic m ℤ).ne_zero hq0]
      exact ⟨pQ ^ i₀ * pT ^ (j₀ - (Polynomial.cyclotomic m ℤ * q).natDegree * b₀) *
        homogPoly q (pQ ^ a₀) (pT ^ b₀), by ring⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSk, Finset.sum_empty]
    exact dvd_zero _

/-- Corollary: if `pr ∈ ℤ[q, t]` is irreducible and divides `q^a - t^b` for some `a, b ≥ 1`, and
`pr ∤ A`, then there exist coprime `a₀, b₀ ≥ 1`, `m ≥ 1`, `x, y ∈ ℤ` (`a₀ y - b₀ x = 1`), and
`ρ₀ ∈ (0, 1)` such that along `(q₀, t₀) = (ζ_m^y ρ₀^{-b₀}, ζ_m^x ρ₀^{-a₀})`, we have
`evalC pr q₀ t₀ = 0` and `evalC A q₀ t₀ ≠ 0`. -/
private lemma exists_curve_point_of_irred_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {pr A : PolyQT} (hpr : Irreducible pr) (hdvd : pr ∣ pQ ^ a - pT ^ b) (hndvd : ¬ pr ∣ A) :
    ∃ (z₁ z₂ : ℂ), 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ∧ evalC pr z₁ z₂ = 0 ∧ evalC A z₁ z₂ ≠ 0 := by
  set g := Nat.gcd a b
  have hg : 1 ≤ g := Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_left b (by omega))
  set a₀ := a / g
  set b₀ := b / g
  have ha_eq : a = a₀ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = b₀ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have ha0 : 1 ≤ a₀ := by
    by_contra h; simp only [not_le, Nat.lt_one_iff] at h; rw [h, zero_mul] at ha_eq; omega
  have hb0 : 1 ≤ b₀ := by
    by_contra h; simp only [not_le, Nat.lt_one_iff] at h; rw [h, zero_mul] at hb_eq; omega
  have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd (by omega)
  have hprod : pQ ^ a - pT ^ b =
      ∏ m ∈ g.divisors, homogPoly (Polynomial.cyclotomic m ℤ) (pQ ^ a₀) (pT ^ b₀) := by
    rw [ha_eq, hb_eq, pow_mul, pow_mul, pow_sub_pow_eq_prod_homog_cyclotomic hg]
  rw [hprod] at hdvd
  have hprime : Prime pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpr
  obtain ⟨m, hm_mem, hpr_m⟩ := Prime.exists_mem_finset_dvd hprime hdvd
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_mem_divisors hm_mem)
  -- Bézout: `a₀ * y - b₀ * x = 1`
  have hbez_raw : ((Nat.gcd a₀ b₀ : ℕ) : ℤ) =
      (a₀ : ℤ) * Nat.gcdA a₀ b₀ + (b₀ : ℤ) * Nat.gcdB a₀ b₀ := Nat.gcd_eq_gcd_ab a₀ b₀
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez_raw
  set y : ℤ := Nat.gcdA a₀ b₀
  set x : ℤ := -Nat.gcdB a₀ b₀
  have hbez : (a₀ : ℤ) * y - (b₀ : ℤ) * x = 1 := by simp [y, x, ← hbez_raw, sub_eq_add_neg]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hnorm_ζ : ‖ζ‖ = 1 := by
    simp only [ζ]
    rw [show 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set qfn : ℝ → ℂ := fun ρ => ζ ^ y * ((ρ : ℂ) ^ b₀)⁻¹
  set tfn : ℝ → ℂ := fun ρ => ζ ^ x * ((ρ : ℂ) ^ a₀)⁻¹
  -- First find `ρ₀ ∈ (0, 1)` with `evalC A (qfn ρ₀) (tfn ρ₀) ≠ 0`
  have hexA : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ evalC A (qfn ρ₀) (tfn ρ₀) ≠ 0 := by
    by_contra hall
    have hzero : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → evalC A (qfn ρ) (tfn ρ) = 0 := fun ρ h1 h2 => by
      by_contra hne; exact hall ⟨ρ, h1, h2, hne⟩
    exact hndvd (dvd_trans hpr_m (homog_cyclotomic_dvd_of_curve_zero ha0 hb0 hm hbez hzero))
  obtain ⟨ρ₀, hρ0, hρ1, hAne⟩ := hexA
  -- Show `evalC pr (qfn ρ) (tfn ρ) = 0` for ALL `ρ ∈ (0, 1)`.
  obtain ⟨Q, hΦ_eq⟩ := hpr_m
  have hΦ_zero : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      evalC (homogPoly (Polynomial.cyclotomic m ℤ) (pQ ^ a₀) (pT ^ b₀)) (qfn ρ) (tfn ρ) = 0 := by
    intro ρ h1 _
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
    have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_ζ; norm_num at hnorm_ζ
    have hV : evalC (pT ^ b₀) (qfn ρ) (tfn ρ) ≠ 0 := by
      rw [show evalC (pT ^ b₀) (qfn ρ) (tfn ρ) = tfn ρ ^ b₀ by simp [evalC, pT]]
      exact pow_ne_zero b₀ (mul_ne_zero (zpow_ne_zero x hζ_ne) (inv_ne_zero (pow_ne_zero a₀ hρc)))
    rw [evalC_homogPoly _ _ _ _ _ hV]
    have hrat : evalC (pQ ^ a₀) (qfn ρ) (tfn ρ) / evalC (pT ^ b₀) (qfn ρ) (tfn ρ) = ζ := by
      rw [show evalC (pQ ^ a₀) (qfn ρ) (tfn ρ) = qfn ρ ^ a₀ by simp [evalC, pQ],
        show evalC (pT ^ b₀) (qfn ρ) (tfn ρ) = tfn ρ ^ b₀ by simp [evalC, pT]]
      simp only [qfn, tfn, mul_pow, inv_pow, ← pow_mul, show b₀ * a₀ = a₀ * b₀ by ring]
      have hrc : ((ρ : ℂ) ^ (a₀ * b₀))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hρc)
      rw [mul_div_mul_right _ _ hrc, ← zpow_natCast (ζ ^ y), ← zpow_natCast (ζ ^ x),
        ← zpow_mul, ← zpow_mul, ← zpow_sub₀ hζ_ne,
        show y * (a₀ : ℤ) - x * (b₀ : ℤ) = (a₀ : ℤ) * y - (b₀ : ℤ) * x by ring, hbez, zpow_one]
    rw [hrat]
    have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
    have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic m ℤ) = 0 := by
      have hr : Polynomial.IsRoot (Polynomial.cyclotomic m ℂ) ζ :=
        hprim.isRoot_cyclotomic (by omega)
      rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int m ℂ] at hr
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hr
    rw [hroot, mul_zero]
  have hpr_zero : evalC pr (qfn ρ₀) (tfn ρ₀) = 0 := by
    have poly_of : ∀ R : PolyQT, ∃ g : ℂ[X], ∀ ρ : ℝ, 0 < ρ →
        evalC R (qfn ρ) (tfn ρ) = g.eval ((ρ : ℂ)⁻¹) := by
      intro R
      have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_ζ; norm_num at hnorm_ζ
      refine ⟨∑ d ∈ R.support,
        Polynomial.C (((R.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ))) *
          X ^ (b₀ * d 0 + a₀ * d 1), fun ρ _ => ?_⟩
      rw [evalC_eq_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        qfn, tfn]
      have hz1 : (ζ ^ y * ((ρ : ℂ) ^ b₀)⁻¹) ^ d 0 =
          ζ ^ (y * (d 0 : ℤ)) * ((ρ : ℂ) ^ (b₀ * d 0))⁻¹ := by
        rw [mul_pow, ← zpow_natCast (ζ ^ y), ← zpow_mul, inv_pow, ← pow_mul]
      have hz2 : (ζ ^ x * ((ρ : ℂ) ^ a₀)⁻¹) ^ d 1 =
          ζ ^ (x * (d 1 : ℤ)) * ((ρ : ℂ) ^ (a₀ * d 1))⁻¹ := by
        rw [mul_pow, ← zpow_natCast (ζ ^ x), ← zpow_mul, inv_pow, ← pow_mul]
      have hrpow : ((ρ : ℂ) ^ (b₀ * d 0))⁻¹ * ((ρ : ℂ) ^ (a₀ * d 1))⁻¹ =
          ((ρ : ℂ)⁻¹) ^ (b₀ * d 0 + a₀ * d 1) := by
        rw [← mul_inv, ← pow_add, inv_pow]
      calc ((R.coeff d : ℤ) : ℂ) * (ζ ^ y * ((ρ : ℂ) ^ b₀)⁻¹) ^ d 0 *
            (ζ ^ x * ((ρ : ℂ) ^ a₀)⁻¹) ^ d 1
          = ((R.coeff d : ℤ) : ℂ) * (ζ ^ (y * (d 0 : ℤ)) * ζ ^ (x * (d 1 : ℤ))) *
              (((ρ : ℂ) ^ (b₀ * d 0))⁻¹ * ((ρ : ℂ) ^ (a₀ * d 1))⁻¹) := by
            rw [hz1, hz2]; ring
        _ = ((R.coeff d : ℤ) : ℂ) * ζ ^ (y * (d 0 : ℤ) + x * (d 1 : ℤ)) *
              ((ρ : ℂ)⁻¹) ^ (b₀ * d 0 + a₀ * d 1) := by
            rw [← zpow_add₀ hζ_ne, hrpow]
    obtain ⟨gpr, hgpr⟩ := poly_of pr
    obtain ⟨gQ, hgQ⟩ := poly_of Q
    have hmul_zero : gpr * gQ = 0 := by
      by_contra hne
      have hinf : Set.Infinite ((fun n : ℕ => (((n + 2 : ℕ) : ℝ) : ℂ)) '' Set.univ) :=
        Set.infinite_univ.image fun u _ v _ h => by
          have h1 : ((u + 2 : ℕ) : ℝ) = ((v + 2 : ℕ) : ℝ) := Complex.ofReal_injective h
          exact Nat.add_right_cancel (Nat.cast_injective h1)
      refine hinf (((gpr * gQ).roots.toFinset.finite_toSet).subset ?_)
      rintro _ ⟨n, _, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot, Polynomial.eval_mul]
      set r : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
      have hr0 : 0 < r := inv_pos.mpr (by positivity)
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2))
      have hinv : (r : ℂ)⁻¹ = (((n + 2 : ℕ) : ℝ) : ℂ) := by simp [r]
      rw [← hinv, ← hgpr r hr0, ← hgQ r hr0, ← evalC_mul, ← hΦ_eq]
      exact hΦ_zero r hr0 hr1
    rcases mul_eq_zero.mp hmul_zero with hgpr0 | hgQ0
    · rw [hgpr ρ₀ hρ0, hgpr0, Polynomial.eval_zero]
    · exfalso
      have hQ_zero : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → evalC Q (qfn ρ) (tfn ρ) = 0 := by
        intro ρ h1 _; rw [hgQ ρ h1, hgQ0, Polynomial.eval_zero]
      obtain ⟨S, hQS⟩ := homog_cyclotomic_dvd_of_curve_zero ha0 hb0 hm hbez hQ_zero
      set Φ := homogPoly (Polynomial.cyclotomic m ℤ) (pQ ^ a₀) (pT ^ b₀)
      have hΦ_ne : Φ ≠ 0 := by
        intro h0
        have hdvd0 : Φ ∣ pQ ^ (a₀ * m) - pT ^ (b₀ * m) := by
          rw [pow_mul, pow_mul, pow_sub_pow_eq_prod_homog_cyclotomic hm]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self m (by omega))
        rw [h0, zero_dvd_iff] at hdvd0
        have hev := congr_arg (fun R => evalC R 2 1) hdvd0
        rw [show evalC (pQ ^ (a₀ * m) - pT ^ (b₀ * m)) 2 1 = (2 : ℂ) ^ (a₀ * m) - 1 by
          simp [evalC, pQ, pT], show evalC 0 2 1 = 0 from map_zero _] at hev
        have hgt : (1 : ℝ) < (2 : ℝ) ^ (a₀ * m) :=
          one_lt_pow₀ (by norm_num) (Nat.mul_ne_zero (by omega) (by omega))
        have hev_c : (2 : ℂ) ^ (a₀ * m) = 1 := sub_eq_zero.mp hev
        have hev_r : (2 : ℝ) ^ (a₀ * m) = 1 := by exact_mod_cast hev_c
        linarith
      have h1 : Φ * (pr * S) = Φ * 1 := by
        calc Φ * (pr * S) = pr * (Φ * S) := by ring
          _ = pr * Q := by rw [← hQS]
          _ = Φ * 1 := by rw [← hΦ_eq, mul_one]
      exact hpr.not_isUnit (IsUnit.of_mul_eq_one S (mul_left_cancel₀ hΦ_ne h1))
  refine ⟨qfn ρ₀, tfn ρ₀, ?_, ?_, hpr_zero, hAne⟩
  · simp only [qfn, norm_mul, norm_zpow, hnorm_ζ, one_zpow, one_mul, norm_inv, norm_pow,
      Complex.norm_of_nonneg (le_of_lt hρ0)]
    exact one_lt_inv_iff₀.mpr ⟨pow_pos hρ0 b₀, pow_lt_one₀ (le_of_lt hρ0) hρ1 (by omega)⟩
  · simp only [tfn, norm_mul, norm_zpow, hnorm_ζ, one_zpow, one_mul, norm_inv, norm_pow,
      Complex.norm_of_nonneg (le_of_lt hρ0)]
    exact one_lt_inv_iff₀.mpr ⟨pow_pos hρ0 a₀, pow_lt_one₀ (le_of_lt hρ0) hρ1 (by omega)⟩

/-! ### Section 3B: Strong-induction N = 1 Master Theorem & Multi-Flag Integral Identity -/

private def InjMod (p₁ p₂ : ℂ) : Prop :=
  0 < ‖p₁‖ ∧ ‖p₁‖ < 1 ∧ 0 < ‖p₂‖ ∧ ‖p₂‖ < 1 ∧
    ∀ a b : ℤ, (a, b) ≠ (0, 0) → ‖p₁‖ ^ a * ‖p₂‖ ^ b ≠ 1

private noncomputable def omK (p₁ p₂ x : ℂ) : ℂ :=
  (1 - x) * (1 - p₁ * p₂ * x) / ((1 - p₁ * x) * (1 - p₂ * x))

private noncomputable def cFac (p₁ p₂ : ℂ) : ℂ :=
  (1 - p₁) * (1 - p₂) / (1 - p₁ * p₂)

private noncomputable def zBox (p₁ p₂ : ℂ) (s : ℕ × ℕ) : ℂ :=
  (p₁⁻¹) ^ s.1 * (p₂⁻¹) ^ s.2

private noncomputable def psiC (p₁ p₂ : ℂ) (lam : List ℕ) (w : ℂ) : ℂ :=
  (∏ a ∈ addCorners lam, (1 - p₁ ^ (a.1 - 1) * p₂ ^ (a.2 - 1) * w)) /
  (∏ c ∈ remCorners lam, (1 - p₁ ^ c.1 * p₂ ^ c.2 * w))

private lemma injMod_p_ne (h : InjMod p₁ p₂) : p₁ ≠ 0 ∧ p₂ ≠ 0 :=
  ⟨norm_pos_iff.mp h.1, norm_pos_iff.mp h.2.2.1⟩

private lemma injMod_gen {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) (a b : ℤ) (hab : (a, b) ≠ (0, 0)) :
    1 - (p₁⁻¹) ^ a * (p₂⁻¹) ^ b ≠ 0 := by
  intro heq
  have h1 := congr_arg norm (sub_eq_zero.mp heq).symm
  rw [norm_mul, norm_zpow, norm_zpow, norm_inv, norm_inv, inv_zpow, inv_zpow,
    ← zpow_neg, ← zpow_neg, norm_one] at h1
  exact h.2.2.2.2 (-a) (-b) (fun hh => hab (Prod.ext (neg_eq_zero.mp (Prod.mk.inj hh).1)
    (neg_eq_zero.mp (Prod.mk.inj hh).2))) h1

private lemma injMod_norm_inj {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {s₁ s₂ : ℕ × ℕ}
    (heq : ‖zBox p₁ p₂ s₁‖ = ‖zBox p₁ p₂ s₂‖) : s₁ = s₂ := by
  by_contra hne
  have hp1 : ‖p₁‖ ≠ 0 := ne_of_gt h.1
  have hp2 : ‖p₂‖ ≠ 0 := ne_of_gt h.2.2.1
  simp only [zBox, norm_mul, norm_pow, norm_inv, inv_pow] at heq
  have hrat : ‖p₁‖ ^ ((s₂.1 : ℤ) - (s₁.1 : ℤ)) * ‖p₂‖ ^ ((s₂.2 : ℤ) - (s₁.2 : ℤ)) = 1 := by
    rw [zpow_sub₀ hp1, zpow_sub₀ hp2, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hp1) (pow_ne_zero _ hp2))]
    have hd1 : ‖p₁‖ ^ s₁.1 * ‖p₂‖ ^ s₁.2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hp1) (pow_ne_zero _ hp2)
    have hd2 : ‖p₁‖ ^ s₂.1 * ‖p₂‖ ^ s₂.2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hp1) (pow_ne_zero _ hp2)
    rw [← mul_inv, ← mul_inv, inv_inj] at heq
    exact heq.symm
  refine h.2.2.2.2 _ _ ?_ hrat
  intro hh
  exact hne (Prod.ext (by have := (Prod.mk.inj hh).1; omega)
    (by have := (Prod.mk.inj hh).2; omega))

private lemma zBox_norm_gt_one {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {s : ℕ × ℕ}
    (hs1 : 1 ≤ s.1) : 1 < ‖zBox p₁ p₂ s‖ := by
  have h1 : 1 < ‖p₁‖⁻¹ := one_lt_inv_iff₀.mpr ⟨h.1, h.2.1⟩
  have h2 : 1 < ‖p₂‖⁻¹ := one_lt_inv_iff₀.mpr ⟨h.2.2.1, h.2.2.2.1⟩
  simp only [zBox, norm_mul, norm_pow, norm_inv]
  exact one_lt_mul_of_lt_of_le (one_lt_pow₀ h1 (by omega)) (one_le_pow₀ (le_of_lt h2))

private lemma zBox_norm_lt_step {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) (s : ℕ × ℕ) :
    ‖zBox p₁ p₂ s‖ < ‖zBox p₁ p₂ (s.1 + 1, s.2)‖ ∧
    ‖zBox p₁ p₂ s‖ < ‖zBox p₁ p₂ (s.1, s.2 + 1)‖ := by
  have h1 : 1 < ‖p₁‖⁻¹ := one_lt_inv_iff₀.mpr ⟨h.1, h.2.1⟩
  have h2 : 1 < ‖p₂‖⁻¹ := one_lt_inv_iff₀.mpr ⟨h.2.2.1, h.2.2.2.1⟩
  have hpos : 0 < ‖zBox p₁ p₂ s‖ := by
    simp only [zBox, norm_mul, norm_pow, norm_inv]
    exact mul_pos (pow_pos (inv_pos.mpr h.1) _) (pow_pos (inv_pos.mpr h.2.2.1) _)
  constructor
  · have heq : ‖zBox p₁ p₂ (s.1 + 1, s.2)‖ = ‖zBox p₁ p₂ s‖ * ‖p₁‖⁻¹ := by
      simp only [zBox, norm_mul, norm_pow, norm_inv, pow_succ]; ring
    rw [heq]; exact lt_mul_of_one_lt_right hpos h1
  · have heq : ‖zBox p₁ p₂ (s.1, s.2 + 1)‖ = ‖zBox p₁ p₂ s‖ * ‖p₂‖⁻¹ := by
      simp only [zBox, norm_mul, norm_pow, norm_inv, pow_succ]; ring
    rw [heq]; exact lt_mul_of_one_lt_right hpos h2

private lemma zBox_ne_zero {p₁ p₂ : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (s : ℕ × ℕ) :
    zBox p₁ p₂ s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp₁)) (pow_ne_zero _ (inv_ne_zero hp₂))

private lemma one_sub_p_pow_mul_eq {p₁ p₂ : ℂ}
    (s : ℕ × ℕ) (w : ℂ) :
    1 - p₁ ^ s.1 * p₂ ^ s.2 * w = 1 - w / zBox p₁ p₂ s := by
  simp only [zBox, div_eq_mul_inv, mul_inv, inv_pow, inv_inv]
  ring

private lemma psiC_zero (p₁ p₂ : ℂ) (lam : List ℕ) : psiC p₁ p₂ lam 0 = 1 := by
  simp [psiC]

private lemma omK_inv_box_eq {p₁ p₂ w : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hw : w ≠ 0)
    (s : ℕ × ℕ) :
    (omK p₁ p₂ (zBox p₁ p₂ s / w))⁻¹ =
      ((1 - (p₁⁻¹) ^ (1 - (s.1 : ℤ)) * (p₂⁻¹) ^ (-(s.2 : ℤ)) * w) *
       (1 - (p₁⁻¹) ^ (-(s.1 : ℤ)) * (p₂⁻¹) ^ (1 - (s.2 : ℤ)) * w)) /
      ((1 - (p₁⁻¹) ^ (-(s.1 : ℤ)) * (p₂⁻¹) ^ (-(s.2 : ℤ)) * w) *
       (1 - (p₁⁻¹) ^ (1 - (s.1 : ℤ)) * (p₂⁻¹) ^ (1 - (s.2 : ℤ)) * w)) := by
  set z := zBox p₁ p₂ s
  have hz : z ≠ 0 := zBox_ne_zero hp₁ hp₂ s
  have h1 : (p₁⁻¹) ^ (-(s.1 : ℤ)) * (p₂⁻¹) ^ (-(s.2 : ℤ)) = z⁻¹ := by
    simp only [z, zBox, zpow_neg, zpow_natCast, mul_inv_rev]; ring
  have h2 : (p₁⁻¹) ^ (1 - (s.1 : ℤ)) * (p₂⁻¹) ^ (-(s.2 : ℤ)) = p₁⁻¹ * z⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₁), zpow_one, mul_assoc, h1]
  have h3 : (p₁⁻¹) ^ (-(s.1 : ℤ)) * (p₂⁻¹) ^ (1 - (s.2 : ℤ)) = p₂⁻¹ * z⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₂), zpow_one, mul_left_comm, h1]
  have h4 : (p₁⁻¹) ^ (1 - (s.1 : ℤ)) * (p₂⁻¹) ^ (1 - (s.2 : ℤ)) = p₁⁻¹ * p₂⁻¹ * z⁻¹ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₁),
      zpow_add₀ (inv_ne_zero hp₂), zpow_one, zpow_one]
    calc p₁⁻¹ * (p₁⁻¹) ^ (-(s.1 : ℤ)) * (p₂⁻¹ * (p₂⁻¹) ^ (-(s.2 : ℤ)))
        = p₁⁻¹ * p₂⁻¹ * ((p₁⁻¹) ^ (-(s.1 : ℤ)) * (p₂⁻¹) ^ (-(s.2 : ℤ))) := by ring
      _ = p₁⁻¹ * p₂⁻¹ * z⁻¹ := by rw [h1]
  rw [h1, h2, h3, h4, omK, inv_div]
  have hf1 : 1 - p₁ * (z / w) = -(p₁ * z / w) * (1 - p₁⁻¹ * z⁻¹ * w) := by
    field_simp [hp₁, hz, hw]; ring
  have hf2 : 1 - p₂ * (z / w) = -(p₂ * z / w) * (1 - p₂⁻¹ * z⁻¹ * w) := by
    field_simp [hp₂, hz, hw]; ring
  have hf3 : 1 - z / w = -(z / w) * (1 - z⁻¹ * w) := by
    field_simp [hz, hw]; ring
  have hf4 : 1 - p₁ * p₂ * (z / w) = -(p₁ * p₂ * z / w) * (1 - p₁⁻¹ * p₂⁻¹ * z⁻¹ * w) := by
    field_simp [hp₁, hp₂, hz, hw]; ring
  rw [hf1, hf2, hf3, hf4]
  have hscale : (-(p₁ * z / w)) * (-(p₂ * z / w)) = (-(z / w)) * (-(p₁ * p₂ * z / w)) := by ring
  have hsc_ne : (-(z / w)) * (-(p₁ * p₂ * z / w)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hz hw))
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hp₁ hp₂) hz) hw))
  calc -(p₁ * z / w) * (1 - p₁⁻¹ * z⁻¹ * w) * (-(p₂ * z / w) * (1 - p₂⁻¹ * z⁻¹ * w)) /
        (-(z / w) * (1 - z⁻¹ * w) * (-(p₁ * p₂ * z / w) * (1 - p₁⁻¹ * p₂⁻¹ * z⁻¹ * w)))
      = ((-(p₁ * z / w)) * (-(p₂ * z / w))) *
          ((1 - p₁⁻¹ * z⁻¹ * w) * (1 - p₂⁻¹ * z⁻¹ * w)) /
        (((-(z / w)) * (-(p₁ * p₂ * z / w))) *
          ((1 - z⁻¹ * w) * (1 - p₁⁻¹ * p₂⁻¹ * z⁻¹ * w))) := by ring
    _ = ((1 - p₁⁻¹ * z⁻¹ * w) * (1 - p₂⁻¹ * z⁻¹ * w)) /
        ((1 - z⁻¹ * w) * (1 - p₁⁻¹ * p₂⁻¹ * z⁻¹ * w)) := by
        rw [hscale, mul_div_mul_left _ _ hsc_ne]

/-- For any `w : ℂ` with `w ≠ 0` and `1 - (p₁⁻¹)^a (p₂⁻¹)^b w ≠ 0` (`∀ a b : ℤ`),
`psiC p₁ p₂ lam w = (1 - w) * ∏ s ∈ boxes lam, (omK p₁ p₂ (zBox p₁ p₂ s / w))⁻¹`. -/
private lemma psiC_eq_box_prod {p₁ p₂ w : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hw : w ≠ 0)
    (hgen : ∀ a b : ℤ, 1 - (p₁⁻¹) ^ a * (p₂⁻¹) ^ b * w ≠ 0)
    {lam : List ℕ} (hlam : IsPartition lam) :
    psiC p₁ p₂ lam w = (1 - w) * ∏ s ∈ boxes lam, (omK p₁ p₂ (zBox p₁ p₂ s / w))⁻¹ := by
  have hadd_pos : ∀ a ∈ addCorners lam, 1 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact ⟨by omega, le_rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨by omega, by omega⟩
  have hconv := psi_eq_corner_prod (q := p₁⁻¹) (t := p₂⁻¹) (w := w) (fun a b _ => hgen _ _) hlam
  rw [Finset.prod_congr rfl fun s _ => omK_inv_box_eq hp₁ hp₂ hw s, hconv]
  unfold psiC
  congr 1
  · refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := hadd_pos a ha
    have e1 : (p₁⁻¹) ^ (1 - (a.1 : ℤ)) = p₁ ^ (a.1 - 1) := by
      rw [inv_zpow, ← zpow_neg, show -(1 - (a.1 : ℤ)) = ((a.1 - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have e2 : (p₂⁻¹) ^ (1 - (a.2 : ℤ)) = p₂ ^ (a.2 - 1) := by
      rw [inv_zpow, ← zpow_neg, show -(1 - (a.2 : ℤ)) = ((a.2 - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [e1, e2]
  · refine Finset.prod_congr rfl fun c _ => ?_
    simp

/-- Every point `w₀ ≠ 0` is approximated by a sequence of `w` satisfying `hgen` -/
private lemma exists_generic_near (p₁ p₂ w₀ : ℂ) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hw₀ : w₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℂ, dist w w₀ < ε ∧ w ≠ 0 ∧
      ∀ a b : ℤ, 1 - (p₁⁻¹) ^ a * (p₂⁻¹) ^ b * w ≠ 0 := by
  set bad : Set ℂ := Set.range fun ab : ℤ × ℤ => p₁ ^ ab.1 * p₂ ^ ab.2
  have hbad_cnt : bad.Countable := Set.countable_range _
  set δ := min ε (‖w₀‖ / 2)
  have hδ : 0 < δ := lt_min hε (half_pos (norm_pos_iff.mpr hw₀))
  set curve : ℝ → ℂ := fun t => w₀ + (t : ℂ)
  have hunc : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    intro hcnt
    let g : ℝ → ℝ := fun x => δ / 2 + (δ / 2) * (x / (1 + |x|))
    have hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 δ := fun x => by
      have hden : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have hlt1 : |x / (1 + |x|)| < 1 := by
        rw [abs_div, abs_of_pos hden, div_lt_one hden]; linarith
      obtain ⟨hl, hr⟩ := abs_lt.mp hlt1
      exact ⟨by dsimp [g]; nlinarith, by dsimp [g]; nlinarith⟩
    have hg_inj : Function.Injective g := fun x y hxy => by
      have h1 : x / (1 + |x|) = y / (1 + |y|) :=
        mul_left_cancel₀ (by linarith : δ / 2 ≠ 0) (add_left_cancel hxy)
      have hx_pos : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have hy_pos : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have hsgn : (0 ≤ x ↔ 0 ≤ y) :=
        ⟨fun hx => by
            have : 0 ≤ y / (1 + |y|) := h1 ▸ div_nonneg hx (le_of_lt hx_pos)
            by_contra hy
            linarith [div_neg_of_neg_of_pos (lt_of_not_ge hy) hy_pos],
         fun hy => by
            have : 0 ≤ x / (1 + |x|) := h1.symm ▸ div_nonneg hy (le_of_lt hy_pos)
            by_contra hx
            linarith [div_neg_of_neg_of_pos (lt_of_not_ge hx) hx_pos]⟩
      have hcross : x * (1 + |y|) = y * (1 + |x|) := by
        rwa [div_eq_div_iff (ne_of_gt hx_pos) (ne_of_gt hy_pos)] at h1
      by_cases hx : 0 ≤ x
      · have hy : 0 ≤ y := hsgn.mp hx
        rw [abs_of_nonneg hx, abs_of_nonneg hy] at hcross; linarith
      · have hy : y < 0 := lt_of_not_ge (mt hsgn.mpr hx)
        rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg hy] at hcross; linarith
    have huniv : (Set.univ : Set ℝ).Countable :=
      (hcnt.preimage hg_inj).mono fun x _ => hg_mem x
    exact Cardinal.not_countable_real huniv
  have hpre_cnt : (curve ⁻¹' bad).Countable :=
    hbad_cnt.preimage fun x y h => Complex.ofReal_injective (add_left_cancel h)
  have hne : (Set.Ioo 0 δ \ curve ⁻¹' bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hunc (hpre_cnt.mono hemp)
  obtain ⟨t, ⟨ht0, htδ⟩, hnot⟩ := hne
  refine ⟨curve t, ?_, ?_, ?_⟩
  · simp only [curve, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact lt_of_lt_of_le htδ (min_le_left _ _)
  · intro h0
    have : ‖w₀‖ = t := by
      have heq : w₀ = -(t : ℂ) := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg, Complex.norm_of_nonneg (le_of_lt ht0)]
    have : δ ≤ ‖w₀‖ / 2 := min_le_right _ _
    linarith
  · intro a b heq
    apply hnot
    refine ⟨(a, b), ?_⟩
    have h1 : (p₁⁻¹) ^ a * (p₂⁻¹) ^ b * curve t = 1 := (sub_eq_zero.mp heq).symm
    have hmul : (p₁ ^ a * p₂ ^ b) * ((p₁⁻¹) ^ a * (p₂⁻¹) ^ b) = 1 := by
      rw [inv_zpow, inv_zpow, mul_mul_mul_comm, mul_inv_cancel₀ (zpow_ne_zero a hp₁),
        mul_inv_cancel₀ (zpow_ne_zero b hp₂), one_mul]
    calc p₁ ^ a * p₂ ^ b = (p₁ ^ a * p₂ ^ b) * ((p₁⁻¹) ^ a * (p₂⁻¹) ^ b * curve t) := by
          rw [h1, mul_one]
      _ = curve t := by rw [← mul_assoc, hmul, one_mul]

/-- Continuity consequence 1: for `s₀ ∈ remCorners lam`, `ν = decRow lam s₀.2`, `z₀ = zBox s₀`,
the residue numerator `psiCHat` evaluates at `z₀` to `-cFac p₁ p₂ * psiC p₁ p₂ ν z₀`. -/
private noncomputable def psiCHat (p₁ p₂ : ℂ) (lam : List ℕ) (s₀ : ℕ × ℕ) (w : ℂ) : ℂ :=
  (∏ a ∈ addCorners lam, (1 - p₁ ^ (a.1 - 1) * p₂ ^ (a.2 - 1) * w)) /
  (∏ c ∈ (remCorners lam).erase s₀, (1 - p₁ ^ c.1 * p₂ ^ c.2 * w))

private lemma psiC_eq_psiCHat_div {p₁ p₂ : ℂ}
    {lam : List ℕ} {s₀ : ℕ × ℕ} (hs₀ : s₀ ∈ remCorners lam) (w : ℂ) :
    psiC p₁ p₂ lam w = psiCHat p₁ p₂ lam s₀ w / (1 - w / zBox p₁ p₂ s₀) := by
  unfold psiC psiCHat
  rw [← Finset.mul_prod_erase _ _ hs₀, one_sub_p_pow_mul_eq s₀ w, div_div, mul_comm]

private lemma psiC_den_ne {p₁ p₂ w : ℂ} (h : InjMod p₁ p₂) {S : Finset (ℕ × ℕ)}
    (hne : ∀ c ∈ S, w ≠ zBox p₁ p₂ c) :
    (∏ c ∈ S, (1 - p₁ ^ c.1 * p₂ ^ c.2 * w)) ≠ 0 := by
  obtain ⟨hp₁, hp₂⟩ := injMod_p_ne h
  refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
  rw [one_sub_p_pow_mul_eq c w]
  intro heq
  exact hne c hc ((div_eq_one_iff_eq (zBox_ne_zero hp₁ hp₂ c)).mp (sub_eq_zero.mp heq).symm)

private lemma isOpen_avoid (p₁ p₂ : ℂ) (S : Finset (ℕ × ℕ)) :
    IsOpen {w : ℂ | ∀ c ∈ S, w ≠ zBox p₁ p₂ c} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c s _ ih =>
    have heq : {w : ℂ | ∀ d ∈ insert c s, w ≠ zBox p₁ p₂ d} =
        {w : ℂ | w ≠ zBox p₁ p₂ c} ∩ {w : ℂ | ∀ d ∈ s, w ≠ zBox p₁ p₂ d} := by
      ext w; simp [Finset.mem_insert]
    rw [heq]; exact isOpen_ne.inter ih

private lemma psiC_diffOn {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) (lam : List ℕ) {U : Set ℂ}
    (havoid : ∀ w ∈ U, ∀ c ∈ remCorners lam, w ≠ zBox p₁ p₂ c) :
    DifferentiableOn ℂ (psiC p₁ p₂ lam) U := by
  intro w hw
  have hn : DifferentiableAt ℂ
      (fun u => ∏ a ∈ addCorners lam, (1 - p₁ ^ (a.1 - 1) * p₂ ^ (a.2 - 1) * u)) w :=
    DifferentiableAt.fun_finsetProd fun a _ =>
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul _)
  have hd : DifferentiableAt ℂ
      (fun u => ∏ c ∈ remCorners lam, (1 - p₁ ^ c.1 * p₂ ^ c.2 * u)) w :=
    DifferentiableAt.fun_finsetProd fun c _ =>
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul _)
  exact (hn.div hd (psiC_den_ne h (havoid w hw))).differentiableWithinAt

private lemma psiCHat_diffOn {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) (lam : List ℕ) (s₀ : ℕ × ℕ)
    {U : Set ℂ} (havoid : ∀ w ∈ U, ∀ c ∈ (remCorners lam).erase s₀, w ≠ zBox p₁ p₂ c) :
    DifferentiableOn ℂ (psiCHat p₁ p₂ lam s₀) U := by
  intro w hw
  have hn : DifferentiableAt ℂ
      (fun u => ∏ a ∈ addCorners lam, (1 - p₁ ^ (a.1 - 1) * p₂ ^ (a.2 - 1) * u)) w :=
    DifferentiableAt.fun_finsetProd fun a _ =>
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul _)
  have hd : DifferentiableAt ℂ
      (fun u => ∏ c ∈ (remCorners lam).erase s₀, (1 - p₁ ^ c.1 * p₂ ^ c.2 * u)) w :=
    DifferentiableAt.fun_finsetProd fun c _ =>
      (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul _)
  exact (hn.div hd (psiC_den_ne h (havoid w hw))).differentiableWithinAt

private lemma psiC_subset_mul_omK {p₁ p₂ w : ℂ} (h : InjMod p₁ p₂) {μ ν : List ℕ}
    (hμ : IsPartition μ) (hν : IsPartition ν) (hsub : boxes μ ⊆ boxes ν)
    (hw : w ≠ 0)
    (hν_av : ∀ c ∈ remCorners ν, w ≠ zBox p₁ p₂ c)
    (hμ_av : ∀ c ∈ remCorners μ, w ≠ zBox p₁ p₂ c)
    (hom_av : ∀ s ∈ boxes ν \ boxes μ, 1 - p₁ * (zBox p₁ p₂ s / w) ≠ 0 ∧
      1 - p₂ * (zBox p₁ p₂ s / w) ≠ 0) :
    psiC p₁ p₂ ν w * (∏ s ∈ boxes ν \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / w)) =
      psiC p₁ p₂ μ w := by
  obtain ⟨hp₁, hp₂⟩ := injMod_p_ne h
  set L : ℂ → ℂ := fun u =>
    psiC p₁ p₂ ν u * ∏ s ∈ boxes ν \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)
  set R : ℂ → ℂ := psiC p₁ p₂ μ
  have hL_cont : ContinuousAt L w := by
    refine ContinuousAt.mul ?_ (tendsto_finsetProd (boxes ν \ boxes μ) fun s hs => show ContinuousAt (fun u : ℂ => omK p₁ p₂ (zBox p₁ p₂ s / u)) w from ?_)
    · have ho := isOpen_avoid p₁ p₂ (remCorners ν)
      exact (psiC_diffOn h ν (fun _ hu => hu)).continuousOn.continuousAt (ho.mem_nhds hν_av)
    · unfold omK
      have hdiv : ContinuousAt (fun u : ℂ => zBox p₁ p₂ s / u) w :=
        continuousAt_const.div continuousAt_id hw
      exact ((continuousAt_const.sub hdiv).mul
        (continuousAt_const.sub (continuousAt_const.mul hdiv))).div
        ((continuousAt_const.sub (continuousAt_const.mul hdiv)).mul
         (continuousAt_const.sub (continuousAt_const.mul hdiv)))
        (mul_ne_zero (hom_av s hs).1 (hom_av s hs).2)
  have hR_cont : ContinuousAt R w := by
    have ho := isOpen_avoid p₁ p₂ (remCorners μ)
    exact (psiC_diffOn h μ (fun _ hu => hu)).continuousOn.continuousAt (ho.mem_nhds hμ_av)
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcL⟩ := Metric.continuousAt_iff.mp hL_cont (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hcR⟩ := Metric.continuousAt_iff.mp hR_cont (ε / 2) (half_pos hε)
  obtain ⟨u, hu_dist, hu_ne, hu_gen⟩ :=
    exists_generic_near p₁ p₂ w hp₁ hp₂ hw (lt_min hδ₁ hδ₂)
  have hLR_u : L u = R u := by
    simp only [L, R, psiC_eq_box_prod hp₁ hp₂ hu_ne hu_gen hν,
      psiC_eq_box_prod hp₁ hp₂ hu_ne hu_gen hμ]
    have hsplit : boxes ν = boxes μ ∪ (boxes ν \ boxes μ) :=
      (Finset.union_sdiff_of_subset hsub).symm
    have hvp : (∏ s ∈ boxes ν, (omK p₁ p₂ (zBox p₁ p₂ s / u))⁻¹) =
        (∏ s ∈ boxes μ, (omK p₁ p₂ (zBox p₁ p₂ s / u))⁻¹) *
        (∏ s ∈ boxes ν \ boxes μ, (omK p₁ p₂ (zBox p₁ p₂ s / u))⁻¹) := by
      conv_lhs => rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
    rw [hvp, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    have hcanc : ∀ s ∈ boxes ν \ boxes μ,
        (omK p₁ p₂ (zBox p₁ p₂ s / u))⁻¹ * omK p₁ p₂ (zBox p₁ p₂ s / u) = 1 := by
      intro s _
      refine inv_mul_cancel₀ ?_
      unfold omK
      have hz := zBox_ne_zero hp₁ hp₂ s
      have hne_z : ∀ a b : ℤ, 1 - p₁ ^ a * p₂ ^ b * (zBox p₁ p₂ s / u) ≠ 0 := by
        intro a b heq
        have h1 : p₁ ^ a * p₂ ^ b * zBox p₁ p₂ s = u :=
          (div_eq_one_iff_eq hu_ne).mp (by
            rw [← mul_div_assoc] at heq; exact (sub_eq_zero.mp heq).symm)
        apply hu_gen (a - (s.1 : ℤ)) (b - (s.2 : ℤ))
        have heq1 : (p₁⁻¹) ^ (a - (s.1 : ℤ)) * (p₂⁻¹) ^ (b - (s.2 : ℤ)) * u = 1 := by
          have hz1 : (p₁⁻¹) ^ (a - (s.1 : ℤ)) * (p₁ ^ a * (p₁⁻¹) ^ s.1) = 1 := by
            rw [inv_zpow, ← zpow_neg, neg_sub, sub_eq_add_neg, zpow_add₀ hp₁, zpow_natCast,
              inv_pow]
            calc p₁ ^ s.1 * p₁ ^ (-a) * (p₁ ^ a * (p₁ ^ s.1)⁻¹)
                = (p₁ ^ s.1 * (p₁ ^ s.1)⁻¹) * (p₁ ^ (-a) * p₁ ^ a) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ hp₁), ← zpow_add₀ hp₁,
                            neg_add_cancel, zpow_zero, mul_one]
          have hz2 : (p₂⁻¹) ^ (b - (s.2 : ℤ)) * (p₂ ^ b * (p₂⁻¹) ^ s.2) = 1 := by
            rw [inv_zpow, ← zpow_neg, neg_sub, sub_eq_add_neg, zpow_add₀ hp₂, zpow_natCast,
              inv_pow]
            calc p₂ ^ s.2 * p₂ ^ (-b) * (p₂ ^ b * (p₂ ^ s.2)⁻¹)
                = (p₂ ^ s.2 * (p₂ ^ s.2)⁻¹) * (p₂ ^ (-b) * p₂ ^ b) := by ring
              _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ hp₂), ← zpow_add₀ hp₂,
                            neg_add_cancel, zpow_zero, mul_one]
          rw [← h1, zBox]
          calc (p₁⁻¹) ^ (a - (s.1 : ℤ)) * (p₂⁻¹) ^ (b - (s.2 : ℤ)) *
                (p₁ ^ a * p₂ ^ b * ((p₁⁻¹) ^ s.1 * (p₂⁻¹) ^ s.2))
              = ((p₁⁻¹) ^ (a - (s.1 : ℤ)) * (p₁ ^ a * (p₁⁻¹) ^ s.1)) *
                ((p₂⁻¹) ^ (b - (s.2 : ℤ)) * (p₂ ^ b * (p₂⁻¹) ^ s.2)) := by ring
            _ = 1 := by rw [hz1, hz2, mul_one]
        rw [heq1, sub_self]
      have hne1 : 1 - zBox p₁ p₂ s / u ≠ 0 := by simpa using hne_z 0 0
      have hne2 : 1 - p₁ * p₂ * (zBox p₁ p₂ s / u) ≠ 0 := by simpa [zpow_one] using hne_z 1 1
      have hne3 : 1 - p₁ * (zBox p₁ p₂ s / u) ≠ 0 := by simpa [zpow_one] using hne_z 1 0
      have hne4 : 1 - p₂ * (zBox p₁ p₂ s / u) ≠ 0 := by simpa [zpow_one] using hne_z 0 1
      exact div_ne_zero (mul_ne_zero hne1 hne2) (mul_ne_zero hne3 hne4)
    rw [Finset.prod_congr rfl hcanc, Finset.prod_const_one, mul_one]
  calc dist (L w) (R w) ≤ dist (L w) (L u) + dist (R u) (R w) := by
        rw [← hLR_u]; exact dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by
        rw [dist_comm (L w)]
        have hd1 : dist (L u) (L w) ≤ ε / 2 :=
          le_of_lt (hcL (lt_of_lt_of_le hu_dist (min_le_left δ₁ δ₂)))
        have hd2 : dist (R u) (R w) ≤ ε / 2 :=
          le_of_lt (hcR (lt_of_lt_of_le hu_dist (min_le_right δ₁ δ₂)))
        exact add_le_add hd1 hd2
    _ = ε := add_halves ε

private lemma psiCHat_eval_corner {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {lam : List ℕ}
    (hlam : IsPartition lam) {s₀ : ℕ × ℕ} (hs₀ : s₀ ∈ remCorners lam) :
    psiCHat p₁ p₂ lam s₀ (zBox p₁ p₂ s₀) =
      -cFac p₁ p₂ * psiC p₁ p₂ (decRow lam s₀.2) (zBox p₁ p₂ s₀) := by
  obtain ⟨hp₁, hp₂⟩ := injMod_p_ne h
  obtain ⟨hν, hν_boxes⟩ := decRow_spec hlam hs₀
  set ν := decRow lam s₀.2
  set z₀ := zBox p₁ p₂ s₀
  have hz₀ : z₀ ≠ 0 := zBox_ne_zero hp₁ hp₂ s₀
  have hs₀_box : s₀ ∈ boxes lam := ((mem_remCorners_iff hlam s₀).mp hs₀).1
  have hhat_av : ∀ c ∈ (remCorners lam).erase s₀, z₀ ≠ zBox p₁ p₂ c := fun c hc heq =>
    (Finset.mem_erase.mp hc).1 (injMod_norm_inj h (congr_arg norm heq)).symm
  have hν_av : ∀ c ∈ remCorners ν, z₀ ≠ zBox p₁ p₂ c := fun c hc heq => by
    have hcb : c ∈ boxes ν := ((mem_remCorners_iff hν c).mp hc).1
    have hcs : s₀ = c := injMod_norm_inj h (congr_arg norm heq)
    rw [hν_boxes, ← hcs] at hcb
    exact (Finset.notMem_erase s₀ (boxes lam)) hcb
  have h1m12 : 1 - p₁⁻¹ * p₂⁻¹ ≠ 0 := by simpa only [zpow_one] using injMod_gen h 1 1 (by simp)
  set F : ℂ → ℂ := fun u =>
    psiC p₁ p₂ ν u * ((1 - p₁⁻¹ * z₀⁻¹ * u) * (1 - p₂⁻¹ * z₀⁻¹ * u)) /
      (1 - p₁⁻¹ * p₂⁻¹ * z₀⁻¹ * u)
  have hL_cont : ContinuousAt (psiCHat p₁ p₂ lam s₀) z₀ := by
    have ho := isOpen_avoid p₁ p₂ ((remCorners lam).erase s₀)
    exact (psiCHat_diffOn h lam s₀ (fun _ hu => hu)).continuousOn.continuousAt (ho.mem_nhds hhat_av)
  have hF_cont : ContinuousAt F z₀ := by
    have ho := isOpen_avoid p₁ p₂ (remCorners ν)
    have hcν := (psiC_diffOn h ν (fun _ hu => hu)).continuousOn.continuousAt (ho.mem_nhds hν_av)
    have hden : 1 - p₁⁻¹ * p₂⁻¹ * z₀⁻¹ * z₀ ≠ 0 := by
      rwa [mul_assoc (p₁⁻¹ * p₂⁻¹), inv_mul_cancel₀ hz₀, mul_one]
    exact (hcν.mul ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden
  have heq : psiCHat p₁ p₂ lam s₀ z₀ = F z₀ := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨δ₁, hδ₁, hcL⟩ := Metric.continuousAt_iff.mp hL_cont (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hcF⟩ := Metric.continuousAt_iff.mp hF_cont (ε / 2) (half_pos hε)
    obtain ⟨u, hu_dist, hu_ne, hu_gen⟩ :=
      exists_generic_near p₁ p₂ z₀ hp₁ hp₂ hz₀ (lt_min hδ₁ hδ₂)
    have h1uz : 1 - u / z₀ ≠ 0 := by
      have := hu_gen (-(s₀.1 : ℤ)) (-(s₀.2 : ℤ))
      simpa [z₀, zBox, div_eq_mul_inv, mul_inv, zpow_neg, zpow_natCast, mul_comm,
        mul_left_comm, mul_assoc] using this
    have hu_eq : psiCHat p₁ p₂ lam s₀ u = F u := by
      have hlam_u := psiC_eq_psiCHat_div (p₁ := p₁) (p₂ := p₂) hs₀ u
      rw [eq_div_iff h1uz] at hlam_u
      rw [← hlam_u, psiC_eq_box_prod hp₁ hp₂ hu_ne hu_gen hlam]
      have hbox_split : boxes lam = insert s₀ (boxes ν) := by
        rw [hν_boxes, Finset.insert_erase hs₀_box]
      rw [hbox_split, Finset.prod_insert (by rw [hν_boxes]; exact Finset.notMem_erase _ _),
        mul_left_comm (1 - u), ← psiC_eq_box_prod hp₁ hp₂ hu_ne hu_gen hν,
        omK_inv_box_eq hp₁ hp₂ hu_ne s₀]
      have hzinv : (p₁⁻¹) ^ (-(s₀.1 : ℤ)) * (p₂⁻¹) ^ (-(s₀.2 : ℤ)) = z₀⁻¹ := by
        simp only [z₀, zBox, zpow_neg, zpow_natCast, mul_inv_rev]; ring
      have hz1 : (p₁⁻¹) ^ (1 - (s₀.1 : ℤ)) * (p₂⁻¹) ^ (-(s₀.2 : ℤ)) = p₁⁻¹ * z₀⁻¹ := by
        rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₁), zpow_one, mul_assoc, hzinv]
      have hz2 : (p₁⁻¹) ^ (-(s₀.1 : ℤ)) * (p₂⁻¹) ^ (1 - (s₀.2 : ℤ)) = p₂⁻¹ * z₀⁻¹ := by
        rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₂), zpow_one, mul_left_comm, hzinv]
      have hz12 : (p₁⁻¹) ^ (1 - (s₀.1 : ℤ)) * (p₂⁻¹) ^ (1 - (s₀.2 : ℤ)) =
          p₁⁻¹ * p₂⁻¹ * z₀⁻¹ := by
        rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₁),
          zpow_add₀ (inv_ne_zero hp₂), zpow_one, zpow_one, ← hzinv]; ring
      rw [hzinv, hz1, hz2, hz12, show z₀⁻¹ * u = u / z₀ by rw [div_eq_mul_inv, mul_comm]]
      simp only [F]
      rw [show (1 - p₁⁻¹ * z₀⁻¹ * u) * (1 - p₂⁻¹ * z₀⁻¹ * u) /
              ((1 - u / z₀) * (1 - p₁⁻¹ * p₂⁻¹ * z₀⁻¹ * u)) * psiC p₁ p₂ ν u * (1 - u / z₀) =
          psiC p₁ p₂ ν u * ((1 - p₁⁻¹ * z₀⁻¹ * u) * (1 - p₂⁻¹ * z₀⁻¹ * u)) * (1 - u / z₀) /
            ((1 - p₁⁻¹ * p₂⁻¹ * z₀⁻¹ * u) * (1 - u / z₀)) by ring,
        mul_div_mul_right _ _ h1uz]
    calc dist (psiCHat p₁ p₂ lam s₀ z₀) (F z₀)
        ≤ dist (psiCHat p₁ p₂ lam s₀ z₀) (psiCHat p₁ p₂ lam s₀ u) + dist (F u) (F z₀) := by
          rw [← hu_eq]; exact dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by
          rw [dist_comm (psiCHat p₁ p₂ lam s₀ z₀)]
          have hd1 : dist (psiCHat p₁ p₂ lam s₀ u) (psiCHat p₁ p₂ lam s₀ z₀) ≤ ε / 2 :=
            le_of_lt (hcL (lt_of_lt_of_le hu_dist (min_le_left δ₁ δ₂)))
          have hd2 : dist (F u) (F z₀) ≤ ε / 2 :=
            le_of_lt (hcF (lt_of_lt_of_le hu_dist (min_le_right δ₁ δ₂)))
          exact add_le_add hd1 hd2
      _ = ε := add_halves ε
  rw [heq]
  simp only [F, mul_assoc p₁⁻¹ z₀⁻¹, mul_assoc p₂⁻¹ z₀⁻¹, mul_assoc (p₁⁻¹ * p₂⁻¹) z₀⁻¹,
    inv_mul_cancel₀ hz₀, mul_one]
  have h1p12 : 1 - p₁ * p₂ ≠ 0 := by
    intro h0
    have := congr_arg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, norm_one] at this
    nlinarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hnum : (1 - p₁⁻¹) * (1 - p₂⁻¹) / (1 - p₁⁻¹ * p₂⁻¹) = -cFac p₁ p₂ := by
    unfold cFac
    rw [div_eq_iff h1m12]
    have e1 : (1 - p₁) * p₁⁻¹ = -(1 - p₁⁻¹) := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hp₁]; ring
    have e2 : (1 - p₂) * p₂⁻¹ = -(1 - p₂⁻¹) := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hp₂]; ring
    have h1 : (1 - p₁⁻¹) * (1 - p₂⁻¹) = (1 - p₁) * (1 - p₂) * (p₁⁻¹ * p₂⁻¹) := by
      calc (1 - p₁⁻¹) * (1 - p₂⁻¹) = (-(1 - p₁⁻¹)) * (-(1 - p₂⁻¹)) := by ring
        _ = ((1 - p₁) * p₁⁻¹) * ((1 - p₂) * p₂⁻¹) := by rw [e1, e2]
        _ = (1 - p₁) * (1 - p₂) * (p₁⁻¹ * p₂⁻¹) := by ring
    have h2 : 1 - p₁⁻¹ * p₂⁻¹ = -(1 - p₁ * p₂) * (p₁⁻¹ * p₂⁻¹) := by
      rw [neg_mul, sub_mul, one_mul, mul_mul_mul_comm p₁ p₂, mul_inv_cancel₀ hp₁,
        mul_inv_cancel₀ hp₂, one_mul, neg_sub]
    rw [h1, h2]
    calc (1 - p₁) * (1 - p₂) * (p₁⁻¹ * p₂⁻¹)
        = (1 - p₁) * (1 - p₂) / (1 - p₁ * p₂) * (1 - p₁ * p₂) * (p₁⁻¹ * p₂⁻¹) := by
          rw [div_mul_cancel₀ _ h1p12]
      _ = -((1 - p₁) * (1 - p₂) / (1 - p₁ * p₂)) * (-(1 - p₁ * p₂) * (p₁⁻¹ * p₂⁻¹)) := by ring
  rw [mul_div_assoc, hnum]; ring

/-! ### Kernel analyticity and single-group torus integrals -/

private lemma omK_den_ne {p₁ p₂ x : ℂ} (hx1 : ‖p₁ * x‖ < 1) (hx2 : ‖p₂ * x‖ < 1) :
    (1 - p₁ * x) * (1 - p₂ * x) ≠ 0 :=
  mul_ne_zero
    (fun h0 => by have := congr_arg norm (sub_eq_zero.mp h0).symm; rw [norm_one] at this; linarith)
    (fun h0 => by have := congr_arg norm (sub_eq_zero.mp h0).symm; rw [norm_one] at this; linarith)

private lemma omK_diffAt_num {p₁ p₂ u w : ℂ}
    (h1 : ‖p₁ * (w / u)‖ < 1) (h2 : ‖p₂ * (w / u)‖ < 1) :
    DifferentiableAt ℂ (fun z : ℂ => omK p₁ p₂ (z / u)) w := by
  unfold omK
  have hd : DifferentiableAt ℂ (fun z : ℂ => z / u) w := differentiableAt_id.div_const u
  exact (((differentiableAt_const 1).sub hd).mul
    ((differentiableAt_const 1).sub (hd.const_mul (p₁ * p₂)))).div
    (((differentiableAt_const 1).sub (hd.const_mul p₁)).mul
     ((differentiableAt_const 1).sub (hd.const_mul p₂))) (omK_den_ne h1 h2)

private lemma omK_diffAt_den {p₁ p₂ u w : ℂ} (hw : w ≠ 0)
    (h1 : ‖p₁ * (u / w)‖ < 1) (h2 : ‖p₂ * (u / w)‖ < 1) :
    DifferentiableAt ℂ (fun z : ℂ => omK p₁ p₂ (u / z)) w := by
  unfold omK
  have hd : DifferentiableAt ℂ (fun z : ℂ => u / z) w :=
    (differentiableAt_const u).div differentiableAt_id hw
  exact (((differentiableAt_const 1).sub hd).mul
    ((differentiableAt_const 1).sub (hd.const_mul (p₁ * p₂)))).div
    (((differentiableAt_const 1).sub (hd.const_mul p₁)).mul
     ((differentiableAt_const 1).sub (hd.const_mul p₂))) (omK_den_ne h1 h2)

private lemma omK_pair_diffOn {p₁ p₂ u : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hrat : max ‖p₁‖ ‖p₂‖ * R₂ < R₁) (hu1 : R₁ ≤ ‖u‖) (hu2 : ‖u‖ ≤ R₂) :
    ∃ V : Set ℂ, IsOpen V ∧ (∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ V) ∧
      DifferentiableOn ℂ (fun w => omK p₁ p₂ (w / u) * omK p₁ p₂ (u / w)) V := by
  set m := max ‖p₁‖ ‖p₂‖
  have hm_nn : 0 ≤ m := le_trans (norm_nonneg p₁) (le_max_left _ _)
  -- Pick `ε > 0` with `R₁ - ε > 0` and `m * (R₂ + ε) < R₁ - ε`
  set ε := min (R₁ / 2) ((R₁ - m * R₂) / (2 * (m + 1)))
  have hε : 0 < ε := lt_min (half_pos hR₁) (div_pos (by linarith) (by positivity))
  have hR₁ε : 0 < R₁ - ε := by have : ε ≤ R₁ / 2 := min_le_left _ _; linarith
  have hratε : m * (R₂ + ε) < R₁ - ε := by
    have hle : ε ≤ (R₁ - m * R₂) / (2 * (m + 1)) := min_le_right _ _
    have hmul : ε * (m + 1) ≤ (R₁ - m * R₂) / 2 := by
      have hp : 0 < m + 1 := by positivity
      calc ε * (m + 1) ≤ (R₁ - m * R₂) / (2 * (m + 1)) * (m + 1) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hp)
        _ = (R₁ - m * R₂) / 2 := by field_simp [ne_of_gt hp]
    linarith
  set V : Set ℂ := {w : ℂ | R₁ - ε < ‖w‖ ∧ ‖w‖ < R₂ + ε}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨V, hV_open, fun w hw1 hw2 => ⟨by linarith, by linarith⟩, fun w ⟨hw1, hw2⟩ => ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hR₁ hu1
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₁ε (le_of_lt hw1)
  have hb1 : ∀ p : ℂ, ‖p‖ ≤ m → ‖p * (w / u)‖ < 1 := fun p hp => by
    rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ hu_pos]
    calc ‖p‖ * ‖w‖ ≤ m * (R₂ + ε) :=
          mul_le_mul hp (le_of_lt hw2) (le_of_lt hw_pos) hm_nn
      _ < R₁ - ε := hratε
      _ < 1 * ‖u‖ := by linarith
  have hb2 : ∀ p : ℂ, ‖p‖ ≤ m → ‖p * (u / w)‖ < 1 := fun p hp => by
    rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ hw_pos]
    calc ‖p‖ * ‖u‖ ≤ m * (R₂ + ε) :=
          mul_le_mul hp (by linarith) (le_of_lt hu_pos) hm_nn
      _ < R₁ - ε := hratε
      _ < 1 * ‖w‖ := by linarith
  exact ((omK_diffAt_num (hb1 p₁ (le_max_left _ _))
      (hb1 p₂ (le_max_right _ _))).mul
    (omK_diffAt_den (norm_pos_iff.mp hw_pos) (hb2 p₁ (le_max_left _ _))
      (hb2 p₂ (le_max_right _ _)))).differentiableWithinAt

private lemma continuous_omK_circle {α : Type*} [TopologicalSpace α]
    {p₁ p₂ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hr1 : max ‖p₁‖ ‖p₂‖ * R₁ < R₂) {g₁ g₂ : α → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun x : α => omK p₁ p₂ (cExp R₁ (g₁ x) / cExp R₂ (g₂ x))) := by
  unfold omK
  have hq : Continuous (fun x : α => cExp R₁ (g₁ x) / cExp R₂ (g₂ x)) :=
    ((continuous_cExp_θ R₁).comp hg₁).div
      ((continuous_cExp_θ R₂).comp hg₂) fun x => cExp_ne_zero hR₂ (g₂ x)
  refine ((continuous_const.sub hq).mul
    (continuous_const.sub (continuous_const.mul hq))).div
    ((continuous_const.sub (continuous_const.mul hq)).mul
     (continuous_const.sub (continuous_const.mul hq))) fun x => ?_
  refine omK_den_ne ?_ ?_
  · rw [norm_mul, norm_div, norm_cExp (le_of_lt hR₁), norm_cExp (le_of_lt hR₂),
      ← mul_div_assoc, div_lt_iff₀ hR₂, one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hR₁)) hr1
  · rw [norm_mul, norm_div, norm_cExp (le_of_lt hR₁), norm_cExp (le_of_lt hR₂),
      ← mul_div_assoc, div_lt_iff₀ hR₂, one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hR₁)) hr1

private lemma norm_omK_unit_le {p₁ p₂ x : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1) (hx : ‖x‖ = 1) :
    ‖omK p₁ p₂ x‖ ≤ 4 / ((1 - ‖p₁‖) * (1 - ‖p₂‖)) := by
  unfold omK
  rw [norm_div, norm_mul, norm_mul]
  have hd1 : 1 - ‖p₁‖ ≤ ‖1 - p₁ * x‖ := by
    have := norm_sub_norm_le (1 : ℂ) (p₁ * x)
    rw [norm_one, norm_mul, hx, mul_one] at this; linarith
  have hd2 : 1 - ‖p₂‖ ≤ ‖1 - p₂ * x‖ := by
    have := norm_sub_norm_le (1 : ℂ) (p₂ * x)
    rw [norm_one, norm_mul, hx, mul_one] at this; linarith
  have hn1 : ‖1 - x‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) x; rw [norm_one, hx] at this; linarith
  have hn2 : ‖1 - p₁ * p₂ * x‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (p₁ * p₂ * x)
    rw [norm_one, norm_mul, norm_mul, hx, mul_one] at this
    have hmul : ‖p₁‖ * ‖p₂‖ ≤ 1 :=
      mul_le_one₀ (le_of_lt hp₁) (norm_nonneg p₂) (le_of_lt hp₂)
    linarith
  have hden_pos : 0 < (1 - ‖p₁‖) * (1 - ‖p₂‖) := mul_pos (by linarith) (by linarith)
  calc ‖1 - x‖ * ‖1 - p₁ * p₂ * x‖ / (‖1 - p₁ * x‖ * ‖1 - p₂ * x‖)
      ≤ 4 / (‖1 - p₁ * x‖ * ‖1 - p₂ * x‖) := by
        refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        nlinarith [norm_nonneg (1 - x), norm_nonneg (1 - p₁ * p₂ * x)]
    _ ≤ 4 / ((1 - ‖p₁‖) * (1 - ‖p₂‖)) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos
          (mul_le_mul hd1 hd2 (by linarith) (norm_nonneg _))

private noncomputable def torusMixed (p₁ p₂ : ℂ) (k : ℕ) (rad : Fin k → ℝ) (f : ℂ → ℂ) : ℂ :=
  torusAvg k fun θ =>
    (∏ a : Fin k, f (cExp (rad a) (θ a))) *
    (∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
      omK p₁ p₂ (cExp (rad a) (θ a) / cExp (rad b) (θ b)))

private noncomputable def torusJ (p₁ p₂ : ℂ) (k : ℕ) (R : ℝ) (f : ℂ → ℂ) : ℂ :=
  ((k.factorial : ℂ))⁻¹ * torusMixed p₁ p₂ k (fun _ => R) f

private noncomputable def vacJ (p₁ p₂ : ℂ) (m : ℕ) : ℂ :=
  torusJ p₁ p₂ m 1 (fun _ => 1)

private lemma vacJ_zero (p₁ p₂ : ℂ) : vacJ p₁ p₂ 0 = 1 := by
  simp [vacJ, torusJ, torusMixed, torusAvg]

private lemma cExp_div_cExp {R : ℝ} (hR : 0 < R) (θ₁ θ₂ : ℝ) :
    cExp R θ₁ / cExp R θ₂ = cExp 1 θ₁ / cExp 1 θ₂ := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  simp [cExp, mul_div_mul_left _ _ hRc]

/-- Factor out coordinate `j : Fin (k + 1)` from the `torusMixed` integrand -/
private lemma torusMixed_factor (p₁ p₂ : ℂ) (k : ℕ) (j : Fin (k + 1))
    (rad : Fin k → ℝ) (rj : ℝ) (f : ℂ → ℂ) (rest : Fin k → ℝ) (φ : ℝ) :
    let rad' : Fin (k + 1) → ℝ := j.insertNth rj rad
    let θ : Fin (k + 1) → ℝ := j.insertNth φ rest
    (∏ a : Fin (k + 1), f (cExp (rad' a) (θ a))) *
      (∏ a : Fin (k + 1), ∏ b ∈ Finset.univ.erase a,
        omK p₁ p₂ (cExp (rad' a) (θ a) / cExp (rad' b) (θ b))) =
    ((∏ a : Fin k, f (cExp (rad a) (rest a))) *
      (∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
        omK p₁ p₂ (cExp (rad a) (rest a) / cExp (rad b) (rest b)))) *
    (f (cExp rj φ) * ∏ a : Fin k,
      (omK p₁ p₂ (cExp rj φ / cExp (rad a) (rest a)) *
       omK p₁ p₂ (cExp (rad a) (rest a) / cExp rj φ))) := by
  intro rad' θ
  have hf : (∏ a : Fin (k + 1), f (cExp (rad' a) (θ a))) =
      f (cExp rj φ) * ∏ a : Fin k, f (cExp (rad a) (rest a)) := by
    rw [Fin.prod_univ_succAbove _ j]
    simp [rad', θ]
  have hom : (∏ a : Fin (k + 1), ∏ b ∈ Finset.univ.erase a,
      omK p₁ p₂ (cExp (rad' a) (θ a) / cExp (rad' b) (θ b))) =
      (∏ a : Fin k, omK p₁ p₂ (cExp rj φ / cExp (rad a) (rest a))) *
      ((∏ a : Fin k, omK p₁ p₂ (cExp (rad a) (rest a) / cExp rj φ)) *
       (∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
         omK p₁ p₂ (cExp (rad a) (rest a) / cExp (rad b) (rest b)))) := by
    rw [Fin.prod_univ_succAbove _ j]
    have hj_row : (∏ b ∈ Finset.univ.erase j,
        omK p₁ p₂ (cExp (rad' j) (θ j) / cExp (rad' b) (θ b))) =
        ∏ a : Fin k, omK p₁ p₂ (cExp rj φ / cExp (rad a) (rest a)) := by
      have her : (Finset.univ.erase j : Finset (Fin (k + 1))) =
          Finset.univ.image j.succAbove := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun hb => Fin.exists_succAbove_eq hb,
          fun ⟨a, ha⟩ => ha ▸ Fin.succAbove_ne j a⟩
      rw [her, Finset.prod_image fun _ _ _ _ he => Fin.succAbove_right_injective he]
      simp [rad', θ]
    have hrest_rows : ∀ a : Fin k,
        (∏ b ∈ Finset.univ.erase (j.succAbove a),
          omK p₁ p₂ (cExp (rad' (j.succAbove a)) (θ (j.succAbove a)) / cExp (rad' b) (θ b))) =
        omK p₁ p₂ (cExp (rad a) (rest a) / cExp rj φ) *
          ∏ b ∈ Finset.univ.erase a,
            omK p₁ p₂ (cExp (rad a) (rest a) / cExp (rad b) (rest b)) := by
      intro a
      have hjmem : j ∈ (Finset.univ.erase (j.succAbove a) : Finset (Fin (k + 1))) :=
        Finset.mem_erase.mpr ⟨(Fin.succAbove_ne j a).symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ hjmem]
      have her2 : ((Finset.univ.erase (j.succAbove a)).erase j : Finset (Fin (k + 1))) =
          (Finset.univ.erase a).image j.succAbove := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · rintro ⟨hbj, hba⟩
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hbj
          exact ⟨m, fun hma => hba (hma ▸ rfl), rfl⟩
        · rintro ⟨m, hma, rfl⟩
          exact ⟨Fin.succAbove_ne j m, fun h => hma (Fin.succAbove_right_injective h)⟩
      rw [her2, Finset.prod_image fun _ _ _ _ he => Fin.succAbove_right_injective he]
      simp [rad', θ]
    rw [hj_row, Finset.prod_congr rfl fun a _ => hrest_rows a, Finset.prod_mul_distrib]
  rw [hf, hom, Finset.prod_mul_distrib]
  ring

private lemma continuous_torusMixed_integrand {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    {k : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hrat : max ‖p₁‖ ‖p₂‖ * R₂ < R₁)
    (rad : Fin k → ℝ) (hrad : ∀ a, R₁ ≤ rad a ∧ rad a ≤ R₂)
    {f : ℂ → ℂ} (hf : ∀ a, Continuous fun θ : ℝ => f (cExp (rad a) θ)) :
    Continuous (fun θ : Fin k → ℝ =>
      (∏ a : Fin k, f (cExp (rad a) (θ a))) *
      (∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
        omK p₁ p₂ (cExp (rad a) (θ a) / cExp (rad b) (θ b)))) := by
  have hm_nn : 0 ≤ max ‖p₁‖ ‖p₂‖ := le_trans (norm_nonneg p₁) (le_max_left _ _)
  have hc1 : Continuous (fun θ : Fin k → ℝ => ∏ a : Fin k, f (cExp (rad a) (θ a))) :=
    continuous_finsetProd _ fun a _ => (hf a).comp (continuous_apply a)
  have hc2 : Continuous (fun θ : Fin k → ℝ => ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
      omK p₁ p₂ (cExp (rad a) (θ a) / cExp (rad b) (θ b))) := by
    refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
    have ha := hrad a; have hb := hrad b
    have hr1 : max ‖p₁‖ ‖p₂‖ * rad a < rad b :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha.2 hm_nn) (lt_of_lt_of_le hrat hb.1)
    have _ := hp₁; have _ := hp₂
    exact continuous_omK_circle (lt_of_lt_of_le hR₁ ha.1) (lt_of_lt_of_le hR₁ hb.1)
      hr1 (continuous_apply a) (continuous_apply b)
  exact hc1.mul hc2

/-- Change a single coordinate `j`'s radius from `R₂` to `R₁` when `f` has no poles in `[R₁, R₂]` -/
private lemma torusMixed_shift_one {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    {k : ℕ} (j : Fin (k + 1)) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hrat : max ‖p₁‖ ‖p₂‖ * R₂ < R₁) (rad : Fin k → ℝ)
    (hrad : ∀ a, R₁ ≤ rad a ∧ rad a ≤ R₂)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U) (hdiff : DifferentiableOn ℂ f U) :
    torusMixed p₁ p₂ (k + 1) (j.insertNth R₂ rad) f =
      torusMixed p₁ p₂ (k + 1) (j.insertNth R₁ rad) f := by
  have hrad_in : ∀ r : ℝ, R₁ ≤ r → r ≤ R₂ → ∀ a : Fin (k + 1), R₁ ≤ j.insertNth (α := fun _ => ℝ) r rad a ∧ j.insertNth (α := fun _ => ℝ) r rad a ≤ R₂ :=
    fun r hr1 hr2 a => by
      by_cases ha : a = j
      · rw [ha, Fin.insertNth_apply_same]; exact ⟨hr1, hr2⟩
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq ha; rw [Fin.insertNth_apply_succAbove]; exact hrad m
  have hf_c : ∀ r : ℝ, R₁ ≤ r → r ≤ R₂ → Continuous fun θ : ℝ => f (cExp r θ) :=
    fun r hr1 hr2 => hdiff.continuousOn.comp_continuous (continuous_cExp_θ r) fun θ =>
      hsub _ (by rw [norm_cExp (by linarith)]; exact hr1)
        (by rw [norm_cExp (by linarith)]; exact hr2)
  unfold torusMixed
  rw [torusAvg_extract k j (continuous_torusMixed_integrand hp₁ hp₂ hR₁ hrat _
      (hrad_in R₂ hR le_rfl) fun a => hf_c _ (hrad_in R₂ hR le_rfl a).1 (hrad_in R₂ hR le_rfl a).2),
    torusAvg_extract k j (continuous_torusMixed_integrand hp₁ hp₂ hR₁ hrat _
      (hrad_in R₁ le_rfl hR) fun a => hf_c _ (hrad_in R₁ le_rfl hR a).1 (hrad_in R₁ le_rfl hR a).2)]
  refine torusAvg_congr fun rest => ?_
  have hpull : ∀ (c x : ℂ), ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c * x) =
      c * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * x) := fun c x => by ring
  simp_rw [torusMixed_factor, intervalIntegral.integral_const_mul]
  rw [hpull, hpull]
  congr 1
  -- Apply 1-variable `circleAvg_eq_of_diffOn`.
  choose V hVo hVsub hVd using fun a : Fin k =>
    omK_pair_diffOn (p₁ := p₁) (p₂ := p₂) (u := cExp (rad a) (rest a)) hR₁ hrat
      (by rw [norm_cExp (lt_of_lt_of_le hR₁ (hrad a).1).le]; exact (hrad a).1)
      (by rw [norm_cExp (lt_of_lt_of_le hR₁ (hrad a).1).le]; exact (hrad a).2)
  set W : Set ℂ := U ∩ ⋂ a : Fin k, V a
  have hWo : IsOpen W := hU.inter (isOpen_iInter_of_finite hVo)
  have hWsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ W := fun w h1 h2 =>
    ⟨hsub w h1 h2, Set.mem_iInter.mpr fun a => hVsub a w h1 h2⟩
  have hWd : DifferentiableOn ℂ (fun w => f w * ∏ a : Fin k,
      (omK p₁ p₂ (w / cExp (rad a) (rest a)) * omK p₁ p₂ (cExp (rad a) (rest a) / w))) W :=
    (hdiff.mono Set.inter_subset_left).mul (DifferentiableOn.fun_finsetProd fun a _ =>
      (hVd a).mono fun _ hw => Set.mem_iInter.mp hw.2 a)
  exact circleAvg_eq_of_diffOn hR₁ hR hWo hWsub hWd

private lemma torusMixed_all_eq {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    {k : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hrat : max ‖p₁‖ ‖p₂‖ * R₂ < R₁)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U) (hdiff : DifferentiableOn ℂ f U)
    (m : ℕ) (hm : m ≤ k) :
    let radOf : ℕ → Fin k → ℝ := fun t a => if a.1 < t then R₁ else R₂
    torusMixed p₁ p₂ k (radOf 0) f = torusMixed p₁ p₂ k (radOf m) f := by
  intro radOf
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih (by omega)]
    cases k with
    | zero => omega
    | succ k' =>
      set j : Fin (k' + 1) := ⟨m, hm⟩
      set rad : Fin k' → ℝ := fun a => radOf m (j.succAbove a)
      have h1 : radOf m = j.insertNth R₂ rad := by
        ext a; refine j.succAboveCases ?_ (fun b => by simp [rad]) a
        simp [radOf, j]
      have h2 : radOf (m + 1) = j.insertNth R₁ rad := by
        ext a; refine j.succAboveCases ?_ (fun b => ?_) a
        · simp [radOf, j]
        · simp only [Fin.insertNth_apply_succAbove, rad, radOf]
          have hne : (j.succAbove b).1 ≠ m := fun h => Fin.succAbove_ne j b (Fin.ext h)
          by_cases hlt : (j.succAbove b).1 < m
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      have hrad : ∀ a, R₁ ≤ rad a ∧ rad a ≤ R₂ := fun a => by
        simp only [rad, radOf]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      rw [h1, h2]
      exact torusMixed_shift_one hp₁ hp₂ j hR₁ hR hrat rad hrad hU hsub hdiff

/-- Multi-step no-pole annulus invariance of `torusJ` (no ratio restriction on `R₁ ≤ R₂`) -/
private lemma torusJ_shift {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    (k : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U) (hdiff : DifferentiableOn ℂ f U) :
    torusJ p₁ p₂ k R₂ f = torusJ p₁ p₂ k R₁ f := by
  set m := max ‖p₁‖ ‖p₂‖
  have hm_lt : m < 1 := max_lt hp₁ hp₂
  have hm_nn : 0 ≤ m := le_trans (norm_nonneg p₁) (le_max_left _ _)
  set ρ : ℝ := (1 + m) / 2
  have hρ_gt : m < ρ := by change m < (1 + m) / 2; linarith
  have hρ_lt : ρ < 1 := by change (1 + m) / 2 < 1; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hR₁ hR₂) hρ_lt
  have hNR : ρ ^ N * R₂ ≤ R₁ := le_of_lt ((lt_div_iff₀ hR₂).mp hN)
  let r : ℕ → ℝ := fun n => max R₁ (ρ ^ n * R₂)
  have hr_step : ∀ n : ℕ, torusJ p₁ p₂ k (r 0) f = torusJ p₁ p₂ k (r n) f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih]
      have h1 : R₁ ≤ r (n + 1) := le_max_left _ _
      have h2 : r (n + 1) ≤ r n := max_le_max_left R₁
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (le_of_lt hρ_pos) (le_of_lt hρ_lt)
          (Nat.le_succ n)) (le_of_lt hR₂))
      have h3 : r n ≤ R₂ := max_le hR
        (mul_le_of_le_one_left (le_of_lt hR₂) (pow_le_one₀ (le_of_lt hρ_pos) (le_of_lt hρ_lt)))
      have hrat : m * r n < r (n + 1) := by
        rcases max_cases R₁ (ρ ^ n * R₂) with ⟨heq, _⟩ | ⟨heq, _⟩
        · change m * max R₁ (ρ ^ n * R₂) < r (n + 1); rw [heq]
          exact lt_of_lt_of_le (mul_lt_of_lt_one_left hR₁ hm_lt) h1
        · change m * max R₁ (ρ ^ n * R₂) < r (n + 1); rw [heq]
          have hlt : m * (ρ ^ n * R₂) < ρ ^ (n + 1) * R₂ := by
            rw [pow_succ', mul_assoc]
            exact mul_lt_mul_of_pos_right hρ_gt (mul_pos (pow_pos hρ_pos n) hR₂)
          exact lt_of_lt_of_le hlt (le_max_right _ _)
      unfold torusJ
      congr 1
      simpa using torusMixed_all_eq hp₁ hp₂ (lt_of_lt_of_le hR₁ h1) h2 hrat hU
        (fun w hw1 hw2 => hsub w (le_trans h1 hw1) (le_trans hw2 h3)) hdiff k le_rfl
  have hr0 : r 0 = R₂ := by simp [r, max_eq_right hR]
  have hrN : r N = R₁ := max_eq_left hNR
  simpa [hr0, hrN] using hr_step N

/-- Holomorphic disc collapse to vacuum `vacJ`: if `f` has no poles in `closedBall 0 R` and
`f 0 = 1`, then `torusJ p₁ p₂ k R f = vacJ p₁ p₂ k`. -/
private lemma torusJ_eq_vac {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1)
    (k : ℕ) {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : Metric.closedBall (0 : ℂ) R ⊆ U) (hdiff : DifferentiableOn ℂ f U)
    (hf0 : f 0 = 1) :
    torusJ p₁ p₂ k R f = vacJ p₁ p₂ k := by
  have h0U : (0 : ℂ) ∈ U := hsub (Metric.mem_closedBall_self (le_of_lt hR))
  have hcont_prod : ContinuousAt (fun z : ℂ => f z) 0 :=
    hdiff.continuousOn.continuousAt (hU.mem_nhds h0U)
  set K : ℝ := (4 / ((1 - ‖p₁‖) * (1 - ‖p₂‖))) ^ (k * k)
  have hK_pos : 0 < K := pow_pos (div_pos (by norm_num) (mul_pos (by linarith) (by linarith))) _
  have hom_bound : ∀ θ : Fin k → ℝ,
      ‖∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
        omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖ ≤ K := by
    intro θ
    set B := 4 / ((1 - ‖p₁‖) * (1 - ‖p₂‖))
    have hB1 : 1 ≤ B := by
      have hden : (1 - ‖p₁‖) * (1 - ‖p₂‖) ≤ 1 :=
        mul_le_one₀ (by linarith [norm_nonneg p₁]) (by linarith) (by linarith [norm_nonneg p₂])
      have hpos : 0 < (1 - ‖p₁‖) * (1 - ‖p₂‖) := mul_pos (by linarith) (by linarith)
      rw [one_le_div hpos]; linarith
    rw [norm_prod]
    calc ∏ a : Fin k, ‖∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
        ≤ ∏ _a : Fin k, B ^ k := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => by
          rw [norm_prod]
          calc ∏ b ∈ Finset.univ.erase a, ‖omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
              ≤ ∏ _b ∈ Finset.univ.erase a, B :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ =>
                  norm_omK_unit_le hp₁ hp₂ (by
                    rw [norm_div, norm_cExp zero_le_one, norm_cExp zero_le_one, div_one])
            _ = B ^ (Finset.univ.erase a).card := Finset.prod_const B
            _ ≤ B ^ k := pow_le_pow_right₀ hB1 (le_trans (Finset.card_erase_le) (by simp))
      _ = K := by simp [Finset.prod_const, ← pow_mul, K, B]
  apply eq_of_forall_dist_le
  intro δ hδ
  -- Choose `η > 0` so `‖z‖ < η → ‖f z - 1‖ ≤ η₁` where `k * 2^k * η₁ * K ≤ δ`
  set η₁ : ℝ := min 1 (δ / ((k + 1 : ℝ) * (2 : ℝ) ^ k * K))
  have hη₁_pos : 0 < η₁ := lt_min zero_lt_one (div_pos hδ (by positivity))
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_prod η₁ hη₁_pos
  set ε := min R (η / 2)
  have hε_pos : 0 < ε := lt_min hR (half_pos hη_pos)
  have hε_le : ε ≤ R := min_le_left _ _
  rw [torusJ_shift hp₁ hp₂ k hε_pos hε_le hU
    (fun w _ hw => hsub (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)) hdiff]
  unfold vacJ torusJ torusMixed
  rw [dist_eq_norm, ← mul_sub]
  have hfac_le : ‖((k.factorial : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
  have hsub_avg :
      torusAvg k (fun θ => (∏ a : Fin k, f (cExp ε (θ a))) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp ε (θ a) / cExp ε (θ b))) -
      torusAvg k (fun θ => (∏ _a : Fin k, (1 : ℂ)) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) =
      torusAvg k (fun θ => ((∏ a : Fin k, f (cExp ε (θ a))) - 1) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) := by
    have hrat1 : max ‖p₁‖ ‖p₂‖ * 1 < 1 := by simp [max_lt hp₁ hp₂]
    have hc1 := continuous_torusMixed_integrand (k := k) hp₁ hp₂ zero_lt_one hrat1 (fun _ => 1)
      (fun _ => ⟨le_rfl, le_rfl⟩) (f := fun w => f ((ε : ℂ) * w)) (fun _ =>
        hdiff.continuousOn.comp_continuous (continuous_const.mul (continuous_cExp_θ 1)) fun θ =>
          hsub (by rw [Metric.mem_closedBall, dist_zero_right, norm_mul,
                     Complex.norm_of_nonneg (le_of_lt hε_pos), norm_cExp zero_le_one, mul_one]
                   exact min_le_left _ _))
    have hscale : ∀ θ : ℝ, f ((ε : ℂ) * cExp 1 θ) = f (cExp ε θ) := fun θ => by simp [cExp]
    have heq1 : torusAvg k (fun θ => (∏ a : Fin k, f (cExp ε (θ a))) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp ε (θ a) / cExp ε (θ b))) =
        torusAvg k (fun θ => (∏ a : Fin k, f ((ε : ℂ) * cExp 1 (θ a))) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) :=
      torusAvg_congr fun θ => by simp only [hscale, cExp_div_cExp hε_pos]
    have heq2 : -torusAvg k (fun θ => (∏ _a : Fin k, (1 : ℂ)) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) =
        torusAvg k (fun θ => (-1 : ℂ) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) := by
      simp only [Finset.prod_const_one, one_mul, neg_one_mul]
      simpa only [neg_one_mul] using (torusAvg_const_mul k (-1 : ℂ) _).symm
    have hcm2 : Continuous (fun θ : Fin k → ℝ => (-1 : ℂ) *
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) := by
      refine continuous_const.mul (continuous_finsetProd _ fun a _ =>
        continuous_finsetProd _ fun b _ => ?_)
      exact continuous_omK_circle zero_lt_one zero_lt_one hrat1
        (continuous_apply a) (continuous_apply b)
    rw [sub_eq_add_neg, heq1, heq2, ← torusAvg_add k hc1 hcm2]
    exact torusAvg_congr fun θ => by simp only [hscale]; ring
  rw [hsub_avg, norm_mul]
  -- Telescoping bound `‖(∏_{a : Fin k} u a) - 1‖ ≤ k * 2^k * η₁` when `‖u a - 1‖ ≤ η₁ ≤ 1`
  have hprod_diff : ∀ (s : Finset (Fin k)) (u : Fin k → ℂ),
      (∀ a ∈ s, ‖u a - 1‖ ≤ η₁) → ‖(∏ a ∈ s, u a) - 1‖ ≤ (s.card : ℝ) * (2 : ℝ) ^ s.card * η₁ := by
    intro s u hu
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hua : ‖u a - 1‖ ≤ η₁ := hu a (Finset.mem_insert_self a s)
      have hua2 : ‖u a‖ ≤ 2 := by
        have := norm_add_le (u a - 1) 1
        rw [sub_add_cancel, norm_one] at this
        have : η₁ ≤ 1 := min_le_left _ _; linarith
      have hs_ih : ‖(∏ b ∈ s, u b) - 1‖ ≤ (s.card : ℝ) * (2 : ℝ) ^ s.card * η₁ :=
        ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hsplit : u a * (∏ b ∈ s, u b) - 1 = u a * ((∏ b ∈ s, u b) - 1) + (u a - 1) := by ring
      rw [hsplit, Nat.cast_succ, pow_succ]
      calc ‖u a * ((∏ b ∈ s, u b) - 1) + (u a - 1)‖
          ≤ ‖u a‖ * ‖(∏ b ∈ s, u b) - 1‖ + ‖u a - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 2 * ((s.card : ℝ) * (2 : ℝ) ^ s.card * η₁) + η₁ :=
            add_le_add (mul_le_mul hua2 hs_ih (norm_nonneg _) (by norm_num)) hua
        _ ≤ ((s.card : ℝ) + 1) * ((2 : ℝ) ^ s.card * 2) * η₁ := by
            have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
            nlinarith [le_of_lt hη₁_pos]
  have havg_le : ‖torusAvg k (fun θ => ((∏ a : Fin k, f (cExp ε (θ a))) - 1) *
      ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b)))‖ ≤ δ := by
    refine norm_torusAvg_le k (le_of_lt hδ) fun θ => ?_
    rw [norm_mul]
    have hp_le : ‖(∏ a : Fin k, f (cExp ε (θ a))) - 1‖ ≤ (k : ℝ) * (2 : ℝ) ^ k * η₁ := by
      simpa using hprod_diff Finset.univ (fun a => f (cExp ε (θ a))) fun a _ => by
        have hd : dist (cExp ε (θ a)) 0 < η := by
          rw [dist_zero_right, norm_cExp (le_of_lt hε_pos)]
          have : ε ≤ η / 2 := min_le_right _ _; linarith
        have := le_of_lt (hη hd)
        rwa [hf0, dist_eq_norm] at this
    calc ‖(∏ a : Fin k, f (cExp ε (θ a))) - 1‖ *
          ‖∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
        ≤ ((k : ℝ) * (2 : ℝ) ^ k * η₁) * K :=
          mul_le_mul hp_le (hom_bound θ) (norm_nonneg _) (by positivity)
      _ ≤ ((k + 1 : ℝ) * (2 : ℝ) ^ k * K) * (δ / ((k + 1 : ℝ) * (2 : ℝ) ^ k * K)) := by
          have hle : η₁ ≤ δ / ((k + 1 : ℝ) * (2 : ℝ) ^ k * K) := min_le_right _ _
          have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
          calc (k : ℝ) * (2 : ℝ) ^ k * η₁ * K
              = ((k : ℝ) * (2 : ℝ) ^ k * K) * η₁ := by ring
            _ ≤ (((k : ℝ) + 1) * (2 : ℝ) ^ k * K) * (δ / (((k : ℝ) + 1) * (2 : ℝ) ^ k * K)) := by
                have h2k : 0 < (2 : ℝ) ^ k * K := mul_pos (pow_pos two_pos k) hK_pos
                have h1le : (k : ℝ) * (2 : ℝ) ^ k * K ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ k * K := by
                  nlinarith
                exact mul_le_mul h1le hle (le_of_lt hη₁_pos) (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  calc ‖((k.factorial : ℂ))⁻¹‖ * _ ≤ 1 * δ :=
        mul_le_mul hfac_le havg_le (norm_nonneg _) zero_le_one
    _ = δ := one_mul δ

/-- Single-simple-pole step across `z₀ = zBox p₁ p₂ s₀` (`s₀ ∈ remCorners lam`) -/
private lemma torusJ_one_pole {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {lam : List ℕ}
    (hlam : IsPartition lam) {s₀ : ℕ × ℕ} (hs₀ : s₀ ∈ remCorners lam)
    (k : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hz1 : R₁ < ‖zBox p₁ p₂ s₀‖) (hz2 : ‖zBox p₁ p₂ s₀‖ < R₂)
    (hrat : max ‖p₁‖ ‖p₂‖ * R₂ < R₁)
    (hlam_av : ∀ c ∈ (remCorners lam).erase s₀, ‖zBox p₁ p₂ c‖ < R₁ ∨ R₂ < ‖zBox p₁ p₂ c‖)
    (hν_av : ∀ c ∈ remCorners (decRow lam s₀.2), ‖zBox p₁ p₂ c‖ < R₁ ∨ R₂ < ‖zBox p₁ p₂ c‖)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U) (hG : DifferentiableOn ℂ G U) :
    let ν := decRow lam s₀.2
    let z₀ := zBox p₁ p₂ s₀
    torusJ p₁ p₂ k R₂ (fun w => psiC p₁ p₂ lam w * G w) =
      torusJ p₁ p₂ k R₁ (fun w => psiC p₁ p₂ lam w * G w) +
      if k = 0 then 0
      else cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ *
        torusJ p₁ p₂ (k - 1) R₁ (fun w => psiC p₁ p₂ ν w * omK p₁ p₂ (w / z₀) * G w) := by
  intro ν z₀
  obtain ⟨hp₁, hp₂⟩ := injMod_p_ne h
  have hp₁_lt := h.2.1; have hp₂_lt := h.2.2.2.1
  have hR : R₁ ≤ R₂ := by linarith
  obtain ⟨hν, hν_boxes⟩ := decRow_spec hlam hs₀
  cases k with
  | zero => simp [torusJ, torusMixed, torusAvg]
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set f : ℂ → ℂ := fun w => psiC p₁ p₂ lam w * G w
    set f₁ : ℂ → ℂ := fun w => psiC p₁ p₂ ν w * omK p₁ p₂ (w / z₀) * G w
    -- Open neighborhood `Uν` of `[R₁, R₂]` where `f₁` is holomorphic
    have hf₁_diff : ∃ U₁ : Set ℂ, IsOpen U₁ ∧ (∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ U₁) ∧
        DifferentiableOn ℂ f₁ U₁ := by
      -- Simpler direct open set for `omK (w / z₀)` and `psiC ν`:
      set Uν : Set ℂ := {w | ∀ c ∈ remCorners ν, w ≠ zBox p₁ p₂ c}
      have hUνo := isOpen_avoid p₁ p₂ (remCorners ν)
      set Uom : Set ℂ := {w | ‖p₁ * (w / z₀)‖ < 1 ∧ ‖p₂ * (w / z₀)‖ < 1}
      have hUomo : IsOpen Uom :=
        (isOpen_lt (continuous_norm.comp (continuous_const.mul (continuous_id.div_const z₀)))
          continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_const.mul (continuous_id.div_const z₀)))
          continuous_const)
      refine ⟨U ∩ Uν ∩ Uom, (hU.inter hUνo).inter hUomo, fun w hw1 hw2 => ?_, fun w hw => ?_⟩
      · refine ⟨⟨hsub w hw1 hw2, fun c hc heq => ?_⟩, ?_, ?_⟩
        · rcases hν_av c hc with hlt | hgt <;> rw [← heq] at * <;> linarith
        · rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ (by linarith), one_mul]
          calc ‖p₁‖ * ‖w‖ ≤ max ‖p₁‖ ‖p₂‖ * R₂ :=
                mul_le_mul (le_max_left _ _) hw2 (norm_nonneg _)
                  (le_trans (norm_nonneg p₁) (le_max_left _ _))
            _ < ‖z₀‖ := by linarith
        · rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ (by linarith), one_mul]
          calc ‖p₂‖ * ‖w‖ ≤ max ‖p₁‖ ‖p₂‖ * R₂ :=
                mul_le_mul (le_max_right _ _) hw2 (norm_nonneg _)
                  (le_trans (norm_nonneg p₁) (le_max_left _ _))
            _ < ‖z₀‖ := by linarith
      · have hom_d : DifferentiableOn ℂ (fun u => omK p₁ p₂ (u / z₀)) (U ∩ Uν ∩ Uom) :=
          fun u hu => (omK_diffAt_num hu.2.1 hu.2.2).differentiableWithinAt
        exact (((psiC_diffOn h ν (fun u hu => hu)).mono fun _ hu => hu.1.2).mul hom_d).mul
          (hG.mono fun _ hu => hu.1.1) w hw
    obtain ⟨U₁, hU₁o, hU₁sub, hU₁d⟩ := hf₁_diff
    -- Single coordinate shift across `z₀`.
    have hone_step : ∀ (j : Fin (k' + 1)) (rad : Fin k' → ℝ),
        (∀ a, rad a = R₁ ∨ rad a = R₂) →
        torusMixed p₁ p₂ (k' + 1) (j.insertNth R₂ rad) f =
          torusMixed p₁ p₂ (k' + 1) (j.insertNth R₁ rad) f +
          cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ * torusMixed p₁ p₂ k' (fun _ => R₁) f₁ := by
      intro j rad hrad_or
      have hrad : ∀ a, R₁ ≤ rad a ∧ rad a ≤ R₂ := fun a => by
        rcases hrad_or a with he | he <;> rw [he] <;> exact ⟨by linarith, by linarith⟩
      have hf_c : ∀ r : ℝ, r = R₁ ∨ r = R₂ → Continuous fun θ : ℝ => f (cExp r θ) := by
        intro r hr
        have hr_ne : r ≠ ‖z₀‖ := by rcases hr with rfl | rfl <;> linarith
        have hr_in : R₁ ≤ r ∧ r ≤ R₂ := by rcases hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        refine ((psiC_diffOn h lam (U := {w | ∀ c ∈ remCorners lam, w ≠ zBox p₁ p₂ c})
          (fun _ hw => hw)).continuousOn.comp_continuous (continuous_cExp_θ r) fun θ c hc heq => ?_).mul
          (hG.continuousOn.comp_continuous (continuous_cExp_θ r) fun θ =>
            hsub _ (by rw [norm_cExp (by linarith)]; exact hr_in.1)
              (by rw [norm_cExp (by linarith)]; exact hr_in.2))
        by_cases hcs : c = s₀
        · rw [hcs] at heq; exact hr_ne (by have hn := congr_arg norm heq; rwa [norm_cExp (by linarith)] at hn)
        · rcases hlam_av c (Finset.mem_erase.mpr ⟨hcs, hc⟩) with hlt | hgt
          · rw [← heq, norm_cExp (by linarith)] at hlt; linarith
          · rw [← heq, norm_cExp (by linarith)] at hgt; linarith
      have hrad2 : ∀ a : Fin (k' + 1), j.insertNth (α := fun _ => ℝ) R₂ rad a = R₁ ∨ j.insertNth (α := fun _ => ℝ) R₂ rad a = R₂ :=
        fun a => by
          by_cases ha : a = j
          · rw [ha, Fin.insertNth_apply_same]; exact Or.inr rfl
          · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; rw [Fin.insertNth_apply_succAbove]; exact hrad_or b
      have hrad1 : ∀ a : Fin (k' + 1), j.insertNth (α := fun _ => ℝ) R₁ rad a = R₁ ∨ j.insertNth (α := fun _ => ℝ) R₁ rad a = R₂ :=
        fun a => by
          by_cases ha : a = j
          · rw [ha, Fin.insertNth_apply_same]; exact Or.inl rfl
          · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha; rw [Fin.insertNth_apply_succAbove]; exact hrad_or b
      have hrad_bd : ∀ (r : Fin (k' + 1) → ℝ), (∀ a, r a = R₁ ∨ r a = R₂) →
          ∀ a, R₁ ≤ r a ∧ r a ≤ R₂ := fun r hor a => by
        rcases hor a with he | he <;> rw [he] <;> exact ⟨by linarith, by linarith⟩
      -- Compute difference via `torusAvg_extract` and `circleAvg_simple_pole`
      have hres_eq : ∀ rest : Fin k' → ℝ,
          circleAvg R₂ (fun w => f w * ∏ a : Fin k',
            (omK p₁ p₂ (w / cExp (rad a) (rest a)) * omK p₁ p₂ (cExp (rad a) (rest a) / w))) =
          circleAvg R₁ (fun w => f w * ∏ a : Fin k',
            (omK p₁ p₂ (w / cExp (rad a) (rest a)) * omK p₁ p₂ (cExp (rad a) (rest a) / w))) +
          cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ *
            ∏ a : Fin k', (omK p₁ p₂ (z₀ / cExp (rad a) (rest a)) *
              omK p₁ p₂ (cExp (rad a) (rest a) / z₀)) := by
        intro rest
        set g : ℂ → ℂ := fun w => psiCHat p₁ p₂ lam s₀ w * G w * ∏ a : Fin k',
          (omK p₁ p₂ (w / cExp (rad a) (rest a)) * omK p₁ p₂ (cExp (rad a) (rest a) / w))
        have hfg : ∀ w : ℂ, f w * (∏ a : Fin k',
            (omK p₁ p₂ (w / cExp (rad a) (rest a)) * omK p₁ p₂ (cExp (rad a) (rest a) / w))) =
            g w / (1 - w / z₀) := fun w => by
          simp only [f, g, psiC_eq_psiCHat_div hs₀ w]; ring
        choose V hVo hVsub hVd using fun a : Fin k' =>
          omK_pair_diffOn (p₁ := p₁) (p₂ := p₂) (u := cExp (rad a) (rest a)) hR₁ hrat
            (by rw [norm_cExp (by linarith [(hrad a).1])]; exact (hrad a).1)
            (by rw [norm_cExp (by linarith [(hrad a).1])]; exact (hrad a).2)
        set Uh : Set ℂ := {w | ∀ c ∈ (remCorners lam).erase s₀, w ≠ zBox p₁ p₂ c}
        have hUho := isOpen_avoid p₁ p₂ ((remCorners lam).erase s₀)
        set W : Set ℂ := (Uh ∩ U) ∩ ⋂ a : Fin k', V a
        have hWo : IsOpen W := (hUho.inter hU).inter (isOpen_iInter_of_finite hVo)
        have hWsub : ∀ w : ℂ, R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → w ∈ W := fun w hw1 hw2 =>
          ⟨⟨fun c hc heq => by rcases hlam_av c hc with hlt | hgt <;> rw [← heq] at * <;> linarith,
            hsub w hw1 hw2⟩, Set.mem_iInter.mpr fun a => hVsub a w hw1 hw2⟩
        have hgd : DifferentiableOn ℂ g W :=
          (((psiCHat_diffOn h lam s₀ (fun _ hw => hw)).mono fun _ hw => hw.1.1).mul
            (hG.mono fun _ hw => hw.1.2)).mul
            (DifferentiableOn.fun_finsetProd fun a _ => (hVd a).mono fun _ hw => Set.mem_iInter.mp hw.2 a)
        simp_rw [hfg]
        rw [circleAvg_simple_pole hR₁ hz1 hz2 hWo hWsub hgd]
        simp only [g, psiCHat_eval_corner h hlam hs₀]
        ring
      -- Rewrite the residue product using `psiC lam w * omK (z₀ / w) = psiC ν w`.
      have hpsi_om : ∀ (a : Fin k') (θa : ℝ),
          f (cExp (rad a) θa) * (omK p₁ p₂ (z₀ / cExp (rad a) θa) *
            omK p₁ p₂ (cExp (rad a) θa / z₀)) = f₁ (cExp (rad a) θa) := by
        intro a θa
        set w := cExp (rad a) θa
        have hw_norm : ‖w‖ = rad a := norm_cExp (le_of_lt (lt_of_lt_of_le hR₁ (hrad a).1)) θa
        have hw_ne : w ≠ 0 := cExp_ne_zero (lt_of_lt_of_le hR₁ (hrad a).1) θa
        have hw_z₀ : w ≠ z₀ := fun heq => by
          rcases hrad_or a with hr | hr <;> (rw [heq, hr] at hw_norm; linarith)
        have hsub_ν : boxes ν ⊆ boxes lam := by rw [hν_boxes]; exact Finset.erase_subset _ _
        have hsdiff_ν : boxes lam \ boxes ν = {s₀} := by
          rw [hν_boxes]
          ext s; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => by by_contra hne; exact h2 ⟨hne, h1⟩,
            fun hs => by rw [hs]; exact ⟨((mem_remCorners_iff hlam s₀).mp hs₀).1, fun hh => hh.1 rfl⟩⟩
        have hmul_id := psiC_subset_mul_omK h hν hlam hsub_ν hw_ne
          (fun c hc heq => by
            by_cases hcs : c = s₀
            · subst hcs; exact hw_z₀ heq
            · rcases hlam_av c (Finset.mem_erase.mpr ⟨hcs, hc⟩) with hlt | hgt <;>
                rw [← heq, hw_norm] at * <;> linarith [(hrad a).1, (hrad a).2])
          (fun c hc heq => by
            rcases hν_av c hc with hlt | hgt <;>
              rw [← heq, hw_norm] at * <;> linarith [(hrad a).1, (hrad a).2])
          (fun s hs => by
            rw [hsdiff_ν, Finset.mem_singleton] at hs; subst hs
            have h1 : ‖p₁ * (z₀ / w)‖ < 1 := by
              rw [norm_mul, norm_div, hw_norm, ← mul_div_assoc, div_lt_iff₀ (by linarith [(hrad a).1]), one_mul]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hz2) (norm_nonneg p₁))
                (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
                  (by linarith [(hrad a).1]))
            have h2 : ‖p₂ * (z₀ / w)‖ < 1 := by
              rw [norm_mul, norm_div, hw_norm, ← mul_div_assoc, div_lt_iff₀ (by linarith [(hrad a).1]), one_mul]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hz2) (norm_nonneg p₂))
                (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
                  (by linarith [(hrad a).1]))
            exact ⟨fun h0 => (omK_den_ne h1 h2) (by rw [h0, zero_mul]),
              fun h0 => (omK_den_ne h1 h2) (by rw [h0, mul_zero])⟩)
        rw [hsdiff_ν, Finset.prod_singleton] at hmul_id
        simp only [f, f₁]
        calc psiC p₁ p₂ lam w * G w * (omK p₁ p₂ (z₀ / w) * omK p₁ p₂ (w / z₀))
            = (psiC p₁ p₂ lam w * omK p₁ p₂ (z₀ / w)) * omK p₁ p₂ (w / z₀) * G w := by ring
          _ = psiC p₁ p₂ ν w * omK p₁ p₂ (w / z₀) * G w := by rw [hmul_id]
      -- Combine.
      have hex2 := torusAvg_extract k' j (continuous_torusMixed_integrand hp₁_lt hp₂_lt hR₁ hrat _
        (hrad_bd _ hrad2) fun a => hf_c _ (hrad2 a))
      have hex1 := torusAvg_extract k' j (continuous_torusMixed_integrand hp₁_lt hp₂_lt hR₁ hrat _
        (hrad_bd _ hrad1) fun a => hf_c _ (hrad1 a))
      change torusAvg (k' + 1) _ = torusAvg (k' + 1) _ + _
      rw [hex2, hex1]
      have hpt : ∀ rest : Fin k' → ℝ,
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (∏ a : Fin (k' + 1), f (cExp (j.insertNth (α := fun _ => ℝ) R₂ rad a) (j.insertNth (α := fun _ => ℝ) φ rest a))) *
            (∏ a : Fin (k' + 1), ∏ b ∈ Finset.univ.erase a,
              omK p₁ p₂ (cExp (j.insertNth (α := fun _ => ℝ) R₂ rad a) (j.insertNth (α := fun _ => ℝ) φ rest a) /
                cExp (j.insertNth (α := fun _ => ℝ) R₂ rad b) (j.insertNth (α := fun _ => ℝ) φ rest b)))) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (∏ a : Fin (k' + 1), f (cExp (j.insertNth (α := fun _ => ℝ) R₁ rad a) (j.insertNth (α := fun _ => ℝ) φ rest a))) *
            (∏ a : Fin (k' + 1), ∏ b ∈ Finset.univ.erase a,
              omK p₁ p₂ (cExp (j.insertNth (α := fun _ => ℝ) R₁ rad a) (j.insertNth (α := fun _ => ℝ) φ rest a) /
                cExp (j.insertNth (α := fun _ => ℝ) R₁ rad b) (j.insertNth (α := fun _ => ℝ) φ rest b)))) +
          (cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀) *
            ((∏ a : Fin k', f₁ (cExp (rad a) (rest a))) *
             (∏ a : Fin k', ∏ b ∈ Finset.univ.erase a,
               omK p₁ p₂ (cExp (rad a) (rest a) / cExp (rad b) (rest b)))) := by
        intro rest
        simp_rw [torusMixed_factor, intervalIntegral.integral_const_mul]
        have hpull : ∀ (c x : ℂ), ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c * x) =
            c * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * x) := fun c x => by ring
        rw [hpull, hpull]
        have hr := hres_eq rest
        unfold circleAvg at hr
        rw [hr, mul_add]
        congr 1
        have hpr : (∏ a : Fin k', f (cExp (rad a) (rest a))) *
            (∏ a : Fin k', (omK p₁ p₂ (z₀ / cExp (rad a) (rest a)) *
              omK p₁ p₂ (cExp (rad a) (rest a) / z₀))) =
            ∏ a : Fin k', f₁ (cExp (rad a) (rest a)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ => hpsi_om a (rest a)
        rw [← hpr]; ring
      have hcont_1 : Continuous (fun rest : Fin k' → ℝ =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (∏ a : Fin (k' + 1), f (cExp (j.insertNth (α := fun _ => ℝ) R₁ rad a) (j.insertNth (α := fun _ => ℝ) φ rest a))) *
            (∏ a : Fin (k' + 1), ∏ b ∈ Finset.univ.erase a,
              omK p₁ p₂ (cExp (j.insertNth (α := fun _ => ℝ) R₁ rad a) (j.insertNth (α := fun _ => ℝ) φ rest a) /
                cExp (j.insertNth (α := fun _ => ℝ) R₁ rad b) (j.insertNth (α := fun _ => ℝ) φ rest b)))) := by
        refine continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun rest φ => _) ?_ 0 (2 * Real.pi))
        refine (continuous_torusMixed_integrand hp₁_lt hp₂_lt hR₁ hrat _ (hrad_bd _ hrad1)
          fun a => hf_c _ (hrad1 a)).comp ?_
        rw [continuous_pi_iff]; intro a
        by_cases ha : a = j
        · rw [ha]
          have heq : (fun p : (Fin k' → ℝ) × ℝ => j.insertNth (α := fun _ => ℝ) p.2 p.1 j) =
              Prod.snd := funext fun p => Fin.insertNth_apply_same (α := fun _ => ℝ) j p.2 p.1
          rw [heq]; exact continuous_snd
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
          have heq : (fun p : (Fin k' → ℝ) × ℝ =>
              j.insertNth (α := fun _ => ℝ) p.2 p.1 (j.succAbove b)) =
              fun p => p.1 b := funext fun p => Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j p.2 p.1 b
          rw [heq]; exact (continuous_apply b).comp continuous_fst
      have hf₁_c : ∀ a : Fin k', Continuous fun θ : ℝ => f₁ (cExp (rad a) θ) := fun a =>
        hU₁d.continuousOn.comp_continuous (continuous_cExp_θ (rad a)) fun θ => by
          have hn : ‖cExp (rad a) θ‖ = rad a :=
            norm_cExp (le_of_lt (lt_of_lt_of_le hR₁ (hrad a).1)) θ
          exact hU₁sub _ (by rw [hn]; exact (hrad a).1) (by rw [hn]; exact (hrad a).2)
      have hci2 := continuous_torusMixed_integrand hp₁_lt hp₂_lt hR₁ hrat rad hrad hf₁_c
      have hcont_2 : Continuous (fun rest : Fin k' → ℝ =>
          (cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀) *
            ((∏ a : Fin k', f₁ (cExp (rad a) (rest a))) *
             (∏ a : Fin k', ∏ b ∈ Finset.univ.erase a,
               omK p₁ p₂ (cExp (rad a) (rest a) / cExp (rad b) (rest b))))) :=
        continuous_const.mul hci2
      have htc_mul := torusAvg_const_mul k' (cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀)
        (fun rest : Fin k' → ℝ =>
          (∏ a : Fin k', f₁ (cExp (rad a) (rest a))) *
          (∏ a : Fin k', ∏ b ∈ Finset.univ.erase a,
            omK p₁ p₂ (cExp (rad a) (rest a) / cExp (rad b) (rest b))))
      rw [torusAvg_congr hpt, torusAvg_add k' hcont_1 hcont_2, htc_mul]
      suffices hsh : torusMixed p₁ p₂ k' rad f₁ = torusMixed p₁ p₂ k' (fun _ => R₁) f₁ by
        change _ + cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ * torusMixed p₁ p₂ k' rad f₁ = _
        rw [hsh]
      -- Shift remaining `R₂` entries in `rad` to `R₁` (since `f₁` has NO poles in `[R₁, R₂]`.)
      have hshift_rad : ∀ (m : ℕ) (r : Fin m → ℝ), (∀ a, r a = R₁ ∨ r a = R₂) →
          torusMixed p₁ p₂ m r f₁ = torusMixed p₁ p₂ m (fun _ => R₁) f₁ := by
        intro m r hor
        have hstep : ∀ n : ℕ, n ≤ m →
            torusMixed p₁ p₂ m (fun a => if a.1 < n then R₁ else r a) f₁ =
              torusMixed p₁ p₂ m (fun _ => R₁) f₁ := by
          intro n hn
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
          induction d generalizing n with
          | zero =>
            have hnm : n = m := by omega
            subst hnm
            exact congr_arg (fun rr => torusMixed p₁ p₂ n rr f₁)
              (funext fun a => if_pos a.2)
          | succ d ih =>
            cases m with
            | zero => omega
            | succ m' =>
              have hlt : n < m' + 1 := by omega
              rw [← ih (n + 1) (by omega) (by omega)]
              rcases hor ⟨n, hlt⟩ with hr1 | hr2
              · refine congr_arg (fun rr => torusMixed p₁ p₂ (m' + 1) rr f₁) (funext fun a => ?_)
                by_cases han : a.1 = n
                · have haeq : a = ⟨n, hlt⟩ := Fin.ext han
                  subst haeq; simp [hr1]
                · by_cases h1 : a.1 < n
                  · rw [if_pos h1, if_pos (by omega)]
                  · rw [if_neg h1, if_neg (by omega)]
              · set jj : Fin (m' + 1) := ⟨n, hlt⟩
                set rr : Fin m' → ℝ := fun a => if (jj.succAbove a).1 < n then R₁ else r (jj.succAbove a)
                have he1 : (fun a : Fin (m' + 1) => if a.1 < n then R₁ else r a) =
                    jj.insertNth R₂ rr := by
                  ext a; refine jj.succAboveCases (by simp [jj, hr2]) (fun b => by simp [rr]) a
                have he2 : (fun a : Fin (m' + 1) => if a.1 < n + 1 then R₁ else r a) =
                    jj.insertNth R₁ rr := by
                  ext a; refine jj.succAboveCases (by simp [jj]) (fun b => ?_) a
                  simp only [Fin.insertNth_apply_succAbove, rr]
                  have hne : (jj.succAbove b).1 ≠ n := fun hh => Fin.succAbove_ne jj b (Fin.ext hh)
                  by_cases h1 : (jj.succAbove b).1 < n
                  · rw [if_pos h1, if_pos (by omega)]
                  · rw [if_neg h1, if_neg (by omega)]
                have hrrb : ∀ a, R₁ ≤ rr a ∧ rr a ≤ R₂ := fun a => by
                  simp only [rr]; split_ifs
                  · exact ⟨le_rfl, hR⟩
                  · rcases hor (jj.succAbove a) with he | he <;> rw [he] <;> exact ⟨by linarith, by linarith⟩
                rw [he1, he2]
                exact torusMixed_shift_one hp₁_lt hp₂_lt jj hR₁ hR hrat rr hrrb hU₁o hU₁sub hU₁d
        simpa using hstep 0 (Nat.zero_le m)
      exact hshift_rad k' rad hrad_or
    -- Iterate `hone_step` from `m = 0` to `m = k' + 1`.
    let radOf : ℕ → Fin (k' + 1) → ℝ := fun t a => if a.1 < t then R₁ else R₂
    have hiter : ∀ m : ℕ, m ≤ k' + 1 →
        torusMixed p₁ p₂ (k' + 1) (radOf 0) f =
          torusMixed p₁ p₂ (k' + 1) (radOf m) f +
          (m : ℂ) * (cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ *
            torusMixed p₁ p₂ k' (fun _ => R₁) f₁) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ih (by omega)]
        set j : Fin (k' + 1) := ⟨m, hm⟩
        set rad : Fin k' → ℝ := fun a => radOf m (j.succAbove a)
        have he1 : radOf m = j.insertNth R₂ rad := by
          ext a; exact j.succAboveCases (by simp [radOf, j]) (fun b => by simp [rad]) a
        have he2 : radOf (m + 1) = j.insertNth R₁ rad := by
          ext a; refine j.succAboveCases (by simp [radOf, j]) (fun b => ?_) a
          simp only [Fin.insertNth_apply_succAbove, rad, radOf]
          have hne : (j.succAbove b).1 ≠ m := fun hh => Fin.succAbove_ne j b (Fin.ext hh)
          by_cases h1 : (j.succAbove b).1 < m
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
        have hor : ∀ a, rad a = R₁ ∨ rad a = R₂ := fun a => by
          simp only [rad, radOf]; split_ifs <;> simp
        rw [he1, he2, hone_step j rad hor, Nat.cast_succ]
        ring
    have hfin := hiter (k' + 1) le_rfl
    have hr0 : radOf 0 = fun _ => R₂ := by ext a; simp [radOf]
    have hrk : radOf (k' + 1) = fun _ => R₁ := by ext a; simp [radOf, a.2]
    rw [hr0, hrk] at hfin
    unfold torusJ
    change (((k' + 1).factorial : ℂ))⁻¹ * torusMixed p₁ p₂ (k' + 1) (fun _ => R₂) f =
      (((k' + 1).factorial : ℂ))⁻¹ * torusMixed p₁ p₂ (k' + 1) (fun _ => R₁) f +
      cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ *
        (((k'.factorial : ℂ))⁻¹ * torusMixed p₁ p₂ k' (fun _ => R₁) f₁)
    rw [hfin, mul_add]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1_ne : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf_ne : (k'.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
    field_simp [hk1_ne, hkf_ne]

/-! ### The 10-line Strong-Induction N = 1 Master Theorem. -/

private lemma max_sdiff_mem_remCorners {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {μ lam : List ℕ}
    (hμ : IsPartition μ) (hlam : IsPartition lam) {D : Finset (ℕ × ℕ)}
    (hD_eq : D = boxes lam \ boxes μ) (hD_ne : D.Nonempty) :
    ∃ s ∈ D, s ∈ remCorners lam ∧ ∀ t ∈ D, ‖zBox p₁ p₂ t‖ ≤ ‖zBox p₁ p₂ s‖ := by
  obtain ⟨s, hsD, hsmax⟩ := D.exists_max_image (fun t => ‖zBox p₁ p₂ t‖) hD_ne
  refine ⟨s, hsD, (mem_remCorners_iff hlam s).mpr ?_, hsmax⟩
  rw [hD_eq] at hsD
  obtain ⟨hsl, hsnμ⟩ := Finset.mem_sdiff.mp hsD
  have hsb := (mem_boxes_iff lam s).mp hsl
  obtain ⟨hlt1, hlt2⟩ := zBox_norm_lt_step h s
  refine ⟨hsl, fun hr => ?_, fun hu => ?_⟩
  · have hrD : (s.1 + 1, s.2) ∈ D := by
      rw [hD_eq]
      exact Finset.mem_sdiff.mpr ⟨hr, fun hμr =>
        hsnμ (boxes_down hμ hsb.1 hsb.2.1 (by omega) le_rfl hμr)⟩
    linarith [hsmax _ hrD]
  · have huD : (s.1, s.2 + 1) ∈ D := by
      rw [hD_eq]
      exact Finset.mem_sdiff.mpr ⟨hu, fun hμu =>
        hsnμ (boxes_down hμ hsb.1 hsb.2.1 le_rfl (by omega) hμu)⟩
    linarith [hsmax _ huD]

private lemma torusJ_master {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) :
    ∀ (M : ℕ) {lam : List ℕ}, IsPartition lam → ∀ {R : ℝ}, 1 < R →
      ((boxes lam).filter fun s => ‖zBox p₁ p₂ s‖ < R).card = M →
      (∀ c ∈ remCorners lam, ‖zBox p₁ p₂ c‖ ≠ R) →
      ∀ (k : ℕ) {G : ℂ → ℂ} {U : Set ℂ}, IsOpen U →
      Metric.closedBall (0 : ℂ) R ⊆ U → DifferentiableOn ℂ G U → G 0 = 1 →
      torusJ p₁ p₂ k R (fun w => psiC p₁ p₂ lam w * G w) =
        ∑ l ∈ Finset.range (k + 1), vacJ p₁ p₂ (k - l) * cFac p₁ p₂ ^ l *
          ∑ μ ∈ (subPartitions lam).filter (fun μ =>
              (boxes lam \ boxes μ).card = l ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R),
            ∏ s ∈ boxes lam \ boxes μ, (psiC p₁ p₂ μ (zBox p₁ p₂ s) * G (zBox p₁ p₂ s)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro lam hlam R hR hM hR_av k G U hU hsub hG hG0
    have hp₁_lt := h.2.1; have hp₂_lt := h.2.2.2.1
    set remLt := (remCorners lam).filter fun c => ‖zBox p₁ p₂ c‖ < R
    by_cases hrem : remLt.Nonempty
    · -- Case 2: pick `s₀ ∈ remLt` maximizing `‖zBox s₀‖`.
      obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := remLt.exists_max_image (fun c => ‖zBox p₁ p₂ c‖) hrem
      obtain ⟨hs₀, hz₀_lt_R⟩ := Finset.mem_filter.mp hs₀_mem
      set z₀ := zBox p₁ p₂ s₀
      set ν := decRow lam s₀.2
      obtain ⟨hν, hν_boxes⟩ := decRow_spec hlam hs₀
      have hs₀_box : s₀ ∈ boxes lam := ((mem_remCorners_iff hlam s₀).mp hs₀).1
      have hs₀_b := (mem_boxes_iff lam s₀).mp hs₀_box
      have hz₀_gt1 : 1 < ‖z₀‖ := zBox_norm_gt_one h hs₀_b.1
      -- Pick tiny `δ > 0` around `‖z₀‖` separating it from all other boxes of `lam` and from `1, R`.
      set m := max ‖p₁‖ ‖p₂‖
      have hm_lt : m < 1 := max_lt hp₁_lt hp₂_lt
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg p₁) (le_max_left _ _)
      set others := (boxes lam).erase s₀
      have hoth_ne : ∀ s ∈ others, 0 < |‖zBox p₁ p₂ s‖ - ‖z₀‖| := fun s hs =>
        abs_pos.mpr (sub_ne_zero.mpr fun he =>
          (Finset.mem_erase.mp hs).1 (injMod_norm_inj h he))
      obtain ⟨gap, hgap_pos, hgap_le⟩ : ∃ gap : ℝ, 0 < gap ∧
          ∀ s ∈ others, gap ≤ |‖zBox p₁ p₂ s‖ - ‖z₀‖| := by
        by_cases ho : others.Nonempty
        · obtain ⟨s₁, hs₁, hmin⟩ := others.exists_min_image (fun s => |‖zBox p₁ p₂ s‖ - ‖z₀‖|) ho
          exact ⟨_, hoth_ne s₁ hs₁, hmin⟩
        · exact ⟨1, zero_lt_one, fun s hs => False.elim (ho ⟨s, hs⟩)⟩
      set δ := min (min ((‖z₀‖ - 1) / 2) ((R - ‖z₀‖) / 2))
        (min (gap / 2) ((1 - m) * ‖z₀‖ / (2 * (1 + m))))
      have hδ_pos : 0 < δ := lt_min
        (lt_min (half_pos (by linarith)) (half_pos (by linarith)))
        (lt_min (half_pos hgap_pos) (div_pos (mul_pos (by linarith) (by linarith)) (by positivity)))
      set R₁ := ‖z₀‖ - δ
      set R₂ := ‖z₀‖ + δ
      have hR₁_gt1 : 1 < R₁ := by
        have : δ ≤ (‖z₀‖ - 1) / 2 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
      have hR₂_ltR : R₂ < R := by
        have : δ ≤ (R - ‖z₀‖) / 2 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
      have hrat : m * R₂ < R₁ := by
        have hle : δ ≤ (1 - m) * ‖z₀‖ / (2 * (1 + m)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hp : 0 < 1 + m := by positivity
        have hmul : δ * (1 + m) ≤ (1 - m) * ‖z₀‖ / 2 := by
          calc δ * (1 + m) ≤ (1 - m) * ‖z₀‖ / (2 * (1 + m)) * (1 + m) :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hp)
            _ = (1 - m) * ‖z₀‖ / 2 := by field_simp [ne_of_gt hp]
        have : (1 - m) * ‖z₀‖ > 0 := mul_pos (by linarith) (by linarith)
        nlinarith
      have hoth_sep : ∀ s ∈ others, ‖zBox p₁ p₂ s‖ < R₁ ∨ R₂ < ‖zBox p₁ p₂ s‖ := by
        intro s hs
        have hg := hgap_le s hs
        have hδg : δ ≤ gap / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp (hoth_ne s hs))) with hlt | hgt
        · rw [abs_of_neg (by linarith)] at hg; exact Or.inl (by linarith)
        · rw [abs_of_pos (by linarith)] at hg; exact Or.inr (by linarith)
      -- 1) Shift `R` down to `R₂` (no poles of `psiC lam` in `[R₂, R]`.)
      have hshift_top : torusJ p₁ p₂ k R (fun w => psiC p₁ p₂ lam w * G w) =
          torusJ p₁ p₂ k R₂ (fun w => psiC p₁ p₂ lam w * G w) := by
        set Ulam : Set ℂ := {w | ∀ c ∈ remCorners lam, w ≠ zBox p₁ p₂ c}
        have hUlamo := isOpen_avoid p₁ p₂ (remCorners lam)
        refine torusJ_shift hp₁_lt hp₂_lt k (by linarith) (le_of_lt hR₂_ltR)
          (hUlamo.inter hU) (fun w hw1 hw2 => ⟨fun c hc heq => ?_,
            hsub (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2)⟩)
          (((psiC_diffOn h lam (fun _ hu => hu)).mono Set.inter_subset_left).mul
            (hG.mono Set.inter_subset_right))
        have hn : ‖zBox p₁ p₂ c‖ = ‖w‖ := by rw [heq]
        have hc_lt : ‖zBox p₁ p₂ c‖ < R := lt_of_le_of_ne (by linarith) (hR_av c hc)
        have hc_le : ‖zBox p₁ p₂ c‖ ≤ ‖z₀‖ := hs₀_max c (Finset.mem_filter.mpr ⟨hc, hc_lt⟩)
        linarith
      -- 2) Cross the single simple pole `z₀` from `R₂` to `R₁`.
      have hlam_av : ∀ c ∈ (remCorners lam).erase s₀,
          ‖zBox p₁ p₂ c‖ < R₁ ∨ R₂ < ‖zBox p₁ p₂ c‖ := fun c hc =>
        hoth_sep c (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1,
          ((mem_remCorners_iff hlam c).mp (Finset.mem_erase.mp hc).2).1⟩)
      have hν_av : ∀ c ∈ remCorners ν, ‖zBox p₁ p₂ c‖ < R₁ ∨ R₂ < ‖zBox p₁ p₂ c‖ :=
        fun c hc => hoth_sep c (by rw [← hν_boxes]; exact ((mem_remCorners_iff hν c).mp hc).1)
      rw [hshift_top, torusJ_one_pole h hlam hs₀ k (by linarith) (by linarith) (by linarith)
        hrat hlam_av hν_av hU (fun w _ hw2 => hsub (by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith)) hG]
      -- 3) Apply IH to Term 1: `(lam, R₁, k, G)`.
      have hcard1 : ((boxes lam).filter fun s => ‖zBox p₁ p₂ s‖ < R₁).card < M := by
        rw [← hM]
        refine Finset.card_lt_card ⟨fun s hs => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hs).1, by linarith [(Finset.mem_filter.mp hs).2]⟩, fun hsub1 => ?_⟩
        have := (Finset.mem_filter.mp (hsub1 (Finset.mem_filter.mpr ⟨hs₀_box, hz₀_lt_R⟩))).2
        linarith
      have hT1 := ih _ hcard1 hlam hR₁_gt1 rfl
        (fun c hc heq => by
          by_cases hcs : c = s₀
          · subst hcs; linarith
          · rcases hlam_av c (Finset.mem_erase.mpr ⟨hcs, hc⟩) with hlt | hgt <;> linarith)
        k hU (fun w hw => hsub (Metric.closedBall_subset_closedBall (by linarith) hw)) hG hG0
      rw [hT1]
      -- Helper: any `μ ⊆ lam` with `∀ s ∈ boxes lam \ boxes μ, ‖zBox s‖ < R` has `∀ s, ‖zBox s‖ ≤ ‖z₀‖`.
      have hsdiff_le_z₀ : ∀ {μ : List ℕ}, IsPartition μ →
          (∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) →
          ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ ≤ ‖z₀‖ := by
        intro μ hμ hall s hs
        obtain ⟨sm, hsmD, hsmR, hsmMax⟩ := max_sdiff_mem_remCorners h hμ hlam rfl ⟨s, hs⟩
        exact le_trans (hsmMax s hs) (hs₀_max sm (Finset.mem_filter.mpr ⟨hsmR, hall sm hsmD⟩))
      -- Split each `l`-sum according to `s₀ ∈ boxes μ` (matches `hT1`) vs `s₀ ∉ boxes μ` (matches `T2`).
      have hfilter_s₀_in : ∀ l : ℕ,
          (subPartitions lam).filter (fun μ =>
            (boxes lam \ boxes μ).card = l ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R₁) =
          (subPartitions lam).filter (fun μ =>
            ((boxes lam \ boxes μ).card = l ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) ∧
            s₀ ∈ boxes μ) := by
        intro l; ext μ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hmem, hcl, hall⟩
          refine ⟨hmem, ⟨⟨hcl, fun s hs => by linarith [hall s hs]⟩, ?_⟩⟩
          by_contra hns
          have := hall s₀ (Finset.mem_sdiff.mpr ⟨hs₀_box, hns⟩); linarith
        · rintro ⟨hmem, ⟨⟨hcl, hall⟩, hsin⟩⟩
          have hμp := ((mem_subPartitions_iff hlam μ).mp hmem).1
          refine ⟨hmem, hcl, fun s hs => ?_⟩
          have hle := hsdiff_le_z₀ hμp hall s hs
          have hne : s ≠ s₀ := fun he => (Finset.mem_sdiff.mp hs).2 (he ▸ hsin)
          rcases hoth_sep s (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hs).1⟩) with hlt | hgt
          · exact hlt
          · linarith
      simp_rw [hfilter_s₀_in]
      cases k with
      | zero =>
        simp only [↓reduceIte, add_zero, zero_add]
        rw [Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
        congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext μ; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun ⟨hm, ⟨hsubμ, hall⟩, _⟩ => ⟨hm, hsubμ, hall⟩,
          fun ⟨hm, hsubμ, hall⟩ => ⟨hm, ⟨hsubμ, hall⟩, hsubμ hs₀_box⟩⟩
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        -- 4) Apply IH to Term 2: `(ν, R₁, k', fun w => omK p₁ p₂ (w / z₀) * G w)`.
        have hcard2 : ((boxes ν).filter fun s => ‖zBox p₁ p₂ s‖ < R₁).card < M := by
          refine lt_of_le_of_lt (Finset.card_le_card fun s hs => Finset.mem_filter.mpr
            ⟨by have := (Finset.mem_filter.mp hs).1; rw [hν_boxes] at this
                exact Finset.erase_subset _ _ this, (Finset.mem_filter.mp hs).2⟩) hcard1
        obtain ⟨hp₁, hp₂⟩ := injMod_p_ne h
        have hz₀_ne : z₀ ≠ 0 := zBox_ne_zero hp₁ hp₂ s₀
        set Uom : Set ℂ := {w | ‖p₁ * (w / z₀)‖ < 1 ∧ ‖p₂ * (w / z₀)‖ < 1}
        have hUomo : IsOpen Uom :=
          (isOpen_lt (continuous_norm.comp (continuous_const.mul (continuous_id.div_const z₀)))
            continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_const.mul (continuous_id.div_const z₀)))
            continuous_const)
        have hsub2 : Metric.closedBall (0 : ℂ) R₁ ⊆ Uom ∩ U := fun w hw => by
          rw [Metric.mem_closedBall, dist_zero_right] at hw
          refine ⟨⟨?_, ?_⟩, hsub (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)⟩
          · rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ (by linarith), one_mul]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (norm_nonneg p₁))
              (by calc ‖p₁‖ * R₁ ≤ max ‖p₁‖ ‖p₂‖ * R₂ :=
                        mul_le_mul (le_max_left _ _) (by linarith) (by linarith)
                          (le_trans (norm_nonneg p₁) (le_max_left _ _))
                    _ < ‖z₀‖ := by linarith)
          · rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ (by linarith), one_mul]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (norm_nonneg p₂))
              (by calc ‖p₂‖ * R₁ ≤ max ‖p₁‖ ‖p₂‖ * R₂ :=
                        mul_le_mul (le_max_right _ _) (by linarith) (by linarith)
                          (le_trans (norm_nonneg p₁) (le_max_left _ _))
                    _ < ‖z₀‖ := by linarith)
        have hom_d : DifferentiableOn ℂ (fun w => omK p₁ p₂ (w / z₀)) (Uom ∩ U) :=
          fun w hw => (omK_diffAt_num hw.1.1 hw.1.2).differentiableWithinAt
        have hG2 : DifferentiableOn ℂ (fun w => omK p₁ p₂ (w / z₀) * G w) (Uom ∩ U) :=
          hom_d.mul (hG.mono Set.inter_subset_right)
        have hG2_0 : omK p₁ p₂ (0 / z₀) * G 0 = 1 := by simp [omK, hG0]
        have hT2 := ih _ hcard2 hν hR₁_gt1 rfl
          (fun c hc heq => by rcases hν_av c hc with hlt | hgt <;> linarith)
          k' (hUomo.inter hU) hsub2 hG2 hG2_0
        have hassoc : (fun w => psiC p₁ p₂ ν w * omK p₁ p₂ (w / z₀) * G w) =
            (fun w => psiC p₁ p₂ ν w * (omK p₁ p₂ (w / z₀) * G w)) := funext fun _ => by ring
        rw [hassoc, hT2, Finset.mul_sum]
        -- Match Term 2 with the `s₀ ∉ boxes μ` part of `l = lp + 1`.
        have hterm2_match : ∀ lp ∈ Finset.range (k' + 1),
            cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ *
              (vacJ p₁ p₂ (k' - lp) * cFac p₁ p₂ ^ lp *
                ∑ μ ∈ (subPartitions ν).filter (fun μ =>
                    (boxes ν \ boxes μ).card = lp ∧ ∀ s ∈ boxes ν \ boxes μ, ‖zBox p₁ p₂ s‖ < R₁),
                  ∏ s ∈ boxes ν \ boxes μ,
                    (psiC p₁ p₂ μ (zBox p₁ p₂ s) * (omK p₁ p₂ (zBox p₁ p₂ s / z₀) * G (zBox p₁ p₂ s)))) =
            vacJ p₁ p₂ (k' + 1 - (lp + 1)) * cFac p₁ p₂ ^ (lp + 1) *
              ∑ μ ∈ (subPartitions lam).filter (fun μ =>
                  ((boxes lam \ boxes μ).card = lp + 1 ∧
                    ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) ∧ s₀ ∉ boxes μ),
                ∏ s ∈ boxes lam \ boxes μ, (psiC p₁ p₂ μ (zBox p₁ p₂ s) * G (zBox p₁ p₂ s)) := by
          intro lp _
          have hset_eq :
              (subPartitions ν).filter (fun μ =>
                (boxes ν \ boxes μ).card = lp ∧ ∀ s ∈ boxes ν \ boxes μ, ‖zBox p₁ p₂ s‖ < R₁) =
              (subPartitions lam).filter (fun μ =>
                ((boxes lam \ boxes μ).card = lp + 1 ∧
                  ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) ∧ s₀ ∉ boxes μ) := by
            ext μ
            simp only [Finset.mem_filter]
            rw [mem_subPartitions_iff hν, mem_subPartitions_iff hlam]
            constructor
            · rintro ⟨⟨hμp, hμsub⟩, hcard_lp, hall⟩
              have hbsub : boxes μ ⊆ boxes ν := (boxes_subset_iff hμp).mpr hμsub
              have hs0_not : s₀ ∉ boxes μ := fun hm =>
                Finset.notMem_erase s₀ (boxes lam) (by have hx := hbsub hm; rwa [hν_boxes] at hx)
              have hsdiff_ins : boxes lam \ boxes μ = insert s₀ (boxes ν \ boxes μ) := by
                ext s
                rw [hν_boxes, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨fun ⟨h1, h2⟩ => by by_cases he : s = s₀
                                          · exact Or.inl he
                                          · exact Or.inr ⟨⟨he, h1⟩, h2⟩,
                  fun hh => hh.elim (fun he => he ▸ ⟨hs₀_box, hs0_not⟩)
                    (fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩)⟩
              have hs0_nd : s₀ ∉ boxes ν \ boxes μ := fun hm =>
                Finset.notMem_erase s₀ (boxes lam) (by have hx := (Finset.mem_sdiff.mp hm).1; rwa [hν_boxes] at hx)
              refine ⟨⟨hμp, (boxes_subset_iff hμp).mp (hbsub.trans (by
                rw [hν_boxes]; exact Finset.erase_subset _ _))⟩,
                ⟨⟨by rw [hsdiff_ins, Finset.card_insert_of_notMem hs0_nd, hcard_lp],
                  fun s hs => by
                    rw [hsdiff_ins, Finset.mem_insert] at hs
                    rcases hs with rfl | hs'
                    · exact hz₀_lt_R
                    · linarith [hall s hs']⟩, hs0_not⟩⟩
            · rintro ⟨⟨hμp, hμsub⟩, ⟨⟨hcard_l, hall⟩, hs0_not⟩⟩
              have hbsub_lam : boxes μ ⊆ boxes lam := (boxes_subset_iff hμp).mpr hμsub
              have hbsub : boxes μ ⊆ boxes ν := by
                rw [hν_boxes]; intro s hs
                exact Finset.mem_erase.mpr ⟨fun he => hs0_not (he ▸ hs), hbsub_lam hs⟩
              have hsdiff_ins : boxes lam \ boxes μ = insert s₀ (boxes ν \ boxes μ) := by
                ext s
                rw [hν_boxes, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨fun ⟨h1, h2⟩ => by by_cases he : s = s₀
                                          · exact Or.inl he
                                          · exact Or.inr ⟨⟨he, h1⟩, h2⟩,
                  fun hh => hh.elim (fun he => he ▸ ⟨hs₀_box, hs0_not⟩)
                    (fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩)⟩
              have hs0_nd : s₀ ∉ boxes ν \ boxes μ := fun hm =>
                Finset.notMem_erase s₀ (boxes lam) (by have hx := (Finset.mem_sdiff.mp hm).1; rwa [hν_boxes] at hx)
              rw [hsdiff_ins, Finset.card_insert_of_notMem hs0_nd] at hcard_l
              refine ⟨⟨hμp, (boxes_subset_iff hμp).mp hbsub⟩, by omega, fun s hs => ?_⟩
              have hs_lam : s ∈ boxes lam \ boxes μ := by
                rw [hsdiff_ins]; exact Finset.mem_insert_of_mem hs
              have hle := hsdiff_le_z₀ hμp hall s hs_lam
              have hs_oth : s ∈ others := by rw [← hν_boxes]; exact (Finset.mem_sdiff.mp hs).1
              rcases hoth_sep s hs_oth with hlt | hgt
              · exact hlt
              · linarith
          rw [Nat.succ_sub_succ_eq_sub, pow_succ, hset_eq]
          have hpull : cFac p₁ p₂ * psiC p₁ p₂ ν z₀ * G z₀ *
              (vacJ p₁ p₂ (k' - lp) * cFac p₁ p₂ ^ lp *
                ∑ μ ∈ (subPartitions lam).filter (fun μ =>
                    ((boxes lam \ boxes μ).card = lp + 1 ∧
                      ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) ∧ s₀ ∉ boxes μ),
                  ∏ s ∈ boxes ν \ boxes μ,
                    (psiC p₁ p₂ μ (zBox p₁ p₂ s) *
                      (omK p₁ p₂ (zBox p₁ p₂ s / z₀) * G (zBox p₁ p₂ s)))) =
              vacJ p₁ p₂ (k' - lp) * (cFac p₁ p₂ ^ lp * cFac p₁ p₂) *
                ∑ μ ∈ (subPartitions lam).filter (fun μ =>
                    ((boxes lam \ boxes μ).card = lp + 1 ∧
                      ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) ∧ s₀ ∉ boxes μ),
                  (psiC p₁ p₂ ν z₀ * G z₀ *
                    ∏ s ∈ boxes ν \ boxes μ,
                      (psiC p₁ p₂ μ (zBox p₁ p₂ s) *
                        (omK p₁ p₂ (zBox p₁ p₂ s / z₀) * G (zBox p₁ p₂ s)))) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull]
          congr 1
          refine Finset.sum_congr rfl fun μ hμf => ?_
          rw [← hset_eq, Finset.mem_filter, mem_subPartitions_iff hν] at hμf
          obtain ⟨⟨hμp, hμsub⟩, _, hall⟩ := hμf
          have hbsub : boxes μ ⊆ boxes ν := (boxes_subset_iff hμp).mpr hμsub
          have hs0_not : s₀ ∉ boxes μ := fun hm =>
            Finset.notMem_erase s₀ (boxes lam) (by have hx := hbsub hm; rwa [hν_boxes] at hx)
          have hsdiff_ins : boxes lam \ boxes μ = insert s₀ (boxes ν \ boxes μ) := by
            ext s
            rw [hν_boxes, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
            exact ⟨fun ⟨h1, h2⟩ => by by_cases he : s = s₀
                                      · exact Or.inl he
                                      · exact Or.inr ⟨⟨he, h1⟩, h2⟩,
              fun hh => hh.elim (fun he => he ▸ ⟨hs₀_box, hs0_not⟩)
                (fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩)⟩
          have hs0_nd : s₀ ∉ boxes ν \ boxes μ := fun hm =>
            Finset.notMem_erase s₀ (boxes lam) (by have hx := (Finset.mem_sdiff.mp hm).1; rwa [hν_boxes] at hx)
          have hpsi_μ : psiC p₁ p₂ ν z₀ *
              (∏ s ∈ boxes ν \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / z₀)) = psiC p₁ p₂ μ z₀ :=
            psiC_subset_mul_omK h hμp hν hbsub hz₀_ne
              (fun c hc heq => by rcases hν_av c hc with hlt | hgt <;> rw [← heq] at * <;> linarith)
              (fun c hc heq => by
                have hcb : c ∈ boxes ν := hbsub ((mem_remCorners_iff hμp c).mp hc).1
                have he : s₀ = c := injMod_norm_inj h (congr_arg norm heq)
                exact Finset.notMem_erase s₀ (boxes lam) (by rw [hν_boxes, ← he] at hcb; exact hcb))
              (fun s hs => by
                have hslt : ‖zBox p₁ p₂ s‖ < R₁ := hall s hs
                have h1 : ‖p₁ * (zBox p₁ p₂ s / z₀)‖ < 1 := by
                  rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ (by linarith), one_mul]
                  calc ‖p₁‖ * ‖zBox p₁ p₂ s‖ ≤ 1 * R₁ :=
                        mul_le_mul (le_of_lt hp₁_lt) (le_of_lt hslt) (norm_nonneg _) zero_le_one
                    _ < ‖z₀‖ := by linarith
                have h2 : ‖p₂ * (zBox p₁ p₂ s / z₀)‖ < 1 := by
                  rw [norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ (by linarith), one_mul]
                  calc ‖p₂‖ * ‖zBox p₁ p₂ s‖ ≤ 1 * R₁ :=
                        mul_le_mul (le_of_lt hp₂_lt) (le_of_lt hslt) (norm_nonneg _) zero_le_one
                    _ < ‖z₀‖ := by linarith
                exact ⟨fun h0 => omK_den_ne h1 h2 (by rw [h0, zero_mul]),
                  fun h0 => omK_den_ne h1 h2 (by rw [h0, mul_zero])⟩)
          rw [hsdiff_ins, Finset.prod_insert hs0_nd]
          have hfact : (∏ s ∈ boxes ν \ boxes μ,
              (psiC p₁ p₂ μ (zBox p₁ p₂ s) * (omK p₁ p₂ (zBox p₁ p₂ s / z₀) * G (zBox p₁ p₂ s)))) =
              (∏ s ∈ boxes ν \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / z₀)) *
              (∏ s ∈ boxes ν \ boxes μ, (psiC p₁ p₂ μ (zBox p₁ p₂ s) * G (zBox p₁ p₂ s))) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun _ _ => by ring
          rw [hfact, ← hpsi_μ]; ring
        rw [Finset.sum_congr rfl hterm2_match]
        -- Combine `l = 0` + `l = lp + 1`.
        rw [Finset.sum_range_succ' _ (k' + 1), Finset.sum_range_succ' _ (k' + 1)]
        have hl0 : ∑ μ ∈ (subPartitions lam).filter (fun μ =>
            ((boxes lam \ boxes μ).card = 0 ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) ∧
              s₀ ∈ boxes μ),
            (∏ s ∈ boxes lam \ boxes μ, (psiC p₁ p₂ μ (zBox p₁ p₂ s) * G (zBox p₁ p₂ s))) =
            ∑ μ ∈ (subPartitions lam).filter (fun μ =>
              (boxes lam \ boxes μ).card = 0 ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R),
            (∏ s ∈ boxes lam \ boxes μ, (psiC p₁ p₂ μ (zBox p₁ p₂ s) * G (zBox p₁ p₂ s))) := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext μ; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          exact ⟨fun ⟨hm, h1, _⟩ => ⟨hm, h1⟩, fun ⟨hm, h1, h2⟩ => ⟨hm, ⟨h1, h2⟩, h1 hs₀_box⟩⟩
        rw [hl0, add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun lp _ => ?_
        rw [← mul_add, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2)]
        congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext μ; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hs : s₀ ∈ boxes μ <;> simp [hs]
    · -- Case 1: `remLt = ∅` — no poles of `psiC lam` in `closedBall 0 R`, collapses to `vacJ k`.
      rw [Finset.not_nonempty_iff_eq_empty] at hrem
      set Ulam : Set ℂ := {w | ∀ c ∈ remCorners lam, w ≠ zBox p₁ p₂ c}
      have hUlamo := isOpen_avoid p₁ p₂ (remCorners lam)
      have hsub_all : Metric.closedBall (0 : ℂ) R ⊆ Ulam ∩ U := fun w hw => by
        refine ⟨fun c hc heq => ?_, hsub hw⟩
        rw [Metric.mem_closedBall, dist_zero_right, heq] at hw
        have hlt : ‖zBox p₁ p₂ c‖ < R := lt_of_le_of_ne hw (hR_av c hc)
        have hmem : c ∈ remLt := Finset.mem_filter.mpr ⟨hc, hlt⟩
        rw [hrem] at hmem; exact Finset.notMem_empty c hmem
      have hprod_d : DifferentiableOn ℂ (fun w => psiC p₁ p₂ lam w * G w) (Ulam ∩ U) :=
        ((psiC_diffOn h lam (fun _ hu => hu)).mono Set.inter_subset_left).mul
          (hG.mono Set.inter_subset_right)
      rw [torusJ_eq_vac hp₁_lt hp₂_lt k (by linarith) (hUlamo.inter hU) hsub_all
        hprod_d (by rw [psiC_zero, hG0, mul_one])]
      -- RHS has only `l = 0, μ = lam`.
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, pow_zero, mul_one]
        have hfilt0 : (subPartitions lam).filter (fun μ =>
            (boxes lam \ boxes μ).card = 0 ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) =
            {lam} := by
          ext μ
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_subPartitions_iff hlam,
            Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          constructor
          · rintro ⟨⟨hμp, hμsub⟩, hsub2, _⟩
            have hbeq : boxes μ = boxes lam :=
              Finset.Subset.antisymm ((boxes_subset_iff hμp).mpr hμsub) hsub2
            have hs1 := (subPartition_iff hμp).mp hμsub
            have hs2 := (subPartition_iff hlam).mp ((boxes_subset_iff hlam).mp hsub2)
            have hlen : μ.length = lam.length := le_antisymm hμsub.1 ((boxes_subset_iff hlam).mp hsub2).1
            refine List.ext_getElem hlen fun idx hi1 hi2 => ?_
            have hp_eq : ∀ (p : List ℕ) (hk : idx < p.length), part p (idx + 1) = p[idx] :=
              fun p hk => by simp [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            rw [← hp_eq μ hi1, ← hp_eq lam hi2]
            exact le_antisymm (hs1 (idx + 1) (by omega)) (hs2 (idx + 1) (by omega))
          · rintro rfl
            exact ⟨⟨hlam, le_rfl, fun _ _ => le_rfl⟩, Finset.Subset.rfl,
              fun s hs => by simp at hs⟩
        rw [hfilt0, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one]
      · intro l _ hl0
        have hemp : (subPartitions lam).filter (fun μ =>
            (boxes lam \ boxes μ).card = l ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro μ hμm ⟨hcl, hall⟩
          have hμp := ((mem_subPartitions_iff hlam μ).mp hμm).1
          have hne : (boxes lam \ boxes μ).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨sm, hsmD, hsmR, _⟩ := max_sdiff_mem_remCorners h hμp hlam rfl hne
          have hmem : sm ∈ remLt := Finset.mem_filter.mpr ⟨hsmR, hall sm hsmD⟩
          rw [hrem] at hmem; exact Finset.notMem_empty sm hmem
        rw [hemp, Finset.sum_empty, mul_zero]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

/-! ### Section 3C-1: Multi-flag contour integral, uniform bound, and localization bridge -/

private noncomputable def omList (p₁ p₂ w : ℂ) (us : List ℂ) : ℂ :=
  (us.map fun u => omK p₁ p₂ (w / u)).prod

private noncomputable def mJ (p₁ p₂ : ℂ) (R : ℝ) (lam : List ℕ) : List ℕ → List ℂ → ℂ
  | [], _ => 1
  | k :: ks, uOut =>
    ((k.factorial : ℂ))⁻¹ * torusAvg k fun θ =>
      (∏ a : Fin k, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
      (∏ a : Fin k, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
      mJ p₁ p₂ R lam ks (List.ofFn (fun a : Fin k => cExp R (θ a)) ++ uOut)

private noncomputable def flagC (p₁ p₂ : ℂ) (lam : List ℕ) : List ℕ → ℂ
  | [] => 1
  | l :: ls =>
    ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
      (∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) * flagC p₁ p₂ μ ls

private def subLists : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | k :: ks =>
    (Finset.range (k + 1)).biUnion fun l => (subLists ks).image fun ls => l :: ls

private noncomputable def vacProd (p₁ p₂ : ℂ) : List ℕ → List ℕ → ℂ
  | k :: ks, l :: ls => vacJ p₁ p₂ (k - l) * vacProd p₁ p₂ ks ls
  | _, _ => 1

private lemma omList_append (p₁ p₂ w : ℂ) (us vs : List ℂ) :
    omList p₁ p₂ w (us ++ vs) = omList p₁ p₂ w us * omList p₁ p₂ w vs := by
  simp [omList, List.map_append, List.prod_append]

private lemma omList_zero (p₁ p₂ : ℂ) (us : List ℂ) : omList p₁ p₂ 0 us = 1 := by
  induction us with
  | nil => simp [omList]
  | cons u us ih => change omK p₁ p₂ (0 / u) * omList p₁ p₂ 0 us = 1; rw [ih, mul_one]; simp [omK]

private lemma prod_omList_comm (p₁ p₂ : ℂ) (S : Finset (ℕ × ℕ)) (us : List ℂ) :
    (∏ s ∈ S, omList p₁ p₂ (zBox p₁ p₂ s) us) =
      (us.map fun u => ∏ s ∈ S, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod := by
  induction us with
  | nil => simp [omList]
  | cons u us ih =>
    simp only [omList, List.map_cons, List.prod_cons, Finset.prod_mul_distrib] at ih ⊢
    rw [ih]

private lemma omList_diffOn {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1) {R : ℝ} (hR : 0 < R)
    (us : List ℂ) (hus : ∀ u ∈ us, ‖u‖ = R) :
    ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall (0 : ℂ) R ⊆ U ∧
      DifferentiableOn ℂ (fun w => omList p₁ p₂ w us) U := by
  induction us with
  | nil =>
    exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, by
      simpa only [omList, List.map_nil, List.prod_nil] using differentiableOn_const (1 : ℂ)⟩
  | cons u us ih =>
    have huR : ‖u‖ = R := hus u List.mem_cons_self
    obtain ⟨U', hU'o, hU's, hU'd⟩ := ih fun v hv => hus v (List.mem_cons_of_mem u hv)
    set U₀ : Set ℂ := {w | ‖p₁ * (w / u)‖ < 1 ∧ ‖p₂ * (w / u)‖ < 1}
    have hU₀o : IsOpen U₀ :=
      (isOpen_lt (continuous_norm.comp (continuous_const.mul (continuous_id.div_const u)))
        continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_const.mul (continuous_id.div_const u)))
        continuous_const)
    have hU₀s : Metric.closedBall (0 : ℂ) R ⊆ U₀ := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      refine ⟨?_, ?_⟩
      · rw [norm_mul, norm_div, huR, ← mul_div_assoc, div_lt_iff₀ hR, one_mul]
        calc ‖p₁‖ * ‖w‖ ≤ ‖p₁‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ < 1 * R := mul_lt_mul_of_pos_right hp₁ hR
          _ = R := one_mul R
      · rw [norm_mul, norm_div, huR, ← mul_div_assoc, div_lt_iff₀ hR, one_mul]
        calc ‖p₂‖ * ‖w‖ ≤ ‖p₂‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ < 1 * R := mul_lt_mul_of_pos_right hp₂ hR
          _ = R := one_mul R
    have hd₀ : DifferentiableOn ℂ (fun w => omK p₁ p₂ (w / u)) (U₀ ∩ U') :=
      fun w hw => (omK_diffAt_num hw.1.1 hw.1.2).differentiableWithinAt
    refine ⟨U₀ ∩ U', hU₀o.inter hU'o, Set.subset_inter hU₀s hU's, ?_⟩
    have hmul := hd₀.mul (hU'd.mono Set.inter_subset_right)
    exact hmul.congr fun w _ => by simp [omList]

private lemma continuous_omK_of_norm_eq {α : Type*} [TopologicalSpace α]
    {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1) {R : ℝ} (hR : 0 < R)
    {f g : α → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfR : ∀ x, ‖f x‖ = R) (hgR : ∀ x, ‖g x‖ = R) :
    Continuous (fun x => omK p₁ p₂ (f x / g x)) := by
  unfold omK
  have hq : Continuous (fun x => f x / g x) :=
    hf.div hg fun x h0 => by have := hgR x; rw [h0, norm_zero] at this; linarith
  refine ((continuous_const.sub hq).mul (continuous_const.sub (continuous_const.mul hq))).div
    ((continuous_const.sub (continuous_const.mul hq)).mul
     (continuous_const.sub (continuous_const.mul hq))) fun x => ?_
  have hq1 : ‖f x / g x‖ = 1 := by rw [norm_div, hfR x, hgR x, div_self (ne_of_gt hR)]
  exact omK_den_ne (by rwa [norm_mul, hq1, mul_one]) (by rwa [norm_mul, hq1, mul_one])

private lemma continuous_omList_param {α : Type*} [TopologicalSpace α]
    {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1) {R : ℝ} (hR : 0 < R)
    {f : α → ℂ} (hf : Continuous f) (hfR : ∀ x, ‖f x‖ = R)
    (n : ℕ) (us : Fin n → α → ℂ) (hus : ∀ i, Continuous (us i))
    (husR : ∀ i x, ‖us i x‖ = R) :
    Continuous (fun x => omList p₁ p₂ (f x) (List.ofFn fun i => us i x)) := by
  have heq : (fun x => omList p₁ p₂ (f x) (List.ofFn fun i => us i x)) =
      fun x => ∏ i : Fin n, omK p₁ p₂ (f x / us i x) := by
    ext x; simp [omList, List.map_ofFn, List.prod_ofFn]
  rw [heq]
  exact continuous_finsetProd _ fun i _ =>
    continuous_omK_of_norm_eq hp₁ hp₂ hR hf (hus i) hfR (husR i)

private lemma continuous_mJ_param {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {R : ℝ} (hR : 0 < R)
    (lam : List ℕ) (hlam_av : ∀ c ∈ remCorners lam, ‖zBox p₁ p₂ c‖ < R) :
    ∀ (ks : List ℕ) {α : Type*} [TopologicalSpace α] (n : ℕ) (us : Fin n → α → ℂ),
      (∀ i, Continuous (us i)) → (∀ i x, ‖us i x‖ = R) →
      Continuous (fun x => mJ p₁ p₂ R lam ks (List.ofFn fun i => us i x))
  | [], _, _, _, _, _, _ => by simpa [mJ] using continuous_const
  | k :: ks, α, _, n, us, hus, husR => by
    have hp₁ := h.2.1; have hp₂ := h.2.2.2.1
    have hrat1 : max ‖p₁‖ ‖p₂‖ * 1 < 1 := by simp [max_lt hp₁ hp₂]
    refine continuous_const.mul (continuous_torusAvg_param k ?_)
    have hpsi : ∀ a : Fin k, Continuous (fun p : α × (Fin k → ℝ) =>
        psiC p₁ p₂ lam (cExp R (p.2 a))) := fun a =>
      (psiC_diffOn h lam (U := {w | ∀ c ∈ remCorners lam, w ≠ zBox p₁ p₂ c})
        (fun _ hw => hw)).continuousOn.comp_continuous
        ((continuous_cExp_θ R).comp ((continuous_apply a).comp continuous_snd))
        fun p c hc heq => by
          have hn := congr_arg norm heq
          rw [norm_cExp (le_of_lt hR)] at hn
          linarith [hlam_av c hc]
    have hom1 : ∀ a : Fin k, Continuous (fun p : α × (Fin k → ℝ) =>
        omList p₁ p₂ (cExp R (p.2 a)) (List.ofFn fun i => us i p.1)) := fun a => by
      have heq : (fun p : α × (Fin k → ℝ) =>
          omList p₁ p₂ (cExp R (p.2 a)) (List.ofFn fun i => us i p.1)) =
          fun p => ∏ i : Fin n, omK p₁ p₂ (cExp R (p.2 a) / us i p.1) := by
        ext p; simp [omList, List.map_ofFn, List.prod_ofFn]
      rw [heq]
      exact continuous_finsetProd _ fun i _ =>
        continuous_omK_of_norm_eq hp₁ hp₂ hR
          ((continuous_cExp_θ R).comp ((continuous_apply a).comp continuous_snd))
          ((hus i).comp continuous_fst)
          (fun p => norm_cExp (le_of_lt hR) (p.2 a))
          (fun p => husR i p.1)
    have hfac1 : Continuous (fun p : α × (Fin k → ℝ) =>
        ∏ a : Fin k, (psiC p₁ p₂ lam (cExp R (p.2 a)) *
          omList p₁ p₂ (cExp R (p.2 a)) (List.ofFn fun i => us i p.1))) :=
      continuous_finsetProd _ fun a _ => (hpsi a).mul (hom1 a)
    have hfac2 : Continuous (fun p : α × (Fin k → ℝ) =>
        ∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
          omK p₁ p₂ (cExp 1 (p.2 a) / cExp 1 (p.2 b))) :=
      continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ =>
        continuous_omK_circle zero_lt_one zero_lt_one hrat1
          ((continuous_apply a).comp continuous_snd) ((continuous_apply b).comp continuous_snd)
    let us' : Fin (k + n) → α × (Fin k → ℝ) → ℂ :=
      Fin.addCases (fun a p => cExp R (p.2 a)) (fun i p => us i p.1)
    have hus'_eq : ∀ p : α × (Fin k → ℝ),
        List.ofFn (fun a : Fin k => cExp R (p.2 a)) ++ List.ofFn (fun i : Fin n => us i p.1) =
          List.ofFn (fun j : Fin (k + n) => us' j p) := fun p => by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_ofFn, us']
      by_cases hlt : idx < k
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        have hfin : (⟨idx, by simp at h2; exact h2⟩ : Fin (k + n)) =
            Fin.castAdd n ⟨idx, hlt⟩ := Fin.ext rfl
        rw [hfin, Fin.addCases_left]
      · have hge : k ≤ idx := Nat.le_of_not_lt hlt
        have hlt2 : idx - k < n := by simp at h2; omega
        rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn]
        have hfin : (⟨idx, by simp at h2; exact h2⟩ : Fin (k + n)) =
            Fin.natAdd k ⟨idx - k, hlt2⟩ := Fin.ext (by simp; omega)
        rw [hfin, Fin.addCases_right]
        simp
    have hfac3 : Continuous (fun p : α × (Fin k → ℝ) =>
        mJ p₁ p₂ R lam ks
          (List.ofFn (fun a : Fin k => cExp R (p.2 a)) ++
            List.ofFn (fun i : Fin n => us i p.1))) := by
      simp_rw [hus'_eq]
      refine continuous_mJ_param h hR lam hlam_av ks (k + n) us'
        (fun j => Fin.addCases (motive := fun j => Continuous (us' j))
          (fun a => by
            dsimp only [us']; rw [Fin.addCases_left]
            exact (continuous_cExp_θ R).comp ((continuous_apply a).comp continuous_snd))
          (fun i => by
            dsimp only [us']; rw [Fin.addCases_right]
            exact (hus i).comp continuous_fst) j)
        (fun j p => Fin.addCases (motive := fun j => ‖us' j p‖ = R)
          (fun a => by dsimp only [us']; rw [Fin.addCases_left]; exact norm_cExp (le_of_lt hR) (p.2 a))
          (fun i => by dsimp only [us']; rw [Fin.addCases_right]; exact husR i p.1) j)
    exact (hfac1.mul hfac2).mul hfac3

/-- Peeling the innermost group `k` in `mJ` via `torusJ_master` + `psiC_subset_mul_omK` -/
private lemma mJ_snoc {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {R : ℝ} (hR : 1 < R)
    {lam : List ℕ} (hlam : IsPartition lam)
    (hlam_lt : ∀ s ∈ boxes lam, ‖zBox p₁ p₂ s‖ < R) (k : ℕ) :
    ∀ (ks : List ℕ) (uOut : List ℂ), (∀ u ∈ uOut, ‖u‖ = R) →
      mJ p₁ p₂ R lam (ks ++ [k]) uOut =
        ∑ l ∈ Finset.range (k + 1), vacJ p₁ p₂ (k - l) * cFac p₁ p₂ ^ l *
          ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
            (∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
            (uOut.map fun u => ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod *
            mJ p₁ p₂ R μ ks uOut
  | [], uOut, huOut => by
    have hR0 : 0 < R := by linarith
    have hp₁ := h.2.1; have hp₂ := h.2.2.2.1
    have hbase : mJ p₁ p₂ R lam ([] ++ [k]) uOut =
        torusJ p₁ p₂ k R (fun w => psiC p₁ p₂ lam w * omList p₁ p₂ w uOut) := by
      simp only [List.nil_append, mJ, torusJ, torusMixed, mul_one]
      congr 1
      exact torusAvg_congr fun θ => by simp only [cExp_div_cExp hR0]
    obtain ⟨U, hUo, hUs, hUd⟩ := omList_diffOn hp₁ hp₂ hR0 uOut huOut
    have hrav : ∀ c ∈ remCorners lam, ‖zBox p₁ p₂ c‖ ≠ R := fun c hc =>
      ne_of_lt (hlam_lt c ((mem_remCorners_iff hlam c).mp hc).1)
    rw [hbase]
    exact (torusJ_master h _ hlam hR rfl hrav k hUo hUs hUd (omList_zero p₁ p₂ uOut)).trans (by
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      have hfeq : (subPartitions lam).filter (fun μ =>
          (boxes lam \ boxes μ).card = l ∧ ∀ s ∈ boxes lam \ boxes μ, ‖zBox p₁ p₂ s‖ < R) =
          (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l) := by
        ext μ; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2, fun s hs => hlam_lt s (Finset.mem_sdiff.mp hs).1⟩⟩
      rw [hfeq]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [mJ, mul_one, Finset.prod_mul_distrib, prod_omList_comm])
  | k₀ :: ks, uOut, huOut => by
    have hR0 : 0 < R := by linarith
    have hp₁ := h.2.1; have hp₂ := h.2.2.2.1
    have hrat1 : max ‖p₁‖ ‖p₂‖ * 1 < 1 := by simp [max_lt hp₁ hp₂]
    simp only [List.cons_append, mJ]
    have hstep : ∀ θ : Fin k₀ → ℝ,
        (∏ a : Fin k₀, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
        (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
        mJ p₁ p₂ R lam (ks ++ [k]) (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut) =
        ∑ l ∈ Finset.range (k + 1), vacJ p₁ p₂ (k - l) * cFac p₁ p₂ ^ l *
          ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
            ((∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
              (uOut.map fun u => ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod) *
            ((∏ a : Fin k₀, (psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
              (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
              mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)) := by
      intro θ
      have hu' : ∀ u ∈ List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut, ‖u‖ = R := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h1; exact norm_cExp (le_of_lt hR0) _
        · exact huOut u h2
      rw [mJ_snoc h hR hlam hlam_lt k ks _ hu', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show (∏ a : Fin k₀, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
            (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
            (vacJ p₁ p₂ (k - l) * cFac p₁ p₂ ^ l *
              ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
                (∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
                ((List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut).map fun u =>
                  ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod *
                mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)) =
          vacJ p₁ p₂ (k - l) * cFac p₁ p₂ ^ l *
            (((∏ a : Fin k₀, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
              (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b)))) *
              ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
                (∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
                ((List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut).map fun u =>
                  ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod *
                mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)) by ring,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun μ hμf => ?_
      have hμm := (Finset.mem_filter.mp hμf).1
      obtain ⟨hμp, hμsub⟩ := (mem_subPartitions_iff hlam μ).mp hμm
      have hbsub : boxes μ ⊆ boxes lam := (boxes_subset_iff hμp).mpr hμsub
      rw [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn]
      have habsorb :
          (∏ a : Fin k₀, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
          (∏ a : Fin k₀, ∏ s ∈ boxes lam \ boxes μ,
            omK p₁ p₂ (zBox p₁ p₂ s / cExp R (θ a))) =
          ∏ a : Fin k₀, (psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hwa : ‖cExp R (θ a)‖ = R := norm_cExp (le_of_lt hR0) (θ a)
        have hpsi_eq : psiC p₁ p₂ lam (cExp R (θ a)) *
            (∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / cExp R (θ a))) =
            psiC p₁ p₂ μ (cExp R (θ a)) :=
          psiC_subset_mul_omK h hμp hlam hbsub (cExp_ne_zero hR0 (θ a))
            (fun c hc heq => by
              have := hlam_lt c ((mem_remCorners_iff hlam c).mp hc).1
              rw [← heq, hwa] at this; linarith)
            (fun c hc heq => by
              have := hlam_lt c (hbsub ((mem_remCorners_iff hμp c).mp hc).1)
              rw [← heq, hwa] at this; linarith)
            (fun s hs => by
              have hslt : ‖zBox p₁ p₂ s‖ < R := hlam_lt s (Finset.mem_sdiff.mp hs).1
              have h1 : ‖p₁ * (zBox p₁ p₂ s / cExp R (θ a))‖ < 1 := by
                rw [norm_mul, norm_div, hwa, ← mul_div_assoc, div_lt_iff₀ hR0, one_mul]
                nlinarith [norm_nonneg p₁, norm_nonneg (zBox p₁ p₂ s)]
              have h2 : ‖p₂ * (zBox p₁ p₂ s / cExp R (θ a))‖ < 1 := by
                rw [norm_mul, norm_div, hwa, ← mul_div_assoc, div_lt_iff₀ hR0, one_mul]
                nlinarith [norm_nonneg p₂, norm_nonneg (zBox p₁ p₂ s)]
              exact ⟨fun h0 => omK_den_ne h1 h2 (by rw [h0, zero_mul]),
                fun h0 => omK_den_ne h1 h2 (by rw [h0, mul_zero])⟩)
        calc psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut *
              (∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / cExp R (θ a)))
            = (psiC p₁ p₂ lam (cExp R (θ a)) *
                ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / cExp R (θ a))) *
              omList p₁ p₂ (cExp R (θ a)) uOut := by ring
          _ = psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut := by rw [hpsi_eq]
      calc (∏ a : Fin k₀, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
            (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
            ((∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
              ((∏ a : Fin k₀, ∏ s ∈ boxes lam \ boxes μ,
                  omK p₁ p₂ (zBox p₁ p₂ s / cExp R (θ a))) *
                (uOut.map fun u => ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod) *
              mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut))
          = ((∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
              (uOut.map fun u => ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod) *
            (((∏ a : Fin k₀, (psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
              (∏ a : Fin k₀, ∏ s ∈ boxes lam \ boxes μ,
                omK p₁ p₂ (zBox p₁ p₂ s / cExp R (θ a)))) *
              (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
              mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)) := by ring
        _ = _ := by rw [habsorb]
    have hcont_μ : ∀ μ ∈ subPartitions lam, Continuous (fun θ : Fin k₀ → ℝ =>
        (∏ a : Fin k₀, (psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
        (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
        mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)) := by
      intro μ hμm
      obtain ⟨hμp, hμsub⟩ := (mem_subPartitions_iff hlam μ).mp hμm
      have hbsub : boxes μ ⊆ boxes lam := (boxes_subset_iff hμp).mpr hμsub
      have hμ_av : ∀ c ∈ remCorners μ, ‖zBox p₁ p₂ c‖ < R := fun c hc =>
        hlam_lt c (hbsub ((mem_remCorners_iff hμp c).mp hc).1)
      have huOut_fn : uOut = List.ofFn (fun i : Fin uOut.length => uOut[i.1]) :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      have hc1 : Continuous (fun θ : Fin k₀ → ℝ =>
          ∏ a : Fin k₀, (psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) := by
        refine continuous_finsetProd _ fun a _ => Continuous.mul ?_ ?_
        · exact (psiC_diffOn h μ (U := {w | ∀ c ∈ remCorners μ, w ≠ zBox p₁ p₂ c})
            (fun _ hw => hw)).continuousOn.comp_continuous
            ((continuous_cExp_θ R).comp (continuous_apply a)) fun θ c hc heq => by
              have hn := congr_arg norm heq
              rw [norm_cExp (le_of_lt hR0)] at hn; linarith [hμ_av c hc]
        · conv => arg 1; ext θ; rw [huOut_fn]
          exact continuous_omList_param hp₁ hp₂ hR0
            ((continuous_cExp_θ R).comp (continuous_apply a))
            (fun _ => norm_cExp (le_of_lt hR0) _) uOut.length (fun i _ => uOut[i.1])
            (fun _ => continuous_const) (fun i _ => huOut _ (List.getElem_mem i.2))
      have hc2 : Continuous (fun θ : Fin k₀ → ℝ =>
          ∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) :=
        continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ =>
          continuous_omK_circle zero_lt_one zero_lt_one hrat1
            (continuous_apply a) (continuous_apply b)
      let us' : Fin (k₀ + uOut.length) → (Fin k₀ → ℝ) → ℂ :=
        Fin.addCases (fun a θ => cExp R (θ a)) (fun i _ => uOut[i.1])
      have hus'_eq : ∀ θ : Fin k₀ → ℝ,
          List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut =
            List.ofFn (fun j : Fin (k₀ + uOut.length) => us' j θ) := fun θ => by
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp only [List.getElem_ofFn, us']
        by_cases hlt : idx < k₀
        · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
          have hfin : (⟨idx, by simp at h2; exact h2⟩ : Fin (k₀ + uOut.length)) =
              Fin.castAdd uOut.length ⟨idx, hlt⟩ := Fin.ext rfl
          rw [hfin, Fin.addCases_left]
        · have hge : k₀ ≤ idx := Nat.le_of_not_lt hlt
          have hlt2 : idx - k₀ < uOut.length := by simp at h2; omega
          rw [List.getElem_append_right (by simpa using hge)]
          have hfin : (⟨idx, by simp at h2; exact h2⟩ : Fin (k₀ + uOut.length)) =
              Fin.natAdd k₀ ⟨idx - k₀, hlt2⟩ := Fin.ext (by simp; omega)
          rw [hfin, Fin.addCases_right]
          simp
      have hc3 : Continuous (fun θ : Fin k₀ → ℝ =>
          mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)) := by
        simp_rw [hus'_eq]
        refine continuous_mJ_param h hR0 μ hμ_av ks (k₀ + uOut.length) us'
          (fun j => Fin.addCases (motive := fun j => Continuous (us' j))
            (fun a => by dsimp only [us']; rw [Fin.addCases_left]; exact (continuous_cExp_θ R).comp (continuous_apply a))
            (fun i => by dsimp only [us']; simpa only [Fin.addCases_right] using (continuous_const : Continuous fun _ : Fin k₀ → ℝ => uOut[i.1])) j)
          (fun j θ => Fin.addCases (motive := fun j => ‖us' j θ‖ = R)
            (fun a => by simpa [us'] using norm_cExp (le_of_lt hR0) (θ a))
            (fun i => by simpa [us'] using huOut _ (List.getElem_mem i.2)) j)
      exact (hc1.mul hc2).mul hc3
    have hts1 := torusAvg_sum k₀ (Finset.range (k + 1))
      (fun l (θ : Fin k₀ → ℝ) => vacJ p₁ p₂ (k - l) * cFac p₁ p₂ ^ l *
        ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
          ((∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
            (uOut.map fun u => ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod) *
          ((∏ a : Fin k₀, (psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
            (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
            mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)))
      (fun l _ => continuous_const.mul (continuous_finsetSum _ fun μ hμf =>
        continuous_const.mul (hcont_μ μ (Finset.mem_filter.mp hμf).1)))
    rw [torusAvg_congr hstep, hts1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [torusAvg_const_mul, ← mul_assoc, mul_comm (((k₀.factorial : ℂ))⁻¹), mul_assoc]
    congr 1
    have hts2 := torusAvg_sum k₀
      ((subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l))
      (fun μ (θ : Fin k₀ → ℝ) =>
        ((∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
          (uOut.map fun u => ∏ s ∈ boxes lam \ boxes μ, omK p₁ p₂ (zBox p₁ p₂ s / u)).prod) *
        ((∏ a : Fin k₀, (psiC p₁ p₂ μ (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut)) *
          (∏ a : Fin k₀, ∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))) *
          mJ p₁ p₂ R μ ks (List.ofFn (fun a : Fin k₀ => cExp R (θ a)) ++ uOut)))
      (fun μ hμf => continuous_const.mul (hcont_μ μ (Finset.mem_filter.mp hμf).1))
    rw [hts2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [torusAvg_const_mul]
    ring

/-- Full arbitrary-`N` multi-flag contour integral identity -/
private lemma mJ_eq_flagC {p₁ p₂ : ℂ} (h : InjMod p₁ p₂) {R : ℝ} (hR : 1 < R) :
    ∀ (ks : List ℕ) {lam : List ℕ}, IsPartition lam →
      (∀ s ∈ boxes lam, ‖zBox p₁ p₂ s‖ < R) →
      mJ p₁ p₂ R lam ks.reverse [] =
        ∑ ls ∈ subLists ks, vacProd p₁ p₂ ks ls * cFac p₁ p₂ ^ ls.sum * flagC p₁ p₂ lam ls
  | [], _, _, _ => by simp [mJ, subLists, vacProd, flagC]
  | k :: ks, lam, hlam, hlam_lt => by
    rw [List.reverse_cons, mJ_snoc h hR hlam hlam_lt k ks.reverse [] (by simp)]
    simp only [List.map_nil, List.prod_nil, mul_one, subLists]
    rw [Finset.sum_biUnion (by
      intro l₁ _ l₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro xs h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
      exact hne (List.cons.inj he).1.symm)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_image fun _ _ _ _ he => (List.cons.inj he).2]
    have hinner : ∀ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
        (∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) *
          mJ p₁ p₂ R μ ks.reverse [] =
        ∑ ls ∈ subLists ks, vacProd p₁ p₂ ks ls * cFac p₁ p₂ ^ ls.sum *
          ((∏ s ∈ boxes lam \ boxes μ, psiC p₁ p₂ μ (zBox p₁ p₂ s)) * flagC p₁ p₂ μ ls) := by
      intro μ hμf
      obtain ⟨hμp, hμsub⟩ := (mem_subPartitions_iff hlam μ).mp (Finset.mem_filter.mp hμf).1
      have hbsub : boxes μ ⊆ boxes lam := (boxes_subset_iff hμp).mpr hμsub
      rw [mJ_eq_flagC h hR ks hμp (fun s hs => hlam_lt s (hbsub hs)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ls _ => ?_
    simp only [vacProd, List.sum_cons, pow_add, flagC, ← Finset.mul_sum]
    ring

/-- Uniform upper bound on `‖mJ p₁ p₂ R lam ks uOut‖` on any compact polyannulus
`δ ≤ ‖p₁‖, ‖p₂‖ ≤ 1 - δ` for fixed `R ≥ 2 * (δ⁻¹) ^ (2 * lam.sum)`. -/
private noncomputable def mJBound (δ R : ℝ) (A : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 1
  | k :: ks, m =>
    ((1 + R) ^ A * (4 / δ ^ 2) ^ m) ^ k * (4 / δ ^ 2) ^ (k * k) * mJBound δ R A ks (k + m)

private lemma mJBound_nonneg {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (A : ℕ) :
    ∀ (ks : List ℕ) (m : ℕ), 0 ≤ mJBound δ R A ks m
  | [], _ => zero_le_one
  | k :: ks, m => by
    have := mJBound_nonneg hδ hR A ks (k + m)
    unfold mJBound
    positivity

private lemma box_coord_sum_le {lam : List ℕ} (hlam : IsPartition lam) {s : ℕ × ℕ}
    (hs : s ∈ boxes lam) : s.1 + s.2 ≤ 2 * lam.sum := by
  have hb := (mem_boxes_iff lam s).mp hs
  have hlen : s.2 ≤ lam.length := by
    by_contra hgt
    have := part_eq_zero_of_gt (μ := lam) (j := s.2) (by omega); omega
  have hsum_ge : ∀ (μ : List ℕ), IsPartition μ → μ.length ≤ μ.sum := by
    intro μ; induction μ with
    | nil => intro _; exact le_rfl
    | cons a rs ih =>
      intro hp
      have ha : 1 ≤ a := hp.2 a List.mem_cons_self
      have hrs := ih ⟨(List.pairwise_cons.mp hp.1).2,
        fun x hx => hp.2 x (List.mem_cons_of_mem a hx)⟩
      simp only [List.length_cons, List.sum_cons]; omega
  have hpart_le : ∀ (μ : List ℕ) (j : ℕ), 1 ≤ j → part μ j ≤ μ.sum := by
    intro μ; induction μ with
    | nil => intro j _; simp [part]
    | cons a rs ih =>
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hgt
      · simp [part]
      · have he : j = (j - 1) + 1 := by omega
        rw [he, part_cons_succ a rs (by omega)]
        exact le_trans (ih (j - 1) (by omega)) (by simp)
  have h1 : s.1 ≤ lam.sum := le_trans hb.2.2 (hpart_le lam s.2 (by omega))
  have h2 : s.2 ≤ lam.sum := le_trans hlen (hsum_ge lam hlam)
  omega

private lemma norm_mJ_le {p₁ p₂ : ℂ} {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hp₁_lo : δ ≤ ‖p₁‖) (hp₁_hi : ‖p₁‖ ≤ 1 - δ)
    (hp₂_lo : δ ≤ ‖p₂‖) (hp₂_hi : ‖p₂‖ ≤ 1 - δ)
    {lam : List ℕ} (hlam : IsPartition lam)
    (hR_gt : 1 < R) (hR_big : 2 * (δ⁻¹) ^ (2 * lam.sum) ≤ R) :
    ∀ (ks : List ℕ) (uOut : List ℂ), (∀ u ∈ uOut, ‖u‖ = R) →
      ‖mJ p₁ p₂ R lam ks uOut‖ ≤ mJBound δ R (addCorners lam).card ks uOut.length
  | [], _, _ => by simp [mJ, mJBound]
  | k :: ks, uOut, huOut => by
    have hR0 : 0 < R := by linarith
    have hp₁_lt : ‖p₁‖ < 1 := by linarith
    have hp₂_lt : ‖p₂‖ < 1 := by linarith
    have hδ_le1 : δ ≤ 1 := by linarith
    have hom_le : ∀ x : ℂ, ‖x‖ = 1 → ‖omK p₁ p₂ x‖ ≤ 4 / δ ^ 2 := fun x hx => by
      refine le_trans (norm_omK_unit_le hp₁_lt hp₂_lt hx) ?_
      refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ 2) ?_
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (le_of_lt hδ) (by linarith)
    have hB1 : 1 ≤ 4 / δ ^ 2 := by
      rw [one_le_div (pow_pos hδ 2)]; nlinarith
    have hpsi_le : ∀ w : ℂ, ‖w‖ = R → ‖psiC p₁ p₂ lam w‖ ≤ (1 + R) ^ (addCorners lam).card := by
      intro w hw
      unfold psiC
      rw [norm_div, norm_prod, norm_prod]
      have hden1 : 1 ≤ ∏ c ∈ remCorners lam, ‖1 - p₁ ^ c.1 * p₂ ^ c.2 * w‖ := by
        rw [← Finset.prod_const_one]; refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun c hc => ?_
        have hcs : c.1 + c.2 ≤ 2 * lam.sum :=
          box_coord_sum_le hlam ((mem_remCorners_iff hlam c).mp hc).1
        have hbig : 2 ≤ ‖p₁ ^ c.1 * p₂ ^ c.2 * w‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, hw]
          have hpc : δ ^ (c.1 + c.2) ≤ ‖p₁‖ ^ c.1 * ‖p₂‖ ^ c.2 := by
            rw [pow_add]
            exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hδ) hp₁_lo _)
              (pow_le_pow_left₀ (le_of_lt hδ) hp₂_lo _) (by positivity) (by positivity)
          have hd_le : δ ^ (2 * lam.sum) ≤ δ ^ (c.1 + c.2) :=
            pow_le_pow_of_le_one (le_of_lt hδ) hδ_le1 hcs
          calc (2 : ℝ) = δ ^ (2 * lam.sum) * (2 * (δ⁻¹) ^ (2 * lam.sum)) := by
                rw [← mul_left_comm, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hδ), one_pow, mul_one]
            _ ≤ δ ^ (c.1 + c.2) * R :=
                mul_le_mul hd_le hR_big (by positivity) (by positivity)
            _ ≤ ‖p₁‖ ^ c.1 * ‖p₂‖ ^ c.2 * R :=
                mul_le_mul_of_nonneg_right hpc (le_of_lt hR0)
        have htri := norm_sub_norm_le (p₁ ^ c.1 * p₂ ^ c.2 * w) 1
        rw [norm_one, norm_sub_rev] at htri; linarith
      have hnum_le : (∏ a ∈ addCorners lam, ‖1 - p₁ ^ (a.1 - 1) * p₂ ^ (a.2 - 1) * w‖) ≤
          (1 + R) ^ (addCorners lam).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => ?_
        have htri := norm_sub_le (1 : ℂ) (p₁ ^ (a.1 - 1) * p₂ ^ (a.2 - 1) * w)
        rw [norm_one, norm_mul, norm_mul, norm_pow, norm_pow, hw] at htri
        have hp_le : ‖p₁‖ ^ (a.1 - 1) * ‖p₂‖ ^ (a.2 - 1) ≤ 1 :=
          mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (le_of_lt hp₁_lt)) (by positivity)
            (pow_le_one₀ (norm_nonneg _) (le_of_lt hp₂_lt))
        have : ‖p₁‖ ^ (a.1 - 1) * ‖p₂‖ ^ (a.2 - 1) * R ≤ 1 * R :=
          mul_le_mul_of_nonneg_right hp_le (le_of_lt hR0)
        linarith
      exact le_trans (div_le_self (Finset.prod_nonneg fun _ _ => norm_nonneg _) hden1) hnum_le
    have homL_le : ∀ w : ℂ, ‖w‖ = R → ∀ (vs : List ℂ), (∀ u ∈ vs, ‖u‖ = R) →
        ‖omList p₁ p₂ w vs‖ ≤ (4 / δ ^ 2) ^ vs.length := by
      intro w hw vs
      induction vs with
      | nil => intro _; simp [omList]
      | cons u vs ih =>
        intro hvs
        have hcons : omList p₁ p₂ w (u :: vs) = omK p₁ p₂ (w / u) * omList p₁ p₂ w vs := rfl
        have huR : ‖u‖ = R := hvs u List.mem_cons_self
        rw [hcons, norm_mul, List.length_cons, pow_succ']
        exact mul_le_mul (hom_le _ (by rw [norm_div, hw, huR, div_self (ne_of_gt hR0)]))
          (ih fun v hv => hvs v (List.mem_cons_of_mem u hv)) (norm_nonneg _) (by positivity)
    simp only [mJ, mJBound, norm_mul]
    have hfac_le : ‖((k.factorial : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hfac_le) ?_
    refine norm_torusAvg_le k (by
      have := mJBound_nonneg hδ hR0 (addCorners lam).card ks (k + uOut.length); positivity)
      fun θ => ?_
    rw [norm_mul, norm_mul]
    have hb1 : ‖∏ a : Fin k, (psiC p₁ p₂ lam (cExp R (θ a)) *
        omList p₁ p₂ (cExp R (θ a)) uOut)‖ ≤
        ((1 + R) ^ (addCorners lam).card * (4 / δ ^ 2) ^ uOut.length) ^ k := by
      rw [norm_prod]
      calc ∏ a : Fin k, ‖psiC p₁ p₂ lam (cExp R (θ a)) * omList p₁ p₂ (cExp R (θ a)) uOut‖
          ≤ ∏ _a : Fin k, ((1 + R) ^ (addCorners lam).card * (4 / δ ^ 2) ^ uOut.length) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => by
              rw [norm_mul]
              exact mul_le_mul (hpsi_le _ (norm_cExp (le_of_lt hR0) _))
                (homL_le _ (norm_cExp (le_of_lt hR0) _) uOut huOut)
                (norm_nonneg _) (by positivity)
        _ = _ := by simp [Finset.prod_const]
    have hb2 : ‖∏ a : Fin k, ∏ b ∈ Finset.univ.erase a,
        omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖ ≤ (4 / δ ^ 2) ^ (k * k) := by
      rw [norm_prod]
      calc ∏ a : Fin k, ‖∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
          ≤ ∏ _a : Fin k, (4 / δ ^ 2) ^ k :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => by
              rw [norm_prod]
              calc ∏ b ∈ Finset.univ.erase a, ‖omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
                  ≤ ∏ _b ∈ Finset.univ.erase a, (4 / δ ^ 2) :=
                    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ =>
                      hom_le _ (by rw [norm_div, norm_cExp zero_le_one, norm_cExp zero_le_one,
                                     div_one])
                _ = (4 / δ ^ 2) ^ (Finset.univ.erase a).card := Finset.prod_const _
                _ ≤ (4 / δ ^ 2) ^ k :=
                    pow_le_pow_right₀ hB1 (le_trans Finset.card_erase_le (by simp))
        _ = _ := by simp [Finset.prod_const, ← pow_mul]
    have hb3 : ‖mJ p₁ p₂ R lam ks (List.ofFn (fun a : Fin k => cExp R (θ a)) ++ uOut)‖ ≤
        mJBound δ R (addCorners lam).card ks (k + uOut.length) := by
      have hu' : ∀ u ∈ List.ofFn (fun a : Fin k => cExp R (θ a)) ++ uOut, ‖u‖ = R := by
        intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h1; exact norm_cExp (le_of_lt hR0) _
        · exact huOut u h2
      have hlen : (List.ofFn (fun a : Fin k => cExp R (θ a)) ++ uOut).length = k + uOut.length := by
        simp
      rw [← hlen]
      exact norm_mJ_le hδ hδ1 hp₁_lo hp₁_hi hp₂_lo hp₂_hi hlam hR_gt hR_big ks _ hu'
    exact mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)) hb3
      (norm_nonneg _) (by positivity)

private lemma norm_vacProd_le {p₁ p₂ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hp₁_hi : ‖p₁‖ ≤ 1 - δ) (hp₂_hi : ‖p₂‖ ≤ 1 - δ) :
    ∀ (ks ls : List ℕ), ‖vacProd p₁ p₂ ks ls‖ ≤ (4 / δ ^ 2) ^ (ks.sum * ks.sum)
  | [], _ => by simp [vacProd]
  | k :: ks, [] => by
    simp only [vacProd, norm_one]
    have hB1 : 1 ≤ 4 / δ ^ 2 := by rw [one_le_div (pow_pos hδ 2)]; nlinarith
    exact one_le_pow₀ hB1
  | k :: ks, l :: ls => by
    have hp₁_lt : ‖p₁‖ < 1 := by linarith
    have hp₂_lt : ‖p₂‖ < 1 := by linarith
    have hB1 : 1 ≤ 4 / δ ^ 2 := by rw [one_le_div (pow_pos hδ 2)]; nlinarith
    have hom_le : ∀ x : ℂ, ‖x‖ = 1 → ‖omK p₁ p₂ x‖ ≤ 4 / δ ^ 2 := fun x hx => by
      refine le_trans (norm_omK_unit_le hp₁_lt hp₂_lt hx)
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ 2) ?_)
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (le_of_lt hδ) (by linarith)
    have hvac_le : ∀ m : ℕ, ‖vacJ p₁ p₂ m‖ ≤ (4 / δ ^ 2) ^ (m * m) := fun m => by
      unfold vacJ torusJ torusMixed
      rw [norm_mul]
      have hf : ‖((m.factorial : ℂ))⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos m)
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hf)
        (norm_torusAvg_le m (by positivity) fun θ => ?_)
      simp only [Finset.prod_const_one, one_mul]
      rw [norm_prod]
      calc ∏ a : Fin m, ‖∏ b ∈ Finset.univ.erase a, omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
          ≤ ∏ _a : Fin m, (4 / δ ^ 2) ^ m :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => by
              rw [norm_prod]
              calc ∏ b ∈ Finset.univ.erase a, ‖omK p₁ p₂ (cExp 1 (θ a) / cExp 1 (θ b))‖
                  ≤ ∏ _b ∈ Finset.univ.erase a, (4 / δ ^ 2) :=
                    Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ =>
                      hom_le _ (by rw [norm_div, norm_cExp zero_le_one, norm_cExp zero_le_one,
                                     div_one])
                _ = (4 / δ ^ 2) ^ (Finset.univ.erase a).card := Finset.prod_const _
                _ ≤ (4 / δ ^ 2) ^ m :=
                    pow_le_pow_right₀ hB1 (le_trans Finset.card_erase_le (by simp))
        _ = _ := by simp [Finset.prod_const, ← pow_mul]
    simp only [vacProd, norm_mul, List.sum_cons]
    calc ‖vacJ p₁ p₂ (k - l)‖ * ‖vacProd p₁ p₂ ks ls‖
        ≤ (4 / δ ^ 2) ^ ((k - l) * (k - l)) * (4 / δ ^ 2) ^ (ks.sum * ks.sum) :=
          mul_le_mul (hvac_le (k - l)) (norm_vacProd_le hδ hδ1 hp₁_hi hp₂_hi ks ls)
            (norm_nonneg _) (by positivity)
      _ = (4 / δ ^ 2) ^ ((k - l) * (k - l) + ks.sum * ks.sum) := (pow_add _ _ _).symm
      _ ≤ (4 / δ ^ 2) ^ ((k + ks.sum) * (k + ks.sum)) := by
          refine pow_le_pow_right₀ hB1 ?_
          have hkl : (k - l) * (k - l) ≤ k * k := Nat.mul_le_mul (Nat.sub_le k l) (Nat.sub_le k l)
          calc (k - l) * (k - l) + ks.sum * ks.sum ≤ k * k + ks.sum * ks.sum :=
                Nat.add_le_add_right hkl _
            _ ≤ k * k + ks.sum * ks.sum + 2 * k * ks.sum := Nat.le_add_right _ _
            _ = (k + ks.sum) * (k + ks.sum) := by ring

private lemma norm_cFac_ge {p₁ p₂ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hp₁_hi : ‖p₁‖ ≤ 1 - δ) (hp₂_hi : ‖p₂‖ ≤ 1 - δ) :
    δ ^ 2 / 2 ≤ ‖cFac p₁ p₂‖ := by
  unfold cFac
  rw [norm_div, norm_mul]
  have h1 : δ ≤ ‖1 - p₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) p₁; rw [norm_one] at this; linarith
  have h2 : δ ≤ ‖1 - p₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) p₂; rw [norm_one] at this; linarith
  have h3 : ‖1 - p₁ * p₂‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (p₁ * p₂)
    rw [norm_one, norm_mul] at this
    have hm : ‖p₁‖ * ‖p₂‖ ≤ 1 :=
      mul_le_one₀ (by linarith) (norm_nonneg _) (by linarith)
    linarith
  have h3_pos : 0 < ‖1 - p₁ * p₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) (p₁ * p₂)
    rw [norm_one, norm_mul] at this
    have hm : ‖p₁‖ * ‖p₂‖ < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (by linarith) (by linarith)
    linarith
  calc δ ^ 2 / 2 ≤ (‖1 - p₁‖ * ‖1 - p₂‖) / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        rw [sq]; exact mul_le_mul h1 h2 (le_of_lt hδ) (norm_nonneg _)
    _ ≤ (‖1 - p₁‖ * ‖1 - p₂‖) / ‖1 - p₁ * p₂‖ :=
        div_le_div_of_nonneg_left (by positivity) h3_pos h3

private lemma mem_subLists_iff : ∀ (ks ls : List ℕ),
    ls ∈ subLists ks ↔ List.Forall₂ (fun l k => l ≤ k) ls ks
  | [], ls => by simp [subLists]
  | k :: ks, [] => by simp [subLists]
  | k :: ks, l :: ls => by
    simp only [subLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      List.cons.injEq, List.forall₂_cons, Nat.lt_succ_iff]
    constructor
    · rintro ⟨l', hl', ls', hls', rfl, rfl⟩
      exact ⟨hl', (mem_subLists_iff ks ls').mp hls'⟩
    · rintro ⟨hl, hls⟩
      exact ⟨l, hl, ls, (mem_subLists_iff ks ls).mpr hls, rfl, rfl⟩

private lemma subLists_self (ks : List ℕ) : ks ∈ subLists ks :=
  (mem_subLists_iff ks ks).mpr (List.forall₂_same.mpr fun _ _ => le_rfl)

private lemma subLists_sum_lt {ks ls : List ℕ} (hmem : ls ∈ subLists ks) (hne : ls ≠ ks) :
    ls.sum < ks.sum := by
  have hf := (mem_subLists_iff ks ls).mp hmem
  induction hf with
  | nil => exact False.elim (hne rfl)
  | @cons l k ls ks hlk hrest ih =>
    simp only [List.sum_cons]
    rcases eq_or_lt_of_le hlk with rfl | hlt
    · have : ls.sum < ks.sum := ih ((mem_subLists_iff _ _).mpr hrest) fun he => hne (by rw [he])
      omega
    · have hle : ls.sum ≤ ks.sum := by
        clear ih hne hlt hmem
        induction hrest with
        | nil => rfl
        | @cons u v xs ys h1 _ ih2 => change u + xs.sum ≤ v + ys.sum; exact Nat.add_le_add h1 ih2
      omega

private lemma vacProd_self (p₁ p₂ : ℂ) : ∀ ks : List ℕ, vacProd p₁ p₂ ks ks = 1
  | [] => rfl
  | k :: ks => by
    simp only [vacProd, Nat.sub_self, vacProd_self p₁ p₂ ks, mul_one]
    simp [vacJ, torusJ, torusMixed, torusAvg]

private lemma evalC_zero (z₁ z₂ : ℂ) : evalC 0 z₁ z₂ = 0 := by simp [evalC]
private lemma evalC_one (z₁ z₂ : ℂ) : evalC 1 z₁ z₂ = 1 := by simp [evalC]
private lemma evalC_sub (P Q : PolyQT) (z₁ z₂ : ℂ) :
    evalC (P - Q) z₁ z₂ = evalC P z₁ z₂ - evalC Q z₁ z₂ := by simp [evalC]

private lemma prod_zpow_eq_zpow_sum {α : Type*} {q : ℂ} (hq : q ≠ 0) (S : Finset α) (f : α → ℤ) :
    (∏ a ∈ S, q ^ f a) = q ^ (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hq, ih]

/-! ### Section 3C-2: Localization bridge, UFD mixed-pole elimination, and q/t → 0 closure -/

private noncomputable def psiGen {F : Type*} [Field F] (q t : F) (lam : List ℕ)
    (sp : ℕ × ℕ) : F :=
  (∏ a ∈ addCorners lam,
    (1 - q ^ ((sp.1 : ℤ) + 1 - (a.1 : ℤ)) * t ^ ((sp.2 : ℤ) + 1 - (a.2 : ℤ)))) /
  (∏ c ∈ remCorners lam,
    (1 - q ^ ((sp.1 : ℤ) - (c.1 : ℤ)) * t ^ ((sp.2 : ℤ) - (c.2 : ℤ))))

private noncomputable def flagGen {F : Type*} [Field F] (q t : F) (lam : List ℕ) :
    List ℕ → F
  | [] => 1
  | l :: ls =>
    ∑ μ ∈ (subPartitions lam).filter (fun μ => (boxes lam \ boxes μ).card = l),
      (∏ s ∈ boxes lam \ boxes μ, psiGen q t μ s) * flagGen q t μ ls

private lemma psiGen_eq_psiC {p₁ p₂ : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (lam : List ℕ) (sp : ℕ × ℕ) :
    psiGen p₁⁻¹ p₂⁻¹ lam sp = psiC p₁ p₂ lam (zBox p₁ p₂ sp) := by
  have hadd_pos : ∀ a ∈ addCorners lam, 1 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact ⟨by omega, le_rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨by omega, by omega⟩
  unfold psiGen psiC zBox
  congr 1
  · refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := hadd_pos a ha
    have e1 : (p₁⁻¹) ^ ((sp.1 : ℤ) + 1 - (a.1 : ℤ)) = p₁ ^ (a.1 - 1) * (p₁⁻¹) ^ sp.1 := by
      rw [show (sp.1 : ℤ) + 1 - (a.1 : ℤ) = (sp.1 : ℤ) - ((a.1 - 1 : ℕ) : ℤ) by omega,
        sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₁), zpow_natCast, inv_zpow, ← zpow_neg,
        neg_neg, zpow_natCast, mul_comm]
    have e2 : (p₂⁻¹) ^ ((sp.2 : ℤ) + 1 - (a.2 : ℤ)) = p₂ ^ (a.2 - 1) * (p₂⁻¹) ^ sp.2 := by
      rw [show (sp.2 : ℤ) + 1 - (a.2 : ℤ) = (sp.2 : ℤ) - ((a.2 - 1 : ℕ) : ℤ) by omega,
        sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₂), zpow_natCast, inv_zpow, ← zpow_neg,
        neg_neg, zpow_natCast, mul_comm]
    rw [e1, e2]; ring
  · refine Finset.prod_congr rfl fun c _ => ?_
    have e1 : (p₁⁻¹) ^ ((sp.1 : ℤ) - (c.1 : ℤ)) = p₁ ^ c.1 * (p₁⁻¹) ^ sp.1 := by
      rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₁), zpow_natCast, inv_zpow, ← zpow_neg,
        neg_neg, zpow_natCast, mul_comm]
    have e2 : (p₂⁻¹) ^ ((sp.2 : ℤ) - (c.2 : ℤ)) = p₂ ^ c.2 * (p₂⁻¹) ^ sp.2 := by
      rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hp₂), zpow_natCast, inv_zpow, ← zpow_neg,
        neg_neg, zpow_natCast, mul_comm]
    rw [e1, e2]; ring

private lemma flagGen_eq_flagC {p₁ p₂ : ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    ∀ (ls : List ℕ) (lam : List ℕ), flagGen p₁⁻¹ p₂⁻¹ lam ls = flagC p₁ p₂ lam ls
  | [], _ => rfl
  | l :: ls, lam => by
    simp only [flagGen, flagC]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [flagGen_eq_flagC hp₁ hp₂ ls μ]
    congr 1
    exact Finset.prod_congr rfl fun s _ => psiGen_eq_psiC hp₁ hp₂ μ s

private lemma flagGen_mixedLoc :
    ∀ (ks : List ℕ) {lam : List ℕ}, IsPartition lam → MixedLoc (flagGen varQ varT lam ks)
  | [], _, _ => mixedLoc_one
  | l :: ls, lam, hlam => by
    simp only [flagGen]
    refine mixedLoc_sum _ _ fun μ hμf => ?_
    obtain ⟨hμp, _⟩ := (mem_subPartitions_iff hlam μ).mp (Finset.mem_filter.mp hμf).1
    have hsk : MixedLoc (∏ s ∈ boxes lam \ boxes μ, psiGen varQ varT μ s) :=
      skewProd_mixedLoc hμp hlam
    exact mixedLoc_mul hsk (flagGen_mixedLoc ls hμp)

/-- Evaluation compatibility predicate between `RatFuncQT` and `ℂ` at `(z₁, z₂)` -/
private def GoodEval (z₁ z₂ : ℂ) (x : RatFuncQT) (y : ℂ) : Prop :=
  ∃ P Q : PolyQT, evalC Q z₁ z₂ ≠ 0 ∧ x * toRat Q = toRat P ∧ y * evalC Q z₁ z₂ = evalC P z₁ z₂

private lemma goodEval_one (z₁ z₂ : ℂ) : GoodEval z₁ z₂ 1 1 :=
  ⟨1, 1, by simp [evalC_one], by simp [toRat], by simp [evalC_one]⟩

private lemma goodEval_mul' {z₁ z₂ : ℂ} {x₁ x₂ : RatFuncQT} {y₁ y₂ : ℂ}
    (h1 : GoodEval z₁ z₂ x₁ y₁) (h2 : GoodEval z₁ z₂ x₂ y₂) :
    GoodEval z₁ z₂ (x₁ * x₂) (y₁ * y₂) := by
  obtain ⟨P₁, Q₁, hQ₁, hx₁, hy₁⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, hx₂, hy₂⟩ := h2
  refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [evalC_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_, ?_⟩
  · simp only [toRat, map_mul] at hx₁ hx₂ ⊢; rw [mul_mul_mul_comm, hx₁, hx₂]
  · rw [evalC_mul, evalC_mul, mul_mul_mul_comm, hy₁, hy₂]

private lemma goodEval_prod {α : Type*} {z₁ z₂ : ℂ} (S : Finset α)
    (fx : α → RatFuncQT) (fy : α → ℂ) (h : ∀ a ∈ S, GoodEval z₁ z₂ (fx a) (fy a)) :
    GoodEval z₁ z₂ (∏ a ∈ S, fx a) (∏ a ∈ S, fy a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using goodEval_one z₁ z₂
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact goodEval_mul' (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma goodEval_add {z₁ z₂ : ℂ} {x₁ x₂ : RatFuncQT} {y₁ y₂ : ℂ}
    (h1 : GoodEval z₁ z₂ x₁ y₁) (h2 : GoodEval z₁ z₂ x₂ y₂) :
    GoodEval z₁ z₂ (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨P₁, Q₁, hQ₁, hx₁, hy₁⟩ := h1
  obtain ⟨P₂, Q₂, hQ₂, hx₂, hy₂⟩ := h2
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [evalC_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_, ?_⟩
  · change (x₁ + x₂) * (algebraMap PolyQT RatFuncQT) (Q₁ * Q₂) =
        (algebraMap PolyQT RatFuncQT) (P₁ * Q₂ + P₂ * Q₁)
    rw [map_mul, map_add, map_mul, map_mul, add_mul, ← mul_assoc x₁,
      show x₁ * (algebraMap PolyQT RatFuncQT) Q₁ = (algebraMap PolyQT RatFuncQT) P₁ from hx₁,
      ← mul_assoc x₂, mul_right_comm x₂,
      show x₂ * (algebraMap PolyQT RatFuncQT) Q₂ = (algebraMap PolyQT RatFuncQT) P₂ from hx₂]
  · rw [evalC_add, evalC_mul, evalC_mul, evalC_mul, add_mul, ← mul_assoc y₁, hy₁,
      ← mul_assoc y₂, mul_right_comm y₂, hy₂]

private lemma goodEval_sum {α : Type*} {z₁ z₂ : ℂ} (S : Finset α)
    (fx : α → RatFuncQT) (fy : α → ℂ) (h : ∀ a ∈ S, GoodEval z₁ z₂ (fx a) (fy a)) :
    GoodEval z₁ z₂ (∑ a ∈ S, fx a) (∑ a ∈ S, fy a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp [evalC_one], by simp [toRat], by simp [evalC_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact goodEval_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma goodEval_one_sub {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (a b : ℤ) :
    GoodEval z₁ z₂ (1 - varQ ^ a * varT ^ b) (1 - z₁ ^ a * z₂ ^ b) := by
  set ap := a.toNat; set am := (-a).toNat
  set bp := b.toNat; set bm := (-b).toNat
  have ha : a = (ap : ℤ) - (am : ℤ) := by omega
  have hb : b = (bp : ℤ) - (bm : ℤ) := by omega
  set Q : PolyQT := pQ ^ am * pT ^ bm
  set P : PolyQT := Q - pQ ^ ap * pT ^ bp
  have hevQ : evalC Q z₁ z₂ = z₁ ^ am * z₂ ^ bm := by simp [Q, evalC, pQ, pT]
  have hevP : evalC P z₁ z₂ = z₁ ^ am * z₂ ^ bm - z₁ ^ ap * z₂ ^ bp := by
    rw [evalC_sub, hevQ]; simp [evalC, pQ, pT]
  refine ⟨P, Q, by rw [hevQ]; exact mul_ne_zero (pow_ne_zero _ hz₁) (pow_ne_zero _ hz₂), ?_, ?_⟩
  · have hQ : toRat Q = varQ ^ am * varT ^ bm := by
      change (algebraMap PolyQT RatFuncQT) (pQ ^ am * pT ^ bm) = _
      rw [map_mul, map_pow, map_pow]; rfl
    have hP : toRat P = varQ ^ am * varT ^ bm - varQ ^ ap * varT ^ bp := by
      change (algebraMap PolyQT RatFuncQT) (Q - pQ ^ ap * pT ^ bp) = _
      dsimp only [Q]; rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]; rfl
    rw [hQ, hP, sub_mul, one_mul, ha, hb, zpow_sub₀ varQ_ne_zero, zpow_sub₀ varT_ne_zero,
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, div_mul_div_comm,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ varQ_ne_zero) (pow_ne_zero _ varT_ne_zero))]
  · rw [hevQ, hevP, sub_mul, one_mul, ha, hb, zpow_sub₀ hz₁, zpow_sub₀ hz₂,
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, div_mul_div_comm,
      div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hz₁) (pow_ne_zero _ hz₂))]

private lemma goodEval_inv_one_sub {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) {a b : ℤ}
    (hne : 1 - z₁ ^ a * z₂ ^ b ≠ 0) (hab : (a, b) ≠ (0, 0)) :
    GoodEval z₁ z₂ (1 - varQ ^ a * varT ^ b)⁻¹ (1 - z₁ ^ a * z₂ ^ b)⁻¹ := by
  obtain ⟨P, Q, hQ, hx, hy⟩ := goodEval_one_sub hz₁ hz₂ a b
  have hP : evalC P z₁ z₂ ≠ 0 := by rw [← hy]; exact mul_ne_zero hne hQ
  have hx_ne : 1 - varQ ^ a * varT ^ b ≠ 0 := lMon_ne_one hab
  refine ⟨Q, P, hP, ?_, ?_⟩
  · rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul]
  · rw [← hy, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma goodEval_flagGen {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hgen : ∀ a b : ℤ, (a, b) ≠ (0, 0) → 1 - z₁ ^ a * z₂ ^ b ≠ 0) :
    ∀ (ks : List ℕ) {lam : List ℕ}, IsPartition lam →
      GoodEval z₁ z₂ (flagGen varQ varT lam ks) (flagGen z₁ z₂ lam ks)
  | [], _, _ => goodEval_one z₁ z₂
  | l :: ls, lam, hlam => by
    refine goodEval_sum _ _ _ fun μ hμf => ?_
    obtain ⟨hμp, _⟩ := (mem_subPartitions_iff hlam μ).mp (Finset.mem_filter.mp hμf).1
    refine goodEval_mul' (goodEval_prod _ _ _ fun sp hsp => ?_)
      (goodEval_flagGen hz₁ hz₂ hgen ls hμp)
    have hsp_not : sp ∉ boxes μ := (Finset.mem_sdiff.mp hsp).2
    simp only [psiGen, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    refine goodEval_mul'
      (goodEval_prod _ _ _ fun a _ => goodEval_one_sub hz₁ hz₂ _ _)
      (goodEval_prod _ _ _ fun c hc => ?_)
    have hab : ((sp.1 : ℤ) - (c.1 : ℤ), (sp.2 : ℤ) - (c.2 : ℤ)) ≠ (0, 0) := fun heq => by
      have hsc : sp = c := Prod.ext (by have := (Prod.mk.inj heq).1; omega)
        (by have := (Prod.mk.inj heq).2; omega)
      exact hsp_not (hsc ▸ ((mem_remCorners_iff hμp c).mp hc).1)
    exact goodEval_inv_one_sub hz₁ hz₂ (hgen _ _ hab) hab

private lemma goodEval_apply {z₁ z₂ : ℂ} {x : RatFuncQT} {y : ℂ} (hg : GoodEval z₁ z₂ x y)
    {A D : PolyQT} (heq : x * toRat D = toRat A) :
    y * evalC D z₁ z₂ = evalC A z₁ z₂ := by
  obtain ⟨P, Q, hQ, hx, hy⟩ := hg
  have hPD : toRat (P * D) = toRat (A * Q) := by
    simp only [toRat, map_mul] at hx heq ⊢; rw [← hx, ← heq]; ring
  have hpoly : P * D = A * Q := IsFractionRing.injective PolyQT RatFuncQT hPD
  have hev := congr_arg (fun R => evalC R z₁ z₂) hpoly
  rw [evalC_mul, evalC_mul, ← hy] at hev
  exact mul_left_cancel₀ hQ (by linear_combination hev)

/-- Step 4: UFD mixed-pole elimination. For every `ks : List ℕ` and partition `μ₀`,
`flagGen varQ varT μ₀ ks` has NO mixed poles — only at most a monomial denominator `q^{e₁} t^{e₂}`. -/
private lemma exists_injMod_perturb {z₁ z₂ : ℂ} (hz₁ : 1 < ‖z₁‖) (hz₂ : 1 < ‖z₂‖)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η ∈ Set.Ioo (0 : ℝ) η₀, InjMod (((Real.exp η : ℂ) * z₁)⁻¹) (z₂⁻¹) := by
  set bad : Set ℝ := Set.range fun ab : ℤ × ℤ =>
    if ab.1 = 0 then (0 : ℝ)
    else -(((ab.1 : ℝ) * Real.log ‖z₁‖ + (ab.2 : ℝ) * Real.log ‖z₂‖) / (ab.1 : ℝ))
  have hbad_cnt : bad.Countable := Set.countable_range _
  have hunc : ¬ (Set.Ioo (0 : ℝ) η₀).Countable := by
    intro hcnt
    let g : ℝ → ℝ := fun x => η₀ / 2 + (η₀ / 2) * (x / (1 + |x|))
    have hg_mem : ∀ x : ℝ, g x ∈ Set.Ioo 0 η₀ := fun x => by
      have hden : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have hlt1 : |x / (1 + |x|)| < 1 := by
        rw [abs_div, abs_of_pos hden, div_lt_one hden]; linarith
      obtain ⟨hl, hr⟩ := abs_lt.mp hlt1
      exact ⟨by dsimp [g]; nlinarith, by dsimp [g]; nlinarith⟩
    have hg_inj : Function.Injective g := fun x y hxy => by
      have h1 : x / (1 + |x|) = y / (1 + |y|) :=
        mul_left_cancel₀ (by linarith : η₀ / 2 ≠ 0) (add_left_cancel hxy)
      have hx_pos : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have hy_pos : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have hcross : x * (1 + |y|) = y * (1 + |x|) := by
        rwa [div_eq_div_iff (ne_of_gt hx_pos) (ne_of_gt hy_pos)] at h1
      by_cases hx : 0 ≤ x
      · have hy : 0 ≤ y := by
          have : 0 ≤ y / (1 + |y|) := h1 ▸ div_nonneg hx (le_of_lt hx_pos)
          by_contra hny; linarith [div_neg_of_neg_of_pos (lt_of_not_ge hny) hy_pos]
        rw [abs_of_nonneg hx, abs_of_nonneg hy] at hcross; linarith
      · have hy : y < 0 := by
          have : x / (1 + |x|) < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hx) hx_pos
          by_contra hny; linarith [div_nonneg (le_of_not_gt hny) (le_of_lt hy_pos)]
        rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg hy] at hcross; linarith
    exact Cardinal.not_countable_real ((hcnt.preimage hg_inj).mono fun x _ => hg_mem x)
  have hne : (Set.Ioo (0 : ℝ) η₀ \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hunc (hbad_cnt.mono hemp)
  obtain ⟨η, ⟨hη_pos, hη_lt⟩, hnot⟩ := hne
  refine ⟨η, ⟨hη_pos, hη_lt⟩, ?_⟩
  have h1gt : 1 < ‖(Real.exp η : ℂ) * z₁‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg η)]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ < Real.exp η * ‖z₁‖ :=
          mul_lt_mul (Real.one_lt_exp_iff.mpr hη_pos) (le_of_lt hz₁) zero_lt_one (Real.exp_nonneg η)
  refine ⟨by rw [norm_inv]; positivity,
    by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1gt,
    by rw [norm_inv]; positivity,
    by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz₂, ?_⟩
  intro a b hab heq
  have hlog := congr_arg Real.log heq
  have hr1 : 0 < ‖(Real.exp η : ℂ) * z₁‖ := by linarith
  have hr2 : 0 < ‖z₂‖ := by linarith
  rw [Real.log_one, norm_inv, norm_inv, inv_zpow, inv_zpow,
    Real.log_mul (inv_ne_zero (ne_of_gt (zpow_pos hr1 a)))
      (inv_ne_zero (ne_of_gt (zpow_pos hr2 b))),
    Real.log_inv, Real.log_inv, Real.log_zpow, Real.log_zpow,
    norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg η),
    Real.log_mul (ne_of_gt (Real.exp_pos η)) (ne_of_gt (by linarith))] at hlog
  rw [Real.log_exp] at hlog
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := fun hb => hab (Prod.ext ha0 hb)
    subst ha0; simp only [Int.cast_zero, zero_mul, neg_zero, zero_add, neg_eq_zero,
      mul_eq_zero, Int.cast_eq_zero, hb0, false_or] at hlog
    exact ne_of_gt (Real.log_pos hz₂) hlog
  · apply hnot
    refine ⟨(a, b), ?_⟩
    simp only [ha0, ↓reduceIte]
    have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    have hlin : (a : ℝ) * η = -((a : ℝ) * Real.log ‖z₁‖ + (b : ℝ) * Real.log ‖z₂‖) := by linarith
    rw [neg_eq_iff_eq_neg, div_eq_iff haR]; linarith

private lemma norm_evalC_le (P : PolyQT) {z₁ z₂ : ℂ} {M : ℝ}
    (hz₁ : ‖z₁‖ ≤ M) (hz₂ : ‖z₂‖ ≤ M) :
    ‖evalC P z₁ z₂‖ ≤ ∑ d ∈ P.support, |((P.coeff d : ℤ) : ℝ)| * M ^ (d 0 + d 1) := by
  rw [evalC_eq_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, mul_assoc]
  have hc : ‖((P.coeff d : ℤ) : ℂ)‖ = |((P.coeff d : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁ _)
      (pow_le_pow_left₀ (norm_nonneg _) hz₂ _) (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (le_trans (norm_nonneg _) hz₁) _))
    (abs_nonneg _)

private lemma continuous_evalC_left (P : PolyQT) (z₂ : ℂ) :
    Continuous (fun z₁ : ℂ => evalC P z₁ z₂) := by
  have heq : (fun z₁ : ℂ => evalC P z₁ z₂) = fun z₁ =>
      ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) * z₁ ^ d 0 * z₂ ^ d 1 :=
    funext fun z₁ => evalC_eq_sum P z₁ z₂
  rw [heq]
  exact continuous_finsetSum _ fun d _ =>
    (continuous_const.mul (continuous_pow (d 0))).mul continuous_const

private lemma flagGen_laurent :
    ∀ (M : ℕ) (ks : List ℕ), ks.sum = M → ∀ {μ₀ : List ℕ}, IsPartition μ₀ →
      ∃ (P : PolyQT) (e₁ e₂ : ℕ),
        flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂) = toRat P := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro ks hksM μ₀ hμ₀
    obtain ⟨A₀, e₁, e₂, S, hS, hEq₀⟩ := flagGen_mixedLoc ks hμ₀
    set B₀ : PolyQT := (S.map fun p => pQ ^ p.1 - pT ^ p.2).prod
    have hB₀_ne : B₀ ≠ 0 := by
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.mp h0
      obtain ⟨hp1, _⟩ := hS p hp
      have hev := congr_arg (fun R => evalC R 2 1) hp0
      rw [show evalC (pQ ^ p.1 - pT ^ p.2) 2 1 = (2 : ℂ) ^ p.1 - 1 by simp [evalC, pQ, pT],
        evalC_zero] at hev
      have hgt : (1 : ℝ) < (2 : ℝ) ^ p.1 := one_lt_pow₀ (by norm_num) (by omega)
      have hr : (2 : ℝ) ^ p.1 = 1 := by exact_mod_cast sub_eq_zero.mp hev
      linarith
    -- Cancel all factors of `B ∣ B₀` by strong induction on `(normalizedFactors B).card`.
    have hcancel : ∀ (B : PolyQT), B ∣ B₀ → ∀ (A : PolyQT),
        flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂ * B) = toRat A →
        ∃ P : PolyQT, flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂) = toRat P := by
      intro B
      induction B using WfDvdMonoid.induction_on_irreducible with
      | zero => intro h0; exact False.elim (hB₀_ne (zero_dvd_iff.mp h0))
      | unit B hU =>
        intro _ A hAB
        obtain ⟨u, rfl⟩ := hU
        refine ⟨A * (↑u⁻¹ : PolyQT), ?_⟩
        have hu : (u : PolyQT) * (↑u⁻¹ : PolyQT) = 1 := Units.mul_inv u
        have hmul1 : toRat (pQ ^ e₁ * pT ^ e₂ * (u : PolyQT)) * toRat (↑u⁻¹ : PolyQT) =
            toRat (pQ ^ e₁ * pT ^ e₂) := by
          change (algebraMap PolyQT RatFuncQT) _ * (algebraMap PolyQT RatFuncQT) _ =
            (algebraMap PolyQT RatFuncQT) _
          rw [← map_mul, mul_assoc (pQ ^ e₁ * pT ^ e₂), hu, mul_one]
        calc flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂)
            = flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂ * (u : PolyQT)) *
                toRat (↑u⁻¹ : PolyQT) := by rw [mul_assoc, hmul1]
          _ = toRat (A * (↑u⁻¹ : PolyQT)) := by rw [hAB]; simp [toRat, map_mul]
      | mul B' pr hB'_ne hpr_irr ihB =>
        intro hBdvd A hAB
        have _ := hB'_ne
        have hpr_ne : pr ≠ 0 := hpr_irr.ne_zero
        by_cases hprA : pr ∣ A
        · obtain ⟨A', rfl⟩ := hprA
          refine ihB (dvd_of_mul_left_dvd hBdvd) A' ?_
          refine mul_right_cancel₀ (toRat_ne_zero hpr_ne) ?_
          have hmr : toRat (pQ ^ e₁ * pT ^ e₂ * B') * toRat pr =
              toRat (pQ ^ e₁ * pT ^ e₂ * (pr * B')) := by
            change (algebraMap PolyQT RatFuncQT) _ * (algebraMap PolyQT RatFuncQT) _ =
              (algebraMap PolyQT RatFuncQT) _
            rw [← map_mul]; congr 1; ring
          calc flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂ * B') * toRat pr
              = flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂ * (pr * B')) := by
                rw [mul_assoc, hmr]
            _ = toRat (pr * A') := hAB
            _ = toRat A' * toRat pr := by simp only [toRat, map_mul, mul_comm]
        · -- Contradiction. Evaluate near a generic curve zero `(z₁, z₂)` of `pr` with `‖z₁‖, ‖z₂‖ > 1`.
          exfalso
          have hpr_prime : Prime pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpr_irr
          have hpr_B₀ : pr ∣ B₀ := dvd_of_mul_right_dvd hBdvd
          have hex_f : ∀ L : List PolyQT, pr ∣ L.prod → ∃ f ∈ L, pr ∣ f := by
            intro L; induction L with
            | nil => intro hd; exact False.elim (hpr_prime.not_isUnit (isUnit_of_dvd_one hd))
            | cons x xs ihL =>
              intro hd; rw [List.prod_cons] at hd
              rcases hpr_prime.dvd_or_dvd hd with h1 | h2
              · exact ⟨x, List.mem_cons_self, h1⟩
              · obtain ⟨f, hf, hdf⟩ := ihL h2; exact ⟨f, List.mem_cons_of_mem x hf, hdf⟩
          obtain ⟨f, hf_mem, hpr_f⟩ := hex_f _ hpr_B₀
          obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hf_mem
          obtain ⟨hp1, hp2⟩ := hS p hpS
          obtain ⟨z₁, z₂, hz₁, hz₂, hpr0, hAne⟩ :=
            exists_curve_point_of_irred_dvd hp1 hp2 hpr_irr hpr_f hprA
          have hB0 : evalC (pr * B') z₁ z₂ = 0 := by rw [evalC_mul, hpr0, zero_mul]
          -- Compact polyannulus `δ ≤ ‖p₁‖, ‖p₂‖ ≤ 1 - δ` around `(z₁⁻¹, z₂⁻¹)`
          have hz₁_inv_pos : 0 < ‖z₁‖⁻¹ := inv_pos.mpr (by linarith)
          have hz₁_inv_lt : ‖z₁‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz₁
          have hz₂_inv_pos : 0 < ‖z₂‖⁻¹ := inv_pos.mpr (by linarith)
          have hz₂_inv_lt : ‖z₂‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz₂
          set δ : ℝ := min (1 / 4)
            (min (min (‖z₁‖⁻¹ / 2) ((1 - ‖z₁‖⁻¹) / 2))
                 (min (‖z₂‖⁻¹ / 2) ((1 - ‖z₂‖⁻¹) / 2)))
          have hδ : 0 < δ := by
            refine lt_min (by norm_num) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;> linarith
          have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have hδ_le1 : δ ≤ 1 := by linarith
          have hd1_lo : 2 * δ ≤ ‖z₁‖⁻¹ := by
            have : δ ≤ ‖z₁‖⁻¹ / 2 := le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (min_le_left _ _)); linarith
          have hd1_hi : ‖z₁‖⁻¹ ≤ 1 - 2 * δ := by
            have : δ ≤ (1 - ‖z₁‖⁻¹) / 2 := le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (min_le_right _ _)); linarith
          have hd2_lo : δ ≤ ‖z₂⁻¹‖ := by
            rw [norm_inv]
            have : δ ≤ ‖z₂‖⁻¹ / 2 := le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
          have hd2_hi : ‖z₂⁻¹‖ ≤ 1 - δ := by
            rw [norm_inv]
            have : δ ≤ (1 - ‖z₂‖⁻¹) / 2 := le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
          -- Outer IH gives a uniform bound on `‖flagC p₁ p₂ μ₀ ls‖` for every `ls ∈ (subLists ks).erase ks`.
          set others := (subLists ks).erase ks
          have hoth_bd : ∀ ls ∈ others, ∃ C : ℝ, 0 ≤ C ∧
              ∀ p₁ p₂ : ℂ, InjMod p₁ p₂ → δ ≤ ‖p₁‖ → ‖p₁‖ ≤ 1 - δ →
                δ ≤ ‖p₂‖ → ‖p₂‖ ≤ 1 - δ → ‖flagC p₁ p₂ μ₀ ls‖ ≤ C := by
            intro ls hls
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hls
            have hlt : ls.sum < M := hksM ▸ subLists_sum_lt hmem hne
            obtain ⟨Pls, f₁, f₂, hPls⟩ := ih ls.sum hlt ls rfl hμ₀
            refine ⟨∑ d ∈ Pls.support, |((Pls.coeff d : ℤ) : ℝ)| * (δ⁻¹) ^ (d 0 + d 1),
              Finset.sum_nonneg fun _ _ => by positivity,
              fun p₁ p₂ hp hp1lo _ hp2lo _ => ?_⟩
            obtain ⟨hp₁_ne, hp₂_ne⟩ := injMod_p_ne hp
            have hev := goodEval_apply
              (goodEval_flagGen (inv_ne_zero hp₁_ne) (inv_ne_zero hp₂_ne)
                (fun a b hab => injMod_gen hp a b hab) ls hμ₀) hPls
            rw [flagGen_eq_flagC hp₁_ne hp₂_ne] at hev
            have hmon : 1 ≤ ‖evalC (pQ ^ f₁ * pT ^ f₂) p₁⁻¹ p₂⁻¹‖ := by
              rw [show evalC (pQ ^ f₁ * pT ^ f₂) p₁⁻¹ p₂⁻¹ = (p₁⁻¹) ^ f₁ * (p₂⁻¹) ^ f₂ by
                simp [evalC, pQ, pT], norm_mul, norm_pow, norm_pow, norm_inv, norm_inv]
              exact one_le_mul_of_one_le_of_one_le
                (one_le_pow₀ (le_of_lt (one_lt_inv_iff₀.mpr ⟨hp.1, hp.2.1⟩)))
                (one_le_pow₀ (le_of_lt (one_lt_inv_iff₀.mpr ⟨hp.2.2.1, hp.2.2.2.1⟩)))
            have hle_ev : ‖flagC p₁ p₂ μ₀ ls‖ ≤ ‖evalC Pls p₁⁻¹ p₂⁻¹‖ := by
              have := congr_arg norm hev
              rw [norm_mul] at this
              calc ‖flagC p₁ p₂ μ₀ ls‖ = ‖flagC p₁ p₂ μ₀ ls‖ * 1 := (mul_one _).symm
                _ ≤ ‖flagC p₁ p₂ μ₀ ls‖ * ‖evalC (pQ ^ f₁ * pT ^ f₂) p₁⁻¹ p₂⁻¹‖ :=
                    mul_le_mul_of_nonneg_left hmon (norm_nonneg _)
                _ = ‖evalC Pls p₁⁻¹ p₂⁻¹‖ := this
            exact le_trans hle_ev (norm_evalC_le Pls
              (by rw [norm_inv]; exact inv_anti₀ hδ hp1lo)
              (by rw [norm_inv]; exact inv_anti₀ hδ hp2lo))
          choose C_ls hC_nn hC_bd using fun ls : others => hoth_bd ls.1 ls.2
          -- Fix `R := max 2 (2 * (δ⁻¹) ^ (2 * μ₀.sum))` and deduce uniform bound `Kmax` on `‖flagC μ₀ ks‖`.
          set R : ℝ := max 2 (2 * (δ⁻¹) ^ (2 * μ₀.sum))
          have hR_gt : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have hR_big : 2 * (δ⁻¹) ^ (2 * μ₀.sum) ≤ R := le_max_right _ _
          set Vmax : ℝ := (4 / δ ^ 2) ^ (ks.sum * ks.sum) * (2 / δ ^ 2) ^ ks.sum
          set Smax : ℝ := mJBound δ R (addCorners μ₀).card ks.reverse 0 +
            ∑ ls : others, Vmax * C_ls ls
          set Kmax : ℝ := Smax / (δ ^ 2 / 2) ^ ks.sum + 1
          have hKmax_pos : 0 < Kmax := by
            have h1 := mJBound_nonneg hδ (by linarith : 0 < R) (addCorners μ₀).card ks.reverse 0
            have h2 : 0 ≤ ∑ ls : others, Vmax * C_ls ls :=
              Finset.sum_nonneg fun ls _ => mul_nonneg (by positivity) (hC_nn ls)
            have hS : 0 ≤ Smax := add_nonneg h1 h2
            positivity
          have hflag_bd : ∀ p₁ p₂ : ℂ, InjMod p₁ p₂ → δ ≤ ‖p₁‖ → ‖p₁‖ ≤ 1 - δ →
              δ ≤ ‖p₂‖ → ‖p₂‖ ≤ 1 - δ → ‖flagC p₁ p₂ μ₀ ks‖ ≤ Kmax := by
            intro p₁ p₂ hp hp1lo hp1hi hp2lo hp2hi
            have hbox_lt : ∀ s ∈ boxes μ₀, ‖zBox p₁ p₂ s‖ < R := fun s hs => by
              have hcs : s.1 + s.2 ≤ 2 * μ₀.sum := box_coord_sum_le hμ₀ hs
              have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ_le1
              rw [zBox, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv]
              calc (‖p₁‖⁻¹) ^ s.1 * (‖p₂‖⁻¹) ^ s.2
                  ≤ (δ⁻¹) ^ s.1 * (δ⁻¹) ^ s.2 :=
                    mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ hp1lo) _)
                      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ hp2lo) _)
                      (by positivity) (by positivity)
                _ = (δ⁻¹) ^ (s.1 + s.2) := (pow_add _ _ _).symm
                _ ≤ (δ⁻¹) ^ (2 * μ₀.sum) := pow_le_pow_right₀ hd1 hcs
                _ < 2 * (δ⁻¹) ^ (2 * μ₀.sum) := by
                    have : 0 < (δ⁻¹) ^ (2 * μ₀.sum) := by positivity
                    linarith
                _ ≤ R := hR_big
            have hmJ := mJ_eq_flagC hp hR_gt ks hμ₀ hbox_lt
            rw [← Finset.add_sum_erase _ _ (subLists_self ks), vacProd_self, one_mul] at hmJ
            have hlead : cFac p₁ p₂ ^ ks.sum * flagC p₁ p₂ μ₀ ks =
                mJ p₁ p₂ R μ₀ ks.reverse [] -
                ∑ ls ∈ others, vacProd p₁ p₂ ks ls * cFac p₁ p₂ ^ ls.sum * flagC p₁ p₂ μ₀ ls :=
              eq_sub_of_add_eq hmJ.symm
            have hcF_hi : ‖cFac p₁ p₂‖ ≤ 2 / δ ^ 2 := by
              have h2d : 1 ≤ 2 / δ ^ 2 := by rw [one_le_div (pow_pos hδ 2)]; nlinarith
              unfold cFac; rw [norm_div, norm_mul]
              have hn1 : ‖1 - p₁‖ ≤ 2 := by
                have := norm_sub_le (1 : ℂ) p₁; rw [norm_one] at this; linarith
              have hn2 : ‖1 - p₂‖ ≤ 2 := by
                have := norm_sub_le (1 : ℂ) p₂; rw [norm_one] at this; linarith
              have hd12 : δ ≤ ‖1 - p₁ * p₂‖ := by
                have := norm_sub_norm_le (1 : ℂ) (p₁ * p₂); rw [norm_one, norm_mul] at this
                have hm : ‖p₁‖ * ‖p₂‖ ≤ 1 - δ := by nlinarith [norm_nonneg p₁, norm_nonneg p₂]
                linarith
              -- Note `4 / δ ≤ 2 / δ ^ 2` since `δ ≤ 1 / 4`.
              have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
              calc ‖1 - p₁‖ * ‖1 - p₂‖ / ‖1 - p₁ * p₂‖
                  ≤ 4 / δ := div_le_div₀ (by norm_num) (by nlinarith [norm_nonneg (1 - p₂)])
                      hδ hd12
                _ ≤ 2 / δ ^ 2 := by
                    rw [div_le_div_iff₀ hδ (pow_pos hδ 2)]; nlinarith
            have hsum_le : ‖∑ ls ∈ others,
                vacProd p₁ p₂ ks ls * cFac p₁ p₂ ^ ls.sum * flagC p₁ p₂ μ₀ ls‖ ≤
                ∑ ls : others, Vmax * C_ls ls := by
              refine le_trans (norm_sum_le _ _) ?_
              rw [← Finset.sum_attach others]
              refine Finset.sum_le_sum fun ls _ => ?_
              rw [norm_mul, norm_mul, norm_pow]
              have hls_le : ls.1.sum ≤ ks.sum :=
                le_of_lt (subLists_sum_lt (Finset.mem_erase.mp ls.2).2
                  (Finset.mem_erase.mp ls.2).1)
              have h2d : 1 ≤ 2 / δ ^ 2 := by rw [one_le_div (pow_pos hδ 2)]; nlinarith
              have hcf_pow : ‖cFac p₁ p₂‖ ^ ls.1.sum ≤ (2 / δ ^ 2) ^ ks.sum :=
                le_trans (pow_le_pow_left₀ (norm_nonneg _) hcF_hi _)
                  (pow_le_pow_right₀ h2d hls_le)
              exact mul_le_mul
                (mul_le_mul (norm_vacProd_le hδ hδ_lt hp1hi hp2hi ks ls.1) hcf_pow
                  (by positivity) (by positivity))
                (hC_bd ls p₁ p₂ hp hp1lo hp1hi hp2lo hp2hi) (norm_nonneg _) (by positivity)
            have hlead_le : ‖cFac p₁ p₂‖ ^ ks.sum * ‖flagC p₁ p₂ μ₀ ks‖ ≤ Smax := by
              rw [← norm_pow, ← norm_mul, hlead]
              refine le_trans (norm_sub_le _ _) (add_le_add ?_ hsum_le)
              simpa using norm_mJ_le hδ hδ_lt hp1lo hp1hi hp2lo hp2hi hμ₀ hR_gt hR_big
                ks.reverse [] (by simp)
            have hc_lo : (δ ^ 2 / 2) ^ ks.sum ≤ ‖cFac p₁ p₂‖ ^ ks.sum :=
              pow_le_pow_left₀ (by positivity) (norm_cFac_ge hδ hp1hi hp2hi) _
            have hc_pos : 0 < (δ ^ 2 / 2) ^ ks.sum := by positivity
            have hdiv : ‖flagC p₁ p₂ μ₀ ks‖ ≤ Smax / (δ ^ 2 / 2) ^ ks.sum := by
              rw [le_div_iff₀ hc_pos, mul_comm]
              exact le_trans (mul_le_mul_of_nonneg_right hc_lo (norm_nonneg _)) hlead_le
            linarith
          -- Perturb `z₁' = Real.exp η * z₁` with tiny generic `η > 0` for contradiction.
          have hA_pos : 0 < ‖evalC A z₁ z₂‖ := norm_pos_iff.mpr hAne
          set Mfac : ℝ := Kmax * ((2 * ‖z₁‖) ^ e₁ * ‖z₂‖ ^ e₂)
          have hMfac_pos : 0 < Mfac := by positivity
          have hc_curve : Continuous (fun η : ℝ => (Real.exp η : ℂ) * z₁) :=
            (Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const
          have hcA : ContinuousAt (fun η : ℝ => ‖evalC A ((Real.exp η : ℂ) * z₁) z₂‖) 0 :=
            (continuous_norm.comp ((continuous_evalC_left A z₂).comp hc_curve)).continuousAt
          have hcB : ContinuousAt (fun η : ℝ => ‖evalC (pr * B') ((Real.exp η : ℂ) * z₁) z₂‖) 0 :=
            (continuous_norm.comp ((continuous_evalC_left (pr * B') z₂).comp hc_curve)).continuousAt
          obtain ⟨η₁, hη₁, hA_near⟩ :=
            Metric.continuousAt_iff.mp hcA (‖evalC A z₁ z₂‖ / 2) (half_pos hA_pos)
          obtain ⟨η₂, hη₂, hB_near⟩ :=
            Metric.continuousAt_iff.mp hcB (‖evalC A z₁ z₂‖ / (4 * Mfac))
              (div_pos hA_pos (by positivity))
          set η₀ : ℝ := min (Real.log 2) (min η₁ η₂)
          have hη₀ : 0 < η₀ := lt_min (Real.log_pos (by norm_num)) (lt_min hη₁ hη₂)
          obtain ⟨η, ⟨hη_pos, hη_lt⟩, hinj⟩ := exists_injMod_perturb hz₁ hz₂ hη₀
          set z₁' : ℂ := (Real.exp η : ℂ) * z₁
          have hexp_lt2 : Real.exp η < 2 := by
            have : η < Real.log 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
            calc Real.exp η < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr this
              _ = 2 := Real.exp_log (by norm_num)
          have hexp_gt1 : 1 < Real.exp η := Real.one_lt_exp_iff.mpr hη_pos
          have hp1_lo : δ ≤ ‖z₁'⁻¹‖ := by
            rw [norm_inv, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg η), mul_inv]
            calc δ = (1 / 2) * (2 * δ) := by ring
              _ ≤ (Real.exp η)⁻¹ * ‖z₁‖⁻¹ :=
                  mul_le_mul (by rw [one_div]; exact inv_anti₀ (Real.exp_pos η) (le_of_lt hexp_lt2))
                    hd1_lo (by positivity) (by positivity)
          have hp1_hi : ‖z₁'⁻¹‖ ≤ 1 - δ := by
            rw [norm_inv, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg η), mul_inv]
            calc (Real.exp η)⁻¹ * ‖z₁‖⁻¹ ≤ 1 * ‖z₁‖⁻¹ :=
                  mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (le_of_lt hexp_gt1))
                    (by positivity)
              _ ≤ 1 - δ := by linarith
          have hF_le : ‖flagC z₁'⁻¹ z₂⁻¹ μ₀ ks‖ ≤ Kmax :=
            hflag_bd z₁'⁻¹ z₂⁻¹ hinj hp1_lo hp1_hi hd2_lo hd2_hi
          obtain ⟨hp1_ne, hp2_ne⟩ := injMod_p_ne hinj
          have hz₁'_ne : z₁' ≠ 0 := fun h0 => hp1_ne (by simp [h0])
          have hz₂_ne : z₂ ≠ 0 := fun h0 => hp2_ne (by simp [h0])
          have hev_eq : flagC z₁'⁻¹ z₂⁻¹ μ₀ ks *
              evalC (pQ ^ e₁ * pT ^ e₂ * (pr * B')) z₁' z₂ = evalC A z₁' z₂ := by
            have hg := goodEval_apply
              (goodEval_flagGen hz₁'_ne hz₂_ne
                (fun a b hab => by simpa only [inv_inv] using injMod_gen hinj a b hab) ks hμ₀)
              hAB
            rwa [← flagGen_eq_flagC hp1_ne hp2_ne, inv_inv, inv_inv]
          have hA_lo : ‖evalC A z₁ z₂‖ / 2 < ‖evalC A z₁' z₂‖ := by
            have hd : dist η 0 < η₁ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
              exact lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_left _ _))
            have hh := hA_near hd
            simp only [Real.exp_zero, Complex.ofReal_one, one_mul, Real.dist_eq] at hh
            linarith [(abs_lt.mp hh).1]
          have hB_hi : ‖evalC (pr * B') z₁' z₂‖ < ‖evalC A z₁ z₂‖ / (4 * Mfac) := by
            have hd : dist η 0 < η₂ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
              exact lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_right _ _))
            have hh := hB_near hd
            simp only [Real.exp_zero, Complex.ofReal_one, one_mul, hB0, norm_zero,
              Real.dist_eq, sub_zero, abs_norm] at hh
            exact hh
          have hA_hi : ‖evalC A z₁' z₂‖ ≤ ‖evalC A z₁ z₂‖ / 4 := by
            rw [← hev_eq, evalC_mul, norm_mul, norm_mul,
              show evalC (pQ ^ e₁ * pT ^ e₂) z₁' z₂ = z₁' ^ e₁ * z₂ ^ e₂ by
                simp [evalC, pQ, pT], norm_mul, norm_pow, norm_pow]
            have hz1_2 : ‖z₁'‖ ≤ 2 * ‖z₁‖ := by
              rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg η)]
              exact mul_le_mul_of_nonneg_right (le_of_lt hexp_lt2) (by linarith)
            have hmon_le : ‖z₁'‖ ^ e₁ * ‖z₂‖ ^ e₂ ≤ (2 * ‖z₁‖) ^ e₁ * ‖z₂‖ ^ e₂ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz1_2 _) (by positivity)
            calc ‖flagC z₁'⁻¹ z₂⁻¹ μ₀ ks‖ * ((‖z₁'‖ ^ e₁ * ‖z₂‖ ^ e₂) * ‖evalC (pr * B') z₁' z₂‖)
                = (‖flagC z₁'⁻¹ z₂⁻¹ μ₀ ks‖ * (‖z₁'‖ ^ e₁ * ‖z₂‖ ^ e₂)) *
                    ‖evalC (pr * B') z₁' z₂‖ := by ring
              _ ≤ Mfac * (‖evalC A z₁ z₂‖ / (4 * Mfac)) :=
                  mul_le_mul (mul_le_mul hF_le hmon_le (by positivity) (le_of_lt hKmax_pos))
                    (le_of_lt hB_hi) (norm_nonneg _) (le_of_lt hMfac_pos)
              _ = ‖evalC A z₁ z₂‖ / 4 := by field_simp [ne_of_gt hMfac_pos]
          linarith
    obtain ⟨P, hP⟩ := hcancel B₀ dvd_rfl A₀ hEq₀
    exact ⟨P, e₁, e₂, hP⟩

/-- Step 5: Eliminate `q^{e₁}` and `t^{e₂}` via the exact corner-degree balance -/
private lemma corner_fst_balance {lam : List ℕ} (hlam : IsPartition lam) {ip : ℕ} (hip : 1 ≤ ip) :
    (∑ a ∈ addCorners lam, (a.1 - 1 - ip)) = ∑ c ∈ remCorners lam, (c.1 - ip) := by
  unfold addCorners remCorners
  have hnot : (part lam 1 + 1, 1) ∉
      (remRows lam).image (fun j => (part lam (j + 1) + 1, j + 1)) := by
    simp only [remRows, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq]
    rintro ⟨j, ⟨⟨hj1, _⟩, _⟩, _, h⟩; omega
  rw [Finset.sum_insert hnot,
    Finset.sum_image fun _ _ _ _ h => Nat.succ.inj (Prod.mk.inj h).2,
    Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
  simp only [Nat.add_sub_cancel]
  -- Extend both sums from `remRows lam` to `Icc 1 lam.length`.
  have hext : (part lam 1 - ip) + (∑ j ∈ Finset.Icc 1 lam.length, (part lam (j + 1) - ip)) =
      ∑ j ∈ Finset.Icc 1 lam.length, (part lam j - ip) := by
    have htel : ∀ n : ℕ,
        (part lam 1 - ip) + (∑ j ∈ Finset.Icc 1 n, (part lam (j + 1) - ip)) =
          (∑ j ∈ Finset.Icc 1 n, (part lam j - ip)) + (part lam (n + 1) - ip) := by
      intro n; induction n with
      | zero => simp
      | succ k ihk =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        omega
    have hfin := htel lam.length
    have hlast : part lam (lam.length + 1) = 0 := part_eq_zero_of_gt (by omega)
    rw [hlast, Nat.zero_sub, add_zero] at hfin
    exact hfin
  have hcomp : ∀ j ∈ Finset.Icc 1 lam.length \ remRows lam,
      part lam (j + 1) = part lam j := fun j hj => by
    obtain ⟨hjI, hjN⟩ := Finset.mem_sdiff.mp hj
    simp only [remRows, Finset.mem_filter] at hjN
    have hge : part lam j ≤ part lam (j + 1) := by by_contra hlt; exact hjN ⟨hjI, by omega⟩
    exact le_antisymm (part_anti hlam (Finset.mem_Icc.mp hjI).1 (by omega)) hge
  have hsub : remRows lam ⊆ Finset.Icc 1 lam.length := Finset.filter_subset _ _
  have hs1 : (∑ j ∈ Finset.Icc 1 lam.length, (part lam (j + 1) - ip)) =
      (∑ j ∈ remRows lam, (part lam (j + 1) - ip)) +
      (∑ j ∈ Finset.Icc 1 lam.length \ remRows lam, (part lam j - ip)) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hcomp j hj]
  have hs2 : (∑ j ∈ Finset.Icc 1 lam.length, (part lam j - ip)) =
      (∑ j ∈ remRows lam, (part lam j - ip)) +
      (∑ j ∈ Finset.Icc 1 lam.length \ remRows lam, (part lam j - ip)) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
  have _ := hip
  omega

private lemma corner_snd_balance (lam : List ℕ) {jp : ℕ} (hjp : 1 ≤ jp) :
    (∑ a ∈ addCorners lam, (a.2 - 1 - jp)) = ∑ c ∈ remCorners lam, (c.2 - jp) := by
  unfold addCorners remCorners
  have hnot : (part lam 1 + 1, 1) ∉
      (remRows lam).image (fun j => (part lam (j + 1) + 1, j + 1)) := by
    simp only [remRows, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq]
    rintro ⟨j, ⟨⟨hj1, _⟩, _⟩, _, h⟩; omega
  rw [Finset.sum_insert hnot,
    Finset.sum_image fun _ _ _ _ h => Nat.succ.inj (Prod.mk.inj h).2,
    Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
  have _ := hjp
  simp

private lemma two_three_gen {m n : ℕ} (hm : 1 ≤ m) {a b : ℤ} (hab : (a, b) ≠ (0, 0)) :
    1 - (((3 : ℂ)⁻¹) ^ (n + 1)) ^ a * ((2 : ℂ) ^ m) ^ b ≠ 0 := by
  intro h0
  have heq : (((3 : ℂ)⁻¹) ^ (n + 1)) ^ a * ((2 : ℂ) ^ m) ^ b = 1 := (sub_eq_zero.mp h0).symm
  rw [inv_pow, inv_zpow, ← zpow_neg, ← zpow_natCast (3 : ℂ), ← zpow_mul,
    ← zpow_natCast (2 : ℂ), ← zpow_mul] at heq
  set A : ℤ := ((n + 1 : ℕ) : ℤ) * (-a)
  set B : ℤ := (m : ℤ) * b
  have hA : A = (A.toNat : ℤ) - ((-A).toNat : ℤ) := by omega
  have hB : B = (B.toNat : ℤ) - ((-B).toNat : ℤ) := by omega
  have h3ne : (3 : ℂ) ≠ 0 := by norm_num
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h3s : (3 : ℂ) ^ A = (3 : ℂ) ^ A.toNat / (3 : ℂ) ^ (-A).toNat := by
    conv_lhs => rw [hA]
    rw [zpow_sub₀ h3ne, zpow_natCast, zpow_natCast]
  have h2s : (2 : ℂ) ^ B = (2 : ℂ) ^ B.toNat / (2 : ℂ) ^ (-B).toNat := by
    conv_lhs => rw [hB]
    rw [zpow_sub₀ h2ne, zpow_natCast, zpow_natCast]
  change (3 : ℂ) ^ A * (2 : ℂ) ^ B = 1 at heq
  rw [h3s, h2s, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ h3ne) (pow_ne_zero _ h2ne))] at heq
  have hnat : 3 ^ A.toNat * 2 ^ B.toNat = 3 ^ (-A).toNat * 2 ^ (-B).toNat := by
    exact_mod_cast heq
  have hcop1 : Nat.Coprime (3 ^ A.toNat) (2 ^ (-B).toNat) :=
    (Nat.Coprime.pow A.toNat (-B).toNat (by norm_num))
  have hcop2 : Nat.Coprime (3 ^ (-A).toNat) (2 ^ B.toNat) :=
    (Nat.Coprime.pow (-A).toNat B.toNat (by norm_num))
  have hd1 : 3 ^ A.toNat ∣ 3 ^ (-A).toNat :=
    hcop1.dvd_of_dvd_mul_right ⟨2 ^ B.toNat, hnat.symm⟩
  have hd2 : 3 ^ (-A).toNat ∣ 3 ^ A.toNat :=
    hcop2.dvd_of_dvd_mul_right ⟨2 ^ (-B).toNat, hnat⟩
  have h3eq : 3 ^ A.toNat = 3 ^ (-A).toNat := Nat.dvd_antisymm hd1 hd2
  have hA0 : A = 0 := by
    have : A.toNat = (-A).toNat := Nat.pow_right_injective (by norm_num) h3eq
    omega
  have h2eq : 2 ^ B.toNat = 2 ^ (-B).toNat :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (h3eq ▸ hnat)
  have hB0 : B = 0 := by
    have : B.toNat = (-B).toNat := Nat.pow_right_injective (by norm_num) h2eq
    omega
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hA0 with h1 | h2
    · exfalso; exact (by omega : (n + 1 : ℕ) ≠ 0) (Int.ofNat.inj h1)
    · exact neg_eq_zero.mp h2
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hB0 with h1 | h2
    · exfalso; exact (by omega : m ≠ 0) (Int.ofNat.inj h1)
    · exact h2
  exact hab (Prod.ext ha0 hb0)

/-- Uniform bound as `q → 0⁺` (`0 < q ≤ 1`) for fixed `t₀ = 2 ^ m` (`m ≥ 1`) on every `psiGen q t₀ lam sp`
(and symmetrically on `psiGen t₀ q lam sp`). -/
private lemma psiGen_small_left_bound {lam : List ℕ} (hlam : IsPartition lam)
    {sp : ℕ × ℕ} (hsp1 : 1 ≤ sp.1) (hsp_not : sp ∉ boxes lam)
    {t₀ : ℝ} (ht₀ : 2 ≤ t₀) :
    ∃ (q₀ C : ℝ), 0 < q₀ ∧ 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
      ‖psiGen (q : ℂ) (t₀ : ℂ) lam sp‖ ≤ C := by
  have ht_pos : 0 < t₀ := by linarith
  have htc : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos)
  -- For any `x : ℕ, y : ℤ`, factor `(q : ℂ) ^ (-((x - sp.1 : ℕ) : ℤ))` out of `1 - q^(sp.1 - x) * t₀^y`.
  have hnum_fac : ∀ (q : ℝ), 0 < q → q ≤ 1 → ∀ (x : ℕ) (y : ℤ),
      ∃ u : ℂ, 1 - (q : ℂ) ^ ((sp.1 : ℤ) - (x : ℤ)) * (t₀ : ℂ) ^ y =
        (q : ℂ) ^ (-((x - sp.1 : ℕ) : ℤ)) * u ∧ ‖u‖ ≤ 1 + t₀ ^ y.natAbs := by
    intro q hq0 hq1 x y
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq0)
    have hty_le : ‖(t₀ : ℂ) ^ y‖ ≤ t₀ ^ y.natAbs := by
      rw [norm_zpow, Complex.norm_of_nonneg (le_of_lt ht_pos)]
      by_cases hy : 0 ≤ y
      · conv_lhs => rw [← Int.natAbs_of_nonneg hy, zpow_natCast]
      · have he : y = -(y.natAbs : ℤ) := by omega
        rw [he, zpow_neg, zpow_natCast]
        exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
          (one_le_pow₀ (by linarith))
    by_cases hle : x ≤ sp.1
    · refine ⟨1 - (q : ℂ) ^ (sp.1 - x) * (t₀ : ℂ) ^ y, ?_, ?_⟩
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, neg_zero, zpow_zero, one_mul,
          show (sp.1 : ℤ) - (x : ℤ) = ((sp.1 - x : ℕ) : ℤ) by omega, zpow_natCast]
      · refine le_trans (norm_sub_le _ _) ?_
        rw [norm_one, norm_mul, norm_pow, Complex.norm_of_nonneg (le_of_lt hq0)]
        have : q ^ (sp.1 - x) * ‖(t₀ : ℂ) ^ y‖ ≤ 1 * t₀ ^ y.natAbs :=
          mul_le_mul (pow_le_one₀ (le_of_lt hq0) hq1) hty_le (norm_nonneg _) zero_le_one
        linarith
    · refine ⟨(q : ℂ) ^ (x - sp.1) - (t₀ : ℂ) ^ y, ?_, ?_⟩
      · rw [mul_sub, ← zpow_natCast (q : ℂ), ← zpow_add₀ hqc, neg_add_cancel, zpow_zero,
          show -((x - sp.1 : ℕ) : ℤ) = (sp.1 : ℤ) - (x : ℤ) by omega]
      · refine le_trans (norm_sub_le _ _) ?_
        rw [norm_pow, Complex.norm_of_nonneg (le_of_lt hq0)]
        have : q ^ (x - sp.1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) hq1
        linarith
  have hden_fac : ∀ c ∈ remCorners lam, ∃ (qc dc : ℝ), 0 < qc ∧ 0 < dc ∧
      ∀ q : ℝ, 0 < q → q ≤ qc →
        ∃ v : ℂ, 1 - (q : ℂ) ^ ((sp.1 : ℤ) - (c.1 : ℤ)) * (t₀ : ℂ) ^ ((sp.2 : ℤ) - (c.2 : ℤ)) =
          (q : ℂ) ^ (-((c.1 - sp.1 : ℕ) : ℤ)) * v ∧ dc ≤ ‖v‖ := by
    intro c hc
    set y : ℤ := (sp.2 : ℤ) - (c.2 : ℤ)
    have hty_pos : 0 < t₀ ^ y := zpow_pos ht_pos y
    have hty_norm : ‖(t₀ : ℂ) ^ y‖ = t₀ ^ y := by
      rw [norm_zpow, Complex.norm_of_nonneg (le_of_lt ht_pos)]
    by_cases hlt : c.1 < sp.1
    · refine ⟨min 1 ((2 * t₀ ^ y)⁻¹), 1 / 2, by positivity, by norm_num, fun q hq0 hqle => ?_⟩
      refine ⟨1 - (q : ℂ) ^ (sp.1 - c.1) * (t₀ : ℂ) ^ y, ?_, ?_⟩
      · rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), Nat.cast_zero, neg_zero, zpow_zero, one_mul,
          show (sp.1 : ℤ) - (c.1 : ℤ) = ((sp.1 - c.1 : ℕ) : ℤ) by omega, zpow_natCast]
      · have hq1 : q ≤ 1 := le_trans hqle (min_le_left _ _)
        have hq2 : q ≤ (2 * t₀ ^ y)⁻¹ := le_trans hqle (min_le_right _ _)
        have hqp : q ^ (sp.1 - c.1) ≤ q := by
          simpa using pow_le_pow_of_le_one (le_of_lt hq0) hq1 (show 1 ≤ sp.1 - c.1 by omega)
        have hprod : q ^ (sp.1 - c.1) * t₀ ^ y ≤ 1 / 2 :=
          calc q ^ (sp.1 - c.1) * t₀ ^ y ≤ (2 * t₀ ^ y)⁻¹ * t₀ ^ y :=
                mul_le_mul_of_nonneg_right (le_trans hqp hq2) (le_of_lt hty_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hty_pos]
        have htri := norm_sub_norm_le (1 : ℂ) ((q : ℂ) ^ (sp.1 - c.1) * (t₀ : ℂ) ^ y)
        rw [norm_one, norm_mul, norm_pow, Complex.norm_of_nonneg (le_of_lt hq0), hty_norm] at htri
        linarith
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
      · have hy0 : y ≠ 0 := fun h0 => hsp_not (by
          have hsc : sp = c := Prod.ext heq (by omega)
          rw [hsc]; exact ((mem_remCorners_iff hlam c).mp hc).1)
        have hne : (1 : ℂ) - (t₀ : ℂ) ^ y ≠ 0 := by
          intro h0
          have hn : t₀ ^ y = 1 := by
            have := congr_arg norm (sub_eq_zero.mp h0).symm
            rwa [norm_one, hty_norm] at this
          by_cases hpos : 0 < y
          · have : (1 : ℝ) < t₀ ^ y := one_lt_zpow₀ (by linarith) hpos
            linarith
          · have hneg : 0 < -y := by omega
            have : (1 : ℝ) < t₀ ^ (-y) := one_lt_zpow₀ (by linarith) hneg
            rw [zpow_neg, hn, inv_one] at this; linarith
        refine ⟨1, ‖(1 : ℂ) - (t₀ : ℂ) ^ y‖, zero_lt_one, norm_pos_iff.mpr hne,
          fun q _ _ => ⟨1 - (t₀ : ℂ) ^ y, ?_, le_rfl⟩⟩
        simp [heq]
      · refine ⟨min 1 (t₀ ^ y / 2), t₀ ^ y / 2, by positivity, by positivity,
          fun q hq0 hqle => ?_⟩
        have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq0)
        refine ⟨(q : ℂ) ^ (c.1 - sp.1) - (t₀ : ℂ) ^ y, ?_, ?_⟩
        · rw [mul_sub, ← zpow_natCast (q : ℂ), ← zpow_add₀ hqc, neg_add_cancel, zpow_zero,
            show -((c.1 - sp.1 : ℕ) : ℤ) = (sp.1 : ℤ) - (c.1 : ℤ) by omega]
        · have hq1 : q ≤ 1 := le_trans hqle (min_le_left _ _)
          have hq2 : q ≤ t₀ ^ y / 2 := le_trans hqle (min_le_right _ _)
          have hqp : q ^ (c.1 - sp.1) ≤ t₀ ^ y / 2 := le_trans
            (by simpa using pow_le_pow_of_le_one (le_of_lt hq0) hq1 (show 1 ≤ c.1 - sp.1 by omega))
            hq2
          have htri := norm_sub_norm_le ((t₀ : ℂ) ^ y) ((q : ℂ) ^ (c.1 - sp.1))
          rw [norm_sub_rev, hty_norm, norm_pow, Complex.norm_of_nonneg (le_of_lt hq0)] at htri
          linarith
  have _ := htc
  choose qc dc hqc_pos hdc_pos hcdf using fun c : remCorners lam => hden_fac c.1 c.2
  set q₀ : ℝ := ((remCorners lam).attach.image qc).fold min 1 id
  have hq₀_pos : 0 < q₀ := by
    have hfold : ∀ (S : Finset ℝ), (∀ r ∈ S, 0 < r) → 0 < S.fold min 1 id := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert r s _ ih =>
        intro hr; rw [Finset.fold_insert_idem]
        exact lt_min (hr r (Finset.mem_insert_self r s))
          (ih fun x hx => hr x (Finset.mem_insert_of_mem hx))
    refine hfold _ fun r hr => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr; exact hqc_pos c
  have hq₀_le1 : q₀ ≤ 1 := by
    have hfold : ∀ (S : Finset ℝ), S.fold min 1 id ≤ 1 := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert r s _ ih => rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
    exact hfold _
  have hq₀_lec : ∀ c : remCorners lam, q₀ ≤ qc c := fun c => by
    have hfold : ∀ (S : Finset ℝ) (x : ℝ), x ∈ S → S.fold min 1 id ≤ x := by
      classical
      intro S x; induction S using Finset.induction_on with
      | empty => intro h; exact False.elim (Finset.notMem_empty x h)
      | insert r s _ ih =>
        intro hx; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hxs)
    exact hfold _ _ (Finset.mem_image.mpr ⟨c, Finset.mem_attach _ c, rfl⟩)
  set Cnum : ℝ := ∏ a ∈ addCorners lam, (1 + t₀ ^ ((sp.2 : ℤ) + 1 - (a.2 : ℤ)).natAbs)
  set Cden : ℝ := ∏ c : remCorners lam, dc c
  have hCden_pos : 0 < Cden := Finset.prod_pos fun c _ => hdc_pos c
  refine ⟨q₀, Cnum / Cden, hq₀_pos, div_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (le_of_lt hCden_pos), fun q hq0 hqle => ?_⟩
  have hq1 : q ≤ 1 := le_trans hqle hq₀_le1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq0)
  have hadd1 : ∀ a ∈ addCorners lam, 1 ≤ a.1 := fun a ha => by
    rcases Finset.mem_insert.mp ha with rfl | hm
    · omega
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm; omega
  choose u hu_eq hu_le using fun a : addCorners lam =>
    hnum_fac q hq0 hq1 (a.1.1 - 1) ((sp.2 : ℤ) + 1 - (a.1.2 : ℤ))
  choose v hv_eq hv_ge using fun c : remCorners lam =>
    hcdf c q hq0 (le_trans hqle (hq₀_lec c))
  unfold psiGen
  rw [← Finset.prod_attach (addCorners lam), ← Finset.prod_attach (remCorners lam)]
  have hn_rw : (∏ a ∈ (addCorners lam).attach,
      (1 - (q : ℂ) ^ ((sp.1 : ℤ) + 1 - (a.1.1 : ℤ)) *
        (t₀ : ℂ) ^ ((sp.2 : ℤ) + 1 - (a.1.2 : ℤ)))) =
      (q : ℂ) ^ (-(∑ a ∈ addCorners lam, (a.1 - 1 - sp.1) : ℕ) : ℤ) *
        ∏ a ∈ (addCorners lam).attach, u a := by
    have h1 : ∀ a : addCorners lam,
        (sp.1 : ℤ) + 1 - (a.1.1 : ℤ) = (sp.1 : ℤ) - ((a.1.1 - 1 : ℕ) : ℤ) :=
      fun a => by have := hadd1 a.1 a.2; omega
    simp_rw [h1, hu_eq, Finset.prod_mul_distrib]
    congr 1
    rw [prod_zpow_eq_zpow_sum hq_ne, ← Finset.sum_attach (addCorners lam)]
    congr 1
    simp [Nat.cast_sum]
  have hd_rw : (∏ c ∈ (remCorners lam).attach,
      (1 - (q : ℂ) ^ ((sp.1 : ℤ) - (c.1.1 : ℤ)) * (t₀ : ℂ) ^ ((sp.2 : ℤ) - (c.1.2 : ℤ)))) =
      (q : ℂ) ^ (-(∑ c ∈ remCorners lam, (c.1 - sp.1) : ℕ) : ℤ) *
        ∏ c ∈ (remCorners lam).attach, v c := by
    simp_rw [hv_eq, Finset.prod_mul_distrib]
    congr 1
    rw [prod_zpow_eq_zpow_sum hq_ne, ← Finset.sum_attach (remCorners lam)]
    congr 1
    simp [Nat.cast_sum]
  rw [hn_rw, hd_rw, corner_fst_balance hlam hsp1,
    mul_div_mul_left _ _ (zpow_ne_zero _ hq_ne), norm_div, norm_prod, norm_prod]
  have hu_prod : (∏ a ∈ (addCorners lam).attach, ‖u a‖) ≤ Cnum := by
    dsimp only [Cnum]; rw [← Finset.prod_attach (addCorners lam)]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => hu_le a
  have hv_prod : Cden ≤ ∏ c ∈ (remCorners lam).attach, ‖v c‖ :=
    Finset.prod_le_prod (fun c _ => le_of_lt (hdc_pos c)) fun c _ => hv_ge c
  exact div_le_div₀ (Finset.prod_nonneg fun _ _ => by positivity) hu_prod hCden_pos hv_prod

/-- Symmetric bound as `t → 0⁺` for fixed `q₀ = 2 ^ m ≥ 2` on `psiGen q₀ t lam sp` -/
private lemma psiGen_small_right_bound {lam : List ℕ} (hlam : IsPartition lam)
    {sp : ℕ × ℕ} (hsp2 : 1 ≤ sp.2) (hsp_not : sp ∉ boxes lam)
    {q₀ : ℝ} (hq₀ : 2 ≤ q₀) :
    ∃ (t₀ C : ℝ), 0 < t₀ ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖psiGen (q₀ : ℂ) (t : ℂ) lam sp‖ ≤ C := by
  have hq_pos : 0 < q₀ := by linarith
  have hnum_fac : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (x : ℤ) (y : ℕ),
      ∃ u : ℂ, 1 - (q₀ : ℂ) ^ x * (t : ℂ) ^ ((sp.2 : ℤ) - (y : ℤ)) =
        (t : ℂ) ^ (-((y - sp.2 : ℕ) : ℤ)) * u ∧ ‖u‖ ≤ 1 + q₀ ^ x.natAbs := by
    intro t ht0 ht1 x y
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    have hqx_le : ‖(q₀ : ℂ) ^ x‖ ≤ q₀ ^ x.natAbs := by
      rw [norm_zpow, Complex.norm_of_nonneg (le_of_lt hq_pos)]
      by_cases hx : 0 ≤ x
      · conv_lhs => rw [← Int.natAbs_of_nonneg hx, zpow_natCast]
      · rw [show x = -(x.natAbs : ℤ) by omega, zpow_neg, zpow_natCast]
        exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
          (one_le_pow₀ (by linarith))
    by_cases hle : y ≤ sp.2
    · refine ⟨1 - (q₀ : ℂ) ^ x * (t : ℂ) ^ (sp.2 - y), ?_, ?_⟩
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, neg_zero, zpow_zero, one_mul,
          show (sp.2 : ℤ) - (y : ℤ) = ((sp.2 - y : ℕ) : ℤ) by omega, zpow_natCast]
      · refine le_trans (norm_sub_le _ _) ?_
        rw [norm_one, norm_mul, norm_pow, Complex.norm_of_nonneg (le_of_lt ht0)]
        have : ‖(q₀ : ℂ) ^ x‖ * t ^ (sp.2 - y) ≤ q₀ ^ x.natAbs * 1 :=
          mul_le_mul hqx_le (pow_le_one₀ (le_of_lt ht0) ht1) (by positivity) (by positivity)
        linarith
    · refine ⟨(t : ℂ) ^ (y - sp.2) - (q₀ : ℂ) ^ x, ?_, ?_⟩
      · rw [mul_sub, ← zpow_natCast (t : ℂ), ← zpow_add₀ htc, neg_add_cancel, zpow_zero,
          show -((y - sp.2 : ℕ) : ℤ) = (sp.2 : ℤ) - (y : ℤ) by omega, mul_comm ((q₀ : ℂ) ^ x)]
      · refine le_trans (norm_sub_le _ _) ?_
        rw [norm_pow, Complex.norm_of_nonneg (le_of_lt ht0)]
        have : t ^ (y - sp.2) ≤ 1 := pow_le_one₀ (le_of_lt ht0) ht1
        linarith
  have hden_fac : ∀ c ∈ remCorners lam, ∃ (tc dc : ℝ), 0 < tc ∧ 0 < dc ∧
      ∀ t : ℝ, 0 < t → t ≤ tc →
        ∃ v : ℂ, 1 - (q₀ : ℂ) ^ ((sp.1 : ℤ) - (c.1 : ℤ)) * (t : ℂ) ^ ((sp.2 : ℤ) - (c.2 : ℤ)) =
          (t : ℂ) ^ (-((c.2 - sp.2 : ℕ) : ℤ)) * v ∧ dc ≤ ‖v‖ := by
    intro c hc
    set x : ℤ := (sp.1 : ℤ) - (c.1 : ℤ)
    have hqx_pos : 0 < q₀ ^ x := zpow_pos hq_pos x
    have hqx_norm : ‖(q₀ : ℂ) ^ x‖ = q₀ ^ x := by
      rw [norm_zpow, Complex.norm_of_nonneg (le_of_lt hq_pos)]
    by_cases hlt : c.2 < sp.2
    · refine ⟨min 1 ((2 * q₀ ^ x)⁻¹), 1 / 2, by positivity, by norm_num, fun t ht0 htle => ?_⟩
      refine ⟨1 - (q₀ : ℂ) ^ x * (t : ℂ) ^ (sp.2 - c.2), ?_, ?_⟩
      · rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), Nat.cast_zero, neg_zero, zpow_zero, one_mul,
          show (sp.2 : ℤ) - (c.2 : ℤ) = ((sp.2 - c.2 : ℕ) : ℤ) by omega, zpow_natCast]
      · have ht1 : t ≤ 1 := le_trans htle (min_le_left _ _)
        have ht2 : t ≤ (2 * q₀ ^ x)⁻¹ := le_trans htle (min_le_right _ _)
        have htp : t ^ (sp.2 - c.2) ≤ (2 * q₀ ^ x)⁻¹ := le_trans
          (by simpa using pow_le_pow_of_le_one (le_of_lt ht0) ht1 (show 1 ≤ sp.2 - c.2 by omega)) ht2
        have hprod : q₀ ^ x * t ^ (sp.2 - c.2) ≤ 1 / 2 :=
          calc q₀ ^ x * t ^ (sp.2 - c.2) ≤ q₀ ^ x * (2 * q₀ ^ x)⁻¹ :=
                mul_le_mul_of_nonneg_left htp (le_of_lt hqx_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hqx_pos]
        have htri := norm_sub_norm_le (1 : ℂ) ((q₀ : ℂ) ^ x * (t : ℂ) ^ (sp.2 - c.2))
        rw [norm_one, norm_mul, hqx_norm, norm_pow, Complex.norm_of_nonneg (le_of_lt ht0)] at htri
        linarith
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
      · have hx0 : x ≠ 0 := fun h0 => hsp_not (by
          have hsc : sp = c := Prod.ext (by omega) heq
          rw [hsc]; exact ((mem_remCorners_iff hlam c).mp hc).1)
        have hne : (1 : ℂ) - (q₀ : ℂ) ^ x ≠ 0 := by
          intro h0
          have hn : q₀ ^ x = 1 := by
            have := congr_arg norm (sub_eq_zero.mp h0).symm
            rwa [norm_one, hqx_norm] at this
          by_cases hpos : 0 < x
          · linarith [one_lt_zpow₀ (show (1 : ℝ) < q₀ by linarith) hpos]
          · have : (1 : ℝ) < q₀ ^ (-x) := one_lt_zpow₀ (by linarith) (by omega)
            rw [zpow_neg, hn, inv_one] at this; linarith
        refine ⟨1, ‖(1 : ℂ) - (q₀ : ℂ) ^ x‖, zero_lt_one, norm_pos_iff.mpr hne,
          fun _ _ _ => ⟨1 - (q₀ : ℂ) ^ x, by simp [heq], le_rfl⟩⟩
      · refine ⟨min 1 (q₀ ^ x / 2), q₀ ^ x / 2, by positivity, by positivity,
          fun t ht0 htle => ?_⟩
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
        refine ⟨(t : ℂ) ^ (c.2 - sp.2) - (q₀ : ℂ) ^ x, ?_, ?_⟩
        · rw [mul_sub, ← zpow_natCast (t : ℂ), ← zpow_add₀ htc, neg_add_cancel, zpow_zero,
            show -((c.2 - sp.2 : ℕ) : ℤ) = (sp.2 : ℤ) - (c.2 : ℤ) by omega, mul_comm ((q₀ : ℂ) ^ x)]
        · have ht1 : t ≤ 1 := le_trans htle (min_le_left _ _)
          have ht2 : t ≤ q₀ ^ x / 2 := le_trans htle (min_le_right _ _)
          have htp : t ^ (c.2 - sp.2) ≤ q₀ ^ x / 2 := le_trans
            (by simpa using pow_le_pow_of_le_one (le_of_lt ht0) ht1 (show 1 ≤ c.2 - sp.2 by omega)) ht2
          have htri := norm_sub_norm_le ((q₀ : ℂ) ^ x) ((t : ℂ) ^ (c.2 - sp.2))
          rw [norm_sub_rev, hqx_norm, norm_pow, Complex.norm_of_nonneg (le_of_lt ht0)] at htri
          linarith
  choose tc dc htc_pos hdc_pos hcdf using fun c : remCorners lam => hden_fac c.1 c.2
  set t₀ : ℝ := ((remCorners lam).attach.image tc).fold min 1 id
  have hfold_pos : ∀ (S : Finset ℝ), (∀ r ∈ S, 0 < r) → 0 < S.fold min 1 id := by
    classical
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert r s _ ih =>
      intro hr; rw [Finset.fold_insert_idem]
      exact lt_min (hr r (Finset.mem_insert_self r s))
        (ih fun x hx => hr x (Finset.mem_insert_of_mem hx))
  have ht₀_pos : 0 < t₀ := hfold_pos _ fun r hr => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr; exact htc_pos c
  have ht₀_le1 : t₀ ≤ 1 := by
    have hf : ∀ (S : Finset ℝ), S.fold min 1 id ≤ 1 := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert r s _ ih => rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
    exact hf _
  have ht₀_lec : ∀ c : remCorners lam, t₀ ≤ tc c := fun c => by
    have hf : ∀ (S : Finset ℝ) (x : ℝ), x ∈ S → S.fold min 1 id ≤ x := by
      classical
      intro S x; induction S using Finset.induction_on with
      | empty => intro h; exact False.elim (Finset.notMem_empty x h)
      | insert r s _ ih =>
        intro hx; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hxs)
    exact hf _ _ (Finset.mem_image.mpr ⟨c, Finset.mem_attach _ c, rfl⟩)
  set Cnum : ℝ := ∏ a ∈ addCorners lam, (1 + q₀ ^ ((sp.1 : ℤ) + 1 - (a.1 : ℤ)).natAbs)
  set Cden : ℝ := ∏ c : remCorners lam, dc c
  have hCden_pos : 0 < Cden := Finset.prod_pos fun c _ => hdc_pos c
  refine ⟨t₀, Cnum / Cden, ht₀_pos, div_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (le_of_lt hCden_pos), fun t ht0 htle => ?_⟩
  have ht1 : t ≤ 1 := le_trans htle ht₀_le1
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
  have hadd2 : ∀ a ∈ addCorners lam, 1 ≤ a.2 := fun a ha => by
    rcases Finset.mem_insert.mp ha with rfl | hm
    · exact le_rfl
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm; omega
  choose u hu_eq hu_le using fun a : addCorners lam =>
    hnum_fac t ht0 ht1 ((sp.1 : ℤ) + 1 - (a.1.1 : ℤ)) (a.1.2 - 1)
  choose v hv_eq hv_ge using fun c : remCorners lam =>
    hcdf c t ht0 (le_trans htle (ht₀_lec c))
  unfold psiGen
  rw [← Finset.prod_attach (addCorners lam), ← Finset.prod_attach (remCorners lam)]
  have hn_rw : (∏ a ∈ (addCorners lam).attach,
      (1 - (q₀ : ℂ) ^ ((sp.1 : ℤ) + 1 - (a.1.1 : ℤ)) *
        (t : ℂ) ^ ((sp.2 : ℤ) + 1 - (a.1.2 : ℤ)))) =
      (t : ℂ) ^ (-(∑ a ∈ addCorners lam, (a.2 - 1 - sp.2) : ℕ) : ℤ) *
        ∏ a ∈ (addCorners lam).attach, u a := by
    have h2 : ∀ a : addCorners lam,
        (sp.2 : ℤ) + 1 - (a.1.2 : ℤ) = (sp.2 : ℤ) - ((a.1.2 - 1 : ℕ) : ℤ) :=
      fun a => by have := hadd2 a.1 a.2; omega
    simp_rw [h2, hu_eq, Finset.prod_mul_distrib]
    congr 1
    rw [prod_zpow_eq_zpow_sum ht_ne, ← Finset.sum_attach (addCorners lam)]
    congr 1; simp [Nat.cast_sum]
  have hd_rw : (∏ c ∈ (remCorners lam).attach,
      (1 - (q₀ : ℂ) ^ ((sp.1 : ℤ) - (c.1.1 : ℤ)) * (t : ℂ) ^ ((sp.2 : ℤ) - (c.1.2 : ℤ)))) =
      (t : ℂ) ^ (-(∑ c ∈ remCorners lam, (c.2 - sp.2) : ℕ) : ℤ) *
        ∏ c ∈ (remCorners lam).attach, v c := by
    simp_rw [hv_eq, Finset.prod_mul_distrib]
    congr 1
    rw [prod_zpow_eq_zpow_sum ht_ne, ← Finset.sum_attach (remCorners lam)]
    congr 1; simp [Nat.cast_sum]
  rw [hn_rw, hd_rw, corner_snd_balance lam hsp2,
    mul_div_mul_left _ _ (zpow_ne_zero _ ht_ne), norm_div, norm_prod, norm_prod]
  have hu_prod : (∏ a ∈ (addCorners lam).attach, ‖u a‖) ≤ Cnum := by
    dsimp only [Cnum]; rw [← Finset.prod_attach (addCorners lam)]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun a _ => hu_le a
  have hv_prod : Cden ≤ ∏ c ∈ (remCorners lam).attach, ‖v c‖ :=
    Finset.prod_le_prod (fun c _ => le_of_lt (hdc_pos c)) fun c _ => hv_ge c
  exact div_le_div₀ (Finset.prod_nonneg fun _ _ => by positivity) hu_prod hCden_pos hv_prod

private lemma finset_small_prod {α : Type*} (S : Finset α) (f : ℝ → α → ℂ)
    (h : ∀ a ∈ S, ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ r → ‖f q a‖ ≤ C) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ r → ‖∏ a ∈ S, f q a‖ ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, zero_lt_one, zero_le_one, fun _ _ _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨r₁, C₁, hr₁, hC₁, hf₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨r₂, C₂, hr₂, hC₂, hf₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min r₁ r₂, C₁ * C₂, lt_min hr₁ hr₂, mul_nonneg hC₁ hC₂, fun q hq0 hqle => ?_⟩
    rw [Finset.prod_insert ha, norm_mul]
    exact mul_le_mul (hf₁ q hq0 (le_trans hqle (min_le_left _ _)))
      (hf₂ q hq0 (le_trans hqle (min_le_right _ _))) (norm_nonneg _) hC₁

private lemma finset_small_sum {α : Type*} (S : Finset α) (f : ℝ → α → ℂ)
    (h : ∀ a ∈ S, ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ r → ‖f q a‖ ≤ C) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ r → ‖∑ a ∈ S, f q a‖ ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, zero_lt_one, le_rfl, fun _ _ _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨r₁, C₁, hr₁, hC₁, hf₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨r₂, C₂, hr₂, hC₂, hf₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min r₁ r₂, C₁ + C₂, lt_min hr₁ hr₂, add_nonneg hC₁ hC₂, fun q hq0 hqle => ?_⟩
    rw [Finset.sum_insert ha]
    exact le_trans (norm_add_le _ _) (add_le_add (hf₁ q hq0 (le_trans hqle (min_le_left _ _)))
      (hf₂ q hq0 (le_trans hqle (min_le_right _ _))))

private lemma flagGen_small_left {t₀ : ℝ} (ht₀ : 2 ≤ t₀) :
    ∀ (ks : List ℕ) {lam : List ℕ}, IsPartition lam →
      ∃ (q₀ C : ℝ), 0 < q₀ ∧ 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
        ‖flagGen (q : ℂ) (t₀ : ℂ) lam ks‖ ≤ C
  | [], _, _ => ⟨1, 1, zero_lt_one, zero_le_one, fun _ _ _ => by simp [flagGen]⟩
  | l :: ls, lam, hlam => by
    refine finset_small_sum _ _ fun μ hμf => ?_
    obtain ⟨hμp, _⟩ := (mem_subPartitions_iff hlam μ).mp (Finset.mem_filter.mp hμf).1
    obtain ⟨r₁, C₁, hr₁, hC₁, hf₁⟩ := finset_small_prod (boxes lam \ boxes μ)
      (fun q s => psiGen (q : ℂ) (t₀ : ℂ) μ s) fun s hs =>
        psiGen_small_left_bound hμp ((mem_boxes_iff lam s).mp (Finset.mem_sdiff.mp hs).1).1
          (Finset.mem_sdiff.mp hs).2 ht₀
    obtain ⟨r₂, C₂, hr₂, hC₂, hf₂⟩ := flagGen_small_left ht₀ ls hμp
    refine ⟨min r₁ r₂, C₁ * C₂, lt_min hr₁ hr₂, mul_nonneg hC₁ hC₂, fun q hq0 hqle => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hf₁ q hq0 (le_trans hqle (min_le_left _ _)))
      (hf₂ q hq0 (le_trans hqle (min_le_right _ _))) (norm_nonneg _) hC₁

private lemma flagGen_small_right {q₀ : ℝ} (hq₀ : 2 ≤ q₀) :
    ∀ (ks : List ℕ) {lam : List ℕ}, IsPartition lam →
      ∃ (t₀ C : ℝ), 0 < t₀ ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖flagGen (q₀ : ℂ) (t : ℂ) lam ks‖ ≤ C
  | [], _, _ => ⟨1, 1, zero_lt_one, zero_le_one, fun _ _ _ => by simp [flagGen]⟩
  | l :: ls, lam, hlam => by
    refine finset_small_sum _ _ fun μ hμf => ?_
    obtain ⟨hμp, _⟩ := (mem_subPartitions_iff hlam μ).mp (Finset.mem_filter.mp hμf).1
    obtain ⟨r₁, C₁, hr₁, hC₁, hf₁⟩ := finset_small_prod (boxes lam \ boxes μ)
      (fun t s => psiGen (q₀ : ℂ) (t : ℂ) μ s) fun s hs =>
        psiGen_small_right_bound hμp ((mem_boxes_iff lam s).mp (Finset.mem_sdiff.mp hs).1).2.1
          (Finset.mem_sdiff.mp hs).2 hq₀
    obtain ⟨r₂, C₂, hr₂, hC₂, hf₂⟩ := flagGen_small_right hq₀ ls hμp
    refine ⟨min r₁ r₂, C₁ * C₂, lt_min hr₁ hr₂, mul_nonneg hC₁ hC₂, fun t ht0 htle => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hf₁ t ht0 (le_trans htle (min_le_left _ _)))
      (hf₂ t ht0 (le_trans htle (min_le_right _ _))) (norm_nonneg _) hC₁

private lemma exists_pow2_nonzero_of_not_dvd (P : PolyQT) (i : Fin 2)
    (hndvd : ¬ MvPolynomial.X i ∣ P) :
    ∃ m : ℕ, 1 ≤ m ∧
      evalC P (if i = 0 then 0 else (2 : ℂ) ^ m) (if i = 0 then (2 : ℂ) ^ m else 0) ≠ 0 := by
  have hex : ∃ d ∈ P.support, d i = 0 := by
    by_contra hall
    apply hndvd
    have hdecomp : P = MvPolynomial.X i *
        ∑ d ∈ P.support, MvPolynomial.monomial (d - Finsupp.single i 1) (P.coeff d) := by
      conv_lhs => rw [P.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hpos : 1 ≤ d i := by
        by_contra h0; exact hall ⟨d, hd, by omega⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      refine congr_arg (fun e => MvPolynomial.monomial e (P.coeff d)) ?_
      ext r
      by_cases hri : r = i
      · subst hri; simp; omega
      · simp [Finsupp.single_eq_of_ne hri]
    exact ⟨_, hdecomp⟩
  obtain ⟨d₀, hd₀, hd₀_zero⟩ := hex
  let j : Fin 2 := if i = 0 then 1 else 0
  let g : ℂ[X] := ∑ d ∈ P.support.filter (fun d => d i = 0),
    Polynomial.C ((P.coeff d : ℤ) : ℂ) * Polynomial.X ^ (d j)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : ℂ[X] => f.coeff (d₀ j)) h0
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single d₀] at hc
    · simp only [↓reduceIte, Int.cast_eq_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp hd₀) hc
    · intro d hdf hne
      rw [if_neg]; intro hdj
      apply hne; ext r
      obtain ⟨_, hdi⟩ := Finset.mem_filter.mp hdf
      fin_cases i
      · have h1 : d 1 = d₀ 1 := hdj.symm
        fin_cases r
        · exact hdi.trans hd₀_zero.symm
        · exact h1
      · have h0 : d 0 = d₀ 0 := hdj.symm
        fin_cases r
        · exact h0
        · exact hdi.trans hd₀_zero.symm
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hd₀, hd₀_zero⟩))
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ g.eval ((2 : ℂ) ^ m) ≠ 0 := by
    by_contra hall
    have hinf : Set.Infinite ((fun n : ℕ => ((2 : ℂ) ^ (n + 1))) '' Set.univ) :=
      Set.infinite_univ.image fun a _ b _ h => by
        have hr : (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (b + 1) := by exact_mod_cast h
        have hlog := congr_arg Real.log hr
        rw [Real.log_pow, Real.log_pow] at hlog
        have hnat : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) :=
          mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num))) hlog
        exact Nat.succ.inj (Nat.cast_injective hnat)
    refine hinf (g.roots.toFinset.finite_toSet.subset ?_)
    rintro _ ⟨n, _, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
    by_contra hne; exact hall ⟨n + 1, by omega, hne⟩
  obtain ⟨m, hm, hgm⟩ := hex_m
  refine ⟨m, hm, ?_⟩
  have hev_g : evalC P (if i = 0 then 0 else (2 : ℂ) ^ m) (if i = 0 then (2 : ℂ) ^ m else 0) =
      g.eval ((2 : ℂ) ^ m) := by
    rw [evalC_eq_sum]
    simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Finset.sum_filter_add_sum_filter_not P.support (fun d => d i = 0)]
    have h2 : (∑ d ∈ P.support.filter (fun d => ¬ d i = 0),
        ((P.coeff d : ℤ) : ℂ) * (if i = 0 then 0 else (2 : ℂ) ^ m) ^ d 0 *
          (if i = 0 then (2 : ℂ) ^ m else 0) ^ d 1) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hdi : d i ≠ 0 := (Finset.mem_filter.mp hd).2
        fin_cases i
        · have h0 : d 0 ≠ 0 := hdi; simp [zero_pow h0]
        · have h1 : d 1 ≠ 0 := hdi; simp [zero_pow h1]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdi : d i = 0 := (Finset.mem_filter.mp hd).2
    fin_cases i
    · have h0 : d 0 = 0 := hdi; simp [j, h0]
    · have h1 : d 1 = 0 := hdi; simp [j, h1]
  rwa [hev_g]

/-- Full polynomiality of `flagGen varQ varT μ₀ ks` in `ℤ[q, t]` -/
private lemma flagGen_poly {μ₀ : List ℕ} (hμ₀ : IsPartition μ₀) (ks : List ℕ) :
    ∃ P : PolyQT, flagGen varQ varT μ₀ ks = toRat P := by
  obtain ⟨P₀, e₁₀, e₂₀, h₀⟩ := flagGen_laurent ks.sum ks rfl hμ₀
  -- Step 5a: eliminate `e₁` by induction.
  have helim1 : ∀ (e₁ : ℕ) (P : PolyQT),
      flagGen varQ varT μ₀ ks * toRat (pQ ^ e₁ * pT ^ e₂₀) = toRat P →
      ∃ P₁ : PolyQT, flagGen varQ varT μ₀ ks * toRat (pT ^ e₂₀) = toRat P₁ := by
    intro e₁; induction e₁ with
    | zero => intro P hP; exact ⟨P, by simpa [pow_zero, one_mul] using hP⟩
    | succ e ih =>
      intro P hP
      by_cases hdvd : pQ ∣ P
      · obtain ⟨P', rfl⟩ := hdvd
        refine ih P' (mul_right_cancel₀ varQ_ne_zero ?_)
        have hm1 : toRat (pQ ^ e * pT ^ e₂₀) * varQ = toRat (pQ ^ (e + 1) * pT ^ e₂₀) := by
          change (algebraMap PolyQT RatFuncQT) _ * (algebraMap PolyQT RatFuncQT) _ =
            (algebraMap PolyQT RatFuncQT) _
          rw [← map_mul]; congr 1; ring
        calc flagGen varQ varT μ₀ ks * toRat (pQ ^ e * pT ^ e₂₀) * varQ
            = flagGen varQ varT μ₀ ks * toRat (pQ ^ (e + 1) * pT ^ e₂₀) := by rw [mul_assoc, hm1]
          _ = toRat (pQ * P') := hP
          _ = toRat P' * varQ := by simp only [toRat, varQ, pQ, map_mul, mul_comm]
      · exfalso
        obtain ⟨m, hm, hPne⟩ := exists_pow2_nonzero_of_not_dvd P 0 hdvd
        simp only [↓reduceIte] at hPne
        set t₀ : ℝ := (2 : ℝ) ^ m
        have ht₀_ge : 2 ≤ t₀ := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        have htc : (t₀ : ℂ) = (2 : ℂ) ^ m := by simp [t₀]
        rw [← htc] at hPne
        obtain ⟨q₀, C, hq₀, hC, hFbd⟩ := flagGen_small_left ht₀_ge ks hμ₀
        have hcP : ContinuousAt (fun q : ℂ => ‖evalC P q (t₀ : ℂ)‖) 0 :=
          (continuous_norm.comp (continuous_evalC_left P (t₀ : ℂ))).continuousAt
        have hP_pos : 0 < ‖evalC P 0 (t₀ : ℂ)‖ := norm_pos_iff.mpr hPne
        obtain ⟨δ, hδ, hP_near⟩ :=
          Metric.continuousAt_iff.mp hcP (‖evalC P 0 (t₀ : ℂ)‖ / 2) (half_pos hP_pos)
        set B : ℝ := (C + 1) * t₀ ^ e₂₀
        have hB_pos : 0 < B := by positivity
        set target : ℝ := min q₀ (min (δ / 2) (‖evalC P 0 (t₀ : ℂ)‖ / (4 * B)))
        have htar_pos : 0 < target := lt_min hq₀ (lt_min (half_pos hδ) (by positivity))
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htar_pos (by norm_num : ((3 : ℝ)⁻¹) < 1)
        set qn : ℝ := ((3 : ℝ)⁻¹) ^ (n + 1)
        have hqn_pos : 0 < qn := by positivity
        have hqn_lt : qn < target := lt_of_le_of_lt
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
        have hqn_le1 : qn ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hqnc : (qn : ℂ) = ((3 : ℂ)⁻¹) ^ (n + 1) := by simp [qn]
        have hgen_qt : ∀ a b : ℤ, (a, b) ≠ (0, 0) → 1 - (qn : ℂ) ^ a * (t₀ : ℂ) ^ b ≠ 0 := by
          intro a b hab; rw [hqnc, htc]; exact two_three_gen hm hab
        have hev := goodEval_apply
          (goodEval_flagGen (z₁ := (qn : ℂ)) (z₂ := (t₀ : ℂ))
            (Complex.ofReal_ne_zero.mpr (ne_of_gt hqn_pos))
            (Complex.ofReal_ne_zero.mpr (by linarith)) hgen_qt ks hμ₀) hP
        have hlo : ‖evalC P 0 (t₀ : ℂ)‖ / 2 < ‖evalC P (qn : ℂ) (t₀ : ℂ)‖ := by
          have hd : dist (qn : ℂ) 0 < δ := by
            rw [dist_zero_right, Complex.norm_of_nonneg (le_of_lt hqn_pos)]
            have : target ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
            linarith
          have hh := hP_near hd
          rw [Real.dist_eq] at hh; linarith [(abs_lt.mp hh).1]
        have hhi : ‖evalC P (qn : ℂ) (t₀ : ℂ)‖ ≤ ‖evalC P 0 (t₀ : ℂ)‖ / 4 := by
          rw [← hev, show evalC (pQ ^ (e + 1) * pT ^ e₂₀) (qn : ℂ) (t₀ : ℂ) =
              (qn : ℂ) ^ (e + 1) * (t₀ : ℂ) ^ e₂₀ by simp [evalC, pQ, pT],
            norm_mul, norm_mul, norm_pow, norm_pow,
            Complex.norm_of_nonneg (le_of_lt hqn_pos),
            Complex.norm_of_nonneg (by linarith)]
          have hF : ‖flagGen (qn : ℂ) (t₀ : ℂ) μ₀ ks‖ ≤ C + 1 :=
            le_trans (hFbd qn hqn_pos (le_of_lt (lt_of_lt_of_le hqn_lt (min_le_left _ _))))
              (by linarith)
          have hqp : qn ^ (e + 1) ≤ ‖evalC P 0 (t₀ : ℂ)‖ / (4 * B) := le_trans
            (by simpa using pow_le_pow_of_le_one (le_of_lt hqn_pos) hqn_le1 (by omega : 1 ≤ e + 1))
            (le_of_lt (lt_of_lt_of_le hqn_lt (le_trans (min_le_right _ _) (min_le_right _ _))))
          calc ‖flagGen (qn : ℂ) (t₀ : ℂ) μ₀ ks‖ * (qn ^ (e + 1) * t₀ ^ e₂₀)
              = (‖flagGen (qn : ℂ) (t₀ : ℂ) μ₀ ks‖ * t₀ ^ e₂₀) * qn ^ (e + 1) := by ring
            _ ≤ B * (‖evalC P 0 (t₀ : ℂ)‖ / (4 * B)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hF (by positivity)) hqp
                  (by positivity) (le_of_lt hB_pos)
            _ = ‖evalC P 0 (t₀ : ℂ)‖ / 4 := by field_simp [ne_of_gt hB_pos]
        linarith
  obtain ⟨P₁, hP₁⟩ := helim1 e₁₀ P₀ h₀
  -- Step 5b: eliminate `e₂` symmetrically.
  have helim2 : ∀ (e₂ : ℕ) (P : PolyQT),
      flagGen varQ varT μ₀ ks * toRat (pT ^ e₂) = toRat P →
      ∃ P₂ : PolyQT, flagGen varQ varT μ₀ ks = toRat P₂ := by
    intro e₂; induction e₂ with
    | zero => intro P hP; exact ⟨P, by simpa [pow_zero, map_one, mul_one] using hP⟩
    | succ e ih =>
      intro P hP
      by_cases hdvd : pT ∣ P
      · obtain ⟨P', rfl⟩ := hdvd
        refine ih P' (mul_right_cancel₀ varT_ne_zero ?_)
        have hm2 : toRat (pT ^ e) * varT = toRat (pT ^ (e + 1)) := by
          change (algebraMap PolyQT RatFuncQT) _ * (algebraMap PolyQT RatFuncQT) _ =
            (algebraMap PolyQT RatFuncQT) _
          rw [← map_mul, pow_succ]
        calc flagGen varQ varT μ₀ ks * toRat (pT ^ e) * varT
            = flagGen varQ varT μ₀ ks * toRat (pT ^ (e + 1)) := by rw [mul_assoc, hm2]
          _ = toRat (pT * P') := hP
          _ = toRat P' * varT := by simp only [toRat, varT, pT, map_mul, mul_comm]
      · exfalso
        obtain ⟨m, hm, hPne⟩ := exists_pow2_nonzero_of_not_dvd P 1 hdvd
        simp only [one_ne_zero, ↓reduceIte] at hPne
        set q₀ : ℝ := (2 : ℝ) ^ m
        have hq₀_ge : 2 ≤ q₀ := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        have hqc : (q₀ : ℂ) = (2 : ℂ) ^ m := by simp [q₀]
        rw [← hqc] at hPne
        obtain ⟨t₀, C, ht₀, _, hFbd⟩ := flagGen_small_right hq₀_ge ks hμ₀
        have hcP_r : Continuous (fun t : ℂ => evalC P (q₀ : ℂ) t) := by
          have heq : (fun t : ℂ => evalC P (q₀ : ℂ) t) = fun t =>
              ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) * (q₀ : ℂ) ^ d 0 * t ^ d 1 :=
            funext fun t => evalC_eq_sum P (q₀ : ℂ) t
          rw [heq]
          exact continuous_finsetSum _ fun d _ => continuous_const.mul (continuous_pow (d 1))
        have hcP : ContinuousAt (fun t : ℂ => ‖evalC P (q₀ : ℂ) t‖) 0 :=
          (continuous_norm.comp hcP_r).continuousAt
        have hP_pos : 0 < ‖evalC P (q₀ : ℂ) 0‖ := norm_pos_iff.mpr hPne
        obtain ⟨δ, hδ, hP_near⟩ :=
          Metric.continuousAt_iff.mp hcP (‖evalC P (q₀ : ℂ) 0‖ / 2) (half_pos hP_pos)
        set B : ℝ := C + 1
        have hB_pos : 0 < B := by linarith
        set target : ℝ := min t₀ (min (δ / 2) (‖evalC P (q₀ : ℂ) 0‖ / (4 * B)))
        have htar_pos : 0 < target := lt_min ht₀ (lt_min (half_pos hδ) (by positivity))
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htar_pos (by norm_num : ((3 : ℝ)⁻¹) < 1)
        set tn : ℝ := ((3 : ℝ)⁻¹) ^ (n + 1)
        have htn_pos : 0 < tn := by positivity
        have htn_lt : tn < target := lt_of_le_of_lt
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
        have htn_le1 : tn ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have htnc : (tn : ℂ) = ((3 : ℂ)⁻¹) ^ (n + 1) := by simp [tn]
        have hgen_tq : ∀ a b : ℤ, (a, b) ≠ (0, 0) → 1 - (q₀ : ℂ) ^ a * (tn : ℂ) ^ b ≠ 0 := by
          intro a b hab
          rw [hqc, htnc, mul_comm]
          exact two_three_gen hm fun h0 => hab (Prod.ext (Prod.mk.inj h0).2 (Prod.mk.inj h0).1)
        have hev := goodEval_apply
          (goodEval_flagGen (z₁ := (q₀ : ℂ)) (z₂ := (tn : ℂ))
            (Complex.ofReal_ne_zero.mpr (by linarith))
            (Complex.ofReal_ne_zero.mpr (ne_of_gt htn_pos)) hgen_tq ks hμ₀) hP
        have hlo : ‖evalC P (q₀ : ℂ) 0‖ / 2 < ‖evalC P (q₀ : ℂ) (tn : ℂ)‖ := by
          have hd : dist (tn : ℂ) 0 < δ := by
            rw [dist_zero_right, Complex.norm_of_nonneg (le_of_lt htn_pos)]
            have : target ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
            linarith
          have hh := hP_near hd
          rw [Real.dist_eq] at hh; linarith [(abs_lt.mp hh).1]
        have hhi : ‖evalC P (q₀ : ℂ) (tn : ℂ)‖ ≤ ‖evalC P (q₀ : ℂ) 0‖ / 4 := by
          rw [← hev, show evalC (pT ^ (e + 1)) (q₀ : ℂ) (tn : ℂ) = (tn : ℂ) ^ (e + 1) by
              simp [evalC, pT],
            norm_mul, norm_pow, Complex.norm_of_nonneg (le_of_lt htn_pos)]
          have hF : ‖flagGen (q₀ : ℂ) (tn : ℂ) μ₀ ks‖ ≤ B :=
            le_trans (hFbd tn htn_pos (le_of_lt (lt_of_lt_of_le htn_lt (min_le_left _ _))))
              (by linarith)
          have htp : tn ^ (e + 1) ≤ ‖evalC P (q₀ : ℂ) 0‖ / (4 * B) := le_trans
            (by simpa using pow_le_pow_of_le_one (le_of_lt htn_pos) htn_le1 (by omega : 1 ≤ e + 1))
            (le_of_lt (lt_of_lt_of_le htn_lt (le_trans (min_le_right _ _) (min_le_right _ _))))
          calc ‖flagGen (q₀ : ℂ) (tn : ℂ) μ₀ ks‖ * tn ^ (e + 1)
              ≤ B * (‖evalC P (q₀ : ℂ) 0‖ / (4 * B)) :=
                mul_le_mul hF htp (by positivity) (le_of_lt hB_pos)
            _ = ‖evalC P (q₀ : ℂ) 0‖ / 4 := by field_simp [ne_of_gt hB_pos]
        linarith
  exact helim2 e₂₀ P₁ hP₁

/-- Final Step 6: Exact identity between the Bonelli–Fasola–Tanzini localization sum over
`nestedFlags N n μ₀` and `flagGen varQ varT μ₀ ks`. -/
private lemma summand_eq_skew_prod {N : ℕ} (hN : 1 ≤ N) {μ₀ : List ℕ} (hμ₀ : IsPartition μ₀)
    {μ : Fin N → List ℕ} (hpart : ∀ k : Fin N, IsPartition (μ k))
    (hsub0 : ∀ k : Fin N, SubPartition (μ k) μ₀)
    (hmono : ∀ j k : Fin N, j ≤ k → SubPartition (μ j) (μ k)) :
    let nextP : Fin N → List ℕ := fun k =>
      if hk : k.1 + 1 < N then μ ⟨k.1 + 1, hk⟩ else μ₀
    OMA.S_arxiv_1911_12787.factorT μ₀ (((List.finRange N).map μ).headD []) *
      OMA.S_arxiv_1911_12787.factorW N μ₀ μ =
    ∏ k : Fin N, ∏ sp ∈ boxes (nextP k) \ boxes (μ k), psiGen varQ varT (μ k) sp := by
  intro nextP
  set z0 : Fin N := ⟨0, by omega⟩
  have hhead : ((List.finRange N).map μ).headD [] = μ z0 := by
    cases N with
    | zero => omega
    | succ m => simp [List.finRange_succ, z0]
  have hprev : ∀ k : Fin N, OMA.S_arxiv_1911_12787.prevPartition μ k =
      if hk : k.1 = 0 then [] else μ ⟨k.1 - 1, by omega⟩ := fun k => by
    unfold OMA.S_arxiv_1911_12787.prevPartition
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hlt : r < ((List.finRange N).map μ).length := by simp only [List.length_map, List.length_finRange]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt]
  -- 1) Rewrite `factorT μ₀ (μ z0) = ∏ sp ∈ boxes μ₀ \ boxes (μ z0), (1 - varQ^sp.1 * varT^sp.2)`
  have hT : OMA.S_arxiv_1911_12787.factorT μ₀ (μ z0) =
      ∏ sp ∈ boxes μ₀ \ boxes (μ z0), (1 - varQ ^ (sp.1 : ℤ) * varT ^ (sp.2 : ℤ)) := by
    have hsdiff : boxes μ₀ \ boxes (μ z0) =
        (Finset.Icc 1 (part μ₀ 1)).biUnion fun i =>
          (Finset.Icc 1 (conjPart μ₀ i - conjPart (μ z0) i)).image fun j =>
            (i, j + conjPart (μ z0) i) := by
      ext ⟨ip, jp⟩
      simp only [Finset.mem_sdiff, mem_boxes_iff_conj hμ₀, mem_boxes_iff_conj (hpart z0),
        Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi1, hj1, hj0⟩, hnot⟩
        have hip : ip ≤ part μ₀ 1 := by
          have := (le_conjPart_iff hμ₀ hi1 (by omega)).mp (by omega : 1 ≤ conjPart μ₀ ip)
          exact this
        have hjgt : conjPart (μ z0) ip < jp := by by_contra hle; exact hnot ⟨hi1, hj1, by omega⟩
        exact ⟨ip, ⟨hi1, hip⟩, jp - conjPart (μ z0) ip, ⟨by omega, by omega⟩, rfl, by omega⟩
      · rintro ⟨i, ⟨hi1, _⟩, j, ⟨hj1, hj2⟩, rfl, rfl⟩
        exact ⟨⟨hi1, by omega, by omega⟩, fun ⟨_, _, hle⟩ => by omega⟩
    rw [hsdiff, Finset.prod_biUnion (by
      intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj he).1.symm)]
    unfold OMA.S_arxiv_1911_12787.factorT
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_image fun _ _ _ _ he => Nat.add_right_cancel (Prod.mk.inj he).2]
    exact Finset.prod_congr rfl fun _ _ => by simp only [zpow_natCast]
  -- 2) Rewrite each `W_k` via `factorWk_eq_box_prod`.
  set bwt : ℕ × ℕ → ℕ × ℕ → RatFuncQT := fun s sp =>
    ((1 - varQ ^ ((sp.1 : ℤ) - (s.1 : ℤ) + 1) * varT ^ ((sp.2 : ℤ) - (s.2 : ℤ))) *
     (1 - varQ ^ ((sp.1 : ℤ) - (s.1 : ℤ)) * varT ^ ((sp.2 : ℤ) - (s.2 : ℤ) + 1))) /
    ((1 - varQ ^ ((sp.1 : ℤ) - (s.1 : ℤ)) * varT ^ ((sp.2 : ℤ) - (s.2 : ℤ))) *
     (1 - varQ ^ ((sp.1 : ℤ) - (s.1 : ℤ) + 1) * varT ^ ((sp.2 : ℤ) - (s.2 : ℤ) + 1)))
  have hW : OMA.S_arxiv_1911_12787.factorW N μ₀ μ =
      ∏ k : Fin N, ∏ s ∈ boxes (μ k) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ k),
        ∏ sp ∈ boxes μ₀ \ boxes (μ k), bwt s sp := by
    unfold OMA.S_arxiv_1911_12787.factorW
    refine Finset.prod_congr rfl fun k _ => ?_
    have hpk : IsPartition (OMA.S_arxiv_1911_12787.prevPartition μ k) ∧
        SubPartition (OMA.S_arxiv_1911_12787.prevPartition μ k) (μ k) := by
      rw [hprev k]; split_ifs with hk
      · exact ⟨⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩,
          Nat.zero_le _, fun _ h => by simp at h⟩
      · exact ⟨hpart _, hmono _ k (Fin.le_def.mpr (Nat.sub_le _ _))⟩
    exact factorWk_eq_box_prod (fun a b hab => lMon_ne_one hab) hμ₀ hpk.1 (hpart k)
      hpk.2 (hsub0 k)
  -- 3) Double-product rearrangement:
  -- `boxes μ₀ \ boxes (μ k) = ⨆_{ℓ ≥ k} (boxes (nextP ℓ) \ boxes (μ ℓ))`,
  -- swap `(k ≤ ℓ)` and gather `⨆_{k ≤ ℓ} (boxes (μ k) \ boxes (prev k)) = boxes (μ ℓ)`.
  have hnext_part : ∀ ℓ : Fin N, IsPartition (nextP ℓ) := fun ℓ => by
    dsimp only [nextP]; split_ifs with hℓ; exacts [hpart _, hμ₀]
  have hnext_sub : ∀ ℓ : Fin N, boxes (μ ℓ) ⊆ boxes (nextP ℓ) := fun ℓ => by
    dsimp only [nextP]; split_ifs with hℓ
    · exact (boxes_subset_iff (hpart ℓ)).mpr (hmono ℓ ⟨ℓ.1 + 1, hℓ⟩ (Fin.le_def.mpr (by simp)))
    · exact (boxes_subset_iff (hpart ℓ)).mpr (hsub0 ℓ)
  have hup_union : ∀ k : Fin N, boxes μ₀ \ boxes (μ k) =
      (Finset.univ.filter fun ℓ : Fin N => k ≤ ℓ).biUnion
        fun ℓ => boxes (nextP ℓ) \ boxes (μ ℓ) := by
    intro k
    have hstep : ∀ (r : ℕ) (hr : r < N),
        boxes μ₀ \ boxes (μ ⟨r, hr⟩) =
          (Finset.univ.filter fun ℓ : Fin N => (⟨r, hr⟩ : Fin N) ≤ ℓ).biUnion
            fun ℓ => boxes (nextP ℓ) \ boxes (μ ℓ) := by
      intro r
      induction hrem : N - 1 - r generalizing r with
      | zero =>
        intro hr
        have hr_last : r = N - 1 := by omega
        have hfilt : (Finset.univ.filter fun ℓ : Fin N => (⟨r, hr⟩ : Fin N) ≤ ℓ) = {⟨r, hr⟩} := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]; omega
        rw [hfilt, Finset.singleton_biUnion]
        have hn : nextP ⟨r, hr⟩ = μ₀ := by dsimp [nextP]; rw [dif_neg (by omega)]
        rw [hn]
      | succ d ih =>
        intro hr
        have hr1 : r + 1 < N := by omega
        have hsub1 : boxes (μ ⟨r, hr⟩) ⊆ boxes (μ ⟨r + 1, hr1⟩) :=
          (boxes_subset_iff (hpart _)).mpr (hmono _ _ (Fin.le_def.mpr (by simp)))
        have hsub2 : boxes (μ ⟨r + 1, hr1⟩) ⊆ boxes μ₀ :=
          (boxes_subset_iff (hpart _)).mpr (hsub0 _)
        have hsplit : boxes μ₀ \ boxes (μ ⟨r, hr⟩) =
            (boxes (nextP ⟨r, hr⟩) \ boxes (μ ⟨r, hr⟩)) ∪ (boxes μ₀ \ boxes (μ ⟨r + 1, hr1⟩)) := by
          have hn : nextP ⟨r, hr⟩ = μ ⟨r + 1, hr1⟩ := dif_pos hr1
          rw [hn]; ext s; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h0, hnr⟩ => by
              by_cases h1 : s ∈ boxes (μ ⟨r + 1, hr1⟩)
              · exact Or.inl ⟨h1, hnr⟩
              · exact Or.inr ⟨h0, h1⟩,
            fun hh => hh.elim (fun ⟨h1, hnr⟩ => ⟨hsub2 h1, hnr⟩)
              (fun ⟨h0, hn1⟩ => ⟨h0, fun hr' => hn1 (hsub1 hr')⟩)⟩
        have hfilt : (Finset.univ.filter fun ℓ : Fin N => (⟨r, hr⟩ : Fin N) ≤ ℓ) =
            insert ⟨r, hr⟩ (Finset.univ.filter fun ℓ : Fin N => (⟨r + 1, hr1⟩ : Fin N) ≤ ℓ) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]; omega
        rw [hsplit, ih (r + 1) (by omega) hr1, hfilt, Finset.biUnion_insert]
    exact hstep k.1 k.2
  have hup_disj : ∀ ℓ₁ ℓ₂ : Fin N, ℓ₁ ≠ ℓ₂ →
      Disjoint (boxes (nextP ℓ₁) \ boxes (μ ℓ₁)) (boxes (nextP ℓ₂) \ boxes (μ ℓ₂)) := by
    intro ℓ₁ ℓ₂ hne
    have hlt_case : ∀ a b : Fin N, a.1 < b.1 →
        Disjoint (boxes (nextP a) \ boxes (μ a)) (boxes (nextP b) \ boxes (μ b)) := fun a b hab => by
      rw [Finset.disjoint_left]; intro s h1 h2
      have ha1 : a.1 + 1 < N := by omega
      have hn : nextP a = μ ⟨a.1 + 1, ha1⟩ := dif_pos ha1
      have hsub : boxes (μ ⟨a.1 + 1, ha1⟩) ⊆ boxes (μ b) :=
        (boxes_subset_iff (hpart _)).mpr (hmono _ b (Fin.le_def.mpr (by simp; omega)))
      rw [hn] at h1
      exact (Finset.mem_sdiff.mp h2).2 (hsub (Finset.mem_sdiff.mp h1).1)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact hlt_case ℓ₁ ℓ₂ h1
    · exact (hlt_case ℓ₂ ℓ₁ h2).symm
  have hdown_union : ∀ ℓ : Fin N, boxes (μ ℓ) =
      (Finset.univ.filter fun k : Fin N => k ≤ ℓ).biUnion
        fun k => boxes (μ k) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ k) := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      have hfilt : (Finset.univ.filter fun k : Fin N => k ≤ (⟨0, hr⟩ : Fin N)) = {⟨0, hr⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      rw [hfilt, Finset.singleton_biUnion, hprev ⟨0, hr⟩, dif_pos rfl]
      have hemp : boxes [] = ∅ := by simp [boxes]
      rw [hemp, Finset.sdiff_empty]
    | succ m ih =>
      have hm : m < N := by omega
      have hfilt : (Finset.univ.filter fun k : Fin N => k ≤ (⟨m + 1, hr⟩ : Fin N)) =
          insert ⟨m + 1, hr⟩ (Finset.univ.filter fun k : Fin N => k ≤ (⟨m, hm⟩ : Fin N)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]; omega
      have hpr : OMA.S_arxiv_1911_12787.prevPartition μ ⟨m + 1, hr⟩ = μ ⟨m, hm⟩ := by
        rw [hprev]; simp
      have hsub : boxes (μ ⟨m, hm⟩) ⊆ boxes (μ ⟨m + 1, hr⟩) :=
        (boxes_subset_iff (hpart _)).mpr (hmono _ _ (Fin.le_def.mpr (by simp)))
      rw [hfilt, Finset.biUnion_insert, hpr, ← ih hm, Finset.sdiff_union_of_subset hsub]
  have hdown_disj : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
      Disjoint (boxes (μ k₁) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ k₁))
               (boxes (μ k₂) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ k₂)) := by
    intro k₁ k₂ hne
    have hlt_case : ∀ a b : Fin N, a.1 < b.1 →
        Disjoint (boxes (μ a) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ a))
                 (boxes (μ b) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ b)) := fun a b hab => by
      rw [Finset.disjoint_left]; intro s h1 h2
      have hpr : OMA.S_arxiv_1911_12787.prevPartition μ b = μ ⟨b.1 - 1, by omega⟩ := by
        rw [hprev]; exact dif_neg (by omega)
      have hsub : boxes (μ a) ⊆ boxes (μ ⟨b.1 - 1, by omega⟩) :=
        (boxes_subset_iff (hpart _)).mpr (hmono a _ (Fin.le_def.mpr (by simp; omega)))
      rw [hpr] at h2
      exact (Finset.mem_sdiff.mp h2).2 (hsub (Finset.mem_sdiff.mp h1).1)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact hlt_case k₁ k₂ h1
    · exact (hlt_case k₂ k₁ h2).symm
  have hW_swap : OMA.S_arxiv_1911_12787.factorW N μ₀ μ =
      ∏ ℓ : Fin N, ∏ sp ∈ boxes (nextP ℓ) \ boxes (μ ℓ),
        ∏ s ∈ boxes (μ ℓ), bwt s sp := by
    rw [hW]
    have h1 : ∀ k : Fin N,
        (∏ s ∈ boxes (μ k) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ k),
          ∏ sp ∈ boxes μ₀ \ boxes (μ k), bwt s sp) =
        ∏ ℓ : Fin N, if k ≤ ℓ then
          ∏ sp ∈ boxes (nextP ℓ) \ boxes (μ ℓ),
            ∏ s ∈ boxes (μ k) \ boxes (OMA.S_arxiv_1911_12787.prevPartition μ k), bwt s sp
        else 1 := fun k => by
      rw [← Finset.prod_filter, hup_union k]
      simp_rw [Finset.prod_biUnion (fun ℓ₁ _ ℓ₂ _ hne => hup_disj ℓ₁ ℓ₂ hne)]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun ℓ _ => Finset.prod_comm
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [← Finset.prod_filter, hdown_union ℓ]
    simp_rw [Finset.prod_biUnion (fun k₁ _ k₂ _ hne => hdown_disj k₁ k₂ hne)]
    exact Finset.prod_comm
  have hT_split : OMA.S_arxiv_1911_12787.factorT μ₀ (μ z0) =
      ∏ ℓ : Fin N, ∏ sp ∈ boxes (nextP ℓ) \ boxes (μ ℓ),
        (1 - varQ ^ (sp.1 : ℤ) * varT ^ (sp.2 : ℤ)) := by
    rw [hT, hup_union z0, Finset.prod_biUnion (fun ℓ₁ _ ℓ₂ _ hne => hup_disj ℓ₁ ℓ₂ hne)]
    have hall : (Finset.univ.filter fun ℓ : Fin N => z0 ≤ ℓ) = Finset.univ := by
      ext ℓ; simp [z0, Fin.le_def]
    rw [hall]
  rw [hhead, hT_split, hW_swap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun sp hsp => ?_
  obtain ⟨hsp_in, hsp_not⟩ := Finset.mem_sdiff.mp hsp
  have hspb := (mem_boxes_iff (nextP ℓ) sp).mp hsp_in
  have _ := hnext_part ℓ; have _ := hnext_sub ℓ
  -- Apply `psi_eq_corner_prod` at `q = varQ, t = varT, w = varQ ^ sp.1 * varT ^ sp.2`.
  have hpsi := psi_eq_corner_prod (q := varQ) (t := varT)
    (w := varQ ^ (sp.1 : ℤ) * varT ^ (sp.2 : ℤ)) (lam := μ ℓ)
    (fun a b hab => by
      rw [mul_mul_mul_comm, ← zpow_add₀ varQ_ne_zero, ← zpow_add₀ varT_ne_zero]
      refine lMon_ne_one fun heq => ?_
      have hae : a = sp.1 := by have := (Prod.mk.inj heq).1; omega
      have hbe : b = sp.2 := by have := (Prod.mk.inj heq).2; omega
      rcases hab with rfl | rfl | hbox
      · have := hspb.1; omega
      · have := hspb.2.1; omega
      · exact hsp_not (by rwa [hae, hbe] at hbox))
    (hpart ℓ)
  have hcombine : ∀ (a b : ℤ),
      varQ ^ a * varT ^ b * (varQ ^ (sp.1 : ℤ) * varT ^ (sp.2 : ℤ)) =
        varQ ^ ((sp.1 : ℤ) + a) * varT ^ ((sp.2 : ℤ) + b) := fun a b => by
    rw [mul_mul_mul_comm, ← zpow_add₀ varQ_ne_zero, ← zpow_add₀ varT_ne_zero,
      add_comm a, add_comm b]
  simp only [hcombine, sub_eq_add_neg] at hpsi
  simpa only [bwt, psiGen, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpsi

/-- Bijection between `nestedFlags` and the recursive sum `flagGen` -/
private lemma rawSum_eq_flagGen :
    ∀ (N : ℕ) (n : Fin (N + 1) → ℕ), Antitone n → ∀ (μ₀ : List ℕ), IsPartition μ₀ →
      (∀ k : Fin (N + 1), n k ≤ μ₀.sum) →
      let ks : List ℕ := List.ofFn fun i : Fin (N + 1) =>
        if hi : i.1 = 0 then n ⟨N, Nat.lt_succ_self N⟩
        else n ⟨N - i.1, by omega⟩ - n ⟨N + 1 - i.1, by omega⟩
      (∑ μ ∈ OMA.S_arxiv_1911_12787.nestedFlags (N + 1) n μ₀,
        ∏ k : Fin (N + 1),
          ∏ sp ∈ boxes (if hk : k.1 + 1 < N + 1 then μ ⟨k.1 + 1, hk⟩ else μ₀) \ boxes (μ k),
            psiGen varQ varT (μ k) sp) =
      flagGen varQ varT μ₀ ks
  | 0, n, _, μ₀, hμ₀, hn₀ => by
    simp only [List.ofFn_succ, Fin.val_zero, ↓reduceDIte, List.ofFn_zero,
      flagGen, mul_one]
    set S₁ := OMA.S_arxiv_1911_12787.nestedFlags 1 n μ₀
    set S₂ := (subPartitions μ₀).filter fun ν => (boxes μ₀ \ boxes ν).card = n ⟨0, by omega⟩
    refine Finset.sum_bij (fun μ _ => μ ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [S₁, OMA.S_arxiv_1911_12787.nestedFlags, Finset.mem_filter,
        Fintype.mem_piFinset] at hμ
      obtain ⟨hmem, hsum, _⟩ := hμ
      set z : Fin 1 := ⟨0, by omega⟩
      obtain ⟨hνp, hνsub⟩ := (mem_subPartitions_iff hμ₀ _).mp (hmem z)
      refine Finset.mem_filter.mpr ⟨hmem z, ?_⟩
      rw [Finset.card_sdiff_of_subset ((boxes_subset_iff hνp).mpr hνsub),
        card_boxes μ₀, card_boxes (μ z)]
      have hz_sum : (μ z).sum + n z = μ₀.sum := hsum z; change μ₀.sum - (μ z).sum = n z; omega
    · intro μ₁ _ μ₂ _ heq; funext k; fin_cases k; exact heq
    · intro ν hν
      obtain ⟨hνm, hνc⟩ := Finset.mem_filter.mp hν
      obtain ⟨hνp, hνsub⟩ := (mem_subPartitions_iff hμ₀ ν).mp hνm
      rw [Finset.card_sdiff_of_subset ((boxes_subset_iff hνp).mpr hνsub),
        card_boxes μ₀, card_boxes ν] at hνc
      have hle : ν.sum ≤ μ₀.sum := by
        rw [← card_boxes ν, ← card_boxes μ₀]
        exact Finset.card_le_card ((boxes_subset_iff hνp).mpr hνsub)
      have _ := hn₀ 0
      refine ⟨fun _ => ν, ?_, rfl⟩
      simp only [S₁, OMA.S_arxiv_1911_12787.nestedFlags, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun _ => hνm, fun k => by fin_cases k; change ν.sum + n ⟨0, _⟩ = μ₀.sum; omega,
        fun _ _ _ => ⟨le_rfl, fun _ _ => le_rfl⟩⟩
    · intro μ _
      rw [Fin.prod_univ_one]; simp
  | m + 1, n, hn, μ₀, hμ₀, hn₀ => by
    set last : Fin (m + 2) := Fin.last (m + 1)
    set nL : ℕ := n last
    set S₂ := (subPartitions μ₀).filter fun ν => (boxes μ₀ \ boxes ν).card = nL
    -- Decompose `ks = nL :: ks'`.
    let n' : Fin (m + 1) → ℕ := fun j => n j.castSucc - nL
    have hn' : Antitone n' := fun j₁ j₂ h12 => Nat.sub_le_sub_right (hn (Fin.castSucc_le_castSucc_iff.mpr h12)) nL
    have hks_cons : (List.ofFn fun i : Fin (m + 2) =>
        if hi : i.1 = 0 then n ⟨m + 1, Nat.lt_succ_self _⟩
        else n ⟨m + 1 - i.1, by omega⟩ - n ⟨m + 2 - i.1, by omega⟩) =
      nL :: List.ofFn fun j : Fin (m + 1) =>
        if hj : j.1 = 0 then n' ⟨m, Nat.lt_succ_self m⟩
        else n' ⟨m - j.1, by omega⟩ - n' ⟨m + 1 - j.1, by omega⟩ := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, nL, last]
      congr 1
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_ofFn, n', Fin.castSucc_mk]
      have hidx : idx < m + 1 := by simpa using h1
      by_cases hz : idx = 0
      · subst hz; rfl
      · simp only [hz, ↓reduceDIte]
        have hle1 : nL ≤ n ⟨m + 1 - idx, by omega⟩ :=
          hn (Fin.le_def.mpr (by simp [last]))
        have hle2 : n ⟨m + 1 - idx, by omega⟩ ≤ n ⟨m - idx, by omega⟩ :=
          hn (Fin.le_def.mpr (show m - idx ≤ m + 1 - idx by omega))
        have he1 : m + 1 - (idx + 1) = m - idx := by omega
        have he2 : m + 2 - (idx + 1) = m + 1 - idx := by omega
        have hf1 : (⟨m + 1 - (idx + 1), by omega⟩ : Fin (m + 2)) = ⟨m - idx, by omega⟩ :=
          Fin.ext he1
        have hf2 : (⟨m + 2 - (idx + 1), by omega⟩ : Fin (m + 2)) = ⟨m + 1 - idx, by omega⟩ :=
          Fin.ext he2
        rw [hf1, hf2]; omega
    dsimp only
    rw [hks_cons, flagGen]
    -- Fiber over `ν = μ last ∈ S₂` and apply recursion to `n'` and `ν`.
    have hsub_trans : ∀ {a b c : List ℕ}, IsPartition a → IsPartition b →
        SubPartition a b → SubPartition b c → SubPartition a c := fun ha hb hab hbc => by
      refine ⟨le_trans hab.1 hbc.1, fun j hj => ?_⟩
      exact le_trans (hab.2 j hj)
        (((subPartition_iff hb).mp hbc) j (Finset.mem_Icc.mp hj).1)
    have hbij : (∑ ν ∈ S₂,
        (∏ s ∈ boxes μ₀ \ boxes ν, psiGen varQ varT ν s) *
          ∑ μ' ∈ OMA.S_arxiv_1911_12787.nestedFlags (m + 1) n' ν,
            ∏ j : Fin (m + 1),
              ∏ sp ∈ boxes (if hj : j.1 + 1 < m + 1 then μ' ⟨j.1 + 1, hj⟩ else ν) \ boxes (μ' j),
                psiGen varQ varT (μ' j) sp) =
        ∑ μ ∈ OMA.S_arxiv_1911_12787.nestedFlags (m + 2) n μ₀,
          ∏ k : Fin (m + 2),
            ∏ sp ∈ boxes (if hk : k.1 + 1 < m + 2 then μ ⟨k.1 + 1, hk⟩ else μ₀) \ boxes (μ k),
              psiGen varQ varT (μ k) sp := by
      simp_rw [Finset.mul_sum]
      have hsig := (Finset.sum_sigma S₂
        (fun ν => OMA.S_arxiv_1911_12787.nestedFlags (m + 1) n' ν)
        (fun p : (ν : List ℕ) × (Fin (m + 1) → List ℕ) =>
          (∏ s ∈ boxes μ₀ \ boxes p.1, psiGen varQ varT p.1 s) *
          ∏ j : Fin (m + 1),
            ∏ sp ∈ boxes (if hj : j.1 + 1 < m + 1 then p.2 ⟨j.1 + 1, hj⟩ else p.1) \ boxes (p.2 j),
              psiGen varQ varT (p.2 j) sp)).symm
      rw [hsig]
      refine Finset.sum_bij (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
      · rintro ⟨ν, μ'⟩ hp
        simp only [Finset.mem_sigma, S₂, OMA.S_arxiv_1911_12787.nestedFlags,
          Finset.mem_filter, Fintype.mem_piFinset] at hp ⊢
        obtain ⟨⟨hνm, hνc⟩, hμ'm, hμ's, hμ'mono⟩ := hp
        obtain ⟨hνp, hνsub⟩ := (mem_subPartitions_iff hμ₀ ν).mp hνm
        have hν_sum : ν.sum + nL = μ₀.sum := by
          have hsub_b := (boxes_subset_iff hνp).mpr hνsub
          have hle_s : ν.sum ≤ μ₀.sum := by
            rw [← card_boxes ν, ← card_boxes μ₀]; exact Finset.card_le_card hsub_b
          rw [Finset.card_sdiff_of_subset hsub_b, card_boxes μ₀, card_boxes ν] at hνc
          omega
        refine ⟨fun k => ?_, fun k => ?_, fun j k hjk => ?_⟩
        · refine Fin.lastCases (by simpa using hνm) (fun j => ?_) k
          simp only [Fin.snoc_castSucc]
          obtain ⟨hjp, hjsub⟩ := (mem_subPartitions_iff hνp _).mp (hμ'm j)
          exact (mem_subPartitions_iff hμ₀ _).mpr ⟨hjp, hsub_trans hjp hνp hjsub hνsub⟩
        · refine Fin.lastCases (by simpa [last, nL] using hν_sum) (fun j => ?_) k
          simp only [Fin.snoc_castSucc]
          have hsj := hμ's j
          have hge : nL ≤ n j.castSucc := hn (Fin.le_last j.castSucc)
          dsimp only [n'] at hsj; omega
        · revert hjk
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro _
            refine Fin.lastCases (by simp; exact ⟨le_rfl, fun _ _ => le_rfl⟩) (fun j' => ?_) j
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact ((mem_subPartitions_iff hνp _).mp (hμ'm j')).2
          · refine Fin.lastCases
              (fun h => False.elim (absurd h (Fin.not_le.mpr (Fin.castSucc_lt_last k'))))
              (fun j' h => ?_) j
            simp only [Fin.snoc_castSucc]
            exact hμ'mono j' k' (Fin.castSucc_le_castSucc_iff.mp h)
      · rintro ⟨ν₁, μ₁⟩ _ ⟨ν₂, μ₂⟩ _ heq
        have hν : ν₁ = ν₂ := by
          simpa using congr_fun heq (Fin.last (m + 1))
        subst hν
        congr 1; funext j
        simpa using congr_fun heq j.castSucc
      · intro μ hμ
        simp only [OMA.S_arxiv_1911_12787.nestedFlags, Finset.mem_filter,
          Fintype.mem_piFinset] at hμ
        obtain ⟨hμm, hμs, hμmono⟩ := hμ
        set ν := μ (Fin.last (m + 1))
        set μ' : Fin (m + 1) → List ℕ := fun j => μ j.castSucc
        obtain ⟨hνp, hνsub⟩ := (mem_subPartitions_iff hμ₀ ν).mp (hμm _)
        have hν_sum : ν.sum + nL = μ₀.sum := hμs last
        refine ⟨⟨ν, μ'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hμm _, ?_⟩, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset ((boxes_subset_iff hνp).mpr hνsub),
            card_boxes μ₀, card_boxes ν]; omega
        · simp only [OMA.S_arxiv_1911_12787.nestedFlags, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun j => (mem_subPartitions_iff hνp _).mpr
              ⟨((mem_subPartitions_iff hμ₀ _).mp (hμm j.castSucc)).1,
                hμmono j.castSucc (Fin.last (m + 1)) (Fin.le_last _)⟩,
            fun j => by have := hμs j.castSucc; have : nL ≤ n j.castSucc := hn (Fin.le_last _); dsimp only [μ', n']; omega,
            fun j k hjk => hμmono j.castSucc k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hjk)⟩
        · ext k; refine Fin.lastCases (by simp [ν]) (fun j => by simp [μ']) k
      · rintro ⟨ν, μ'⟩ _
        dsimp only
        symm
        rw [Fin.prod_univ_castSucc, mul_comm]
        refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
        · have hnl : ¬ (Fin.last (m + 1)).1 + 1 < m + 2 := by rw [Fin.val_last]; omega
          rw [dif_neg hnl, Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          by_cases hj : j.1 + 1 < m + 1
          · have hj2 : j.1 + 1 < m + 2 := by omega
            rw [dif_pos hj, dif_pos hj2]
            have hcast : (⟨j.1 + 1, hj2⟩ : Fin (m + 2)) = (⟨j.1 + 1, hj⟩ : Fin (m + 1)).castSucc :=
              rfl
            rw [hcast, Fin.snoc_castSucc]
          · have hj_eq : j.1 = m := by omega
            have hj2 : j.1 + 1 < m + 2 := by omega
            rw [dif_neg hj, dif_pos hj2]
            have hlast : (⟨j.1 + 1, hj2⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
              Fin.ext (by simp; omega)
            rw [hlast, Fin.snoc_last]
    rw [← hbij]
    refine Finset.sum_congr rfl fun ν hν => ?_
    obtain ⟨hνm, hνc⟩ := Finset.mem_filter.mp hν
    obtain ⟨hνp, hνsub⟩ := (mem_subPartitions_iff hμ₀ ν).mp hνm
    have hν_sum : ν.sum + nL = μ₀.sum := by
      have hsub_b := (boxes_subset_iff hνp).mpr hνsub
      have hle_s : ν.sum ≤ μ₀.sum := by
        rw [← card_boxes ν, ← card_boxes μ₀]; exact Finset.card_le_card hsub_b
      rw [Finset.card_sdiff_of_subset hsub_b, card_boxes μ₀, card_boxes ν] at hνc
      omega
    congr 1
    exact rawSum_eq_flagGen m n' hn' ν hνp fun j => by
      have := hn₀ j.castSucc; dsimp only [n']; omega

private theorem main_proof (N : ℕ) (hN : 1 ≤ N) (n₀ : ℕ) (n : Fin N → ℕ)
    (hn₀ : ∀ k : Fin N, n k ≤ n₀) (hn : Antitone n)
    (μ₀ : List ℕ) (hμ₀ : IsPartition μ₀) (hsize : μ₀.sum = n₀) :
    ∃ Q : MvPolynomial (Fin 2) ℤ,
      nestedEulerNumerator N n μ₀ =
        algebraMap (MvPolynomial (Fin 2) ℤ) RatFuncQT Q / (1 - varQ * varT) ^ N := by
  cases N with
  | zero => omega
  | succ M =>
    have hn_le : ∀ k : Fin (M + 1), n k ≤ μ₀.sum := fun k => hsize ▸ hn₀ k
    let ks : List ℕ := List.ofFn fun i : Fin (M + 1) =>
      if hi : i.1 = 0 then n ⟨M, Nat.lt_succ_self M⟩
      else n ⟨M - i.1, by omega⟩ - n ⟨M + 1 - i.1, by omega⟩
    obtain ⟨Q, hQ⟩ := flagGen_poly hμ₀ ks
    refine ⟨Q, ?_⟩
    unfold nestedEulerNumerator
    congr 1
    have hsum_eq :
        (∑ μ ∈ nestedFlags (M + 1) n μ₀,
          factorT μ₀ (((List.finRange (M + 1)).map μ).headD []) * factorW (M + 1) μ₀ μ) =
        ∑ μ ∈ nestedFlags (M + 1) n μ₀,
          ∏ k : Fin (M + 1),
            ∏ sp ∈ boxes (if hk : k.1 + 1 < M + 1 then μ ⟨k.1 + 1, hk⟩ else μ₀) \ boxes (μ k),
              psiGen varQ varT (μ k) sp := by
      refine Finset.sum_congr rfl fun μ hμ => ?_
      simp only [nestedFlags, Finset.mem_filter, Fintype.mem_piFinset] at hμ
      obtain ⟨hmem, _, hmono⟩ := hμ
      exact summand_eq_skew_prod hN hμ₀
        (fun k => ((mem_subPartitions_iff hμ₀ _).mp (hmem k)).1)
        (fun k => ((mem_subPartitions_iff hμ₀ _).mp (hmem k)).2)
        hmono
    rw [hsum_eq, rawSum_eq_flagGen M n hn μ₀ hμ₀ hn_le]
    exact hQ

end OMA_arxiv_1911_12787

/-- Proof of the Bonelli–Fasola–Tanzini polynomiality conjecture
(arXiv:1911.12787, Conjecture 1). -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12787.main :=
  OMA_arxiv_1911_12787.main_proof
