import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Classical in
private noncomputable def edgeDeg (γ : List E) (z : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum

open Classical in
private noncomputable def edgeCount (γ : List E) (x y : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum

open Classical in
private noncomputable def droppedEdgeCount (γ γ' : List E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if edgeCount γ' p.1 p.2 = 0 then 1 else 0).sum

open Classical in
private def droppedVerts (γ γ' : List E) : Set E :=
  {u : E | ∃ p ∈ γ.zip γ.tail, edgeCount γ' p.1 p.2 = 0 ∧ (u = p.1 ∨ u = p.2)}

private lemma direction_norm_eq_one {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma direction_swap (a b : E) : direction b a = -direction a b := by
  simp only [direction]
  rw [← neg_sub b a, norm_neg, smul_neg]

private lemma smul_direction {a b : E} (h : a ≠ b) : ‖b - a‖ • direction a b = b - a := by
  have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  simp only [direction, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma mem_of_mem_zip_tail {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.zip l.tail) : p.1 ∈ l ∧ p.2 ∈ l := by
  have h1 := List.of_mem_zip hp
  exact ⟨h1.1, List.mem_of_mem_tail h1.2⟩

private lemma force_nil (z : E) : force [] z = 0 := by
  classical
  simp [force]

private lemma force_singleton (a z : E) : force [a] z = 0 := by
  classical
  simp [force]

private lemma force_cons_cons (a b : E) (l : List E) (z : E) :
    force (a :: b :: l) z =
      (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b) +
        force (b :: l) z := by
  classical
  simp only [force, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

private lemma edgeCount_symm (l : List E) (x y : E) : edgeCount l x y = edgeCount l y x := by
  classical
  simp only [edgeCount]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h : (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)
  · have h' : (p.1 = y ∧ p.2 = x) ∨ (p.1 = x ∧ p.2 = y) := h.symm
    simp [h, h']
  · have h' : ¬ ((p.1 = y ∧ p.2 = x) ∨ (p.1 = x ∧ p.2 = y)) := fun hc => h hc.symm
    simp [h, h']

private lemma edgeCount_cons_cons (a b : E) (l : List E) (x y : E) :
    edgeCount (a :: b :: l) x y =
      (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0) + edgeCount (b :: l) x y := by
  classical
  simp only [edgeCount, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

private lemma edgeCount_eq_zero_of_not_mem {l : List E} {x y : E} (hx : x ∉ l) :
    edgeCount l x y = 0 := by
  classical
  simp only [edgeCount]
  apply List.sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  have hm := mem_of_mem_zip_tail hp
  have h1 : p.1 ≠ x := fun h => hx (h ▸ hm.1)
  have h2 : p.2 ≠ x := fun h => hx (h ▸ hm.2)
  simp [h1, h2]

private lemma edgeCount_le_one_of_nodup {l : List E} (hnd : l.Nodup) (x y : E) :
    edgeCount l x y ≤ 1 := by
  classical
  induction l with
  | nil => simp [edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeCount]
    | cons b tl =>
      have hnd1 := List.nodup_cons.mp hnd
      have ha_not : a ∉ b :: tl := hnd1.1
      have hih := ih hnd1.2
      rw [edgeCount_cons_cons]
      by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      · rw [if_pos h]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [edgeCount_eq_zero_of_not_mem ha_not]
        · rw [edgeCount_symm, edgeCount_eq_zero_of_not_mem ha_not]
      · rw [if_neg h, zero_add]
        exact hih

private lemma edgeCount_pos_iff_mem_zip {l : List E} (x y : E) :
    0 < edgeCount l x y ↔ (x, y) ∈ l.zip l.tail ∨ (y, x) ∈ l.zip l.tail := by
  classical
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have h0 : edgeCount l x y = 0 := by
      simp only [edgeCount]
      apply List.sum_eq_zero
      intro v hv
      rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
      have hcond : ¬ ((p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · apply hnot.1; cases p; simp only at h1 h2; subst h1; subst h2; exact hp
        · apply hnot.2; cases p; simp only at h1 h2; subst h1; subst h2; exact hp
      simp [hcond]
    omega
  · rintro (h | h)
    · have h1 : (1 : ℕ) ∈ (l.zip l.tail).map (fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0) :=
        List.mem_map.mpr ⟨(x, y), h, by simp⟩
      have hle := List.le_sum_of_mem h1
      change 1 ≤ edgeCount l x y at hle
      omega
    · have h1 : (1 : ℕ) ∈ (l.zip l.tail).map (fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0) :=
        List.mem_map.mpr ⟨(y, x), h, by simp⟩
      have hle := List.le_sum_of_mem h1
      change 1 ≤ edgeCount l x y at hle
      omega

private lemma edgeDeg_eq_sum_edgeCount {l : List E} (hl : IsRope l) {S : Finset E}
    (hS : ∀ x ∈ l, x ∈ S) {v : E} (_hv : v ∈ S) :
    edgeDeg l v = ∑ u ∈ S.erase v, edgeCount l u v := by
  classical
  induction l with
  | nil => simp [edgeDeg, edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeDeg, edgeCount]
    | cons b tl =>
      have hab : a ≠ b := hl 0 (by simp)
      have htl : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
      have hStl : ∀ x ∈ b :: tl, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
      have hih := ih htl hStl
      have hstep : edgeDeg (a :: b :: tl) v = (if v = a ∨ v = b then 1 else 0) + edgeDeg (b :: tl) v := by
        simp [edgeDeg]
      rw [hstep, hih]
      have hsum_step : ∑ u ∈ S.erase v, edgeCount (a :: b :: tl) u v =
          (∑ u ∈ S.erase v, if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0) +
          ∑ u ∈ S.erase v, edgeCount (b :: tl) u v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        exact edgeCount_cons_cons a b tl u v
      rw [hsum_step]
      congr 1
      by_cases hva : v = a
      · subst hva
        have hb_mem : b ∈ S.erase v := Finset.mem_erase.mpr ⟨hab.symm, hS b (by simp)⟩
        have hconv : ∑ u ∈ S.erase v, (if (v = u ∧ b = v) ∨ (v = v ∧ b = u) then (1 : ℕ) else 0) =
            ∑ u ∈ S.erase v, if u = b then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hub : u = b
          · subst hub; simp
          · have hbu : b ≠ u := Ne.symm hub
            simp [hub, hbu, hab.symm]
        rw [hconv, Finset.sum_ite_eq']
        simp [hb_mem]
      · by_cases hvb : v = b
        · subst hvb
          have ha_mem : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hab, hS a (by simp)⟩
          have hconv : ∑ u ∈ S.erase v, (if (a = u ∧ v = v) ∨ (a = v ∧ v = u) then (1 : ℕ) else 0) =
              ∑ u ∈ S.erase v, if u = a then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hua : u = a
            · subst hua; simp
            · have hau : a ≠ u := Ne.symm hua
              simp [hua, hau, hab]
          rw [hconv, Finset.sum_ite_eq']
          simp [ha_mem]
        · have hzero : ∑ u ∈ S.erase v, (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then (1 : ℕ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            have hav : a ≠ v := Ne.symm hva
            have hbv : b ≠ v := Ne.symm hvb
            simp [hav, hbv]
          rw [hzero]
          simp [hva, hvb]

private lemma force_eq_sum_edgeCount {l : List E} (hl : IsRope l) {S : Finset E}
    (hS : ∀ x ∈ l, x ∈ S) {v : E} (_hv : v ∈ S) :
    force l v = ∑ u ∈ S.erase v, (edgeCount l u v : ℝ) • direction u v := by
  classical
  induction l with
  | nil => simp [force_nil, edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [force_singleton, edgeCount]
    | cons b tl =>
      have hab : a ≠ b := hl 0 (by simp)
      have htl : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
      have hStl : ∀ x ∈ b :: tl, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
      have hih := ih htl hStl
      rw [force_cons_cons, hih]
      have hsum_step : ∑ u ∈ S.erase v, (edgeCount (a :: b :: tl) u v : ℝ) • direction u v =
          (∑ u ∈ S.erase v, ((if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then (1 : ℝ) else 0) • direction u v)) +
          ∑ u ∈ S.erase v, (edgeCount (b :: tl) u v : ℝ) • direction u v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [edgeCount_cons_cons, Nat.cast_add, add_smul]
        congr 1
        split_ifs <;> simp
      rw [hsum_step]
      congr 1
      by_cases hva : v = a
      · subst hva
        have hb_mem : b ∈ S.erase v := Finset.mem_erase.mpr ⟨hab.symm, hS b (by simp)⟩
        have hconv : ∑ u ∈ S.erase v, ((if (v = u ∧ b = v) ∨ (v = v ∧ b = u) then (1 : ℝ) else 0) • direction u v) =
            ∑ u ∈ S.erase v, if u = b then direction u v else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hub : u = b
          · subst hub; simp
          · have hbu : b ≠ u := Ne.symm hub
            simp [hub, hbu, hab.symm]
        rw [hconv, Finset.sum_ite_eq']
        simp only [hb_mem, ↓reduceIte, hab, zero_sub, neg_smul, one_smul]
        rw [direction_swap, neg_neg]
      · by_cases hvb : v = b
        · subst hvb
          have ha_mem : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hab, hS a (by simp)⟩
          have hconv : ∑ u ∈ S.erase v, ((if (a = u ∧ v = v) ∨ (a = v ∧ v = u) then (1 : ℝ) else 0) • direction u v) =
              ∑ u ∈ S.erase v, if u = a then direction u v else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hua : u = a
            · subst hua; simp
            · have hau : a ≠ u := Ne.symm hua
              simp [hua, hau, hab]
          rw [hconv, Finset.sum_ite_eq']
          simp [ha_mem, hab.symm]
        · have hzero : ∑ u ∈ S.erase v, ((if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then (1 : ℝ) else 0) • direction u v) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            have hav : a ≠ v := Ne.symm hva
            have hbv : b ≠ v := Ne.symm hvb
            simp [hav, hbv]
          rw [hzero]
          simp [hva, hvb]

private lemma droppedVerts_eq_finset (γ γ' : List E) :
    ∃ U : Finset E, (U : Set E) = droppedVerts γ γ' ∧ U.card ≤ 2 * droppedEdgeCount γ γ' := by
  classical
  have aux : ∀ (es : List (E × E)),
      ∃ U : Finset E,
        (∀ u, u ∈ U ↔ ∃ p ∈ es, edgeCount γ' p.1 p.2 = 0 ∧ (u = p.1 ∨ u = p.2)) ∧
        U.card ≤ 2 * (es.map fun p => if edgeCount γ' p.1 p.2 = 0 then 1 else 0).sum := by
    intro es
    induction es with
    | nil =>
      refine ⟨∅, ?_, by simp⟩
      intro u; simp
    | cons p rest ih =>
      rcases ih with ⟨U, hU_iff, hU_card⟩
      by_cases h0 : edgeCount γ' p.1 p.2 = 0
      · refine ⟨insert p.1 (insert p.2 U), ?_, ?_⟩
        · intro u
          simp only [Finset.mem_insert, hU_iff, List.mem_cons]
          constructor
          · rintro (rfl | rfl | ⟨q, hq, hq0, hu⟩)
            · exact ⟨p, Or.inl rfl, h0, Or.inl rfl⟩
            · exact ⟨p, Or.inl rfl, h0, Or.inr rfl⟩
            · exact ⟨q, Or.inr hq, hq0, hu⟩
          · rintro ⟨q, rfl | hq, hq0, hu⟩
            · rcases hu with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨q, hq, hq0, hu⟩)
        · simp only [List.map_cons, List.sum_cons, h0, ↓reduceIte]
          have h1 : (insert p.1 (insert p.2 U)).card ≤ (insert p.2 U).card + 1 := Finset.card_insert_le _ _
          have h2 : (insert p.2 U).card ≤ U.card + 1 := Finset.card_insert_le _ _
          omega
      · refine ⟨U, ?_, ?_⟩
        · intro u
          simp only [hU_iff, List.mem_cons]
          constructor
          · rintro ⟨q, hq, hq0, hu⟩
            exact ⟨q, Or.inr hq, hq0, hu⟩
          · rintro ⟨q, rfl | hq, hq0, hu⟩
            · exact absurd hq0 h0
            · exact ⟨q, hq, hq0, hu⟩
        · simp only [List.map_cons, List.sum_cons, h0, ↓reduceIte, zero_add]
          exact hU_card
  obtain ⟨U, hU_iff, hU_card⟩ := aux (γ.zip γ.tail)
  refine ⟨U, ?_, hU_card⟩
  ext u
  exact hU_iff u

private lemma coplanar_of_mem_span_two {a b c d : E}
    (h : d - a ∈ Submodule.span ℝ ({b - a, c - a} : Set E)) :
    Coplanar ℝ ({a, b, c, d} : Set E) := by
  rw [coplanar_iff_finrank_le_two]
  have hle : vectorSpan ℝ ({a, b, c, d} : Set E) ≤ Submodule.span ℝ ({b - a, c - a} : Set E) := by
    rw [vectorSpan_def, Submodule.span_le]
    intro v hv
    rcases Set.mem_vsub.mp hv with ⟨p, hp, q, hq, rfl⟩
    have hmem : ∀ x ∈ ({a, b, c, d} : Set E), x - a ∈ Submodule.span ℝ ({b - a, c - a} : Set E) := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact h
    have hsub : p -ᵥ q = (p - a) - (q - a) := by simp [vsub_eq_sub]
    rw [hsub]
    exact Submodule.sub_mem _ (hmem p hp) (hmem q hq)
  calc Module.finrank ℝ (vectorSpan ℝ ({a, b, c, d} : Set E))
      ≤ Module.finrank ℝ (Submodule.span ℝ ({b - a, c - a} : Set E)) := Submodule.finrank_mono hle
    _ ≤ (({b - a, c - a} : Finset E) : Set E).toFinset.card := by
        rw [show ({b - a, c - a} : Set E) = ↑({b - a, c - a} : Finset E) by simp]
        exact finrank_span_le_card (R := ℝ) (({b - a, c - a} : Finset E) : Set E)
    _ ≤ 2 := by
        have htf : (({b - a, c - a} : Finset E) : Set E).toFinset = ({b - a, c - a} : Finset E) := by
          ext x; simp
        rw [htf]
        exact Finset.card_le_two

private lemma collinear_of_sub_eq_smul {a b c : E} {t : ℝ} (h : c - a = t • (b - a)) :
    Collinear ℝ ({a, b, c} : Set E) := by
  rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set E) by simp)]
  refine ⟨b - a, ?_⟩
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t, by rw [vadd_eq_add, ← h]; abel⟩

private lemma linearIndependent_of_not_coplanar {a b c d : E}
    (hnc : ¬ Coplanar ℝ ({a, b, c, d} : Set E)) :
    LinearIndependent ℝ ![b - a, c - a, d - a] := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  rw [Fin.sum_univ_three] at hsum
  change g 0 • (b - a) + g 1 • (c - a) + g 2 • (d - a) = 0 at hsum
  have hg2 : g 2 = 0 := by
    by_contra hne
    apply hnc
    apply coplanar_of_mem_span_two
    have hd : d - a = (-(g 0 / g 2)) • (b - a) + (-(g 1 / g 2)) • (c - a) := by
      have h1 : g 2 • (d - a) = -(g 0 • (b - a)) + -(g 1 • (c - a)) := by
        have := eq_neg_of_add_eq_zero_right hsum
        rw [this]; abel
      have h2 := congrArg ((g 2)⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_add, smul_neg] at h2
      rw [h2]
      simp only [neg_smul, div_eq_inv_mul]
    rw [hd]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hg1 : g 1 = 0 := by
    by_contra hne
    apply hnc
    have hset : ({a, b, c, d} : Set E) = {a, b, d, c} := by ext x; simp; tauto
    rw [hset]
    apply coplanar_of_mem_span_two
    rw [hg2, zero_smul, add_zero] at hsum
    have hc : c - a = (-(g 0 / g 1)) • (b - a) := by
      have h1 : g 1 • (c - a) = -(g 0 • (b - a)) := eq_neg_of_add_eq_zero_right hsum
      have h2 := congrArg ((g 1)⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg] at h2
      rw [h2]
      simp only [neg_smul, div_eq_inv_mul]
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hg0 : g 0 = 0 := by
    by_contra hne
    apply hnc
    have hset : ({a, b, c, d} : Set E) = {a, c, d, b} := by ext x; simp; tauto
    rw [hset]
    apply coplanar_of_mem_span_two
    rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hsum
    have hb : b - a = 0 := (smul_eq_zero.mp hsum).resolve_left hne
    rw [hb]
    exact Submodule.zero_mem _
  intro i
  fin_cases i <;> assumption

private lemma sum_eq_zero_of_card_le_three_generic {S : Finset E}
    (hcol : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set E))
    (hnc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ Coplanar ℝ ({a, b, c, d} : Set E))
    {v : E} (hv : v ∈ S) {P : Finset E} (hPsub : P ⊆ S.erase v) (hPcard : P.card ≤ 3)
    {c : E → ℝ} (hsum : ∑ u ∈ P, c u • (v - u) = 0) :
    ∀ u ∈ P, c u = 0 := by
  classical
  have hcases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · intro u hu
    rw [Finset.card_eq_zero.mp h0] at hu
    exact absurd hu (Finset.notMem_empty u)
  · obtain ⟨u1, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hsum
    have hu1_ne : u1 ≠ v := (Finset.mem_erase.mp (hPsub (Finset.mem_singleton_self u1))).1
    have hne : v - u1 ≠ 0 := sub_ne_zero.mpr hu1_ne.symm
    have hc0 : c u1 = 0 := (smul_eq_zero.mp hsum).resolve_right hne
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact hc0
  · obtain ⟨u1, u2, h12, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair h12] at hsum
    have hm1 := Finset.mem_erase.mp (hPsub (show u1 ∈ ({u1, u2} : Finset E) by simp))
    have hm2 := Finset.mem_erase.mp (hPsub (show u2 ∈ ({u1, u2} : Finset E) by simp))
    have hc2 : c u2 = 0 := by
      by_contra hne2
      apply hcol v hv u1 hm1.2 u2 hm2.2 hm1.1.symm hm2.1.symm h12
      apply collinear_of_sub_eq_smul (t := -(c u1 / c u2))
      have h1' : c u2 • (u2 - v) = -(c u1 • (u1 - v)) := by
        have hneg : c u1 • (u1 - v) + c u2 • (u2 - v) = 0 := by
          have := congrArg Neg.neg hsum
          simp only [neg_add, neg_zero] at this
          convert this using 1
          rw [← smul_neg, ← smul_neg, neg_sub, neg_sub]
        exact eq_neg_of_add_eq_zero_right hneg
      have h2' := congrArg ((c u2)⁻¹ • ·) h1'
      simp only [smul_smul, inv_mul_cancel₀ hne2, one_smul, smul_neg] at h2'
      rw [h2', neg_smul, div_eq_inv_mul]
    rw [hc2, zero_smul, add_zero] at hsum
    have hc1 : c u1 = 0 := (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hm1.1.symm)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · obtain ⟨u1, u2, u3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    have hm1 := Finset.mem_erase.mp (hPsub (show u1 ∈ ({u1, u2, u3} : Finset E) by simp))
    have hm2 := Finset.mem_erase.mp (hPsub (show u2 ∈ ({u1, u2, u3} : Finset E) by simp))
    have hm3 := Finset.mem_erase.mp (hPsub (show u3 ∈ ({u1, u2, u3} : Finset E) by simp))
    have hli := linearIndependent_of_not_coplanar
      (hnc v hv u1 hm1.2 u2 hm2.2 u3 hm3.2 hm1.1.symm hm2.1.symm hm3.1.symm h12 h13 h23)
    have hsum' : c u1 • (u1 - v) + c u2 • (u2 - v) + c u3 • (u3 - v) = 0 := by
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum
      have hneg := congrArg Neg.neg hsum
      simp only [neg_add, neg_zero] at hneg
      rw [← smul_neg, ← smul_neg, ← smul_neg, neg_sub, neg_sub, neg_sub] at hneg
      rw [← add_assoc] at hneg
      exact hneg
    have hzero := Fintype.linearIndependent_iff.mp hli ![c u1, c u2, c u3] (by
      rw [Fin.sum_univ_three]
      exact hsum')
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hzero 0
    · exact hzero 1
    · exact hzero 2

private lemma card_pos_ge_four_of_sum_smul_sub_eq_zero {S : Finset E}
    (hcol : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set E))
    (hnc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ Coplanar ℝ ({a, b, c, d} : Set E))
    {v : E} (hv : v ∈ S) {c : E → ℝ}
    (hc_nn : ∀ u ∈ S.erase v, 0 ≤ c u)
    (hsum : ∑ u ∈ S.erase v, c u • (v - u) = 0)
    (hne : ∃ u ∈ S.erase v, 0 < c u) :
    4 ≤ ((S.erase v).filter (fun u => 0 < c u)).card := by
  classical
  set P := (S.erase v).filter (fun u => 0 < c u)
  by_contra hlt
  have hle3 : P.card ≤ 3 := by omega
  have hsumP : ∑ u ∈ P, c u • (v - u) = 0 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu huP
    have hnot : ¬ (0 < c u) := fun hpos => huP (Finset.mem_filter.mpr ⟨hu, hpos⟩)
    have h0 : c u = 0 := le_antisymm (not_lt.mp hnot) (hc_nn u hu)
    simp [h0]
  have hall0 := sum_eq_zero_of_card_le_three_generic hcol hnc hv (Finset.filter_subset _ _) hle3 hsumP
  rcases hne with ⟨u0, hu0, hpos0⟩
  have h0 := hall0 u0 (Finset.mem_filter.mpr ⟨hu0, hpos0⟩)
  linarith

private lemma nodup_edge_index_diff {γ : List E} (hnd : γ.Nodup) {x y : E}
    {ix iy : ℕ} (hix : ix < γ.length) (hiy : iy < γ.length)
    (hx : γ[ix] = x) (hy : γ[iy] = y) (hed : 0 < edgeCount γ x y) :
    ix + 1 = iy ∨ iy + 1 = ix := by
  rcases (edgeCount_pos_iff_mem_zip x y).mp hed with hp | hp
  · rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨k, hk, hget⟩
    simp only [List.length_zip, List.length_tail] at hk
    have hk1 : k + 1 < γ.length := by omega
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
    have e1 := hnd.getElem_inj_iff.mp (hget.1.trans hx.symm)
    have e2 := hnd.getElem_inj_iff.mp (hget.2.trans hy.symm)
    omega
  · rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨k, hk, hget⟩
    simp only [List.length_zip, List.length_tail] at hk
    have hk1 : k + 1 < γ.length := by omega
    simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
    have e1 := hnd.getElem_inj_iff.mp (hget.1.trans hy.symm)
    have e2 := hnd.getElem_inj_iff.mp (hget.2.trans hx.symm)
    omega

private lemma no_triangle_in_nodup {γ : List E} (hnd : γ.Nodup)
    {x y z : E} (hx : x ∈ γ) (hy : y ∈ γ) (hz : z ∈ γ)
    (hxy : 0 < edgeCount γ x y) (hyz : 0 < edgeCount γ y z) (hzx : 0 < edgeCount γ z x) :
    False := by
  obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem hz
  have d1 := nodup_edge_index_diff hnd hix hiy rfl rfl hxy
  have d2 := nodup_edge_index_diff hnd hiy hiz rfl rfl hyz
  have d3 := nodup_edge_index_diff hnd hiz hix rfl rfl hzx
  omega

private lemma no_three_neighbors_in_nodup {γ : List E} (hnd : γ.Nodup)
    {v u1 u2 u3 : E} (hv : v ∈ γ) (h1 : u1 ∈ γ) (h2 : u2 ∈ γ) (h3 : u3 ∈ γ)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (he1 : 0 < edgeCount γ u1 v) (he2 : 0 < edgeCount γ u2 v) (he3 : 0 < edgeCount γ u3 v) :
    False := by
  obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem h2
  obtain ⟨i3, hi3, rfl⟩ := List.getElem_of_mem h3
  have d1 := nodup_edge_index_diff hnd hi1 hiv rfl rfl he1
  have d2 := nodup_edge_index_diff hnd hi2 hiv rfl rfl he2
  have d3 := nodup_edge_index_diff hnd hi3 hiv rfl rfl he3
  have ne12 : i1 ≠ i2 := fun h => h12 (by subst h; rfl)
  have ne13 : i1 ≠ i3 := fun h => h13 (by subst h; rfl)
  have ne23 : i2 ≠ i3 := fun h => h23 (by subst h; rfl)
  omega

private lemma edgeCount_gamma_at_last_eq_zero {γ : List E} (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) {u : E} (hu : u ∈ γ)
    (hne : u ≠ γ[γ.length - 2]'(by omega)) :
    edgeCount γ u (γ[γ.length - 1]'(by omega)) = 0 := by
  by_contra hne0
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
  have d := nodup_edge_index_diff hgen.1 hiu (by omega) rfl rfl (Nat.pos_of_ne_zero hne0)
  have hiu_eq : iu = γ.length - 2 := by omega
  subst hiu_eq
  exact hne rfl

private lemma edgeCount_gamma_at_zero_eq_zero {γ : List E} (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) {u : E} (hu : u ∈ γ)
    (hne : u ≠ γ[1]'(by omega)) :
    edgeCount γ u (γ[0]'(by omega)) = 0 := by
  by_contra hne0
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
  have d := nodup_edge_index_diff hgen.1 hiu (by omega) rfl rfl (Nat.pos_of_ne_zero hne0)
  have hiu_eq : iu = 1 := by omega
  subst hiu_eq
  exact hne rfl

private lemma edgeDeg_gamma_last {γ : List E} (hγ : IsRope γ) (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) :
    edgeDeg γ (γ[γ.length - 1]'(by omega)) = 1 := by
  classical
  set e := γ[γ.length - 1]'(by omega)
  set S := γ.toFinset
  have heS : e ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  rw [edgeDeg_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) heS]
  have hp_mem : γ[γ.length - 2]'(by omega) ∈ S.erase e := by
    refine Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (List.getElem_mem _)⟩
    intro heq
    have := hgen.1.getElem_inj_iff.mp heq
    omega
  rw [Finset.sum_eq_single (γ[γ.length - 2]'(by omega))]
  · have hpos : 0 < edgeCount γ (γ[γ.length - 2]'(by omega)) e := by
      rw [edgeCount_pos_iff_mem_zip]
      left
      rw [List.mem_iff_getElem]
      refine ⟨γ.length - 2, by simp; omega, ?_⟩
      have e1 : γ.length - 2 + 1 = γ.length - 1 := by omega
      simp [List.getElem_zip, List.getElem_tail, e, e1]
    have hle1 := edgeCount_le_one_of_nodup hgen.1 (γ[γ.length - 2]'(by omega)) e
    omega
  · intro u hu hne
    exact edgeCount_gamma_at_last_eq_zero hgen hge2 (List.mem_toFinset.mp (Finset.mem_erase.mp hu).2) hne
  · intro hnm
    exact absurd hp_mem hnm

private lemma tail_pos_nbrs_and_deg_ge_six {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    (hsub : ∀ x ∈ γ', x ∈ γ)
    (hlast4 : 4 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)))
    (hlast_even : edgeDeg γ' (γ[γ.length - 1]'(by omega)) % 2 = 0)
    (htail_kept : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) :
    let e := γ[γ.length - 1]'(by omega)
    let S := γ.toFinset
    4 ≤ ((S.erase e).filter (fun u => edgeCount γ u e < edgeCount γ' u e)).card ∧
    6 ≤ edgeDeg γ' e := by
  classical
  dsimp only
  set e := γ[γ.length - 1]'(by omega)
  set S := γ.toFinset
  have heS : e ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hge_all : ∀ u ∈ S.erase e, edgeCount γ u e ≤ edgeCount γ' u e := by
    intro u hu
    by_cases hprev : u = γ[γ.length - 2]'(by omega)
    · rw [hprev]
      have hle1 := edgeCount_le_one_of_nodup hgen.1 (γ[γ.length - 2]'(by omega)) e
      omega
    · have h0 : edgeCount γ u e = 0 := edgeCount_gamma_at_last_eq_zero hgen (by omega)
        (List.mem_toFinset.mp (Finset.mem_erase.mp hu).2) hprev
      omega
  set c : E → ℝ := fun u => ((edgeCount γ' u e : ℝ) - (edgeCount γ u e : ℝ)) * ‖e - u‖⁻¹
  have hc_nn : ∀ u ∈ S.erase e, 0 ≤ c u := by
    intro u hu
    have hle := hge_all u hu
    have hleR : (edgeCount γ u e : ℝ) ≤ (edgeCount γ' u e : ℝ) := by exact_mod_cast hle
    have hinv : 0 ≤ ‖e - u‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    exact mul_nonneg (by linarith) hinv
  have hsum : ∑ u ∈ S.erase e, c u • (e - u) = 0 := by
    have h1 := force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) heS
    have h2 := force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) heS
    have hfeq : force γ' e - force γ e = 0 := by rw [hforce, sub_self]
    rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
    rw [← hfeq]
    apply Finset.sum_congr rfl
    intro u _
    simp only [c, direction, smul_smul, ← sub_smul]
    congr 1
    ring
  have hsum_deg : ∑ u ∈ S.erase e, (edgeCount γ' u e - edgeCount γ u e) = edgeDeg γ' e - 1 := by
    have hd1 : edgeDeg γ' e = ∑ u ∈ S.erase e, edgeCount γ' u e :=
      edgeDeg_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) heS
    have hd2 : edgeDeg γ e = ∑ u ∈ S.erase e, edgeCount γ u e :=
      edgeDeg_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) heS
    have hdg1 : edgeDeg γ e = 1 := edgeDeg_gamma_last hγ hgen (by omega)
    have hsum_add : (∑ u ∈ S.erase e, (edgeCount γ' u e - edgeCount γ u e)) +
        ∑ u ∈ S.erase e, edgeCount γ u e = ∑ u ∈ S.erase e, edgeCount γ' u e := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have := hge_all u hu
      omega
    omega
  have hne : ∃ u ∈ S.erase e, 0 < c u := by
    by_contra hall
    push Not at hall
    have h0sum : ∑ u ∈ S.erase e, (edgeCount γ' u e - edgeCount γ u e) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hle0 := hall u hu
      have hnn := hc_nn u hu
      have hc0 : c u = 0 := le_antisymm hle0 hnn
      have hune : u ≠ e := (Finset.mem_erase.mp hu).1
      have hinv : ‖e - u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hune.symm))
      have hdiff0 : (edgeCount γ' u e : ℝ) - (edgeCount γ u e : ℝ) = 0 :=
        (mul_eq_zero.mp hc0).resolve_right hinv
      have heqN : edgeCount γ' u e = edgeCount γ u e := by
        have : (edgeCount γ' u e : ℝ) = (edgeCount γ u e : ℝ) := by linarith
        exact_mod_cast this
      omega
    omega
  have hcolS : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → a ≠ d → b ≠ d → ¬ Collinear ℝ ({a, b, d} : Set E) :=
    fun a ha b hb d hd => hgen.2.1 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) d (List.mem_toFinset.mp hd)
  have hncS : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∀ f ∈ S, a ≠ b → a ≠ d → a ≠ f → b ≠ d → b ≠ f → d ≠ f →
      ¬ Coplanar ℝ ({a, b, d, f} : Set E) :=
    fun a ha b hb d hd f hf =>
      hgen.2.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) d (List.mem_toFinset.mp hd) f (List.mem_toFinset.mp hf)
  have hcard4 := card_pos_ge_four_of_sum_smul_sub_eq_zero hcolS hncS heS hc_nn hsum hne
  have hfilt_eq : (S.erase e).filter (fun u => 0 < c u) =
      (S.erase e).filter (fun u => edgeCount γ u e < edgeCount γ' u e) := by
    ext u
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hu
    have hune : u ≠ e := (Finset.mem_erase.mp hu).1
    have hinv_pos : (0 : ℝ) < ‖e - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hune.symm))
    constructor
    · intro hpos
      have h1 : (0 : ℝ) < (edgeCount γ' u e : ℝ) - (edgeCount γ u e : ℝ) := by
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hinv_pos)
        linarith
      exact_mod_cast (show (edgeCount γ u e : ℝ) < (edgeCount γ' u e : ℝ) by linarith)
    · intro hlt
      have hltR : (edgeCount γ u e : ℝ) < (edgeCount γ' u e : ℝ) := by exact_mod_cast hlt
      exact mul_pos (by linarith) hinv_pos
  rw [hfilt_eq] at hcard4
  have hdeg_ge5 : 4 ≤ edgeDeg γ' e - 1 := by
    rw [← hsum_deg]
    calc 4 ≤ ((S.erase e).filter (fun u => edgeCount γ u e < edgeCount γ' u e)).card := hcard4
      _ = ∑ _u ∈ (S.erase e).filter (fun u => edgeCount γ u e < edgeCount γ' u e), 1 := by simp
      _ ≤ ∑ u ∈ (S.erase e).filter (fun u => edgeCount γ u e < edgeCount γ' u e),
            (edgeCount γ' u e - edgeCount γ u e) := by
          apply Finset.sum_le_sum
          intro u hu
          have hlt := (Finset.mem_filter.mp hu).2
          omega
      _ ≤ ∑ u ∈ S.erase e, (edgeCount γ' u e - edgeCount γ u e) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact ⟨hcard4, by omega⟩

private lemma star_mesh_reduce_step {S U T : Finset E} {γ γ' : List E}
    (hgen : IsGeneric γ) (hS_eq : S = γ.toFinset)
    (hTS : T ⊆ S) (_hUT : U ⊆ T) (hU_eq : (U : Set E) = droppedVerts γ γ')
    {ω : E → E → ℝ}
    (hsym : ∀ u v, ω u v = ω v u)
    (heq : ∀ v ∈ T, ∑ u ∈ T.erase v, ω u v • (v - u) = 0)
    (hnn : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (edgeCount γ u v = 0 ∨ 0 < edgeCount γ' u v) → 0 ≤ ω u v)
    (hpos : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ edgeCount γ u v = 0 ∧ 0 < ω u v)
    {v : E} (hvT : v ∈ T) (hvU : v ∉ U) :
    ∃ ω' : E → E → ℝ,
      (∀ u w, ω' u w = ω' w u) ∧
      (∀ x ∈ T.erase v, ∑ u ∈ (T.erase v).erase x, ω' u x • (x - u) = 0) ∧
      (∀ u ∈ T.erase v, ∀ w ∈ T.erase v, u ≠ w → (edgeCount γ u w = 0 ∨ 0 < edgeCount γ' u w) → 0 ≤ ω' u w) ∧
      (∃ u ∈ T.erase v, ∃ w ∈ T.erase v, u ≠ w ∧ edgeCount γ u w = 0 ∧ 0 < ω' u w) := by
  classical
  have hv_nn : ∀ u ∈ T.erase v, 0 ≤ ω u v := by
    intro u hu
    have huT : u ∈ T := (Finset.mem_erase.mp hu).2
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    apply hnn u huT v hvT huv
    by_cases hg0 : edgeCount γ u v = 0
    · exact Or.inl hg0
    · right
      by_contra h0
      have h0' : edgeCount γ' u v = 0 := by omega
      apply hvU
      rw [← Finset.mem_coe, hU_eq]
      rcases (edgeCount_pos_iff_mem_zip (l := γ) u v).mp (Nat.pos_of_ne_zero hg0) with hp | hp
      · exact ⟨(u, v), hp, h0', Or.inr rfl⟩
      · exact ⟨(v, u), hp, by rw [edgeCount_symm]; exact h0', Or.inl rfl⟩
  set Ωv : ℝ := ∑ u ∈ T.erase v, ω u v
  have hΩ_nn : 0 ≤ Ωv := Finset.sum_nonneg (fun u hu => hv_nn u hu)
  rcases eq_or_lt_of_le hΩ_nn with hΩ0 | hΩpos
  · have hall0 : ∀ u ∈ T.erase v, ω u v = 0 := by
      intro u hu
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => hv_nn z hz)).mp hΩ0.symm u hu
    refine ⟨ω, hsym, ?_, ?_, ?_⟩
    · intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
      have h1 := heq x hxT
      have hv_in : v ∈ T.erase x := Finset.mem_erase.mpr ⟨hxv.symm, hvT⟩
      have herase : (T.erase x).erase v = (T.erase v).erase x := Finset.erase_right_comm
      rw [← Finset.add_sum_erase _ _ hv_in, herase, hsym v x, hall0 x (Finset.mem_erase.mpr ⟨hxv, hxT⟩),
        zero_smul, zero_add] at h1
      exact h1
    · intro u hu w hw huw hcond
      exact hnn u (Finset.mem_erase.mp hu).2 w (Finset.mem_erase.mp hw).2 huw hcond
    · rcases hpos with ⟨u0, hu0T, w0, hw0T, huw0, hg0, hpos0⟩
      have hu0v : u0 ≠ v := by
        intro h; rw [h, hsym v w0, hall0 w0 (Finset.mem_erase.mpr ⟨h ▸ huw0.symm, hw0T⟩)] at hpos0; linarith
      have hw0v : w0 ≠ v := by
        intro h; rw [h, hall0 u0 (Finset.mem_erase.mpr ⟨h ▸ huw0, hu0T⟩)] at hpos0; linarith
      exact ⟨u0, Finset.mem_erase.mpr ⟨hu0v, hu0T⟩, w0, Finset.mem_erase.mpr ⟨hw0v, hw0T⟩, huw0, hg0, hpos0⟩
  · let ω' : E → E → ℝ := fun u w => ω u w + (ω u v * ω w v) / Ωv
    refine ⟨ω', ?_, ?_, ?_, ?_⟩
    · intro u w
      simp only [ω', hsym u w, mul_comm (ω u v) (ω w v)]
    · intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
      have hsplit : ∑ u ∈ (T.erase v).erase x, ω' u x • (x - u) =
          (∑ u ∈ (T.erase v).erase x, ω u x • (x - u)) +
          ∑ u ∈ (T.erase v).erase x, ((ω u v * ω x v) / Ωv) • (x - u) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        simp only [ω', add_smul]
      rw [hsplit]
      have hfirst : ∑ u ∈ (T.erase v).erase x, ω u x • (x - u) = -(ω x v • (x - v)) := by
        have h1 := heq x hxT
        have hv_in : v ∈ T.erase x := Finset.mem_erase.mpr ⟨hxv.symm, hvT⟩
        have herase : (T.erase x).erase v = (T.erase v).erase x := Finset.erase_right_comm
        rw [← Finset.add_sum_erase _ _ hv_in, herase, hsym v x] at h1
        exact eq_neg_of_add_eq_zero_right h1
      have hsecond : ∑ u ∈ (T.erase v).erase x, ((ω u v * ω x v) / Ωv) • (x - u) = ω x v • (x - v) := by
        have hfact : ∑ u ∈ (T.erase v).erase x, ((ω u v * ω x v) / Ωv) • (x - u) =
            (ω x v / Ωv) • ∑ u ∈ (T.erase v).erase x, ω u v • (x - u) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [smul_smul]
          congr 1
          ring
        rw [hfact]
        have haddx : ∑ u ∈ (T.erase v).erase x, ω u v • (x - u) =
            ∑ u ∈ T.erase v, ω u v • (x - u) := by
          have hx_in : x ∈ T.erase v := hx
          rw [← Finset.add_sum_erase _ _ hx_in, sub_self, smul_zero, zero_add]
        rw [haddx]
        have hdecomp : ∑ u ∈ T.erase v, ω u v • (x - u) =
            (∑ u ∈ T.erase v, ω u v) • (x - v) + ∑ u ∈ T.erase v, ω u v • (v - u) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro u _
          rw [← smul_add]
          congr 1
          abel
        rw [hdecomp, heq v hvT, add_zero]
        change (ω x v / Ωv) • (Ωv • (x - v)) = ω x v • (x - v)
        rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hΩpos)]
      rw [hfirst, hsecond, neg_add_cancel]
    · intro u hu w hw huw hcond
      have huT := (Finset.mem_erase.mp hu).2
      have hwT := (Finset.mem_erase.mp hw).2
      have h1 := hnn u huT w hwT huw hcond
      have h2 : 0 ≤ (ω u v * ω w v) / Ωv :=
        div_nonneg (mul_nonneg (hv_nn u hu) (hv_nn w hw)) (le_of_lt hΩpos)
      dsimp only [ω']
      linarith
    · have hne_pos : ∃ u ∈ T.erase v, 0 < ω u v := by
        by_contra hall
        push Not at hall
        have h0 : Ωv = 0 := Finset.sum_eq_zero (fun u hu => le_antisymm (hall u hu) (hv_nn u hu))
        linarith
      have hcolT : ∀ a ∈ T, ∀ b ∈ T, ∀ d ∈ T, a ≠ b → a ≠ d → b ≠ d → ¬ Collinear ℝ ({a, b, d} : Set E) :=
        fun a ha b hb d hd =>
          hgen.2.1 a (List.mem_toFinset.mp (hS_eq ▸ hTS ha))
            b (List.mem_toFinset.mp (hS_eq ▸ hTS hb))
            d (List.mem_toFinset.mp (hS_eq ▸ hTS hd))
      have hncT : ∀ a ∈ T, ∀ b ∈ T, ∀ d ∈ T, ∀ f ∈ T, a ≠ b → a ≠ d → a ≠ f → b ≠ d → b ≠ f → d ≠ f →
          ¬ Coplanar ℝ ({a, b, d, f} : Set E) :=
        fun a ha b hb d hd f hf =>
          hgen.2.2 a (List.mem_toFinset.mp (hS_eq ▸ hTS ha))
            b (List.mem_toFinset.mp (hS_eq ▸ hTS hb))
            d (List.mem_toFinset.mp (hS_eq ▸ hTS hd))
            f (List.mem_toFinset.mp (hS_eq ▸ hTS hf))
      have hcard4 := card_pos_ge_four_of_sum_smul_sub_eq_zero hcolT hncT hvT hv_nn (heq v hvT) hne_pos
      set P := (T.erase v).filter (fun u => 0 < ω u v)
      have hcard3 : 2 < P.card := by omega
      obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := Finset.two_lt_card.mp hcard3
      have hu1' := Finset.mem_filter.mp hu1
      have hu2' := Finset.mem_filter.mp hu2
      have hu3' := Finset.mem_filter.mp hu3
      have hg_in : ∀ u ∈ T.erase v, u ∈ γ := fun u hu =>
        List.mem_toFinset.mp (hS_eq ▸ hTS (Finset.mem_erase.mp hu).2)
      have hnot_all : edgeCount γ u1 u2 = 0 ∨ edgeCount γ u2 u3 = 0 ∨ edgeCount γ u3 u1 = 0 := by
        by_contra hnone
        push Not at hnone
        exact no_triangle_in_nodup hgen.1 (hg_in u1 hu1'.1) (hg_in u2 hu2'.1) (hg_in u3 hu3'.1)
          (Nat.pos_of_ne_zero hnone.1) (Nat.pos_of_ne_zero hnone.2.1) (Nat.pos_of_ne_zero hnone.2.2)
      rcases hnot_all with hg0 | hg0 | hg0
      · refine ⟨u1, hu1'.1, u2, hu2'.1, h12, hg0, ?_⟩
        have h1 := hnn u1 (Finset.mem_erase.mp hu1'.1).2 u2 (Finset.mem_erase.mp hu2'.1).2 h12 (Or.inl hg0)
        have h2 : 0 < (ω u1 v * ω u2 v) / Ωv := div_pos (mul_pos hu1'.2 hu2'.2) hΩpos
        dsimp only [ω']; linarith
      · refine ⟨u2, hu2'.1, u3, hu3'.1, h23, hg0, ?_⟩
        have h1 := hnn u2 (Finset.mem_erase.mp hu2'.1).2 u3 (Finset.mem_erase.mp hu3'.1).2 h23 (Or.inl hg0)
        have h2 : 0 < (ω u2 v * ω u3 v) / Ωv := div_pos (mul_pos hu2'.2 hu3'.2) hΩpos
        dsimp only [ω']; linarith
      · refine ⟨u3, hu3'.1, u1, hu1'.1, h13.symm, hg0, ?_⟩
        have h1 := hnn u3 (Finset.mem_erase.mp hu3'.1).2 u1 (Finset.mem_erase.mp hu1'.1).2 h13.symm (Or.inl hg0)
        have h2 : 0 < (ω u3 v * ω u1 v) / Ωv := div_pos (mul_pos hu3'.2 hu1'.2) hΩpos
        dsimp only [ω']; linarith

private lemma star_mesh_reduce {S U : Finset E} {γ γ' : List E}
    (hgen : IsGeneric γ) (hS_eq : S = γ.toFinset)
    (hU_eq : (U : Set E) = droppedVerts γ γ') :
    ∀ n : ℕ, ∀ T : Finset E, (T \ U).card = n → T ⊆ S → U ⊆ T →
      ∀ ω : E → E → ℝ,
        (∀ u v, ω u v = ω v u) →
        (∀ v ∈ T, ∑ u ∈ T.erase v, ω u v • (v - u) = 0) →
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → (edgeCount γ u v = 0 ∨ 0 < edgeCount γ' u v) → 0 ≤ ω u v) →
        (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ edgeCount γ u v = 0 ∧ 0 < ω u v) →
      ∃ ω' : E → E → ℝ,
        (∀ u v, ω' u v = ω' v u) ∧
        (∀ v ∈ U, ∑ u ∈ U.erase v, ω' u v • (v - u) = 0) ∧
        (∀ u ∈ U, ∀ v ∈ U, u ≠ v → (edgeCount γ u v = 0 ∨ 0 < edgeCount γ' u v) → 0 ≤ ω' u v) ∧
        (∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ edgeCount γ u v = 0 ∧ 0 < ω' u v) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hn _ hUT ω hsym heq hnn hpos
    have hTU : T = U := by
      have hsdiff := Finset.card_eq_zero.mp hn
      have hsub : T ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hsdiff
      exact Finset.Subset.antisymm hsub hUT
    subst hTU
    exact ⟨ω, hsym, heq, hnn, hpos⟩
  | succ m ih =>
    intro T hn hTS hUT ω hsym heq hnn hpos
    have hne : (T \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    obtain ⟨ω1, hsym1, heq1, hnn1, hpos1⟩ :=
      star_mesh_reduce_step hgen hS_eq hTS hUT hU_eq hsym heq hnn hpos hvT hvU
    have hT'sub : T.erase v ⊆ S := (Finset.erase_subset v T).trans hTS
    have hUT' : U ⊆ T.erase v := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hUT hx⟩
      intro hxv; subst hxv; exact hvU hx
    have hcard' : ((T.erase v) \ U).card = m := by
      have heq_sdiff : (T.erase v) \ U = (T \ U).erase v := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [heq_sdiff, Finset.card_erase_of_mem hv, hn]
      omega
    exact ih (T.erase v) hcard' hT'sub hUT' ω1 hsym1 heq1 hnn1 hpos1

private lemma no_stress_on_five_generic {γ γ' : List E} {U : Finset E}
    (hgen : IsGeneric γ) (hU_sub : ∀ x ∈ U, x ∈ γ) (hU5 : U.card = 5)
    {ω : E → E → ℝ}
    (hsym : ∀ u v, ω u v = ω v u)
    (heq : ∀ v ∈ U, ∑ u ∈ U.erase v, ω u v • (v - u) = 0)
    (hnn : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (edgeCount γ u v = 0 ∨ 0 < edgeCount γ' u v) → 0 ≤ ω u v)
    (hpos : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ edgeCount γ u v = 0 ∧ 0 < ω u v) :
    False := by
  classical
  have hequiv : Nonempty (Fin 5 ≃ U) := by
    rw [← Fintype.card_eq]
    simp [hU5]
  obtain ⟨eU⟩ := hequiv
  let p : Fin 5 → E := fun k => (eU k).1
  have hp_inj : Function.Injective p := fun i j h => eU.injective (Subtype.ext h)
  have hp_mem : ∀ k : Fin 5, p k ∈ U := fun k => (eU k).2
  have hp_gamma : ∀ k : Fin 5, p k ∈ γ := fun k => hU_sub (p k) (hp_mem k)
  have hU_img : Finset.univ.image p = U := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact hp_mem k
    · intro hx; exact ⟨eU.symm ⟨x, hx⟩, by simp [p]⟩
  have hnc_any : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Coplanar ℝ ({p i, p j, p k, p l} : Set E) :=
    fun i j k l hij hik hil hjk hjl hkl =>
      hgen.2.2 (p i) (hp_gamma i) (p j) (hp_gamma j) (p k) (hp_gamma k) (p l) (hp_gamma l)
        (hp_inj.ne hij) (hp_inj.ne hik) (hp_inj.ne hil) (hp_inj.ne hjk) (hp_inj.ne hjl) (hp_inj.ne hkl)
  -- Express p 4 - p 0 in basis (p 1 - p 0, p 2 - p 0, p 3 - p 0)
  have hli0 := linearIndependent_of_not_coplanar
    (hnc_any 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let B : Module.Basis (Fin 3) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hli0 (by simp [E])
  have hB0 : B 0 = p 1 - p 0 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hB1 : B 1 = p 2 - p 0 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hB2 : B 2 = p 3 - p 0 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  set c1 := B.repr (p 4 - p 0) 0
  set c2 := B.repr (p 4 - p 0) 1
  set c3 := B.repr (p 4 - p 0) 2
  have hp4_eq : p 4 - p 0 = c1 • (p 1 - p 0) + c2 • (p 2 - p 0) + c3 • (p 3 - p 0) := by
    have h := (B.sum_repr (p 4 - p 0)).symm
    rw [Fin.sum_univ_three, hB0, hB1, hB2] at h
    exact h
  let α : Fin 5 → ℝ := ![1 - c1 - c2 - c3, c1, c2, c3, -1]
  have hα_sum : ∑ k : Fin 5, α k = 0 := by
    rw [Fin.sum_univ_five]
    dsimp [α]
    ring
  have hα_vec : ∑ k : Fin 5, α k • p k = 0 := by
    rw [Fin.sum_univ_five]
    dsimp [α]
    have h0 : p 4 - p 0 - (c1 • (p 1 - p 0) + c2 • (p 2 - p 0) + c3 • (p 3 - p 0)) = 0 :=
      sub_eq_zero.mpr hp4_eq
    rw [← neg_eq_zero.mpr h0]
    module
  -- Every α k ≠ 0 by non-coplanarity
  have hα_ne : ∀ k : Fin 5, α k ≠ 0 := by
    intro k hk0
    have h4_ne : α 4 ≠ 0 := by dsimp [α]; norm_num
    have hk_ne4 : k ≠ 4 := fun h => h4_ne (h ▸ hk0)
    -- The remaining 4 indices form 4 distinct points with a nontrivial affine combination
    have hcard3 : ((Finset.univ.erase k).erase 4).card = 3 := by
      have h1 : (Finset.univ.erase k).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k)]; simp
      have h4mem : (4 : Fin 5) ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk_ne4.symm, Finset.mem_univ 4⟩
      rw [Finset.card_erase_of_mem h4mem, h1]
    obtain ⟨j1, j2, j3, h12, h13, h23, hset3⟩ := Finset.card_eq_three.mp hcard3
    have hj_mem : ∀ j ∈ ({j1, j2, j3} : Finset (Fin 5)), j ≠ 4 ∧ j ≠ k := by
      intro j hj
      rw [← hset3, Finset.mem_erase, Finset.mem_erase] at hj
      exact ⟨hj.1, hj.2.1⟩
    have hj1 := hj_mem j1 (by simp)
    have hj2 := hj_mem j2 (by simp)
    have hj3 := hj_mem j3 (by simp)
    have hrel : ∑ j ∈ ({j1, j2, j3} : Finset (Fin 5)), α j • (p j - p 4) = 0 := by
      have hall : ∑ j : Fin 5, α j • (p j - p 4) = 0 := by
        have h1 : ∑ j : Fin 5, α j • (p j - p 4) =
            (∑ j : Fin 5, α j • p j) - (∑ j : Fin 5, α j) • p 4 := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [smul_sub]
        rw [h1, hα_vec, hα_sum, zero_smul, sub_zero]
      rw [← hall, ← hset3]
      have hk_in : k ∈ Finset.univ := Finset.mem_univ k
      have h4_in : (4 : Fin 5) ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk_ne4.symm, Finset.mem_univ 4⟩
      rw [← Finset.add_sum_erase _ _ hk_in, hk0, zero_smul, zero_add]
      rw [← Finset.add_sum_erase _ _ h4_in, sub_self, smul_zero, zero_add]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc] at hrel
    have hli4 := linearIndependent_of_not_coplanar
      (hnc_any 4 j1 j2 j3 hj1.1.symm hj2.1.symm hj3.1.symm h12 h13 h23)
    have hz := Fintype.linearIndependent_iff.mp hli4 ![α j1, α j2, α j3] (by
      rw [Fin.sum_univ_three]; exact hrel)
    -- Then α j1 = α j2 = α j3 = 0 and α k = 0, so ∑ α = α 4 = -1 ≠ 0!
    have hsum_all : ∑ j : Fin 5, α j = α 4 := by
      have hk_in : k ∈ Finset.univ := Finset.mem_univ k
      have h4_in : (4 : Fin 5) ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk_ne4.symm, Finset.mem_univ 4⟩
      rw [← Finset.add_sum_erase _ _ hk_in, hk0, zero_add]
      rw [← Finset.add_sum_erase _ _ h4_in, hset3]
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      have z1 : α j1 = 0 := hz 0
      have z2 : α j2 = 0 := hz 1
      have z3 : α j3 = 0 := hz 2
      rw [z1, z2, z3]
      ring
    rw [hα_sum] at hsum_all
    exact h4_ne hsum_all.symm
  -- At each vertex i, ω (p j) (p i) = t_i * α j for all j ≠ i
  have hprop : ∀ i : Fin 5, ∃ t : ℝ, ∀ j : Fin 5, j ≠ i → ω (p j) (p i) = t * α j := by
    intro i
    have hex_j0 : ∃ j0 : Fin 5, j0 ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨1, by subst hi0; decide⟩
      · exact ⟨0, Ne.symm hi0⟩
    rcases hex_j0 with ⟨j0, hj0⟩
    refine ⟨ω (p j0) (p i) / α j0, ?_⟩
    set t := ω (p j0) (p i) / α j0
    have hsum_ω : ∑ j ∈ Finset.univ.erase i, ω (p j) (p i) • (p i - p j) = 0 := by
      have h1 := heq (p i) (hp_mem i)
      have himg : (Finset.univ.erase i).image p = U.erase (p i) := by
        rw [← hU_img, Finset.image_erase hp_inj]
      rw [← himg, Finset.sum_image (fun a _ b _ h => hp_inj h)] at h1
      exact h1
    have hsum_α : ∑ j ∈ Finset.univ.erase i, α j • (p i - p j) = 0 := by
      have hall : ∑ j : Fin 5, α j • (p i - p j) = 0 := by
        have h1 : ∑ j : Fin 5, α j • (p i - p j) =
            (∑ j : Fin 5, α j) • p i - ∑ j : Fin 5, α j • p j := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [smul_sub]
        rw [h1, hα_sum, hα_vec, zero_smul, sub_zero]
      rw [← hall]
      have hi_in : i ∈ Finset.univ := Finset.mem_univ i
      rw [← Finset.add_sum_erase _ _ hi_in, sub_self, smul_zero, zero_add]
    have hcomb : ∑ j ∈ (Finset.univ.erase i).erase j0,
        (ω (p j) (p i) - t * α j) • (p i - p j) = 0 := by
      have hj0_in : j0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j0⟩
      have hdiff : ∑ j ∈ Finset.univ.erase i, (ω (p j) (p i) - t * α j) • (p i - p j) = 0 := by
        have h1 : ∑ j ∈ Finset.univ.erase i, (ω (p j) (p i) - t * α j) • (p i - p j) =
            (∑ j ∈ Finset.univ.erase i, ω (p j) (p i) • (p i - p j)) -
            t • ∑ j ∈ Finset.univ.erase i, α j • (p i - p j) := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [sub_smul, smul_smul]
        rw [h1, hsum_ω, hsum_α, smul_zero, sub_zero]
      rw [← Finset.add_sum_erase _ _ hj0_in] at hdiff
      have hj0_zero : ω (p j0) (p i) - t * α j0 = 0 := by
        dsimp [t]
        rw [div_mul_cancel₀ _ (hα_ne j0), sub_self]
      rw [hj0_zero, zero_smul, zero_add] at hdiff
      exact hdiff
    have hcard3 : ((Finset.univ.erase i).erase j0).card = 3 := by
      have h1 : (Finset.univ.erase i).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
      have hj0_in : j0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j0⟩
      rw [Finset.card_erase_of_mem hj0_in, h1]
    obtain ⟨k1, k2, k3, h12, h13, h23, hset3⟩ := Finset.card_eq_three.mp hcard3
    have hk_mem : ∀ k ∈ ({k1, k2, k3} : Finset (Fin 5)), k ≠ j0 ∧ k ≠ i := by
      intro k hk
      rw [← hset3, Finset.mem_erase, Finset.mem_erase] at hk
      exact ⟨hk.1, hk.2.1⟩
    have hk1 := hk_mem k1 (by simp)
    have hk2 := hk_mem k2 (by simp)
    have hk3 := hk_mem k3 (by simp)
    rw [hset3, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc] at hcomb
    have hcomb' : (ω (p k1) (p i) - t * α k1) • (p k1 - p i) +
        (ω (p k2) (p i) - t * α k2) • (p k2 - p i) +
        (ω (p k3) (p i) - t * α k3) • (p k3 - p i) = 0 := by
      have hneg := congrArg Neg.neg hcomb
      simp only [neg_add, neg_zero] at hneg
      rw [← smul_neg, ← smul_neg, ← smul_neg, neg_sub, neg_sub, neg_sub] at hneg
      exact hneg
    have hli_i := linearIndependent_of_not_coplanar
      (hnc_any i k1 k2 k3 hk1.2.symm hk2.2.symm hk3.2.symm h12 h13 h23)
    have hz := Fintype.linearIndependent_iff.mp hli_i
      ![ω (p k1) (p i) - t * α k1, ω (p k2) (p i) - t * α k2, ω (p k3) (p i) - t * α k3]
      (by rw [Fin.sum_univ_three]; exact hcomb')
    intro j hji
    by_cases hjj0 : j = j0
    · rw [hjj0]; dsimp [t]; rw [div_mul_cancel₀ _ (hα_ne j0)]
    · have hj_in : j ∈ ({k1, k2, k3} : Finset (Fin 5)) := by
        rw [← hset3]; exact Finset.mem_erase.mpr ⟨hjj0, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
      rcases hj_in with rfl | rfl | rfl
      · exact sub_eq_zero.mp (hz 0)
      · exact sub_eq_zero.mp (hz 1)
      · exact sub_eq_zero.mp (hz 2)
  choose t ht using hprop
  set C : ℝ := t 0 / α 0
  have hω_form : ∀ i j : Fin 5, i ≠ j → ω (p i) (p j) = C * α i * α j := by
    have ht_eq : ∀ i : Fin 5, t i = C * α i := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; dsimp [C]; rw [div_mul_cancel₀ _ (hα_ne 0)]
      · have h1 := ht i 0 (Ne.symm hi0)
        have h2 := ht 0 i hi0
        rw [hsym (p 0) (p i)] at h1
        have heq_t : t i * α 0 = t 0 * α i := h1.symm.trans h2
        dsimp [C]
        field_simp [hα_ne 0]
        linarith
    intro i j hij
    rw [ht j i hij, ht_eq j]
    ring
  have hC_ne : C ≠ 0 := by
    intro hC0
    rcases hpos with ⟨u0, hu0, v0, hv0, huv0, _, hpos0⟩
    rw [← hU_img] at hu0 hv0
    rcases Finset.mem_image.mp hu0 with ⟨i0, _, rfl⟩
    rcases Finset.mem_image.mp hv0 with ⟨j0, _, rfl⟩
    have hij0 : i0 ≠ j0 := fun h => huv0 (by rw [h])
    rw [hω_form i0 j0 hij0, hC0, zero_mul, zero_mul] at hpos0
    linarith
  -- Partition Fin 5 by sign of α
  set Pos := Finset.univ.filter (fun k : Fin 5 => 0 < α k)
  set Neg := Finset.univ.filter (fun k : Fin 5 => α k < 0)
  have hdisj : Disjoint Pos Neg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    linarith
  have hunion : Pos ∪ Neg = Finset.univ := by
    ext k
    simp only [Pos, Neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_gt_of_ne (hα_ne k)).symm
  have hcards : Pos.card + Neg.card = 5 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this
    simpa using this.symm
  have hPos_ne : Pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_neg : ∀ k : Fin 5, α k < 0 := by
      intro k
      have hk := hα_ne k
      have hnot : ¬ (0 < α k) := fun h => by
        have : k ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩
        rw [hemp] at this; exact Finset.notMem_empty k this
      exact lt_of_le_of_ne (not_lt.mp hnot) hk
    have hlt0 : ∑ k : Fin 5, α k < 0 :=
      Finset.sum_neg (fun k _ => hall_neg k) Finset.univ_nonempty
    linarith
  have hNeg_ne : Neg.Nonempty := by
    refine ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ 4, ?_⟩⟩
    dsimp [α]; norm_num
  have hbig : (3 ≤ Pos.card ∧ Neg.Nonempty) ∨ (3 ≤ Neg.card ∧ Pos.Nonempty) := by
    by_cases h : 3 ≤ Pos.card
    · exact Or.inl ⟨h, hNeg_ne⟩
    · exact Or.inr ⟨by omega, hPos_ne⟩
  have hneg_imp_gamma : ∀ i j : Fin 5, i ≠ j → ω (p i) (p j) < 0 → 0 < edgeCount γ (p i) (p j) := by
    intro i j hij hlt
    by_contra h0
    have h0' : edgeCount γ (p i) (p j) = 0 := by omega
    have hnn' := hnn (p i) (hp_mem i) (p j) (hp_mem j) (hp_inj.ne hij) (Or.inl h0')
    linarith
  rcases lt_or_gt_of_ne hC_ne with hCneg | hCpos
  · -- C < 0: 3 indices on the bigger side give a triangle in γ
    have htri_of_same : ∀ (A : Finset (Fin 5)), 3 ≤ A.card →
        (∀ i ∈ A, ∀ j ∈ A, 0 < α i * α j) → False := by
      intro A hA hsame
      obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < A.card)
      have he12 : 0 < edgeCount γ (p i1) (p i2) := hneg_imp_gamma i1 i2 h12 (by
        rw [hω_form i1 i2 h12, mul_assoc]; exact mul_neg_of_neg_of_pos hCneg (hsame i1 hi1 i2 hi2))
      have he23 : 0 < edgeCount γ (p i2) (p i3) := hneg_imp_gamma i2 i3 h23 (by
        rw [hω_form i2 i3 h23, mul_assoc]; exact mul_neg_of_neg_of_pos hCneg (hsame i2 hi2 i3 hi3))
      have he31 : 0 < edgeCount γ (p i3) (p i1) := hneg_imp_gamma i3 i1 h13.symm (by
        rw [hω_form i3 i1 h13.symm, mul_assoc]; exact mul_neg_of_neg_of_pos hCneg (hsame i3 hi3 i1 hi1))
      exact no_triangle_in_nodup hgen.1 (hp_gamma i1) (hp_gamma i2) (hp_gamma i3) he12 he23 he31
    rcases hbig with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact htri_of_same Pos h3 (fun i hi j hj =>
        mul_pos (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    · exact htri_of_same Neg h3 (fun i hi j hj =>
        mul_pos_of_neg_of_neg (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · -- C > 0: 1 index on the smaller side + 3 indices on the bigger side give degree ≥ 3 in γ
    have hstar_of_opp : ∀ (A B : Finset (Fin 5)), 3 ≤ A.card → B.Nonempty →
        (∀ i ∈ A, ∀ j ∈ B, α i * α j < 0) → False := by
      intro A B hA ⟨j, hjB⟩ hopp
      obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < A.card)
      have hne_j : ∀ i ∈ A, i ≠ j := by
        intro i hi hij
        subst hij
        have hlt := hopp i hi i hjB
        have hsq : 0 ≤ α i * α i := mul_self_nonneg (α i)
        linarith
      have he1 : 0 < edgeCount γ (p i1) (p j) := hneg_imp_gamma i1 j (hne_j i1 hi1) (by
        rw [hω_form i1 j (hne_j i1 hi1), mul_assoc]; exact mul_neg_of_pos_of_neg hCpos (hopp i1 hi1 j hjB))
      have he2 : 0 < edgeCount γ (p i2) (p j) := hneg_imp_gamma i2 j (hne_j i2 hi2) (by
        rw [hω_form i2 j (hne_j i2 hi2), mul_assoc]; exact mul_neg_of_pos_of_neg hCpos (hopp i2 hi2 j hjB))
      have he3 : 0 < edgeCount γ (p i3) (p j) := hneg_imp_gamma i3 j (hne_j i3 hi3) (by
        rw [hω_form i3 j (hne_j i3 hi3), mul_assoc]; exact mul_neg_of_pos_of_neg hCpos (hopp i3 hi3 j hjB))
      exact no_three_neighbors_in_nodup hgen.1 (hp_gamma j) (hp_gamma i1) (hp_gamma i2) (hp_gamma i3)
        (hp_inj.ne h12) (hp_inj.ne h13) (hp_inj.ne h23) he1 he2 he3
    rcases hbig with ⟨h3, hneB⟩ | ⟨h3, hneB⟩
    · exact hstar_of_opp Pos Neg h3 hneB (fun i hi j hj =>
        mul_neg_of_pos_of_neg (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    · exact hstar_of_opp Neg Pos h3 hneB (fun i hi j hj =>
        mul_neg_of_neg_of_pos (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

private lemma six_le_droppedVerts_and_seven_le_length {γ γ' : List E}
    (hγ : IsRope γ) (hγ' : IsRope γ') (hgen : IsGeneric γ)
    (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ') (hsub : ∀ x ∈ γ', x ∈ γ)
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hext : ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1])
    (hi4 : i + 4 < γ'.length) (hstart : γ'[0]'(by omega) = γ'[i + 1])
    (hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1])
    (h4eq : (2 : ℝ) • direction (γ'[i]'(by omega)) γ'[i + 1] +
      direction (γ'[1]'(by omega)) γ'[i + 1] +
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] =
      direction (γ[1]'(by omega)) γ'[i + 1])
    (htail_kept : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) :
    (∃ U : Finset E, (U : Set E) = droppedVerts γ γ' ∧ 6 ≤ U.card) ∧ 7 ≤ γ.length := by
  classical
  set S : Finset E := γ.toFinset
  set b := γ'[i + 1]
  set a := γ'[i]'(by omega)
  set p := γ'[1]'(by omega)
  set q := γ'[γ'.length - 2]'(by omega)
  set e := γ[γ.length - 1]'(by omega)
  obtain ⟨U, hU_eq, _⟩ := droppedVerts_eq_finset γ γ'
  have hUS : U ⊆ S := by
    intro u hu
    have hu' : u ∈ droppedVerts γ γ' := by rw [← hU_eq]; exact Finset.mem_coe.mpr hu
    rcases hu' with ⟨r, hr, _, rfl | rfl⟩
    · exact List.mem_toFinset.mpr (mem_of_mem_zip_tail hr).1
    · exact List.mem_toFinset.mpr (mem_of_mem_zip_tail hr).2
  have hab : a ≠ b := hγ' i (by omega)
  have hpb : p ≠ b := (hstart ▸ hγ' 0 (by omega)).symm
  have hqb : q ≠ b := by
    have h := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h
    exact h
  have hax1 : a ≠ γ[1]'(by omega) := by
    intro heq
    rcases hext with ⟨L, hL⟩
    have hLa : L a < L b := hL a (hsub a (List.getElem_mem _)) hab
    have hLp : L p < L b := hL p (hsub p (List.getElem_mem _)) hpb
    have hLq : L q < L b := hL q (hsub q (List.getElem_mem _)) hqb
    have hLdir := congrArg L h4eq
    rw [heq] at hLdir
    simp only [direction, map_add, map_smul, map_sub, smul_eq_mul] at hLdir
    have hia : (0 : ℝ) < ‖b - a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
    have hip : (0 : ℝ) < ‖b - p‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm))
    have hiq : (0 : ℝ) < ‖b - q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hqb.symm))
    have ha_eq : L (γ[1]'(by omega)) = L a := by rw [← heq]
    have hna_eq : ‖b - γ[1]'(by omega)‖ = ‖b - a‖ := by rw [← heq]
    rw [ha_eq, hna_eq] at hLdir
    nlinarith
  have ha_g0 : edgeCount γ a b = 0 := by
    rw [← hb]
    exact edgeCount_gamma_at_zero_eq_zero hgen (by omega) (hsub a (List.getElem_mem _)) hax1
  have ha_pos : 0 < edgeCount γ' a b := by
    rw [edgeCount_pos_iff_mem_zip]
    left
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip, List.getElem_tail, a, b]
  let ω0 : E → E → ℝ := fun u v =>
    if u = v then 0 else ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * ‖v - u‖⁻¹
  have hsym0 : ∀ u v, ω0 u v = ω0 v u := by
    intro u v
    by_cases h : u = v
    · subst h; simp [ω0]
    · have h' : v ≠ u := Ne.symm h
      simp only [ω0, h, h', ↓reduceIte, edgeCount_symm γ' u v, edgeCount_symm γ u v, norm_sub_rev v u]
  have heq0 : ∀ v ∈ S, ∑ u ∈ S.erase v, ω0 u v • (v - u) = 0 := by
    intro v hv
    have h1 := force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) hv
    have h2 := force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hv
    have hfeq : force γ' v - force γ v = 0 := by rw [hforce, sub_self]
    rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
    rw [← hfeq]
    apply Finset.sum_congr rfl
    intro u hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    simp only [ω0, huv, ↓reduceIte, direction, smul_smul, ← sub_smul]
    congr 1
    ring
  have hnn0 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (edgeCount γ u v = 0 ∨ 0 < edgeCount γ' u v) → 0 ≤ ω0 u v := by
    intro u _ v _ huv hcond
    simp only [ω0, huv, ↓reduceIte]
    have hinv : 0 ≤ ‖v - u‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    apply mul_nonneg _ hinv
    rcases hcond with h0 | hpos'
    · rw [h0, Nat.cast_zero, sub_zero]; exact Nat.cast_nonneg _
    · have hle1 := edgeCount_le_one_of_nodup hgen.1 u v
      have hleN : edgeCount γ u v ≤ edgeCount γ' u v := by omega
      have hleR : (edgeCount γ u v : ℝ) ≤ (edgeCount γ' u v : ℝ) := by exact_mod_cast hleN
      linarith
  have hpos0 : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ edgeCount γ u v = 0 ∧ 0 < ω0 u v := by
    refine ⟨a, List.mem_toFinset.mpr (hsub a (List.getElem_mem _)),
      b, List.mem_toFinset.mpr (hsub b (List.getElem_mem _)), hab, ha_g0, ?_⟩
    simp only [ω0, hab, ↓reduceIte, ha_g0, Nat.cast_zero, sub_zero]
    exact mul_pos (by exact_mod_cast ha_pos) (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)))
  obtain ⟨ω', hsym', heq', hnn', hpos'⟩ :=
    star_mesh_reduce hgen rfl hU_eq (S \ U).card S rfl (Finset.Subset.refl S) hUS ω0 hsym0 heq0 hnn0 hpos0
  have hU_ge6 : 6 ≤ U.card := by
    by_contra hlt6
    have hcases : U.card ≤ 4 ∨ U.card = 5 := by omega
    rcases hcases with hle4 | h5
    · rcases hpos' with ⟨u0, hu0, v0, hv0, huv0, _, hpos_uv⟩
      have hcolU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ ({x, y, z} : Set E) :=
        fun x hx y hy z hz => hgen.2.1 x (List.mem_toFinset.mp (hUS hx))
          y (List.mem_toFinset.mp (hUS hy)) z (List.mem_toFinset.mp (hUS hz))
      have hncU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
          ¬ Coplanar ℝ ({x, y, z, w} : Set E) :=
        fun x hx y hy z hz w hw => hgen.2.2 x (List.mem_toFinset.mp (hUS hx))
          y (List.mem_toFinset.mp (hUS hy)) z (List.mem_toFinset.mp (hUS hz)) w (List.mem_toFinset.mp (hUS hw))
      have hcard3 : (U.erase v0).card ≤ 3 := by
        rw [Finset.card_erase_of_mem hv0]; omega
      have hall0 := sum_eq_zero_of_card_le_three_generic hcolU hncU hv0
        (Finset.Subset.refl _) hcard3 (heq' v0 hv0)
      have h0 := hall0 u0 (Finset.mem_erase.mpr ⟨huv0, hu0⟩)
      linarith
    · exact no_stress_on_five_generic hgen (fun x hx => List.mem_toFinset.mp (hUS hx))
        h5 hsym' heq' hnn' hpos'
  have he_not_U : e ∉ U := by
    intro heU
    have he' : e ∈ droppedVerts γ γ' := by rw [← hU_eq]; exact Finset.mem_coe.mpr heU
    rcases he' with ⟨r, hr, hr0, h1' | h2'⟩
    · rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨k, hk, hget⟩
      simp only [List.length_zip, List.length_tail] at hk
      have hk1 : k + 1 < γ.length := by omega
      simp only [List.getElem_zip, List.getElem_tail] at hget
      have h1'' : γ[k]'(by omega) = e := by rw [← hget] at h1'; exact h1'.symm
      have hidx := hgen.1.getElem_inj_iff.mp h1''
      omega
    · rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨k, hk, hget⟩
      simp only [List.length_zip, List.length_tail] at hk
      have hk1 : k + 1 < γ.length := by omega
      simp only [List.getElem_zip, List.getElem_tail] at hget
      have h2'' : γ[k + 1]'hk1 = e := by rw [← hget] at h2'; exact h2'.symm
      have hidx := hgen.1.getElem_inj_iff.mp h2''
      have hk_eq : k = γ.length - 2 := by omega
      subst hk_eq
      have e1 : γ.length - 2 + 1 = γ.length - 1 := by omega
      have hr_eq : r = (γ[γ.length - 2]'(by omega), e) := by rw [← hget]; simp [e, e1]
      rw [hr_eq] at hr0
      dsimp only at hr0
      omega
  have hU_sub_erase : U ⊆ S.erase e := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, hUS hx⟩
    intro hxe; subst hxe; exact he_not_U hx
  have hS_card : S.card = γ.length := List.toFinset_card_of_nodup hgen.1
  have heS : e ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hle_er : U.card ≤ S.card - 1 := by
    have := Finset.card_le_card hU_sub_erase
    rw [Finset.card_erase_of_mem heS] at this
    exact this
  exact ⟨⟨U, hU_eq, hU_ge6⟩, by omega⟩

private lemma inner_dir_lt_one_of_not_collinear {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hnc : ¬ Collinear ℝ ({a, b, c} : Set E)) :
    @inner ℝ E _ (direction a b) (direction a c) < 1 := by
  have hle : @inner ℝ E _ (direction a b) (direction a c) ≤ 1 := by
    calc @inner ℝ E _ (direction a b) (direction a c)
        ≤ ‖direction a b‖ * ‖direction a c‖ := real_inner_le_norm _ _
      _ = 1 * 1 := by rw [direction_norm_eq_one hab, direction_norm_eq_one hac]
      _ = 1 := by norm_num
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hsq : ‖direction a b - direction a c‖ ^ 2 = 0 := by
      have hexp := norm_sub_sq_real (direction a b) (direction a c)
      rw [direction_norm_eq_one hab, direction_norm_eq_one hac, heq] at hexp
      linarith
    have hdeq : direction a b = direction a c :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    apply hnc
    apply collinear_of_sub_eq_smul (t := ‖c - a‖ * ‖b - a‖⁻¹)
    calc c - a = ‖c - a‖ • direction a c := (smul_direction hac).symm
      _ = ‖c - a‖ • direction a b := by rw [hdeq]
      _ = (‖c - a‖ * ‖b - a‖⁻¹) • (b - a) := by simp only [direction, smul_smul]

private lemma norm_sub_lt_two_of_not_collinear {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hnc : ¬ Collinear ℝ ({a, b, c} : Set E)) :
    ‖direction a b - direction a c‖ < 2 := by
  have hle : ‖direction a b - direction a c‖ ≤ 2 := by
    calc ‖direction a b - direction a c‖
        ≤ ‖direction a b‖ + ‖direction a c‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [direction_norm_eq_one hab, direction_norm_eq_one hac]
      _ = 2 := by norm_num
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hsq : ‖direction a b - direction a c‖ ^ 2 = 4 := by rw [heq]; norm_num
    have hexp := norm_sub_sq_real (direction a b) (direction a c)
    rw [direction_norm_eq_one hab, direction_norm_eq_one hac] at hexp
    have hinn : @inner ℝ E _ (direction a b) (direction a c) = -1 := by linarith
    have hadd : ‖direction a b + direction a c‖ ^ 2 = 0 := by
      have hexp2 := norm_add_sq_real (direction a b) (direction a c)
      rw [direction_norm_eq_one hab, direction_norm_eq_one hac, hinn] at hexp2
      linarith
    have hneg : direction a c = -direction a b :=
      eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd))
    apply hnc
    apply collinear_of_sub_eq_smul (t := -(‖c - a‖ * ‖b - a‖⁻¹))
    calc c - a = ‖c - a‖ • direction a c := (smul_direction hac).symm
      _ = ‖c - a‖ • (-direction a b) := by rw [hneg]
      _ = (-(‖c - a‖ * ‖b - a‖⁻¹)) • (b - a) := by simp only [direction, smul_neg, neg_smul, smul_smul]

private lemma dist_potential_coeff_bounds {e u v : E}
    (heu : e ≠ u) (hev : e ≠ v) (huv : u ≠ v) (hnc : ¬ Collinear ℝ ({e, u, v} : Set E)) :
    0 < @inner ℝ E _ (direction e v - direction e u) (direction u v) ∧
    @inner ℝ E _ (direction e v - direction e u) (direction u v) < 2 := by
  have h1 : @inner ℝ E _ (direction e v - direction e u) (v - u) =
      (‖v - e‖ + ‖u - e‖) * (1 - @inner ℝ E _ (direction e v) (direction e u)) := by
    have hv_eq : v - e = ‖v - e‖ • direction e v := (smul_direction hev).symm
    have hu_eq : u - e = ‖u - e‖ • direction e u := (smul_direction heu).symm
    have hvu : v - u = ‖v - e‖ • direction e v - ‖u - e‖ • direction e u := by
      rw [← hv_eq, ← hu_eq]; abel
    rw [hvu, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      direction_norm_eq_one hev, direction_norm_eq_one heu, real_inner_comm (direction e u) (direction e v)]
    ring
  have hpos_vu : (0 : ℝ) < ‖v - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
  have hpos_sum : 0 < ‖v - e‖ + ‖u - e‖ :=
    add_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hev.symm)) (norm_pos_iff.mpr (sub_ne_zero.mpr heu.symm))
  have hset : ({e, v, u} : Set E) = {e, u, v} := by ext x; simp; tauto
  have hlt1 : @inner ℝ E _ (direction e v) (direction e u) < 1 :=
    inner_dir_lt_one_of_not_collinear hev heu (by rw [hset]; exact hnc)
  have hpos_c : 0 < @inner ℝ E _ (direction e v - direction e u) (direction u v) := by
    simp only [direction, inner_smul_right]
    have h1' : @inner ℝ E _ (direction e v - direction e u) (v - u) > 0 := by
      rw [h1]; exact mul_pos hpos_sum (by linarith)
    exact mul_pos hpos_vu h1'
  have hlt2 : @inner ℝ E _ (direction e v - direction e u) (direction u v) < 2 := by
    calc @inner ℝ E _ (direction e v - direction e u) (direction u v)
        ≤ ‖direction e v - direction e u‖ * ‖direction u v‖ := real_inner_le_norm _ _
      _ = ‖direction e v - direction e u‖ * 1 := by rw [direction_norm_eq_one huv]
      _ = ‖direction e v - direction e u‖ := mul_one _
      _ < 2 := norm_sub_lt_two_of_not_collinear hev heu (by rw [hset]; exact hnc)
  exact ⟨hpos_c, hlt2⟩

private lemma card_ordered_dropped_eq_two_mul {γ γ' : List E} (hγ : IsRope γ) (hgen : IsGeneric γ) :
    let S := γ.toFinset
    (∑ x ∈ S, ∑ u ∈ S.erase x, if edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x then 1 else 0) =
      2 * droppedEdgeCount γ γ' := by
  classical
  dsimp only
  set S := γ.toFinset
  have haux : ∀ (l : List E), IsRope l → l.Nodup → (∀ z ∈ l, z ∈ S) →
      (∑ x ∈ S, ∑ u ∈ S.erase x, if edgeCount γ' u x = 0 ∧ 0 < edgeCount l u x then 1 else 0) =
        2 * ((l.zip l.tail).map fun p => if edgeCount γ' p.1 p.2 = 0 then 1 else 0).sum := by
    intro l hl hnd hsub
    induction l with
    | nil => simp [edgeCount]
    | cons a rest ih =>
      cases rest with
      | nil => simp [edgeCount]
      | cons b tl =>
        have hab : a ≠ b := hl 0 (by simp)
        have hnd1 := List.nodup_cons.mp hnd
        have ha_not : a ∉ b :: tl := hnd1.1
        have htl_rope : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
        have htl_sub : ∀ z ∈ b :: tl, z ∈ S := fun z hz => hsub z (List.mem_cons_of_mem a hz)
        have hih := ih htl_rope hnd1.2 htl_sub
        have hstep_rhs : ((a :: b :: tl).zip (a :: b :: tl).tail).map
            (fun p => if edgeCount γ' p.1 p.2 = 0 then 1 else 0) =
            (if edgeCount γ' a b = 0 then 1 else 0) ::
            ((b :: tl).zip (b :: tl).tail).map (fun p => if edgeCount γ' p.1 p.2 = 0 then 1 else 0) := by
          simp
        rw [hstep_rhs, List.sum_cons, mul_add, ← hih]
        have hsplit_lhs : ∀ x ∈ S, ∀ u ∈ S.erase x,
            (if edgeCount γ' u x = 0 ∧ 0 < edgeCount (a :: b :: tl) u x then (1 : ℕ) else 0) =
            (if edgeCount γ' u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) +
            (if edgeCount γ' u x = 0 ∧ 0 < edgeCount (b :: tl) u x then 1 else 0) := by
          intro x _ u _
          rw [edgeCount_cons_cons]
          by_cases hpair : (a = u ∧ b = x) ∨ (a = x ∧ b = u)
          · have hrest0 : edgeCount (b :: tl) u x = 0 := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact edgeCount_eq_zero_of_not_mem ha_not
              · rw [edgeCount_symm]; exact edgeCount_eq_zero_of_not_mem ha_not
            rw [if_pos hpair, hrest0]
            by_cases h0 : edgeCount γ' u x = 0 <;> simp [h0, hpair]
          · rw [if_neg hpair, zero_add]
            simp [hpair]
        have hsum_add : (∑ x ∈ S, ∑ u ∈ S.erase x,
            if edgeCount γ' u x = 0 ∧ 0 < edgeCount (a :: b :: tl) u x then 1 else 0) =
            (∑ x ∈ S, ∑ u ∈ S.erase x,
              if edgeCount γ' u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) +
            (∑ x ∈ S, ∑ u ∈ S.erase x,
              if edgeCount γ' u x = 0 ∧ 0 < edgeCount (b :: tl) u x then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro u hu
          exact hsplit_lhs x hx u hu
        rw [hsum_add]
        congr 1
        have haS : a ∈ S := hsub a (by simp)
        have hbS : b ∈ S := hsub b (by simp)
        have hinner : ∀ x ∈ S,
            (∑ u ∈ S.erase x, if edgeCount γ' u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) =
            (if x = b ∧ edgeCount γ' a b = 0 then 1 else 0) +
            (if x = a ∧ edgeCount γ' a b = 0 then 1 else 0) := by
          intro x _
          by_cases hxb : x = b
          · rw [hxb]
            have ha_in : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, haS⟩
            rw [Finset.sum_eq_single a]
            · simp [hab.symm]
            · intro u _ hua
              have : ¬ ((a = u ∧ b = b) ∨ (a = b ∧ b = u)) := by
                rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                · exact hua h1.symm
                · exact hab h1
              rw [if_neg (fun h => this h.2)]
            · intro hnm; exact absurd ha_in hnm
          · by_cases hxa : x = a
            · rw [hxa]
              have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
              rw [Finset.sum_eq_single b]
              · simp [hab, edgeCount_symm γ' b a]
              · intro u _ hub
                have : ¬ ((a = u ∧ b = a) ∨ (a = a ∧ b = u)) := by
                  rintro (⟨_, h2⟩ | ⟨_, h2⟩)
                  · exact hab h2.symm
                  · exact hub h2.symm
                rw [if_neg (fun h => this h.2)]
              · intro hnm; exact absurd hb_in hnm
            · have h0 : ∑ u ∈ S.erase x,
                  (if edgeCount γ' u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro u _
                have h1 : b ≠ x := Ne.symm hxb
                have h2 : a ≠ x := Ne.symm hxa
                simp [h1, h2]
              rw [h0]
              simp [hxb, hxa]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        by_cases h0 : edgeCount γ' a b = 0
        · simp [h0, haS, hbS]
        · simp [h0]
  exact haux γ hγ hgen.1 (fun z hz => List.mem_toFinset.mpr hz)

private lemma tail_deg_le_two_dropped {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    (hsub : ∀ x ∈ γ', x ∈ γ)
    (h3_drop : 3 ≤ droppedEdgeCount γ γ')
    (htail_kept : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) :
    edgeDeg γ' (γ[γ.length - 1]'(by omega)) ≤ 2 * droppedEdgeCount γ γ' := by
  classical
  set e := γ[γ.length - 1]'(by omega)
  set S := γ.toFinset
  have heS : e ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  let f : E → E := fun x => if x = e then 0 else direction e x
  let w : E → E → ℝ := fun u x => (edgeCount γ' u x : ℝ) - (edgeCount γ u x : ℝ)
  have hw_sym : ∀ u x, w u x = w x u := fun u x => by
    simp only [w, edgeCount_symm γ' u x, edgeCount_symm γ u x]
  have hsum1 : ∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f x) (direction u x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have h1 := force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) hx
    have h2 := force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hx
    have hfeq : force γ' x - force γ x = 0 := by rw [hforce, sub_self]
    rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
    have h0 := congrArg (fun v => @inner ℝ E _ (f x) v) hfeq
    rw [inner_zero_right, inner_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro u _
    rw [← sub_smul, inner_smul_right]
  have hswap : ∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f u) (direction u x) = 0 := by
    have h1 : ∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f u) (direction u x) =
        ∑ u ∈ S, ∑ x ∈ S.erase u, w u x * @inner ℝ E _ (f u) (direction u x) := by
      have hconv : ∀ A : E → E → ℝ,
          (∑ x ∈ S, ∑ u ∈ S.erase x, A x u) = ∑ x ∈ S, ∑ u ∈ S, if u = x then 0 else A x u := by
        intro A
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.add_sum_erase _ _ hx, if_pos rfl, zero_add]
        apply Finset.sum_congr rfl
        intro u hu
        rw [if_neg (Finset.mem_erase.mp hu).1]
      rw [hconv, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.add_sum_erase _ _ hu, if_pos rfl, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_neg (Finset.mem_erase.mp hx).1.symm]
    rw [h1]
    have h2 : ∑ u ∈ S, ∑ x ∈ S.erase u, w u x * @inner ℝ E _ (f u) (direction u x) =
        -(∑ u ∈ S, ∑ x ∈ S.erase u, w x u * @inner ℝ E _ (f u) (direction x u)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [hw_sym u x, direction_swap u x, inner_neg_right, mul_neg, neg_neg]
    rw [h2, hsum1, neg_zero]
  have hdouble : ∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f x - f u) (direction u x) = 0 := by
    have h : ∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f x - f u) (direction u x) =
        (∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f x) (direction u x)) -
        (∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f u) (direction u x)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [inner_sub_left, mul_sub]
    rw [h, hsum1, hswap, sub_zero]
  -- Extract the x = e and u = e terms
  have hdeg_e_sum : ∑ u ∈ S.erase e, w u e = (edgeDeg γ' e : ℝ) - 1 := by
    have h1 := edgeDeg_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) heS
    have h2 := edgeDeg_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) heS
    have hdg1 := edgeDeg_gamma_last hγ hgen (by omega)
    simp only [w, Finset.sum_sub_distrib]
    have h1R : (∑ u ∈ S.erase e, (edgeCount γ' u e : ℝ)) = (edgeDeg γ' e : ℝ) := by
      rw [← Nat.cast_sum, h1]
    have h2R : (∑ u ∈ S.erase e, (edgeCount γ u e : ℝ)) = (1 : ℝ) := by
      rw [← Nat.cast_sum, ← h2, hdg1, Nat.cast_one]
    linarith
  have hx_eq_e : ∑ u ∈ S.erase e, w u e * @inner ℝ E _ (f e - f u) (direction u e) =
      (edgeDeg γ' e : ℝ) - 1 := by
    rw [← hdeg_e_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hue : u ≠ e := (Finset.mem_erase.mp hu).1
    simp only [f, hue, ↓reduceIte, zero_sub]
    rw [direction_swap e u, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, direction_norm_eq_one hue.symm]
    ring
  have hsplit_main : ∑ x ∈ S, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f x - f u) (direction u x) =
      2 * ((edgeDeg γ' e : ℝ) - 1) +
      ∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x, w u x * @inner ℝ E _ (f x - f u) (direction u x) := by
    rw [← Finset.add_sum_erase _ _ heS, hx_eq_e]
    have hinner_split : ∑ x ∈ S.erase e, ∑ u ∈ S.erase x, w u x * @inner ℝ E _ (f x - f u) (direction u x) =
        (∑ x ∈ S.erase e, w e x) +
        ∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x, w u x * @inner ℝ E _ (f x - f u) (direction u x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
      have he_in : e ∈ S.erase x := Finset.mem_erase.mpr ⟨hxe.symm, heS⟩
      rw [← Finset.add_sum_erase _ _ he_in, Finset.erase_right_comm]
      congr 1
      simp only [f, hxe, ↓reduceIte, sub_zero, real_inner_self_eq_norm_sq, direction_norm_eq_one hxe.symm]
      ring
    rw [hinner_split]
    have hsym_sum : ∑ x ∈ S.erase e, w e x = (edgeDeg γ' e : ℝ) - 1 := by
      rw [← hdeg_e_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact hw_sym e x
    rw [hsym_sum]
    ring
  -- Bound the non-e double sum from below by -2 * (2 * droppedEdgeCount) strictly
  have hterm_ge : ∀ x ∈ S.erase e, ∀ u ∈ (S.erase e).erase x,
      (if edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x then (-2 : ℝ) else 0) ≤
        w u x * @inner ℝ E _ (f x - f u) (direction u x) := by
    intro x hx u hu
    have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have hux : u ≠ x := (Finset.mem_erase.mp hu).1
    have hue : u ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huS : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    have hnc : ¬ Collinear ℝ ({e, u, x} : Set E) :=
      hgen.2.1 e (List.mem_toFinset.mp heS) u (List.mem_toFinset.mp huS) x (List.mem_toFinset.mp hxS)
        hue.symm hxe.symm hux
    obtain ⟨hc_pos, hc_lt2⟩ := dist_potential_coeff_bounds hue.symm hxe.symm hux hnc
    simp only [f, hxe, hue, ↓reduceIte]
    by_cases hdrop : edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x
    · rw [if_pos hdrop]
      have hle1 := edgeCount_le_one_of_nodup hgen.1 u x
      have hg1 : edgeCount γ u x = 1 := by omega
      have hw_neg1 : w u x = -1 := by simp [w, hdrop.1, hg1]
      rw [hw_neg1]
      linarith
    · rw [if_neg hdrop]
      have hw_nn : 0 ≤ w u x := by
        have hle1 := edgeCount_le_one_of_nodup hgen.1 u x
        have hleN : edgeCount γ u x ≤ edgeCount γ' u x := by
          by_cases h0 : edgeCount γ u x = 0
          · omega
          · have hne0 : edgeCount γ' u x ≠ 0 := fun hc => hdrop ⟨hc, Nat.pos_of_ne_zero h0⟩
            omega
        have hleR : (edgeCount γ u x : ℝ) ≤ (edgeCount γ' u x : ℝ) := by exact_mod_cast hleN
        dsimp [w]; linarith
      exact mul_nonneg hw_nn (le_of_lt hc_pos)
  -- Check strict inequality on at least one dropped pair (from 3 ≤ droppedEdgeCount)
  have hcount_all := card_ordered_dropped_eq_two_mul hγ hgen (γ' := γ')
  have hno_drop_e : ∀ u ∈ S.erase e, ¬ (edgeCount γ' u e = 0 ∧ 0 < edgeCount γ u e) := by
    intro u hu ⟨h0, hpos⟩
    have hu_in : u ∈ γ := List.mem_toFinset.mp (Finset.mem_erase.mp hu).2
    by_cases hp : u = γ[γ.length - 2]'(by omega)
    · rw [hp] at h0; omega
    · have h0' : edgeCount γ u e = 0 := edgeCount_gamma_at_last_eq_zero hgen (by omega) hu_in hp
      omega
  have hcount_non_e : (∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x,
      if edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x then (1 : ℕ) else 0) =
      2 * droppedEdgeCount γ γ' := by
    rw [← hcount_all, ← Finset.add_sum_erase _ _ heS]
    have h0e : ∑ u ∈ S.erase e, (if edgeCount γ' u e = 0 ∧ 0 < edgeCount γ u e then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [if_neg (hno_drop_e u hu)]
    rw [h0e, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
    have he_in : e ∈ S.erase x := Finset.mem_erase.mpr ⟨hxe.symm, heS⟩
    rw [← Finset.add_sum_erase _ _ he_in, Finset.erase_right_comm]
    have h0ex : ¬ (edgeCount γ' e x = 0 ∧ 0 < edgeCount γ e x) := by
      rw [edgeCount_symm γ' e x, edgeCount_symm γ e x]
      exact hno_drop_e x hx
    rw [if_neg h0ex, zero_add]
  have hex_drop : ∃ x ∈ S.erase e, ∃ u ∈ (S.erase e).erase x,
      edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x,
        if edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x then (1 : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro u hu
      have hn : ¬ (edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x) := fun h => by
        have := hnone x hx u hu h.1; omega
      rw [if_neg hn]
    omega
  rcases hex_drop with ⟨x0, hx0, u0, hu0, hd0, hdp0⟩
  have hstrict0 : (-2 : ℝ) < w u0 x0 * @inner ℝ E _ (f x0 - f u0) (direction u0 x0) := by
    have hxe := (Finset.mem_erase.mp hx0).1
    have hxS := (Finset.mem_erase.mp hx0).2
    have hux := (Finset.mem_erase.mp hu0).1
    have hue := (Finset.mem_erase.mp (Finset.mem_erase.mp hu0).2).1
    have huS := (Finset.mem_erase.mp (Finset.mem_erase.mp hu0).2).2
    have hnc : ¬ Collinear ℝ ({e, u0, x0} : Set E) :=
      hgen.2.1 e (List.mem_toFinset.mp heS) u0 (List.mem_toFinset.mp huS) x0 (List.mem_toFinset.mp hxS)
        hue.symm hxe.symm hux
    obtain ⟨_, hc_lt2⟩ := dist_potential_coeff_bounds hue.symm hxe.symm hux hnc
    simp only [f, hxe, hue, ↓reduceIte]
    have hle1 := edgeCount_le_one_of_nodup hgen.1 u0 x0
    have hg1 : edgeCount γ u0 x0 = 1 := by omega
    have hw_neg1 : w u0 x0 = -1 := by simp [w, hd0, hg1]
    rw [hw_neg1]
    linarith
  have hsum_lt : (∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x,
      if edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x then (-2 : ℝ) else 0) <
      ∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x,
        w u x * @inner ℝ E _ (f x - f u) (direction u x) := by
    apply Finset.sum_lt_sum
    · intro x hx
      exact Finset.sum_le_sum (fun u hu => hterm_ge x hx u hu)
    · refine ⟨x0, hx0, ?_⟩
      apply Finset.sum_lt_sum
      · intro u hu; exact hterm_ge x0 hx0 u hu
      · refine ⟨u0, hu0, ?_⟩
        rw [if_pos ⟨hd0, hdp0⟩]
        exact hstrict0
  have hsum_neg2 : (∑ x ∈ S.erase e, ∑ u ∈ (S.erase e).erase x,
      if edgeCount γ' u x = 0 ∧ 0 < edgeCount γ u x then (-2 : ℝ) else 0) =
      (-2 : ℝ) * ((2 * droppedEdgeCount γ γ' : ℕ) : ℝ) := by
    rw [← hcount_non_e, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  rw [hdouble] at hsplit_main
  rw [hsum_neg2] at hsum_lt
  push_cast at hsum_lt
  have hltR : (edgeDeg γ' e : ℝ) - 1 < 2 * (droppedEdgeCount γ γ' : ℝ) := by linarith
  have hltN : edgeDeg γ' e < 2 * droppedEdgeCount γ γ' + 1 := by
    have h1 : (edgeDeg γ' e : ℝ) < ((2 * droppedEdgeCount γ γ' + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1
  omega

private lemma exists_beyond_hairpin_target {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    (hsub : ∀ x ∈ γ', x ∈ γ)
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hext : ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1])
    (hi4 : i + 4 < γ'.length) (hstart : γ'[0]'(by omega) = γ'[i + 1])
    (hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1])
    (h4eq : (2 : ℝ) • direction (γ'[i]'(by omega)) γ'[i + 1] +
      direction (γ'[1]'(by omega)) γ'[i + 1] +
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] =
      direction (γ[1]'(by omega)) γ'[i + 1])
    (hdup_eq : γ'[i + 2]'hi = γ'[i]'(by omega)) :
    let b := γ'[i + 1]
    let a := γ'[i]'(by omega)
    ∃ u ∈ γ, u ≠ a ∧ u ≠ b ∧ edgeCount γ u a < edgeCount γ' u a ∧
      0 < @inner ℝ E _ (a - b) (u - a) := by
  classical
  dsimp only
  set b := γ'[i + 1]
  set a := γ'[i]'(by omega)
  set p := γ'[1]'(by omega)
  set q := γ'[γ'.length - 2]'(by omega)
  set S := γ.toFinset
  have ha_in : a ∈ γ := hsub a (List.getElem_mem _)
  have hb_in : b ∈ γ := hsub b (List.getElem_mem _)
  have haS : a ∈ S := List.mem_toFinset.mpr ha_in
  have hbS : b ∈ S := List.mem_toFinset.mpr hb_in
  have hab : a ≠ b := hγ' i (by omega)
  have hpb : p ≠ b := (hstart ▸ hγ' 0 (by omega)).symm
  have hqb : q ≠ b := by
    have h := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h
    exact h
  have hax1 : a ≠ γ[1]'(by omega) := by
    intro heq
    rcases hext with ⟨L, hL⟩
    have hLa : L a < L b := hL a ha_in hab
    have hLp : L p < L b := hL p (hsub p (List.getElem_mem _)) hpb
    have hLq : L q < L b := hL q (hsub q (List.getElem_mem _)) hqb
    have hLdir := congrArg L h4eq
    rw [heq] at hLdir
    simp only [direction, map_add, map_smul, map_sub, smul_eq_mul] at hLdir
    have hia : (0 : ℝ) < ‖b - a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
    have hip : (0 : ℝ) < ‖b - p‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm))
    have hiq : (0 : ℝ) < ‖b - q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hqb.symm))
    have ha_eq : L (γ[1]'(by omega)) = L a := by rw [← heq]
    have hna_eq : ‖b - γ[1]'(by omega)‖ = ‖b - a‖ := by rw [← heq]
    rw [ha_eq, hna_eq] at hLdir
    nlinarith
  have hba_g0 : edgeCount γ b a = 0 := by
    rw [edgeCount_symm, ← hb]
    exact edgeCount_gamma_at_zero_eq_zero hgen (by omega) ha_in hax1
  -- Show 2 ≤ edgeCount γ' b a from indices i and i+1 in γ'.zip γ'.tail
  have hba_ge2 : 2 ≤ edgeCount γ' b a := by
    set l1 := γ'.take i
    set l2 := γ'.drop (i + 3)
    have hsplit : γ' = l1 ++ a :: b :: a :: l2 := by
      have h1 := List.take_append_drop i γ'
      have h2 : γ'.drop i = a :: b :: a :: l2 := by
        rw [List.drop_eq_getElem_cons (by omega : i < γ'.length)]
        congr 1
        rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
        congr 1
        rw [List.drop_eq_getElem_cons hi, hdup_eq]
      rw [← h2, h1]
    have hzip_append : ∀ (xs : List E) (x : E) (ys : List E),
        (xs ++ x :: ys).zip (xs ++ x :: ys).tail =
          (xs ++ [x]).zip (xs ++ [x]).tail ++ (x :: ys).zip ys := by
      intro xs x ys
      induction xs with
      | nil => simp
      | cons z zs ih =>
        cases zs with
        | nil => simp
        | cons w ws =>
          simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.cons_eq_cons, true_and]
          exact ih
    have hzip : γ'.zip γ'.tail =
        (l1 ++ [a]).zip (l1 ++ [a]).tail ++ (a, b) :: (b, a) :: (a :: l2).zip l2 := by
      conv_lhs => rw [hsplit]
      rw [hzip_append l1 a (b :: a :: l2)]
      simp
    simp only [edgeCount, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      and_self, or_true, true_or, ↓reduceIte]
    omega
  -- Equilibrium at a paired with direction b a
  let w : E → ℝ := fun u => (edgeCount γ' u a : ℝ) - (edgeCount γ u a : ℝ)
  have hsum : ∑ u ∈ S.erase a, w u * @inner ℝ E _ (direction b a) (direction u a) = 0 := by
    have h1 := force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) haS
    have h2 := force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) haS
    have hfeq : force γ' a - force γ a = 0 := by rw [hforce, sub_self]
    rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
    have h0 := congrArg (fun v => @inner ℝ E _ (direction b a) v) hfeq
    rw [inner_zero_right, inner_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro u _
    rw [← sub_smul, inner_smul_right]
  have hb_in_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
  rw [← Finset.add_sum_erase _ _ hb_in_er] at hsum
  have hwb : (2 : ℝ) ≤ w b * @inner ℝ E _ (direction b a) (direction b a) := by
    rw [real_inner_self_eq_norm_sq, direction_norm_eq_one hab.symm, one_pow, mul_one]
    have hge2R : (2 : ℝ) ≤ (edgeCount γ' b a : ℝ) := by exact_mod_cast hba_ge2
    simp only [w, hba_g0, Nat.cast_zero, sub_zero]
    exact hge2R
  -- Count negative terms (at most 2, each strictly > -1)
  set NegSet := ((S.erase a).erase b).filter (fun u => edgeCount γ' u a < edgeCount γ u a)
  have hNeg_le2 : NegSet.card ≤ 2 := by
    by_contra hgt2
    obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < NegSet.card)
    have hget : ∀ u ∈ NegSet, u ∈ γ ∧ 0 < edgeCount γ u a := by
      intro u hu
      have hm := Finset.mem_filter.mp hu
      have huS := (Finset.mem_erase.mp (Finset.mem_erase.mp hm.1).2).2
      exact ⟨List.mem_toFinset.mp huS, by omega⟩
    exact no_three_neighbors_in_nodup hgen.1 ha_in (hget u1 hu1).1 (hget u2 hu2).1 (hget u3 hu3).1
      h12 h13 h23 (hget u1 hu1).2 (hget u2 hu2).2 (hget u3 hu3).2
  -- Show by contradiction that some u with edgeCount γ u a < edgeCount γ' u a has negative inner product
  by_contra hnone
  push Not at hnone
  have hrem_gt : (-2 : ℝ) < ∑ u ∈ (S.erase a).erase b, w u * @inner ℝ E _ (direction b a) (direction u a) := by
    have hterm : ∀ u ∈ (S.erase a).erase b,
        (if edgeCount γ' u a < edgeCount γ u a then (-1 : ℝ) else 0) ≤
          w u * @inner ℝ E _ (direction b a) (direction u a) := by
      intro u hu
      have hub : u ≠ b := (Finset.mem_erase.mp hu).1
      have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have huS : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
      have hu_in : u ∈ γ := List.mem_toFinset.mp huS
      by_cases hneg : edgeCount γ' u a < edgeCount γ u a
      · rw [if_pos hneg]
        have hle1 := edgeCount_le_one_of_nodup hgen.1 u a
        have hw_eq : w u = -1 := by
          have h0 : edgeCount γ' u a = 0 := by omega
          have h1 : edgeCount γ u a = 1 := by omega
          simp [w, h0, h1]
        have hnc : ¬ Collinear ℝ ({a, b, u} : Set E) := hgen.2.1 a ha_in b hb_in u hu_in hab hua.symm hub.symm
        have hlt1 : @inner ℝ E _ (direction b a) (direction u a) < 1 := by
          rw [direction_swap a b, direction_swap a u, inner_neg_left, inner_neg_right, neg_neg]
          exact inner_dir_lt_one_of_not_collinear hab hua.symm hnc
        rw [hw_eq]
        linarith
      · rw [if_neg hneg]
        by_cases hpos : edgeCount γ u a < edgeCount γ' u a
        · have hle_inner := hnone u hu_in hua hub hpos
          have hw_pos : 0 < w u := by
            have hltR : (edgeCount γ u a : ℝ) < (edgeCount γ' u a : ℝ) := by exact_mod_cast hpos
            dsimp [w]; linarith
          have hinn_nn : 0 ≤ @inner ℝ E _ (direction b a) (direction u a) := by
            have hinv1 : (0 : ℝ) < ‖a - b‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
            have hinv2 : (0 : ℝ) < ‖a - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hua.symm))
            simp only [direction, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            have hsub : @inner ℝ E _ (a - b) (a - u) = -@inner ℝ E _ (a - b) (u - a) := by
              rw [← inner_neg_right, neg_sub]
            rw [hsub]
            exact mul_nonneg (le_of_lt hinv2) (mul_nonneg (le_of_lt hinv1) (by linarith))
          exact mul_nonneg (le_of_lt hw_pos) hinn_nn
        · have heq_w : edgeCount γ' u a = edgeCount γ u a := by omega
          simp [w, heq_w]
    by_cases hNemp : NegSet.Nonempty
    · rcases hNemp with ⟨u0, hu0⟩
      have hm0 := Finset.mem_filter.mp hu0
      have hub0 : u0 ≠ b := (Finset.mem_erase.mp hm0.1).1
      have hua0 : u0 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hm0.1).2).1
      have hu0_in : u0 ∈ γ := List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm0.1).2).2
      have hnc0 : ¬ Collinear ℝ ({a, b, u0} : Set E) :=
        hgen.2.1 a ha_in b hb_in u0 hu0_in hab hua0.symm hub0.symm
      have hlt1 : @inner ℝ E _ (direction b a) (direction u0 a) < 1 := by
        rw [direction_swap a b, direction_swap a u0, inner_neg_left, inner_neg_right, neg_neg]
        exact inner_dir_lt_one_of_not_collinear hab hua0.symm hnc0
      have hle1 := edgeCount_le_one_of_nodup hgen.1 u0 a
      have hw0 : w u0 = -1 := by
        have h0 : edgeCount γ' u0 a = 0 := by omega
        have h1 : edgeCount γ u0 a = 1 := by omega
        simp [w, h0, h1]
      have hsum_neg : (∑ u ∈ (S.erase a).erase b,
          if edgeCount γ' u a < edgeCount γ u a then (-1 : ℝ) else 0) = -(NegSet.card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        change (NegSet.card : ℝ) * (-1) = -(NegSet.card : ℝ)
        ring
      have hlt_sum : -(NegSet.card : ℝ) <
          ∑ u ∈ (S.erase a).erase b, w u * @inner ℝ E _ (direction b a) (direction u a) := by
        rw [← hsum_neg]
        apply Finset.sum_lt_sum
        · exact hterm
        · refine ⟨u0, hm0.1, ?_⟩
          rw [if_pos hm0.2, hw0]
          linarith
      have hcardR : (NegSet.card : ℝ) ≤ 2 := by exact_mod_cast hNeg_le2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hNemp
      have hge0 : (0 : ℝ) ≤ ∑ u ∈ (S.erase a).erase b,
          w u * @inner ℝ E _ (direction b a) (direction u a) := by
        apply Finset.sum_nonneg
        intro u hu
        have hnot : ¬ (edgeCount γ' u a < edgeCount γ u a) := fun h => by
          have : u ∈ NegSet := Finset.mem_filter.mpr ⟨hu, h⟩
          rw [hNemp] at this; exact Finset.notMem_empty u this
        have := hterm u hu
        rwa [if_neg hnot] at this
      linarith
  linarith

private lemma dropped_deg_ge_four_of_drop_eq_three {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    (hsub : ∀ x ∈ γ', x ∈ γ)
    (hU6 : ∀ U : Finset E, (U : Set E) = droppedVerts γ γ' → U.card = 6)
    (hdrop3 : droppedEdgeCount γ γ' = 3)
    (hlast_kept : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)))
    (hall_deg : ∀ x ∈ γ, 2 ≤ edgeDeg γ' x ∧ edgeDeg γ' x % 2 = 0)
    (hb_deg4 : edgeDeg γ' (γ[0]'(by omega)) = 4) :
    ∀ u ∈ droppedVerts γ γ', 4 ≤ edgeDeg γ' u := by
  classical
  set S := γ.toFinset
  obtain ⟨U, hU_eq, _⟩ := droppedVerts_eq_finset γ γ'
  have hUcard : U.card = 6 := hU6 U hU_eq
  have hUS : U ⊆ S := by
    intro u hu
    have hu' : u ∈ droppedVerts γ γ' := by rw [← hU_eq]; exact Finset.mem_coe.mpr hu
    rcases hu' with ⟨r, hr, _, rfl | rfl⟩
    · exact List.mem_toFinset.mpr (mem_of_mem_zip_tail hr).1
    · exact List.mem_toFinset.mpr (mem_of_mem_zip_tail hr).2
  -- Define dropped-edge degree d_drop(u) = card of {w ∈ S.erase u : ec w u = 0 ∧ edgeCount γ w u > 0}
  let dDrop : E → ℕ := fun x =>
    ∑ w ∈ S.erase x, if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0
  have hdDrop_ge1 : ∀ x ∈ U, 1 ≤ dDrop x := by
    intro x hx
    have hx' : x ∈ droppedVerts γ γ' := by rw [← hU_eq]; exact Finset.mem_coe.mpr hx
    rcases hx' with ⟨r, hr, hr0, h1' | h2'⟩
    · have hmem := mem_of_mem_zip_tail hr
      have hne : r.1 ≠ r.2 := by
        rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨k, hk, hget⟩
        simp only [List.length_zip, List.length_tail] at hk
        have hk1 : k + 1 < γ.length := by omega
        simp only [List.getElem_zip, List.getElem_tail] at hget
        rw [← hget]; exact hγ k hk1
      have h2_in : r.2 ∈ S.erase x := Finset.mem_erase.mpr ⟨h1' ▸ hne.symm, List.mem_toFinset.mpr hmem.2⟩
      have hcond : edgeCount γ' r.2 x = 0 ∧ 0 < edgeCount γ r.2 x := by
        rw [h1', edgeCount_symm γ' r.2 r.1, edgeCount_symm γ r.2 r.1]
        exact ⟨hr0, (edgeCount_pos_iff_mem_zip r.1 r.2).mpr (Or.inl hr)⟩
      have hle := Finset.single_le_sum (f := fun w => if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0)
        (fun _ _ => Nat.zero_le _) h2_in
      rw [if_pos hcond] at hle
      exact hle
    · have hmem := mem_of_mem_zip_tail hr
      have hne : r.1 ≠ r.2 := by
        rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨k, hk, hget⟩
        simp only [List.length_zip, List.length_tail] at hk
        have hk1 : k + 1 < γ.length := by omega
        simp only [List.getElem_zip, List.getElem_tail] at hget
        rw [← hget]; exact hγ k hk1
      have h1_in : r.1 ∈ S.erase x := Finset.mem_erase.mpr ⟨h2' ▸ hne, List.mem_toFinset.mpr hmem.1⟩
      have hcond : edgeCount γ' r.1 x = 0 ∧ 0 < edgeCount γ r.1 x := by
        rw [h2']
        exact ⟨hr0, (edgeCount_pos_iff_mem_zip r.1 r.2).mpr (Or.inl hr)⟩
      have hle := Finset.single_le_sum (f := fun w => if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0)
        (fun _ _ => Nat.zero_le _) h1_in
      rw [if_pos hcond] at hle
      exact hle
  have hsum_dDrop : ∑ x ∈ U, dDrop x = 6 := by
    have hall := card_ordered_dropped_eq_two_mul hγ hgen (γ' := γ')
    have hzero_out : ∀ x ∈ S, x ∉ U → dDrop x = 0 := by
      intro x _ hxU
      apply Finset.sum_eq_zero
      intro w _
      by_cases hc : edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x
      · exfalso
        apply hxU
        rw [← Finset.mem_coe, hU_eq]
        rcases (edgeCount_pos_iff_mem_zip (l := γ) w x).mp hc.2 with hp | hp
        · exact ⟨(w, x), hp, hc.1, Or.inr rfl⟩
        · exact ⟨(x, w), hp, by rw [edgeCount_symm]; exact hc.1, Or.inl rfl⟩
      · rw [if_neg hc]
    have hsum_eq : ∑ x ∈ U, dDrop x = ∑ x ∈ S, dDrop x :=
      Finset.sum_subset hUS (fun x hxS hxU => hzero_out x hxS hxU)
    rw [hsum_eq]
    change (∑ x ∈ S, ∑ w ∈ S.erase x, if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0) = 6
    rw [hall, hdrop3]
  have hdDrop_eq1 : ∀ x ∈ U, dDrop x = 1 := by
    intro x hx
    have hge1 := hdDrop_ge1 x hx
    by_contra hne1
    have hge2 : 2 ≤ dDrop x := by omega
    have hsum_ge : 7 ≤ ∑ z ∈ U, dDrop z := by
      rw [← Finset.add_sum_erase _ _ hx]
      have hrest : 5 ≤ ∑ z ∈ U.erase x, dDrop z := by
        calc 5 = (U.erase x).card := by rw [Finset.card_erase_of_mem hx, hUcard]
          _ = ∑ _z ∈ U.erase x, 1 := by simp
          _ ≤ ∑ z ∈ U.erase x, dDrop z :=
              Finset.sum_le_sum (fun z hz => hdDrop_ge1 z (Finset.mem_erase.mp hz).2)
      omega
    omega
  intro u hu'
  have huU : u ∈ U := Finset.mem_coe.mp (hU_eq.symm ▸ hu')
  have huS : u ∈ S := hUS huU
  have hu_in : u ∈ γ := List.mem_toFinset.mp huS
  by_cases hu0 : u = γ[0]'(by omega)
  · rw [hu0, hb_deg4]
  · have hue : u ≠ γ[γ.length - 1]'(by omega) := by
      intro h
      subst h
      rcases hu' with ⟨r, hr, hr0, h1' | h2'⟩
      · rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨k, hk, hget⟩
        simp only [List.length_zip, List.length_tail] at hk
        have hk1 : k + 1 < γ.length := by omega
        simp only [List.getElem_zip, List.getElem_tail] at hget
        have h1'' : γ[k]'(by omega) = γ[γ.length - 1]'(by omega) := by rw [← hget] at h1'; exact h1'.symm
        have hidx := hgen.1.getElem_inj_iff.mp h1''
        omega
      · rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨k, hk, hget⟩
        simp only [List.length_zip, List.length_tail] at hk
        have hk1 : k + 1 < γ.length := by omega
        simp only [List.getElem_zip, List.getElem_tail] at hget
        have h2'' : γ[k + 1]'hk1 = γ[γ.length - 1]'(by omega) := by rw [← hget] at h2'; exact h2'.symm
        have hidx := hgen.1.getElem_inj_iff.mp h2''
        have hk_eq : k = γ.length - 2 := by omega
        subst hk_eq
        have e1 : γ.length - 2 + 1 = γ.length - 1 := by omega
        have hr_eq : r = (γ[γ.length - 2]'(by omega), γ[γ.length - 1]'(by omega)) := by rw [← hget]; simp [e1]
        rw [hr_eq] at hr0
        dsimp only at hr0
        omega
    have hdeg_even := (hall_deg u hu_in).2
    have hdeg_ge2 := (hall_deg u hu_in).1
    by_contra hlt4
    have hdeg2 : edgeDeg γ' u = 2 := by omega
    -- u is interior (edgeDeg γ u = 2), has dDrop u = 1, and edgeDeg γ' u = 2.
    -- So at u, there is 1 dropped neighbor y (w = -1), 1 kept γ-neighbor (ec ≥ 1), and total deg γ' u = 2,
    -- hence at most 1 positive-weight neighbor, contradicting no-3-collinear / no-4-coplanar!
    have hd1 : dDrop u = 1 := hdDrop_eq1 u huU
    -- Count how many neighbors w ∈ S.erase u have ec w u ≠ edgeCount γ w u
    -- Sum of ec w u is 2, sum of edgeCount γ w u is 2 (since u is interior), and 1 neighbor has ec = 0, edgeCount γ = 1.
    -- So the remaining neighbors have ∑ ec = 2 and ∑ edgeCount γ = 1, meaning at most 1 neighbor has ec > edgeCount γ!
    -- Actually even simpler: the support of w(z) = ec z u - edgeCount γ z u on S.erase u has cardinality ≤ 3!
    have hdeg_g2 : edgeDeg γ u = 2 := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu_in
      have hk0 : 0 < k := by
        by_contra h
        have hk0' : k = 0 := by omega
        exact hu0 (by congr 1)
      have hk1 : k + 1 < γ.length := by
        by_contra h
        have hkl : k = γ.length - 1 := by omega
        exact hue (by congr 1)
      rw [edgeDeg_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) huS]
      have hne_pm : γ[k - 1]'(by omega) ≠ γ[k + 1]'hk1 := by
        intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega
      have hm1 : γ[k - 1]'(by omega) ∈ S.erase γ[k] := Finset.mem_erase.mpr
        ⟨fun heq => by have := hgen.1.getElem_inj_iff.mp heq; omega, List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hm2 : γ[k + 1]'hk1 ∈ S.erase γ[k] := Finset.mem_erase.mpr
        ⟨fun heq => by have := hgen.1.getElem_inj_iff.mp heq; omega, List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hsub2 : ({γ[k - 1]'(by omega), γ[k + 1]'hk1} : Finset E) ⊆ S.erase γ[k] := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_eq : ∑ z ∈ S.erase γ[k], edgeCount γ z γ[k] =
          ∑ z ∈ ({γ[k - 1]'(by omega), γ[k + 1]'hk1} : Finset E), edgeCount γ z γ[k] := by
        symm
        apply Finset.sum_subset hsub2
        intro z hz hnot
        by_contra hne0
        obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_erase.mp hz).2)
        have d := nodup_edge_index_diff hgen.1 hiz hk rfl rfl (Nat.pos_of_ne_zero hne0)
        apply hnot
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases d with h1 | h2
        · left
          have heq_i : iz = k - 1 := by omega
          simp [heq_i]
        · right
          have heq_i : iz = k + 1 := by omega
          simp [heq_i]
      rw [hsum_eq, Finset.sum_pair hne_pm]
      have he1 : edgeCount γ (γ[k - 1]'(by omega)) γ[k] = 1 := by
        have hpos : 0 < edgeCount γ (γ[k - 1]'(by omega)) γ[k] := by
          rw [edgeCount_pos_iff_mem_zip]; left; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by simp; omega, ?_⟩
          have e1 : k - 1 + 1 = k := by omega
          simp [List.getElem_zip, List.getElem_tail, e1]
        have hle := edgeCount_le_one_of_nodup hgen.1 (γ[k - 1]'(by omega)) γ[k]
        omega
      have he2 : edgeCount γ (γ[k + 1]'hk1) γ[k] = 1 := by
        have hpos : 0 < edgeCount γ (γ[k + 1]'hk1) γ[k] := by
          rw [edgeCount_pos_iff_mem_zip]; right; rw [List.mem_iff_getElem]
          refine ⟨k, by simp; omega, ?_⟩
          simp [List.getElem_zip, List.getElem_tail]
        have hle := edgeCount_le_one_of_nodup hgen.1 (γ[k + 1]'hk1) γ[k]
        omega
      omega
    -- Now the support P = {w ∈ S.erase u : ec w u ≠ edgeCount γ w u} has card ≤ 3!
    -- Wait: ec w u > 0 for at most 2 vertices (since ∑ ec = 2), and edgeCount γ w u > 0 and ec = 0 for exactly 1 vertex (dDrop = 1)!
    -- So P ⊆ {w : ec w u > 0} ∪ {w : ec w u = 0 ∧ edgeCount γ w u > 0}, which has card ≤ 2 + 1 = 3!
    set P := (S.erase u).filter (fun w => edgeCount γ' w u ≠ edgeCount γ w u)
    set P1 := (S.erase u).filter (fun w => 0 < edgeCount γ' w u)
    set P2 := (S.erase u).filter (fun w => edgeCount γ' w u = 0 ∧ 0 < edgeCount γ w u)
    have hPsub : P ⊆ P1 ∪ P2 := by
      intro w hw
      have hm := Finset.mem_filter.mp hw
      rw [Finset.mem_union]
      by_cases h0 : edgeCount γ' w u = 0
      · right; exact Finset.mem_filter.mpr ⟨hm.1, h0, by omega⟩
      · left; exact Finset.mem_filter.mpr ⟨hm.1, Nat.pos_of_ne_zero h0⟩
    have hP1_le2 : P1.card ≤ 2 := by
      calc P1.card = ∑ _w ∈ P1, 1 := by simp
        _ ≤ ∑ w ∈ P1, edgeCount γ' w u := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2)
        _ ≤ ∑ w ∈ S.erase u, edgeCount γ' w u := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = edgeDeg γ' u := (edgeDeg_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) huS).symm
        _ = 2 := hdeg2
    have hP2_eq1 : P2.card = 1 := by
      have hsumP2 : ∑ w ∈ S.erase u, (if edgeCount γ' w u = 0 ∧ 0 < edgeCount γ w u then 1 else 0) = P2.card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      exact hsumP2.symm.trans hd1
    have hP_le3 : P.card ≤ 3 := by
      calc P.card ≤ (P1 ∪ P2).card := Finset.card_le_card hPsub
        _ ≤ P1.card + P2.card := Finset.card_union_le P1 P2
        _ ≤ 2 + 1 := by omega
        _ = 3 := by norm_num
    set c : E → ℝ := fun w => ((edgeCount γ' w u : ℝ) - (edgeCount γ w u : ℝ)) * ‖u - w‖⁻¹
    have hsumP : ∑ w ∈ P, c w • (u - w) = 0 := by
      have h1 := force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) huS
      have h2 := force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) huS
      have hfeq : force γ' u - force γ u = 0 := by rw [hforce, sub_self]
      rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
      have hsumS : ∑ w ∈ S.erase u, c w • (u - w) = 0 := by
        rw [← hfeq]
        apply Finset.sum_congr rfl
        intro w _
        simp only [c, direction, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [← hsumS]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw hwP
      have heqN : edgeCount γ' w u = edgeCount γ w u := by
        by_contra hne; exact hwP (Finset.mem_filter.mpr ⟨hw, hne⟩)
      simp [c, heqN]
    have hcolS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ ({x, y, z} : Set E) :=
      fun x hx y hy z hz => hgen.2.1 x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) z (List.mem_toFinset.mp hz)
    have hncS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
        ¬ Coplanar ℝ ({x, y, z, w} : Set E) :=
      fun x hx y hy z hz w hw =>
        hgen.2.2 x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) z (List.mem_toFinset.mp hz) w (List.mem_toFinset.mp hw)
    have hall0 := sum_eq_zero_of_card_le_three_generic hcolS hncS huS (Finset.filter_subset _ _) hP_le3 hsumP
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < P2.card)
    have hm0 := Finset.mem_filter.mp hw0
    have hw0P : w0 ∈ P := Finset.mem_filter.mpr ⟨hm0.1, by omega⟩
    have hc0 := hall0 w0 hw0P
    have hw0_ne : w0 ≠ u := (Finset.mem_erase.mp hm0.1).1
    have hinv : ‖u - w0‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw0_ne.symm))
    have hdiff0 : (edgeCount γ' w0 u : ℝ) - (edgeCount γ w0 u : ℝ) = 0 :=
      (mul_eq_zero.mp hc0).resolve_right hinv
    have heqN : edgeCount γ' w0 u = edgeCount γ w0 u := by
      have : (edgeCount γ' w0 u : ℝ) = (edgeCount γ w0 u : ℝ) := by linarith
      exact_mod_cast this
    omega

open Classical in
/-- Case 1: Exactly 3 dropped edges (matching of 6 vertices), deg e = 6, every dropped vertex has deg ≥ 4. -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ j (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge7 : 7 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let a := γ'[i]'(by omega)
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      let ecg : E → E → ℕ := fun x y => ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      γ[0]'(by omega) = b → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      deg e = 6 →
      4 ≤ ((γ.toFinset.erase e).filter (fun u => ecg u e < ec u e)).card →
      4 ≤ deg a → (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      ((γ.zip γ.tail).map fun p => if ec p.1 p.2 = 0 then 1 else 0).sum = 3 →
      (∀ p ∈ γ.zip γ.tail, ec p.1 p.2 = 0 → 4 ≤ deg p.1 ∧ 4 ≤ deg p.2) →
      1 ≤ ec (γ[γ.length - 2]'(by omega)) e →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
      (∃ u ∈ γ, u ≠ a ∧ u ≠ b ∧ ecg u a < ec u a ∧ 0 < @inner ℝ E _ (a - b) (u - a)) →
      (direction a b = -direction b γ'[i + 2] → γ'[i + 2] = a) →
      direction a b ≠ -direction b γ'[i + 2]

open Classical in
/-- Case 2: At least 4 dropped edges, 6 ≤ deg e ≤ 2 * dropped, and hairpin targets tail endpoint a = e. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ j (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge7 : 7 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let a := γ'[i]'(by omega)
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      let ecg : E → E → ℕ := fun x y => ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      let kdrop : ℕ := ((γ.zip γ.tail).map fun p => if ec p.1 p.2 = 0 then 1 else 0).sum
      γ[0]'(by omega) = b → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      6 ≤ deg e → deg e ≤ 2 * kdrop →
      4 ≤ ((γ.toFinset.erase e).filter (fun u => ecg u e < ec u e)).card →
      (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      4 ≤ kdrop →
      1 ≤ ec (γ[γ.length - 2]'(by omega)) e →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
      a = e →
      (∃ u ∈ γ, u ≠ a ∧ u ≠ b ∧ ecg u a < ec u a ∧ 0 < @inner ℝ E _ (a - b) (u - a)) →
      (direction a b = -direction b γ'[i + 2] → γ'[i + 2] = a) →
      direction a b ≠ -direction b γ'[i + 2]

open Classical in
/-- Case 3: At least 4 dropped edges, 6 ≤ deg e ≤ 2 * dropped, and hairpin targets interior vertex a ≠ e. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ j (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge7 : 7 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let a := γ'[i]'(by omega)
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      let ecg : E → E → ℕ := fun x y => ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      let kdrop : ℕ := ((γ.zip γ.tail).map fun p => if ec p.1 p.2 = 0 then 1 else 0).sum
      γ[0]'(by omega) = b → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      6 ≤ deg e → deg e ≤ 2 * kdrop →
      4 ≤ ((γ.toFinset.erase e).filter (fun u => ecg u e < ec u e)).card →
      4 ≤ deg a → (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      4 ≤ kdrop →
      1 ≤ ec (γ[γ.length - 2]'(by omega)) e →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
      a ≠ e →
      (∃ u ∈ γ, u ≠ a ∧ u ≠ b ∧ ecg u a < ec u a ∧ 0 < @inner ℝ E _ (a - b) (u - a)) →
      (direction a b = -direction b γ'[i + 2] → γ'[i + 2] = a) →
      direction a b ≠ -direction b γ'[i + 2]

theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 γ γ' hγ hγ' hgen hred hge6 hforce hsub i hi
  dsimp only
  intro hb hdeg4 hext hi2 hi4 hstart hend h4eq hlast4 ha_deg4 hall_deg h3_drop htail_kept htail_not_ext hdup hh
  have hdup_eq : γ'[i + 2]'hi = γ'[i]'(by omega) := hdup hh
  have hlast_even : edgeDeg γ' (γ[γ.length - 1]'(by omega)) % 2 = 0 :=
    (hall_deg _ (List.getElem_mem _)).2
  obtain ⟨he_nbrs4, he_deg6⟩ :=
    tail_pos_nbrs_and_deg_ge_six hγ hγ' hgen hge6 hforce hsub hlast4 hlast_even htail_kept
  obtain ⟨⟨U0, hU0_eq, hU0_ge6⟩, hge7⟩ :=
    six_le_droppedVerts_and_seven_le_length hγ hγ' hgen hge6 hforce hsub hi hb hext hi4 hstart hend h4eq htail_kept
  have he_le_2k := tail_deg_le_two_dropped hγ hγ' hgen hge6 hforce hsub h3_drop htail_kept
  have hbeyond := exists_beyond_hairpin_target hγ hγ' hgen hge6 hforce hsub hi hb hext hi4 hstart hend h4eq hdup_eq
  by_cases hk3 : droppedEdgeCount γ γ' = 3
  · have he_eq6 : edgeDeg γ' (γ[γ.length - 1]'(by omega)) = 6 := by omega
    have hU6_all : ∀ U : Finset E, (U : Set E) = droppedVerts γ γ' → U.card = 6 := by
      intro U hU_eq
      obtain ⟨U1, hU1_eq, hU1_le⟩ := droppedVerts_eq_finset γ γ'
      have hU_eq0 : U = U0 := Finset.coe_injective (hU_eq.trans hU0_eq.symm)
      have hU_eq1 : U = U1 := Finset.coe_injective (hU_eq.trans hU1_eq.symm)
      have hc0 : U.card = U0.card := by rw [hU_eq0]
      have hc1 : U.card = U1.card := by rw [hU_eq1]
      omega
    have hdrop_deg4 := dropped_deg_ge_four_of_drop_eq_three hγ hγ' hgen hge6 hforce hsub
      hU6_all hk3 htail_kept hall_deg (hb ▸ hdeg4)
    have hdrop_pair : ∀ p ∈ γ.zip γ.tail, edgeCount γ' p.1 p.2 = 0 →
        4 ≤ edgeDeg γ' p.1 ∧ 4 ≤ edgeDeg γ' p.2 := by
      intro p hp hp0
      exact ⟨hdrop_deg4 p.1 ⟨p, hp, hp0, Or.inl rfl⟩, hdrop_deg4 p.2 ⟨p, hp, hp0, Or.inr rfl⟩⟩
    exact h1 γ γ' hγ hγ' hgen hred hge7 hforce hsub i hi hb hdeg4 hext hi2 hi4 hstart hend h4eq
      he_eq6 he_nbrs4 ha_deg4 hall_deg hk3 hdrop_pair htail_kept htail_not_ext hbeyond hdup hh
  · have hk4 : 4 ≤ droppedEdgeCount γ γ' := by omega
    by_cases hae : γ'[i]'(by omega) = γ[γ.length - 1]'(by omega)
    · exact h2 γ γ' hγ hγ' hgen hred hge7 hforce hsub i hi hb hdeg4 hext hi2 hi4 hstart hend h4eq
        he_deg6 he_le_2k he_nbrs4 hall_deg hk4 htail_kept htail_not_ext hae hbeyond hdup hh
    · exact h3 γ γ' hγ hγ' hgen hred hge7 hforce hsub i hi hb hdeg4 hext hi2 hi4 hstart hend h4eq
        he_deg6 he_le_2k he_nbrs4 ha_deg4 hall_deg hk4 htail_kept htail_not_ext hae hbeyond hdup hh

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
