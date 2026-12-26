import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_364543
open MeasureTheory Set Real

namespace OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1

/-! Part 1: Graph, Force, and Active-Vertex Convex Hull Helpers -/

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

private lemma edgeDeg_eq_zero_of_not_mem {l : List E} {z : E} (hz : z ∉ l) :
    edgeDeg l z = 0 := by
  classical
  simp only [edgeDeg]
  apply List.sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  have hm := mem_of_mem_zip_tail hp
  have h1 : z ≠ p.1 := fun h => hz (h ▸ hm.1)
  have h2 : z ≠ p.2 := fun h => hz (h ▸ hm.2)
  simp [h1, h2]

private lemma edgeDeg_le_one_of_head_nodup {a : E} {tl : List E} (hnd : (a :: tl).Nodup) :
    edgeDeg (a :: tl) a ≤ 1 := by
  classical
  cases tl with
  | nil => simp [edgeDeg]
  | cons b rest =>
    have hnd1 := List.nodup_cons.mp hnd
    have hstep : edgeDeg (a :: b :: rest) a =
        (if a = a ∨ a = b then 1 else 0) + edgeDeg (b :: rest) a := by
      simp [edgeDeg]
    rw [hstep, edgeDeg_eq_zero_of_not_mem hnd1.1]
    simp

private lemma edgeDeg_le_two_of_nodup {l : List E} (hnd : l.Nodup) (z : E) :
    edgeDeg l z ≤ 2 := by
  classical
  induction l with
  | nil => simp [edgeDeg]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeDeg]
    | cons b tl =>
      have hnd1 := List.nodup_cons.mp hnd
      have hstep : edgeDeg (a :: b :: tl) z =
          (if z = a ∨ z = b then 1 else 0) + edgeDeg (b :: tl) z := by
        simp [edgeDeg]
      rw [hstep]
      by_cases hza : z = a
      · subst hza
        rw [edgeDeg_eq_zero_of_not_mem hnd1.1]
        simp
      · by_cases hzb : z = b
        · subst hzb
          have h1 := edgeDeg_le_one_of_head_nodup hnd1.2
          simp only [or_true, ↓reduceIte]
          omega
        · simp only [hza, hzb, or_self, ↓reduceIte, zero_add]
          exact ih hnd1.2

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

private lemma active_mem_convexHull_droppedVerts {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hforce : force γ = force γ') (hsub : ∀ x ∈ γ', x ∈ γ)
    {U : Finset E} (hU_eq : (U : Set E) = droppedVerts γ γ')
    {x0 : E} (hx0 : x0 ∈ γ.toFinset)
    (hact0 : ∃ u ∈ γ.toFinset.erase x0, edgeCount γ' u x0 ≠ edgeCount γ u x0) :
    x0 ∈ convexHull ℝ (U : Set E) := by
  classical
  set S := γ.toFinset
  by_contra hnot
  have hcomp : IsCompact (convexHull ℝ (U : Set E)) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) U.finite_toSet
  obtain ⟨L, c, hLU, hLx0⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ (U : Set E)) hcomp.isClosed hnot
  set A : Finset E := S.filter (fun z => ∃ u ∈ S.erase z, edgeCount γ' u z ≠ edgeCount γ u z)
  have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨hx0, hact0⟩
  have hA_ne : A.Nonempty := ⟨x0, hx0A⟩
  obtain ⟨yM, hyM_mem, hyM_max⟩ := A.exists_max_image (fun y => L y) hA_ne
  set M := L yM
  set Amax : Finset E := A.filter (fun y => L y = M)
  have hAmax_ne : Amax.Nonempty := ⟨yM, Finset.mem_filter.mpr ⟨hyM_mem, rfl⟩⟩
  obtain ⟨z, hz_mem, hz_max⟩ := Amax.exists_max_image (fun y => ‖y‖ ^ 2) hAmax_ne
  have hzA : z ∈ A := (Finset.mem_filter.mp hz_mem).1
  have hzL : L z = M := (Finset.mem_filter.mp hz_mem).2
  have hzS : z ∈ S := (Finset.mem_filter.mp hzA).1
  have hz_act : ∃ u ∈ S.erase z, edgeCount γ' u z ≠ edgeCount γ u z := (Finset.mem_filter.mp hzA).2
  have hM_gt : c < M := lt_of_lt_of_le hLx0 (hyM_max x0 hx0A)
  have hz_not_U : z ∉ U := by
    intro hzU
    have h1 : L z < c := hLU z (subset_convexHull ℝ (U : Set E) (Finset.mem_coe.mpr hzU))
    linarith
  have hge_all : ∀ u ∈ S.erase z, edgeCount γ u z ≤ edgeCount γ' u z := by
    intro u hu
    by_cases hg0 : edgeCount γ u z = 0
    · omega
    · have hle1 := edgeCount_le_one_of_nodup hgen.1 u z
      have hpos' : 0 < edgeCount γ' u z := by
        by_contra h0
        have h0' : edgeCount γ' u z = 0 := by omega
        apply hz_not_U
        rw [← Finset.mem_coe, hU_eq]
        rcases (edgeCount_pos_iff_mem_zip (l := γ) u z).mp (Nat.pos_of_ne_zero hg0) with hp | hp
        · exact ⟨(u, z), hp, h0', Or.inr rfl⟩
        · exact ⟨(z, u), hp, by rw [edgeCount_symm]; exact h0', Or.inl rfl⟩
      omega
  have hsum_zero : ∑ u ∈ S.erase z, ((edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ)) • direction u z = 0 := by
    have h1 := force_eq_sum_edgeCount hγ (fun y hy => List.mem_toFinset.mpr hy) hzS
    have h2 := force_eq_sum_edgeCount hγ' (fun y hy => List.mem_toFinset.mpr (hsub y hy)) hzS
    have hfeq : force γ' z - force γ z = 0 := by rw [hforce, sub_self]
    rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
    rw [← hfeq]
    apply Finset.sum_congr rfl
    intro u _
    rw [sub_smul]
  have hnbr_in_A : ∀ u ∈ S.erase z, edgeCount γ u z < edgeCount γ' u z → u ∈ A := by
    intro u hu hlt
    refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu).2, z,
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1.symm, hzS⟩, ?_⟩
    rw [edgeCount_symm γ' z u, edgeCount_symm γ z u]
    omega
  have hL_eq_M : ∀ u ∈ S.erase z, edgeCount γ u z < edgeCount γ' u z → L u = M := by
    have hLsum : ∑ u ∈ S.erase z,
        (((edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ)) * ‖z - u‖⁻¹ * (L z - L u)) = 0 := by
      have h0 := congrArg L hsum_zero
      rw [map_zero, map_sum] at h0
      rw [← h0]
      apply Finset.sum_congr rfl
      intro u _
      simp only [direction, map_smul, map_sub, smul_eq_mul]
      ring
    have hnn : ∀ u ∈ S.erase z,
        0 ≤ ((edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ)) * ‖z - u‖⁻¹ * (L z - L u) := by
      intro u hu
      have hle := hge_all u hu
      by_cases hlt : edgeCount γ u z < edgeCount γ' u z
      · have huA := hnbr_in_A u hu hlt
        have hLu_le : L u ≤ M := hyM_max u huA
        have hdiff_pos : (0 : ℝ) < (edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ) := by
          have : (edgeCount γ u z : ℝ) < (edgeCount γ' u z : ℝ) := by exact_mod_cast hlt
          linarith
        exact mul_nonneg (mul_nonneg (le_of_lt hdiff_pos) (inv_nonneg.mpr (norm_nonneg _))) (by linarith)
      · have heq : edgeCount γ' u z = edgeCount γ u z := by omega
        simp [heq]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hLsum
    intro u hu hlt
    have hterm := hall0 u hu
    have hune : u ≠ z := (Finset.mem_erase.mp hu).1
    have hdiff_pos : (0 : ℝ) < (edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ) := by
      have : (edgeCount γ u z : ℝ) < (edgeCount γ' u z : ℝ) := by exact_mod_cast hlt
      linarith
    have hinv_pos : (0 : ℝ) < ‖z - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hune.symm))
    have hprod_pos : (0 : ℝ) < ((edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ)) * ‖z - u‖⁻¹ :=
      mul_pos hdiff_pos hinv_pos
    have hsub0 : L z - L u = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hprod_pos)
    linarith
  have hinner_sum : ∑ u ∈ S.erase z,
      (((edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ)) * ‖z - u‖⁻¹ * @inner ℝ E _ z (z - u)) = 0 := by
    have h0 := congrArg (fun v => @inner ℝ E _ z v) hsum_zero
    rw [inner_zero_right, inner_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro u _
    simp only [direction, inner_smul_right]
    ring
  have hterm_nn : ∀ u ∈ S.erase z,
      0 ≤ ((edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ)) * ‖z - u‖⁻¹ * @inner ℝ E _ z (z - u) := by
    intro u hu
    have hle := hge_all u hu
    by_cases hlt : edgeCount γ u z < edgeCount γ' u z
    · have huA := hnbr_in_A u hu hlt
      have huAmax : u ∈ Amax := Finset.mem_filter.mpr ⟨huA, hL_eq_M u hu hlt⟩
      have hnorm_le : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := hz_max u huAmax
      have hid : 2 * @inner ℝ E _ z (z - u) = ‖z‖ ^ 2 - ‖u‖ ^ 2 + ‖z - u‖ ^ 2 := by
        have h1 := norm_sub_sq_real z u
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      have hinn_pos : 0 < @inner ℝ E _ z (z - u) := by
        have hune : u ≠ z := (Finset.mem_erase.mp hu).1
        have hsq : 0 < ‖z - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hune.symm))
        linarith
      have hdiff_pos : (0 : ℝ) < (edgeCount γ' u z : ℝ) - (edgeCount γ u z : ℝ) := by
        have : (edgeCount γ u z : ℝ) < (edgeCount γ' u z : ℝ) := by exact_mod_cast hlt
        linarith
      exact mul_nonneg (mul_nonneg (le_of_lt hdiff_pos) (inv_nonneg.mpr (norm_nonneg _))) (le_of_lt hinn_pos)
    · have heq : edgeCount γ' u z = edgeCount γ u z := by omega
      simp [heq]
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hinner_sum
  rcases hz_act with ⟨u0, hu0, hne0⟩
  have hle0 := hge_all u0 hu0
  have hlt0 : edgeCount γ u0 z < edgeCount γ' u0 z := by omega
  have hu0A := hnbr_in_A u0 hu0 hlt0
  have hu0Amax : u0 ∈ Amax := Finset.mem_filter.mpr ⟨hu0A, hL_eq_M u0 hu0 hlt0⟩
  have hnorm_le0 : ‖u0‖ ^ 2 ≤ ‖z‖ ^ 2 := hz_max u0 hu0Amax
  have hid0 : 2 * @inner ℝ E _ z (z - u0) = ‖z‖ ^ 2 - ‖u0‖ ^ 2 + ‖z - u0‖ ^ 2 := by
    have h1 := norm_sub_sq_real z u0
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hu0_ne : u0 ≠ z := (Finset.mem_erase.mp hu0).1
  have hinn_pos0 : 0 < @inner ℝ E _ z (z - u0) := by
    have hsq : 0 < ‖z - u0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu0_ne.symm))
    linarith
  have hdiff_pos0 : (0 : ℝ) < (edgeCount γ' u0 z : ℝ) - (edgeCount γ u0 z : ℝ) := by
    have : (edgeCount γ u0 z : ℝ) < (edgeCount γ' u0 z : ℝ) := by exact_mod_cast hlt0
    linarith
  have hinv_pos0 : (0 : ℝ) < ‖z - u0‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hu0_ne.symm))
  have hpos0 : 0 < ((edgeCount γ' u0 z : ℝ) - (edgeCount γ u0 z : ℝ)) * ‖z - u0‖⁻¹ * @inner ℝ E _ z (z - u0) :=
    mul_pos (mul_pos hdiff_pos0 hinv_pos0) hinn_pos0
  have hzero0 := hall0 u0 hu0
  linarith

private lemma inner_dir_gt_of_mem_convexHull {U : Finset E} {v : E} {n₀ : E} {c : ℝ}
    (hc : 0 < c) (hU : ∀ u ∈ U.erase v, c < @inner ℝ E _ n₀ (direction u v))
    {x : E} (hx : x ∈ convexHull ℝ (U : Set E)) (hxv : x ≠ v) :
    c < @inner ℝ E _ n₀ (direction x v) := by
  classical
  rw [Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw_nn, hw_sum, hwx⟩
  have hvx : v - x = ∑ u ∈ U.erase v, w u • (v - u) := by
    have hall : v - x = ∑ u ∈ U, w u • (v - u) := by
      rw [← hwx, Finset.centerMass, hw_sum, inv_one, one_smul]
      simp only [id_eq]
      calc v - ∑ u ∈ U, w u • u
          = (∑ u ∈ U, w u) • v - ∑ u ∈ U, w u • u := by rw [hw_sum, one_smul]
        _ = ∑ u ∈ U, w u • v - ∑ u ∈ U, w u • u := by rw [Finset.sum_smul]
        _ = ∑ u ∈ U, w u • (v - u) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro u _; rw [smul_sub]
    rw [hall]
    by_cases hvU : v ∈ U
    · rw [← Finset.add_sum_erase _ _ hvU, sub_self, smul_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem hvU]
  have hex_pos : ∃ u ∈ U.erase v, 0 < w u := by
    by_contra hall0
    push Not at hall0
    have h0 : v - x = 0 := by
      rw [hvx]
      apply Finset.sum_eq_zero
      intro u hu
      have hwu : w u = 0 := le_antisymm (hall0 u hu) (hw_nn u (Finset.mem_erase.mp hu).2)
      simp [hwu]
    exact hxv (sub_eq_zero.mp h0).symm
  have hinner_strict : c * ∑ u ∈ U.erase v, w u * ‖v - u‖ < @inner ℝ E _ n₀ (v - x) := by
    rw [hvx, inner_sum, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro u hu
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hwu : 0 ≤ w u := hw_nn u huU
      have hnorm : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
      have h1 : c < @inner ℝ E _ n₀ (direction u v) := hU u hu
      have h2 : @inner ℝ E _ n₀ (v - u) = ‖v - u‖ * @inner ℝ E _ n₀ (direction u v) := by
        simp only [direction, inner_smul_right]
        field_simp [ne_of_gt hnorm]
      rw [inner_smul_right, h2]
      have h3 : c * ‖v - u‖ ≤ ‖v - u‖ * @inner ℝ E _ n₀ (direction u v) := by nlinarith
      nlinarith
    · rcases hex_pos with ⟨u0, hu0, hwu0⟩
      refine ⟨u0, hu0, ?_⟩
      have huv : u0 ≠ v := (Finset.mem_erase.mp hu0).1
      have hnorm : 0 < ‖v - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
      have h1 : c < @inner ℝ E _ n₀ (direction u0 v) := hU u0 hu0
      have h2 : @inner ℝ E _ n₀ (v - u0) = ‖v - u0‖ * @inner ℝ E _ n₀ (direction u0 v) := by
        simp only [direction, inner_smul_right]
        field_simp [ne_of_gt hnorm]
      rw [inner_smul_right, h2]
      have hpos_wu : 0 < w u0 * ‖v - u0‖ := mul_pos hwu0 hnorm
      nlinarith
  have htri : ‖v - x‖ ≤ ∑ u ∈ U.erase v, w u * ‖v - u‖ := by
    rw [hvx]
    calc ‖∑ u ∈ U.erase v, w u • (v - u)‖
        ≤ ∑ u ∈ U.erase v, ‖w u • (v - u)‖ := norm_sum_le _ _
      _ = ∑ u ∈ U.erase v, w u * ‖v - u‖ := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn u (Finset.mem_erase.mp hu).2)]
  have hnorm_vx : 0 < ‖v - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv.symm)
  have hmul : c * ‖v - x‖ < @inner ℝ E _ n₀ (v - x) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left htri (le_of_lt hc)) hinner_strict
  simp only [direction, inner_smul_right]
  have hinv : 0 < ‖v - x‖⁻¹ := inv_pos.mpr hnorm_vx
  have h4 := mul_lt_mul_of_pos_left hmul hinv
  have h5 : ‖v - x‖⁻¹ * (c * ‖v - x‖) = c := by field_simp [ne_of_gt hnorm_vx]
  linarith

private lemma narrow_cone_contradiction {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hforce : force γ = force γ') (hsub : ∀ x ∈ γ', x ∈ γ)
    {U : Finset E} (hU_eq : (U : Set E) = droppedVerts γ γ')
    {v : E} (hvS : v ∈ γ.toFinset) (hdeg4 : 4 ≤ edgeDeg γ' v)
    (hdDrop_pos : 1 ≤ ∑ u ∈ γ.toFinset.erase v, if edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0)
    {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    (hcone : ∀ u ∈ U.erase v,
      (((∑ w ∈ γ.toFinset.erase v, if edgeCount γ' w v = 0 ∧ 0 < edgeCount γ w v then 1 else 0 : ℕ) : ℝ) /
        (2 + ((∑ w ∈ γ.toFinset.erase v, if edgeCount γ' w v = 0 ∧ 0 < edgeCount γ w v then 1 else 0 : ℕ) : ℝ))) <
      @inner ℝ E _ n₀ (direction u v)) :
    False := by
  classical
  set S := γ.toFinset
  set dm : ℕ := ∑ u ∈ S.erase v, if edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0
  set c : ℝ := (dm : ℝ) / (2 + (dm : ℝ))
  have hdm_pos : (0 : ℝ) < (dm : ℝ) := by exact_mod_cast hdDrop_pos
  have hc_pos : 0 < c := div_pos hdm_pos (by linarith)
  have hdeg_g : edgeDeg γ v ≤ 2 := edgeDeg_le_two_of_nodup hgen.1 v
  have hdeg_g_sum : edgeDeg γ v = ∑ u ∈ S.erase v, edgeCount γ u v :=
    edgeDeg_eq_sum_edgeCount hγ (fun y hy => List.mem_toFinset.mpr hy) hvS
  have hdeg_g'_sum : edgeDeg γ' v = ∑ u ∈ S.erase v, edgeCount γ' u v :=
    edgeDeg_eq_sum_edgeCount hγ' (fun y hy => List.mem_toFinset.mpr (hsub y hy)) hvS
  set P := (S.erase v).filter (fun u => edgeCount γ u v < edgeCount γ' u v)
  set N := (S.erase v).filter (fun u => edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v)
  have hN_card : N.card = dm := by
    dsimp only [N, dm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hdiff_sum : (∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ))) - (dm : ℝ) =
      (edgeDeg γ' v : ℝ) - (edgeDeg γ v : ℝ) := by
    have hsplit : ∑ u ∈ S.erase v, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) =
        (∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ))) - (dm : ℝ) := by
      have hterm : ∀ u ∈ S.erase v,
          ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) =
          (if edgeCount γ u v < edgeCount γ' u v then (edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ) else 0) -
          (if edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v then (1 : ℝ) else 0) := by
        intro u _
        have hle1 := edgeCount_le_one_of_nodup hgen.1 u v
        by_cases hlt : edgeCount γ u v < edgeCount γ' u v
        · have hnot : ¬ (edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v) := by omega
          simp [hlt, hnot]
        · by_cases hdrop : edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v
          · have h1 : edgeCount γ u v = 1 := by omega
            simp [hlt, hdrop, h1]
          · have heq : edgeCount γ' u v = edgeCount γ u v := by omega
            simp [hlt, hdrop, heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_filter]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hN_card
    rw [← hsplit, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← hdeg_g'_sum, ← hdeg_g_sum]
  have hP_sum_ge : (2 : ℝ) + (dm : ℝ) ≤ ∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) := by
    have h1 : (2 : ℝ) ≤ (edgeDeg γ' v : ℝ) - (edgeDeg γ v : ℝ) := by
      have : (2 : ℕ) + edgeDeg γ v ≤ edgeDeg γ' v := by omega
      have hR : ((2 : ℕ) : ℝ) + (edgeDeg γ v : ℝ) ≤ (edgeDeg γ' v : ℝ) := by exact_mod_cast this
      push_cast at hR
      linarith
    linarith
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hP_sum_ge
    linarith
  have hbal : ∑ u ∈ S.erase v, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) *
      @inner ℝ E _ n₀ (direction u v) = 0 := by
    have h1 := force_eq_sum_edgeCount hγ (fun y hy => List.mem_toFinset.mpr hy) hvS
    have h2 := force_eq_sum_edgeCount hγ' (fun y hy => List.mem_toFinset.mpr (hsub y hy)) hvS
    have hfeq : force γ' v - force γ v = 0 := by rw [hforce, sub_self]
    rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
    have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) hfeq
    rw [inner_zero_right, inner_sum] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro u _
    rw [← sub_smul, inner_smul_right]
  have hbal_split : (∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) *
      @inner ℝ E _ n₀ (direction u v)) -
      (∑ u ∈ N, @inner ℝ E _ n₀ (direction u v)) = 0 := by
    rw [← hbal]
    symm
    have hterm : ∀ u ∈ S.erase v,
        ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * @inner ℝ E _ n₀ (direction u v) =
        (if edgeCount γ u v < edgeCount γ' u v then
          ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * @inner ℝ E _ n₀ (direction u v) else 0) -
        (if edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v then @inner ℝ E _ n₀ (direction u v) else 0) := by
      intro u _
      have hle1 := edgeCount_le_one_of_nodup hgen.1 u v
      by_cases hlt : edgeCount γ u v < edgeCount γ' u v
      · have hnot : ¬ (edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v) := by omega
        simp [hlt, hnot]
      · by_cases hdrop : edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v
        · have h1 : edgeCount γ u v = 1 := by omega
          simp [hlt, hdrop, h1]
        · have heq : edgeCount γ' u v = edgeCount γ u v := by omega
          simp [hlt, hdrop, heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
  have hP_strict : (dm : ℝ) < ∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) *
      @inner ℝ E _ n₀ (direction u v) := by
    have hlt_c : c * ∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) <
        ∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * @inner ℝ E _ n₀ (direction u v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty hP_ne
      intro u hu
      have hm := Finset.mem_filter.mp hu
      have huS : u ∈ S := (Finset.mem_erase.mp hm.1).2
      have huv : u ≠ v := (Finset.mem_erase.mp hm.1).1
      have hact_u : ∃ z ∈ S.erase u, edgeCount γ' z u ≠ edgeCount γ z u := by
        refine ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hvS⟩, ?_⟩
        rw [edgeCount_symm γ' v u, edgeCount_symm γ v u]
        omega
      have hu_hull : u ∈ convexHull ℝ (U : Set E) :=
        active_mem_convexHull_droppedVerts hγ hγ' hgen hforce hsub hU_eq huS hact_u
      have hdir_gt : c < @inner ℝ E _ n₀ (direction u v) :=
        inner_dir_gt_of_mem_convexHull hc_pos hcone hu_hull huv
      have hw_pos : (0 : ℝ) < (edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ) := by
        have : (edgeCount γ u v : ℝ) < (edgeCount γ' u v : ℝ) := by exact_mod_cast hm.2
        linarith
      nlinarith
    have hcd : (dm : ℝ) = c * (2 + (dm : ℝ)) := by
      dsimp only [c]
      field_simp [show (2 : ℝ) + (dm : ℝ) ≠ 0 by linarith]
    have hle : c * (2 + (dm : ℝ)) ≤ c * ∑ u ∈ P, ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) :=
      mul_le_mul_of_nonneg_left hP_sum_ge (le_of_lt hc_pos)
    linarith
  have hN_le : ∑ u ∈ N, @inner ℝ E _ n₀ (direction u v) ≤ (dm : ℝ) := by
    calc ∑ u ∈ N, @inner ℝ E _ n₀ (direction u v)
        ≤ ∑ _u ∈ N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro u hu
          have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
          calc @inner ℝ E _ n₀ (direction u v)
              ≤ ‖n₀‖ * ‖direction u v‖ := real_inner_le_norm _ _
            _ = 1 * 1 := by rw [hn₀, direction_norm_eq_one huv]
            _ = 1 := mul_one 1
      _ = (N.card : ℝ) := by simp
      _ = (dm : ℝ) := by exact_mod_cast hN_card
  linarith

/-! Part 2: Cross Product, Orthonormal Bases, and Gaussian Weight Measure -/

private noncomputable def cross (u v : E) : E :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma inner_eq_sum3 (u v : E) :
    @inner ℝ E _ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_sum3 (u : E) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
  ring

private lemma cross_inner_left (u v : E) : @inner ℝ E _ (cross u v) u = 0 := by
  rw [inner_eq_sum3]
  simp [cross]
  ring

private lemma cross_inner_right (u v : E) : @inner ℝ E _ (cross u v) v = 0 := by
  rw [inner_eq_sum3]
  simp [cross]
  ring

private lemma cross_norm_sq (u v : E) :
    ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (@inner ℝ E _ u v) ^ 2 := by
  rw [norm_sq_eq_sum3, norm_sq_eq_sum3, norm_sq_eq_sum3, inner_eq_sum3]
  simp [cross]
  ring

private lemma exists_ortho_unit (w : E) (hw : ‖w‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ @inner ℝ E _ u w = 0 := by
  let e0 : E := WithLp.toLp 2 ![1, 0, 0]
  let e1 : E := WithLp.toLp 2 ![0, 1, 0]
  by_cases h0 : cross w e0 ≠ 0
  · refine ⟨‖cross w e0‖⁻¹ • cross w e0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr h0),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · rw [inner_smul_left, RCLike.conj_to_real, cross_inner_left, mul_zero]
  · push Not at h0
    have h1 : cross w e1 ≠ 0 := by
      intro hc
      have hsq0 : ‖cross w e0‖ ^ 2 = 0 := by rw [h0]; simp
      have hsq1 : ‖cross w e1‖ ^ 2 = 0 := by rw [hc]; simp
      rw [norm_sq_eq_sum3] at hsq0 hsq1
      have hw1 := norm_sq_eq_sum3 w
      rw [hw] at hw1
      simp [cross, e0, e1] at hsq0 hsq1
      nlinarith
    refine ⟨‖cross w e1‖⁻¹ • cross w e1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr h1),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
    · rw [inner_smul_left, RCLike.conj_to_real, cross_inner_left, mul_zero]

private noncomputable def mkOrthoBasis (e0 e1 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : @inner ℝ E _ e0 e1 = 0) : OrthonormalBasis (Fin 3) ℝ E := by
  let e2 : E := cross e0 e1
  have h2 : ‖e2‖ = 1 := by
    have hsq : ‖e2‖ ^ 2 = 1 := by
      rw [cross_norm_sq, h0, h1, h01]; ring
    nlinarith [norm_nonneg e2]
  have h02 : @inner ℝ E _ e0 e2 = 0 := by rw [real_inner_comm]; exact cross_inner_left e0 e1
  have h12 : @inner ℝ E _ e1 e2 = 0 := by rw [real_inner_comm]; exact cross_inner_right e0 e1
  have h10 : @inner ℝ E _ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
  have h20 : @inner ℝ E _ e2 e0 = 0 := cross_inner_left e0 e1
  have h21 : @inner ℝ E _ e2 e1 = 0 := cross_inner_right e0 e1
  let v : Fin 3 → E := ![e0, e1, e2]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, h0, h1, h2, h01, h02, h12, h10, h20, h21]
  have hli := horth.linearIndependent
  exact OrthonormalBasis.mkOfOrthogonalEqBot horth (by
    have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 3 := by
      rw [finrank_span_eq_card hli]; simp
    have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin]; simp [E])
    rw [htop, Submodule.top_orthogonal_eq_bot])

private lemma mkOrthoBasis_repr_apply (e0 e1 : E)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : @inner ℝ E _ e0 e1 = 0) (x : E) :
    (mkOrthoBasis e0 e1 h0 h1 h01).repr x 0 = @inner ℝ E _ e0 x ∧
    (mkOrthoBasis e0 e1 h0 h1 h01).repr x 1 = @inner ℝ E _ e1 x ∧
    (mkOrthoBasis e0 e1 h0 h1 h01).repr x 2 = @inner ℝ E _ (cross e0 e1) x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [mkOrthoBasis, OrthonormalBasis.repr_apply_apply]

private noncomputable def gWeight (A : Set E) : ℝ :=
  ∫ x : E, A.indicator (fun y => Real.exp (-‖y‖ ^ 2)) x

private lemma integrable_exp_neg_norm_sq_E :
    Integrable (fun y : E => Real.exp (-‖y‖ ^ 2)) volume := by
  have h1 : Integrable (fun f : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(1 : ℝ) * (f i) ^ 2)) volume :=
    Integrable.fintype_prod (fun _ : Fin 3 => integrable_exp_neg_mul_sq zero_lt_one)
  have h2 : Integrable (fun f : Fin 3 → ℝ => Real.exp (-‖WithLp.toLp 2 f‖ ^ 2)) volume := by
    refine h1.congr (Filter.Eventually.of_forall fun f => ?_)
    dsimp only
    rw [← Real.exp_sum, norm_sq_eq_sum3, Fin.sum_univ_three]
    congr 1
    simp
    ring
  have hmp2 := PiLp.volume_preserving_toLp (Fin 3)
  exact (hmp2.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mp h2

private lemma integrable_indicator_exp {A : Set E} (hA : MeasurableSet A) :
    Integrable (A.indicator (fun y : E => Real.exp (-‖y‖ ^ 2))) volume :=
  integrable_exp_neg_norm_sq_E.indicator hA

private lemma gWeight_mono {A B : Set E} (hsub : A ⊆ B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gWeight A ≤ gWeight B := by
  unfold gWeight
  apply integral_mono (integrable_indicator_exp hA) (integrable_indicator_exp hB)
  intro x
  exact Set.indicator_le_indicator_of_subset hsub (fun _ => le_of_lt (Real.exp_pos _)) x

private lemma gWeight_linearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E) (A : Set E) :
    gWeight (Q ⁻¹' A) = gWeight A := by
  unfold gWeight
  have hmp : MeasurePreserving Q volume volume := Q.measurePreserving
  have hcomp := hmp.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (A.indicator (fun y : E => Real.exp (-‖y‖ ^ 2)))
  rw [← hcomp]
  congr 1
  ext x
  by_cases hx : Q x ∈ A
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hx), Set.indicator_of_mem hx, Q.norm_map]
  · rw [Set.indicator_of_notMem (show x ∉ Q ⁻¹' A from hx), Set.indicator_of_notMem hx]

private lemma gWeight_neg (A : Set E) : gWeight (Neg.neg ⁻¹' A) = gWeight A := by
  let Q : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := fun x => norm_neg x }
  exact gWeight_linearIsometryEquiv Q A

private lemma volume_hyperplane_eq_zero {w : E} (hw : w ≠ 0) :
    volume {x : E | @inner ℝ E _ x w = 0} = 0 := by
  let K : Submodule ℝ E := LinearMap.ker (innerSL ℝ w).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : w ∈ K := by rw [htop]; trivial
    have h0 : @inner ℝ E _ w w = 0 := by simpa [K] using hmem
    rw [real_inner_self_eq_norm_sq] at h0
    exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hset : {x : E | @inner ℝ E _ x w = 0} = (K : Set E) := by
    ext x
    simp [K, real_inner_comm]
  rw [hset]
  exact Measure.addHaar_submodule volume K hK_ne

private lemma gWeight_hyperplane_eq_zero {w : E} (hw : w ≠ 0) :
    gWeight {x : E | @inner ℝ E _ x w = 0} = 0 := by
  unfold gWeight
  apply integral_eq_zero_of_ae
  filter_upwards [compl_mem_ae_iff.mpr (volume_hyperplane_eq_zero hw)] with x hx
  exact Set.indicator_of_notMem hx _

private lemma integral_E_eq_prod_R2_R (f : E → ℝ) :
    ∫ x : E, f x =
      ∫ p : (ℝ × ℝ) × ℝ, f (WithLp.toLp 2 ![p.1.1, p.1.2, p.2]) := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding f
  rw [← h1]
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.integral_comp
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.measurableEmbedding
    (fun g : Fin 3 → ℝ => f (WithLp.toLp 2 g))
  rw [← h2]
  have h3 := (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
    (volume_preserving_finTwoArrow ℝ).symm).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).measurableEmbedding
    (fun q : ℝ × (Fin 2 → ℝ) =>
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm q)))
  rw [Measure.volume_eq_prod, ← h3, ← Measure.volume_eq_prod]
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × (ℝ × ℝ) =>
      f (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
        (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm q))))
  rw [Measure.volume_eq_prod, ← hswap, ← Measure.volume_eq_prod]
  congr 1
  ext ⟨⟨x0, x1⟩, x2⟩
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma gWeight_pos_univ : 0 < gWeight Set.univ := by
  unfold gWeight
  simp only [Set.indicator_univ]
  rw [integral_E_eq_prod_R2_R]
  have hnorm : ∀ (q : ℝ × ℝ) (z : ℝ),
      Real.exp (-‖(WithLp.toLp 2 ![q.1, q.2, z] : E)‖ ^ 2) =
        (Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) * Real.exp (-z ^ 2) := by
    intro q z
    rw [norm_sq_eq_sum3, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp
    ring
  have heq : (fun p : (ℝ × ℝ) × ℝ => Real.exp (-‖(WithLp.toLp 2 ![p.1.1, p.1.2, p.2] : E)‖ ^ 2)) =
      fun p => (Real.exp (-p.1.1 ^ 2) * Real.exp (-p.1.2 ^ 2)) * Real.exp (-p.2 ^ 2) := by
    ext ⟨q, z⟩; exact hnorm q z
  rw [heq]
  have hp1 : (∫ p : (ℝ × ℝ) × ℝ, (Real.exp (-p.1.1 ^ 2) * Real.exp (-p.1.2 ^ 2)) * Real.exp (-p.2 ^ 2)) =
      (∫ q : ℝ × ℝ, Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) * (∫ z : ℝ, Real.exp (-z ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun q : ℝ × ℝ => Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) (fun z : ℝ => Real.exp (-z ^ 2))
  have hp2 : (∫ q : ℝ × ℝ, Real.exp (-q.1 ^ 2) * Real.exp (-q.2 ^ 2)) =
      (∫ x : ℝ, Real.exp (-x ^ 2)) * (∫ y : ℝ, Real.exp (-y ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun x : ℝ => Real.exp (-x ^ 2)) (fun y : ℝ => Real.exp (-y ^ 2))
  rw [hp1, hp2]
  have hg : 0 < ∫ x : ℝ, Real.exp (-x ^ 2) := by
    have hneg : (fun x : ℝ => Real.exp (-x ^ 2)) = fun x : ℝ => Real.exp (-1 * x ^ 2) := by
      ext x; congr 1; ring
    rw [hneg, integral_gaussian 1, div_one]
    exact Real.sqrt_pos.mpr Real.pi_pos
  exact mul_pos (mul_pos hg hg) hg

private lemma gWeight_std_wedge {α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi) :
    gWeight {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} =
      (α / (2 * Real.pi)) * gWeight Set.univ := by
  let S : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ 0 ≤ q.1 * Real.sin α - q.2 * Real.cos α}
  have hnorm_split : ∀ (q : ℝ × ℝ) (z : ℝ),
      Real.exp (-‖(WithLp.toLp 2 ![q.1, q.2, z] : E)‖ ^ 2) =
        Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * Real.exp (-z ^ 2) := by
    intro q z
    rw [norm_sq_eq_sum3, ← Real.exp_add]
    congr 1
    simp
    ring
  have hlhs : gWeight {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} =
      (∫ q : ℝ × ℝ, S.indicator (fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) q) *
      (∫ z : ℝ, Real.exp (-z ^ 2)) := by
    unfold gWeight
    rw [integral_E_eq_prod_R2_R, ← integral_prod_mul]
    congr 1
    ext ⟨q, z⟩
    by_cases hq : q ∈ S
    · have hq' : (WithLp.toLp 2 ![q.1, q.2, z] : E) ∈
          {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} := by
        simpa [S] using hq
      rw [Set.indicator_of_mem hq', Set.indicator_of_mem hq, hnorm_split]
    · have hq' : (WithLp.toLp 2 ![q.1, q.2, z] : E) ∉
          {x : E | 0 ≤ x 1 ∧ 0 ≤ x 0 * Real.sin α - x 1 * Real.cos α} := by
        simpa [S] using hq
      rw [Set.indicator_of_notMem hq', Set.indicator_of_notMem hq, zero_mul]
  have huniv : gWeight Set.univ =
      (∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) * (∫ z : ℝ, Real.exp (-z ^ 2)) := by
    unfold gWeight
    rw [integral_E_eq_prod_R2_R, ← integral_prod_mul]
    congr 1
    ext ⟨q, z⟩
    simp [hnorm_split]
  rw [hlhs, huniv]
  suffices h2d : (∫ q : ℝ × ℝ, S.indicator (fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) q) =
      (α / (2 * Real.pi)) * (∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) by
    rw [h2d]; ring
  rw [← integral_comp_polarCoord_symm, ← integral_comp_polarCoord_symm]
  have hrad_eq : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    intro ⟨r, θ⟩
    simp only [polarCoord_symm_apply]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hS_polar : ∀ p ∈ polarCoord.target,
      p.2 ≠ 0 → p.2 ≠ α →
      (polarCoord.symm p ∈ S ↔ p.2 ∈ Ioo 0 α) := by
    intro ⟨r, θ⟩ ⟨hr, hθ⟩ hne0 hneα
    simp only [mem_Ioi] at hr
    simp only [mem_Ioo] at hθ
    change (0 ≤ r * Real.sin θ ∧ 0 ≤ r * Real.cos θ * Real.sin α - r * Real.sin θ * Real.cos α) ↔
      0 < θ ∧ θ < α
    have hsub : r * Real.cos θ * Real.sin α - r * Real.sin θ * Real.cos α =
        r * Real.sin (α - θ) := by
      rw [Real.sin_sub]; ring
    rw [hsub]
    constructor
    · rintro ⟨h1, h2⟩
      have hs1 : 0 ≤ Real.sin θ := nonneg_of_mul_nonneg_right h1 hr
      have hs2 : 0 ≤ Real.sin (α - θ) := nonneg_of_mul_nonneg_right h2 hr
      have hθ_pos : 0 < θ := by
        by_contra hle
        push Not at hle
        have hlt0 : θ < 0 := lt_of_le_of_ne hle hne0
        have hneg : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hlt0 hθ.1
        linarith
      have hθ_lt : θ < α := by
        by_contra hge
        push Not at hge
        have hgt : α < θ := lt_of_le_of_ne hge hneα.symm
        have hneg : Real.sin (α - θ) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        linarith
      exact ⟨hθ_pos, hθ_lt⟩
    · rintro ⟨hθ0, hθα⟩
      refine ⟨mul_nonneg (le_of_lt hr) (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ0) (by linarith)),
        mul_nonneg (le_of_lt hr) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  have hIoo_sub : Ioo 0 α ⊆ Ioo (-Real.pi) Real.pi :=
    fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h1 : (∫ p in polarCoord.target,
      p.1 • S.indicator (fun q => Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) (polarCoord.symm p)) =
      (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) *
      (∫ θ in Ioo (-Real.pi) Real.pi, (Ioo 0 α).indicator (fun _ => (1 : ℝ)) θ) := by
    rw [polarCoord_target, ← setIntegral_prod_mul]
    apply setIntegral_congr_ae (measurableSet_Ioi.prod measurableSet_Ioo)
    have hzero : volume ({p : ℝ × ℝ | p.2 = 0} ∪ {p : ℝ × ℝ | p.2 = α}) = 0 := by
      have hz1 : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
        have : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨a, b⟩; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hz2 : volume {p : ℝ × ℝ | p.2 = α} = 0 := by
        have : {p : ℝ × ℝ | p.2 = α} = Set.univ ×ˢ ({α} : Set ℝ) := by ext ⟨a, b⟩; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp
      exact measure_union_null hz1 hz2
    filter_upwards [compl_mem_ae_iff.mpr hzero] with p hp hmem
    have hne0 : p.2 ≠ 0 := fun h => hp (Or.inl h)
    have hneα : p.2 ≠ α := fun h => hp (Or.inr h)
    have hiff := hS_polar p hmem hne0 hneα
    simp only [smul_eq_mul]
    by_cases hθ : p.2 ∈ Ioo 0 α
    · have hS' : polarCoord.symm p ∈ S := hiff.mpr hθ
      rw [Set.indicator_of_mem hS', Set.indicator_of_mem hθ, hrad_eq p, mul_one]
    · have hS' : polarCoord.symm p ∉ S := fun hc => hθ (hiff.mp hc)
      rw [Set.indicator_of_notMem hS', Set.indicator_of_notMem hθ, mul_zero, mul_zero]
  have h2 : (∫ p in polarCoord.target,
      p.1 • Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) =
      (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) * (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [polarCoord_target, ← setIntegral_prod_mul]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p _
    simp only [smul_eq_mul, hrad_eq, mul_one]
  rw [h1, h2]
  have hint1 : (∫ θ in Ioo (-Real.pi) Real.pi, (Ioo 0 α).indicator (fun _ => (1 : ℝ)) θ) = α := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hIoo_sub,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (le_of_lt hα0)]
    ring
  have hint2 : (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hint1, hint2]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne]

private lemma gWeight_wedge {w₁ w₂ : E} (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) (hne : w₁ ≠ -w₂) :
    gWeight {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂} =
      (Real.arccos (-@inner ℝ E _ w₁ w₂) / (2 * Real.pi)) * gWeight Set.univ := by
  set α := Real.arccos (-@inner ℝ E _ w₁ w₂)
  have hinn_ge : -1 ≤ @inner ℝ E _ w₁ w₂ := by
    have h := abs_real_inner_le_norm w₁ w₂
    rw [h1, h2, mul_one] at h
    exact (abs_le.mp h).1
  have hinn_le : @inner ℝ E _ w₁ w₂ ≤ 1 := by
    have h := abs_real_inner_le_norm w₁ w₂
    rw [h1, h2, mul_one] at h
    exact (abs_le.mp h).2
  have hcosα : Real.cos α = -@inner ℝ E _ w₁ w₂ :=
    Real.cos_arccos (by linarith) (by linarith)
  have hα_pos : 0 < α := by
    have hlt1 : -@inner ℝ E _ w₁ w₂ < 1 := by
      rcases lt_or_eq_of_le hinn_ge with hlt | heq
      · linarith
      · exfalso
        have hsq : ‖w₁ + w₂‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, h1, h2, ← heq]; ring
        have hadd0 : w₁ + w₂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        exact hne (eq_neg_of_add_eq_zero_left hadd0)
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hlt1 (le_refl 1)
  have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hα_pos) hα_le
  -- Construct unit vector e0 ⊥ w1 such that w2 = sin α • e0 - cos α • w1
  have hex_e0 : ∃ e0 : E, ‖e0‖ = 1 ∧ @inner ℝ E _ e0 w₁ = 0 ∧
      w₂ = Real.sin α • e0 - Real.cos α • w₁ := by
    by_cases hsin0 : Real.sin α = 0
    · obtain ⟨e0, he0_norm, he0_orth⟩ := exists_ortho_unit w₁ h1
      have hcos_neg1 : Real.cos α = -1 := by
        have hsq := Real.sin_sq_add_cos_sq α
        rw [hsin0] at hsq
        have hne1 : Real.cos α ≠ 1 := by
          intro hc
          have : α = 0 := by
            rw [← Real.arccos_cos (le_of_lt hα_pos) hα_le, hc, Real.arccos_one]
          linarith
        have hprod : (Real.cos α - 1) * (Real.cos α + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h | h
        · exact absurd (sub_eq_zero.mp h) hne1
        · linarith
      have heq_w : w₂ = w₁ := by
        have hsq : ‖w₂ - w₁‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, h1, h2, real_inner_comm]
          have : @inner ℝ E _ w₁ w₂ = 1 := by linarith
          rw [this]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      refine ⟨e0, he0_norm, he0_orth, ?_⟩
      rw [hsin0, hcos_neg1, heq_w]
      simp
    · have hsin_pos : 0 < Real.sin α := lt_of_le_of_ne hsin_nn (Ne.symm hsin0)
      set u := w₂ - @inner ℝ E _ w₁ w₂ • w₁
      have hu_norm : ‖u‖ = Real.sin α := by
        have hsq : ‖u‖ ^ 2 = (Real.sin α) ^ 2 := by
          dsimp only [u]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, h1, h2,
            mul_one, inner_smul_right, real_inner_comm w₁ w₂, sq_abs]
          have hsc := Real.sin_sq_add_cos_sq α
          nlinarith
        nlinarith [norm_nonneg u]
      refine ⟨(Real.sin α)⁻¹ • u, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hu_norm,
          inv_mul_cancel₀ (ne_of_gt hsin_pos)]
      · dsimp only [u]
        rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, h1, real_inner_comm]
        ring
      · dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hsin_pos), one_smul, hcosα]
        module
  rcases hex_e0 with ⟨e0, he0, he01, hw2_eq⟩
  let Q := (mkOrthoBasis e0 w₁ he0 h1 he01).repr
  have hpre : Q ⁻¹' {y : E | 0 ≤ y 1 ∧ 0 ≤ y 0 * Real.sin α - y 1 * Real.cos α} =
      {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂} := by
    ext x
    have hQ := mkOrthoBasis_repr_apply e0 w₁ he0 h1 he01 x
    have hQ0 : Q x 0 = @inner ℝ E _ e0 x := hQ.1
    have hQ1 : Q x 1 = @inner ℝ E _ w₁ x := hQ.2.1
    change (0 ≤ Q x 1 ∧ 0 ≤ Q x 0 * Real.sin α - Q x 1 * Real.cos α) ↔
      (0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂)
    rw [hQ0, hQ1, hw2_eq, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm x w₁, real_inner_comm x e0]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
  rw [← hpre, gWeight_linearIsometryEquiv Q]
  exact gWeight_std_wedge hα_pos hα_le

private lemma gWeight_tri_cone {w₁ w₂ w₃ : E}
    (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) (h3 : ‖w₃‖ = 1)
    (hne12 : w₁ ≠ -w₂) (hne23 : w₂ ≠ -w₃) (hne31 : w₃ ≠ -w₁) :
    gWeight {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂ ∧ 0 ≤ @inner ℝ E _ x w₃} =
      ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / (4 * Real.pi)) * gWeight Set.univ := by
  let T : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂ ∧ 0 ≤ @inner ℝ E _ x w₃}
  let L12 : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₁ ∧ 0 ≤ @inner ℝ E _ x w₂}
  let L23 : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₂ ∧ 0 ≤ @inner ℝ E _ x w₃}
  let L31 : Set E := {x : E | 0 ≤ @inner ℝ E _ x w₃ ∧ 0 ≤ @inner ℝ E _ x w₁}
  have hmeas_half : ∀ w : E, MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} := fun w =>
    isClosed_le continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hmL12 : MeasurableSet L12 := (hmeas_half w₁).inter (hmeas_half w₂)
  have hmL23 : MeasurableSet L23 := (hmeas_half w₂).inter (hmeas_half w₃)
  have hmL31 : MeasurableSet L31 := (hmeas_half w₃).inter (hmeas_half w₁)
  have hmT : MeasurableSet T := (hmeas_half w₁).inter ((hmeas_half w₂).inter (hmeas_half w₃))
  have hm_neg : ∀ {A : Set E}, MeasurableSet A → MeasurableSet (Neg.neg ⁻¹' A) :=
    fun hA => hA.preimage continuous_neg.measurable
  let f : E → ℝ := fun y => Real.exp (-‖y‖ ^ 2)
  have hw1_ne : w₁ ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
  have hw2_ne : w₂ ≠ 0 := fun h => by rw [h, norm_zero] at h2; norm_num at h2
  have hw3_ne : w₃ ≠ 0 := fun h => by rw [h, norm_zero] at h3; norm_num at h3
  let Z : Set E := {x | @inner ℝ E _ x w₁ = 0} ∪ {x | @inner ℝ E _ x w₂ = 0} ∪ {x | @inner ℝ E _ x w₃ = 0}
  have hZ0 : volume Z = 0 :=
    measure_union_null (measure_union_null (volume_hyperplane_eq_zero hw1_ne)
      (volume_hyperplane_eq_zero hw2_ne)) (volume_hyperplane_eq_zero hw3_ne)
  have hpw : ∀ x ∈ Zᶜ,
      L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x +
      L23.indicator f x + (Neg.neg ⁻¹' L23).indicator f x +
      L31.indicator f x + (Neg.neg ⁻¹' L31).indicator f x =
      (Set.univ : Set E).indicator f x +
      (2 : ℝ) * T.indicator f x + (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x := by
    intro x hx
    have hz1 : @inner ℝ E _ x w₁ ≠ 0 := fun h => hx (Or.inl (Or.inl h))
    have hz2 : @inner ℝ E _ x w₂ ≠ 0 := fun h => hx (Or.inl (Or.inr h))
    have hz3 : @inner ℝ E _ x w₃ ≠ 0 := fun h => hx (Or.inr h)
    have hneg_in : ∀ w : E, @inner ℝ E _ (-x) w = -@inner ℝ E _ x w := fun w => inner_neg_left x w
    have hcase : ∀ (a b c : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (if 0 ≤ a ∧ 0 ≤ b then f x else 0) + (if 0 ≤ -a ∧ 0 ≤ -b then f x else 0) +
        (if 0 ≤ b ∧ 0 ≤ c then f x else 0) + (if 0 ≤ -b ∧ 0 ≤ -c then f x else 0) +
        (if 0 ≤ c ∧ 0 ≤ a then f x else 0) + (if 0 ≤ -c ∧ 0 ≤ -a then f x else 0) =
        f x + 2 * (if 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c then f x else 0) +
          2 * (if 0 ≤ -a ∧ 0 ≤ -b ∧ 0 ≤ -c then f x else 0) := by
      intro a b c ha hb hc
      rcases lt_or_gt_of_ne ha with ha' | ha' <;>
      rcases lt_or_gt_of_ne hb with hb' | hb' <;>
      rcases lt_or_gt_of_ne hc with hc' | hc' <;>
      simp only [not_le.mpr, le_of_lt, ha', hb', hc',
        neg_pos.mpr, neg_neg_of_pos, and_self, and_true, and_false, ↓reduceIte] <;>
      ring
    simp only [T, L12, L23, L31, Set.indicator, Set.mem_preimage, Set.mem_univ, ↓reduceIte,
      Set.mem_ofPred_eq, hneg_in]
    convert hcase (@inner ℝ E _ x w₁) (@inner ℝ E _ x w₂) (@inner ℝ E _ x w₃) hz1 hz2 hz3
  have hint_eq :
      (∫ x, (L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x +
        L23.indicator f x + (Neg.neg ⁻¹' L23).indicator f x +
        L31.indicator f x + (Neg.neg ⁻¹' L31).indicator f x)) =
      ∫ x, ((Set.univ : Set E).indicator f x +
        (2 : ℝ) * T.indicator f x + (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x) := by
    apply integral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr hZ0] with x hx
    exact hpw x hx
  have iL12 : Integrable (L12.indicator f) volume := integrable_indicator_exp hmL12
  have iL12n : Integrable ((Neg.neg ⁻¹' L12).indicator f) volume := integrable_indicator_exp (hm_neg hmL12)
  have iL23 : Integrable (L23.indicator f) volume := integrable_indicator_exp hmL23
  have iL23n : Integrable ((Neg.neg ⁻¹' L23).indicator f) volume := integrable_indicator_exp (hm_neg hmL23)
  have iL31 : Integrable (L31.indicator f) volume := integrable_indicator_exp hmL31
  have iL31n : Integrable ((Neg.neg ⁻¹' L31).indicator f) volume := integrable_indicator_exp (hm_neg hmL31)
  have iU : Integrable ((Set.univ : Set E).indicator f) volume := integrable_indicator_exp MeasurableSet.univ
  have iT : Integrable (T.indicator f) volume := integrable_indicator_exp hmT
  have iTn : Integrable ((Neg.neg ⁻¹' T).indicator f) volume := integrable_indicator_exp (hm_neg hmT)
  have hlhs_add :
      (∫ x, (L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x +
        L23.indicator f x + (Neg.neg ⁻¹' L23).indicator f x +
        L31.indicator f x + (Neg.neg ⁻¹' L31).indicator f x)) =
      gWeight L12 + gWeight (Neg.neg ⁻¹' L12) + gWeight L23 + gWeight (Neg.neg ⁻¹' L23) +
        gWeight L31 + gWeight (Neg.neg ⁻¹' L31) := by
    have j2 : Integrable (fun x => L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) volume :=
      iL12.add iL12n
    have j3 : Integrable (fun x => (L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) +
        L23.indicator f x) volume := j2.add iL23
    have j4 : Integrable (fun x => ((L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) +
        L23.indicator f x) + (Neg.neg ⁻¹' L23).indicator f x) volume := j3.add iL23n
    have j5 : Integrable (fun x => (((L12.indicator f x + (Neg.neg ⁻¹' L12).indicator f x) +
        L23.indicator f x) + (Neg.neg ⁻¹' L23).indicator f x) + L31.indicator f x) volume := j4.add iL31
    rw [integral_add j5 iL31n, integral_add j4 iL31, integral_add j3 iL23n,
        integral_add j2 iL23, integral_add iL12 iL12n]
    rfl
  have hrhs_add :
      (∫ x, ((Set.univ : Set E).indicator f x +
        (2 : ℝ) * T.indicator f x + (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x)) =
      gWeight Set.univ + 2 * gWeight T + 2 * gWeight (Neg.neg ⁻¹' T) := by
    have k1 : Integrable (fun x => (2 : ℝ) * T.indicator f x) volume := iT.const_mul 2
    have k2 : Integrable (fun x => (2 : ℝ) * (Neg.neg ⁻¹' T).indicator f x) volume := iTn.const_mul 2
    have k3 : Integrable (fun x => (Set.univ : Set E).indicator f x + (2 : ℝ) * T.indicator f x) volume :=
      iU.add k1
    rw [integral_add k3 k2, integral_add iU k1, integral_const_mul, integral_const_mul]
    rfl
  rw [hlhs_add, hrhs_add] at hint_eq
  rw [gWeight_neg L12, gWeight_neg L23, gWeight_neg L31, gWeight_neg T,
      gWeight_wedge h1 h2 hne12, gWeight_wedge h2 h3 hne23, gWeight_wedge h3 h1 hne31] at hint_eq
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h4 : 4 * gWeight T =
      ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / Real.pi) * gWeight Set.univ := by
    have hkey : 2 * (Real.arccos (-@inner ℝ E _ w₁ w₂) / (2 * Real.pi) * gWeight Set.univ) +
        2 * (Real.arccos (-@inner ℝ E _ w₂ w₃) / (2 * Real.pi) * gWeight Set.univ) +
        2 * (Real.arccos (-@inner ℝ E _ w₃ w₁) / (2 * Real.pi) * gWeight Set.univ) -
        gWeight Set.univ =
        ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
          Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / Real.pi) * gWeight Set.univ := by
      field_simp [hpi_ne]
    linarith
  have hdiv : gWeight T =
      ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / (4 * Real.pi)) * gWeight Set.univ := by
    have : ((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
        Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / (4 * Real.pi)) * gWeight Set.univ =
        (((Real.arccos (-@inner ℝ E _ w₁ w₂) + Real.arccos (-@inner ℝ E _ w₂ w₃) +
          Real.arccos (-@inner ℝ E _ w₃ w₁) - Real.pi) / Real.pi) * gWeight Set.univ) / 4 := by
      field_simp [hpi_ne]
    linarith
  exact hdiv

/-! Part 3: Cubic Trigonometry Bound and 2D Circle Angle Sum -/

private lemma arccos_wedge_linear_le {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ)) ≤ Real.pi - (2 / 3) * θ := by
  set φ := θ / 3
  have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
  have hφpi : φ ≤ Real.pi / 3 := by dsimp [φ]; linarith
  set t := Real.cos φ
  have ht1 : t ≤ 1 := Real.cos_le_one φ
  have ht_half : 1 / 2 ≤ t := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφpi
  have hcos2 : Real.cos (2 * φ) = 2 * t ^ 2 - 1 := Real.cos_two_mul φ
  have hcos3 : Real.cos θ = 4 * t ^ 3 - 3 * t := by
    have h3 : θ = 3 * φ := by dsimp [φ]; ring
    rw [h3, Real.cos_three_mul]
  have hpoly : (1 / 4 : ℝ) + (3 / 4) * Real.cos θ ≤ Real.cos (2 * φ) := by
    rw [hcos2, hcos3]
    have hfac : (2 * t ^ 2 - 1) - (1 / 4 + 3 / 4 * (4 * t ^ 3 - 3 * t)) =
        (1 - t) * (2 * t - 1) * (6 * t + 5) / 4 := by ring
    have hnn : 0 ≤ (1 - t) * (2 * t - 1) * (6 * t + 5) / 4 :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
    linarith
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hs_sq : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hmono : s ^ 2 + (1 - s ^ 2) * Real.cos θ ≤ 1 / 4 + (3 / 4) * Real.cos θ := by
    have : (1 / 4 + (3 / 4) * Real.cos θ) - (s ^ 2 + (1 - s ^ 2) * Real.cos θ) =
        (1 / 4 - s ^ 2) * (1 - Real.cos θ) := by ring
    nlinarith
  have hcos_rhs : Real.cos (Real.pi - (2 / 3) * θ) = -Real.cos (2 * φ) := by
    rw [Real.cos_pi_sub]
    congr 1
    dsimp [φ]; ring
  have hge : Real.cos (Real.pi - (2 / 3) * θ) ≤ -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) := by
    rw [hcos_rhs]; linarith
  have harg_mem : Real.pi - (2 / 3) * θ ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← Real.arccos_cos harg_mem.1 harg_mem.2]
  exact Real.arccos_le_arccos hge


private lemma arccos_wedge_three_quarter_le {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 3)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ)) ≤ Real.pi - (3 / 4) * θ := by
  set φ := θ / 4
  have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
  have hφpi : φ ≤ Real.pi / 4 := by dsimp [φ]; linarith
  set t := Real.cos φ
  have ht1 : t ≤ 1 := Real.cos_le_one φ
  have ht_sq2 : Real.sqrt 2 / 2 ≤ t := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos]) hφpi
  have ht_low : (7 / 10 : ℝ) ≤ t := by
    have hsq : (7 / 10 : ℝ) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hcos3 : Real.cos (3 * φ) = 4 * t ^ 3 - 3 * t := Real.cos_three_mul φ
  have hcos4 : Real.cos θ = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by
    have h4 : θ = 2 * (2 * φ) := by dsimp [φ]; ring
    rw [h4, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hcub : 0 < 64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9 := by
    set u := t - 7 / 10
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have heq : 64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9 =
        64 * u ^ 3 + (812 / 5) * u ^ 2 + (2432 / 25) * u + (184 / 125) := by
      dsimp [u]; ring
    rw [heq]; positivity
  have hpoly : (1 / 9 : ℝ) + (8 / 9) * Real.cos θ ≤ Real.cos (3 * φ) := by
    rw [hcos3, hcos4]
    have hfac : (4 * t ^ 3 - 3 * t) - (1 / 9 + 8 / 9 * (8 * t ^ 4 - 8 * t ^ 2 + 1)) =
        (1 - t) * (64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9) / 9 := by ring
    have hnn : 0 ≤ (1 - t) * (64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9) / 9 :=
      div_nonneg (mul_nonneg (by linarith) (le_of_lt hcub)) (by norm_num)
    linarith
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hs_sq : s ^ 2 ≤ 1 / 9 := by nlinarith
  have hmono : s ^ 2 + (1 - s ^ 2) * Real.cos θ ≤ 1 / 9 + (8 / 9) * Real.cos θ := by
    have : (1 / 9 + (8 / 9) * Real.cos θ) - (s ^ 2 + (1 - s ^ 2) * Real.cos θ) =
        (1 / 9 - s ^ 2) * (1 - Real.cos θ) := by ring
    nlinarith
  have hcos_rhs : Real.cos (Real.pi - (3 / 4) * θ) = -Real.cos (3 * φ) := by
    rw [Real.cos_pi_sub]
    congr 1
    dsimp [φ]; ring
  have hge : Real.cos (Real.pi - (3 / 4) * θ) ≤ -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) := by
    rw [hcos_rhs]; linarith
  have harg_mem : Real.pi - (3 / 4) * θ ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← Real.arccos_cos harg_mem.1 harg_mem.2]
  exact Real.arccos_le_arccos hge

private lemma arccos_wedge_three_quarter_lt {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 3)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ)) < Real.pi - (3 / 4) * θ := by
  set φ := θ / 4
  have hφ0 : 0 < φ := by dsimp [φ]; linarith
  have hφpi : φ ≤ Real.pi / 4 := by dsimp [φ]; linarith
  set t := Real.cos φ
  have ht_lt1 : t < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) hφ0
  have ht_sq2 : Real.sqrt 2 / 2 ≤ t := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hφ0) (by linarith [Real.pi_pos]) hφpi
  have ht_low : (7 / 10 : ℝ) ≤ t := by
    have hsq : (7 / 10 : ℝ) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hcos3 : Real.cos (3 * φ) = 4 * t ^ 3 - 3 * t := Real.cos_three_mul φ
  have hcos4 : Real.cos θ = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by
    have h4 : θ = 2 * (2 * φ) := by dsimp [φ]; ring
    rw [h4, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hcub : 0 < 64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9 := by
    set u := t - 7 / 10
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have heq : 64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9 =
        64 * u ^ 3 + (812 / 5) * u ^ 2 + (2432 / 25) * u + (184 / 125) := by
      dsimp [u]; ring
    rw [heq]; positivity
  have hpoly : (1 / 9 : ℝ) + (8 / 9) * Real.cos θ < Real.cos (3 * φ) := by
    rw [hcos3, hcos4]
    have hfac : (4 * t ^ 3 - 3 * t) - (1 / 9 + 8 / 9 * (8 * t ^ 4 - 8 * t ^ 2 + 1)) =
        (1 - t) * (64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9) / 9 := by ring
    have hpos : 0 < (1 - t) * (64 * t ^ 3 + 28 * t ^ 2 - 36 * t - 9) / 9 :=
      div_pos (mul_pos (by linarith) hcub) (by norm_num)
    linarith
  have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hs_sq : s ^ 2 ≤ 1 / 9 := by nlinarith
  have hmono : s ^ 2 + (1 - s ^ 2) * Real.cos θ ≤ 1 / 9 + (8 / 9) * Real.cos θ := by
    have : (1 / 9 + (8 / 9) * Real.cos θ) - (s ^ 2 + (1 - s ^ 2) * Real.cos θ) =
        (1 / 9 - s ^ 2) * (1 - Real.cos θ) := by ring
    nlinarith
  have hcos_rhs : Real.cos (Real.pi - (3 / 4) * θ) = -Real.cos (3 * φ) := by
    rw [Real.cos_pi_sub]
    congr 1
    dsimp [φ]; ring
  have hgt : Real.cos (Real.pi - (3 / 4) * θ) < -(s ^ 2 + (1 - s ^ 2) * Real.cos θ) := by
    rw [hcos_rhs]; linarith
  have harg_mem : Real.pi - (3 / 4) * θ ∈ Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [← Real.arccos_cos harg_mem.1 harg_mem.2]
  exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hgt (by nlinarith [Real.neg_one_le_cos θ])

private lemma angles_sum_two_pi_2d {b1 b2 u1 u2 u3 : E}
    (hb1 : ‖b1‖ = 1) (hb2 : ‖b2‖ = 1) (hb12 : @inner ℝ E _ b1 b2 = 0)
    (hu1_norm : ‖u1‖ = 1) (hu2_norm : ‖u2‖ = 1) (hu3_norm : ‖u3‖ = 1)
    (hu1_span : u1 = @inner ℝ E _ u1 b1 • b1 + @inner ℝ E _ u1 b2 • b2)
    (hu2_span : u2 = @inner ℝ E _ u2 b1 • b1 + @inner ℝ E _ u2 b2 • b2)
    (hu3_span : u3 = @inner ℝ E _ u3 b1 • b1 + @inner ℝ E _ u3 b2 • b2)
    {c1 c2 c3 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hcomb : c1 • u1 + c2 • u2 + c3 • u3 = 0) :
    Real.arccos (@inner ℝ E _ u1 u2) + Real.arccos (@inner ℝ E _ u2 u3) +
      Real.arccos (@inner ℝ E _ u3 u1) = 2 * Real.pi := by
  -- Helper: represent any unit vector in span {b1, b2} by its angle in (-π, π]
  have hrep : ∀ u : E, ‖u‖ = 1 → u = @inner ℝ E _ u b1 • b1 + @inner ℝ E _ u b2 • b2 →
      ∃ φ : ℝ, -Real.pi < φ ∧ φ ≤ Real.pi ∧
        @inner ℝ E _ u b1 = Real.cos φ ∧ @inner ℝ E _ u b2 = Real.sin φ := by
    intro u hun husp
    set x := @inner ℝ E _ u b1
    set y := @inner ℝ E _ u b2
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have hsq : ‖u‖ ^ 2 = x ^ 2 + y ^ 2 := by
        conv_lhs => rw [husp]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hb1, hb2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hb12]
        ring
      rw [hun] at hsq; linarith
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hzn : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        exact hxy
      nlinarith [norm_nonneg z]
    refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_, ?_⟩
    · have hc := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn)
      have hre : z.re = x := by simp [z]
      rw [hzn, div_one, hre] at hc
      exact hc.symm
    · have hs := Complex.sin_arg z
      have him : z.im = y := by simp [z]
      rw [hzn, div_one, him] at hs
      exact hs.symm
  obtain ⟨φ1, hφ1_l, hφ1_u, hx1, hy1⟩ := hrep u1 hu1_norm hu1_span
  obtain ⟨φ2, hφ2_l, hφ2_u, hx2, hy2⟩ := hrep u2 hu2_norm hu2_span
  obtain ⟨φ3, hφ3_l, hφ3_u, hx3, hy3⟩ := hrep u3 hu3_norm hu3_span
  have hinner_cos : ∀ (u v : E) (a b : ℝ),
      u = Real.cos a • b1 + Real.sin a • b2 →
      v = Real.cos b • b1 + Real.sin b • b2 →
      @inner ℝ E _ u v = Real.cos (a - b) := by
    intro u v a b hu hv
    rw [hu, hv, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb1, hb2, hb12,
      real_inner_comm b1 b2, hb12, Real.cos_sub]
    ring
  have hu1_e : u1 = Real.cos φ1 • b1 + Real.sin φ1 • b2 := by rw [← hx1, ← hy1]; exact hu1_span
  have hu2_e : u2 = Real.cos φ2 • b1 + Real.sin φ2 • b2 := by rw [← hx2, ← hy2]; exact hu2_span
  have hu3_e : u3 = Real.cos φ3 • b1 + Real.sin φ3 • b2 := by rw [← hx3, ← hy3]; exact hu3_span
  have hdot0 : ∀ ψ : ℝ,
      c1 * Real.cos (φ1 - ψ) + c2 * Real.cos (φ2 - ψ) + c3 * Real.cos (φ3 - ψ) = 0 := by
    intro ψ
    set v := Real.cos ψ • b1 + Real.sin ψ • b2
    have h0 := congrArg (fun w => @inner ℝ E _ w v) hcomb
    rw [inner_zero_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      hinner_cos u1 v φ1 ψ hu1_e rfl, hinner_cos u2 v φ2 ψ hu2_e rfl,
      hinner_cos u3 v φ3 ψ hu3_e rfl] at h0
    exact h0
  -- Helper for any ordered triple (a ≤ b ≤ c) of angles in (-π, π]
  have hordered : ∀ (a b c ca cb cc : ℝ),
      -Real.pi < a → a ≤ b → b ≤ c → c ≤ Real.pi →
      0 < ca → 0 < cb → 0 < cc →
      (∀ ψ : ℝ, ca * Real.cos (a - ψ) + cb * Real.cos (b - ψ) + cc * Real.cos (c - ψ) = 0) →
      Real.arccos (Real.cos (a - b)) + Real.arccos (Real.cos (b - c)) +
        Real.arccos (Real.cos (c - a)) = 2 * Real.pi := by
    intro a b c ca cb cc ha_l hab hbc hc_u hca hcb hcc h0
    have hd1_le : b - a ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (a + b) / 2
      have h1 : Real.cos (a - m) < 0 := by
        rw [← Real.cos_neg]
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h2 : Real.cos (b - m) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h3 : Real.cos (c - m) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have hneg_sum : ca * Real.cos (a - m) + cb * Real.cos (b - m) + cc * Real.cos (c - m) < 0 :=
        add_neg (add_neg (mul_neg_of_pos_of_neg hca h1) (mul_neg_of_pos_of_neg hcb h2))
          (mul_neg_of_pos_of_neg hcc h3)
      linarith [h0 m]
    have hd2_le : c - b ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (b + c) / 2
      have h1 : Real.cos (c - m) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h2 : Real.cos (b - m) < 0 := by
        rw [← Real.cos_neg]
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have h3 : Real.cos (a - m) < 0 := by
        rw [← Real.cos_neg]
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · dsimp [m]; linarith
        · dsimp [m]; linarith
      have hneg_sum : ca * Real.cos (a - m) + cb * Real.cos (b - m) + cc * Real.cos (c - m) < 0 :=
        add_neg (add_neg (mul_neg_of_pos_of_neg hca h3) (mul_neg_of_pos_of_neg hcb h2))
          (mul_neg_of_pos_of_neg hcc h1)
      linarith [h0 m]
    have hd3_le : a + 2 * Real.pi - c ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (a + c) / 2
      have h1 : 0 < Real.cos (a - m) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have h2 : 0 < Real.cos (b - m) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have h3 : 0 < Real.cos (c - m) := Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hpos_sum : 0 < ca * Real.cos (a - m) + cb * Real.cos (b - m) + cc * Real.cos (c - m) :=
        add_pos (add_pos (mul_pos hca h1) (mul_pos hcb h2)) (mul_pos hcc h3)
      linarith [h0 m]
    have he1 : Real.arccos (Real.cos (a - b)) = b - a := by
      rw [← Real.cos_neg, neg_sub]
      exact Real.arccos_cos (by linarith) hd1_le
    have he2 : Real.arccos (Real.cos (b - c)) = c - b := by
      rw [← Real.cos_neg, neg_sub]
      exact Real.arccos_cos (by linarith) hd2_le
    have he3 : Real.arccos (Real.cos (c - a)) = a + 2 * Real.pi - c := by
      have hcos : Real.cos (c - a) = Real.cos (a + 2 * Real.pi - c) := by
        rw [show a + 2 * Real.pi - c = 2 * Real.pi - (c - a) by ring, Real.cos_two_pi_sub]
      rw [hcos]
      exact Real.arccos_cos (by linarith) hd3_le
    rw [he1, he2, he3]
    ring
  rw [hinner_cos u1 u2 φ1 φ2 hu1_e hu2_e,
      hinner_cos u2 u3 φ2 φ3 hu2_e hu3_e,
      hinner_cos u3 u1 φ3 φ1 hu3_e hu1_e]
  have hcos_sym : ∀ x y : ℝ, Real.cos (x - y) = Real.cos (y - x) := fun x y => by
    rw [← Real.cos_neg, neg_sub]
  rcases le_total φ1 φ2 with h12 | h21
  · rcases le_total φ2 φ3 with h23 | h32
    · exact hordered φ1 φ2 φ3 c1 c2 c3 hφ1_l h12 h23 hφ3_u hc1 hc2 hc3 hdot0
    · rcases le_total φ1 φ3 with h13 | h31
      · have h := hordered φ1 φ3 φ2 c1 c3 c2 hφ1_l h13 h32 hφ2_u hc1 hc3 hc2 (fun ψ => by linarith [hdot0 ψ])
        rw [hcos_sym φ1 φ3, hcos_sym φ3 φ2, hcos_sym φ2 φ1] at h
        linarith
      · have h := hordered φ3 φ1 φ2 c3 c1 c2 hφ3_l h31 h12 hφ2_u hc3 hc1 hc2 (fun ψ => by linarith [hdot0 ψ])
        linarith
  · rcases le_total φ1 φ3 with h13 | h31
    · have h := hordered φ2 φ1 φ3 c2 c1 c3 hφ2_l h21 h13 hφ3_u hc2 hc1 hc3 (fun ψ => by linarith [hdot0 ψ])
      rw [hcos_sym φ2 φ1, hcos_sym φ1 φ3, hcos_sym φ3 φ2] at h
      linarith
    · rcases le_total φ2 φ3 with h23 | h32
      · have h := hordered φ2 φ3 φ1 c2 c3 c1 hφ2_l h23 h31 hφ1_u hc2 hc3 hc1 (fun ψ => by linarith [hdot0 ψ])
        linarith
      · have h := hordered φ3 φ2 φ1 c3 c2 c1 hφ3_l h32 h21 hφ1_u hc3 hc2 hc1 (fun ψ => by linarith [hdot0 ψ])
        rw [hcos_sym φ3 φ2, hcos_sym φ2 φ1, hcos_sym φ1 φ3] at h
        linarith

/-! Part 4: Normal Cone Measure Upper Bound via Closest Point and 2D Caratheodory -/


private lemma normalCone_three_vec_bound {Nv : Set E} (hmNv : MeasurableSet Nv)
    {n₀ w1 w2 w3 : E} {s c1 c2 c3 : ℝ}
    (hn₀_norm : ‖n₀‖ = 1) (hs_pos : 0 < s) (hs_le_half : s ≤ 1 / 2)
    (hw1_u : ‖w1‖ = 1) (hw2_u : ‖w2‖ = 1) (hw3_u : ‖w3‖ = 1)
    (hw1_s : @inner ℝ E _ n₀ w1 = s) (hw2_s : @inner ℝ E _ n₀ w2 = s) (hw3_s : @inner ℝ E _ n₀ w3 = s)
    (hc1_pos : 0 < c1) (hc2_pos : 0 < c2) (hc3_pos : 0 < c3)
    (hc_sum : c1 + (c2 + c3) = 1)
    (hc_eq : c1 • w1 + (c2 • w2 + c3 • w3) = s • n₀)
    (hsubT : Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2 ∧ 0 ≤ @inner ℝ E _ x w3}) :
    (s ≤ 1 / 3 → gWeight Nv < (3 / 24 : ℝ) * gWeight Set.univ) ∧
    gWeight Nv ≤ (4 / 24 : ℝ) * gWeight Set.univ := by
  have hguniv_pos : 0 < gWeight Set.univ := gWeight_pos_univ
  have hs_sq_lt : s ^ 2 < 1 := by
    have h1 : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hs_pos) hs_le_half 2
    linarith
  set r := Real.sqrt (1 - s ^ 2)
  have hr_sq : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set u1 := r⁻¹ • (w1 - s • n₀)
  set u2 := r⁻¹ • (w2 - s • n₀)
  set u3 := r⁻¹ • (w3 - s • n₀)
  have hu_props : ∀ w : E, ‖w‖ = 1 → @inner ℝ E _ n₀ w = s →
      ‖r⁻¹ • (w - s • n₀)‖ = 1 ∧ @inner ℝ E _ (r⁻¹ • (w - s • n₀)) n₀ = 0 := by
    intro w hw hws
    refine ⟨?_, ?_⟩
    · have hsq : ‖w - s • n₀‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hn₀_norm, hw,
          inner_smul_right, real_inner_comm n₀ w, hws, hr_sq]
        ring
      have hnm : ‖w - s • n₀‖ = r := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (le_of_lt hr_pos)]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, hnm,
        inv_mul_cancel₀ (ne_of_gt hr_pos)]
    · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn₀_norm, real_inner_comm n₀ w, hws]
      ring
  obtain ⟨hu1_norm, hu1_orth⟩ := hu_props w1 hw1_u hw1_s
  obtain ⟨hu2_norm, hu2_orth⟩ := hu_props w2 hw2_u hw2_s
  obtain ⟨hu3_norm, hu3_orth⟩ := hu_props w3 hw3_u hw3_s
  obtain ⟨b1, hb1_norm, hb1_orth⟩ := exists_ortho_unit n₀ hn₀_norm
  set b2 := cross n₀ b1
  have hb2_norm : ‖b2‖ = 1 := by
    have hsq : ‖b2‖ ^ 2 = 1 := by
      rw [cross_norm_sq, hn₀_norm, hb1_norm, real_inner_comm b1 n₀, hb1_orth]; ring
    rw [← Real.sqrt_sq (norm_nonneg b2), hsq, Real.sqrt_one]
  have hb12_orth : @inner ℝ E _ b1 b2 = 0 := by
    rw [real_inner_comm]; exact cross_inner_right n₀ b1
  have hspan : ∀ u : E, @inner ℝ E _ u n₀ = 0 →
      u = @inner ℝ E _ u b1 • b1 + @inner ℝ E _ u b2 • b2 := by
    intro u hu
    let B := mkOrthoBasis n₀ b1 hn₀_norm hb1_norm (by rw [real_inner_comm]; exact hb1_orth)
    have hsum := (B.sum_repr' u).symm
    rw [Fin.sum_univ_three] at hsum
    have hB0 : B 0 = n₀ := by simp [B, mkOrthoBasis]
    have hB1 : B 1 = b1 := by simp [B, mkOrthoBasis]
    have hB2 : B 2 = b2 := by simp [B, mkOrthoBasis, b2]
    rw [hB0, hB1, hB2, real_inner_comm u n₀, hu, zero_smul, zero_add,
      real_inner_comm u b1, real_inner_comm u b2] at hsum
    exact hsum
  have hu_comb : c1 • u1 + c2 • u2 + c3 • u3 = 0 := by
    calc c1 • u1 + c2 • u2 + c3 • u3
        = r⁻¹ • ((c1 • w1 + (c2 • w2 + c3 • w3)) - (c1 + (c2 + c3)) • (s • n₀)) := by
          dsimp [u1, u2, u3]; module
      _ = r⁻¹ • (s • n₀ - s • n₀) := by rw [hc_eq, hc_sum, one_smul]
      _ = 0 := by simp
  have hang_sum := angles_sum_two_pi_2d hb1_norm hb2_norm hb12_orth
    hu1_norm hu2_norm hu3_norm
    (hspan u1 hu1_orth) (hspan u2 hu2_orth) (hspan u3 hu3_orth)
    hc1_pos hc2_pos hc3_pos hu_comb
  set θ12 := Real.arccos (@inner ℝ E _ u1 u2)
  set θ23 := Real.arccos (@inner ℝ E _ u2 u3)
  set θ31 := Real.arccos (@inner ℝ E _ u3 u1)
  have hcos_u : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      Real.cos (Real.arccos (@inner ℝ E _ x y)) = @inner ℝ E _ x y := by
    intro x y hx hy
    have h := abs_real_inner_le_norm x y
    rw [hx, hy, mul_one] at h
    exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  have hw_inner : ∀ (wa wb ua ub : E),
      ua = r⁻¹ • (wa - s • n₀) → ub = r⁻¹ • (wb - s • n₀) →
      @inner ℝ E _ ua n₀ = 0 → @inner ℝ E _ ub n₀ = 0 →
      @inner ℝ E _ wa wb = s ^ 2 + (1 - s ^ 2) * @inner ℝ E _ ua ub := by
    intro wa wb ua ub hua hub hoa hob
    have hwa : wa = s • n₀ + r • ua := by
      rw [hua, smul_inv_smul₀ (ne_of_gt hr_pos)]; abel
    have hwb : wb = s • n₀ + r • ub := by
      rw [hub, smul_inv_smul₀ (ne_of_gt hr_pos)]; abel
    have h_nn : @inner ℝ E _ (s • n₀) (s • n₀) = s ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm]; ring
    have h_nu : @inner ℝ E _ (s • n₀) (r • ub) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm ub n₀, hob]; ring
    have h_un : @inner ℝ E _ (r • ua) (s • n₀) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hoa]; ring
    have h_uu : @inner ℝ E _ (r • ua) (r • ub) = (1 - s ^ 2) * @inner ℝ E _ ua ub := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, hr_sq]
    rw [hwa, hwb, inner_add_left, inner_add_right, inner_add_right, h_nn, h_nu, h_un, h_uu]
    ring
  have h12_eq : @inner ℝ E _ w1 w2 = s ^ 2 + (1 - s ^ 2) * Real.cos θ12 := by
    rw [hcos_u u1 u2 hu1_norm hu2_norm]
    exact hw_inner w1 w2 u1 u2 rfl rfl hu1_orth hu2_orth
  have h23_eq : @inner ℝ E _ w2 w3 = s ^ 2 + (1 - s ^ 2) * Real.cos θ23 := by
    rw [hcos_u u2 u3 hu2_norm hu3_norm]
    exact hw_inner w2 w3 u2 u3 rfl rfl hu2_orth hu3_orth
  have h31_eq : @inner ℝ E _ w3 w1 = s ^ 2 + (1 - s ^ 2) * Real.cos θ31 := by
    rw [hcos_u u3 u1 hu3_norm hu1_norm]
    exact hw_inner w3 w1 u3 u1 rfl rfl hu3_orth hu1_orth
  have hne_pair : ∀ wa wb : E, @inner ℝ E _ n₀ wa = s → @inner ℝ E _ n₀ wb = s → wa ≠ -wb := by
    intro wa wb ha hb heq
    have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) heq
    rw [inner_neg_right, ha, hb] at h0
    linarith
  have hmh : ∀ w : E, MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} := fun w =>
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hmT : MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2 ∧ 0 ≤ @inner ℝ E _ x w3} :=
    (hmh w1).inter ((hmh w2).inter (hmh w3))
  have hleT := gWeight_mono hsubT hmNv hmT
  rw [gWeight_tri_cone hw1_u hw2_u hw3_u
    (hne_pair w1 w2 hw1_s hw2_s) (hne_pair w2 w3 hw2_s hw3_s) (hne_pair w3 w1 hw3_s hw1_s),
    h12_eq, h23_eq, h31_eq] at hleT
  constructor
  · intro hs13
    have hb1 := arccos_wedge_three_quarter_le (le_of_lt hs_pos) hs13 (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ12)
    have hb2 := arccos_wedge_three_quarter_le (le_of_lt hs_pos) hs13 (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ23)
    have hb3 := arccos_wedge_three_quarter_le (le_of_lt hs_pos) hs13 (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ31)
    have hstrict_sum :
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) < 3 * Real.pi / 2 := by
      have hex_pos : 0 < θ12 ∨ 0 < θ23 ∨ 0 < θ31 := by
        by_contra hnot
        push Not at hnot
        linarith [Real.pi_pos]
      rcases hex_pos with hp | hp | hp
      · have hlt1 := arccos_wedge_three_quarter_lt (le_of_lt hs_pos) hs13 hp (Real.arccos_le_pi _)
        linarith
      · have hlt2 := arccos_wedge_three_quarter_lt (le_of_lt hs_pos) hs13 hp (Real.arccos_le_pi _)
        linarith
      · have hlt3 := arccos_wedge_three_quarter_lt (le_of_lt hs_pos) hs13 hp (Real.arccos_le_pi _)
        linarith
    have hfrac : (Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi) < 3 / 24 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul : ((Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi)) *
        gWeight Set.univ < (3 / 24 : ℝ) * gWeight Set.univ :=
      mul_lt_mul_of_pos_right hfrac hguniv_pos
    linarith
  · have hb1 := arccos_wedge_linear_le (le_of_lt hs_pos) hs_le_half (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ12)
    have hb2 := arccos_wedge_linear_le (le_of_lt hs_pos) hs_le_half (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ23)
    have hb3 := arccos_wedge_linear_le (le_of_lt hs_pos) hs_le_half (Real.arccos_nonneg _) (Real.arccos_le_pi _) (θ := θ31)
    have hfrac : (Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi) ≤ 4 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_pos]
    have hmul : ((Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ12)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ23)) +
        Real.arccos (-(s ^ 2 + (1 - s ^ 2) * Real.cos θ31)) - Real.pi) / (4 * Real.pi)) *
        gWeight Set.univ ≤ (4 / 24 : ℝ) * gWeight Set.univ :=
      mul_le_mul_of_nonneg_right hfrac (le_of_lt hguniv_pos)
    linarith

private lemma normalCone_gWeight_bound {U : Finset E} {v : E} (hvU : v ∈ U)
    {dm : ℕ} (hdm1 : 1 ≤ dm) (hdm2 : dm ≤ 2)
    (hno_wide : ¬ ∃ n₀ : E, ‖n₀‖ = 1 ∧
      ∀ u ∈ U.erase v, ((dm : ℝ) / (2 + (dm : ℝ))) < @inner ℝ E _ n₀ (direction u v))
    (hcard2 : 2 ≤ U.card) :
    (dm = 1 → gWeight {x : E | ∀ u ∈ U, @inner ℝ E _ x u ≤ @inner ℝ E _ x v} < (3 / 24 : ℝ) * gWeight Set.univ) ∧
    (dm = 2 → gWeight {x : E | ∀ u ∈ U, @inner ℝ E _ x u ≤ @inner ℝ E _ x v} ≤ (4 / 24 : ℝ) * gWeight Set.univ) := by
  classical
  set Nv : Set E := {x : E | ∀ u ∈ U, @inner ℝ E _ x u ≤ @inner ℝ E _ x v}
  have hmNv : MeasurableSet Nv := by
    have heq : Nv = ⋂ u ∈ U, {x : E | @inner ℝ E _ x u ≤ @inner ℝ E _ x v} := by
      ext x; simp [Nv]
    rw [heq]
    exact Finset.measurableSet_biInter U (fun u _ =>
      (isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)).measurableSet)
  set W : Finset E := (U.erase v).image (fun u => direction u v)
  have hW_ne : W.Nonempty := by
    have her_ne : (U.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvU]; omega)
    exact her_ne.image _
  have hW_unit : ∀ w ∈ W, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    exact direction_norm_eq_one (Finset.mem_erase.mp hu).1
  have hNv_sub : ∀ w ∈ W, Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w} := by
    intro w hw x hx
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have huU : u ∈ U := (Finset.mem_erase.mp hu).2
    have hle : @inner ℝ E _ x u ≤ @inner ℝ E _ x v := hx u huU
    have hinv : 0 < ‖v - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
    change 0 ≤ @inner ℝ E _ x (direction u v)
    simp only [direction, inner_smul_right, inner_sub_right]
    exact mul_nonneg (le_of_lt hinv) (by linarith)
  have hK_comp : IsCompact (convexHull ℝ (W : Set E)) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) W.finite_toSet
  have hK_ne : (convexHull ℝ (W : Set E)).Nonempty :=
    hW_ne.to_set.mono (subset_convexHull ℝ (W : Set E))
  obtain ⟨p, hpK, hp_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  have hguniv_pos : 0 < gWeight Set.univ := gWeight_pos_univ
  have hdm_pos : (0 : ℝ) < (dm : ℝ) := by exact_mod_cast hdm1
  by_cases hp0 : p = 0
  · -- 0 ∈ conv(W): Nv lies in a hyperplane, hence gWeight Nv = 0
    have h0K : (0 : E) ∈ convexHull ℝ (W : Set E) := hp0 ▸ hpK
    rw [Finset.convexHull_eq] at h0K
    rcases h0K with ⟨c, hc_nn, hc_sum, hc_eq⟩
    rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hc_eq
    simp only [id_eq] at hc_eq
    have hex : ∃ w0 ∈ W, 0 < c w0 := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ w ∈ W, c w = 0 := Finset.sum_eq_zero (fun w hw => le_antisymm (hall0 w hw) (hc_nn w hw))
      linarith
    rcases hex with ⟨w0, hw0, hcw0⟩
    have hw0_ne : w0 ≠ 0 := fun h => by have := hW_unit w0 hw0; rw [h, norm_zero] at this; norm_num at this
    have hsub_hyp : Nv ⊆ {x : E | @inner ℝ E _ x w0 = 0} := by
      intro x hx
      have hsum0 : ∑ w ∈ W, c w * @inner ℝ E _ x w = 0 := by
        have h0 := congrArg (fun y => @inner ℝ E _ x y) hc_eq
        rw [inner_zero_right, inner_sum] at h0
        rw [← h0]
        apply Finset.sum_congr rfl
        intro w _; rw [inner_smul_right]
      have hnn : ∀ w ∈ W, 0 ≤ c w * @inner ℝ E _ x w := fun w hw =>
        mul_nonneg (hc_nn w hw) (hNv_sub w hw hx)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 w0 hw0
      exact (mul_eq_zero.mp hall).resolve_left (ne_of_gt hcw0)
    have hmeas_hyp : MeasurableSet {x : E | @inner ℝ E _ x w0 = 0} :=
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hle0 : gWeight Nv ≤ 0 := by
      calc gWeight Nv ≤ gWeight {x : E | @inner ℝ E _ x w0 = 0} := gWeight_mono hsub_hyp hmNv hmeas_hyp
        _ = 0 := gWeight_hyperplane_eq_zero hw0_ne
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · -- p ≠ 0: let s = ‖p‖ > 0 and n₀ = s⁻¹ • p
    set s := ‖p‖
    have hs_pos : 0 < s := norm_pos_iff.mpr hp0
    set n₀ : E := s⁻¹ • p
    have hn₀_norm : ‖n₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, inv_mul_cancel₀ (ne_of_gt hs_pos)]
    have hinner_ge_s : ∀ y ∈ convexHull ℝ (W : Set E), s ≤ @inner ℝ E _ n₀ y := by
      intro y hy
      have hge : 0 ≤ @inner ℝ E _ p (y - p) := by
        by_contra hlt
        push Not at hlt
        set d := y - p
        set t : ℝ := min 1 ((-@inner ℝ E _ p d) / (‖d‖ ^ 2 + 1))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
        have ht_le1 : t ≤ 1 := min_le_left _ _
        have hmem : p + t • d ∈ convexHull ℝ (W : Set E) := by
          have heq : p + t • d = (1 - t) • p + t • y := by dsimp [d]; module
          rw [heq]
          exact convex_convexHull ℝ (W : Set E) hpK hy (by linarith) (le_of_lt ht_pos) (by ring)
        have hmin_le : ‖p‖ ≤ ‖p + t • d‖ := hp_min hmem
        have hsq_le : ‖p‖ ^ 2 ≤ ‖p + t • d‖ ^ 2 := by nlinarith [norm_nonneg p, norm_nonneg (p + t • d)]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, inner_smul_right] at hsq_le
        have htd : t * (‖d‖ ^ 2 + 1) ≤ -@inner ℝ E _ p d := by
          have h1 : t ≤ (-@inner ℝ E _ p d) / (‖d‖ ^ 2 + 1) := min_le_right _ _
          have h2 : 0 < ‖d‖ ^ 2 + 1 := by positivity
          exact (le_div_iff₀ h2).mp h1
        have hsq_lt : 2 * (t * @inner ℝ E _ p d) + (t * ‖d‖) ^ 2 < 0 := by
          have : (t * ‖d‖) ^ 2 = t * (t * ‖d‖ ^ 2) := by ring
          nlinarith
        linarith
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at hge
      simp only [n₀, inner_smul_left, RCLike.conj_to_real]
      have h1 : s * s ≤ @inner ℝ E _ p y := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hs_pos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs_pos), one_mul] at h2
    have hs_le_c : s ≤ (dm : ℝ) / (2 + (dm : ℝ)) := by
      by_contra hgt
      push Not at hgt
      apply hno_wide
      refine ⟨n₀, hn₀_norm, ?_⟩
      intro u hu
      have hw : direction u v ∈ W := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hle := hinner_ge_s _ (subset_convexHull ℝ (W : Set E) (Finset.mem_coe.mpr hw))
      linarith
    have hs_le_half : s ≤ 1 / 2 := by
      have hdm2R : (dm : ℝ) ≤ 2 := by exact_mod_cast hdm2
      have h1 : (dm : ℝ) / (2 + (dm : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    -- Restrict to face W* = {w ∈ W : ⟪n₀, w⟫ = s}
    set Ws : Finset E := W.filter (fun w => @inner ℝ E _ n₀ w = s)
    have hpWs : p ∈ convexHull ℝ (Ws : Set E) := by
      rw [Finset.convexHull_eq] at hpK ⊢
      rcases hpK with ⟨c, hc_nn, hc_sum, hc_eq⟩
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hc_eq
      simp only [id_eq] at hc_eq
      have hdiff_sum : ∑ w ∈ W, c w * (@inner ℝ E _ n₀ w - s) = 0 := by
        have h1 : @inner ℝ E _ n₀ p = s := by
          simp only [n₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
          change s⁻¹ * s ^ 2 = s
          field_simp [ne_of_gt hs_pos]
        have h2 : ∑ w ∈ W, c w * @inner ℝ E _ n₀ w = s := by
          rw [← h1, ← hc_eq, inner_sum]
          apply Finset.sum_congr rfl
          intro w _; rw [inner_smul_right]
        calc ∑ w ∈ W, c w * (@inner ℝ E _ n₀ w - s)
            = (∑ w ∈ W, c w * @inner ℝ E _ n₀ w) - (∑ w ∈ W, c w) * s := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro w _; ring
          _ = s - 1 * s := by rw [h2, hc_sum]
          _ = 0 := by ring
      have hnn_d : ∀ w ∈ W, 0 ≤ c w * (@inner ℝ E _ n₀ w - s) := by
        intro w hw
        have hge := hinner_ge_s w (subset_convexHull ℝ (W : Set E) (Finset.mem_coe.mpr hw))
        exact mul_nonneg (hc_nn w hw) (by linarith)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_d).mp hdiff_sum
      have hc0_out : ∀ w ∈ W, w ∉ Ws → c w = 0 := by
        intro w hw hnot
        have hne : @inner ℝ E _ n₀ w ≠ s := fun heq => hnot (Finset.mem_filter.mpr ⟨hw, heq⟩)
        exact (mul_eq_zero.mp (hall0 w hw)).resolve_right (sub_ne_zero.mpr hne)
      have hsum_Ws : ∑ w ∈ Ws, c w = 1 := by
        rw [← hc_sum]
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hnot => hc0_out w hw hnot)
      refine ⟨c, fun w hw => hc_nn w (Finset.mem_filter.mp hw).1, hsum_Ws, ?_⟩
      rw [Finset.centerMass, hsum_Ws, inv_one, one_smul]
      simp only [id_eq]
      rw [← hc_eq]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun w hw hnot => by simp [hc0_out w hw hnot])
    -- Caratheodory on Ws
    rw [convexHull_eq_union] at hpWs
    simp only [Set.mem_iUnion] at hpWs
    rcases hpWs with ⟨F, hFsub, hFai, hpF⟩
    have hF_in_W : ∀ w ∈ F, w ∈ W ∧ @inner ℝ E _ n₀ w = s := by
      intro w hw
      have h1 : w ∈ Ws := Finset.mem_coe.mp (hFsub (Finset.mem_coe.mpr hw))
      exact Finset.mem_filter.mp h1
    have hF_ne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hpF
      simp at hpF
    -- Bound F.card ≤ 3 since F lies in the affine hyperplane {y : ⟪n₀, y⟫ = s}
    have hF_le3 : F.card ≤ 3 := by
      obtain ⟨w0, hw0F⟩ := hF_ne
      set F' := F.erase w0
      have hli_diff : LinearIndependent ℝ (fun u : F' => (u : E) - w0) := by
        have h := (affineIndependent_iff_linearIndependent_vsub ℝ (fun u : F => (u : E)) ⟨w0, hw0F⟩)
        have hli := h.mp hFai
        let f : F' → {x : F // x ≠ ⟨w0, hw0F⟩} := fun u =>
          ⟨⟨u.1, (Finset.mem_erase.mp u.2).2⟩, fun hc => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val hc)⟩
        have hf_inj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun x => x.1.1) hab)
        exact hli.comp f hf_inj
      -- Adjoin n₀ to get a linearly independent family of size F'.card + 1 in E
      let g : Option F' → E := fun o => match o with | none => n₀ | some u => (u : E) - w0
      have hg_li : LinearIndependent ℝ g := by
        rw [Fintype.linearIndependent_iff]
        intro a hsum
        rw [Fintype.sum_option] at hsum
        have ha_none : a none = 0 := by
          have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) hsum
          rw [inner_zero_right, inner_add_right, inner_smul_right, inner_sum,
            real_inner_self_eq_norm_sq, hn₀_norm] at h0
          have hsum0 : ∑ u : F', @inner ℝ E _ n₀ (a (some u) • ((u : E) - w0)) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            rw [inner_smul_right, inner_sub_right,
              (hF_in_W u.1 (Finset.mem_erase.mp u.2).2).2, (hF_in_W w0 hw0F).2, sub_self, mul_zero]
          rw [hsum0] at h0
          linarith
        have hrest := Fintype.linearIndependent_iff.mp hli_diff (fun u => a (some u)) (by
          rw [ha_none, zero_smul, zero_add] at hsum
          exact hsum)
        intro o
        cases o with
        | none => exact ha_none
        | some u => exact hrest u
      have hcard_le := hg_li.fintype_card_le_finrank
      simp only [Fintype.card_option, Fintype.card_coe, finrank_euclideanSpace_fin] at hcard_le
      have hF'_card : F'.card = F.card - 1 := Finset.card_erase_of_mem hw0F
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨w0, hw0F⟩
      omega
    -- Helper for the 2-vector case
    have htwo_case : ∀ w1 w2 : E, w1 ∈ W → w2 ∈ W →
        @inner ℝ E _ n₀ w1 = s → @inner ℝ E _ n₀ w2 = s →
        p ∈ convexHull ℝ ({w1, w2} : Set E) →
        (dm = 1 → gWeight Nv < (3 / 24 : ℝ) * gWeight Set.univ) ∧
        (dm = 2 → gWeight Nv ≤ (4 / 24 : ℝ) * gWeight Set.univ) := by
      intro w1 w2 hw1W hw2W h1s h2s hp12
      rw [convexHull_pair] at hp12
      rcases hp12 with ⟨a, b, ha, hb, hab, hp_eq⟩
      have hu1 : ‖w1‖ = 1 := hW_unit w1 hw1W
      have hu2 : ‖w2‖ = 1 := hW_unit w2 hw2W
      set v1 := w1 - s • n₀
      set v2 := w2 - s • n₀
      have hv1_sq : ‖v1‖ ^ 2 = 1 - s ^ 2 := by
        dsimp [v1]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hn₀_norm, hu1,
          inner_smul_right, real_inner_comm n₀ w1, h1s]
        ring
      have hv2_sq : ‖v2‖ ^ 2 = 1 - s ^ 2 := by
        dsimp [v2]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hn₀_norm, hu2,
          inner_smul_right, real_inner_comm n₀ w2, h2s]
        ring
      have hv_pos : 0 < 1 - s ^ 2 := by nlinarith
      have hcomb_v : a • v1 + b • v2 = 0 := by
        have hps : p = s • n₀ := by
          simp only [n₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
        calc a • v1 + b • v2
            = (a • w1 + b • w2) - (a + b) • (s • n₀) := by dsimp [v1, v2]; module
          _ = p - p := by rw [hp_eq, hab, one_smul, ← hps]
          _ = 0 := sub_self p
      have hv_opp : v2 = -v1 := by
        have h1 : a • v1 = -(b • v2) := eq_neg_of_add_eq_zero_left hcomb_v
        have hnsq : a ^ 2 * (1 - s ^ 2) = b ^ 2 * (1 - s ^ 2) := by
          have := congrArg (fun x => ‖x‖ ^ 2) h1
          simp only [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv1_sq, hv2_sq] at this
          exact this
        have hfac : (a - b) * (a + b) * (1 - s ^ 2) = 0 := by linarith
        have hsub0 : a - b = 0 := by
          have hne_s : 1 - s ^ 2 ≠ 0 := ne_of_gt hv_pos
          have hne_ab : a + b ≠ 0 := by linarith
          exact ((mul_eq_zero.mp hfac).resolve_right hne_s |> mul_eq_zero.mp).resolve_right hne_ab
        have hab_eq : a = b := sub_eq_zero.mp hsub0
        have ha_half : a = 1 / 2 := by linarith
        have hb_half : b = 1 / 2 := by linarith
        rw [ha_half, hb_half] at h1
        have h2 := congrArg (fun x => (2 : ℝ) • x) h1
        simp only [smul_neg, smul_smul] at h2
        norm_num at h2
        rw [h2, neg_neg]
      have hinn12 : @inner ℝ E _ w1 w2 = 2 * s ^ 2 - 1 := by
        have hw1_e : w1 = s • n₀ + v1 := by dsimp [v1]; abel
        have hw2_e : w2 = s • n₀ - v1 := by rw [sub_eq_add_neg, ← hv_opp]; dsimp [v2]; abel
        have hv1_orth : @inner ℝ E _ n₀ v1 = 0 := by
          dsimp [v1]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm, h1s]
          ring
        have h_nn : @inner ℝ E _ (s • n₀) (s • n₀) = s ^ 2 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm]; ring
        have h_nv : @inner ℝ E _ (s • n₀) v1 = 0 := by
          rw [real_inner_smul_left, hv1_orth, mul_zero]
        have h_vn : @inner ℝ E _ v1 (s • n₀) = 0 := by
          rw [real_inner_smul_right, real_inner_comm n₀ v1, hv1_orth, mul_zero]
        rw [hw1_e, hw2_e, inner_add_left, inner_sub_right, h_nn, h_nv,
          inner_sub_right, h_vn, real_inner_self_eq_norm_sq, hv1_sq]
        ring
      have hne12 : w1 ≠ -w2 := by
        intro heq
        have h0 := congrArg (fun x => @inner ℝ E _ n₀ x) heq
        rw [inner_neg_right, h1s, h2s] at h0
        linarith
      have hsub12 : Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2} :=
        fun x hx => ⟨hNv_sub w1 hw1W hx, hNv_sub w2 hw2W hx⟩
      have hmh : ∀ w : E, MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w} := fun w =>
        (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
      have hm12 : MeasurableSet {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2} :=
        (hmh w1).inter (hmh w2)
      have hle_w := gWeight_mono hsub12 hmNv hm12
      rw [gWeight_wedge hu1 hu2 hne12, hinn12] at hle_w
      constructor
      · intro hdm_eq1
        have hs13 : s ≤ 1 / 3 := by
          rw [hdm_eq1] at hs_le_c
          norm_num at hs_le_c
          linarith
        have hlt_pi4 : Real.arccos (-(2 * s ^ 2 - 1)) < Real.pi / 4 := by
          rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos]),
            Real.cos_pi_div_four]
          have hsq2_lt : Real.sqrt 2 / 2 < 7 / 9 := by
            have hsq : (Real.sqrt 2 / 2) ^ 2 < (7 / 9 : ℝ) ^ 2 := by
              rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
            nlinarith
          have h79 : (7 / 9 : ℝ) ≤ -(2 * s ^ 2 - 1) := by nlinarith
          exact Real.arccos_lt_arccos (by nlinarith [Real.sqrt_nonneg 2]) (by linarith) (by nlinarith)
        have hfrac : Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi) < 3 / 24 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hmul : (Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi)) * gWeight Set.univ <
            (3 / 24 : ℝ) * gWeight Set.univ :=
          mul_lt_mul_of_pos_right hfrac hguniv_pos
        linarith
      · intro _hdm_eq2
        have hle_pi3 : Real.arccos (-(2 * s ^ 2 - 1)) ≤ Real.pi / 3 := by
          rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
            Real.cos_pi_div_three]
          exact Real.arccos_le_arccos (by nlinarith)
        have hfrac : Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi) ≤ 4 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Real.pi_pos]
        have hmul : (Real.arccos (-(2 * s ^ 2 - 1)) / (2 * Real.pi)) * gWeight Set.univ ≤
            (4 / 24 : ℝ) * gWeight Set.univ :=
          mul_le_mul_of_nonneg_right hfrac (le_of_lt hguniv_pos)
        linarith
    have hF_cases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr hF_ne
      omega
    rcases hF_cases with hF1 | hF2 | hF3
    · obtain ⟨w1, rfl⟩ := Finset.card_eq_one.mp hF1
      simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hpF
      have hw1W : w1 ∈ W := (hF_in_W w1 (Finset.mem_singleton_self w1)).1
      have h1 : s = 1 := by dsimp [s]; rw [hpF, hW_unit w1 hw1W]
      exfalso; linarith
    · obtain ⟨w1, w2, _, rfl⟩ := Finset.card_eq_two.mp hF2
      simp only [Finset.coe_insert, Finset.coe_singleton] at hpF
      exact htwo_case w1 w2 (hF_in_W w1 (by simp)).1 (hF_in_W w2 (by simp)).1
        (hF_in_W w1 (by simp)).2 (hF_in_W w2 (by simp)).2 hpF
    · obtain ⟨w1, w2, w3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hF3
      have hw1 := hF_in_W w1 (by simp)
      have hw2 := hF_in_W w2 (by simp)
      have hw3 := hF_in_W w3 (by simp)
      rw [Finset.convexHull_eq] at hpF
      rcases hpF with ⟨c, hc_nn, hc_sum, hc_eq⟩
      rw [Finset.centerMass, hc_sum, inv_one, one_smul] at hc_eq
      simp only [id_eq] at hc_eq
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hc_sum hc_eq
      have hc1_nn : 0 ≤ c w1 := hc_nn w1 (by simp)
      have hc2_nn : 0 ≤ c w2 := hc_nn w2 (by simp)
      have hc3_nn : 0 ≤ c w3 := hc_nn w3 (by simp)
      by_cases hc1_0 : c w1 = 0
      · apply htwo_case w2 w3 hw2.1 hw3.1 hw2.2 hw3.2
        rw [convexHull_pair]
        exact ⟨c w2, c w3, hc2_nn, hc3_nn, by linarith, by rw [hc1_0, zero_smul, zero_add] at hc_eq; exact hc_eq⟩
      · by_cases hc2_0 : c w2 = 0
        · apply htwo_case w1 w3 hw1.1 hw3.1 hw1.2 hw3.2
          rw [convexHull_pair]
          exact ⟨c w1, c w3, hc1_nn, hc3_nn, by linarith, by rw [hc2_0, zero_smul, zero_add] at hc_eq; exact hc_eq⟩
        · by_cases hc3_0 : c w3 = 0
          · apply htwo_case w1 w2 hw1.1 hw2.1 hw1.2 hw2.2
            rw [convexHull_pair]
            exact ⟨c w1, c w2, hc1_nn, hc2_nn, by linarith, by rw [hc3_0, zero_smul, add_zero] at hc_eq; exact hc_eq⟩
          · -- All three weights strictly positive!
            have hc1_pos : 0 < c w1 := lt_of_le_of_ne hc1_nn (Ne.symm hc1_0)
            have hc2_pos : 0 < c w2 := lt_of_le_of_ne hc2_nn (Ne.symm hc2_0)
            have hc3_pos : 0 < c w3 := lt_of_le_of_ne hc3_nn (Ne.symm hc3_0)
            have hps : p = s • n₀ := by
              simp only [n₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
            have hsubT : Nv ⊆ {x : E | 0 ≤ @inner ℝ E _ x w1 ∧ 0 ≤ @inner ℝ E _ x w2 ∧ 0 ≤ @inner ℝ E _ x w3} :=
              fun x hx => ⟨hNv_sub w1 hw1.1 hx, hNv_sub w2 hw2.1 hx, hNv_sub w3 hw3.1 hx⟩
            have hb3 := normalCone_three_vec_bound hmNv hn₀_norm hs_pos hs_le_half
              (hW_unit w1 hw1.1) (hW_unit w2 hw2.1) (hW_unit w3 hw3.1)
              hw1.2 hw2.2 hw3.2 hc1_pos hc2_pos hc3_pos hc_sum (hc_eq.trans hps) hsubT
            refine ⟨fun hdm_eq1 => hb3.1 ?_, fun _ => hb3.2⟩
            rw [hdm_eq1] at hs_le_c
            norm_num at hs_le_c
            linarith

private lemma gWeight_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set E)
    (hf : ∀ i ∈ s, MeasurableSet (f i)) :
    gWeight (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, gWeight (f i) := by
  classical
  unfold gWeight
  rw [← integral_finsetSum s (fun i hi => integrable_indicator_exp (hf i hi))]
  apply integral_mono (integrable_indicator_exp (Finset.measurableSet_biUnion s hf))
    (integrable_finsetSum s (fun i hi => integrable_indicator_exp (hf i hi)))
  intro x
  by_cases hx : x ∈ ⋃ i ∈ s, f i
  · rw [Set.indicator_of_mem hx]
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨i0, hi0, hx0⟩
    have h1 := Finset.single_le_sum (f := fun i => (f i).indicator (fun y => Real.exp (-‖y‖ ^ 2)) x)
      (fun i _ => Set.indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)) x) hi0
    rwa [Set.indicator_of_mem hx0] at h1
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)) x)


private lemma edgeDeg_getElem_zero_le_one {l : List E} (hnd : l.Nodup) (hpos : 0 < l.length) :
    edgeDeg l (l[0]'hpos) ≤ 1 := by
  cases l with
  | nil => simp at hpos
  | cons a tl => exact edgeDeg_le_one_of_head_nodup hnd

open Classical in
theorem solve : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro γ γ' hγ hγ' hgen hge7 hforce hsub i hi
  dsimp only
  intro _hb _hae _hdeg4 h01_drop h4_drop hdrop_deg4 hcw _hh
  set S := γ.toFinset
  obtain ⟨U, hU_eq, _⟩ := droppedVerts_eq_finset γ γ'
  have hUS : U ⊆ S := by
    intro u hu
    have hu' := hU_eq ▸ Finset.mem_coe.mpr hu
    rcases hu' with ⟨r, hr, _, rfl | rfl⟩
    · exact List.mem_toFinset.mpr (mem_of_mem_zip_tail hr).1
    · exact List.mem_toFinset.mpr (mem_of_mem_zip_tail hr).2
  let dDrop : E → ℕ := fun x =>
    ∑ w ∈ S.erase x, if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0
  have hdDrop_ge1 : ∀ x ∈ U, 1 ≤ dDrop x := by
    intro x hx
    have hx' := hU_eq ▸ Finset.mem_coe.mpr hx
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
      have hle := Finset.single_le_sum
        (f := fun w => if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0)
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
      have hle := Finset.single_le_sum
        (f := fun w => if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0)
        (fun _ _ => Nat.zero_le _) h1_in
      rw [if_pos hcond] at hle
      exact hle
  have hdDrop_le2 : ∀ x ∈ U, dDrop x ≤ 2 := by
    intro x hx
    have hxS : x ∈ S := hUS hx
    calc dDrop x
        ≤ ∑ w ∈ S.erase x, edgeCount γ w x := by
          apply Finset.sum_le_sum
          intro w _
          split_ifs with hc
          · exact hc.2
          · exact Nat.zero_le _
      _ = edgeDeg γ x :=
          (edgeDeg_eq_sum_edgeCount hγ (fun y hy => List.mem_toFinset.mpr hy) hxS).symm
      _ ≤ 2 := edgeDeg_le_two_of_nodup hgen.1 x
  have hsum_dDrop_ge8 : 8 ≤ ∑ x ∈ U, dDrop x := by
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
    change 8 ≤ ∑ x ∈ S, ∑ w ∈ S.erase x,
      if edgeCount γ' w x = 0 ∧ 0 < edgeCount γ w x then 1 else 0
    rw [hall]
    have h4_drop' : 4 ≤ droppedEdgeCount γ γ' := h4_drop
    omega
  have hU_card2 : 2 ≤ U.card := by
    have hle : ∑ x ∈ U, dDrop x ≤ ∑ _x ∈ U, 2 := Finset.sum_le_sum (fun x hx => hdDrop_le2 x hx)
    simp only [Finset.sum_const, smul_eq_mul] at hle
    omega
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  -- Witness vertex γ[0] ∈ U with dDrop γ[0] = 1
  have h0_mem_U : γ[0]'(by omega) ∈ U := by
    rw [← Finset.mem_coe, hU_eq]
    have hp_mem : (γ[0]'(by omega), γ[1]'(by omega)) ∈ γ.zip γ.tail := by
      rw [List.mem_iff_getElem]
      refine ⟨0, by simp; omega, ?_⟩
      simp [List.getElem_zip, List.getElem_tail]
    exact ⟨(γ[0]'(by omega), γ[1]'(by omega)), hp_mem, h01_drop, Or.inl rfl⟩
  have h0_dDrop1 : dDrop (γ[0]'(by omega)) = 1 := by
    have hge1 := hdDrop_ge1 _ h0_mem_U
    have hle1 : dDrop (γ[0]'(by omega)) ≤ 1 := by
      have h0S : γ[0]'(by omega) ∈ S := hUS h0_mem_U
      have hdeg1 : edgeDeg γ (γ[0]'(by omega)) ≤ 1 := edgeDeg_getElem_zero_le_one hgen.1 (by omega)
      calc dDrop (γ[0]'(by omega))
          ≤ ∑ w ∈ S.erase (γ[0]'(by omega)), edgeCount γ w (γ[0]'(by omega)) := by
            apply Finset.sum_le_sum
            intro w _
            split_ifs with hc
            · exact hc.2
            · exact Nat.zero_le _
        _ = edgeDeg γ (γ[0]'(by omega)) :=
            (edgeDeg_eq_sum_edgeCount hγ (fun y hy => List.mem_toFinset.mpr hy) h0S).symm
        _ ≤ 1 := hdeg1
    omega
  -- Sum of cone weights over U is at most 24
  have hcw_U : (∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else 4) ≤ 24 := by
    have hsub_le : (∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else 4) ≤
        ∑ v ∈ S, if dDrop v = 1 then (3 : ℕ) else if dDrop v = 2 then 4 else 0 := by
      calc (∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else 4)
          = ∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else if dDrop v = 2 then 4 else 0 := by
            apply Finset.sum_congr rfl
            intro v hv
            have h1 := hdDrop_ge1 v hv
            have h2 := hdDrop_le2 v hv
            by_cases hd1 : dDrop v = 1
            · simp [hd1]
            · have hd2 : dDrop v = 2 := by omega
              simp [hd2]
        _ ≤ ∑ v ∈ S, if dDrop v = 1 then (3 : ℕ) else if dDrop v = 2 then 4 else 0 :=
            Finset.sum_le_sum_of_subset hUS
    exact hsub_le.trans hcw
  let N : E → Set E := fun v => {x : E | ∀ u ∈ U, @inner ℝ E _ x u ≤ @inner ℝ E _ x v}
  have hmN : ∀ v ∈ U, MeasurableSet (N v) := by
    intro v _
    have heq : N v = ⋂ u ∈ U, {x : E | @inner ℝ E _ x u ≤ @inner ℝ E _ x v} := by
      ext x; simp [N]
    rw [heq]
    exact Finset.measurableSet_biInter U (fun u _ =>
      (isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)).measurableSet)
  have hcover : (Set.univ : Set E) = ⋃ v ∈ U, N v := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨v, hvU, hv_max⟩ := U.exists_max_image (fun u => @inner ℝ E _ x u) hU_ne
    exact ⟨v, hvU, fun u hu => hv_max u hu⟩
  have hbound_v : ∀ v ∈ U,
      (dDrop v = 1 → gWeight (N v) < (3 / 24 : ℝ) * gWeight Set.univ) ∧
      (dDrop v = 2 → gWeight (N v) ≤ (4 / 24 : ℝ) * gWeight Set.univ) := by
    intro v hvU
    have hdeg4_v : 4 ≤ edgeDeg γ' v := by
      have hv' := hU_eq ▸ Finset.mem_coe.mpr hvU
      rcases hv' with ⟨r, hr, hr0, rfl | rfl⟩
      · exact (hdrop_deg4 r hr hr0).1
      · exact (hdrop_deg4 r hr hr0).2
    apply normalCone_gWeight_bound hvU (hdDrop_ge1 v hvU) (hdDrop_le2 v hvU) _ hU_card2
    rintro ⟨n₀, hn₀, hcone⟩
    exact narrow_cone_contradiction hγ hγ' hgen hforce hsub hU_eq (hUS hvU) hdeg4_v
      (hdDrop_ge1 v hvU) hn₀ hcone
  have hper_le : ∀ v ∈ U,
      gWeight (N v) ≤ (((if dDrop v = 1 then (3 : ℕ) else 4) : ℝ) / 24) * gWeight Set.univ := by
    intro v hvU
    have hb := hbound_v v hvU
    have h1 := hdDrop_ge1 v hvU
    have h2 := hdDrop_le2 v hvU
    by_cases hd1 : dDrop v = 1
    · rw [if_pos hd1]; exact le_of_lt (hb.1 hd1)
    · have hd2 : dDrop v = 2 := by omega
      rw [if_neg hd1]; exact hb.2 hd2
  have h0_lt : gWeight (N (γ[0]'(by omega))) <
      (((if dDrop (γ[0]'(by omega)) = 1 then (3 : ℕ) else 4) : ℝ) / 24) * gWeight Set.univ := by
    rw [if_pos h0_dDrop1]
    exact (hbound_v _ h0_mem_U).1 h0_dDrop1
  have hle_sum : gWeight Set.univ ≤ ∑ v ∈ U, gWeight (N v) := by
    rw [hcover]
    exact gWeight_biUnion_le U N hmN
  have hlt_sum : ∑ v ∈ U, gWeight (N v) <
      ∑ v ∈ U, (((if dDrop v = 1 then (3 : ℕ) else 4) : ℝ) / 24) * gWeight Set.univ :=
    Finset.sum_lt_sum hper_le ⟨γ[0]'(by omega), h0_mem_U, h0_lt⟩
  have hrhs_le : (∑ v ∈ U, (((if dDrop v = 1 then (3 : ℕ) else 4) : ℝ) / 24) * gWeight Set.univ) ≤
      gWeight Set.univ := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hsum_cast : (∑ v ∈ U, ((if dDrop v = 1 then (3 : ℕ) else 4) : ℝ)) =
        ((∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> norm_num
    rw [hsum_cast]
    have hcwR : ((∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else 4 : ℕ) : ℝ) ≤ 24 := by
      exact_mod_cast hcw_U
    have hdiv : ((∑ v ∈ U, if dDrop v = 1 then (3 : ℕ) else 4 : ℕ) : ℝ) / 24 ≤ 1 := by linarith
    have hpos : 0 < gWeight Set.univ := gWeight_pos_univ
    nlinarith
  linarith

end OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 :=
  OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1.solve
