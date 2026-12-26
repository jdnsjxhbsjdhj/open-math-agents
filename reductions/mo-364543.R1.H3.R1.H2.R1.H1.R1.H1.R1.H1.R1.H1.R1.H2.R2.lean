import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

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
private noncomputable def dDrop (γ γ' : List E) (v : E) : ℕ :=
  ∑ w ∈ γ.toFinset.erase v, if edgeCount γ' w v = 0 ∧ 0 < edgeCount γ w v then 1 else 0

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

private lemma edgeCount_self_eq_zero {l : List E} (hl : IsRope l) (x : E) :
    edgeCount l x x = 0 := by
  classical
  induction l with
  | nil => simp [edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeCount]
    | cons b tl =>
      have hab : a ≠ b := hl 0 (by simp)
      have htl : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
      rw [edgeCount_cons_cons, ih htl]
      have hnot : ¬ ((a = x ∧ b = x) ∨ (a = x ∧ b = x)) := by
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hab h.symm
      rw [if_neg hnot, add_zero]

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

private lemma dDrop_interior_eq {γ γ' : List E} (hgen : IsGeneric γ)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < γ.length) :
    dDrop γ γ' (γ[k]'(by omega)) =
      (if edgeCount γ' (γ[k - 1]'(by omega)) (γ[k]'(by omega)) = 0 then 1 else 0) +
      (if edgeCount γ' (γ[k]'(by omega)) (γ[k + 1]'hk1) = 0 then 1 else 0) := by
  classical
  set S := γ.toFinset
  set v := γ[k]'(by omega)
  have hne_pm : γ[k - 1]'(by omega) ≠ γ[k + 1]'hk1 := by
    intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega
  have hm1 : γ[k - 1]'(by omega) ∈ S.erase v := Finset.mem_erase.mpr
    ⟨fun heq => by have := hgen.1.getElem_inj_iff.mp heq; omega, List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hm2 : γ[k + 1]'hk1 ∈ S.erase v := Finset.mem_erase.mpr
    ⟨fun heq => by have := hgen.1.getElem_inj_iff.mp heq; omega, List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hsub2 : ({γ[k - 1]'(by omega), γ[k + 1]'hk1} : Finset E) ⊆ S.erase v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum_eq : dDrop γ γ' v =
      ∑ w ∈ ({γ[k - 1]'(by omega), γ[k + 1]'hk1} : Finset E),
        if edgeCount γ' w v = 0 ∧ 0 < edgeCount γ w v then 1 else 0 := by
    symm
    apply Finset.sum_subset hsub2
    intro w hw hnot
    by_cases hc : edgeCount γ' w v = 0 ∧ 0 < edgeCount γ w v
    · exfalso
      obtain ⟨iw, hiw, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_erase.mp hw).2)
      have d := nodup_edge_index_diff hgen.1 hiw (by omega) rfl rfl hc.2
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases d with h1 | h2
      · left
        have heq_i : iw = k - 1 := by omega
        simp [heq_i]
      · right
        have heq_i : iw = k + 1 := by omega
        simp [heq_i]
    · rw [if_neg hc]
  rw [hsum_eq, Finset.sum_pair hne_pm]
  have hpos1 : 0 < edgeCount γ (γ[k - 1]'(by omega)) v := by
    rw [edgeCount_pos_iff_mem_zip]; left; rw [List.mem_iff_getElem]
    refine ⟨k - 1, by simp; omega, ?_⟩
    have e1 : k - 1 + 1 = k := by omega
    simp [List.getElem_zip, List.getElem_tail, v, e1]
  have hpos2 : 0 < edgeCount γ (γ[k + 1]'hk1) v := by
    rw [edgeCount_pos_iff_mem_zip]; right; rw [List.mem_iff_getElem]
    refine ⟨k, by simp; omega, ?_⟩
    simp [List.getElem_zip, List.getElem_tail, v]
  rw [edgeCount_symm γ' (γ[k + 1]'hk1) v]
  simp [hpos1, hpos2]

/-- Lemma 1: Full rigidity at the extreme hairpin vertex `b = γ[0]` when `a = e`. -/
private lemma hairpin_b_rigidity {γ γ' : List E} (hγ' : IsRope γ') (hgen : IsGeneric γ)
    (hge7 : 7 ≤ γ.length) (hsub : ∀ x ∈ γ', x ∈ γ)
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hdeg4 : edgeDeg γ' γ'[i + 1] = 4) (hi4 : i + 4 < γ'.length)
    (hstart : γ'[0]'(by omega) = γ'[i + 1]) (hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1])
    (h4eq : (2 : ℝ) • direction (γ'[i]'(by omega)) γ'[i + 1] +
      direction (γ'[1]'(by omega)) γ'[i + 1] +
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] =
      direction (γ[1]'(by omega)) γ'[i + 1])
    (hae : γ'[i]'(by omega) = γ[γ.length - 1]'(by omega))
    (hdup_eq : γ'[i + 2]'hi = γ'[i]'(by omega)) :
    let b := γ'[i + 1]
    let e := γ[γ.length - 1]'(by omega)
    let p := γ'[1]'(by omega)
    let q := γ'[γ'.length - 2]'(by omega)
    p ≠ b ∧ q ≠ b ∧ p ≠ e ∧ q ≠ e ∧ p ≠ q ∧ p ≠ γ[1]'(by omega) ∧ q ≠ γ[1]'(by omega) ∧
    edgeCount γ' b e = 2 ∧ edgeCount γ' b p = 1 ∧ edgeCount γ' b q = 1 ∧
    edgeCount γ' (γ[0]'(by omega)) (γ[1]'(by omega)) = 0 ∧
    @inner ℝ E _ (direction e b) (direction p b) < 0 ∧
    @inner ℝ E _ (direction e b) (direction q b) < 0 := by
  classical
  dsimp only
  set b := γ'[i + 1]
  set e := γ[γ.length - 1]'(by omega)
  set p := γ'[1]'(by omega)
  set q := γ'[γ'.length - 2]'(by omega)
  set x1 := γ[1]'(by omega)
  set S := γ.toFinset
  have hb_in : b ∈ γ := hb ▸ List.getElem_mem _
  have he_in : e ∈ γ := List.getElem_mem _
  have hp_in : p ∈ γ := hsub p (List.getElem_mem _)
  have hq_in : q ∈ γ := hsub q (List.getElem_mem _)
  have hx1_in : x1 ∈ γ := List.getElem_mem _
  have h4eq' : (2 : ℝ) • direction e b + direction p b + direction q b = direction x1 b := by
    simpa only [hae] using h4eq
  have heb : e ≠ b := hae ▸ hγ' i (by omega)
  have hpb : p ≠ b := (hstart ▸ hγ' 0 (by omega)).symm
  have hqb : q ≠ b := by
    have h := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h
    exact h
  have hx1b : x1 ≠ b := by
    intro heq
    have h1 : γ[1]'(by omega) = γ[0]'(by omega) := heq.trans hb.symm
    have := hgen.1.getElem_inj_iff.mp h1
    omega
  have hex1 : e ≠ x1 := by
    intro heq
    have := hgen.1.getElem_inj_iff.mp heq
    omega
  have hne_norm : ∀ (u v : E), ‖u‖ = 1 → ‖v‖ = 1 → (2 : ℝ) • u + v ≠ 0 := by
    intro u v hu hv h0
    have h1 : (2 : ℝ) • u = -v := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg (‖·‖) h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hu, norm_neg, hv] at h2
    linarith
  have hne_3 : ∀ (u v w : E), ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → (3 : ℝ) • u + v ≠ w := by
    intro u v w hu hv hw h0
    have h1 : (3 : ℝ) • u = w - v := by rw [← h0]; abel
    have h2 : ‖(3 : ℝ) • u‖ = 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3), hu, mul_one]
    have h3 : ‖w - v‖ ≤ 2 := by
      calc ‖w - v‖ ≤ ‖w‖ + ‖v‖ := norm_sub_le w v
        _ = 1 + 1 := by rw [hw, hv]
        _ = 2 := by norm_num
    rw [h1] at h2; linarith
  have hpe : p ≠ e := by
    intro h
    rw [h] at h4eq'
    have hcomb : (3 : ℝ) • direction e b + direction q b = direction x1 b := by
      rw [← h4eq']; module
    exact hne_3 _ _ _ (direction_norm_eq_one heb) (direction_norm_eq_one hqb) (direction_norm_eq_one hx1b) hcomb
  have hqe : q ≠ e := by
    intro h
    rw [h] at h4eq'
    have hcomb : (3 : ℝ) • direction e b + direction p b = direction x1 b := by
      rw [← h4eq']; module
    exact hne_3 _ _ _ (direction_norm_eq_one heb) (direction_norm_eq_one hpb) (direction_norm_eq_one hx1b) hcomb
  have hpx1 : p ≠ x1 := by
    intro h
    rw [h] at h4eq'
    have h0 : (2 : ℝ) • direction e b + direction q b = 0 := by
      have := congrArg (fun v => v - direction x1 b) h4eq'
      simp only [sub_self] at this
      rw [← this]; abel
    exact hne_norm _ _ (direction_norm_eq_one heb) (direction_norm_eq_one hqb) h0
  have hqx1 : q ≠ x1 := by
    intro h
    rw [h] at h4eq'
    have h0 : (2 : ℝ) • direction e b + direction p b = 0 := by
      have := congrArg (fun v => v - direction x1 b) h4eq'
      simp only [sub_self] at this
      rw [← this]; abel
    exact hne_norm _ _ (direction_norm_eq_one heb) (direction_norm_eq_one hpb) h0
  have hpq : p ≠ q := by
    intro h
    rw [← h] at h4eq'
    apply hgen.2.2 b hb_in e he_in p hp_in x1 hx1_in heb.symm hpb.symm hx1b.symm hpe.symm hex1 hpx1
    apply coplanar_of_mem_span_two
    have hx1_sub : x1 - b = (2 * ‖b - x1‖ * ‖b - e‖⁻¹) • (e - b) +
        (2 * ‖b - x1‖ * ‖b - p‖⁻¹) • (p - b) := by
      have h1 : b - x1 = ‖b - x1‖ • ((2 : ℝ) • direction e b + (2 : ℝ) • direction p b) := by
        have hsum : (2 : ℝ) • direction e b + (2 : ℝ) • direction p b = direction x1 b := by
          rw [← h4eq']; module
        rw [hsum, smul_direction hx1b]
      have h2 : x1 - b = -(b - x1) := (neg_sub b x1).symm
      conv_lhs => rw [h2, h1]
      simp only [direction, smul_add, smul_smul, neg_add]
      have he_neg : -((‖b - x1‖ * (2 * ‖b - e‖⁻¹)) • (b - e)) = (2 * ‖b - x1‖ * ‖b - e‖⁻¹) • (e - b) := by
        rw [← smul_neg, neg_sub]; congr 1; ring
      have hp_neg : -((‖b - x1‖ * (2 * ‖b - p‖⁻¹)) • (b - p)) = (2 * ‖b - x1‖ * ‖b - p‖⁻¹) • (p - b) := by
        rw [← smul_neg, neg_sub]; congr 1; ring
      rw [he_neg, hp_neg]
    rw [hx1_sub]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  -- Exact edge counts at b
  have hbe_ge2 : 2 ≤ edgeCount γ' e b := by
    set l1 := γ'.take i
    set l2 := γ'.drop (i + 3)
    have hsplit : γ' = l1 ++ e :: b :: e :: l2 := by
      have h1 := List.take_append_drop i γ'
      have h2 : γ'.drop i = e :: b :: e :: l2 := by
        rw [List.drop_eq_getElem_cons (by omega : i < γ'.length), hae]
        congr 1
        rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
        congr 1
        rw [List.drop_eq_getElem_cons hi, hdup_eq, hae]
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
        (l1 ++ [e]).zip (l1 ++ [e]).tail ++ (e, b) :: (b, e) :: (e :: l2).zip l2 := by
      conv_lhs => rw [hsplit]
      rw [hzip_append l1 e (b :: e :: l2)]
      simp
    simp only [edgeCount, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      and_self, or_true, true_or, ↓reduceIte]
    omega
  have hbp_ge1 : 1 ≤ edgeCount γ' p b := by
    have hpos : 0 < edgeCount γ' p b := by
      rw [edgeCount_pos_iff_mem_zip]
      right
      rw [List.mem_iff_getElem]
      refine ⟨0, by simp; omega, ?_⟩
      simp [List.getElem_zip, List.getElem_tail, hstart, p, b]
    omega
  have hbq_ge1 : 1 ≤ edgeCount γ' q b := by
    have hpos : 0 < edgeCount γ' q b := by
      rw [edgeCount_pos_iff_mem_zip]
      left
      rw [List.mem_iff_getElem]
      refine ⟨γ'.length - 2, by simp; omega, ?_⟩
      have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
      simp [List.getElem_zip, List.getElem_tail, e1, hend, q, b]
    omega
  have hbS : b ∈ S := List.mem_toFinset.mpr hb_in
  have hsum4 : ∑ u ∈ S.erase b, edgeCount γ' u b = 4 := by
    rw [← edgeDeg_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hbS]
    exact hdeg4
  have he_mem : e ∈ S.erase b := Finset.mem_erase.mpr ⟨heb, List.mem_toFinset.mpr he_in⟩
  have hp_mem : p ∈ S.erase b := Finset.mem_erase.mpr ⟨hpb, List.mem_toFinset.mpr hp_in⟩
  have hq_mem : q ∈ S.erase b := Finset.mem_erase.mpr ⟨hqb, List.mem_toFinset.mpr hq_in⟩
  have hsub3 : ({e, p, q} : Finset E) ⊆ S.erase b := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsum3_le : ∑ u ∈ ({e, p, q} : Finset E), edgeCount γ' u b ≤ 4 := by
    rw [← hsum4]
    exact Finset.sum_le_sum_of_subset hsub3
  have hsum3_eq : ∑ u ∈ ({e, p, q} : Finset E), edgeCount γ' u b =
      edgeCount γ' e b + edgeCount γ' p b + edgeCount γ' q b := by
    rw [Finset.sum_insert (by simp [hpe.symm, hqe.symm]), Finset.sum_pair hpq, ← add_assoc]
  have he_eq2 : edgeCount γ' e b = 2 := by omega
  have hp_eq1 : edgeCount γ' p b = 1 := by omega
  have hq_eq1 : edgeCount γ' q b = 1 := by omega
  have hx1_zero : edgeCount γ' x1 b = 0 := by
    by_contra hne0
    have hx1_mem : x1 ∈ S.erase b := Finset.mem_erase.mpr ⟨hx1b, List.mem_toFinset.mpr hx1_in⟩
    have hx1_not3 : x1 ∉ ({e, p, q} : Finset E) := by
      simp [hex1.symm, hpx1.symm, hqx1.symm]
    have hsub4 : insert x1 ({e, p, q} : Finset E) ⊆ S.erase b :=
      Finset.insert_subset hx1_mem hsub3
    have hle4 := Finset.sum_le_sum_of_subset (f := fun u => edgeCount γ' u b) hsub4
    rw [Finset.sum_insert hx1_not3, hsum3_eq, hsum4] at hle4
    omega
  -- Obtuse angles at b
  have hnc_bex1 : ¬ Collinear ℝ ({b, e, x1} : Set E) :=
    hgen.2.1 b hb_in e he_in x1 hx1_in heb.symm hx1b.symm hex1
  have hlt1 : @inner ℝ E _ (direction e b) (direction x1 b) < 1 := by
    rw [direction_swap b e, direction_swap b x1, inner_neg_left, inner_neg_right, neg_neg]
    exact inner_dir_lt_one_of_not_collinear heb.symm hx1b.symm hnc_bex1
  have hdot := congrArg (fun v => @inner ℝ E _ (direction e b) v) h4eq'
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    direction_norm_eq_one heb, one_pow, mul_one] at hdot
  have hge_p : -1 ≤ @inner ℝ E _ (direction e b) (direction p b) := by
    have h1 := abs_real_inner_le_norm (direction e b) (direction p b)
    rw [direction_norm_eq_one heb, direction_norm_eq_one hpb, mul_one] at h1
    exact (abs_le.mp h1).1
  have hge_q : -1 ≤ @inner ℝ E _ (direction e b) (direction q b) := by
    have h1 := abs_real_inner_le_norm (direction e b) (direction q b)
    rw [direction_norm_eq_one heb, direction_norm_eq_one hqb, mul_one] at h1
    exact (abs_le.mp h1).1
  refine ⟨hpb, hqb, hpe, hqe, hpq, hpx1, hqx1,
    by rw [edgeCount_symm]; exact he_eq2,
    by rw [edgeCount_symm]; exact hp_eq1,
    by rw [edgeCount_symm]; exact hq_eq1,
    by rw [hb, edgeCount_symm]; exact hx1_zero,
    by linarith, by linarith⟩

/-- Lemma 2: Every interior vertex with `dDrop = 1` has degree at least 4 in `γ'`. -/
private lemma interior_deg_ge_four_of_dDrop_eq_one {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hforce : force γ = force γ') (hsub : ∀ x ∈ γ', x ∈ γ)
    (hall_deg : ∀ x ∈ γ, 2 ≤ edgeDeg γ' x ∧ edgeDeg γ' x % 2 = 0)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < γ.length)
    (hd1 : dDrop γ γ' (γ[k]'(by omega)) = 1) :
    4 ≤ edgeDeg γ' (γ[k]'(by omega)) := by
  classical
  set S := γ.toFinset
  set u := γ[k]'(by omega)
  have hu_in : u ∈ γ := List.getElem_mem _
  have huS : u ∈ S := List.mem_toFinset.mpr hu_in
  have hdeg_even := (hall_deg u hu_in).2
  have hdeg_ge2 := (hall_deg u hu_in).1
  by_contra hlt4
  have hdeg2 : edgeDeg γ' u = 2 := by omega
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

/-- Lemma 4: Every interior vertex of degree 2 with both `γ`-edges dropped has two distinct neighbors in `γ'`. -/
private lemma interior_deg_two_distinct_nbrs {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hforce : force γ = force γ') (hsub : ∀ x ∈ γ', x ∈ γ)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < γ.length)
    (hdeg2 : edgeDeg γ' (γ[k]'(by omega)) = 2) :
    ∃ u1 u2 : E, u1 ∈ γ ∧ u2 ∈ γ ∧ u1 ≠ γ[k]'(by omega) ∧ u2 ≠ γ[k]'(by omega) ∧ u1 ≠ u2 ∧
      edgeCount γ' u1 (γ[k]'(by omega)) = 1 ∧ edgeCount γ' u2 (γ[k]'(by omega)) = 1 ∧
      direction u1 (γ[k]'(by omega)) + direction u2 (γ[k]'(by omega)) =
        direction (γ[k - 1]'(by omega)) (γ[k]'(by omega)) + direction (γ[k + 1]'hk1) (γ[k]'(by omega)) := by
  classical
  set S := γ.toFinset
  set v := γ[k]'(by omega)
  have hv_in : v ∈ γ := List.getElem_mem _
  have hvS : v ∈ S := List.mem_toFinset.mpr hv_in
  have hsum2 : ∑ u ∈ S.erase v, edgeCount γ' u v = 2 := by
    rw [← edgeDeg_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hvS]
    exact hdeg2
  have hforce_g : force γ v = direction (γ[k - 1]'(by omega)) v + direction (γ[k + 1]'hk1) v := by
    rw [force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) hvS]
    have hne_pm : γ[k - 1]'(by omega) ≠ γ[k + 1]'hk1 := by
      intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega
    have hm1 : γ[k - 1]'(by omega) ∈ S.erase v := Finset.mem_erase.mpr
      ⟨fun heq => by have := hgen.1.getElem_inj_iff.mp heq; omega, List.mem_toFinset.mpr (List.getElem_mem _)⟩
    have hm2 : γ[k + 1]'hk1 ∈ S.erase v := Finset.mem_erase.mpr
      ⟨fun heq => by have := hgen.1.getElem_inj_iff.mp heq; omega, List.mem_toFinset.mpr (List.getElem_mem _)⟩
    have hsub2 : ({γ[k - 1]'(by omega), γ[k + 1]'hk1} : Finset E) ⊆ S.erase v := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_eq : ∑ u ∈ S.erase v, (edgeCount γ u v : ℝ) • direction u v =
        ∑ u ∈ ({γ[k - 1]'(by omega), γ[k + 1]'hk1} : Finset E), (edgeCount γ u v : ℝ) • direction u v := by
      symm
      apply Finset.sum_subset hsub2
      intro u hu hnot
      have h0 : edgeCount γ u v = 0 := by
        by_contra hne0
        obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_erase.mp hu).2)
        have d := nodup_edge_index_diff hgen.1 hiu (by omega) rfl rfl (Nat.pos_of_ne_zero hne0)
        apply hnot
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases d with h1 | h2
        · left
          have heq_i : iu = k - 1 := by omega
          simp [heq_i]
        · right
          have heq_i : iu = k + 1 := by omega
          simp [heq_i]
      simp [h0]
    rw [hsum_eq, Finset.sum_pair hne_pm]
    have he1 : edgeCount γ (γ[k - 1]'(by omega)) v = 1 := by
      have hpos : 0 < edgeCount γ (γ[k - 1]'(by omega)) v := by
        rw [edgeCount_pos_iff_mem_zip]; left; rw [List.mem_iff_getElem]
        refine ⟨k - 1, by simp; omega, ?_⟩
        have e1 : k - 1 + 1 = k := by omega
        simp [List.getElem_zip, List.getElem_tail, v, e1]
      have hle := edgeCount_le_one_of_nodup hgen.1 (γ[k - 1]'(by omega)) v
      omega
    have he2 : edgeCount γ (γ[k + 1]'hk1) v = 1 := by
      have hpos : 0 < edgeCount γ (γ[k + 1]'hk1) v := by
        rw [edgeCount_pos_iff_mem_zip]; right; rw [List.mem_iff_getElem]
        refine ⟨k, by simp; omega, ?_⟩
        simp [List.getElem_zip, List.getElem_tail, v]
      have hle := edgeCount_le_one_of_nodup hgen.1 (γ[k + 1]'hk1) v
      omega
    simp [he1, he2]
  have hex1 : ∃ u1 ∈ S.erase v, 0 < edgeCount γ' u1 v := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ u ∈ S.erase v, edgeCount γ' u v = 0 := Finset.sum_eq_zero (fun u hu => by have := hnone u hu; omega)
    omega
  rcases hex1 with ⟨u1, hu1, hu1_pos⟩
  have hu1_le : edgeCount γ' u1 v ≤ 2 := by
    have := Finset.single_le_sum (f := fun u => edgeCount γ' u v) (fun _ _ => Nat.zero_le _) hu1
    omega
  have hu1_ne2 : edgeCount γ' u1 v ≠ 2 := by
    intro h2
    have hrest0 : ∀ u ∈ S.erase v, u ≠ u1 → edgeCount γ' u v = 0 := by
      intro u hu hne
      have hadd := Finset.add_sum_erase (S.erase v) (fun w => edgeCount γ' w v) hu1
      have h0sum : ∑ w ∈ (S.erase v).erase u1, edgeCount γ' w v = 0 := by omega
      have hu_in : u ∈ (S.erase v).erase u1 := Finset.mem_erase.mpr ⟨hne, hu⟩
      have := Finset.single_le_sum (f := fun w => edgeCount γ' w v) (fun _ _ => Nat.zero_le _) hu_in
      omega
    have hf' : force γ' v = (2 : ℝ) • direction u1 v := by
      rw [force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hvS,
        Finset.sum_eq_single u1]
      · simp [h2]
      · intro u hu hne; simp [hrest0 u hu hne]
      · intro hnm; exact absurd hu1 hnm
    have heq : (2 : ℝ) • direction u1 v = direction (γ[k - 1]'(by omega)) v + direction (γ[k + 1]'hk1) v := by
      rw [← hf', ← hforce, hforce_g]
    have hne1 : γ[k - 1]'(by omega) ≠ v := by intro h; have := hgen.1.getElem_inj_iff.mp h; omega
    have hne2 : γ[k + 1]'hk1 ≠ v := by intro h; have := hgen.1.getElem_inj_iff.mp h; omega
    have hne12 : γ[k - 1]'(by omega) ≠ γ[k + 1]'hk1 := by intro h; have := hgen.1.getElem_inj_iff.mp h; omega
    have hnc : ¬ Collinear ℝ ({v, γ[k - 1]'(by omega), γ[k + 1]'hk1} : Set E) :=
      hgen.2.1 v hv_in _ (List.getElem_mem _) _ (List.getElem_mem _) hne1.symm hne2.symm hne12
    have hlt1 : @inner ℝ E _ (direction (γ[k - 1]'(by omega)) v) (direction (γ[k + 1]'hk1) v) < 1 := by
      rw [direction_swap v (γ[k - 1]'(by omega)), direction_swap v (γ[k + 1]'hk1),
        inner_neg_left, inner_neg_right, neg_neg]
      exact inner_dir_lt_one_of_not_collinear hne1.symm hne2.symm hnc
    have hnorm_lhs : ‖(2 : ℝ) • direction u1 v‖ ^ 2 = 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        direction_norm_eq_one (Finset.mem_erase.mp hu1).1, mul_one]; norm_num
    have hnorm_rhs := norm_add_sq_real (direction (γ[k - 1]'(by omega)) v) (direction (γ[k + 1]'hk1) v)
    rw [direction_norm_eq_one hne1, direction_norm_eq_one hne2, ← heq, hnorm_lhs] at hnorm_rhs
    linarith
  have hu1_eq1 : edgeCount γ' u1 v = 1 := by omega
  have hsum_er : ∑ u ∈ (S.erase v).erase u1, edgeCount γ' u v = 1 := by
    have := Finset.add_sum_erase (S.erase v) (fun w => edgeCount γ' w v) hu1
    omega
  have hex2 : ∃ u2 ∈ (S.erase v).erase u1, 0 < edgeCount γ' u2 v := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ u ∈ (S.erase v).erase u1, edgeCount γ' u v = 0 :=
      Finset.sum_eq_zero (fun u hu => by have := hnone u hu; omega)
    omega
  rcases hex2 with ⟨u2, hu2, hu2_pos⟩
  have hu2_le : edgeCount γ' u2 v ≤ 1 := by
    have := Finset.single_le_sum (f := fun u => edgeCount γ' u v) (fun _ _ => Nat.zero_le _) hu2
    omega
  have hu2_eq1 : edgeCount γ' u2 v = 1 := by omega
  have hu1_ne_u2 : u1 ≠ u2 := (Finset.mem_erase.mp hu2).1.symm
  have hrest0 : ∀ u ∈ S.erase v, u ≠ u1 → u ≠ u2 → edgeCount γ' u v = 0 := by
    intro u hu h1 h2
    have hadd := Finset.add_sum_erase ((S.erase v).erase u1) (fun w => edgeCount γ' w v) hu2
    have h0sum : ∑ w ∈ ((S.erase v).erase u1).erase u2, edgeCount γ' w v = 0 := by omega
    have hu_in : u ∈ ((S.erase v).erase u1).erase u2 :=
      Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩
    have := Finset.single_le_sum (f := fun w => edgeCount γ' w v) (fun _ _ => Nat.zero_le _) hu_in
    omega
  have hf' : force γ' v = direction u1 v + direction u2 v := by
    rw [force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hvS]
    have hsub2 : ({u1, u2} : Finset E) ⊆ S.erase v := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu1
      · exact (Finset.mem_erase.mp hu2).2
    have hsum_eq : ∑ u ∈ S.erase v, (edgeCount γ' u v : ℝ) • direction u v =
        ∑ u ∈ ({u1, u2} : Finset E), (edgeCount γ' u v : ℝ) • direction u v := by
      symm
      apply Finset.sum_subset hsub2
      intro u hu hnot
      have h1 : u ≠ u1 := fun h => hnot (by simp [h])
      have h2 : u ≠ u2 := fun h => hnot (by simp [h])
      simp [hrest0 u hu h1 h2]
    rw [hsum_eq, Finset.sum_pair hu1_ne_u2]
    simp [hu1_eq1, hu2_eq1]
  refine ⟨u1, u2, List.mem_toFinset.mp (Finset.mem_erase.mp hu1).2,
    List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu2).2).2,
    (Finset.mem_erase.mp hu1).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu2).2).1,
    hu1_ne_u2, hu1_eq1, hu2_eq1, ?_⟩
  rw [← hf', ← hforce, hforce_g]


open Classical in
/-- Case 1: Every dropped vertex has degree at least 4 and the Gaussian cone weight sum is at most 24. -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    ∀ (hge7 : 7 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun r => if z = r.1 ∨ z = r.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun r => if (r.1 = x ∧ r.2 = y) ∨ (r.1 = y ∧ r.2 = x) then 1 else 0).sum
      let ecg : E → E → ℕ := fun x y => ((γ.zip γ.tail).map fun r => if (r.1 = x ∧ r.2 = y) ∨ (r.1 = y ∧ r.2 = x) then 1 else 0).sum
      let kdrop : ℕ := ((γ.zip γ.tail).map fun r => if ec r.1 r.2 = 0 then 1 else 0).sum
      let dd : E → ℕ := fun x => ∑ w ∈ γ.toFinset.erase x, if ec w x = 0 ∧ 0 < ecg w x then 1 else 0
      let coneW : ℕ := ∑ x ∈ γ.toFinset, if dd x = 1 then 3 else if dd x = 2 then 4 else 0
      γ[0]'(by omega) = b → γ'[i]'(by omega) = e → deg b = 4 →
      ec (γ[0]'(by omega)) (γ[1]'(by omega)) = 0 →
      4 ≤ kdrop →
      (∀ r ∈ γ.zip γ.tail, ec r.1 r.2 = 0 → 4 ≤ deg r.1 ∧ 4 ≤ deg r.2) →
      coneW ≤ 24 →
      direction e b ≠ -direction b γ'[i + 2]

open Classical in
/-- Case 2: Every dropped vertex has degree at least 4, cone weight sum is at least 25, and at least 5 edges are dropped. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    ∀ (hge7 : 7 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun r => if z = r.1 ∨ z = r.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun r => if (r.1 = x ∧ r.2 = y) ∨ (r.1 = y ∧ r.2 = x) then 1 else 0).sum
      let ecg : E → E → ℕ := fun x y => ((γ.zip γ.tail).map fun r => if (r.1 = x ∧ r.2 = y) ∨ (r.1 = y ∧ r.2 = x) then 1 else 0).sum
      let kdrop : ℕ := ((γ.zip γ.tail).map fun r => if ec r.1 r.2 = 0 then 1 else 0).sum
      let dd : E → ℕ := fun x => ∑ w ∈ γ.toFinset.erase x, if ec w x = 0 ∧ 0 < ecg w x then 1 else 0
      let coneW : ℕ := ∑ x ∈ γ.toFinset, if dd x = 1 then 3 else if dd x = 2 then 4 else 0
      γ[0]'(by omega) = b → γ'[i]'(by omega) = e → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction e b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      ec (γ[0]'(by omega)) (γ[1]'(by omega)) = 0 →
      6 ≤ deg e → deg e ≤ 2 * kdrop →
      (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      5 ≤ kdrop →
      1 ≤ ec (γ[γ.length - 2]'(by omega)) e →
      (∀ r ∈ γ.zip γ.tail, ec r.1 r.2 = 0 → 4 ≤ deg r.1 ∧ 4 ≤ deg r.2) →
      25 ≤ coneW →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
      direction e b ≠ -direction b γ'[i + 2]

open Classical in
/-- Case 3: Some interior dropped vertex has degree 2 with both incident path edges dropped and exact 4-vector balance. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    ∀ (hge7 : 7 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun r => if z = r.1 ∨ z = r.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun r => if (r.1 = x ∧ r.2 = y) ∨ (r.1 = y ∧ r.2 = x) then 1 else 0).sum
      let kdrop : ℕ := ((γ.zip γ.tail).map fun r => if ec r.1 r.2 = 0 then 1 else 0).sum
      γ[0]'(by omega) = b → γ'[i]'(by omega) = e → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction e b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      ec (γ[0]'(by omega)) (γ[1]'(by omega)) = 0 →
      6 ≤ deg e → deg e ≤ 2 * kdrop →
      (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      4 ≤ kdrop →
      1 ≤ ec (γ[γ.length - 2]'(by omega)) e →
      (∃ (k : ℕ) (_ : 0 < k) (_ : k + 2 < γ.length),
        ec (γ[k - 1]'(by omega)) (γ[k]'(by omega)) = 0 ∧
        ec (γ[k]'(by omega)) (γ[k + 1]'(by omega)) = 0 ∧
        deg (γ[k]'(by omega)) = 2 ∧
        ∃ u1 u2 : E, u1 ∈ γ ∧ u2 ∈ γ ∧ u1 ≠ u2 ∧
          ec u1 (γ[k]'(by omega)) = 1 ∧ ec u2 (γ[k]'(by omega)) = 1 ∧
          direction u1 (γ[k]'(by omega)) + direction u2 (γ[k]'(by omega)) =
            direction (γ[k - 1]'(by omega)) (γ[k]'(by omega)) + direction (γ[k + 1]'(by omega)) (γ[k]'(by omega))) →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
      direction e b ≠ -direction b γ'[i + 2]

open Classical in
theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 γ γ' hγ hγ' hgen _hred hge7 hforce hsub i hi
  dsimp only
  intro hb hdeg4 hext hi2 hi4 hstart hend h4eq hdeg_e6 hdeg_e_le _he_nbrs4 hall_deg
    h4_drop htail_kept htail_not_ext hae _hbeyond hdup hh
  have hdup_eq : γ'[i + 2]'hi = γ'[i]'(by omega) := hdup hh
  have hdeg4' : edgeDeg γ' γ'[i + 1] = 4 := hdeg4
  have hdeg_e6' : 6 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)) := hdeg_e6
  have hdeg_e_le' : edgeDeg γ' (γ[γ.length - 1]'(by omega)) ≤ 2 * droppedEdgeCount γ γ' := hdeg_e_le
  have hall_deg' : ∀ x ∈ γ, 2 ≤ edgeDeg γ' x ∧ edgeDeg γ' x % 2 = 0 := hall_deg
  have h4_drop' : 4 ≤ droppedEdgeCount γ γ' := h4_drop
  have htail_kept' : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) := htail_kept
  obtain ⟨_hpb, _hqb, _hpe, _hqe, _hpq, _hpx1, _hqx1, _hbe2, _hbp1, _hbq1, h01_drop, _hdot_p, _hdot_q⟩ :=
    hairpin_b_rigidity hγ' hgen hge7 hsub hi hb hdeg4' hi4 hstart hend h4eq hae hdup_eq
  have h4eq_e : (2 : ℝ) • direction (γ[γ.length - 1]'(by omega)) γ'[i + 1] +
      direction (γ'[1]'(by omega)) γ'[i + 1] + direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] =
      direction (γ[1]'(by omega)) γ'[i + 1] := by
    simpa only [hae] using h4eq
  have hh_e : direction (γ[γ.length - 1]'(by omega)) γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2] := by
    simpa only [hae] using hh
  have hint_d1 : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < γ.length),
      dDrop γ γ' (γ[k]'(by omega)) = 1 → 4 ≤ edgeDeg γ' (γ[k]'(by omega)) :=
    fun k hk0 hk1 hd1 => interior_deg_ge_four_of_dDrop_eq_one hγ hγ' hgen hforce hsub hall_deg' hk0 hk1 hd1
  by_cases hall4 : ∀ r ∈ γ.zip γ.tail, edgeCount γ' r.1 r.2 = 0 → 4 ≤ edgeDeg γ' r.1 ∧ 4 ≤ edgeDeg γ' r.2
  · set coneW : ℕ := ∑ x ∈ γ.toFinset, if dDrop γ γ' x = 1 then 3 else if dDrop γ γ' x = 2 then 4 else 0
    by_cases hcw : coneW ≤ 24
    · exact h1 γ γ' hγ hγ' hgen hge7 hforce hsub i hi hb hae hdeg4' h01_drop h4_drop' hall4 hcw hh_e
    · have hcw25 : 25 ≤ coneW := by omega
      have hcw_le : coneW ≤ 6 * droppedEdgeCount γ γ' := by
        have h1 : coneW ≤ ∑ x ∈ γ.toFinset, 3 * dDrop γ γ' x := by
          apply Finset.sum_le_sum
          intro x _
          split_ifs <;> omega
        have h2 : ∑ x ∈ γ.toFinset, 3 * dDrop γ γ' x = 3 * ∑ x ∈ γ.toFinset, dDrop γ γ' x := by
          rw [Finset.mul_sum]
        have h3 := card_ordered_dropped_eq_two_mul hγ hgen (γ' := γ')
        change (∑ x ∈ γ.toFinset, dDrop γ γ' x) = 2 * droppedEdgeCount γ γ' at h3
        omega
      have hk5 : 5 ≤ droppedEdgeCount γ γ' := by omega
      exact h2 γ γ' hγ hγ' hgen hge7 hforce hsub i hi hb hae hdeg4' hext hi2 hi4 hstart hend h4eq_e
        h01_drop hdeg_e6' hdeg_e_le' hall_deg' hk5 htail_kept' hall4 hcw25 htail_not_ext hh_e
  · push Not at hall4
    rcases hall4 with ⟨r, hr_mem, hr0, hlt4⟩
    have hr_ends := mem_of_mem_zip_tail hr_mem
    have hr_ne : r.1 ≠ r.2 := by
      rw [List.mem_iff_getElem] at hr_mem
      rcases hr_mem with ⟨j, hj, hget⟩
      simp only [List.length_zip, List.length_tail] at hj
      have hj1 : j + 1 < γ.length := by omega
      simp only [List.getElem_zip, List.getElem_tail] at hget
      rw [← hget]; exact hγ j hj1
    have hv_ex : ∃ v w : E, v ∈ γ ∧ w ∈ γ ∧ w ≠ v ∧
        edgeCount γ' w v = 0 ∧ 0 < edgeCount γ w v ∧ edgeDeg γ' v < 4 := by
      by_cases h1 : edgeDeg γ' r.1 < 4
      · refine ⟨r.1, r.2, hr_ends.1, hr_ends.2, hr_ne.symm, ?_, ?_, h1⟩
        · rw [edgeCount_symm]; exact hr0
        · rw [edgeCount_symm]; exact (edgeCount_pos_iff_mem_zip r.1 r.2).mpr (Or.inl hr_mem)
      · have h2 : edgeDeg γ' r.2 < 4 := by
          have := hlt4 (by omega); omega
        exact ⟨r.2, r.1, hr_ends.2, hr_ends.1, hr_ne, hr0,
          (edgeCount_pos_iff_mem_zip r.1 r.2).mpr (Or.inl hr_mem), h2⟩
    rcases hv_ex with ⟨v, w, hv_in, hw_in, hwv, hwc0, hwgpos, hv_lt4⟩
    have hv_deg2 : edgeDeg γ' v = 2 := by
      have hd := hall_deg' v hv_in
      omega
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hv_in
    have hk_ne0 : k ≠ 0 := by
      intro hk0; subst hk0
      have : v = γ'[i + 1] := hgk.symm.trans hb
      rw [this] at hv_deg2; omega
    have hk_ne_last : k ≠ γ.length - 1 := by
      intro hkl
      have : v = γ[γ.length - 1]'(by omega) := by rw [← hgk]; congr 1
      rw [this] at hv_deg2; omega
    have hk0 : 0 < k := by omega
    have hk1 : k + 1 < γ.length := by omega
    have hdd_ge1 : 1 ≤ dDrop γ γ' (γ[k]'hk) := by
      rw [hgk]
      have hw_er : w ∈ γ.toFinset.erase v := Finset.mem_erase.mpr ⟨hwv, List.mem_toFinset.mpr hw_in⟩
      have hle := Finset.single_le_sum
        (f := fun u => if edgeCount γ' u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0)
        (fun _ _ => Nat.zero_le _) hw_er
      rw [if_pos ⟨hwc0, hwgpos⟩] at hle
      exact hle
    have hdd_ne1 : dDrop γ γ' (γ[k]'hk) ≠ 1 := by
      intro hd1
      have hge4 := hint_d1 k hk0 hk1 hd1
      rw [hgk] at hge4; omega
    have hdd_eq := dDrop_interior_eq hgen hk0 hk1 (γ' := γ')
    have hdd_both : edgeCount γ' (γ[k - 1]'(by omega)) (γ[k]'hk) = 0 ∧
        edgeCount γ' (γ[k]'hk) (γ[k + 1]'hk1) = 0 := by
      by_contra hnot
      have hle1 : dDrop γ γ' (γ[k]'hk) ≤ 1 := by
        rw [hdd_eq]
        by_cases h1 : edgeCount γ' (γ[k - 1]'(by omega)) (γ[k]'hk) = 0
        · have h2 : edgeCount γ' (γ[k]'hk) (γ[k + 1]'hk1) ≠ 0 := fun hc => hnot ⟨h1, hc⟩
          rw [if_pos h1, if_neg h2]
        · rw [if_neg h1]; split_ifs <;> omega
      omega
    have hk2 : k + 2 < γ.length := by
      by_contra hge
      have hkl2 : k = γ.length - 2 := by omega
      have hzero : edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) = 0 := by
        have h := hdd_both.2
        have e1 : k + 1 = γ.length - 1 := by omega
        have h1 : γ[k]'hk = γ[γ.length - 2]'(by omega) := by congr 1
        have h2 : γ[k + 1]'hk1 = γ[γ.length - 1]'(by omega) := by congr 1
        rw [h1, h2] at h; exact h
      omega
    have hk_deg2 : edgeDeg γ' (γ[k]'hk) = 2 := by rw [hgk]; exact hv_deg2
    obtain ⟨u1, u2, hu1, hu2, _hu1v, _hu2v, hu12, hec1, hec2, hdir4⟩ :=
      interior_deg_two_distinct_nbrs hγ hγ' hgen hforce hsub hk0 hk1 hk_deg2
    exact h3 γ γ' hγ hγ' hgen hge7 hforce hsub i hi hb hae hdeg4' hext hi2 hi4 hstart hend h4eq_e
      h01_drop hdeg_e6' hdeg_e_le' hall_deg' h4_drop' htail_kept'
      ⟨k, hk0, hk2, hdd_both.1, hdd_both.2, hk_deg2, u1, u2, hu1, hu2, hu12, hec1, hec2, hdir4⟩
      htail_not_ext hh_e

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
