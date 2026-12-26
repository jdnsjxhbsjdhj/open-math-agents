import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1

private def IsReduced (γ : List E) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < γ.length), direction γ[i] γ[i + 1] ≠ direction γ[i + 1] γ[i + 2]

open Classical in
private noncomputable def edgeDeg (γ : List E) (z : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum

private lemma direction_norm_eq_one {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma direction_ne_zero {a b : E} (h : a ≠ b) : direction a b ≠ 0 := by
  intro h0
  have h1 := direction_norm_eq_one h
  rw [h0, norm_zero] at h1
  norm_num at h1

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

private lemma ne_of_mem_zip_tail {γ : List E} (hγ : IsRope γ) {p : E × E}
    (hp : p ∈ γ.zip γ.tail) : p.1 ≠ p.2 := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨i, hi, rfl⟩
  have hlen : (γ.zip γ.tail).length = γ.length - 1 := by simp
  have hi1 : i + 1 < γ.length := by omega
  have hget : (γ.zip γ.tail)[i]'hi = (γ[i]'(by omega), γ[i + 1]'hi1) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hget]
  exact hγ i hi1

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

private lemma force_eq_zero_of_not_mem {γ : List E} {z : E} (hz : z ∉ γ) : force γ z = 0 := by
  classical
  simp only [force]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩
  have hmem := mem_of_mem_zip_tail hp
  have h1 : z ≠ p.1 := fun h => hz (h ▸ hmem.1)
  have h2 : z ≠ p.2 := fun h => hz (h ▸ hmem.2)
  simp [h1, h2]

private lemma zip_tail_append_cons (l1 : List E) (a : E) (l2 : List E) :
    (l1 ++ a :: l2).zip (l1 ++ a :: l2).tail =
      (l1 ++ [a]).zip (l1 ++ [a]).tail ++ (a :: l2).zip l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.cons_eq_cons, true_and]
      exact ih

private lemma force_append_pair (l : List E) (a b z : E) :
    force (l ++ [a, b]) z =
      force (l ++ [a]) z +
        ((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b := by
  induction l with
  | nil =>
    simp [force_cons_cons, force_singleton]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      rw [force_cons_cons, force_cons_cons, force_cons_cons, force_singleton, force_singleton]
      abel
    | cons y ys =>
      simp only [List.cons_append]
      rw [force_cons_cons, force_cons_cons]
      have hih := ih
      simp only [List.cons_append] at hih
      rw [hih]
      abel

private lemma force_reverse (γ : List E) : force γ.reverse = force γ := by
  funext z
  induction γ with
  | nil => simp [force_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [force_singleton]
    | cons b l =>
      rw [List.reverse_cons, force_cons_cons]
      have hrev : (b :: l).reverse = l.reverse ++ [b] := List.reverse_cons
      have hcat : (b :: l).reverse ++ [a] = l.reverse ++ [b, a] := by
        rw [hrev, List.append_assoc]; rfl
      rw [hcat, force_append_pair, ← hrev, ih, direction_swap]
      have hterm :
          (((if z = a then (1 : ℝ) else 0) - if z = b then 1 else 0) • -direction a b) =
          (((if z = b then (1 : ℝ) else 0) - if z = a then 1 else 0) • direction a b) := by
        rw [smul_neg, ← neg_smul, neg_sub]
      rw [hterm, add_comm]

private lemma isRope_reverse {γ : List E} (hγ : IsRope γ) : IsRope γ.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 := hγ (γ.length - 1 - (i + 1)) (by omega)
  have e1 : γ.length - 1 - (i + 1) + 1 = γ.length - 1 - i := by omega
  simp only [e1] at h1
  exact h1.symm

private lemma isGeneric_reverse {γ : List E} (hgen : IsGeneric γ) : IsGeneric γ.reverse := by
  refine ⟨List.nodup_reverse.mpr hgen.1, ?_, ?_⟩
  · intro a ha b hb c hc hab hac hbc
    exact hgen.2.1 a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb)
      c (List.mem_reverse.mp hc) hab hac hbc
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    exact hgen.2.2 a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb)
      c (List.mem_reverse.mp hc) d (List.mem_reverse.mp hd) hab hac had hbc hbd hcd

private lemma force_generic_at_zero {γ : List E} (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) :
    force γ (γ[0]'(by omega)) = direction (γ[1]'(by omega)) (γ[0]'(by omega)) := by
  cases γ with
  | nil => simp at hge2
  | cons a rest =>
    cases rest with
    | nil => simp at hge2
    | cons b tl =>
      have hnd := List.nodup_cons.mp hgen.1
      have hab : a ≠ b := fun h => hnd.1 (by simp [h])
      have hzero : force (b :: tl) a = 0 := force_eq_zero_of_not_mem hnd.1
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [force_cons_cons, hzero, add_zero]
      simp only [hab, ↓reduceIte, zero_sub, neg_smul, one_smul]
      rw [direction_swap, neg_neg]

private lemma force_generic_at_last {γ : List E} (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) :
    force γ (γ[γ.length - 1]'(by omega)) =
      direction (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) := by
  have hrev := force_generic_at_zero (isGeneric_reverse hgen) (by simp; omega)
  rw [force_reverse] at hrev
  rw [List.getElem_reverse, List.getElem_reverse] at hrev
  have e0 : γ.length - 1 - 0 = γ.length - 1 := by omega
  have e1 : γ.length - 1 - 1 = γ.length - 2 := by omega
  simpa only [e0, e1] using hrev

private lemma collinear_of_direction_eq_to_base {b a c : E} (hab : a ≠ b) (hcb : c ≠ b)
    (h : direction a b = direction c b) : Collinear ℝ ({b, a, c} : Set E) := by
  rw [collinear_iff_of_mem (show b ∈ ({b, a, c} : Set E) by simp)]
  refine ⟨direction a b, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxb | hxa | hxc
  · rw [hxb]; exact ⟨0, by simp⟩
  · rw [hxa]; refine ⟨-‖b - a‖, ?_⟩
    rw [neg_smul, smul_direction hab, vadd_eq_add]
    abel
  · rw [hxc]; refine ⟨-‖b - c‖, ?_⟩
    rw [h, neg_smul, smul_direction hcb, vadd_eq_add]
    abel

private lemma collinear_of_direction_eq_neg_to_base {b a c : E} (hab : a ≠ b) (hcb : c ≠ b)
    (h : direction a b = -direction c b) : Collinear ℝ ({b, a, c} : Set E) := by
  rw [collinear_iff_of_mem (show b ∈ ({b, a, c} : Set E) by simp)]
  refine ⟨direction a b, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxb | hxa | hxc
  · rw [hxb]; exact ⟨0, by simp⟩
  · rw [hxa]; refine ⟨-‖b - a‖, ?_⟩
    rw [neg_smul, smul_direction hab, vadd_eq_add]
    abel
  · rw [hxc]; refine ⟨‖b - c‖, ?_⟩
    rw [h, smul_neg, smul_direction hcb, vadd_eq_add]
    abel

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

private lemma list_zero_incident {es : List (E × E)} {b : E}
    (hdeg : (es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum = 0) :
    ((es.map fun q =>
      ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum) = 0 := by
  classical
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  have hnot : ¬ (b = q.1 ∨ b = q.2) := by
    intro hinc
    have hmem : (1 : ℕ) ∈ es.map (fun r => if b = r.1 ∨ b = r.2 then (1 : ℕ) else 0) :=
      List.mem_map.mpr ⟨q, hq, by rw [if_pos hinc]⟩
    have hle := List.le_sum_of_mem hmem
    omega
  push Not at hnot
  simp [hnot.1, hnot.2]

private lemma edgeDeg_mod_two {l : List E} (hl : IsRope l) (hpos : 0 < l.length) (b : E) :
    edgeDeg l b % 2 =
      ((if l[0] = b then 1 else 0) + (if l[l.length - 1] = b then 1 else 0)) % 2 := by
  classical
  induction l with
  | nil => simp at hpos
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [edgeDeg, List.tail_cons, List.zip_nil_right, List.map_nil, List.sum_nil,
        List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
      split_ifs <;> omega
    | cons c rest =>
      have hac : a ≠ c := hl 0 (by simp)
      have htl_rope : IsRope (c :: rest) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
      have hih := ih htl_rope (by simp)
      have hstep : edgeDeg (a :: c :: rest) b =
          (if b = a ∨ b = c then 1 else 0) + edgeDeg (c :: rest) b := by
        simp [edgeDeg]
      have hsplit_ite : (if b = a ∨ b = c then (1 : ℕ) else 0) =
          (if a = b then 1 else 0) + (if c = b then 1 else 0) := by
        by_cases h1 : a = b
        · have h2 : c ≠ b := fun h => hac (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : c = b
          · simp [h1, h2]
          · have h1' : b ≠ a := Ne.symm h1
            have h2' : b ≠ c := Ne.symm h2
            simp [h1, h2, h1', h2']
      have hlast : (a :: c :: rest)[(a :: c :: rest).length - 1]'(by simp) =
          (c :: rest)[(c :: rest).length - 1]'(by simp) := by
        simp
      rw [hstep, hsplit_ite, hlast]
      simp only [List.getElem_cons_zero] at hih ⊢
      omega

private lemma edgeDeg_even_of_closed {l : List E} (hl : IsRope l) (hpos : 0 < l.length)
    (hclosed : l[0] = l[l.length - 1]) (z : E) : edgeDeg l z % 2 = 0 := by
  have hm := edgeDeg_mod_two hl hpos z
  rw [hclosed] at hm
  split_ifs at hm <;> omega

private lemma force_generic_at_interior {γ : List E} (hgen : IsGeneric γ)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < γ.length) :
    force γ (γ[k]'(by omega)) =
      direction (γ[k - 1]'(by omega)) (γ[k]'(by omega)) +
      direction (γ[k + 1]'hk1) (γ[k]'(by omega)) := by
  classical
  set a := γ[k - 1]'(by omega)
  set x := γ[k]'(by omega)
  set c := γ[k + 1]'hk1
  set l1 := γ.take (k - 1)
  set l2 := γ.drop (k + 2)
  have hsplit : γ = l1 ++ a :: x :: c :: l2 := by
    have h1 : γ.take (k - 1) ++ γ.drop (k - 1) = γ := List.take_append_drop (k - 1) γ
    have h2 : γ.drop (k - 1) = a :: x :: c :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : k - 1 < γ.length)]
      congr 1
      have e1 : k - 1 + 1 = k := by omega
      rw [e1, List.drop_eq_getElem_cons (by omega : k < γ.length)]
      congr 1
      have e2 : k + 1 + 1 = k + 2 := by omega
      rw [List.drop_eq_getElem_cons hk1, e2]
    rw [← h2, h1]
  have hnd : (l1 ++ a :: x :: c :: l2).Nodup := hsplit ▸ hgen.1
  have hax : a ≠ x := by
    intro heq
    have hidx := hgen.1.getElem_inj_iff.mp heq
    omega
  have hxc : x ≠ c := by
    intro heq
    have hidx := hgen.1.getElem_inj_iff.mp heq
    omega
  have hx_not_l1 : x ∉ l1 ++ [a] := by
    intro hx
    have hmem : x ∈ l1 ∨ x = a := by simpa using hx
    rcases hmem with hl1 | hxa
    · have hdisj := List.nodup_append.mp hnd
      exact hdisj.2.2 x hl1 x (by simp) rfl
    · exact hax hxa.symm
  have hx_not_l2 : x ∉ c :: l2 := by
    have hnd2 := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
  set es1 := (l1 ++ [a]).zip (l1 ++ [a]).tail
  set es2 := (c :: l2).zip l2
  have hzip : γ.zip γ.tail = es1 ++ (a, x) :: (x, c) :: es2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (x :: c :: l2)]
    simp [es1, es2]
  have hzero1 : (es1.map fun p =>
      ((if x = p.2 then (1 : ℝ) else 0) - (if x = p.1 then 1 else 0)) • direction p.1 p.2).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    have hm := mem_of_mem_zip_tail hp
    have h1 : x ≠ p.1 := fun h => hx_not_l1 (h ▸ hm.1)
    have h2 : x ≠ p.2 := fun h => hx_not_l1 (h ▸ hm.2)
    simp [h1, h2]
  have hzero2 : (es2.map fun p =>
      ((if x = p.2 then (1 : ℝ) else 0) - (if x = p.1 then 1 else 0)) • direction p.1 p.2).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    have hm := mem_of_mem_zip_tail hp
    have h1 : x ≠ p.1 := fun h => hx_not_l2 (h ▸ hm.1)
    have h2 : x ≠ p.2 := fun h => hx_not_l2 (h ▸ hm.2)
    simp [h1, h2]
  simp only [force, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    hzero1, hzero2, zero_add, add_zero]
  simp only [hax.symm, hxc, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
  rw [direction_swap c x, neg_neg]

private lemma force_generic_ne_zero {γ : List E} (hγ : IsRope γ) (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) {x : E} (hx : x ∈ γ) : force γ x ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hk0 : k = 0
  · subst hk0
    rw [force_generic_at_zero hgen hge2]
    exact direction_ne_zero (hγ 0 (by omega)).symm
  · by_cases hkl : k + 1 = γ.length
    · have hkeq : k = γ.length - 1 := by omega
      subst hkeq
      rw [force_generic_at_last hgen hge2]
      have hne_last : γ[γ.length - 2]'(by omega) ≠ γ[γ.length - 1]'(by omega) := by
        have h := hγ (γ.length - 2) (by omega)
        have e1 : γ.length - 2 + 1 = γ.length - 1 := by omega
        simpa only [e1] using h
      exact direction_ne_zero hne_last
    · rw [force_generic_at_interior hgen (by omega) (by omega)]
      intro h0
      have hneg : direction (γ[k - 1]'(by omega)) (γ[k]'hk) =
          -direction (γ[k + 1]'(by omega)) (γ[k]'hk) := eq_neg_of_add_eq_zero_left h0
      have hne1 : γ[k - 1]'(by omega) ≠ γ[k]'hk := by
        intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega
      have hne2 : γ[k + 1]'(by omega) ≠ γ[k]'hk := by
        intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega
      have hne12 : γ[k - 1]'(by omega) ≠ γ[k + 1]'(by omega) := by
        intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega
      exact hgen.2.1 (γ[k]'hk) (List.getElem_mem _) (γ[k - 1]'(by omega)) (List.getElem_mem _)
        (γ[k + 1]'(by omega)) (List.getElem_mem _) hne1.symm hne2.symm hne12
        (collinear_of_direction_eq_neg_to_base hne1 hne2 hneg)

private lemma edgeDeg_ge_two_of_interior_occ {γ' : List E} {k : ℕ}
    (hk0 : 0 < k) (hk1 : k + 1 < γ'.length) :
    2 ≤ edgeDeg γ' (γ'[k]'(by omega)) := by
  classical
  set a := γ'[k - 1]'(by omega)
  set y := γ'[k]'(by omega)
  set c := γ'[k + 1]'hk1
  set l1 := γ'.take (k - 1)
  set l2 := γ'.drop (k + 2)
  have hsplit : γ' = l1 ++ a :: y :: c :: l2 := by
    have h1 : γ'.take (k - 1) ++ γ'.drop (k - 1) = γ' := List.take_append_drop (k - 1) γ'
    have h2 : γ'.drop (k - 1) = a :: y :: c :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : k - 1 < γ'.length)]
      congr 1
      have e1 : k - 1 + 1 = k := by omega
      rw [e1, List.drop_eq_getElem_cons (by omega : k < γ'.length)]
      congr 1
      have e2 : k + 1 + 1 = k + 2 := by omega
      rw [List.drop_eq_getElem_cons hk1, e2]
    rw [← h2, h1]
  have hzip : γ'.zip γ'.tail =
      (l1 ++ [a]).zip (l1 ++ [a]).tail ++ (a, y) :: (y, c) :: (c :: l2).zip l2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (y :: c :: l2)]
    simp
  simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    or_true, true_or, ↓reduceIte]
  omega

private lemma deg_two_interior_force_decomp {γ' : List E} (hγ' : IsRope γ')
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < γ'.length)
    (hdeg2 : edgeDeg γ' (γ'[k]'(by omega)) = 2) :
    force γ' (γ'[k]'(by omega)) =
      direction (γ'[k - 1]'(by omega)) (γ'[k]'(by omega)) +
      direction (γ'[k + 1]'hk1) (γ'[k]'(by omega)) := by
  classical
  set a := γ'[k - 1]'(by omega)
  set y := γ'[k]'(by omega)
  set c := γ'[k + 1]'hk1
  set l1 := γ'.take (k - 1)
  set l2 := γ'.drop (k + 2)
  have hsplit : γ' = l1 ++ a :: y :: c :: l2 := by
    have h1 : γ'.take (k - 1) ++ γ'.drop (k - 1) = γ' := List.take_append_drop (k - 1) γ'
    have h2 : γ'.drop (k - 1) = a :: y :: c :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : k - 1 < γ'.length)]
      congr 1
      have e1 : k - 1 + 1 = k := by omega
      rw [e1, List.drop_eq_getElem_cons (by omega : k < γ'.length)]
      congr 1
      have e2 : k + 1 + 1 = k + 2 := by omega
      rw [List.drop_eq_getElem_cons hk1, e2]
    rw [← h2, h1]
  have hay : a ≠ y := by
    have h := hγ' (k - 1) (by omega)
    have e1 : k - 1 + 1 = k := by omega
    simpa only [e1] using h
  have hyc : y ≠ c := hγ' k hk1
  set es1 := (l1 ++ [a]).zip (l1 ++ [a]).tail
  set es2 := (c :: l2).zip l2
  have hzip : γ'.zip γ'.tail = es1 ++ (a, y) :: (y, c) :: es2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (y :: c :: l2)]
    simp [es1, es2]
  have hdeg_split : edgeDeg γ' y =
      2 + ((es1 ++ es2).map fun p => if y = p.1 ∨ y = p.2 then 1 else 0).sum := by
    simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      or_true, true_or, ↓reduceIte]
    omega
  have hrem0 : ((es1 ++ es2).map fun p => if y = p.1 ∨ y = p.2 then (1 : ℕ) else 0).sum = 0 := by
    omega
  have hforce_rem0 := list_zero_incident hrem0
  have hsplit_rem :
      (es1.map fun p =>
        ((if y = p.2 then (1 : ℝ) else 0) - (if y = p.1 then 1 else 0)) • direction p.1 p.2).sum +
      (es2.map fun p =>
        ((if y = p.2 then (1 : ℝ) else 0) - (if y = p.1 then 1 else 0)) • direction p.1 p.2).sum = 0 := by
    simpa only [List.map_append, List.sum_append] using hforce_rem0
  simp only [force, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  simp only [hay.symm, hyc, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
  rw [direction_swap c y, neg_neg]
  have hrearr :
      (es1.map fun p =>
        ((if y = p.2 then (1 : ℝ) else 0) - (if y = p.1 then 1 else 0)) • direction p.1 p.2).sum +
      (direction a y + (direction c y +
        (es2.map fun p =>
          ((if y = p.2 then (1 : ℝ) else 0) - (if y = p.1 then 1 else 0)) • direction p.1 p.2).sum)) =
      direction a y + direction c y +
      ((es1.map fun p =>
        ((if y = p.2 then (1 : ℝ) else 0) - (if y = p.1 then 1 else 0)) • direction p.1 p.2).sum +
      (es2.map fun p =>
        ((if y = p.2 then (1 : ℝ) else 0) - (if y = p.1 then 1 else 0)) • direction p.1 p.2).sum) := by
    module
  rw [hrearr, hsplit_rem, add_zero]

private lemma steiner_edgeDeg_ge_four {γ γ' : List E} (hγ' : IsRope γ') (hred : IsReduced γ')
    (hge2' : 2 ≤ γ'.length) (hforce : force γ = force γ')
    (hstart_in : γ'[0]'(by omega) ∈ γ) (hclosed : γ'[0]'(by omega) = γ'[γ'.length - 1]'(by omega))
    {y : E} (hy_mem : y ∈ γ') (hy_not : y ∉ γ) :
    4 ≤ edgeDeg γ' y ∧ edgeDeg γ' y % 2 = 0 := by
  have heven : edgeDeg γ' y % 2 = 0 := edgeDeg_even_of_closed hγ' (by omega) hclosed y
  obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hy_mem
  have hk0 : 0 < k := by
    by_contra h0
    have hkeq : k = 0 := by omega
    subst hkeq
    exact hy_not (hgk ▸ hstart_in)
  have hk1 : k + 1 < γ'.length := by
    by_contra hge
    have hkeq : k = γ'.length - 1 := by omega
    subst hkeq
    exact hy_not (hgk ▸ (hclosed ▸ hstart_in))
  have hge2 : 2 ≤ edgeDeg γ' y := hgk ▸ edgeDeg_ge_two_of_interior_occ hk0 hk1
  have hne2 : edgeDeg γ' y ≠ 2 := by
    intro hdeg2
    have hfd := deg_two_interior_force_decomp hγ' hk0 hk1 (hgk.symm ▸ hdeg2)
    have hf0 : force γ' (γ'[k]'hk) = 0 := by
      rw [hgk, ← hforce]
      exact force_eq_zero_of_not_mem hy_not
    rw [hf0] at hfd
    have hdir_eq : direction (γ'[k - 1]'(by omega)) (γ'[k]'hk) =
        direction (γ'[k]'hk) (γ'[k + 1]'hk1) := by
      have hneg := eq_neg_of_add_eq_zero_left hfd.symm
      rw [hneg, direction_swap, neg_neg]
    have hred_k := hred (k - 1) (by omega)
    have e1 : k - 1 + 1 = k := by omega
    have e2 : k - 1 + 2 = k + 1 := by omega
    simp only [e1, e2] at hred_k
    exact hred_k hdir_eq
  exact ⟨by omega, heven⟩

private lemma tail_deg_two_rigidity {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hge2' : 2 ≤ γ'.length)
    (hforce : force γ = force γ')
    (hstart : γ'[0]'(by omega) = γ[0]'(by omega))
    (hclosed : γ'[0]'(by omega) = γ'[γ'.length - 1]'(by omega))
    (hdeg2 : edgeDeg γ' (γ[γ.length - 1]'(by omega)) = 2) :
    ∃ (m : ℕ) (hm0 : 0 < m) (hm1 : m + 1 < γ'.length),
      γ'[m]'(by omega) = γ[γ.length - 1]'(by omega) ∧
      direction (γ'[m - 1]'(by omega)) (γ[γ.length - 1]'(by omega)) +
        direction (γ'[m + 1]'hm1) (γ[γ.length - 1]'(by omega)) =
        direction (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) ∧
      @inner ℝ E _ (direction (γ'[m - 1]'(by omega)) (γ[γ.length - 1]'(by omega)))
        (direction (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) = 1 / 2 ∧
      @inner ℝ E _ (direction (γ'[m + 1]'hm1) (γ[γ.length - 1]'(by omega)))
        (direction (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))) = 1 / 2 ∧
      @inner ℝ E _ (direction (γ'[m - 1]'(by omega)) (γ[γ.length - 1]'(by omega)))
        (direction (γ'[m + 1]'hm1) (γ[γ.length - 1]'(by omega))) = -(1 / 2) ∧
      (γ'[m - 1]'(by omega) ∉ γ ∨ γ'[m + 1]'hm1 ∉ γ) := by
  set e := γ[γ.length - 1]'(by omega)
  set e_prev := γ[γ.length - 2]'(by omega)
  have he_ne_0 : e ≠ γ[0]'(by omega) := by
    intro heq
    have hidx := hgen.1.getElem_inj_iff.mp heq
    omega
  have he_mem' : e ∈ γ' := by
    by_contra hnm
    have h0 := force_eq_zero_of_not_mem hnm
    rw [← hforce] at h0
    exact force_generic_ne_zero hγ hgen (by omega) (List.getElem_mem _) h0
  obtain ⟨m, hm, hgm⟩ := List.getElem_of_mem he_mem'
  have hm0 : 0 < m := by
    by_contra h0
    have hmeq : m = 0 := by omega
    subst hmeq
    exact he_ne_0 (hgm.symm.trans hstart)
  have hm1 : m + 1 < γ'.length := by
    by_contra hge
    have hmeq : m = γ'.length - 1 := by omega
    subst hmeq
    exact he_ne_0 (hgm.symm.trans (hclosed.symm.trans hstart))
  have hfd := deg_two_interior_force_decomp hγ' hm0 hm1 (hgm.symm ▸ hdeg2)
  rw [hgm] at hfd
  have hfg : force γ' e = direction e_prev e := by
    rw [← hforce]
    exact force_generic_at_last hgen (by omega)
  have hsum : direction (γ'[m - 1]'(by omega)) e + direction (γ'[m + 1]'hm1) e =
      direction e_prev e := hfd.symm.trans hfg
  set r1 := γ'[m - 1]'(by omega)
  set r2 := γ'[m + 1]'hm1
  have hr1e : r1 ≠ e := by
    rw [← hgm]
    have h := hγ' (m - 1) (by omega)
    have e1 : m - 1 + 1 = m := by omega
    simpa only [e1] using h
  have hr2e : r2 ≠ e := (hgm ▸ hγ' m hm1).symm
  have hep_ne : e_prev ≠ e := by
    have h := hγ (γ.length - 2) (by omega)
    have e1 : γ.length - 2 + 1 = γ.length - 1 := by omega
    simpa only [e1] using h
  set u1 := direction r1 e
  set u2 := direction r2 e
  set ul := direction e_prev e
  have hu1 : ‖u1‖ = 1 := direction_norm_eq_one hr1e
  have hu2 : ‖u2‖ = 1 := direction_norm_eq_one hr2e
  have hul : ‖ul‖ = 1 := direction_norm_eq_one hep_ne
  have hinn12 : @inner ℝ E _ u1 u2 = -(1 / 2) := by
    have hsq := norm_add_sq_real u1 u2
    rw [hsum, hul, hu1, hu2] at hsq
    linarith
  have hinn1l : @inner ℝ E _ u1 ul = 1 / 2 := by
    rw [← hsum, inner_add_right, real_inner_self_eq_norm_sq, hu1, hinn12]
    norm_num
  have hinn2l : @inner ℝ E _ u2 ul = 1 / 2 := by
    rw [← hsum, inner_add_right, real_inner_comm u1 u2, real_inner_self_eq_norm_sq, hu2, hinn12]
    norm_num
  have hsteiner : r1 ∉ γ ∨ r2 ∉ γ := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hr1_in, hr2_in⟩
    have hr12 : r1 ≠ r2 := by
      intro heq
      have : u1 = u2 := by simp [u1, u2, heq]
      rw [this, real_inner_self_eq_norm_sq, hu2] at hinn12
      norm_num at hinn12
    have hr1p : r1 ≠ e_prev := by
      intro heq
      have : u1 = ul := by simp [u1, ul, heq]
      rw [this, real_inner_self_eq_norm_sq, hul] at hinn1l
      norm_num at hinn1l
    have hr2p : r2 ≠ e_prev := by
      intro heq
      have : u2 = ul := by simp [u2, ul, heq]
      rw [this, real_inner_self_eq_norm_sq, hul] at hinn2l
      norm_num at hinn2l
    have hnc := hgen.2.2 e (List.getElem_mem _) r1 hr1_in r2 hr2_in e_prev (List.getElem_mem _)
      hr1e.symm hr2e.symm hep_ne.symm hr12 hr1p hr2p
    apply hnc
    apply coplanar_of_mem_span_two
    have hrel : e_prev - e =
        (‖e - e_prev‖ * ‖e - r1‖⁻¹) • (r1 - e) +
        (‖e - e_prev‖ * ‖e - r2‖⁻¹) • (r2 - e) := by
      have h1 : e - e_prev = ‖e - e_prev‖ • ul := (smul_direction hep_ne).symm
      have hsub : e_prev - e = -(e - e_prev) := by abel
      have hu1_eq : u1 = -(‖e - r1‖⁻¹ • (r1 - e)) := by
        simp only [u1, direction, ← neg_sub r1 e, smul_neg]
      have hu2_eq : u2 = -(‖e - r2‖⁻¹ • (r2 - e)) := by
        simp only [u2, direction, ← neg_sub r2 e, smul_neg]
      calc e_prev - e
          = -(e - e_prev) := hsub
        _ = -(‖e - e_prev‖ • ul) := congrArg Neg.neg h1
        _ = -(‖e - e_prev‖ • (u1 + u2)) := by rw [← hsum]
        _ = -(‖e - e_prev‖ • (-(‖e - r1‖⁻¹ • (r1 - e)) + -(‖e - r2‖⁻¹ • (r2 - e)))) := by
              rw [hu1_eq, hu2_eq]
        _ = (‖e - e_prev‖ * ‖e - r1‖⁻¹) • (r1 - e) + (‖e - e_prev‖ * ‖e - r2‖⁻¹) • (r2 - e) := by
              simp only [smul_add, smul_neg, smul_smul, neg_add, neg_neg]
    rw [hrel]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ⟨m, hm0, hm1, hgm, hsum, hinn1l, hinn2l, hinn12, hsteiner⟩

private lemma hairpin_unit_angles {w up uq u1 : E}
    (hw : ‖w‖ = 1) (hup : ‖up‖ = 1) (huq : ‖uq‖ = 1) (hu1 : ‖u1‖ = 1)
    (heq : (2 : ℝ) • w + up + uq = u1) (hw_ne_u1 : w ≠ u1) :
    2 * @inner ℝ E _ u1 w + @inner ℝ E _ up uq = 3 / 2 ∧
    @inner ℝ E _ w up < 0 ∧
    @inner ℝ E _ w uq < 0 ∧
    @inner ℝ E _ u1 up + @inner ℝ E _ u1 uq ≤ 1 / 2 ∧
    up ≠ w ∧ uq ≠ w := by
  have hsub : up + uq = u1 - (2 : ℝ) • w := by rw [← heq]; abel
  have hsq1 : ‖up + uq‖ ^ 2 = 2 + 2 * @inner ℝ E _ up uq := by
    have h := norm_add_sq_real up uq
    rw [hup, huq] at h
    linarith
  have hsq2 : ‖u1 - (2 : ℝ) • w‖ ^ 2 = 5 - 4 * @inner ℝ E _ u1 w := by
    have h := norm_sub_sq_real u1 ((2 : ℝ) • w)
    have h2 : ‖(2 : ℝ) • w‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hw, mul_one]
    rw [hu1, h2, inner_smul_right] at h
    linarith
  have hid : 2 * @inner ℝ E _ u1 w + @inner ℝ E _ up uq = 3 / 2 := by
    have : ‖up + uq‖ ^ 2 = ‖u1 - (2 : ℝ) • w‖ ^ 2 := by rw [hsub]
    linarith
  have hcos_lt : @inner ℝ E _ u1 w < 1 := by
    have hle : @inner ℝ E _ u1 w ≤ 1 := by
      have hcs := real_inner_le_norm u1 w
      rw [hu1, hw, mul_one] at hcs
      exact hcs
    rcases lt_or_eq_of_le hle with hlt | heq1
    · exact hlt
    · exfalso
      have hsq : ‖u1 - w‖ ^ 2 = 0 := by
        have h := norm_sub_sq_real u1 w
        rw [hu1, hw, heq1] at h
        linarith
      exact hw_ne_u1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  have hw_dot : 2 + @inner ℝ E _ w up + @inner ℝ E _ w uq = @inner ℝ E _ u1 w := by
    have hd := congrArg (fun v => @inner ℝ E _ w v) heq
    rw [inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw,
      real_inner_comm u1 w] at hd
    linarith
  have hge_p : -1 ≤ @inner ℝ E _ w up := by
    have h := abs_real_inner_le_norm w up
    rw [hw, hup, mul_one] at h
    linarith [(abs_le.mp h).1]
  have hge_q : -1 ≤ @inner ℝ E _ w uq := by
    have h := abs_real_inner_le_norm w uq
    rw [hw, huq, mul_one] at h
    linarith [(abs_le.mp h).1]
  have hwp_neg : @inner ℝ E _ w up < 0 := by linarith
  have hwq_neg : @inner ℝ E _ w uq < 0 := by linarith
  have hu1_dot : 2 * @inner ℝ E _ u1 w + @inner ℝ E _ u1 up + @inner ℝ E _ u1 uq = 1 := by
    have hd := congrArg (fun v => @inner ℝ E _ u1 v) heq
    rw [inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1] at hd
    linarith
  have hpq_le : @inner ℝ E _ up uq ≤ 1 := by
    have h := real_inner_le_norm up uq
    rw [hup, huq, mul_one] at h
    exact h
  have hsum_le : @inner ℝ E _ u1 up + @inner ℝ E _ u1 uq ≤ 1 / 2 := by linarith
  have hup_ne : up ≠ w := by
    intro h
    rw [h, real_inner_self_eq_norm_sq, hw] at hwp_neg
    norm_num at hwp_neg
  have huq_ne : uq ≠ w := by
    intro h
    rw [h, real_inner_self_eq_norm_sq, hw] at hwq_neg
    norm_num at hwq_neg
  exact ⟨hid, hwp_neg, hwq_neg, hsum_le, hup_ne, huq_ne⟩

private lemma sum_inner_linear_force (l : List E) (hl : IsRope l) (T : E →ₗ[ℝ] E)
    (S : Finset E) (hS : ∀ x ∈ l, x ∈ S) :
    ∑ z ∈ S, @inner ℝ E _ (T z) (force l z) =
      ((l.zip l.tail).map fun p => @inner ℝ E _ (T (p.2 - p.1)) (direction p.1 p.2)).sum := by
  classical
  induction l with
  | nil =>
    simp [force_nil]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [force_singleton]
    | cons b tl =>
      have htl_rope : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
      have hS_tl : ∀ x ∈ b :: tl, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
      have hih := ih htl_rope hS_tl
      have haS : a ∈ S := hS a (by simp)
      have hbS : b ∈ S := hS b (by simp)
      have hstep : ∑ z ∈ S, @inner ℝ E _ (T z) (force (a :: b :: tl) z) =
          (∑ z ∈ S, @inner ℝ E _ (T z)
            (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b)) +
          ∑ z ∈ S, @inner ℝ E _ (T z) (force (b :: tl) z) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [force_cons_cons, inner_add_right]
      have hpair : ∑ z ∈ S, @inner ℝ E _ (T z)
            (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b) =
          @inner ℝ E _ (T (b - a)) (direction a b) := by
        have hsplit : ∀ z ∈ S,
            @inner ℝ E _ (T z)
              (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b) =
            (if z = b then @inner ℝ E _ (T z) (direction a b) else 0) -
            (if z = a then @inner ℝ E _ (T z) (direction a b) else 0) := by
          intro z _
          rw [inner_smul_right]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', haS, hbS, ↓reduceIte, map_sub, inner_sub_left]
      rw [hstep, hpair, hih]
      simp

private lemma totalLength_eq_of_force_eq {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hforce : force γ = force γ') :
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum := by
  classical
  set S : Finset E := γ.toFinset ∪ γ'.toFinset
  have h1 := sum_inner_linear_force γ hγ (LinearMap.id (R := ℝ) (M := E)) S
    (fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
  have h2 := sum_inner_linear_force γ' hγ' (LinearMap.id (R := ℝ) (M := E)) S
    (fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
  have hnorm_id : ∀ (l : List E), IsRope l →
      ((l.zip l.tail).map fun p =>
        @inner ℝ E _ ((LinearMap.id (R := ℝ) (M := E)) (p.2 - p.1)) (direction p.1 p.2)).sum =
      ((l.zip l.tail).map fun p => ‖p.2 - p.1‖).sum := by
    intro l hl
    congr 1
    apply List.map_congr_left
    intro p hp
    have hne := ne_of_mem_zip_tail hl hp
    simp only [LinearMap.id_apply]
    conv_lhs => arg 2; rw [← smul_direction hne]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      direction_norm_eq_one hne]
    ring
  rw [hnorm_id γ hγ] at h1
  rw [hnorm_id γ' hγ'] at h2
  rw [← h2, ← h1, hforce]

open Classical in
/-- Case 1: No Steiner vertices (every vertex of `γ'` belongs to `γ`). -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (j : ℕ) (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ γ) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
        (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1])) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = γ'[i + 1] → γ'[γ'.length - 1]'(by omega) = γ'[i + 1] →
      (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction (γ'[1]'(by omega)) γ'[i + 1] +
        direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1] →
      @inner ℝ E _ (direction γ'[i] γ'[i + 1]) (direction (γ'[1]'(by omega)) γ'[i + 1]) < 0 →
      @inner ℝ E _ (direction γ'[i] γ'[i + 1]) (direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1]) < 0 →
      direction (γ'[1]'(by omega)) γ'[i + 1] ≠ direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] →
      4 ≤ ((γ'.zip γ'.tail).map fun p =>
        if γ[γ.length - 1]'(by omega) = p.1 ∨ γ[γ.length - 1]'(by omega) = p.2 then 1 else 0).sum →
      (direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2] → γ'[i + 2] = γ'[i]) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- Case 2: Steiner vertices exist and tail endpoint `γ[γ.length - 1]` has degree 2 in `γ'`. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (j : ℕ) (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    (∀ y ∈ γ', y ∉ γ →
      4 ≤ ((γ'.zip γ'.tail).map fun p => if y = p.1 ∨ y = p.2 then 1 else 0).sum) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = γ'[i + 1] → γ'[γ'.length - 1]'(by omega) = γ'[i + 1] →
      (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction (γ'[1]'(by omega)) γ'[i + 1] +
        direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p =>
        if γ[γ.length - 1]'(by omega) = p.1 ∨ γ[γ.length - 1]'(by omega) = p.2 then 1 else 0).sum = 2 →
      (∃ (m : ℕ) (hm0 : 0 < m) (hm1 : m + 1 < γ'.length),
        γ'[m]'(by omega) = γ[γ.length - 1]'(by omega) ∧
        direction (γ'[m - 1]'(by omega)) (γ[γ.length - 1]'(by omega)) +
          direction (γ'[m + 1]'hm1) (γ[γ.length - 1]'(by omega)) =
          direction (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) ∧
        (γ'[m - 1]'(by omega) ∉ γ ∨ γ'[m + 1]'hm1 ∉ γ)) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- Case 3: Steiner vertices exist and tail endpoint `γ[γ.length - 1]` has even degree at least 4 in `γ'`. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (j : ℕ) (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    (∃ y ∈ γ', y ∉ γ) →
    (∀ y ∈ γ', y ∉ γ →
      4 ≤ ((γ'.zip γ'.tail).map fun p => if y = p.1 ∨ y = p.2 then 1 else 0).sum ∧
      ((γ'.zip γ'.tail).map fun p => if y = p.1 ∨ y = p.2 then 1 else 0).sum % 2 = 0) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
        (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1])) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = γ'[i + 1] → γ'[γ'.length - 1]'(by omega) = γ'[i + 1] →
      (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction (γ'[1]'(by omega)) γ'[i + 1] +
        direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1] →
      (direction (γ'[1]'(by omega)) γ'[i + 1] = direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] →
        γ'[i] ∉ γ ∨ γ'[1]'(by omega) ∉ γ) →
      4 ≤ ((γ'.zip γ'.tail).map fun p =>
        if γ[γ.length - 1]'(by omega) = p.1 ∨ γ[γ.length - 1]'(by omega) = p.2 then 1 else 0).sum →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 γ γ' hγ hγ' hgen hred hge6 hforce hch i hi hb hdeg4
    hnot_head hnot_tail hext hhalf hcos hi_ge1 hi_lt hstart hend h4eq hdhp hlast_ge2 hlast_mod hh
  have hclosed : γ'[0]'(by omega) = γ'[γ'.length - 1]'(by omega) := hstart.trans hend.symm
  have hstart_in : γ'[0]'(by omega) ∈ γ := by
    rw [hstart, ← hb]
    exact List.getElem_mem _
  have hall_steiner : ∀ y ∈ γ', y ∉ γ → 4 ≤ edgeDeg γ' y ∧ edgeDeg γ' y % 2 = 0 :=
    fun y hy hnot => steiner_edgeDeg_ge_four hγ' hred (by omega) hforce hstart_in hclosed hy hnot
  have hlen := totalLength_eq_of_force_eq hγ hγ' hforce
  have hw_ne_u1 : direction γ'[i] γ'[i + 1] ≠ direction (γ[1]'(by omega)) γ'[i + 1] := by
    intro heq
    rcases hext with ⟨L, hL⟩
    have h2L := hhalf L hL
    rw [heq] at h2L
    have h1b : γ[1]'(by omega) ≠ γ'[i + 1] := hb ▸ (hγ 0 (by omega)).symm
    have hL1 : L (γ[1]'(by omega)) < L γ'[i + 1] := hL _ (List.getElem_mem _) h1b
    have hpos1 : (0 : ℝ) < ‖γ'[i + 1] - γ[1]'(by omega)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h1b.symm))
    have hLu1 : 0 < L (direction (γ[1]'(by omega)) γ'[i + 1]) := by
      simp only [direction, map_smul, map_sub, smul_eq_mul]
      nlinarith
    linarith
  have hne01 : γ'[1]'(by omega) ≠ γ'[i + 1] := (hstart ▸ hγ' 0 (by omega)).symm
  have hne_last : γ'[γ'.length - 2]'(by omega) ≠ γ'[i + 1] := by
    have h := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h
    exact h
  have h1b : γ[1]'(by omega) ≠ γ'[i + 1] := hb ▸ (hγ 0 (by omega)).symm
  obtain ⟨_, hwp_neg, hwq_neg, _, hup_ne_w, huq_ne_w⟩ :=
    hairpin_unit_angles (direction_norm_eq_one (hγ' i (by omega)))
      (direction_norm_eq_one hne01) (direction_norm_eq_one hne_last)
      (direction_norm_eq_one h1b) h4eq hw_ne_u1
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt
    have hi1 : i = 1 := by omega
    apply hup_ne_w
    simp [hi1]
  have hi_lt4 : i + 4 < γ'.length := by
    by_contra hge
    have hi3 : γ'.length - 2 = i + 2 := by omega
    apply huq_ne_w
    have heq_idx : γ'[γ'.length - 2]'(by omega) = γ'[i + 2]'hi := by simp [hi3]
    rw [heq_idx, direction_swap, ← hh]
  have hlast_ge2' : 2 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)) := hlast_ge2
  have hlast_mod' : edgeDeg γ' (γ[γ.length - 1]'(by omega)) % 2 = 0 := hlast_mod
  by_cases hnosteiner : ∀ x ∈ γ', x ∈ γ
  · have hpq_ne : direction (γ'[1]'(by omega)) γ'[i + 1] ≠
        direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] := by
      intro heq
      rcases hdhp heq with ha_not | hp_not
      · exact ha_not (hnosteiner _ (List.getElem_mem _))
      · exact hp_not (hnosteiner _ (List.getElem_mem _))
    have hlast_ne2 : edgeDeg γ' (γ[γ.length - 1]'(by omega)) ≠ 2 := by
      intro hdeg2
      obtain ⟨m, hm0, hm1, _, _, _, _, _, hst⟩ :=
        tail_deg_two_rigidity hγ hγ' hgen hge6 (by omega) hforce (hstart.trans hb.symm) hclosed hdeg2
      rcases hst with h1n | h2n
      · exact h1n (hnosteiner _ (List.getElem_mem _))
      · exact h2n (hnosteiner _ (List.getElem_mem _))
    have hlast_ge4 : 4 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)) := by omega
    have hdoubled : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2] →
        γ'[i + 2] = γ'[i] := by
      intro hh'
      by_contra hne
      have hab : γ'[i] ≠ γ'[i + 1] := hγ' i (by omega)
      have hcb : γ'[i + 2] ≠ γ'[i + 1] := (hγ' (i + 1) hi).symm
      have hdir_eq : direction γ'[i] γ'[i + 1] = direction γ'[i + 2] γ'[i + 1] := by
        rw [hh', direction_swap, neg_neg]
      exact hgen.2.1 γ'[i + 1] (hnosteiner _ (List.getElem_mem _))
        γ'[i] (hnosteiner _ (List.getElem_mem _))
        γ'[i + 2] (hnosteiner _ (List.getElem_mem _))
        hab.symm hcb.symm (Ne.symm hne)
        (collinear_of_direction_eq_to_base hab hcb hdir_eq)
    exact h1 γ γ' hγ hγ' hgen hred hge6 hforce hnosteiner hlen i hi hb hdeg4
      hext hhalf hi_ge2 hi_lt4 hstart hend h4eq hwp_neg hwq_neg hpq_ne hlast_ge4 hdoubled hh
  · push Not at hnosteiner
    by_cases hlast_eq2 : edgeDeg γ' (γ[γ.length - 1]'(by omega)) = 2
    · obtain ⟨m, hm0, hm1, hgm, hsum, _, _, _, hst⟩ :=
        tail_deg_two_rigidity hγ hγ' hgen hge6 (by omega) hforce
          (hstart.trans hb.symm) hclosed hlast_eq2
      exact h2 γ γ' hγ hγ' hgen hred hge6 hforce hch (fun y hy hnot => (hall_steiner y hy hnot).1)
        hlen i hi hb hdeg4 hext hi_ge2 hi_lt4 hstart hend h4eq hlast_eq2
        ⟨m, hm0, hm1, hgm, hsum, hst⟩ hh
    · have hlast_ge4 : 4 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)) := by omega
      exact h3 γ γ' hγ hγ' hgen hred hge6 hforce hch hnosteiner hall_steiner hlen
        i hi hb hdeg4 hext hhalf hi_ge2 hi_lt4 hstart hend h4eq hdhp hlast_ge4 hh

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1
