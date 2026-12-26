import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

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
  | nil => simp [force_cons_cons, force_singleton]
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

private lemma edgeDeg_ge_two_of_mem_closed {γ' : List E} (hγ' : IsRope γ') (hge2' : 2 ≤ γ'.length)
    (hclosed : γ'[0]'(by omega) = γ'[γ'.length - 1]'(by omega)) {x : E} (hx : x ∈ γ') :
    2 ≤ edgeDeg γ' x ∧ edgeDeg γ' x % 2 = 0 := by
  have heven := edgeDeg_even_of_closed hγ' (by omega) hclosed x
  have hpos : 0 < edgeDeg γ' x := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hk0 : k + 1 < γ'.length
    · have hp : (γ'[k]'hk, γ'[k + 1]'hk0) ∈ γ'.zip γ'.tail := by
        rw [List.mem_iff_getElem]
        refine ⟨k, by simp; omega, ?_⟩
        simp [List.getElem_zip, List.getElem_tail]
      have h1 : (1 : ℕ) ∈ (γ'.zip γ'.tail).map (fun p => if γ'[k]'hk = p.1 ∨ γ'[k]'hk = p.2 then 1 else 0) :=
        List.mem_map.mpr ⟨(γ'[k]'hk, γ'[k + 1]'hk0), hp, by simp⟩
      have hle := List.le_sum_of_mem h1
      change 1 ≤ edgeDeg γ' (γ'[k]'hk) at hle
      omega
    · have hk_last : k = γ'.length - 1 := by omega
      have hkp : 0 < k := by omega
      have hp : (γ'[k - 1]'(by omega), γ'[k]'hk) ∈ γ'.zip γ'.tail := by
        rw [List.mem_iff_getElem]
        refine ⟨k - 1, by simp; omega, ?_⟩
        have e1 : k - 1 + 1 = k := by omega
        simp [List.getElem_zip, List.getElem_tail, e1]
      have h1 : (1 : ℕ) ∈ (γ'.zip γ'.tail).map (fun p => if γ'[k]'hk = p.1 ∨ γ'[k]'hk = p.2 then 1 else 0) :=
        List.mem_map.mpr ⟨(γ'[k - 1]'(by omega), γ'[k]'hk), hp, by simp⟩
      have hle := List.le_sum_of_mem h1
      change 1 ≤ edgeDeg γ' (γ'[k]'hk) at hle
      omega
  exact ⟨by omega, heven⟩

private lemma hairpin_target_deg_ge_four {γ' : List E} {i : ℕ}
    (hi2 : 2 ≤ i) (hi4 : i + 4 < γ'.length) (hdup : γ'[i + 2]'(by omega) = γ'[i]'(by omega)) :
    4 ≤ edgeDeg γ' (γ'[i]'(by omega)) := by
  classical
  set r := γ'[i - 1]'(by omega)
  set a := γ'[i]'(by omega)
  set b := γ'[i + 1]'(by omega)
  set s := γ'[i + 3]'(by omega)
  set l1 := γ'.take (i - 1)
  set l2 := γ'.drop (i + 4)
  have hsplit : γ' = l1 ++ r :: a :: b :: a :: s :: l2 := by
    have h1 : γ'.take (i - 1) ++ γ'.drop (i - 1) = γ' := List.take_append_drop (i - 1) γ'
    have h2 : γ'.drop (i - 1) = r :: a :: b :: a :: s :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : i - 1 < γ'.length)]
      congr 1
      have e1 : i - 1 + 1 = i := by omega
      rw [e1, List.drop_eq_getElem_cons (by omega : i < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 2 < γ'.length), hdup]
      congr 1
      have e3 : i + 2 + 1 = i + 3 := by omega
      have e4 : i + 3 + 1 = i + 4 := by omega
      rw [e3, List.drop_eq_getElem_cons (by omega : i + 3 < γ'.length), e4]
    rw [← h2, h1]
  have hzip : γ'.zip γ'.tail =
      (l1 ++ [r]).zip (l1 ++ [r]).tail ++ (r, a) :: (a, b) :: (b, a) :: (a, s) :: (s :: l2).zip l2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 r (a :: b :: a :: s :: l2)]
    simp
  simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    or_true, true_or, ↓reduceIte]
  omega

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

private lemma edgeDeg_eq_sum_edgeCount {l : List E} (hl : IsRope l) {S : Finset E}
    (hS : ∀ x ∈ l, x ∈ S) {v : E} (hv : v ∈ S) :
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
    (hS : ∀ x ∈ l, x ∈ S) {v : E} (hv : v ∈ S) :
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

private lemma linear_le_of_mem_convexHull {S : Set E} {L : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hS : ∀ y ∈ S, L y ≤ c) {x : E} (hx : x ∈ convexHull ℝ S) : L x ≤ c := by
  have hconv : Convex ℝ {y : E | L y ≤ c} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * L u ≤ a * c := mul_le_mul_of_nonneg_left hu ha
    have h2 : b * L v ≤ b * c := mul_le_mul_of_nonneg_left hv hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  exact convexHull_min hS hconv hx

private lemma linear_lt_of_mem_convexHull_lt {S : Set E} {L : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hS : ∀ y ∈ S, L y < c) {x : E} (hx : x ∈ convexHull ℝ S) : L x < c := by
  have hconv : Convex ℝ {y : E | L y < c} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 : a * L u < a * c := mul_lt_mul_of_pos_left hu hapos
      have h2 : b * L v ≤ b * c := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  exact convexHull_min hS hconv hx

private lemma exists_strict_max_on_finset {A : Finset E} (hAne : A.Nonempty)
    (L : E →ₗ[ℝ] ℝ) :
    ∃ v ∈ A, (∀ y ∈ A, L y ≤ L v) ∧ ∃ L' : E →ₗ[ℝ] ℝ, ∀ y ∈ A, y ≠ v → L' y < L' v := by
  classical
  obtain ⟨m, hmA, hm_max⟩ := A.exists_max_image L hAne
  set M := L m
  set F := A.filter (fun y => L y = M)
  have hFne : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hmA, rfl⟩⟩
  obtain ⟨v, hvF, hv_max⟩ := F.exists_max_image (fun y => ‖y‖ ^ 2) hFne
  have hvA : v ∈ A := (Finset.mem_filter.mp hvF).1
  have hLv : L v = M := (Finset.mem_filter.mp hvF).2
  have hv_Lmax : ∀ y ∈ A, L y ≤ L v := fun y hy => by rw [hLv]; exact hm_max y hy
  set B := A.filter (fun y => L y < M)
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ B, ε * (@inner ℝ E _ v y - @inner ℝ E _ v v) < M - L y := by
    by_cases hB : B.Nonempty
    · obtain ⟨y0, hy0B, hy0_min⟩ := B.exists_min_image (fun y => M - L y) hB
      have hgap_pos : 0 < M - L y0 := by
        have := (Finset.mem_filter.mp hy0B).2; linarith
      obtain ⟨y1, _, hy1_max⟩ := B.exists_max_image (fun y => |@inner ℝ E _ v y - @inner ℝ E _ v v|) hB
      set K := |@inner ℝ E _ v y1 - @inner ℝ E _ v v| + 1
      have hK_pos : 0 < K := by positivity
      refine ⟨(M - L y0) / (2 * K), by positivity, ?_⟩
      intro y hy
      have hgap : M - L y0 ≤ M - L y := hy0_min y hy
      have hval : @inner ℝ E _ v y - @inner ℝ E _ v v ≤ K := by
        have h1 : @inner ℝ E _ v y - @inner ℝ E _ v v ≤ |@inner ℝ E _ v y - @inner ℝ E _ v v| :=
          le_abs_self _
        have h2 := hy1_max y hy
        linarith
      have hmul : (M - L y0) / (2 * K) * (@inner ℝ E _ v y - @inner ℝ E _ v v) ≤
          (M - L y0) / (2 * K) * K :=
        mul_le_mul_of_nonneg_left hval (by positivity)
      have hsimp : (M - L y0) / (2 * K) * K = (M - L y0) / 2 := by
        field_simp [ne_of_gt hK_pos]
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro y hy
      exact absurd ⟨y, hy⟩ hB
  rcases hε with ⟨ε, hε_pos, hε_bd⟩
  let L' : E →ₗ[ℝ] ℝ := L + ε • (innerSL ℝ v).toLinearMap
  refine ⟨v, hvA, hv_Lmax, L', ?_⟩
  intro y hyA hyv
  have hLy_le : L y ≤ M := hm_max y hyA
  simp only [L', LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul]
  rcases lt_or_eq_of_le hLy_le with hlt | heq
  · have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hyA, hlt⟩
    have hbd := hε_bd y hyB
    rw [hLv]
    linarith
  · have hyF : y ∈ F := Finset.mem_filter.mpr ⟨hyA, heq⟩
    have hny_le : ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := hv_max y hyF
    have hsub_pos : 0 < ‖v - y‖ ^ 2 := by
      have hne : v - y ≠ 0 := sub_ne_zero.mpr hyv.symm
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hexp : ‖v - y‖ ^ 2 = ‖v‖ ^ 2 - 2 * @inner ℝ E _ v y + ‖y‖ ^ 2 := norm_sub_sq_real v y
    have hinn_lt : @inner ℝ E _ v y < @inner ℝ E _ v v := by
      rw [real_inner_self_eq_norm_sq]
      linarith
    rw [heq, hLv]
    nlinarith

private lemma active_mem_convexHull_dropped {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hforce : force γ = force γ') (hsub : ∀ x ∈ γ', x ∈ γ) :
    ∀ v ∈ γ, (∃ u ∈ γ, u ≠ v ∧ edgeCount γ' u v ≠ edgeCount γ u v) →
      v ∈ convexHull ℝ (droppedVerts γ γ') := by
  classical
  set S : Finset E := γ.toFinset
  set A : Finset E := S.filter (fun v => ∃ u ∈ S.erase v, edgeCount γ' u v ≠ edgeCount γ u v)
  obtain ⟨U, hU_eq, _⟩ := droppedVerts_eq_finset γ γ'
  have hactive_in : ∀ v ∈ A, v ∈ convexHull ℝ (U : Set E) := by
    intro x hxA
    by_contra hnot
    have hconv : Convex ℝ (convexHull ℝ (U : Set E)) := convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (U : Set E)) :=
      Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet U)
    obtain ⟨f, cut, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
    obtain ⟨v, hvA, hv_max, L', hL'_strict⟩ := exists_strict_max_on_finset ⟨x, hxA⟩ f.toLinearMap
    have hfv_gt_U : ∀ u ∈ U, f.toLinearMap u < f.toLinearMap v := by
      intro u hu
      have hu_hull : u ∈ convexHull ℝ (U : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hu)
      have h1 : f u < cut := hlt u hu_hull
      have h2 : cut < f x := hgt
      have h3 : f.toLinearMap x ≤ f.toLinearMap v := hv_max x hxA
      change f u < f v
      change f x ≤ f v at h3
      linarith
    have hv_not_U : v ∉ U := by
      intro hvU
      exact lt_irrefl _ (hfv_gt_U v hvU)
    have hvS : v ∈ S := (Finset.mem_filter.mp hvA).1
    have hdiff_zero : ∑ u ∈ S.erase v,
        ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) • direction u v = 0 := by
      have h1 := force_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) hvS
      have h2 := force_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) hvS
      have hfeq : force γ' v - force γ v = 0 := by rw [hforce, sub_self]
      rw [h2, h1, ← Finset.sum_sub_distrib] at hfeq
      simpa only [sub_smul] using hfeq
    have hL'_sum : ∑ u ∈ S.erase v,
        ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * L' (direction u v) = 0 := by
      have h0 := congrArg L' hdiff_zero
      rw [map_sum, map_zero] at h0
      simpa only [map_smul, smul_eq_mul] using h0
    have hnonneg : ∀ u ∈ S.erase v,
        0 ≤ ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * L' (direction u v) := by
      intro u hu
      have huS : u ∈ S := (Finset.mem_erase.mp hu).2
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      by_cases hdiff : edgeCount γ' u v = edgeCount γ u v
      · simp [hdiff]
      · have huA : u ∈ A := by
          refine Finset.mem_filter.mpr ⟨huS, v, Finset.mem_erase.mpr ⟨huv.symm, hvS⟩, ?_⟩
          rw [edgeCount_symm γ' v u, edgeCount_symm γ v u]
          exact hdiff
        have hLu_lt : L' u < L' v := hL'_strict u huA huv
        have hLdir_pos : 0 < L' (direction u v) := by
          simp only [direction, map_smul, map_sub, smul_eq_mul]
          have hinv : (0 : ℝ) < ‖v - u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
          nlinarith
        have hc_ge : (0 : ℝ) ≤ (edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ) := by
          have hle1 : edgeCount γ u v ≤ 1 := edgeCount_le_one_of_nodup hgen.1 u v
          by_cases hg0 : edgeCount γ u v = 0
          · rw [hg0]; simp
          · have hg1 : edgeCount γ u v = 1 := by omega
            have hgp : 0 < edgeCount γ u v := by omega
            have hzip := (edgeCount_pos_iff_mem_zip (l := γ) u v).mp hgp
            have hne0 : edgeCount γ' u v ≠ 0 := by
              intro h0'
              apply hv_not_U
              have hv_in : v ∈ droppedVerts γ γ' := by
                rcases hzip with hp | hp
                · exact ⟨(u, v), hp, h0', Or.inr rfl⟩
                · exact ⟨(v, u), hp, by rw [edgeCount_symm]; exact h0', Or.inl rfl⟩
              rw [← hU_eq] at hv_in
              exact Finset.mem_coe.mp hv_in
            have hge1 : 1 ≤ edgeCount γ' u v := by omega
            have hge1r : (1 : ℝ) ≤ (edgeCount γ' u v : ℝ) := by exact_mod_cast hge1
            rw [hg1, Nat.cast_one]; linarith
        exact mul_nonneg hc_ge (le_of_lt hLdir_pos)
    obtain ⟨u0, hu0, hdiff0⟩ := (Finset.mem_filter.mp hvA).2
    have hu0S : u0 ∈ S := (Finset.mem_erase.mp hu0).2
    have hu0v : u0 ≠ v := (Finset.mem_erase.mp hu0).1
    have hu0A : u0 ∈ A := by
      refine Finset.mem_filter.mpr ⟨hu0S, v, Finset.mem_erase.mpr ⟨hu0v.symm, hvS⟩, ?_⟩
      rw [edgeCount_symm γ' v u0, edgeCount_symm γ v u0]
      exact hdiff0
    have hLdir0_pos : 0 < L' (direction u0 v) := by
      have hLu_lt : L' u0 < L' v := hL'_strict u0 hu0A hu0v
      simp only [direction, map_smul, map_sub, smul_eq_mul]
      have hinv : (0 : ℝ) < ‖v - u0‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hu0v.symm))
      nlinarith
    have hc0_pos : (0 : ℝ) < (edgeCount γ' u0 v : ℝ) - (edgeCount γ u0 v : ℝ) := by
      have hle1 : edgeCount γ u0 v ≤ 1 := edgeCount_le_one_of_nodup hgen.1 u0 v
      by_cases hg0 : edgeCount γ u0 v = 0
      · have hne0 : edgeCount γ' u0 v ≠ 0 := by omega
        have hpos : (0 : ℝ) < (edgeCount γ' u0 v : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne0)
        rw [hg0, Nat.cast_zero, sub_zero]; exact hpos
      · have hg1 : edgeCount γ u0 v = 1 := by omega
        have hzip := (edgeCount_pos_iff_mem_zip (l := γ) u0 v).mp (by omega)
        have hne0 : edgeCount γ' u0 v ≠ 0 := by
          intro h0'
          apply hv_not_U
          have hv_in : v ∈ droppedVerts γ γ' := by
            rcases hzip with hp | hp
            · exact ⟨(u0, v), hp, h0', Or.inr rfl⟩
            · exact ⟨(v, u0), hp, by rw [edgeCount_symm]; exact h0', Or.inl rfl⟩
          rw [← hU_eq] at hv_in
          exact Finset.mem_coe.mp hv_in
        have hge2 : 2 ≤ edgeCount γ' u0 v := by omega
        have hge2r : (2 : ℝ) ≤ (edgeCount γ' u0 v : ℝ) := by exact_mod_cast hge2
        rw [hg1, Nat.cast_one]; linarith
    have hterm0_pos : 0 < ((edgeCount γ' u0 v : ℝ) - (edgeCount γ u0 v : ℝ)) * L' (direction u0 v) :=
      mul_pos hc0_pos hLdir0_pos
    have hsum_pos : 0 < ∑ u ∈ S.erase v,
        ((edgeCount γ' u v : ℝ) - (edgeCount γ u v : ℝ)) * L' (direction u v) :=
      Finset.sum_pos' hnonneg ⟨u0, hu0, hterm0_pos⟩
    linarith
  intro v hv ⟨u, hu, huv, hdiff⟩
  have hvA : v ∈ A :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, u,
      Finset.mem_erase.mpr ⟨huv, List.mem_toFinset.mpr hu⟩, hdiff⟩
  rw [← hU_eq]
  exact hactive_in v hvA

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

private lemma exists_edge_functional_of_card_le_four {b x1 : E} {U : Finset E}
    (hb : b ∈ U) (hx1 : x1 ∈ U) (hbx : b ≠ x1) (hcard : U.card ≤ 4)
    (hnc : ∀ u ∈ U, ∀ v ∈ U, u ≠ b → u ≠ x1 → v ≠ b → v ≠ x1 → u ≠ v →
      ¬ Coplanar ℝ ({b, x1, u, v} : Set E))
    (hcol : ∀ u ∈ U, u ≠ b → u ≠ x1 → ¬ Collinear ℝ ({b, x1, u} : Set E)) :
    ∃ L : E →ₗ[ℝ] ℝ, L x1 = L b ∧ ∀ u ∈ U, u ≠ b → u ≠ x1 → L u < L b := by
  classical
  set R := (U.erase b).erase x1
  have hRcard : R.card ≤ 2 := by
    have h1 : (U.erase b).card = U.card - 1 := Finset.card_erase_of_mem hb
    have hx1' : x1 ∈ U.erase b := Finset.mem_erase.mpr ⟨hbx.symm, hx1⟩
    have h2 : R.card = (U.erase b).card - 1 := Finset.card_erase_of_mem hx1'
    omega
  have hR_iff : ∀ u, u ∈ R ↔ u ∈ U ∧ u ≠ b ∧ u ≠ x1 := by
    intro u
    simp only [R, Finset.mem_erase]
    tauto
  have hRcases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hRcases with h0 | h1 | h2
  · refine ⟨0, rfl, ?_⟩
    intro u hu hub hux
    have huR : u ∈ R := (hR_iff u).mpr ⟨hu, hub, hux⟩
    have : R = ∅ := Finset.card_eq_zero.mp h0
    rw [this] at huR
    exact absurd huR (Finset.notMem_empty u)
  · obtain ⟨u, hRu⟩ := Finset.card_eq_one.mp h1
    have huR : u ∈ R := hRu ▸ Finset.mem_singleton_self u
    obtain ⟨huU, hub, hux⟩ := (hR_iff u).mp huR
    set d := direction b x1
    have hd1 : ‖d‖ = 1 := direction_norm_eq_one hbx
    have hdd : @inner ℝ E _ d d = 1 := by rw [real_inner_self_eq_norm_sq, hd1]; norm_num
    set p := (u - b) - (@inner ℝ E _ (u - b) d) • d
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hcol u huU hub hux
      rw [collinear_iff_of_mem (show b ∈ ({b, x1, u} : Set E) by simp)]
      refine ⟨d, ?_⟩
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hyb' | hyx' | hyu'
      · rw [hyb']; exact ⟨0, by simp⟩
      · rw [hyx']; exact ⟨‖x1 - b‖, by rw [smul_direction hbx, vadd_eq_add]; abel⟩
      · rw [hyu']; refine ⟨@inner ℝ E _ (u - b) d, ?_⟩
        have : u - b = (@inner ℝ E _ (u - b) d) • d := sub_eq_zero.mp hp0
        rw [← this, vadd_eq_add]; abel
    have hp_orth : @inner ℝ E _ p d = 0 := by
      simp only [p, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hdd, mul_one, sub_self]
    have hp_x1 : @inner ℝ E _ p (x1 - b) = 0 := by
      rw [← smul_direction hbx, inner_smul_right, hp_orth, mul_zero]
    have hp_u : 0 < @inner ℝ E _ p (u - b) := by
      have h1' : @inner ℝ E _ p p = @inner ℝ E _ p (u - b) := by
        conv_lhs => arg 2; simp only [p]
        rw [inner_sub_right, inner_smul_right, hp_orth, mul_zero, sub_zero]
      rw [← h1', real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
    let L : E →ₗ[ℝ] ℝ := -(innerSL ℝ p).toLinearMap
    refine ⟨L, ?_, ?_⟩
    · have hsub : L (x1 - b) = 0 := by
        simp only [L, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, hp_x1, neg_zero]
      rw [map_sub] at hsub
      linarith
    · intro y hy hyb hyx
      have hyR : y ∈ R := (hR_iff y).mpr ⟨hy, hyb, hyx⟩
      rw [hRu, Finset.mem_singleton] at hyR
      rw [hyR]
      have hsub : L (u - b) < 0 := by
        simp only [L, LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        linarith
      rw [map_sub] at hsub
      linarith
  · obtain ⟨u, v, huv, hRuv⟩ := Finset.card_eq_two.mp h2
    have huR : u ∈ R := hRuv ▸ Finset.mem_insert_self u {v}
    have hvR : v ∈ R := hRuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    obtain ⟨huU, hub, hux⟩ := (hR_iff u).mp huR
    obtain ⟨hvU, hvb, hvx⟩ := (hR_iff v).mp hvR
    have hnc_uv := hnc u huU v hvU hub hux hvb hvx huv
    let B : Module.Basis (Fin 3) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_not_coplanar hnc_uv) (by simp [E])
    have hB0 : B 0 = x1 - b := by
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB1 : B 1 = u - b := by
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB2 : B 2 = v - b := by
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    let L : E →ₗ[ℝ] ℝ := -(B.coord 1 + B.coord 2)
    have hLx1 : L (x1 - b) = 0 := by
      simp only [L, LinearMap.neg_apply, LinearMap.add_apply, ← hB0, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero, neg_zero]
    have hLu : L (u - b) = -1 := by
      simp only [L, LinearMap.neg_apply, LinearMap.add_apply, ← hB1, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero]
    have hLv : L (v - b) = -1 := by
      simp only [L, LinearMap.neg_apply, LinearMap.add_apply, ← hB2, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), zero_add]
    refine ⟨L, ?_, ?_⟩
    · rw [map_sub] at hLx1; linarith
    · intro y hy hyb hyx
      have hyR : y ∈ R := (hR_iff y).mpr ⟨hy, hyb, hyx⟩
      rw [hRuv, Finset.mem_insert, Finset.mem_singleton] at hyR
      rcases hyR with rfl | rfl
      · rw [map_sub] at hLu; linarith
      · rw [map_sub] at hLv; linarith

private lemma mem_segment_of_convexHull_face {b x1 : E} {U : Finset E} {L : E →ₗ[ℝ] ℝ}
    (hL1 : L x1 = L b) (hLlt : ∀ u ∈ U, u ≠ b → u ≠ x1 → L u < L b)
    {z : E} (hz : z ∈ convexHull ℝ (U : Set E)) (hLz : L z = L b) :
    z ∈ segment ℝ b x1 := by
  classical
  have hsub : (U : Set E) ⊆ segment ℝ b x1 ∪ {y : E | L y < L b} := by
    intro u hu
    have huU : u ∈ U := Finset.mem_coe.mp hu
    by_cases h1 : u = b
    · rw [h1]; exact Or.inl (left_mem_segment ℝ b x1)
    · by_cases h2 : u = x1
      · rw [h2]; exact Or.inl (right_mem_segment ℝ b x1)
      · exact Or.inr (hLlt u huU h1 h2)
  have hconv : Convex ℝ (segment ℝ b x1 ∪ {y : E | L y < L b}) := by
    intro u hu v hv s t hs ht hst
    have hLu_le : L u ≤ L b := by
      rcases hu with hseg | hlt
      · rw [segment_eq_image'] at hseg
        rcases hseg with ⟨r, _, rfl⟩
        simp only [map_add, map_smul, map_sub, hL1, sub_self, smul_zero, add_zero, le_refl]
      · exact le_of_lt hlt
    have hLv_le : L v ≤ L b := by
      rcases hv with hseg | hlt
      · rw [segment_eq_image'] at hseg
        rcases hseg with ⟨r, _, rfl⟩
        simp only [map_add, map_smul, map_sub, hL1, sub_self, smul_zero, add_zero, le_refl]
      · exact le_of_lt hlt
    by_cases hlt_u : L u < L b
    · by_cases hs0 : s = 0
      · subst hs0
        have ht1 : t = 1 := by linarith
        subst ht1
        simpa using hv
      · right
        simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul]
        have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        have h1' : s * L u < s * L b := mul_lt_mul_of_pos_left hlt_u hspos
        have h2' : t * L v ≤ t * L b := mul_le_mul_of_nonneg_left hLv_le ht
        have h3' : s * L b + t * L b = L b := by rw [← add_mul, hst, one_mul]
        linarith
    · by_cases hlt_v : L v < L b
      · by_cases ht0 : t = 0
        · subst ht0
          have hs1 : s = 1 := by linarith
          subst hs1
          simpa using hu
        · right
          simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul]
          have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          have h1' : s * L u ≤ s * L b := mul_le_mul_of_nonneg_left hLu_le hs
          have h2' : t * L v < t * L b := mul_lt_mul_of_pos_left hlt_v htpos
          have h3' : s * L b + t * L b = L b := by rw [← add_mul, hst, one_mul]
          linarith
      · left
        have hu_seg : u ∈ segment ℝ b x1 := hu.resolve_right hlt_u
        have hv_seg : v ∈ segment ℝ b x1 := hv.resolve_right hlt_v
        exact (convex_segment b x1) hu_seg hv_seg hs ht hst
  have hz_mem := convexHull_min hsub hconv hz
  rcases hz_mem with hseg | hlt
  · exact hseg
  · simp only [Set.mem_setOf_eq] at hlt
    linarith

private lemma collinear_of_mem_segment {a b z : E} (hz : z ∈ segment ℝ a b) :
    Collinear ℝ ({a, b, z} : Set E) := by
  rw [segment_eq_image'] at hz
  rcases hz with ⟨t, _, rfl⟩
  rw [collinear_iff_of_mem (show a ∈ ({a, b, a + t • (b - a)} : Set E) by simp)]
  refine ⟨b - a, ?_⟩
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t, by simp [vadd_eq_add, add_comm]⟩

private lemma five_distinct_at_head {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hge6 : 6 ≤ γ.length) {i : ℕ} (hi : i + 2 < γ'.length)
    (hb : γ[0]'(by omega) = γ'[i + 1])
    (hext : ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1])
    (hhalf : ∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1]))
    (hi4 : i + 4 < γ'.length)
    (hstart : γ'[0]'(by omega) = γ'[i + 1]) (hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1])
    (h4eq : (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction (γ'[1]'(by omega)) γ'[i + 1] +
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1])
    (hwp : @inner ℝ E _ (direction γ'[i] γ'[i + 1]) (direction (γ'[1]'(by omega)) γ'[i + 1]) < 0)
    (hwq : @inner ℝ E _ (direction γ'[i] γ'[i + 1]) (direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1]) < 0)
    (hpq : direction (γ'[1]'(by omega)) γ'[i + 1] ≠ direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1]) :
    let b := γ'[i + 1]
    let x1 := γ[1]'(by omega)
    let a := γ'[i]'(by omega)
    let p := γ'[1]'(by omega)
    let q := γ'[γ'.length - 2]'(by omega)
    a ≠ b ∧ p ≠ b ∧ q ≠ b ∧ x1 ≠ b ∧
    a ≠ x1 ∧ p ≠ x1 ∧ q ≠ x1 ∧ a ≠ p ∧ a ≠ q ∧ p ≠ q := by
  dsimp only
  set b := γ'[i + 1]
  set x1 := γ[1]'(by omega)
  set a := γ'[i]'(by omega)
  set p := γ'[1]'(by omega)
  set q := γ'[γ'.length - 2]'(by omega)
  have hab : a ≠ b := hγ' i (by omega)
  have hpb : p ≠ b := (hstart ▸ hγ' 0 (by omega)).symm
  have hqb : q ≠ b := by
    have h := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h
    exact h
  have hx1b : x1 ≠ b := hb ▸ (hγ 0 (by omega)).symm
  have hax1 : a ≠ x1 := by
    intro heq
    rcases hext with ⟨L, hL⟩
    have h2 := hhalf L hL
    rw [heq] at h2
    have hLx1 : L x1 < L b := hL x1 (List.getElem_mem _) hx1b
    have hinv : (0 : ℝ) < ‖b - x1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx1b.symm))
    have hLdir : 0 < L (direction x1 b) := by
      simp only [direction, map_smul, map_sub, smul_eq_mul]
      nlinarith
    linarith
  have hpx1 : p ≠ x1 := by
    intro heq
    rw [heq] at h4eq
    have h0 : (2 : ℝ) • direction a b + direction q b = 0 := by
      have hsub := congrArg (fun v => v - direction x1 b) h4eq
      simp only [sub_self] at hsub
      rw [← hsub]; module
    have h2 : (2 : ℝ) • direction a b = -direction q b := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm h2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      direction_norm_eq_one hab, mul_one, norm_neg, direction_norm_eq_one hqb] at hn
    norm_num at hn
  have hqx1 : q ≠ x1 := by
    intro heq
    rw [heq] at h4eq
    have h0 : (2 : ℝ) • direction a b + direction p b = 0 := by
      have hsub := congrArg (fun v => v - direction x1 b) h4eq
      simp only [sub_self] at hsub
      rw [← hsub]; module
    have h2 : (2 : ℝ) • direction a b = -direction p b := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm h2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      direction_norm_eq_one hab, mul_one, norm_neg, direction_norm_eq_one hpb] at hn
    norm_num at hn
  have hap : a ≠ p := by
    intro heq
    rw [heq, real_inner_self_eq_norm_sq, direction_norm_eq_one hpb] at hwp
    norm_num at hwp
  have haq : a ≠ q := by
    intro heq
    rw [heq, real_inner_self_eq_norm_sq, direction_norm_eq_one hqb] at hwq
    norm_num at hwq
  have hpq' : p ≠ q := fun heq => hpq (by rw [heq])
  exact ⟨hab, hpb, hqb, hx1b, hax1, hpx1, hqx1, hap, haq, hpq'⟩

private lemma edgeCount_head_zero {γ' : List E} (hγ' : IsRope γ')
    {i : ℕ} (hi2 : 2 ≤ i) (hi4 : i + 4 < γ'.length)
    (hdeg4 : edgeDeg γ' (γ'[i + 1]'(by omega)) = 4)
    (hstart : γ'[0]'(by omega) = γ'[i + 1]'(by omega))
    (hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1]'(by omega))
    (hdup : γ'[i + 2]'(by omega) = γ'[i]'(by omega))
    {x1 : E} (hax1 : γ'[i]'(by omega) ≠ x1) (hpx1 : γ'[1]'(by omega) ≠ x1)
    (hqx1 : γ'[γ'.length - 2]'(by omega) ≠ x1) :
    edgeCount γ' (γ'[i + 1]'(by omega)) x1 = 0 := by
  classical
  set b := γ'[i + 1]'(by omega)
  set a := γ'[i]'(by omega)
  set p := γ'[1]'(by omega)
  set q := γ'[γ'.length - 2]'(by omega)
  -- Split γ'.zip γ'.tail around the 4 known edges incident to b
  have hcount_ge : ∀ (es : List (E × E)),
      (es.map fun r => if (r.1 = b ∧ r.2 = x1) ∨ (r.1 = x1 ∧ r.2 = b) then 1 else 0).sum ≤
      (es.map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum := by
    intro es
    induction es with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases h1 : (r.1 = b ∧ r.2 = x1) ∨ (r.1 = x1 ∧ r.2 = b)
      · have h2 : b = r.1 ∨ b = r.2 := by rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte, zero_add]; omega
  -- Split γ' = b :: (p :: mid1) ++ a :: b :: a :: (mid2 ++ [q, b])
  set lA := γ'.take i
  set lB := γ'.drop (i + 3)
  have hsplit : γ' = lA ++ a :: b :: a :: lB := by
    have h1 := List.take_append_drop i γ'
    have h2 : γ'.drop i = a :: b :: a :: lB := by
      rw [List.drop_eq_getElem_cons (by omega : i < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 2 < γ'.length), hdup]
    rw [← h2, h1]
  have hlA_len : lA.length = i := by simp [lA]; omega
  have hlA_cons : ∃ lA', lA = b :: p :: lA' := by
    have h0 : lA[0]'(by omega) = b := by simp [lA, hstart]
    have h1 : lA[1]'(by omega) = p := by simp [lA, p]
    refine ⟨lA.drop 2, ?_⟩
    have hcons : lA = lA[0]'(by omega) :: lA[1]'(by omega) :: lA.drop 2 := by
      conv_lhs => rw [← List.drop_zero (l := lA)]
      rw [List.drop_eq_getElem_cons (by omega : 0 < lA.length),
          List.drop_eq_getElem_cons (by omega : 1 < lA.length)]
    rw [h0, h1] at hcons
    exact hcons
  have hlB_len : lB.length = γ'.length - (i + 3) := by simp [lB]
  have hlB_snoc : ∃ lB', lB = lB' ++ [q, b] := by
    have hge2B : 2 ≤ lB.length := by omega
    refine ⟨lB.take (lB.length - 2), ?_⟩
    have h1 := List.take_append_drop (lB.length - 2) lB
    have h2 : lB.drop (lB.length - 2) = [q, b] := by
      rw [List.drop_eq_getElem_cons (by omega : lB.length - 2 < lB.length)]
      have e1 : lB.length - 2 + 1 = lB.length - 1 := by omega
      rw [e1, List.drop_eq_getElem_cons (by omega : lB.length - 1 < lB.length)]
      have e2 : lB.length - 1 + 1 = lB.length := by omega
      rw [e2, List.drop_length]
      have hq_eq : lB[lB.length - 2]'(by omega) = q := by
        simp only [lB, List.getElem_drop]
        have : i + 3 + (γ'.length - (i + 3) - 2) = γ'.length - 2 := by omega
        simp [q, this]
      have hb_eq : lB[lB.length - 1]'(by omega) = b := by
        simp only [lB, List.getElem_drop]
        have : i + 3 + (γ'.length - (i + 3) - 1) = γ'.length - 1 := by omega
        simp [hend, this]
      rw [hq_eq, hb_eq]
    rw [← h2, h1]
  rcases hlA_cons with ⟨lA', hlA'⟩
  rcases hlB_snoc with ⟨lB', hlB'⟩
  have hzip_lA : (lA ++ [a]).zip (lA ++ [a]).tail = (b, p) :: (p :: lA' ++ [a]).zip (p :: lA' ++ [a]).tail := by
    rw [hlA']; simp
  have hzip_lB : (a :: lB).zip lB =
      (a :: lB' ++ [q]).zip (a :: lB' ++ [q]).tail ++ [(q, b)] := by
    rw [hlB']
    have hcat : a :: (lB' ++ [q, b]) = (a :: lB') ++ q :: [b] := by simp
    rw [hcat]
    have htail : (lB' ++ [q, b]) = ((a :: lB') ++ q :: [b]).tail := by simp
    rw [htail, zip_tail_append_cons (a :: lB') q [b]]
    simp
  set es1 := (p :: lA' ++ [a]).zip (p :: lA' ++ [a]).tail
  set es2 := (a :: lB' ++ [q]).zip (a :: lB' ++ [q]).tail
  have hzip : γ'.zip γ'.tail = (b, p) :: es1 ++ (a, b) :: (b, a) :: es2 ++ [(q, b)] := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons lA a (b :: a :: lB)]
    simp only [List.zip_cons_cons, hzip_lA, hzip_lB]
    simp [es1, es2, List.append_assoc]
  have hdeg_split : edgeDeg γ' b =
      4 + (es1.map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum +
          (es2.map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum := by
    simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      List.map_nil, List.sum_nil, or_true, true_or, ↓reduceIte]
    omega
  have hes1_0 : (es1.map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum = 0 := by omega
  have hes2_0 : (es2.map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum = 0 := by omega
  have hc1_0 : (es1.map fun r => if (r.1 = b ∧ r.2 = x1) ∨ (r.1 = x1 ∧ r.2 = b) then 1 else 0).sum = 0 := by
    have := hcount_ge es1; omega
  have hc2_0 : (es2.map fun r => if (r.1 = b ∧ r.2 = x1) ∨ (r.1 = x1 ∧ r.2 = b) then 1 else 0).sum = 0 := by
    have := hcount_ge es2; omega
  have hpb_ne : p ≠ b := (hstart ▸ hγ' 0 (by omega)).symm
  have hab_ne' : a ≠ b := hγ' i (by omega)
  have hqb_ne' : q ≠ b := by
    have hne := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at hne
    exact hne
  simp only [edgeCount, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.map_nil, List.sum_nil, hc1_0, hc2_0, hax1, hpx1, hqx1, hab_ne', hpb_ne, hqb_ne',
    and_false, false_and, or_self, ↓reduceIte, add_zero]

open Classical in
/-- Case 1: Tail edge kept by `γ'`, so tail endpoint is non-extreme. -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ j (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let a := γ'[i]'(by omega)
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      γ[0]'(by omega) = b → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      4 ≤ deg e → 4 ≤ deg a → (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      3 ≤ ((γ.zip γ.tail).map fun p => if ec p.1 p.2 = 0 then 1 else 0).sum →
      1 ≤ ec (γ[γ.length - 2]'(by omega)) e →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ e → L y < L e) →
      (direction a b = -direction b γ'[i + 2] → γ'[i + 2] = a) →
      direction a b ≠ -direction b γ'[i + 2]

open Classical in
/-- Case 2: Tail edge dropped by `γ'`, and hairpin at `γ[0]` targets `γ[n-1]`. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ j (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let a := γ'[i]'(by omega)
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      γ[0]'(by omega) = b → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      4 ≤ deg e → (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      3 ≤ ((γ.zip γ.tail).map fun p => if ec p.1 p.2 = 0 then 1 else 0).sum →
      ec (γ[γ.length - 2]'(by omega)) e = 0 → a = e →
      (direction a b = -direction b γ'[i + 2] → γ'[i + 2] = a) →
      direction a b ≠ -direction b γ'[i + 2]

open Classical in
/-- Case 3: Tail edge dropped by `γ'`, and hairpin at `γ[0]` targets interior vertex `a ≠ γ[n-1]`. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ j (h : j + 2 < γ'.length), direction γ'[j] γ'[j + 1] ≠ direction γ'[j + 1] γ'[j + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' → (∀ x ∈ γ', x ∈ γ) →
    ∀ i (hi : i + 2 < γ'.length),
      let b := γ'[i + 1]
      let a := γ'[i]'(by omega)
      let e := γ[γ.length - 1]'(by omega)
      let deg : E → ℕ := fun z => ((γ'.zip γ'.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum
      let ec : E → E → ℕ := fun x y => ((γ'.zip γ'.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum
      γ[0]'(by omega) = b → deg b = 4 →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ b → L y < L b) →
      2 ≤ i → i + 4 < γ'.length →
      γ'[0]'(by omega) = b → γ'[γ'.length - 1]'(by omega) = b →
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
        direction (γ'[γ'.length - 2]'(by omega)) b = direction (γ[1]'(by omega)) b →
      4 ≤ deg e → 4 ≤ deg a → (∀ x ∈ γ, 2 ≤ deg x ∧ deg x % 2 = 0) →
      3 ≤ ((γ.zip γ.tail).map fun p => if ec p.1 p.2 = 0 then 1 else 0).sum →
      ec (γ[γ.length - 2]'(by omega)) e = 0 → a ≠ e →
      (direction a b = -direction b γ'[i + 2] → γ'[i + 2] = a) →
      direction a b ≠ -direction b γ'[i + 2]

theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 γ γ' hγ hγ' hgen hred hge6 hforce hsub hlen i hi hb hdeg4
    hext hhalf hi2 hi4 hstart hend h4eq hwp hwq hpq hlast4 hdup hh
  have hclosed : γ'[0]'(by omega) = γ'[γ'.length - 1]'(by omega) := hstart.trans hend.symm
  have hdup_eq : γ'[i + 2]'hi = γ'[i]'(by omega) := hdup hh
  have hall_deg : ∀ x ∈ γ, 2 ≤ edgeDeg γ' x ∧ edgeDeg γ' x % 2 = 0 := by
    intro x hx
    have hx' : x ∈ γ' := by
      by_contra hnm
      have h0 := force_eq_zero_of_not_mem hnm
      rw [← hforce] at h0
      exact force_generic_ne_zero hγ hgen (by omega) hx h0
    exact edgeDeg_ge_two_of_mem_closed hγ' (by omega) hclosed hx'
  have ha_deg4 : 4 ≤ edgeDeg γ' (γ'[i]'(by omega)) :=
    hairpin_target_deg_ge_four hi2 hi4 hdup_eq
  obtain ⟨hab, hpb, hqb, hx1b, hax1, hpx1, hqx1, hap, haq, hpq'⟩ :=
    five_distinct_at_head hγ hγ' hge6 hi hb hext hhalf hi4 hstart hend h4eq hwp hwq hpq
  have hhead_zero : edgeCount γ' (γ[0]'(by omega)) (γ[1]'(by omega)) = 0 := by
    rw [hb]
    exact edgeCount_head_zero hγ' hi2 hi4 hdeg4 hstart hend hdup_eq hax1 hpx1 hqx1
  have hactive := active_mem_convexHull_dropped hγ hγ' hgen hforce hsub
  -- Prove 3 ≤ droppedEdgeCount γ γ'
  have h3_drop : 3 ≤ droppedEdgeCount γ γ' := by
    by_contra hlt3
    obtain ⟨U, hU_eq, hU_card⟩ := droppedVerts_eq_finset γ γ'
    have hU_le4 : U.card ≤ 4 := by omega
    have h01_zip : (γ[0]'(by omega), γ[1]'(by omega)) ∈ γ.zip γ.tail := by
      rw [List.mem_iff_getElem]
      refine ⟨0, by simp; omega, ?_⟩
      simp [List.getElem_zip, List.getElem_tail]
    have hbU : γ'[i + 1] ∈ U := by
      rw [← Finset.mem_coe, hU_eq]
      exact ⟨(γ[0]'(by omega), γ[1]'(by omega)), h01_zip, hhead_zero, Or.inl hb.symm⟩
    have hx1U : γ[1]'(by omega) ∈ U := by
      rw [← Finset.mem_coe, hU_eq]
      exact ⟨(γ[0]'(by omega), γ[1]'(by omega)), h01_zip, hhead_zero, Or.inr rfl⟩
    have hU_sub : ∀ u ∈ U, u ∈ γ := by
      intro u hu
      have hu' : u ∈ droppedVerts γ γ' := by rw [← hU_eq]; exact Finset.mem_coe.mpr hu
      rcases hu' with ⟨p, hp, _, rfl | rfl⟩
      · exact (mem_of_mem_zip_tail hp).1
      · exact (mem_of_mem_zip_tail hp).2
    obtain ⟨L, hLx1, hLlt⟩ := exists_edge_functional_of_card_le_four hbU hx1U hx1b.symm hU_le4
      (fun u hu v hv hub hux hvb hvx huv =>
        hgen.2.2 _ (hU_sub _ hbU) _ (hU_sub _ hx1U) u (hU_sub u hu) v (hU_sub v hv)
          hx1b.symm hub.symm hvb.symm hux.symm hvx.symm huv)
      (fun u hu hub hux =>
        hgen.2.1 _ (hU_sub _ hbU) _ (hU_sub _ hx1U) u (hU_sub u hu) hx1b.symm hub.symm hux.symm)
    -- Show a, p, q are in convexHull ℝ U
    have hmem_hull_of_edge_to_b : ∀ z ∈ γ, z ≠ γ'[i + 1] → z ≠ γ[1]'(by omega) →
        0 < edgeCount γ' z γ'[i + 1] → z ∈ convexHull ℝ (U : Set E) := by
      intro z hz hzb hzx1 hpos'
      have hz_g0 : edgeCount γ z γ'[i + 1] = 0 := by
        by_contra hne0
        have hzip := (edgeCount_pos_iff_mem_zip z γ'[i + 1]).mp (Nat.pos_of_ne_zero hne0)
        rcases hzip with hp | hp
        · rw [List.mem_iff_getElem] at hp
          rcases hp with ⟨k, hk, hget⟩
          simp only [List.length_zip, List.length_tail] at hk
          have hk1 : k + 1 < γ.length := by omega
          simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
          have hidx := hgen.1.getElem_inj_iff.mp (hget.2.trans hb.symm)
          omega
        · rw [List.mem_iff_getElem] at hp
          rcases hp with ⟨k, hk, hget⟩
          simp only [List.length_zip, List.length_tail] at hk
          have hk1 : k + 1 < γ.length := by omega
          simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
          have hidx := hgen.1.getElem_inj_iff.mp (hget.1.trans hb.symm)
          have hk0 : k = 0 := by omega
          subst hk0
          exact hzx1 hget.2.symm
      have hdiff : edgeCount γ' γ'[i + 1] z ≠ edgeCount γ γ'[i + 1] z := by
        rw [edgeCount_symm γ', edgeCount_symm γ]
        omega
      have hv := hactive z hz ⟨γ'[i + 1], hsub _ (List.getElem_mem _), hzb.symm, hdiff⟩
      rwa [← hU_eq] at hv
    have ha_pos : 0 < edgeCount γ' (γ'[i]'(by omega)) γ'[i + 1] := by
      rw [edgeCount_pos_iff_mem_zip]
      left
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp; omega, ?_⟩
      simp [List.getElem_zip, List.getElem_tail]
    have hp_pos : 0 < edgeCount γ' (γ'[1]'(by omega)) γ'[i + 1] := by
      rw [edgeCount_pos_iff_mem_zip]
      right
      rw [List.mem_iff_getElem]
      refine ⟨0, by simp; omega, ?_⟩
      simp [List.getElem_zip, List.getElem_tail, hstart]
    have hq_pos : 0 < edgeCount γ' (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] := by
      rw [edgeCount_pos_iff_mem_zip]
      left
      rw [List.mem_iff_getElem]
      refine ⟨γ'.length - 2, by simp; omega, ?_⟩
      have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
      simp [List.getElem_zip, List.getElem_tail, e1, hend]
    have hL_strict_of_hull : ∀ z ∈ γ, z ≠ γ'[i + 1] → z ≠ γ[1]'(by omega) →
        z ∈ convexHull ℝ (U : Set E) → L z < L γ'[i + 1] := by
      intro z hz hzb hzx1 hzhull
      have hle : L z ≤ L γ'[i + 1] := linear_le_of_mem_convexHull (fun u hu => by
        have huU : u ∈ U := Finset.mem_coe.mp hu
        by_cases h1' : u = γ'[i + 1]
        · rw [h1']
        · by_cases h2' : u = γ[1]'(by omega)
          · rw [h2', hLx1]
          · exact le_of_lt (hLlt u huU h1' h2')) hzhull
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact hlt'
      · exfalso
        have hseg := mem_segment_of_convexHull_face hLx1 hLlt hzhull heq'
        exact hgen.2.1 γ'[i + 1] (hsub _ (List.getElem_mem _)) (γ[1]'(by omega)) (List.getElem_mem _)
          z hz hx1b.symm hzb.symm hzx1.symm (collinear_of_mem_segment hseg)
    have hLa : L (γ'[i]'(by omega)) < L γ'[i + 1] :=
      hL_strict_of_hull _ (hsub _ (List.getElem_mem _)) hab hax1
        (hmem_hull_of_edge_to_b _ (hsub _ (List.getElem_mem _)) hab hax1 ha_pos)
    have hLp : L (γ'[1]'(by omega)) < L γ'[i + 1] :=
      hL_strict_of_hull _ (hsub _ (List.getElem_mem _)) hpb hpx1
        (hmem_hull_of_edge_to_b _ (hsub _ (List.getElem_mem _)) hpb hpx1 hp_pos)
    have hLq : L (γ'[γ'.length - 2]'(by omega)) < L γ'[i + 1] :=
      hL_strict_of_hull _ (hsub _ (List.getElem_mem _)) hqb hqx1
        (hmem_hull_of_edge_to_b _ (hsub _ (List.getElem_mem _)) hqb hqx1 hq_pos)
    have hLdir := congrArg L h4eq
    simp only [direction, map_add, map_smul, map_sub, smul_eq_mul, hLx1, sub_self, mul_zero] at hLdir
    have hia : (0 : ℝ) < ‖γ'[i + 1] - γ'[i]'(by omega)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
    have hip : (0 : ℝ) < ‖γ'[i + 1] - γ'[1]'(by omega)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm))
    have hiq : (0 : ℝ) < ‖γ'[i + 1] - γ'[γ'.length - 2]'(by omega)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hqb.symm))
    nlinarith
  -- Case split on whether tail edge γ[n-2]–γ[n-1] is kept or dropped
  by_cases htail_kept : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega))
  · -- Tail edge is kept, so tail endpoint is NOT in droppedVerts, yet IS active, hence NOT extreme
    have htail_not_ext : ¬ ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ[γ.length - 1]'(by omega) →
        L y < L (γ[γ.length - 1]'(by omega)) := by
      rintro ⟨L, hL⟩
      set e := γ[γ.length - 1]'(by omega)
      set S : Finset E := γ.toFinset
      have heS : e ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
      have he_active : ∃ u ∈ γ, u ≠ e ∧ edgeCount γ' u e ≠ edgeCount γ u e := by
        by_contra hnone
        push Not at hnone
        have heq_deg : edgeDeg γ' e = edgeDeg γ e := by
          rw [edgeDeg_eq_sum_edgeCount hγ' (fun z hz => List.mem_toFinset.mpr (hsub z hz)) heS,
              edgeDeg_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) heS]
          apply Finset.sum_congr rfl
          intro u hu
          exact hnone u (List.mem_toFinset.mp (Finset.mem_erase.mp hu).2) (Finset.mem_erase.mp hu).1
        -- edgeDeg γ e = 1 since e = γ[γ.length - 1] and γ.Nodup
        have hdeg_g_le2 : edgeDeg γ e ≤ 1 := by
          have hsum_le : ∑ u ∈ S.erase e, edgeCount γ u e ≤ 1 := by
            have honly : ∀ u ∈ S.erase e, u ≠ γ[γ.length - 2]'(by omega) → edgeCount γ u e = 0 := by
              intro u hu hne_prev
              by_contra hne0
              have hzip := (edgeCount_pos_iff_mem_zip u e).mp (Nat.pos_of_ne_zero hne0)
              rcases hzip with hp | hp
              · rw [List.mem_iff_getElem] at hp
                rcases hp with ⟨k, hk, hget⟩
                simp only [List.length_zip, List.length_tail] at hk
                have hk1 : k + 1 < γ.length := by omega
                simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
                have hidx := hgen.1.getElem_inj_iff.mp hget.2
                have hk_eq : k = γ.length - 2 := by omega
                subst hk_eq
                exact hne_prev hget.1.symm
              · rw [List.mem_iff_getElem] at hp
                rcases hp with ⟨k, hk, hget⟩
                simp only [List.length_zip, List.length_tail] at hk
                have hk1 : k + 1 < γ.length := by omega
                simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
                have hidx := hgen.1.getElem_inj_iff.mp hget.1
                omega
            rw [Finset.sum_eq_single (γ[γ.length - 2]'(by omega))]
            · exact edgeCount_le_one_of_nodup hgen.1 _ _
            · intro u hu hne; exact honly u hu hne
            · intro hnm; exact absurd (Finset.mem_erase.mpr ⟨(by
                intro heq; have := hgen.1.getElem_inj_iff.mp heq; omega),
                List.mem_toFinset.mpr (List.getElem_mem _)⟩) hnm
          rw [edgeDeg_eq_sum_edgeCount hγ (fun z hz => List.mem_toFinset.mpr hz) heS]
          exact hsum_le
        change 4 ≤ edgeDeg γ' e at hlast4
        omega
      have he_hull : e ∈ convexHull ℝ (droppedVerts γ γ') := hactive e (List.getElem_mem _) he_active
      have hdrop_lt : ∀ y ∈ droppedVerts γ γ', L y < L e := by
        intro y hy
        have hy_in : y ∈ γ := by
          rcases hy with ⟨p, hp, _, rfl | rfl⟩
          · exact (mem_of_mem_zip_tail hp).1
          · exact (mem_of_mem_zip_tail hp).2
        have hye : y ≠ e := by
          intro hyeq
          subst hyeq
          rcases hy with ⟨p, hp, hp0, h1' | h2'⟩
          · rw [List.mem_iff_getElem] at hp
            rcases hp with ⟨k, hk, hget⟩
            simp only [List.length_zip, List.length_tail] at hk
            have hk1 : k + 1 < γ.length := by omega
            simp only [List.getElem_zip, List.getElem_tail] at hget
            have h1'' : γ[k]'(by omega) = e := by rw [← hget] at h1'; exact h1'.symm
            have hidx := hgen.1.getElem_inj_iff.mp h1''
            omega
          · rw [List.mem_iff_getElem] at hp
            rcases hp with ⟨k, hk, hget⟩
            simp only [List.length_zip, List.length_tail] at hk
            have hk1 : k + 1 < γ.length := by omega
            simp only [List.getElem_zip, List.getElem_tail] at hget
            have h2'' : γ[k + 1]'hk1 = e := by rw [← hget] at h2'; exact h2'.symm
            have hidx := hgen.1.getElem_inj_iff.mp h2''
            have hk_eq : k = γ.length - 2 := by omega
            subst hk_eq
            have e1 : γ.length - 2 + 1 = γ.length - 1 := by omega
            have hp_eq : p = (γ[γ.length - 2]'(by omega), γ[γ.length - 1]'(by omega)) := by
              rw [← hget]; simp [e1]
            rw [hp_eq] at hp0
            dsimp only at hp0
            have htk : 1 ≤ edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) := htail_kept
            omega
        exact hL y hy_in hye
      have hlt_self : L e < L e := linear_lt_of_mem_convexHull_lt hdrop_lt he_hull
      exact lt_irrefl _ hlt_self
    exact h1 γ γ' hγ hγ' hgen hred hge6 hforce hsub i hi hb hdeg4 hext hi2 hi4
      hstart hend h4eq hlast4 ha_deg4 hall_deg h3_drop htail_kept htail_not_ext hdup hh
  · have htail_zero : edgeCount γ' (γ[γ.length - 2]'(by omega)) (γ[γ.length - 1]'(by omega)) = 0 := by omega
    by_cases hae : γ'[i]'(by omega) = γ[γ.length - 1]'(by omega)
    · exact h2 γ γ' hγ hγ' hgen hred hge6 hforce hsub i hi hb hdeg4 hext hi2 hi4
        hstart hend h4eq hlast4 hall_deg h3_drop htail_zero hae hdup hh
    · exact h3 γ γ' hγ hγ' hgen hred hge6 hforce hsub i hi hb hdeg4 hext hi2 hi4
        hstart hend h4eq hlast4 ha_deg4 hall_deg h3_drop htail_zero hae hdup hh

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
