import OMAReductions.R_mo_364543_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_364543

namespace OMA.P_mo_364543_R1_H2

private def IsReduced (γ : List E) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < γ.length), direction γ[i] γ[i + 1] ≠ direction γ[i + 1] γ[i + 2]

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

private lemma direction_pos_smul {a b : E} {t : ℝ} (ht : 0 < t) :
    direction a (a + t • (b - a)) = direction a b := by
  simp only [direction, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    mul_inv_rev, smul_smul]
  congr 1
  field_simp [ne_of_gt ht]

private lemma seg_inter_eq_singleton_of_no_hairpin {a b c : E}
    (_hab : a ≠ b) (_hbc : b ≠ c) (hh : direction a b ≠ -direction b c) :
    segment ℝ a b ∩ segment ℝ b c = {b} := by
  apply Set.Subset.antisymm
  · intro x ⟨hx1, hx2⟩
    rw [Set.mem_singleton_iff]
    by_contra hxb
    rw [segment_eq_image'] at hx1 hx2
    rcases hx1 with ⟨t1, ⟨ht10, ht11⟩, hxeq1⟩
    rcases hx2 with ⟨t2, ⟨ht20, ht21⟩, hxeq2⟩
    have h1 : x - b = (1 - t1) • (a - b) := by
      have : x = a + t1 • (b - a) := hxeq1.symm
      rw [this]
      module
    have h2 : x - b = t2 • (c - b) := by
      have : x = b + t2 • (c - b) := hxeq2.symm
      rw [this]
      module
    have ht1lt : 0 < 1 - t1 := by
      rcases lt_or_eq_of_le ht11 with hlt | heq
      · linarith
      · exfalso; apply hxb; rw [← hxeq1, heq]; simp
    have ht2pos : 0 < t2 := by
      rcases lt_or_eq_of_le ht20 with hlt | heq
      · exact hlt
      · exfalso; apply hxb; rw [← hxeq2, ← heq]; simp
    have hd1 : direction b x = direction b a := by
      have hx_eq : x = b + (1 - t1) • (a - b) := by rw [← h1]; abel
      conv_lhs => rw [hx_eq]
      exact direction_pos_smul ht1lt
    have hd2 : direction b x = direction b c := by
      have hx_eq : x = b + t2 • (c - b) := by rw [← h2]; abel
      conv_lhs => rw [hx_eq]
      exact direction_pos_smul ht2pos
    have hba : direction b a = direction b c := hd1.symm.trans hd2
    rw [direction_swap] at hba
    exact hh (by rw [← neg_neg (direction a b), hba])
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩

private lemma force_nil (z : E) : force [] z = 0 := by
  simp [force]

private lemma force_singleton (a z : E) : force [a] z = 0 := by
  simp [force]

private lemma force_cons_cons (a b : E) (l : List E) (z : E) :
    force (a :: b :: l) z =
      ((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b +
        force (b :: l) z := by
  simp [force]

private lemma force_eq_zero_of_not_mem {γ : List E} {z : E} (hz : z ∉ γ) : force γ z = 0 := by
  induction γ with
  | nil => exact force_nil z
  | cons a t ih =>
    cases t with
    | nil => exact force_singleton a z
    | cons b l =>
      rw [force_cons_cons]
      have hza : z ≠ a := fun h => hz (by simp [h])
      have hzb : z ≠ b := fun h => hz (by simp [h])
      have hzt : z ∉ b :: l := fun h => hz (by simp [h])
      simp [hza, hzb, ih hzt]

private lemma force_head_of_nodup {a b : E} {l : List E} (hnd : (a :: b :: l).Nodup) :
    force (a :: b :: l) a = -direction a b := by
  rw [force_cons_cons]
  have ha_not : a ∉ b :: l := (List.nodup_cons.mp hnd).1
  have hab : a ≠ b := fun h => ha_not (by simp [h])
  rw [force_eq_zero_of_not_mem ha_not]
  simp [hab]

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
        rw [smul_neg, ← neg_smul]
        congr 1
        ring
      rw [hterm, add_comm]

private lemma isRope_reverse {γ : List E} (h : IsRope γ) : IsRope γ.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hk : γ.length - 1 - (i + 1) + 1 < γ.length := by omega
  have h1 := h (γ.length - 1 - (i + 1)) hk
  have heq : γ.length - 1 - (i + 1) + 1 = γ.length - 1 - i := by omega
  simp only [heq] at h1
  exact h1.symm

private lemma isGeneric_reverse {γ : List E} (h : IsGeneric γ) : IsGeneric γ.reverse := by
  rcases h with ⟨hnd, hcol, hcop⟩
  refine ⟨List.nodup_reverse.mpr hnd, ?_, ?_⟩
  · intro a ha b hb c hc
    exact hcol a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb) c (List.mem_reverse.mp hc)
  · intro a ha b hb c hc d hd
    exact hcop a (List.mem_reverse.mp ha) b (List.mem_reverse.mp hb)
      c (List.mem_reverse.mp hc) d (List.mem_reverse.mp hd)

private lemma isReduced_reverse {γ : List E} (h : IsReduced γ) : IsReduced γ.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
  set k := γ.length - 1 - (i + 2)
  have hk : k + 2 < γ.length := by omega
  have h0 : γ.length - 1 - (i + 2) = k := rfl
  have h1 : γ.length - 1 - i = k + 2 := by omega
  have h2 : γ.length - 1 - (i + 1) = k + 1 := by omega
  simp only [h0, h1, h2]
  intro heq
  rw [direction_swap (γ[k + 1]'(by omega)) (γ[k + 2]'hk),
      direction_swap (γ[k]'(by omega)) (γ[k + 1]'(by omega))] at heq
  have heq' : direction (γ[k]'(by omega)) (γ[k + 1]'(by omega)) =
      direction (γ[k + 1]'(by omega)) (γ[k + 2]'hk) := by
    have := congrArg Neg.neg heq
    simp only [neg_neg] at this
    exact this.symm
  exact h k hk heq'

private lemma noSelfIntersection_reverse {γ : List E} (h : NoSelfIntersection γ) :
    NoSelfIntersection γ.reverse := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
    set k := γ.length - 1 - (i + 2)
    have hk : k + 2 < γ.length := by omega
    have h0 : γ.length - 1 - (i + 2) = k := rfl
    have h1 : γ.length - 1 - i = k + 2 := by omega
    have h2 : γ.length - 1 - (i + 1) = k + 1 := by omega
    simp only [h0, h1, h2]
    rw [segment_symm ℝ (γ[k + 2]'hk) (γ[k + 1]'(by omega)),
        segment_symm ℝ (γ[k + 1]'(by omega)) (γ[k]'(by omega)), Set.inter_comm]
    exact h.1 k hk
  · intro i j hi hj hij
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
    set i' := γ.length - 1 - (j + 1)
    set j' := γ.length - 1 - (i + 1)
    have hi' : i' + 1 < γ.length := by omega
    have hj' : j' + 1 < γ.length := by omega
    have hij' : i' + 2 ≤ j' := by omega
    have e1 : γ.length - 1 - i = j' + 1 := by omega
    have e2 : γ.length - 1 - j = i' + 1 := by omega
    have e3 : γ.length - 1 - (j + 1) = i' := rfl
    have e4 : γ.length - 1 - (i + 1) = j' := rfl
    simp only [e1, e2, e3, e4]
    rw [segment_symm ℝ (γ[j' + 1]'hj') (γ[j']'(by omega)),
        segment_symm ℝ (γ[i' + 1]'hi') (γ[i']'(by omega))]
    exact (h.2 i' j' hi' hj' hij').symm

private lemma isRope_tail {a : E} {l : List E} (h : IsRope (a :: l)) : IsRope l := by
  intro i hi
  exact h (i + 1) (by simp; omega)

private lemma isGeneric_tail {a : E} {l : List E} (h : IsGeneric (a :: l)) : IsGeneric l := by
  rcases h with ⟨hnd, hcol, hcop⟩
  refine ⟨(List.nodup_cons.mp hnd).2, ?_, ?_⟩
  · intro x hx y hy z hz
    exact hcol x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      z (List.mem_cons_of_mem a hz)
  · intro x hx y hy z hz w hw
    exact hcop x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      z (List.mem_cons_of_mem a hz) w (List.mem_cons_of_mem a hw)

private lemma isReduced_tail {a : E} {l : List E} (h : IsReduced (a :: l)) : IsReduced l := by
  intro i hi
  exact h (i + 1) (by simp; omega)

-- Master edge-sum identity for any linear functional and vertex predicate
private lemma sum_linear_force (γ : List E) (S : Finset E) (hS : ∀ x ∈ γ, x ∈ S)
    (P : E → Prop) [DecidablePred P] (f : E →ₗ[ℝ] ℝ) :
    ∑ z ∈ S.filter P, f (force γ z) =
      ((γ.zip γ.tail).map fun p =>
        ((if P p.2 then (1 : ℝ) else 0) - (if P p.1 then 1 else 0)) *
          f (direction p.1 p.2)).sum := by
  induction γ with
  | nil =>
    simp [force_nil]
  | cons a t ih =>
    cases t with
    | nil =>
      simp [force_singleton]
    | cons b l =>
      have haS : a ∈ S := hS a (by simp)
      have hbS : b ∈ S := hS b (by simp)
      have htlS : ∀ x ∈ b :: l, x ∈ S := fun x hx => hS x (by simp [hx])
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      have hstep :
          ∑ z ∈ S.filter P, f (force (a :: b :: l) z) =
            (∑ z ∈ S.filter P,
              f (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b)) +
            ∑ z ∈ S.filter P, f (force (b :: l) z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro z _
        rw [force_cons_cons, map_add]
      rw [hstep, ih htlS]
      congr 1
      have hfactor :
          (∑ z ∈ S.filter P,
            f (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b)) =
          (∑ z ∈ S.filter P, ((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0))) *
            f (direction a b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro z _
        rw [map_smul, smul_eq_mul]
      rw [hfactor]
      congr 1
      rw [Finset.sum_sub_distrib]
      have hsum_eq : ∀ y ∈ S,
          (∑ z ∈ S.filter P, if z = y then (1 : ℝ) else 0) = if P y then 1 else 0 := by
        intro y hy
        rw [Finset.sum_ite_eq']
        by_cases hPy : P y
        · simp [Finset.mem_filter, hy, hPy]
        · simp [Finset.mem_filter, hPy]
      rw [hsum_eq b hbS, hsum_eq a haS]

-- Helper: list with both Q and not-Q elements has an adjacent transition pair
private lemma exists_zip_transition {α : Type*} (l : List α) (Q : α → Prop)
    (h1 : ∃ x ∈ l, Q x) (h2 : ∃ y ∈ l, ¬ Q y) :
    ∃ p ∈ l.zip l.tail, (Q p.1 ∧ ¬ Q p.2) ∨ (¬ Q p.1 ∧ Q p.2) := by
  induction l with
  | nil => rcases h1 with ⟨_, h, _⟩; cases h
  | cons a t ih =>
    cases t with
    | nil =>
      rcases h1 with ⟨x, hx, hQx⟩
      rcases h2 with ⟨y, hy, hQy⟩
      simp at hx hy
      subst hx; subst hy
      exact absurd hQx hQy
    | cons b rest =>
      by_cases hQa : Q a
      · by_cases hQb : Q b
        · have h2' : ∃ y ∈ b :: rest, ¬ Q y := by
            rcases h2 with ⟨y, hy, hQy⟩
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact absurd hQa hQy
            · exact ⟨y, hy', hQy⟩
          rcases ih ⟨b, by simp, hQb⟩ h2' with ⟨p, hp, htr⟩
          exact ⟨p, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hp, htr⟩
        · exact ⟨(a, b), by simp, Or.inl ⟨hQa, hQb⟩⟩
      · by_cases hQb : Q b
        · exact ⟨(a, b), by simp, Or.inr ⟨hQa, hQb⟩⟩
        · have h1' : ∃ x ∈ b :: rest, Q x := by
            rcases h1 with ⟨x, hx, hQx⟩
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact absurd hQx hQa
            · exact ⟨x, hx', hQx⟩
          rcases ih h1' ⟨b, by simp, hQb⟩ with ⟨p, hp, htr⟩
          exact ⟨p, by simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hp, htr⟩

-- Helper: every pair in l.zip l.tail has distinct endpoints when IsRope l, and members in l
private lemma mem_of_mem_zip_tail {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.zip l.tail) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    cases t with
    | nil => simp at hp
    | cons b rest =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨by simp, by simp⟩
      · rcases ih hp' with ⟨h1, h2⟩
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private lemma ne_of_mem_zip_tail {γ : List E} (hr : IsRope γ) {p : E × E}
    (hp : p ∈ γ.zip γ.tail) : p.1 ≠ p.2 := by
  induction γ with
  | nil => simp at hp
  | cons a t ih =>
    cases t with
    | nil => simp at hp
    | cons b rest =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hr 0 (by simp)
      · exact ih (isRope_tail hr) hp'

-- Helper: sum of nonnegative real list is > 0 if it contains a > 0 element
private lemma list_sum_pos_of_nonneg_of_exists_pos (l : List ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ x) (hpos : ∃ x ∈ l, 0 < x) : 0 < l.sum := by
  induction l with
  | nil => rcases hpos with ⟨_, h, _⟩; cases h
  | cons a t ih =>
    simp only [List.sum_cons]
    have ha : 0 ≤ a := hnn a (by simp)
    have ht_nn : ∀ x ∈ t, 0 ≤ x := fun x hx => hnn x (by simp [hx])
    have ht_sum : 0 ≤ t.sum := List.sum_nonneg ht_nn
    rcases hpos with ⟨x, hx, hxp⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · linarith
    · have := ih ht_nn ⟨x, hxt, hxp⟩
      linarith

-- Helper: sum of nonnegative real list is 0 implies all elements are 0
private lemma eq_zero_of_mem_of_list_sum_eq_zero (l : List ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ x) (h0 : l.sum = 0) {x : ℝ} (hx : x ∈ l) : x = 0 := by
  by_contra hne
  have hxp : 0 < x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have := list_sum_pos_of_nonneg_of_exists_pos l hnn ⟨x, hx, hxp⟩
  linarith

-- No nontrivial rope has zero force
private lemma length_le_one_of_force_eq_zero {γ' : List E} (hγ' : IsRope γ')
    (h0 : ∀ z, force γ' z = 0) : γ'.length ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hne : γ'[0] ≠ γ'[1] := hγ' 0 hgt
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (γ'[1] - γ'[0])).toLinearMap
  have hf_ne : f γ'[0] ≠ f γ'[1] := by
    intro heq
    have hsub : f (γ'[1] - γ'[0]) = 0 := by rw [map_sub, heq, sub_self]
    have hinn : @inner ℝ E _ (γ'[1] - γ'[0]) (γ'[1] - γ'[0]) = 0 := hsub
    exact hne (sub_eq_zero.mp (inner_self_eq_zero.mp hinn)).symm
  classical
  have hS_ne : γ'.toFinset.Nonempty := ⟨γ'[0], List.mem_toFinset.mpr (List.getElem_mem _)⟩
  obtain ⟨zmax, hzmax_mem, hzmax_le⟩ := Finset.exists_max_image γ'.toFinset f hS_ne
  set m := f zmax
  have hle_all : ∀ z ∈ γ', f z ≤ m := fun z hz => hzmax_le z (List.mem_toFinset.mpr hz)
  have hex_lt : ∃ y ∈ γ', ¬ (f y = m) := by
    by_cases h0m : f γ'[0] = m
    · refine ⟨γ'[1], List.getElem_mem _, fun h1m => hf_ne (h0m.trans h1m.symm)⟩
    · exact ⟨γ'[0], List.getElem_mem _, h0m⟩
  have hsum := sum_linear_force γ' γ'.toFinset (fun x hx => List.mem_toFinset.mpr hx)
    (fun z => f z = m) f
  have hlhs : ∑ z ∈ γ'.toFinset.filter (fun z => f z = m), f (force γ' z) = 0 := by
    simp [h0]
  rw [hlhs] at hsum
  have hterm_nn : ∀ p ∈ γ'.zip γ'.tail,
      0 ≤ ((if f p.2 = m then (1 : ℝ) else 0) - (if f p.1 = m then 1 else 0)) *
        f (direction p.1 p.2) := by
    intro p hp
    rcases mem_of_mem_zip_tail hp with ⟨h1, h2⟩
    have hne_p : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
    have hinv : 0 < ‖p.2 - p.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm))
    have hdir : f (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (f p.2 - f p.1) := by
      simp [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    have hl1 := hle_all p.1 h1
    have hl2 := hle_all p.2 h2
    by_cases hp1 : f p.1 = m <;> by_cases hp2 : f p.2 = m
    · simp [hp1, hp2]
    · simp only [hp1, hp2, ↓reduceIte]
      nlinarith
    · simp only [hp1, hp2, ↓reduceIte]
      nlinarith
    · simp [hp1, hp2]
  obtain ⟨p0, hp0, htr⟩ := exists_zip_transition γ' (fun z => f z = m)
    ⟨zmax, List.mem_toFinset.mp hzmax_mem, rfl⟩ hex_lt
  have hterm_pos :
      0 < ((if f p0.2 = m then (1 : ℝ) else 0) - (if f p0.1 = m then 1 else 0)) *
        f (direction p0.1 p0.2) := by
    rcases mem_of_mem_zip_tail hp0 with ⟨h1, h2⟩
    have hne_p : p0.1 ≠ p0.2 := ne_of_mem_zip_tail hγ' hp0
    have hinv : 0 < ‖p0.2 - p0.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm))
    have hdir : f (direction p0.1 p0.2) = ‖p0.2 - p0.1‖⁻¹ * (f p0.2 - f p0.1) := by
      simp [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    have hl1 := hle_all p0.1 h1
    have hl2 := hle_all p0.2 h2
    rcases htr with ⟨hEq1, hNe2⟩ | ⟨hNe1, hEq2⟩
    · have hlt2 : f p0.2 < m := lt_of_le_of_ne hl2 hNe2
      simp only [hEq1, hNe2, ↓reduceIte]
      nlinarith
    · have hlt1 : f p0.1 < m := lt_of_le_of_ne hl1 hNe1
      simp only [hNe1, hEq2, ↓reduceIte]
      nlinarith
  have hpos := list_sum_pos_of_nonneg_of_exists_pos _
    (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact hterm_nn p hp)
    ⟨_, List.mem_map.mpr ⟨p0, hp0, rfl⟩, hterm_pos⟩
  linarith

-- Consequence 1: Half-Space Lemma
private lemma mem_halfspace_of_force_eq {γ γ' : List E} (hγ' : IsRope γ')
    (hforce : force γ = force γ') (hsupp : ∃ x ∈ γ, force γ x ≠ 0)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) (hγ_le : ∀ x ∈ γ, f x ≤ c) :
    ∀ z ∈ γ', f z ≤ c := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z0, hz0_mem, hz0_gt⟩
  have hS_ne : γ'.toFinset.Nonempty := ⟨z0, List.mem_toFinset.mpr hz0_mem⟩
  obtain ⟨zmax, hzmax_mem, hzmax_le⟩ := Finset.exists_max_image γ'.toFinset f hS_ne
  set m := f zmax
  have hm_gt : c < m := lt_of_lt_of_le hz0_gt (hzmax_le z0 (List.mem_toFinset.mpr hz0_mem))
  have hle_all : ∀ z ∈ γ', f z ≤ m := fun z hz => hzmax_le z (List.mem_toFinset.mpr hz)
  rcases hsupp with ⟨x0, hx0_mem, hx0_ne⟩
  have hx0_mem' : x0 ∈ γ' := by
    by_contra hnotmem
    have h0 := force_eq_zero_of_not_mem hnotmem
    rw [← hforce] at h0
    exact hx0_ne h0
  have hx0_lt : f x0 < m := lt_of_le_of_lt (hγ_le x0 hx0_mem) hm_gt
  have hsum := sum_linear_force γ' γ'.toFinset (fun x hx => List.mem_toFinset.mpr hx)
    (fun z => f z = m) f
  have hlhs : ∑ z ∈ γ'.toFinset.filter (fun z => f z = m), f (force γ' z) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro z hz
    have hzm : f z = m := (Finset.mem_filter.mp hz).2
    have hz_not_γ : z ∉ γ := fun hmem => by linarith [hγ_le z hmem]
    rw [← hforce, force_eq_zero_of_not_mem hz_not_γ, map_zero]
  rw [hlhs] at hsum
  have hterm_nn : ∀ p ∈ γ'.zip γ'.tail,
      0 ≤ ((if f p.2 = m then (1 : ℝ) else 0) - (if f p.1 = m then 1 else 0)) *
        f (direction p.1 p.2) := by
    intro p hp
    rcases mem_of_mem_zip_tail hp with ⟨h1, h2⟩
    have hne_p : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
    have hinv : 0 < ‖p.2 - p.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm))
    have hdir : f (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (f p.2 - f p.1) := by
      simp [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    have hl1 := hle_all p.1 h1
    have hl2 := hle_all p.2 h2
    by_cases hp1 : f p.1 = m <;> by_cases hp2 : f p.2 = m
    · simp [hp1, hp2]
    · simp only [hp1, hp2, ↓reduceIte]; nlinarith
    · simp only [hp1, hp2, ↓reduceIte]; nlinarith
    · simp [hp1, hp2]
  obtain ⟨p0, hp0, htr⟩ := exists_zip_transition γ' (fun z => f z = m)
    ⟨zmax, List.mem_toFinset.mp hzmax_mem, rfl⟩
    ⟨x0, hx0_mem', ne_of_lt hx0_lt⟩
  have hterm_pos :
      0 < ((if f p0.2 = m then (1 : ℝ) else 0) - (if f p0.1 = m then 1 else 0)) *
        f (direction p0.1 p0.2) := by
    rcases mem_of_mem_zip_tail hp0 with ⟨h1, h2⟩
    have hne_p : p0.1 ≠ p0.2 := ne_of_mem_zip_tail hγ' hp0
    have hinv : 0 < ‖p0.2 - p0.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm))
    have hdir : f (direction p0.1 p0.2) = ‖p0.2 - p0.1‖⁻¹ * (f p0.2 - f p0.1) := by
      simp [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    have hl1 := hle_all p0.1 h1
    have hl2 := hle_all p0.2 h2
    rcases htr with ⟨hEq1, hNe2⟩ | ⟨hNe1, hEq2⟩
    · have hlt2 : f p0.2 < m := lt_of_le_of_ne hl2 hNe2
      simp only [hEq1, hNe2, ↓reduceIte]; nlinarith
    · have hlt1 : f p0.1 < m := lt_of_le_of_ne hl1 hNe1
      simp only [hNe1, hEq2, ↓reduceIte]; nlinarith
  have hpos := list_sum_pos_of_nonneg_of_exists_pos _
    (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact hterm_nn p hp)
    ⟨_, List.mem_map.mpr ⟨p0, hp0, rfl⟩, hterm_pos⟩
  linarith

-- Consequence 2: Convex Hull Lemma
private lemma mem_convexHull_of_force_eq {γ γ' : List E} (hγ' : IsRope γ')
    (hforce : force γ = force γ') (hsupp : ∃ x ∈ γ, force γ x ≠ 0) :
    ∀ z ∈ γ', z ∈ convexHull ℝ (γ.toFinset : Set E) := by
  classical
  intro z hz
  by_contra hnot
  have hconv : Convex ℝ (convexHull ℝ (γ.toFinset : Set E)) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (γ.toFinset : Set E)) :=
    Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet _)
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hle : ∀ x ∈ γ, f.toLinearMap x ≤ u := by
    intro x hx
    have hxmem : x ∈ convexHull ℝ (γ.toFinset : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (List.mem_toFinset.mpr hx))
    exact le_of_lt (hlt x hxmem)
  have hzl := mem_halfspace_of_force_eq hγ' hforce hsupp f.toLinearMap u hle z hz
  exact not_lt_of_ge hzl hgt

-- Consequence 3: Boundary-Face Neighbor Lemma
private lemma neighbor_in_face_of_force_zero {γ' : List E} (hγ' : IsRope γ')
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) (hle : ∀ y ∈ γ', f y ≤ c)
    {z : E} (hz_mem : z ∈ γ') (hzc : f z = c) (hfz : f (force γ' z) = 0) :
    ∀ p ∈ γ'.zip γ'.tail, (p.1 = z → f p.2 = c) ∧ (p.2 = z → f p.1 = c) := by
  classical
  have hsum := sum_linear_force γ' γ'.toFinset (fun x hx => List.mem_toFinset.mpr hx)
    (fun y => y = z) f
  have hfilt : γ'.toFinset.filter (fun y => y = z) = {z} := by
    ext y
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hz_mem, h⟩⟩
  rw [hfilt, Finset.sum_singleton, hfz] at hsum
  have hterm_nn : ∀ p ∈ γ'.zip γ'.tail,
      0 ≤ ((if p.2 = z then (1 : ℝ) else 0) - (if p.1 = z then 1 else 0)) *
        f (direction p.1 p.2) := by
    intro p hp
    rcases mem_of_mem_zip_tail hp with ⟨h1, h2⟩
    have hne_p : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
    have hinv : 0 < ‖p.2 - p.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm))
    have hdir : f (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (f p.2 - f p.1) := by
      simp [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    have hl1 := hle p.1 h1
    have hl2 := hle p.2 h2
    by_cases hp1 : p.1 = z <;> by_cases hp2 : p.2 = z
    · exact absurd (hp1.trans hp2.symm) hne_p
    · rw [hp1] at hinv; simp only [hp1, hp2, ↓reduceIte, hzc]; nlinarith
    · rw [hp2] at hinv; simp only [hp1, hp2, ↓reduceIte, hzc]; nlinarith
    · simp [hp1, hp2]
  intro p hp
  have h0 := eq_zero_of_mem_of_list_sum_eq_zero _
    (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      exact hterm_nn q hq)
    hsum.symm (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases mem_of_mem_zip_tail hp with ⟨h1, h2⟩
  have hne_p : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
  have hinv : 0 < ‖p.2 - p.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne_p.symm))
  have hdir : f (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (f p.2 - f p.1) := by
    simp [direction, map_smul, map_sub, smul_eq_mul]
  rw [hdir] at h0
  constructor
  · intro hp1
    have hp2 : p.2 ≠ z := fun h => hne_p (hp1.trans h.symm)
    rw [hp1] at hinv
    simp only [hp1, hp2, ↓reduceIte, hzc] at h0
    nlinarith
  · intro hp2
    have hp1 : p.1 ≠ z := fun h => hne_p (h.trans hp2.symm)
    rw [hp2] at hinv
    simp only [hp1, hp2, ↓reduceIte, hzc] at h0
    nlinarith

-- Face intersection with convex hull equals the exposed edge segment
private lemma mem_segment_of_mem_convexHull_face {γ : List E} {x0 x1 z : E}
    (hx0 : x0 ∈ γ) (hx1 : x1 ∈ γ) (hne : x0 ≠ x1)
    (f : E →ₗ[ℝ] ℝ) (hfx1 : f x1 = f x0)
    (hstrict : ∀ x ∈ γ, x ≠ x0 → x ≠ x1 → f x < f x0)
    (hz_hull : z ∈ convexHull ℝ (γ.toFinset : Set E)) (hfz : f z = f x0) :
    z ∈ segment ℝ x0 x1 := by
  classical
  rw [Finset.mem_convexHull'] at hz_hull
  rcases hz_hull with ⟨w, hw_nn, hw_sum, hw_eq⟩
  have hsum_f : ∑ y ∈ γ.toFinset, w y * (f x0 - f y) = 0 := by
    have h1 : ∑ y ∈ γ.toFinset, w y * f y = f x0 := by
      have := congrArg f hw_eq
      rw [map_sum] at this
      simp only [map_smul, smul_eq_mul] at this
      rw [this, hfz]
    have h2 : ∑ y ∈ γ.toFinset, w y * f x0 = f x0 := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have h3 : ∑ y ∈ γ.toFinset, w y * (f x0 - f y) =
        (∑ y ∈ γ.toFinset, w y * f x0) - (∑ y ∈ γ.toFinset, w y * f y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro y _; ring
    linarith
  have hw_zero : ∀ y ∈ γ.toFinset, y ≠ x0 → y ≠ x1 → w y = 0 := by
    intro y hy hy0 hy1
    have hnn : ∀ u ∈ γ.toFinset, 0 ≤ w u * (f x0 - f u) := by
      intro u hu
      have hu_mem : u ∈ γ := List.mem_toFinset.mp hu
      have hwu := hw_nn u hu
      by_cases h0 : u = x0
      · subst h0; simp
      · by_cases h1 : u = x1
        · subst h1; simp [hfx1]
        · have hlt := hstrict u hu_mem h0 h1
          nlinarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_f y hy
    have hlt := hstrict y (List.mem_toFinset.mp hy) hy0 hy1
    nlinarith
  have hx0_fin : x0 ∈ γ.toFinset := List.mem_toFinset.mpr hx0
  have hx1_fin : x1 ∈ γ.toFinset := List.mem_toFinset.mpr hx1
  have hpair_sub : ({x0, x1} : Finset E) ⊆ γ.toFinset := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hsum_pair : w x0 + w x1 = 1 := by
    have h1 := Finset.sum_subset hpair_sub (fun y hy hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hw_zero y hy hnot.1 hnot.2)
    rw [Finset.sum_pair hne] at h1
    linarith
  have hvec_pair : w x0 • x0 + w x1 • x1 = z := by
    have h1 := Finset.sum_subset (f := fun y => w y • y) hpair_sub (fun y hy hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hw_zero y hy hnot.1 hnot.2, zero_smul])
    rw [Finset.sum_pair hne] at h1
    exact h1.trans hw_eq
  exact ⟨w x0, w x1, hw_nn x0 hx0_fin, hw_nn x1 hx1_fin, hsum_pair, hvec_pair⟩

-- Coordinate properties on a segment
private lemma segment_coord_props {x0 x1 z : E} (hne : x0 ≠ x1) (hz : z ∈ segment ℝ x0 x1) :
    let u := direction x0 x1
    let L := ‖x1 - x0‖
    0 ≤ @inner ℝ E _ u (z - x0) ∧
    @inner ℝ E _ u (z - x0) ≤ L ∧
    z = x0 + (@inner ℝ E _ u (z - x0)) • u := by
  intro u L
  have hu1 : ‖u‖ = 1 := direction_norm_eq_one hne
  have huu : @inner ℝ E _ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hcoord_x1 : @inner ℝ E _ u (x1 - x0) = L := by
    rw [← smul_direction hne, inner_smul_right, huu, mul_one]
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [segment_eq_image'] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, hzeq⟩
  dsimp only at hzeq
  have hzsub : z - x0 = (t * L) • u := by
    have : z - x0 = t • (x1 - x0) := by rw [← hzeq]; abel
    rw [this, ← smul_direction hne, smul_smul]
  have hcoord : @inner ℝ E _ u (z - x0) = t * L := by
    rw [hzsub, inner_smul_right, huu, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoord]; nlinarith
  · rw [hcoord]; nlinarith
  · rw [hcoord, ← hzsub]; abel

private lemma direction_on_segment_of_coord_lt {x0 x1 p q : E} (hne : x0 ≠ x1)
    (hp : p ∈ segment ℝ x0 x1) (hq : q ∈ segment ℝ x0 x1)
    (hlt : @inner ℝ E _ (direction x0 x1) (p - x0) < @inner ℝ E _ (direction x0 x1) (q - x0)) :
    direction p q = direction x0 x1 := by
  set u := direction x0 x1
  have hu1 : ‖u‖ = 1 := direction_norm_eq_one hne
  have hp_eq := (segment_coord_props hne hp).2.2
  have hq_eq := (segment_coord_props hne hq).2.2
  set tp := @inner ℝ E _ u (p - x0)
  set tq := @inner ℝ E _ u (q - x0)
  have hdiff : q - p = (tq - tp) • u := by
    calc q - p = (x0 + tq • u) - (x0 + tp • u) := by rw [← hp_eq, ← hq_eq]
      _ = (tq - tp) • u := by module
  have hpos : 0 < tq - tp := sub_pos.mpr hlt
  have hnorm : ‖q - p‖ = tq - tp := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu1, mul_one]
  unfold direction
  rw [hnorm, hdiff, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

-- Pure list helper: if two distinct indices satisfy p in l, then l.countP p >= 2
private lemma two_le_countP_of_two_indices {α : Type*} (l : List α) (p : α → Bool)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    (hpi : p l[i] = true) (hpj : p l[j] = true) :
    2 ≤ l.countP p := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.countP_cons]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero] at hpi
        simp only [List.getElem_cons_succ] at hpj
        simp only [hpi, ↓reduceIte]
        have h1 : 0 < t.countP p :=
          List.countP_pos_iff.mpr ⟨t[j']'(by simp at hj; omega), List.getElem_mem _, hpj⟩
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hpi hpj
        have h2 := ih (by simp at hi; omega) (by simp at hj; omega) (by omega) hpi hpj
        omega

-- Consequence 4: Exposed-Edge Stripping Lemma
private lemma exposed_edge_strip {x0 x1 : E} {rest γ' : List E}
    (hγ : IsRope (x0 :: x1 :: rest)) (hgen : IsGeneric (x0 :: x1 :: rest))
    (hγ' : IsRope γ') (hred : IsReduced γ')
    (hforce : force (x0 :: x1 :: rest) = force γ')
    (f : E →ₗ[ℝ] ℝ) (hfx1 : f x1 = f x0)
    (hstrict : ∀ x ∈ (x0 :: x1 :: rest), x ≠ x0 → x ≠ x1 → f x < f x0) :
    ∃ γ1 : List E, (γ1 = γ' ∨ γ1 = γ'.reverse) ∧ ∃ rest' : List E, γ1 = x0 :: x1 :: rest' := by
  classical
  set γ := x0 :: x1 :: rest
  have hne : x0 ≠ x1 := hγ 0 (by simp [γ])
  set c := f x0
  set u := direction x0 x1
  set L := ‖x1 - x0‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hu1 : ‖u‖ = 1 := direction_norm_eq_one hne
  have huu : @inner ℝ E _ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have hcoord_x1 : @inner ℝ E _ u (x1 - x0) = L := by
    rw [← smul_direction hne, inner_smul_right, huu, mul_one]
  have hfx0_force : force γ x0 = -u := force_head_of_nodup hgen.1
  have hsupp : ∃ x ∈ γ, force γ x ≠ 0 := by
    refine ⟨x0, by simp [γ], ?_⟩
    rw [hfx0_force, neg_ne_zero]
    exact direction_ne_zero hne
  have hγ_le : ∀ x ∈ γ, f x ≤ c := by
    intro x hx
    by_cases h0 : x = x0
    · subst h0; exact le_refl _
    · by_cases h1 : x = x1
      · subst h1; exact le_of_eq hfx1
      · exact le_of_lt (hstrict x hx h0 h1)
  have hface_force_zero : ∀ {γ_cur : List E}, force γ = force γ_cur →
      ∀ z, f z = c → z ≠ x1 → f (force γ_cur z) = 0 := by
    intro γ_cur hfc z hfz hzx1
    rw [← hfc]
    by_cases hzx0 : z = x0
    · subst hzx0
      rw [hfx0_force, map_neg]
      have hdir : f u = 0 := by
        simp [u, direction, map_smul, map_sub, hfx1, c]
      rw [hdir, neg_zero]
    · have hz_not : z ∉ γ := fun hmem => by linarith [hstrict z hmem hzx0 hzx1]
      rw [force_eq_zero_of_not_mem hz_not, map_zero]
  -- Crossing count = 1 for any rope with the same force and any s in [0, L)
  have hcross : ∀ (γ_cur : List E), IsRope γ_cur → force γ = force γ_cur →
      ∀ s : ℝ, 0 ≤ s → s < L →
      (γ_cur.zip γ_cur.tail).countP
        (fun p => decide ((f p.1 = c ∧ @inner ℝ E _ u (p.1 - x0) ≤ s) ≠
                          (f p.2 = c ∧ @inner ℝ E _ u (p.2 - x0) ≤ s))) = 1 := by
    intro γ_cur hrc hfc s hs0 hsL
    let Ps : E → Prop := fun z => f z = c ∧ @inner ℝ E _ u (z - x0) ≤ s
    have hle_cur : ∀ z ∈ γ_cur, f z ≤ c :=
      mem_halfspace_of_force_eq hrc hfc hsupp f c hγ_le
    have hhull_cur : ∀ z ∈ γ_cur, z ∈ convexHull ℝ (γ.toFinset : Set E) :=
      mem_convexHull_of_force_eq hrc hfc hsupp
    have hseg_of_face : ∀ z ∈ γ_cur, f z = c → z ∈ segment ℝ x0 x1 := fun z hz hfz =>
      mem_segment_of_mem_convexHull_face (by simp [γ]) (by simp [γ]) hne f hfx1 hstrict
        (hhull_cur z hz) hfz
    have hx0_mem_cur : x0 ∈ γ_cur := by
      by_contra hnm
      have h0 := force_eq_zero_of_not_mem hnm
      rw [← hfc, hfx0_force, neg_eq_zero] at h0
      exact direction_ne_zero hne h0
    let g : E →ₗ[ℝ] ℝ := (innerSL ℝ (-u)).toLinearMap
    have hgu : g u = -1 := by
      change @inner ℝ E _ (-u) u = -1
      rw [inner_neg_left, huu]
    have hgnegu : g (-u) = 1 := by
      change @inner ℝ E _ (-u) (-u) = 1
      rw [inner_neg_left, inner_neg_right, neg_neg, huu]
    have hsum := sum_linear_force γ_cur γ_cur.toFinset
      (fun x hx => List.mem_toFinset.mpr hx) Ps g
    have hlhs : ∑ z ∈ γ_cur.toFinset.filter Ps, g (force γ_cur z) = 1 := by
      have hx0_in : x0 ∈ γ_cur.toFinset.filter Ps := by
        rw [Finset.mem_filter, List.mem_toFinset]
        refine ⟨hx0_mem_cur, rfl, ?_⟩
        simp [hs0]
      rw [Finset.sum_eq_single x0]
      · rw [← hfc, hfx0_force]
        exact hgnegu
      · intro z hz hzx0
        have hzPs : Ps z := (Finset.mem_filter.mp hz).2
        have hzx1 : z ≠ x1 := by
          intro h; rw [h] at hzPs; linarith [hzPs.2, hcoord_x1]
        have hz_not : z ∉ γ := fun hmem => by linarith [hstrict z hmem hzx0 hzx1, hzPs.1]
        rw [← hfc, force_eq_zero_of_not_mem hz_not, map_zero]
      · intro hnot; exact absurd hx0_in hnot
    rw [hlhs] at hsum
    have hterm_eq : ∀ p ∈ γ_cur.zip γ_cur.tail,
        ((if Ps p.2 then (1 : ℝ) else 0) - (if Ps p.1 then 1 else 0)) * g (direction p.1 p.2) =
        if decide (Ps p.1 ≠ Ps p.2) then (1 : ℝ) else 0 := by
      intro p hp
      rcases mem_of_mem_zip_tail hp with ⟨h1, h2⟩
      by_cases hp1 : Ps p.1 <;> by_cases hp2 : Ps p.2
      · simp [hp1, hp2]
      · have hp1_seg : p.1 ∈ segment ℝ x0 x1 := hseg_of_face p.1 h1 hp1.1
        have hp1_ne_x1 : p.1 ≠ x1 := by
          intro h; rw [h] at hp1; linarith [hp1.2, hcoord_x1]
        have hfp2 : f p.2 = c :=
          (neighbor_in_face_of_force_zero hrc f c hle_cur h1 hp1.1
            (hface_force_zero hfc p.1 hp1.1 hp1_ne_x1) p hp).1 rfl
        have hp2_seg : p.2 ∈ segment ℝ x0 x1 := hseg_of_face p.2 h2 hfp2
        have hlt_coord : @inner ℝ E _ u (p.1 - x0) < @inner ℝ E _ u (p.2 - x0) := by
          have hgt : s < @inner ℝ E _ u (p.2 - x0) := by
            by_contra hle_s
            push Not at hle_s
            exact hp2 ⟨hfp2, hle_s⟩
          linarith [hp1.2]
        have hdir_eq : direction p.1 p.2 = u :=
          direction_on_segment_of_coord_lt hne hp1_seg hp2_seg hlt_coord
        simp only [hp1, hp2, ↓reduceIte, ne_eq, decide_not, hdir_eq, hgu]
        norm_num
      · have hp2_seg : p.2 ∈ segment ℝ x0 x1 := hseg_of_face p.2 h2 hp2.1
        have hp2_ne_x1 : p.2 ≠ x1 := by
          intro h; rw [h] at hp2; linarith [hp2.2, hcoord_x1]
        have hfp1 : f p.1 = c :=
          (neighbor_in_face_of_force_zero hrc f c hle_cur h2 hp2.1
            (hface_force_zero hfc p.2 hp2.1 hp2_ne_x1) p hp).2 rfl
        have hp1_seg : p.1 ∈ segment ℝ x0 x1 := hseg_of_face p.1 h1 hfp1
        have hlt_coord : @inner ℝ E _ u (p.2 - x0) < @inner ℝ E _ u (p.1 - x0) := by
          have hgt : s < @inner ℝ E _ u (p.1 - x0) := by
            by_contra hle_s
            push Not at hle_s
            exact hp1 ⟨hfp1, hle_s⟩
          linarith [hp2.2]
        have hdir_eq : direction p.1 p.2 = -u := by
          have h21 := direction_on_segment_of_coord_lt hne hp2_seg hp1_seg hlt_coord
          rw [direction_swap] at h21
          exact neg_eq_iff_eq_neg.mp h21
        simp only [hp1, hp2, ↓reduceIte, ne_eq, decide_not, hdir_eq, hgnegu]
        norm_num
      · simp [hp1, hp2]
    have hmap_eq :
        ((γ_cur.zip γ_cur.tail).map fun p =>
          ((if Ps p.2 then (1 : ℝ) else 0) - (if Ps p.1 then 1 else 0)) *
            g (direction p.1 p.2)).sum =
        (((γ_cur.zip γ_cur.tail).countP (fun p => decide (Ps p.1 ≠ Ps p.2)) : ℕ) : ℝ) := by
      have hm : (γ_cur.zip γ_cur.tail).map
          (fun p => ((if Ps p.2 then (1 : ℝ) else 0) - (if Ps p.1 then 1 else 0)) *
            g (direction p.1 p.2)) =
        (γ_cur.zip γ_cur.tail).map (fun p => if decide (Ps p.1 ≠ Ps p.2) then (1 : ℝ) else 0) :=
        List.map_congr_left hterm_eq
      rw [hm]
      clear hm hterm_eq hsum
      induction (γ_cur.zip γ_cur.tail) with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        split_ifs <;> push_cast <;> ring
    rw [hmap_eq] at hsum
    exact Nat.cast_injective (R := ℝ) (by simpa [Ps] using hsum.symm)
  -- Step A: s = 0 shows x0 is an endpoint of γ'
  have hcount0 := hcross γ' hγ' hforce 0 (le_refl 0) hL
  have hx0_mem' : x0 ∈ γ' := by
    by_contra hnm
    have h0 := force_eq_zero_of_not_mem hnm
    rw [← hforce, hfx0_force, neg_eq_zero] at h0
    exact direction_ne_zero hne h0
  have hlen_ge2 : 2 ≤ γ'.length := by
    by_contra hlt
    push Not at hlt
    have hzip : γ'.zip γ'.tail = [] := by
      cases γ' with
      | nil => rfl
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b l => simp at hlt
    rw [hzip] at hcount0
    simp at hcount0
  have hP0_iff : ∀ z ∈ γ', (f z = c ∧ @inner ℝ E _ u (z - x0) ≤ 0) ↔ z = x0 := by
    intro z hz
    constructor
    · rintro ⟨hfz, hcoord_le⟩
      have hseg := mem_segment_of_mem_convexHull_face (by simp [γ]) (by simp [γ]) hne f hfx1
        hstrict (mem_convexHull_of_force_eq hγ' hforce hsupp z hz) hfz
      have hprops := segment_coord_props hne hseg
      have hcoord0 : @inner ℝ E _ u (z - x0) = 0 := le_antisymm hcoord_le hprops.1
      rw [hprops.2.2, hcoord0, zero_smul, add_zero]
    · rintro rfl
      exact ⟨rfl, by simp⟩
  have hend : γ'[0]'(by omega) = x0 ∨ γ'[γ'.length - 1]'(by omega) = x0 := by
    by_contra hneither
    push Not at hneither
    obtain ⟨k, hk_lt, hgk⟩ := List.getElem_of_mem hx0_mem'
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      subst this; exact hneither.1 hgk
    have hk_last : k + 1 < γ'.length := by
      by_contra hge; have : k = γ'.length - 1 := by omega
      subst this; exact hneither.2 hgk
    set pred := fun p : E × E =>
      decide ((f p.1 = c ∧ @inner ℝ E _ u (p.1 - x0) ≤ 0) ≠
              (f p.2 = c ∧ @inner ℝ E _ u (p.2 - x0) ≤ 0))
    have hzip_len : (γ'.zip γ'.tail).length = γ'.length - 1 := by
      simp [List.length_zip, List.length_tail]
    have hzip_get : ∀ (j : ℕ) (hj : j + 1 < γ'.length),
        (γ'.zip γ'.tail)[j]'(by omega) = (γ'[j]'(by omega), γ'[j + 1]'hj) := by
      intro j hj
      simp [List.getElem_zip, List.getElem_tail]
    have hp_km1 : pred ((γ'.zip γ'.tail)[k - 1]'(by omega)) = true := by
      rw [hzip_get (k - 1) (by omega)]
      have heq1 : k - 1 + 1 = k := by omega
      simp only [pred, heq1, hgk, decide_eq_true_eq]
      have hne_adj : γ'[k - 1]'(by omega) ≠ x0 := by
        rw [← hgk]; simpa only [heq1] using hγ' (k - 1) (by omega)
      rw [hP0_iff _ (List.getElem_mem _), hP0_iff _ (by rw [← hgk]; exact List.getElem_mem _)]
      simp [hne_adj]
    have hp_k : pred ((γ'.zip γ'.tail)[k]'(by omega)) = true := by
      rw [hzip_get k hk_last]
      simp only [pred, hgk, decide_eq_true_eq]
      have hne_adj : x0 ≠ γ'[k + 1]'hk_last := by
        rw [← hgk]; exact hγ' k hk_last
      rw [hP0_iff _ (by rw [← hgk]; exact List.getElem_mem _), hP0_iff _ (List.getElem_mem _)]
      simp [hne_adj.symm]
    have h2 := two_le_countP_of_two_indices (γ'.zip γ'.tail) pred (by omega) (by omega)
      (by omega) hp_km1 hp_k
    omega
  -- Orient γ1 so γ1[0] = x0
  let γ1 : List E := if γ'[0]'(by omega) = x0 then γ' else γ'.reverse
  have hγ1_or : γ1 = γ' ∨ γ1 = γ'.reverse := by
    dsimp [γ1]; split_ifs <;> simp
  have hγ1_rope : IsRope γ1 := by
    rcases hγ1_or with h | h <;> rw [h]
    · exact hγ'
    · exact isRope_reverse hγ'
  have hγ1_red : IsReduced γ1 := by
    rcases hγ1_or with h | h <;> rw [h]
    · exact hred
    · exact isReduced_reverse hred
  have hγ1_force : force γ = force γ1 := by
    rcases hγ1_or with h | h <;> rw [h]
    · exact hforce
    · rw [force_reverse]; exact hforce
  have hγ1_len : 2 ≤ γ1.length := by
    rcases hγ1_or with h | h <;> rw [h]
    · exact hlen_ge2
    · rw [List.length_reverse]; exact hlen_ge2
  have hγ1_0 : γ1[0]'(by omega) = x0 := by
    dsimp [γ1]
    split_ifs with h0
    · exact h0
    · rw [List.getElem_reverse]
      have hlast : γ'[γ'.length - 1]'(by omega) = x0 := hend.resolve_left h0
      simpa using hlast
  -- Step B: prove γ1[1] = x1
  have hle1 : ∀ z ∈ γ1, f z ≤ c :=
    mem_halfspace_of_force_eq hγ1_rope hγ1_force hsupp f c hγ_le
  have hhull1 : ∀ z ∈ γ1, z ∈ convexHull ℝ (γ.toFinset : Set E) :=
    mem_convexHull_of_force_eq hγ1_rope hγ1_force hsupp
  have hp01_mem : (γ1[0]'(by omega), γ1[1]'(by omega)) ∈ γ1.zip γ1.tail := by
    have hzip_len : (γ1.zip γ1.tail).length = γ1.length - 1 := by
      simp [List.length_zip, List.length_tail]
    have hget : (γ1.zip γ1.tail)[0]'(by omega) = (γ1[0]'(by omega), γ1[1]'(by omega)) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hget]
    exact List.getElem_mem _
  have hf_g1 : f (γ1[1]'(by omega)) = c := by
    have hnb := neighbor_in_face_of_force_zero hγ1_rope f c hle1
      (by rw [← hγ1_0]; exact List.getElem_mem _) rfl
      (hface_force_zero hγ1_force x0 rfl hne)
      (γ1[0]'(by omega), γ1[1]'(by omega)) hp01_mem
    exact hnb.1 hγ1_0
  have hseg1 : γ1[1]'(by omega) ∈ segment ℝ x0 x1 :=
    mem_segment_of_mem_convexHull_face (by simp [γ]) (by simp [γ]) hne f hfx1 hstrict
      (hhull1 _ (List.getElem_mem _)) hf_g1
  have hγ1_1 : γ1[1]'(by omega) = x1 := by
    by_contra hne1
    have hne01 : x0 ≠ γ1[1]'(by omega) := by
      have h01 := hγ1_rope 0 (by omega)
      rw [hγ1_0] at h01
      exact h01
    have hprops1 := segment_coord_props hne hseg1
    have hc1_pos : (0 : ℝ) < @inner ℝ E _ u (γ1[1]'(by omega) - x0) := by
      rcases lt_or_eq_of_le hprops1.1 with hlt | heq
      · exact hlt
      · exfalso; apply hne01
        have h := hprops1.2.2
        rw [← heq, zero_smul, add_zero] at h
        exact h.symm
    have hc1_lt : @inner ℝ E _ u (γ1[1]'(by omega) - x0) < L := by
      rcases lt_or_eq_of_le hprops1.2.1 with hlt | heq
      · exact hlt
      · exfalso; apply hne1
        have h := hprops1.2.2
        rw [heq, smul_direction hne] at h
        rw [h]; abel
    have hlen3 : 3 ≤ γ1.length := by
      by_contra hlt3
      have hlen2 : γ1.length = 2 := by omega
      set y := γ1[1]'(by omega)
      have hlist2 : γ1 = [x0, y] := by
        refine List.ext_getElem (by simp [hlen2]) ?_
        intro i hi1 hi2
        have hi2' : i < 2 := by simpa using hi2
        interval_cases i
        · simpa using hγ1_0
        · rfl
      have hforce_g1 : force γ1 y = direction x0 y := by
        rw [hlist2, force_cons_cons, force_singleton, add_zero]
        simp [hne01.symm]
      have hnot_γ : y ∉ γ := fun hmem => by
        linarith [hstrict _ hmem hne01.symm hne1, hf_g1]
      have h0 : force γ1 y = 0 := by
        rw [← hγ1_force]
        exact force_eq_zero_of_not_mem hnot_γ
      rw [hforce_g1] at h0
      exact direction_ne_zero hne01 h0
    have hp12_mem : (γ1[1]'(by omega), γ1[2]'(by omega)) ∈ γ1.zip γ1.tail := by
      have hzip_len : (γ1.zip γ1.tail).length = γ1.length - 1 := by
        simp [List.length_zip, List.length_tail]
      have hget : (γ1.zip γ1.tail)[1]'(by omega) = (γ1[1]'(by omega), γ1[2]'(by omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [← hget]
      exact List.getElem_mem _
    have hf_g2 : f (γ1[2]'(by omega)) = c := by
      have hnb := neighbor_in_face_of_force_zero hγ1_rope f c hle1
        (List.getElem_mem _) hf_g1
        (hface_force_zero hγ1_force _ hf_g1 hne1)
        (γ1[1]'(by omega), γ1[2]'(by omega)) hp12_mem
      exact hnb.1 rfl
    have hseg2 : γ1[2]'(by omega) ∈ segment ℝ x0 x1 :=
      mem_segment_of_mem_convexHull_face (by simp [γ]) (by simp [γ]) hne f hfx1 hstrict
        (hhull1 _ (List.getElem_mem _)) hf_g2
    have hprops2 := segment_coord_props hne hseg2
    have hdir01 : direction (γ1[0]'(by omega)) (γ1[1]'(by omega)) = u := by
      rw [hγ1_0]
      exact direction_on_segment_of_coord_lt hne (left_mem_segment ℝ x0 x1) hseg1 (by simpa using hc1_pos)
    have hc2_lt_c1 : @inner ℝ E _ u (γ1[2]'(by omega) - x0) < @inner ℝ E _ u (γ1[1]'(by omega) - x0) := by
      have hne12 : γ1[1]'(by omega) ≠ γ1[2]'(by omega) := hγ1_rope 1 (by omega)
      have hcoord_ne : @inner ℝ E _ u (γ1[2]'(by omega) - x0) ≠ @inner ℝ E _ u (γ1[1]'(by omega) - x0) := by
        intro heq
        apply hne12
        rw [hprops1.2.2, hprops2.2.2, heq]
      rcases lt_or_gt_of_ne hcoord_ne with hlt | hgt
      · exact hlt
      · exfalso
        have hdir12 : direction (γ1[1]'(by omega)) (γ1[2]'(by omega)) = u :=
          direction_on_segment_of_coord_lt hne hseg1 hseg2 hgt
        exact hγ1_red 0 (by omega) (hdir01.trans hdir12.symm)
    set s := @inner ℝ E _ u (γ1[2]'(by omega) - x0)
    have hs0 : 0 ≤ s := hprops2.1
    have hsL : s < L := lt_trans hc2_lt_c1 hc1_lt
    have hcount_s := hcross γ1 hγ1_rope hγ1_force s hs0 hsL
    set pred := fun p : E × E =>
      decide ((f p.1 = c ∧ @inner ℝ E _ u (p.1 - x0) ≤ s) ≠
              (f p.2 = c ∧ @inner ℝ E _ u (p.2 - x0) ≤ s))
    have hzip_len : (γ1.zip γ1.tail).length = γ1.length - 1 := by
      simp [List.length_zip, List.length_tail]
    have h0_true : pred ((γ1.zip γ1.tail)[0]'(by omega)) = true := by
      have hget : (γ1.zip γ1.tail)[0]'(by omega) = (γ1[0]'(by omega), γ1[1]'(by omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hget]
      simp only [pred, hγ1_0, decide_eq_true_eq]
      intro heq
      have hleft : f x0 = c ∧ @inner ℝ E _ u (x0 - x0) ≤ s := ⟨rfl, by simp [hs0]⟩
      have hright : f (γ1[1]'(by omega)) = c ∧ @inner ℝ E _ u (γ1[1]'(by omega) - x0) ≤ s :=
        heq ▸ hleft
      linarith [hright.2]
    have h1_true : pred ((γ1.zip γ1.tail)[1]'(by omega)) = true := by
      have hget : (γ1.zip γ1.tail)[1]'(by omega) = (γ1[1]'(by omega), γ1[2]'(by omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hget]
      simp only [pred, decide_eq_true_eq]
      intro heq
      have hright : f (γ1[2]'(by omega)) = c ∧ @inner ℝ E _ u (γ1[2]'(by omega) - x0) ≤ s :=
        ⟨hf_g2, le_refl s⟩
      have hleft : f (γ1[1]'(by omega)) = c ∧ @inner ℝ E _ u (γ1[1]'(by omega) - x0) ≤ s :=
        heq.symm ▸ hright
      linarith [hleft.2]
    have h2 := two_le_countP_of_two_indices (γ1.zip γ1.tail) pred (by omega) (by omega)
      (by omega) h0_true h1_true
    omega
  refine ⟨γ1, hγ1_or, γ1.drop 2, ?_⟩
  refine List.ext_getElem (by simp; omega) ?_
  intro i hi1 hi2
  match i with
  | 0 => simpa using hγ1_0
  | 1 => simpa using hγ1_1
  | k + 2 => simp [List.getElem_drop, Nat.add_comm]

-- Linear algebra helpers for Collinear / Coplanar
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

private lemma collinear_of_mem_span_one {a b c : E}
    (h : c - a ∈ Submodule.span ℝ ({b - a} : Set E)) :
    Collinear ℝ ({a, b, c} : Set E) := by
  rw [collinear_iff_finrank_le_one]
  have hle : vectorSpan ℝ ({a, b, c} : Set E) ≤ Submodule.span ℝ ({b - a} : Set E) := by
    rw [vectorSpan_def, Submodule.span_le]
    intro v hv
    rcases Set.mem_vsub.mp hv with ⟨p, hp, q, hq, rfl⟩
    have hmem : ∀ x ∈ ({a, b, c} : Set E), x - a ∈ Submodule.span ℝ ({b - a} : Set E) := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · rw [sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact h
    have hsub : p -ᵥ q = (p - a) - (q - a) := by simp [vsub_eq_sub]
    rw [hsub]
    exact Submodule.sub_mem _ (hmem p hp) (hmem q hq)
  calc Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set E))
      ≤ Module.finrank ℝ (Submodule.span ℝ ({b - a} : Set E)) := Submodule.finrank_mono hle
    _ ≤ (({b - a} : Finset E) : Set E).toFinset.card := by
        rw [show ({b - a} : Set E) = ↑({b - a} : Finset E) by simp]
        exact finrank_span_le_card (R := ℝ) (({b - a} : Finset E) : Set E)
    _ ≤ 1 := by
        have htf : (({b - a} : Finset E) : Set E).toFinset = ({b - a} : Finset E) := by
          ext x; simp
        rw [htf]
        simp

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

private noncomputable def basisOfNotCoplanar {a b c d : E}
    (hnc : ¬ Coplanar ℝ ({a, b, c, d} : Set E)) : Module.Basis (Fin 3) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_not_coplanar hnc)
    (by simp [E])

-- Exposed-edge existence for generic ropes of length 2, 3, 4, 5
private lemma exists_exposed_end_edge {γ : List E} (hγ : IsRope γ) (hgen : IsGeneric γ)
    (hlen2 : 2 ≤ γ.length) (hlen5 : γ.length ≤ 5) :
    ∃ γ0 : List E, (γ0 = γ ∨ γ0 = γ.reverse) ∧
      ∃ x0 x1 rest, γ0 = x0 :: x1 :: rest ∧
        ∃ f : E →ₗ[ℝ] ℝ, f x1 = f x0 ∧ ∀ x ∈ γ0, x ≠ x0 → x ≠ x1 → f x < f x0 := by
  match hmatch : γ with
  | [] => simp at hlen2
  | [_] => simp at hlen2
  | [x0, x1] =>
    refine ⟨[x0, x1], Or.inl rfl, x0, x1, [], rfl, 0, rfl, ?_⟩
    intro x hx h0 h1
    simp at hx
    rcases hx with rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
  | [x0, x1, x2] =>
    have hnd := hgen.1
    have hcol := hgen.2.1
    have h01 : x0 ≠ x1 := by
      have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h02 : x0 ≠ x2 := by
      have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h12 : x1 ≠ x2 := by
      have := List.nodup_cons.mp (List.nodup_cons.mp hnd).2; exact fun h => this.1 (by simp [h])
    have hnc : ¬ Collinear ℝ ({x0, x1, x2} : Set E) :=
      hcol x0 (by simp) x1 (by simp) x2 (by simp) h01 h02 h12
    set u := direction x0 x1
    have hu1 : ‖u‖ = 1 := direction_norm_eq_one h01
    have huu : @inner ℝ E _ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu1]; norm_num
    set v := x2 - x0
    set p := v - (@inner ℝ E _ v u) • u
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hnc
      apply collinear_of_mem_span_one
      have hv_eq : x2 - x0 = ((@inner ℝ E _ v u) * ‖x1 - x0‖⁻¹) • (x1 - x0) := by
        have h1 : v = (@inner ℝ E _ v u) • u := sub_eq_zero.mp hp0
        simpa [v, u, direction, smul_smul] using h1
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (-p)).toLinearMap
    refine ⟨[x0, x1, x2], Or.inl rfl, x0, x1, [x2], rfl, f, ?_, ?_⟩
    · have hpu : @inner ℝ E _ p u = 0 := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, huu, mul_one, sub_self]
      have hpx1 : @inner ℝ E _ p (x1 - x0) = 0 := by
        rw [← smul_direction h01, inner_smul_right, hpu, mul_zero]
      have hsub : f x1 - f x0 = 0 := by
        rw [← map_sub]
        change @inner ℝ E _ (-p) (x1 - x0) = 0
        rw [inner_neg_left, hpx1, neg_zero]
      linarith
    · intro x hx hx0 hx1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hx0
      · exact absurd rfl hx1
      · have hpp : 0 < @inner ℝ E _ p p := real_inner_self_pos.mpr hp_ne
        have hpv : @inner ℝ E _ p v = @inner ℝ E _ p p := by
          have hpu : @inner ℝ E _ p u = 0 := by
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, huu, mul_one, sub_self]
          have hpp_eq : @inner ℝ E _ p p = @inner ℝ E _ p v - (@inner ℝ E _ v u) * @inner ℝ E _ p u := by
            conv_lhs => arg 2; rw [show p = v - (@inner ℝ E _ v u) • u from rfl]
            rw [inner_sub_right, inner_smul_right]
          rw [hpu, mul_zero, sub_zero] at hpp_eq
          exact hpp_eq.symm
        have hsub : f x - f x0 = -@inner ℝ E _ p p := by
          rw [← map_sub]
          change @inner ℝ E _ (-p) v = -@inner ℝ E _ p p
          rw [inner_neg_left, hpv]
        linarith
  | [x0, x1, x2, x3] =>
    have hnd := hgen.1
    have hcop := hgen.2.2
    have h01 : x0 ≠ x1 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h02 : x0 ≠ x2 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h03 : x0 ≠ x3 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have hnd1 := (List.nodup_cons.mp hnd).2
    have h12 : x1 ≠ x2 := by have := List.nodup_cons.mp hnd1; exact fun h => this.1 (by simp [h])
    have h13 : x1 ≠ x3 := by have := List.nodup_cons.mp hnd1; exact fun h => this.1 (by simp [h])
    have hnd2 := (List.nodup_cons.mp hnd1).2
    have h23 : x2 ≠ x3 := by have := List.nodup_cons.mp hnd2; exact fun h => this.1 (by simp [h])
    have hnc : ¬ Coplanar ℝ ({x0, x1, x2, x3} : Set E) :=
      hcop x0 (by simp) x1 (by simp) x2 (by simp) x3 (by simp) h01 h02 h03 h12 h13 h23
    let B := basisOfNotCoplanar hnc
    have hB0 : B 0 = x1 - x0 := by
      simp [B, basisOfNotCoplanar, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB1 : B 1 = x2 - x0 := by
      simp [B, basisOfNotCoplanar, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB2 : B 2 = x3 - x0 := by
      simp [B, basisOfNotCoplanar, coe_basisOfLinearIndependentOfCardEqFinrank]
    let f : E →ₗ[ℝ] ℝ := B.constr ℝ ![0, -1, -1]
    have hf1 : f (x1 - x0) = 0 := by rw [← hB0, Module.Basis.constr_basis]; rfl
    have hf2 : f (x2 - x0) = -1 := by rw [← hB1, Module.Basis.constr_basis]; rfl
    have hf3 : f (x3 - x0) = -1 := by rw [← hB2, Module.Basis.constr_basis]; rfl
    refine ⟨[x0, x1, x2, x3], Or.inl rfl, x0, x1, [x2, x3], rfl, f, ?_, ?_⟩
    · rw [map_sub] at hf1; linarith
    · intro x hx hx0 hx1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd rfl hx0
      · exact absurd rfl hx1
      · rw [map_sub] at hf2; linarith
      · rw [map_sub] at hf3; linarith
  | [x0, x1, x2, x3, x4] =>
    have hnd := hgen.1
    have hcop := hgen.2.2
    have h01 : x0 ≠ x1 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h02 : x0 ≠ x2 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h03 : x0 ≠ x3 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have h04 : x0 ≠ x4 := by have := List.nodup_cons.mp hnd; exact fun h => this.1 (by simp [h])
    have hnd1 := (List.nodup_cons.mp hnd).2
    have h12 : x1 ≠ x2 := by have := List.nodup_cons.mp hnd1; exact fun h => this.1 (by simp [h])
    have h13 : x1 ≠ x3 := by have := List.nodup_cons.mp hnd1; exact fun h => this.1 (by simp [h])
    have h14 : x1 ≠ x4 := by have := List.nodup_cons.mp hnd1; exact fun h => this.1 (by simp [h])
    have hnd2 := (List.nodup_cons.mp hnd1).2
    have h23 : x2 ≠ x3 := by have := List.nodup_cons.mp hnd2; exact fun h => this.1 (by simp [h])
    have h24 : x2 ≠ x4 := by have := List.nodup_cons.mp hnd2; exact fun h => this.1 (by simp [h])
    have hnd3 := (List.nodup_cons.mp hnd2).2
    have h34 : x3 ≠ x4 := by have := List.nodup_cons.mp hnd3; exact fun h => this.1 (by simp [h])
    have hnc0123 : ¬ Coplanar ℝ ({x0, x1, x2, x3} : Set E) :=
      hcop x0 (by simp) x1 (by simp) x2 (by simp) x3 (by simp) h01 h02 h03 h12 h13 h23
    have hnc0234 : ¬ Coplanar ℝ ({x0, x2, x3, x4} : Set E) :=
      hcop x0 (by simp) x2 (by simp) x3 (by simp) x4 (by simp) h02 h03 h04 h23 h24 h34
    have hnc0134 : ¬ Coplanar ℝ ({x0, x1, x3, x4} : Set E) :=
      hcop x0 (by simp) x1 (by simp) x3 (by simp) x4 (by simp) h01 h03 h04 h13 h14 h34
    have hnc0124 : ¬ Coplanar ℝ ({x0, x1, x2, x4} : Set E) :=
      hcop x0 (by simp) x1 (by simp) x2 (by simp) x4 (by simp) h01 h02 h04 h12 h14 h24
    have hnc1234 : ¬ Coplanar ℝ ({x1, x2, x3, x4} : Set E) :=
      hcop x1 (by simp) x2 (by simp) x3 (by simp) x4 (by simp) h12 h13 h14 h23 h24 h34
    let B := basisOfNotCoplanar hnc0123
    have hB0 : B 0 = x1 - x0 := by
      simp [B, basisOfNotCoplanar, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB1 : B 1 = x2 - x0 := by
      simp [B, basisOfNotCoplanar, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB2 : B 2 = x3 - x0 := by
      simp [B, basisOfNotCoplanar, coe_basisOfLinearIndependentOfCardEqFinrank]
    set a1 := B.repr (x4 - x0) 0
    set a2 := B.repr (x4 - x0) 1
    set a3 := B.repr (x4 - x0) 2
    have hx4_eq : x4 - x0 = a1 • (x1 - x0) + a2 • (x2 - x0) + a3 • (x3 - x0) := by
      have hrepr := (B.sum_repr (x4 - x0)).symm
      rw [Fin.sum_univ_three] at hrepr
      simpa only [hB0, hB1, hB2, a1, a2, a3, add_assoc] using hrepr
    have ha1_ne : a1 ≠ 0 := by
      intro h0
      apply hnc0234
      apply coplanar_of_mem_span_two
      rw [hx4_eq, h0, zero_smul, zero_add]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have ha2_ne : a2 ≠ 0 := by
      intro h0
      apply hnc0134
      apply coplanar_of_mem_span_two
      rw [hx4_eq, h0, zero_smul, add_zero]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have ha3_ne : a3 ≠ 0 := by
      intro h0
      apply hnc0124
      apply coplanar_of_mem_span_two
      rw [hx4_eq, h0, zero_smul, add_zero]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hsum_ne : a1 + a2 + a3 ≠ 1 := by
      intro h1
      apply hnc1234
      apply coplanar_of_mem_span_two
      have hrel : x4 - x1 = a2 • (x2 - x1) + a3 • (x3 - x1) := by
        have hstep : x4 - x1 = (x4 - x0) - (x1 - x0) := by abel
        rw [hstep, hx4_eq]
        have ha1_eq : a1 = 1 - a2 - a3 := by linarith
        rw [ha1_eq]
        module
      rw [hrel]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    set c0 := a1 + a2 + a3 - 1
    set c1 := -a1
    set c2 := -a2
    set c3 := -a3
    have hc0_ne : c0 ≠ 0 := sub_ne_zero.mpr hsum_ne
    have hc1_ne : c1 ≠ 0 := neg_ne_zero.mpr ha1_ne
    have hc2_ne : c2 ≠ 0 := neg_ne_zero.mpr ha2_ne
    have hc3_ne : c3 ≠ 0 := neg_ne_zero.mpr ha3_ne
    have hmk_f : ∀ v1 v2 v3 : ℝ, ∃ f : E →ₗ[ℝ] ℝ,
        f x1 - f x0 = v1 ∧ f x2 - f x0 = v2 ∧ f x3 - f x0 = v3 ∧
        f x4 - f x0 = a1 * v1 + a2 * v2 + a3 * v3 := by
      intro v1 v2 v3
      let f : E →ₗ[ℝ] ℝ := B.constr ℝ ![v1, v2, v3]
      have hf1 : f (x1 - x0) = v1 := by rw [← hB0, Module.Basis.constr_basis]; rfl
      have hf2 : f (x2 - x0) = v2 := by rw [← hB1, Module.Basis.constr_basis]; rfl
      have hf3 : f (x3 - x0) = v3 := by rw [← hB2, Module.Basis.constr_basis]; rfl
      have hf4 : f (x4 - x0) = a1 * v1 + a2 * v2 + a3 * v3 := by
        rw [hx4_eq, map_add, map_add, map_smul, map_smul, map_smul, hf1, hf2, hf3]
        simp [smul_eq_mul]
      rw [map_sub] at hf1 hf2 hf3 hf4
      exact ⟨f, hf1, hf2, hf3, hf4⟩
    by_cases hcase : c2 < 0 ∨ c3 < 0
    · -- Exposed edge (x0, x1)
      have hv_exists : ∃ v2 v3 : ℝ, v2 < 0 ∧ v3 < 0 ∧ a2 * v2 + a3 * v3 < 0 := by
        rcases hcase with hc2_lt | hc3_lt
        · by_cases hc3_lt : c3 < 0
          · refine ⟨-1, -1, by norm_num, by norm_num, ?_⟩
            dsimp only [c2, c3] at hc2_lt hc3_lt
            linarith
          · have hc3_pos : 0 < c3 := lt_of_le_of_ne (not_lt.mp hc3_lt) hc3_ne.symm
            refine ⟨(1 + c3) / c2, -1, div_neg_of_pos_of_neg (by linarith) hc2_lt, by norm_num, ?_⟩
            have hcalc : a2 * ((1 + c3) / c2) + a3 * (-1) = -1 := by
              have ha2_eq : a2 = -c2 := by dsimp [c2]; ring
              have ha3_eq : a3 = -c3 := by dsimp [c3]; ring
              rw [ha2_eq, ha3_eq]
              field_simp [hc2_ne]
              ring
            linarith
        · by_cases hc2_lt : c2 < 0
          · refine ⟨-1, -1, by norm_num, by norm_num, ?_⟩
            dsimp only [c2, c3] at hc2_lt hc3_lt
            linarith
          · have hc2_pos : 0 < c2 := lt_of_le_of_ne (not_lt.mp hc2_lt) hc2_ne.symm
            refine ⟨-1, (1 + c2) / c3, by norm_num, div_neg_of_pos_of_neg (by linarith) hc3_lt, ?_⟩
            have hcalc : a2 * (-1) + a3 * ((1 + c2) / c3) = -1 := by
              have ha2_eq : a2 = -c2 := by dsimp [c2]; ring
              have ha3_eq : a3 = -c3 := by dsimp [c3]; ring
              rw [ha2_eq, ha3_eq]
              field_simp [hc3_ne]
              ring
            linarith
      rcases hv_exists with ⟨v2, v3, hv2, hv3, hv4⟩
      rcases hmk_f 0 v2 v3 with ⟨f, hf1, hf2, hf3, hf4⟩
      refine ⟨[x0, x1, x2, x3, x4], Or.inl rfl, x0, x1, [x2, x3, x4], rfl, f, ?_, ?_⟩
      · linarith
      · intro x hx hx0 hx1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hx0
        · exact absurd rfl hx1
        · linarith
        · linarith
        · linarith
    · -- Both c2 > 0 and c3 > 0, so c0 < 0 or c1 < 0 => exposed edge (x4, x3) of γ.reverse
      push Not at hcase
      have hc2_pos : 0 < c2 := lt_of_le_of_ne hcase.1 hc2_ne.symm
      have hc3_pos : 0 < c3 := lt_of_le_of_ne hcase.2 hc3_ne.symm
      have hc01 : c0 < 0 ∨ c1 < 0 := by
        by_contra hge
        push Not at hge
        dsimp only [c0, c1, c2, c3] at hge hc2_pos hc3_pos
        linarith
      have hw_exists : ∃ w0 w1 w2 : ℝ, w0 < 0 ∧ w1 < 0 ∧ w2 < 0 ∧
          c0 * w0 + c1 * w1 + c2 * w2 = 0 := by
        rcases hc01 with hc0_lt | hc1_lt
        · by_cases hc1_lt : c1 < 0
          · refine ⟨-1, -1, (c0 + c1) / c2, by norm_num, by norm_num,
              div_neg_of_neg_of_pos (by linarith) hc2_pos, ?_⟩
            field_simp [hc2_ne]; ring
          · have hc1_pos : 0 < c1 := lt_of_le_of_ne (not_lt.mp hc1_lt) hc1_ne.symm
            refine ⟨(c1 + c2) / c0, -1, -1,
              div_neg_of_pos_of_neg (by linarith) hc0_lt, by norm_num, by norm_num, ?_⟩
            field_simp [hc0_ne]; ring
        · by_cases hc0_lt : c0 < 0
          · refine ⟨-1, -1, (c0 + c1) / c2, by norm_num, by norm_num,
              div_neg_of_neg_of_pos (by linarith) hc2_pos, ?_⟩
            field_simp [hc2_ne]; ring
          · have hc0_pos : 0 < c0 := lt_of_le_of_ne (not_lt.mp hc0_lt) hc0_ne.symm
            refine ⟨-1, (c0 + c2) / c1, -1,
              by norm_num, div_neg_of_pos_of_neg (by linarith) hc1_lt, by norm_num, ?_⟩
            field_simp [hc1_ne]; ring
      rcases hw_exists with ⟨w0, w1, w2, hw0, hw1, hw2, hcw⟩
      rcases hmk_f (w1 - w0) (w2 - w0) (-w0) with ⟨f, hf1, hf2, hf3, hf4⟩
      have hf40 : f x4 - f x0 = -w0 := by
        rw [hf4]
        dsimp only [c0, c1, c2] at hcw
        linarith
      refine ⟨[x4, x3, x2, x1, x0], Or.inr rfl, x4, x3, [x2, x1, x0], rfl, f, ?_, ?_⟩
      · linarith
      · intro x hx hx4 hx3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hx4
        · exact absurd rfl hx3
        · linarith
        · linarith
        · linarith
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen5; omega

-- Uniqueness up to reversal for generic ropes of length 2..5
private lemma eq_or_eq_reverse_of_length_le_five :
    ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
    ∀ γ γ' : List E, γ.length = n → IsRope γ → IsRope γ' → IsGeneric γ →
      IsReduced γ' → force γ = force γ' → γ' = γ ∨ γ' = γ.reverse := by
  intro n
  induction n with
  | zero => intro h2; omega
  | succ m ih =>
    intro h2 h5 γ γ' hlen hγ hγ' hgen hred hforce
    obtain ⟨γ0, hγ0_or, x0, x1, rest, hγ0_eq, f, hfx1, hstrict⟩ :=
      exists_exposed_end_edge hγ hgen (by omega) (by omega)
    have hγ0_rope : IsRope γ0 := by
      rcases hγ0_or with rfl | rfl
      · exact hγ
      · exact isRope_reverse hγ
    have hγ0_gen : IsGeneric γ0 := by
      rcases hγ0_or with rfl | rfl
      · exact hgen
      · exact isGeneric_reverse hgen
    have hγ0_force : force γ0 = force γ' := by
      rcases hγ0_or with rfl | rfl
      · exact hforce
      · rw [force_reverse]; exact hforce
    have hγ0_len : γ0.length = m + 1 := by
      rcases hγ0_or with rfl | rfl
      · exact hlen
      · rw [List.length_reverse]; exact hlen
    rw [hγ0_eq] at hγ0_rope hγ0_gen hγ0_force hstrict hγ0_len
    obtain ⟨γ1, hγ1_or, rest', hγ1_eq⟩ :=
      exposed_edge_strip hγ0_rope hγ0_gen hγ' hred hγ0_force f hfx1 hstrict
    have hγ1_rope : IsRope γ1 := by
      rcases hγ1_or with rfl | rfl
      · exact hγ'
      · exact isRope_reverse hγ'
    have hγ1_red : IsReduced γ1 := by
      rcases hγ1_or with rfl | rfl
      · exact hred
      · exact isReduced_reverse hred
    have hγ1_force : force (x0 :: x1 :: rest) = force γ1 := by
      rcases hγ1_or with rfl | rfl
      · exact hγ0_force
      · rw [force_reverse]; exact hγ0_force
    rw [hγ1_eq] at hγ1_rope hγ1_red hγ1_force
    have htail_force : force (x1 :: rest) = force (x1 :: rest') := by
      funext z
      have hz := congrFun hγ1_force z
      rw [force_cons_cons, force_cons_cons] at hz
      exact add_left_cancel hz
    have hγ1_eq_γ0 : γ1 = x0 :: x1 :: rest := by
      rw [hγ1_eq]
      by_cases hm : m = 1
      · have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hγ0_len; omega
        subst hrest_nil
        have h0 : ∀ z, force (x1 :: rest') z = 0 := fun z => by
          rw [← htail_force, force_singleton]
        have hle1 := length_le_one_of_force_eq_zero (isRope_tail hγ1_rope) h0
        have hrest'_nil : rest' = [] := by
          cases rest' with
          | nil => rfl
          | cons _ _ => simp at hle1
        subst hrest'_nil
        rfl
      · have hm2 : 2 ≤ m := by omega
        have hm5 : m ≤ 5 := by omega
        have htail_len : (x1 :: rest).length = m := by simp at hγ0_len ⊢; omega
        have htail_or := ih hm2 hm5 (x1 :: rest) (x1 :: rest') htail_len
          (isRope_tail hγ0_rope) (isRope_tail hγ1_rope)
          (isGeneric_tail hγ0_gen) (isReduced_tail hγ1_red) htail_force
        rcases htail_or with heq | hrev
        · rw [heq]
        · exfalso
          have hnd_tail : (x1 :: rest).Nodup := (isGeneric_tail hγ0_gen).1
          have hrest_ne : rest ≠ [] := by
            intro hnil; rw [hnil] at htail_len; simp at htail_len; omega
          have hlast_mem : rest.getLast hrest_ne ∈ rest := List.getLast_mem hrest_ne
          have hrev_head_aux : ∀ (l : List E) (hl : l ≠ []),
              ((x1 :: l).reverse)[0]'(by simp) = l.getLast hl := by
            intro l
            induction l using List.reverseRecOn with
            | nil => intro h; exact absurd rfl h
            | append_singleton init last _ => intro _; simp
          have hrev_head : ((x1 :: rest).reverse)[0]'(by simp) = rest.getLast hrest_ne :=
            hrev_head_aux rest hrest_ne
          have hhead_eq : (x1 :: rest')[0]'(by simp) = ((x1 :: rest).reverse)[0]'(by simp) := by
            simp [hrev]
          rw [List.getElem_cons_zero, hrev_head] at hhead_eq
          have hx1_not : x1 ∉ rest := (List.nodup_cons.mp hnd_tail).1
          exact hx1_not (hhead_eq ▸ hlast_mem)
    rw [← hγ0_eq] at hγ1_eq_γ0
    rcases hγ0_or with rfl | rfl <;> rcases hγ1_or with rfl | rfl
    · exact Or.inl hγ1_eq_γ0
    · exact Or.inr (by rw [← List.reverse_reverse γ', hγ1_eq_γ0])
    · exact Or.inr hγ1_eq_γ0
    · exact Or.inl (by rw [← List.reverse_reverse γ', hγ1_eq_γ0, List.reverse_reverse])

-- Generic ropes have no self-intersections
private lemma noSelfIntersection_of_isGeneric {γ : List E} (hγ : IsRope γ) (hgen : IsGeneric γ) :
    NoSelfIntersection γ := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hab : γ[i]'(by omega) ≠ γ[i + 1]'(by omega) := hγ i (by omega)
    have hbc : γ[i + 1]'(by omega) ≠ γ[i + 2]'hi := hγ (i + 1) hi
    apply seg_inter_eq_singleton_of_no_hairpin hab hbc
    intro hhair
    have hac : γ[i]'(by omega) ≠ γ[i + 2]'hi := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hgen.1).mp heq
      omega
    have hnc := hgen.2.1 (γ[i]'(by omega)) (List.getElem_mem _)
      (γ[i + 1]'(by omega)) (List.getElem_mem _)
      (γ[i + 2]'hi) (List.getElem_mem _) hab hac hbc
    apply hnc
    have hset : ({γ[i]'(by omega), γ[i + 1]'(by omega), γ[i + 2]'hi} : Set E) =
        {γ[i + 1]'(by omega), γ[i + 2]'hi, γ[i]'(by omega)} := by ext x; simp; tauto
    rw [hset]
    apply collinear_of_mem_span_one
    have hrel : γ[i]'(by omega) - γ[i + 1]'(by omega) =
        (‖γ[i + 1]'(by omega) - γ[i]'(by omega)‖ * ‖γ[i + 2]'hi - γ[i + 1]'(by omega)‖⁻¹) •
          (γ[i + 2]'hi - γ[i + 1]'(by omega)) := by
      have h1 : γ[i + 1]'(by omega) - γ[i]'(by omega) =
          ‖γ[i + 1]'(by omega) - γ[i]'(by omega)‖ • direction (γ[i]'(by omega)) (γ[i + 1]'(by omega)) :=
        (smul_direction hab).symm
      rw [hhair, smul_neg] at h1
      have h2 : γ[i]'(by omega) - γ[i + 1]'(by omega) =
          ‖γ[i + 1]'(by omega) - γ[i]'(by omega)‖ • direction (γ[i + 1]'(by omega)) (γ[i + 2]'hi) := by
        have hneg := congrArg Neg.neg h1
        simp only [neg_sub, neg_neg] at hneg
        exact hneg
      simpa [direction, smul_smul] using h2
    rw [hrel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro i j hi hj hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    set a := γ[i]'(by omega)
    set b := γ[i + 1]'hi
    set c := γ[j]'(by omega)
    set d := γ[j + 1]'hj
    have hne : ∀ {p q : ℕ} (hp : p < γ.length) (hq : q < γ.length), p ≠ q → γ[p]'hp ≠ γ[q]'hq := by
      intro p q hp hq hpq heq
      exact hpq ((List.Nodup.getElem_inj_iff hgen.1).mp heq)
    have hnc := hgen.2.2 a (List.getElem_mem _) b (List.getElem_mem _)
      c (List.getElem_mem _) d (List.getElem_mem _)
      (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
      (hne _ _ (by omega)) (hne _ _ (by omega)) (hne _ _ (by omega))
    apply hnc
    rw [segment_eq_image'] at hxi hxj
    rcases hxi with ⟨t1, _, h1⟩
    rcases hxj with ⟨t2, _, h2⟩
    dsimp only at h1 h2
    by_cases ht2 : t2 = 0
    · have hset : ({a, b, c, d} : Set E) = {a, b, d, c} := by ext y; simp; tauto
      rw [hset]
      apply coplanar_of_mem_span_two
      have hca : c - a = t1 • (b - a) := by
        have hx : a + t1 • (b - a) = c := by rw [h1, ← h2, ht2, zero_smul, add_zero]
        rw [← hx]; abel
      rw [hca]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply coplanar_of_mem_span_two
      have hda : d - a = (t1 / t2) • (b - a) + ((t2 - 1) / t2) • (c - a) := by
        have hx : a + t1 • (b - a) = c + t2 • (d - c) := h1.trans h2.symm
        have hstep : t2 • (d - a) = t1 • (b - a) + (t2 - 1) • (c - a) := by
          have hsub : t2 • (d - c) + (c - a) = t1 • (b - a) := by
            have := congrArg (· - a) hx
            simp only [add_sub_cancel_left] at this
            rw [this]; abel
          have hrew : t2 • (d - a) = t2 • (d - c) + t2 • (c - a) := by module
          rw [hrew]
          have hsub2 : t2 • (d - c) = t1 • (b - a) - (c - a) := eq_sub_of_add_eq hsub
          rw [hsub2]
          module
        have hmul := congrArg (t2⁻¹ • ·) hstep
        simp only [smul_smul, inv_mul_cancel₀ ht2, one_smul, smul_add] at hmul
        rw [hmul]
        simp only [div_eq_inv_mul]
      rw [hda]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end OMA.P_mo_364543_R1_H2

theorem OMA.solution : OMA.R_mo_364543_R1.H2 := by
  intro γ γ' hγ hγ' hgen hred hge3 hle5 hforce
  have hor := OMA.P_mo_364543_R1_H2.eq_or_eq_reverse_of_length_le_five
    γ.length (by omega) hle5 γ γ' rfl hγ hγ' hgen hred hforce
  have hns := OMA.P_mo_364543_R1_H2.noSelfIntersection_of_isGeneric hγ hgen
  rcases hor with rfl | rfl
  · exact hns
  · exact OMA.P_mo_364543_R1_H2.noSelfIntersection_reverse hns
