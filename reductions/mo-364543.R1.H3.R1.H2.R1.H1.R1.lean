import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1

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

private lemma force_head_of_nodup {a b : E} {l : List E} (hnd : (a :: b :: l).Nodup) :
    force (a :: b :: l) a = -direction a b := by
  rw [force_cons_cons]
  have ha_not : a ∉ b :: l := (List.nodup_cons.mp hnd).1
  have hab : a ≠ b := fun h => ha_not (by simp [h])
  rw [force_eq_zero_of_not_mem ha_not]
  simp [hab]

private lemma force_generic_at_zero {γ : List E} (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) :
    force γ γ[0] = direction γ[1] γ[0] := by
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
        rw [smul_neg, ← neg_smul]
        congr 1
        ring
      rw [hterm, add_comm]

private lemma edgeDeg_cons_cons (a b : E) (l : List E) (z : E) :
    edgeDeg (a :: b :: l) z = (if z = a ∨ z = b then 1 else 0) + edgeDeg (b :: l) z := by
  classical
  simp [edgeDeg]

private lemma edgeDeg_append_pair (l : List E) (a b z : E) :
    edgeDeg (l ++ [a, b]) z = edgeDeg (l ++ [a]) z + (if z = a ∨ z = b then 1 else 0) := by
  classical
  induction l with
  | nil => simp [edgeDeg]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, edgeDeg_cons_cons]
      simp [edgeDeg]
    | cons y ys =>
      simp only [List.cons_append, edgeDeg_cons_cons]
      have hih := ih
      simp only [List.cons_append] at hih
      rw [hih]
      omega

private lemma edgeDeg_reverse (γ : List E) (z : E) : edgeDeg γ.reverse z = edgeDeg γ z := by
  classical
  induction γ with
  | nil => simp [edgeDeg]
  | cons a t ih =>
    cases t with
    | nil => simp [edgeDeg]
    | cons b l =>
      rw [List.reverse_cons, edgeDeg_cons_cons]
      have hrev : (b :: l).reverse = l.reverse ++ [b] := List.reverse_cons
      have hcat : (b :: l).reverse ++ [a] = l.reverse ++ [b, a] := by
        rw [hrev, List.append_assoc]; rfl
      rw [hcat, edgeDeg_append_pair, ← hrev, ih]
      have hor : (z = b ∨ z = a) ↔ (z = a ∨ z = b) := or_comm
      simp only [hor]
      omega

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

private lemma sum_linear_force (γ : List E) (S : Finset E) (hS : ∀ x ∈ γ, x ∈ S)
    (P : E → Prop) [DecidablePred P] (f : E →ₗ[ℝ] ℝ) :
    ∑ z ∈ S.filter P, f (force γ z) =
      ((γ.zip γ.tail).map fun p =>
        ((if P p.2 then (1 : ℝ) else 0) - (if P p.1 then 1 else 0)) *
          f (direction p.1 p.2)).sum := by
  induction γ with
  | nil => simp [force_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [force_singleton]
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

private lemma eq_zero_of_mem_of_list_sum_eq_zero (l : List ℝ)
    (hnn : ∀ x ∈ l, 0 ≤ x) (h0 : l.sum = 0) {x : ℝ} (hx : x ∈ l) : x = 0 := by
  by_contra hne
  have hxp : 0 < x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have := list_sum_pos_of_nonneg_of_exists_pos l hnn ⟨x, hx, hxp⟩
  linarith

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

private lemma mem_convexHull_of_force_eq {γ γ' : List E} (hγ' : IsRope γ')
    (hforce : force γ = force γ') (hsupp : ∃ x ∈ γ, force γ x ≠ 0) :
    ∀ z ∈ γ', z ∈ convexHull ℝ {y : E | y ∈ γ} := by
  classical
  have hset : ({y : E | y ∈ γ} : Set E) = (γ.toFinset : Set E) := by ext y; simp
  rw [hset]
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

private lemma mem_segment_of_mem_convexHull_face {γ : List E} {x0 x1 z : E}
    (hx0 : x0 ∈ γ) (hx1 : x1 ∈ γ) (hne : x0 ≠ x1)
    (f : E →ₗ[ℝ] ℝ) (hfx1 : f x1 = f x0)
    (hstrict : ∀ x ∈ γ, x ≠ x0 → x ≠ x1 → f x < f x0)
    (hz_hull : z ∈ convexHull ℝ {y : E | y ∈ γ}) (hfz : f z = f x0) :
    z ∈ segment ℝ x0 x1 := by
  classical
  have hset : ({y : E | y ∈ γ} : Set E) = (γ.toFinset : Set E) := by ext y; simp
  rw [hset, Finset.mem_convexHull'] at hz_hull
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

-- Exposed-edge stripping with degree-1 certificate at x0
private lemma exposed_edge_strip {x0 x1 : E} {rest γ' : List E}
    (hγ : IsRope (x0 :: x1 :: rest)) (hgen : IsGeneric (x0 :: x1 :: rest))
    (hγ' : IsRope γ') (hred : IsReduced γ')
    (hforce : force (x0 :: x1 :: rest) = force γ')
    (f : E →ₗ[ℝ] ℝ) (hfx1 : f x1 = f x0)
    (hstrict : ∀ x ∈ (x0 :: x1 :: rest), x ≠ x0 → x ≠ x1 → f x < f x0) :
    edgeDeg γ' x0 = 1 ∧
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
  have hcross : ∀ (γ_cur : List E), IsRope γ_cur → force γ = force γ_cur →
      ∀ s : ℝ, 0 ≤ s → s < L →
      (γ_cur.zip γ_cur.tail).countP
        (fun p => decide ((f p.1 = c ∧ @inner ℝ E _ u (p.1 - x0) ≤ s) ≠
                          (f p.2 = c ∧ @inner ℝ E _ u (p.2 - x0) ≤ s))) = 1 := by
    intro γ_cur hrc hfc s hs0 hsL
    let Ps : E → Prop := fun z => f z = c ∧ @inner ℝ E _ u (z - x0) ≤ s
    have hle_cur : ∀ z ∈ γ_cur, f z ≤ c :=
      mem_halfspace_of_force_eq hrc hfc hsupp f c hγ_le
    have hhull_cur : ∀ z ∈ γ_cur, z ∈ convexHull ℝ {y : E | y ∈ γ} :=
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
  have hcount0 := hcross γ' hγ' hforce 0 (le_refl 0) hL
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
  have hedgeDeg_x0 : edgeDeg γ' x0 = 1 := by
    have hmap_eq :
        ((γ'.zip γ'.tail).map fun p => if x0 = p.1 ∨ x0 = p.2 then (1 : ℕ) else 0) =
        ((γ'.zip γ'.tail).map fun p =>
          if decide ((f p.1 = c ∧ @inner ℝ E _ u (p.1 - x0) ≤ 0) ≠
                     (f p.2 = c ∧ @inner ℝ E _ u (p.2 - x0) ≤ 0)) then (1 : ℕ) else 0) := by
      apply List.map_congr_left
      intro p hp
      rcases mem_of_mem_zip_tail hp with ⟨h1, h2⟩
      have hnp : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
      simp only [decide_eq_true_eq, hP0_iff p.1 h1, hP0_iff p.2 h2]
      by_cases hp1 : x0 = p.1
      · have hp2 : x0 ≠ p.2 := hp1 ▸ hnp
        simp [hp1, hnp, eq_comm]
      · by_cases hp2 : x0 = p.2
        · simp [hp2, hnp, eq_comm]
        · simp [hp1, hp2, eq_comm]
    have hsum_countP : ∀ (ls : List (E × E)) (pred : E × E → Bool),
        (ls.map fun p => if pred p then (1 : ℕ) else 0).sum = ls.countP pred := by
      intro ls pred
      induction ls with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases pred a <;> simp <;> omega
    rw [edgeDeg, hmap_eq, hsum_countP]
    exact hcount0
  refine ⟨hedgeDeg_x0, ?_⟩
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
  have hle1 : ∀ z ∈ γ1, f z ≤ c :=
    mem_halfspace_of_force_eq hγ1_rope hγ1_force hsupp f c hγ_le
  have hhull1 : ∀ z ∈ γ1, z ∈ convexHull ℝ {y : E | y ∈ γ} :=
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
    · have hv_exists : ∃ v2 v3 : ℝ, v2 < 0 ∧ v3 < 0 ∧ a2 * v2 + a3 * v3 < 0 := by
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
    · push Not at hcase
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

-- Strict linear separation over convex hull for extreme points
private lemma strict_linear_of_mem_convexHull {γ : List E} {L : E →ₗ[ℝ] ℝ} {b : E}
    (hL : ∀ y ∈ γ, y ≠ b → L y < L b) {w : E}
    (hw_ch : w ∈ convexHull ℝ {y : E | y ∈ γ}) (hwb : w ≠ b) :
    L w < L b := by
  classical
  have hset : ({y : E | y ∈ γ} : Set E) = (γ.toFinset : Set E) := by ext y; simp
  rw [hset, Finset.mem_convexHull'] at hw_ch
  rcases hw_ch with ⟨wt, hwt0, hwt1, hw_sum⟩
  have hle : ∀ y ∈ γ.toFinset, wt y * L y ≤ wt y * L b := by
    intro y hy
    by_cases hyb : y = b
    · rw [hyb]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hL y (List.mem_toFinset.mp hy) hyb)) (hwt0 y hy)
  have hex : ∃ y0 ∈ γ.toFinset, wt y0 * L y0 < wt y0 * L b := by
    by_contra hall
    push Not at hall
    have hw_eq_b : w = b := by
      have hbw : b - w = ∑ y ∈ γ.toFinset, wt y • (b - y) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwt1, one_smul, hw_sum]
      have h0 : b - w = 0 := by
        rw [hbw]
        apply Finset.sum_eq_zero
        intro y hy
        by_cases hyb : y = b
        · rw [hyb, sub_self, smul_zero]
        · have hlt := hL y (List.mem_toFinset.mp hy) hyb
          have hge := hall y hy
          have hnn := hwt0 y hy
          have hwy0 : wt y = 0 := by nlinarith
          rw [hwy0, zero_smul]
      exact (sub_eq_zero.mp h0).symm
    exact hwb hw_eq_b
  have hLw : L w = ∑ y ∈ γ.toFinset, wt y * L y := by
    rw [← hw_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro y _; rw [map_smul, smul_eq_mul]
  rw [hLw]
  calc ∑ y ∈ γ.toFinset, wt y * L y
      < ∑ y ∈ γ.toFinset, wt y * L b := Finset.sum_lt_sum hle hex
    _ = (∑ y ∈ γ.toFinset, wt y) * L b := by rw [Finset.sum_mul]
    _ = L b := by rw [hwt1, one_mul]

private lemma narrow_cone_direction_gt {γ : List E} {L : E →ₗ[ℝ] ℝ} {b : E} {c : ℝ}
    (hc : 0 < c)
    (hL_gt : ∀ y ∈ γ, y ≠ b → c < L (direction y b))
    {w : E} (hw_ch : w ∈ convexHull ℝ {y : E | y ∈ γ}) (hwb : w ≠ b) :
    c < L (direction w b) := by
  classical
  have hset : ({y : E | y ∈ γ} : Set E) = (γ.toFinset : Set E) := by ext y; simp
  rw [hset, Finset.mem_convexHull'] at hw_ch
  rcases hw_ch with ⟨wt, hwt0, hwt1, hwt_sum⟩
  have hbw : b - w = ∑ y ∈ γ.toFinset, wt y • (b - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwt1, one_smul, hwt_sum]
  have hnorm_le : ‖b - w‖ ≤ ∑ y ∈ γ.toFinset, wt y * ‖b - y‖ := by
    rw [hbw]
    calc ‖∑ y ∈ γ.toFinset, wt y • (b - y)‖
        ≤ ∑ y ∈ γ.toFinset, ‖wt y • (b - y)‖ := norm_sum_le _ _
      _ = ∑ y ∈ γ.toFinset, wt y * ‖b - y‖ := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwt0 y hy)]
  have hex_pos : ∃ y0 ∈ γ.toFinset, y0 ≠ b ∧ 0 < wt y0 := by
    by_contra hall
    push Not at hall
    have hbw0 : b - w = 0 := by
      rw [hbw]
      apply Finset.sum_eq_zero
      intro y hy
      by_cases hyb : y = b
      · rw [hyb, sub_self, smul_zero]
      · have hle0 := hall y hy hyb
        have hge0 := hwt0 y hy
        have h0 : wt y = 0 := le_antisymm hle0 hge0
        rw [h0, zero_smul]
    exact hwb (sub_eq_zero.mp hbw0).symm
  rcases hex_pos with ⟨y0, hy0_mem, hy0_ne, hy0_pos⟩
  have hL_term_ge : ∀ y ∈ γ.toFinset, c * (wt y * ‖b - y‖) ≤ wt y * L (b - y) := by
    intro y hy
    by_cases hyb : y = b
    · subst hyb; simp
    · have hpos_y : 0 < ‖b - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyb))
      have hgt_y : c < L (direction y b) := hL_gt y (List.mem_toFinset.mp hy) hyb
      have hLdir : L (b - y) = ‖b - y‖ * L (direction y b) := by
        conv_lhs => rw [← smul_direction hyb]
        rw [map_smul, smul_eq_mul]
      rw [hLdir]
      have h1 : c * ‖b - y‖ ≤ ‖b - y‖ * L (direction y b) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (hwt0 y hy)
      linarith
  have hL_term_gt : c * (wt y0 * ‖b - y0‖) < wt y0 * L (b - y0) := by
    have hpos_y : 0 < ‖b - y0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy0_ne))
    have hgt_y : c < L (direction y0 b) := hL_gt y0 (List.mem_toFinset.mp hy0_mem) hy0_ne
    have hLdir : L (b - y0) = ‖b - y0‖ * L (direction y0 b) := by
      conv_lhs => rw [← smul_direction hy0_ne]
      rw [map_smul, smul_eq_mul]
    have hprod_pos : 0 < wt y0 * ‖b - y0‖ := mul_pos hy0_pos hpos_y
    have hstep : c * (wt y0 * ‖b - y0‖) < L (direction y0 b) * (wt y0 * ‖b - y0‖) :=
      mul_lt_mul_of_pos_right hgt_y hprod_pos
    rw [hLdir]
    linarith
  have hsum_lt : c * (∑ y ∈ γ.toFinset, wt y * ‖b - y‖) < L (b - w) := by
    have hL_sum : L (b - w) = ∑ y ∈ γ.toFinset, wt y * L (b - y) := by
      rw [hbw, map_sum]
      apply Finset.sum_congr rfl
      intro y _; rw [map_smul, smul_eq_mul]
    rw [hL_sum, Finset.mul_sum]
    exact Finset.sum_lt_sum hL_term_ge ⟨y0, hy0_mem, hL_term_gt⟩
  have hbw_pos : 0 < ‖b - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwb.symm)
  have hmul_lt : c * ‖b - w‖ < L (b - w) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hc)) hsum_lt
  have hLdir_w : L (direction w b) = ‖b - w‖⁻¹ * L (b - w) := by
    simp only [direction, map_smul, smul_eq_mul]
  rw [hLdir_w]
  have hinv_pos : (0 : ℝ) < ‖b - w‖⁻¹ := inv_pos.mpr hbw_pos
  have h1 := mul_lt_mul_of_pos_left hmul_lt hinv_pos
  have hlhs : ‖b - w‖⁻¹ * (c * ‖b - w‖) = c := by
    field_simp [ne_of_gt hbw_pos]
  linarith

private lemma edges_L_strict_lower_bound (es : List (E × E)) (L : E →ₗ[ℝ] ℝ) (b : E) (c : ℝ)
    (hne : ∀ p ∈ es, p.1 ≠ p.2)
    (hbd : ∀ p ∈ es,
      (b = p.2 → c < L (direction p.1 b)) ∧
      (b = p.1 → c < L (direction p.2 b)))
    (hpos : 0 < (es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum) :
    ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * c <
    L ((es.map fun p =>
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) := by
  classical
  have hge : ∀ (ls : List (E × E)),
      (∀ p ∈ ls, p.1 ≠ p.2) →
      (∀ p ∈ ls, (b = p.2 → c < L (direction p.1 b)) ∧ (b = p.1 → c < L (direction p.2 b))) →
      ((ls.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * c ≤
      L ((ls.map fun p =>
        ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) := by
    intro ls
    induction ls with
    | nil => intros; simp
    | cons p ps ih =>
      intro hne_ls hbd_ls
      have hp_ne := hne_ls p (List.mem_cons_self ..)
      have hp_bd := hbd_ls p (List.mem_cons_self ..)
      have hps_ge := ih (fun q hq => hne_ls q (List.mem_cons_of_mem _ hq))
        (fun q hq => hbd_ls q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, map_add]
      apply add_le_add _ hps_ge
      by_cases h1 : b = p.1
      · have h2 : b ≠ p.2 := h1 ▸ hp_ne
        rw [if_pos (Or.inl h1), if_neg h2, if_pos h1]
        simp only [Nat.cast_one, one_mul, zero_sub, neg_smul, one_smul]
        have hsw : -direction p.1 p.2 = direction p.2 b := by rw [← h1, direction_swap, neg_neg]
        rw [hsw]; exact le_of_lt (hp_bd.2 h1)
      · by_cases h2 : b = p.2
        · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1]
          simp only [Nat.cast_one, one_mul, sub_zero, one_smul, ← h2]
          exact le_of_lt (hp_bd.1 h2)
        · rw [if_neg (by tauto), if_neg h2, if_neg h1]; simp
  induction es with
  | nil => simp at hpos
  | cons p ps ih =>
    have hp_ne := hne p (List.mem_cons_self ..)
    have hp_bd := hbd p (List.mem_cons_self ..)
    have hps_ne : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hps_bd : ∀ q ∈ ps,
        (b = q.2 → c < L (direction q.1 b)) ∧ (b = q.1 → c < L (direction q.2 b)) :=
      fun q hq => hbd q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, map_add] at hpos ⊢
    by_cases h1 : b = p.1
    · have h2 : b ≠ p.2 := h1 ▸ hp_ne
      rw [if_pos (Or.inl h1), if_neg h2, if_pos h1]
      simp only [Nat.cast_one, one_mul, zero_sub, neg_smul, one_smul]
      have hsw : -direction p.1 p.2 = direction p.2 b := by rw [← h1, direction_swap, neg_neg]
      rw [hsw]
      exact add_lt_add_of_lt_of_le (hp_bd.2 h1) (hge ps hps_ne hps_bd)
    · by_cases h2 : b = p.2
      · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1]
        simp only [Nat.cast_one, one_mul, sub_zero, one_smul, ← h2]
        exact add_lt_add_of_lt_of_le (hp_bd.1 h2) (hge ps hps_ne hps_bd)
      · rw [if_neg (by tauto)] at hpos ⊢
        rw [if_neg h2, if_neg h1]
        simp only [Nat.cast_zero, zero_mul, sub_self, zero_smul, map_zero, zero_add] at hpos ⊢
        exact ih hps_ne hps_bd hpos

-- Exact edgeDeg-narrow-cone obstruction
private lemma not_deg_narrow_cone {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) (hforce : force γ = force γ')
    (hch : ∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ})
    {b : E} (hb : γ[0]'(by omega) = b) (hdeg_pos : 0 < edgeDeg γ' b) :
    ¬ ∃ L : E →ₗ[ℝ] ℝ,
      (∀ y ∈ γ, y ≠ b → L y < L b) ∧
      (∀ y ∈ γ, y ≠ b → L (direction (γ[1]'(by omega)) b) < (edgeDeg γ' b : ℝ) * L (direction y b)) := by
  classical
  rintro ⟨L, hL_lt, hL_cone⟩
  have h01 : γ[0]'(by omega) ≠ γ[1]'(by omega) := hγ 0 (by omega)
  have h1b : γ[1]'(by omega) ≠ b := hb ▸ h01.symm
  have hL1_lt : L (γ[1]'(by omega)) < L b := hL_lt (γ[1]'(by omega)) (List.getElem_mem _) h1b
  have hpos1 : (0 : ℝ) < ‖b - γ[1]'(by omega)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h1b.symm))
  have hLdir1_pos : (0 : ℝ) < L (direction (γ[1]'(by omega)) b) := by
    simp only [direction, map_smul, map_sub, smul_eq_mul]
    nlinarith
  have hd_pos : (0 : ℝ) < (edgeDeg γ' b : ℝ) := by exact_mod_cast hdeg_pos
  set c := L (direction (γ[1]'(by omega)) b) / (edgeDeg γ' b : ℝ)
  have hc_pos : 0 < c := div_pos hLdir1_pos hd_pos
  have hL_gt_c : ∀ y ∈ γ, y ≠ b → c < L (direction y b) := by
    intro y hy hyb
    have := hL_cone y hy hyb
    dsimp [c]
    rw [div_lt_iff₀ hd_pos]
    linarith
  have hne_edges : ∀ p ∈ γ'.zip γ'.tail, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' hp
  have hbd : ∀ p ∈ γ'.zip γ'.tail,
      (b = p.2 → c < L (direction p.1 b)) ∧
      (b = p.1 → c < L (direction p.2 b)) := by
    intro p hp
    have hm := mem_of_mem_zip_tail hp
    have hnp := hne_edges p hp
    exact ⟨fun h2 => narrow_cone_direction_gt hc_pos hL_gt_c (hch p.1 hm.1) (h2 ▸ hnp),
           fun h1 => narrow_cone_direction_gt hc_pos hL_gt_c (hch p.2 hm.2) (h1 ▸ hnp.symm)⟩
  have hlt := edges_L_strict_lower_bound (γ'.zip γ'.tail) L b c hne_edges hbd hdeg_pos
  have hforce_b : force γ' b = direction (γ[1]'(by omega)) b := by
    rw [← hforce, ← hb]
    exact force_generic_at_zero hgen hge2
  have hmul_c : (edgeDeg γ' b : ℝ) * c = L (direction (γ[1]'(by omega)) b) := by
    dsimp [c]
    field_simp [ne_of_gt hd_pos]
  change (edgeDeg γ' b : ℝ) * c < L (force γ' b) at hlt
  rw [hforce_b, hmul_c] at hlt
  linarith

-- Universal extreme-point hairpin half-cone bound: 2 * L(w) < L(u1) for every separating L
private lemma hairpin_half_cone_bound {γ γ' : List E} (hγ' : IsRope γ') (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) (hforce : force γ = force γ')
    (hch : ∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ})
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hdeg3 : 3 ≤ edgeDeg γ' γ'[i + 1])
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2])
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) :
    (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1]) := by
  classical
  set a := γ'[i]
  set b := γ'[i + 1]
  set c := γ'[i + 2]
  set l1 := γ'.take i
  set l2 := γ'.drop (i + 3)
  have hsplit : γ' = l1 ++ a :: b :: c :: l2 := by
    have h1 : γ'.take i ++ γ'.drop i = γ' := List.take_append_drop i γ'
    have h2 : γ'.drop i = a :: b :: c :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : i < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons hi]
    rw [← h2, h1]
  have hab : a ≠ b := hγ' i (by omega)
  have hbc : b ≠ c := hγ' (i + 1) hi
  set es1 := (l1 ++ [a]).zip (l1 ++ [a]).tail
  set es2 := (c :: l2).zip l2
  have hzip : γ'.zip γ'.tail = es1 ++ (a, b) :: (b, c) :: es2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (b :: c :: l2)]
    simp [es1, es2]
  have hmem_rem : ∀ p ∈ es1 ++ es2, p ∈ γ'.zip γ'.tail := by
    intro p hp
    rw [hzip]
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hdeg_split : edgeDeg γ' b =
      2 + ((es1 ++ es2).map fun p => if b = p.1 ∨ b = p.2 then 1 else 0).sum := by
    simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    simp only [or_true, true_or, ↓reduceIte]
    omega
  have hrem_pos : 0 < ((es1 ++ es2).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum := by
    omega
  have hforce_split : force γ' b =
      (2 : ℝ) • direction a b +
      ((es1 ++ es2).map fun p =>
        ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum := by
    simp only [force, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    simp only [hab.symm, hbc, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
    rw [← hh]
    module
  have hne_rem : ∀ p ∈ es1 ++ es2, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' (hmem_rem p hp)
  have hbd_rem : ∀ p ∈ es1 ++ es2,
      (b = p.2 → (0 : ℝ) < L (direction p.1 b)) ∧
      (b = p.1 → (0 : ℝ) < L (direction p.2 b)) := by
    intro p hp
    have hm := mem_of_mem_zip_tail (hmem_rem p hp)
    have hnp := hne_rem p hp
    constructor
    · intro h2
      have hne1 : p.1 ≠ b := h2 ▸ hnp
      have hlt1 : L p.1 < L b := strict_linear_of_mem_convexHull hL (hch p.1 hm.1) hne1
      have hpos1 : (0 : ℝ) < ‖b - p.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne1.symm))
      simp only [direction, map_smul, map_sub, smul_eq_mul]
      nlinarith
    · intro h1
      have hne2 : p.2 ≠ b := h1 ▸ hnp.symm
      have hlt2 : L p.2 < L b := strict_linear_of_mem_convexHull hL (hch p.2 hm.2) hne2
      have hpos2 : (0 : ℝ) < ‖b - p.2‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne2.symm))
      simp only [direction, map_smul, map_sub, smul_eq_mul]
      nlinarith
  have hrem_gt := edges_L_strict_lower_bound (es1 ++ es2) L b 0 hne_rem hbd_rem hrem_pos
  simp only [mul_zero] at hrem_gt
  have hforce_b : force γ' b = direction (γ[1]'(by omega)) b := by
    rw [← hforce, ← hb]
    exact force_generic_at_zero hgen hge2
  have hL_eq : L (direction (γ[1]'(by omega)) b) =
      (2 : ℝ) * L (direction a b) +
      L (((es1 ++ es2).map fun p =>
        ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) := by
    rw [← hforce_b, hforce_split, map_add, map_smul, smul_eq_mul]
  linarith

-- Parity of edgeDeg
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

private lemma list_singleton_incident {es : List (E × E)} {b : E}
    (hdeg : (es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum = 1) :
    ∃ p ∈ es, (b = p.1 ∨ b = p.2) ∧
      ((es.map fun q =>
        ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum) =
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2 := by
  classical
  induction es with
  | nil => simp at hdeg
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hdeg ⊢
    by_cases hp : b = p.1 ∨ b = p.2
    · rw [if_pos hp] at hdeg
      have hps0 : (ps.map fun q => if b = q.1 ∨ b = q.2 then (1 : ℕ) else 0).sum = 0 := by omega
      refine ⟨p, List.mem_cons_self .., hp, ?_⟩
      rw [list_zero_incident hps0, add_zero]
    · rw [if_neg hp, zero_add] at hdeg
      obtain ⟨q, hq, hqinc, hqsum⟩ := ih hdeg
      push Not at hp
      refine ⟨q, List.mem_cons_of_mem p hq, hqinc, ?_⟩
      simp [hp.1, hp.2, hqsum]

private lemma list_pair_incident {es : List (E × E)} {b : E}
    (hdeg : (es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum = 2) :
    ∃ p1 ∈ es, ∃ p2 ∈ es, (b = p1.1 ∨ b = p1.2) ∧ (b = p2.1 ∨ b = p2.2) ∧
      ((es.map fun q =>
        ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum) =
      ((if b = p1.2 then (1 : ℝ) else 0) - (if b = p1.1 then 1 else 0)) • direction p1.1 p1.2 +
      ((if b = p2.2 then (1 : ℝ) else 0) - (if b = p2.1 then 1 else 0)) • direction p2.1 p2.2 := by
  classical
  induction es with
  | nil => simp at hdeg
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hdeg ⊢
    by_cases hp : b = p.1 ∨ b = p.2
    · rw [if_pos hp] at hdeg
      have hps1 : (ps.map fun q => if b = q.1 ∨ b = q.2 then (1 : ℕ) else 0).sum = 1 := by omega
      obtain ⟨q, hq, hqinc, hqsum⟩ := list_singleton_incident hps1
      refine ⟨p, List.mem_cons_self .., q, List.mem_cons_of_mem p hq, hp, hqinc, ?_⟩
      rw [hqsum]
    · rw [if_neg hp, zero_add] at hdeg
      obtain ⟨q1, hq1, q2, hq2, hq1inc, hq2inc, hsum⟩ := ih hdeg
      push Not at hp
      refine ⟨q1, List.mem_cons_of_mem p hq1, q2, List.mem_cons_of_mem p hq2, hq1inc, hq2inc, ?_⟩
      simp [hp.1, hp.2, hsum]

-- Unit-vector algebra for degree-4 hairpin: 2w + vp + vq = u1
private lemma deg_four_unit_algebra {w vp vq u1 : E}
    (hw : ‖w‖ = 1) (hvp : ‖vp‖ = 1) (hvq : ‖vq‖ = 1) (hu1 : ‖u1‖ = 1)
    (heq : (2 : ℝ) • w + vp + vq = u1) :
    (1 / 4 : ℝ) ≤ @inner ℝ E _ u1 w ∧
    vp ≠ w ∧ vq ≠ w ∧ vp ≠ u1 ∧ vq ≠ u1 := by
  have hcos : (1 / 4 : ℝ) ≤ @inner ℝ E _ u1 w := by
    have hsub : vp + vq = u1 - (2 : ℝ) • w := by
      rw [← heq]; abel
    have hnorm_le : ‖u1 - (2 : ℝ) • w‖ ≤ 2 := by
      rw [← hsub]
      calc ‖vp + vq‖ ≤ ‖vp‖ + ‖vq‖ := norm_add_le vp vq
        _ = 1 + 1 := by rw [hvp, hvq]
        _ = 2 := by norm_num
    have hsq_le : ‖u1 - (2 : ℝ) • w‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (u1 - (2 : ℝ) • w)]
    have hexp : ‖u1 - (2 : ℝ) • w‖ ^ 2 =
        ‖u1‖ ^ 2 - 2 * @inner ℝ E _ u1 ((2 : ℝ) • w) + ‖(2 : ℝ) • w‖ ^ 2 :=
      norm_sub_sq_real u1 ((2 : ℝ) • w)
    have hnorm2w : ‖(2 : ℝ) • w‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hw, mul_one]
    rw [hu1, hnorm2w, inner_smul_right] at hexp
    linarith
  have hvp_ne_w : vp ≠ w := by
    intro h
    rw [h] at heq
    have h3 : (3 : ℝ) • w = u1 - vq := by
      have : (3 : ℝ) • w + vq = u1 := by
        calc (3 : ℝ) • w + vq = (2 : ℝ) • w + w + vq := by module
          _ = u1 := heq
      rw [← this]; abel
    have hn3 : ‖(3 : ℝ) • w‖ = 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3), hw, mul_one]
    have hle : ‖u1 - vq‖ ≤ 2 := by
      calc ‖u1 - vq‖ ≤ ‖u1‖ + ‖vq‖ := norm_sub_le u1 vq
        _ = 1 + 1 := by rw [hu1, hvq]
        _ = 2 := by norm_num
    rw [← h3, hn3] at hle
    linarith
  have hvq_ne_w : vq ≠ w := by
    intro h
    rw [h] at heq
    have h3 : (3 : ℝ) • w = u1 - vp := by
      have : (3 : ℝ) • w + vp = u1 := by
        calc (3 : ℝ) • w + vp = (2 : ℝ) • w + vp + w := by module
          _ = u1 := heq
      rw [← this]; abel
    have hn3 : ‖(3 : ℝ) • w‖ = 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3), hw, mul_one]
    have hle : ‖u1 - vp‖ ≤ 2 := by
      calc ‖u1 - vp‖ ≤ ‖u1‖ + ‖vp‖ := norm_sub_le u1 vp
        _ = 1 + 1 := by rw [hu1, hvp]
        _ = 2 := by norm_num
    rw [← h3, hn3] at hle
    linarith
  have hvp_ne_u1 : vp ≠ u1 := by
    intro h
    rw [h] at heq
    have h2 : (2 : ℝ) • w = -vq := by
      have h0 : (2 : ℝ) • w + vq = 0 := by
        have h1 := congrArg (· - u1) heq
        simp only [sub_self] at h1
        calc (2 : ℝ) • w + vq = (2 : ℝ) • w + u1 + vq - u1 := by abel
          _ = 0 := h1
      exact eq_neg_of_add_eq_zero_left h0
    have hn2 : ‖(2 : ℝ) • w‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hw, mul_one]
    have hnv : ‖-vq‖ = 1 := by rw [norm_neg, hvq]
    rw [h2, hnv] at hn2
    linarith
  have hvq_ne_u1 : vq ≠ u1 := by
    intro h
    rw [h] at heq
    have h2 : (2 : ℝ) • w = -vp := by
      have h0 : (2 : ℝ) • w + vp = 0 := by
        have h1 := congrArg (· - u1) heq
        simp only [sub_self] at h1
        calc (2 : ℝ) • w + vp = (2 : ℝ) • w + vp + u1 - u1 := by abel
          _ = 0 := h1
      exact eq_neg_of_add_eq_zero_left h0
    have hn2 : ‖(2 : ℝ) • w‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hw, mul_one]
    have hnv : ‖-vp‖ = 1 := by rw [norm_neg, hvp]
    rw [h2, hnv] at hn2
    linarith
  exact ⟨hcos, hvp_ne_w, hvq_ne_w, hvp_ne_u1, hvq_ne_u1⟩

-- Non-coplanar double-hairpin exclusion in γ
private lemma not_both_in_gamma_of_double_hairpin {γ : List E} (hγ : IsRope γ) (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) {a b p : E} (hb : γ[0]'(by omega) = b)
    (hab : a ≠ b) (hpb : p ≠ b)
    (heq : (2 : ℝ) • direction a b + (2 : ℝ) • direction p b = direction (γ[1]'(by omega)) b)
    (hw_ne_u1 : direction a b ≠ direction (γ[1]'(by omega)) b)
    (hp_ne_w : direction p b ≠ direction a b)
    (hp_ne_u1 : direction p b ≠ direction (γ[1]'(by omega)) b) :
    a ∉ γ ∨ p ∉ γ := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨ha_in, hp_in⟩
  have hb_in : b ∈ γ := hb ▸ List.getElem_mem _
  have h1_in : γ[1]'(by omega) ∈ γ := List.getElem_mem _
  have h01 : γ[0]'(by omega) ≠ γ[1]'(by omega) := hγ 0 (by omega)
  have hb1 : b ≠ γ[1]'(by omega) := hb ▸ h01
  have ha1 : a ≠ γ[1]'(by omega) := fun h => hw_ne_u1 (by rw [h])
  have hp1 : p ≠ γ[1]'(by omega) := fun h => hp_ne_u1 (by rw [h])
  have hap : a ≠ p := fun h => hp_ne_w (by rw [h])
  have hnc := hgen.2.2 b hb_in a ha_in p hp_in (γ[1]'(by omega)) h1_in
    hab.symm hpb.symm hb1 hap ha1 hp1
  apply hnc
  apply coplanar_of_mem_span_two
  have hrel : γ[1]'(by omega) - b =
      (2 * ‖b - γ[1]'(by omega)‖ * ‖b - a‖⁻¹) • (a - b) +
      (2 * ‖b - γ[1]'(by omega)‖ * ‖b - p‖⁻¹) • (p - b) := by
    have h1 : b - γ[1]'(by omega) = ‖b - γ[1]'(by omega)‖ • direction (γ[1]'(by omega)) b :=
      (smul_direction hb1.symm).symm
    have hsub1 : γ[1]'(by omega) - b = -(b - γ[1]'(by omega)) := by abel
    have hda : direction a b = -(‖b - a‖⁻¹ • (a - b)) := by
      simp only [direction, ← neg_sub a b, smul_neg]
    have hdp : direction p b = -(‖b - p‖⁻¹ • (p - b)) := by
      simp only [direction, ← neg_sub p b, smul_neg]
    calc γ[1]'(by omega) - b
        = -(b - γ[1]'(by omega)) := hsub1
      _ = -(‖b - γ[1]'(by omega)‖ • direction (γ[1]'(by omega)) b) := congrArg Neg.neg h1
      _ = -(‖b - γ[1]'(by omega)‖ • ((2 : ℝ) • direction a b + (2 : ℝ) • direction p b)) := by rw [← heq]
      _ = -(‖b - γ[1]'(by omega)‖ • ((2 : ℝ) • (-(‖b - a‖⁻¹ • (a - b))) + (2 : ℝ) • (-(‖b - p‖⁻¹ • (p - b))))) := by
            rw [hda, hdp]
      _ = (2 * ‖b - γ[1]'(by omega)‖ * ‖b - a‖⁻¹) • (a - b) +
          (2 * ‖b - γ[1]'(by omega)‖ * ‖b - p‖⁻¹) • (p - b) := by
            simp only [smul_add, smul_neg, smul_smul, neg_add, neg_neg]
            congr 1 <;> congr 1 <;> ring
  rw [hrel]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

-- Closed-loop degree-4 hairpin decomposition
private lemma deg_four_closed_loop_decomp {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) (hforce : force γ = force γ')
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hdeg4 : edgeDeg γ' γ'[i + 1] = 4)
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2])
    (hstart : γ'[0]'(by omega) = γ'[i + 1])
    (hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1]) :
    1 ≤ i ∧ i + 3 < γ'.length ∧
    (2 : ℝ) • direction γ'[i] γ'[i + 1] +
      direction (γ'[1]'(by omega)) γ'[i + 1] +
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] =
      direction (γ[1]'(by omega)) γ'[i + 1] := by
  classical
  set a := γ'[i]
  set b := γ'[i + 1]
  set c := γ'[i + 2]
  have hab : a ≠ b := hγ' i (by omega)
  have hbc : b ≠ c := hγ' (i + 1) hi
  have hi_ge1 : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have ha_eq : a = γ'[0]'(by omega) := by simp [a, hi0]
    exact hab (ha_eq.trans hstart)
  have hi_lt : i + 3 < γ'.length := by
    by_contra hge
    have hi2 : i + 2 = γ'.length - 1 := by omega
    have hc_eq : c = γ'[γ'.length - 1]'(by omega) := by simp [c, hi2]
    exact hbc (hc_eq.trans hend).symm
  refine ⟨hi_ge1, hi_lt, ?_⟩
  set l1 := γ'.take i
  set l2 := γ'.drop (i + 3)
  have hsplit : γ' = l1 ++ a :: b :: c :: l2 := by
    have h1 : γ'.take i ++ γ'.drop i = γ' := List.take_append_drop i γ'
    have h2 : γ'.drop i = a :: b :: c :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : i < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons hi]
    rw [← h2, h1]
  set es1 := (l1 ++ [a]).zip (l1 ++ [a]).tail
  set es2 := (c :: l2).zip l2
  have hzip : γ'.zip γ'.tail = es1 ++ (a, b) :: (b, c) :: es2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (b :: c :: l2)]
    simp [es1, es2]
  -- Extract first edge of es1 as (b, γ'[1])
  have hl1_len : l1.length = i := by simp [l1]; omega
  have hes1_ne : es1 ≠ [] := by
    intro hnil
    have hlen : es1.length = i := by simp [es1, hl1_len]
    rw [hnil] at hlen
    simp at hlen
    omega
  have hes1_head : es1 = (b, γ'[1]'(by omega)) :: es1.tail := by
    have hlen_pos : 0 < es1.length := List.length_pos_of_ne_nil hes1_ne
    have h0 : es1[0]'hlen_pos = (b, γ'[1]'(by omega)) := by
      have hzip_get : (γ'.zip γ'.tail)[0]'(by simp; omega) = (γ'[0]'(by omega), γ'[1]'(by omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      have hzip_es1 : (γ'.zip γ'.tail)[0]'(by simp; omega) = es1[0]'hlen_pos := by
        simp only [hzip, List.getElem_append_left hlen_pos]
      rw [← hzip_es1, hzip_get, hstart]
    conv_lhs => rw [← List.cons_head_tail hes1_ne]
    congr 1
    simpa [List.head_eq_getElem_zero] using h0
  -- Extract last edge of es2 as (γ'[γ'.length - 2], b)
  have hl2_len : l2.length = γ'.length - (i + 3) := by simp [l2]
  have hes2_ne : es2 ≠ [] := by
    intro hnil
    have hlen : es2.length = l2.length := by simp [es2]
    rw [hnil] at hlen
    simp at hlen
    omega
  have hes2_last : es2 = es2.dropLast ++ [(γ'[γ'.length - 2]'(by omega), b)] := by
    have hlen_pos : 0 < es2.length := List.length_pos_of_ne_nil hes2_ne
    have hlast_eq : es2.getLast hes2_ne = (γ'[γ'.length - 2]'(by omega), b) := by
      have hlen_zip : (γ'.zip γ'.tail).length = γ'.length - 1 := by simp
      have hlen_es1 : es1.length = i := by simp [es1, hl1_len]
      have hlen_es2 : es2.length = γ'.length - (i + 3) := by simp [es2, hl2_len]
      have hget_last : (γ'.zip γ'.tail)[γ'.length - 2]'(by omega) =
          (γ'[γ'.length - 2]'(by omega), γ'[γ'.length - 1]'(by omega)) := by
        have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
        simp [List.getElem_zip, List.getElem_tail, e1]
      have hget_es2 : (γ'.zip γ'.tail)[γ'.length - 2]'(by omega) =
          es2[es2.length - 1]'(by omega) := by
        have hge : es1.length ≤ γ'.length - 2 := by omega
        simp only [hzip]
        rw [List.getElem_append_right hge]
        have hsub : γ'.length - 2 - es1.length = (es2.length - 1) + 2 := by omega
        simp only [hsub, List.getElem_cons_succ]
      rw [List.getLast_eq_getElem, ← hget_es2, hget_last, hend]
    conv_lhs => rw [← List.dropLast_append_getLast hes2_ne, hlast_eq]
  -- Now incident count on es1.tail ++ es2.dropLast is 0
  have hdeg_split : edgeDeg γ' b =
      4 + ((es1.tail ++ es2.dropLast).map fun p => if b = p.1 ∨ b = p.2 then 1 else 0).sum := by
    have hzip2 : γ'.zip γ'.tail =
        (b, γ'[1]'(by omega)) :: es1.tail ++ (a, b) :: (b, c) :: (es2.dropLast ++ [(γ'[γ'.length - 2]'(by omega), b)]) := by
      rw [hzip]
      conv_lhs => rw [hes1_head, hes2_last]
    simp only [edgeDeg, hzip2, List.cons_append, List.map_cons, List.map_append, List.map_nil,
      List.sum_cons, List.sum_append, List.sum_nil]
    simp only [true_or, or_true, ↓reduceIte]
    omega
  have hrem0 : ((es1.tail ++ es2.dropLast).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum = 0 := by
    omega
  have hforce_rem0 := list_zero_incident hrem0
  have hne01 : b ≠ γ'[1]'(by omega) := hstart ▸ hγ' 0 (by omega)
  have hne_last : γ'[γ'.length - 2]'(by omega) ≠ b := by
    have h1 := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h1
    exact h1
  have hforce_split : force γ' b =
      (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
      direction (γ'[γ'.length - 2]'(by omega)) b := by
    have hzip2 : γ'.zip γ'.tail =
        (b, γ'[1]'(by omega)) :: es1.tail ++ (a, b) :: (b, c) :: (es2.dropLast ++ [(γ'[γ'.length - 2]'(by omega), b)]) := by
      rw [hzip]
      conv_lhs => rw [hes1_head, hes2_last]
    have hsplit_rem :
        (es1.tail.map fun p =>
          ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum +
        (es2.dropLast.map fun p =>
          ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum = 0 := by
      simpa only [List.map_append, List.sum_append] using hforce_rem0
    simp only [force, hzip2, List.cons_append, List.map_cons, List.map_append, List.map_nil,
      List.sum_cons, List.sum_append, List.sum_nil, add_zero]
    simp only [hab.symm, hbc, hne01, hne_last.symm, ↓reduceIte, sub_zero, zero_sub, one_smul,
      neg_smul]
    rw [← hh, direction_swap (γ'[1]'(by omega)) b, neg_neg]
    have hsum_rearr :
        direction (γ'[1]'(by omega)) b +
          ((es1.tail.map fun p =>
            ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum +
          (direction a b + (direction a b +
            ((es2.dropLast.map fun p =>
              ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum +
            direction (γ'[γ'.length - 2]'(by omega)) b)))) =
        (2 : ℝ) • direction a b + direction (γ'[1]'(by omega)) b +
          direction (γ'[γ'.length - 2]'(by omega)) b +
          ((es1.tail.map fun p =>
            ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum +
          (es2.dropLast.map fun p =>
            ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) := by
      module
    rw [hsum_rearr, hsplit_rem, add_zero]
  have hforce_gamma : force γ' b = direction (γ[1]'(by omega)) b := by
    rw [← hforce, ← hb]
    exact force_generic_at_zero hgen hge2
  exact hforce_split.symm.trans hforce_gamma

-- General degree-4 hairpin decomposition
private lemma deg_four_general_decomp {γ γ' : List E} (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) (hforce : force γ = force γ')
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hdeg4 : edgeDeg γ' γ'[i + 1] = 4)
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2]) :
    ∃ p q : E, p ∈ γ' ∧ q ∈ γ' ∧ p ≠ γ'[i + 1] ∧ q ≠ γ'[i + 1] ∧
      (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction p γ'[i + 1] + direction q γ'[i + 1] =
        direction (γ[1]'(by omega)) γ'[i + 1] := by
  classical
  set a := γ'[i]
  set b := γ'[i + 1]
  set c := γ'[i + 2]
  set l1 := γ'.take i
  set l2 := γ'.drop (i + 3)
  have hsplit : γ' = l1 ++ a :: b :: c :: l2 := by
    have h1 : γ'.take i ++ γ'.drop i = γ' := List.take_append_drop i γ'
    have h2 : γ'.drop i = a :: b :: c :: l2 := by
      rw [List.drop_eq_getElem_cons (by omega : i < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
      congr 1
      rw [List.drop_eq_getElem_cons hi]
    rw [← h2, h1]
  have hab : a ≠ b := hγ' i (by omega)
  have hbc : b ≠ c := hγ' (i + 1) hi
  set es1 := (l1 ++ [a]).zip (l1 ++ [a]).tail
  set es2 := (c :: l2).zip l2
  have hzip : γ'.zip γ'.tail = es1 ++ (a, b) :: (b, c) :: es2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (b :: c :: l2)]
    simp [es1, es2]
  have hmem_rem : ∀ r ∈ es1 ++ es2, r ∈ γ'.zip γ'.tail := by
    intro r hr
    rw [hzip]
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hdeg_split : edgeDeg γ' b =
      2 + ((es1 ++ es2).map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum := by
    simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    simp only [or_true, true_or, ↓reduceIte]
    omega
  have hrem2 : ((es1 ++ es2).map fun r => if b = r.1 ∨ b = r.2 then 1 else 0).sum = 2 := by
    omega
  obtain ⟨r1, hr1, r2, hr2, hr1_inc, hr2_inc, hrem_sum⟩ := list_pair_incident hrem2
  have hr1_zip := hmem_rem r1 hr1
  have hr2_zip := hmem_rem r2 hr2
  have hr1_ne := ne_of_mem_zip_tail hγ' hr1_zip
  have hr2_ne := ne_of_mem_zip_tail hγ' hr2_zip
  have hr1_mem := mem_of_mem_zip_tail hr1_zip
  have hr2_mem := mem_of_mem_zip_tail hr2_zip
  set p := if b = r1.1 then r1.2 else r1.1
  set q := if b = r2.1 then r2.2 else r2.1
  have hp_mem : p ∈ γ' := by dsimp [p]; split_ifs <;> [exact hr1_mem.2; exact hr1_mem.1]
  have hq_mem : q ∈ γ' := by dsimp [q]; split_ifs <;> [exact hr2_mem.2; exact hr2_mem.1]
  have hp_ne : p ≠ b := by
    dsimp [p]; split_ifs with h1
    · exact fun h => hr1_ne (h1.symm.trans h.symm)
    · exact fun h => hr1_ne (h.trans (hr1_inc.resolve_left h1))
  have hq_ne : q ≠ b := by
    dsimp [q]; split_ifs with h1
    · exact fun h => hr2_ne (h1.symm.trans h.symm)
    · exact fun h => hr2_ne (h.trans (hr2_inc.resolve_left h1))
  have hterm1 :
      ((if b = r1.2 then (1 : ℝ) else 0) - (if b = r1.1 then 1 else 0)) • direction r1.1 r1.2 =
      direction p b := by
    dsimp only [p]
    by_cases h1 : b = r1.1
    · have h2 : b ≠ r1.2 := h1 ▸ hr1_ne
      rw [if_pos h1, if_neg h2, if_pos h1]
      simp only [zero_sub, neg_smul, one_smul]
      rw [← h1, direction_swap, neg_neg]
    · have h2 : b = r1.2 := hr1_inc.resolve_left h1
      rw [if_neg h1, if_pos h2, if_neg h1]
      simp only [sub_zero, one_smul, ← h2]
  have hterm2 :
      ((if b = r2.2 then (1 : ℝ) else 0) - (if b = r2.1 then 1 else 0)) • direction r2.1 r2.2 =
      direction q b := by
    dsimp only [q]
    by_cases h1 : b = r2.1
    · have h2 : b ≠ r2.2 := h1 ▸ hr2_ne
      rw [if_pos h1, if_neg h2, if_pos h1]
      simp only [zero_sub, neg_smul, one_smul]
      rw [← h1, direction_swap, neg_neg]
    · have h2 : b = r2.2 := hr2_inc.resolve_left h1
      rw [if_neg h1, if_pos h2, if_neg h1]
      simp only [sub_zero, one_smul, ← h2]
  have hforce_split : force γ' b = (2 : ℝ) • direction a b + direction p b + direction q b := by
    have hf : force γ' b =
        (2 : ℝ) • direction a b +
        ((es1 ++ es2).map fun r =>
          ((if b = r.2 then (1 : ℝ) else 0) - (if b = r.1 then 1 else 0)) • direction r.1 r.2).sum := by
      simp only [force, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      simp only [hab.symm, hbc, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
      rw [← hh]
      module
    rw [hf, hrem_sum, hterm1, hterm2, add_assoc]
  have hforce_gamma : force γ' b = direction (γ[1]'(by omega)) b := by
    rw [← hforce, ← hb]
    exact force_generic_at_zero hgen hge2
  exact ⟨p, q, hp_mem, hq_mem, hp_ne, hq_ne, hforce_split.symm.trans hforce_gamma⟩

private lemma not_head_exposed_of_deg_ge_four {γ γ' : List E} (hge2 : 2 ≤ γ.length)
    (hγ : IsRope γ) (hγ' : IsRope γ') (hgen : IsGeneric γ) (hred : IsReduced γ')
    (hforce : force γ = force γ') {i : ℕ} (hi : i + 2 < γ'.length)
    (hb : γ[0]'(by omega) = γ'[i + 1]) (hdeg4 : 4 ≤ edgeDeg γ' γ'[i + 1]) :
    ¬ ∃ f : E →ₗ[ℝ] ℝ,
      f (γ[1]'(by omega)) = f (γ[0]'(by omega)) ∧
      ∀ x ∈ γ, x ≠ γ[0]'(by omega) → x ≠ γ[1]'(by omega) → f x < f (γ[0]'(by omega)) := by
  rintro ⟨f, hf1, hstrict⟩
  cases γ with
  | nil => simp at hge2
  | cons x0 rest =>
    cases rest with
    | nil => simp at hge2
    | cons x1 tl =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hf1 hstrict hb
      obtain ⟨hdeg1, _⟩ := exposed_edge_strip hγ hgen hγ' hred hforce f hf1 hstrict
      rw [← hb] at hdeg4
      omega

private lemma tail_strip_step {γ γ' : List E} (hge3 : 3 ≤ γ.length)
    (hγ : IsRope γ) (hγ' : IsRope γ') (hgen : IsGeneric γ) (hred : IsReduced γ')
    (hforce : force γ = force γ') {i : ℕ} (hi : i + 2 < γ'.length)
    (hb : γ[0]'(by omega) = γ'[i + 1]) (hdeg4 : 4 ≤ edgeDeg γ' γ'[i + 1])
    (hext : ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1])
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2])
    (f : E →ₗ[ℝ] ℝ)
    (hf_tail : f (γ[γ.length - 2]'(by omega)) = f (γ[γ.length - 1]'(by omega)))
    (hstrict_tail : ∀ x ∈ γ, x ≠ γ[γ.length - 1]'(by omega) → x ≠ γ[γ.length - 2]'(by omega) →
      f x < f (γ[γ.length - 1]'(by omega))) :
    ∃ (γs γ's : List E) (hγs_ge2 : 2 ≤ γs.length) (j : ℕ) (hj : j + 2 < γ's.length),
      γs.length = γ.length - 1 ∧
      IsRope γs ∧ IsRope γ's ∧ IsGeneric γs ∧ IsReduced γ's ∧
      force γs = force γ's ∧
      γs[0]'(by omega) = γ's[j + 1]'(by omega) ∧
      4 ≤ edgeDeg γ's (γ's[j + 1]'(by omega)) ∧
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γs, y ≠ γ's[j + 1]'(by omega) → L y < L (γ's[j + 1]'(by omega))) ∧
      direction (γ's[j]'(by omega)) (γ's[j + 1]'(by omega)) =
        -direction (γ's[j + 1]'(by omega)) (γ's[j + 2]'hj) := by
  classical
  set γr := γ.reverse
  have hγr_len : γr.length = γ.length := List.length_reverse
  have hγr_rope : IsRope γr := isRope_reverse hγ
  have hγr_gen : IsGeneric γr := isGeneric_reverse hgen
  have hγr_force : force γr = force γ' := by rw [force_reverse]; exact hforce
  have hγr_cons : ∃ x0 x1 rest, γr = x0 :: x1 :: rest := by
    cases hgr : γr with
    | nil => rw [hgr] at hγr_len; simp at hγr_len; omega
    | cons x0 tl =>
      cases tl with
      | nil => rw [hgr] at hγr_len; simp at hγr_len; omega
      | cons x1 rest => exact ⟨x0, x1, rest, rfl⟩
  rcases hγr_cons with ⟨x0, x1, rest, hγr_eq⟩
  have hx0_eq : x0 = γ[γ.length - 1]'(by omega) := by
    have h0 : γr[0]'(by omega) = x0 := by simp [hγr_eq]
    rw [← h0, List.getElem_reverse]
    simp
  have hx1_eq : x1 = γ[γ.length - 2]'(by omega) := by
    have h1 : γr[1]'(by omega) = x1 := by simp [hγr_eq]
    rw [← h1, List.getElem_reverse]
    have e1 : γ.length - 1 - 1 = γ.length - 2 := by omega
    simp [e1]
  rw [hγr_eq] at hγr_rope hγr_gen hγr_force
  have hf_rev : f x1 = f x0 := by rw [hx0_eq, hx1_eq]; exact hf_tail
  have hstrict_rev : ∀ x ∈ x0 :: x1 :: rest, x ≠ x0 → x ≠ x1 → f x < f x0 := by
    intro x hx hnx0 hnx1
    have hxγ : x ∈ γ := List.mem_reverse.mp (show x ∈ γr from hγr_eq ▸ hx)
    rw [hx0_eq] at hnx0 ⊢
    rw [hx1_eq] at hnx1
    exact hstrict_tail x hxγ hnx0 hnx1
  obtain ⟨_, γ1, hγ1_or, rest', hγ1_eq⟩ :=
    exposed_edge_strip hγr_rope hγr_gen hγ' hred hγr_force f hf_rev hstrict_rev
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
    · exact hγr_force
    · rw [force_reverse]; exact hγr_force
  have hγ1_deg : edgeDeg γ1 γ'[i + 1] = edgeDeg γ' γ'[i + 1] := by
    rcases hγ1_or with rfl | rfl
    · rfl
    · exact edgeDeg_reverse γ' _
  have hhair1 : ∃ (j : ℕ) (hj : j + 2 < γ1.length),
      γ1[j + 1]'(by omega) = γ'[i + 1] ∧
      direction (γ1[j]'(by omega)) (γ1[j + 1]'(by omega)) =
        -direction (γ1[j + 1]'(by omega)) (γ1[j + 2]'hj) := by
    rcases hγ1_or with rfl | rfl
    · exact ⟨i, hi, rfl, hh⟩
    · set j := γ'.length - 1 - (i + 2)
      have hj : j + 2 < γ'.reverse.length := by simp [j]; omega
      refine ⟨j, hj, ?_, ?_⟩
      · rw [List.getElem_reverse]
        have e1 : γ'.length - 1 - (j + 1) = i + 1 := by omega
        simp [e1]
      · rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
        have e0 : γ'.length - 1 - j = i + 2 := by omega
        have e1 : γ'.length - 1 - (j + 1) = i + 1 := by omega
        have e2 : γ'.length - 1 - (j + 2) = i := by omega
        simp only [e0, e1, e2]
        rw [direction_swap (γ'[i + 1]'(by omega)) (γ'[i + 2]'hi),
            direction_swap (γ'[i]'(by omega)) (γ'[i + 1]'(by omega)), neg_neg]
        exact hh.symm
  rcases hhair1 with ⟨j, hj, hgb1, hhh1⟩
  rw [hγ1_eq] at hγ1_rope hγ1_red hγ1_force hγ1_deg
  have hx0_ne_b : x0 ≠ γ'[i + 1] := by
    rw [hx0_eq, ← hb]
    intro heq
    have hidx := hgen.1.getElem_inj_iff.mp heq
    omega
  have hx1_ne_b : x1 ≠ γ'[i + 1] := by
    rw [hx1_eq, ← hb]
    intro heq
    have hidx := hgen.1.getElem_inj_iff.mp heq
    omega
  have hj_ge1 : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    have h1 : γ1[1]'(by omega) = γ'[i + 1] := by simpa [hj_eq] using hgb1
    have h2 : γ1[1]'(by omega) = x1 := by simp [hγ1_eq]
    exact hx1_ne_b (h2.symm.trans h1)
  set γs := (x1 :: rest).reverse
  set γ's := x1 :: rest'
  have hγs_len : γs.length = γ.length - 1 := by
    have : (x0 :: x1 :: rest).length = γ.length := hγr_eq ▸ hγr_len
    simp only [List.length_cons] at this
    simp [γs]; omega
  have hγs_ge2 : 2 ≤ γs.length := by omega
  have hγs_rope : IsRope γs := isRope_reverse (isRope_tail hγr_rope)
  have hγs_gen : IsGeneric γs := isGeneric_reverse (isGeneric_tail hγr_gen)
  have hγ's_rope : IsRope γ's := isRope_tail hγ1_rope
  have hγ's_red : IsReduced γ's := isReduced_tail hγ1_red
  have hγs_force : force γs = force γ's := by
    rw [force_reverse]
    funext z
    have hz := congrFun hγ1_force z
    rw [force_cons_cons, force_cons_cons] at hz
    exact add_left_cancel hz
  have hγs_deg : edgeDeg γ's γ'[i + 1] = edgeDeg γ' γ'[i + 1] := by
    rw [← hγ1_deg, edgeDeg_cons_cons]
    have hnot_or : ¬ (γ'[i + 1] = x0 ∨ γ'[i + 1] = x1) := by
      push Not; exact ⟨hx0_ne_b.symm, hx1_ne_b.symm⟩
    simp [hnot_or, γ's]
  have hγs_head : γs[0]'(by omega) = γ'[i + 1] := by
    have hmem_last : (x1 :: rest)[(x1 :: rest).length - 1]'(by simp) = γ[0]'(by omega) := by
      have h1 : γr[γ.length - 1]'(by omega) = γ[0]'(by omega) := by
        rw [List.getElem_reverse]; simp
      have h2 : γr[γ.length - 1]'(by omega) = (x0 :: x1 :: rest)[γ.length - 1]'(by rw [← hγr_eq]; omega) := by
        simp [hγr_eq]
      have hlen_r : (x1 :: rest).length = γ.length - 1 := by
        have : (x0 :: x1 :: rest).length = γ.length := hγr_eq ▸ hγr_len
        simp only [List.length_cons] at this ⊢; omega
      have e1 : γ.length - 1 = ((x1 :: rest).length - 1) + 1 := by omega
      rw [← h1, h2]
      simp only [e1, List.getElem_cons_succ]
    dsimp only [γs]
    rw [List.getElem_reverse]
    simpa using hmem_last.trans hb
  have hj'_lt : (j - 1) + 2 < γ's.length := by
    have : γ1.length = γ's.length + 1 := by simp [hγ1_eq, γ's]
    omega
  have hγ's_get : ∀ (k : ℕ) (hk : k < γ's.length),
      γ's[k]'hk = γ1[k + 1]'(by simp only [hγ1_eq, γ's, List.length_cons] at hk ⊢; omega) := by
    intro k hk
    simp [hγ1_eq, γ's]
  have hgb's : γ's[(j - 1) + 1]'(by omega) = γ'[i + 1] := by
    rw [hγ's_get]
    have e1 : j - 1 + 1 + 1 = j + 1 := by omega
    simpa only [e1] using hgb1
  have hhh's : direction (γ's[j - 1]'(by omega)) (γ's[(j - 1) + 1]'(by omega)) =
      -direction (γ's[(j - 1) + 1]'(by omega)) (γ's[(j - 1) + 2]'hj'_lt) := by
    rw [hγ's_get, hγ's_get, hγ's_get]
    have e0 : j - 1 + 1 = j := by omega
    have e1 : j - 1 + 1 + 1 = j + 1 := by omega
    have e2 : j - 1 + 2 + 1 = j + 2 := by omega
    simpa only [e0, e1, e2] using hhh1
  have hext_s : ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γs, y ≠ γ's[(j - 1) + 1]'(by omega) →
      L y < L (γ's[(j - 1) + 1]'(by omega)) := by
    rcases hext with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    intro y hy hyne
    rw [hgb's] at hyne ⊢
    have hyγ : y ∈ γ := by
      have hy1 : y ∈ x1 :: rest := List.mem_reverse.mp hy
      exact List.mem_reverse.mp (show y ∈ γr from hγr_eq ▸ List.mem_cons_of_mem x0 hy1)
    exact hL y hyγ hyne
  exact ⟨γs, γ's, hγs_ge2, j - 1, hj'_lt, hγs_len, hγs_rope, hγ's_rope, hγs_gen, hγ's_red,
    hγs_force, hγs_head.trans hgb's.symm, by rw [hgb's, hγs_deg]; exact hdeg4, hext_s, hhh's⟩

private lemma length_ge_six_of_no_exposed_ends {γ : List E} (hge2 : 2 ≤ γ.length)
    (hγ : IsRope γ) (hgen : IsGeneric γ)
    (hnot_head_exp : ¬ ∃ f : E →ₗ[ℝ] ℝ,
      f (γ[1]'(by omega)) = f (γ[0]'(by omega)) ∧
      ∀ x ∈ γ, x ≠ γ[0]'(by omega) → x ≠ γ[1]'(by omega) → f x < f (γ[0]'(by omega)))
    (hnot_tail_exp : ¬ ∃ f : E →ₗ[ℝ] ℝ,
      f (γ[γ.length - 2]'(by omega)) = f (γ[γ.length - 1]'(by omega)) ∧
      ∀ x ∈ γ, x ≠ γ[γ.length - 1]'(by omega) → x ≠ γ[γ.length - 2]'(by omega) →
        f x < f (γ[γ.length - 1]'(by omega))) :
    6 ≤ γ.length := by
  by_contra hlt6
  have hle5 : γ.length ≤ 5 := by omega
  obtain ⟨γ0, hγ0_or, x0, x1, rest, hγ0_eq, f, hf1, hstrict⟩ :=
    exists_exposed_end_edge hγ hgen hge2 hle5
  rcases hγ0_or with rfl | hrev
  · apply hnot_head_exp
    have hx0 : γ0[0]'(by omega) = x0 := by simp [hγ0_eq]
    have hx1 : γ0[1]'(by omega) = x1 := by simp [hγ0_eq]
    rw [hx0, hx1]
    exact ⟨f, hf1, hstrict⟩
  · apply hnot_tail_exp
    have hrev_eq : γ.reverse = x0 :: x1 :: rest := hrev.symm.trans hγ0_eq
    have hx0 : γ[γ.length - 1]'(by omega) = x0 := by
      have h0 : γ.reverse[0]'(by simp; omega) = x0 := by simp [hrev_eq]
      rw [List.getElem_reverse] at h0
      simpa using h0
    have hx1 : γ[γ.length - 2]'(by omega) = x1 := by
      have h1 : γ.reverse[1]'(by simp; omega) = x1 := by simp [hrev_eq]
      rw [List.getElem_reverse] at h1
      have e1 : γ.length - 1 - 1 = γ.length - 2 := by omega
      simpa [e1] using h1
    rw [hx0, hx1]
    refine ⟨f, hf1, ?_⟩
    intro x hx hx0' hx1'
    exact hstrict x (hrev ▸ List.mem_reverse.mpr hx) hx0' hx1'

private lemma hairpin_dir_ne_u1 {γ γ' : List E} (hγ : IsRope γ) (hge2 : 2 ≤ γ.length)
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hext : ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1])
    (hhalf : ∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1])) :
    direction γ'[i] γ'[i + 1] ≠ direction (γ[1]'(by omega)) γ'[i + 1] := by
  intro heq
  rcases hext with ⟨L, hL⟩
  have h2L := hhalf L hL
  rw [heq] at h2L
  have h01 : γ[0]'(by omega) ≠ γ[1]'(by omega) := hγ 0 (by omega)
  have h1b : γ[1]'(by omega) ≠ γ'[i + 1] := hb ▸ h01.symm
  have hL1 : L (γ[1]'(by omega)) < L γ'[i + 1] := hL _ (List.getElem_mem _) h1b
  have hpos1 : (0 : ℝ) < ‖γ'[i + 1] - γ[1]'(by omega)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h1b.symm))
  have hLu1_pos : (0 : ℝ) < L (direction (γ[1]'(by omega)) γ'[i + 1]) := by
    simp only [direction, map_smul, map_sub, smul_eq_mul]
    nlinarith
  linarith

private lemma deg_four_closed_loop_bundle {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hdeg_eq4 : edgeDeg γ' γ'[i + 1] = 4)
    (hw_ne_u1 : direction γ'[i] γ'[i + 1] ≠ direction (γ[1]'(by omega)) γ'[i + 1])
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2])
    (hstart : γ'[0]'(by omega) = γ'[i + 1]) :
    (1 / 4 : ℝ) ≤ @inner ℝ E _ (direction (γ[1]'(by omega)) γ'[i + 1]) (direction γ'[i] γ'[i + 1]) ∧
    1 ≤ i ∧ i + 3 < γ'.length ∧
    γ'[γ'.length - 1]'(by omega) = γ'[i + 1] ∧
    (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction (γ'[1]'(by omega)) γ'[i + 1] +
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1] ∧
    (direction (γ'[1]'(by omega)) γ'[i + 1] = direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] →
      γ'[i] ∉ γ ∨ γ'[1]'(by omega) ∉ γ) ∧
    2 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)) ∧
    edgeDeg γ' (γ[γ.length - 1]'(by omega)) % 2 = 0 := by
  classical
  have hmod := edgeDeg_mod_two hγ' (by omega) γ'[i + 1]
  rw [hdeg_eq4] at hmod
  have hend : γ'[γ'.length - 1]'(by omega) = γ'[i + 1] := by
    by_contra hne
    simp [hstart, hne] at hmod
  obtain ⟨hi_ge1, hi_lt, h4eq⟩ :=
    deg_four_closed_loop_decomp hγ hγ' hgen (by omega) hforce hi hb hdeg_eq4 hh hstart hend
  have hne01 : γ'[1]'(by omega) ≠ γ'[i + 1] := (hstart ▸ hγ' 0 (by omega)).symm
  have hne_last : γ'[γ'.length - 2]'(by omega) ≠ γ'[i + 1] := by
    have h := hγ' (γ'.length - 2) (by omega)
    have e1 : γ'.length - 2 + 1 = γ'.length - 1 := by omega
    simp only [e1, hend] at h
    exact h
  have h1b : γ[1]'(by omega) ≠ γ'[i + 1] := hb ▸ (hγ 0 (by omega)).symm
  obtain ⟨hcos, hp_ne_w, _, hp_ne_u1, _⟩ :=
    deg_four_unit_algebra (direction_norm_eq_one (hγ' i (by omega)))
      (direction_norm_eq_one hne01) (direction_norm_eq_one hne_last)
      (direction_norm_eq_one h1b) h4eq
  have hdhp : direction (γ'[1]'(by omega)) γ'[i + 1] =
      direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] →
      γ'[i] ∉ γ ∨ γ'[1]'(by omega) ∉ γ := by
    intro hpq
    have h4eq2 : (2 : ℝ) • direction γ'[i] γ'[i + 1] +
        (2 : ℝ) • direction (γ'[1]'(by omega)) γ'[i + 1] =
        direction (γ[1]'(by omega)) γ'[i + 1] := by
      rw [← hpq] at h4eq
      calc (2 : ℝ) • direction γ'[i] γ'[i + 1] +
            (2 : ℝ) • direction (γ'[1]'(by omega)) γ'[i + 1]
          = (2 : ℝ) • direction γ'[i] γ'[i + 1] +
            direction (γ'[1]'(by omega)) γ'[i + 1] +
            direction (γ'[1]'(by omega)) γ'[i + 1] := by module
        _ = direction (γ[1]'(by omega)) γ'[i + 1] := h4eq
    exact not_both_in_gamma_of_double_hairpin hγ hgen (by omega) hb
      (hγ' i (by omega)) hne01 h4eq2 hw_ne_u1 hp_ne_w hp_ne_u1
  have hlast_ne_b : γ[γ.length - 1]'(by omega) ≠ γ'[i + 1] := by
    rw [← hb]
    intro heq
    have hidx := hgen.1.getElem_inj_iff.mp heq
    omega
  have hlast_mod : edgeDeg γ' (γ[γ.length - 1]'(by omega)) % 2 = 0 := by
    have hm := edgeDeg_mod_two hγ' (by omega) (γ[γ.length - 1]'(by omega))
    rw [hstart, hend] at hm
    simp [hlast_ne_b.symm] at hm
    exact hm
  have hlast_pos : 0 < edgeDeg γ' (γ[γ.length - 1]'(by omega)) := by
    by_contra h0
    have hz0 : edgeDeg γ' (γ[γ.length - 1]'(by omega)) = 0 := by omega
    have hf0 : force γ' (γ[γ.length - 1]'(by omega)) = 0 := list_zero_incident hz0
    have hrev_force : force γ (γ[γ.length - 1]'(by omega)) ≠ 0 := by
      rw [← force_reverse]
      have hlast_eq : γ.reverse[0]'(by simp; omega) = γ[γ.length - 1]'(by omega) := by
        rw [List.getElem_reverse]; simp
      rw [← hlast_eq, force_generic_at_zero (isGeneric_reverse hgen) (by simp; omega)]
      exact direction_ne_zero (isRope_reverse hγ 0 (by simp; omega)).symm
    rw [← hforce] at hf0
    exact hrev_force hf0
  have hlast_ge2 : 2 ≤ edgeDeg γ' (γ[γ.length - 1]'(by omega)) := by omega
  exact ⟨hcos, hi_ge1, hi_lt, hend, h4eq, hdhp, hlast_ge2, hlast_mod⟩

private lemma deg_four_interior_bundle {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0]'(by omega) = γ'[i + 1])
    (hdeg_eq4 : edgeDeg γ' γ'[i + 1] = 4)
    (hw_ne_u1 : direction γ'[i] γ'[i + 1] ≠ direction (γ[1]'(by omega)) γ'[i + 1])
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2])
    (hstart : γ'[0]'(by omega) ≠ γ'[i + 1]) :
    (1 / 4 : ℝ) ≤ @inner ℝ E _ (direction (γ[1]'(by omega)) γ'[i + 1]) (direction γ'[i] γ'[i + 1]) ∧
    γ'[γ'.length - 1]'(by omega) ≠ γ'[i + 1] ∧
    (∃ p q : E, p ∈ γ' ∧ q ∈ γ' ∧ p ≠ γ'[i + 1] ∧ q ≠ γ'[i + 1] ∧
      (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction p γ'[i + 1] + direction q γ'[i + 1] =
        direction (γ[1]'(by omega)) γ'[i + 1] ∧
      (direction p γ'[i + 1] = direction q γ'[i + 1] → γ'[i] ∉ γ ∨ p ∉ γ)) := by
  classical
  have hmod := edgeDeg_mod_two hγ' (by omega) γ'[i + 1]
  rw [hdeg_eq4] at hmod
  have hend : γ'[γ'.length - 1]'(by omega) ≠ γ'[i + 1] := by
    intro heq
    simp [hstart, heq] at hmod
  obtain ⟨p, q, hp_mem, hq_mem, hp_ne, hq_ne, h4eq⟩ :=
    deg_four_general_decomp hγ' hgen (by omega) hforce hi hb hdeg_eq4 hh
  have h1b : γ[1]'(by omega) ≠ γ'[i + 1] := hb ▸ (hγ 0 (by omega)).symm
  obtain ⟨hcos, hp_ne_w, _, hp_ne_u1, _⟩ :=
    deg_four_unit_algebra (direction_norm_eq_one (hγ' i (by omega)))
      (direction_norm_eq_one hp_ne) (direction_norm_eq_one hq_ne)
      (direction_norm_eq_one h1b) h4eq
  have hdhp : direction p γ'[i + 1] = direction q γ'[i + 1] → γ'[i] ∉ γ ∨ p ∉ γ := by
    intro hpq
    have h4eq2 : (2 : ℝ) • direction γ'[i] γ'[i + 1] + (2 : ℝ) • direction p γ'[i + 1] =
        direction (γ[1]'(by omega)) γ'[i + 1] := by
      rw [← hpq] at h4eq
      calc (2 : ℝ) • direction γ'[i] γ'[i + 1] + (2 : ℝ) • direction p γ'[i + 1]
          = (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction p γ'[i + 1] +
            direction p γ'[i + 1] := by module
        _ = direction (γ[1]'(by omega)) γ'[i + 1] := h4eq
    exact not_both_in_gamma_of_double_hairpin hγ hgen (by omega) hb
      (hγ' i (by omega)) hp_ne h4eq2 hw_ne_u1 hp_ne_w hp_ne_u1
  exact ⟨hcos, hend, ⟨p, q, hp_mem, hq_mem, hp_ne, hq_ne, h4eq, hdhp⟩⟩

open Classical in
/-- No degree-4 closed-loop hairpin at wide-cone extreme endpoint γ[0] after iterated tail stripping. -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum = 4 →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[1]'(by omega)) = L γ'[i + 1] ∧
        ∀ y ∈ γ, y ≠ γ'[i + 1] → y ≠ γ[1]'(by omega) → L y < L γ'[i + 1]) →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[γ.length - 2]'(by omega)) = L (γ[γ.length - 1]'(by omega)) ∧
        ∀ y ∈ γ, y ≠ γ[γ.length - 1]'(by omega) → y ≠ γ[γ.length - 2]'(by omega) →
          L y < L (γ[γ.length - 1]'(by omega))) →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
        (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1])) →
      (1 / 4 : ℝ) ≤ @inner ℝ E _ (direction (γ[1]'(by omega)) γ'[i + 1]) (direction γ'[i] γ'[i + 1]) →
      1 ≤ i → i + 3 < γ'.length →
      γ'[0]'(by omega) = γ'[i + 1] → γ'[γ'.length - 1]'(by omega) = γ'[i + 1] →
      (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction (γ'[1]'(by omega)) γ'[i + 1] +
        direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1] →
      (direction (γ'[1]'(by omega)) γ'[i + 1] = direction (γ'[γ'.length - 2]'(by omega)) γ'[i + 1] →
        γ'[i] ∉ γ ∨ γ'[1]'(by omega) ∉ γ) →
      2 ≤ ((γ'.zip γ'.tail).map fun p =>
        if γ[γ.length - 1]'(by omega) = p.1 ∨ γ[γ.length - 1]'(by omega) = p.2 then 1 else 0).sum →
      ((γ'.zip γ'.tail).map fun p =>
        if γ[γ.length - 1]'(by omega) = p.1 ∨ γ[γ.length - 1]'(by omega) = p.2 then 1 else 0).sum % 2 = 0 →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No degree-4 interior-only hairpin at wide-cone extreme endpoint γ[0] after iterated tail stripping. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum = 4 →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[1]'(by omega)) = L γ'[i + 1] ∧
        ∀ y ∈ γ, y ≠ γ'[i + 1] → y ≠ γ[1]'(by omega) → L y < L γ'[i + 1]) →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[γ.length - 2]'(by omega)) = L (γ[γ.length - 1]'(by omega)) ∧
        ∀ y ∈ γ, y ≠ γ[γ.length - 1]'(by omega) → y ≠ γ[γ.length - 2]'(by omega) →
          L y < L (γ[γ.length - 1]'(by omega))) →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
        (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1])) →
      (1 / 4 : ℝ) ≤ @inner ℝ E _ (direction (γ[1]'(by omega)) γ'[i + 1]) (direction γ'[i] γ'[i + 1]) →
      γ'[0]'(by omega) ≠ γ'[i + 1] → γ'[γ'.length - 1]'(by omega) ≠ γ'[i + 1] →
      (∃ p q : E, p ∈ γ' ∧ q ∈ γ' ∧ p ≠ γ'[i + 1] ∧ q ≠ γ'[i + 1] ∧
        (2 : ℝ) • direction γ'[i] γ'[i + 1] + direction p γ'[i + 1] + direction q γ'[i + 1] =
          direction (γ[1]'(by omega)) γ'[i + 1] ∧
        (direction p γ'[i + 1] = direction q γ'[i + 1] → γ'[i] ∉ γ ∨ p ∉ γ)) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No hairpin of degree at least 5 at wide-cone extreme endpoint γ[0] after iterated tail stripping. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      5 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[1]'(by omega)) = L γ'[i + 1] ∧
        ∀ y ∈ γ, y ≠ γ'[i + 1] → y ≠ γ[1]'(by omega) → L y < L γ'[i + 1]) →
      (¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[γ.length - 2]'(by omega)) = L (γ[γ.length - 1]'(by omega)) ∧
        ∀ y ∈ γ, y ≠ γ[γ.length - 1]'(by omega) → y ≠ γ[γ.length - 2]'(by omega) →
          L y < L (γ[γ.length - 1]'(by omega))) →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (¬ ∃ L : E →ₗ[ℝ] ℝ,
        (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) ∧
        (∀ y ∈ γ, y ≠ γ'[i + 1] →
          L (direction (γ[1]'(by omega)) γ'[i + 1]) <
            ((((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then (1 : ℕ) else 0).sum : ℕ) : ℝ) *
              L (direction y γ'[i + 1]))) →
      (∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
        (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1])) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3
  have main_core : ∀ n : ℕ, ∀ γ γ' : List E, γ.length = n → ∀ (hge2 : 2 ≤ γ.length),
      IsRope γ → IsRope γ' → IsGeneric γ → IsReduced γ' →
      force γ = force γ' →
      ∀ (i : ℕ) (hi : i + 2 < γ'.length),
        γ[0]'(by omega) = γ'[i + 1] →
        4 ≤ edgeDeg γ' γ'[i + 1] →
        (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
        direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2] := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro γ γ' hn hge2 hγ hγ' hgen hred hforce i hi hb hdeg4 hext hh
      have hsupp : ∃ x ∈ γ, force γ x ≠ 0 := by
        refine ⟨γ[0]'(by omega), List.getElem_mem _, ?_⟩
        rw [force_generic_at_zero hgen hge2]
        exact direction_ne_zero (hγ 0 (by omega)).symm
      have hch : ∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ} :=
        mem_convexHull_of_force_eq hγ' hforce hsupp
      have hnot_head_exp :=
        not_head_exposed_of_deg_ge_four hge2 hγ hγ' hgen hred hforce hi hb hdeg4
      have hnot_tail_exp : ¬ ∃ f : E →ₗ[ℝ] ℝ,
          f (γ[γ.length - 2]'(by omega)) = f (γ[γ.length - 1]'(by omega)) ∧
          ∀ x ∈ γ, x ≠ γ[γ.length - 1]'(by omega) → x ≠ γ[γ.length - 2]'(by omega) →
            f x < f (γ[γ.length - 1]'(by omega)) := by
        rintro ⟨f, hf_tail, hstrict_tail⟩
        have hge3 : 3 ≤ γ.length := by
          by_contra hlt3
          have hlen2 : γ.length = 2 := by omega
          apply hnot_head_exp
          refine ⟨0, rfl, ?_⟩
          intro x hx hx0 hx1
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          have hk2 : k = 0 ∨ k = 1 := by omega
          rcases hk2 with rfl | rfl
          · exact absurd rfl hx0
          · exact absurd rfl hx1
        obtain ⟨γs, γ's, hge2_s, j, hj, hlen_s, hγs, hγ's, hgens, hreds, hfs, hbs, hdegs, hexts, hhs⟩ :=
          tail_strip_step hge3 hγ hγ' hgen hred hforce hi hb hdeg4 hext hh f hf_tail hstrict_tail
        exact ih γs.length (by omega) γs γ's rfl hge2_s hγs hγ's hgens hreds hfs j hj hbs hdegs hexts hhs
      have hge6 := length_ge_six_of_no_exposed_ends hge2 hγ hgen hnot_head_exp hnot_tail_exp
      have hnot_head_exp' : ¬ ∃ L : E →ₗ[ℝ] ℝ, L (γ[1]'(by omega)) = L γ'[i + 1] ∧
          ∀ y ∈ γ, y ≠ γ'[i + 1] → y ≠ γ[1]'(by omega) → L y < L γ'[i + 1] := by
        simpa only [hb] using hnot_head_exp
      have hnot_dcone := not_deg_narrow_cone hγ hγ' hgen (by omega) hforce hch hb (by omega)
      have hhalf : ∀ L : E →ₗ[ℝ] ℝ, (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
          (2 : ℝ) * L (direction γ'[i] γ'[i + 1]) < L (direction (γ[1]'(by omega)) γ'[i + 1]) :=
        fun L hL => hairpin_half_cone_bound hγ' hgen (by omega) hforce hch hi hb (by omega) hh L hL
      by_cases hdeg_eq4 : edgeDeg γ' γ'[i + 1] = 4
      · have hw_ne_u1 := hairpin_dir_ne_u1 hγ (by omega) hi hb hext hhalf
        by_cases hstart : γ'[0]'(by omega) = γ'[i + 1]
        · obtain ⟨hcos, hi_ge1, hi_lt, hend, h4eq, hdhp, hlast_ge2, hlast_mod⟩ :=
            deg_four_closed_loop_bundle hγ hγ' hgen hge6 hforce hi hb hdeg_eq4 hw_ne_u1 hh hstart
          exact h1 γ γ' hγ hγ' hgen hred hge6 hforce hch i hi hb hdeg_eq4 hnot_head_exp'
            hnot_tail_exp hext hhalf hcos hi_ge1 hi_lt hstart hend h4eq hdhp hlast_ge2 hlast_mod hh
        · obtain ⟨hcos, hend, hwit⟩ :=
            deg_four_interior_bundle hγ hγ' hgen hge6 hforce hi hb hdeg_eq4 hw_ne_u1 hh hstart
          exact h2 γ γ' hγ hγ' hgen hred hge6 hforce hch i hi hb hdeg_eq4 hnot_head_exp'
            hnot_tail_exp hext hhalf hcos hstart hend hwit hh
      · have hdeg5 : 5 ≤ edgeDeg γ' γ'[i + 1] := by omega
        exact h3 γ γ' hγ hγ' hgen hred hge6 hforce hch i hi hb hdeg5 hnot_head_exp' hnot_tail_exp
          hext hnot_dcone hhalf hh
  intro γ γ' hγ hγ' hgen hred hge6 hforce _ _ i hi hb hdeg4 _ hext _
  exact main_core γ.length γ γ' rfl (by omega) hγ hγ' hgen hred hforce i hi hb hdeg4 hext

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1
