import OMAReductions.R_mo_364543_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1

open Classical in
private noncomputable def edgeDeg (γ : List E) (z : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum

private noncomputable def totalLength (γ : List E) : ℝ :=
  ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum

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

private lemma collinear_of_direction_eq {a b c : E} (hab : a ≠ b) (hbc : b ≠ c)
    (h : direction a b = direction b c) :
    Collinear ℝ ({a, b, c} : Set E) := by
  rw [collinear_iff_of_mem (show b ∈ ({a, b, c} : Set E) by simp)]
  refine ⟨direction a b, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxa | hxb | hxc
  · rw [hxa]
    refine ⟨-‖b - a‖, ?_⟩
    rw [neg_smul, smul_direction hab, vadd_eq_add]
    abel
  · rw [hxb]
    exact ⟨0, by simp⟩
  · rw [hxc]
    refine ⟨‖c - b‖, ?_⟩
    rw [h, smul_direction hbc, vadd_eq_add]
    abel

private lemma mem_of_mem_zip_tail {γ : List E} {p : E × E} (hp : p ∈ γ.zip γ.tail) :
    p.1 ∈ γ ∧ p.2 ∈ γ := by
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

private lemma force_single (a z : E) : force [a] z = 0 := by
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
    simp [force_cons_cons, force_single]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      rw [force_cons_cons, force_cons_cons, force_cons_cons, force_single, force_single]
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
    | nil => simp [force_single]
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

private lemma totalLength_cons_cons (a b : E) (l : List E) :
    totalLength (a :: b :: l) = ‖b - a‖ + totalLength (b :: l) := by
  simp [totalLength]

private lemma totalLength_append_pair (l : List E) (a b : E) :
    totalLength (l ++ [a, b]) = totalLength (l ++ [a]) + ‖b - a‖ := by
  induction l with
  | nil => simp [totalLength]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, totalLength_cons_cons]
      simp [totalLength]
    | cons y ys =>
      simp only [List.cons_append, totalLength_cons_cons]
      have hih := ih
      simp only [List.cons_append] at hih
      rw [hih]
      ring

private lemma totalLength_reverse (γ : List E) : totalLength γ.reverse = totalLength γ := by
  induction γ with
  | nil => simp [totalLength]
  | cons a t ih =>
    cases t with
    | nil => simp [totalLength]
    | cons b l =>
      rw [List.reverse_cons, totalLength_cons_cons]
      have hrev : (b :: l).reverse = l.reverse ++ [b] := List.reverse_cons
      have hcat : (b :: l).reverse ++ [a] = l.reverse ++ [b, a] := by
        rw [hrev, List.append_assoc]; rfl
      rw [hcat, totalLength_append_pair, ← hrev, ih, norm_sub_rev, add_comm]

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

private lemma linear_le_of_mem_convexHull {γ : List E} {L : E →ₗ[ℝ] ℝ} {M : ℝ}
    (hL : ∀ y ∈ γ, L y ≤ M) {x : E} (hx : x ∈ convexHull ℝ {y : E | y ∈ γ}) :
    L x ≤ M := by
  classical
  have hset : ({y : E | y ∈ γ} : Set E) = (γ.toFinset : Set E) := by
    ext y; simp
  rw [hset, Finset.mem_convexHull'] at hx
  rcases hx with ⟨w, hw0, hw1, hwx⟩
  rw [← hwx, map_sum]
  calc ∑ y ∈ γ.toFinset, L (w y • y)
      = ∑ y ∈ γ.toFinset, w y * L y := by
        apply Finset.sum_congr rfl
        intro y _; simp [map_smul, smul_eq_mul]
    _ ≤ ∑ y ∈ γ.toFinset, w y * M := by
        apply Finset.sum_le_sum
        intro y hy
        exact mul_le_mul_of_nonneg_left (hL y (List.mem_toFinset.mp hy)) (hw0 y hy)
    _ = (∑ y ∈ γ.toFinset, w y) * M := by rw [Finset.sum_mul]
    _ = M := by rw [hw1, one_mul]

-- Hahn-Banach dichotomy at the first endpoint γ[0]
private lemma endpoint_extreme_or_interior {γ : List E} (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) :
    (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ[0] → L y < L γ[0]) ∨
    γ[0] ∈ convexHull ℝ {y : E | y ∈ γ.tail} := by
  classical
  by_cases h : γ[0] ∈ convexHull ℝ {y : E | y ∈ γ.tail}
  · exact Or.inr h
  · left
    have hset : ({y : E | y ∈ γ.tail} : Set E) = (γ.tail.toFinset : Set E) := by
      ext y; simp
    have hnot : γ[0] ∉ convexHull ℝ (γ.tail.toFinset : Set E) := by
      rwa [← hset]
    have hconv : Convex ℝ (convexHull ℝ (γ.tail.toFinset : Set E)) := convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (γ.tail.toFinset : Set E)) :=
      Set.Finite.isClosed_convexHull ℝ (Finset.finite_toSet _)
    obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
    refine ⟨f.toLinearMap, ?_⟩
    intro y hy hyne
    cases γ with
    | nil => simp at hge2
    | cons a tl =>
      simp only [List.getElem_cons_zero] at hyne hgt ⊢
      simp only [List.mem_cons] at hy
      have hytl : y ∈ tl := hy.resolve_left hyne
      have hy_ch : y ∈ convexHull ℝ ((a :: tl).tail.toFinset : Set E) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (List.mem_toFinset.mpr hytl))
      exact lt_trans (hlt y hy_ch) hgt

-- Unit vector rigidity: 2w + u = v for unit vectors forces w = v and u = -v
private lemma unit_two_add_eq_unit {w u v : E}
    (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : (2 : ℝ) • w + u = v) :
    w = v ∧ u = -v := by
  have hu_eq : u = v - (2 : ℝ) • w := by
    rw [← heq]; abel
  have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 - 2 * @inner ℝ E _ v ((2 : ℝ) • w) + ‖(2 : ℝ) • w‖ ^ 2 := by
    rw [hu_eq]
    exact norm_sub_sq_real v ((2 : ℝ) • w)
  have hnorm2w : ‖(2 : ℝ) • w‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hw, mul_one]
  rw [hu, hv, hnorm2w, inner_smul_right] at hsq
  have hinn : @inner ℝ E _ v w = 1 := by linarith
  have hwv_sq : ‖w - v‖ ^ 2 = 0 := by
    have h1 := norm_sub_sq_real w v
    rw [hw, hv, real_inner_comm v w, hinn] at h1
    linarith
  have hwv : w = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hwv_sq))
  refine ⟨hwv, ?_⟩
  rw [hwv] at hu_eq
  rw [hu_eq]
  module

-- If a list of edges has exactly 1 edge incident to b, its force sum equals that single edge term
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
      have hps_none : ∀ q ∈ ps, ¬ (b = q.1 ∨ b = q.2) := by
        intro q hq hinc
        have hmem : (1 : ℕ) ∈ ps.map (fun r => if b = r.1 ∨ b = r.2 then (1 : ℕ) else 0) :=
          List.mem_map.mpr ⟨q, hq, by rw [if_pos hinc]⟩
        have hle := List.le_sum_of_mem hmem
        omega
      have htail_zero : (ps.map fun q =>
          ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hnq := hps_none q hq
        push Not at hnq
        simp [hnq.1, hnq.2]
      refine ⟨p, List.mem_cons_self .., hp, ?_⟩
      rw [htail_zero, add_zero]
    · rw [if_neg hp, zero_add] at hdeg
      obtain ⟨q, hq, hqinc, hqsum⟩ := ih hdeg
      push Not at hp
      refine ⟨q, List.mem_cons_of_mem p hq, hqinc, ?_⟩
      simp [hp.1, hp.2, hqsum]

-- Parity of edgeDeg in any rope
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

private lemma endpoint_of_edgeDeg_eq_three {γ' : List E} (hγ' : IsRope γ') {b : E}
    (hdeg : edgeDeg γ' b = 3) :
    ∃ hlen : 0 < γ'.length, γ'[0]'hlen = b ∨ γ'[γ'.length - 1]'(by omega) = b := by
  have hpos : 0 < γ'.length := by
    by_contra h0
    have hnil : γ' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [edgeDeg] at hdeg
  refine ⟨hpos, ?_⟩
  have hmod := edgeDeg_mod_two hγ' hpos b
  rw [hdeg] at hmod
  by_contra hneither
  push Not at hneither
  simp [hneither.1, hneither.2] at hmod

-- Degree-3 Hairpin Rigidity Theorem
private lemma deg_three_hairpin_rigidity {γ γ' : List E} (hγ : IsRope γ) (hγ' : IsRope γ')
    (hgen : IsGeneric γ) (hge6 : 6 ≤ γ.length) (hforce : force γ = force γ')
    {i : ℕ} (hi : i + 2 < γ'.length) (hb : γ[0] = γ'[i + 1])
    (hdeg3 : edgeDeg γ' γ'[i + 1] = 3)
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2]) :
    direction γ'[i] γ'[i + 1] = direction γ[1] γ[0] ∧
    (∃ z ∈ γ', z ∉ γ ∧ z ≠ γ[0] ∧ direction γ[0] z = -direction γ[0] γ[1]) := by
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
  have hne_all : ∀ p ∈ γ'.zip γ'.tail, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' hp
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
  have hrem_deg1 : ((es1 ++ es2).map fun p => if b = p.1 ∨ b = p.2 then 1 else 0).sum = 1 := by
    omega
  obtain ⟨p, hp_rem, hp_inc, hrem_sum⟩ := list_singleton_incident hrem_deg1
  have hp_in_zip : p ∈ γ'.zip γ'.tail := hmem_rem p hp_rem
  have hp_ne : p.1 ≠ p.2 := hne_all p hp_in_zip
  have hp_mem := mem_of_mem_zip_tail hp_in_zip
  set z : E := if b = p.1 then p.2 else p.1
  have hz_mem : z ∈ γ' := by
    dsimp only [z]; split_ifs
    · exact hp_mem.2
    · exact hp_mem.1
  have hz_ne : z ≠ b := by
    dsimp only [z]; split_ifs with h1
    · exact fun h => hp_ne (h1.symm.trans h.symm)
    · exact fun h => hp_ne (h.trans (hp_inc.resolve_left h1))
  have hrem_eq_dir :
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2 =
      direction z b := by
    dsimp only [z]
    by_cases h1 : b = p.1
    · have h2 : b ≠ p.2 := h1 ▸ hp_ne
      rw [if_pos h1, if_neg h2, if_pos h1]
      simp only [zero_sub, neg_smul, one_smul]
      rw [← h1, direction_swap, neg_neg]
    · have h2 : b = p.2 := hp_inc.resolve_left h1
      rw [if_neg h1, if_pos h2, if_neg h1]
      simp only [sub_zero, one_smul, ← h2]
  have hforce_split : force γ' b = (2 : ℝ) • direction a b + direction z b := by
    have hf : force γ' b =
        (2 : ℝ) • direction a b +
        ((es1 ++ es2).map fun q =>
          ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum := by
      simp only [force, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      simp only [hab.symm, hbc, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
      rw [← hh]
      module
    rw [hf, hrem_sum, hrem_eq_dir]
  have hforce_gamma : force γ' b = direction γ[1] b := by
    rw [← hforce, ← hb]
    exact force_generic_at_zero hgen (by omega)
  have h01 : γ[0] ≠ γ[1] := hγ 0 (by omega)
  have h1b : γ[1] ≠ b := hb ▸ h01.symm
  have h2add : (2 : ℝ) • direction a b + direction z b = direction γ[1] b :=
    hforce_split.symm.trans hforce_gamma
  obtain ⟨hw_eq, hu_eq⟩ := unit_two_add_eq_unit (direction_norm_eq_one hab)
    (direction_norm_eq_one hz_ne) (direction_norm_eq_one h1b) h2add
  have hdir_bz : direction γ[0] z = -direction γ[0] γ[1] := by
    rw [hb, direction_swap z b, hu_eq, direction_swap γ[1] b]
  have hz_not_gamma : z ∉ γ := by
    intro hz_in
    have hz_ne0 : z ≠ γ[0] := hb.symm ▸ hz_ne
    have hz_ne1 : z ≠ γ[1] := by
      intro hzeq
      rw [hzeq] at hu_eq
      have hne0 : direction γ[1] b ≠ 0 := direction_ne_zero h1b
      have h20 : (2 : ℝ) • direction γ[1] b = 0 := by
        have : direction γ[1] b + direction γ[1] b = 0 := by
          conv_rhs => rw [← add_neg_cancel (direction γ[1] b)]
          rw [← hu_eq]
        rw [two_smul]; exact this
      exact hne0 ((smul_eq_zero.mp h20).resolve_left (by norm_num))
    have hcol : Collinear ℝ ({z, γ[0], γ[1]} : Set E) := by
      apply collinear_of_direction_eq hz_ne0 h01
      rw [hb, hu_eq, direction_swap b γ[1], neg_neg]
    exact hgen.2.1 z hz_in γ[0] (List.getElem_mem _) γ[1] (List.getElem_mem _)
      hz_ne0 hz_ne1 h01 hcol
  exact ⟨by rw [hb]; exact hw_eq, ⟨z, hz_mem, hz_not_gamma, hb.symm ▸ hz_ne, hdir_bz⟩⟩

-- Narrow-cone lower bound on convex hull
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

-- Strict linear lower bound over incident edges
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

open Classical in
/-- No hairpin of degree at least 4 at a wide-cone extreme endpoint γ[0]. -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      4 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      (¬ ∃ L : E →ₗ[ℝ] ℝ,
        (∀ y ∈ γ, L y ≤ L γ'[i + 1]) ∧
        (∀ (j : ℕ) (hj : j < γ.length), (j + 1 = 0 ∨ 0 + 1 = j) → L γ[j] = L γ'[i + 1]) ∧
        (∀ (j : ℕ) (hj : j < γ.length), j ≠ 0 → j + 1 ≠ 0 → 0 + 1 ≠ j → L γ[j] < L γ'[i + 1])) →
      (∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) →
      (¬ ∃ L : E →ₗ[ℝ] ℝ,
        (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) ∧
        (∀ y ∈ γ, y ≠ γ'[i + 1] → L (direction (γ[1]'(by omega)) γ'[i + 1]) < (4 : ℝ) * L (direction y γ'[i + 1]))) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No degree-3 hairpin at an interior endpoint γ[0], with opposite-ray Steiner witness and endpoint parity. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum = 3 →
      γ'[i + 1] ∈ convexHull ℝ {y : E | y ∈ γ.tail} →
      (γ'[0]'(by omega) = γ'[i + 1] ∨ γ'[γ'.length - 1]'(by omega) = γ'[i + 1]) →
      direction γ'[i] γ'[i + 1] = direction (γ[1]'(by omega)) γ'[i + 1] →
      (∃ z ∈ γ', z ∉ γ ∧ z ≠ γ'[i + 1] ∧ direction γ'[i + 1] z = -direction γ'[i + 1] (γ[1]'(by omega))) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No hairpin of degree at least 4 at an interior endpoint γ[0]. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      γ[0]'(by omega) = γ'[i + 1] →
      4 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      γ'[i + 1] ∈ convexHull ℝ {y : E | y ∈ γ.tail} →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3
  have main_at_zero :
      ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
        (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
        ∀ (hge6 : 6 ≤ γ.length), force γ = force γ' →
        (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
        ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
          ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
        ∀ (i : ℕ) (hi : i + 2 < γ'.length),
          3 ≤ edgeDeg γ' γ'[i + 1] →
          γ[0]'(by omega) = γ'[i + 1] →
          (¬ ∃ L : E →ₗ[ℝ] ℝ,
            (∀ y ∈ γ, L y ≤ L γ'[i + 1]) ∧
            (∀ (j : ℕ) (hj : j < γ.length), (j + 1 = 0 ∨ 0 + 1 = j) → L γ[j] = L γ'[i + 1]) ∧
            (∀ (j : ℕ) (hj : j < γ.length), j ≠ 0 → j + 1 ≠ 0 → 0 + 1 ≠ j → L γ[j] < L γ'[i + 1])) →
          direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2] := by
    intro γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg3 hb hnotfs hh
    rcases endpoint_extreme_or_interior hgen (by omega) with ⟨L_ext, hL_ext⟩ | hint
    · by_cases hdeg_eq3 : edgeDeg γ' γ'[i + 1] = 3
      · obtain ⟨_, z, hz_mem, _, hz_ne, hdir_bz⟩ :=
          deg_three_hairpin_rigidity hγ hγ' hgen hge6 hforce hi hb hdeg_eq3 hh
        have hL_le_all : ∀ y ∈ γ, L_ext y ≤ L_ext γ[0] := by
          intro y hy
          by_cases hy0 : y = γ[0]
          · rw [hy0]
          · exact le_of_lt (hL_ext y hy hy0)
        have hLz_le : L_ext z ≤ L_ext γ[0] := linear_le_of_mem_convexHull hL_le_all (hch z hz_mem)
        have h01 : γ[0] ≠ γ[1] := hγ 0 (by omega)
        have hL1_lt : L_ext γ[1] < L_ext γ[0] := hL_ext γ[1] (List.getElem_mem _) h01.symm
        have hLdir := congrArg L_ext hdir_bz
        simp only [direction, map_neg, map_smul, map_sub, smul_eq_mul] at hLdir
        have hpos1 : (0 : ℝ) < ‖z - γ[0]‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne))
        have hpos2 : (0 : ℝ) < ‖γ[1] - γ[0]‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h01.symm))
        have hlhs : ‖z - γ[0]‖⁻¹ * (L_ext z - L_ext γ[0]) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos1) (by linarith)
        have hrhs : (0 : ℝ) < -(‖γ[1] - γ[0]‖⁻¹ * (L_ext γ[1] - L_ext γ[0])) := by nlinarith
        linarith
      · have hdeg4 : 4 ≤ edgeDeg γ' γ'[i + 1] := by omega
        by_cases hnarrow : ∃ L : E →ₗ[ℝ] ℝ,
            (∀ y ∈ γ, y ≠ γ'[i + 1] → L y < L γ'[i + 1]) ∧
            (∀ y ∈ γ, y ≠ γ'[i + 1] → L (direction (γ[1]'(by omega)) γ'[i + 1]) < (4 : ℝ) * L (direction y γ'[i + 1]))
        · rcases hnarrow with ⟨L, hL_lt, hL_cone⟩
          set b := γ'[i + 1]
          have h01 : γ[0] ≠ γ[1] := hγ 0 (by omega)
          have h1b : γ[1] ≠ b := hb ▸ h01.symm
          have hL1_lt : L γ[1] < L b := hL_lt γ[1] (List.getElem_mem _) h1b
          have hpos1 : (0 : ℝ) < ‖b - γ[1]‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h1b.symm))
          have hLdir1_pos : (0 : ℝ) < L (direction γ[1] b) := by
            simp only [direction, map_smul, map_sub, smul_eq_mul]
            nlinarith
          set c := L (direction γ[1] b) / 4
          have hc_pos : 0 < c := by dsimp [c]; linarith
          have hL_gt_c : ∀ y ∈ γ, y ≠ b → c < L (direction y b) := by
            intro y hy hyb
            have := hL_cone y hy hyb
            dsimp [c]; linarith
          have hne_edges : ∀ p ∈ γ'.zip γ'.tail, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' hp
          have hbd : ∀ p ∈ γ'.zip γ'.tail,
              (b = p.2 → c < L (direction p.1 b)) ∧
              (b = p.1 → c < L (direction p.2 b)) := by
            intro p hp
            have hm := mem_of_mem_zip_tail hp
            have hnp := hne_edges p hp
            exact ⟨fun h2 => narrow_cone_direction_gt hc_pos hL_gt_c (hch p.1 hm.1) (h2 ▸ hnp),
                   fun h1 => narrow_cone_direction_gt hc_pos hL_gt_c (hch p.2 hm.2) (h1 ▸ hnp.symm)⟩
          have hlt := edges_L_strict_lower_bound (γ'.zip γ'.tail) L b c hne_edges hbd (by
            change 0 < edgeDeg γ' b; omega)
          have hforce_b : force γ' b = direction γ[1] b := by
            rw [← hforce, ← hb]
            exact force_generic_at_zero hgen (by omega)
          have hdeg_real : (4 : ℝ) ≤ (edgeDeg γ' b : ℝ) := by exact_mod_cast hdeg4
          have h4c : L (direction γ[1] b) = 4 * c := by dsimp [c]; ring
          have hforce_L : L ((γ'.zip γ'.tail).map (fun p =>
              ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2)).sum =
              L (direction γ[1] b) := by
            change L (force γ' b) = L (direction γ[1] b)
            rw [hforce_b]
          change (edgeDeg γ' b : ℝ) * c < L ((γ'.zip γ'.tail).map (fun p =>
              ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2)).sum at hlt
          rw [hforce_L] at hlt
          nlinarith
        · exact h1 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hb hdeg4 hnotfs
            ⟨L_ext, fun y hy hyne => hb ▸ hL_ext y hy (hb.symm ▸ hyne)⟩ hnarrow hh
    · by_cases hdeg_eq3 : edgeDeg γ' γ'[i + 1] = 3
      · obtain ⟨hdir_eq, z, hz_mem, hz_not, hz_ne, hdir_bz⟩ :=
          deg_three_hairpin_rigidity hγ hγ' hgen hge6 hforce hi hb hdeg_eq3 hh
        obtain ⟨_, hend_or⟩ := endpoint_of_edgeDeg_eq_three hγ' hdeg_eq3
        exact h2 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hb hdeg_eq3
          (hb ▸ hint) hend_or (hb ▸ hdir_eq) ⟨z, hz_mem, hz_not, hb ▸ hz_ne, hb ▸ hdir_bz⟩ hh
      · have hdeg4 : 4 ≤ edgeDeg γ' γ'[i + 1] := by omega
        exact h3 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hb hdeg4 (hb ▸ hint) hh
  intro γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg3 ⟨k, hk, hgk, hend, hnotfs⟩
  rcases hend with rfl | hlast
  · exact main_at_zero γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg3 hgk hnotfs
  · have hkeq : k = γ.length - 1 := by omega
    subst hkeq
    have hγ_rev : IsRope γ.reverse := isRope_reverse hγ
    have hgen_rev : IsGeneric γ.reverse := isGeneric_reverse hgen
    have hge6_rev : 6 ≤ γ.reverse.length := by simp [hge6]
    have hforce_rev : force γ.reverse = force γ' := by rw [force_reverse]; exact hforce
    have hch_rev : ∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ.reverse} := by
      have hset : ({y : E | y ∈ γ.reverse} : Set E) = {y : E | y ∈ γ} := by
        ext y; simp
      rw [hset]; exact hch
    have hlen_rev : ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
        ((γ.reverse.zip γ.reverse.tail).map fun p => ‖p.2 - p.1‖).sum := by
      change totalLength γ' = totalLength γ.reverse
      rw [totalLength_reverse]
      exact hlen
    have hb_rev : γ.reverse[0]'(by simp; omega) = γ'[i + 1] := by
      rw [List.getElem_reverse]
      simpa using hgk
    have hnotfs_rev : ¬ ∃ L : E →ₗ[ℝ] ℝ,
        (∀ y ∈ γ.reverse, L y ≤ L γ'[i + 1]) ∧
        (∀ (j : ℕ) (hj : j < γ.reverse.length), (j + 1 = 0 ∨ 0 + 1 = j) → L γ.reverse[j] = L γ'[i + 1]) ∧
        (∀ (j : ℕ) (hj : j < γ.reverse.length), j ≠ 0 → j + 1 ≠ 0 → 0 + 1 ≠ j → L γ.reverse[j] < L γ'[i + 1]) := by
      rintro ⟨L, hL_le, hL_adj, hL_lt⟩
      apply hnotfs
      refine ⟨L, fun y hy => hL_le y (List.mem_reverse.mpr hy), ?_, ?_⟩
      · intro j hj hjeq
        have hj1 : j = γ.length - 2 := by omega
        have h1 := hL_adj 1 (by simp; omega) (Or.inr rfl)
        rw [List.getElem_reverse] at h1
        have hidx : γ.length - 1 - 1 = j := by omega
        simpa only [hidx] using h1
      · intro j hj hj1 hj2 hj3
        set j' := γ.length - 1 - j
        have hj'_lt : j' < γ.reverse.length := by simp [j']; omega
        have hj'_ne0 : j' ≠ 0 := by omega
        have hj'_ne1 : 0 + 1 ≠ j' := by omega
        have hlt := hL_lt j' hj'_lt hj'_ne0 (by omega) hj'_ne1
        rw [List.getElem_reverse] at hlt
        have hidx : γ.length - 1 - j' = j := by omega
        simpa only [hidx] using hlt
    exact main_at_zero γ.reverse γ' hγ_rev hγ' hgen_rev hred hge6_rev hforce_rev
      hch_rev hlen_rev i hi hdeg3 hb_rev hnotfs_rev

end OMA.R_mo_364543_R1_H3_R1_H2_R1
