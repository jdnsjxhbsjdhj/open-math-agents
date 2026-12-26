import OMAReductions.R_mo_364543_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.P_mo_364543_R1_H3_R1_H1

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

private lemma force_split_cons (l1 : List E) (a : E) (l2 : List E) (z : E) :
    force (l1 ++ a :: l2) z = force (l1 ++ [a]) z + force (a :: l2) z := by
  classical
  simp only [force]
  rw [zip_tail_append_cons l1 a l2, List.map_append, List.sum_append]
  rfl

private lemma force_cons_cons (a b : E) (l : List E) (z : E) :
    force (a :: b :: l) z =
      (((if z = b then (1 : ℝ) else 0) - (if z = a then 1 else 0)) • direction a b) +
        force (b :: l) z := by
  classical
  simp only [force, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

private lemma force_single (a : E) (z : E) : force [a] z = 0 := by
  classical
  simp [force]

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

private lemma force_generic_at_last {γ : List E} (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) :
    force γ γ[γ.length - 1] = direction γ[γ.length - 2] γ[γ.length - 1] := by
  set k := γ.length - 1
  have hk : k < γ.length := by omega
  have hkm1 : k - 1 < γ.length := by omega
  have ha_eq : γ[γ.length - 2]'(by omega) = γ[k - 1]'hkm1 := by congr 1
  rw [ha_eq]
  set l1 := γ.take (k - 1)
  set a := γ[k - 1]
  set b := γ[k]
  have hsplit : γ = l1 ++ a :: [b] := by
    have h1 : γ.take (k - 1) ++ γ.drop (k - 1) = γ := List.take_append_drop (k - 1) γ
    have h2 : γ.drop (k - 1) = a :: [b] := by
      rw [List.drop_eq_getElem_cons hkm1]
      congr 1
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, List.drop_eq_getElem_cons hk]
      congr 1
      rw [List.drop_eq_nil_iff.mpr (by omega)]
    rw [← h2, h1]
  have hnd : (l1 ++ a :: [b]).Nodup := hsplit ▸ hgen.1
  rw [List.nodup_append] at hnd
  have hnot1 : b ∉ l1 :=
    fun h => hnd.2.2 b h b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
  have hne : a ≠ b := by
    have hnd2 := List.nodup_cons.mp hnd.2.1
    exact fun heq => hnd2.1 (heq ▸ List.mem_cons_self ..)
  have hzero : force (l1 ++ [a]) b = 0 := by
    apply force_eq_zero_of_not_mem
    intro hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hnot1 hm
    · exact hne hm.symm
  conv_lhs => arg 1; rw [hsplit]
  rw [force_split_cons, hzero, zero_add, force_cons_cons, force_single, add_zero]
  simp [hne.symm]

private lemma force_generic_at_interior {γ : List E} (hgen : IsGeneric γ)
    {k : ℕ} (hk0 : 0 < k) (hk1 : k + 1 < γ.length) :
    force γ γ[k] = direction γ[k - 1] γ[k] + direction γ[k + 1] γ[k] := by
  have hk : k < γ.length := by omega
  have hkm1 : k - 1 < γ.length := by omega
  set l1 := γ.take (k - 1)
  set a := γ[k - 1]
  set b := γ[k]
  set c := γ[k + 1]
  set l2 := γ.drop (k + 2)
  have hsplit : γ = l1 ++ a :: b :: c :: l2 := by
    have h1 : γ.take (k - 1) ++ γ.drop (k - 1) = γ := List.take_append_drop (k - 1) γ
    have h2 : γ.drop (k - 1) = a :: b :: c :: l2 := by
      rw [List.drop_eq_getElem_cons hkm1]
      congr 1
      have e1 : k - 1 + 1 = k := by omega
      rw [e1, List.drop_eq_getElem_cons hk]
      congr 1
      rw [List.drop_eq_getElem_cons hk1]
    rw [← h2, h1]
  have hnd : (l1 ++ a :: b :: c :: l2).Nodup := hsplit ▸ hgen.1
  rw [List.nodup_append] at hnd
  have hnot1 : b ∉ l1 :=
    fun h => hnd.2.2 b h b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
  have hnd_mid := List.nodup_cons.mp hnd.2.1
  have hnd_mid2 := List.nodup_cons.mp hnd_mid.2
  have hne1 : a ≠ b := fun h => hnd_mid.1 (h ▸ List.mem_cons_self ..)
  have hnot2 : b ∉ c :: l2 := hnd_mid2.1
  have hne2 : b ≠ c := fun h => hnot2 (h ▸ List.mem_cons_self ..)
  have hzero1 : force (l1 ++ [a]) b = 0 := by
    apply force_eq_zero_of_not_mem
    intro hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hnot1 hm
    · exact hne1 hm.symm
  have hzero2 : force (c :: l2) b = 0 := force_eq_zero_of_not_mem hnot2
  conv_lhs => arg 1; rw [hsplit]
  rw [force_split_cons, hzero1, zero_add, force_cons_cons, force_cons_cons, hzero2, add_zero]
  simp only [hne1.symm, hne2, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
  rw [direction_swap c b]
  abel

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

private lemma edges_L_eq_zero_implies_neighbors_max (L : E →ₗ[ℝ] ℝ) (b : E)
    (es : List (E × E))
    (hne : ∀ p ∈ es, p.1 ≠ p.2)
    (hle : ∀ p ∈ es, L p.1 ≤ L b ∧ L p.2 ≤ L b)
    (hsum : L ((es.map fun p =>
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) = 0) :
    ∀ p ∈ es, (b = p.2 → L p.1 = L b) ∧ (b = p.1 → L p.2 = L b) := by
  classical
  have hterm_nn : ∀ p ∈ es,
      0 ≤ L (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) := by
    intro p hp
    have hnp := hne p hp
    have hlp := hle p hp
    have hpos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hnp.symm)
    have hdir : L (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (L p.2 - L p.1) := by
      simp only [direction, map_smul, map_sub, smul_eq_mul]
    by_cases h1 : b = p.1
    · have h2 : b ≠ p.2 := h1 ▸ hnp
      rw [if_neg h2, if_pos h1]
      simp only [zero_sub, neg_smul, one_smul, map_neg, hdir]
      have : 0 ≤ ‖p.2 - p.1‖⁻¹ * (L p.1 - L p.2) :=
        mul_nonneg (le_of_lt (inv_pos.mpr hpos)) (by rw [← h1]; linarith [hlp.2])
      linarith
    · by_cases h2 : b = p.2
      · rw [if_pos h2, if_neg h1]
        simp only [sub_zero, one_smul, hdir]
        exact mul_nonneg (le_of_lt (inv_pos.mpr hpos)) (by rw [← h2]; linarith [hlp.1])
      · rw [if_neg h2, if_neg h1]
        simp
  induction es with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    have hp_ne := hne p (List.mem_cons_self ..)
    have hp_le := hle p (List.mem_cons_self ..)
    have hps_ne : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hps_le : ∀ q ∈ ps, L q.1 ≤ L b ∧ L q.2 ≤ L b := fun q hq => hle q (List.mem_cons_of_mem _ hq)
    have hps_nn : ∀ q ∈ ps,
        0 ≤ L (((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2) :=
      fun q hq => hterm_nn q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, map_add] at hsum
    have hp_nn := hterm_nn p (List.mem_cons_self ..)
    have hrest_nn : 0 ≤ L ((ps.map fun q =>
        ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum) := by
      rw [map_list_sum]
      apply List.sum_nonneg
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨x, hx, rfl⟩
      rw [List.mem_map] at hx
      rcases hx with ⟨q, hq, rfl⟩
      exact hps_nn q hq
    have hp_zero : L (((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2) = 0 := by
      linarith
    have hrest_zero : L ((ps.map fun q =>
        ((if b = q.2 then (1 : ℝ) else 0) - (if b = q.1 then 1 else 0)) • direction q.1 q.2).sum) = 0 := by
      linarith
    intro q hq
    rcases List.mem_cons.mp hq with hqp | hqps
    · rw [hqp]
      have hpos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne.symm)
      have hdir : L (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (L p.2 - L p.1) := by
        simp only [direction, map_smul, map_sub, smul_eq_mul]
      constructor
      · intro h2
        have h1 : b ≠ p.1 := fun h => hp_ne (h.symm.trans h2)
        rw [if_pos h2, if_neg h1] at hp_zero
        simp only [sub_zero, one_smul, hdir] at hp_zero
        have hsub0 : L p.2 - L p.1 = 0 :=
          (mul_eq_zero.mp hp_zero).resolve_left (ne_of_gt (inv_pos.mpr hpos))
        rw [← h2] at hsub0
        linarith
      · intro h1
        have h2 : b ≠ p.2 := fun h => hp_ne (h1.symm.trans h)
        rw [if_neg h2, if_pos h1] at hp_zero
        simp only [zero_sub, neg_smul, one_smul, map_neg, hdir, neg_eq_zero] at hp_zero
        have hsub0 : L p.2 - L p.1 = 0 :=
          (mul_eq_zero.mp hp_zero).resolve_left (ne_of_gt (inv_pos.mpr hpos))
        rw [← h1] at hsub0
        linarith
    · exact ih hps_ne hps_le hrest_zero hps_nn q hqps

private lemma convex_face_weights {γ : List E} {L : E →ₗ[ℝ] ℝ} {b w : E}
    (hL_le : ∀ y ∈ γ, L y ≤ L b)
    (hw_ch : w ∈ convexHull ℝ {y : E | y ∈ γ})
    (hw_eq : L w = L b) :
    ∃ wt : E → ℝ,
      (∀ y ∈ γ.toFinset, 0 ≤ wt y) ∧
      ∑ y ∈ γ.toFinset, wt y = 1 ∧
      ∑ y ∈ γ.toFinset, wt y • y = w ∧
      ∀ y ∈ γ.toFinset, L y < L b → wt y = 0 := by
  classical
  have hset : ({y : E | y ∈ γ} : Set E) = (γ.toFinset : Set E) := by ext y; simp
  rw [hset, Finset.mem_convexHull'] at hw_ch
  rcases hw_ch with ⟨wt, hwt0, hwt1, hwt_sum⟩
  refine ⟨wt, hwt0, hwt1, hwt_sum, ?_⟩
  have hdiff_zero : ∑ y ∈ γ.toFinset, wt y * (L b - L y) = 0 := by
    have h1 : ∑ y ∈ γ.toFinset, wt y * (L b - L y) =
        (∑ y ∈ γ.toFinset, wt y) * L b - ∑ y ∈ γ.toFinset, wt y * L y := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    have h2 : ∑ y ∈ γ.toFinset, wt y * L y = L w := by
      rw [← hwt_sum, map_sum]
      apply Finset.sum_congr rfl
      intro y _; simp [map_smul, smul_eq_mul]
    rw [h1, hwt1, one_mul, h2, hw_eq, sub_self]
  have hterm_zero : ∀ y ∈ γ.toFinset, wt y * (L b - L y) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy =>
      mul_nonneg (hwt0 y hy) (by linarith [hL_le y (List.mem_toFinset.mp hy)]))).mp hdiff_zero
  intro y hy hlt
  exact (mul_eq_zero.mp (hterm_zero y hy)).resolve_right (by linarith)

private lemma edges_inner_lower_bound (es : List (E × E)) (b v : E) (c : ℝ)
    (hne : ∀ p ∈ es, p.1 ≠ p.2)
    (hbd : ∀ p ∈ es,
      (b = p.2 → c ≤ @inner ℝ E _ (direction p.1 b) v) ∧
      (b = p.1 → c ≤ @inner ℝ E _ (direction p.2 b) v)) :
    ((es.map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * c ≤
    @inner ℝ E _ ((es.map fun p =>
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum) v := by
  classical
  induction es with
  | nil => simp
  | cons p ps ih =>
    have hp_ne := hne p (List.mem_cons_self ..)
    have hps_ne : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hp_bd := hbd p (List.mem_cons_self ..)
    have hps_bd : ∀ q ∈ ps,
        (b = q.2 → c ≤ @inner ℝ E _ (direction q.1 b) v) ∧
        (b = q.1 → c ≤ @inner ℝ E _ (direction q.2 b) v) :=
      fun q hq => hbd q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, inner_add_left]
    apply add_le_add _ (ih hps_ne hps_bd)
    by_cases h1 : b = p.1
    · have h2 : b ≠ p.2 := h1 ▸ hp_ne
      rw [if_pos (Or.inl h1), if_neg h2, if_pos h1]
      simp only [Nat.cast_one, one_mul, zero_sub, neg_smul, one_smul]
      have hsw : -direction p.1 p.2 = direction p.2 b := by
        rw [← h1, direction_swap, neg_neg]
      rw [hsw]
      exact hp_bd.2 h1
    · by_cases h2 : b = p.2
      · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1]
        simp only [Nat.cast_one, one_mul, sub_zero, one_smul, ← h2]
        exact hp_bd.1 h2
      · rw [if_neg (by tauto), if_neg h2, if_neg h1]
        simp

private lemma inner_cone_ge_endpoint {a b w : E} (hab : a ≠ b) (hwb : w ≠ b)
    {r0 r1 : ℝ} (hr1 : 0 ≤ r1) (hsum1 : r0 + r1 = 1) (hw : r0 • b + r1 • a = w) :
    1 ≤ @inner ℝ E _ (direction w b) (direction a b) := by
  have hbw : b - w = r1 • (b - a) := by
    have : w = (1 - r1) • b + r1 • a := by rw [← hw, show r0 = 1 - r1 by linarith]
    rw [this]; module
  have hr1_pos : 0 < r1 := by
    rcases lt_or_eq_of_le hr1 with h | h
    · exact h
    · exfalso; apply hwb.symm; rw [← sub_eq_zero, hbw, ← h, zero_smul]
  have hdir : direction w b = direction a b := by
    simp only [direction, hbw, norm_smul, Real.norm_eq_abs, abs_of_pos hr1_pos,
      mul_inv_rev, smul_smul]
    congr 1
    field_simp [ne_of_gt hr1_pos]
  rw [hdir, real_inner_self_eq_norm_sq, direction_norm_eq_one hab]
  norm_num

private lemma inner_cone_ge_interior {a b c w : E}
    (hab : a ≠ b) (hcb : c ≠ b) (hwb : w ≠ b)
    (hncol : ¬ Collinear ℝ ({a, b, c} : Set E))
    {r0 r1 r2 : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hsum1 : r0 + r1 + r2 = 1)
    (hw : r0 • b + r1 • a + r2 • c = w) :
    1 + @inner ℝ E _ (direction a b) (direction c b) ≤
      @inner ℝ E _ (direction w b) (direction a b + direction c b) := by
  set u1 := direction a b
  set u2 := direction c b
  have hu1 : ‖u1‖ = 1 := direction_norm_eq_one hab
  have hu2 : ‖u2‖ = 1 := direction_norm_eq_one hcb
  set s := r1 * ‖b - a‖
  set t := r2 * ‖b - c‖
  have hs : 0 ≤ s := mul_nonneg hr1 (norm_nonneg _)
  have ht : 0 ≤ t := mul_nonneg hr2 (norm_nonneg _)
  have hbw : b - w = s • u1 + t • u2 := by
    have hr0 : r0 = 1 - r1 - r2 := by linarith
    have h1 : b - w = r1 • (b - a) + r2 • (b - c) := by
      rw [← hw, hr0]; module
    rw [h1, ← smul_direction hab, ← smul_direction hcb, smul_smul, smul_smul]
  have hnorm_pos : 0 < ‖b - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwb.symm)
  have hnorm_le : ‖b - w‖ ≤ s + t := by
    calc ‖b - w‖ = ‖s • u1 + t • u2‖ := by rw [hbw]
      _ ≤ ‖s • u1‖ + ‖t • u2‖ := norm_add_le _ _
      _ = s + t := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hs, abs_of_nonneg ht, hu1, hu2, mul_one, mul_one]
  have hne_neg : u1 ≠ -u2 := by
    intro heq
    apply hncol
    apply collinear_of_direction_eq hab hcb.symm
    simpa [u1, u2, direction_swap b c] using heq
  have hsum_ne0 : u1 + u2 ≠ 0 := fun h => hne_neg (eq_neg_of_add_eq_zero_left h)
  have hsq_pos : 0 < ‖u1 + u2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne0)
  have h1_plus_pos : 0 < 1 + @inner ℝ E _ u1 u2 := by
    have hexp : ‖u1 + u2‖ ^ 2 = ‖u1‖ ^ 2 + 2 * @inner ℝ E _ u1 u2 + ‖u2‖ ^ 2 :=
      norm_add_sq_real u1 u2
    rw [hu1, hu2] at hexp
    linarith
  have hinn : @inner ℝ E _ (b - w) (u1 + u2) = (s + t) * (1 + @inner ℝ E _ u1 u2) := by
    rw [hbw, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu1, hu2, real_inner_comm u2 u1]
    ring
  have hdir_inn : @inner ℝ E _ (direction w b) (u1 + u2) =
      ‖b - w‖⁻¹ * ((s + t) * (1 + @inner ℝ E _ u1 u2)) := by
    simp only [direction, real_inner_smul_left, hinn]
  rw [hdir_inn]
  have hratio : 1 ≤ ‖b - w‖⁻¹ * (s + t) := by
    calc (1 : ℝ) = ‖b - w‖⁻¹ * ‖b - w‖ := (inv_mul_cancel₀ (ne_of_gt hnorm_pos)).symm
      _ ≤ ‖b - w‖⁻¹ * (s + t) := mul_le_mul_of_nonneg_left hnorm_le (le_of_lt (inv_pos.mpr hnorm_pos))
  calc 1 + @inner ℝ E _ u1 u2 = 1 * (1 + @inner ℝ E _ u1 u2) := (one_mul _).symm
    _ ≤ (‖b - w‖⁻¹ * (s + t)) * (1 + @inner ℝ E _ u1 u2) :=
      mul_le_mul_of_nonneg_right hratio (le_of_lt h1_plus_pos)
    _ = ‖b - w‖⁻¹ * ((s + t) * (1 + @inner ℝ E _ u1 u2)) := mul_assoc _ _ _

theorem main_proof : OMA.R_mo_364543_R1_H3_R1.H1 := by
  classical
  intro γ γ' hγ hγ' hgen _ hge6 hforce hch _ i hi hdeg3 ⟨k, hk, hgk, L, hL_le, hL_adj, hL_lt⟩ _
  set b := γ'[i + 1]
  have hnd : γ.Nodup := hgen.1
  have hL_gamma : L (force γ b) = 0 := by
    rw [← hgk]
    by_cases hk0 : k = 0
    · subst hk0
      rw [force_generic_at_zero hgen (by omega)]
      have h1 : L γ[1] = L γ[0] := by simpa [hgk] using hL_adj 1 (by omega) (Or.inr rfl)
      simp only [direction, map_smul, map_sub, smul_eq_mul, h1, sub_self, mul_zero]
    · by_cases hkl : k + 1 = γ.length
      · have hkeq : k = γ.length - 1 := by omega
        subst hkeq
        rw [force_generic_at_last hgen (by omega)]
        have h1 : L γ[γ.length - 2] = L γ[γ.length - 1] := by
          simpa [hgk] using hL_adj (γ.length - 2) (by omega) (Or.inl (by omega))
        simp only [direction, map_smul, map_sub, smul_eq_mul, h1, sub_self, mul_zero]
      · rw [force_generic_at_interior hgen (by omega) (by omega)]
        have h1 : L γ[k - 1] = L γ[k] := by
          simpa [hgk] using hL_adj (k - 1) (by omega) (Or.inl (by omega))
        have h2 : L γ[k + 1] = L γ[k] := by
          simpa [hgk] using hL_adj (k + 1) (by omega) (Or.inr rfl)
        simp only [map_add, direction, map_smul, map_sub, smul_eq_mul, h1, h2, sub_self, mul_zero,
          add_zero]
  have hL_gamma' : L (force γ' b) = 0 := by rw [← hforce]; exact hL_gamma
  have hne_edges : ∀ p ∈ γ'.zip γ'.tail, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' hp
  have hle_edges : ∀ p ∈ γ'.zip γ'.tail, L p.1 ≤ L b ∧ L p.2 ≤ L b := by
    intro p hp
    have hm := mem_of_mem_zip_tail hp
    exact ⟨linear_le_of_mem_convexHull hL_le (hch p.1 hm.1),
           linear_le_of_mem_convexHull hL_le (hch p.2 hm.2)⟩
  have hnbr_max := edges_L_eq_zero_implies_neighbors_max L b (γ'.zip γ'.tail) hne_edges hle_edges
    (by simpa [force] using hL_gamma')
  -- Now split into endpoint vs interior
  by_cases hk0 : k = 0
  · subst hk0
    set a := γ[1]'(by omega)
    have hab : a ≠ b := by
      intro heq
      have hidx := hnd.getElem_inj_iff.mp (heq.trans hgk.symm)
      omega
    have hforce_b : force γ' b = direction a b := by
      rw [← hforce, ← hgk]
      exact force_generic_at_zero hgen (by omega)
    have hbd : ∀ p ∈ γ'.zip γ'.tail,
        (b = p.2 → 1 ≤ @inner ℝ E _ (direction p.1 b) (direction a b)) ∧
        (b = p.1 → 1 ≤ @inner ℝ E _ (direction p.2 b) (direction a b)) := by
      have hhelper : ∀ w ∈ γ', w ≠ b → L w = L b →
          1 ≤ @inner ℝ E _ (direction w b) (direction a b) := by
        intro w hw_mem hwb hLw
        obtain ⟨wt, hwt0, hwt1, hw_sum, hwt_lt⟩ := convex_face_weights hL_le (hch w hw_mem) hLw
        have hsub : ({b, a} : Finset E) ⊆ γ.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset]
          rcases hx with rfl | rfl
          · rw [← hgk]; exact List.getElem_mem _
          · exact List.getElem_mem _
        have hzero_out : ∀ y ∈ γ.toFinset, y ∉ ({b, a} : Finset E) → wt y = 0 := by
          intro y hy hny
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
          have hj0 : j ≠ 0 := fun h => hny (by simp [h, hgk])
          have hj1 : j ≠ 1 := fun h => hny (by simp [h, a])
          exact hwt_lt γ[j] hy (hL_lt j hj hj0 (by omega) (by omega))
        have hsum1 : wt b + wt a = 1 := by
          have := Finset.sum_subset hsub (fun y hy hny => hzero_out y hy hny)
          rw [Finset.sum_pair hab.symm] at this
          linarith
        have hsumw : wt b • b + wt a • a = w := by
          have := Finset.sum_subset (f := fun y => wt y • y) hsub
            (fun y hy hny => by rw [hzero_out y hy hny, zero_smul])
          rw [Finset.sum_pair hab.symm] at this
          rw [this, hw_sum]
        have hwa0 : 0 ≤ wt a := hwt0 a (hsub (by simp))
        exact inner_cone_ge_endpoint hab hwb hwa0 hsum1 hsumw
      intro p hp
      have hm := mem_of_mem_zip_tail hp
      have hnp := hne_edges p hp
      have hmax := hnbr_max p hp
      exact ⟨fun h2 => hhelper p.1 hm.1 (h2 ▸ hnp) (hmax.1 h2),
             fun h1 => hhelper p.2 hm.2 (h1 ▸ hnp.symm) (hmax.2 h1)⟩
    have hle := edges_inner_lower_bound (γ'.zip γ'.tail) b (direction a b) 1 hne_edges hbd
    have hforce_inn : @inner ℝ E _ (force γ' b) (direction a b) = 1 := by
      rw [hforce_b, real_inner_self_eq_norm_sq, direction_norm_eq_one hab]
      norm_num
    have hdeg_le : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) ≤ 1 := by
      have hle' : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * 1 ≤
          @inner ℝ E _ (force γ' b) (direction a b) := hle
      rw [mul_one, hforce_inn] at hle'
      exact hle'
    have hdeg_nat : ((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum ≤ 1 := by
      exact_mod_cast hdeg_le
    omega
  · by_cases hkl : k + 1 = γ.length
    · have hkeq : k = γ.length - 1 := by omega
      subst hkeq
      set a := γ[γ.length - 2]'(by omega)
      have hab : a ≠ b := by
        intro heq
        have hidx := hnd.getElem_inj_iff.mp (heq.trans hgk.symm)
        omega
      have hforce_b : force γ' b = direction a b := by
        rw [← hforce, ← hgk]
        exact force_generic_at_last hgen (by omega)
      have hbd : ∀ p ∈ γ'.zip γ'.tail,
          (b = p.2 → 1 ≤ @inner ℝ E _ (direction p.1 b) (direction a b)) ∧
          (b = p.1 → 1 ≤ @inner ℝ E _ (direction p.2 b) (direction a b)) := by
        have hhelper : ∀ w ∈ γ', w ≠ b → L w = L b →
            1 ≤ @inner ℝ E _ (direction w b) (direction a b) := by
          intro w hw_mem hwb hLw
          obtain ⟨wt, hwt0, hwt1, hw_sum, hwt_lt⟩ := convex_face_weights hL_le (hch w hw_mem) hLw
          have hsub : ({b, a} : Finset E) ⊆ γ.toFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [List.mem_toFinset]
            rcases hx with rfl | rfl
            · rw [← hgk]; exact List.getElem_mem _
            · exact List.getElem_mem _
          have hzero_out : ∀ y ∈ γ.toFinset, y ∉ ({b, a} : Finset E) → wt y = 0 := by
            intro y hy hny
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
            have hj1 : j ≠ γ.length - 1 := fun h => hny (by simp [h, hgk])
            have hj2 : j ≠ γ.length - 2 := fun h => hny (by simp [h, a])
            exact hwt_lt γ[j] hy (hL_lt j hj hj1 (by omega) (by omega))
          have hsum1 : wt b + wt a = 1 := by
            have := Finset.sum_subset hsub (fun y hy hny => hzero_out y hy hny)
            rw [Finset.sum_pair hab.symm] at this
            linarith
          have hsumw : wt b • b + wt a • a = w := by
            have := Finset.sum_subset (f := fun y => wt y • y) hsub
              (fun y hy hny => by rw [hzero_out y hy hny, zero_smul])
            rw [Finset.sum_pair hab.symm] at this
            rw [this, hw_sum]
          have hwa0 : 0 ≤ wt a := hwt0 a (hsub (by simp))
          exact inner_cone_ge_endpoint hab hwb hwa0 hsum1 hsumw
        intro p hp
        have hm := mem_of_mem_zip_tail hp
        have hnp := hne_edges p hp
        have hmax := hnbr_max p hp
        exact ⟨fun h2 => hhelper p.1 hm.1 (h2 ▸ hnp) (hmax.1 h2),
               fun h1 => hhelper p.2 hm.2 (h1 ▸ hnp.symm) (hmax.2 h1)⟩
      have hle := edges_inner_lower_bound (γ'.zip γ'.tail) b (direction a b) 1 hne_edges hbd
      have hforce_inn : @inner ℝ E _ (force γ' b) (direction a b) = 1 := by
        rw [hforce_b, real_inner_self_eq_norm_sq, direction_norm_eq_one hab]
        norm_num
      have hdeg_le : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) ≤ 1 := by
        have hle' : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) * 1 ≤
            @inner ℝ E _ (force γ' b) (direction a b) := hle
        rw [mul_one, hforce_inn] at hle'
        exact hle'
      have hdeg_nat : ((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum ≤ 1 := by
        exact_mod_cast hdeg_le
      omega
    · set a := γ[k - 1]'(by omega)
      set c := γ[k + 1]'(by omega)
      have hab : a ≠ b := by
        intro heq
        have hidx := hnd.getElem_inj_iff.mp (heq.trans hgk.symm)
        omega
      have hcb : c ≠ b := by
        intro heq
        have hidx := hnd.getElem_inj_iff.mp (heq.trans hgk.symm)
        omega
      have hac : a ≠ c := by
        intro heq
        have hidx := hnd.getElem_inj_iff.mp heq
        omega
      have hncol : ¬ Collinear ℝ ({a, b, c} : Set E) := by
        apply hgen.2.1 a (List.getElem_mem _) b (hgk ▸ List.getElem_mem _) c (List.getElem_mem _)
          hab hac hcb.symm
      set u1 := direction a b
      set u2 := direction c b
      have hforce_b : force γ' b = u1 + u2 := by
        simp only [u1, u2, a, c]
        rw [← hforce, ← hgk]
        exact force_generic_at_interior hgen (by omega) (by omega)
      have hbd : ∀ p ∈ γ'.zip γ'.tail,
          (b = p.2 → 1 + @inner ℝ E _ u1 u2 ≤ @inner ℝ E _ (direction p.1 b) (u1 + u2)) ∧
          (b = p.1 → 1 + @inner ℝ E _ u1 u2 ≤ @inner ℝ E _ (direction p.2 b) (u1 + u2)) := by
        have hhelper : ∀ w ∈ γ', w ≠ b → L w = L b →
            1 + @inner ℝ E _ u1 u2 ≤ @inner ℝ E _ (direction w b) (u1 + u2) := by
          intro w hw_mem hwb hLw
          obtain ⟨wt, hwt0, hwt1, hw_sum, hwt_lt⟩ := convex_face_weights hL_le (hch w hw_mem) hLw
          have hsub : ({b, a, c} : Finset E) ⊆ γ.toFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [List.mem_toFinset]
            rcases hx with rfl | rfl | rfl
            · rw [← hgk]; exact List.getElem_mem _
            · exact List.getElem_mem _
            · exact List.getElem_mem _
          have hzero_out : ∀ y ∈ γ.toFinset, y ∉ ({b, a, c} : Finset E) → wt y = 0 := by
            intro y hy hny
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
            have hjk : j ≠ k := fun h => hny (by simp [h, hgk])
            have hj1 : j ≠ k - 1 := fun h => hny (by simp [h, a])
            have hj2 : j ≠ k + 1 := fun h => hny (by simp [h, c])
            exact hwt_lt γ[j] hy (hL_lt j hj hjk (by omega) (by omega))
          have hsum1 : wt b + wt a + wt c = 1 := by
            have := Finset.sum_subset hsub (fun y hy hny => hzero_out y hy hny)
            rw [Finset.sum_insert (by simp [hab.symm, hcb.symm]), Finset.sum_pair hac] at this
            linarith
          have hsumw : wt b • b + wt a • a + wt c • c = w := by
            have := Finset.sum_subset (f := fun y => wt y • y) hsub
              (fun y hy hny => by rw [hzero_out y hy hny, zero_smul])
            rw [Finset.sum_insert (by simp [hab.symm, hcb.symm]), Finset.sum_pair hac] at this
            rw [← add_assoc] at this
            rw [this, hw_sum]
          have hwa0 : 0 ≤ wt a := hwt0 a (hsub (by simp))
          have hwc0 : 0 ≤ wt c := hwt0 c (hsub (by simp))
          exact inner_cone_ge_interior hab hcb hwb hncol hwa0 hwc0 hsum1 hsumw
        intro p hp
        have hm := mem_of_mem_zip_tail hp
        have hnp := hne_edges p hp
        have hmax := hnbr_max p hp
        exact ⟨fun h2 => hhelper p.1 hm.1 (h2 ▸ hnp) (hmax.1 h2),
               fun h1 => hhelper p.2 hm.2 (h1 ▸ hnp.symm) (hmax.2 h1)⟩
      have hle := edges_inner_lower_bound (γ'.zip γ'.tail) b (u1 + u2) (1 + @inner ℝ E _ u1 u2)
        hne_edges hbd
      have hu1 : ‖u1‖ = 1 := direction_norm_eq_one hab
      have hu2 : ‖u2‖ = 1 := direction_norm_eq_one hcb
      have hne_neg : u1 ≠ -u2 := by
        intro heq
        apply hncol
        apply collinear_of_direction_eq hab hcb.symm
        simpa [u1, u2, direction_swap b c] using heq
      have hsq_pos : 0 < ‖u1 + u2‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (fun h => hne_neg (eq_neg_of_add_eq_zero_left h)))
      have hexp : ‖u1 + u2‖ ^ 2 = 2 * (1 + @inner ℝ E _ u1 u2) := by
        have h1 := norm_add_sq_real u1 u2
        rw [hu1, hu2] at h1
        linarith
      have h1_pos : 0 < 1 + @inner ℝ E _ u1 u2 := by linarith
      have hforce_inn : @inner ℝ E _ (force γ' b) (u1 + u2) = 2 * (1 + @inner ℝ E _ u1 u2) := by
        rw [hforce_b, real_inner_self_eq_norm_sq, hexp]
      have hdeg_mul : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) *
          (1 + @inner ℝ E _ u1 u2) ≤ 2 * (1 + @inner ℝ E _ u1 u2) := by
        have hle' : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) *
            (1 + @inner ℝ E _ u1 u2) ≤ @inner ℝ E _ (force γ' b) (u1 + u2) := hle
        rw [hforce_inn] at hle'
        exact hle'
      have hdeg_le : (((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum : ℝ) ≤ 2 :=
        le_of_mul_le_mul_right hdeg_mul h1_pos
      have hdeg_nat : ((γ'.zip γ'.tail).map fun p => if b = p.1 ∨ b = p.2 then (1 : ℕ) else 0).sum ≤ 2 := by
        exact_mod_cast hdeg_le
      omega

end OMA.P_mo_364543_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1.H1 :=
  OMA.P_mo_364543_R1_H3_R1_H1.main_proof
