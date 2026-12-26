import OMAStatements.S_mo_364543
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1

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
    (hab : a ≠ b) (hbc : b ≠ c) (hh : direction a b ≠ -direction b c) :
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
      have hx_eq : x = b + (1 - t1) • (a - b) := by
        rw [← h1]; abel
      conv_lhs => rw [hx_eq]
      exact direction_pos_smul ht1lt
    have hd2 : direction b x = direction b c := by
      have hx_eq : x = b + t2 • (c - b) := by
        rw [← h2]; abel
      conv_lhs => rw [hx_eq]
      exact direction_pos_smul ht2pos
    have hba : direction b a = direction b c := hd1.symm.trans hd2
    rw [direction_swap] at hba
    exact hh (by rw [← neg_neg (direction a b), hba])
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩

private lemma collinear_step_props {a m b : E}
    (ham : a ≠ m) (hmb : m ≠ b) (hdir : direction a m = direction m b) :
    a ≠ b ∧
    direction a b = direction a m ∧
    m ∈ segment ℝ a b ∧
    a ∉ segment ℝ m b ∧
    b ∉ segment ℝ a m ∧
    segment ℝ a m ∩ segment ℝ m b = {m} := by
  set d1 : ℝ := ‖m - a‖
  set d2 : ℝ := ‖b - m‖
  set u : E := direction a m
  have hd1 : 0 < d1 := norm_pos_iff.mpr (sub_ne_zero.mpr ham.symm)
  have hd2 : 0 < d2 := norm_pos_iff.mpr (sub_ne_zero.mpr hmb.symm)
  have hd12 : 0 < d1 + d2 := add_pos hd1 hd2
  have hu1 : ‖u‖ = 1 := direction_norm_eq_one ham
  have hune : u ≠ 0 := direction_ne_zero ham
  have hma : m - a = d1 • u := (smul_direction ham).symm
  have hbm : b - m = d2 • u := by
    rw [hdir]
    exact (smul_direction hmb).symm
  have hba : b - a = (d1 + d2) • u := by
    calc b - a = (b - m) + (m - a) := by abel
      _ = d2 • u + d1 • u := by rw [hbm, hma]
      _ = (d1 + d2) • u := by rw [add_comm, add_smul]
  have hnorm_ba : ‖b - a‖ = d1 + d2 := by
    rw [hba, norm_smul, Real.norm_eq_abs, abs_of_pos hd12, hu1, mul_one]
  have hab : a ≠ b := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm_ba
    linarith
  have hdab : direction a b = u := by
    simp only [direction]
    rw [hnorm_ba, hba, smul_smul, inv_mul_cancel₀ (ne_of_gt hd12), one_smul]
  have hm_mem : m ∈ segment ℝ a b := by
    rw [segment_eq_image']
    refine ⟨d1 / (d1 + d2), ⟨div_nonneg (le_of_lt hd1) (le_of_lt hd12),
      (div_le_one hd12).mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [hba, smul_smul, div_mul_cancel₀ _ (ne_of_gt hd12), ← hma]
    abel
  have ha_not : a ∉ segment ℝ m b := by
    intro hmem
    rw [segment_eq_image'] at hmem
    rcases hmem with ⟨t, ⟨ht0, _⟩, hteq⟩
    dsimp only at hteq
    have hsub : a - m = t • (b - m) := by
      rw [← hteq]; abel
    have h1 : (-d1) • u = (t * d2) • u := by
      calc (-d1) • u = -(d1 • u) := neg_smul d1 u
        _ = -(m - a) := by rw [hma]
        _ = a - m := by abel
        _ = t • (d2 • u) := by rw [hsub, hbm]
        _ = (t * d2) • u := by rw [smul_smul]
    have hsc : -d1 = t * d2 := smul_left_injective ℝ hune h1
    nlinarith
  have hb_not : b ∉ segment ℝ a m := by
    intro hmem
    rw [segment_eq_image'] at hmem
    rcases hmem with ⟨t, ⟨_, ht1⟩, hteq⟩
    dsimp only at hteq
    have hsub : b - m = (t - 1) • (m - a) := by
      have : b = a + t • (m - a) := hteq.symm
      rw [this]; module
    have h1 : d2 • u = ((t - 1) * d1) • u := by
      rw [← hbm, hsub, hma, smul_smul]
    have hsc : d2 = (t - 1) * d1 := smul_left_injective ℝ hune h1
    nlinarith
  have hinter : segment ℝ a m ∩ segment ℝ m b = {m} := by
    apply seg_inter_eq_singleton_of_no_hairpin ham hmb
    intro heq
    have hu_eq : u = -u := by
      rw [← hdir] at heq
      exact heq
    have h2u : (2 : ℝ) • u = 0 := by
      have : u + u = 0 := by
        calc u + u = (-u) + u := by conv_lhs => arg 1; rw [hu_eq]
          _ = 0 := neg_add_cancel u
      simpa [two_smul] using this
    exact hune ((smul_eq_zero.mp h2u).resolve_left (by norm_num))
  exact ⟨hab, hdab, hm_mem, ha_not, hb_not, hinter⟩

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

private lemma force_contract_step (l1 l2 : List E) {a m b : E}
    (ham : a ≠ m) (hmb : m ≠ b) (hdir : direction a m = direction m b) :
    force (l1 ++ a :: b :: l2) = force (l1 ++ a :: m :: b :: l2) := by
  have hprops := collinear_step_props ham hmb hdir
  have hdab : direction a b = direction a m := hprops.2.1
  funext z
  simp only [force]
  rw [zip_tail_append_cons l1 a (b :: l2), zip_tail_append_cons l1 a (m :: b :: l2)]
  simp only [List.zip_cons_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hterm :
      (((if z = b then (1 : ℝ) else 0) - if z = a then 1 else 0) • direction a b) =
      (((if z = m then (1 : ℝ) else 0) - if z = a then 1 else 0) • direction a m) +
      (((if z = b then (1 : ℝ) else 0) - if z = m then 1 else 0) • direction m b) := by
    rw [hdab, ← hdir, ← add_smul]
    congr 1
    ring
  rw [hterm, add_assoc]

private lemma isRope_contract_step {l1 l2 : List E} {a m b : E}
    (hr : IsRope (l1 ++ a :: m :: b :: l2)) (hdir : direction a m = direction m b) :
    IsRope (l1 ++ a :: b :: l2) := by
  have hk_lt : l1.length + 1 < (l1 ++ a :: m :: b :: l2).length := by simp
  have hk1_lt : l1.length + 2 < (l1 ++ a :: m :: b :: l2).length := by simp
  have ham : a ≠ m := by
    have h0 := hr l1.length hk_lt
    rw [List.getElem_append_right (le_refl l1.length),
      List.getElem_append_right (by omega : l1.length ≤ l1.length + 1)] at h0
    simpa using h0
  have hmb : m ≠ b := by
    have h0 := hr (l1.length + 1) hk1_lt
    rw [List.getElem_append_right (by omega : l1.length ≤ l1.length + 1),
      List.getElem_append_right (by omega : l1.length ≤ l1.length + 2)] at h0
    simpa using h0
  have hab : a ≠ b := (collinear_step_props ham hmb hdir).1
  intro i hi
  by_cases h1 : i + 1 < l1.length
  · have hlt : i + 1 < (l1 ++ a :: m :: b :: l2).length := by simp; omega
    have h0 := hr i hlt
    simpa [List.getElem_append_left (by omega : i < l1.length),
      List.getElem_append_left h1] using h0
  · by_cases h2 : i + 1 = l1.length
    · have hlt : i + 1 < (l1 ++ a :: m :: b :: l2).length := by simp; omega
      have h0 := hr i hlt
      have hi_lt : i < l1.length := by omega
      simp only [List.getElem_append_left hi_lt] at h0 ⊢
      simp only [h2, List.getElem_append_right (le_refl l1.length), Nat.sub_self,
        List.getElem_cons_zero] at h0 ⊢
      exact h0
    · by_cases h3 : i = l1.length
      · subst h3
        simpa [List.getElem_append_right (le_refl l1.length),
          List.getElem_append_right (by omega : l1.length ≤ l1.length + 1)] using hab
      · have hi_gt : l1.length + 1 ≤ i := by omega
        have hlt : i + 1 + 1 < (l1 ++ a :: m :: b :: l2).length := by
          simp at hi ⊢; omega
        have h0 := hr (i + 1) hlt
        have heq1 : (l1 ++ a :: b :: l2)[i] = (l1 ++ a :: m :: b :: l2)[i + 1] := by
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          obtain ⟨t, rfl⟩ : ∃ t, i = l1.length + 1 + t := ⟨i - l1.length - 1, by omega⟩
          have ht1 : l1.length + 1 + t - l1.length = t + 1 := by omega
          have ht2 : l1.length + 1 + t + 1 - l1.length = t + 2 := by omega
          simp [ht1, ht2]
        have heq2 : (l1 ++ a :: b :: l2)[i + 1] = (l1 ++ a :: m :: b :: l2)[i + 2] := by
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          obtain ⟨t, rfl⟩ : ∃ t, i = l1.length + 1 + t := ⟨i - l1.length - 1, by omega⟩
          have ht1 : l1.length + 1 + t + 1 - l1.length = t + 2 := by omega
          have ht2 : l1.length + 1 + t + 2 - l1.length = t + 3 := by omega
          simp [ht1, ht2]
        rw [heq1, heq2]
        exact h0

private lemma noSelfIntersection_expand_step {l1 l2 : List E} {a m b : E}
    (ham : a ≠ m) (hmb : m ≠ b) (hdir : direction a m = direction m b)
    (hns : NoSelfIntersection (l1 ++ a :: b :: l2)) :
    NoSelfIntersection (l1 ++ a :: m :: b :: l2) := by
  set γ := l1 ++ a :: m :: b :: l2
  set γ' := l1 ++ a :: b :: l2
  set k := l1.length
  have hlen_eq : γ.length = γ'.length + 1 := by simp [γ, γ']; omega
  have hk_le' : k + 2 ≤ γ'.length := by simp [γ', k]
  obtain ⟨hab, _, hm_mem, ha_not, hb_not, hinter_am_mb⟩ := collinear_step_props ham hmb hdir
  have hseg_am : segment ℝ a m ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hm_mem
  have hseg_mb : segment ℝ m b ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset hm_mem (right_mem_segment ℝ a b)
  have hget_lt : ∀ (i : ℕ) (hi : i < k),
      γ[i]'(by simp [γ, k]; omega) = γ'[i]'(by simp [γ', k]; omega) := by
    intro i hi
    simp [γ, γ', List.getElem_append_left hi]
  have hget_k : γ[k]'(by simp [γ, k]) = a := by
    simp [γ, k]
  have hget_k1 : γ[k + 1]'(by simp [γ, k]) = m := by
    simp [γ, k, List.getElem_append_right (by omega : k ≤ k + 1)]
  have hget_k2 : γ[k + 2]'(by simp [γ, k]) = b := by
    simp [γ, k, List.getElem_append_right (by omega : k ≤ k + 2)]
  have hget'_k : γ'[k]'(by simp [γ', k]) = a := by
    simp [γ', k]
  have hget'_k1 : γ'[k + 1]'(by simp [γ', k]) = b := by
    simp [γ', k, List.getElem_append_right (by omega : k ≤ k + 1)]
  have hget_ge : ∀ (i : ℕ) (hge : k + 2 ≤ i) (hi : i < γ.length),
      γ[i]'hi = γ'[i - 1]'(by simp [γ, γ', k] at hi ⊢; omega) := by
    intro i hge hi
    simp only [γ, γ']
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    obtain ⟨t, rfl⟩ : ∃ t, i = k + 2 + t := ⟨i - k - 2, by omega⟩
    have ht1 : l1.length + 2 + t - l1.length = t + 2 := by omega
    have ht2 : l1.length + 1 + t - l1.length = t + 1 := by omega
    have ht3 : l1.length + 2 + t - 1 = l1.length + 1 + t := by omega
    simp only [k, ht3, ht1, ht2, List.getElem_cons_succ]
  have hseg_map : ∀ (t : ℕ) (ht : t + 1 < γ.length),
      segment ℝ γ[t] γ[t + 1] ⊆
        segment ℝ (γ'[if t ≤ k then t else t - 1]'(by simp [γ, γ', k] at ht ⊢; split_ifs <;> omega))
                  (γ'[(if t ≤ k then t else t - 1) + 1]'(by simp [γ, γ', k] at ht ⊢; split_ifs <;> omega)) := by
    intro t ht
    by_cases htk : t + 1 < k
    · have h1 : t ≤ k := by omega
      simp only [if_pos h1]
      rw [hget_lt t (by omega), hget_lt (t + 1) htk]
    · by_cases htk1 : t + 1 = k
      · have h1 : t ≤ k := by omega
        simp only [if_pos h1]
        rw [hget_lt t (by omega)]
        have : γ[t + 1] = γ'[t + 1] := by
          simp only [htk1, hget_k, hget'_k]
        rw [this]
      · by_cases htk2 : t = k
        · subst htk2
          simp only [le_refl, ↓reduceIte, hget_k, hget_k1, hget'_k, hget'_k1]
          exact hseg_am
        · by_cases htk3 : t = k + 1
          · subst htk3
            have h1 : ¬ (k + 1 ≤ k) := by omega
            simp only [if_neg h1, Nat.add_sub_cancel, hget_k1, hget_k2, hget'_k, hget'_k1]
            exact hseg_mb
          · have h1 : ¬ (t ≤ k) := by omega
            have hge1 : k + 2 ≤ t := by omega
            have hge2 : k + 2 ≤ t + 1 := by omega
            simp only [if_neg h1]
            rw [hget_ge t hge1 (by omega), hget_ge (t + 1) hge2 ht]
            have heq : t + 1 - 1 = t - 1 + 1 := by omega
            simp only [heq, subset_refl]
  constructor
  · intro i hi
    by_cases h1 : i + 2 < k
    · rw [hget_lt i (by omega), hget_lt (i + 1) (by omega), hget_lt (i + 2) h1]
      exact hns.1 i (by simp [γ, γ', k] at hi ⊢; omega)
    · by_cases h2 : i + 2 = k
      · rw [hget_lt i (by omega), hget_lt (i + 1) (by omega)]
        have hk_eq : γ[i + 2] = γ'[i + 2] := by simp only [h2, hget_k, hget'_k]
        rw [hk_eq]
        exact hns.1 i (by simp [γ, γ', k] at hi ⊢; omega)
      · by_cases h3 : i + 1 = k
        · have hi_lt : i < k := by omega
          have hsub : segment ℝ γ[i] γ[i + 1] ∩ segment ℝ γ[i + 1] γ[i + 2] ⊆
              segment ℝ γ'[i] γ'[i + 1] ∩ segment ℝ γ'[i + 1] γ'[i + 2] := by
            have ha1 : γ[i] = γ'[i] := hget_lt i hi_lt
            have ha2 : γ[i + 1] = a := by simp only [h3, hget_k]
            have ha3 : γ[i + 2] = m := by
              have : i + 2 = k + 1 := by omega
              simp only [this, hget_k1]
            have ha2' : γ'[i + 1] = a := by simp only [h3, hget'_k]
            have ha3' : γ'[i + 2] = b := by
              have : i + 2 = k + 1 := by omega
              simp only [this, hget'_k1]
            rw [ha1, ha2, ha3, ha2', ha3']
            exact Set.inter_subset_inter_right _ hseg_am
          have hns_i := hns.1 i (by simp [γ, γ', k] at hi ⊢; omega)
          rw [hns_i] at hsub
          have ha_eq : γ'[i + 1] = γ[i + 1] := by simp only [h3, hget_k, hget'_k]
          rw [ha_eq] at hsub
          exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr
            ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
        · by_cases h4 : i = k
          · subst h4
            simp only [hget_k, hget_k1, hget_k2]
            exact hinter_am_mb
          · by_cases h5 : i = k + 1
            · subst h5
              have hsub : segment ℝ γ[k + 1] γ[k + 2] ∩ segment ℝ γ[k + 2] γ[k + 3] ⊆
                  segment ℝ γ'[k] γ'[k + 1] ∩ segment ℝ γ'[k + 1] γ'[k + 2] := by
                have hb1 : γ[k + 1] = m := hget_k1
                have hb2 : γ[k + 2] = b := hget_k2
                have hb3 : γ[k + 3] = γ'[k + 2] := hget_ge (k + 3) (by omega) hi
                rw [hb1, hb2, hb3, hget'_k, hget'_k1]
                exact Set.inter_subset_inter_left _ hseg_mb
              have hns_k := hns.1 k (by simp [γ, γ', k] at hi ⊢; omega)
              rw [hns_k] at hsub
              have hb_eq : γ'[k + 1] = γ[k + 2] := by simp only [hget'_k1, hget_k2]
              rw [hb_eq] at hsub
              exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr
                ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
            · have hge : k + 2 ≤ i := by omega
              rw [hget_ge i hge (by omega), hget_ge (i + 1) (by omega) (by omega),
                  hget_ge (i + 2) (by omega) hi]
              have hns_im := hns.1 (i - 1) (by simp [γ, γ', k] at hi ⊢; omega)
              have e1 : i + 1 - 1 = i - 1 + 1 := by omega
              have e2 : i + 2 - 1 = i - 1 + 2 := by omega
              simpa only [e1, e2] using hns_im
  · intro i j hi hj hij
    set i' := if i ≤ k then i else i - 1
    set j' := if j ≤ k then j else j - 1
    by_cases hgap : i' + 2 ≤ j'
    · have hdisj := hns.2 i' j'
        (by simp [γ, γ', k, i'] at hi ⊢; split_ifs <;> omega)
        (by simp [γ, γ', k, j'] at hj ⊢; split_ifs <;> omega) hgap
      exact hdisj.mono (hseg_map i hi) (hseg_map j hj)
    · have hcases : (i + 1 = k ∧ j = k + 1) ∨ (i = k ∧ j = k + 2) := by
        dsimp only [i', j'] at hgap
        split_ifs at hgap <;> omega
      rcases hcases with ⟨hi1, rfl⟩ | ⟨rfl, rfl⟩
      · have hi2' : i + 2 < γ'.length := by omega
        rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 : x ∈ segment ℝ γ'[i] γ'[i + 1] := by
          have := hseg_map i hi hxi
          have hle : i ≤ k := by omega
          simpa only [if_pos hle] using this
        have h2 : x ∈ segment ℝ a b :=
          hseg_mb (by simpa only [hget_k1, hget_k2] using hxj)
        have h3 : x ∈ segment ℝ γ'[i] γ'[i + 1] ∩ segment ℝ γ'[i + 1] γ'[i + 2] := by
          refine ⟨h1, ?_⟩
          have e1 : γ'[i + 1] = a := by simp only [hi1, hget'_k]
          have e2 : γ'[i + 2] = b := by
            have : i + 2 = k + 1 := by omega
            simp only [this, hget'_k1]
          rw [e1, e2]
          exact h2
        rw [hns.1 i hi2'] at h3
        rw [Set.mem_singleton_iff] at h3
        have hx_eq : x = a := by
          rw [h3]; simp only [hi1, hget'_k]
        rw [hx_eq, hget_k1, hget_k2] at hxj
        exact ha_not hxj
      · have hk2' : k + 2 < γ'.length := by omega
        rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 : x ∈ segment ℝ a b :=
          hseg_am (by simpa only [hget_k, hget_k1] using hxi)
        have h2 : x ∈ segment ℝ γ'[k + 1] γ'[k + 2] := by
          have := hseg_map (k + 2) hj hxj
          have hnot : ¬ (k + 2 ≤ k) := by omega
          simpa only [if_neg hnot, show k + 2 - 1 = k + 1 by omega] using this
        have h3 : x ∈ segment ℝ γ'[k] γ'[k + 1] ∩ segment ℝ γ'[k + 1] γ'[k + 2] := by
          refine ⟨?_, h2⟩
          rw [hget'_k, hget'_k1]
          exact h1
        rw [hns.1 k hk2'] at h3
        rw [Set.mem_singleton_iff] at h3
        have hx_eq : x = b := by
          rw [h3]; exact hget'_k1
        rw [hx_eq, hget_k, hget_k1] at hxi
        exact hb_not hxi

private lemma reduce_to_isReduced
    (hred : ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
      (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
      force γ = force γ' → NoSelfIntersection γ') :
    ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
      force γ = force γ' → NoSelfIntersection γ' := by
  intro γ γ'
  induction hn : γ'.length using Nat.strong_induction_on generalizing γ' with
  | h n ih =>
    intro hγ hγ' hgen hforce
    by_cases hr : ∀ (i : ℕ) (h : i + 2 < γ'.length),
        direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]
    · exact hred γ γ' hγ hγ' hgen hr hforce
    · push Not at hr
      rcases hr with ⟨i, hi, hdir⟩
      set l1 := γ'.take i
      set a := γ'[i]
      set m := γ'[i + 1]
      set b := γ'[i + 2]
      set l2 := γ'.drop (i + 3)
      have hsplit : γ' = l1 ++ a :: m :: b :: l2 := by
        have h1 : γ'.take i ++ γ'.drop i = γ' := List.take_append_drop i γ'
        have h2 : γ'.drop i = a :: m :: b :: l2 := by
          rw [List.drop_eq_getElem_cons (by omega : i < γ'.length)]
          congr 1
          rw [List.drop_eq_getElem_cons (by omega : i + 1 < γ'.length)]
          congr 1
          rw [List.drop_eq_getElem_cons hi]
        rw [← h2, h1]
      have ham : a ≠ m := hγ' i (by omega)
      have hmb : m ≠ b := hγ' (i + 1) (by omega)
      set γ'' := l1 ++ a :: b :: l2
      have hlen : γ''.length < n := by
        rw [← hn, hsplit]
        simp [γ'']
      have hγ''_rope : IsRope γ'' := by
        rw [hsplit] at hγ'
        exact isRope_contract_step hγ' hdir
      have hforce'' : force γ = force γ'' := by
        rw [hforce, hsplit]
        exact (force_contract_step l1 l2 ham hmb hdir).symm
      have hns'' : NoSelfIntersection γ'' := ih γ''.length hlen γ'' rfl hγ hγ''_rope hgen hforce''
      rw [hsplit]
      exact noSelfIntersection_expand_step ham hmb hdir hns''

def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    γ.length ≤ 2 → force γ = force γ' → NoSelfIntersection γ'

def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    3 ≤ γ.length → γ.length ≤ 5 → force γ = force γ' → NoSelfIntersection γ'

def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    6 ≤ γ.length → force γ = force γ' →
    ∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

def H4 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]) →
    6 ≤ γ.length → force γ = force γ' →
    ∀ (i j : ℕ) (hi : i + 1 < γ'.length) (hj : j + 1 < γ'.length),
      i + 2 ≤ j → Disjoint (segment ℝ γ'[i] γ'[i + 1]) (segment ℝ γ'[j] γ'[j + 1])

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_364543.main := by
  intro h1 h2 h3 h4
  apply reduce_to_isReduced
  intro γ γ' hγ hγ' hgen hred hforce
  by_cases hle2 : γ.length ≤ 2
  · exact h1 γ γ' hγ hγ' hgen hred hle2 hforce
  · by_cases hle5 : γ.length ≤ 5
    · exact h2 γ γ' hγ hγ' hgen hred (by omega) hle5 hforce
    · have hge6 : 6 ≤ γ.length := by omega
      have hnh := h3 γ γ' hγ hγ' hgen hred hge6 hforce
      refine ⟨?_, h4 γ γ' hγ hγ' hgen hred hnh hge6 hforce⟩
      intro i hi
      exact seg_inter_eq_singleton_of_no_hairpin (hγ' i (by omega)) (hγ' (i + 1) (by omega)) (hnh i hi)

end OMA.R_mo_364543_R1
