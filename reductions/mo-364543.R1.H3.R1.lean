import OMAReductions.R_mo_364543_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1

open Classical in
private noncomputable def edgeDeg (γ : List E) (z : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum

private noncomputable def totalLength (γ : List E) : ℝ :=
  ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum

private def IsFaceSupported (γ : List E) (k : ℕ) (b : E) : Prop :=
  ∃ L : E →ₗ[ℝ] ℝ,
    (∀ y ∈ γ, L y ≤ L b) ∧
    (∀ (j : ℕ) (hj : j < γ.length), (j + 1 = k ∨ k + 1 = j) → L γ[j] = L b) ∧
    (∀ (j : ℕ) (hj : j < γ.length), j ≠ k → j + 1 ≠ k → k + 1 ≠ j → L γ[j] < L b)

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

private lemma collinear_of_direction_eq_or_neg {a b c : E} (hab : a ≠ b) (hbc : b ≠ c)
    (h : direction a b = direction b c ∨ direction a b = -direction b c) :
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
    rcases h with h1 | h2
    · refine ⟨‖c - b‖, ?_⟩
      rw [h1, smul_direction hbc, vadd_eq_add]
      abel
    · refine ⟨-‖c - b‖, ?_⟩
      rw [h2, smul_neg, neg_smul, neg_neg, smul_direction hbc, vadd_eq_add]
      abel

private lemma norm_sub_lt_two_of_unit_ne_neg {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ -v) : ‖u - v‖ < 2 := by
  have hle : ‖u - v‖ ≤ 2 := by
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ = 1 + 1 := by rw [hu, hv]
      _ = 2 := by norm_num
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hsq : ‖u - v‖ ^ 2 = 4 := by rw [heq]; norm_num
    have hexp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ E _ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
    rw [hu, hv] at hexp
    have hinn : @inner ℝ E _ u v = -1 := by linarith
    have hadd_sq : ‖u + v‖ ^ 2 = 0 := by
      have hexp2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * @inner ℝ E _ u v + ‖v‖ ^ 2 := norm_add_sq_real u v
      rw [hu, hv, hinn] at hexp2
      linarith
    have hadd0 : u + v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hadd_sq)
    exact hne (eq_neg_of_add_eq_zero_left hadd0)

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

private lemma force_generic_norm_lt_two {γ : List E} (hgen : IsGeneric γ) (z : E) :
    ‖force γ z‖ < 2 := by
  by_cases hz : z ∈ γ
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hz
    have hnd : (l1 ++ z :: l2).Nodup := hgen.1
    rw [List.nodup_append] at hnd
    have hz1 : z ∉ l1 := fun h => hnd.2.2 z h z (List.mem_cons_self ..) rfl
    have hz2 : z ∉ l2 := (List.nodup_cons.mp hnd.2.1).1
    rw [force_split_cons]
    have hleft : force (l1 ++ [z]) z =
        match l1.getLast? with
        | none => 0
        | some a => direction a z := by
      cases hl1 : l1.reverse with
      | nil =>
        have : l1 = [] := List.reverse_eq_nil_iff.mp hl1
        subst this
        simp [force_single]
      | cons a rest =>
        have hl1eq : l1 = rest.reverse ++ [a] := by
          have := congrArg List.reverse hl1
          simpa using this
        rw [hl1eq]
        have hlast : (rest.reverse ++ [a]).getLast? = some a := by simp
        rw [hlast]
        have hza : z ∉ rest.reverse ++ [a] := hl1eq ▸ hz1
        have hz_rest : z ∉ rest.reverse := fun h => hza (List.mem_append_left _ h)
        have hza_ne : z ≠ a := fun h => hza (by simp [h])
        have hsplit : (rest.reverse ++ [a]) ++ [z] = rest.reverse ++ a :: [z] := by simp
        rw [hsplit, force_split_cons]
        have hzero : force (rest.reverse ++ [a]) z = 0 := by
          apply force_eq_zero_of_not_mem
          intro hm
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hz_rest hm
          · exact hza_ne rfl
        rw [hzero, zero_add, force_cons_cons, force_single, add_zero]
        simp [hza_ne]
    have hright : force (z :: l2) z =
        match l2 with
        | [] => 0
        | b :: _ => -direction z b := by
      cases l2 with
      | nil => simp [force_single]
      | cons b rest =>
        rw [force_cons_cons]
        have hzb : z ≠ b := fun h => hz2 (by simp [h])
        have hzero : force (b :: rest) z = 0 := force_eq_zero_of_not_mem hz2
        rw [hzero, add_zero]
        simp [hzb]
    rw [hleft, hright]
    cases hl1 : l1.getLast? with
    | none =>
      cases l2 with
      | nil => simp
      | cons b rest =>
        have hzb : z ≠ b := fun h => hz2 (by simp [h])
        simp [direction_norm_eq_one hzb]
    | some a =>
      have ha_mem : a ∈ l1 := List.mem_of_getLast? hl1
      have haz : a ≠ z := fun h => hz1 (h ▸ ha_mem)
      cases l2 with
      | nil =>
        simp [direction_norm_eq_one haz]
      | cons b rest =>
        have hzb : z ≠ b := fun h => hz2 (by simp [h])
        have hab : a ≠ b := fun h => hnd.2.2 a ha_mem b (by simp) h
        have ha_in : a ∈ l1 ++ z :: b :: rest := List.mem_append_left _ ha_mem
        have hz_in : z ∈ l1 ++ z :: b :: rest := by simp
        have hb_in : b ∈ l1 ++ z :: b :: rest := by simp
        have hncol : ¬ Collinear ℝ ({a, z, b} : Set E) :=
          hgen.2.1 a ha_in z hz_in b hb_in haz hab hzb
        have hne_neg : direction a z ≠ -direction z b := fun heq =>
          hncol (collinear_of_direction_eq_or_neg haz hzb (Or.inr heq))
        simpa [sub_eq_add_neg] using
          norm_sub_lt_two_of_unit_ne_neg (direction_norm_eq_one haz) (direction_norm_eq_one hzb) hne_neg
  · rw [force_eq_zero_of_not_mem hz, norm_zero]
    norm_num

private lemma force_generic_head_ne_zero {γ : List E} (hgen : IsGeneric γ) (hge2 : 2 ≤ γ.length) :
    force γ γ[0] ≠ 0 := by
  cases γ with
  | nil => simp at hge2
  | cons a rest =>
    cases rest with
    | nil => simp at hge2
    | cons b tl =>
      have hnd := List.nodup_cons.mp hgen.1
      have hab : a ≠ b := fun h => hnd.1 (by simp [h])
      have hzero : force (b :: tl) a = 0 := force_eq_zero_of_not_mem hnd.1
      simp only [List.getElem_cons_zero]
      rw [force_cons_cons, hzero, add_zero]
      simp only [hab, ↓reduceIte, zero_sub, neg_smul, one_smul]
      intro h0
      have h1 := direction_norm_eq_one hab
      have h2 : direction a b = 0 := neg_eq_zero.mp h0
      rw [h2, norm_zero] at h1
      norm_num at h1

private lemma exists_crossing_edge {l : List E} {P : E → Prop}
    {x y : E} (hx : x ∈ l) (hPx : P x) (hy : y ∈ l) (hPy : ¬ P y) :
    ∃ p ∈ l.zip l.tail, (P p.1 ∧ ¬ P p.2) ∨ (¬ P p.1 ∧ P p.2) := by
  induction l generalizing x y with
  | nil => simp at hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx hy
      subst hx; subst hy
      exact absurd hPx hPy
    | cons b rest =>
      by_cases hPa : P a
      · by_cases hPb : P b
        · have hy' : y ∈ b :: rest := by
            rcases List.mem_cons.mp hy with rfl | h
            · exact absurd hPa hPy
            · exact h
          obtain ⟨p, hp, hcross⟩ := ih (List.mem_cons_self ..) hPb hy' hPy
          exact ⟨p, List.mem_cons_of_mem _ hp, hcross⟩
        · exact ⟨(a, b), by simp, Or.inl ⟨hPa, hPb⟩⟩
      · by_cases hPb : P b
        · exact ⟨(a, b), by simp, Or.inr ⟨hPa, hPb⟩⟩
        · have hx' : x ∈ b :: rest := by
            rcases List.mem_cons.mp hx with rfl | h
            · exact absurd hPx hPa
            · exact h
          obtain ⟨p, hp, hcross⟩ := ih hx' hPx (List.mem_cons_self ..) hPb
          exact ⟨p, List.mem_cons_of_mem _ hp, hcross⟩

private lemma sum_edges_dual_eval (S : Finset E) (f : E →ₗ[ℝ] ℝ) (es : List (E × E)) :
    ∑ z ∈ S, f ((es.map fun p =>
      ((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2).sum) =
    (es.map fun p =>
      ((if p.2 ∈ S then (1 : ℝ) else 0) - (if p.1 ∈ S then 1 else 0)) * f (direction p.1 p.2)).sum := by
  classical
  induction es with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib, ih]
    congr 1
    simp only [map_smul, smul_eq_mul, sub_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      ite_mul, Finset.sum_ite_eq']

private lemma list_sum_pos_of_nonneg_of_exists_pos {l : List ℝ}
    (hnn : ∀ r ∈ l, 0 ≤ r) (hpos : ∃ r ∈ l, 0 < r) : 0 < l.sum := by
  induction l with
  | nil => rcases hpos with ⟨_, h, _⟩; simp at h
  | cons a tl ih =>
    simp only [List.sum_cons]
    rcases hpos with ⟨r, hr, hrpos⟩
    rcases List.mem_cons.mp hr with rfl | hrtl
    · have htl : 0 ≤ tl.sum := List.sum_nonneg (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      linarith
    · have ha : 0 ≤ a := hnn a (List.mem_cons_self ..)
      have htl : 0 < tl.sum := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) ⟨r, hrtl, hrpos⟩
      linarith

private lemma mem_convexHull_of_force_eq {γ γ' : List E} (hγ' : IsRope γ') (hgen : IsGeneric γ)
    (hge2 : 2 ≤ γ.length) (hforce : force γ = force γ') :
    ∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ} := by
  classical
  intro x0 hx0
  by_contra hnot
  have hfin : ({y : E | y ∈ γ} : Set E).Finite := γ.finite_toSet
  have hconv : Convex ℝ (convexHull ℝ {y : E | y ∈ γ}) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ {y : E | y ∈ γ}) := hfin.isClosed_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hfu_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  set S : Finset E := γ'.toFinset
  have hS : S.Nonempty := ⟨x0, List.mem_toFinset.mpr hx0⟩
  obtain ⟨xmax, hxmax_S, hxmax_max⟩ := S.exists_max_image f hS
  set M : ℝ := f xmax
  have hx0_S : x0 ∈ S := List.mem_toFinset.mpr hx0
  have hM_gt : u < M := lt_of_lt_of_le hu_lt (hxmax_max x0 hx0_S)
  set Top : Finset E := S.filter (fun z => f z = M)
  have hTop_zero : ∑ z ∈ Top, f (force γ' z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hfz : f z = M := (Finset.mem_filter.mp hz).2
    have hz_not_γ : z ∉ γ := by
      intro hmem
      have hlt : f z < u := hfu_lt z (subset_convexHull ℝ {y : E | y ∈ γ} hmem)
      linarith
    rw [← hforce, force_eq_zero_of_not_mem hz_not_γ, map_zero]
  have hsum_eq := sum_edges_dual_eval Top f.toLinearMap (γ'.zip γ'.tail)
  have hsum_zero : ((γ'.zip γ'.tail).map fun p =>
      ((if p.2 ∈ Top then (1 : ℝ) else 0) - (if p.1 ∈ Top then 1 else 0)) *
        f (direction p.1 p.2)).sum = 0 := by
    simpa [force] using hsum_eq.symm.trans hTop_zero
  have hterm_nonneg : ∀ p ∈ γ'.zip γ'.tail,
      0 ≤ ((if p.2 ∈ Top then (1 : ℝ) else 0) - (if p.1 ∈ Top then 1 else 0)) *
        f (direction p.1 p.2) := by
    intro p hp
    have hmem := mem_of_mem_zip_tail hp
    have hp1S : p.1 ∈ S := List.mem_toFinset.mpr hmem.1
    have hp2S : p.2 ∈ S := List.mem_toFinset.mpr hmem.2
    have hne : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
    have hnorm_pos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hdir : f (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (f p.2 - f p.1) := by
      simp only [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    by_cases h1 : p.1 ∈ Top <;> by_cases h2 : p.2 ∈ Top
    · simp [h1, h2]
    · have hf1 : f p.1 = M := (Finset.mem_filter.mp h1).2
      have hf2 : f p.2 < M := lt_of_le_of_ne (hxmax_max p.2 hp2S)
        (fun h => h2 (Finset.mem_filter.mpr ⟨hp2S, h⟩))
      simp only [h1, h2, ↓reduceIte, zero_sub, neg_mul]
      have : 0 < ‖p.2 - p.1‖⁻¹ * (f p.1 - f p.2) := mul_pos (inv_pos.mpr hnorm_pos) (by linarith)
      linarith
    · have hf2 : f p.2 = M := (Finset.mem_filter.mp h2).2
      have hf1 : f p.1 < M := lt_of_le_of_ne (hxmax_max p.1 hp1S)
        (fun h => h1 (Finset.mem_filter.mpr ⟨hp1S, h⟩))
      simp only [h1, h2, ↓reduceIte, sub_zero, one_mul]
      exact le_of_lt (mul_pos (inv_pos.mpr hnorm_pos) (by linarith))
    · simp [h1, h2]
  have hγ0_mem_γ' : γ[0] ∈ γ' := by
    by_contra hnot'
    have h0 := force_eq_zero_of_not_mem hnot'
    rw [← hforce] at h0
    exact force_generic_head_ne_zero hgen hge2 h0
  have hγ0_not_Top : γ[0] ∉ Top := by
    intro hmem
    have hf0 : f γ[0] = M := (Finset.mem_filter.mp hmem).2
    have hlt : f γ[0] < u := hfu_lt γ[0] (subset_convexHull ℝ {y : E | y ∈ γ} (List.getElem_mem _))
    linarith
  have hxmax_in_γ' : xmax ∈ γ' := List.mem_toFinset.mp hxmax_S
  have hxmax_in_Top : xmax ∈ Top := Finset.mem_filter.mpr ⟨hxmax_S, rfl⟩
  obtain ⟨p, hp, hcross⟩ := exists_crossing_edge hxmax_in_γ' hxmax_in_Top hγ0_mem_γ' hγ0_not_Top
  have hp_pos : 0 < ((if p.2 ∈ Top then (1 : ℝ) else 0) - (if p.1 ∈ Top then 1 else 0)) *
      f (direction p.1 p.2) := by
    have hmem := mem_of_mem_zip_tail hp
    have hp1S : p.1 ∈ S := List.mem_toFinset.mpr hmem.1
    have hp2S : p.2 ∈ S := List.mem_toFinset.mpr hmem.2
    have hne : p.1 ≠ p.2 := ne_of_mem_zip_tail hγ' hp
    have hnorm_pos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hdir : f (direction p.1 p.2) = ‖p.2 - p.1‖⁻¹ * (f p.2 - f p.1) := by
      simp only [direction, map_smul, map_sub, smul_eq_mul]
    rw [hdir]
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hf1 : f p.1 = M := (Finset.mem_filter.mp h1).2
      have hf2 : f p.2 < M := lt_of_le_of_ne (hxmax_max p.2 hp2S)
        (fun h => h2 (Finset.mem_filter.mpr ⟨hp2S, h⟩))
      simp only [h1, h2, ↓reduceIte, zero_sub, neg_mul]
      have : 0 < ‖p.2 - p.1‖⁻¹ * (f p.1 - f p.2) := mul_pos (inv_pos.mpr hnorm_pos) (by linarith)
      linarith
    · have hf2 : f p.2 = M := (Finset.mem_filter.mp h2).2
      have hf1 : f p.1 < M := lt_of_le_of_ne (hxmax_max p.1 hp1S)
        (fun h => h1 (Finset.mem_filter.mpr ⟨hp1S, h⟩))
      simp only [h1, h2, ↓reduceIte, sub_zero, one_mul]
      exact mul_pos (inv_pos.mpr hnorm_pos) (by linarith)
  have hsum_pos : 0 < ((γ'.zip γ'.tail).map fun p =>
      ((if p.2 ∈ Top then (1 : ℝ) else 0) - (if p.1 ∈ Top then 1 else 0)) *
        f (direction p.1 p.2)).sum := by
    apply list_sum_pos_of_nonneg_of_exists_pos
    · intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨q, hq, rfl⟩
      exact hterm_nonneg q hq
    · exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hp_pos⟩
  linarith

private lemma sum_edges_inner_self (S : Finset E) (es : List (E × E))
    (hS : ∀ p ∈ es, p.1 ∈ S ∧ p.2 ∈ S) :
    ∑ z ∈ S, @inner ℝ E _ ((es.map fun p =>
      ((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2).sum) z =
    (es.map fun p => ‖p.2 - p.1‖).sum := by
  classical
  induction es with
  | nil => simp
  | cons p ps ih =>
    have hp := hS p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 ∈ S ∧ q.2 ∈ S := fun q hq => hS q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, inner_add_left, Finset.sum_add_distrib, ih hps]
    congr 1
    have hstep : ∀ z ∈ S,
        @inner ℝ E _ (((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2) z =
        (if z = p.2 then @inner ℝ E _ (direction p.1 p.2) z else 0) -
        (if z = p.1 then @inner ℝ E _ (direction p.1 p.2) z else 0) := by
      intro z _
      rw [real_inner_smul_left, sub_mul]
      by_cases h2 : z = p.2 <;> by_cases h1 : z = p.1 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' S p.2, Finset.sum_ite_eq' S p.1]
    simp only [hp.1, hp.2, ↓reduceIte, ← inner_sub_right]
    by_cases heq : p.1 = p.2
    · rw [heq]; simp
    · have hpos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
      simp only [direction, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hpos]

private lemma totalLength_eq_of_force_eq {γ γ' : List E} (hforce : force γ = force γ') :
    totalLength γ' = totalLength γ := by
  classical
  set S : Finset E := γ.toFinset ∪ γ'.toFinset
  have h1 := sum_edges_inner_self S (γ.zip γ.tail) (fun p hp => by
    have hm := mem_of_mem_zip_tail hp
    exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr hm.1),
           Finset.mem_union_left _ (List.mem_toFinset.mpr hm.2)⟩)
  have h2 := sum_edges_inner_self S (γ'.zip γ'.tail) (fun p hp => by
    have hm := mem_of_mem_zip_tail hp
    exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hm.1),
           Finset.mem_union_right _ (List.mem_toFinset.mpr hm.2)⟩)
  have heq : ∑ z ∈ S, @inner ℝ E _ (force γ z) z = ∑ z ∈ S, @inner ℝ E _ (force γ' z) z := by
    rw [hforce]
  simpa [force, totalLength] using h2.symm.trans (heq.symm.trans h1)

private lemma norm_edges_force_le_deg (es : List (E × E)) (hne : ∀ p ∈ es, p.1 ≠ p.2) (z : E) :
    ‖(es.map fun p =>
      ((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2).sum‖ ≤
    ((es.map fun p => if z = p.1 ∨ z = p.2 then (1 : ℕ) else 0).sum : ℝ) := by
  classical
  induction es with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih hps))
    by_cases h1 : z = p.1
    · have h2 : z ≠ p.2 := h1 ▸ hp
      rw [if_neg h2, if_pos h1, if_pos (Or.inl h1)]
      simp only [zero_sub, neg_smul, one_smul, norm_neg, Nat.cast_one]
      exact le_of_eq (direction_norm_eq_one hp)
    · by_cases h2 : z = p.2
      · rw [if_pos h2, if_neg h1, if_pos (Or.inr h2)]
        simp only [sub_zero, one_smul, Nat.cast_one]
        exact le_of_eq (direction_norm_eq_one hp)
      · rw [if_neg h2, if_neg h1, if_neg (by tauto)]
        simp

private lemma hairpin_rem_deg_bound {γ' : List E} (hγ' : IsRope γ')
    {i : ℕ} (hi : i + 2 < γ'.length)
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2]) :
    2 - ‖force γ' γ'[i + 1]‖ ≤ ((edgeDeg γ' γ'[i + 1] - 2 : ℕ) : ℝ) ∧
    2 ≤ edgeDeg γ' γ'[i + 1] := by
  classical
  set l1 := γ'.take i
  set a := γ'[i]
  set b := γ'[i + 1]
  set c := γ'[i + 2]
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
  have hbc : b ≠ c := hγ' (i + 1) (by omega)
  set es1 := (l1 ++ [a]).zip (l1 ++ [a]).tail
  set es2 := (c :: l2).zip l2
  have hzip : γ'.zip γ'.tail = es1 ++ (a, b) :: (b, c) :: es2 := by
    conv_lhs => rw [hsplit]
    rw [zip_tail_append_cons l1 a (b :: c :: l2)]
    simp [es1, es2]
  have hne_all : ∀ p ∈ γ'.zip γ'.tail, p.1 ≠ p.2 := fun p hp => ne_of_mem_zip_tail hγ' hp
  have hne_rem : ∀ p ∈ es1 ++ es2, p.1 ≠ p.2 := by
    intro p hp
    apply hne_all
    rw [hzip]
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hdeg_split : edgeDeg γ' b =
      2 + ((es1 ++ es2).map fun p => if b = p.1 ∨ b = p.2 then 1 else 0).sum := by
    simp only [edgeDeg, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    simp only [or_true, true_or, ↓reduceIte]
    omega
  have hforce_split : force γ' b =
      (2 : ℝ) • direction a b +
      ((es1 ++ es2).map fun p =>
        ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum := by
    simp only [force, hzip, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    simp only [hab.symm, hbc, ↓reduceIte, sub_zero, zero_sub, one_smul, neg_smul]
    rw [← hh]
    module
  have hnorm2 : ‖(2 : ℝ) • direction a b‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      direction_norm_eq_one hab, mul_one]
  set remF := ((es1 ++ es2).map fun p =>
      ((if b = p.2 then (1 : ℝ) else 0) - (if b = p.1 then 1 else 0)) • direction p.1 p.2).sum
  have htri : 2 - ‖force γ' b‖ ≤ ‖remF‖ := by
    have hsub : (2 : ℝ) • direction a b = force γ' b - remF := by
      rw [hforce_split]; abel
    have hle : 2 ≤ ‖force γ' b‖ + ‖remF‖ := by
      calc (2 : ℝ) = ‖(2 : ℝ) • direction a b‖ := hnorm2.symm
        _ = ‖force γ' b - remF‖ := by rw [hsub]
        _ ≤ ‖force γ' b‖ + ‖remF‖ := norm_sub_le _ _
    linarith
  have hrem_le := norm_edges_force_le_deg (es1 ++ es2) hne_rem b
  have hge2 : 2 ≤ edgeDeg γ' b := by omega
  have hsub_deg : edgeDeg γ' b - 2 =
      ((es1 ++ es2).map fun p => if b = p.1 ∨ b = p.2 then 1 else 0).sum := by omega
  rw [hsub_deg]
  exact ⟨htri.trans hrem_le, hge2⟩

private lemma hairpin_edgeDeg_ge_three {γ γ' : List E} (hγ' : IsRope γ') (hgen : IsGeneric γ)
    (hforce : force γ = force γ') {i : ℕ} (hi : i + 2 < γ'.length)
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2]) :
    3 ≤ edgeDeg γ' γ'[i + 1] := by
  obtain ⟨hbound, hge2⟩ := hairpin_rem_deg_bound hγ' hi hh
  have hlt2 : ‖force γ' γ'[i + 1]‖ < 2 := by
    rw [← hforce]
    exact force_generic_norm_lt_two hgen _
  have hpos : (0 : ℝ) < ((edgeDeg γ' γ'[i + 1] - 2 : ℕ) : ℝ) := by linarith
  have hnat : 0 < edgeDeg γ' γ'[i + 1] - 2 := by exact_mod_cast hpos
  omega

private lemma hairpin_steiner_edgeDeg_ge_four {γ γ' : List E} (hγ' : IsRope γ')
    (hforce : force γ = force γ') {i : ℕ} (hi : i + 2 < γ'.length)
    (hh : direction γ'[i] γ'[i + 1] = -direction γ'[i + 1] γ'[i + 2])
    (hnot : γ'[i + 1] ∉ γ) :
    4 ≤ edgeDeg γ' γ'[i + 1] := by
  obtain ⟨hbound, hge2⟩ := hairpin_rem_deg_bound hγ' hi hh
  have hzero : force γ' γ'[i + 1] = 0 := by
    rw [← hforce]
    exact force_eq_zero_of_not_mem hnot
  rw [hzero, norm_zero, sub_zero] at hbound
  have hnat : 2 ≤ edgeDeg γ' γ'[i + 1] - 2 := by exact_mod_cast hbound
  omega

open Classical in
/-- No hairpin at a face-supported vertex of `γ`. -/
def H1 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    6 ≤ γ.length → force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      3 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      (∃ (k : ℕ) (hk : k < γ.length), γ[k] = γ'[i + 1] ∧
        ∃ L : E →ₗ[ℝ] ℝ,
          (∀ y ∈ γ, L y ≤ L γ'[i + 1]) ∧
          (∀ (j : ℕ) (hj : j < γ.length), (j + 1 = k ∨ k + 1 = j) → L γ[j] = L γ'[i + 1]) ∧
          (∀ (j : ℕ) (hj : j < γ.length), j ≠ k → j + 1 ≠ k → k + 1 ≠ j → L γ[j] < L γ'[i + 1])) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No hairpin at a non-face-supported endpoint of `γ`. -/
def H2 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    6 ≤ γ.length → force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      3 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      (∃ (k : ℕ) (hk : k < γ.length), γ[k] = γ'[i + 1] ∧
        (k = 0 ∨ k + 1 = γ.length) ∧
        ¬ ∃ L : E →ₗ[ℝ] ℝ,
          (∀ y ∈ γ, L y ≤ L γ'[i + 1]) ∧
          (∀ (j : ℕ) (hj : j < γ.length), (j + 1 = k ∨ k + 1 = j) → L γ[j] = L γ'[i + 1]) ∧
          (∀ (j : ℕ) (hj : j < γ.length), j ≠ k → j + 1 ≠ k → k + 1 ≠ j → L γ[j] < L γ'[i + 1])) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No hairpin at a non-face-supported interior vertex of `γ`. -/
def H3 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    6 ≤ γ.length → force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      3 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      (∃ (k : ℕ) (hk : k < γ.length), γ[k] = γ'[i + 1] ∧
        0 < k ∧ k + 1 < γ.length ∧
        ¬ ∃ L : E →ₗ[ℝ] ℝ,
          (∀ y ∈ γ, L y ≤ L γ'[i + 1]) ∧
          (∀ (j : ℕ) (hj : j < γ.length), (j + 1 = k ∨ k + 1 = j) → L γ[j] = L γ'[i + 1]) ∧
          (∀ (j : ℕ) (hj : j < γ.length), j ≠ k → j + 1 ≠ k → k + 1 ≠ j → L γ[j] < L γ'[i + 1])) →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

open Classical in
/-- No hairpin at a Steiner vertex (a vertex of `γ'` outside `γ`). -/
def H4 : Prop :=
  ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    (∀ (i : ℕ) (h : i + 2 < γ'.length), direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2]) →
    6 ≤ γ.length → force γ = force γ' →
    (∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ}) →
    ((γ'.zip γ'.tail).map fun p => ‖p.2 - p.1‖).sum =
      ((γ.zip γ.tail).map fun p => ‖p.2 - p.1‖).sum →
    ∀ (i : ℕ) (hi : i + 2 < γ'.length),
      4 ≤ ((γ'.zip γ'.tail).map fun p => if γ'[i + 1] = p.1 ∨ γ'[i + 1] = p.2 then 1 else 0).sum →
      γ'[i + 1] ∉ γ →
      direction γ'[i] γ'[i + 1] ≠ -direction γ'[i + 1] γ'[i + 2]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_364543_R1.H3 := by
  intro h1 h2 h3 h4 γ γ' hγ hγ' hgen hred hge6 hforce i hi hh
  have hch : ∀ x ∈ γ', x ∈ convexHull ℝ {y : E | y ∈ γ} :=
    mem_convexHull_of_force_eq hγ' hgen (by omega) hforce
  have hlen : totalLength γ' = totalLength γ := totalLength_eq_of_force_eq hforce
  have hdeg3 : 3 ≤ edgeDeg γ' γ'[i + 1] := hairpin_edgeDeg_ge_three hγ' hgen hforce hi hh
  by_cases hmem : γ'[i + 1] ∈ γ
  · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hmem
    by_cases hfs : IsFaceSupported γ k γ'[i + 1]
    · exact h1 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg3 ⟨k, hk, hgk, hfs⟩ hh
    · by_cases hend : k = 0 ∨ k + 1 = γ.length
      · exact h2 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg3 ⟨k, hk, hgk, hend, hfs⟩ hh
      · exact h3 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg3
          ⟨k, hk, hgk, by omega, by omega, hfs⟩ hh
  · have hdeg4 : 4 ≤ edgeDeg γ' γ'[i + 1] := hairpin_steiner_edgeDeg_ge_four hγ' hforce hi hh hmem
    exact h4 γ γ' hγ hγ' hgen hred hge6 hforce hch hlen i hi hdeg4 hmem hh

end OMA.R_mo_364543_R1_H3_R1
