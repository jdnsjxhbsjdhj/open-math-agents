import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

open Classical in
private noncomputable def edgeDeg (γ : List E) (z : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum

open Classical in
private noncomputable def edgeCount (γ : List E) (x y : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum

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
  classical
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
    edgeCount γ' (γ[0]'(by omega)) (γ[1]'(by omega)) = 0 := by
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
  exact ⟨hpb, hqb, hpe, hqe, hpq, hpx1, hqx1,
    by rw [edgeCount_symm]; exact he_eq2,
    by rw [edgeCount_symm]; exact hp_eq1,
    by rw [edgeCount_symm]; exact hq_eq1,
    by rw [hb, edgeCount_symm]; exact hx1_zero⟩
private noncomputable def projection (d x : E) : ℝ := @inner ℝ E _ d x

open Classical in
private noncomputable def below (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => projection d x < t

open Classical in
private noncomputable def above (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => t ≤ projection d x

open Classical in
private noncomputable def negativeCrossing (S : Finset E) (w : E → E → ℝ) (d : E) (t : ℝ) :
    Finset (E × E) :=
  ((below S d t) ×ˢ (above S d t)).filter fun p => w p.1 p.2 < 0

private def balanced (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0

private def cutBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℝ,
    projection (direction u v) u < t → t ≤ projection (direction u v) v →
    w u v ≤ (negativeCrossing S w (direction u v) t).card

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

private def intNormSq (v : Fin 3 → ℤ) : ℤ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private def parityStatement : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (a p q s : Fin 3 → ℤ),
    intNormSq a = (N : ℤ) ^ 2 → intNormSq p = (N : ℤ) ^ 2 →
    intNormSq q = (N : ℤ) ^ 2 → intNormSq s = (N : ℤ) ^ 2 →
    (∀ j, 2 * a j + p j + q j = s j) → False

private def integralHead (a p q s : E) : Prop :=
  ∃ (N : ℕ), 0 < N ∧ ∃ (A P Q Z : Fin 3 → ℤ),
    (∀ j, (A j : ℝ) = (N : ℝ) * a j) ∧
    (∀ j, (P j : ℝ) = (N : ℝ) * p j) ∧
    (∀ j, (Q j : ℝ) = (N : ℝ) * q j) ∧
    (∀ j, (Z j : ℝ) = (N : ℝ) * s j)

private lemma exclude_integral_head (h : parityStatement) {a p q s : E}
    (ha : ‖a‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hs : ‖s‖ = 1)
    (hforce : (2 : ℝ) • a + p + q = s) : ¬ integralHead a p q s := by
  rintro ⟨N, hN, A, P, Q, Z, hA, hP, hQ, hZ⟩
  have hnorm (v : E) (V : Fin 3 → ℤ) (hv : ‖v‖ = 1)
      (hV : ∀ j, (V j : ℝ) = (N : ℝ) * v j) : intNormSq V = (N : ℤ) ^ 2 := by
    have hv' := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_three] at hv'
    unfold intNormSq
    have hR : (V 0 : ℝ)^2 + (V 1 : ℝ)^2 + (V 2 : ℝ)^2 = (N : ℝ)^2 := by
      rw [hV 0, hV 1, hV 2]
      linear_combination -(N : ℝ)^2 * hv'
    exact_mod_cast hR
  apply h N hN A P Q Z (hnorm a A ha hA) (hnorm p P hp hP)
    (hnorm q Q hq hQ) (hnorm s Z hs hZ)
  intro j
  have hj := congrArg (fun v : E => v j) hforce
  change (2 : ℝ) * a j + p j + q j = s j at hj
  have hR : (2 : ℝ) * A j + P j + Q j = Z j := by
    rw [hA j, hP j, hQ j, hZ j]
    linear_combination (N : ℝ) * hj
  exact_mod_cast hR

open Classical in
private noncomputable def vertexDegree (S : Finset E) (m : E → E → ℕ) (v : E) : ℕ :=
  ∑ u ∈ S.erase v, m u v

open Classical in
private noncomputable def dropsAt (γ : List E) (m : E → E → ℕ) (v : E) : ℕ :=
  ∑ u ∈ γ.toFinset.erase v, if m u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0

open Classical in
private noncomputable def drops (γ : List E) (m : E → E → ℕ) : ℕ :=
  ((γ.zip γ.tail).map fun r => if m r.1 r.2 = 0 then 1 else 0).sum

private noncomputable def stress (γ : List E) (m : E → E → ℕ) : E → E → ℝ :=
  fun u v => (m u v : ℝ) - (edgeCount γ u v : ℝ)

open Classical in
private noncomputable def coneWeight (γ : List E) (m : E → E → ℕ) : ℕ :=
  ∑ x ∈ γ.toFinset, if dropsAt γ m x = 1 then 3 else if dropsAt γ m x = 2 then 4 else 0

private lemma cut_size_le_drops (γ : List E) (hnd : γ.Nodup) (m : E → E → ℕ)
    (hm : ∀ u v, m u v = m v u) (S : Finset E) (d : E) (t : ℝ) :
    (negativeCrossing S (stress γ m) d t).card ≤ drops γ m := by
  classical
  let L := (γ.zip γ.tail).filter fun r => decide (m r.1 r.2 = 0)
  let orient : E × E → E × E := fun r => if projection d r.1 < t then r else r.swap
  have hsub : negativeCrossing S (stress γ m) d t ⊆ L.toFinset.image orient := by
    rintro ⟨u, v⟩ hp
    have hparts := Finset.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hparts.1
    have hut := (Finset.mem_filter.mp hu).2
    have hvt := (Finset.mem_filter.mp hv).2
    have hlt : (m u v : ℝ) < (edgeCount γ u v : ℝ) := by
      have h := hparts.2
      change (m u v : ℝ) - (edgeCount γ u v : ℝ) < 0 at h
      linarith
    have hlt' : m u v < edgeCount γ u v := by exact_mod_cast hlt
    have hzero : m u v = 0 := by have := edgeCount_le_one_of_nodup hnd u v; omega
    have hpos : 0 < edgeCount γ u v := by omega
    rcases (edgeCount_pos_iff_mem_zip u v).mp hpos with huv | hvu
    · apply Finset.mem_image.mpr
      refine ⟨(u, v), List.mem_toFinset.mpr ?_, ?_⟩
      · simp [L, List.mem_filter, huv, hzero]
      · simp [orient, hut]
    · apply Finset.mem_image.mpr
      refine ⟨(v, u), List.mem_toFinset.mpr ?_, ?_⟩
      · simp [L, List.mem_filter, hvu, hm v u, hzero]
      · simp [orient, not_lt.mpr hvt]
  have hlen : L.length = drops γ m := by
    have aux (l : List (E × E)) :
        (l.filter fun r => decide (m r.1 r.2 = 0)).length =
          (l.map fun r => if m r.1 r.2 = 0 then (1 : ℕ) else 0).sum := by
      induction l with
      | nil => rfl
      | cons r l ih =>
        by_cases h : m r.1 r.2 = 0 <;> simp [h, ih, Nat.add_comm]
    exact aux _
  calc
    _ ≤ (L.toFinset.image orient).card := Finset.card_le_card hsub
    _ ≤ L.toFinset.card := Finset.card_image_le
    _ ≤ L.length := List.toFinset_card_le L
    _ = _ := hlen

private lemma bounded_multiplicity (γ : List E) (hnd : γ.Nodup)
    (m : E → E → ℕ) (hm : ∀ u v, m u v = m v u)
    (hdiag : ∀ u, m u u = 0) (S : Finset E)
    (hcut : cutBound S (stress γ m)) :
    ∀ u ∈ S, ∀ v ∈ S, m u v ≤ drops γ m + 1 := by
  intro u hu v hv
  by_cases h : u = v
  · subst v
    simp [hdiag]
  let d := direction u v
  have hproj : projection d u < projection d v := by
    have hEq := congrArg (projection d) (smul_direction h)
    change @inner ℝ E _ d (‖v - u‖ • d) = @inner ℝ E _ d (v - u) at hEq
    rw [inner_smul_right, real_inner_self_eq_norm_sq, direction_norm_eq_one h,
      one_pow, mul_one, inner_sub_right] at hEq
    have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    change @inner ℝ E _ d u < @inner ℝ E _ d v
    linarith
  let t := (projection d u + projection d v) / 2
  have hut : projection d u < t := by dsimp [t]; linarith
  have htv : t ≤ projection d v := by dsimp [t]; linarith
  have h1 := hcut u hu v hv t hut htv
  have h2 := cut_size_le_drops γ hnd m hm S d t
  have h2R : ((negativeCrossing S (stress γ m) d t).card : ℝ) ≤ (drops γ m : ℝ) := by
    exact_mod_cast h2
  have h3 := edgeCount_le_one_of_nodup hnd u v
  have h3R : (edgeCount γ u v : ℝ) ≤ 1 := by exact_mod_cast h3
  have h4 : (m u v : ℝ) ≤ (drops γ m : ℝ) + 1 := by
    change (m u v : ℝ) - (edgeCount γ u v : ℝ) ≤
      ((negativeCrossing S (stress γ m) d t).card : ℝ) at h1
    linarith
  exact_mod_cast h4

private def exposed (γ : List E) (x : E) : Prop :=
  ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ x → L y < L x

def H1 : Prop :=
  ∀ (S : Finset E) (w : E → E → ℝ),
    (∀ x y, w x y = w y x) → (∀ x y, -1 ≤ w x y) →
    balanced S w → cutBound S w

def H2 : Prop := parityStatement

open Classical in
/-- Exclude a bounded integer edge multiplicity matrix on the original vertex set. -/
def H3 : Prop :=
  ∀ (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ) (p q : E),
    let S := γ.toFinset
    let b := γ[0]'(by omega)
    let e := γ[γ.length - 1]'(by omega)
    let x := γ[1]'(by omega)
    let w := stress γ m
    IsRope γ → IsGeneric γ →
    (∀ u v, m u v = m v u) → (∀ u, m u u = 0) →
    p ∈ S → q ∈ S → p ≠ b → q ≠ b → p ≠ e → q ≠ e →
    p ≠ q → p ≠ x → q ≠ x →
    m b e = 2 → m b p = 1 → m b q = 1 → m b x = 0 →
    vertexDegree S m b = 4 → exposed γ b → ¬ exposed γ e →
    6 ≤ vertexDegree S m e → vertexDegree S m e ≤ 2 * drops γ m →
    (∀ v ∈ S, 2 ≤ vertexDegree S m v ∧ vertexDegree S m v % 2 = 0) →
    5 ≤ drops γ m → 1 ≤ m (γ[γ.length - 2]'(by omega)) e →
    (∀ r ∈ γ.zip γ.tail, m r.1 r.2 = 0 →
      4 ≤ vertexDegree S m r.1 ∧ 4 ≤ vertexDegree S m r.2) →
    25 ≤ coneWeight γ m →
    (∀ u ∈ S, ∀ v ∈ S, m u v ≤ drops γ m + 1) →
    balanced S w → cutBound S w →
    (2 : ℝ) • direction e b + direction p b + direction q b = direction x b →
    (¬ integralHead (direction e b) (direction p b) (direction q b) (direction x b)) →
    False

open Classical in
theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro hcut hparity hstress γ γ' hγ hγ' hgen hge7 hforce hsub i hi
  dsimp only
  intro hb hae hdeg4 hext _hi2 hi4 hstart hend h4eq _h01 he6 he_le hall h5 htail hdrops hcone hnotext hh
  let a := γ'[i]'(by omega)
  let b := γ'[i + 1]
  let c := γ'[i + 2]
  let p := γ'[1]'(by omega)
  let q := γ'[γ'.length - 2]'(by omega)
  let e := γ[γ.length - 1]'(by omega)
  let x := γ[1]'(by omega)
  let S := γ.toFinset
  let m := edgeCount γ'
  have haγ : a ∈ γ := hsub a (List.getElem_mem _)
  have hbγ : b ∈ γ := by
    change γ'[i + 1] ∈ γ
    rw [← hb]
    exact List.getElem_mem _
  have hcγ : c ∈ γ := hsub c (List.getElem_mem _)
  have hab : a ≠ b := hγ' i (by omega)
  have hbc : b ≠ c := hγ' (i + 1) (by omega)
  have hh' : direction a b = -direction b c := by
    simpa only [a, b, c, hae] using hh
  have hca : c = a := by
    by_contra h
    exact hgen.2.1 a haγ b hbγ c hcγ hab (Ne.symm h) hbc
      (collinear_of_direction_eq_or_neg hab hbc (Or.inr hh'))
  obtain ⟨hpb, hqb, hpe, hqe, hpq, hpx, hqx, hbe, hbp, hbq, hbx⟩ :=
    hairpin_b_rigidity hγ' hgen hge7 hsub hi hb hdeg4 hi4 hstart hend (by simpa only [hae] using h4eq) hae hca
  have hγS : ∀ v ∈ γ, v ∈ S := fun _ hv => List.mem_toFinset.mpr hv
  have hγ'S : ∀ v ∈ γ', v ∈ S := fun v hv => hγS v (hsub v hv)
  have hbalance : balanced S (stress γ m) := by
    intro v hv
    have hfeq : force γ' v - force γ v = 0 := by rw [hforce, sub_self]
    rw [force_eq_sum_edgeCount hγ hγS hv, force_eq_sum_edgeCount hγ' hγ'S hv,
      ← Finset.sum_sub_distrib] at hfeq
    rw [← Finset.sum_erase_add _ _ hv]
    simp only [stress, m, ← sub_smul] at hfeq ⊢
    simpa [direction, hfeq]
  have hc := hcut S (stress γ m)
    (fun u v => by simp only [stress, m, edgeCount_symm γ' u v, edgeCount_symm γ u v])
    (fun u v => by
      have hg := edgeCount_le_one_of_nodup hgen.1 u v
      have hgR : (edgeCount γ u v : ℝ) ≤ 1 := by exact_mod_cast hg
      have hmR : (0 : ℝ) ≤ m u v := Nat.cast_nonneg _
      dsimp only [stress]
      linarith) hbalance
  have hd v (hv : v ∈ γ) : vertexDegree S m v = edgeDeg γ' v :=
    (edgeDeg_eq_sum_edgeCount hγ' hγ'S (hγS v hv)).symm
  have heγ : e ∈ γ := List.getElem_mem _
  have hxγ : x ∈ γ := List.getElem_mem _
  have hxb : x ≠ b := by
    intro heq
    have heq' : γ[1]'(by omega) = γ[0]'(by omega) := heq.trans hb.symm
    have := hgen.1.getElem_inj_iff.mp heq'
    omega
  have heb : e ≠ b := fun h => hab (hae.trans h)
  have hbalance_b : (2 : ℝ) • direction e b + direction p b + direction q b = direction x b := by
    exact h4eq
  have hni := exclude_integral_head hparity (direction_norm_eq_one heb) (direction_norm_eq_one hpb)
    (direction_norm_eq_one hqb) (direction_norm_eq_one hxb) hbalance_b
  have hdropDegrees : ∀ r ∈ γ.zip γ.tail, m r.1 r.2 = 0 →
      4 ≤ vertexDegree S m r.1 ∧ 4 ≤ vertexDegree S m r.2 := by
    intro r hr hz
    obtain ⟨h1, h2⟩ := mem_of_mem_zip_tail hr
    rw [hd _ h1, hd _ h2]
    exact hdrops r hr hz
  have hall' : ∀ v ∈ S, 2 ≤ vertexDegree S m v ∧ vertexDegree S m v % 2 = 0 := by
    intro v hv
    have hvγ : v ∈ γ := List.mem_toFinset.mp hv
    rw [hd _ hvγ]
    exact hall v hvγ
  have hb4 : vertexDegree S m b = 4 := (hd _ hbγ).trans hdeg4
  have he6' : 6 ≤ vertexDegree S m e := by
    rw [hd _ heγ]
    exact he6
  have he_le' : vertexDegree S m e ≤ 2 * drops γ m := by
    rw [hd _ heγ]
    exact he_le
  exact hstress γ hge7 m p q hγ hgen (edgeCount_symm γ') (edgeCount_self_eq_zero hγ')
    (hγ'S _ (List.getElem_mem _)) (hγ'S _ (List.getElem_mem _))
    (by simpa only [hb] using hpb) (by simpa only [hb] using hqb) hpe hqe hpq hpx hqx
    (by simpa only [hb] using hbe) (by simpa only [hb] using hbp) (by simpa only [hb] using hbq) hbx
    (by simpa only [hb] using hb4)
    (by simpa only [hb, exposed] using hext) hnotext
    he6' he_le'
    hall' h5 htail hdropDegrees hcone
    (bounded_multiplicity γ hgen.1 m (edgeCount_symm γ') (edgeCount_self_eq_zero hγ') S hc)
    hbalance hc
    (by simpa only [hb] using hbalance_b) (by simpa only [hb] using hni)

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
