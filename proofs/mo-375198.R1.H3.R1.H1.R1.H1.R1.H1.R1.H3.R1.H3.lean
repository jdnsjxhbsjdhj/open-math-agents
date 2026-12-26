import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! A planar chart allows an embedded straight arc to be collapsed. -/

open Set Filter Topology

noncomputable section

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3

def rectangle : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-1) 1
def core : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ ({0} : Set ℝ)
def Collapse {X : Type*} (A : Set X) (x y : X) : Prop := x ∈ A ∧ y ∈ A

def ramp (x : ℝ) : ℝ := min (max (2*x-2) 0) (max x 0)
def flat (x : ℝ) : ℝ := ramp x - ramp (-x)
def weight (y : ℝ) : ℝ := min |y| 1
def horizontal (x y : ℝ) : ℝ := weight y * x + (1 - weight y) * flat x
def shrink (p : ℝ × ℝ) : ℝ × ℝ := (horizontal p.1 p.2, p.2)

theorem ramp_mono : Monotone ramp := by
  intro x y h
  exact min_le_min (max_le_max (by linarith) le_rfl) (max_le_max h le_rfl)

theorem ramp_zero {x : ℝ} (hx : x ≤ 1) : ramp x = 0 := by
  rw [ramp, max_eq_right (by linarith), min_eq_left (le_max_right _ _)]

theorem ramp_id {x : ℝ} (hx : 2 ≤ x) : ramp x = x := by
  rw [ramp, max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]

theorem ramp_strict {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : ramp x < ramp y := by
  have hy : 1 ≤ y := by linarith
  unfold ramp
  rw [max_eq_left (by linarith : 0 ≤ 2*x-2), max_eq_left (by linarith : 0 ≤ x),
    max_eq_left (by linarith : 0 ≤ 2*y-2), max_eq_left (by linarith : 0 ≤ y)]
  exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) hxy)

theorem flat_mono : Monotone flat := by
  intro x y h
  exact sub_le_sub (ramp_mono h) (ramp_mono (by linarith))

theorem flat_odd (x : ℝ) : flat (-x) = -flat x := by simp [flat, neg_sub]

theorem flat_zero {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : flat x = 0 := by
  rw [flat, ramp_zero hx.2, ramp_zero (by linarith [hx.1]), sub_zero]

theorem flat_id_right {x : ℝ} (hx : 2 ≤ x) : flat x = x := by
  rw [flat, ramp_id hx, ramp_zero (by linarith), sub_zero]

theorem flat_id_left {x : ℝ} (hx : x ≤ -2) : flat x = x := by
  have h : flat (-x) = -x := flat_id_right (by linarith)
  rw [flat_odd] at h
  linarith

theorem flat_same {x y : ℝ} (hxy : x < y) (h : flat x = flat y) :
    x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 := by
  have hright : ∀ {a b : ℝ}, a < b → 1 < b → flat a < flat b := by
    intro a b hab hb
    have hr : ramp a < ramp b := by
      by_cases ha : 1 ≤ a
      · exact ramp_strict ha hab
      · rw [ramp_zero (le_of_not_ge ha), ← ramp_zero (x := 1) le_rfl]
        exact ramp_strict le_rfl hb
    have hneg := ramp_mono (a := -b) (b := -a) (by linarith)
    unfold flat
    linarith
  have hy : y ≤ 1 := le_of_not_gt (fun hy => (ne_of_lt (hright hxy hy)) h)
  have hx : -1 ≤ x := by
    by_contra! hx
    have h' := hright (a := -y) (b := -x) (by linarith) (by linarith)
    rw [flat_odd, flat_odd, h] at h'
    exact (lt_irrefl _) h'
  exact ⟨⟨hx, hxy.le.trans hy⟩, ⟨hx.trans hxy.le, hy⟩⟩

theorem weight_nonneg (y : ℝ) : 0 ≤ weight y := le_min (abs_nonneg _) zero_le_one
theorem weight_le (y : ℝ) : weight y ≤ 1 := min_le_right _ _
theorem weight_pos {y : ℝ} (hy : y ≠ 0) : 0 < weight y := lt_min (abs_pos.mpr hy) zero_lt_one

theorem horizontal_mono (y : ℝ) : Monotone (fun x => horizontal x y) := by
  intro x x' h
  exact add_le_add (mul_le_mul_of_nonneg_left h (weight_nonneg y))
    (mul_le_mul_of_nonneg_left (flat_mono h) (sub_nonneg.mpr (weight_le y)))

theorem horizontal_strict {y : ℝ} (hy : y ≠ 0) : StrictMono (fun x => horizontal x y) := by
  intro x x' h
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (weight_pos hy))
    (mul_le_mul_of_nonneg_left (flat_mono h.le) (sub_nonneg.mpr (weight_le y)))

theorem horizontal_id_of_flat {x y : ℝ} (h : flat x = x) : horizontal x y = x := by
  rw [horizontal, h]
  ring

theorem shrink_cont : Continuous shrink := by
  unfold shrink horizontal weight flat ramp
  fun_prop

theorem shrink_support {p : ℝ × ℝ} (hp : p ∉ rectangle) : shrink p = p := by
  rcases p with ⟨x,y⟩
  change ¬ (x ∈ Icc (-2 : ℝ) 2 ∧ y ∈ Icc (-1 : ℝ) 1) at hp
  rw [not_and_or] at hp
  rcases hp with hx | hy
  · refine Prod.ext (horizontal_id_of_flat ?_) rfl
    simp only [mem_Icc, not_and_or, not_le] at hx
    exact hx.elim (fun h => flat_id_left h.le) (fun h => flat_id_right h.le)
  · have hy' : 1 ≤ |y| := by
      by_contra! h
      exact hy (by have hh := abs_lt.mp h; exact ⟨hh.1.le, hh.2.le⟩)
    have hw : weight y = 1 := min_eq_right hy'
    apply Prod.ext
    · simp [shrink, horizontal, hw]
    · rfl

theorem shrink_rect : MapsTo shrink rectangle rectangle := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hlo : horizontal (-2) y = -2 := horizontal_id_of_flat (flat_id_left le_rfl)
  have hhi : horizontal 2 y = 2 := horizontal_id_of_flat (flat_id_right le_rfl)
  exact ⟨⟨hlo ▸ horizontal_mono y hx.1, hhi ▸ horizontal_mono y hx.2⟩,hy⟩

theorem shrink_fiber {p q : ℝ × ℝ} (h : shrink p = shrink q) :
    p = q ∨ p ∈ core ∧ q ∈ core := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨x',y'⟩
  have hy : y = y' := congrArg Prod.snd h
  subst y'
  have hh : horizontal x y = horizontal x' y := congrArg Prod.fst h
  by_cases hy : y = 0
  · subst y
    have hf : flat x = flat x' := by simpa [horizontal, weight] using hh
    rcases lt_trichotomy x x' with hlt | he | hgt
    · have hc := flat_same hlt hf
      exact Or.inr ⟨⟨hc.1, rfl⟩,⟨hc.2,rfl⟩⟩
    · exact Or.inl (Prod.ext he rfl)
    · have hc := flat_same hgt hf.symm
      exact Or.inr ⟨⟨hc.2, rfl⟩,⟨hc.1,rfl⟩⟩
  · exact Or.inl (Prod.ext ((horizontal_strict hy).injective hh) rfl)

theorem shrink_core {p : ℝ × ℝ} (hp : p ∈ core) : shrink p = 0 := by
  rcases p with ⟨x,y⟩
  have hy : y = 0 := hp.2
  subst y
  have hx : flat x = 0 := flat_zero hp.1
  exact Prod.ext (by simp [shrink, horizontal, weight, hx]) rfl

theorem shrink_surj : Function.Surjective shrink := by
  rintro ⟨x,y⟩
  by_cases h : (x,y) ∈ rectangle
  · have hc : Continuous (fun a => horizontal a y) := by
      unfold horizontal flat ramp
      fun_prop
    have he : x ∈ Icc (horizontal (-2) y) (horizontal 2 y) := by
      rw [horizontal_id_of_flat (flat_id_left le_rfl), horizontal_id_of_flat (flat_id_right le_rfl)]
      exact h.1
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc (show (-2 : ℝ) ≤ 2 by norm_num)
      hc.continuousOn he
    exact ⟨(a,y), Prod.ext ha rfl⟩
  · exact ⟨(x,y), shrink_support h⟩


theorem core_subset : core ⊆ rectangle := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hy' : y = 0 := hy
  subst y
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num⟩

theorem compact_rectangle : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc

theorem shrink_chart (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) (he : rectangle ⊆ e.target) :
    Nonempty (Quot (Collapse (e.symm '' core)) ≃ₜ X) := by
  classical
  have htarget : MapsTo shrink e.target e.target := by
    intro p hp
    by_cases hk : p ∈ rectangle
    · exact he (shrink_rect hk)
    · rwa [shrink_support hk]
  let f : X → X := fun x => if x ∈ e.source then e.symm (shrink (e x)) else x
  have hf_src {x : X} (hx : x ∈ e.source) : f x ∈ e.source := by
    simp only [f, hx, if_true]
    exact e.map_target (htarget (e.map_source hx))
  have hfixed {x : X} (hx : x ∉ e.symm '' rectangle) : f x = x := by
    by_cases hs : x ∈ e.source
    · have hnot : e x ∉ rectangle := fun hk => hx ⟨e x, hk, e.left_inv hs⟩
      simp [f, hs, shrink_support hnot, e.left_inv hs]
    · simp [f, hs]
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ e.source
    · have h₁ : ContinuousAt (fun y : X => e y) x := e.continuousAt hx
      have h₂ : ContinuousAt (fun y : X => shrink (e y)) x :=
        ContinuousAt.comp' shrink_cont.continuousAt h₁
      have hc : ContinuousAt (fun y : X => e.symm (shrink (e y))) x :=
        ContinuousAt.comp' (e.continuousAt_symm (htarget (e.map_source hx))) h₂
      apply hc.congr
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp [f, hy]
    · have hc : IsClosed (e.symm '' rectangle) :=
        (compact_rectangle.image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed
      have hn : x ∈ (e.symm '' rectangle)ᶜ := by
        rintro ⟨p, hp, rfl⟩
        exact hx (e.map_target (he hp))
      apply continuousAt_id.congr
      filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
      exact (hfixed hy).symm
  have hsurj : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ e.source
    · obtain ⟨p, hp⟩ := shrink_surj (e x)
      have hp' : p ∈ e.target := by
        by_cases hrect : p ∈ rectangle
        · exact he hrect
        · rw [shrink_support hrect] at hp
          exact hp ▸ e.map_source hx
      exact ⟨e.symm p, by simp [f, e.map_target hp', e.right_inv hp', hp, e.left_inv hx]⟩
    · exact ⟨x, by simp [f, hx]⟩
  have hval {x : X} (hx : x ∈ e.source) : e (f x) = shrink (e x) := by
    simp [f, hx, e.right_inv (htarget (e.map_source hx))]
  have hrel : ∀ x y, Collapse (e.symm '' core) x y → f x = f y := by
    rintro _ _ ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
    have hp' := he (core_subset hp)
    have hq' := he (core_subset hq)
    simp [f, e.map_target hp', e.map_target hq', e.right_inv hp', e.right_inv hq',
      shrink_core hp, shrink_core hq]
  let g : Quot (Collapse (e.symm '' core)) → X := Quot.lift f hrel
  have hg : Function.Injective g := by
    intro a b hab
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y =>
        change f x = f y at hab
        by_cases hx : x ∈ e.source
        · have hy : y ∈ e.source := by
            by_contra h
            have hfy : f y = y := if_neg h
            exact h (hfy ▸ hab ▸ hf_src hx)
          have hxy := congrArg e hab
          rw [hval hx, hval hy] at hxy
          rcases shrink_fiber hxy with heq | ⟨hc₁,hc₂⟩
          · rw [← e.left_inv hx, ← e.left_inv hy, heq]
          · exact Quot.sound ⟨⟨e x, hc₁, e.left_inv hx⟩, ⟨e y, hc₂, e.left_inv hy⟩⟩
        · by_cases hy : y ∈ e.source
          · have hfx : f x = x := if_neg hx
            exact (hx (hfx ▸ hab.symm ▸ hf_src hy)).elim
          · have heq : x = y := by simpa [f,hx,hy] using hab
            rw [heq]
  have hg_surj : Function.Surjective g := by
    intro x
    obtain ⟨y,hy⟩ := hsurj x
    exact ⟨Quot.mk _ y,hy⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g ⟨hg,hg_surj⟩) (continuous_quot_lift hrel hf)⟩

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3.shrink_chart
