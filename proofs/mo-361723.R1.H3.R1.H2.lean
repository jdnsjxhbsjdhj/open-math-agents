import OMAReductions.R_mo_361723_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology OMA.S_mo_361723
open scoped unitInterval

namespace OMA.P_mo_361723_R1_H3_R1_H2

/-! Part 1: Basic closed-cover continuity helpers -/

private lemma continuous_of_isClosed_cover {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S₁ S₂ : Set A} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hcov : S₁ ∪ S₂ = univ)
    {f : A → B} (hf₁ : ContinuousOn f S₁) (hf₂ : ContinuousOn f S₂) : Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact (continuousOn_union_iff_of_isClosed hS₁ hS₂).mpr ⟨hf₁, hf₂⟩

private lemma continuous_of_finset_isClosed_cover {A B ι : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (s : Finset ι) (S : ι → Set A)
    (hclosed : ∀ i ∈ s, IsClosed (S i))
    (hcov : (⋃ i ∈ s, S i) = univ)
    {f : A → B} (hf : ∀ i ∈ s, ContinuousOn f (S i)) : Continuous f := by
  classical
  have hgen : ∀ (t : Finset ι), (∀ i ∈ t, IsClosed (S i)) →
      (∀ i ∈ t, ContinuousOn f (S i)) →
      ContinuousOn f (⋃ i ∈ t, S i) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _ _
      simp
    | @insert a t ha ih =>
      intro hcl hcont
      have hU : (⋃ i ∈ insert a t, S i) = S a ∪ (⋃ i ∈ t, S i) := by
        ext x
        simp
      rw [hU]
      have hcl_a : IsClosed (S a) := hcl a (Finset.mem_insert_self a t)
      have hcl_t : IsClosed (⋃ i ∈ t, S i) :=
        t.finite_toSet.isClosed_biUnion (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
      exact (continuousOn_union_iff_of_isClosed hcl_a hcl_t).mpr
        ⟨hcont a (Finset.mem_insert_self a t),
         ih (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
            (fun i hi => hcont i (Finset.mem_insert_of_mem hi))⟩
  rw [← continuousOn_univ, ← hcov]
  exact hgen s hclosed hf

/-! Part 2: Cube boundary extension lemma from trivial homotopy groups -/

private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def cubeRad {m : ℕ} (u : Fin (m + 1) → I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |(u i : ℝ) - 1 / 2|)

private lemma continuous_cubeRad {m : ℕ} : Continuous (@cubeRad m) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => ?_)
  exact ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).abs

private lemma cubeRad_nonneg {m : ℕ} (u : Fin (m + 1) → I) : 0 ≤ cubeRad u := by
  calc (0 : ℝ) ≤ |(u 0 : ℝ) - 1 / 2| := abs_nonneg _
    _ ≤ cubeRad u := Finset.le_sup' (fun i => |(u i : ℝ) - 1 / 2|) (Finset.mem_univ 0)

private lemma abs_sub_half_le_half (t : I) : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

private lemma cubeRad_le_half {m : ℕ} (u : Fin (m + 1) → I) : cubeRad u ≤ 1 / 2 := by
  refine Finset.sup'_le _ _ (fun i _ => abs_sub_half_le_half (u i))

private lemma abs_sub_half_eq_half_iff (t : I) :
    |(t : ℝ) - 1 / 2| = 1 / 2 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h with h1 | h1
    · right; apply Subtype.ext; change (t : ℝ) = 1; linarith
    · left; apply Subtype.ext; change (t : ℝ) = 0; linarith
  · rintro (rfl | rfl) <;> norm_num

private lemma mem_cube_boundary_iff_cubeRad {m : ℕ} (u : Fin (m + 1) → I) :
    u ∈ Cube.boundary (Fin (m + 1)) ↔ cubeRad u = 1 / 2 := by
  constructor
  · rintro ⟨i, hi⟩
    refine le_antisymm (cubeRad_le_half u) ?_
    have h1 : |(u i : ℝ) - 1 / 2| = 1 / 2 := (abs_sub_half_eq_half_iff (u i)).mpr hi
    calc (1 / 2 : ℝ) = |(u i : ℝ) - 1 / 2| := h1.symm
      _ ≤ cubeRad u := Finset.le_sup' (fun j => |(u j : ℝ) - 1 / 2|) (Finset.mem_univ i)
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => |(u j : ℝ) - 1 / 2|)
    change cubeRad u = |(u i : ℝ) - 1 / 2| at hi
    refine ⟨i, (abs_sub_half_eq_half_iff (u i)).mp ?_⟩
    linarith

private lemma isClosed_cube_boundary {m : ℕ} : IsClosed (Cube.boundary (Fin (m + 1))) := by
  have heq : Cube.boundary (Fin (m + 1)) = cubeRad ⁻¹' {(1 / 2 : ℝ)} := by
    ext u
    simp [mem_cube_boundary_iff_cubeRad]
  rw [heq]
  exact isClosed_singleton.preimage continuous_cubeRad

private noncomputable def cylRad {m : ℕ} (p : I × (Fin (m + 1) → I)) : ℝ :=
  max |(p.1 : ℝ) - 1 / 2| (cubeRad p.2)

private lemma continuous_cylRad {m : ℕ} : Continuous (@cylRad m) :=
  (((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs).max
    (continuous_cubeRad.comp continuous_snd)

private lemma cylRad_nonneg {m : ℕ} (p : I × (Fin (m + 1) → I)) : 0 ≤ cylRad p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private lemma cylRad_le_half {m : ℕ} (p : I × (Fin (m + 1) → I)) : cylRad p ≤ 1 / 2 :=
  max_le (abs_sub_half_le_half p.1) (cubeRad_le_half p.2)

private def cylBd (m : ℕ) : Set (I × (Fin (m + 1) → I)) :=
  {p | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 ∈ Cube.boundary (Fin (m + 1))}

private def cylJ (m : ℕ) : Set (I × (Fin (m + 1) → I)) :=
  {p | p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin (m + 1))}

private def cylK (m : ℕ) : Set (I × (Fin (m + 1) → I)) :=
  {p | p.1 = 0 ∨ p.2 ∈ Cube.boundary (Fin (m + 1))}

private lemma mem_cylBd_iff_cylRad {m : ℕ} (p : I × (Fin (m + 1) → I)) :
    p ∈ cylBd m ↔ cylRad p = 1 / 2 := by
  simp only [cylBd, cylRad, mem_ofPred_eq, mem_cube_boundary_iff_cubeRad, ← abs_sub_half_eq_half_iff]
  constructor
  · rintro (h | h)
    · exact le_antisymm (max_le (abs_sub_half_le_half p.1) (cubeRad_le_half p.2))
        (le_trans (le_of_eq h.symm) (le_max_left _ _))
    · exact le_antisymm (max_le (abs_sub_half_le_half p.1) (cubeRad_le_half p.2))
        (le_trans (le_of_eq h.symm) (le_max_right _ _))
  · intro h
    rcases le_total |(p.1 : ℝ) - 1 / 2| (cubeRad p.2) with hle | hle
    · right; rwa [max_eq_right hle] at h
    · left; rwa [max_eq_left hle] at h

/-- Contraction of cylJ m to (1, half, ..., half). -/
private noncomputable def contractJ (m : ℕ) (s : I) (p : ↥(cylJ m)) : ↥(cylJ m) :=
  let a : ℝ := min (2 * (s : ℝ)) 1
  let b : ℝ := max (2 * (s : ℝ) - 1) 0
  have ha0 : 0 ≤ a := le_min (by linarith [s.2.1]) (by norm_num)
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have hb1 : b ≤ 1 := max_le (by linarith [s.2.2]) (by norm_num)
  let t' : I := ⟨(1 - a) * (p.1.1 : ℝ) + a,
    by nlinarith [p.1.1.2.1, p.1.1.2.2],
    by nlinarith [p.1.1.2.1, p.1.1.2.2]⟩
  let u' : Fin (m + 1) → I := fun i =>
    ⟨(1 - b) * (p.1.2 i : ℝ) + b * (1 / 2),
      by nlinarith [(p.1.2 i).2.1, (p.1.2 i).2.2],
      by nlinarith [(p.1.2 i).2.1, (p.1.2 i).2.2]⟩
  ⟨(t', u'), by
    by_cases hs : 1 ≤ 2 * (s : ℝ)
    · left
      apply Subtype.ext
      change (1 - a) * (p.1.1 : ℝ) + a = 1
      have ha : a = 1 := min_eq_right hs
      rw [ha]; ring
    · push Not at hs
      have hb : b = 0 := max_eq_right (by linarith)
      rcases p.2 with ht | hu
      · left
        apply Subtype.ext
        change (1 - a) * (p.1.1 : ℝ) + a = 1
        have htv : (p.1.1 : ℝ) = 1 := congrArg Subtype.val ht
        rw [htv]; ring
      · right
        have hu' : u' = p.1.2 := by
          ext i
          change (1 - b) * (p.1.2 i : ℝ) + b * (1 / 2) = (p.1.2 i : ℝ)
          rw [hb]; ring
        rw [hu']; exact hu⟩

private lemma continuous_contractJ (m : ℕ) :
    Continuous (fun q : I × ↥(cylJ m) => contractJ m q.1 q.2) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine Continuous.subtype_mk ?_ _
    have ha : Continuous (fun q : I × ↥(cylJ m) => min (2 * (q.1 : ℝ)) (1 : ℝ)) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).min continuous_const
    have ht : Continuous (fun q : I × ↥(cylJ m) => (q.2.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub ha).mul ht).add ha
  · refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
    have hb : Continuous (fun q : I × ↥(cylJ m) => max (2 * (q.1 : ℝ) - 1) (0 : ℝ)) :=
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).max
        continuous_const
    have hu : Continuous (fun q : I × ↥(cylJ m) => (q.2.1.2 i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    exact ((continuous_const.sub hb).mul hu).add (hb.mul continuous_const)

private lemma contractJ_zero (m : ℕ) (p : ↥(cylJ m)) : contractJ m 0 p = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (1 - min (2 * (0 : ℝ)) 1) * (p.1.1 : ℝ) + min (2 * (0 : ℝ)) 1 = (p.1.1 : ℝ)
    norm_num
  · ext i
    change (1 - max (2 * (0 : ℝ) - 1) 0) * (p.1.2 i : ℝ) +
      max (2 * (0 : ℝ) - 1) 0 * (1 / 2) = (p.1.2 i : ℝ)
    norm_num

private noncomputable def apexJ (m : ℕ) : ↥(cylJ m) :=
  ⟨(1, fun _ => halfI), Or.inl rfl⟩

private lemma contractJ_one (m : ℕ) (p : ↥(cylJ m)) : contractJ m 1 p = apexJ m := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (1 - min (2 * (1 : ℝ)) 1) * (p.1.1 : ℝ) + min (2 * (1 : ℝ)) 1 = 1
    norm_num
  · ext i
    change (1 - max (2 * (1 : ℝ) - 1) 0) * (p.1.2 i : ℝ) +
      max (2 * (1 : ℝ) - 1) 0 * (1 / 2) = 1 / 2
    norm_num

/-- Explicit continuous retraction from I x I^(m+1) onto cylK m = ({0} x I^(m+1)) u (I x bd I^(m+1)). -/
private noncomputable def retractK (m : ℕ) (p : I × (Fin (m + 1) → I)) : ↥(cylK m) :=
  let d : ℝ := max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2)
  have hd_ge_half : (1 / 2 : ℝ) ≤ d :=
    le_trans (by linarith [p.1.2.2]) (le_max_left _ _)
  have hd_pos : 0 < d := by linarith
  have hd_le_one : d ≤ 1 :=
    max_le (by linarith [p.1.2.1]) (by linarith [cubeRad_le_half p.2])
  let s' : I := ⟨2 - (2 - (p.1 : ℝ)) / d, by
    have h1 : (2 - (p.1 : ℝ)) / 2 ≤ d := le_max_left _ _
    have h2 : (2 - (p.1 : ℝ)) / d ≤ 2 := by
      rw [div_le_iff₀ hd_pos]; linarith
    linarith, by
    have h1 : 1 ≤ 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
    have h2 : 1 ≤ (2 - (p.1 : ℝ)) / d := by
      rw [le_div_iff₀ hd_pos]; linarith
    linarith⟩
  let u' : Fin (m + 1) → I := fun i =>
    ⟨1 / 2 + ((p.2 i : ℝ) - 1 / 2) / d, by
      have h1 : |(p.2 i : ℝ) - 1 / 2| ≤ cubeRad p.2 :=
        Finset.le_sup' (fun j => |(p.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i)
      have h2 : 2 * cubeRad p.2 ≤ d := le_max_right _ _
      have h3 : -d / 2 ≤ (p.2 i : ℝ) - 1 / 2 := by linarith [(abs_le.mp h1).1]
      have h4 : - (1 / 2 : ℝ) ≤ ((p.2 i : ℝ) - 1 / 2) / d := by
        rw [le_div_iff₀ hd_pos]; linarith
      linarith, by
      have h1 : |(p.2 i : ℝ) - 1 / 2| ≤ cubeRad p.2 :=
        Finset.le_sup' (fun j => |(p.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i)
      have h2 : 2 * cubeRad p.2 ≤ d := le_max_right _ _
      have h3 : (p.2 i : ℝ) - 1 / 2 ≤ d / 2 := by linarith [(abs_le.mp h1).2]
      have h4 : ((p.2 i : ℝ) - 1 / 2) / d ≤ 1 / 2 := by
        rw [div_le_iff₀ hd_pos]; linarith
      linarith⟩
  ⟨(s', u'), by
    rcases le_total ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2) with hle | hle
    · right
      have hd_eq : d = 2 * cubeRad p.2 := max_eq_right hle
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => |(p.2 j : ℝ) - 1 / 2|)
      change cubeRad p.2 = |(p.2 i : ℝ) - 1 / 2| at hi
      refine ⟨i, (abs_sub_half_eq_half_iff (u' i)).mp ?_⟩
      change |(1 / 2 + ((p.2 i : ℝ) - 1 / 2) / d) - 1 / 2| = 1 / 2
      rw [add_sub_cancel_left, abs_div, abs_of_pos hd_pos, ← hi, hd_eq]
      have hrad_pos : 0 < cubeRad p.2 := by linarith
      field_simp
    · left
      apply Subtype.ext
      have hd_eq : d = (2 - (p.1 : ℝ)) / 2 := max_eq_left hle
      change 2 - (2 - (p.1 : ℝ)) / d = 0
      rw [hd_eq]
      have hpos : 0 < 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
      field_simp
      ring⟩

private lemma continuous_retractK (m : ℕ) : Continuous (retractK m) := by
  have hd_cont : Continuous (fun p : I × (Fin (m + 1) → I) =>
      max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2)) :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2)).max
      (continuous_const.mul (continuous_cubeRad.comp continuous_snd))
  have hd_ne : ∀ p : I × (Fin (m + 1) → I),
      max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2) ≠ 0 := by
    intro p
    have : (1 / 2 : ℝ) ≤ max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2) :=
      le_trans (by linarith [p.1.2.2]) (le_max_left _ _)
    linarith
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine Continuous.subtype_mk ?_ _
    exact continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hd_cont hd_ne)
  · refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
    have hu : Continuous (fun p : I × (Fin (m + 1) → I) => (p.2 i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    exact continuous_const.add ((hu.sub continuous_const).div hd_cont hd_ne)

private lemma retractK_of_mem (m : ℕ) (p : I × (Fin (m + 1) → I)) (hp : p ∈ cylK m) :
    (retractK m p).1 = p := by
  have hd_eq : max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2) = 1 := by
    refine le_antisymm (max_le (by linarith [p.1.2.1]) (by linarith [cubeRad_le_half p.2])) ?_
    rcases hp with h0 | hu
    · have h0' : (p.1 : ℝ) = 0 := congrArg Subtype.val h0
      calc (1 : ℝ) = (2 - (p.1 : ℝ)) / 2 := by linarith
        _ ≤ _ := le_max_left _ _
    · have hu' : cubeRad p.2 = 1 / 2 := (mem_cube_boundary_iff_cubeRad p.2).mp hu
      calc (1 : ℝ) = 2 * cubeRad p.2 := by linarith
        _ ≤ _ := le_max_right _ _
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2) = (p.1 : ℝ)
    rw [hd_eq]; ring
  · ext i
    change 1 / 2 + ((p.2 i : ℝ) - 1 / 2) / max ((2 - (p.1 : ℝ)) / 2) (2 * cubeRad p.2) =
      (p.2 i : ℝ)
    rw [hd_eq]; ring

/-- Cylinder boundary extension lemma for dimension m + 1 >= 1. -/
private lemma cyl_extend {Y : Type*} [TopologicalSpace Y] (m : ℕ)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (m + 1) Y y))
    (g : ↥(cylBd m) → Y) (hg : Continuous g) :
    ∃ G : I × (Fin (m + 1) → I) → Y, Continuous G ∧ ∀ z : ↥(cylBd m), G z.1 = g z := by
  classical
  -- Step 1: define h : cylK m -> Y
  let inclJ_Bd : ↥(cylJ m) → ↥(cylBd m) := fun p =>
    ⟨p.1, p.2.elim (fun h => Or.inl (Or.inr h)) Or.inr⟩
  have hinclJ_cont : Continuous inclJ_Bd :=
    Continuous.subtype_mk continuous_subtype_val _
  let h : ↥(cylK m) → Y := fun p =>
    if h0 : p.1.1 = 0 then
      g ⟨p.1, Or.inl (Or.inl h0)⟩
    else
      have hu : p.1.2 ∈ Cube.boundary (Fin (m + 1)) := p.2.resolve_left h0
      g (inclJ_Bd (contractJ m p.1.1 ⟨(0, p.1.2), Or.inr hu⟩))
  have hh_zero : ∀ (p : ↥(cylK m)) (h0 : p.1.1 = 0), h p = g ⟨p.1, Or.inl (Or.inl h0)⟩ := by
    intro p h0
    simp [h, h0]
  have hh_bd : ∀ (p : ↥(cylK m)) (hu : p.1.2 ∈ Cube.boundary (Fin (m + 1))),
      h p = g (inclJ_Bd (contractJ m p.1.1 ⟨(0, p.1.2), Or.inr hu⟩)) := by
    intro p hu
    by_cases h0 : p.1.1 = 0
    · rw [hh_zero p h0]
      congr 1
      apply Subtype.ext
      have hc : (contractJ m p.1.1 ⟨(0, p.1.2), Or.inr hu⟩).1 = (0, p.1.2) := by
        rw [h0, contractJ_zero]
      change p.1 = (contractJ m p.1.1 ⟨(0, p.1.2), Or.inr hu⟩).1
      rw [hc]
      exact Prod.ext h0 rfl
    · simp [h, h0]
  have hh_cont : Continuous h := by
    let S₁ : Set ↥(cylK m) := {p | p.1.1 = 0}
    let S₂ : Set ↥(cylK m) := {p | p.1.2 ∈ Cube.boundary (Fin (m + 1))}
    have hS₁ : IsClosed S₁ :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have hS₂ : IsClosed S₂ :=
      isClosed_cube_boundary.preimage (continuous_snd.comp continuous_subtype_val)
    have hcov : S₁ ∪ S₂ = univ := by
      ext p
      simp only [S₁, S₂, mem_union, mem_setOf_eq, mem_univ, iff_true]
      exact p.2
    refine continuous_of_isClosed_cover hS₁ hS₂ hcov ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : S₁.domRestrict h = fun p : ↥S₁ => g ⟨p.1.1, Or.inl (Or.inl p.2)⟩ := by
        funext p; exact hh_zero p.1 p.2
      rw [heq]
      exact hg.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _)
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : S₂.domRestrict h = fun p : ↥S₂ =>
          g (inclJ_Bd (contractJ m p.1.1.1 ⟨(0, p.1.1.2), Or.inr p.2⟩)) := by
        funext p; exact hh_bd p.1 p.2
      rw [heq]
      have hpair : Continuous (fun p : ↥S₂ =>
          (p.1.1.1, (⟨(0, p.1.1.2), Or.inr p.2⟩ : ↥(cylJ m)))) :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          (Continuous.subtype_mk (continuous_const.prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _)
      exact hg.comp (hinclJ_cont.comp ((continuous_contractJ m).comp hpair))
  -- Step 2: H₁ = h ∘ retractK
  let H₁ : I × (Fin (m + 1) → I) → Y := fun p => h (retractK m p)
  have hH₁_cont : Continuous H₁ := hh_cont.comp (continuous_retractK m)
  let y₀ : Y := g (inclJ_Bd (apexJ m))
  have hH₁_zero : ∀ u : Fin (m + 1) → I, H₁ (0, u) = g ⟨(0, u), Or.inl (Or.inl rfl)⟩ := by
    intro u
    have hr : retractK m (0, u) = ⟨(0, u), Or.inl rfl⟩ :=
      Subtype.ext (retractK_of_mem m (0, u) (Or.inl rfl))
    change h (retractK m (0, u)) = _
    rw [hr, hh_zero _ rfl]
  have hH₁_bd : ∀ (s : I) (u : Fin (m + 1) → I) (hu : u ∈ Cube.boundary (Fin (m + 1))),
      H₁ (s, u) = g (inclJ_Bd (contractJ m s ⟨(0, u), Or.inr hu⟩)) := by
    intro s u hu
    have hr : retractK m (s, u) = ⟨(s, u), Or.inr hu⟩ :=
      Subtype.ext (retractK_of_mem m (s, u) (Or.inr hu))
    change h (retractK m (s, u)) = _
    rw [hr, hh_bd _ hu]
  -- Step 3: loop at s = 1 and nullhomotopy H₂ from Subsingleton (Pi (m+1) Y y₀)
  let loop : GenLoop (Fin (m + 1)) Y y₀ :=
    ⟨⟨fun u => H₁ (1, u), hH₁_cont.comp (continuous_const.prodMk continuous_id)⟩,
      fun u hu => by
        change H₁ (1, u) = y₀
        rw [hH₁_bd 1 u hu, contractJ_one]⟩
  have hq : (⟦loop⟧ : HomotopyGroup.Pi (m + 1) Y y₀) = ⟦GenLoop.const⟧ :=
    @Subsingleton.elim (HomotopyGroup.Pi (m + 1) Y y₀) (hpi y₀) _ _
  have hhom : GenLoop.Homotopic loop GenLoop.const := Quotient.exact hq
  obtain ⟨H₂⟩ := hhom
  -- Step 4: boundary homotopy Kbdy : I x cylBd m -> Y
  let Kbdy : I × ↥(cylBd m) → Y := fun q =>
    if h0 : q.2.1.1 = 0 then
      H₁ (q.1, q.2.1.2)
    else
      have hj : q.2.1 ∈ cylJ m := by
        rcases q.2.2 with (ht0 | ht1) | hu
        · exact absurd ht0 h0
        · exact Or.inl ht1
        · exact Or.inr hu
      g (inclJ_Bd (contractJ m q.1 ⟨q.2.1, hj⟩))
  have hKbdy_zero : ∀ (q : I × ↥(cylBd m)) (h0 : q.2.1.1 = 0),
      Kbdy q = H₁ (q.1, q.2.1.2) := by
    intro q h0; simp [Kbdy, h0]
  have hKbdy_J : ∀ (q : I × ↥(cylBd m)) (hj : q.2.1 ∈ cylJ m),
      Kbdy q = g (inclJ_Bd (contractJ m q.1 ⟨q.2.1, hj⟩)) := by
    intro q hj
    by_cases h0 : q.2.1.1 = 0
    · rw [hKbdy_zero q h0]
      have hu : q.2.1.2 ∈ Cube.boundary (Fin (m + 1)) := by
        rcases hj with ht1 | hu
        · exfalso
          have h01 : (0 : I) = (1 : I) := h0.symm.trans ht1
          have : (0 : ℝ) = 1 := congrArg Subtype.val h01
          norm_num at this
        · exact hu
      rw [hH₁_bd q.1 q.2.1.2 hu]
      congr 1; congr 1; congr 1
      apply Subtype.ext
      exact Prod.ext h0.symm rfl
    · simp [Kbdy, h0]
  have hKbdy_cont : Continuous Kbdy := by
    let A₁ : Set (I × ↥(cylBd m)) := {q | q.2.1.1 = 0}
    let A₂ : Set (I × ↥(cylBd m)) := {q | q.2.1 ∈ cylJ m}
    have hA₁ : IsClosed A₁ :=
      isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hA₂ : IsClosed A₂ := by
      have hJ : IsClosed (cylJ m) :=
        (isClosed_eq continuous_fst continuous_const).union
          (isClosed_cube_boundary.preimage continuous_snd)
      exact hJ.preimage (continuous_subtype_val.comp continuous_snd)
    have hcov : A₁ ∪ A₂ = univ := by
      ext q
      simp only [A₁, A₂, cylJ, mem_union, mem_setOf_eq, mem_univ, iff_true]
      rcases q.2.2 with (h0 | h1) | hu
      · left; exact h0
      · right; exact Or.inl h1
      · right; exact Or.inr hu
    refine continuous_of_isClosed_cover hA₁ hA₂ hcov ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₁.domRestrict Kbdy = fun q : ↥A₁ => H₁ (q.1.1, q.1.2.1.2) := by
        funext q; exact hKbdy_zero q.1 q.2
      rw [heq]
      exact hH₁_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₂.domRestrict Kbdy = fun q : ↥A₂ =>
          g (inclJ_Bd (contractJ m q.1.1 ⟨q.1.2.1, q.2⟩)) := by
        funext q; exact hKbdy_J q.1 q.2
      rw [heq]
      have hpair : Continuous (fun q : ↥A₂ =>
          (q.1.1, (⟨q.1.2.1, q.2⟩ : ↥(cylJ m)))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)) _)
      exact hg.comp (hinclJ_cont.comp ((continuous_contractJ m).comp hpair))
  have hKbdy_at_zero : ∀ z : ↥(cylBd m), Kbdy (0, z) = g z := by
    intro z
    by_cases h0 : z.1.1 = 0
    · rw [hKbdy_zero (0, z) h0, hH₁_zero]
      congr 1; apply Subtype.ext; exact Prod.ext h0.symm rfl
    · have hj : z.1 ∈ cylJ m := by
        rcases z.2 with (ht0 | ht1) | hu
        · exact absurd ht0 h0
        · exact Or.inl ht1
        · exact Or.inr hu
      rw [hKbdy_J (0, z) hj, contractJ_zero]
  have hKbdy_at_one : ∀ z : ↥(cylBd m), Kbdy (1, z) = H₂ (z.1.1, z.1.2) := by
    intro z
    by_cases h0 : z.1.1 = 0
    · rw [hKbdy_zero (1, z) h0]
      have hH20 : H₂ (0, z.1.2) = loop z.1.2 := H₂.apply_zero z.1.2
      rw [h0, hH20]; rfl
    · have hj : z.1 ∈ cylJ m := by
        rcases z.2 with (ht0 | ht1) | hu
        · exact absurd ht0 h0
        · exact Or.inl ht1
        · exact Or.inr hu
      rw [hKbdy_J (1, z) hj, contractJ_one]
      rcases hj with h1 | hu
      · rw [h1]
        exact (H₂.apply_one z.1.2).symm
      · exact ((H₂.eq_fst z.1.1 hu).trans (loop.2 z.1.2 hu)).symm
  -- Step 5: glue H₂ on inner cube {cylRad <= 1/4} and Kbdy on outer shell {cylRad >= 1/4}
  let scaleIn (p : I × (Fin (m + 1) → I)) (hp : cylRad p ≤ 1 / 4) : I × (Fin (m + 1) → I) :=
    (⟨1 / 2 + 2 * ((p.1 : ℝ) - 1 / 2), by
        have h1 : |(p.1 : ℝ) - 1 / 2| ≤ 1 / 4 := le_trans (le_max_left _ _) hp
        linarith [(abs_le.mp h1).1], by
        have h1 : |(p.1 : ℝ) - 1 / 2| ≤ 1 / 4 := le_trans (le_max_left _ _) hp
        linarith [(abs_le.mp h1).2]⟩,
     fun i => ⟨1 / 2 + 2 * ((p.2 i : ℝ) - 1 / 2), by
        have h1 : |(p.2 i : ℝ) - 1 / 2| ≤ 1 / 4 :=
          le_trans (Finset.le_sup' (fun j => |(p.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i))
            (le_trans (le_max_right _ _) hp)
        linarith [(abs_le.mp h1).1], by
        have h1 : |(p.2 i : ℝ) - 1 / 2| ≤ 1 / 4 :=
          le_trans (Finset.le_sup' (fun j => |(p.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i))
            (le_trans (le_max_right _ _) hp)
        linarith [(abs_le.mp h1).2]⟩)
  let projOut (p : I × (Fin (m + 1) → I)) (hp : 1 / 4 ≤ cylRad p) : ↥(cylBd m) :=
    let r : ℝ := cylRad p
    have hr : 0 < r := by linarith
    let t' : I := ⟨1 / 2 + ((p.1 : ℝ) - 1 / 2) / (2 * r), by
      have h1 : |(p.1 : ℝ) - 1 / 2| ≤ r := le_max_left _ _
      have h2 : -(1 / 2 : ℝ) ≤ ((p.1 : ℝ) - 1 / 2) / (2 * r) := by
        rw [le_div_iff₀ (by linarith)]; linarith [(abs_le.mp h1).1]
      linarith, by
      have h1 : |(p.1 : ℝ) - 1 / 2| ≤ r := le_max_left _ _
      have h2 : ((p.1 : ℝ) - 1 / 2) / (2 * r) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith [(abs_le.mp h1).2]
      linarith⟩
    let u' : Fin (m + 1) → I := fun i =>
      ⟨1 / 2 + ((p.2 i : ℝ) - 1 / 2) / (2 * r), by
        have h1 : |(p.2 i : ℝ) - 1 / 2| ≤ r :=
          le_trans (Finset.le_sup' (fun j => |(p.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i))
            (le_max_right _ _)
        have h2 : -(1 / 2 : ℝ) ≤ ((p.2 i : ℝ) - 1 / 2) / (2 * r) := by
          rw [le_div_iff₀ (by linarith)]; linarith [(abs_le.mp h1).1]
        linarith, by
        have h1 : |(p.2 i : ℝ) - 1 / 2| ≤ r :=
          le_trans (Finset.le_sup' (fun j => |(p.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i))
            (le_max_right _ _)
        have h2 : ((p.2 i : ℝ) - 1 / 2) / (2 * r) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [(abs_le.mp h1).2]
        linarith⟩
    ⟨(t', u'), by
      rcases le_total |(p.1 : ℝ) - 1 / 2| (cubeRad p.2) with hle | hle
      · right
        have hr_eq : r = cubeRad p.2 := max_eq_right hle
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j => |(p.2 j : ℝ) - 1 / 2|)
        change cubeRad p.2 = |(p.2 i : ℝ) - 1 / 2| at hi
        refine ⟨i, (abs_sub_half_eq_half_iff (u' i)).mp ?_⟩
        have hcr : 0 < cubeRad p.2 := by linarith
        change |(1 / 2 + ((p.2 i : ℝ) - 1 / 2) / (2 * r)) - 1 / 2| = 1 / 2
        rw [add_sub_cancel_left, abs_div, abs_of_pos (by linarith : 0 < 2 * r), ← hi, hr_eq]
        field_simp
      · left
        have hr_eq : r = |(p.1 : ℝ) - 1 / 2| := max_eq_left hle
        refine (abs_sub_half_eq_half_iff t').mp ?_
        change |(1 / 2 + ((p.1 : ℝ) - 1 / 2) / (2 * r)) - 1 / 2| = 1 / 2
        rw [add_sub_cancel_left, abs_div, abs_of_pos (by linarith : 0 < 2 * r), ← hr_eq]
        field_simp⟩
  let sOut (p : I × (Fin (m + 1) → I)) (hp : 1 / 4 ≤ cylRad p) : I :=
    ⟨2 - 4 * cylRad p, by linarith [cylRad_le_half p], by linarith⟩
  let G : I × (Fin (m + 1) → I) → Y := fun p =>
    if hp : cylRad p ≤ 1 / 4 then
      H₂ (scaleIn p hp)
    else
      Kbdy (sOut p (by linarith), projOut p (by linarith))
  have hG_in : ∀ (p : I × (Fin (m + 1) → I)) (hp : cylRad p ≤ 1 / 4),
      G p = H₂ (scaleIn p hp) := by
    intro p hp; simp only [G, dif_pos hp]
  have hG_out : ∀ (p : I × (Fin (m + 1) → I)) (hp : 1 / 4 ≤ cylRad p),
      G p = Kbdy (sOut p hp, projOut p hp) := by
    intro p hp
    by_cases hp' : cylRad p ≤ 1 / 4
    · rw [hG_in p hp']
      have heq : cylRad p = 1 / 4 := le_antisymm hp' hp
      have hs1 : sOut p hp = 1 := by
        apply Subtype.ext; change 2 - 4 * cylRad p = 1; linarith
      rw [hs1, hKbdy_at_one]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        change 1 / 2 + 2 * ((p.1 : ℝ) - 1 / 2) = 1 / 2 + ((p.1 : ℝ) - 1 / 2) / (2 * cylRad p)
        rw [heq]; ring
      · ext i
        change 1 / 2 + 2 * ((p.2 i : ℝ) - 1 / 2) = 1 / 2 + ((p.2 i : ℝ) - 1 / 2) / (2 * cylRad p)
        rw [heq]; ring
    · simp only [G, dif_neg hp']
  refine ⟨G, ?_, ?_⟩
  · let U₁ : Set (I × (Fin (m + 1) → I)) := {p | cylRad p ≤ 1 / 4}
    let U₂ : Set (I × (Fin (m + 1) → I)) := {p | 1 / 4 ≤ cylRad p}
    have hU₁ : IsClosed U₁ := isClosed_le continuous_cylRad continuous_const
    have hU₂ : IsClosed U₂ := isClosed_le continuous_const continuous_cylRad
    have hcov : U₁ ∪ U₂ = univ := by
      ext p; simp only [U₁, U₂, mem_union, mem_setOf_eq, mem_univ, iff_true]
      exact le_total _ _
    refine continuous_of_isClosed_cover hU₁ hU₂ hcov ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : U₁.domRestrict G = fun p : ↥U₁ => H₂ (scaleIn p.1 p.2) := by
        funext p; exact hG_in p.1 p.2
      rw [heq]
      refine H₂.continuous.comp (Continuous.prodMk ?_ ?_)
      · refine Continuous.subtype_mk ?_ _
        exact continuous_const.add (continuous_const.mul
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
            continuous_const))
      · refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
        exact continuous_const.add (continuous_const.mul
          ((continuous_subtype_val.comp ((continuous_apply i).comp
            (continuous_snd.comp continuous_subtype_val))).sub continuous_const))
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : U₂.domRestrict G = fun p : ↥U₂ => Kbdy (sOut p.1 p.2, projOut p.1 p.2) := by
        funext p; exact hG_out p.1 p.2
      rw [heq]
      have hr_cont : Continuous (fun p : ↥U₂ => 2 * cylRad p.1) :=
        continuous_const.mul (continuous_cylRad.comp continuous_subtype_val)
      have hr_ne : ∀ p : ↥U₂, 2 * cylRad p.1 ≠ 0 := fun p => by
        have hp2 : (1 / 4 : ℝ) ≤ cylRad p.1 := p.2
        linarith
      refine hKbdy_cont.comp (Continuous.prodMk ?_ ?_)
      · refine Continuous.subtype_mk ?_ _
        exact continuous_const.sub (continuous_const.mul (continuous_cylRad.comp continuous_subtype_val))
      · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · refine Continuous.subtype_mk ?_ _
          exact continuous_const.add
            (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
              continuous_const).div hr_cont hr_ne)
        · refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
          exact continuous_const.add
            (((continuous_subtype_val.comp ((continuous_apply i).comp
              (continuous_snd.comp continuous_subtype_val))).sub continuous_const).div hr_cont hr_ne)
  · intro z
    have hrz : cylRad z.1 = 1 / 2 := (mem_cylBd_iff_cylRad z.1).mp z.2
    have hge : 1 / 4 ≤ cylRad z.1 := by linarith
    rw [hG_out z.1 hge]
    have hs0 : sOut z.1 hge = 0 := by
      apply Subtype.ext; change 2 - 4 * cylRad z.1 = 0; linarith
    have hpr : projOut z.1 hge = z := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change 1 / 2 + ((z.1.1 : ℝ) - 1 / 2) / (2 * cylRad z.1) = (z.1.1 : ℝ)
        rw [hrz]; ring
      · ext i
        change 1 / 2 + ((z.1.2 i : ℝ) - 1 / 2) / (2 * cylRad z.1) = (z.1.2 i : ℝ)
        rw [hrz]; ring
    rw [hs0, hpr, hKbdy_at_zero]

/-! Part 3: Explicit radial homeomorphism between I^(m+1) and stdSimplex R (Fin (m+2)) -/

private noncomputable def normQ {m : ℕ} (u : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |u i|)

private noncomputable def normS {m : ℕ} (v : Fin (m + 1) → ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i)) (∑ i, v i)

private lemma continuous_normQ {m : ℕ} : Continuous (@normQ m) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => (continuous_apply i).abs)

private lemma continuous_normS {m : ℕ} : Continuous (@normS m) :=
  (Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => (continuous_apply i).neg)).max
    (continuous_finsetSum _ (fun i _ => continuous_apply i))

private lemma normQ_nonneg {m : ℕ} (u : Fin (m + 1) → ℝ) : 0 ≤ normQ u :=
  le_trans (abs_nonneg (u 0)) (Finset.le_sup' (fun i => |u i|) (Finset.mem_univ 0))

private lemma abs_le_normQ {m : ℕ} (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : |u i| ≤ normQ u :=
  Finset.le_sup' (fun j => |u j|) (Finset.mem_univ i)

private lemma normQ_zero {m : ℕ} : normQ (0 : Fin (m + 1) → ℝ) = 0 := by
  refine le_antisymm ?_ (normQ_nonneg 0)
  exact Finset.sup'_le _ _ (fun i _ => by simp)

private lemma normQ_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin (m + 1) → ℝ) :
    normQ (c • u) = c * normQ u := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_le_normQ u i) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |u j|)
    have h1 : |c * u i| ≤ normQ (c • u) := abs_le_normQ (c • u) i
    rw [abs_mul, abs_of_nonneg hc] at h1
    change c * Finset.univ.sup' Finset.univ_nonempty (fun j => |u j|) ≤ normQ (c • u)
    rwa [hi]

private lemma normS_nonneg {m : ℕ} (v : Fin (m + 1) → ℝ) : 0 ≤ normS v := by
  by_cases h : ∀ i : Fin (m + 1), 0 ≤ v i
  · exact le_trans (Finset.sum_nonneg (fun i _ => h i)) (le_max_right _ _)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact le_trans (by linarith)
      (le_trans (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) (le_max_left _ _))

private lemma neg_le_normS {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : -v i ≤ normS v :=
  le_trans (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) (le_max_left _ _)

private lemma sum_le_normS {m : ℕ} (v : Fin (m + 1) → ℝ) : (∑ i, v i) ≤ normS v :=
  le_max_right _ _

private lemma normS_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin (m + 1) → ℝ) :
    normS (c • v) = c * normS v := by
  unfold normS
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => -(c • v) i) =
      c * Finset.univ.sup' Finset.univ_nonempty (fun i => -v i) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ (fun i _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j => -v j) (Finset.mem_univ i)) hc
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => -v j)
      rw [hi]
      have h1 : -(c • v) i ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => -(c • v) j) :=
        Finset.le_sup' (fun j => -(c • v) j) (Finset.mem_univ i)
      have h2 : -(c • v) i = c * -v i := by simp [Pi.smul_apply, smul_eq_mul]
      linarith
  have hsum : (∑ i, (c • v) i) = c * ∑ i, v i := by
    simp [Finset.mul_sum]
  rw [hsup, hsum, mul_max_of_nonneg _ _ hc]

private lemma normQ_le_mul_normS {m : ℕ} (v : Fin (m + 1) → ℝ) :
    normQ v ≤ (m + 1 : ℝ) * normS v := by
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  rw [abs_le]
  have hns : 0 ≤ normS v := normS_nonneg v
  constructor
  · have h1 : -v i ≤ normS v := neg_le_normS v i
    have hm : (1 : ℝ) ≤ m + 1 := by linarith
    nlinarith
  · have hsum_split : (∑ j : Fin (m + 1), v j) = v i + ∑ j ∈ Finset.univ.erase i, v j := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hneg_sum : ∑ j ∈ Finset.univ.erase i, (-v j) ≤ (m : ℝ) * normS v := by
      calc ∑ j ∈ Finset.univ.erase i, (-v j)
          ≤ ∑ _j ∈ Finset.univ.erase i, normS v :=
            Finset.sum_le_sum (fun j _ => neg_le_normS v j)
        _ = ((Finset.univ.erase i).card : ℝ) * normS v := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (m : ℝ) * normS v := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            simp
    have hsum_neg : ∑ j ∈ Finset.univ.erase i, (-v j) = -(∑ j ∈ Finset.univ.erase i, v j) := by
      simp [Finset.sum_neg_distrib]
    have htot : (∑ j, v j) ≤ normS v := sum_le_normS v
    linarith

private lemma normS_le_mul_normQ {m : ℕ} (v : Fin (m + 1) → ℝ) :
    normS v ≤ (m + 1 : ℝ) * normQ v := by
  have hnq : 0 ≤ normQ v := normQ_nonneg v
  refine max_le ?_ ?_
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    have h1 : -v i ≤ |v i| := neg_le_abs (v i)
    have h2 : |v i| ≤ normQ v := abs_le_normQ v i
    have hm : (1 : ℝ) ≤ m + 1 := by linarith
    nlinarith
  · calc ∑ i : Fin (m + 1), v i
        ≤ ∑ i : Fin (m + 1), |v i| := Finset.sum_le_sum (fun i _ => le_abs_self (v i))
      _ ≤ ∑ _i : Fin (m + 1), normQ v := Finset.sum_le_sum (fun i _ => abs_le_normQ v i)
      _ = (m + 1 : ℝ) * normQ v := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; ring

private lemma normQ_eq_zero_iff {m : ℕ} (u : Fin (m + 1) → ℝ) : normQ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have h1 : |u i| ≤ 0 := h ▸ abs_le_normQ u i
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  · rintro rfl; exact normQ_zero

private lemma normS_eq_zero_iff {m : ℕ} (v : Fin (m + 1) → ℝ) : normS v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 : normQ v ≤ 0 := by
      have := normQ_le_mul_normS v
      rw [h, mul_zero] at this; exact this
    exact (normQ_eq_zero_iff v).mp (le_antisymm h1 (normQ_nonneg v))
  · rintro rfl
    have h1 : normS (0 : Fin (m + 1) → ℝ) ≤ 0 := by
      have := normS_le_mul_normQ (0 : Fin (m + 1) → ℝ)
      rw [normQ_zero, mul_zero] at this; exact this
    exact le_antisymm h1 (normS_nonneg 0)

private noncomputable def radQS {m : ℕ} (u : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if u = 0 then 0 else (normQ u / normS u) • u

private noncomputable def radSQ {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  if v = 0 then 0 else (normS v / normQ v) • v

private lemma normS_radQS {m : ℕ} (u : Fin (m + 1) → ℝ) : normS (radQS u) = normQ u := by
  by_cases hu : u = 0
  · subst hu; simp [radQS, normQ_zero, (normS_eq_zero_iff 0).mpr rfl]
  · simp only [radQS, if_neg hu]
    have hns : 0 < normS u := lt_of_le_of_ne (normS_nonneg u) (Ne.symm ((normS_eq_zero_iff u).not.mpr hu))
    rw [normS_smul (div_nonneg (normQ_nonneg u) hns.le)]
    field_simp

private lemma normQ_radSQ {m : ℕ} (v : Fin (m + 1) → ℝ) : normQ (radSQ v) = normS v := by
  by_cases hv : v = 0
  · subst hv; simp [radSQ, normQ_zero, (normS_eq_zero_iff 0).mpr rfl]
  · simp only [radSQ, if_neg hv]
    have hnq : 0 < normQ v := lt_of_le_of_ne (normQ_nonneg v) (Ne.symm ((normQ_eq_zero_iff v).not.mpr hv))
    rw [normQ_smul (div_nonneg (normS_nonneg v) hnq.le)]
    field_simp

private lemma radSQ_radQS {m : ℕ} (u : Fin (m + 1) → ℝ) : radSQ (radQS u) = u := by
  by_cases hu : u = 0
  · subst hu; simp [radQS, radSQ]
  · have hns : 0 < normS u := lt_of_le_of_ne (normS_nonneg u) (Ne.symm ((normS_eq_zero_iff u).not.mpr hu))
    have hnq : 0 < normQ u := lt_of_le_of_ne (normQ_nonneg u) (Ne.symm ((normQ_eq_zero_iff u).not.mpr hu))
    have hne : radQS u ≠ 0 := by
      intro h0
      have := normS_radQS u
      rw [h0, (normS_eq_zero_iff 0).mpr rfl] at this
      linarith
    simp only [radSQ, if_neg hne, normS_radQS]
    simp only [radQS, if_neg hu]
    rw [normQ_smul (div_nonneg hnq.le hns.le), smul_smul]
    have hc : normQ u / (normQ u / normS u * normQ u) * (normQ u / normS u) = 1 := by
      field_simp
    rw [hc, one_smul]

private lemma radQS_radSQ {m : ℕ} (v : Fin (m + 1) → ℝ) : radQS (radSQ v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [radQS, radSQ]
  · have hns : 0 < normS v := lt_of_le_of_ne (normS_nonneg v) (Ne.symm ((normS_eq_zero_iff v).not.mpr hv))
    have hnq : 0 < normQ v := lt_of_le_of_ne (normQ_nonneg v) (Ne.symm ((normQ_eq_zero_iff v).not.mpr hv))
    have hne : radSQ v ≠ 0 := by
      intro h0
      have := normQ_radSQ v
      rw [h0, normQ_zero] at this
      linarith
    simp only [radQS, if_neg hne, normQ_radSQ]
    simp only [radSQ, if_neg hv]
    rw [normS_smul (div_nonneg hns.le hnq.le), smul_smul]
    have hc : normS v / (normS v / normQ v * normS v) * (normS v / normQ v) = 1 := by
      field_simp
    rw [hc, one_smul]

private lemma continuous_radQS {m : ℕ} : Continuous (@radQS m) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [ContinuousAt, radQS, if_pos rfl, tendsto_pi_nhds]
    intro i
    have hle : ∀ x : Fin (m + 1) → ℝ, ‖radQS x i‖ ≤ (m + 1 : ℝ) * normQ x := by
      intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x = 0
      · subst hx; simp [radQS, normQ_zero]
      · simp only [radQS, if_neg hx, Pi.smul_apply, smul_eq_mul]
        have hns : 0 < normS x := lt_of_le_of_ne (normS_nonneg x) (Ne.symm ((normS_eq_zero_iff x).not.mpr hx))
        rw [abs_mul, abs_of_nonneg (div_nonneg (normQ_nonneg x) hns.le)]
        have h1 : normQ x / normS x ≤ m + 1 := by
          rw [div_le_iff₀ hns]; exact normQ_le_mul_normS x
        have h2 : |x i| ≤ normQ x := abs_le_normQ x i
        nlinarith [normQ_nonneg x, abs_nonneg (x i), div_nonneg (normQ_nonneg x) hns.le]
    have htend : Filter.Tendsto (fun x : Fin (m + 1) → ℝ => (m + 1 : ℝ) * normQ x) (nhds 0) (nhds 0) := by
      have h0 : (m + 1 : ℝ) * normQ (0 : Fin (m + 1) → ℝ) = 0 := by rw [normQ_zero, mul_zero]
      rw [← h0]
      exact (continuous_const.mul continuous_normQ).continuousAt.tendsto
    exact squeeze_zero_norm hle htend
  · have hopen : IsOpen {x : Fin (m + 1) → ℝ | x ≠ 0} := isOpen_ne
    have hcont_raw : ContinuousAt (fun x : Fin (m + 1) → ℝ => (normQ x / normS x) • x) u :=
      ContinuousAt.smul (continuous_normQ.continuousAt.div continuous_normS.continuousAt
        ((normS_eq_zero_iff u).not.mpr hu)) continuousAt_id
    refine hcont_raw.congr ?_
    filter_upwards [hopen.mem_nhds hu] with x hx
    simp [radQS, hx]

private lemma continuous_radSQ {m : ℕ} : Continuous (@radSQ m) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, radSQ, if_pos rfl, tendsto_pi_nhds]
    intro i
    have hle : ∀ x : Fin (m + 1) → ℝ, ‖radSQ x i‖ ≤ (m + 1 : ℝ) * normQ x := by
      intro x
      rw [Real.norm_eq_abs]
      calc |radSQ x i| ≤ normQ (radSQ x) := abs_le_normQ (radSQ x) i
        _ = normS x := normQ_radSQ x
        _ ≤ (m + 1 : ℝ) * normQ x := normS_le_mul_normQ x
    have htend : Filter.Tendsto (fun x : Fin (m + 1) → ℝ => (m + 1 : ℝ) * normQ x) (nhds 0) (nhds 0) := by
      have h0 : (m + 1 : ℝ) * normQ (0 : Fin (m + 1) → ℝ) = 0 := by rw [normQ_zero, mul_zero]
      rw [← h0]
      exact (continuous_const.mul continuous_normQ).continuousAt.tendsto
    exact squeeze_zero_norm hle htend
  · have hopen : IsOpen {x : Fin (m + 1) → ℝ | x ≠ 0} := isOpen_ne
    have hcont_raw : ContinuousAt (fun x : Fin (m + 1) → ℝ => (normS x / normQ x) • x) v :=
      ContinuousAt.smul (continuous_normS.continuousAt.div continuous_normQ.continuousAt
        ((normQ_eq_zero_iff v).not.mpr hv)) continuousAt_id
    refine hcont_raw.congr ?_
    filter_upwards [hopen.mem_nhds hv] with x hx
    simp [radSQ, hx]

private noncomputable def cubeToQ {m : ℕ} (u : Fin (m + 1) → I) : Fin (m + 1) → ℝ :=
  fun i => 2 * (u i : ℝ) - 1

private noncomputable def stdToS {m : ℕ} (x : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  fun i => (m + 2 : ℝ) * x i.castSucc - 1

private noncomputable def sToStd {m : ℕ} (v : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.lastCases ((1 - ∑ i, v i) / (m + 2 : ℝ)) (fun i => (v i + 1) / (m + 2 : ℝ))

private lemma cubeEquivStdSimplex_aux (m : ℕ) :
    ∃ e : (Fin (m + 1) → I) ≃ₜ ↥(stdSimplex ℝ (Fin (m + 2))),
      ∀ u : Fin (m + 1) → I,
        u ∈ Cube.boundary (Fin (m + 1)) ↔ ∃ j : Fin (m + 2), (e u).1 j = 0 := by
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hQ_le : ∀ u : Fin (m + 1) → I, normQ (cubeToQ u) ≤ 1 := by
    intro u
    refine Finset.sup'_le _ _ (fun i _ => ?_)
    simp only [cubeToQ, abs_le]
    constructor <;> linarith [(u i).2.1, (u i).2.2]
  have hS_le : ∀ x : ↥(stdSimplex ℝ (Fin (m + 2))), normS (stdToS x.1) ≤ 1 := by
    intro x
    refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ (fun i _ => ?_)
      have h0 : 0 ≤ x.1 i.castSucc := x.2.1 i.castSucc
      simp only [stdToS]
      nlinarith
    · have hsum : ∑ i : Fin (m + 1), stdToS x.1 i =
          (m + 2 : ℝ) * (∑ i : Fin (m + 1), x.1 i.castSucc) - (m + 1 : ℝ) := by
        simp only [stdToS, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
      have htot : (∑ i : Fin (m + 1), x.1 i.castSucc) + x.1 (Fin.last (m + 1)) = 1 := by
        rw [← Fin.sum_univ_castSucc]
        exact x.2.2
      have hlast : 0 ≤ x.1 (Fin.last (m + 1)) := x.2.1 (Fin.last (m + 1))
      nlinarith
  let toFun : (Fin (m + 1) → I) → ↥(stdSimplex ℝ (Fin (m + 2))) := fun u =>
    let v := radQS (cubeToQ u)
    have hv : normS v ≤ 1 := (normS_radQS (cubeToQ u)).symm ▸ hQ_le u
    ⟨sToStd v, by
      constructor
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [sToStd, Fin.lastCases_last]
          exact div_nonneg (by linarith [sum_le_normS v]) hm2.le
        · simp only [sToStd, Fin.lastCases_castSucc]
          exact div_nonneg (by linarith [neg_le_normS v i]) hm2.le
      · rw [Fin.sum_univ_castSucc]
        simp only [sToStd, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one, ← add_div]
        have hnum : (∑ x : Fin (m + 1), v x) + ↑(m + 1) + (1 - ∑ i : Fin (m + 1), v i) =
            (m + 2 : ℝ) := by push_cast; ring
        rw [hnum, div_self hm2.ne']⟩
  let invFun : ↥(stdSimplex ℝ (Fin (m + 2))) → (Fin (m + 1) → I) := fun x =>
    let w := radSQ (stdToS x.1)
    have hw : normQ w ≤ 1 := (normQ_radSQ (stdToS x.1)).symm ▸ hS_le x
    fun i => ⟨(w i + 1) / 2, by
      have h1 := abs_le.mp (le_trans (abs_le_normQ w i) hw)
      linarith, by
      have h1 := abs_le.mp (le_trans (abs_le_normQ w i) hw)
      linarith⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro u
    ext i
    have hstd_s : stdToS (sToStd (radQS (cubeToQ u))) = radQS (cubeToQ u) := by
      ext j
      simp only [stdToS, sToStd, Fin.lastCases_castSucc]
      field_simp [hm2.ne']
      ring
    change (radSQ (stdToS (sToStd (radQS (cubeToQ u)))) i + 1) / 2 = (u i : ℝ)
    rw [hstd_s, radSQ_radQS]
    simp only [cubeToQ]; ring
  have hright : Function.RightInverse invFun toFun := by
    intro x
    apply Subtype.ext
    have hcube_inv : cubeToQ (invFun x) = radSQ (stdToS x.1) := by
      ext i
      change 2 * ((radSQ (stdToS x.1) i + 1) / 2) - 1 = radSQ (stdToS x.1) i
      ring
    change sToStd (radQS (cubeToQ (invFun x))) = x.1
    rw [hcube_inv, radQS_radSQ]
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [sToStd, Fin.lastCases_last, stdToS]
      have hsum : ∑ i : Fin (m + 1), ((m + 2 : ℝ) * x.1 i.castSucc - 1) =
          (m + 2 : ℝ) * (∑ i : Fin (m + 1), x.1 i.castSucc) - (m + 1 : ℝ) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
      have htot : (∑ i : Fin (m + 1), x.1 i.castSucc) + x.1 (Fin.last (m + 1)) = 1 := by
        rw [← Fin.sum_univ_castSucc]
        exact x.2.2
      rw [hsum]
      have hnum : 1 - ((m + 2 : ℝ) * (∑ i : Fin (m + 1), x.1 i.castSucc) - (m + 1 : ℝ)) =
          (m + 2 : ℝ) * x.1 (Fin.last (m + 1)) := by
        linear_combination -((m : ℝ) + 2) * htot
      rw [hnum, mul_div_cancel_left₀ _ hm2.ne']
    · simp only [sToStd, Fin.lastCases_castSucc, stdToS]
      field_simp [hm2.ne']
      ring
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [sToStd, Fin.lastCases_last]
      refine (continuous_const.sub (continuous_finsetSum _ (fun k _ =>
        (continuous_apply k).comp (continuous_radQS.comp
          (continuous_pi fun l =>
            (continuous_const.mul (continuous_subtype_val.comp (continuous_apply l))).sub
              continuous_const))))).div_const _
    · simp only [sToStd, Fin.lastCases_castSucc]
      refine (((continuous_apply i).comp (continuous_radQS.comp
        (continuous_pi fun l =>
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply l))).sub
            continuous_const))).add continuous_const).div_const _
  have hcont_inv : Continuous invFun := by
    refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
    refine (((continuous_apply i).comp (continuous_radSQ.comp
      (continuous_pi fun k =>
        (continuous_const.mul ((continuous_apply k.castSucc).comp continuous_subtype_val)).sub
          continuous_const))).add continuous_const).div_const _
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
            continuous_toFun := hcont_to, continuous_invFun := hcont_inv }, ?_⟩
  intro u
  have hnorm_eq : normS (radQS (cubeToQ u)) = normQ (cubeToQ u) := normS_radQS (cubeToQ u)
  have hcube_bd : u ∈ Cube.boundary (Fin (m + 1)) ↔ normQ (cubeToQ u) = 1 := by
    rw [mem_cube_boundary_iff_cubeRad]
    have h2 : normQ (cubeToQ u) = 2 * cubeRad u := by
      unfold normQ cubeRad cubeToQ
      have hstep : ∀ i : Fin (m + 1), |2 * (u i : ℝ) - 1| = 2 * |(u i : ℝ) - 1 / 2| := by
        intro i
        have : (2 : ℝ) * (u i : ℝ) - 1 = 2 * ((u i : ℝ) - 1 / 2) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp_rw [hstep]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ (fun i _ =>
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j => |(u j : ℝ) - 1 / 2|) (Finset.mem_univ i)) (by norm_num))
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j => |(u j : ℝ) - 1 / 2|)
        rw [hi]
        exact Finset.le_sup' (fun j => 2 * |(u j : ℝ) - 1 / 2|) (Finset.mem_univ i)
    constructor <;> intro h <;> linarith
  rw [hcube_bd, ← hnorm_eq]
  set v := radQS (cubeToQ u)
  have hv_le : normS v ≤ 1 := hnorm_eq.symm ▸ hQ_le u
  constructor
  · intro h1
    rcases le_total (Finset.univ.sup' Finset.univ_nonempty (fun i => -v i)) (∑ i, v i) with hle | hle
    · have hsum1 : ∑ i, v i = 1 := by rwa [normS, max_eq_right hle] at h1
      refine ⟨Fin.last (m + 1), ?_⟩
      change sToStd v (Fin.last (m + 1)) = 0
      simp [sToStd, hsum1]
    · have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun i => -v i) = 1 := by
        rwa [normS, max_eq_left hle] at h1
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => -v j)
      refine ⟨i.castSucc, ?_⟩
      change sToStd v i.castSucc = 0
      simp only [sToStd, Fin.lastCases_castSucc]
      have hvi : v i = -1 := by linarith
      rw [hvi]; simp
  · rintro ⟨j, hj⟩
    refine le_antisymm hv_le ?_
    refine Fin.lastCases (motive := fun j => sToStd v j = 0 → 1 ≤ normS v) ?_ (fun i => ?_) j hj
    · intro h0
      simp only [sToStd, Fin.lastCases_last, div_eq_zero_iff] at h0
      have hsum1 : ∑ i, v i = 1 := by
        rcases h0 with h0 | h0
        · linarith
        · linarith
      exact hsum1 ▸ sum_le_normS v
    · intro h0
      simp only [sToStd, Fin.lastCases_castSucc, div_eq_zero_iff] at h0
      have hvi : -v i = 1 := by
        rcases h0 with h0 | h0
        · linarith
        · linarith
      exact hvi ▸ neg_le_normS v i

/-! Part 4: Skeleton induction on cliqueRealization H -/

private def closedSimplex {W : Type} [Fintype W] (H : SimpleGraph W) (c : Finset W) :
    Set ↥(cliqueRealization H) :=
  {x | ∀ v : W, v ∉ c → x.1 v = 0}

private lemma isClosed_closedSimplex {W : Type} [Fintype W] (H : SimpleGraph W) (c : Finset W) :
    IsClosed (closedSimplex H c) := by
  have heq : closedSimplex H c = ⋂ v ∈ ({w : W | w ∉ c} : Set W),
      {x : ↥(cliqueRealization H) | x.1 v = 0} := by
    ext x; simp [closedSimplex]
  rw [heq]
  exact isClosed_biInter (fun v _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const)

private def skel {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    Set ↥(cliqueRealization H) :=
  {x | (Finset.univ.filter fun v : W => 0 < x.1 v).card ≤ k + 1}

private noncomputable def cliquesLe {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    Finset (Finset W) := by
  classical
  exact Finset.univ.filter fun c : Finset W =>
    c.Nonempty ∧ H.IsClique (c : Set W) ∧ c.card ≤ k + 1

private noncomputable def cliquesEq {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    Finset (Finset W) := by
  classical
  exact Finset.univ.filter fun c : Finset W =>
    c.Nonempty ∧ H.IsClique (c : Set W) ∧ c.card = k + 1

private lemma skel_eq_biUnion {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    skel H k = ⋃ c ∈ cliquesLe H k, closedSimplex H c := by
  classical
  ext x
  simp only [skel, cliquesLe, closedSimplex, mem_ofPred_eq, mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hcard
    let c := Finset.univ.filter fun v : W => 0 < x.1 v
    refine ⟨c, ⟨?_, ?_, hcard⟩, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ v : W, x.1 v = 0 := by
        intro v
        have hnot : ¬ (0 < x.1 v) := by
          intro hpos
          have : v ∈ c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩
          rw [hne] at this; exact Finset.notMem_empty v this
        exact le_antisymm (not_lt.mp hnot) (x.2.1.1 v)
      have hsum : ∑ v : W, x.1 v = 0 := Finset.sum_eq_zero (fun v _ => hzero v)
      linarith [x.2.1.2]
    · intro v hv w hw hvw
      rw [Finset.mem_coe, Finset.mem_filter] at hv hw
      exact x.2.2 v w hvw hv.2 hw.2
    · intro v hv
      have hnot : ¬ (0 < x.1 v) := fun hpos => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
      exact le_antisymm (not_lt.mp hnot) (x.2.1.1 v)
  · rintro ⟨c, ⟨_, _, hccard⟩, hsupp⟩
    have hsub : (Finset.univ.filter fun v : W => 0 < x.1 v) ⊆ c := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hnot
      linarith [hsupp v hnot]
    exact le_trans (Finset.card_le_card hsub) hccard

private lemma isClosed_skel {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    IsClosed (skel H k) := by
  rw [skel_eq_biUnion]
  exact (cliquesLe H k).finite_toSet.isClosed_biUnion (fun c _ => isClosed_closedSimplex H c)

private lemma skel_succ_eq {W : Type} [Fintype W] (H : SimpleGraph W) (k : ℕ) :
    skel H (k + 1) = skel H k ∪ ⋃ c ∈ cliquesEq H (k + 1), closedSimplex H c := by
  classical
  rw [skel_eq_biUnion, skel_eq_biUnion]
  ext x
  simp only [cliquesLe, cliquesEq, mem_union, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨c, ⟨hne, hcl, hle⟩, hx⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · left; exact ⟨c, ⟨hne, hcl, by omega⟩, hx⟩
    · right; exact ⟨c, ⟨hne, hcl, heq⟩, hx⟩
  · rintro (⟨c, ⟨hne, hcl, hle⟩, hx⟩ | ⟨c, ⟨hne, hcl, heq⟩, hx⟩)
    · exact ⟨c, ⟨hne, hcl, by omega⟩, hx⟩
    · exact ⟨c, ⟨hne, hcl, by omega⟩, hx⟩

private lemma closedSimplex_inter_skel_iff {W : Type} [Fintype W] (H : SimpleGraph W)
    {k : ℕ} {c : Finset W} (hcard : c.card = k + 2) (x : ↥(cliqueRealization H))
    (hx : x ∈ closedSimplex H c) :
    x ∈ skel H k ↔ ∃ v ∈ c, x.1 v = 0 := by
  classical
  let supp := Finset.univ.filter fun v : W => 0 < x.1 v
  have hsub : supp ⊆ c := by
    intro v hv
    rw [Finset.mem_filter] at hv
    by_contra hnot
    linarith [hx v hnot]
  constructor
  · intro hsk
    have hlt : supp.card < c.card := by
      have : supp.card ≤ k + 1 := hsk
      omega
    have hss : supp ⊂ c := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨v, hvc, hvnot⟩ := Finset.exists_of_ssubset hss
    refine ⟨v, hvc, ?_⟩
    have hnot : ¬ (0 < x.1 v) := fun hpos => hvnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (x.2.1.1 v)
  · rintro ⟨v, hvc, hv0⟩
    have hvnot : v ∉ supp := by
      intro hm
      rw [Finset.mem_filter] at hm
      linarith
    have hsub' : supp ⊆ c.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ hw), hsub hw⟩
    have hle := Finset.card_le_card hsub'
    rw [Finset.card_erase_of_mem hvc, hcard] at hle
    exact hle

private lemma closedSimplex_inter_closedSimplex_subset_skel {W : Type} [Fintype W]
    (H : SimpleGraph W) {k : ℕ} {c d : Finset W}
    (hc : c.card = k + 2) (hd : d.card = k + 2) (hne : c ≠ d) :
    closedSimplex H c ∩ closedSimplex H d ⊆ skel H k := by
  classical
  intro x ⟨hxc, hxd⟩
  have hnot_sub : ¬ (c ⊆ d) := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨v, hvc, hvd⟩ := Finset.not_subset.mp hnot_sub
  exact (closedSimplex_inter_skel_iff H hc x hxc).mpr ⟨v, hvc, hxd v hvd⟩

/-- Homeomorphism between a closed (k+1)-simplex of cliqueRealization H and stdSimplex R (Fin (k+2)). -/
private lemma closedSimplex_homeo_stdSimplex {W : Type} [Fintype W] (H : SimpleGraph W)
    {k : ℕ} {c : Finset W} (hcliq : H.IsClique (c : Set W)) (hcard : c.card = k + 2) :
    ∃ e : ↥(closedSimplex H c) ≃ₜ ↥(stdSimplex ℝ (Fin (k + 2))),
      ∀ x : ↥(closedSimplex H c),
        (x.1 ∈ skel H k ↔ ∃ j : Fin (k + 2), (e x).1 j = 0) := by
  classical
  have heq_card : Fintype.card {v : W // v ∈ c} = k + 2 := by
    rw [Fintype.card_coe, hcard]
  let equiv : Fin (k + 2) ≃ {v : W // v ∈ c} :=
    (Fintype.equivFinOfCardEq heq_card).symm
  let toFun : ↥(closedSimplex H c) → ↥(stdSimplex ℝ (Fin (k + 2))) := fun x =>
    ⟨fun j => x.1.1 (equiv j).1, by
      constructor
      · intro j; exact x.1.2.1.1 (equiv j).1
      · have h1 : (∑ j : Fin (k + 2), x.1.1 (equiv j).1) = ∑ v ∈ c, x.1.1 v := by
          rw [Equiv.sum_comp equiv (fun v : {v : W // v ∈ c} => x.1.1 v.1)]
          exact Finset.sum_coe_sort c (fun v => x.1.1 v)
        rw [h1]
        have h2 : ∑ v ∈ c, x.1.1 v = ∑ v : W, x.1.1 v :=
          Finset.sum_subset (Finset.subset_univ c) (fun v _ hv => x.2 v hv)
        rw [h2]
        exact x.1.2.1.2⟩
  let invFun_raw (y : Fin (k + 2) → ℝ) (v : W) : ℝ :=
    if hv : v ∈ c then y (equiv.symm ⟨v, hv⟩) else 0
  let invFun : ↥(stdSimplex ℝ (Fin (k + 2))) → ↥(closedSimplex H c) := fun y =>
    ⟨⟨invFun_raw y.1, by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v w hvw hv hw => ?_⟩
      · by_cases hv : v ∈ c
        · simp [invFun_raw, hv, y.2.1]
        · simp [invFun_raw, hv]
      · have h1 : ∑ v : W, invFun_raw y.1 v = ∑ v ∈ c, invFun_raw y.1 v := by
          symm
          exact Finset.sum_subset (Finset.subset_univ c) (fun v _ hv => by simp [invFun_raw, hv])
        rw [h1, ← Finset.sum_coe_sort c (fun v => invFun_raw y.1 v)]
        have h2 : (∑ v : {v : W // v ∈ c}, invFun_raw y.1 v.1) =
            ∑ v : {v : W // v ∈ c}, y.1 (equiv.symm v) := by
          refine Finset.sum_congr rfl (fun v _ => by simp [invFun_raw, v.2])
        rw [h2, Equiv.sum_comp equiv.symm y.1]
        exact y.2.2
      · have hvc : v ∈ c := by
          by_contra hnot; simp [invFun_raw, hnot] at hv
        have hwc : w ∈ c := by
          by_contra hnot; simp [invFun_raw, hnot] at hw
        exact hcliq hvc hwc hvw⟩,
      fun v hv => by simp [invFun_raw, hv]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext; apply Subtype.ext; ext v
    by_cases hv : v ∈ c
    · simp only [invFun, toFun, invFun_raw, dif_pos hv, Equiv.apply_symm_apply]
    · simp only [invFun, toFun, invFun_raw, dif_neg hv]
      exact (x.2 v hv).symm
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply Subtype.ext; ext j
    simp only [toFun, invFun, invFun_raw, dif_pos (equiv j).2, Subtype.coe_eta,
      Equiv.symm_apply_apply]
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((continuous_apply (equiv j).1).comp continuous_subtype_val).comp continuous_subtype_val
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => ?_) _) _
    by_cases hv : v ∈ c
    · simp only [invFun_raw, dif_pos hv]
      exact (continuous_apply (equiv.symm ⟨v, hv⟩)).comp continuous_subtype_val
    · simp only [invFun_raw, dif_neg hv]
      exact continuous_const
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
            continuous_toFun := hcont_to, continuous_invFun := hcont_inv }, ?_⟩
  intro x
  rw [closedSimplex_inter_skel_iff H hcard x.1 x.2]
  constructor
  · rintro ⟨v, hvc, hv0⟩
    refine ⟨equiv.symm ⟨v, hvc⟩, ?_⟩
    change x.1.1 (equiv (equiv.symm ⟨v, hvc⟩)).1 = 0
    simpa using hv0
  · rintro ⟨j, hj⟩
    exact ⟨(equiv j).1, (equiv j).2, hj⟩

/-- Extending a partial contraction across one (k+1)-simplex. -/
private lemma extend_simplex {W : Type} [Fintype W] (H : SimpleGraph W)
    (hpi : ∀ n : ℕ, 1 ≤ n → ∀ x : ↥(cliqueRealization H),
      Subsingleton (HomotopyGroup.Pi n ↥(cliqueRealization H) x))
    (x₀ : ↥(cliqueRealization H))
    {k : ℕ} (Fk : I × ↥(skel H k) → ↥(cliqueRealization H))
    (hFk_cont : Continuous Fk)
    (hFk_zero : ∀ x : ↥(skel H k), Fk (0, x) = x.1)
    (hFk_one : ∀ x : ↥(skel H k), Fk (1, x) = x₀)
    {c : Finset W} (hcliq : H.IsClique (c : Set W)) (hcard : c.card = k + 2) :
    ∃ Fc : I × ↥(closedSimplex H c) → ↥(cliqueRealization H),
      Continuous Fc ∧
      (∀ x : ↥(closedSimplex H c), Fc (0, x) = x.1) ∧
      (∀ x : ↥(closedSimplex H c), Fc (1, x) = x₀) ∧
      (∀ (t : I) (x : ↥(closedSimplex H c)) (hx : x.1 ∈ skel H k),
        Fc (t, x) = Fk (t, ⟨x.1, hx⟩)) := by
  classical
  obtain ⟨e₁, he₁⟩ := cubeEquivStdSimplex_aux k
  obtain ⟨e₂, he₂⟩ := closedSimplex_homeo_stdSimplex H hcliq hcard
  let e : (Fin (k + 1) → I) ≃ₜ ↥(closedSimplex H c) := e₁.trans e₂.symm
  have he_bd : ∀ u : Fin (k + 1) → I, u ∈ Cube.boundary (Fin (k + 1)) ↔ (e u).1 ∈ skel H k := by
    intro u
    rw [he₁ u, he₂ (e u)]
    simp only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  let g : ↥(cylBd k) → ↥(cliqueRealization H) := fun z =>
    if h0 : z.1.1 = 0 then (e z.1.2).1
    else if h1 : z.1.1 = 1 then x₀
    else
      have hu : z.1.2 ∈ Cube.boundary (Fin (k + 1)) := by
        rcases z.2 with (ht0 | ht1) | hu
        · exact absurd ht0 h0
        · exact absurd ht1 h1
        · exact hu
      Fk (z.1.1, ⟨(e z.1.2).1, (he_bd z.1.2).mp hu⟩)
  have hg_zero : ∀ (z : ↥(cylBd k)), z.1.1 = 0 → g z = (e z.1.2).1 := by
    intro z h0; simp [g, h0]
  have hg_one : ∀ (z : ↥(cylBd k)), z.1.1 = 1 → g z = x₀ := by
    intro z h1
    have h0 : z.1.1 ≠ 0 := by
      intro h0
      have : (0 : ℝ) = 1 := congrArg Subtype.val (h0.symm.trans h1)
      norm_num at this
    simp [g, h0, h1]
  have hg_bd : ∀ (z : ↥(cylBd k)) (hu : z.1.2 ∈ Cube.boundary (Fin (k + 1))),
      g z = Fk (z.1.1, ⟨(e z.1.2).1, (he_bd z.1.2).mp hu⟩) := by
    intro z hu
    by_cases h0 : z.1.1 = 0
    · rw [hg_zero z h0, h0, hFk_zero]
    · by_cases h1 : z.1.1 = 1
      · rw [hg_one z h1, h1, hFk_one]
      · simp [g, h0, h1]
  have hg_cont : Continuous g := by
    let B₀ : Set ↥(cylBd k) := {z | z.1.1 = 0}
    let B₁ : Set ↥(cylBd k) := {z | z.1.1 = 1}
    let B₂ : Set ↥(cylBd k) := {z | z.1.2 ∈ Cube.boundary (Fin (k + 1))}
    have hB₀ : IsClosed B₀ :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have hB₁ : IsClosed B₁ :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have hB₂ : IsClosed B₂ :=
      isClosed_cube_boundary.preimage (continuous_snd.comp continuous_subtype_val)
    have hcov : (B₀ ∪ B₁) ∪ B₂ = univ := by
      ext z
      simp only [B₀, B₁, B₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact z.2
    refine continuous_of_isClosed_cover (hB₀.union hB₁) hB₂ hcov ?_ ?_
    · refine (continuousOn_union_iff_of_isClosed hB₀ hB₁).mpr ⟨?_, ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        have heq : B₀.domRestrict g = fun z : ↥B₀ => (e z.1.1.2).1 := by
          funext z; exact hg_zero z.1 z.2
        rw [heq]
        exact continuous_subtype_val.comp (e.continuous.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
      · rw [continuousOn_iff_continuous_domRestrict]
        have heq : B₁.domRestrict g = fun _ : ↥B₁ => x₀ := by
          funext z; exact hg_one z.1 z.2
        rw [heq]
        exact continuous_const
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : B₂.domRestrict g = fun z : ↥B₂ =>
          Fk (z.1.1.1, ⟨(e z.1.1.2).1, (he_bd z.1.1.2).mp z.2⟩) := by
        funext z; exact hg_bd z.1 z.2
      rw [heq]
      refine hFk_cont.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp (e.continuous.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _))
  obtain ⟨G, hG_cont, hG_bd⟩ := cyl_extend k (hpi (k + 1) (by omega)) g hg_cont
  let Fc : I × ↥(closedSimplex H c) → ↥(cliqueRealization H) :=
    fun p => G (p.1, e.symm p.2)
  refine ⟨Fc, hG_cont.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)),
    ?_, ?_, ?_⟩
  · intro x
    have hmem : ((0 : I), e.symm x) ∈ cylBd k := Or.inl (Or.inl rfl)
    change G (0, e.symm x) = x.1
    rw [hG_bd ⟨(0, e.symm x), hmem⟩, hg_zero _ rfl]
    simp
  · intro x
    have hmem : ((1 : I), e.symm x) ∈ cylBd k := Or.inl (Or.inr rfl)
    change G (1, e.symm x) = x₀
    rw [hG_bd ⟨(1, e.symm x), hmem⟩, hg_one _ rfl]
  · intro t x hx
    have hu : e.symm x ∈ Cube.boundary (Fin (k + 1)) := by
      rw [he_bd]
      simpa using hx
    have hmem : (t, e.symm x) ∈ cylBd k := Or.inr hu
    change G (t, e.symm x) = Fk (t, ⟨x.1, hx⟩)
    rw [hG_bd ⟨(t, e.symm x), hmem⟩, hg_bd _ hu]
    simp

/-- Skeleton contraction induction. -/
private lemma contract_skel {W : Type} [Fintype W] (H : SimpleGraph W)
    (hpc : PathConnectedSpace ↥(cliqueRealization H))
    (hpi : ∀ n : ℕ, 1 ≤ n → ∀ x : ↥(cliqueRealization H),
      Subsingleton (HomotopyGroup.Pi n ↥(cliqueRealization H) x))
    (x₀ : ↥(cliqueRealization H)) :
    ∀ k : ℕ, ∃ Fk : I × ↥(skel H k) → ↥(cliqueRealization H),
      Continuous Fk ∧
      (∀ x : ↥(skel H k), Fk (0, x) = x.1) ∧
      (∀ x : ↥(skel H k), Fk (1, x) = x₀) := by
  classical
  intro k
  induction k with
  | zero =>
    -- Every point in skel H 0 is supported on a single vertex v : W
    have hv_unique : ∀ x : ↥(skel H 0), ∃! v : W, x.1.1 v = 1 := by
      intro x
      let supp : Finset W := Finset.univ.filter fun v : W => 0 < x.1.1 v
      have hcard : supp.card ≤ 1 := x.2
      have hne : supp.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∀ v : W, x.1.1 v = 0 := fun v => by
          have hnot : ¬ (0 < x.1.1 v) := fun hp => by
            have hvmem : v ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩
            rw [hempty] at hvmem; exact Finset.notMem_empty v hvmem
          exact le_antisymm (not_lt.mp hnot) (x.1.2.1.1 v)
        have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset W)) (fun v _ => hzero v)
        linarith [x.1.2.1.2]
      obtain ⟨v, hv_mem⟩ := hne
      have hother : ∀ w : W, w ≠ v → x.1.1 w = 0 := by
        intro w hw
        have hnot : ¬ (0 < x.1.1 w) := fun hp => by
          have hw_mem : w ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hp⟩
          exact hw (Finset.card_le_one.mp hcard w hw_mem v hv_mem)
        exact le_antisymm (not_lt.mp hnot) (x.1.2.1.1 w)
      have hv1 : x.1.1 v = 1 := by
        have hsum : ∑ w : W, x.1.1 w = x.1.1 v :=
          Finset.sum_eq_single v (fun w _ hne => hother w hne) (fun h => absurd (Finset.mem_univ v) h)
        linarith [x.1.2.1.2]
      refine ⟨v, hv1, fun w hw => ?_⟩
      by_contra hne'
      linarith [hother w hne']
    let F₀ : I × ↥(skel H 0) → ↥(cliqueRealization H) := fun p =>
      (hpc.somePath p.2.1 x₀) p.1
    refine ⟨F₀, ?_, fun x => (hpc.somePath x.1 x₀).source, fun x => (hpc.somePath x.1 x₀).target⟩
    -- skel H 0 is finite, hence discrete; cover I x skel H 0 by closed sets I x {x}
    let S : W → Set (I × ↥(skel H 0)) := fun v => {p | p.2.1.1 v = 1}
    have hclosed : ∀ v ∈ (Finset.univ : Finset W), IsClosed (S v) := fun v _ =>
      isClosed_eq ((continuous_apply v).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))) continuous_const
    have hcov : (⋃ v ∈ (Finset.univ : Finset W), S v) = univ := by
      ext p
      simp only [S, mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨v, hv, _⟩ := hv_unique p.2
      exact ⟨v, hv⟩
    refine continuous_of_finset_isClosed_cover Finset.univ S hclosed hcov ?_
    intro v _
    rw [continuousOn_iff_continuous_domRestrict]
    by_cases hne : (S v).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hconst_x : ∀ p : ↥(S v), p.1.2 = p₀.2 := by
        intro p
        apply Subtype.ext; apply Subtype.ext; ext w
        by_cases hw : w = v
        · subst hw; exact p.2.trans hp₀.symm
        · have hother : ∀ y : ↥(skel H 0), y.1.1 v = 1 → y.1.1 w = 0 := by
            intro y hy
            have hge : 0 ≤ ∑ u ∈ Finset.univ.erase v, y.1.1 u :=
              Finset.sum_nonneg (fun u _ => y.1.2.1.1 u)
            have hsum : y.1.1 v + ∑ u ∈ Finset.univ.erase v, y.1.1 u = 1 := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]; exact y.1.2.1.2
            have hsum0 : ∑ u ∈ Finset.univ.erase v, y.1.1 u = 0 := by linarith
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => y.1.2.1.1 u)).mp hsum0 w
              (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
          exact (hother p.1.2 p.2).trans (hother p₀.2 hp₀).symm
      have heq : (S v).domRestrict F₀ = fun p : ↥(S v) => (hpc.somePath p₀.2.1 x₀) p.1.1 := by
        funext p
        change (hpc.somePath p.1.2.1 x₀) p.1.1 = (hpc.somePath p₀.2.1 x₀) p.1.1
        rw [hconst_x p]
      rw [heq]
      exact (hpc.somePath p₀.2.1 x₀).continuous.comp (continuous_fst.comp continuous_subtype_val)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have : IsEmpty ↥(S v) := by rw [hne]; infer_instance
      exact continuous_of_discreteTopology
  | succ k ih =>
    obtain ⟨Fk, hFk_cont, hFk_zero, hFk_one⟩ := ih
    -- Choose an extension Fc for each (k+1)-clique c
    have hext : ∀ c : Finset W, c ∈ cliquesEq H (k + 1) →
        ∃ Fc : I × ↥(closedSimplex H c) → ↥(cliqueRealization H),
          Continuous Fc ∧
          (∀ x : ↥(closedSimplex H c), Fc (0, x) = x.1) ∧
          (∀ x : ↥(closedSimplex H c), Fc (1, x) = x₀) ∧
          (∀ (t : I) (x : ↥(closedSimplex H c)) (hx : x.1 ∈ skel H k),
            Fc (t, x) = Fk (t, ⟨x.1, hx⟩)) := by
      intro c hc
      rw [cliquesEq, Finset.mem_filter] at hc
      exact extend_simplex H hpi x₀ Fk hFk_cont hFk_zero hFk_one hc.2.2.1 hc.2.2.2
    choose Fc hFc_cont hFc_zero hFc_one hFc_agree using hext
    -- Define F_{k+1} on I x skel H (k+1)
    let Fnext : I × ↥(skel H (k + 1)) → ↥(cliqueRealization H) := fun p =>
      if hsk : p.2.1 ∈ skel H k then
        Fk (p.1, ⟨p.2.1, hsk⟩)
      else
        have hex : ∃ c ∈ cliquesEq H (k + 1), p.2.1 ∈ closedSimplex H c := by
          have hp := (Set.ext_iff.mp (skel_succ_eq H k) p.2.1).mp p.2.2
          rcases hp with h | h
          · exact absurd h hsk
          · simpa using h
        Fc hex.choose hex.choose_spec.1 (p.1, ⟨p.2.1, hex.choose_spec.2⟩)
    have hFnext_skel : ∀ (p : I × ↥(skel H (k + 1))) (hsk : p.2.1 ∈ skel H k),
        Fnext p = Fk (p.1, ⟨p.2.1, hsk⟩) := by
      intro p hsk; simp [Fnext, hsk]
    have hFnext_simp : ∀ (c : Finset W) (hc : c ∈ cliquesEq H (k + 1))
        (p : I × ↥(skel H (k + 1))) (hp : p.2.1 ∈ closedSimplex H c),
        Fnext p = Fc c hc (p.1, ⟨p.2.1, hp⟩) := by
      intro c hc p hp
      by_cases hsk : p.2.1 ∈ skel H k
      · rw [hFnext_skel p hsk]
        exact (hFc_agree c hc p.1 ⟨p.2.1, hp⟩ hsk).symm
      · simp only [Fnext, dif_neg hsk]
        have hex : ∃ d ∈ cliquesEq H (k + 1), p.2.1 ∈ closedSimplex H d := ⟨c, hc, hp⟩
        set d := hex.choose
        have hd : d ∈ cliquesEq H (k + 1) := hex.choose_spec.1
        have hpd : p.2.1 ∈ closedSimplex H d := hex.choose_spec.2
        have hd_eq : d = c := by
          by_contra hne
          rw [cliquesEq, Finset.mem_filter] at hc hd
          have := closedSimplex_inter_closedSimplex_subset_skel H hd.2.2.2 hc.2.2.2 hne
            ⟨hpd, hp⟩
          exact hsk this
        subst hd_eq
        rfl
    refine ⟨Fnext, ?_, ?_, ?_⟩
    · -- Continuity via finite closed cover of I x skel H (k+1)
      let T₀ : Set (I × ↥(skel H (k + 1))) := {p | p.2.1 ∈ skel H k}
      let T₁ : Set (I × ↥(skel H (k + 1))) :=
        ⋃ c ∈ cliquesEq H (k + 1), {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H c}
      have hT₀ : IsClosed T₀ :=
        (isClosed_skel H k).preimage (continuous_subtype_val.comp continuous_snd)
      have hT₁ : IsClosed T₁ :=
        (cliquesEq H (k + 1)).finite_toSet.isClosed_biUnion (fun c _ =>
          (isClosed_closedSimplex H c).preimage (continuous_subtype_val.comp continuous_snd))
      have hcov : T₀ ∪ T₁ = univ := by
        ext p
        simp only [T₀, T₁, mem_union, mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
        have hp := (Set.ext_iff.mp (skel_succ_eq H k) p.2.1).mp p.2.2
        simpa using hp
      refine continuous_of_isClosed_cover hT₀ hT₁ hcov ?_ ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        have heq : T₀.domRestrict Fnext = fun p : ↥T₀ => Fk (p.1.1, ⟨p.1.2.1, p.2⟩) := by
          funext p; exact hFnext_skel p.1 p.2
        rw [heq]
        exact hFk_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)) _))
      · -- Cover T₁ by finitely many closed sets
        have hstep : ∀ (t : Finset (Finset W)), t ⊆ cliquesEq H (k + 1) →
            ContinuousOn Fnext (⋃ c ∈ t, {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H c}) := by
          intro t
          induction t using Finset.induction with
          | empty => intro _; simp
          | @insert c t hct ih =>
            intro hsub
            have hU : (⋃ d ∈ insert c t, {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H d}) =
                {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H c} ∪
                (⋃ d ∈ t, {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H d}) := by
              ext p; simp
            rw [hU]
            have hcl₁ : IsClosed {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H c} :=
              (isClosed_closedSimplex H c).preimage (continuous_subtype_val.comp continuous_snd)
            have hcl₂ : IsClosed (⋃ d ∈ t, {p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H d}) :=
              t.finite_toSet.isClosed_biUnion (fun d _ =>
                (isClosed_closedSimplex H d).preimage (continuous_subtype_val.comp continuous_snd))
            refine (continuousOn_union_iff_of_isClosed hcl₁ hcl₂).mpr ⟨?_,
              ih (Finset.Subset.trans (Finset.subset_insert c t) hsub)⟩
            rw [continuousOn_iff_continuous_domRestrict]
            have hc : c ∈ cliquesEq H (k + 1) := hsub (Finset.mem_insert_self c t)
            have heq : ({p : I × ↥(skel H (k + 1)) | p.2.1 ∈ closedSimplex H c}).domRestrict Fnext =
                fun p => Fc c hc (p.1.1, ⟨p.1.2.1, p.2⟩) := by
              funext p; exact hFnext_simp c hc p.1 p.2
            rw [heq]
            exact (hFc_cont c hc).comp ((continuous_fst.comp continuous_subtype_val).prodMk
              (Continuous.subtype_mk (continuous_subtype_val.comp
                (continuous_snd.comp continuous_subtype_val)) _))
        exact hstep (cliquesEq H (k + 1)) Finset.Subset.rfl
    · intro x
      by_cases hsk : x.1 ∈ skel H k
      · rw [hFnext_skel (0, x) hsk, hFk_zero]
      · have hp := (Set.ext_iff.mp (skel_succ_eq H k) x.1).mp x.2
        rcases hp with h | h
        · exact absurd h hsk
        · simp only [mem_iUnion] at h
          obtain ⟨c, hc, hxc⟩ := h
          rw [hFnext_simp c hc (0, x) hxc, hFc_zero]
    · intro x
      by_cases hsk : x.1 ∈ skel H k
      · rw [hFnext_skel (1, x) hsk, hFk_one]
      · have hp := (Set.ext_iff.mp (skel_succ_eq H k) x.1).mp x.2
        rcases hp with h | h
        · exact absurd h hsk
        · simp only [mem_iUnion] at h
          obtain ⟨c, hc, hxc⟩ := h
          rw [hFnext_simp c hc (1, x) hxc, hFc_one]

end OMA.P_mo_361723_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_361723_R1_H3_R1.H2 := by
  intro W _ H hpc hpi
  obtain ⟨x₀⟩ := hpc.nonempty
  obtain ⟨F, hF_cont, hF_zero, hF_one⟩ :=
    OMA.P_mo_361723_R1_H3_R1_H2.contract_skel H hpc hpi x₀ (Fintype.card W)
  have hall : ∀ x : ↥(cliqueRealization H), x ∈ OMA.P_mo_361723_R1_H3_R1_H2.skel H (Fintype.card W) := by
    intro x
    exact le_trans (Finset.card_le_univ _) (Nat.le_succ _)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x₀, ⟨{
    toFun := fun p => F (p.1, ⟨p.2, hall p.2⟩)
    continuous_toFun := hF_cont.comp (continuous_fst.prodMk
      (Continuous.subtype_mk continuous_snd _))
    map_zero_left := fun x => hF_zero ⟨x, hall x⟩
    map_one_left := fun x => hF_one ⟨x, hall x⟩ }⟩⟩
