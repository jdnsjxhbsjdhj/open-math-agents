import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy
open scoped Topology unitInterval Classical

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

noncomputable section

def LocallyTrivial {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) : Prop :=
  ∀ b : B, ∃ (V : Set B) (_ : IsOpen V) (_ : b ∈ V) (Z : Type) (_ : TopologicalSpace Z)
    (e : {e : E // p e ∈ V} ≃ₜ V × Z), ∀ x, (e x).1.val = p x.val

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.sup' hs (fun i => f i a)) := by
  refine Finset.Nonempty.cons_induction ?_ ?_ hs hf
  · intro i hf
    simpa only [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  · intro i s hi hs ih hf
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have h2 : Continuous (fun a => s.sup' hs (fun j => f j a)) :=
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a => (Finset.cons i s hi).sup' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => max (f i a) (s.sup' hs (fun j => f j a)) :=
      funext fun a => Finset.sup'_cons (H := hs) (f := fun j => f j a)
    exact heq ▸ h1.max h2

/-- Retraction of `I × I^Fin n` onto `({0} × I^Fin n) ∪ (I × {t | ∃ a, t a = 0 ∨ (R a ∧ t a = 1)})`. -/
private def faceMu {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n)) : ℝ :=
  if h : Nonempty (Fin n) then
    max ((2 - (p.1 : ℝ)) / 2)
      (Finset.univ.sup' Finset.univ_nonempty fun a : Fin n =>
        if R a then |2 * (p.2 a : ℝ) - 1| else (2 - (p.2 a : ℝ)) / 2)
  else
    (2 - (p.1 : ℝ)) / 2

private lemma continuous_faceMu {n : ℕ} (R : Fin n → Prop) : Continuous (faceMu R) := by
  unfold faceMu
  split_ifs with h
  · refine Continuous.max ?_ ?_
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2)
    · refine continuous_finset_sup' Finset.univ_nonempty fun a _ => ?_
      by_cases hR : R a
      · simp only [if_pos hR]
        exact (((continuous_const.mul (continuous_subtype_val.comp
          ((continuous_apply a).comp continuous_snd))).sub continuous_const).abs)
      · simp only [if_neg hR]
        exact ((continuous_const.sub (continuous_subtype_val.comp
          ((continuous_apply a).comp continuous_snd))).div_const 2)
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2)

private lemma faceMu_ge_s {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n)) :
    (2 - (p.1 : ℝ)) / 2 ≤ faceMu R p := by
  unfold faceMu
  split_ifs with h
  · exact le_max_left _ _
  · exact le_rfl

private lemma faceMu_ge_coord {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n)) (a : Fin n) :
    (if R a then |2 * (p.2 a : ℝ) - 1| else (2 - (p.2 a : ℝ)) / 2) ≤ faceMu R p := by
  unfold faceMu
  have h : Nonempty (Fin n) := ⟨a⟩
  rw [dif_pos h]
  exact le_trans (Finset.le_sup' (f := fun b : Fin n =>
    if R b then |2 * (p.2 b : ℝ) - 1| else (2 - (p.2 b : ℝ)) / 2) (Finset.mem_univ a))
    (le_max_right _ _)

private lemma faceMu_pos {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n)) :
    0 < faceMu R p := by
  have h1 : (1 : ℝ) / 2 ≤ (2 - (p.1 : ℝ)) / 2 := by linarith [p.1.2.2]
  linarith [faceMu_ge_s R p]

private lemma faceMu_le_one {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n)) :
    faceMu R p ≤ 1 := by
  unfold faceMu
  have hs : (2 - (p.1 : ℝ)) / 2 ≤ 1 := by linarith [p.1.2.1]
  split_ifs with h
  · refine max_le hs (Finset.sup'_le _ _ fun a _ => ?_)
    split_ifs
    · rw [abs_le]; constructor <;> linarith [(p.2 a).2.1, (p.2 a).2.2]
    · linarith [(p.2 a).2.1]
  · exact hs

private def faceRetract {n : ℕ} (R : Fin n → Prop) : C(I × (I^Fin n), I × (I^Fin n)) :=
  ⟨fun p =>
    (⟨2 - (2 - (p.1 : ℝ)) / faceMu R p, by
      have hpos := faceMu_pos R p
      have hge := faceMu_ge_s R p
      have hle := faceMu_le_one R p
      have h2s : 0 ≤ 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
      constructor
      · have : (2 - (p.1 : ℝ)) / faceMu R p ≤ 2 := by
          rw [div_le_iff₀ hpos]; linarith
        linarith
      · have : 2 - (p.1 : ℝ) ≤ (2 - (p.1 : ℝ)) / faceMu R p := by
          rw [le_div_iff₀ hpos]; nlinarith
        linarith [p.1.2.2]⟩,
    fun a =>
      if hR : R a then
        ⟨1 / 2 + ((p.2 a : ℝ) - 1 / 2) / faceMu R p, by
          have hpos := faceMu_pos R p
          have hge := faceMu_ge_coord R p a
          rw [if_pos hR] at hge
          have habs : |((p.2 a : ℝ) - 1 / 2) / faceMu R p| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
            have : |2 * (p.2 a : ℝ) - 1| = 2 * |(p.2 a : ℝ) - 1 / 2| := by
              rw [show (2 : ℝ) * (p.2 a : ℝ) - 1 = 2 * ((p.2 a : ℝ) - 1 / 2) by ring, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          rw [abs_le] at habs
          constructor <;> linarith⟩
      else
        ⟨2 - (2 - (p.2 a : ℝ)) / faceMu R p, by
          have hpos := faceMu_pos R p
          have hge := faceMu_ge_coord R p a
          rw [if_neg hR] at hge
          have hle := faceMu_le_one R p
          have h2t : 0 ≤ 2 - (p.2 a : ℝ) := by linarith [(p.2 a).2.2]
          constructor
          · have : (2 - (p.2 a : ℝ)) / faceMu R p ≤ 2 := by
              rw [div_le_iff₀ hpos]; linarith
            linarith
          · have : 2 - (p.2 a : ℝ) ≤ (2 - (p.2 a : ℝ)) / faceMu R p := by
              rw [le_div_iff₀ hpos]; nlinarith
            linarith [(p.2 a).2.2]⟩),
  by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_faceMu R) fun p => ne_of_gt (faceMu_pos R p))
    · refine continuous_pi fun a => ?_
      by_cases hR : R a
      · simp only [dif_pos hR]
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.add (((continuous_subtype_val.comp
          ((continuous_apply a).comp continuous_snd)).sub continuous_const).div
          (continuous_faceMu R) fun p => ne_of_gt (faceMu_pos R p))
      · simp only [dif_neg hR]
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp
          ((continuous_apply a).comp continuous_snd))).div
          (continuous_faceMu R) fun p => ne_of_gt (faceMu_pos R p))⟩

private lemma faceRetract_mem_target {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n)) :
    (faceRetract R p).1 = 0 ∨
      ∃ a : Fin n, (faceRetract R p).2 a = 0 ∨ (R a ∧ (faceRetract R p).2 a = 1) := by
  have hpos := faceMu_pos R p
  by_cases hs : faceMu R p = (2 - (p.1 : ℝ)) / 2
  · left
    apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / faceMu R p = 0
    rw [hs]
    have h2 : (2 - (p.1 : ℝ)) ≠ 0 := by linarith [p.1.2.2]
    field_simp
    ring
  · right
    have hne : Nonempty (Fin n) := by
      by_contra h
      apply hs; unfold faceMu; rw [dif_neg h]
    have hmu : faceMu R p = Finset.univ.sup' Finset.univ_nonempty (fun a : Fin n =>
        if R a then |2 * (p.2 a : ℝ) - 1| else (2 - (p.2 a : ℝ)) / 2) := by
      unfold faceMu at hs ⊢
      rw [dif_pos hne] at hs ⊢
      rcases max_choice ((2 - (p.1 : ℝ)) / 2) _ with h | h
      · exact (hs h).elim
      · exact h
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : Fin n =>
      if R a then |2 * (p.2 a : ℝ) - 1| else (2 - (p.2 a : ℝ)) / 2)
    have hmua : faceMu R p = if R a then |2 * (p.2 a : ℝ) - 1| else (2 - (p.2 a : ℝ)) / 2 :=
      hmu.trans ha
    refine ⟨a, ?_⟩
    by_cases hR : R a
    · rw [if_pos hR] at hmua
      rcases le_or_gt 0 (2 * (p.2 a : ℝ) - 1) with hsign | hsign
      · right; refine ⟨hR, Subtype.ext ?_⟩
        dsimp only [faceRetract, ContinuousMap.coe_mk]
        rw [dif_pos hR]; dsimp only
        rw [hmua, abs_of_nonneg hsign]
        have hnz : 2 * (p.2 a : ℝ) - 1 ≠ 0 := by linarith [hpos, hmua, abs_of_nonneg hsign]
        change 1 / 2 + ((p.2 a : ℝ) - 1 / 2) / (2 * (p.2 a : ℝ) - 1) = 1
        field_simp; ring
      · left; apply Subtype.ext
        dsimp only [faceRetract, ContinuousMap.coe_mk]
        rw [dif_pos hR]; dsimp only
        rw [hmua, abs_of_neg hsign]
        have hnz : 2 * (p.2 a : ℝ) - 1 ≠ 0 := by linarith
        change 1 / 2 + ((p.2 a : ℝ) - 1 / 2) / (-(2 * (p.2 a : ℝ) - 1)) = 0
        field_simp; ring
    · rw [if_neg hR] at hmua
      left; apply Subtype.ext
      dsimp only [faceRetract, ContinuousMap.coe_mk]
      rw [dif_neg hR]; dsimp only
      rw [hmua]
      have hnz : 2 - (p.2 a : ℝ) ≠ 0 := by linarith [(p.2 a).2.2]
      change 2 - (2 - (p.2 a : ℝ)) / ((2 - (p.2 a : ℝ)) / 2) = 0
      field_simp; ring

private lemma faceRetract_eq_self {n : ℕ} (R : Fin n → Prop) (p : I × (I^Fin n))
    (hp : p.1 = 0 ∨ ∃ a : Fin n, p.2 a = 0 ∨ (R a ∧ p.2 a = 1)) :
    faceRetract R p = p := by
  have hmu1 : faceMu R p = 1 := by
    apply le_antisymm (faceMu_le_one R p)
    rcases hp with h0 | ⟨a, ha0 | ⟨hR, ha1⟩⟩
    · have := faceMu_ge_s R p
      rw [h0] at this; norm_num at this; exact this
    · have := faceMu_ge_coord R p a
      rw [ha0] at this
      split_ifs at this <;> norm_num at this <;> exact this
    · have := faceMu_ge_coord R p a
      rw [if_pos hR, ha1] at this; norm_num at this; exact this
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (p.1 : ℝ)) / faceMu R p = (p.1 : ℝ)
    rw [hmu1]; ring
  · ext a
    dsimp only [faceRetract, ContinuousMap.coe_mk]
    by_cases hR : R a
    · rw [dif_pos hR]; dsimp only; rw [hmu1]; ring
    · rw [dif_neg hR]; dsimp only; rw [hmu1]; ring

/-- Rescale a subinterval `[k/M, (k+1)/M]` of `I` from `I`. -/
private def rescaleI (M : ℕ) (hM : 0 < M) (k : Fin M) (u : I) : I :=
  ⟨((k.val : ℝ) + (u : ℝ)) / (M : ℝ), by
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hk : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast k.isLt
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) (le_of_lt hMp)
    · rw [div_le_one hMp]; linarith [u.2.2]⟩

private lemma continuous_rescaleI (M : ℕ) (hM : 0 < M) (k : Fin M) :
    Continuous (rescaleI M hM k) :=
  Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const _) _

/-- Inverse rescaling from `{x : I | k/M ≤ x ≤ (k+1)/M}` to `I`. -/
private def unscaleI (M : ℕ) (hM : 0 < M) (k : Fin M) (x : I) : I :=
  ⟨max 0 (min 1 ((M : ℝ) * (x : ℝ) - (k.val : ℝ))),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma continuous_unscaleI (M : ℕ) (hM : 0 < M) (k : Fin M) :
    Continuous (unscaleI M hM k) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _

private lemma unscaleI_rescaleI (M : ℕ) (hM : 0 < M) (k : Fin M) (u : I) :
    unscaleI M hM k (rescaleI M hM k u) = u := by
  apply Subtype.ext
  have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  change max 0 (min 1 ((M : ℝ) * (((k.val : ℝ) + (u : ℝ)) / (M : ℝ)) - (k.val : ℝ))) = (u : ℝ)
  have heq : (M : ℝ) * (((k.val : ℝ) + (u : ℝ)) / (M : ℝ)) - (k.val : ℝ) = (u : ℝ) := by
    field_simp; ring
  rw [heq, min_eq_right u.2.2, max_eq_right u.2.1]

private lemma rescaleI_unscaleI (M : ℕ) (hM : 0 < M) (k : Fin M) (x : I)
    (hlo : (k.val : ℝ) / (M : ℝ) ≤ (x : ℝ))
    (hhi : (x : ℝ) ≤ ((k.val : ℝ) + 1) / (M : ℝ)) :
    rescaleI M hM k (unscaleI M hM k x) = x := by
  apply Subtype.ext
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : 0 ≤ (M : ℝ) * (x : ℝ) - (k.val : ℝ) := by
    rw [div_le_iff₀ hMp] at hlo; linarith
  have h2 : (M : ℝ) * (x : ℝ) - (k.val : ℝ) ≤ 1 := by
    rw [le_div_iff₀ hMp] at hhi; linarith
  change ((k.val : ℝ) + max 0 (min 1 ((M : ℝ) * (x : ℝ) - (k.val : ℝ)))) / (M : ℝ) = (x : ℝ)
  rw [min_eq_right h2, max_eq_right h1]
  field_simp; ring

private def subcube {n M : ℕ} (k : Fin n → Fin M) : Set (I^Fin n) :=
  {t | ∀ a : Fin n, ((k a).val : ℝ) / (M : ℝ) ≤ (t a : ℝ) ∧
    (t a : ℝ) ≤ (((k a).val : ℝ) + 1) / (M : ℝ)}

private lemma isClosed_subcube {n M : ℕ} (k : Fin n → Fin M) : IsClosed (subcube k) := by
  have : subcube k = ⋂ a : Fin n, ({t : I^Fin n | ((k a).val : ℝ) / (M : ℝ) ≤ (t a : ℝ)} ∩
      {t : I^Fin n | (t a : ℝ) ≤ (((k a).val : ℝ) + 1) / (M : ℝ)}) := by
    ext t; simp [subcube]
  rw [this]
  refine isClosed_iInter fun a => IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply a))
  · exact isClosed_le (continuous_subtype_val.comp (continuous_apply a)) continuous_const

private def cubeScore {n M : ℕ} (k : Fin n → Fin M) : ℕ :=
  ∑ a : Fin n, (k a).val

private lemma exists_subcube_mem {n M : ℕ} (hM : 0 < M) (t : I^Fin n) :
    ∃ k : Fin n → Fin M, t ∈ subcube k := by
  have hcoord : ∀ a : Fin n, ∃ j : Fin M,
      (j.val : ℝ) / (M : ℝ) ≤ (t a : ℝ) ∧ (t a : ℝ) ≤ ((j.val : ℝ) + 1) / (M : ℝ) := by
    intro a
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let m := min (M - 1) ⌊(M : ℝ) * (t a : ℝ)⌋₊
    have hm_lt : m < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)
    refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hMp]
      have h1 : (m : ℝ) ≤ (⌊(M : ℝ) * (t a : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast min_le_right (M - 1) _
      have h2 : (⌊(M : ℝ) * (t a : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) * (t a : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hMp) (t a).2.1)
      linarith
    · rw [le_div_iff₀ hMp]
      change (t a : ℝ) * (M : ℝ) ≤ (m : ℝ) + 1
      by_cases htop : M - 1 ≤ ⌊(M : ℝ) * (t a : ℝ)⌋₊
      · have hm_eq : m = M - 1 := min_eq_left htop
        have : ((m : ℝ) + 1) = (M : ℝ) := by
          rw [hm_eq]; have : M - 1 + 1 = M := Nat.sub_add_cancel hM; exact_mod_cast this
        rw [this]; nlinarith [(t a).2.2]
      · push Not at htop
        have hm_eq : m = ⌊(M : ℝ) * (t a : ℝ)⌋₊ := min_eq_right (le_of_lt htop)
        rw [hm_eq, mul_comm]
        exact le_of_lt (Nat.lt_floor_add_one _)
  choose k hk using hcoord
  exact ⟨k, hk⟩

/-- Lift one time-slice assuming every subcube `I × subcube k` lands in a trivializing open set. -/
private lemma lift_one_slice {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (n M : ℕ) (hM : 0 < M)
    (g : C(I^Fin n, E)) (h : C(I × (I^Fin n), B))
    (h0 : ∀ t, h (0, t) = p (g t))
    (hbd : ∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = p (g t))
    (htriv : ∀ k : Fin n → Fin M,
      ∃ (V : Set B) (_ : IsOpen V) (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : E // p e ∈ V} ≃ₜ V × Z),
        (∀ x, (e x).1.val = p x.val) ∧ ∀ s t, t ∈ subcube k → h (s, t) ∈ V) :
    ∃ l : C(I × (I^Fin n), E),
      (∀ t, l (0, t) = g t) ∧
      (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
      (∀ s t, p (l (s, t)) = h (s, t)) := by
  let U (m : ℕ) : Set (I × (I^Fin n)) :=
    {x | x.1 = 0 ∨ x.2 ∈ Cube.boundary (Fin n) ∨ ∃ k : Fin n → Fin M, cubeScore k < m ∧ x.2 ∈ subcube k}
  have hU_closed : ∀ m, IsClosed (U m) := by
    intro m
    have hEq : U m = ({x : I × (I^Fin n) | x.1 = 0} ∪
        {x : I × (I^Fin n) | x.2 ∈ Cube.boundary (Fin n)}) ∪
        ⋃ k : {k : Fin n → Fin M // cubeScore k < m}, (Prod.snd ⁻¹' subcube k.val) := by
      ext x; simp [U]; tauto
    rw [hEq]
    refine IsClosed.union (IsClosed.union ?_ ?_) ?_
    · exact isClosed_eq continuous_fst continuous_const
    · have hbd_closed : IsClosed (Cube.boundary (Fin n)) := by
        have : Cube.boundary (Fin n) =
            ⋃ a : Fin n, ({t : I^Fin n | t a = 0} ∪ {t : I^Fin n | t a = 1}) := by
          ext t; simp [Cube.boundary]
        rw [this]
        exact isClosed_iUnion_of_finite fun a =>
          (isClosed_eq (continuous_apply a) continuous_const).union
            (isClosed_eq (continuous_apply a) continuous_const)
      exact hbd_closed.preimage continuous_snd
    · exact isClosed_iUnion_of_finite fun k => (isClosed_subcube k.val).preimage continuous_snd
  have step : ∀ m : ℕ, ∃ l : C(U m, E),
      (∀ (x : U m), x.val.1 = 0 → l x = g x.val.2) ∧
      (∀ (x : U m), x.val.2 ∈ Cube.boundary (Fin n) → l x = g x.val.2) ∧
      (∀ (x : U m), p (l x) = h x.val) := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨fun x => g x.val.2, g.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩,
        fun _ _ => rfl, fun _ _ => rfl, fun x => ?_⟩
      rcases x.property with h1 | h2 | ⟨k, hk, _⟩
      · have hx' : x.val = (0, x.val.2) := Prod.ext h1 rfl
        rw [hx']; exact (h0 x.val.2).symm
      · exact (hbd x.val.1 x.val.2 h2).symm
      · exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      obtain ⟨lprev, hl0, hlbd, hlp⟩ := ih
      -- For each k with cubeScore k = m, construct the lift l_k on I × subcube k
      have hlift_k : ∀ k : Fin n → Fin M, cubeScore k = m →
          ∃ lk : C({x : I × (I^Fin n) // x.2 ∈ subcube k}, E),
            (∀ (x : {x : I × (I^Fin n) // x.2 ∈ subcube k}) (hx : x.val ∈ U m),
              lk x = lprev ⟨x.val, hx⟩) ∧
            (∀ x, p (lk x) = h x.val) := by
        intro k hk
        obtain ⟨V, hV, Z, hZ, e, he, hsubV⟩ := htriv k
        let R : Fin n → Prop := fun a => (k a).val + 1 = M
        let toUnit : {x : I × (I^Fin n) // x.2 ∈ subcube k} → I × (I^Fin n) :=
          fun x => (x.val.1, fun a => unscaleI M hM (k a) (x.val.2 a))
        let fromUnit : I × (I^Fin n) → I × (I^Fin n) :=
          fun y => (y.1, fun a => rescaleI M hM (k a) (y.2 a))
        have htoUnit_cont : Continuous toUnit :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_pi fun a => (continuous_unscaleI M hM (k a)).comp
              ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)))
        have hfromUnit_cont : Continuous fromUnit :=
          continuous_fst.prodMk (continuous_pi fun a =>
            (continuous_rescaleI M hM (k a)).comp ((continuous_apply a).comp continuous_snd))
        let ret : {x : I × (I^Fin n) // x.2 ∈ subcube k} → I × (I^Fin n) :=
          fun x => fromUnit (faceRetract R (toUnit x))
        have hret_cont : Continuous ret :=
          hfromUnit_cont.comp ((faceRetract R).continuous.comp htoUnit_cont)
        have hret_mem : ∀ x, ret x ∈ U m := by
          intro x
          rcases faceRetract_mem_target R (toUnit x) with h1 | ⟨a, h2 | ⟨hR, h2⟩⟩
          · exact Or.inl h1
          · by_cases hka0 : (k a).val = 0
            · refine Or.inr (Or.inl ⟨a, Or.inl ?_⟩)
              apply Subtype.ext
              change (((k a).val : ℝ) + ((faceRetract R (toUnit x)).2 a : ℝ)) / (M : ℝ) = 0
              rw [hka0, h2]; simp
            · refine Or.inr (Or.inr ⟨Function.update k a ⟨(k a).val - 1,
                lt_of_le_of_lt (Nat.sub_le _ _) (k a).isLt⟩, ?_, ?_⟩)
              · unfold cubeScore at hk ⊢
                have hlt : (k a).val - 1 < (k a).val := Nat.sub_lt (Nat.pos_of_ne_zero hka0) zero_lt_one
                have hsum : ∑ b : Fin n, (Function.update k a ⟨(k a).val - 1,
                    lt_of_le_of_lt (Nat.sub_le _ _) (k a).isLt⟩ b).val < ∑ b : Fin n, (k b).val := by
                  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
                  · by_cases hb : b = a
                    · subst hb; simp only [Function.update_self]; exact le_of_lt hlt
                    · simp [hb]
                  · simp only [Function.update_self]; exact hlt
                omega
              · intro b
                by_cases hb : b = a
                · subst hb
                  simp only [Function.update_self]
                  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
                  have hpos : 0 < (k b).val := Nat.pos_of_ne_zero hka0
                  have hcast : (((k b).val - 1 : ℕ) : ℝ) + 1 = ((k b).val : ℝ) := by
                    exact_mod_cast Nat.sub_add_cancel hpos
                  have hval : ((ret x).2 b : ℝ) = ((k b).val : ℝ) / (M : ℝ) := by
                    change (((k b).val : ℝ) + ((faceRetract R (toUnit x)).2 b : ℝ)) / (M : ℝ) = _
                    rw [h2]; simp
                  rw [hval, hcast]
                  constructor
                  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hMp)
                  · exact le_rfl
                · simp only [Function.update_of_ne hb]
                  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
                  change ((k b).val : ℝ) / (M : ℝ) ≤ (((k b).val : ℝ) + ((faceRetract R (toUnit x)).2 b : ℝ)) / (M : ℝ) ∧
                    (((k b).val : ℝ) + ((faceRetract R (toUnit x)).2 b : ℝ)) / (M : ℝ) ≤ (((k b).val : ℝ) + 1) / (M : ℝ)
                  constructor
                  · exact div_le_div_of_nonneg_right (by linarith [((faceRetract R (toUnit x)).2 b).2.1]) (le_of_lt hMp)
                  · exact div_le_div_of_nonneg_right (by linarith [((faceRetract R (toUnit x)).2 b).2.2]) (le_of_lt hMp)
          · refine Or.inr (Or.inl ⟨a, Or.inr ?_⟩)
            apply Subtype.ext
            change (((k a).val : ℝ) + ((faceRetract R (toUnit x)).2 a : ℝ)) / (M : ℝ) = 1
            rw [h2]
            have hcast : ((k a).val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hR
            have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
            change (((k a).val : ℝ) + (1 : ℝ)) / (M : ℝ) = 1
            rw [hcast, div_self hMp]
        have hret_sub : ∀ x, (ret x).2 ∈ subcube k := by
          intro x b
          have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          change ((k b).val : ℝ) / (M : ℝ) ≤ (((k b).val : ℝ) + ((faceRetract R (toUnit x)).2 b : ℝ)) / (M : ℝ) ∧
            (((k b).val : ℝ) + ((faceRetract R (toUnit x)).2 b : ℝ)) / (M : ℝ) ≤ (((k b).val : ℝ) + 1) / (M : ℝ)
          constructor
          · exact div_le_div_of_nonneg_right (by linarith [((faceRetract R (toUnit x)).2 b).2.1]) (le_of_lt hMp)
          · exact div_le_div_of_nonneg_right (by linarith [((faceRetract R (toUnit x)).2 b).2.2]) (le_of_lt hMp)
        have hret_fix : ∀ (x : {x : I × (I^Fin n) // x.2 ∈ subcube k}), x.val ∈ U m → ret x = x.val := by
          intro x hx
          have hto : (toUnit x).1 = 0 ∨ ∃ a : Fin n, (toUnit x).2 a = 0 ∨ (R a ∧ (toUnit x).2 a = 1) := by
            have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
            rcases hx with hx0 | ⟨a, ha0 | ha1⟩ | ⟨k', hk', hxk'⟩
            · exact Or.inl hx0
            · right; refine ⟨a, Or.inl ?_⟩
              have hlo := (x.property a).1
              rw [ha0] at hlo
              have hlo0 : ((k a).val : ℝ) / (M : ℝ) ≤ 0 := hlo
              have hka0 : (k a).val = 0 := by
                have : ((k a).val : ℝ) ≤ 0 := by
                  have := (div_le_iff₀ hMp).mp hlo0; linarith
                exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
              apply Subtype.ext
              change max 0 (min 1 ((M : ℝ) * (x.val.2 a : ℝ) - ((k a).val : ℝ))) = 0
              rw [ha0, hka0]; norm_num
            · right; refine ⟨a, Or.inr ⟨?_, ?_⟩⟩
              · have hhi := (x.property a).2
                rw [ha1] at hhi
                have hhi1 : (1 : ℝ) ≤ (((k a).val : ℝ) + 1) / (M : ℝ) := hhi
                have hge : (M : ℝ) ≤ ((k a).val : ℝ) + 1 := by
                  have := (le_div_iff₀ hMp).mp hhi1; linarith
                have hgeN : M ≤ (k a).val + 1 := by exact_mod_cast hge
                exact le_antisymm (k a).isLt hgeN
              · have hhi := (x.property a).2
                rw [ha1] at hhi
                have hhi1 : (1 : ℝ) ≤ (((k a).val : ℝ) + 1) / (M : ℝ) := hhi
                have hge : (M : ℝ) ≤ ((k a).val : ℝ) + 1 := by
                  have := (le_div_iff₀ hMp).mp hhi1; linarith
                have hle : ((k a).val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (k a).isLt
                apply Subtype.ext
                change max 0 (min 1 ((M : ℝ) * (x.val.2 a : ℝ) - ((k a).val : ℝ))) = 1
                rw [ha1]; change max 0 (min 1 ((M : ℝ) * 1 - ((k a).val : ℝ))) = 1
                have : (M : ℝ) * 1 - ((k a).val : ℝ) = 1 := by linarith
                rw [this]; norm_num
            · -- cubeScore k' < m = cubeScore k, so ∃ a, k' a < k a
              have hex : ∃ a : Fin n, (k' a).val < (k a).val := by
                by_contra hall; push_neg at hall
                have : cubeScore k ≤ cubeScore k' := Finset.sum_le_sum fun a _ => hall a
                omega
              obtain ⟨a, ha⟩ := hex
              right; refine ⟨a, Or.inl ?_⟩
              have hhi' := (hxk' a).2
              have hlo := (x.property a).1
              have hleN : ((k' a).val : ℝ) + 1 ≤ ((k a).val : ℝ) := by exact_mod_cast ha
              have heq : (x.val.2 a : ℝ) = ((k a).val : ℝ) / (M : ℝ) :=
                le_antisymm (le_trans hhi' (div_le_div_of_nonneg_right hleN (le_of_lt hMp))) hlo
              apply Subtype.ext
              change max 0 (min 1 ((M : ℝ) * (x.val.2 a : ℝ) - ((k a).val : ℝ))) = 0
              rw [heq]
              have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMp
              have : (M : ℝ) * (((k a).val : ℝ) / (M : ℝ)) - ((k a).val : ℝ) = 0 := by
                field_simp; ring
              rw [this]; norm_num
          change fromUnit (faceRetract R (toUnit x)) = x.val
          rw [faceRetract_eq_self R (toUnit x) hto]
          apply Prod.ext
          · rfl
          · ext a
            exact congrArg Subtype.val (rescaleI_unscaleI M hM (k a) (x.val.2 a) (x.property a).1 (x.property a).2)
        -- Now build lk using e!
        let fibCoord : {x : I × (I^Fin n) // x.2 ∈ subcube k} → Z :=
          fun x => (e ⟨lprev ⟨ret x, hret_mem x⟩, by
            rw [hlp ⟨ret x, hret_mem x⟩]
            exact hsubV (ret x).1 (ret x).2 (hret_sub x)⟩).2
        have hfib_cont : Continuous fibCoord :=
          continuous_snd.comp (e.continuous.comp (Continuous.subtype_mk
            (lprev.continuous.comp (Continuous.subtype_mk hret_cont hret_mem)) _))
        let lk : C({x : I × (I^Fin n) // x.2 ∈ subcube k}, E) :=
          ⟨fun x => (e.symm (⟨h x.val, hsubV x.val.1 x.val.2 x.property⟩, fibCoord x)).val,
            continuous_subtype_val.comp (e.symm.continuous.comp
              ((Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _).prodMk hfib_cont))⟩
        refine ⟨lk, ?_, ?_⟩
        · intro x hx
          have hfx : ret x = x.val := hret_fix x hx
          have hpair : (⟨h x.val, hsubV x.val.1 x.val.2 x.property⟩, fibCoord x) =
              e ⟨lprev ⟨x.val, hx⟩, by rw [hlp]; exact hsubV x.val.1 x.val.2 x.property⟩ := by
            apply Prod.ext
            · apply Subtype.ext
              exact ((he _).trans (hlp ⟨x.val, hx⟩)).symm
            · dsimp [fibCoord]
              congr 2; apply Subtype.ext
              exact congrArg lprev (Subtype.ext hfx)
          change (e.symm (⟨h x.val, hsubV x.val.1 x.val.2 x.property⟩, fibCoord x)).val = _
          rw [hpair, e.symm_apply_apply]
        · intro x
          have := he (e.symm (⟨h x.val, hsubV x.val.1 x.val.2 x.property⟩, fibCoord x))
          rw [e.apply_symm_apply] at this
          exact this.symm
      -- Choose lk for every k with cubeScore k = m, and glue on U (m + 1)
      choose lk hlk_agree hlk_p using hlift_k
      -- Define lnext on U (m + 1)
      have hUm_sub : U m ⊆ U (m + 1) := by
        intro x hx
        rcases hx with h1 | h2 | ⟨k, hk, hxk⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨k, Nat.lt_succ_of_lt hk, hxk⟩)
      -- Compatibility between two k1, k2 of score m:
      have hcompat : ∀ (k₁ k₂ : Fin n → Fin M) (hk₁ : cubeScore k₁ = m) (hk₂ : cubeScore k₂ = m)
          (x : I × (I^Fin n)) (hx₁ : x.2 ∈ subcube k₁) (hx₂ : x.2 ∈ subcube k₂),
          lk k₁ hk₁ ⟨x, hx₁⟩ = lk k₂ hk₂ ⟨x, hx₂⟩ := by
        intro k₁ k₂ hk₁ hk₂ x hx₁ hx₂
        by_cases heq : k₁ = k₂
        · subst heq; rfl
        · have hne : ∃ a : Fin n, (k₁ a).val ≠ (k₂ a).val := by
            by_contra hall; push_neg at hall
            exact heq (funext fun a => Fin.ext (hall a))
          have hgt : ∃ a : Fin n, (k₂ a).val < (k₁ a).val := by
            by_contra hall; push_neg at hall
            obtain ⟨a, ha⟩ := hne
            have hlt : (k₁ a).val < (k₂ a).val := lt_of_le_of_ne (hall a) ha
            have : cubeScore k₁ < cubeScore k₂ :=
              Finset.sum_lt_sum (fun b _ => hall b) ⟨a, Finset.mem_univ a, hlt⟩
            omega
          obtain ⟨a, ha⟩ := hgt
          -- Then x ∈ U m via k₁ with coordinate a decremented!
          have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          have hpos : 0 < (k₁ a).val := lt_of_le_of_lt (Nat.zero_le _) ha
          have hleN : ((k₂ a).val : ℝ) + 1 ≤ ((k₁ a).val : ℝ) := by exact_mod_cast ha
          have hxa : (x.2 a : ℝ) = ((k₁ a).val : ℝ) / (M : ℝ) :=
            le_antisymm (le_trans (hx₂ a).2 (div_le_div_of_nonneg_right hleN (le_of_lt hMp))) (hx₁ a).1
          have hxUm : x ∈ U m := by
            refine Or.inr (Or.inr ⟨Function.update k₁ a ⟨(k₁ a).val - 1,
              lt_of_le_of_lt (Nat.sub_le _ _) (k₁ a).isLt⟩, ?_, ?_⟩)
            · unfold cubeScore at hk₁ ⊢
              have hlt : (k₁ a).val - 1 < (k₁ a).val := Nat.sub_lt hpos zero_lt_one
              have : ∑ b : Fin n, (Function.update k₁ a ⟨(k₁ a).val - 1,
                  lt_of_le_of_lt (Nat.sub_le _ _) (k₁ a).isLt⟩ b).val < ∑ b : Fin n, (k₁ b).val := by
                refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
                · by_cases hb : b = a
                  · subst hb; simp only [Function.update_self]; exact le_of_lt hlt
                  · simp [hb]
                · simp only [Function.update_self]; exact hlt
              omega
            · intro b
              by_cases hb : b = a
              · subst hb; simp only [Function.update_self]
                have hcast : (((k₁ b).val - 1 : ℕ) : ℝ) + 1 = ((k₁ b).val : ℝ) := by
                  exact_mod_cast Nat.sub_add_cancel hpos
                rw [hxa, hcast]
                exact ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hMp), le_rfl⟩
              · simp only [Function.update_of_ne hb]; exact hx₁ b
          rw [hlk_agree k₁ hk₁ ⟨x, hx₁⟩ hxUm, hlk_agree k₂ hk₂ ⟨x, hx₂⟩ hxUm]
      let fnext : U (m + 1) → E := fun x =>
        if hx : x.val ∈ U m then lprev ⟨x.val, hx⟩
        else
          have hex : ∃ k : Fin n → Fin M, cubeScore k = m ∧ x.val.2 ∈ subcube k := by
            rcases x.property with h1 | h2 | ⟨k, hk, hxk⟩
            · exact absurd (Or.inl h1) hx
            · exact absurd (Or.inr (Or.inl h2)) hx
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
              · exact absurd (Or.inr (Or.inr ⟨k, hlt, hxk⟩)) hx
              · exact ⟨k, heq, hxk⟩
          lk hex.choose hex.choose_spec.1 ⟨x.val, hex.choose_spec.2⟩
      have hfnext_Um : ∀ (x : U (m + 1)) (hx : x.val ∈ U m), fnext x = lprev ⟨x.val, hx⟩ := by
        intro x hx; dsimp [fnext]; rw [dif_pos hx]
      have hfnext_k : ∀ (k : Fin n → Fin M) (hk : cubeScore k = m) (x : U (m + 1))
          (hxk : x.val.2 ∈ subcube k), fnext x = lk k hk ⟨x.val, hxk⟩ := by
        intro k hk x hxk
        dsimp [fnext]
        split_ifs with hx
        · exact (hlk_agree k hk ⟨x.val, hxk⟩ hx).symm
        · exact hcompat _ k _ hk x.val _ hxk
      -- Continuity of fnext via finite closed cover of U (m + 1)!
      have hfnext_cont : Continuous fnext := by
        rw [continuous_iff_isClosed]
        intro C hC
        -- Show fnext ⁻¹' C is closed in U (m + 1) by writing it as a finite union of closed sets
        let S0 : Set (U (m + 1)) := {x | x.val ∈ U m}
        let Sk (k : {k : Fin n → Fin M // cubeScore k = m}) : Set (U (m + 1)) :=
          {x | x.val.2 ∈ subcube k.val}
        have hcover : (Set.univ : Set (U (m + 1))) = S0 ∪ ⋃ k, Sk k := by
          ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, true_iff, S0, Sk]
          rcases x.property with h1 | h2 | ⟨k, hk, hxk⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inl h2))
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
            · exact Or.inl (Or.inr (Or.inr ⟨k, hlt, hxk⟩))
            · exact Or.inr ⟨⟨k, heq⟩, hxk⟩
        have hsplit : fnext ⁻¹' C = (fnext ⁻¹' C ∩ S0) ∪ ⋃ k, (fnext ⁻¹' C ∩ Sk k) := by
          ext x
          have hx : x ∈ S0 ∪ ⋃ k, Sk k := hcover ▸ Set.mem_univ x
          simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff] at hx ⊢
          rcases hx with h0 | ⟨k, hk⟩
          · exact ⟨fun h => Or.inl ⟨h, h0⟩, fun h => h.elim And.left fun ⟨_, h', _⟩ => h'⟩
          · exact ⟨fun h => Or.inr ⟨k, h, hk⟩, fun h => h.elim And.left fun ⟨_, h', _⟩ => h'⟩
        rw [hsplit]
        refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun k => ?_)
        · have hS0 : IsClosed S0 := (hU_closed m).preimage continuous_subtype_val
          have hsub : IsClosed ((Subtype.val : S0 → U (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            let incl : C(S0, U m) := ⟨fun y => ⟨y.val.val, y.property⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
            have heq : (Subtype.val : S0 → U (m + 1)) ⁻¹' (fnext ⁻¹' C) = incl ⁻¹' (lprev ⁻¹' C) := by
              ext y; simp only [Set.mem_preimage]; rw [hfnext_Um y.val y.property]; rfl
            rw [heq]
            exact (hC.preimage lprev.continuous).preimage incl.continuous
          have himg : fnext ⁻¹' C ∩ S0 = (Subtype.val : S0 → U (m + 1)) ''
              ((Subtype.val : S0 → U (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            ext x; simp; tauto
          rw [himg]
          exact hS0.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
        · have hSk : IsClosed (Sk k) :=
            (isClosed_subcube k.val).preimage (continuous_snd.comp continuous_subtype_val)
          have hsub : IsClosed ((Subtype.val : Sk k → U (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            let incl : C(Sk k, {x : I × (I^Fin n) // x.2 ∈ subcube k.val}) :=
              ⟨fun y => ⟨y.val.val, y.property⟩,
                Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
            have heq : (Subtype.val : Sk k → U (m + 1)) ⁻¹' (fnext ⁻¹' C) =
                incl ⁻¹' (lk k.val k.property ⁻¹' C) := by
              ext y; simp only [Set.mem_preimage]; rw [hfnext_k k.val k.property y.val y.property]; rfl
            rw [heq]
            exact (hC.preimage (lk k.val k.property).continuous).preimage incl.continuous
          have himg : fnext ⁻¹' C ∩ Sk k = (Subtype.val : Sk k → U (m + 1)) ''
              ((Subtype.val : Sk k → U (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            ext x; simp; tauto
          rw [himg]
          exact hSk.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
      refine ⟨⟨fnext, hfnext_cont⟩, ?_, ?_, ?_⟩
      · intro x hx0
        dsimp only [ContinuousMap.coe_mk]
        rw [hfnext_Um x (Or.inl hx0)]
        exact hl0 ⟨x.val, Or.inl hx0⟩ hx0
      · intro x hxbd
        dsimp only [ContinuousMap.coe_mk]
        rw [hfnext_Um x (Or.inr (Or.inl hxbd))]
        exact hlbd ⟨x.val, Or.inr (Or.inl hxbd)⟩ hxbd
      · intro x
        dsimp only [ContinuousMap.coe_mk]
        by_cases hx : x.val ∈ U m
        · rw [hfnext_Um x hx]; exact hlp ⟨x.val, hx⟩
        · rcases x.property with h1 | h2 | ⟨k, hk, hxk⟩
          · exact absurd (Or.inl h1) hx
          · exact absurd (Or.inr (Or.inl h2)) hx
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
            · exact absurd (Or.inr (Or.inr ⟨k, hlt, hxk⟩)) hx
            · rw [hfnext_k k heq x hxk]; exact hlk_p k heq ⟨x.val, hxk⟩
  -- Take m = n * M + 1, where U m = univ!
  obtain ⟨lall, hl0, hlbd, hlp⟩ := step (n * M + 1)
  have hall : ∀ x : I × (I^Fin n), x ∈ U (n * M + 1) := by
    intro x
    obtain ⟨k, hk⟩ := exists_subcube_mem hM x.2
    refine Or.inr (Or.inr ⟨k, ?_, hk⟩)
    have : cubeScore k ≤ ∑ _a : Fin n, M := Finset.sum_le_sum fun a _ => le_of_lt (k a).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  let l : C(I × (I^Fin n), E) :=
    ⟨fun x => lall ⟨x, hall x⟩, lall.continuous.comp (Continuous.subtype_mk continuous_id hall)⟩
  exact ⟨l, fun t => hl0 ⟨(0, t), hall (0, t)⟩ rfl,
    fun s t ht => hlbd ⟨(s, t), hall (s, t)⟩ ht,
    fun s t => hlp ⟨(s, t), hall (s, t)⟩⟩

theorem locallyTrivial_cubeLift {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (hp : LocallyTrivial p) (n : ℕ)
    (g : C(I^Fin n, E)) (h : C(I × (I^Fin n), B))
    (h0 : ∀ t, h (0, t) = p (g t))
    (hbd : ∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = p (g t)) :
    ∃ l : C(I × (I^Fin n), E),
      (∀ t, l (0, t) = g t) ∧
      (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
      (∀ s t, p (l (s, t)) = h (s, t)) := by
  -- 1. Lebesgue number lemma on compact metric space I × I^Fin n
  choose V hVopen hVmem Z hZ e he using hp
  have hcov : (Set.univ : Set (I × (I^Fin n))) ⊆ ⋃ b : B, h ⁻¹' (V b) := fun x _ =>
    Set.mem_iUnion.mpr ⟨h x, hVmem (h x)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun b => (hVopen b).preimage h.continuous) hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := N + 1
  have hM : 0 < M := Nat.succ_pos N
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1M_lt : (1 : ℝ) / (M : ℝ) < δ := by
    have hMgt : 1 / δ < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    rw [div_lt_iff₀ hMp]
    have := (div_lt_iff₀ hδ).mp hMgt
    linarith
  -- Every box [j/M, (j+1)/M] × subcube k maps into some V b
  have hbox : ∀ (j : Fin M) (k : Fin n → Fin M),
      ∃ b : B, ∀ (u : I) (t : I^Fin n), t ∈ subcube k → h (rescaleI M hM j u, t) ∈ V b := by
    intro j k
    let corner : I × (I^Fin n) := (rescaleI M hM j 0, fun a => rescaleI M hM (k a) 0)
    obtain ⟨b, hb⟩ := hleb corner (Set.mem_univ _)
    refine ⟨b, fun u t ht => hb ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : (rescaleI M hM j u : ℝ) - (rescaleI M hM j 0 : ℝ) = (u : ℝ) / (M : ℝ) := by
        change ((j.val : ℝ) + (u : ℝ)) / (M : ℝ) - ((j.val : ℝ) + (0 : ℝ)) / (M : ℝ) = _
        ring
      rw [h1, abs_of_nonneg (div_nonneg u.2.1 (le_of_lt hMp))]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right u.2.2 (le_of_lt hMp)) h1M_lt
    · rw [dist_pi_lt_iff hδ]
      intro a
      rw [Subtype.dist_eq, Real.dist_eq]
      have hlo := (ht a).1
      have hhi := (ht a).2
      have hc : (rescaleI M hM (k a) 0 : ℝ) = ((k a).val : ℝ) / (M : ℝ) := by
        change (((k a).val : ℝ) + (0 : ℝ)) / (M : ℝ) = _; ring
      rw [hc, abs_of_nonneg (by linarith)]
      have hdiff : (t a : ℝ) - ((k a).val : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        have : (((k a).val : ℝ) + 1) / (M : ℝ) - ((k a).val : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
        linarith
      exact lt_of_le_of_lt hdiff h1M_lt
  -- 2. Induct on m ≤ M to build lift on [0, m/M] × I^Fin n
  let Slice (m : ℕ) : Set (I × (I^Fin n)) := {x | (x.1 : ℝ) ≤ (m : ℝ) / (M : ℝ)}
  have hSlice_closed : ∀ m, IsClosed (Slice m) := fun m =>
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have htime : ∀ m : ℕ, m ≤ M →
      ∃ lm : C(Slice m, E),
        (∀ (x : Slice m), x.val.1 = 0 → lm x = g x.val.2) ∧
        (∀ (x : Slice m), x.val.2 ∈ Cube.boundary (Fin n) → lm x = g x.val.2) ∧
        (∀ (x : Slice m), p (lm x) = h x.val) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨⟨fun x => g x.val.2, g.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩,
        fun _ _ => rfl, fun _ _ => rfl, fun x => ?_⟩
      have hx0 : x.val.1 = 0 := Subtype.ext (le_antisymm (by simpa [Slice] using x.property) x.val.1.2.1)
      have hx' : x.val = (0, x.val.2) := Prod.ext hx0 rfl
      rw [hx']; exact (h0 x.val.2).symm
    | succ m ih =>
      obtain ⟨lprev, hl0, hlbd, hlp⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin M := ⟨m, hm⟩
      let gmid : C(I^Fin n, E) :=
        ⟨fun t => lprev ⟨(rescaleI M hM j 0, t), by
          change (((m : ℝ) + (0 : ℝ)) / (M : ℝ)) ≤ (m : ℝ) / (M : ℝ); ring_nf; exact le_rfl⟩,
          lprev.continuous.comp (Continuous.subtype_mk
            (continuous_const.prodMk continuous_id) (fun _ => by
              change (((m : ℝ) + (0 : ℝ)) / (M : ℝ)) ≤ (m : ℝ) / (M : ℝ); ring_nf; exact le_rfl))⟩
      let hslice : C(I × (I^Fin n), B) :=
        ⟨fun y => h (rescaleI M hM j y.1, y.2),
          h.continuous.comp (((continuous_rescaleI M hM j).comp continuous_fst).prodMk continuous_snd)⟩
      have hslice0 : ∀ t, hslice (0, t) = p (gmid t) := fun t =>
        (hlp ⟨(rescaleI M hM j 0, t), by
          change (((m : ℝ) + (0 : ℝ)) / (M : ℝ)) ≤ (m : ℝ) / (M : ℝ); ring_nf; exact le_rfl⟩).symm
      have hslicebd : ∀ u t, t ∈ Cube.boundary (Fin n) → hslice (u, t) = p (gmid t) := by
        intro u t ht
        change h (rescaleI M hM j u, t) = p (lprev _)
        rw [hlbd _ ht, hbd _ t ht]
      obtain ⟨lstep, hstep0, hstepbd, hstepp⟩ := lift_one_slice p n M hM gmid hslice hslice0 hslicebd (by
        intro k
        obtain ⟨b, hb⟩ := hbox j k
        exact ⟨V b, hVopen b, Z b, hZ b, e b, he b, hb⟩)
      -- Glue lprev (on Slice m) and lstep (on [m/M, (m+1)/M] × I^Fin n) into Slice (m + 1)
      let fnext : Slice (m + 1) → E := fun x =>
        if hx : (x.val.1 : ℝ) ≤ (m : ℝ) / (M : ℝ) then lprev ⟨x.val, hx⟩
        else lstep (unscaleI M hM j x.val.1, x.val.2)
      have hagree : ∀ (x : Slice (m + 1)) (hlo : (m : ℝ) / (M : ℝ) ≤ (x.val.1 : ℝ))
          (hhi : (x.val.1 : ℝ) ≤ (m : ℝ) / (M : ℝ)),
          lprev ⟨x.val, hhi⟩ = lstep (unscaleI M hM j x.val.1, x.val.2) := by
        intro x hlo hhi
        have heq : (x.val.1 : ℝ) = (m : ℝ) / (M : ℝ) := le_antisymm hhi hlo
        have hu0 : unscaleI M hM j x.val.1 = 0 := by
          apply Subtype.ext
          change max 0 (min 1 ((M : ℝ) * (x.val.1 : ℝ) - (m : ℝ))) = 0
          rw [heq]
          have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMp
          have : (M : ℝ) * ((m : ℝ) / (M : ℝ)) - (m : ℝ) = 0 := by field_simp; ring
          rw [this]; norm_num
        rw [hu0, hstep0]
        change lprev ⟨x.val, hhi⟩ = lprev ⟨(rescaleI M hM j 0, x.val.2), _⟩
        congr 1; apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          change (x.val.1 : ℝ) = ((m : ℝ) + (0 : ℝ)) / (M : ℝ)
          rw [heq]; ring
        · rfl
      have hfnext_cont : Continuous fnext := by
        let S1 : Set (Slice (m + 1)) := {x | (x.val.1 : ℝ) ≤ (m : ℝ) / (M : ℝ)}
        let S2 : Set (Slice (m + 1)) := {x | (m : ℝ) / (M : ℝ) ≤ (x.val.1 : ℝ)}
        have hS1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
        have hS2 : IsClosed S2 := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        rw [continuous_iff_isClosed]
        intro C hC
        have hsplit : fnext ⁻¹' C = (fnext ⁻¹' C ∩ S1) ∪ (fnext ⁻¹' C ∩ S2) := by
          ext x
          have htot : x ∈ S1 ∨ x ∈ S2 := le_total (x.val.1 : ℝ) ((m : ℝ) / (M : ℝ))
          simp only [Set.mem_union, Set.mem_inter_iff]
          tauto
        rw [hsplit]
        refine IsClosed.union ?_ ?_
        · have hsub : IsClosed ((Subtype.val : S1 → Slice (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            let incl : C(S1, Slice m) := ⟨fun y => ⟨y.val.val, y.property⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
            have heq : (Subtype.val : S1 → Slice (m + 1)) ⁻¹' (fnext ⁻¹' C) = incl ⁻¹' (lprev ⁻¹' C) := by
              ext y; simp only [Set.mem_preimage, fnext]
              have hy : (y.val.val.1 : ℝ) ≤ (m : ℝ) / (M : ℝ) := y.property
              rw [dif_pos hy]; rfl
            rw [heq]; exact (hC.preimage lprev.continuous).preimage incl.continuous
          have himg : fnext ⁻¹' C ∩ S1 = (Subtype.val : S1 → Slice (m + 1)) ''
              ((Subtype.val : S1 → Slice (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            ext x; simp; tauto
          rw [himg]; exact hS1.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
        · have hsub : IsClosed ((Subtype.val : S2 → Slice (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            let incl : C(S2, I × (I^Fin n)) := ⟨fun y => (unscaleI M hM j y.val.val.1, y.val.val.2),
              ((continuous_unscaleI M hM j).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
                (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))⟩
            have heq : (Subtype.val : S2 → Slice (m + 1)) ⁻¹' (fnext ⁻¹' C) = incl ⁻¹' (lstep ⁻¹' C) := by
              ext y; simp only [Set.mem_preimage, fnext]
              split_ifs with hle
              · rw [hagree y.val y.property hle]; rfl
              · rfl
            rw [heq]; exact (hC.preimage lstep.continuous).preimage incl.continuous
          have himg : fnext ⁻¹' C ∩ S2 = (Subtype.val : S2 → Slice (m + 1)) ''
              ((Subtype.val : S2 → Slice (m + 1)) ⁻¹' (fnext ⁻¹' C)) := by
            ext x; simp; tauto
          rw [himg]; exact hS2.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
      refine ⟨⟨fnext, hfnext_cont⟩, ?_, ?_, ?_⟩
      · intro x hx0
        have hle : (x.val.1 : ℝ) ≤ (m : ℝ) / (M : ℝ) := by rw [hx0]; positivity
        dsimp [fnext]; rw [dif_pos hle]; exact hl0 ⟨x.val, hle⟩ hx0
      · intro x hxbd
        dsimp [fnext]
        split_ifs with hle
        · exact hlbd ⟨x.val, hle⟩ hxbd
        · rw [hstepbd _ _ hxbd]
          exact hlbd _ hxbd
      · intro x
        dsimp [fnext]
        split_ifs with hle
        · exact hlp ⟨x.val, hle⟩
        · rw [hstepp]
          have hlo : (m : ℝ) / (M : ℝ) ≤ (x.val.1 : ℝ) := le_of_not_ge hle
          have hhi : (x.val.1 : ℝ) ≤ ((m : ℝ) + 1) / (M : ℝ) := by
            have := x.property; simp only [Slice, Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one] at this; exact this
          change h (rescaleI M hM j (unscaleI M hM j x.val.1), x.val.2) = h x.val
          rw [rescaleI_unscaleI M hM j x.val.1 hlo hhi]
  obtain ⟨lall, hl0, hlbd, hlp⟩ := htime M le_rfl
  have hall : ∀ x : I × (I^Fin n), x ∈ Slice M := by
    intro x
    change (x.1 : ℝ) ≤ (M : ℝ) / (M : ℝ)
    rw [div_self (ne_of_gt hMp)]
    exact x.1.2.2
  let l : C(I × (I^Fin n), E) :=
    ⟨fun x => lall ⟨x, hall x⟩, lall.continuous.comp (Continuous.subtype_mk continuous_id hall)⟩
  exact ⟨l, fun t => hl0 ⟨(0, t), hall (0, t)⟩ rfl,
    fun s t ht => hlbd ⟨(s, t), hall (s, t)⟩ ht,
    fun s t => hlp ⟨(s, t), hall (s, t)⟩⟩

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro E B _ _ p hp n g h h0 hbd
  exact OMA.P_mo_106971_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1.locallyTrivial_cubeLift p hp n g h h0 hbd
