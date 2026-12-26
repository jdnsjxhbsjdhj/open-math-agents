import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

namespace LocTriv

open scoped Topology unitInterval Classical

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

end LocTriv

section SimpReal

open OMA.S_mo_106971 CategoryTheory
open scoped Topology Simplicial Classical

noncomputable section

abbrev SSetCells (S : SSet.{0}) : Type :=
  Σ k : ℕ, Σ _ : S _⦋k⦌, Delta k

abbrev SSetRel (S : SSet.{0}) (a b : SSetCells S) : Prop :=
  ∃ (m k : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌) (u : S _⦋k⦌) (t : Delta m),
    a = ⟨m, S.map f.op u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f.toOrderHom t⟩

abbrev Real (S : SSet.{0}) : Type := Quot (SSetRel S)

def realMap {A B : SSet.{0}} (φ : A ⟶ B) : C(Real A, Real B) :=
  ⟨Quot.map (fun c => ⟨c.1, φ.app _ c.2.1, c.2.2⟩) (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact ⟨m, k, f, φ.app _ u, t,
      congrArg (fun x => (⟨m, x, t⟩ : SSetCells B)) (ConcreteCategory.congr_hom (φ.naturality f.op) u),
      rfl⟩),
    continuous_quot_map _ (continuous_sigma fun k => continuous_sigma fun u => by
      change Continuous fun t : Delta k => (⟨k, φ.app _ u, t⟩ : SSetCells B)
      exact continuous_sigmaMk.comp (continuous_sigmaMk (i := φ.app _ u)))⟩

lemma realMap_id (A : SSet.{0}) (x : Real A) : realMap (𝟙 A) x = x :=
  Quot.inductionOn x fun _ => rfl

lemma realMap_comp {A B C : SSet.{0}} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Real A) :
    realMap (φ ≫ ψ) x = realMap ψ (realMap φ x) :=
  Quot.inductionOn x fun _ => rfl

def realHomeoOfIso {A B : SSet.{0}} (e : A ≅ B) : Real A ≃ₜ Real B where
  toFun := realMap e.hom
  invFun := realMap e.inv
  left_inv x := by rw [← realMap_comp, e.hom_inv_id, realMap_id]
  right_inv y := by rw [← realMap_comp, e.inv_hom_id, realMap_id]
  continuous_toFun := (realMap e.hom).continuous
  continuous_invFun := (realMap e.inv).continuous

abbrev IntDelta (k : ℕ) := {t : Delta k // ∀ i : Fin (k + 1), 0 < t.val i}
abbrev BoundDelta (k : ℕ) := {t : Delta k // ∃ i : Fin (k + 1), t.val i = 0}

lemma map_apply_val {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (t : Delta m) (j : Fin (k + 1)) :
    (stdSimplex.map f t).val j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), t.val i := by
  change FunOnFinite.linearMap ℝ ℝ f t.val j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma map_injective_apply {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (hf : Function.Injective f)
    (t : Delta m) (i : Fin (m + 1)) :
    (stdSimplex.map f t).val (f i) = t.val i := by
  rw [map_apply_val]
  have hfilt : Finset.univ.filter (fun x => f x = f i) = {i} := by
    ext x; simp [hf.eq_iff]
  rw [hfilt, Finset.sum_singleton]

lemma map_apply_eq_zero_of_notMem_range {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (t : Delta m) (j : Fin (k + 1)) (hj : j ∉ Set.range f) :
    (stdSimplex.map f t).val j = 0 := by
  rw [map_apply_val]
  have hfilt : Finset.univ.filter (fun x => f x = j) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; exact hj ⟨x, h⟩
  rw [hfilt, Finset.sum_empty]

lemma map_pos_iff {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (t : Delta m) (j : Fin (k + 1)) :
    0 < (stdSimplex.map f t).val j ↔ ∃ i : Fin (m + 1), f i = j ∧ 0 < t.val i := by
  rw [map_apply_val]
  constructor
  · intro h
    obtain ⟨i, hi, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2, lt_of_le_of_ne (t.property.1 i) (Ne.symm hpos)⟩
  · rintro ⟨i, rfl, hpos⟩
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => t.property.1 x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

lemma map_intDelta_of_epi {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) [hf : Epi f] (t : IntDelta m) :
    ∀ j : Fin (k + 1), 0 < (stdSimplex.map f.toOrderHom t.val).val j := by
  intro j
  obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.mp hf j
  exact (map_pos_iff f.toOrderHom t.val j).mpr ⟨i, hi, t.property i⟩

def suppFinset {k : ℕ} (t : Delta k) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun i => 0 < t.val i)

lemma suppFinset_nonempty {k : ℕ} (t : Delta k) : (suppFinset t).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ i : Fin (k + 1), t.val i = 0 := by
    intro i
    have hi : i ∉ suppFinset t := h ▸ Finset.notMem_empty i
    simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (t.property.1 i)
  have hsum : ∑ i : Fin (k + 1), t.val i = 0 := Finset.sum_eq_zero fun i _ => hzero i
  linarith [t.property.2]

def faceInclusion {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    ⦋J.card - 1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk (J.orderEmbOfFin (Nat.sub_add_cancel hJ.card_pos).symm).toOrderHom

lemma faceInclusion_mono {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    Mono (faceInclusion J hJ) := by
  rw [SimplexCategory.mono_iff_injective]
  exact (J.orderEmbOfFin (Nat.sub_add_cancel hJ.card_pos).symm).injective

lemma faceInclusion_injective {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    Function.Injective (faceInclusion J hJ).toOrderHom :=
  (J.orderEmbOfFin (Nat.sub_add_cancel hJ.card_pos).symm).injective

lemma range_faceInclusion {k : ℕ} (J : Finset (Fin (k + 1))) (hJ : J.Nonempty) :
    Set.range (faceInclusion J hJ).toOrderHom = (J : Set (Fin (k + 1))) :=
  Finset.range_orderEmbOfFin J (Nat.sub_add_cancel hJ.card_pos).symm

abbrev suppDim {k : ℕ} (t : Delta k) : ℕ := (suppFinset t).card - 1

abbrev suppMap {k : ℕ} (t : Delta k) : ⦋suppDim t⦌ ⟶ ⦋k⦌ :=
  faceInclusion (suppFinset t) (suppFinset_nonempty t)

def suppPt {k : ℕ} (t : Delta k) : IntDelta (suppDim t) :=
  ⟨⟨fun i => t.val ((suppMap t).toOrderHom i),
    ⟨fun i => t.property.1 _, by
      have h1 : ∑ i : Fin (suppDim t + 1), t.val ((suppMap t).toOrderHom i) =
          ∑ j ∈ suppFinset t, t.val j := by
        refine Finset.sum_bij (fun i _ => (suppMap t).toOrderHom i) ?_ ?_ ?_ ?_
        · intro i _
          have : (suppMap t).toOrderHom i ∈ Set.range (suppMap t).toOrderHom := ⟨i, rfl⟩
          rw [range_faceInclusion] at this; exact this
        · intro i₁ _ i₂ _ h
          exact faceInclusion_injective _ _ h
        · intro j hj
          have : j ∈ Set.range (suppMap t).toOrderHom := by
            rw [range_faceInclusion]; exact hj
          obtain ⟨i, hi⟩ := this
          exact ⟨i, Finset.mem_univ i, hi⟩
        · intro _ _; rfl
      rw [h1]
      have h2 : ∑ j ∈ suppFinset t, t.val j = ∑ j : Fin (k + 1), t.val j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (t.property.1 j)
      rw [h2, t.property.2]⟩⟩,
    fun i => by
      have : (suppMap t).toOrderHom i ∈ Set.range (suppMap t).toOrderHom := ⟨i, rfl⟩
      rw [range_faceInclusion] at this
      exact (Finset.mem_filter.mp this).2⟩

lemma map_suppMap_suppPt {k : ℕ} (t : Delta k) :
    stdSimplex.map (suppMap t).toOrderHom (suppPt t).val = t := by
  apply Subtype.ext; funext j
  by_cases hj : j ∈ suppFinset t
  · have : j ∈ Set.range (suppMap t).toOrderHom := by
      rw [range_faceInclusion]; exact hj
    obtain ⟨i, rfl⟩ := this
    exact map_injective_apply _ (faceInclusion_injective _ _) _ i
  · have hnot : j ∉ Set.range (suppMap t).toOrderHom := by
      rw [range_faceInclusion]; exact hj
    rw [map_apply_eq_zero_of_notMem_range _ _ _ hnot]
    simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact (le_antisymm hj (t.property.1 j)).symm

lemma mono_eq_of_range_eq {p₁ p₂ k : ℕ} (ι₁ : ⦋p₁⦌ ⟶ ⦋k⦌) (ι₂ : ⦋p₂⦌ ⟶ ⦋k⦌)
    [Mono ι₁] [Mono ι₂] (hr : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom) :
    ∃ h : p₁ = p₂, ι₁ = eqToHom (by rw [h]) ≫ ι₂ := by
  have hinj₁ : Function.Injective ι₁.toOrderHom := SimplexCategory.mono_iff_injective.mp inferInstance
  have hinj₂ : Function.Injective ι₂.toOrderHom := SimplexCategory.mono_iff_injective.mp inferInstance
  have himg : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hr j
  have hcard : p₁ + 1 = p₂ + 1 := by
    have c1 := Finset.card_image_of_injective Finset.univ hinj₁
    have c2 := Finset.card_image_of_injective Finset.univ hinj₂
    simp only [Finset.card_univ, Fintype.card_fin] at c1 c2
    rw [← c1, ← c2, himg]
  have hp : p₁ = p₂ := Nat.succ.inj hcard
  subst hp
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp]
  have hs₁ : StrictMono ι₁.toOrderHom := ι₁.toOrderHom.monotone.strictMono_of_injective hinj₁
  have hs₂ : StrictMono ι₂.toOrderHom := ι₂.toOrderHom.monotone.strictMono_of_injective hinj₂
  have hfun : (ι₁.toOrderHom : Fin (p₁ + 1) → Fin (k + 1)) = ι₂.toOrderHom :=
    (StrictMono.range_inj hs₁ hs₂).mp hr
  apply SimplexCategory.Hom.ext; ext i
  exact congrArg Fin.val (congrFun hfun i)

abbrev CanonPt (S : SSet.{0}) : Type :=
  Σ m : ℕ, (S.nonDegenerate m) × IntDelta m

def IsCanonRep {S : SSet.{0}} (c : SSetCells S) (z : CanonPt S) : Prop :=
  ∃ (p : ℕ) (ι : ⦋p⦌ ⟶ ⦋c.1⦌) (_ : Mono ι) (t' : IntDelta p)
    (σ : ⦋p⦌ ⟶ ⦋z.1⦌) (_ : Epi σ),
    stdSimplex.map ι.toOrderHom t'.val = c.2.2 ∧
    S.map ι.op c.2.1 = S.map σ.op z.2.1.val ∧
    stdSimplex.map σ.toOrderHom t'.val = z.2.2.val

lemma exists_isCanonRep {S : SSet.{0}} (c : SSetCells S) : ∃ z, IsCanonRep c z := by
  let ι := suppMap c.2.2
  have hι : Mono ι := faceInclusion_mono _ _
  let t' := suppPt c.2.2
  obtain ⟨m, σ, hσ, v, hv⟩ := S.exists_nonDegenerate (S.map ι.op c.2.1)
  exact ⟨⟨m, v, ⟨stdSimplex.map σ.toOrderHom t'.val, @map_intDelta_of_epi _ _ σ hσ t'⟩⟩,
    suppDim c.2.2, ι, hι, t', σ, hσ, map_suppMap_suppPt c.2.2, hv, rfl⟩

lemma isCanonRep_unique {S : SSet.{0}} {c : SSetCells S} {z₁ z₂ : CanonPt S}
    (h₁ : IsCanonRep c z₁) (h₂ : IsCanonRep c z₂) : z₁ = z₂ := by
  rcases z₁ with ⟨m₁, v₁, s₁⟩
  rcases z₂ with ⟨m₂, v₂, s₂⟩
  rcases h₁ with ⟨p₁, ι₁, hι₁, t₁, σ₁, hσ₁, ht₁, hu₁, hs₁⟩
  rcases h₂ with ⟨p₂, ι₂, hι₂, t₂, σ₂, hσ₂, ht₂, hu₂, hs₂⟩
  have hrange : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom := by
    ext j
    have r1 : 0 < c.2.2.val j ↔ j ∈ Set.range ι₁.toOrderHom := by
      rw [← ht₁, map_pos_iff]
      exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, t₁.property i⟩⟩
    have r2 : 0 < c.2.2.val j ↔ j ∈ Set.range ι₂.toOrderHom := by
      rw [← ht₂, map_pos_iff]
      exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, t₂.property i⟩⟩
    exact r1.symm.trans r2
  obtain ⟨hp, hι⟩ := @mono_eq_of_range_eq p₁ p₂ c.1 ι₁ ι₂ hι₁ hι₂ hrange
  subst hp
  simp only [eqToHom_refl, Category.id_comp] at hι
  subst hι
  have ht_eq : t₁ = t₂ := by
    apply Subtype.ext; apply Subtype.ext; funext i
    have hinj := SimplexCategory.mono_iff_injective.mp hι₁
    have h := congrArg (fun x : Delta c.1 => x.val (ι₁.toOrderHom i)) (ht₁.trans ht₂.symm)
    simpa only [map_injective_apply _ hinj] using h
  subst ht_eq
  have hm : m₁ = m₂ := @SSet.unique_nonDegenerate_dim S p₁ (S.map ι₁.op c.2.1) m₁ m₂ σ₁ hσ₁ v₁ hu₁ σ₂ hσ₂ v₂ hu₂
  subst hm
  have hv : v₁ = v₂ := @SSet.unique_nonDegenerate_simplex S p₁ (S.map ι₁.op c.2.1) m₁ σ₁ hσ₁ v₁ hu₁ σ₂ v₂ hu₂
  have hσ : σ₁ = σ₂ := @SSet.unique_nonDegenerate_map S p₁ (S.map ι₁.op c.2.1) m₁ σ₁ hσ₁ v₁ hu₁ σ₂ v₂ hu₂
  subst hv; subst hσ
  have hs : s₁ = s₂ := Subtype.ext (hs₁.symm.trans hs₂)
  subst hs
  rfl

def canonCell {S : SSet.{0}} (c : SSetCells S) : CanonPt S :=
  (exists_isCanonRep c).choose

lemma canonCell_spec {S : SSet.{0}} (c : SSetCells S) : IsCanonRep c (canonCell c) :=
  (exists_isCanonRep c).choose_spec

lemma canonCell_eq_of_isCanonRep {S : SSet.{0}} {c : SSetCells S} {z : CanonPt S}
    (h : IsCanonRep c z) : canonCell c = z :=
  isCanonRep_unique (canonCell_spec c) h

lemma canonCell_eq_of_rel {S : SSet.{0}} {a b : SSetCells S} (h : SSetRel S a b) :
    canonCell a = canonCell b := by
  rcases h with ⟨m, k, f, u, t, rfl, rfl⟩
  let pa := suppDim t
  let ιa : ⦋pa⦌ ⟶ ⦋m⦌ := suppMap t
  have hιa : Mono ιa := faceInclusion_mono _ _
  let ta : IntDelta pa := suppPt t
  have hta : stdSimplex.map ιa.toOrderHom ta.val = t := map_suppMap_suppPt t
  let g : ⦋pa⦌ ⟶ ⦋k⦌ := ιa ≫ f
  let pb : ℕ := (Limits.image g).len
  let e : ⦋pa⦌ ⟶ ⦋pb⦌ := Limits.factorThruImage g
  let ιb : ⦋pb⦌ ⟶ ⦋k⦌ := Limits.image.ι g
  have he : Epi e := inferInstance
  have hιb : Mono ιb := inferInstance
  have hfac : e ≫ ιb = g := Limits.image.fac g
  obtain ⟨d, σb, hσb, v, hv⟩ := S.exists_nonDegenerate (S.map ιb.op u)
  let tb : IntDelta pb := ⟨stdSimplex.map e.toOrderHom ta.val, @map_intDelta_of_epi pa pb e he ta⟩
  have htb : stdSimplex.map ιb.toOrderHom tb.val = stdSimplex.map f.toOrderHom t := by
    change stdSimplex.map ιb.toOrderHom (stdSimplex.map e.toOrderHom ta.val) = _
    rw [stdSimplex.map_comp_apply, ← hta, stdSimplex.map_comp_apply]
    have heq : (ιb.toOrderHom : Fin (pb + 1) → Fin (k + 1)) ∘ e.toOrderHom =
        (f.toOrderHom : Fin (m + 1) → Fin (k + 1)) ∘ ιa.toOrderHom := by
      funext i
      exact SimplexCategory.congr_toOrderHom_apply hfac i
    exact congrArg (fun fn => stdSimplex.map fn ta.val) heq
  have hua : S.map ιa.op (S.map f.op u) = S.map (e ≫ σb).op v.val := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    change S.map g.op u = _
    rw [← hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hv,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  have heσb : Epi (e ≫ σb) := @epi_comp _ _ _ _ _ e he σb hσb
  let z : CanonPt S := ⟨d, v, ⟨stdSimplex.map σb.toOrderHom tb.val, @map_intDelta_of_epi pb d σb hσb tb⟩⟩
  have hza : IsCanonRep ⟨m, S.map f.op u, t⟩ z := by
    refine ⟨pa, ιa, hιa, ta, e ≫ σb, heσb, hta, hua, ?_⟩
    change stdSimplex.map (e ≫ σb).toOrderHom ta.val =
      stdSimplex.map σb.toOrderHom (stdSimplex.map e.toOrderHom ta.val)
    rw [stdSimplex.map_comp_apply]; rfl
  have hzb : IsCanonRep ⟨k, u, stdSimplex.map f.toOrderHom t⟩ z :=
    ⟨pb, ιb, hιb, tb, σb, hσb, htb, hv, rfl⟩
  rw [canonCell_eq_of_isCanonRep hza, canonCell_eq_of_isCanonRep hzb]

def canon {S : SSet.{0}} : Real S → CanonPt S :=
  Quot.lift canonCell (fun _ _ h => canonCell_eq_of_rel h)

def ofCanon {S : SSet.{0}} (z : CanonPt S) : Real S :=
  Quot.mk (SSetRel S) ⟨z.1, z.2.1.val, z.2.2.val⟩

lemma ofCanon_canon {S : SSet.{0}} (x : Real S) : ofCanon (canon x) = x := by
  refine Quot.inductionOn x fun c => ?_
  change ofCanon (canonCell c) = Quot.mk (SSetRel S) c
  rcases hcz : canonCell c with ⟨m, v, s⟩
  have hspec : IsCanonRep c ⟨m, v, s⟩ := hcz ▸ canonCell_spec c
  rcases hspec with ⟨p, ι, _, t', σ, _, ht, hu, hs⟩
  dsimp only [ofCanon]
  have step1 : Quot.mk (SSetRel S) ⟨p, S.map σ.op v.val, t'.val⟩ =
      Quot.mk (SSetRel S) ⟨m, v.val, stdSimplex.map σ.toOrderHom t'.val⟩ :=
    Quot.sound ⟨p, m, σ, v.val, t'.val, rfl, rfl⟩
  have step2 : Quot.mk (SSetRel S) ⟨p, S.map ι.op c.2.1, t'.val⟩ =
      Quot.mk (SSetRel S) ⟨c.1, c.2.1, stdSimplex.map ι.toOrderHom t'.val⟩ :=
    Quot.sound ⟨p, c.1, ι, c.2.1, t'.val, rfl, rfl⟩
  rw [← hs, ← step1, ← hu, step2, ht]

lemma canon_ofCanon {S : SSet.{0}} (z : CanonPt S) : canon (ofCanon z) = z := by
  rcases z with ⟨m, v, t⟩
  change canonCell ⟨m, v.val, t.val⟩ = ⟨m, v, t⟩
  exact canonCell_eq_of_isCanonRep
    ⟨m, 𝟙 ⦋m⦌, inferInstance, t, 𝟙 ⦋m⦌, inferInstance,
      by simp [stdSimplex.map_id_apply], by simp, by simp [stdSimplex.map_id_apply]⟩

def canonEquiv (S : SSet.{0}) : Real S ≃ CanonPt S where
  toFun := canon
  invFun := ofCanon
  left_inv := ofCanon_canon
  right_inv := canon_ofCanon

lemma canon_realMap_of_intDelta {A B : SSet.{0}} (φ : A ⟶ B) {m : ℕ}
    (u : A _⦋m⦌) (t : IntDelta m) :
    ∃ (d : ℕ) (σ : ⦋m⦌ ⟶ ⦋d⦌) (_ : Epi σ) (v : B.nonDegenerate d),
      φ.app _ u = B.map σ.op v.val ∧
      canon (realMap φ (Quot.mk (SSetRel A) ⟨m, u, t.val⟩)) =
        ⟨d, v, ⟨stdSimplex.map σ.toOrderHom t.val, @map_intDelta_of_epi m d σ ‹_› t⟩⟩ := by
  obtain ⟨d, σ, hσ, v, hv⟩ := B.exists_nonDegenerate (φ.app _ u)
  refine ⟨d, σ, hσ, v, hv, ?_⟩
  change canonCell ⟨m, φ.app _ u, t.val⟩ = _
  exact canonCell_eq_of_isCanonRep
    ⟨m, 𝟙 ⦋m⦌, inferInstance, t, σ, hσ, by simp [stdSimplex.map_id_apply], by simpa using hv, rfl⟩

lemma canon_realMap_subcomplex {S : SSet.{0}} (A : S.Subcomplex) (x : Real A) :
    canon (realMap A.ι x) =
      ⟨(canon x).1, ⟨(canon x).2.1.val.val, (A.mem_nonDegenerate_iff _).mp (canon x).2.1.property⟩,
        (canon x).2.2⟩ := by
  refine Quot.inductionOn x fun c => ?_
  change canonCell ⟨c.1, c.2.1.val, c.2.2⟩ =
    ⟨(canonCell c).1, ⟨(canonCell c).2.1.val.val, (A.mem_nonDegenerate_iff _).mp (canonCell c).2.1.property⟩,
      (canonCell c).2.2⟩
  have hspec := canonCell_spec c
  generalize canonCell c = z at hspec ⊢
  rcases z with ⟨m, v, s⟩
  rcases hspec with ⟨p, ι, hι, t', σ, hσ, ht, hu, hs⟩
  have hu' : S.map ι.op c.2.1.val = S.map σ.op v.val.val := congrArg Subtype.val hu
  let z' : CanonPt S := ⟨m, ⟨v.val.val, (A.mem_nonDegenerate_iff _).mp v.property⟩, s⟩
  exact canonCell_eq_of_isCanonRep ⟨p, ι, hι, t', σ, hσ, ht, hu', hs⟩

lemma realMap_subcomplex_isClosedEmbedding {S : SSet.{0}} (A : S.Subcomplex) :
    Topology.IsClosedEmbedding (realMap A.ι) := by
  have hinj : Function.Injective (realMap A.ι) := by
    intro x₁ x₂ hx
    apply (canonEquiv A).injective
    have heq := (canon_realMap_subcomplex A x₁).symm.trans
      ((congrArg canon hx).trans (canon_realMap_subcomplex A x₂))
    cases hx1 : canon x₁ with | mk m₁ p₁ =>
    cases hx2 : canon x₂ with | mk m₂ p₂ =>
    rw [hx1, hx2] at heq
    have hm : m₁ = m₂ := congrArg Sigma.fst heq
    subst hm
    have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hv : p₁.1 = p₂.1 := Subtype.ext (Subtype.ext (congrArg (fun q => q.1.val) hp))
    have ht : p₁.2 = p₂.2 := congrArg (fun q => q.2) hp
    change canon x₁ = canon x₂
    rw [hx1, hx2, Prod.ext hv ht]
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (realMap A.ι).continuous hinj ?_
  intro K hK
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro k
  rw [isClosed_sigma_iff]
  intro u
  change IsClosed ((fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' ((realMap A.ι) '' K))
  let goodJ : Set (Finset (Fin (k + 1))) :=
    {J | ∃ hJ : J.Nonempty, S.map (faceInclusion J hJ).op u ∈ A.obj _}
  have hpre : (fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' ((realMap A.ι) '' K) =
      ⋃ J : goodJ,
        let hJ : J.val.Nonempty := J.property.1
        let huJ : S.map (faceInclusion J.val hJ).op u ∈ A.obj _ := J.property.2
        (stdSimplex.map (faceInclusion J.val hJ).toOrderHom) ''
          Set.ofPred (fun s : Delta (J.val.card - 1) =>
            Quot.mk (SSetRel A) ⟨J.val.card - 1, ⟨S.map (faceInclusion J.val hJ).op u, huJ⟩, s⟩ ∈ K) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hxK, hx⟩
      let J := suppFinset t
      have hJ : J.Nonempty := suppFinset_nonempty t
      let ι := faceInclusion J hJ
      let s := suppPt t
      obtain ⟨m, σ, hσ, v, hv⟩ := S.exists_nonDegenerate (S.map ι.op u)
      let zt : CanonPt S := ⟨m, v, ⟨stdSimplex.map σ.toOrderHom s.val, @map_intDelta_of_epi _ _ σ hσ s⟩⟩
      have hct : canon (Quot.mk (SSetRel S) ⟨k, u, t⟩) = zt :=
        canonCell_eq_of_isCanonRep ⟨J.card - 1, ι, faceInclusion_mono J hJ, s, σ, hσ,
          map_suppMap_suppPt t, hv, rfl⟩
      have heq := hct.symm.trans ((congrArg canon hx.symm).trans (canon_realMap_subcomplex A x))
      have hm : m = (canon x).1 := congrArg Sigma.fst heq
      have hv_mem : v.val ∈ A.obj (Opposite.op ⦋m⦌) := by
        cases hcx : canon x with | mk m' p' =>
        rw [hcx] at heq hm
        subst hm
        have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hv_eq : v.val = p'.1.val.val := congrArg (fun q => q.1.val) hp
        rw [hv_eq]; exact p'.1.val.property
      have huJ : S.map ι.op u ∈ A.obj _ := by
        rw [hv]; exact A.map σ.op hv_mem
      refine ⟨⟨J, hJ, huJ⟩, s.val, ?_, map_suppMap_suppPt t⟩
      have hrel : realMap A.ι (Quot.mk (SSetRel A) ⟨J.card - 1, ⟨S.map ι.op u, huJ⟩, s.val⟩) =
          Quot.mk (SSetRel S) ⟨k, u, t⟩ := by
        change Quot.mk (SSetRel S) ⟨J.card - 1, S.map ι.op u, s.val⟩ = _
        exact (Quot.sound ⟨J.card - 1, k, ι, u, s.val, rfl, rfl⟩).trans
          (congrArg (fun t' : Delta k => Quot.mk (SSetRel S) ⟨k, u, t'⟩) (map_suppMap_suppPt t))
      have hx_eq : Quot.mk (SSetRel A) ⟨J.card - 1, ⟨S.map ι.op u, huJ⟩, s.val⟩ = x :=
        hinj (hrel.trans hx.symm)
      rwa [hx_eq]
    · rintro ⟨⟨J, hJ, huJ⟩, s, hsK, rfl⟩
      refine ⟨Quot.mk (SSetRel A) ⟨J.card - 1, ⟨S.map (faceInclusion J hJ).op u, huJ⟩, s⟩, hsK, ?_⟩
      exact Quot.sound ⟨J.card - 1, k, faceInclusion J hJ, u, s, rfl, rfl⟩
  rw [hpre]
  refine isClosed_iUnion_of_finite fun J => ?_
  have hK' : IsClosed (Set.ofPred (fun s : Delta (J.val.card - 1) =>
      Quot.mk (SSetRel A) ⟨J.val.card - 1, ⟨S.map (faceInclusion J.val J.property.1).op u, J.property.2⟩, s⟩ ∈ K)) := by
    have hcont : Continuous fun s : Delta (J.val.card - 1) =>
        Quot.mk (SSetRel A) ⟨J.val.card - 1, ⟨S.map (faceInclusion J.val J.property.1).op u, J.property.2⟩, s⟩ :=
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        (continuous_sigmaMk (i := (⟨S.map (faceInclusion J.val J.property.1).op u, J.property.2⟩ : A _⦋J.val.card - 1⦌))))
    exact hK.preimage hcont
  exact (hK'.isCompact.image (stdSimplex.continuous_map _)).isClosed

lemma realMap_mono_isClosedEmbedding {A B : SSet.{0}} (φ : A ⟶ B) [Mono φ] :
    Topology.IsClosedEmbedding (realMap φ) := by
  have heq : (realMap φ : Real A → Real B) =
      (realMap (SSet.Subcomplex.range φ).ι) ∘ (realHomeoOfIso (asIso (SSet.Subcomplex.toRange φ))) := by
    funext x
    change realMap φ x = realMap (SSet.Subcomplex.range φ).ι (realMap (SSet.Subcomplex.toRange φ) x)
    rw [← realMap_comp, SSet.Subcomplex.toRange_ι]
  rw [heq]
  exact (realMap_subcomplex_isClosedEmbedding _).comp (realHomeoOfIso _).isClosedEmbedding

lemma mem_range_realMap_subcomplex_iff {S : SSet.{0}} (A : S.Subcomplex) (x : Real S) :
    x ∈ Set.range (realMap A.ι) ↔ (canon x).2.1.val ∈ A.obj (Opposite.op ⦋(canon x).1⦌) := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [canon_realMap_subcomplex]
    exact (canon y).2.1.val.property
  · intro hx
    rcases hcx : canon x with ⟨m, v, t⟩
    rw [hcx] at hx
    let vA : A.toSSet.nonDegenerate m := ⟨⟨v.val, hx⟩, (A.mem_nonDegenerate_iff _).mpr v.property⟩
    refine ⟨ofCanon ⟨m, vA, t⟩, ?_⟩
    rw [← ofCanon_canon x, hcx]
    rfl

lemma realMap_preimage_iff {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) (z : Real M) :
    realMap q z ∈ Set.range (realMap A.ι) ↔ z ∈ Set.range (realMap (A.preimage q).ι) := by
  constructor
  · intro h
    rw [mem_range_realMap_subcomplex_iff]
    rcases hcz : canon z with ⟨m, v, t⟩
    have hz : z = Quot.mk (SSetRel M) ⟨m, v.val, t.val⟩ := by rw [← ofCanon_canon z, hcz]; rfl
    obtain ⟨d, σ, hσ, u, hu, hc⟩ := canon_realMap_of_intDelta q v.val t
    rw [← hz] at hc
    rw [mem_range_realMap_subcomplex_iff, hc] at h
    change q.app _ v.val ∈ A.obj _
    rw [hu]
    exact A.map σ.op h
  · rintro ⟨y, rfl⟩
    refine Quot.inductionOn y fun ⟨m, ⟨u, hu⟩, t⟩ => ?_
    refine ⟨Quot.mk (SSetRel A) ⟨m, ⟨q.app _ u, hu⟩, t⟩, rfl⟩

def realDeltaHomeo (k : ℕ) : Real Δ[k] ≃ₜ Delta k where
  toFun := Quot.lift (fun c => stdSimplex.map (SSet.stdSimplex.asOrderHom c.2.1) c.2.2) (by
    rintro _ _ ⟨m, n, f, u, t, rfl, rfl⟩
    change stdSimplex.map (SSet.stdSimplex.asOrderHom (Δ[k].map f.op u)) t =
      stdSimplex.map (SSet.stdSimplex.asOrderHom u) (stdSimplex.map f.toOrderHom t)
    rw [stdSimplex.map_comp_apply]
    rfl)
  invFun t := Quot.mk (SSetRel Δ[k]) ⟨k, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌), t⟩
  left_inv z := by
    refine Quot.inductionOn z fun ⟨m, u, t⟩ => ?_
    change Quot.mk (SSetRel Δ[k]) ⟨k, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌),
      stdSimplex.map (SSet.stdSimplex.asOrderHom u) t⟩ = Quot.mk (SSetRel Δ[k]) ⟨m, u, t⟩
    let f : ⦋m⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv u
    have hmap : Δ[k].map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = u := by
      apply SSet.stdSimplex.objEquiv.injective
      change f ≫ 𝟙 ⦋k⦌ = SSet.stdSimplex.objEquiv u
      simp [f]
    exact (Quot.sound ⟨m, k, f, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌), t,
      congrArg (fun x => (⟨m, x, t⟩ : SSetCells Δ[k])) hmap.symm, rfl⟩).symm
  right_inv t := by
    change stdSimplex.map (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))) t = t
    exact stdSimplex.map_id_apply t
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u =>
    stdSimplex.continuous_map (SSet.stdSimplex.asOrderHom u))
  continuous_invFun := continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_sigmaMk (i := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))))

lemma realDeltaHomeo_symm_apply_boundary (k : ℕ) (t : Delta k) :
    (realDeltaHomeo k).symm t ∈ Set.range (realMap (∂Δ[k]).ι) ↔ ∃ i : Fin (k + 1), t.val i = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hEq := congrArg (realDeltaHomeo k) hx
    rw [(realDeltaHomeo k).apply_symm_apply] at hEq
    rw [← hEq]
    refine Quot.inductionOn x fun ⟨m, ⟨u, hu⟩, s⟩ => ?_
    change ∃ i : Fin (k + 1), (stdSimplex.map (SSet.stdSimplex.asOrderHom u) s).val i = 0
    have hns : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom u) := hu
    dsimp only [Function.Surjective] at hns
    push Not at hns
    obtain ⟨j, hj⟩ := hns
    exact ⟨j, map_apply_eq_zero_of_notMem_range _ s j (fun ⟨i, hi⟩ => hj i hi)⟩
  · rintro ⟨j, hj⟩
    let J := suppFinset t
    have hJ : J.Nonempty := suppFinset_nonempty t
    let ι := faceInclusion J hJ
    let s := suppPt t
    have hjnot : j ∉ Set.range ι.toOrderHom := by
      rw [range_faceInclusion, Finset.mem_coe]
      simp [J, suppFinset, hj]
    let u : Δ[k] _⦋J.card - 1⦌ := SSet.stdSimplex.objEquiv.symm ι
    have hu : u ∈ (∂Δ[k]).obj (Opposite.op ⦋J.card - 1⦌) := by
      change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom u)
      intro hsurj
      exact hjnot (hsurj j)
    refine ⟨Quot.mk (SSetRel (∂Δ[k])) ⟨J.card - 1, ⟨u, hu⟩, s.val⟩, ?_⟩
    apply (realDeltaHomeo k).injective
    rw [(realDeltaHomeo k).apply_symm_apply]
    exact map_suppMap_suppPt t

def realBoundaryHomeo (k : ℕ) : Real (∂Δ[k]) ≃ₜ BoundDelta k := by
  have hemb : Topology.IsClosedEmbedding ((realDeltaHomeo k) ∘ (realMap (∂Δ[k]).ι)) :=
    (realDeltaHomeo k).isClosedEmbedding.comp (realMap_subcomplex_isClosedEmbedding _)
  let f : Real (∂Δ[k]) → BoundDelta k := fun x =>
    ⟨realDeltaHomeo k (realMap (∂Δ[k]).ι x), by
      rw [← realDeltaHomeo_symm_apply_boundary, (realDeltaHomeo k).symm_apply_apply]
      exact ⟨x, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h => hemb.injective (congrArg Subtype.val h), fun ⟨t, ht⟩ => ?_⟩
    obtain ⟨x, hx⟩ := (realDeltaHomeo_symm_apply_boundary k t).mpr ht
    refine ⟨x, Subtype.ext ?_⟩
    have := congrArg (realDeltaHomeo k) hx
    rwa [(realDeltaHomeo k).apply_symm_apply] at this
  have hsub_ind : Topology.IsInducing (Subtype.val : BoundDelta k → Delta k) := ⟨rfl⟩
  have hf_ind : Topology.IsInducing f := hsub_ind.of_comp_iff.mp hemb.isInducing
  exact (Equiv.ofBijective f hf_bij).toHomeomorphOfIsInducing hf_ind

lemma realBoundaryHomeo_val (k : ℕ) (x : Real (∂Δ[k])) :
    (realBoundaryHomeo k x).val = realDeltaHomeo k (realMap (∂Δ[k]).ι x) := rfl

lemma realMap_boundary_symm (k : ℕ) (t : BoundDelta k) :
    realMap (∂Δ[k]).ι ((realBoundaryHomeo k).symm t) = (realDeltaHomeo k).symm t.val := by
  apply (realDeltaHomeo k).injective
  rw [(realDeltaHomeo k).apply_symm_apply, ← realBoundaryHomeo_val, (realBoundaryHomeo k).apply_symm_apply]

instance compactSpace_real_of_finite (X : SSet.{0}) [X.Finite] : CompactSpace (Real X) := by
  let f : (Σ s : X.N, Delta s.dim) → Real X := fun ⟨s, t⟩ =>
    Quot.mk (SSetRel X) ⟨s.dim, s.simplex, t⟩
  have hf_cont : Continuous f :=
    continuous_sigma fun s => continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_sigmaMk (i := s.simplex)))
  have hf_surj : Function.Surjective f := fun x => by
    rcases hcx : canon x with ⟨m, v, t⟩
    refine ⟨⟨SSet.N.mk v.val v.property, t.val⟩, ?_⟩
    change ofCanon ⟨m, v, t⟩ = x
    rw [← hcx, ofCanon_canon]
  haveI : CompactSpace (Σ s : X.N, Delta s.dim) := inferInstance
  exact isCompact_univ_iff.mp (hf_surj.range_eq ▸ isCompact_range hf_cont)

-- Part 2: Monotone map uniqueness on IntDelta, Eilenberg-Zilber product homeomorphism, pullback homeomorphism

lemma cumsum_stdSimplex_map {r d : ℕ} (f : Fin (r + 1) →o Fin (d + 1)) (w : Delta r)
    (j : Fin (d + 1)) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin (d + 1) => b ≤ j), (stdSimplex.map f w).val b =
    ∑ a ∈ Finset.univ.filter (fun a : Fin (r + 1) => f a ≤ j), w.val a := by
  simp_rw [map_apply_val]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun a : Fin (r + 1) => f a ≤ j))
    (t := Finset.univ.filter (fun b : Fin (d + 1) => b ≤ j)) (g := fun a => f a)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨fun h => ⟨h.symm ▸ hb, h⟩, fun h => h.2⟩

lemma orderHom_eq_of_stdSimplex_map_eq {r d : ℕ} (f g : Fin (r + 1) →o Fin (d + 1))
    (w : IntDelta r) (h : stdSimplex.map f w.val = stdSimplex.map g w.val) : f = g := by
  have hle : ∀ (j : Fin (d + 1)) (a : Fin (r + 1)), f a ≤ j ↔ g a ≤ j := by
    intro j
    have hsum : ∑ a ∈ Finset.univ.filter (fun a => f a ≤ j), w.val.val a =
        ∑ a ∈ Finset.univ.filter (fun a => g a ≤ j), w.val.val a := by
      rw [← cumsum_stdSimplex_map f w.val j, ← cumsum_stdSimplex_map g w.val j, h]
    let Sf := Finset.univ.filter (fun a : Fin (r + 1) => f a ≤ j)
    let Sg := Finset.univ.filter (fun a : Fin (r + 1) => g a ≤ j)
    have hsub : Sf ⊆ Sg ∨ Sg ⊆ Sf := by
      by_cases h1 : ∀ a ∈ Sf, a ∈ Sg
      · exact Or.inl h1
      · push Not at h1
        obtain ⟨a₀, ha₀f, ha₀g⟩ := h1
        right
        intro a ha
        simp only [Sf, Sg, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀f ha₀g ha ⊢
        have hlt : a < a₀ := by
          by_contra hge
          push Not at hge
          exact ha₀g ((g.monotone hge).trans ha)
        exact (f.monotone hlt.le).trans ha₀f
    have hSfSg : Sf = Sg := by
      rcases hsub with hsub | hsub
      · by_contra hne
        have hss : Sf ⊂ Sg := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        obtain ⟨a, haSg, haSf⟩ := Finset.exists_of_ssubset hss
        have hadd := Finset.sum_sdiff hsub (f := fun x => w.val.val x)
        have hpos : 0 < ∑ x ∈ Sg \ Sf, w.val.val x :=
          lt_of_lt_of_le (w.property a)
            (Finset.single_le_sum (fun x _ => w.val.property.1 x) (Finset.mem_sdiff.mpr ⟨haSg, haSf⟩))
        linarith
      · by_contra hne
        have hss : Sg ⊂ Sf := ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
        obtain ⟨a, haSf, haSg⟩ := Finset.exists_of_ssubset hss
        have hadd := Finset.sum_sdiff hsub (f := fun x => w.val.val x)
        have hpos : 0 < ∑ x ∈ Sf \ Sg, w.val.val x :=
          lt_of_lt_of_le (w.property a)
            (Finset.single_le_sum (fun x _ => w.val.property.1 x) (Finset.mem_sdiff.mpr ⟨haSf, haSg⟩))
        linarith
    intro a
    have := Finset.ext_iff.mp hSfSg a
    simpa only [Sf, Sg, Finset.mem_filter, Finset.mem_univ, true_and] using this
  ext a
  apply le_antisymm
  · exact (hle (g a) a).mpr le_rfl
  · exact (hle (f a) a).mp le_rfl

lemma prod_exists_simplex {X Y : SSet.{0}} {m : ℕ} (u : X _⦋m⦌) (v : Y _⦋m⦌) :
    ∃ w : (X ⨯ Y) _⦋m⦌,
      (Limits.prod.fst : X ⨯ Y ⟶ X).app _ w = u ∧
      (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ w = v := by
  let sw : Δ[m] ⟶ X ⨯ Y := Limits.prod.lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm v)
  refine ⟨SSet.yonedaEquiv sw, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw]; rw [Limits.prod.lift_fst]; exact SSet.yonedaEquiv.apply_symm_apply u
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw]; rw [Limits.prod.lift_snd]; exact SSet.yonedaEquiv.apply_symm_apply v

lemma prod_simplex_ext {X Y : SSet.{0}} {m : ℕ} {w₁ w₂ : (X ⨯ Y) _⦋m⦌}
    (h1 : (Limits.prod.fst : X ⨯ Y ⟶ X).app _ w₁ = (Limits.prod.fst : X ⨯ Y ⟶ X).app _ w₂)
    (h2 : (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ w₁ = (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ w₂) :
    w₁ = w₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply Limits.prod.hom_ext
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h1
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h2

lemma pullback_exists_simplex {M X B : SSet.{0}} (q : M ⟶ B) (φ : X ⟶ B)
    {m : ℕ} (u : M _⦋m⦌) (v : X _⦋m⦌) (h : q.app _ u = φ.app _ v) :
    ∃ w : (Limits.pullback q φ) _⦋m⦌,
      (Limits.pullback.fst q φ).app _ w = u ∧ (Limits.pullback.snd q φ).app _ w = v := by
  let su : Δ[m] ⟶ M := SSet.yonedaEquiv.symm u
  let sv : Δ[m] ⟶ X := SSet.yonedaEquiv.symm v
  have hcomm : su ≫ q = sv ≫ φ := by
    apply SSet.yonedaEquiv.injective
    simpa [su, sv, SSet.yonedaEquiv_comp] using h
  let sw : Δ[m] ⟶ Limits.pullback q φ := Limits.pullback.lift su sv hcomm
  refine ⟨SSet.yonedaEquiv sw, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw, su]; rw [Limits.pullback.lift_fst]; exact SSet.yonedaEquiv.apply_symm_apply u
  · rw [← SSet.yonedaEquiv_comp]; dsimp only [sw, sv]; rw [Limits.pullback.lift_snd]; exact SSet.yonedaEquiv.apply_symm_apply v

lemma pullback_simplex_ext {M X B : SSet.{0}} (q : M ⟶ B) (φ : X ⟶ B)
    {m : ℕ} {w₁ w₂ : (Limits.pullback q φ) _⦋m⦌}
    (h1 : (Limits.pullback.fst q φ).app _ w₁ = (Limits.pullback.fst q φ).app _ w₂)
    (h2 : (Limits.pullback.snd q φ).app _ w₁ = (Limits.pullback.snd q φ).app _ w₂) :
    w₁ = w₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h1
  · apply SSet.yonedaEquiv.injective; simpa [SSet.yonedaEquiv_comp] using h2

def cumsum {k : ℕ} (t : Delta k) (i : Fin (k + 1)) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i), t.val a

lemma cumsum_strictMono {k : ℕ} (t : IntDelta k) : StrictMono (cumsum t.val) := by
  intro i j hij
  dsimp only [cumsum]
  have hsub : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i) ⊆
      Finset.univ.filter (fun a : Fin (k + 1) => a ≤ j) := by
    intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.trans hij.le
  have hadd := Finset.sum_sdiff hsub (f := fun a => t.val.val a)
  have hpos : 0 < ∑ a ∈ (Finset.univ.filter (fun a : Fin (k + 1) => a ≤ j)) \
      (Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i)), t.val.val a := by
    refine lt_of_lt_of_le (t.property j) (Finset.single_le_sum (fun a _ => t.val.property.1 a) ?_)
    simp [not_le.mpr hij]
  linarith

lemma cumsum_last {k : ℕ} (t : Delta k) : cumsum t (Fin.last k) = 1 := by
  dsimp only [cumsum]
  have hf : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ Fin.last k) = Finset.univ := by
    ext a; simp [Fin.le_last]
  rw [hf, t.property.2]

lemma cumsum_pos {k : ℕ} (t : IntDelta k) (i : Fin (k + 1)) : 0 < cumsum t.val i := by
  dsimp only [cumsum]
  exact lt_of_lt_of_le (t.property i)
    (Finset.single_le_sum (fun a _ => t.val.property.1 a) (by simp))

lemma cumsum_succ {k : ℕ} (t : Delta k) (i : Fin k) :
    cumsum t i.succ = cumsum t i.castSucc + t.val i.succ := by
  dsimp only [cumsum]
  have hset : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i.succ) =
      insert i.succ (Finset.univ.filter (fun a : Fin (k + 1) => a ≤ i.castSucc)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_iff_val_le_val,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp [Fin.le_iff_val_le_val]

lemma cumsum_zero {k : ℕ} (t : Delta k) : cumsum t 0 = t.val 0 := by
  dsimp only [cumsum]
  have hset : Finset.univ.filter (fun a : Fin (k + 1) => a ≤ (0 : Fin (k + 1))) = {0} := by
    ext a; simp [Fin.le_zero_iff]
  rw [hset, Finset.sum_singleton]

lemma eq_of_cumsum_eq {k : ℕ} {t₁ t₂ : Delta k} (h : ∀ i, cumsum t₁ i = cumsum t₂ i) : t₁ = t₂ := by
  apply Subtype.ext; funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have := h 0; rwa [cumsum_zero, cumsum_zero] at this
  · have h1 := h j.succ
    have h2 := h j.castSucc
    rw [cumsum_succ, cumsum_succ] at h1
    linarith

def realProdMap (X Y : SSet.{0}) : C(Real (X ⨯ Y), Real X × Real Y) :=
  (realMap Limits.prod.fst).prodMk (realMap Limits.prod.snd)

lemma realProdMap_bijective (X Y : SSet.{0}) : Function.Bijective (realProdMap X Y) := by
  constructor
  · intro z₁ z₂ hz
    have hfst : realMap Limits.prod.fst z₁ = realMap Limits.prod.fst z₂ := congrArg Prod.fst hz
    have hsnd : realMap Limits.prod.snd z₁ = realMap Limits.prod.snd z₂ := congrArg Prod.snd hz
    apply (canonEquiv (X ⨯ Y)).injective
    rcases hz1 : canon z₁ with ⟨r₁, x₁, w₁⟩
    rcases hz2 : canon z₂ with ⟨r₂, x₂, w₂⟩
    have hz1_eq : z₁ = Quot.mk (SSetRel (X ⨯ Y)) ⟨r₁, x₁.val, w₁.val⟩ := by
      rw [← ofCanon_canon z₁, hz1]; rfl
    have hz2_eq : z₂ = Quot.mk (SSetRel (X ⨯ Y)) ⟨r₂, x₂.val, w₂.val⟩ := by
      rw [← ofCanon_canon z₂, hz2]; rfl
    obtain ⟨p₁, α₁, hα₁, u₁, hu₁, hcf₁⟩ := canon_realMap_of_intDelta (Limits.prod.fst : X ⨯ Y ⟶ X) x₁.val w₁
    obtain ⟨q₁, β₁, hβ₁, v₁, hv₁, hcs₁⟩ := canon_realMap_of_intDelta (Limits.prod.snd : X ⨯ Y ⟶ Y) x₁.val w₁
    obtain ⟨p₂, α₂, hα₂, u₂, hu₂, hcf₂⟩ := canon_realMap_of_intDelta (Limits.prod.fst : X ⨯ Y ⟶ X) x₂.val w₂
    obtain ⟨q₂, β₂, hβ₂, v₂, hv₂, hcs₂⟩ := canon_realMap_of_intDelta (Limits.prod.snd : X ⨯ Y ⟶ Y) x₂.val w₂
    rw [← hz1_eq] at hcf₁ hcs₁
    rw [← hz2_eq] at hcf₂ hcs₂
    have heqf : (⟨p₁, u₁, ⟨stdSimplex.map α₁.toOrderHom w₁.val, @map_intDelta_of_epi _ _ α₁ hα₁ w₁⟩⟩ : CanonPt X) =
        ⟨p₂, u₂, ⟨stdSimplex.map α₂.toOrderHom w₂.val, @map_intDelta_of_epi _ _ α₂ hα₂ w₂⟩⟩ :=
      hcf₁.symm.trans ((congrArg canon hfst).trans hcf₂)
    have heqs : (⟨q₁, v₁, ⟨stdSimplex.map β₁.toOrderHom w₁.val, @map_intDelta_of_epi _ _ β₁ hβ₁ w₁⟩⟩ : CanonPt Y) =
        ⟨q₂, v₂, ⟨stdSimplex.map β₂.toOrderHom w₂.val, @map_intDelta_of_epi _ _ β₂ hβ₂ w₂⟩⟩ :=
      hcs₁.symm.trans ((congrArg canon hsnd).trans hcs₂)
    have hp : p₁ = p₂ := congrArg Sigma.fst heqf
    have hq : q₁ = q₂ := congrArg Sigma.fst heqs
    subst hp; subst hq
    have hpf := eq_of_heq (Sigma.mk.inj_iff.mp heqf).2
    have hps := eq_of_heq (Sigma.mk.inj_iff.mp heqs).2
    have hu_eq : u₁ = u₂ := congrArg Prod.fst hpf
    have hv_eq : v₁ = v₂ := congrArg Prod.fst hps
    have ht_eq : stdSimplex.map α₁.toOrderHom w₁.val = stdSimplex.map α₂.toOrderHom w₂.val :=
      congrArg (fun p => p.2.val) hpf
    have hs_eq : stdSimplex.map β₁.toOrderHom w₁.val = stdSimplex.map β₂.toOrderHom w₂.val :=
      congrArg (fun p => p.2.val) hps
    subst hu_eq; subst hv_eq
    let t : Delta p₁ := stdSimplex.map α₁.toOrderHom w₁.val
    let s : Delta q₁ := stdSimplex.map β₁.toOrderHom w₁.val
    have hrange_eq : ∀ {r : ℕ} (x : (X ⨯ Y).nonDegenerate r) (w : IntDelta r)
        (α : ⦋r⦌ ⟶ ⦋p₁⦌) (_ : Epi α) (β : ⦋r⦌ ⟶ ⦋q₁⦌) (_ : Epi β),
        (Limits.prod.fst : X ⨯ Y ⟶ X).app _ x.val = X.map α.op u₁.val →
        (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ x.val = Y.map β.op v₁.val →
        stdSimplex.map α.toOrderHom w.val = t →
        stdSimplex.map β.toOrderHom w.val = s →
        Finset.univ.image (cumsum w.val) =
          Finset.univ.image (cumsum t) ∪ Finset.univ.image (cumsum s) := by
      intro r x w α hα β hβ hxf hxs hwt hws
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨ℓ, rfl⟩
        by_cases hlast : ℓ = Fin.last r
        · left; refine ⟨Fin.last p₁, ?_⟩; rw [hlast, cumsum_last, cumsum_last]
        · have hlt : ℓ.val < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.isLt) (fun h => hlast (Fin.ext h))
          let ℓ' : Fin r := ⟨ℓ.val, hlt⟩
          have hℓ_eq : ℓ = ℓ'.castSucc := Fin.ext rfl
          have hne : α.toOrderHom ℓ'.castSucc ≠ α.toOrderHom ℓ'.succ ∨
              β.toOrderHom ℓ'.castSucc ≠ β.toOrderHom ℓ'.succ := by
            by_contra hboth
            push Not at hboth
            rcases hboth with ⟨ha_eq, hb_eq⟩
            cases r with
            | zero => exact Nat.not_lt_zero _ hlt
            | succ r' =>
              let α' : ⦋r'⦌ ⟶ ⦋p₁⦌ := SimplexCategory.δ ℓ'.succ ≫ α
              let β' : ⦋r'⦌ ⟶ ⦋q₁⦌ := SimplexCategory.δ ℓ'.succ ≫ β
              have hfac_aux : ∀ {d : ℕ} (f : ⦋r' + 1⦌ ⟶ ⦋d⦌),
                  f.toOrderHom ℓ'.castSucc = f.toOrderHom ℓ'.succ →
                  SimplexCategory.σ ℓ' ≫ (SimplexCategory.δ ℓ'.succ ≫ f) = f := by
                intro d f hfeq
                apply SimplexCategory.Hom.ext; ext a
                change (f.toOrderHom (ℓ'.succ.succAbove (ℓ'.predAbove a))).val = (f.toOrderHom a).val
                by_cases h1 : a ≤ ℓ'.castSucc
                · rw [Fin.predAbove_of_le_castSucc _ _ h1,
                    Fin.succAbove_castPred_of_lt _ _ (lt_of_le_of_lt h1 (Fin.castSucc_lt_succ (i := ℓ')))]
                · push Not at h1
                  by_cases h2 : a = ℓ'.succ
                  · subst h2
                    rw [Fin.predAbove_succ_self,
                      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := ℓ')), hfeq]
                  · have hgt : ℓ'.succ < a := lt_of_le_of_ne
                      (Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp h1)))
                      (Ne.symm h2)
                    rw [Fin.predAbove_of_castSucc_lt _ _ h1, Fin.succAbove_pred_of_lt _ _ hgt]
              have hα_fac : SimplexCategory.σ ℓ' ≫ α' = α := hfac_aux α ha_eq
              have hβ_fac : SimplexCategory.σ ℓ' ≫ β' = β := hfac_aux β hb_eq
              obtain ⟨y, hy1, hy2⟩ := prod_exists_simplex (X.map α'.op u₁.val) (Y.map β'.op v₁.val)
              have hxdeg : (X ⨯ Y).map (SimplexCategory.σ ℓ').op y = x.val := by
                apply prod_simplex_ext
                · rw [← ConcreteCategory.comp_apply, (Limits.prod.fst : X ⨯ Y ⟶ X).naturality, ConcreteCategory.comp_apply, hy1,
                    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hα_fac, hxf]
                · rw [← ConcreteCategory.comp_apply, (Limits.prod.snd : X ⨯ Y ⟶ Y).naturality, ConcreteCategory.comp_apply, hy2,
                    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hβ_fac, hxs]
              exact x.property ⟨r', Nat.lt_succ_self r', SimplexCategory.σ ℓ', y, hxdeg⟩
          rcases hne with ha_ne | hb_ne
          · left
            refine ⟨α.toOrderHom ℓ, ?_⟩
            rw [← hwt]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ha
              by_contra hgt; push Not at hgt
              have hge : ℓ'.succ ≤ a := by
                rw [hℓ_eq] at hgt
                exact Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
              have h1 : α.toOrderHom ℓ'.castSucc ≤ α.toOrderHom ℓ'.succ := α.toOrderHom.monotone (Fin.castSucc_lt_succ (i := ℓ')).le
              have h2 : α.toOrderHom ℓ'.succ ≤ α.toOrderHom a := α.toOrderHom.monotone hge
              rw [hℓ_eq] at ha
              exact ha_ne (le_antisymm h1 (h2.trans ha))
            · intro ha; exact α.toOrderHom.monotone ha
          · right
            refine ⟨β.toOrderHom ℓ, ?_⟩
            rw [← hws]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
            congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ha
              by_contra hgt; push Not at hgt
              have hge : ℓ'.succ ≤ a := by
                rw [hℓ_eq] at hgt
                exact Fin.le_def.mpr (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
              have h1 : β.toOrderHom ℓ'.castSucc ≤ β.toOrderHom ℓ'.succ := β.toOrderHom.monotone (Fin.castSucc_lt_succ (i := ℓ')).le
              have h2 : β.toOrderHom ℓ'.succ ≤ β.toOrderHom a := β.toOrderHom.monotone hge
              rw [hℓ_eq] at ha
              exact hb_ne (le_antisymm h1 (h2.trans ha))
            · intro ha; exact β.toOrderHom.monotone ha
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · have hsurj := SimplexCategory.epi_iff_surjective.mp hα
          let S_i := Finset.univ.filter (fun a : Fin (r + 1) => α.toOrderHom a ≤ i)
          have hne : S_i.Nonempty := by
            obtain ⟨a, ha⟩ := hsurj i
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.le⟩⟩
          let ℓ := S_i.max' hne
          refine ⟨ℓ, ?_⟩
          rw [← hwt]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            exact (α.toOrderHom.monotone ha).trans (Finset.mem_filter.mp (Finset.max'_mem S_i hne)).2
          · intro ha
            exact Finset.le_max' S_i a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        · have hsurj := SimplexCategory.epi_iff_surjective.mp hβ
          let S_j := Finset.univ.filter (fun a : Fin (r + 1) => β.toOrderHom a ≤ j)
          have hne : S_j.Nonempty := by
            obtain ⟨a, ha⟩ := hsurj j
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.le⟩⟩
          let ℓ := S_j.max' hne
          refine ⟨ℓ, ?_⟩
          rw [← hws]; dsimp only [cumsum]; rw [cumsum_stdSimplex_map]
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ha
            exact (β.toOrderHom.monotone ha).trans (Finset.mem_filter.mp (Finset.max'_mem S_j hne)).2
          · intro ha
            exact Finset.le_max' S_j a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    have h1 := hrange_eq x₁ w₁ α₁ hα₁ β₁ hβ₁ hu₁ hv₁ rfl rfl
    have h2 := hrange_eq x₂ w₂ α₂ hα₂ β₂ hβ₂ hu₂ hv₂ ht_eq.symm hs_eq.symm
    have himg : Finset.univ.image (cumsum w₁.val) = Finset.univ.image (cumsum w₂.val) := h1.trans h2.symm
    have hr : r₁ = r₂ := by
      have c1 := Finset.card_image_of_injective Finset.univ (cumsum_strictMono w₁).injective
      have c2 := Finset.card_image_of_injective Finset.univ (cumsum_strictMono w₂).injective
      simp only [Finset.card_univ, Fintype.card_fin] at c1 c2
      exact Nat.succ.inj (c1.symm.trans ((congrArg Finset.card himg).trans c2))
    subst hr
    have hcs_eq : cumsum w₁.val = cumsum w₂.val := by
      refine (StrictMono.range_inj (cumsum_strictMono w₁) (cumsum_strictMono w₂)).mp ?_
      ext y
      have := Finset.ext_iff.mp himg y
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using this
    have hw_eq : w₁ = w₂ := Subtype.ext (eq_of_cumsum_eq (congrFun hcs_eq))
    subst hw_eq
    have hα_eq : α₁ = α₂ := by
      apply SimplexCategory.Hom.ext
      exact orderHom_eq_of_stdSimplex_map_eq α₁.toOrderHom α₂.toOrderHom w₁ ht_eq
    have hβ_eq : β₁ = β₂ := by
      apply SimplexCategory.Hom.ext
      exact orderHom_eq_of_stdSimplex_map_eq β₁.toOrderHom β₂.toOrderHom w₁ hs_eq
    subst hα_eq; subst hβ_eq
    have hx_eq : x₁ = x₂ := Subtype.ext (prod_simplex_ext (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm))
    subst hx_eq
    change canon z₁ = canon z₂
    rw [hz1, hz2]
  · rintro ⟨a, b⟩
    rcases hca : canon a with ⟨p, u, t⟩
    rcases hcb : canon b with ⟨q, v, s⟩
    let C : Finset ℝ := Finset.univ.image (cumsum t.val) ∪ Finset.univ.image (cumsum s.val)
    have hCne : C.Nonempty := ⟨1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last p, Finset.mem_univ _, cumsum_last t.val⟩)⟩
    let r : ℕ := C.card - 1
    have hrc : C.card = r + 1 := (Nat.sub_add_cancel hCne.card_pos).symm
    let emb : Fin (r + 1) ↪o ℝ := C.orderEmbOfFin hrc
    have hemb_mem : ∀ ℓ : Fin (r + 1), emb ℓ ∈ C := fun ℓ => Finset.orderEmbOfFin_mem C hrc ℓ
    have hemb_pos : ∀ ℓ : Fin (r + 1), 0 < emb ℓ := fun ℓ => by
      rcases Finset.mem_union.mp (hemb_mem ℓ) with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; rw [← hi]; exact cumsum_pos t i
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; rw [← hj]; exact cumsum_pos s j
    have hemb_le_one : ∀ ℓ : Fin (r + 1), emb ℓ ≤ 1 := fun ℓ => by
      rcases Finset.mem_union.mp (hemb_mem ℓ) with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        rw [← hi, ← cumsum_last t.val]; exact (cumsum_strictMono t).monotone (Fin.le_last i)
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        rw [← hj, ← cumsum_last s.val]; exact (cumsum_strictMono s).monotone (Fin.le_last j)
    have hemb_last : emb (Fin.last r) = 1 := by
      apply le_antisymm (hemb_le_one _)
      have h1mem : (1 : ℝ) ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last p, Finset.mem_univ _, cumsum_last t.val⟩)
      obtain ⟨ℓ, hℓ⟩ := h1mem
      rw [← hℓ]
      exact emb.monotone (Fin.le_last ℓ)
    let wFun : Fin (r + 1) → ℝ := fun ℓ =>
      Fin.cases (emb 0) (fun j => emb j.succ - emb j.castSucc) ℓ
    have hw_pos : ∀ ℓ : Fin (r + 1), 0 < wFun ℓ := fun ℓ => by
      refine Fin.cases ?_ (fun j => ?_) ℓ
      · simpa [wFun] using hemb_pos 0
      · simp only [wFun, Fin.cases_succ, sub_pos]
        exact emb.strictMono (Fin.castSucc_lt_succ (i := j))
    have hw_cumsum : ∀ ℓ : Fin (r + 1),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (r + 1) => a ≤ ℓ), wFun a = emb ℓ := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero =>
        have hset : Finset.univ.filter (fun a : Fin (r + 1) => a ≤ (0 : Fin (r + 1))) = {0} := by
          ext a; simp [Fin.le_zero_iff]
        rw [hset, Finset.sum_singleton]; rfl
      | succ j ih =>
        have hset : Finset.univ.filter (fun a : Fin (r + 1) => a ≤ j.succ) =
            insert j.succ (Finset.univ.filter (fun a : Fin (r + 1) => a ≤ j.castSucc)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
          omega
        rw [hset, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), ih]
        simp only [wFun, Fin.cases_succ]; ring
    have hw_sum : ∑ ℓ : Fin (r + 1), wFun ℓ = 1 := by
      have hf : Finset.univ.filter (fun a : Fin (r + 1) => a ≤ Fin.last r) = Finset.univ := by
        ext a; simp [Fin.le_last]
      rw [← hf, hw_cumsum, hemb_last]
    let w : IntDelta r := ⟨⟨wFun, fun ℓ => (hw_pos ℓ).le, hw_sum⟩, hw_pos⟩
    have hα_ex : ∀ ℓ : Fin (r + 1), (Finset.univ.filter (fun i : Fin (p + 1) => emb ℓ ≤ cumsum t.val i)).Nonempty :=
      fun ℓ => ⟨Fin.last p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cumsum_last]; exact hemb_le_one ℓ⟩⟩
    let αFun : Fin (r + 1) → Fin (p + 1) := fun ℓ =>
      (Finset.univ.filter (fun i : Fin (p + 1) => emb ℓ ≤ cumsum t.val i)).min' (hα_ex ℓ)
    have hα_le_iff : ∀ (ℓ : Fin (r + 1)) (i : Fin (p + 1)), αFun ℓ ≤ i ↔ emb ℓ ≤ cumsum t.val i := by
      intro ℓ i
      constructor
      · intro h
        exact (Finset.mem_filter.mp (Finset.min'_mem _ (hα_ex ℓ))).2.trans ((cumsum_strictMono t).monotone h)
      · intro h
        exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    let α : ⦋r⦌ ⟶ ⦋p⦌ := SimplexCategory.Hom.mk ⟨αFun, fun ℓ₁ ℓ₂ h =>
      (hα_le_iff ℓ₁ (αFun ℓ₂)).mpr ((emb.monotone h).trans ((hα_le_iff ℓ₂ (αFun ℓ₂)).mp le_rfl))⟩
    have hβ_ex : ∀ ℓ : Fin (r + 1), (Finset.univ.filter (fun j : Fin (q + 1) => emb ℓ ≤ cumsum s.val j)).Nonempty :=
      fun ℓ => ⟨Fin.last q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cumsum_last]; exact hemb_le_one ℓ⟩⟩
    let βFun : Fin (r + 1) → Fin (q + 1) := fun ℓ =>
      (Finset.univ.filter (fun j : Fin (q + 1) => emb ℓ ≤ cumsum s.val j)).min' (hβ_ex ℓ)
    have hβ_le_iff : ∀ (ℓ : Fin (r + 1)) (j : Fin (q + 1)), βFun ℓ ≤ j ↔ emb ℓ ≤ cumsum s.val j := by
      intro ℓ j
      constructor
      · intro h
        exact (Finset.mem_filter.mp (Finset.min'_mem _ (hβ_ex ℓ))).2.trans ((cumsum_strictMono s).monotone h)
      · intro h
        exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    let β : ⦋r⦌ ⟶ ⦋q⦌ := SimplexCategory.Hom.mk ⟨βFun, fun ℓ₁ ℓ₂ h =>
      (hβ_le_iff ℓ₁ (βFun ℓ₂)).mpr ((emb.monotone h).trans ((hβ_le_iff ℓ₂ (βFun ℓ₂)).mp le_rfl))⟩
    have hmap_α : stdSimplex.map α.toOrderHom w.val = t.val := by
      apply eq_of_cumsum_eq; intro i
      rw [cumsum, cumsum_stdSimplex_map]
      have hmem : cumsum t.val i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      obtain ⟨ℓ, hℓ⟩ := hmem
      have hfilt : Finset.univ.filter (fun a : Fin (r + 1) => α.toOrderHom a ≤ i) =
          Finset.univ.filter (fun a : Fin (r + 1) => a ≤ ℓ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change αFun a ≤ i ↔ a ≤ ℓ
        rw [hα_le_iff, ← hℓ, emb.le_iff_le]
      rw [hfilt]
      exact (hw_cumsum ℓ).trans hℓ
    have hmap_β : stdSimplex.map β.toOrderHom w.val = s.val := by
      apply eq_of_cumsum_eq; intro j
      rw [cumsum, cumsum_stdSimplex_map]
      have hmem : cumsum s.val j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      obtain ⟨ℓ, hℓ⟩ := hmem
      have hfilt : Finset.univ.filter (fun a : Fin (r + 1) => β.toOrderHom a ≤ j) =
          Finset.univ.filter (fun a : Fin (r + 1) => a ≤ ℓ) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change βFun a ≤ j ↔ a ≤ ℓ
        rw [hβ_le_iff, ← hℓ, emb.le_iff_le]
      rw [hfilt]
      exact (hw_cumsum ℓ).trans hℓ
    obtain ⟨xy, hxy1, hxy2⟩ := prod_exists_simplex (X.map α.op u.val) (Y.map β.op v.val)
    refine ⟨Quot.mk (SSetRel (X ⨯ Y)) ⟨r, xy, w.val⟩, Prod.ext ?_ ?_⟩
    · change Quot.mk (SSetRel X) ⟨r, (Limits.prod.fst : X ⨯ Y ⟶ X).app _ xy, w.val⟩ = a
      rw [hxy1, ← ofCanon_canon a, hca]
      exact (Quot.sound ⟨r, p, α, u.val, w.val, rfl, rfl⟩).trans
        (congrArg (fun t' : Delta p => Quot.mk (SSetRel X) ⟨p, u.val, t'⟩) hmap_α)
    · change Quot.mk (SSetRel Y) ⟨r, (Limits.prod.snd : X ⨯ Y ⟶ Y).app _ xy, w.val⟩ = b
      rw [hxy2, ← ofCanon_canon b, hcb]
      exact (Quot.sound ⟨r, q, β, v.val, w.val, rfl, rfl⟩).trans
        (congrArg (fun s' : Delta q => Quot.mk (SSetRel Y) ⟨q, v.val, s'⟩) hmap_β)

def prodIsoTensor (X Y : SSet.{0}) : X ⨯ Y ≅ MonoidalCategory.tensorObj X Y where
  hom := CartesianMonoidalCategory.lift Limits.prod.fst Limits.prod.snd
  inv := Limits.prod.lift (CartesianMonoidalCategory.fst X Y) (CartesianMonoidalCategory.snd X Y)
  hom_inv_id := Limits.prod.hom_ext
    (by rw [Category.assoc, Limits.prod.lift_fst]; simp)
    (by rw [Category.assoc, Limits.prod.lift_snd]; simp)
  inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
    (by simp [Limits.prod.lift_fst])
    (by simp [Limits.prod.lift_snd])

instance finite_prod_sset (X Y : SSet.{0}) [X.Finite] [Y.Finite] : (X ⨯ Y).Finite :=
  SSet.finite_of_iso (prodIsoTensor X Y).symm

instance t2Space_realDelta (k : ℕ) : T2Space (Real Δ[k]) :=
  (realDeltaHomeo k).isEmbedding.t2Space

instance t2Space_realBoundary (k : ℕ) : T2Space (Real (∂Δ[k])) :=
  (realBoundaryHomeo k).isEmbedding.t2Space

def realProdHomeoDelta (X : SSet.{0}) [X.Finite] [T2Space (Real X)] (m : ℕ) :
    Real (X ⨯ Δ[m]) ≃ₜ Real X × Real Δ[m] :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (realProdMap X Δ[m]) (realProdMap_bijective X Δ[m]))
    (realProdMap X Δ[m]).continuous

lemma continuous_prod_sigma {A : Type*} [TopologicalSpace A] {ι : Type*}
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] {C : Type*} [TopologicalSpace C]
    (f : A × (Σ i, B i) → C) (hf : ∀ i, Continuous fun p : A × B i => f (p.1, ⟨i, p.2⟩)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, ⟨i, b⟩⟩
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hmemU
  have hnhds : (fun p : A × B i => f (p.1, ⟨i, p.2⟩)) ⁻¹' U ∈ 𝓝 (a, b) :=
    (hU.preimage (hf i)).mem_nhds hmemU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨S, hS, T, hT, hST⟩ := hnhds
  obtain ⟨S', hS'_sub, hS'_open, ha_S'⟩ := mem_nhds_iff.mp hS
  obtain ⟨T', hT'_sub, hT'_open, hb_T'⟩ := mem_nhds_iff.mp hT
  have hSig_open : IsOpen (Sigma.mk i '' T' : Set (Σ j, B j)) := by
    rw [isOpen_sigma_iff]
    intro j
    by_cases hji : j = i
    · subst j
      have heq : Sigma.mk i ⁻¹' (Sigma.mk i '' T') = T' := by
        ext x; exact ⟨fun ⟨x', hx', h⟩ => (eq_of_heq (Sigma.mk.inj_iff.mp h).2) ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩
      rw [heq]; exact hT'_open
    · have heq : Sigma.mk j ⁻¹' (Sigma.mk i '' T') = ∅ := by
        ext x; exact ⟨fun ⟨_, _, h⟩ => hji (Sigma.mk.inj_iff.mp h).1.symm, False.elim⟩
      rw [heq]; exact isOpen_empty
  refine Filter.mem_of_superset ((hS'_open.prod hSig_open).mem_nhds ⟨ha_S', ⟨b, hb_T', rfl⟩⟩) ?_
  rintro ⟨a', ⟨j, b'⟩⟩ ⟨ha', ⟨b'', hb'', hEq⟩⟩
  have hji : j = i := (Sigma.mk.inj_iff.mp hEq).1.symm
  subst j
  have hb_eq : b' = b'' := (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2).symm
  subst b'
  exact @hST (a', b'') ⟨hS'_sub ha', hT'_sub hb''⟩

def realProdHomeo (X Y : SSet.{0}) [X.Finite] [T2Space (Real X)] :
    Real (X ⨯ Y) ≃ₜ Real X × Real Y := by
  let e : Real (X ⨯ Y) ≃ Real X × Real Y :=
    Equiv.ofBijective (realProdMap X Y) (realProdMap_bijective X Y)
  have hsymm_cont : Continuous e.symm := by
    haveI : LocallyCompactSpace (Real X) := inferInstance
    refine Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_quot_mk ?_
    refine continuous_prod_sigma _ fun m => ?_
    refine continuous_prod_sigma _ fun u => ?_
    let ψ : C(Real X × Delta m, Real (X ⨯ Y)) :=
      (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u))).comp
        ((⟨(realProdHomeoDelta X m).symm, (realProdHomeoDelta X m).symm.continuous⟩ :
          C(Real X × Real Δ[m], Real (X ⨯ Δ[m]))).comp
          (ContinuousMap.prodMap (ContinuousMap.id _)
            ⟨(realDeltaHomeo m).symm, (realDeltaHomeo m).symm.continuous⟩))
    have heq : (fun p : Real X × Delta m => e.symm (p.1, Quot.mk (SSetRel Y) ⟨m, u, p.2⟩)) = ψ := by
      funext ⟨x, t⟩
      apply e.injective
      rw [e.apply_symm_apply]
      change (x, Quot.mk (SSetRel Y) ⟨m, u, t⟩) =
        realProdMap X Y (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u))
          ((realProdHomeoDelta X m).symm (x, (realDeltaHomeo m).symm t)))
      let z := (realProdHomeoDelta X m).symm (x, (realDeltaHomeo m).symm t)
      have hz : realProdMap X Δ[m] z = (x, (realDeltaHomeo m).symm t) :=
        (realProdHomeoDelta X m).apply_symm_apply _
      apply Prod.ext
      · change x = realMap Limits.prod.fst (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u)) z)
        rw [← realMap_comp, Limits.prod.map_fst, realMap_comp, realMap_id]
        exact (congrArg Prod.fst hz).symm
      · change Quot.mk (SSetRel Y) ⟨m, u, t⟩ =
          realMap Limits.prod.snd (realMap (Limits.prod.map (𝟙 X) (SSet.yonedaEquiv.symm u)) z)
        rw [← realMap_comp, Limits.prod.map_snd, realMap_comp]
        have hs : realMap Limits.prod.snd z = (realDeltaHomeo m).symm t := congrArg Prod.snd hz
        rw [hs]
        change Quot.mk (SSetRel Y) ⟨m, u, t⟩ =
          Quot.mk (SSetRel Y) ⟨m, (SSet.yonedaEquiv.symm u).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)), t⟩
        congr 2
        have h1 : (SSet.yonedaEquiv.symm u).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) =
            Y.map (𝟙 ⦋m⦌).op u := SSet.yonedaEquiv_symm_app_objEquiv_symm u (𝟙 ⦋m⦌)
        rw [h1]; simp
    rw [heq]
    exact ψ.continuous
  exact
    { toEquiv := e
      continuous_toFun := (realProdMap X Y).continuous
      continuous_invFun := hsymm_cont }

lemma realProdHomeo_apply (X Y : SSet.{0}) [X.Finite] [T2Space (Real X)] (z : Real (X ⨯ Y)) :
    realProdHomeo X Y z = (realMap Limits.prod.fst z, realMap Limits.prod.snd z) := rfl

def realPullbackHomeo {M X A : SSet.{0}} [X.Finite] [T2Space (Real X)] (q : M ⟶ A) (φ : X ⟶ A) :
    Real (Limits.pullback q φ) ≃ₜ {p : Real X × Real M // realMap φ p.1 = realMap q p.2} := by
  let ι : Limits.pullback q φ ⟶ X ⨯ M :=
    Limits.prod.lift (Limits.pullback.snd q φ) (Limits.pullback.fst q φ)
  have hι_mono : Mono ι := ⟨fun {Z} f g h => by
    apply Limits.pullback.hom_ext
    · have h1 := congrArg (· ≫ Limits.prod.snd) h
      dsimp only [ι] at h1
      rw [Category.assoc, Category.assoc, Limits.prod.lift_snd] at h1
      exact h1
    · have h1 := congrArg (· ≫ Limits.prod.fst) h
      dsimp only [ι] at h1
      rw [Category.assoc, Category.assoc, Limits.prod.lift_fst] at h1
      exact h1⟩
  have hcomp_emb : Topology.IsClosedEmbedding ((realProdHomeo X M) ∘ (realMap ι)) :=
    (realProdHomeo X M).isClosedEmbedding.comp (realMap_mono_isClosedEmbedding ι)
  have hcomp_eq : ∀ z : Real (Limits.pullback q φ),
      (realProdHomeo X M) (realMap ι z) =
        (realMap (Limits.pullback.snd q φ) z, realMap (Limits.pullback.fst q φ) z) := by
    intro z
    rw [realProdHomeo_apply, ← realMap_comp, ← realMap_comp]
    dsimp only [ι]
    rw [Limits.prod.lift_fst, Limits.prod.lift_snd]
  let f : Real (Limits.pullback q φ) → {p : Real X × Real M // realMap φ p.1 = realMap q p.2} :=
    fun z => ⟨(realMap (Limits.pullback.snd q φ) z, realMap (Limits.pullback.fst q φ) z), by
      rw [← realMap_comp, ← realMap_comp, Limits.pullback.condition]⟩
  have hf_val : Subtype.val ∘ f = (realProdHomeo X M) ∘ (realMap ι) := by
    funext z; exact (hcomp_eq z).symm
  have hsub_ind : Topology.IsInducing
      (Subtype.val : {p : Real X × Real M // realMap φ p.1 = realMap q p.2} → Real X × Real M) := ⟨rfl⟩
  have hf_ind : Topology.IsInducing f :=
    hsub_ind.of_comp_iff.mp (hf_val.symm ▸ hcomp_emb.isInducing)
  have hf_inj : Function.Injective f := fun z₁ z₂ h =>
    hcomp_emb.injective (by rw [← hf_val]; exact congrArg Subtype.val h)
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨u, y⟩, huy⟩
    let w : Real (X ⨯ M) := (realProdHomeo X M).symm (u, y)
    have hw_prod : realProdHomeo X M w = (u, y) := (realProdHomeo X M).apply_symm_apply (u, y)
    rcases hcw : canon w with ⟨r, xy, t⟩
    have hw_eq : w = Quot.mk (SSetRel (X ⨯ M)) ⟨r, xy.val, t.val⟩ := by
      rw [← ofCanon_canon w, hcw]; rfl
    let xr : X _⦋r⦌ := (Limits.prod.fst : X ⨯ M ⟶ X).app _ xy.val
    let mr : M _⦋r⦌ := (Limits.prod.snd : X ⨯ M ⟶ M).app _ xy.val
    have hu_eq : u = Quot.mk (SSetRel X) ⟨r, xr, t.val⟩ := by
      have h : (realProdHomeo X M w).1 = u := congrArg Prod.fst hw_prod
      rw [← h, realProdHomeo_apply, hw_eq]; rfl
    have hy_eq : y = Quot.mk (SSetRel M) ⟨r, mr, t.val⟩ := by
      have h : (realProdHomeo X M w).2 = y := congrArg Prod.snd hw_prod
      rw [← h, realProdHomeo_apply, hw_eq]; rfl
    obtain ⟨d₁, γ, hγ, a₁, ha₁, hc1⟩ := canon_realMap_of_intDelta φ xr t
    obtain ⟨d₂, δ, hδ, a₂, ha₂, hc2⟩ := canon_realMap_of_intDelta q mr t
    rw [← hu_eq] at hc1
    rw [← hy_eq] at hc2
    have heq : (⟨d₁, a₁, ⟨stdSimplex.map γ.toOrderHom t.val, @map_intDelta_of_epi _ _ γ hγ t⟩⟩ : CanonPt A) =
        ⟨d₂, a₂, ⟨stdSimplex.map δ.toOrderHom t.val, @map_intDelta_of_epi _ _ δ hδ t⟩⟩ :=
      hc1.symm.trans ((congrArg canon huy).trans hc2)
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    subst hd
    have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hp
    have ht_eq : stdSimplex.map γ.toOrderHom t.val = stdSimplex.map δ.toOrderHom t.val :=
      congrArg (fun p => p.2.val) hp
    subst ha_eq
    have hγδ : γ = δ := by
      apply SimplexCategory.Hom.ext
      exact orderHom_eq_of_stdSimplex_map_eq γ.toOrderHom δ.toOrderHom t ht_eq
    subst hγδ
    have hqm : q.app _ mr = φ.app _ xr := ha₂.trans ha₁.symm
    obtain ⟨zr, hzr1, hzr2⟩ := pullback_exists_simplex q φ mr xr hqm
    refine ⟨Quot.mk (SSetRel (Limits.pullback q φ)) ⟨r, zr, t.val⟩, Subtype.ext ?_⟩
    change (realMap (Limits.pullback.snd q φ) _, realMap (Limits.pullback.fst q φ) _) = (u, y)
    rw [← hcomp_eq]
    have hιz : realMap ι (Quot.mk (SSetRel (Limits.pullback q φ)) ⟨r, zr, t.val⟩) = w := by
      rw [hw_eq]
      change Quot.mk (SSetRel (X ⨯ M)) ⟨r, ι.app _ zr, t.val⟩ = _
      have hzr : ι.app (Opposite.op ⦋r⦌) zr = xy.val := by
        apply prod_simplex_ext
        · change (ι ≫ Limits.prod.fst).app (Opposite.op ⦋r⦌) zr = xr
          rw [show ι ≫ Limits.prod.fst = Limits.pullback.snd q φ from Limits.prod.lift_fst _ _, hzr2]
        · change (ι ≫ Limits.prod.snd).app (Opposite.op ⦋r⦌) zr = mr
          rw [show ι ≫ Limits.prod.snd = Limits.pullback.fst q φ from Limits.prod.lift_snd _ _, hzr1]
      rw [hzr]
    rw [hιz, hw_prod]
  exact (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).toHomeomorphOfIsInducing hf_ind

lemma realPullbackHomeo_val {M X A : SSet.{0}} [X.Finite] [T2Space (Real X)] (q : M ⟶ A) (φ : X ⟶ A)
    (z : Real (Limits.pullback q φ)) :
    (realPullbackHomeo q φ z).val =
      (realMap (Limits.pullback.snd q φ) z, realMap (Limits.pullback.fst q φ) z) := rfl

-- Part 3: Collar homeomorphism on Delta (n + 1)

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  refine Finset.Nonempty.cons_induction ?_ ?_ hs hf
  · intro i hf
    simpa only [Finset.inf'_singleton] using hf i (Finset.mem_singleton_self i)
  · intro i s hi hs ih hf
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i s)
    have h2 : Continuous (fun a => s.inf' hs (fun j => f j a)) :=
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have heq : (fun a => (Finset.cons i s hi).inf' (Finset.cons_nonempty hi) (fun j => f j a)) =
        fun a => min (f i a) (s.inf' hs (fun j => f j a)) :=
      funext fun a => Finset.inf'_cons (H := hs) (f := fun j => f j a)
    exact heq ▸ h1.min h2

def bary (n : ℕ) : Delta (n + 1) :=
  ⟨fun _ => 1 / ((n : ℝ) + 2), fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp; ring⟩

def minCoord (n : ℕ) (t : Delta (n + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => t.val i)

lemma continuous_minCoord (n : ℕ) : Continuous (minCoord n) :=
  continuous_finset_inf' Finset.univ_nonempty fun i _ =>
    (continuous_apply i).comp continuous_subtype_val

lemma minCoord_nonneg (n : ℕ) (t : Delta (n + 1)) : 0 ≤ minCoord n t :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ => t.property.1 i

lemma minCoord_le (n : ℕ) (t : Delta (n + 1)) (i : Fin (n + 2)) : minCoord n t ≤ t.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_eq_minCoord (n : ℕ) (t : Delta (n + 1)) : ∃ i : Fin (n + 2), t.val i = minCoord n t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => t.val i)
  exact ⟨i, hi.symm⟩

lemma mul_minCoord_le_one (n : ℕ) (t : Delta (n + 1)) : ((n : ℝ) + 2) * minCoord n t ≤ 1 := by
  have hsum : ∑ _i : Fin (n + 2), minCoord n t ≤ ∑ i : Fin (n + 2), t.val i :=
    Finset.sum_le_sum fun i _ => minCoord_le n t i
  rw [t.property.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

lemma mul_minCoord_eq_one_iff (n : ℕ) (t : Delta (n + 1)) :
    ((n : ℝ) + 2) * minCoord n t = 1 ↔ t = bary n := by
  constructor
  · intro h
    have hsum0 : ∑ i : Fin (n + 2), (t.val i - minCoord n t) = 0 := by
      rw [Finset.sum_sub_distrib, t.property.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith
    have hall : ∀ i : Fin (n + 2), t.val i - minCoord n t = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (minCoord_le n t j))).mp hsum0 i
        (Finset.mem_univ i)
    apply Subtype.ext; funext i
    have hm : minCoord n t = 1 / ((n : ℝ) + 2) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp; linarith
    have := hall i
    change t.val i = 1 / ((n : ℝ) + 2)
    linarith
  · rintro rfl
    have hm : minCoord n (bary n) = 1 / ((n : ℝ) + 2) := by
      apply le_antisymm
      · exact minCoord_le n (bary n) 0
      · exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ => le_rfl
    rw [hm]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp

lemma minCoord_eq_zero_iff (n : ℕ) (t : Delta (n + 1)) :
    minCoord n t = 0 ↔ ∃ i : Fin (n + 2), t.val i = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_minCoord n t
    exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ minCoord_le n t i) (minCoord_nonneg n t)

lemma bound_ne_bary (n : ℕ) (u : BoundDelta (n + 1)) : u.val ≠ bary n := by
  intro h
  obtain ⟨i, hi⟩ := u.property
  have h1 : (bary n).val i = 0 := by rw [← h]; exact hi
  have h2 : (0 : ℝ) < (bary n).val i := by dsimp [bary]; positivity
  linarith

def collarHomeo (n : ℕ) :
    {t : Delta (n + 1) // t ≠ bary n} ≃ₜ BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 where
  toFun t :=
    let s : ℝ := ((n : ℝ) + 2) * minCoord n t.val
    have hs0 : 0 ≤ s := mul_nonneg (by positivity) (minCoord_nonneg n t.val)
    have hs1 : s < 1 := lt_of_le_of_ne (mul_minCoord_le_one n t.val)
      (fun h => t.property ((mul_minCoord_eq_one_iff n t.val).mp h))
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    let uVal : Fin (n + 2) → ℝ := fun i => (t.val.val i - minCoord n t.val) / (1 - s)
    have hu_nn : ∀ i, 0 ≤ uVal i := fun i =>
      div_nonneg (sub_nonneg.mpr (minCoord_le n t.val i)) h1ms.le
    have hu_sum : ∑ i : Fin (n + 2), uVal i = 1 := by
      simp only [uVal, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, t.val.property.2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hne : (1 - s) ≠ 0 := ne_of_gt h1ms
      dsimp only [s] at hne ⊢
      exact mul_inv_cancel₀ hne
    have hu_bd : ∃ i : Fin (n + 2), uVal i = 0 := by
      obtain ⟨i, hi⟩ := exists_eq_minCoord n t.val
      exact ⟨i, by simp [uVal, hi]⟩
    (⟨⟨uVal, hu_nn, hu_sum⟩, hu_bd⟩, ⟨s, hs0, hs1⟩)
  invFun p :=
    let u := p.1
    let s := p.2.val
    have hs0 : 0 ≤ s := p.2.property.1
    have hs1 : s < 1 := p.2.property.2
    let tVal : Fin (n + 2) → ℝ := fun i => (1 - s) * u.val.val i + s / ((n : ℝ) + 2)
    have ht_nn : ∀ i, 0 ≤ tVal i := fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) (u.val.property.1 i)) (by positivity)
    have ht_sum : ∑ i : Fin (n + 2), tVal i = 1 := by
      simp only [tVal, Finset.sum_add_distrib, ← Finset.mul_sum, u.val.property.2, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp; ring
    have ht_ne : (⟨tVal, ht_nn, ht_sum⟩ : Delta (n + 1)) ≠ bary n := by
      intro h
      obtain ⟨i, hi⟩ := u.property
      have h1 := congrArg (fun x : Delta (n + 1) => x.val i) h
      change (1 - s) * u.val.val i + s / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) at h1
      rw [hi, mul_zero, zero_add] at h1
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hs_eq : s = 1 := by
        have := (div_left_inj' (ne_of_gt hpos)).mp h1
        exact this
      linarith
    ⟨⟨tVal, ht_nn, ht_sum⟩, ht_ne⟩
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext; funext i
    dsimp only
    set s := ((n : ℝ) + 2) * minCoord n t.val
    have hs1 : s < 1 := lt_of_le_of_ne (mul_minCoord_le_one n t.val)
      (fun h => t.property ((mul_minCoord_eq_one_iff n t.val).mp h))
    have h1ms : (1 - s) ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
    have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
    dsimp only [s] at h1ms ⊢
    field_simp
    ring
  right_inv p := by
    rcases p with ⟨u, ⟨s, hs0, hs1⟩⟩
    let t : Delta (n + 1) :=
      ⟨fun i => (1 - s) * u.val.val i + s / ((n : ℝ) + 2),
        fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le) (u.val.property.1 i)) (by positivity),
        by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, u.val.property.2, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
          rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring]; field_simp; ring⟩
    have hm : minCoord n t = s / ((n : ℝ) + 2) := by
      apply le_antisymm
      · obtain ⟨i, hi⟩ := u.property
        have := minCoord_le n t i
        change minCoord n t ≤ (1 - s) * u.val.val i + s / ((n : ℝ) + 2) at this
        simpa [hi] using this
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
        have : 0 ≤ (1 - s) * u.val.val i := mul_nonneg (sub_nonneg.mpr hs1.le) (u.val.property.1 i)
        change s / ((n : ℝ) + 2) ≤ (1 - s) * u.val.val i + s / ((n : ℝ) + 2)
        linarith
    have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h1ms : (1 - s) ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext; funext i
      change ((1 - s) * u.val.val i + s / ((n : ℝ) + 2) - minCoord n t) /
          (1 - ((n : ℝ) + 2) * minCoord n t) = u.val.val i
      rw [hm]
      field_simp; ring
    · apply Subtype.ext
      change ((n : ℝ) + 2) * minCoord n t = s
      rw [hm]
      field_simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
      have hnum : Continuous fun t : {t : Delta (n + 1) // t ≠ bary n} =>
          t.val.val i - minCoord n t.val :=
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).sub
          ((continuous_minCoord n).comp continuous_subtype_val)
      have hden : Continuous fun t : {t : Delta (n + 1) // t ≠ bary n} =>
          1 - ((n : ℝ) + 2) * minCoord n t.val :=
        continuous_const.sub (continuous_const.mul ((continuous_minCoord n).comp continuous_subtype_val))
      refine hnum.div hden fun t => ne_of_gt (sub_pos.mpr ?_)
      exact lt_of_le_of_ne (mul_minCoord_le_one n t.val)
        (fun h => t.property ((mul_minCoord_eq_one_iff n t.val).mp h))
    · exact Continuous.subtype_mk
        (continuous_const.mul ((continuous_minCoord n).comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    have h1 : Continuous fun p : BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 =>
        (1 - p.2.val) * p.1.val.val i :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
    have h2 : Continuous fun p : BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 =>
        p.2.val / ((n : ℝ) + 2) :=
      (continuous_subtype_val.comp continuous_snd).div_const _
    exact h1.add h2

lemma collarHomeo_bound (n : ℕ) (u : BoundDelta (n + 1)) :
    collarHomeo n ⟨u.val, bound_ne_bary n u⟩ = (u, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hm : minCoord n u.val = 0 := (minCoord_eq_zero_iff n u.val).mpr u.property
  apply Prod.ext
  · apply Subtype.ext; apply Subtype.ext; funext i
    change (u.val.val i - minCoord n u.val) / (1 - ((n : ℝ) + 2) * minCoord n u.val) = u.val.val i
    simp [hm]
  · apply Subtype.ext
    change ((n : ℝ) + 2) * minCoord n u.val = 0
    simp [hm]

lemma collarHomeo_snd_eq_zero_iff (n : ℕ) (t : {t : Delta (n + 1) // t ≠ bary n}) :
    (collarHomeo n t).2.val = 0 ↔ ∃ i : Fin (n + 2), t.val.val i = 0 := by
  change ((n : ℝ) + 2) * minCoord n t.val = 0 ↔ _
  have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpos, minCoord_eq_zero_iff]

lemma isOpen_intDelta (n : ℕ) :
    IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) := by
  have heq : Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i) =
      ⋂ i : Fin (n + 2), Set.ofPred (fun t : Delta (n + 1) => 0 < t.val i) := by
    ext t; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

-- Part 4: Quotient map restriction to open sets and cell attachment induction

lemma isQuotientMap_of_surj_isOpen_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hsurj : Function.Surjective f) (hopen : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U)) :
    Topology.IsQuotientMap f :=
  ⟨Topology.isCoinducing_iff.mpr fun U => (hopen U).symm, hsurj⟩

lemma isQuotientMap_restrict_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsQuotientMap f) {V : Set Y} (hV : IsOpen V) :
    Topology.IsQuotientMap (fun x : {x : X // f x ∈ V} => (⟨f x.val, x.property⟩ : V)) := by
  refine isQuotientMap_of_surj_isOpen_iff ?_ ?_
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro U
    constructor
    · intro hU
      exact hU.preimage ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
    · intro hpre
      have hVopen : IsOpen (f ⁻¹' V) := hV.preimage hf.continuous
      let U' : Set Y := Subtype.val '' U
      have hU'_pre : f ⁻¹' U' = Subtype.val '' ((fun x : {x : X // f x ∈ V} => (⟨f x.val, x.property⟩ : V)) ⁻¹' U) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, U', Subtype.exists]
        constructor
        · rintro ⟨y, hyV, hyU, hfx⟩
          refine ⟨x, hfx ▸ hyV, ?_, rfl⟩
          convert hyU
          exact hfx.symm
        · rintro ⟨x', hx'V, hx'U, rfl⟩
          exact ⟨f x', hx'V, hx'U, rfl⟩
      have hU'_open : IsOpen U' := by
        rw [← hf.isOpen_preimage, hU'_pre]
        exact hVopen.isOpenMap_subtype_val _ hpre
      have hEq : U = Subtype.val ⁻¹' U' := by
        ext ⟨y, hy⟩
        simp [U']
      rw [hEq]
      exact hU'_open.preimage continuous_subtype_val

lemma pullback_iso_subcomplex {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) :
    let MA := A.preimage q
    let qA : (MA : SSet.{0}) ⟶ (A : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun x => ⟨q.app m x.val, x.property⟩
        naturality := fun _ _ f => by
          ext ⟨x, hx⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (q.naturality f) x }
    ∀ (k : ℕ) (s : Δ[k] ⟶ (A : SSet.{0})),
      (∀ (k' : ℕ) (s' : Δ[k'] ⟶ B),
        ∃ (F : SSet.{0}) (e : Limits.pullback q s' ≅ Δ[k'] ⨯ F),
          e.hom ≫ Limits.prod.fst = Limits.pullback.snd q s') →
      ∃ (F : SSet.{0}) (e : Limits.pullback qA s ≅ Δ[k] ⨯ F),
        e.hom ≫ Limits.prod.fst = Limits.pullback.snd qA s := by
  intro MA qA k s hq
  have hcomm_sq : qA ≫ A.ι = MA.ι ≫ q := by ext m ⟨x, hx⟩; rfl
  obtain ⟨F, e, he⟩ := hq k (s ≫ A.ι)
  let toPB : Limits.pullback qA s ⟶ Limits.pullback q (s ≫ A.ι) :=
    Limits.pullback.lift (Limits.pullback.fst qA s ≫ MA.ι) (Limits.pullback.snd qA s) (by
      rw [Category.assoc, ← hcomm_sq, ← Category.assoc, Limits.pullback.condition, Category.assoc])
  have hcond_app : ∀ (m : SimplexCategoryᵒᵖ) (u : (Limits.pullback q (s ≫ A.ι)).obj m),
      q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) =
        (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).val := fun m u =>
    ConcreteCategory.congr_hom
      (congrArg (fun f : Limits.pullback q (s ≫ A.ι) ⟶ B => f.app m)
        (Limits.pullback.condition (f := q) (g := s ≫ A.ι))) u
  let toMA : Limits.pullback q (s ≫ A.ι) ⟶ (MA : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun u => ⟨(Limits.pullback.fst q (s ≫ A.ι)).app m u, by
        change q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) ∈ A.obj m
        rw [hcond_app m u]
        exact (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).property⟩
      naturality := fun _ _ f => by
        ext u; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((Limits.pullback.fst q (s ≫ A.ι)).naturality f) u }
  let fromPB : Limits.pullback q (s ≫ A.ι) ⟶ Limits.pullback qA s :=
    Limits.pullback.lift toMA (Limits.pullback.snd q (s ≫ A.ι)) (by
      ext m u; apply Subtype.ext; exact hcond_app m u)
  have htoMA_ι : toMA ≫ MA.ι = Limits.pullback.fst q (s ≫ A.ι) := by ext m u; rfl
  let isoPB : Limits.pullback qA s ≅ Limits.pullback q (s ≫ A.ι) :=
    { hom := toPB
      inv := fromPB
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
          apply (cancel_mono MA.ι).mp
          rw [Category.assoc, htoMA_ι, Limits.pullback.lift_fst]
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst, ← Category.assoc,
            Limits.pullback.lift_fst, htoMA_ι]
        · dsimp only [toPB, fromPB]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd] }
  refine ⟨F, isoPB.trans e, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, he, isoPB, toPB, Limits.pullback.lift_snd]

-- Modular cell-attachment structure and helpers to keep every proof term small and fast

abbrev subcomplexPreimageMap {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) :
    (A.preimage q : SSet.{0}) ⟶ (A : SSet.{0}) :=
  { app := fun m => TypeCat.ofHom fun x => ⟨q.app m x.val, x.property⟩
    naturality := fun _ _ f => by
      ext ⟨x, hx⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (q.naturality f) x }

lemma subcomplexPreimageMap_comm {M B : SSet.{0}} (q : M ⟶ B) (A : B.Subcomplex) :
    subcomplexPreimageMap q A ≫ A.ι = (A.preimage q).ι ≫ q := by
  ext m ⟨x, hx⟩; rfl

abbrev σTopMap {B : SSet.{0}} {k : ℕ} (σ : Δ[k] ⟶ B) : C(Delta k, Real B) :=
  (realMap σ).comp ⟨(realDeltaHomeo k).symm, (realDeltaHomeo k).symm.continuous⟩

abbrev φTopMap {B : SSet.{0}} {A : B.Subcomplex} {k : ℕ} (φ : (∂Δ[k] : SSet.{0}) ⟶ (A : SSet.{0})) :
    C(BoundDelta k, Real A) :=
  (realMap φ).comp ⟨(realBoundaryHomeo k).symm, (realBoundaryHomeo k).symm.continuous⟩

structure CellAttach (M B : SSet.{0}) (q : M ⟶ B) (k : ℕ) where
  A : B.Subcomplex
  σ : Δ[k] ⟶ B
  φ : (∂Δ[k] : SSet.{0}) ⟶ (A : SSet.{0})
  hφ_comm : φ ≫ A.ι = (∂Δ[k]).ι ≫ σ
  hT2A : T2Space (Real A)
  hLocA : ∀ b : Real A,
    ∃ (V : Set (Real A)) (_ : IsOpen V) (_ : b ∈ V)
      (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : Real (A.preimage q) // realMap (subcomplexPreimageMap q A) e ∈ V} ≃ₜ V × Z),
      ∀ x, (e x).1.val = realMap (subcomplexPreimageMap q A) x.val
  hπB_quot : Topology.IsQuotientMap (Sum.elim (realMap A.ι) (σTopMap σ))
  hσTop_bound : ∀ u : BoundDelta k, σTopMap σ u.val = realMap A.ι (φTopMap φ u)
  hσTop_mem_A_iff : ∀ t : Delta k,
    σTopMap σ t ∈ Set.range (realMap A.ι) ↔ ∃ i : Fin (k + 1), t.val i = 0
  hσTop_inj_int : ∀ t₁ t₂ : IntDelta k,
    σTopMap σ t₁.val = σTopMap σ t₂.val → t₁ = t₂
  hπM_quot : Topology.IsQuotientMap (Sum.elim (realMap (A.preimage q).ι) (realMap (Limits.pullback.fst q σ)))
  hpΔ_comm : ∀ z : Real (Limits.pullback q σ),
    realMap q (realMap (Limits.pullback.fst q σ) z) =
      σTopMap σ (realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z))
  hpΔ_mem_MA_iff : ∀ z : Real (Limits.pullback q σ),
    realMap (Limits.pullback.fst q σ) z ∈ Set.range (realMap (A.preimage q).ι) ↔
      ∃ i : Fin (k + 1), (realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z)).val i = 0
  hpΔ_inj_int : ∀ z₁ z₂ : Real (Limits.pullback q σ),
    (∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z₁)).val i) →
    realMap (Limits.pullback.fst q σ) z₁ = realMap (Limits.pullback.fst q σ) z₂ → z₁ = z₂
  F : SSet.{0}
  eΔ : Real (Limits.pullback q σ) ≃ₜ Delta k × Real F
  heΔ_fst_eq : ∀ z : Real (Limits.pullback q σ),
    (eΔ z).1 = realDeltaHomeo k (realMap (Limits.pullback.snd q σ) z)

namespace CellAttach

variable {M B : SSet.{0}} {q : M ⟶ B} {k : ℕ} (d : CellAttach M B q k)

abbrev MA : M.Subcomplex := d.A.preimage q
abbrev qA : (d.MA : SSet.{0}) ⟶ (d.A : SSet.{0}) := subcomplexPreimageMap q d.A
lemma hqA_comm : d.qA ≫ d.A.ι = d.MA.ι ≫ q := subcomplexPreimageMap_comm q d.A

abbrev σTop : C(Delta k, Real B) := σTopMap d.σ

abbrev φTop : C(BoundDelta k, Real d.A) := φTopMap d.φ

abbrev πB : Real d.A ⊕ Delta k → Real B := Sum.elim (realMap d.A.ι) d.σTop
abbrev MΔ : SSet.{0} := Limits.pullback q d.σ
abbrev pΔ : d.MΔ ⟶ M := Limits.pullback.fst q d.σ
abbrev qΔ : d.MΔ ⟶ Δ[k] := Limits.pullback.snd q d.σ
abbrev πM : Real d.MA ⊕ Real d.MΔ → Real M := Sum.elim (realMap d.MA.ι) (realMap d.pΔ)

end CellAttach

-- Collar open set helpers for k = n + 1
section CollarOpen

variable {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))

def collarSet (UA : Set (Real d.A)) (r : ℝ) : Set (Delta (n + 1)) :=
  {t | ∃ h : t ≠ bary n, (collarHomeo n ⟨t, h⟩).1 ∈ d.φTop ⁻¹' UA ∧ (collarHomeo n ⟨t, h⟩).2.val < r}

def extOpen (UA : Set (Real d.A)) (r : ℝ) : Set (Real B) :=
  (realMap d.A.ι '' UA) ∪ (d.σTop '' collarSet d UA r)

lemma collarSet_isOpen (UA : Set (Real d.A)) (r : ℝ) (hUA : IsOpen UA) :
    IsOpen (collarSet d UA r) := by
  have hne_open : IsOpen (Set.ofPred (fun t : Delta (n + 1) => t ≠ bary n)) := isOpen_ne
  let S : Set {t : Delta (n + 1) // t ≠ bary n} :=
    collarHomeo n ⁻¹' ((d.φTop ⁻¹' UA) ×ˢ Set.ofPred (fun s : Set.Ico (0 : ℝ) 1 => s.val < r))
  have hS_open : IsOpen S :=
    ((hUA.preimage d.φTop.continuous).prod (isOpen_lt continuous_subtype_val continuous_const)).preimage
      (collarHomeo n).continuous
  have heq : collarSet d UA r = Subtype.val '' S := by
    ext t
    simp only [collarSet, S, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Set.mem_prod]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨t, h⟩, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨t', h⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨h, h1, h2⟩
  rw [heq]
  exact hne_open.isOpenMap_subtype_val _ hS_open

lemma extOpen_preA (UA : Set (Real d.A)) (r : ℝ) (hr : 0 < r) :
    realMap d.A.ι ⁻¹' extOpen d UA r = UA := by
  ext a
  simp only [Set.mem_preimage, extOpen, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨a', ha', heq⟩ | ⟨t, ⟨h, h1, _⟩, ht⟩)
    · rwa [← (realMap_subcomplex_isClosedEmbedding d.A).injective heq]
    · obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t).mp ⟨a, ht.symm⟩
      let u : BoundDelta (n + 1) := ⟨t, i, hi⟩
      have h1' : u ∈ d.φTop ⁻¹' UA := by
        have heq_sub : (⟨t, h⟩ : {t : Delta (n + 1) // t ≠ bary n}) = ⟨u.val, bound_ne_bary n u⟩ := rfl
        rw [heq_sub, collarHomeo_bound] at h1
        exact h1
      have ha_eq : d.φTop u = a :=
        (realMap_subcomplex_isClosedEmbedding d.A).injective ((d.hσTop_bound u).symm.trans ht)
      rw [← ha_eq]; exact h1'
  · intro ha; exact Or.inl ⟨a, ha, rfl⟩

lemma extOpen_preΔ (UA : Set (Real d.A)) (r : ℝ) (hr : 0 < r) :
    d.σTop ⁻¹' extOpen d UA r = collarSet d UA r := by
  ext t
  simp only [Set.mem_preimage, extOpen, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨a, ha, hta⟩ | ⟨t', ht', htt'⟩)
    · obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t).mp ⟨a, hta⟩
      let u : BoundDelta (n + 1) := ⟨t, i, hi⟩
      have ha_eq : a = d.φTop u :=
        (realMap_subcomplex_isClosedEmbedding d.A).injective (hta.trans (d.hσTop_bound u))
      refine ⟨bound_ne_bary n u, ?_, ?_⟩
      · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).1 ∈ d.φTop ⁻¹' UA
        rw [collarHomeo_bound]; change d.φTop u ∈ UA; rw [← ha_eq]; exact ha
      · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).2.val < r
        rw [collarHomeo_bound]; exact hr
    · by_cases htbd : ∃ i : Fin (n + 2), t.val i = 0
      · let u : BoundDelta (n + 1) := ⟨t, htbd⟩
        have hmemA : d.σTop t' ∈ Set.range (realMap d.A.ι) := ⟨d.φTop u, (d.hσTop_bound u).symm.trans htt'.symm⟩
        obtain ⟨i', hi'⟩ := (d.hσTop_mem_A_iff t').mp hmemA
        let u' : BoundDelta (n + 1) := ⟨t', i', hi'⟩
        have hφeq : d.φTop u = d.φTop u' :=
          (realMap_subcomplex_isClosedEmbedding d.A).injective
            ((d.hσTop_bound u).symm.trans (htt'.symm.trans (d.hσTop_bound u')))
        rcases ht' with ⟨h', h1', _⟩
        have hu'_mem : d.φTop u' ∈ UA := by
          have heq_sub : (⟨t', h'⟩ : {t : Delta (n + 1) // t ≠ bary n}) = ⟨u'.val, bound_ne_bary n u'⟩ := rfl
          rw [heq_sub, collarHomeo_bound] at h1'; exact h1'
        refine ⟨bound_ne_bary n u, ?_, ?_⟩
        · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).1 ∈ d.φTop ⁻¹' UA
          rw [collarHomeo_bound]; change d.φTop u ∈ UA; rw [hφeq]; exact hu'_mem
        · change (collarHomeo n ⟨u.val, bound_ne_bary n u⟩).2.val < r
          rw [collarHomeo_bound]; exact hr
      · push Not at htbd
        have ht_int : ∀ i, 0 < t.val i := fun i => lt_of_le_of_ne (t.property.1 i) (Ne.symm (htbd i))
        have ht'_int : ∀ i, 0 < t'.val i := by
          by_contra h
          push Not at h; obtain ⟨i, hi⟩ := h
          have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
          obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t).mp (htt' ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
          linarith [ht_int j]
        have heq_t : t' = t := congrArg Subtype.val (d.hσTop_inj_int ⟨t', ht'_int⟩ ⟨t, ht_int⟩ htt')
        rwa [← heq_t]
  · intro ht; exact Or.inr ⟨t, ht, rfl⟩

lemma extOpen_isOpen (UA : Set (Real d.A)) (r : ℝ) (hUA : IsOpen UA) (hr : 0 < r) :
    IsOpen (extOpen d UA r) := by
  rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
  exact ⟨(extOpen_preA d UA r hr).symm ▸ hUA,
         (extOpen_preΔ d UA r hr).symm ▸ collarSet_isOpen d UA r hUA⟩

end CollarOpen

-- Step A: k = 0 case
lemma cell_step_zero {M B : SSet.{0}} {q : M ⟶ B} (d : CellAttach M B q 0) :
    T2Space (Real B) ∧
    ∀ b : Real B,
      ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
        (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
        ∀ x, (e x).1.val = realMap q x.val := by
  letI : T2Space (Real d.A) := d.hT2A
  have hdisj : ∀ (a : Real d.A) (t : Delta 0), realMap d.A.ι a ≠ d.σTop t := by
    intro a t h
    have hmem : d.σTop t ∈ Set.range (realMap d.A.ι) := ⟨a, h⟩
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t).mp hmem
    have hsum : t.val 0 = 1 := (Fin.sum_univ_one (fun i : Fin 1 => t.val i)).symm.trans t.property.2
    have hi0 : i = 0 := Fin.ext (by omega)
    rw [hi0] at hi
    linarith
  have hopenA : IsOpen (Set.range (realMap d.A.ι)) := by
    rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range (realMap d.A.ι)) = Set.univ :=
        Set.eq_univ_of_forall fun a => ⟨a, rfl⟩
      rw [heq]; exact isOpen_univ
    · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range (realMap d.A.ι)) = ∅ := by
        ext t; exact ⟨fun ⟨a, ha⟩ => hdisj a t ha, False.elim⟩
      rw [heq]; exact isOpen_empty
  have hopenΔ : IsOpen (Set.range d.σTop) := by
    rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range d.σTop) = ∅ := by
        ext a; exact ⟨fun ⟨t, ht⟩ => hdisj a t ht.symm, False.elim⟩
      rw [heq]; exact isOpen_empty
    · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' Set.range d.σTop) = Set.univ :=
        Set.eq_univ_of_forall fun t => ⟨t, rfl⟩
      rw [heq]; exact isOpen_univ
  have hT2B : T2Space (Real B) := ⟨fun x y hxy => by
    by_cases hx : x ∈ Set.range (realMap d.A.ι)
    · by_cases hy : y ∈ Set.range (realMap d.A.ι)
      · obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy
        have hne : ax ≠ ay := fun h => hxy (congrArg (realMap d.A.ι) h)
        obtain ⟨Ux, Uy, hUx, hUy, hax, hay, hdis⟩ := t2_separation hne
        refine ⟨realMap d.A.ι '' Ux, realMap d.A.ι '' Uy, ?_, ?_, ⟨ax, hax, rfl⟩, ⟨ay, hay, rfl⟩, ?_⟩
        · rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Ux)) = Ux := by
              ext a; exact ⟨fun ⟨a', ha', h⟩ => (realMap_subcomplex_isClosedEmbedding d.A).injective h ▸ ha',
                fun ha => ⟨a, ha, rfl⟩⟩
            rw [heq]; exact hUx
          · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Ux)) = ∅ := by
              ext t; exact ⟨fun ⟨a, _, ha⟩ => hdisj a t ha, False.elim⟩
            rw [heq]; exact isOpen_empty
        · rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Uy)) = Uy := by
              ext a; exact ⟨fun ⟨a', ha', h⟩ => (realMap_subcomplex_isClosedEmbedding d.A).injective h ▸ ha',
                fun ha => ⟨a, ha, rfl⟩⟩
            rw [heq]; exact hUy
          · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' (realMap d.A.ι '' Uy)) = ∅ := by
              ext t; exact ⟨fun ⟨a, _, ha⟩ => hdisj a t ha, False.elim⟩
            rw [heq]; exact isOpen_empty
        · exact Set.disjoint_image_of_injective (realMap_subcomplex_isClosedEmbedding d.A).injective hdis
      · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective y
        cases s with
        | inl a => exact False.elim (hy ⟨a, rfl⟩)
        | inr t =>
          refine ⟨Set.range (realMap d.A.ι), Set.range d.σTop, hopenA, hopenΔ, hx, ⟨t, rfl⟩, ?_⟩
          rw [Set.disjoint_iff]; rintro _ ⟨⟨a, rfl⟩, ⟨t', ht'⟩⟩; exact hdisj a t' ht'.symm
    · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective x
      cases s with
      | inl a => exact False.elim (hx ⟨a, rfl⟩)
      | inr t =>
        by_cases hy : y ∈ Set.range (realMap d.A.ι)
        · refine ⟨Set.range d.σTop, Set.range (realMap d.A.ι), hopenΔ, hopenA, ⟨t, rfl⟩, hy, ?_⟩
          rw [Set.disjoint_iff]; rintro _ ⟨⟨t', rfl⟩, ⟨a, ha⟩⟩; exact hdisj a t' ha
        · obtain ⟨sy, rfl⟩ := d.hπB_quot.surjective y
          cases sy with
          | inl a => exact False.elim (hy ⟨a, rfl⟩)
          | inr t' => exact False.elim (hxy (congrArg d.σTop (Subsingleton.elim t t')))⟩
  refine ⟨hT2B, fun b => ?_⟩
  by_cases hb : b ∈ Set.range (realMap d.A.ι)
  · obtain ⟨a, rfl⟩ := hb
    obtain ⟨VA, hVA_open, ha_mem, Z, hZ, eA, heA_proj⟩ := d.hLocA a
    letI : TopologicalSpace Z := hZ
    let V : Set (Real B) := realMap d.A.ι '' VA
    have hV_open : IsOpen V := by
      rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
      refine ⟨?_, ?_⟩
      · have heq : Sum.inl ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' V) = VA := by
          ext a'; exact ⟨fun ⟨a'', ha'', h⟩ => (realMap_subcomplex_isClosedEmbedding d.A).injective h ▸ ha'',
            fun ha' => ⟨a', ha', rfl⟩⟩
        rw [heq]; exact hVA_open
      · have heq : Sum.inr ⁻¹' (Sum.elim (realMap d.A.ι) (σTopMap d.σ) ⁻¹' V) = ∅ := by
          ext t; exact ⟨fun ⟨a', _, ha'⟩ => hdisj a' t ha', False.elim⟩
        rw [heq]; exact isOpen_empty
    have hιA_emb := realMap_subcomplex_isClosedEmbedding d.A
    have hιMA_emb := realMap_subcomplex_isClosedEmbedding d.MA
    let eV : VA ≃ₜ V :=
      (Equiv.ofBijective (fun x : VA => (⟨realMap d.A.ι x.val, ⟨x.val, x.property, rfl⟩⟩ : V))
        ⟨fun x₁ x₂ h => Subtype.ext (hιA_emb.injective (congrArg Subtype.val h)),
         fun ⟨_, a', ha', rfl⟩ => ⟨⟨a', ha'⟩, rfl⟩⟩).toHomeomorphOfIsInducing
        ((Topology.IsInducing.subtypeVal.of_comp_iff).mp (hιA_emb.isInducing.comp Topology.IsInducing.subtypeVal))
    have hmem_W : ∀ x : {e : Real M // realMap q e ∈ V},
        ∃ y : {y : Real d.MA // realMap d.qA y ∈ VA}, realMap d.MA.ι y.val = x.val := by
      rintro ⟨x, a', ha', ha'eq⟩
      have hx_pre : x ∈ Set.range (realMap d.MA.ι) :=
        (realMap_preimage_iff q d.A x).mp ⟨a', ha'eq⟩
      obtain ⟨y, hy⟩ := hx_pre
      have hqy : realMap d.qA y = a' := hιA_emb.injective (by
        rw [← realMap_comp, d.hqA_comm, realMap_comp, hy, ha'eq])
      exact ⟨⟨y, hqy.symm ▸ ha'⟩, hy⟩
    let eW : {y : Real d.MA // realMap d.qA y ∈ VA} ≃ₜ {e : Real M // realMap q e ∈ V} :=
      (Equiv.ofBijective (fun y : {y : Real d.MA // realMap d.qA y ∈ VA} =>
        (⟨realMap d.MA.ι y.val, ⟨realMap d.qA y.val, y.property, by
          rw [← realMap_comp, d.hqA_comm, realMap_comp]⟩⟩ : {e : Real M // realMap q e ∈ V}))
        ⟨fun y₁ y₂ h => Subtype.ext (hιMA_emb.injective (congrArg Subtype.val h)),
         fun x => by obtain ⟨y, hy⟩ := hmem_W x; exact ⟨y, Subtype.ext hy⟩⟩).toHomeomorphOfIsInducing
        ((Topology.IsInducing.subtypeVal.of_comp_iff).mp (hιMA_emb.isInducing.comp Topology.IsInducing.subtypeVal))
    let e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z :=
      eW.symm.trans (eA.trans (Homeomorph.prodCongr eV (Homeomorph.refl Z)))
    refine ⟨V, hV_open, ⟨a, ha_mem, rfl⟩, Z, hZ, e, fun x => ?_⟩
    obtain ⟨y, hy⟩ := hmem_W x
    have hsym : eW.symm x = y := eW.symm_apply_eq.mpr (Subtype.ext hy.symm)
    change realMap d.A.ι (eA (eW.symm x)).1.val = realMap q x.val
    rw [hsym, heA_proj, ← realMap_comp, d.hqA_comm, realMap_comp, hy]
  · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective b
    cases s with
    | inl a => exact False.elim (hb ⟨a, rfl⟩)
    | inr t0 =>
      let V : Set (Real B) := Set.range d.σTop
      have hW_mem : ∀ z : Real d.MΔ, realMap q (realMap d.pΔ z) ∈ V := fun z =>
        ⟨realDeltaHomeo 0 (realMap d.qΔ z), (d.hpΔ_comm z).symm⟩
      have hMΔ_bij : Function.Bijective (fun z : Real d.MΔ =>
          (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
        constructor
        · intro z₁ z₂ h
          refine d.hpΔ_inj_int z₁ z₂ (fun i => ?_) (congrArg Subtype.val h)
          have hsum : (realDeltaHomeo 0 (realMap d.qΔ z₁)).val 0 = 1 :=
            (Fin.sum_univ_one (fun j : Fin 1 => (realDeltaHomeo 0 (realMap d.qΔ z₁)).val j)).symm.trans
              (realDeltaHomeo 0 (realMap d.qΔ z₁)).property.2
          have hi0 : i = 0 := Fin.ext (by omega)
          rw [hi0, hsum]; exact zero_lt_one
        · rintro ⟨x, t', ht'⟩
          obtain ⟨s, rfl⟩ := d.hπM_quot.surjective x
          cases s with
          | inl y =>
            exfalso
            have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
              rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
            exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm)
          | inr z => exact ⟨z, rfl⟩
      have hMΔ_quot : Topology.IsQuotientMap (fun z : Real d.MΔ =>
          (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
        let g : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} → Real d.MΔ := fun s =>
          match s with
          | ⟨Sum.inl y, hy⟩ =>
            False.elim (by
              obtain ⟨t', ht'⟩ := hy
              have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
                rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
              exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm))
          | ⟨Sum.inr z, _⟩ => z
        have hg_cont : Continuous g := by
          refine continuous_def.mpr fun U hU => ?_
          have hpre : g ⁻¹' U = Subtype.val ⁻¹' (Sum.inr '' U) := by
            ext ⟨s, hs⟩
            cases s with
            | inl y =>
              exfalso; obtain ⟨t', ht'⟩ := hs
              have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
                rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
              exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm)
            | inr z =>
              change z ∈ U ↔ Sum.inr z ∈ Sum.inr '' U
              exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨z', hz', hEq⟩ => Sum.inr.inj hEq ▸ hz'⟩
          rw [hpre]
          have h1_open : IsOpen (Sum.inl ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ))) := by
            have heq : Sum.inl ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ)) = ∅ := by
              ext y; exact ⟨fun ⟨_, _, h⟩ => (by cases h), False.elim⟩
            rw [heq]; exact isOpen_empty
          have h2_open : IsOpen (Sum.inr ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ))) := by
            have heq : Sum.inr ⁻¹' (Sum.inr '' U : Set (Real d.MA ⊕ Real d.MΔ)) = U := by
              ext z; exact ⟨fun ⟨z', hz', h⟩ => Sum.inr.inj h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
            rw [heq]; exact hU
          exact (isOpen_sum_iff.mpr ⟨h1_open, h2_open⟩).preimage continuous_subtype_val
        refine isQuotientMap_of_surj_isOpen_iff hMΔ_bij.2 fun U => ⟨fun hU =>
          hU.preimage (((realMap d.pΔ).continuous).subtype_mk hW_mem), fun hpre => ?_⟩
        exact (isQuotientMap_restrict_open d.hπM_quot (hopenΔ.preimage (realMap q).continuous)).isOpen_preimage.mp (by
          have hEq2 : (fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
              (⟨d.πM x.val, x.property⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U =
              g ⁻¹' ((fun z : Real d.MΔ => (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
            ext ⟨s, hs⟩
            cases s with
            | inl y =>
              exfalso; obtain ⟨t', ht'⟩ := hs
              have h1 : realMap q (realMap d.MA.ι y) = realMap d.A.ι (realMap d.qA y) := by
                rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
              exact hdisj (realMap d.qA y) t' (h1.symm.trans ht'.symm)
            | inr z => rfl
          have hopen : IsOpen ((fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
              (⟨d.πM x.val, x.property⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
            rw [hEq2]
            exact hpre.preimage hg_cont
          exact hopen)
      let eW : Real d.MΔ ≃ₜ {e : Real M // realMap q e ∈ V} :=
        { toEquiv := Equiv.ofBijective _ hMΔ_bij
          continuous_toFun := (realMap d.pΔ).continuous.subtype_mk hW_mem
          continuous_invFun := by
            rw [continuous_def]
            intro U hU
            rw [← hMΔ_quot.isOpen_preimage]
            have heq : (fun z : Real d.MΔ => (⟨realMap d.pΔ z, hW_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹'
                ((Equiv.ofBijective _ hMΔ_bij).symm ⁻¹' U) = U := by
              ext z
              change (Equiv.ofBijective _ hMΔ_bij).symm (Equiv.ofBijective _ hMΔ_bij z) ∈ U ↔ z ∈ U
              rw [Equiv.symm_apply_apply]
            exact heq.symm ▸ hU }
      let eV : Delta 0 ≃ₜ V :=
        { toFun := fun t => ⟨d.σTop t, t, rfl⟩
          invFun := fun _ => t0
          left_inv := fun t => Subsingleton.elim t0 t
          right_inv := fun ⟨v, t', ht'⟩ => Subtype.ext (by change d.σTop t0 = v; rw [← ht', Subsingleton.elim t0 t'])
          continuous_toFun := d.σTop.continuous.subtype_mk (fun t => ⟨t, rfl⟩)
          continuous_invFun := continuous_const }
      let e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Real d.F :=
        eW.symm.trans (d.eΔ.trans (Homeomorph.prodCongr eV (Homeomorph.refl _)))
      refine ⟨V, hopenΔ, ⟨t0, rfl⟩, Real d.F, inferInstance, e, fun x => ?_⟩
      obtain ⟨z, hz⟩ := hMΔ_bij.2 x
      have hsym : eW.symm x = z := eW.symm_apply_eq.mpr hz.symm
      change d.σTop (d.eΔ (eW.symm x)).1 = realMap q x.val
      rw [hsym, d.heΔ_fst_eq, ← d.hpΔ_comm]
      exact congrArg (realMap q) (congrArg Subtype.val hz)

-- Step B: T2Space (Real B) for k = n + 1
lemma cell_step_succ_t2 {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1)) :
    T2Space (Real B) := by
  letI : T2Space (Real d.A) := d.hT2A
  refine ⟨fun x y hxy => ?_⟩
  by_cases hx : x ∈ Set.range (realMap d.A.ι)
  · by_cases hy : y ∈ Set.range (realMap d.A.ι)
    · obtain ⟨ax, rfl⟩ := hx; obtain ⟨ay, rfl⟩ := hy
      have hne : ax ≠ ay := fun h => hxy (congrArg (realMap d.A.ι) h)
      obtain ⟨Ux, Uy, hUx, hUy, hax, hay, hdis⟩ := t2_separation hne
      refine ⟨extOpen d Ux 1, extOpen d Uy 1, extOpen_isOpen d Ux 1 hUx zero_lt_one,
        extOpen_isOpen d Uy 1 hUy zero_lt_one, Or.inl ⟨ax, hax, rfl⟩, Or.inl ⟨ay, hay, rfl⟩, ?_⟩
      rw [Set.disjoint_iff]
      rintro z ⟨hzx, hzy⟩
      obtain ⟨s, rfl⟩ := d.hπB_quot.surjective z
      cases s with
      | inl a =>
        have h1 : a ∈ Ux := by rw [← extOpen_preA d Ux 1 zero_lt_one]; exact hzx
        have h2 : a ∈ Uy := by rw [← extOpen_preA d Uy 1 zero_lt_one]; exact hzy
        exact Set.disjoint_left.mp hdis h1 h2
      | inr t =>
        have h1 : t ∈ collarSet d Ux 1 := by rw [← extOpen_preΔ d Ux 1 zero_lt_one]; exact hzx
        have h2 : t ∈ collarSet d Uy 1 := by rw [← extOpen_preΔ d Uy 1 zero_lt_one]; exact hzy
        exact Set.disjoint_left.mp hdis h1.2.1 h2.2.1
    · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective y
      cases s with
      | inl a => exact False.elim (hy ⟨a, rfl⟩)
      | inr t =>
        have ht_pos : 0 < ((n : ℝ) + 2) * minCoord n t := by
          have h1 : minCoord n t ≠ 0 := fun h0 =>
            hy ((d.hσTop_mem_A_iff t).mpr ((minCoord_eq_zero_iff n t).mp h0))
          exact mul_pos (by positivity) (lt_of_le_of_ne (minCoord_nonneg n t) (Ne.symm h1))
        let r : ℝ := (((n : ℝ) + 2) * minCoord n t) / 2
        have hr_pos : 0 < r := half_pos ht_pos
        have hr_lt : r < ((n : ℝ) + 2) * minCoord n t := half_lt_self ht_pos
        let Uy : Set (Real B) := d.σTop '' Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t')
        have hUy_open : IsOpen Uy := by
          rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · convert isOpen_empty; ext a
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Uy, Set.mem_image]
            rintro ⟨t', ht', ha⟩
            obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t').mp ⟨a, ha.symm⟩
            have h0 : minCoord n t' = 0 := (minCoord_eq_zero_iff n t').mpr ⟨i, hi⟩
            change r < ((n : ℝ) + 2) * minCoord n t' at ht'
            rw [h0, mul_zero] at ht'; linarith
          · have hpre : d.σTop ⁻¹' Uy = Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t') := by
              ext t'
              simp only [Set.mem_preimage, Uy, Set.mem_image, Set.mem_setOf_eq]
              constructor
              · rintro ⟨t'', ht'', heq⟩
                have ht''_int : ∀ i, 0 < t''.val i := fun i => by
                  have h1 : 0 < minCoord n t'' := by
                    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                    nlinarith
                  exact lt_of_lt_of_le h1 (minCoord_le n t'' i)
                have ht'_int : ∀ i, 0 < t'.val i := by
                  by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                  have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
                  obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                  linarith [ht''_int j]
                have hEq : t'' = t' := congrArg Subtype.val (d.hσTop_inj_int ⟨t'', ht''_int⟩ ⟨t', ht'_int⟩ heq)
                rwa [← hEq]
              · intro h; exact ⟨t', h, rfl⟩
            exact hpre.symm ▸ isOpen_lt continuous_const (continuous_const.mul (continuous_minCoord n))
        refine ⟨extOpen d Set.univ r, Uy, extOpen_isOpen d Set.univ r isOpen_univ hr_pos,
          hUy_open, Or.inl (by obtain ⟨a, rfl⟩ := hx; exact ⟨a, trivial, rfl⟩), ⟨t, hr_lt, rfl⟩, ?_⟩
        rw [Set.disjoint_iff]
        rintro z ⟨hz1, ⟨t', ht', rfl⟩⟩
        have h2 : t' ∈ collarSet d Set.univ r := by rw [← extOpen_preΔ d Set.univ r hr_pos]; exact hz1
        have h3 : ((n : ℝ) + 2) * minCoord n t' < r := h2.2.2
        change r < ((n : ℝ) + 2) * minCoord n t' at ht'
        linarith
  · obtain ⟨s, rfl⟩ := d.hπB_quot.surjective x
    cases s with
    | inl a => exact False.elim (hx ⟨a, rfl⟩)
    | inr tx =>
      by_cases hy : y ∈ Set.range (realMap d.A.ι)
      · have ht_pos : 0 < ((n : ℝ) + 2) * minCoord n tx := by
          have h1 : minCoord n tx ≠ 0 := fun h0 =>
            hx ((d.hσTop_mem_A_iff tx).mpr ((minCoord_eq_zero_iff n tx).mp h0))
          exact mul_pos (by positivity) (lt_of_le_of_ne (minCoord_nonneg n tx) (Ne.symm h1))
        let r : ℝ := (((n : ℝ) + 2) * minCoord n tx) / 2
        have hr_pos : 0 < r := half_pos ht_pos
        have hr_lt : r < ((n : ℝ) + 2) * minCoord n tx := half_lt_self ht_pos
        let Ux : Set (Real B) := d.σTop '' Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t')
        have hUx_open : IsOpen Ux := by
          rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
          refine ⟨?_, ?_⟩
          · convert isOpen_empty; ext a
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Ux, Set.mem_image]
            rintro ⟨t', ht', ha⟩
            obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t').mp ⟨a, ha.symm⟩
            have h0 : minCoord n t' = 0 := (minCoord_eq_zero_iff n t').mpr ⟨i, hi⟩
            change r < ((n : ℝ) + 2) * minCoord n t' at ht'
            rw [h0, mul_zero] at ht'; linarith
          · have hpre : d.σTop ⁻¹' Ux = Set.ofPred (fun t' : Delta (n + 1) => r < ((n : ℝ) + 2) * minCoord n t') := by
              ext t'
              simp only [Set.mem_preimage, Ux, Set.mem_image, Set.mem_setOf_eq]
              constructor
              · rintro ⟨t'', ht'', heq⟩
                have ht''_int : ∀ i, 0 < t''.val i := fun i => by
                  have h1 : 0 < minCoord n t'' := by
                    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                    nlinarith
                  exact lt_of_lt_of_le h1 (minCoord_le n t'' i)
                have ht'_int : ∀ i, 0 < t'.val i := by
                  by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                  have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
                  obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                  linarith [ht''_int j]
                have hEq : t'' = t' := congrArg Subtype.val (d.hσTop_inj_int ⟨t'', ht''_int⟩ ⟨t', ht'_int⟩ heq)
                rwa [← hEq]
              · intro h; exact ⟨t', h, rfl⟩
            exact hpre.symm ▸ isOpen_lt continuous_const (continuous_const.mul (continuous_minCoord n))
        refine ⟨Ux, extOpen d Set.univ r, hUx_open, extOpen_isOpen d Set.univ r isOpen_univ hr_pos,
          ⟨tx, hr_lt, rfl⟩, Or.inl (by obtain ⟨a, rfl⟩ := hy; exact ⟨a, trivial, rfl⟩), ?_⟩
        rw [Set.disjoint_iff]
        rintro z ⟨⟨t', ht', rfl⟩, hz2⟩
        have h2 : t' ∈ collarSet d Set.univ r := by rw [← extOpen_preΔ d Set.univ r hr_pos]; exact hz2
        have h3 : ((n : ℝ) + 2) * minCoord n t' < r := h2.2.2
        change r < ((n : ℝ) + 2) * minCoord n t' at ht'
        linarith
      · obtain ⟨sy, rfl⟩ := d.hπB_quot.surjective y
        cases sy with
        | inl a => exact False.elim (hy ⟨a, rfl⟩)
        | inr ty =>
          have htx_int : ∀ i, 0 < tx.val i := fun i =>
            lt_of_le_of_ne (tx.property.1 i) (fun h => hx ((d.hσTop_mem_A_iff tx).mpr ⟨i, h.symm⟩))
          have hty_int : ∀ i, 0 < ty.val i := fun i =>
            lt_of_le_of_ne (ty.property.1 i) (fun h => hy ((d.hσTop_mem_A_iff ty).mpr ⟨i, h.symm⟩))
          have hne_t : (⟨tx, htx_int⟩ : IntDelta (n + 1)) ≠ ⟨ty, hty_int⟩ :=
            fun h => hxy (congrArg (fun p : IntDelta (n + 1) => d.σTop p.val) h)
          obtain ⟨Ux0, Uy0, hUx0, hUy0, htx0, hty0, hdis0⟩ := t2_separation hne_t
          have hIntOpen : IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) :=
            isOpen_intDelta n
          let UxD : Set (Delta (n + 1)) := Subtype.val '' Ux0
          let UyD : Set (Delta (n + 1)) := Subtype.val '' Uy0
          have hopen_img : ∀ (S : Set (IntDelta (n + 1))), IsOpen S → IsOpen (d.σTop '' (Subtype.val '' S)) := by
            intro S hS
            rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
            refine ⟨?_, ?_⟩
            · convert isOpen_empty; ext a
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Set.mem_image]
              rintro ⟨t', ⟨⟨t'', ht''⟩, _, rfl⟩, ha⟩
              obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t'').mp ⟨a, ha.symm⟩
              linarith [ht'' i]
            · have hpre : d.σTop ⁻¹' (d.σTop '' (Subtype.val '' S)) = Subtype.val '' S := by
                ext t'
                simp only [Set.mem_preimage, Set.mem_image]
                constructor
                · rintro ⟨_, ⟨⟨t'', ht''_int⟩, ht''S, rfl⟩, heq⟩
                  have ht'_int : ∀ i, 0 < t'.val i := by
                    by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                    have h0 : t'.val i = 0 := le_antisymm hi (t'.property.1 i)
                    obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                    linarith [ht''_int j]
                  have hEq := d.hσTop_inj_int ⟨t'', ht''_int⟩ ⟨t', ht'_int⟩ heq
                  exact ⟨⟨t', ht'_int⟩, hEq ▸ ht''S, rfl⟩
                · rintro ⟨⟨t'', ht''_int⟩, ht''S, rfl⟩
                  exact ⟨t'', ⟨⟨t'', ht''_int⟩, ht''S, rfl⟩, rfl⟩
              exact hpre.symm ▸ hIntOpen.isOpenMap_subtype_val _ hS
          refine ⟨d.σTop '' UxD, d.σTop '' UyD, hopen_img Ux0 hUx0, hopen_img Uy0 hUy0,
            ⟨tx, ⟨⟨tx, htx_int⟩, htx0, rfl⟩, rfl⟩, ⟨ty, ⟨⟨ty, hty_int⟩, hty0, rfl⟩, rfl⟩, ?_⟩
          rw [Set.disjoint_iff]
          rintro _ ⟨⟨_, ⟨tx', htx'0, rfl⟩, rfl⟩, ⟨_, ⟨ty', hty'0, rfl⟩, heq⟩⟩
          have hEq := d.hσTop_inj_int ty' tx' heq
          exact Set.disjoint_left.mp hdis0 (hEq.symm ▸ htx'0) hty'0

-- Step C1: Boundary transition homeomorphism ψ : Ubd × Real d.F ≃ₜ Ubd × Z
lemma build_transition_psi {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))
    (VA : Set (Real d.A)) (Z : Type) [TopologicalSpace Z]
    (eA : {e : Real d.MA // realMap d.qA e ∈ VA} ≃ₜ VA × Z)
    (heA_proj : ∀ x, (eA x).1.val = realMap d.qA x.val) :
    ∃ ψ : (d.φTop ⁻¹' VA) × Real d.F ≃ₜ (d.φTop ⁻¹' VA) × Z,
      (∀ u f, (ψ (u, f)).1 = u) ∧
      (∀ (u : d.φTop ⁻¹' VA) (f : Real d.F),
        realMap d.pΔ (d.eΔ.symm (u.val.val, f)) =
          realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, (ψ (u, f)).2)).val) ∧
      (∀ (u : d.φTop ⁻¹' VA) (w : Z),
        realMap d.pΔ (d.eΔ.symm (u.val.val, (ψ.symm (u, w)).2)) =
          realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, w)).val) := by
  let Ubd : Set (BoundDelta (n + 1)) := d.φTop ⁻¹' VA
  let Mbd : SSet.{0} := Limits.pullback d.qA d.φ
  let h1 : Real Mbd ≃ₜ {p : Real (∂Δ[n + 1]) × Real d.MA // realMap d.φ p.1 = realMap d.qA p.2} :=
    realPullbackHomeo d.qA d.φ
  let toPBΔ : Mbd ⟶ Limits.pullback d.qΔ (∂Δ[n + 1]).ι :=
    Limits.pullback.lift
      (Limits.pullback.lift (Limits.pullback.fst d.qA d.φ ≫ d.MA.ι)
        (Limits.pullback.snd d.qA d.φ ≫ (∂Δ[n + 1]).ι) (by
          rw [Category.assoc, ← d.hqA_comm, ← Category.assoc, Limits.pullback.condition,
            Category.assoc, d.hφ_comm, Category.assoc]))
      (Limits.pullback.snd d.qA d.φ) (by exact Limits.pullback.lift_snd _ _ _)
  have hcond_PBΔ : ∀ (m : SimplexCategoryᵒᵖ) (u : (Limits.pullback d.qΔ (∂Δ[n + 1]).ι).obj m),
      q.app m ((Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).app m u) =
        (d.φ.app m ((Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι).app m u)).val := fun m u => by
    have h1' : (Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ) ≫ q =
        Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι ≫ d.φ ≫ d.A.ι := by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, Limits.pullback.condition,
        Category.assoc, d.hφ_comm]
    exact ConcreteCategory.congr_hom (congrArg (fun f : _ ⟶ B => f.app m) h1') u
  let toMA_PBΔ : Limits.pullback d.qΔ (∂Δ[n + 1]).ι ⟶ (d.MA : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun u =>
        ⟨(Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).app m u, by
          change q.app m _ ∈ d.A.obj m
          rw [hcond_PBΔ m u]
          exact (d.φ.app m ((Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι).app m u)).property⟩
      naturality := fun _ _ f => by
        ext u; apply Subtype.ext
        exact ConcreteCategory.congr_hom ((Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).naturality f) u }
  have htoMA_PBΔ_ι : toMA_PBΔ ≫ d.MA.ι = Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ := by ext m u; rfl
  let fromPBΔ : Limits.pullback d.qΔ (∂Δ[n + 1]).ι ⟶ Mbd :=
    Limits.pullback.lift toMA_PBΔ (Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι) (by
      apply (cancel_mono d.A.ι).mp
      ext m u
      have hc : (toMA_PBΔ ≫ d.qA ≫ d.A.ι).app m u =
          q.app m ((Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι ≫ d.pΔ).app m u) := by
        rw [d.hqA_comm, ← Category.assoc, htoMA_PBΔ_ι]; rfl
      exact hc.trans (hcond_PBΔ m u))
  let isoMbd : Mbd ≅ Limits.pullback d.qΔ (∂Δ[n + 1]).ι :=
    { hom := toPBΔ
      inv := fromPBΔ
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · dsimp only [toPBΔ, fromPBΔ]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
          apply (cancel_mono d.MA.ι).mp
          rw [Category.assoc, htoMA_PBΔ_ι]
          dsimp only [CellAttach.pΔ]
          rw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
        · dsimp only [toPBΔ, fromPBΔ]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · apply Limits.pullback.hom_ext
          · dsimp only [toPBΔ, fromPBΔ, CellAttach.pΔ]
            rw [Category.assoc, Category.assoc, Category.id_comp, Limits.pullback.lift_fst_assoc,
              Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
            exact htoMA_PBΔ_ι
          · dsimp only [toPBΔ, fromPBΔ, CellAttach.qΔ]
            rw [Category.assoc, Category.assoc, Category.id_comp, Limits.pullback.lift_fst_assoc,
              Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
            exact Limits.pullback.condition.symm
        · dsimp only [toPBΔ, fromPBΔ]
          rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd] }
  let h2_pb : Real (Limits.pullback d.qΔ (∂Δ[n + 1]).ι) ≃ₜ
      {p : Real (∂Δ[n + 1]) × Real d.MΔ // realMap (∂Δ[n + 1]).ι p.1 = realMap d.qΔ p.2} :=
    realPullbackHomeo d.qΔ (∂Δ[n + 1]).ι
  let h2_prod : {p : Real (∂Δ[n + 1]) × Real d.MΔ // realMap (∂Δ[n + 1]).ι p.1 = realMap d.qΔ p.2} ≃ₜ
      BoundDelta (n + 1) × Real d.F :=
    { toFun := fun p => (realBoundaryHomeo (n + 1) p.val.1, (d.eΔ p.val.2).2)
      invFun := fun p => ⟨((realBoundaryHomeo (n + 1)).symm p.1, d.eΔ.symm (p.1.val, p.2)), by
        rw [realMap_boundary_symm]
        apply (realDeltaHomeo (n + 1)).injective
        rw [(realDeltaHomeo (n + 1)).apply_symm_apply, ← d.heΔ_fst_eq, d.eΔ.apply_symm_apply]⟩
      left_inv := fun ⟨⟨u, m⟩, hum⟩ => by
        apply Subtype.ext; apply Prod.ext
        · exact (realBoundaryHomeo (n + 1)).symm_apply_apply u
        · apply d.eΔ.injective
          rw [d.eΔ.apply_symm_apply]
          apply Prod.ext
          · rw [realBoundaryHomeo_val, hum, d.heΔ_fst_eq]
          · rfl
      right_inv := fun ⟨u, f⟩ => by
        apply Prod.ext
        · exact (realBoundaryHomeo (n + 1)).apply_symm_apply u
        · exact congrArg (fun p : Delta (n + 1) × Real d.F => p.2) (d.eΔ.apply_symm_apply (u.val, f))
      continuous_toFun := ((realBoundaryHomeo (n + 1)).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (d.eΔ.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := Continuous.subtype_mk
        (((realBoundaryHomeo (n + 1)).symm.continuous.comp continuous_fst).prodMk
          (d.eΔ.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        (fun p => by
          dsimp only [Function.comp_apply]
          rw [realMap_boundary_symm]
          apply (realDeltaHomeo (n + 1)).injective
          rw [(realDeltaHomeo (n + 1)).apply_symm_apply, ← d.heΔ_fst_eq, d.eΔ.apply_symm_apply]) }
  let h2 : Real Mbd ≃ₜ BoundDelta (n + 1) × Real d.F :=
    (realHomeoOfIso isoMbd).trans (h2_pb.trans h2_prod)
  have hh12_fst : ∀ z : Real Mbd, (h2 z).1 = realBoundaryHomeo (n + 1) (h1 z).val.1 := fun z => by
    change realBoundaryHomeo (n + 1) (realMap (Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι) (realMap toPBΔ z)) =
      realBoundaryHomeo (n + 1) (realMap (Limits.pullback.snd d.qA d.φ) z)
    rw [← realMap_comp]
    congr 1
    have h : toPBΔ ≫ Limits.pullback.snd d.qΔ (∂Δ[n + 1]).ι = Limits.pullback.snd d.qA d.φ :=
      Limits.pullback.lift_snd _ _ _
    rw [h]
  have hh12_glue : ∀ (u : BoundDelta (n + 1)) (f : Real d.F),
      realMap d.pΔ (d.eΔ.symm (u.val, f)) = realMap d.MA.ι (h1 (h2.symm (u, f))).val.2 := by
    intro u f
    let z : Real Mbd := h2.symm (u, f)
    have hz2 : h2 z = (u, f) := h2.apply_symm_apply (u, f)
    have hfst_z : realMap (Limits.pullback.fst d.qΔ (∂Δ[n + 1]).ι) (realMap toPBΔ z) = d.eΔ.symm (u.val, f) := by
      have hpb_eq := congrArg h2_prod.symm hz2
      have hpb_eq2 : h2_pb (realMap toPBΔ z) = h2_prod.symm (u, f) := by
        simpa [h2, realHomeoOfIso] using hpb_eq
      exact congrArg (fun p => p.val.2) hpb_eq2
    have hh1_snd : (h1 z).val.2 = realMap (Limits.pullback.fst d.qA d.φ) z := rfl
    change realMap d.pΔ (d.eΔ.symm (u.val, f)) = realMap d.MA.ι (h1 z).val.2
    rw [← hfst_z, hh1_snd, ← realMap_comp, ← realMap_comp, ← realMap_comp]
    congr 1
    dsimp only [toPBΔ, CellAttach.pΔ]
    rw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
  have hψ_mem : ∀ p : Ubd × Real d.F, realMap d.qA (h1 (h2.symm (p.1.val, p.2))).val.2 ∈ VA := fun p => by
    rw [← (h1 (h2.symm (p.1.val, p.2))).property]
    have hu : (h1 (h2.symm (p.1.val, p.2))).val.1 = (realBoundaryHomeo (n + 1)).symm p.1.val := by
      apply (realBoundaryHomeo (n + 1)).injective
      rw [(realBoundaryHomeo (n + 1)).apply_symm_apply, ← hh12_fst, h2.apply_symm_apply]
    rw [hu]; exact p.1.property
  have hψ_inv_eq : ∀ p : Ubd × Z,
      realMap d.φ ((realBoundaryHomeo (n + 1)).symm p.1.val) =
        realMap d.qA (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val := fun p => by
    have hproj := heA_proj (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2))
    rw [eA.apply_symm_apply] at hproj
    exact hproj
  let ψ : Ubd × Real d.F ≃ₜ Ubd × Z :=
    { toFun := fun p =>
        (p.1, (eA ⟨(h1 (h2.symm (p.1.val, p.2))).val.2, hψ_mem p⟩).2)
      invFun := fun p =>
        (p.1, (h2 (h1.symm ⟨((realBoundaryHomeo (n + 1)).symm p.1.val,
          (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val), hψ_inv_eq p⟩)).2)
      left_inv := fun ⟨u, f⟩ => by
        apply Prod.ext
        · rfl
        dsimp only
        set z := h2.symm (u.val, f)
        have hu : (h1 z).val.1 = (realBoundaryHomeo (n + 1)).symm u.val := by
          apply (realBoundaryHomeo (n + 1)).injective
          rw [(realBoundaryHomeo (n + 1)).apply_symm_apply, ← hh12_fst, h2.apply_symm_apply]
        have heA_eq : eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩ =
            (⟨d.φTop u.val, u.property⟩, (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2) := by
          apply Prod.ext
          · apply Subtype.ext
            rw [heA_proj, ← (h1 z).property, hu]; rfl
          · rfl
        have hmA_eq : (eA.symm (⟨d.φTop u.val, u.property⟩,
            (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2)).val = (h1 z).val.2 := by
          rw [← heA_eq, eA.symm_apply_apply]
        have hz_eq : h1.symm ⟨((realBoundaryHomeo (n + 1)).symm u.val,
            (eA.symm (⟨d.φTop u.val, u.property⟩, (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2)).val),
            hψ_inv_eq (u, (eA ⟨(h1 z).val.2, hψ_mem (u, f)⟩).2)⟩ = z := by
          apply h1.injective
          rw [h1.apply_symm_apply]
          exact Subtype.ext (Prod.ext hu.symm hmA_eq)
        rw [hz_eq, h2.apply_symm_apply]
      right_inv := fun ⟨u, w⟩ => by
        apply Prod.ext
        · rfl
        dsimp only
        set mA := eA.symm (⟨d.φTop u.val, u.property⟩, w)
        set z := h1.symm ⟨((realBoundaryHomeo (n + 1)).symm u.val, mA.val), hψ_inv_eq (u, w)⟩
        have hz2_fst : (h2 z).1 = u.val := by
          rw [hh12_fst, h1.apply_symm_apply]
          exact (realBoundaryHomeo (n + 1)).apply_symm_apply u.val
        have hz_back : h2.symm (u.val, (h2 z).2) = z := by
          rw [← hz2_fst, Prod.mk.eta, h2.symm_apply_apply]
        have hmA_back : (h1 (h2.symm (u.val, (h2 z).2))).val.2 = mA.val := by
          rw [hz_back, h1.apply_symm_apply]
        have hsub : (⟨(h1 (h2.symm (u.val, (h2 z).2))).val.2, hψ_mem (u, (h2 z).2)⟩ :
            {x : Real d.MA // realMap d.qA x ∈ VA}) = mA :=
          Subtype.ext hmA_back
        rw [hsub, eA.apply_symm_apply]
      continuous_toFun := by
        refine continuous_fst.prodMk ?_
        have hz_cont : Continuous fun p : Ubd × Real d.F => h2.symm (p.1.val, p.2) :=
          h2.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        have hm_cont : Continuous fun p : Ubd × Real d.F => (h1 (h2.symm (p.1.val, p.2))).val.2 :=
          continuous_snd.comp (continuous_subtype_val.comp (h1.continuous.comp hz_cont))
        exact continuous_snd.comp (eA.continuous.comp (hm_cont.subtype_mk hψ_mem))
      continuous_invFun := by
        refine continuous_fst.prodMk ?_
        have hmA_cont : Continuous fun p : Ubd × Z =>
            (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val :=
          continuous_subtype_val.comp (eA.symm.continuous.comp
            (((d.φTop.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
              (fun p => p.1.property)).prodMk continuous_snd))
        have hz_cont : Continuous fun p : Ubd × Z =>
            h1.symm ⟨((realBoundaryHomeo (n + 1)).symm p.1.val,
              (eA.symm (⟨d.φTop p.1.val, p.1.property⟩, p.2)).val), hψ_inv_eq p⟩ :=
          h1.symm.continuous.comp (Continuous.subtype_mk
            (((realBoundaryHomeo (n + 1)).symm.continuous.comp
              (continuous_subtype_val.comp continuous_fst)).prodMk hmA_cont) hψ_inv_eq)
        exact continuous_snd.comp (h2.continuous.comp hz_cont) }
  have hψ_glue : ∀ (u : Ubd) (f : Real d.F),
      realMap d.pΔ (d.eΔ.symm (u.val.val, f)) =
        realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, (ψ (u, f)).2)).val := by
    intro u f
    rw [hh12_glue u.val f]
    congr 1
    let z := h2.symm (u.val, f)
    have hu : (h1 z).val.1 = (realBoundaryHomeo (n + 1)).symm u.val := by
      apply (realBoundaryHomeo (n + 1)).injective
      rw [(realBoundaryHomeo (n + 1)).apply_symm_apply, ← hh12_fst, h2.apply_symm_apply]
    have hmem : realMap d.qA (h1 z).val.2 ∈ VA := by
      rw [← (h1 z).property, hu]; exact u.property
    have heA_eq : eA ⟨(h1 z).val.2, hmem⟩ = (⟨d.φTop u.val, u.property⟩, (ψ (u, f)).2) := by
      apply Prod.ext
      · apply Subtype.ext; rw [heA_proj, ← (h1 z).property, hu]; rfl
      · rfl
    rw [← heA_eq, eA.symm_apply_apply]
  have hψ_inv_glue : ∀ (u : Ubd) (w : Z),
      realMap d.pΔ (d.eΔ.symm (u.val.val, (ψ.symm (u, w)).2)) =
        realMap d.MA.ι (eA.symm (⟨d.φTop u.val, u.property⟩, w)).val := by
    intro u w
    have h := hψ_glue u (ψ.symm (u, w)).2
    have hback : (ψ (u, (ψ.symm (u, w)).2)).2 = w := by
      have h1' : (u, (ψ.symm (u, w)).2) = ψ.symm (u, w) := Prod.ext rfl rfl
      rw [h1', ψ.apply_symm_apply]
    rwa [hback] at h
  exact ⟨ψ, fun _ _ => rfl, hψ_glue, hψ_inv_glue⟩

-- Step C2: Collar gluing local trivialization at b = realMap d.A.ι a for k = n + 1
lemma cell_step_succ_collar {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))
    (a : Real d.A) :
    ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : realMap d.A.ι a ∈ V)
      (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
      ∀ x, (e x).1.val = realMap q x.val := by
  letI : T2Space (Real d.A) := d.hT2A
  obtain ⟨VA, hVA_open, ha_mem, Z, hZ, eA, heA_proj⟩ := d.hLocA a
  letI : TopologicalSpace Z := hZ
  let Ubd : Set (BoundDelta (n + 1)) := d.φTop ⁻¹' VA
  have hUbd_open : IsOpen Ubd := hVA_open.preimage d.φTop.continuous
  obtain ⟨ψ, hψ_fst, hψ_glue, hψ_inv_glue⟩ := build_transition_psi d VA Z eA heA_proj
  let V : Set (Real B) := extOpen d VA 1
  have hV_open : IsOpen V := extOpen_isOpen d VA 1 hVA_open zero_lt_one
  let CU : Set (Delta (n + 1)) := collarSet d VA 1
  have hCU_open : IsOpen CU := collarSet_isOpen d VA 1 hVA_open
  let colU (t : CU) : Ubd := ⟨(collarHomeo n ⟨t.val, t.property.1⟩).1, t.property.2.1⟩
  have hcolU_cont : Continuous colU :=
    Continuous.subtype_mk
      (continuous_fst.comp ((collarHomeo n).continuous.comp
        (continuous_subtype_val.subtype_mk fun t : CU => t.property.1))) _
  let eCol : CU × Real d.F ≃ₜ CU × Z :=
    { toFun := fun p => (p.1, (ψ (colU p.1, p.2)).2)
      invFun := fun p => (p.1, (ψ.symm (colU p.1, p.2)).2)
      left_inv := fun ⟨t, f⟩ => by
        apply Prod.ext
        · rfl
        have h1' : (colU t, (ψ (colU t, f)).2) = ψ (colU t, f) := Prod.ext (hψ_fst _ _).symm rfl
        change (ψ.symm (colU t, (ψ (colU t, f)).2)).2 = f
        rw [h1', ψ.symm_apply_apply]
      right_inv := fun ⟨t, w⟩ => by
        apply Prod.ext
        · rfl
        have h1' : (colU t, (ψ.symm (colU t, w)).2) = ψ.symm (colU t, w) := by
          apply Prod.ext
          · have := hψ_fst (ψ.symm (colU t, w)).1 (ψ.symm (colU t, w)).2
            rw [Prod.mk.eta, ψ.apply_symm_apply] at this
            exact this
          · rfl
        change (ψ (colU t, (ψ.symm (colU t, w)).2)).2 = w
        rw [h1', ψ.apply_symm_apply]
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.comp (ψ.continuous.comp ((hcolU_cont.comp continuous_fst).prodMk continuous_snd)))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.comp (ψ.symm.continuous.comp ((hcolU_cont.comp continuous_fst).prodMk continuous_snd))) }
  let W := {x : Real M // realMap q x ∈ V}
  let W_A := {y : Real d.MA // realMap d.qA y ∈ VA}
  let W_Δ := {z : Real d.MΔ // (d.eΔ z).1 ∈ CU}
  have hπM_W_A : ∀ y : W_A, realMap q (realMap d.MA.ι y.val) ∈ V := fun y => by
    rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact Or.inl ⟨realMap d.qA y.val, y.property, rfl⟩
  have hπM_W_Δ : ∀ z : W_Δ, realMap q (realMap d.pΔ z.val) ∈ V := fun z => by
    rw [d.hpΔ_comm, ← d.heΔ_fst_eq]; exact Or.inr ⟨(d.eΔ z.val).1, z.property, rfl⟩
  let eA_Z (y : W_A) : Z := (eA y).2
  let eΔ_Z (z : W_Δ) : Z := (eCol (⟨(d.eΔ z.val).1, z.property⟩, (d.eΔ z.val).2)).2
  have he_agree : ∀ (y : W_A) (z : W_Δ), realMap d.MA.ι y.val = realMap d.pΔ z.val → eA_Z y = eΔ_Z z := by
    intro y z hyz
    have hz_bd : ∃ i : Fin (n + 2), (d.eΔ z.val).1.val i = 0 := by
      rw [d.heΔ_fst_eq]; exact (d.hpΔ_mem_MA_iff z.val).mp ⟨y.val, hyz⟩
    let u : BoundDelta (n + 1) := ⟨(d.eΔ z.val).1, hz_bd⟩
    have hu_mem : u ∈ Ubd := by
      have h := z.property.2.1
      have heq_sub : (⟨u.val, z.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      rw [heq_sub, collarHomeo_bound] at h; exact h
    have hu_col : colU ⟨(d.eΔ z.val).1, z.property⟩ = ⟨u, hu_mem⟩ := by
      apply Subtype.ext
      have heq_sub : (⟨u.val, z.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      change (collarHomeo n ⟨u.val, z.property.1⟩).1 = u
      rw [heq_sub, collarHomeo_bound]
    have hglue := hψ_glue ⟨u, hu_mem⟩ (d.eΔ z.val).2
    have hz_eq : d.eΔ.symm (u.val, (d.eΔ z.val).2) = z.val := by
      change d.eΔ.symm (d.eΔ z.val) = z.val; exact d.eΔ.symm_apply_apply z.val
    rw [hz_eq, ← hyz] at hglue
    have hy_eq : y = eA.symm (⟨d.φTop u, hu_mem⟩, (ψ (⟨u, hu_mem⟩, (d.eΔ z.val).2)).2) :=
      Subtype.ext ((realMap_subcomplex_isClosedEmbedding d.MA).injective hglue)
    change (eA y).2 = (ψ (colU ⟨(d.eΔ z.val).1, z.property⟩, (d.eΔ z.val).2)).2
    rw [hy_eq, eA.apply_symm_apply, hu_col]
  have hW_surj : ∀ x : W,
      (∃ y : W_A, realMap d.MA.ι y.val = x.val) ∨ (∃ z : W_Δ, realMap d.pΔ z.val = x.val) := by
    intro x
    obtain ⟨s, hs⟩ := d.hπM_quot.surjective x.val
    cases s with
    | inl y =>
      dsimp only [Sum.elim] at hs
      left
      have hyVA : realMap d.qA y ∈ VA := by
        have hmem : realMap d.A.ι (realMap d.qA y) ∈ V := by
          rw [← realMap_comp, d.hqA_comm, realMap_comp, hs]; exact x.property
        rw [← extOpen_preA d VA 1 zero_lt_one]; exact hmem
      exact ⟨⟨y, hyVA⟩, hs⟩
    | inr z =>
      dsimp only [Sum.elim] at hs
      right
      have hzCU : (d.eΔ z).1 ∈ CU := by
        have hmem : d.σTop (d.eΔ z).1 ∈ V := by
          rw [d.heΔ_fst_eq, ← d.hpΔ_comm, hs]; exact x.property
        dsimp only [CU]
        rw [← extOpen_preΔ d VA 1 zero_lt_one]; exact hmem
      exact ⟨⟨z, hzCU⟩, hs⟩
  let eZ (x : W) : Z :=
    if h : ∃ y : W_A, realMap d.MA.ι y.val = x.val then eA_Z h.choose
    else eΔ_Z ((hW_surj x).resolve_left h).choose
  have heZ_A : ∀ y : W_A, eZ ⟨realMap d.MA.ι y.val, hπM_W_A y⟩ = eA_Z y := by
    intro y
    have hex : ∃ y' : W_A, realMap d.MA.ι y'.val = realMap d.MA.ι y.val := ⟨y, rfl⟩
    simp only [eZ, dif_pos hex]
    have hy_eq : hex.choose = y := Subtype.ext ((realMap_subcomplex_isClosedEmbedding d.MA).injective hex.choose_spec)
    rw [hy_eq]
  have heZ_Δ : ∀ z : W_Δ, eZ ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩ = eΔ_Z z := by
    intro z
    by_cases hex : ∃ y : W_A, realMap d.MA.ι y.val = realMap d.pΔ z.val
    · simp only [eZ, dif_pos hex]
      exact he_agree hex.choose z hex.choose_spec
    · simp only [eZ, dif_neg hex]
      have hz_int : ∀ i : Fin (n + 2), 0 < (realDeltaHomeo (n + 1) (realMap d.qΔ z.val)).val i := by
        intro i
        by_contra hle; push Not at hle
        have h0 : (realDeltaHomeo (n + 1) (realMap d.qΔ z.val)).val i = 0 :=
          le_antisymm hle ((realDeltaHomeo (n + 1) (realMap d.qΔ z.val)).property.1 i)
        obtain ⟨y, hy⟩ := (d.hpΔ_mem_MA_iff z.val).mpr ⟨i, h0⟩
        have hyVA : realMap d.qA y ∈ VA := by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι (realMap d.qA y) ∈ V
          rw [← realMap_comp, d.hqA_comm, realMap_comp, hy]
          exact hπM_W_Δ z
        exact hex ⟨⟨y, hyVA⟩, hy⟩
      have hz_eq : ((hW_surj ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩).resolve_left hex).choose = z := by
        set z' := ((hW_surj ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩).resolve_left hex).choose
        have hspec : realMap d.pΔ z'.val = realMap d.pΔ z.val :=
          ((hW_surj ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩).resolve_left hex).choose_spec
        have hqeq : d.σTop (realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)) =
            d.σTop (realDeltaHomeo (n + 1) (realMap d.qΔ z.val)) := by
          rw [← d.hpΔ_comm, ← d.hpΔ_comm, hspec]
        have hz'_int : ∀ i : Fin (n + 2), 0 < (realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)).val i := fun i => by
          by_contra hle; push Not at hle
          have h0 : (realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)).val i = 0 :=
            le_antisymm hle ((realDeltaHomeo (n + 1) (realMap d.qΔ z'.val)).property.1 i)
          obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff _).mp (hqeq ▸ (d.hσTop_mem_A_iff _).mpr ⟨i, h0⟩)
          linarith [hz_int j]
        exact Subtype.ext (d.hpΔ_inj_int z'.val z.val hz'_int hspec)
      rw [hz_eq]
  let eFun : W → V × Z := fun x => (⟨realMap q x.val, x.property⟩, eZ x)
  have heFun_cont : Continuous eFun := by
    refine Continuous.prodMk (((realMap q).continuous.comp continuous_subtype_val).subtype_mk _) ?_
    have hW_open : IsOpen (realMap q ⁻¹' V) := hV_open.preimage (realMap q).continuous
    have hqW := isQuotientMap_restrict_open d.hπM_quot hW_open
    rw [hqW.continuous_iff]
    let eSumFun : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} → W_A ⊕ W_Δ := fun s =>
      match s with
      | ⟨Sum.inl y, hy⟩ => Sum.inl ⟨y, by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι (realMap d.qA y) ∈ V
          rw [← realMap_comp, d.hqA_comm, realMap_comp]; exact hy⟩
      | ⟨Sum.inr z, hz⟩ => Sum.inr ⟨z, by
          dsimp only [CU]
          rw [← extOpen_preΔ d VA 1 zero_lt_one]
          change d.σTop (d.eΔ z).1 ∈ V
          rw [d.heΔ_fst_eq, ← d.hpΔ_comm]; exact hz⟩
    have heSum_cont : Continuous eSumFun := by
      rw [continuous_def]
      intro U hU
      rw [isOpen_sum_iff] at hU
      have hU1 : IsOpen (Subtype.val '' (Sum.inl ⁻¹' U) : Set (Real d.MA)) :=
        (hVA_open.preimage (realMap d.qA).continuous).isOpenMap_subtype_val _ hU.1
      have hU2 : IsOpen (Subtype.val '' (Sum.inr ⁻¹' U) : Set (Real d.MΔ)) :=
        (hCU_open.preimage (continuous_fst.comp d.eΔ.continuous)).isOpenMap_subtype_val _ hU.2
      let S : Set (Real d.MA ⊕ Real d.MΔ) :=
        (Sum.inl '' (Subtype.val '' (Sum.inl ⁻¹' U))) ∪ (Sum.inr '' (Subtype.val '' (Sum.inr ⁻¹' U)))
      have hS_open : IsOpen S := by
        rw [isOpen_sum_iff]
        constructor
        · convert hU1; ext y; simp [S]
        · convert hU2; ext z; simp [S]
      have hpre : eSumFun ⁻¹' U = Subtype.val ⁻¹' S := by
        ext ⟨s, hs⟩
        cases s with
        | inl y =>
          simp only [Set.mem_preimage, eSumFun, S, Set.mem_union, Set.mem_image,
            Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, exists_eq_right]
          constructor
          · intro hyU; exact ⟨⟨y, _⟩, hyU, rfl⟩
          · rintro ⟨y', hy'U, hy'eq⟩
            have hsub : (⟨y, by
                rw [← extOpen_preA d VA 1 zero_lt_one]
                change realMap d.A.ι (realMap d.qA y) ∈ V
                rw [← realMap_comp, d.hqA_comm, realMap_comp]; exact hs⟩ : W_A) = y' :=
              Subtype.ext hy'eq.symm
            rwa [hsub]
        | inr z =>
          simp only [Set.mem_preimage, eSumFun, S, Set.mem_union, Set.mem_image,
            Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or, exists_eq_right]
          constructor
          · intro hzU; exact ⟨⟨z, _⟩, hzU, rfl⟩
          · rintro ⟨z', hz'U, hz'eq⟩
            have hsub : (⟨z, by
                dsimp only [CU]
                rw [← extOpen_preΔ d VA 1 zero_lt_one]
                change d.σTop (d.eΔ z).1 ∈ V
                rw [d.heΔ_fst_eq, ← d.hpΔ_comm]; exact hs⟩ : W_Δ) = z' :=
              Subtype.ext hz'eq.symm
            rwa [hsub]
      rw [hpre]
      exact hS_open.preimage continuous_subtype_val
    have hcomp_eq : (eZ ∘ fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
        (⟨d.πM x.val, x.property⟩ : W)) = (Sum.elim eA_Z eΔ_Z) ∘ eSumFun := by
      funext ⟨s, hs⟩
      cases s with
      | inl y =>
        dsimp only [Function.comp_apply, eSumFun, CellAttach.πM, Sum.elim]
        exact heZ_A ⟨y, by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι (realMap d.qA y) ∈ V
          rw [← realMap_comp, d.hqA_comm, realMap_comp]; exact hs⟩
      | inr z =>
        dsimp only [Function.comp_apply, eSumFun, CellAttach.πM, Sum.elim]
        exact heZ_Δ ⟨z, by
          dsimp only [CU]
          rw [← extOpen_preΔ d VA 1 zero_lt_one]
          change d.σTop (d.eΔ z).1 ∈ V
          rw [d.heΔ_fst_eq, ← d.hpΔ_comm]; exact hs⟩
    have heA_Z_cont : Continuous eA_Z := continuous_snd.comp eA.continuous
    have heΔ_Z_cont : Continuous eΔ_Z :=
      continuous_snd.comp (eCol.continuous.comp
        (((continuous_fst.comp (d.eΔ.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (d.eΔ.continuous.comp continuous_subtype_val))))
    have hgoal_cont : Continuous (eZ ∘ fun x : {s : Real d.MA ⊕ Real d.MΔ // realMap q (d.πM s) ∈ V} =>
        (⟨d.πM x.val, x.property⟩ : W)) := by
      rw [hcomp_eq]
      exact (Continuous.sumElim heA_Z_cont heΔ_Z_cont).comp heSum_cont
    exact hgoal_cont
  -- Inverse eInv : V × Z → W
  have hV_surj : ∀ v : V, (∃ a' : VA, realMap d.A.ι a'.val = v.val) ∨ (∃ t : CU, d.σTop t.val = v.val) := by
    rintro ⟨v, (⟨a', ha', rfl⟩ | ⟨t, ht, rfl⟩)⟩
    · exact Or.inl ⟨⟨a', ha'⟩, rfl⟩
    · exact Or.inr ⟨⟨t, ht⟩, rfl⟩
  let eInvA (a' : VA) (w : Z) : W :=
    ⟨realMap d.MA.ι (eA.symm (a', w)).val, hπM_W_A (eA.symm (a', w))⟩
  let eInvΔ (t : CU) (w : Z) : W :=
    ⟨realMap d.pΔ (d.eΔ.symm (t.val, (eCol.symm (t, w)).2)),
      hπM_W_Δ ⟨d.eΔ.symm (t.val, (eCol.symm (t, w)).2), by
        rw [d.eΔ.apply_symm_apply]; exact t.property⟩⟩
  have heInv_agree : ∀ (a' : VA) (t : CU) (w : Z),
      realMap d.A.ι a'.val = d.σTop t.val → eInvA a' w = eInvΔ t w := by
    intro a' t w hat
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t.val).mp ⟨a'.val, hat⟩
    let u : BoundDelta (n + 1) := ⟨t.val, i, hi⟩
    have hu_mem : u ∈ Ubd := by
      have h := t.property.2.1
      have heq_sub : (⟨u.val, t.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      rw [heq_sub, collarHomeo_bound] at h; exact h
    have ha'_eq : a' = ⟨d.φTop u, hu_mem⟩ := Subtype.ext
      ((realMap_subcomplex_isClosedEmbedding d.A).injective (hat.trans (d.hσTop_bound u)))
    have hcol_eq : colU t = ⟨u, hu_mem⟩ := by
      apply Subtype.ext
      have heq_sub : (⟨u.val, t.property.1⟩ : {t : Delta (n + 1) // t ≠ bary n}) =
          ⟨u.val, bound_ne_bary n u⟩ := rfl
      change (collarHomeo n ⟨u.val, t.property.1⟩).1 = u
      rw [heq_sub, collarHomeo_bound]
    apply Subtype.ext
    change realMap d.MA.ι (eA.symm (a', w)).val =
      realMap d.pΔ (d.eΔ.symm (u.val, (ψ.symm (colU t, w)).2))
    rw [ha'_eq, hcol_eq]
    exact (hψ_inv_glue ⟨u, hu_mem⟩ w).symm
  let eInv : V × Z → W := fun p =>
    if h : ∃ a' : VA, realMap d.A.ι a'.val = p.1.val then eInvA h.choose p.2
    else eInvΔ ((hV_surj p.1).resolve_left h).choose p.2
  have heInv_A : ∀ (a' : VA) (w : Z),
      eInv (⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩, w) = eInvA a' w := by
    intro a' w
    have hex : ∃ a'' : VA, realMap d.A.ι a''.val = realMap d.A.ι a'.val := ⟨a', rfl⟩
    simp only [eInv, dif_pos hex]
    have ha_eq : hex.choose = a' := Subtype.ext ((realMap_subcomplex_isClosedEmbedding d.A).injective hex.choose_spec)
    rw [ha_eq]
  have heInv_Δ : ∀ (t : CU) (w : Z),
      eInv (⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩, w) = eInvΔ t w := by
    intro t w
    by_cases hex : ∃ a' : VA, realMap d.A.ι a'.val = d.σTop t.val
    · simp only [eInv, dif_pos hex]
      exact heInv_agree hex.choose t w hex.choose_spec
    · simp only [eInv, dif_neg hex]
      have ht_int : ∀ i : Fin (n + 2), 0 < t.val.val i := fun i => by
        by_contra hle; push Not at hle
        have h0 : t.val.val i = 0 := le_antisymm hle (t.val.property.1 i)
        obtain ⟨a', ha'⟩ := (d.hσTop_mem_A_iff t.val).mpr ⟨i, h0⟩
        have ha'VA : a' ∈ VA := by
          rw [← extOpen_preA d VA 1 zero_lt_one]
          change realMap d.A.ι a' ∈ V
          rw [ha']; exact Or.inr ⟨t.val, t.property, rfl⟩
        exact hex ⟨⟨a', ha'VA⟩, ha'⟩
      have ht_eq : ((hV_surj ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩).resolve_left hex).choose = t := by
        set t' := ((hV_surj ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩).resolve_left hex).choose
        have hspec : d.σTop t'.val = d.σTop t.val :=
          ((hV_surj ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩).resolve_left hex).choose_spec
        have ht'_int : ∀ i : Fin (n + 2), 0 < t'.val.val i := fun i => by
          by_contra hle; push Not at hle
          have h0 : t'.val.val i = 0 := le_antisymm hle (t'.val.property.1 i)
          obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t.val).mp (hspec ▸ (d.hσTop_mem_A_iff t'.val).mpr ⟨i, h0⟩)
          linarith [ht_int j]
        exact Subtype.ext (congrArg (fun p : IntDelta (n + 1) => p.val) (d.hσTop_inj_int ⟨t'.val, ht'_int⟩ ⟨t.val, ht_int⟩ hspec))
      rw [ht_eq]
  have hleft : ∀ x : W, eInv (eFun x) = x := by
    intro x
    rcases hW_surj x with ⟨y, hy⟩ | ⟨z, hz⟩
    · have hx_eq : x = ⟨realMap d.MA.ι y.val, hπM_W_A y⟩ := Subtype.ext hy.symm
      rw [hx_eq]
      let a' : VA := ⟨realMap d.qA y.val, y.property⟩
      have hq_eq : realMap q (realMap d.MA.ι y.val) = realMap d.A.ι a'.val := by
        rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
      have hv_eq : (⟨realMap q (realMap d.MA.ι y.val), hπM_W_A y⟩ : V) =
          ⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩ := Subtype.ext hq_eq
      change eInv (⟨realMap q (realMap d.MA.ι y.val), hπM_W_A y⟩, eZ ⟨realMap d.MA.ι y.val, hπM_W_A y⟩) = _
      rw [hv_eq, heZ_A y, heInv_A a']
      apply Subtype.ext
      change realMap d.MA.ι (eA.symm (a', (eA y).2)).val = realMap d.MA.ι y.val
      have heA_eta : (a', (eA y).2) = eA y := by
        apply Prod.ext
        · exact Subtype.ext (heA_proj y).symm
        · rfl
      rw [heA_eta, eA.symm_apply_apply]
    · have hx_eq : x = ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩ := Subtype.ext hz.symm
      rw [hx_eq]
      let t0 : CU := ⟨(d.eΔ z.val).1, z.property⟩
      have hq_eq : realMap q (realMap d.pΔ z.val) = d.σTop t0.val := by
        rw [d.hpΔ_comm, ← d.heΔ_fst_eq]
      have hv_eq : (⟨realMap q (realMap d.pΔ z.val), hπM_W_Δ z⟩ : V) =
          ⟨d.σTop t0.val, Or.inr ⟨t0.val, t0.property, rfl⟩⟩ := Subtype.ext hq_eq
      change eInv (⟨realMap q (realMap d.pΔ z.val), hπM_W_Δ z⟩, eZ ⟨realMap d.pΔ z.val, hπM_W_Δ z⟩) = _
      rw [hv_eq, heZ_Δ z, heInv_Δ t0]
      apply Subtype.ext
      change realMap d.pΔ (d.eΔ.symm (t0.val, (eCol.symm (t0,
        (eCol (t0, (d.eΔ z.val).2)).2)).2)) = realMap d.pΔ z.val
      have hcol_eta : (t0, (eCol (t0, (d.eΔ z.val).2)).2) = eCol (t0, (d.eΔ z.val).2) := Prod.ext rfl rfl
      rw [hcol_eta, eCol.symm_apply_apply]
      change realMap d.pΔ (d.eΔ.symm (d.eΔ z.val)) = realMap d.pΔ z.val
      rw [d.eΔ.symm_apply_apply]
  have hright : ∀ p : V × Z, eFun (eInv p) = p := by
    rintro ⟨v, w⟩
    rcases hV_surj v with ⟨a', ha'⟩ | ⟨t, ht⟩
    · have hv_eq : v = ⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩ := Subtype.ext ha'.symm
      rw [hv_eq, heInv_A a']
      apply Prod.ext
      · apply Subtype.ext
        change realMap q (realMap d.MA.ι (eA.symm (a', w)).val) = realMap d.A.ι a'.val
        rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
        congr 1
        have := heA_proj (eA.symm (a', w))
        rw [eA.apply_symm_apply] at this
        exact this.symm
      · change eZ ⟨realMap d.MA.ι (eA.symm (a', w)).val, hπM_W_A (eA.symm (a', w))⟩ = w
        rw [heZ_A (eA.symm (a', w))]
        change (eA (eA.symm (a', w))).2 = w
        rw [eA.apply_symm_apply]
    · have hv_eq : v = ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩ := Subtype.ext ht.symm
      rw [hv_eq, heInv_Δ t]
      let z0 : W_Δ := ⟨d.eΔ.symm (t.val, (eCol.symm (t, w)).2), by
        rw [d.eΔ.apply_symm_apply]; exact t.property⟩
      apply Prod.ext
      · apply Subtype.ext
        change realMap q (realMap d.pΔ z0.val) = d.σTop t.val
        rw [d.hpΔ_comm, ← d.heΔ_fst_eq, d.eΔ.apply_symm_apply]
      · change eZ ⟨realMap d.pΔ z0.val, hπM_W_Δ z0⟩ = w
        rw [heZ_Δ z0]
        change (eCol (⟨(d.eΔ z0.val).1, z0.property⟩, (d.eΔ z0.val).2)).2 = w
        have h1' : (⟨(d.eΔ z0.val).1, z0.property⟩, (d.eΔ z0.val).2) = eCol.symm (t, w) := by
          apply Prod.ext
          · apply Subtype.ext; exact congrArg (fun p : Delta (n + 1) × Real d.F => p.1) (d.eΔ.apply_symm_apply _)
          · exact congrArg (fun p : Delta (n + 1) × Real d.F => p.2) (d.eΔ.apply_symm_apply _)
        rw [h1', eCol.apply_symm_apply]
  have heInvA_cont : Continuous (fun p : VA × Z => eInvA p.1 p.2) :=
    ((realMap d.MA.ι).continuous.comp (continuous_subtype_val.comp eA.symm.continuous)).subtype_mk _
  have heInvΔ_cont : Continuous (fun p : CU × Z => eInvΔ p.1 p.2) :=
    ((realMap d.pΔ).continuous.comp (d.eΔ.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp eCol.symm.continuous)))).subtype_mk _
  have heInv_cont : Continuous eInv := by
    rw [continuous_iff_continuousAt]
    rintro ⟨v, w⟩
    rw [ContinuousAt, tendsto_nhds]
    intro O hO hmemO
    by_cases hvA : v.val ∈ Set.range (realMap d.A.ι)
    · obtain ⟨a_raw, ha_raw⟩ := hvA
      have ha_VA : a_raw ∈ VA := by
        rw [← extOpen_preA d VA 1 zero_lt_one]
        change realMap d.A.ι a_raw ∈ V
        rw [ha_raw]; exact v.property
      let a' : VA := ⟨a_raw, ha_VA⟩
      have hv_eq : v = ⟨realMap d.A.ι a'.val, Or.inl ⟨a'.val, a'.property, rfl⟩⟩ := Subtype.ext ha_raw.symm
      have hmemA : eInvA a' w ∈ O := by
        have := hmemO; rw [hv_eq, heInv_A] at this; exact this
      have hnhdsA : (fun p : VA × Z => eInvA p.1 p.2) ⁻¹' O ∈ 𝓝 (a', w) :=
        (hO.preimage heInvA_cont).mem_nhds hmemA
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhdsA
      obtain ⟨S0, hS0, T0, hT0, hST0⟩ := hnhdsA
      obtain ⟨W0_sub, hW0_sub_S0, hW0_sub_open, ha'_W0⟩ := mem_nhds_iff.mp hS0
      obtain ⟨U0, hU0_T0, hU0_open, hw_U0⟩ := mem_nhds_iff.mp hT0
      let W0 : Set (Real d.A) := Subtype.val '' W0_sub
      have hW0_open : IsOpen W0 := hVA_open.isOpenMap_subtype_val _ hW0_sub_open
      have ha'_mem_W0 : a'.val ∈ W0 := ⟨a', ha'_W0, rfl⟩
      let K : Set (BoundDelta (n + 1)) := d.φTop ⁻¹' {a'.val}
      have hK_closed : IsClosed K := isClosed_singleton.preimage d.φTop.continuous
      have hBound_closed : IsClosed (Set.ofPred (fun t : Delta (n + 1) => ∃ i : Fin (n + 2), t.val i = 0)) := by
        have heq : Set.ofPred (fun t : Delta (n + 1) => ∃ i : Fin (n + 2), t.val i = 0) =
            ⋃ i : Fin (n + 2), Set.ofPred (fun t : Delta (n + 1) => t.val i = 0) := by ext t; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun i =>
          isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
      haveI : CompactSpace (BoundDelta (n + 1)) := isCompact_iff_compactSpace.mp hBound_closed.isCompact
      have hK_compact : IsCompact K := hK_closed.isCompact
      have hlocal : ∀ u ∈ K, ∃ (Nu : Set (BoundDelta (n + 1))) (εu : ℝ) (Uu : Set Z),
          IsOpen Nu ∧ u ∈ Nu ∧ Nu ⊆ Ubd ∧ 0 < εu ∧ εu ≤ 1 ∧ IsOpen Uu ∧ w ∈ Uu ∧
          ∀ (t' : CU) (w' : Z),
            (collarHomeo n ⟨t'.val, t'.property.1⟩).1 ∈ Nu →
            (collarHomeo n ⟨t'.val, t'.property.1⟩).2.val < εu →
            w' ∈ Uu → eInvΔ t' w' ∈ O := by
        intro u huK
        have hu_mem_Ubd : u ∈ Ubd := by
          change d.φTop u ∈ VA; rw [Set.mem_preimage, Set.mem_singleton_iff] at huK; rw [huK]; exact a'.property
        have hu_CU : u.val ∈ CU := ⟨bound_ne_bary n u, by rw [collarHomeo_bound]; exact hu_mem_Ubd,
          by rw [collarHomeo_bound]; exact zero_lt_one⟩
        have hmemΔ : eInvΔ ⟨u.val, hu_CU⟩ w ∈ O := by
          have hagree := heInv_agree a' ⟨u.val, hu_CU⟩ w (by
            rw [d.hσTop_bound u]; congr 1; exact (Set.mem_singleton_iff.mp huK).symm)
          rw [← hagree]; exact hmemA
        have hnhdsΔ : (fun p : CU × Z => eInvΔ p.1 p.2) ⁻¹' O ∈ 𝓝 (⟨u.val, hu_CU⟩, w) :=
          (hO.preimage heInvΔ_cont).mem_nhds hmemΔ
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhdsΔ
        obtain ⟨SD, hSD, TD, hTD, hSTD⟩ := hnhdsΔ
        obtain ⟨WD_sub, hWD_SD, hWD_open, hu_WD⟩ := mem_nhds_iff.mp hSD
        obtain ⟨Uu, hUu_TD, hUu_open, hw_Uu⟩ := mem_nhds_iff.mp hTD
        let WD : Set (Delta (n + 1)) := Subtype.val '' WD_sub
        have hWD_open_D : IsOpen WD := hCU_open.isOpenMap_subtype_val _ hWD_open
        let gCol : BoundDelta (n + 1) × Set.Ico (0 : ℝ) 1 → Delta (n + 1) :=
          fun p => ((collarHomeo n).symm p).val
        have hgCol_cont : Continuous gCol := continuous_subtype_val.comp (collarHomeo n).symm.continuous
        have hgCol_u : gCol (u, ⟨0, le_rfl, zero_lt_one⟩) = u.val := by
          change ((collarHomeo n).symm (u, ⟨0, le_rfl, zero_lt_one⟩)).val = u.val
          rw [← collarHomeo_bound n u, (collarHomeo n).symm_apply_apply]
        have hnhds_col : gCol ⁻¹' WD ∈ 𝓝 (u, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) :=
          (hWD_open_D.preimage hgCol_cont).mem_nhds
            (by rw [Set.mem_preimage, hgCol_u]; exact ⟨⟨u.val, hu_CU⟩, hu_WD, rfl⟩)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_col
        obtain ⟨Nu0, hNu0, I0, hI0, hNI⟩ := hnhds_col
        obtain ⟨Nu1, hNu1_sub, hNu1_open, hu_Nu1⟩ := mem_nhds_iff.mp hNu0
        let Nu : Set (BoundDelta (n + 1)) := Nu1 ∩ Ubd
        have hNu_open : IsOpen Nu := hNu1_open.inter hUbd_open
        have hu_Nu : u ∈ Nu := ⟨hu_Nu1, hu_mem_Ubd⟩
        obtain ⟨ε0, hε0_pos, hball⟩ := Metric.mem_nhds_iff.mp hI0
        let εu : ℝ := min ε0 1
        have hεu_pos : 0 < εu := lt_min hε0_pos zero_lt_one
        have hεu_le : εu ≤ 1 := min_le_right _ _
        refine ⟨Nu, εu, Uu, hNu_open, hu_Nu, Set.inter_subset_right, hεu_pos, hεu_le, hUu_open, hw_Uu, ?_⟩
        intro t' w' ht'Nu ht'ε hw'Uu
        have hsI0 : (collarHomeo n ⟨t'.val, t'.property.1⟩).2 ∈ I0 := by
          apply hball
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg (collarHomeo n ⟨t'.val, t'.property.1⟩).2.property.1]
          exact lt_of_lt_of_le ht'ε (min_le_left _ _)
        have ht'WD : t'.val ∈ WD := by
          have hmem := @hNI (collarHomeo n ⟨t'.val, t'.property.1⟩) ⟨hNu1_sub ht'Nu.1, hsI0⟩
          change ((collarHomeo n).symm (collarHomeo n ⟨t'.val, t'.property.1⟩)).val ∈ WD at hmem
          rwa [(collarHomeo n).symm_apply_apply] at hmem
        obtain ⟨t'', ht''WD, ht''eq⟩ := ht'WD
        have ht'_eq : t' = t'' := Subtype.ext ht''eq.symm
        rw [ht'_eq]
        exact @hSTD (t'', w') ⟨hWD_SD ht''WD, hUu_TD hw'Uu⟩
      choose Nu εu Uu hNu_open hu_Nu hNu_sub hεu_pos hεu_le hUu_open hw_Uu hloc_spec using hlocal
      have hK_cov : K ⊆ ⋃ u : K, Nu u.val u.property := fun u hu =>
        Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hu_Nu u hu⟩
      obtain ⟨F_fin, hF_cov⟩ := hK_compact.elim_finite_subcover (fun u : K => Nu u.val u.property)
        (fun u => hNu_open u.val u.property) hK_cov
      let N_all : Set (BoundDelta (n + 1)) := ⋃ u ∈ F_fin, Nu u.val u.property
      have hN_open : IsOpen N_all := isOpen_biUnion fun u _ => hNu_open u.val u.property
      have hComp_closed : IsClosed (d.φTop '' N_allᶜ) :=
        (hN_open.isClosed_compl.isCompact.image d.φTop.continuous).isClosed
      have ha'_notMem : a'.val ∉ d.φTop '' N_allᶜ := by
        rintro ⟨u, huN, hua⟩
        exact huN (hF_cov hua)
      let W1 : Set (Real d.A) := W0 \ (d.φTop '' N_allᶜ)
      have hW1_open : IsOpen W1 := hW0_open.inter hComp_closed.isOpen_compl
      have ha'_W1 : a'.val ∈ W1 := ⟨ha'_mem_W0, ha'_notMem⟩
      have hW1_pre : d.φTop ⁻¹' W1 ⊆ N_all := by
        intro u hu
        by_contra huN
        exact hu.2 ⟨u, huN, rfl⟩
      let ε_val : ℝ := if hne : F_fin.Nonempty then F_fin.inf' hne (fun u => εu u.val u.property) else 1
      have hε_pos : 0 < ε_val := by
        by_cases hne : F_fin.Nonempty
        · simp only [ε_val, dif_pos hne]
          exact (Finset.lt_inf'_iff hne).mpr fun u _ => hεu_pos u.val u.property
        · simp only [ε_val, dif_neg hne]; exact zero_lt_one
      have hε_le : ∀ u ∈ F_fin, ε_val ≤ εu u.val u.property := by
        intro u hu
        have hne : F_fin.Nonempty := ⟨u, hu⟩
        simp only [ε_val, dif_pos hne]
        exact Finset.inf'_le _ hu
      let U_all : Set Z := U0 ∩ ⋂ u ∈ F_fin, Uu u.val u.property
      have hU_all_open : IsOpen U_all :=
        hU0_open.inter (isOpen_biInter_finset fun u _ => hUu_open u.val u.property)
      have hw_U_all : w ∈ U_all := ⟨hw_U0, Set.mem_iInter₂.mpr fun u _ => hw_Uu u.val u.property⟩
      let W_B : Set (Real B) := extOpen d W1 ε_val
      have hW_B_open : IsOpen W_B := extOpen_isOpen d W1 ε_val hW1_open hε_pos
      let W_V : Set V := Subtype.val ⁻¹' W_B
      have hW_V_open : IsOpen W_V := hW_B_open.preimage continuous_subtype_val
      have hv_W_V : v ∈ W_V := by
        change v.val ∈ extOpen d W1 ε_val
        rw [hv_eq]; exact Or.inl ⟨a'.val, ha'_W1, rfl⟩
      refine Filter.mem_of_superset ((hW_V_open.prod hU_all_open).mem_nhds ⟨hv_W_V, hw_U_all⟩) ?_
      rintro ⟨v', w'⟩ ⟨hv'W, hw'U⟩
      rcases hV_surj v' with ⟨a'', ha''⟩ | ⟨t', ht'⟩
      · have hv'_eq : v' = ⟨realMap d.A.ι a''.val, Or.inl ⟨a''.val, a''.property, rfl⟩⟩ := Subtype.ext ha''.symm
        rw [Set.mem_preimage, hv'_eq, heInv_A]
        have ha''_W1 : a''.val ∈ W1 := by
          rw [← extOpen_preA d W1 ε_val hε_pos]
          change realMap d.A.ι a''.val ∈ extOpen d W1 ε_val
          rw [ha'']; exact hv'W
        have ha''_W0_sub : a'' ∈ W0_sub := by
          obtain ⟨x, hxW0, hxeq⟩ := ha''_W1.1
          have : a'' = x := Subtype.ext hxeq.symm
          rwa [this]
        exact @hST0 (a'', w') ⟨hW0_sub_S0 ha''_W0_sub, hU0_T0 hw'U.1⟩
      · have hv'_eq : v' = ⟨d.σTop t'.val, Or.inr ⟨t'.val, t'.property, rfl⟩⟩ := Subtype.ext ht'.symm
        rw [Set.mem_preimage, hv'_eq, heInv_Δ]
        have ht'_col : t'.val ∈ collarSet d W1 ε_val := by
          rw [← extOpen_preΔ d W1 ε_val hε_pos]
          change d.σTop t'.val ∈ extOpen d W1 ε_val
          rw [ht']; exact hv'W
        rcases ht'_col with ⟨_, ht'_col1, ht'_col2⟩
        have hu_N : (collarHomeo n ⟨t'.val, t'.property.1⟩).1 ∈ N_all := hW1_pre ht'_col1
        obtain ⟨u, huF, huNu⟩ := Set.mem_iUnion₂.mp hu_N
        have hs_lt : (collarHomeo n ⟨t'.val, t'.property.1⟩).2.val < εu u.val u.property :=
          lt_of_lt_of_le ht'_col2 (hε_le u huF)
        have hw'_Uu : w' ∈ Uu u.val u.property := Set.mem_iInter₂.mp hw'U.2 u huF
        exact hloc_spec u.val u.property t' w' huNu hs_lt hw'_Uu
    · have ht_ex : ∃ t : CU, d.σTop t.val = v.val :=
        (hV_surj v).resolve_left (fun ⟨a', ha'⟩ => hvA ⟨a'.val, ha'⟩)
      obtain ⟨t, ht⟩ := ht_ex
      have ht_int : ∀ i : Fin (n + 2), 0 < t.val.val i := fun i =>
        lt_of_le_of_ne (t.val.property.1 i) (fun h => hvA (ht ▸ (d.hσTop_mem_A_iff t.val).mpr ⟨i, h.symm⟩))
      have hv_eq : v = ⟨d.σTop t.val, Or.inr ⟨t.val, t.property, rfl⟩⟩ := Subtype.ext ht.symm
      have hmemΔ : eInvΔ t w ∈ O := by
        have := hmemO; rw [hv_eq, heInv_Δ] at this; exact this
      have hnhdsΔ : (fun p : CU × Z => eInvΔ p.1 p.2) ⁻¹' O ∈ 𝓝 (t, w) :=
        (hO.preimage heInvΔ_cont).mem_nhds hmemΔ
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhdsΔ
      obtain ⟨SD, hSD, TD, hTD, hSTD⟩ := hnhdsΔ
      obtain ⟨WD_sub, hWD_SD, hWD_open, ht_WD⟩ := mem_nhds_iff.mp hSD
      obtain ⟨U_w, hUw_TD, hU_w_open, hw_Uw⟩ := mem_nhds_iff.mp hTD
      have hIntOpen : IsOpen (Set.ofPred (fun t' : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t'.val i)) :=
        isOpen_intDelta n
      let WD_int : Set (Delta (n + 1)) :=
        (Subtype.val '' WD_sub) ∩ Set.ofPred (fun t' : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t'.val i)
      have hWD_int_open : IsOpen WD_int := (hCU_open.isOpenMap_subtype_val _ hWD_open).inter hIntOpen
      let W_B : Set (Real B) := d.σTop '' WD_int
      have hW_B_open : IsOpen W_B := by
        rw [← d.hπB_quot.isOpen_preimage, isOpen_sum_iff]
        refine ⟨?_, ?_⟩
        · convert isOpen_empty; ext a''
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W_B, Set.mem_image]
          rintro ⟨t', ht', ha''⟩
          obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t').mp ⟨a'', ha''.symm⟩
          linarith [ht'.2 i]
        · have hpre : d.σTop ⁻¹' W_B = WD_int := by
            ext t'
            simp only [Set.mem_preimage, W_B, Set.mem_image]
            constructor
            · rintro ⟨t'', ht'', heq⟩
              have ht'_int : ∀ i, 0 < t'.val i := by
                by_contra h; push Not at h; obtain ⟨i, hi⟩ := h
                have h0 := le_antisymm hi (t'.property.1 i)
                obtain ⟨j, hj⟩ := (d.hσTop_mem_A_iff t'').mp (heq ▸ (d.hσTop_mem_A_iff t').mpr ⟨i, h0⟩)
                linarith [ht''.2 j]
              have hEq : t'' = t' := congrArg Subtype.val (d.hσTop_inj_int ⟨t'', ht''.2⟩ ⟨t', ht'_int⟩ heq)
              rwa [← hEq]
            · intro h; exact ⟨t', h, rfl⟩
          exact hpre.symm ▸ hWD_int_open
      let W_V : Set V := Subtype.val ⁻¹' W_B
      have hW_V_open : IsOpen W_V := hW_B_open.preimage continuous_subtype_val
      have hv_W_V : v ∈ W_V := ⟨t.val, ⟨⟨t, ht_WD, rfl⟩, ht_int⟩, ht⟩
      refine Filter.mem_of_superset ((hW_V_open.prod hU_w_open).mem_nhds ⟨hv_W_V, hw_Uw⟩) ?_
      rintro ⟨v', w'⟩ ⟨⟨t_val, ⟨⟨t', ht'WD, rfl⟩, _⟩, ht'_eq⟩, hw'U⟩
      have hv'_eq : v' = ⟨d.σTop t'.val, Or.inr ⟨t'.val, t'.property, rfl⟩⟩ := Subtype.ext ht'_eq.symm
      rw [Set.mem_preimage, hv'_eq, heInv_Δ]
      exact @hSTD (t', w') ⟨hWD_SD ht'WD, hUw_TD hw'U⟩
  let e : W ≃ₜ V × Z :=
    { toFun := eFun
      invFun := eInv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := heFun_cont
      continuous_invFun := heInv_cont }
  refine ⟨V, hV_open, Or.inl ⟨a, ha_mem, rfl⟩, Z, hZ, e, fun _ => rfl⟩

-- Step D: Interior cell local trivialization at b ∉ range (realMap d.A.ι) for k = n + 1
lemma cell_step_succ_int_base {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1)) :
    ∃ eV : IntDelta (n + 1) ≃ₜ ((Set.range (realMap d.A.ι))ᶜ : Set (Real B)),
      ∀ t : IntDelta (n + 1), (eV t).val = d.σTop t.val := by
  let V : Set (Real B) := (Set.range (realMap d.A.ι))ᶜ
  have hV_open : IsOpen V := (realMap_subcomplex_isClosedEmbedding d.A).isClosed_range.isOpen_compl
  have hInt_mem : ∀ t : IntDelta (n + 1), d.σTop t.val ∈ V := fun t h => by
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff t.val).mp h
    linarith [t.property i]
  have hInt_bij : Function.Bijective (fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) := by
    constructor
    · intro t₁ t₂ h; exact d.hσTop_inj_int t₁ t₂ (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := d.hπB_quot.surjective x
      cases s with
      | inl a => exact False.elim (hx ⟨a, rfl⟩)
      | inr t =>
        have ht_int : ∀ i, 0 < t.val i := fun i =>
          lt_of_le_of_ne (t.property.1 i) (fun h => hx ((d.hσTop_mem_A_iff t).mpr ⟨i, h.symm⟩))
        exact ⟨⟨t, ht_int⟩, rfl⟩
  have hInt_open : IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) :=
    isOpen_intDelta n
  have hInt_quot : Topology.IsQuotientMap (fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) := by
    have hqV := isQuotientMap_restrict_open d.hπB_quot hV_open
    let g : {s : Real d.A ⊕ Delta (n + 1) // Sum.elim (realMap d.A.ι) d.σTop s ∈ V} → IntDelta (n + 1) := fun s =>
      match s with
      | ⟨Sum.inl a, ha⟩ => False.elim (ha ⟨a, rfl⟩)
      | ⟨Sum.inr t, ht⟩ => ⟨t, fun i =>
          lt_of_le_of_ne (t.property.1 i) (fun h => ht ((d.hσTop_mem_A_iff t).mpr ⟨i, h.symm⟩))⟩
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro U hU
      have hU_D : IsOpen (Subtype.val '' U : Set (Delta (n + 1))) := hInt_open.isOpenMap_subtype_val _ hU
      have hpre : g ⁻¹' U = Subtype.val ⁻¹' (Sum.inr '' (Subtype.val '' U)) := by
        ext ⟨s, hs⟩
        cases s with
        | inl a => exact False.elim (hs ⟨a, rfl⟩)
        | inr t =>
          simp only [Set.mem_preimage, Set.mem_image, Sum.inr.injEq, exists_eq_right]
          constructor
          · intro h; exact ⟨g ⟨Sum.inr t, hs⟩, h, rfl⟩
          · rintro ⟨t', ht'U, ht'eq⟩
            have hEq : g ⟨Sum.inr t, hs⟩ = t' := Subtype.ext ht'eq.symm
            rwa [hEq]
      rw [hpre]
      exact (isOpen_sum_iff.mpr ⟨by convert isOpen_empty; ext; simp, by convert hU_D; ext; simp⟩).preimage continuous_subtype_val
    refine isQuotientMap_of_surj_isOpen_iff hInt_bij.2 fun U => ⟨fun hU =>
      hU.preimage ((d.σTop.continuous.comp continuous_subtype_val).subtype_mk _), fun hpre => ?_⟩
    rw [← hqV.isOpen_preimage]
    have hEq : (fun x : {s : Real d.A ⊕ Delta (n + 1) // Sum.elim (realMap d.A.ι) d.σTop s ∈ V} =>
        (⟨Sum.elim (realMap d.A.ι) d.σTop x.val, x.property⟩ : V)) ⁻¹' U =
        g ⁻¹' ((fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) ⁻¹' U) := by
      ext ⟨s, hs⟩
      cases s with
      | inl a => exact False.elim (hs ⟨a, rfl⟩)
      | inr t => rfl
    rw [hEq]
    exact hpre.preimage hg_cont
  let eV : IntDelta (n + 1) ≃ₜ V :=
    { toEquiv := Equiv.ofBijective _ hInt_bij
      continuous_toFun := (d.σTop.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        rw [← hInt_quot.isOpen_preimage]
        have heq : (fun t : IntDelta (n + 1) => (⟨d.σTop t.val, hInt_mem t⟩ : V)) ⁻¹'
            ((Equiv.ofBijective _ hInt_bij).symm ⁻¹' U) = U := by
          ext t
          simp only [Set.mem_preimage]
          change (Equiv.ofBijective _ hInt_bij).symm (Equiv.ofBijective _ hInt_bij t) ∈ U ↔ t ∈ U
          rw [Equiv.symm_apply_apply]
        exact heq.symm ▸ hU }
  exact ⟨eV, fun _ => rfl⟩

lemma cell_step_succ_int_total {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1)) :
    ∃ eW : {z : Real d.MΔ // ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i} ≃ₜ
        {e : Real M // realMap q e ∈ ((Set.range (realMap d.A.ι))ᶜ : Set (Real B))},
      ∀ z, (eW z).val = realMap d.pΔ z.val := by
  let V : Set (Real B) := (Set.range (realMap d.A.ι))ᶜ
  have hV_open : IsOpen V := (realMap_subcomplex_isClosedEmbedding d.A).isClosed_range.isOpen_compl
  have hInt_open : IsOpen (Set.ofPred (fun t : Delta (n + 1) => ∀ i : Fin (n + 2), 0 < t.val i)) :=
    isOpen_intDelta n
  let IntMΔ := {z : Real d.MΔ // ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i}
  have hIntMΔ_open : IsOpen (Set.ofPred (fun z : Real d.MΔ => ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i)) :=
    hInt_open.preimage (continuous_fst.comp d.eΔ.continuous)
  have hIntMΔ_mem : ∀ z : IntMΔ, realMap q (realMap d.pΔ z.val) ∈ V := fun z h => by
    rw [d.hpΔ_comm, ← d.heΔ_fst_eq] at h
    obtain ⟨i, hi⟩ := (d.hσTop_mem_A_iff _).mp h
    linarith [z.property i]
  have hIntMΔ_bij : Function.Bijective (fun z : IntMΔ =>
      (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
    constructor
    · intro z₁ z₂ h
      refine Subtype.ext (d.hpΔ_inj_int z₁.val z₂.val (fun i => ?_) (congrArg Subtype.val h))
      rw [← d.heΔ_fst_eq]; exact z₁.property i
    · rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := d.hπM_quot.surjective x
      cases s with
      | inl y =>
        exfalso; apply hx
        change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
        rw [← realMap_comp, ← d.hqA_comm, realMap_comp]
        exact ⟨realMap d.qA y, rfl⟩
      | inr z =>
        have hz_int : ∀ i, 0 < (d.eΔ z).1.val i := fun i =>
          lt_of_le_of_ne ((d.eΔ z).1.property.1 i) (fun h => hx (by
            change realMap q (realMap d.pΔ z) ∈ Set.range (realMap d.A.ι)
            rw [d.hpΔ_comm, ← d.heΔ_fst_eq]; exact (d.hσTop_mem_A_iff _).mpr ⟨i, h.symm⟩))
        exact ⟨⟨z, hz_int⟩, rfl⟩
  have hIntMΔ_quot : Topology.IsQuotientMap (fun z : IntMΔ =>
      (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) := by
    have hqW := isQuotientMap_restrict_open d.hπM_quot (hV_open.preimage (realMap q).continuous)
    let g : {s : Real (d.A.preimage q) ⊕ Real (Limits.pullback q d.σ) //
        realMap q (Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) s) ∈ V} →
        IntMΔ := fun s =>
      match s with
      | ⟨Sum.inl y, hy⟩ => False.elim (hy (by
          change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
          rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact ⟨realMap d.qA y, rfl⟩))
      | ⟨Sum.inr z, hz⟩ => ⟨z, fun i =>
          lt_of_le_of_ne ((d.eΔ z).1.property.1 i) (fun h => hz (by
            change realMap q (realMap d.pΔ z) ∈ Set.range (realMap d.A.ι)
            rw [d.hpΔ_comm, ← d.heΔ_fst_eq]; exact (d.hσTop_mem_A_iff _).mpr ⟨i, h.symm⟩))⟩
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro U hU
      have hU_M : IsOpen (Subtype.val '' U : Set (Real d.MΔ)) := hIntMΔ_open.isOpenMap_subtype_val _ hU
      have hpre : g ⁻¹' U = Subtype.val ⁻¹' (Sum.inr '' (Subtype.val '' U)) := by
        ext ⟨s, hs⟩
        cases s with
        | inl y =>
          exact False.elim (hs (by
            change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
            rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact ⟨realMap d.qA y, rfl⟩))
        | inr z =>
          simp only [Set.mem_preimage, Set.mem_image, Sum.inr.injEq, exists_eq_right]
          constructor
          · intro h; exact ⟨g ⟨Sum.inr z, hs⟩, h, rfl⟩
          · rintro ⟨z', hz'U, hz'eq⟩
            have hEq : g ⟨Sum.inr z, hs⟩ = z' := Subtype.ext hz'eq.symm
            rwa [hEq]
      rw [hpre]
      exact (isOpen_sum_iff.mpr ⟨by convert isOpen_empty; ext; simp, by convert hU_M; ext; simp⟩).preimage continuous_subtype_val
    refine isQuotientMap_of_surj_isOpen_iff hIntMΔ_bij.2 fun U => ⟨fun hU =>
      hU.preimage (((realMap d.pΔ).continuous.comp continuous_subtype_val).subtype_mk _), fun hpre => ?_⟩
    rw [← hqW.isOpen_preimage]
    have hEq : (fun x : {s : Real (d.A.preimage q) ⊕ Real (Limits.pullback q d.σ) //
        realMap q (Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) s) ∈ V} =>
        (⟨Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) x.val, x.property⟩ :
          {e : Real M // realMap q e ∈ V})) ⁻¹' U =
        g ⁻¹' ((fun z : IntMΔ => (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
      ext ⟨s, hs⟩
      cases s with
      | inl y =>
        exact False.elim (hs (by
          change realMap q (realMap d.MA.ι y) ∈ Set.range (realMap d.A.ι)
          rw [← realMap_comp, ← d.hqA_comm, realMap_comp]; exact ⟨realMap d.qA y, rfl⟩))
      | inr z => rfl
    have hopen : IsOpen ((fun x : {s : Real (d.A.preimage q) ⊕ Real (Limits.pullback q d.σ) //
        realMap q (Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) s) ∈ V} =>
        (⟨Sum.elim (realMap (d.A.preimage q).ι) (realMap (Limits.pullback.fst q d.σ)) x.val, x.property⟩ :
          {e : Real M // realMap q e ∈ V})) ⁻¹' U) := by
      rw [hEq]
      exact hpre.preimage hg_cont
    exact hopen
  let eW : IntMΔ ≃ₜ {e : Real M // realMap q e ∈ V} :=
    { toEquiv := Equiv.ofBijective _ hIntMΔ_bij
      continuous_toFun := ((realMap d.pΔ).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        rw [← hIntMΔ_quot.isOpen_preimage]
        have heq : (fun z : IntMΔ => (⟨realMap d.pΔ z.val, hIntMΔ_mem z⟩ : {e : Real M // realMap q e ∈ V})) ⁻¹'
            ((Equiv.ofBijective _ hIntMΔ_bij).symm ⁻¹' U) = U := by
          ext z
          simp only [Set.mem_preimage]
          change (Equiv.ofBijective _ hIntMΔ_bij).symm (Equiv.ofBijective _ hIntMΔ_bij z) ∈ U ↔ z ∈ U
          rw [Equiv.symm_apply_apply]
        exact heq.symm ▸ hU }
  exact ⟨eW, fun _ => rfl⟩

lemma cell_step_succ_int {M B : SSet.{0}} {q : M ⟶ B} {n : ℕ} (d : CellAttach M B q (n + 1))
    (b : Real B) (hb : b ∉ Set.range (realMap d.A.ι)) :
    ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
      (Z : Type) (_ : TopologicalSpace Z)
      (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
      ∀ x, (e x).1.val = realMap q x.val := by
  let V : Set (Real B) := (Set.range (realMap d.A.ι))ᶜ
  have hV_open : IsOpen V := (realMap_subcomplex_isClosedEmbedding d.A).isClosed_range.isOpen_compl
  obtain ⟨eV, heV⟩ := cell_step_succ_int_base d
  obtain ⟨eW, heW⟩ := cell_step_succ_int_total d
  let IntMΔ := {z : Real d.MΔ // ∀ i : Fin (n + 2), 0 < (d.eΔ z).1.val i}
  let eInt : IntMΔ ≃ₜ IntDelta (n + 1) × Real d.F :=
    { toFun := fun z => (⟨(d.eΔ z.val).1, z.property⟩, (d.eΔ z.val).2)
      invFun := fun p => ⟨d.eΔ.symm (p.1.val, p.2), by rw [d.eΔ.apply_symm_apply]; exact p.1.property⟩
      left_inv := fun z => Subtype.ext (d.eΔ.symm_apply_apply z.val)
      right_inv := fun ⟨t, f⟩ => by
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p : Delta (n + 1) × Real d.F => p.1) (d.eΔ.apply_symm_apply (t.val, f))
        · exact congrArg (fun p : Delta (n + 1) × Real d.F => p.2) (d.eΔ.apply_symm_apply (t.val, f))
      continuous_toFun := ((continuous_fst.comp (d.eΔ.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp (d.eΔ.continuous.comp continuous_subtype_val))
      continuous_invFun := (d.eΔ.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk
          (fun p => by dsimp only [Function.comp_apply]; rw [d.eΔ.apply_symm_apply]; exact p.1.property) }
  let e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Real d.F :=
    eW.symm.trans (eInt.trans (Homeomorph.prodCongr eV (Homeomorph.refl _)))
  refine ⟨V, hV_open, hb, Real d.F, inferInstance, e, fun x => ?_⟩
  have hval : realMap d.pΔ (eW.symm x).val = x.val := by
    rw [← heW (eW.symm x), eW.apply_symm_apply]
  change (eV ⟨(d.eΔ (eW.symm x).val).1, (eW.symm x).property⟩).val = realMap q x.val
  rw [heV]
  change d.σTop (d.eΔ (eW.symm x).val).1 = realMap q x.val
  rw [d.heΔ_fst_eq, ← d.hpΔ_comm, hval]

lemma cell_step {M B : SSet.{0}} {q : M ⟶ B} {k : ℕ} (d : CellAttach M B q k) :
    T2Space (Real B) ∧
    ∀ b : Real B,
      ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
        (Z : Type) (_ : TopologicalSpace Z)
        (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
        ∀ x, (e x).1.val = realMap q x.val := by
  cases k with
  | zero => exact cell_step_zero d
  | succ n =>
    refine ⟨cell_step_succ_t2 d, fun b => ?_⟩
    by_cases hb : b ∈ Set.range (realMap d.A.ι)
    · obtain ⟨a, rfl⟩ := hb
      exact cell_step_succ_collar d a
    · exact cell_step_succ_int d b hb

-- Main inductive theorem: T2Space (Real B) and local triviality of realMap q
theorem main_inductive :
    ∀ (N : ℕ) (M B : SSet.{0}) [B.Finite],
      Nat.card B.N = N →
      ∀ (q : M ⟶ B),
        (∀ (k : ℕ) (s : Δ[k] ⟶ B),
          ∃ (F : SSet.{0}) (e : Limits.pullback q s ≅ Δ[k] ⨯ F),
            e.hom ≫ Limits.prod.fst = Limits.pullback.snd q s) →
        T2Space (Real B) ∧
        ∀ b : Real B,
          ∃ (V : Set (Real B)) (_ : IsOpen V) (_ : b ∈ V)
            (Z : Type) (_ : TopologicalSpace Z)
            (e : {e : Real M // realMap q e ∈ V} ≃ₜ V × Z),
            ∀ x, (e x).1.val = realMap q x.val := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro M B hBfin hcard q hq
    by_cases hN0 : IsEmpty B.N
    · have hRealEmpty : IsEmpty (Real B) := ⟨fun b => by
        rcases hcb : canon b with ⟨m, v, _⟩
        exact hN0.false (SSet.N.mk v.val v.property)⟩
      exact ⟨inferInstance, fun b => hRealEmpty.elim b⟩
    · rw [not_isEmpty_iff] at hN0
      haveI : Fintype B.N := Fintype.ofFinite B.N
      obtain ⟨s₀_raw, _, hs₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset B.N)
        (fun s : B.N => s.dim) Finset.univ_nonempty
      obtain ⟨k, s₀_val, hs₀_eq⟩ := s₀_raw.mk_surjective
      subst hs₀_eq
      let s₀ : B.N := SSet.N.mk s₀_val.val s₀_val.property
      let A : B.Subcomplex := ⨆ (s : B.N) (_ : s ≠ s₀), s.subcomplex
      have hs₀_notMem : s₀_val.val ∉ A.obj (Opposite.op ⦋k⦌) := by
        intro hmem
        simp only [A, Subfunctor.iSup_obj] at hmem
        rw [Set.mem_iUnion] at hmem
        obtain ⟨s, hms⟩ := hmem
        rw [Set.mem_iUnion] at hms
        obtain ⟨hsne, hms⟩ := hms
        have hle : s₀ ≤ s := (SSet.N.le_iff).mpr ((SSet.Subcomplex.ofSimplex_le_iff _ _).mpr hms)
        have hlt : s₀ < s := lt_of_le_of_ne hle hsne.symm
        have hdim : s₀.dim < s.dim := SSet.N.dim_lt_of_lt hlt
        exact not_lt_of_ge (hs₀_max s (Finset.mem_univ s)) hdim
      have hother_mem : ∀ s : B.N, s ≠ s₀ → s.simplex ∈ A.obj (Opposite.op ⦋s.dim⦌) := by
        intro s hsne
        simp only [A, Subfunctor.iSup_obj, Set.mem_iUnion]
        exact ⟨s, hsne, SSet.Subcomplex.mem_ofSimplex_obj _⟩
      have hcardA : Nat.card A.toSSet.N < N := by
        rw [← hcard]
        haveI : Fintype A.toSSet.N := Fintype.ofFinite A.toSSet.N
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        let f : A.toSSet.N → B.N := fun s =>
          SSet.N.mk s.simplex.val ((A.mem_nonDegenerate_iff _).mp s.nonDegenerate)
        have hf_inj : Function.Injective f := by
          intro s₁ s₂ h
          obtain ⟨d₁, x₁, rfl⟩ := s₁.mk_surjective
          obtain ⟨d₂, x₂, rfl⟩ := s₂.mk_surjective
          have htoS := (SSet.N.ext_iff _ _).mp h
          have hd : d₁ = d₂ := SSet.S.dim_eq_of_eq htoS
          subst d₁
          have hval : x₁.val.val = x₂.val.val := (SSet.S.ext_iff x₁.val.val x₂.val.val).mp htoS
          rw [SSet.N.ext_iff]
          exact (SSet.S.ext_iff x₁.val x₂.val).mpr (Subtype.ext hval)
        have hs₀_not_range : s₀ ∉ Set.range f := by
          rintro ⟨s, hs⟩
          obtain ⟨d, x, rfl⟩ := s.mk_surjective
          have htoS := (SSet.N.ext_iff _ _).mp hs
          have hd : d = k := SSet.S.dim_eq_of_eq htoS
          subst d
          have hval : x.val.val = s₀_val.val := (SSet.S.ext_iff x.val.val s₀_val.val).mp htoS
          exact hs₀_notMem (hval ▸ x.val.property)
        exact Fintype.card_lt_of_injective_of_notMem f hf_inj hs₀_not_range
      let σ : Δ[k] ⟶ B := SSet.yonedaEquiv.symm s₀_val.val
      have hσ_app : ∀ (m : ℕ) (x : Δ[k] _⦋m⦌),
          σ.app (Opposite.op ⦋m⦌) x = B.map (SSet.stdSimplex.objEquiv x).op s₀_val.val := fun _ _ => rfl
      have hσ_mem_A_iff : ∀ (m : ℕ) (x : Δ[k] _⦋m⦌),
          σ.app (Opposite.op ⦋m⦌) x ∈ A.obj (Opposite.op ⦋m⦌) ↔
          x ∈ (∂Δ[k]).obj (Opposite.op ⦋m⦌) := by
        intro m x
        let f : ⦋m⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv x
        have hfx : σ.app (Opposite.op ⦋m⦌) x = B.map f.op s₀_val.val := hσ_app m x
        constructor
        · intro hmem
          change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x)
          intro hsurj
          have hf_epi : Epi f := SimplexCategory.epi_iff_surjective.mpr hsurj
          haveI : IsSplitEpi f := isSplitEpi_of_epi f
          let g : ⦋k⦌ ⟶ ⦋m⦌ := section_ f
          have hback : B.map g.op (σ.app (Opposite.op ⦋m⦌) x) = s₀_val.val := by
            rw [hfx, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
              IsSplitEpi.id, op_id]
            simp
          exact hs₀_notMem (hback ▸ A.map g.op hmem)
        · intro hxbd
          have hnsurj : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x) := hxbd
          have hnepi : ¬ Epi f := fun he => hnsurj (SimplexCategory.epi_iff_surjective.mp he)
          let imLen : ℕ := (Limits.image f).len
          have him_lt : imLen < k := by
            have hle : imLen ≤ k := SimplexCategory.len_le_of_mono (Limits.image.ι f)
            refine lt_of_le_of_ne hle fun heq => hnepi ?_
            have hiso : IsIso (Limits.image.ι f) := by
              rw [SimplexCategory.isIso_iff_of_mono]
              exact heq
            rw [← Limits.image.fac f]
            infer_instance
          let uim : B _⦋imLen⦌ := B.map (Limits.image.ι f).op s₀_val.val
          obtain ⟨d, e, he, v, hv⟩ := B.exists_nonDegenerate uim
          have hd_le : d ≤ imLen := SimplexCategory.len_le_of_epi e
          have hv_ne : SSet.N.mk v.val v.property ≠ s₀ := by
            intro h
            have hdim : d = k := congrArg (fun z : B.N => z.dim) h
            omega
          have hv_mem : v.val ∈ A.obj (Opposite.op ⦋d⦌) := hother_mem (SSet.N.mk v.val v.property) hv_ne
          have huim_mem : uim ∈ A.obj (Opposite.op ⦋imLen⦌) := by rw [hv]; exact A.map e.op hv_mem
          rw [hfx, ← Limits.image.fac f, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
          exact A.map (Limits.factorThruImage f).op huim_mem
      have hσ_surj_off_A : ∀ (m : ℕ) (u : B _⦋m⦌), u ∉ A.obj (Opposite.op ⦋m⦌) →
          ∃ x : Δ[k] _⦋m⦌, x ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) ∧ σ.app (Opposite.op ⦋m⦌) x = u := by
        intro m u hu
        obtain ⟨d, f, hf, v, hv⟩ := B.exists_nonDegenerate u
        have hveq : SSet.N.mk v.val v.property = s₀ := by
          by_contra hne
          exact hu (hv ▸ A.map f.op (hother_mem (SSet.N.mk v.val v.property) hne))
        have htoS := (SSet.N.ext_iff _ _).mp hveq
        have hd : d = k := SSet.S.dim_eq_of_eq htoS
        subst d
        have hv_val : v.val = s₀_val.val := (SSet.S.ext_iff v.val s₀_val.val).mp htoS
        let x : Δ[k] _⦋m⦌ := SSet.stdSimplex.objEquiv.symm f
        have hσx : σ.app (Opposite.op ⦋m⦌) x = u := by
          rw [hσ_app, hv, hv_val]; rfl
        refine ⟨x, fun hbd => hu (hσx ▸ (hσ_mem_A_iff m x).mpr hbd), hσx⟩
      have hσ_inj_off_bd : ∀ (m : ℕ) (x₁ x₂ : Δ[k] _⦋m⦌),
          x₁ ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) →
          σ.app (Opposite.op ⦋m⦌) x₁ = σ.app (Opposite.op ⦋m⦌) x₂ → x₁ = x₂ := by
        intro m x₁ x₂ hx₁ heq
        have hepi₁ : Epi (SSet.stdSimplex.objEquiv x₁) := by
          rw [SimplexCategory.epi_iff_surjective]; by_contra h; exact hx₁ h
        have hmap : B.map (SSet.stdSimplex.objEquiv x₁).op s₀_val.val =
            B.map (SSet.stdSimplex.objEquiv x₂).op s₀_val.val := by
          rw [← hσ_app, ← hσ_app, heq]
        have hf_eq := @SSet.unique_nonDegenerate_map B m (B.map (SSet.stdSimplex.objEquiv x₁).op s₀_val.val)
          k (SSet.stdSimplex.objEquiv x₁) hepi₁ s₀_val rfl
          (SSet.stdSimplex.objEquiv x₂) s₀_val hmap
        exact SSet.stdSimplex.objEquiv.injective hf_eq
      let φ : (∂Δ[k] : SSet.{0}) ⟶ (A : SSet.{0}) :=
        { app := fun m => TypeCat.ofHom fun x =>
            ⟨σ.app m x.val, by
              obtain ⟨m⟩ := m
              induction m using SimplexCategory.rec with | _ m =>
              exact (hσ_mem_A_iff m x.val).mpr x.property⟩
          naturality := fun _ _ f => by
            ext ⟨x, hx⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (σ.naturality f) x }
      have hφ_comm : φ ≫ A.ι = (∂Δ[k]).ι ≫ σ := by ext m ⟨x, hx⟩; rfl
      let MA : M.Subcomplex := A.preimage q
      let qA : (MA : SSet.{0}) ⟶ (A : SSet.{0}) := subcomplexPreimageMap q A
      have hqA : ∀ (k' : ℕ) (s : Δ[k'] ⟶ (A : SSet.{0})),
          ∃ (F : SSet.{0}) (e : Limits.pullback qA s ≅ Δ[k'] ⨯ F),
            e.hom ≫ Limits.prod.fst = Limits.pullback.snd qA s :=
        fun k' s => pullback_iso_subcomplex q A k' s hq
      obtain ⟨hT2A, hLocA⟩ := ih (Nat.card A.toSSet.N) hcardA MA A rfl qA hqA
      let σTop : C(Delta k, Real B) :=
        (realMap σ).comp ⟨(realDeltaHomeo k).symm, (realDeltaHomeo k).symm.continuous⟩
      let πB : Real A ⊕ Delta k → Real B := Sum.elim (realMap A.ι) σTop
      have hπB_quot : Topology.IsQuotientMap πB := by
        refine isQuotientMap_of_surj_isOpen_iff ?_ ?_
        · intro b
          refine Quot.inductionOn b fun ⟨m, u, t⟩ => ?_
          by_cases hu : u ∈ A.obj (Opposite.op ⦋m⦌)
          · exact ⟨Sum.inl (Quot.mk (SSetRel A) ⟨m, ⟨u, hu⟩, t⟩), rfl⟩
          · obtain ⟨x, _, rfl⟩ := hσ_surj_off_A m u hu
            refine ⟨Sum.inr (realDeltaHomeo k (Quot.mk (SSetRel Δ[k]) ⟨m, x, t⟩)), ?_⟩
            change realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k _)) = _
            rw [(realDeltaHomeo k).symm_apply_apply]; rfl
        · intro U
          constructor
          · intro hU; exact hU.preimage (Continuous.sumElim (realMap A.ι).continuous σTop.continuous)
          · intro hpre
            rw [isOpen_sum_iff] at hpre
            rw [isOpen_coinduced, isOpen_sigma_iff]
            intro m
            rw [isOpen_sigma_iff]
            intro u
            by_cases hu : u ∈ A.obj (Opposite.op ⦋m⦌)
            · have hcont : Continuous fun t : Delta m => Quot.mk (SSetRel A) ⟨m, ⟨u, hu⟩, t⟩ :=
                continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := (⟨u, hu⟩ : A _⦋m⦌))))
              exact hpre.1.preimage hcont
            · obtain ⟨x, _, rfl⟩ := hσ_surj_off_A m u hu
              have hcont : Continuous fun t : Delta m => realDeltaHomeo k (Quot.mk (SSetRel Δ[k]) ⟨m, x, t⟩) :=
                (realDeltaHomeo k).continuous.comp
                  (continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := x))))
              have heq : (fun t : Delta m => Quot.mk (SSetRel B) ⟨m, σ.app _ x, t⟩) ⁻¹' U =
                  (fun t : Delta m => realDeltaHomeo k (Quot.mk (SSetRel Δ[k]) ⟨m, x, t⟩)) ⁻¹' (σTop ⁻¹' U) := by
                ext t
                simp only [Set.mem_preimage, σTop, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
                  (realDeltaHomeo k).symm_apply_apply]
                rfl
              exact heq.symm ▸ hpre.2.preimage hcont
      have hσTop_bound : ∀ u : BoundDelta k,
          realMap σ ((realDeltaHomeo k).symm u.val) = realMap A.ι (realMap φ ((realBoundaryHomeo k).symm u)) := fun u => by
        rw [← realMap_boundary_symm k u, ← realMap_comp, ← realMap_comp, hφ_comm]
      have hσ_id : σ.app (Opposite.op ⦋k⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)) = s₀_val.val := by
        rw [hσ_app]; simp
      have hσTop_mem_A_iff : ∀ t : Delta k,
          realMap σ ((realDeltaHomeo k).symm t) ∈ Set.range (realMap A.ι) ↔ ∃ i : Fin (k + 1), t.val i = 0 := by
        intro t
        constructor
        · intro h
          by_contra hpos
          push Not at hpos
          have ht_int : ∀ i : Fin (k + 1), 0 < t.val i := fun i =>
            lt_of_le_of_ne (t.property.1 i) (Ne.symm (hpos i))
          have hc : canon (realMap σ ((realDeltaHomeo k).symm t)) = ⟨k, s₀_val, ⟨t, ht_int⟩⟩ := by
            have h1 : realMap σ ((realDeltaHomeo k).symm t) = Quot.mk (SSetRel B) ⟨k, s₀_val.val, t⟩ := by
              change Quot.mk (SSetRel B) ⟨k, σ.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)), t⟩ = _
              rw [hσ_id]
            rw [h1]
            exact canon_ofCanon ⟨k, s₀_val, ⟨t, ht_int⟩⟩
          rw [mem_range_realMap_subcomplex_iff, hc] at h
          exact hs₀_notMem h
        · intro ht
          exact ⟨realMap φ ((realBoundaryHomeo k).symm ⟨t, ht⟩), (hσTop_bound ⟨t, ht⟩).symm⟩
      have hσTop_inj_int : ∀ t₁ t₂ : IntDelta k,
          realMap σ ((realDeltaHomeo k).symm t₁.val) = realMap σ ((realDeltaHomeo k).symm t₂.val) → t₁ = t₂ := by
        intro t₁ t₂ h
        have hc : ∀ t : IntDelta k, canon (realMap σ ((realDeltaHomeo k).symm t.val)) =
            ⟨k, s₀_val, t⟩ := by
          intro t
          have h1 : realMap σ ((realDeltaHomeo k).symm t.val) = Quot.mk (SSetRel B) ⟨k, s₀_val.val, t.val⟩ := by
            change Quot.mk (SSetRel B) ⟨k, σ.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌)), t.val⟩ = _
            rw [hσ_id]
          rw [h1]
          exact canon_ofCanon ⟨k, s₀_val, t⟩
        have heq := (hc t₁).symm.trans ((congrArg canon h).trans (hc t₂))
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
      let MΔ : SSet.{0} := Limits.pullback q σ
      let pΔ : MΔ ⟶ M := Limits.pullback.fst q σ
      let qΔ : MΔ ⟶ Δ[k] := Limits.pullback.snd q σ
      let πM : Real MA ⊕ Real MΔ → Real M := Sum.elim (realMap MA.ι) (realMap pΔ)
      have hπM_quot : Topology.IsQuotientMap πM := by
        refine isQuotientMap_of_surj_isOpen_iff ?_ ?_
        · intro z
          refine Quot.inductionOn z fun ⟨m, w, t⟩ => ?_
          by_cases hw : q.app (Opposite.op ⦋m⦌) w ∈ A.obj (Opposite.op ⦋m⦌)
          · exact ⟨Sum.inl (Quot.mk (SSetRel MA) ⟨m, ⟨w, hw⟩, t⟩), rfl⟩
          · obtain ⟨x, _, hx⟩ := hσ_surj_off_A m (q.app _ w) hw
            obtain ⟨y, hy1, _⟩ := pullback_exists_simplex q σ w x hx.symm
            refine ⟨Sum.inr (Quot.mk (SSetRel MΔ) ⟨m, y, t⟩), ?_⟩
            change Quot.mk (SSetRel M) ⟨m, pΔ.app _ y, t⟩ = _
            rw [hy1]
        · intro U
          constructor
          · intro hU; exact hU.preimage (Continuous.sumElim (realMap MA.ι).continuous (realMap pΔ).continuous)
          · intro hpre
            rw [isOpen_sum_iff] at hpre
            rw [isOpen_coinduced, isOpen_sigma_iff]
            intro m
            rw [isOpen_sigma_iff]
            intro w
            by_cases hw : q.app (Opposite.op ⦋m⦌) w ∈ A.obj (Opposite.op ⦋m⦌)
            · have hcont : Continuous fun t : Delta m => Quot.mk (SSetRel MA) ⟨m, ⟨w, hw⟩, t⟩ :=
                continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := (⟨w, hw⟩ : MA _⦋m⦌))))
              exact hpre.1.preimage hcont
            · obtain ⟨x, _, hx⟩ := hσ_surj_off_A m (q.app _ w) hw
              obtain ⟨y, hy1, _⟩ := pullback_exists_simplex q σ w x hx.symm
              have hcont : Continuous fun t : Delta m => Quot.mk (SSetRel MΔ) ⟨m, y, t⟩ :=
                continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := y)))
              have heq : (fun t : Delta m => Quot.mk (SSetRel M) ⟨m, w, t⟩) ⁻¹' U =
                  (fun t : Delta m => Quot.mk (SSetRel MΔ) ⟨m, y, t⟩) ⁻¹' (realMap pΔ ⁻¹' U) := by
                ext t; simp only [Set.mem_preimage]; change _ ∈ U ↔ Quot.mk (SSetRel M) ⟨m, pΔ.app _ y, t⟩ ∈ U
                rw [hy1]
              exact heq.symm ▸ hpre.2.preimage hcont
      have hpΔ_comm : ∀ z : Real MΔ,
          realMap q (realMap pΔ z) = realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z))) := by
        intro z
        rw [(realDeltaHomeo k).symm_apply_apply, ← realMap_comp, ← realMap_comp, Limits.pullback.condition]
      have hpΔ_mem_MA_iff : ∀ z : Real MΔ,
          realMap pΔ z ∈ Set.range (realMap MA.ι) ↔
          ∃ i : Fin (k + 1), (realDeltaHomeo k (realMap qΔ z)).val i = 0 := by
        intro z
        rw [← realMap_preimage_iff q A, hpΔ_comm, hσTop_mem_A_iff]
      have hpΔ_inj_int : ∀ z₁ z₂ : Real MΔ,
          (∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap qΔ z₁)).val i) →
          realMap pΔ z₁ = realMap pΔ z₂ → z₁ = z₂ := by
        intro z₁ z₂ hz₁_int hEq
        have hz_nondeg : ∀ (m : ℕ) (v : MΔ.nonDegenerate m) (t : IntDelta m),
            (∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap qΔ (Quot.mk (SSetRel MΔ) ⟨m, v.val, t.val⟩))).val i) →
            pΔ.app (Opposite.op ⦋m⦌) v.val ∈ M.nonDegenerate m ∧
            qΔ.app (Opposite.op ⦋m⦌) v.val ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) := by
          intro m v t hz_int
          let z : Real MΔ := Quot.mk (SSetRel MΔ) ⟨m, v.val, t.val⟩
          have hqΔ_notbd : qΔ.app (Opposite.op ⦋m⦌) v.val ∉ (∂Δ[k]).obj (Opposite.op ⦋m⦌) := by
            intro hbd
            have hmem : realMap pΔ z ∈ Set.range (realMap MA.ι) := by
              rw [← realMap_preimage_iff q A, hpΔ_comm, hσTop_mem_A_iff, ← realDeltaHomeo_symm_apply_boundary,
                (realDeltaHomeo k).symm_apply_apply]
              exact ⟨Quot.mk (SSetRel (∂Δ[k])) ⟨m, ⟨qΔ.app _ v.val, hbd⟩, t.val⟩, rfl⟩
            obtain ⟨i, hi⟩ := (hpΔ_mem_MA_iff z).mp hmem
            linarith [hz_int i]
          refine ⟨?_, hqΔ_notbd⟩
          intro hdeg
          rw [SSet.mem_degenerate_iff] at hdeg
          obtain ⟨d, hd, f, hf, w, hw⟩ := hdeg
          have hqw : q.app (Opposite.op ⦋d⦌) w ∉ A.obj (Opposite.op ⦋d⦌) := by
            intro hmem
            have h1 : σ.app (Opposite.op ⦋m⦌) (qΔ.app (Opposite.op ⦋m⦌) v.val) =
                B.map f.op (q.app (Opposite.op ⦋d⦌) w) := by
              have hcond := ConcreteCategory.congr_hom
                (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m⦌)) (Limits.pullback.condition (f := q) (g := σ))) v.val
              change q.app _ (pΔ.app _ v.val) = σ.app _ (qΔ.app _ v.val) at hcond
              rw [← hcond, ← hw, ← ConcreteCategory.comp_apply, q.naturality f.op]; rfl
            have h2 : σ.app (Opposite.op ⦋m⦌) (qΔ.app (Opposite.op ⦋m⦌) v.val) ∈ A.obj (Opposite.op ⦋m⦌) :=
              h1 ▸ A.map f.op hmem
            exact hqΔ_notbd ((hσ_mem_A_iff m _).mp h2)
          obtain ⟨y, _, hy⟩ := hσ_surj_off_A d (q.app _ w) hqw
          obtain ⟨z', hz'1, hz'2⟩ := pullback_exists_simplex q σ w y hy.symm
          have hv_eq : MΔ.map f.op z' = v.val := by
            apply pullback_simplex_ext q σ
            · change pΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = pΔ.app (Opposite.op ⦋m⦌) v.val
              have hnat := ConcreteCategory.congr_hom (pΔ.naturality f.op) z'
              change pΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = M.map f.op (pΔ.app (Opposite.op ⦋d⦌) z') at hnat
              rw [hnat, hz'1, hw]
            · change qΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = qΔ.app (Opposite.op ⦋m⦌) v.val
              symm
              apply hσ_inj_off_bd m _ _ hqΔ_notbd
              have hcond := ConcreteCategory.congr_hom
                (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m⦌)) (Limits.pullback.condition (f := q) (g := σ))) v.val
              have hcond' := ConcreteCategory.congr_hom
                (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m⦌)) (Limits.pullback.condition (f := q) (g := σ))) (MΔ.map f.op z')
              change q.app _ (pΔ.app _ v.val) = σ.app _ (qΔ.app _ v.val) at hcond
              change q.app _ (pΔ.app _ (MΔ.map f.op z')) = σ.app _ (qΔ.app _ (MΔ.map f.op z')) at hcond'
              rw [← hcond, ← hcond']
              congr 1
              have hnat := ConcreteCategory.congr_hom (pΔ.naturality f.op) z'
              change pΔ.app (Opposite.op ⦋m⦌) (MΔ.map f.op z') = M.map f.op (pΔ.app (Opposite.op ⦋d⦌) z') at hnat
              rw [hnat, hz'1, hw]
          exact v.property ⟨d, hd, f, z', hv_eq⟩
        have hz₂_int : ∀ i : Fin (k + 1), 0 < (realDeltaHomeo k (realMap qΔ z₂)).val i := by
          have heq_t : realDeltaHomeo k (realMap qΔ z₁) = realDeltaHomeo k (realMap qΔ z₂) := by
            have hqeq : realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z₁))) =
                realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z₂))) := by
              rw [← hpΔ_comm, ← hpΔ_comm, hEq]
            by_cases h2bd : ∃ i : Fin (k + 1), (realDeltaHomeo k (realMap qΔ z₂)).val i = 0
            · have hmem : realMap σ ((realDeltaHomeo k).symm (realDeltaHomeo k (realMap qΔ z₁))) ∈
                  Set.range (realMap A.ι) := hqeq ▸ (hσTop_mem_A_iff _).mpr h2bd
              obtain ⟨i, hi⟩ := (hσTop_mem_A_iff _).mp hmem
              exact False.elim (ne_of_gt (hz₁_int i) hi)
            · push Not at h2bd
              have h2int : ∀ i, 0 < (realDeltaHomeo k (realMap qΔ z₂)).val i := fun i =>
                lt_of_le_of_ne ((realDeltaHomeo k (realMap qΔ z₂)).property.1 i) (Ne.symm (h2bd i))
              exact congrArg Subtype.val (hσTop_inj_int ⟨_, hz₁_int⟩ ⟨_, h2int⟩ hqeq)
          rw [← heq_t]; exact hz₁_int
        apply (canonEquiv MΔ).injective
        rcases hc1 : canon z₁ with ⟨m₁, v₁, t₁⟩
        rcases hc2 : canon z₂ with ⟨m₂, v₂, t₂⟩
        have hz1_eq : z₁ = Quot.mk (SSetRel MΔ) ⟨m₁, v₁.val, t₁.val⟩ := by rw [← ofCanon_canon z₁, hc1]; rfl
        have hz2_eq : z₂ = Quot.mk (SSetRel MΔ) ⟨m₂, v₂.val, t₂.val⟩ := by rw [← ofCanon_canon z₂, hc2]; rfl
        obtain ⟨hnd1, hnb1⟩ := hz_nondeg m₁ v₁ t₁ (hz1_eq ▸ hz₁_int)
        obtain ⟨hnd2, hnb2⟩ := hz_nondeg m₂ v₂ t₂ (hz2_eq ▸ hz₂_int)
        have hcp1 : canon (realMap pΔ z₁) = ⟨m₁, ⟨pΔ.app _ v₁.val, hnd1⟩, t₁⟩ := by
          rw [hz1_eq]; exact canon_ofCanon ⟨m₁, ⟨pΔ.app _ v₁.val, hnd1⟩, t₁⟩
        have hcp2 : canon (realMap pΔ z₂) = ⟨m₂, ⟨pΔ.app _ v₂.val, hnd2⟩, t₂⟩ := by
          rw [hz2_eq]; exact canon_ofCanon ⟨m₂, ⟨pΔ.app _ v₂.val, hnd2⟩, t₂⟩
        have hcanon_eq := hcp1.symm.trans ((congrArg canon hEq).trans hcp2)
        have hm : m₁ = m₂ := congrArg Sigma.fst hcanon_eq
        subst hm
        have hp := eq_of_heq (Sigma.mk.inj_iff.mp hcanon_eq).2
        have hpv : pΔ.app _ v₁.val = pΔ.app _ v₂.val := congrArg (fun p => p.1.val) hp
        have ht_eq : t₁ = t₂ := congrArg Prod.snd hp
        have hqv : qΔ.app _ v₁.val = qΔ.app _ v₂.val := by
          apply hσ_inj_off_bd m₁ _ _ hnb1
          have h1 := ConcreteCategory.congr_hom
            (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m₁⦌)) (Limits.pullback.condition (f := q) (g := σ))) v₁.val
          have h2 := ConcreteCategory.congr_hom
            (congrArg (fun g : MΔ ⟶ B => g.app (Opposite.op ⦋m₁⦌)) (Limits.pullback.condition (f := q) (g := σ))) v₂.val
          change q.app _ (pΔ.app _ v₁.val) = σ.app _ (qΔ.app _ v₁.val) at h1
          change q.app _ (pΔ.app _ v₂.val) = σ.app _ (qΔ.app _ v₂.val) at h2
          rw [← h1, ← h2, hpv]
        have hv_eq : v₁ = v₂ := Subtype.ext (pullback_simplex_ext q σ hpv hqv)
        change canon z₁ = canon z₂
        rw [hc1, hc2, hv_eq, ht_eq]
      obtain ⟨F, eΔ_sset, heΔ_fst⟩ := hq k σ
      let eΔ : Real MΔ ≃ₜ Delta k × Real F :=
        (realHomeoOfIso eΔ_sset).trans
          ((realProdHomeo Δ[k] F).trans
            (Homeomorph.prodCongr (realDeltaHomeo k) (Homeomorph.refl _)))
      have heΔ_fst_eq : ∀ z : Real MΔ, (eΔ z).1 = realDeltaHomeo k (realMap qΔ z) := fun z => by
        change realDeltaHomeo k (realMap Limits.prod.fst (realMap eΔ_sset.hom z)) = _
        rw [← realMap_comp, heΔ_fst]
      let cell : CellAttach M B q k :=
        { A := A
          σ := σ
          φ := φ
          hφ_comm := hφ_comm
          hT2A := hT2A
          hLocA := hLocA
          hπB_quot := hπB_quot
          hσTop_bound := hσTop_bound
          hσTop_mem_A_iff := hσTop_mem_A_iff
          hσTop_inj_int := hσTop_inj_int
          hπM_quot := hπM_quot
          hpΔ_comm := hpΔ_comm
          hpΔ_mem_MA_iff := hpΔ_mem_MA_iff
          hpΔ_inj_int := hpΔ_inj_int
          F := F
          eΔ := eΔ
          heΔ_fst_eq := heΔ_fst_eq }
      exact cell_step cell


/-- Every geometric realization `Real S` is T1 (all singletons are closed). -/
instance t1Space_real (S : SSet.{0}) : T1Space (Real S) := by
  refine ⟨fun x => ?_⟩
  rw [isClosed_coinduced, isClosed_sigma_iff]
  intro k
  rw [isClosed_sigma_iff]
  intro u
  change IsClosed ((fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' {x})
  rcases hcx : canon x with ⟨m, v, s⟩
  have hx_eq : x = ofCanon ⟨m, v, s⟩ := by rw [← hcx, ofCanon_canon]
  let idxType := {p : (J : Finset (Fin (k + 1))) ×' (hJ : J.Nonempty) ×' (⦋J.card - 1⦌ ⟶ ⦋m⦌) //
    S.map (faceInclusion p.1 p.2.1).op u = S.map p.2.2.op v.val}
  haveI : Finite idxType := by
    haveI : ∀ J : Finset (Fin (k + 1)), Finite (⦋J.card - 1⦌ ⟶ ⦋m⦌) := fun J =>
      Finite.of_injective (fun f : ⦋J.card - 1⦌ ⟶ ⦋m⦌ => (f.toOrderHom : Fin (J.card - 1 + 1) → Fin (m + 1)))
        (fun f₁ f₂ h => by apply SimplexCategory.Hom.ext; ext i; exact congrArg Fin.val (congrFun h i))
    infer_instance
  have hpre : (fun t : Delta k => Quot.mk (SSetRel S) ⟨k, u, t⟩) ⁻¹' {x} =
      ⋃ p : idxType,
        (stdSimplex.map (faceInclusion p.val.1 p.val.2.1).toOrderHom) ''
          Set.ofPred (fun t' : Delta (p.val.1.card - 1) => stdSimplex.map p.val.2.2.toOrderHom t' = s.val) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro ht
      let J := suppFinset t
      have hJ : J.Nonempty := suppFinset_nonempty t
      let ι := faceInclusion J hJ
      let t' := suppPt t
      obtain ⟨m', σ, hσ, v', hv'⟩ := S.exists_nonDegenerate (S.map ι.op u)
      let zt : CanonPt S := ⟨m', v', ⟨stdSimplex.map σ.toOrderHom t'.val, @map_intDelta_of_epi _ _ σ hσ t'⟩⟩
      have hc : canon (Quot.mk (SSetRel S) ⟨k, u, t⟩) = zt :=
        canonCell_eq_of_isCanonRep ⟨J.card - 1, ι, faceInclusion_mono J hJ, t', σ, hσ,
          map_suppMap_suppPt t, hv', rfl⟩
      have heq : zt = ⟨m, v, s⟩ := by
        rw [← hc, ← hcx]; exact congrArg canon ht
      have hm : m' = m := congrArg Sigma.fst heq
      subst hm
      have hp := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hv_eq : v' = v := congrArg Prod.fst hp
      have hs_eq : stdSimplex.map σ.toOrderHom t'.val = s.val := congrArg (fun q => q.2.val) hp
      subst hv_eq
      exact ⟨⟨⟨J, hJ, σ⟩, hv'⟩, t'.val, hs_eq, map_suppMap_suppPt t⟩
    · rintro ⟨⟨⟨J, hJ, σ⟩, huv⟩, t', ht', rfl⟩
      rw [hx_eq]
      have s1 : Quot.mk (SSetRel S) ⟨J.card - 1, S.map (faceInclusion J hJ).op u, t'⟩ =
          Quot.mk (SSetRel S) ⟨k, u, stdSimplex.map (faceInclusion J hJ).toOrderHom t'⟩ :=
        Quot.sound ⟨J.card - 1, k, faceInclusion J hJ, u, t', rfl, rfl⟩
      have s2 : Quot.mk (SSetRel S) ⟨J.card - 1, S.map σ.op v.val, t'⟩ =
          Quot.mk (SSetRel S) ⟨m, v.val, stdSimplex.map σ.toOrderHom t'⟩ :=
        Quot.sound ⟨J.card - 1, m, σ, v.val, t', rfl, rfl⟩
      rw [← s1, huv, s2, ht']; rfl
  rw [hpre]
  refine isClosed_iUnion_of_finite fun p => ?_
  have hcl : IsClosed (Set.ofPred (fun t' : Delta (p.val.1.card - 1) => stdSimplex.map p.val.2.2.toOrderHom t' = s.val)) :=
    isClosed_eq (stdSimplex.continuous_map _) continuous_const
  exact (hcl.isCompact.image (stdSimplex.continuous_map _)).isClosed

lemma finite_ofSimplex {B : SSet.{0}} {d : ℕ} (u : B _⦋d⦌) :
    (SSet.Subcomplex.ofSimplex u).toSSet.Finite := by
  let f : Δ[d] ⟶ B := (@SSet.yonedaEquiv B ⦋d⦌).symm u
  have hEq : SSet.Subcomplex.ofSimplex u = SSet.Subcomplex.range f := by
    ext ⟨⟨m⟩⟩ y
    simp only [SSet.Subcomplex.ofSimplex, Subfunctor.ofSection_obj, Subfunctor.range_obj,
      Set.mem_setOf_eq, Set.mem_range, f]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨SSet.stdSimplex.objEquiv.symm g.unop, ?_⟩
      exact (SSet.stdSimplex.map_objEquiv_op_apply u _).symm.trans (by simp)
    · rintro ⟨w, rfl⟩
      refine ⟨(SSet.stdSimplex.objEquiv w).op, ?_⟩
      exact (SSet.stdSimplex.map_objEquiv_op_apply u w)
  rw [hEq]
  exact SSet.finite_range f

/-- Every compact subset of `Real B` is contained in the realization of a finite subcomplex. -/
theorem compact_subset_finite_subcomplex (B : SSet.{0}) (K : Set (Real B)) (hK : IsCompact K) :
    ∃ A : B.Subcomplex, A.toSSet.Finite ∧ K ⊆ Set.range (realMap A.ι) := by
  let cellOf : Real B → B.N := fun x => SSet.N.mk (canon x).2.1.val (canon x).2.1.property
  have hfin : (cellOf '' K).Finite := by
    by_contra hinf
    have hinf' : (cellOf '' K).Infinite := hinf
    let c : ℕ ↪ B.N := hinf'.natEmbedding.trans (Function.Embedding.subtype _)
    have hc_mem : ∀ r : ℕ, c r ∈ cellOf '' K := fun r => (Set.Infinite.natEmbedding (cellOf '' K) hinf' r).property
    choose x hxK hxc using hc_mem
    have hclosed_sub : ∀ E : Set (Real B), E ⊆ Set.range x → IsClosed E := by
      intro E hE
      rw [isClosed_coinduced, isClosed_sigma_iff]
      intro k
      rw [isClosed_sigma_iff]
      intro u
      change IsClosed ((fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩) ⁻¹' E)
      let cellOfFace (J : {J : Finset (Fin (k + 1)) // J.Nonempty}) : B.N :=
        let h := B.exists_nonDegenerate (B.map (faceInclusion J.val J.property).op u)
        SSet.N.mk h.choose_spec.choose_spec.choose_spec.choose.val
          h.choose_spec.choose_spec.choose_spec.choose.property
      have hcell_hit : ∀ t : Delta k, cellOf (Quot.mk (SSetRel B) ⟨k, u, t⟩) ∈ Set.range cellOfFace := by
        intro t
        let J : {J : Finset (Fin (k + 1)) // J.Nonempty} := ⟨suppFinset t, suppFinset_nonempty t⟩
        refine ⟨J, ?_⟩
        -- Both sides are the nonDegenerate quotient of B.map (faceInclusion J).op u
        have hspecJ := B.exists_nonDegenerate (B.map (faceInclusion J.val J.property).op u)
        obtain ⟨m, σ, hσ, v, hv⟩ : ∃ (m : ℕ) (σ : ⦋J.val.card - 1⦌ ⟶ ⦋m⦌) (_ : Epi σ) (v : B.nonDegenerate m),
            B.map (faceInclusion J.val J.property).op u = B.map σ.op v.val ∧
            cellOfFace J = SSet.N.mk v.val v.property := by
          dsimp only [cellOfFace]
          exact ⟨hspecJ.choose, hspecJ.choose_spec.choose, hspecJ.choose_spec.choose_spec.choose,
            hspecJ.choose_spec.choose_spec.choose_spec.choose,
            hspecJ.choose_spec.choose_spec.choose_spec.choose_spec, rfl⟩
        have hc := canonCell_eq_of_isCanonRep
          (c := (⟨k, u, t⟩ : SSetCells B))
          (z := ⟨m, v, ⟨stdSimplex.map σ.toOrderHom (suppPt t).val, @map_intDelta_of_epi _ _ σ hσ (suppPt t)⟩⟩)
          ⟨J.val.card - 1, faceInclusion J.val J.property, faceInclusion_mono J.val J.property,
            suppPt t, σ, hσ, map_suppMap_suppPt t, hv.1, rfl⟩
        rw [hv.2]
        change SSet.N.mk v.val v.property = SSet.N.mk (canonCell ⟨k, u, t⟩).2.1.val (canonCell ⟨k, u, t⟩).2.1.property
        rw [hc]
      have hRfin : (Set.ofPred (fun r : ℕ => c r ∈ Set.range cellOfFace)).Finite :=
        (Set.finite_range cellOfFace).preimage c.injective.injOn
      have hpre : (fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩) ⁻¹' E =
          ⋃ r : {r : ℕ // c r ∈ Set.range cellOfFace ∧ x r ∈ E},
            (fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩) ⁻¹' {x r.val} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        constructor
        · intro ht
          obtain ⟨r, hr⟩ := hE ht
          have hcr : c r ∈ Set.range cellOfFace := by
            rw [← hxc r, hr]; exact hcell_hit t
          exact ⟨⟨r, hcr, hr ▸ ht⟩, hr.symm⟩
        · rintro ⟨⟨r, _, hrE⟩, ht⟩
          rwa [ht]
      have : Finite {r : ℕ // c r ∈ Set.range cellOfFace ∧ x r ∈ E} :=
        (hRfin.subset fun r hr => hr.1).to_subtype
      rw [hpre]
      refine isClosed_iUnion_of_finite fun r => ?_
      have hcont : Continuous fun t : Delta k => Quot.mk (SSetRel B) ⟨k, u, t⟩ :=
        continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_sigmaMk (i := u)))
      exact isClosed_singleton.preimage hcont
    let O (r : ℕ) : Set (Real B) := (Set.range x \ {x r})ᶜ
    have hO_open : ∀ r, IsOpen (O r) := fun r =>
      (hclosed_sub _ Set.sdiff_subset).isOpen_compl
    have hcov : K ⊆ ⋃ r : ℕ, O r := by
      intro y hy
      by_cases hyx : y ∈ Set.range x
      · obtain ⟨r, rfl⟩ := hyx
        exact Set.mem_iUnion.mpr ⟨r, by simp [O]⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [O, hyx]⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO_open hcov
    let r₀ : ℕ := s.sup id + 1
    have hr₀ : r₀ ∉ s := fun h => by
      have := Finset.le_sup (f := id) h
      dsimp at this; omega
    have hmem := hs (hxK r₀)
    simp only [Set.mem_iUnion, O, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    obtain ⟨r, hrs, hrnot⟩ := hmem
    apply hrnot
    refine ⟨⟨r₀, rfl⟩, fun heq => ?_⟩
    have : r₀ = r := c.injective (by rw [← hxc r₀, ← hxc r, heq])
    exact hr₀ (this ▸ hrs)
  let F : Finset B.N := hfin.toFinset
  let A : B.Subcomplex := ⨆ v : F, SSet.Subcomplex.ofSimplex v.val.simplex
  have hAfin : A.toSSet.Finite := by
    rw [SSet.finite_iSup_iff]
    intro v
    exact finite_ofSimplex v.val.simplex
  refine ⟨A, hAfin, fun y hyK => ?_⟩
  have hmemF : cellOf y ∈ F := hfin.mem_toFinset.mpr ⟨y, hyK, rfl⟩
  have hvA : (canon y).2.1.val ∈ A.obj (Opposite.op ⦋(canon y).1⦌) := by
    have hle : SSet.Subcomplex.ofSimplex (cellOf y).simplex ≤ A :=
      le_iSup (fun v : F => SSet.Subcomplex.ofSimplex v.val.simplex) ⟨cellOf y, hmemF⟩
    exact hle _ (SSet.Subcomplex.mem_ofSimplex_obj _)
  refine ⟨Quot.mk (SSetRel A) ⟨(canon y).1, ⟨(canon y).2.1.val, hvA⟩, (canon y).2.2.val⟩, ?_⟩
  exact ofCanon_canon y



end

end SimpReal

section Tower

open OMA.S_mo_106971 CategoryTheory Limits
open scoped Topology unitInterval Simplicial Classical

noncomputable section

lemma simplexWiseTrivial_cubeLift (M B : SSet.{0}) (q : M ⟶ B)
    (hq : ∀ (k : ℕ) (s : Δ[k] ⟶ B),
      ∃ (F : SSet.{0}) (e : Limits.pullback q s ≅ Δ[k] ⨯ F),
        e.hom ≫ Limits.prod.fst = Limits.pullback.snd q s)
    (n : ℕ) (g : C(I^Fin n, Real M)) (h : C(I × (I^Fin n), Real B))
    (hg0 : ∀ t, h (0, t) = realMap q (g t))
    (hgbd : ∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = realMap q (g t)) :
    ∃ l : C(I × (I^Fin n), Real M),
      (∀ t, l (0, t) = g t) ∧
      (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
      (∀ s t, realMap q (l (s, t)) = h (s, t)) := by
  obtain ⟨A, hAfin, hKsub⟩ := compact_subset_finite_subcomplex B (Set.range h) (isCompact_range h.continuous)
  let MA : M.Subcomplex := A.preimage q
  let qA : (MA : SSet.{0}) ⟶ (A : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun x => ⟨q.app m x.val, x.property⟩
      naturality := fun m₁ m₂ f => by
        ext ⟨x, hx⟩
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (q.naturality f) x }
  have hcomm_sq : qA ≫ A.ι = MA.ι ≫ q := by
    ext m ⟨x, hx⟩; rfl
  have hcomm_real : ∀ z : Real MA, realMap A.ι (realMap qA z) = realMap q (realMap MA.ι z) := by
    intro z
    refine Quot.inductionOn z fun ⟨k, x, t⟩ => rfl
  have hqA : ∀ (k : ℕ) (s : Δ[k] ⟶ (A : SSet.{0})),
      ∃ (F : SSet.{0}) (e : Limits.pullback qA s ≅ Δ[k] ⨯ F),
        e.hom ≫ Limits.prod.fst = Limits.pullback.snd qA s := by
    intro k s
    obtain ⟨F, e, he⟩ := hq k (s ≫ A.ι)
    let toPB : Limits.pullback qA s ⟶ Limits.pullback q (s ≫ A.ι) :=
      Limits.pullback.lift (Limits.pullback.fst qA s ≫ MA.ι) (Limits.pullback.snd qA s) (by
        rw [Category.assoc, ← hcomm_sq, ← Category.assoc, Limits.pullback.condition, Category.assoc])
    have hcond_app : ∀ (m : SimplexCategoryᵒᵖ) (u : (Limits.pullback q (s ≫ A.ι)).obj m),
        q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) =
          (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).val := fun m u => by
      have hc := ConcreteCategory.congr_hom
        (congrArg (fun f : Limits.pullback q (s ≫ A.ι) ⟶ B => f.app m)
          (Limits.pullback.condition (f := q) (g := s ≫ A.ι))) u
      exact hc
    let toMA : Limits.pullback q (s ≫ A.ι) ⟶ (MA : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun u => ⟨(Limits.pullback.fst q (s ≫ A.ι)).app m u, by
          change q.app m ((Limits.pullback.fst q (s ≫ A.ι)).app m u) ∈ A.obj m
          rw [hcond_app m u]
          exact (s.app m ((Limits.pullback.snd q (s ≫ A.ι)).app m u)).property⟩
        naturality := fun m₁ m₂ f => by
          ext u
          apply Subtype.ext
          exact ConcreteCategory.congr_hom ((Limits.pullback.fst q (s ≫ A.ι)).naturality f) u }
    let fromPB : Limits.pullback q (s ≫ A.ι) ⟶ Limits.pullback qA s :=
      Limits.pullback.lift toMA (Limits.pullback.snd q (s ≫ A.ι)) (by
        ext m u
        apply Subtype.ext
        exact hcond_app m u)
    have htoMA_ι : toMA ≫ MA.ι = Limits.pullback.fst q (s ≫ A.ι) := by ext m u; rfl
    let isoPB : Limits.pullback qA s ≅ Limits.pullback q (s ≫ A.ι) :=
      { hom := toPB
        inv := fromPB
        hom_inv_id := by
          apply Limits.pullback.hom_ext
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
            apply (cancel_mono MA.ι).mp
            rw [Category.assoc, htoMA_ι, Limits.pullback.lift_fst]
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        inv_hom_id := by
          apply Limits.pullback.hom_ext
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst, ← Category.assoc,
              Limits.pullback.lift_fst, htoMA_ι]
          · dsimp only [toPB, fromPB]
            rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.pullback.lift_snd] }
    refine ⟨F, isoPB.trans e, ?_⟩
    simp only [Iso.trans_hom, Category.assoc, he, isoPB, toPB, Limits.pullback.lift_snd]
  haveI : A.toSSet.Finite := hAfin
  have htriv : LocTriv.LocallyTrivial (realMap qA) := fun b =>
    (main_inductive (Nat.card A.toSSet.N) MA A rfl qA hqA).2 b
  have hh_mem : ∀ x : I × (I^Fin n), h x ∈ Set.range (realMap A.ι) := fun x => hKsub ⟨x, rfl⟩
  let hA_fun : I × (I^Fin n) → Real A := fun x => (hh_mem x).choose
  have hhA_spec : ∀ x, realMap A.ι (hA_fun x) = h x := fun x => (hh_mem x).choose_spec
  have hA_cont : Continuous hA_fun := by
    rw [(realMap_subcomplex_isClosedEmbedding A).isInducing.continuous_iff]
    have heq : (realMap A.ι ∘ hA_fun) = h := funext hhA_spec
    rw [heq]; exact h.continuous
  let hA : C(I × (I^Fin n), Real A) := ⟨hA_fun, hA_cont⟩
  have hg_mem : ∀ t : I^Fin n, g t ∈ Set.range (realMap MA.ι) := fun t =>
    (realMap_preimage_iff q A (g t)).mp ((hg0 t).symm ▸ hh_mem (0, t))
  let gA_fun : (I^Fin n) → Real MA := fun t => (hg_mem t).choose
  have hgA_spec : ∀ t, realMap MA.ι (gA_fun t) = g t := fun t => (hg_mem t).choose_spec
  have gA_cont : Continuous gA_fun := by
    rw [(realMap_subcomplex_isClosedEmbedding MA).isInducing.continuous_iff]
    have heq : (realMap MA.ι ∘ gA_fun) = g := funext hgA_spec
    rw [heq]; exact g.continuous
  let gA : C(I^Fin n, Real MA) := ⟨gA_fun, gA_cont⟩
  have hA0 : ∀ t, hA (0, t) = realMap qA (gA t) := fun t =>
    (realMap_subcomplex_isClosedEmbedding A).injective ((hhA_spec (0, t)).trans ((hg0 t).trans
      ((congrArg (realMap q) (hgA_spec t).symm).trans (hcomm_real (gA t)).symm)))
  have hAbd : ∀ s t, t ∈ Cube.boundary (Fin n) → hA (s, t) = realMap qA (gA t) := fun s t ht =>
    (realMap_subcomplex_isClosedEmbedding A).injective ((hhA_spec (s, t)).trans ((hgbd s t ht).trans
      ((congrArg (realMap q) (hgA_spec t).symm).trans (hcomm_real (gA t)).symm)))
  obtain ⟨lA, hlA0, hlAbd, hlAq⟩ := LocTriv.locallyTrivial_cubeLift (realMap qA) htriv n gA hA hA0 hAbd
  let l : C(I × (I^Fin n), Real M) := (realMap MA.ι).comp lA
  refine ⟨l, ?_, ?_, ?_⟩
  · intro t
    change realMap MA.ι (lA (0, t)) = g t
    rw [hlA0 t]
    exact hgA_spec t
  · intro s t ht
    change realMap MA.ι (lA (s, t)) = g t
    rw [hlAbd s t ht]
    exact hgA_spec t
  · intro s t
    change realMap q (realMap MA.ι (lA (s, t))) = h (s, t)
    rw [← hcomm_real, hlAq s t]
    exact hhA_spec (s, t)

-- ============================================================================
-- Part A: Natural homeomorphism Real S ≃ₜ SSet.toTop.obj S
-- ============================================================================

def realFunctor : SSet.{0} ⥤ TopCat.{0} where
  obj S := TopCat.of (Real S)
  map φ := TopCat.ofHom (realMap φ)
  map_id S := by ext x; exact realMap_id S x
  map_comp φ ψ := by ext x; exact realMap_comp φ ψ x

def realHomEquiv (S : SSet.{0}) (Y : TopCat.{0}) :
    (realFunctor.obj S ⟶ Y) ≃ (S ⟶ TopCat.toSSet.obj Y) where
  toFun g :=
    { app := fun n => TypeCat.ofHom fun u =>
        (Y.toSSetObjEquiv n).symm
          ⟨fun t => g.hom (Quot.mk (SSetRel S) ⟨n.unop.len, u, t⟩),
            g.hom.continuous.comp (continuous_quot_mk.comp
              (continuous_sigmaMk.comp (continuous_sigmaMk (i := u))))⟩
      naturality := fun n₁ n₂ f => by
        cases n₁ with | op m₁ =>
        cases n₂ with | op m₂ =>
        ext u
        apply (Y.toSSetObjEquiv (Opposite.op m₂)).injective
        apply ContinuousMap.ext; intro t
        change g.hom (Quot.mk (SSetRel S) ⟨m₂.len, S.map f u, t⟩) =
          Y.toSSetObjEquiv (Opposite.op m₂) ((TopCat.toSSet.obj Y).map f.unop.op
            ((Y.toSSetObjEquiv (Opposite.op m₁)).symm
              ⟨fun s => g.hom (Quot.mk (SSetRel S) ⟨m₁.len, u, s⟩),
                g.hom.continuous.comp (continuous_quot_mk.comp
                  (continuous_sigmaMk.comp (continuous_sigmaMk (i := u))))⟩)) t
        rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
        exact congrArg g.hom (Quot.sound ⟨m₂.len, m₁.len, f.unop, u, t, rfl, rfl⟩) }
  invFun α := TopCat.ofHom
    ⟨Quot.lift (fun c : SSetCells S =>
        Y.toSSetObjEquiv (Opposite.op ⦋c.1⦌) (α.app (Opposite.op ⦋c.1⦌) c.2.1) c.2.2) (by
        rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
        have hnat : α.app (Opposite.op ⦋m⦌) (S.map f.op u) =
            (TopCat.toSSet.obj Y).map f.op (α.app (Opposite.op ⦋k⦌) u) :=
          ConcreteCategory.congr_hom (α.naturality f.op) u
        change Y.toSSetObjEquiv (Opposite.op ⦋m⦌) (α.app (Opposite.op ⦋m⦌) (S.map f.op u)) t =
          Y.toSSetObjEquiv (Opposite.op ⦋k⦌) (α.app (Opposite.op ⦋k⦌) u) (stdSimplex.map f.toOrderHom t)
        rw [hnat]
        exact TopCat.toSSetObjEquiv_naturality_apply (X := Y) f (α.app (Opposite.op ⦋k⦌) u) t),
      continuous_quot_lift _ (continuous_sigma fun k => continuous_sigma fun u =>
        (Y.toSSetObjEquiv (Opposite.op ⦋k⦌) (α.app (Opposite.op ⦋k⦌) u)).continuous)⟩
  left_inv g := by
    ext x
    refine Quot.inductionOn x fun ⟨k, u, t⟩ => ?_
    change Y.toSSetObjEquiv (Opposite.op ⦋k⦌) ((Y.toSSetObjEquiv (Opposite.op ⦋k⦌)).symm _) t = _
    simp only [Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    rfl
  right_inv α := by
    ext n u
    apply (Y.toSSetObjEquiv n).injective
    apply ContinuousMap.ext; intro t
    change Y.toSSetObjEquiv n ((Y.toSSetObjEquiv n).symm _) t = _
    simp only [Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    rfl

def realAdj : realFunctor ⊣ TopCat.toSSet.{0} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := realHomEquiv
      homEquiv_naturality_left_symm := fun {S₁ S₂ Y} φ α => by
        ext x
        refine Quot.inductionOn x fun ⟨k, u, t⟩ => rfl
      homEquiv_naturality_right := fun {S Y₁ Y₂} g ψ => by
        ext n u
        apply (Y₂.toSSetObjEquiv n).injective
        apply ContinuousMap.ext; intro t
        change Y₂.toSSetObjEquiv n ((Y₂.toSSetObjEquiv n).symm _) t =
          Y₂.toSSetObjEquiv n ((TopCat.toSSet.map ψ).app n ((Y₁.toSSetObjEquiv n).symm _)) t
        simp only [Equiv.apply_symm_apply, ContinuousMap.coe_mk]
        rfl }

def realIsoToTopObj (S : SSet.{0}) : realFunctor.obj S ≅ SSet.toTop.obj S where
  hom := (realAdj.homEquiv S (SSet.toTop.obj S)).symm (sSetTopAdj.unit.app S)
  inv := (sSetTopAdj.homEquiv S (realFunctor.obj S)).symm (realAdj.unit.app S)
  hom_inv_id := by
    apply (realAdj.homEquiv S (realFunctor.obj S)).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have h1 := (sSetTopAdj.homEquiv_unit (X := S) (Y := realFunctor.obj S)
      ((sSetTopAdj.homEquiv S (realFunctor.obj S)).symm (realAdj.unit.app S))).symm
    rw [h1, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    simp
  inv_hom_id := by
    apply (sSetTopAdj.homEquiv S (SSet.toTop.obj S)).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have h1 := (realAdj.homEquiv_unit (X := S) (Y := SSet.toTop.obj S)
      ((realAdj.homEquiv S (SSet.toTop.obj S)).symm (sSetTopAdj.unit.app S))).symm
    rw [h1, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    simp

def realHomeoToTop (S : SSet.{0}) : Real S ≃ₜ SSet.toTop.obj S :=
  TopCat.homeoOfIso (realIsoToTopObj S)

lemma realHomeoToTop_mk_zero (S : SSet.{0}) (x : S _⦋0⦌) :
    realHomeoToTop S (Quot.mk (SSetRel S) ⟨0, x, default⟩) =
      TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app S).app (Opposite.op ⦋0⦌) x) :=
  rfl

-- ============================================================================
-- Part B: Simplicial Eilenberg-MacLane tower Km m and Em m
-- ============================================================================

def Km (m : ℕ) : SSet.{0} where
  obj n :=
    { c : (⦋m⦌ ⟶ n.unop) → ℤ //
      (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
      (∀ w : ⦋m + 1⦌ ⟶ n.unop,
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := m) i ≫ w) = 0) }
  map f := TypeCat.ofHom fun c =>
    ⟨fun v => c.1 (v ≫ f.unop),
      fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
        change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
        rw [hab]))),
      fun w => by
        have h := c.2.2 (w ≫ f.unop)
        simpa [Category.assoc] using h⟩

def Em (m : ℕ) : SSet.{0} where
  obj n :=
    { b : (⦋m⦌ ⟶ n.unop) → ℤ //
      ∀ v, ¬ Function.Injective v.toOrderHom → b v = 0 }
  map f := TypeCat.ofHom fun b =>
    ⟨fun v => b.1 (v ≫ f.unop),
      fun v hv => b.2 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
        change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
        rw [hab])))⟩

def zeroKm (m : ℕ) (n : SimplexCategoryᵒᵖ) : (Km m).obj n :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

def zeroEm (m : ℕ) (n : SimplexCategoryᵒᵖ) : (Em m).obj n :=
  ⟨fun _ => 0, fun _ _ => rfl⟩

def baseKm (m : ℕ) : Real (Km m) :=
  Quot.mk (SSetRel (Km m)) ⟨0, zeroKm m (Opposite.op ⦋0⦌), default⟩

def baseEm (m : ℕ) : Real (Em m) :=
  Quot.mk (SSetRel (Em m)) ⟨0, zeroEm m (Opposite.op ⦋0⦌), default⟩

lemma exists_adj_eq_of_not_injective {k n : ℕ} (w : ⦋k + 1⦌ ⟶ ⦋n⦌)
    (hni : ¬ Function.Injective w.toOrderHom) :
    ∃ j : Fin (k + 1), w.toOrderHom j.castSucc = w.toOrderHom j.succ := by
  by_contra h
  push Not at h
  apply hni
  have hlt : ∀ j : Fin (k + 1), (w.toOrderHom j.castSucc).val < (w.toOrderHom j.succ).val := by
    intro j
    exact lt_of_le_of_ne (w.toOrderHom.monotone (Fin.castSucc_le_succ j)) (fun heq => h j (Fin.ext heq))
  have hstep : ∀ d : ℕ, ∀ (a b : Fin (k + 2)), a.val + d + 1 = b.val →
      (w.toOrderHom a).val < (w.toOrderHom b).val := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      let j : Fin (k + 1) := ⟨a.val, by omega⟩
      have hj1 : j.castSucc = a := Fin.ext rfl
      have hj2 : j.succ = b := Fin.ext (by simp [j]; omega)
      have := hlt j
      rwa [hj1, hj2] at this
    | succ d ih =>
      intro a b hab
      have hb_lt : b.val < k + 2 := b.isLt
      let c : Fin (k + 2) := ⟨a.val + d + 1, by omega⟩
      have hc_val : c.val = a.val + d + 1 := rfl
      have h1 : (w.toOrderHom a).val < (w.toOrderHom c).val := ih a c rfl
      let j : Fin (k + 1) := ⟨c.val, by omega⟩
      have hj1 : j.castSucc = c := Fin.ext rfl
      have hj2 : j.succ = b := Fin.ext (by simp [j, hc_val]; omega)
      have h2 := hlt j
      rw [hj1, hj2] at h2
      exact lt_trans h1 h2
  have hstrict : StrictMono w.toOrderHom := by
    intro a b hab
    exact hstep (b.val - a.val - 1) a b (by have : a.val < b.val := hab; omega)
  exact hstrict.injective

lemma coboundary_normalized {m : ℕ} {n : SimplexCategory}
    (b : (Em m).obj (Opposite.op n)) (w : ⦋m + 1⦌ ⟶ n)
    (hni : ¬ Function.Injective w.toOrderHom) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b.1 (SimplexCategory.δ (n := m) i ≫ w) = 0 := by
  obtain ⟨j, hj⟩ := exists_adj_eq_of_not_injective (n := n.len) w hni
  have hpair : SimplexCategory.δ (n := m) j.castSucc ≫ w = SimplexCategory.δ (n := m) j.succ ≫ w := by
    ext x
    change (w.toOrderHom (j.castSucc.succAbove x)).val = (w.toOrderHom (j.succ.succAbove x)).val
    by_cases hx : x.val < j.val
    · have h1 : j.castSucc.succAbove x = x.castSucc := Fin.succAbove_of_castSucc_lt _ _ hx
      have h2 : j.succ.succAbove x = x.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (show x.val < j.val + 1 by omega)
      rw [h1, h2]
    · by_cases hxeq : x.val = j.val
      · have h1 : j.castSucc.succAbove x = j.succ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (show j.val ≤ x.val by omega)]
          exact Fin.ext (by simp [hxeq])
        have h2 : j.succ.succAbove x = j.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (show x.val < j.val + 1 by omega)]
          exact Fin.ext (by simp [hxeq])
        rw [h1, h2, hj]
      · have h1 : j.castSucc.succAbove x = x.succ :=
          Fin.succAbove_of_le_castSucc _ _ (show j.val ≤ x.val by omega)
        have h2 : j.succ.succAbove x = x.succ :=
          Fin.succAbove_of_le_castSucc _ _ (show j.val + 1 ≤ x.val by omega)
        rw [h1, h2]
  have hother : ∀ i : Fin (m + 2), i ≠ j.castSucc → i ≠ j.succ →
      ¬ Function.Injective (SimplexCategory.δ (n := m) i ≫ w).toOrderHom := by
    intro i hi1 hi2 hinj
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hi1.symm
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hi2.symm
    have hxy : x ≠ y := by
      intro h; subst h
      have := congrArg Fin.val (hx.symm.trans hy)
      simp at this
    apply hxy
    apply hinj
    change w.toOrderHom (i.succAbove x) = w.toOrderHom (i.succAbove y)
    rw [hx, hy, hj]
  have hne : j.castSucc ≠ j.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
      (-1 : ℤ) ^ i.val * b.1 (SimplexCategory.δ (n := m) i ≫ w) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : i ≠ j.castSucc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hi2 : i ≠ j.succ := Finset.ne_of_mem_erase hi
    rw [b.2 _ (hother i hi1 hi2), mul_zero]
  rw [hrest, add_zero, hpair]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

lemma coboundary_cocycle {m : ℕ} {n : SimplexCategory}
    (b : (⦋m⦌ ⟶ n) → ℤ) (u : ⦋m + 2⦌ ⟶ n) :
    ∑ i : Fin (m + 3), (-1 : ℤ) ^ i.val *
      (∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val *
        b (SimplexCategory.δ (n := m) j ≫ SimplexCategory.δ (n := m + 1) i ≫ u)) = 0 := by
  have hprod :
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ i.val *
        (∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val *
          b (SimplexCategory.δ (n := m) j ≫ SimplexCategory.δ (n := m + 1) i ≫ u)) =
      ∑ p : Fin (m + 3) × Fin (m + 2),
        (-1 : ℤ) ^ (p.1.val + p.2.val) *
          b (SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 ≫ u) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, mul_assoc]
  rw [hprod]
  let A : Finset (Fin (m + 3) × Fin (m + 2)) :=
    Finset.univ.filter fun p => p.2.castSucc < p.1
  let B : Finset (Fin (m + 3) × Fin (m + 2)) :=
    Finset.univ.filter fun p => ¬ (p.2.castSucc < p.1)
  have hsplit :
      ∑ p : Fin (m + 3) × Fin (m + 2),
        (-1 : ℤ) ^ (p.1.val + p.2.val) *
          b (SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 ≫ u) =
      (∑ p ∈ A, (-1 : ℤ) ^ (p.1.val + p.2.val) *
          b (SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 ≫ u)) +
      (∑ p ∈ B, (-1 : ℤ) ^ (p.1.val + p.2.val) *
          b (SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 ≫ u)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (m + 3) × Fin (m + 2) => p.2.castSucc < p.1) _).symm
  rw [hsplit]
  have hneg :
      (∑ p ∈ A, (-1 : ℤ) ^ (p.1.val + p.2.val) *
          b (SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 ≫ u)) =
      -(∑ p ∈ B, (-1 : ℤ) ^ (p.1.val + p.2.val) *
          b (SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 ≫ u)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp).2)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change ¬ ((p.1.pred (Fin.ne_zero_of_lt hlt)).val < p.2.val)
      have : p.2.val < p.1.val := hlt
      simp [Fin.val_pred]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
      have h2 : p₁.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp₁).2) =
          p₂.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp₂).2) := congrArg Prod.snd heq
      apply Prod.ext
      · exact Fin.ext (by
          have hv := congrArg Fin.val h2
          have hp1 : 0 < p₁.1.val := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hp₁).2
          have hp2 : 0 < p₂.1.val := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hp₂).2
          simp [Fin.val_pred] at hv
          omega)
      · exact Fin.castSucc_injective _ h1
    · intro q hq
      have hle : q.1 ≤ q.2.castSucc := not_lt.mp (Finset.mem_filter.mp hq).2
      have hlt : q.1.val < m + 2 := lt_of_le_of_lt hle q.2.isLt
      let p : Fin (m + 3) × Fin (m + 2) := (q.2.succ, ⟨q.1.val, hlt⟩)
      have hpA : p ∈ A := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change q.1.val < q.2.val + 1
        have : q.1.val ≤ q.2.val := hle
        omega
      refine ⟨p, hpA, ?_⟩
      apply Prod.ext
      · exact Fin.ext rfl
      · exact Fin.ext (by simp [p])
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      have hδ : SimplexCategory.δ (n := m) p.2 ≫ SimplexCategory.δ (n := m + 1) p.1 =
          SimplexCategory.δ (n := m) (p.1.pred (Fin.ne_zero_of_lt hlt)) ≫
            SimplexCategory.δ (n := m + 1) p.2.castSucc :=
        SimplexCategory.δ_comp_δ' hlt
      rw [← Category.assoc, hδ, Category.assoc]
      have hpos : 0 < p.1.val := lt_of_le_of_lt (Nat.zero_le _) hlt
      have hval : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred (Fin.ne_zero_of_lt hlt)).val) + 1 := by
        simp [Fin.val_pred]
        omega
      rw [hval, pow_succ]
      ring
  linarith

def coboundary (m : ℕ) : Em m ⟶ Km (m + 1) where
  app n := TypeCat.ofHom fun b =>
    ⟨fun w => ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b.1 (SimplexCategory.δ (n := m) i ≫ w),
      fun w hni => coboundary_normalized b w hni,
      fun u => by
        have h := coboundary_cocycle (m := m) (n := n.unop) b.1 u
        simpa only [Category.assoc] using h⟩
  naturality n₁ n₂ f := by
    ext b
    apply Subtype.ext
    funext w
    change ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b.1 ((SimplexCategory.δ (n := m) i ≫ w) ≫ f.unop) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b.1 (SimplexCategory.δ (n := m) i ≫ (w ≫ f.unop))
    simp only [Category.assoc]

-- Cone lift: given c ∈ Km (m + 1) _⦋k⦌, construct b0 ∈ Em m _⦋k⦌ with coboundary b0 = c
def prependZero {m k : ℕ} (v : ⦋m⦌ ⟶ ⦋k⦌) : ⦋m + 1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases (0 : Fin (k + 1)) (fun r => v.toOrderHom r), by
      intro a b
      refine Fin.cases (fun _ => by simp) (fun a' => ?_) a
      refine Fin.cases (fun hab => by exfalso; exact absurd hab (by simp)) (fun b' hab => ?_) b
      simp only [Fin.cases_succ]
      exact v.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)⟩

lemma δ_zero_prependZero {m k : ℕ} (v : ⦋m⦌ ⟶ ⦋k⦌) :
    SimplexCategory.δ (n := m) 0 ≫ prependZero v = v := by
  ext r
  change ((prependZero v).toOrderHom (Fin.succ r)).val = (v.toOrderHom r).val
  rfl

lemma δ_succ_prependZero {m k : ℕ} (v : ⦋m + 1⦌ ⟶ ⦋k⦌) (i : Fin (m + 2)) :
    SimplexCategory.δ (n := m + 1) i.succ ≫ prependZero v =
      prependZero (SimplexCategory.δ (n := m) i ≫ v) := by
  ext r
  refine Fin.cases ?_ (fun r' => ?_) r
  · change ((prependZero v).toOrderHom (i.succ.succAbove 0)).val = 0
    have h0 : i.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i)
    rw [h0]
    rfl
  · change ((prependZero v).toOrderHom (i.succ.succAbove r'.succ)).val =
      (v.toOrderHom (i.succAbove r')).val
    rw [Fin.succ_succAbove_succ]
    rfl

lemma prependZero_δ_zero_of_zero {m k : ℕ} (w : ⦋m + 1⦌ ⟶ ⦋k⦌) (hw0 : w.toOrderHom 0 = 0) :
    prependZero (SimplexCategory.δ (n := m) 0 ≫ w) = w := by
  ext r
  refine Fin.cases ?_ (fun r' => ?_) r
  · change (0 : Fin (k + 1)).val = (w.toOrderHom 0).val
    rw [hw0]
  · rfl

def coneLift {m k : ℕ} (c : (Km (m + 1)) _⦋k⦌) : (Em m) _⦋k⦌ :=
  ⟨fun v => if Function.Injective v.toOrderHom ∧ v.toOrderHom 0 ≠ 0 then c.1 (prependZero v) else 0,
    fun v hni => by simp [hni]⟩

lemma coboundary_coneLift {m k : ℕ} (c : (Km (m + 1)) _⦋k⦌) :
    (coboundary m).app (Opposite.op ⦋k⦌) (coneLift c) = c := by
  apply Subtype.ext
  funext w
  by_cases hni : Function.Injective w.toOrderHom
  · by_cases hw0 : w.toOrderHom 0 = 0
    · change ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * (coneLift c).1 (SimplexCategory.δ (n := m) i ≫ w) = c.1 w
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin (m + 1), (-1 : ℤ) ^ i.succ.val *
          (coneLift c).1 (SimplexCategory.δ (n := m) i.succ ≫ w) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hz : (SimplexCategory.δ (n := m) i.succ ≫ w).toOrderHom 0 = 0 := by
          change w.toOrderHom (i.succ.succAbove 0) = 0
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i), Fin.castSucc_zero, hw0]
        dsimp only [coneLift]
        rw [if_neg (fun h => h.2 hz), mul_zero]
      rw [htail, add_zero]
      have h0inj : Function.Injective (SimplexCategory.δ (n := m) 0 ≫ w).toOrderHom := by
        intro a b hab
        exact Fin.succ_injective _ (hni hab)
      have h0ne : (SimplexCategory.δ (n := m) 0 ≫ w).toOrderHom 0 ≠ 0 := by
        intro h
        have h' : w.toOrderHom (0 : Fin (m + 1)).succ = w.toOrderHom 0 := h.trans hw0.symm
        exact Fin.succ_ne_zero 0 (hni h')
      simp only [Fin.val_zero, pow_zero, one_mul]
      dsimp only [coneLift]
      rw [if_pos ⟨h0inj, h0ne⟩, prependZero_δ_zero_of_zero w hw0]
    · change ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * (coneLift c).1 (SimplexCategory.δ (n := m) i ≫ w) = c.1 w
      have hcoc := c.2.2 (prependZero w)
      rw [Fin.sum_univ_succ] at hcoc
      rw [δ_zero_prependZero] at hcoc
      have hterm : ∀ i : Fin (m + 2),
          (coneLift c).1 (SimplexCategory.δ (n := m) i ≫ w) =
            c.1 (SimplexCategory.δ (n := m + 1) i.succ ≫ prependZero w) := by
        intro i
        have hi_inj : Function.Injective (SimplexCategory.δ (n := m) i ≫ w).toOrderHom :=
          hni.comp (Fin.succAbove_right_injective)
        have hi_ne : (SimplexCategory.δ (n := m) i ≫ w).toOrderHom 0 ≠ 0 := by
          intro h
          have hle : w.toOrderHom 0 ≤ w.toOrderHom (i.succAbove 0) :=
            w.toOrderHom.monotone (Fin.zero_le _)
          have hzero : w.toOrderHom 0 ≤ 0 := h ▸ hle
          exact hw0 (le_antisymm hzero (Fin.zero_le _))
        dsimp only [coneLift]
        rw [if_pos ⟨hi_inj, hi_ne⟩, δ_succ_prependZero]
      have hsum_eq : ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.succ.val *
          c.1 (SimplexCategory.δ (n := m + 1) i.succ ≫ prependZero w) =
          -(∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val *
            (coneLift c).1 (SimplexCategory.δ (n := m) i ≫ w)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hterm i, Fin.val_succ, pow_succ]
        ring
      simp only [Fin.val_zero, pow_zero, one_mul] at hcoc
      linarith
  · rw [((coboundary m).app (Opposite.op ⦋k⦌) (coneLift c)).2.1 w hni, c.2.1 w hni]

-- Simplex-wise triviality of coboundary m : Em m ⟶ Km (m + 1)
def coboundaryToKm (m k : ℕ) (s : Δ[k] ⟶ Km (m + 1)) (s0 : Δ[k] ⟶ Em m)
    (hs0 : s0 ≫ coboundary m = s) :
    Limits.pullback (coboundary m) s ⟶ Km m where
  app n := TypeCat.ofHom fun p =>
    let b : (Em m).obj n := (Limits.pullback.fst (coboundary m) s).app n p
    let a : Δ[k].obj n := (Limits.pullback.snd (coboundary m) s).app n p
    let b' : (Em m).obj n := s0.app n a
    ⟨fun v => b.1 v - b'.1 v,
      fun v hni => by simp [b.2 v hni, b'.2 v hni],
      fun w => by
        have hcond := ConcreteCategory.congr_hom
          (congrArg (fun f : Limits.pullback (coboundary m) s ⟶ Km (m + 1) => f.app n)
            (Limits.pullback.condition (f := coboundary m) (g := s))) p
        have hcond' : ((coboundary m).app n b).1 w = ((coboundary m).app n b').1 w := by
          have h1 : ((coboundary m).app n b).1 w = (s.app n a).1 w :=
            congrFun (congrArg Subtype.val hcond) w
          have h2 : ((coboundary m).app n b').1 w = (s.app n a).1 w := by
            have := ConcreteCategory.congr_hom (congrArg (fun f : Δ[k] ⟶ Km (m + 1) => f.app n) hs0) a
            exact congrFun (congrArg Subtype.val this) w
          exact h1.trans h2.symm
        have hsub : ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * (b.1 (SimplexCategory.δ (n := m) i ≫ w) -
            b'.1 (SimplexCategory.δ (n := m) i ≫ w)) =
            ((coboundary m).app n b).1 w - ((coboundary m).app n b').1 w := by
          change _ = (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b.1 (SimplexCategory.δ (n := m) i ≫ w)) -
            (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b'.1 (SimplexCategory.δ (n := m) i ≫ w))
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsub, hcond', sub_self]⟩
  naturality n₁ n₂ f := by
    ext p
    apply Subtype.ext
    funext v
    have h1 : (Limits.pullback.fst (coboundary m) s).app n₂ ((Limits.pullback (coboundary m) s).map f p) =
        (Em m).map f ((Limits.pullback.fst (coboundary m) s).app n₁ p) :=
      ConcreteCategory.congr_hom ((Limits.pullback.fst (coboundary m) s).naturality f) p
    have h2 : (Limits.pullback.snd (coboundary m) s).app n₂ ((Limits.pullback (coboundary m) s).map f p) =
        Δ[k].map f ((Limits.pullback.snd (coboundary m) s).app n₁ p) :=
      ConcreteCategory.congr_hom ((Limits.pullback.snd (coboundary m) s).naturality f) p
    have h3 : s0.app n₂ (Δ[k].map f ((Limits.pullback.snd (coboundary m) s).app n₁ p)) =
        (Em m).map f (s0.app n₁ ((Limits.pullback.snd (coboundary m) s).app n₁ p)) :=
      ConcreteCategory.congr_hom (s0.naturality f) ((Limits.pullback.snd (coboundary m) s).app n₁ p)
    change ((Limits.pullback.fst (coboundary m) s).app n₂ ((Limits.pullback (coboundary m) s).map f p)).1 v -
        (s0.app n₂ ((Limits.pullback.snd (coboundary m) s).app n₂ ((Limits.pullback (coboundary m) s).map f p))).1 v =
      ((Limits.pullback.fst (coboundary m) s).app n₁ p).1 (v ≫ f.unop) -
        (s0.app n₁ ((Limits.pullback.snd (coboundary m) s).app n₁ p)).1 (v ≫ f.unop)
    rw [h1, h2, h3]
    rfl

def coboundaryToEm (m k : ℕ) (s0 : Δ[k] ⟶ Em m) :
    Δ[k] ⨯ Km m ⟶ Em m where
  app n := TypeCat.ofHom fun p =>
    let a : Δ[k].obj n := (Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n p
    let z : (Km m).obj n := (Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n p
    let b' : (Em m).obj n := s0.app n a
    ⟨fun v => b'.1 v + z.1 v,
      fun v hni => by simp [b'.2 v hni, z.2.1 v hni]⟩
  naturality n₁ n₂ f := by
    ext p
    apply Subtype.ext
    funext v
    have h1 : (Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₂ ((Δ[k] ⨯ Km m).map f p) =
        Δ[k].map f ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₁ p) :=
      ConcreteCategory.congr_hom ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).naturality f) p
    have h2 : (Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n₂ ((Δ[k] ⨯ Km m).map f p) =
        (Km m).map f ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n₁ p) :=
      ConcreteCategory.congr_hom ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).naturality f) p
    have h3 : s0.app n₂ (Δ[k].map f ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₁ p)) =
        (Em m).map f (s0.app n₁ ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₁ p)) :=
      ConcreteCategory.congr_hom (s0.naturality f) ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₁ p)
    change (s0.app n₂ ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₂ ((Δ[k] ⨯ Km m).map f p))).1 v +
        ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n₂ ((Δ[k] ⨯ Km m).map f p)).1 v =
      (s0.app n₁ ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n₁ p)).1 (v ≫ f.unop) +
        ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n₁ p).1 (v ≫ f.unop)
    rw [h1, h2, h3]
    rfl

lemma coboundaryToEm_comm (m k : ℕ) (s : Δ[k] ⟶ Km (m + 1)) (s0 : Δ[k] ⟶ Em m)
    (hs0 : s0 ≫ coboundary m = s) :
    coboundaryToEm m k s0 ≫ coboundary m = Limits.prod.fst ≫ s := by
  ext n p
  apply Subtype.ext
  funext w
  let a : Δ[k].obj n := (Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n p
  let z : (Km m).obj n := (Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n p
  let b' : (Em m).obj n := s0.app n a
  have hsplit : ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * (b'.1 (SimplexCategory.δ (n := m) i ≫ w) +
      z.1 (SimplexCategory.δ (n := m) i ≫ w)) =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * b'.1 (SimplexCategory.δ (n := m) i ≫ w)) +
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * z.1 (SimplexCategory.δ (n := m) i ≫ w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  change ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * (b'.1 (SimplexCategory.δ (n := m) i ≫ w) +
      z.1 (SimplexCategory.δ (n := m) i ≫ w)) = (s.app n a).1 w
  rw [hsplit, z.2.2 w, add_zero]
  have := ConcreteCategory.congr_hom (congrArg (fun f : Δ[k] ⟶ Km (m + 1) => f.app n) hs0) a
  exact congrFun (congrArg Subtype.val this) w

lemma coboundary_simplexWiseTrivial (m : ℕ) (k : ℕ) (s : Δ[k] ⟶ Km (m + 1)) :
    ∃ (F : SSet.{0}) (e : Limits.pullback (coboundary m) s ≅ Δ[k] ⨯ F),
      e.hom ≫ Limits.prod.fst = Limits.pullback.snd (coboundary m) s := by
  let c : (Km (m + 1)) _⦋k⦌ := SSet.yonedaEquiv s
  let s0 : Δ[k] ⟶ Em m := SSet.yonedaEquiv.symm (coneLift c)
  have hs0 : s0 ≫ coboundary m = s := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    simp only [s0, Equiv.apply_symm_apply]
    exact coboundary_coneLift c
  let toKm := coboundaryToKm m k s s0 hs0
  let toEm := coboundaryToEm m k s0
  let hcomm := coboundaryToEm_comm m k s s0 hs0
  let hom : Limits.pullback (coboundary m) s ⟶ Δ[k] ⨯ Km m :=
    Limits.prod.lift (Limits.pullback.snd (coboundary m) s) toKm
  let inv : Δ[k] ⨯ Km m ⟶ Limits.pullback (coboundary m) s :=
    Limits.pullback.lift toEm Limits.prod.fst hcomm
  refine ⟨Km m, { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }, ?_⟩
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.id_comp, Limits.pullback.lift_fst]
      ext n p
      apply Subtype.ext
      funext v
      have hf : (Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n (hom.app n p) =
          (Limits.pullback.snd (coboundary m) s).app n p :=
        ConcreteCategory.congr_hom (congrArg (fun g : Limits.pullback (coboundary m) s ⟶ Δ[k] => g.app n)
          (Limits.prod.lift_fst (Limits.pullback.snd (coboundary m) s) toKm)) p
      have hs : (Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n (hom.app n p) = toKm.app n p :=
        ConcreteCategory.congr_hom (congrArg (fun g : Limits.pullback (coboundary m) s ⟶ Km m => g.app n)
          (Limits.prod.lift_snd (Limits.pullback.snd (coboundary m) s) toKm)) p
      change (s0.app n ((Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n (hom.app n p))).1 v +
          ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n (hom.app n p)).1 v =
        ((Limits.pullback.fst (coboundary m) s).app n p).1 v
      rw [hf, hs]
      change (s0.app n _).1 v + (((Limits.pullback.fst (coboundary m) s).app n p).1 v - (s0.app n _).1 v) = _
      ring
    · rw [Category.assoc, Category.id_comp, Limits.pullback.lift_snd, Limits.prod.lift_fst]
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.id_comp, Limits.prod.lift_fst, Limits.pullback.lift_snd]
    · rw [Category.assoc, Category.id_comp, Limits.prod.lift_snd]
      ext n p
      apply Subtype.ext
      funext v
      have hf : (Limits.pullback.fst (coboundary m) s).app n (inv.app n p) = toEm.app n p :=
        ConcreteCategory.congr_hom (congrArg (fun g : Δ[k] ⨯ Km m ⟶ Em m => g.app n)
          (Limits.pullback.lift_fst toEm Limits.prod.fst hcomm)) p
      have hs : (Limits.pullback.snd (coboundary m) s).app n (inv.app n p) =
          (Limits.prod.fst : Δ[k] ⨯ Km m ⟶ Δ[k]).app n p :=
        ConcreteCategory.congr_hom (congrArg (fun g : Δ[k] ⨯ Km m ⟶ Δ[k] => g.app n)
          (Limits.pullback.lift_snd toEm Limits.prod.fst hcomm)) p
      change ((Limits.pullback.fst (coboundary m) s).app n (inv.app n p)).1 v -
          (s0.app n ((Limits.pullback.snd (coboundary m) s).app n (inv.app n p))).1 v =
        ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n p).1 v
      rw [hf, hs]
      change ((s0.app n _).1 v + ((Limits.prod.snd : Δ[k] ⨯ Km m ⟶ Km m).app n p).1 v) - (s0.app n _).1 v = _
      ring
  · exact Limits.prod.lift_fst _ _

lemma coboundary_real_surjective (m : ℕ) :
    Function.Surjective (realMap (coboundary m)) := by
  intro y
  refine Quot.inductionOn y fun ⟨k, c, t⟩ => ?_
  refine ⟨Quot.mk (SSetRel (Em m)) ⟨k, coneLift c, t⟩, ?_⟩
  change Quot.mk (SSetRel (Km (m + 1))) ⟨k, (coboundary m).app (Opposite.op ⦋k⦌) (coneLift c), t⟩ = _
  rw [coboundary_coneLift]

-- ============================================================================
-- Part C: Base case Km 0 (discrete ℤ)
-- ============================================================================

lemma km0_const {n : SimplexCategory} (c : (Km 0).obj (Opposite.op n)) (v₁ v₂ : ⦋0⦌ ⟶ n) :
    c.1 v₁ = c.1 v₂ := by
  suffices hle : ∀ a b : ⦋0⦌ ⟶ n, a.toOrderHom 0 ≤ b.toOrderHom 0 → c.1 a = c.1 b by
    rcases le_total (v₁.toOrderHom 0) (v₂.toOrderHom 0) with h | h
    · exact hle v₁ v₂ h
    · exact (hle v₂ v₁ h).symm
  intro a b hab
  let w : ⦋1⦌ ⟶ n := SimplexCategory.Hom.mk
    ⟨fun i => if i = 0 then a.toOrderHom 0 else b.toOrderHom 0, by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · simp
      · simpa using hab
      · exfalso; exact absurd hxy (by decide)
      · simp⟩
  have h1 : SimplexCategory.δ (n := 0) 1 ≫ w = a := by
    ext r
    have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    subst hr
    rfl
  have h0 : SimplexCategory.δ (n := 0) 0 ≫ w = b := by
    ext r
    have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    subst hr
    rfl
  have hcoc := c.2.2 w
  rw [Fin.sum_univ_two] at hcoc
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, h0, h1] at hcoc
  linarith

def evalKm0 : C(Real (Km 0), ℤ) :=
  ⟨Quot.lift (fun x : SSetCells (Km 0) => x.2.1.1 (⦋0⦌.const ⦋x.1⦌ 0)) (by
    rintro _ _ ⟨m, k, f, c, t, rfl, rfl⟩
    exact km0_const c _ _),
    continuous_quot_lift _ (continuous_sigma fun k => continuous_sigma fun c =>
      show Continuous fun _ : Delta k => c.1 (⦋0⦌.const ⦋k⦌ 0) from continuous_const)⟩

lemma evalKm0_injective : Function.Injective evalKm0 := by
  intro x y hxy
  refine Quot.inductionOn x (fun ⟨k₁, c₁, t₁⟩ =>
    Quot.inductionOn y (fun ⟨k₂, c₂, t₂⟩ h => ?_)) hxy
  let c0 : (Km 0) _⦋0⦌ := ⟨fun _ => c₁.1 (⦋0⦌.const ⦋k₁⦌ 0),
    fun v hni => (hni (fun a b _ => Fin.ext ((Nat.lt_one_iff.mp a.isLt).trans (Nat.lt_one_iff.mp b.isLt).symm))).elim,
    fun w => by
      rw [Fin.sum_univ_two]
      simp⟩
  have hc1 : (Km 0).map (⦋k₁⦌.const ⦋0⦌ 0).op c0 = c₁ := by
    apply Subtype.ext; funext v
    exact km0_const c₁ _ v
  have hc2 : (Km 0).map (⦋k₂⦌.const ⦋0⦌ 0).op c0 = c₂ := by
    apply Subtype.ext; funext v
    exact h.trans (km0_const c₂ _ v)
  have e1 : Quot.mk (SSetRel (Km 0)) ⟨k₁, c₁, t₁⟩ = Quot.mk (SSetRel (Km 0)) ⟨0, c0, default⟩ := by
    have hs := Quot.sound (r := SSetRel (Km 0))
      ⟨k₁, 0, ⦋k₁⦌.const ⦋0⦌ 0, c0, t₁, congrArg (fun u => (⟨k₁, u, t₁⟩ : SSetCells (Km 0))) hc1.symm, rfl⟩
    rw [Subsingleton.elim (stdSimplex.map (⦋k₁⦌.const ⦋0⦌ 0).toOrderHom t₁) default] at hs
    exact hs
  have e2 : Quot.mk (SSetRel (Km 0)) ⟨k₂, c₂, t₂⟩ = Quot.mk (SSetRel (Km 0)) ⟨0, c0, default⟩ := by
    have hs := Quot.sound (r := SSetRel (Km 0))
      ⟨k₂, 0, ⦋k₂⦌.const ⦋0⦌ 0, c0, t₂, congrArg (fun u => (⟨k₂, u, t₂⟩ : SSetCells (Km 0))) hc2.symm, rfl⟩
    rw [Subsingleton.elim (stdSimplex.map (⦋k₂⦌.const ⦋0⦌ 0).toOrderHom t₂) default] at hs
    exact hs
  exact e1.trans e2.symm

lemma subsingleton_pi_km0 (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (Real (Km 0)) (baseKm 0)) := by
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun f g => ?_
  apply Quotient.sound
  have hconst : ∀ h : GenLoop (Fin n) (Real (Km 0)) (baseKm 0), h.val = ContinuousMap.const _ (baseKm 0) := by
    intro h
    apply ContinuousMap.ext; intro t
    have hconn : _root_.IsPreconnected (Set.univ : Set (I^Fin n)) := isPreconnected_univ
    have hpre : _root_.IsPreconnected (evalKm0.comp h.val '' Set.univ) :=
      hconn.image _ (evalKm0.comp h.val).continuous.continuousOn
    have h0mem : (fun _ : Fin n => (0 : I)) ∈ Cube.boundary (Fin n) :=
      ⟨⟨0, by omega⟩, Or.inl rfl⟩
    have hsub : (evalKm0.comp h.val '' Set.univ).Subsingleton := hpre.subsingleton
    have heq : evalKm0 (h.val t) = evalKm0 (h.val (fun _ => 0)) :=
      hsub ⟨t, Set.mem_univ t, rfl⟩ ⟨fun _ => 0, Set.mem_univ _, rfl⟩
    have hb : h.val (fun _ => 0) = baseKm 0 := GenLoop.boundary h _ h0mem
    rw [hb] at heq
    exact evalKm0_injective heq
  change f.val.HomotopicRel g.val (Cube.boundary (Fin n))
  rw [hconst f, hconst g]
  exact ContinuousMap.HomotopicRel.refl _

-- ============================================================================
-- Part D: Pointed contraction of Real (Em m)
-- ============================================================================

def contractSimp (m : ℕ) : Δ[1] ⨯ Em m ⟶ Em m where
  app n := TypeCat.ofHom fun p =>
    let α : ⦋n.unop.len⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app n p)
    let b : (Em m).obj n := (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app n p
    ⟨fun v => if ∀ r : Fin (m + 1), α.toOrderHom (v.toOrderHom r) = 0 then b.1 v else 0,
      fun v hni => by simp [b.2 v hni]⟩
  naturality n₁ n₂ f := by
    ext p
    apply Subtype.ext
    funext v
    have h1 : (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app n₂ ((Δ[1] ⨯ Em m).map f p) =
        Δ[1].map f ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app n₁ p) :=
      ConcreteCategory.congr_hom ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).naturality f) p
    have h2 : (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app n₂ ((Δ[1] ⨯ Em m).map f p) =
        (Em m).map f ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app n₁ p) :=
      ConcreteCategory.congr_hom ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).naturality f) p
    change (if ∀ r : Fin (m + 1), (SSet.stdSimplex.objEquiv ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app n₂
        ((Δ[1] ⨯ Em m).map f p))).toOrderHom (v.toOrderHom r) = 0
      then ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app n₂ ((Δ[1] ⨯ Em m).map f p)).1 v else 0) =
      if ∀ r : Fin (m + 1), (SSet.stdSimplex.objEquiv ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app n₁ p)).toOrderHom
        ((v ≫ f.unop).toOrderHom r) = 0
      then ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app n₁ p).1 (v ≫ f.unop) else 0
    rw [h1, h2]
    rfl

structure PointedContraction (E : Type) [TopologicalSpace E] (e0 : E) where
  H : C(I × E, E)
  h0 : ∀ e, H (0, e) = e
  h1 : ∀ e, H (1, e) = e0
  hbase : ∀ s, H (s, e0) = e0

def pointedContraction_Em (m : ℕ)
    (eProd : Real (Δ[1] ⨯ Em m) ≃ₜ Real Δ[1] × Real (Em m))
    (heProd : ∀ z, eProd z = (realMap Limits.prod.fst z, realMap Limits.prod.snd z))
    (eDelta1 : Real Δ[1] ≃ₜ Delta 1)
    (heDelta1 : ∀ t, eDelta1.symm t = Quot.mk (SSetRel Δ[1]) ⟨1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t⟩) :
    PointedContraction (Real (Em m)) (baseEm m) := by
  let toProd : C(I × Real (Em m), Real (Δ[1] ⨯ Em m)) :=
    ⟨fun p => eProd.symm (eDelta1.symm (stdSimplexHomeomorphUnitInterval.symm p.1), p.2),
      eProd.symm.continuous.comp ((eDelta1.symm.continuous.comp
        (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  let H : C(I × Real (Em m), Real (Em m)) := (realMap (contractSimp m)).comp toProd
  have h0 : ∀ e, H (0, e) = e := by
    intro e
    refine Quot.inductionOn e fun ⟨k, b, t⟩ => ?_
    let α0 : Δ[1] _⦋k⦌ := SSet.stdSimplex.objEquiv.symm (⦋k⦌.const ⦋1⦌ 0)
    let φ : Δ[k] ⟶ Δ[1] ⨯ Em m :=
      Limits.prod.lift (SSet.yonedaEquiv.symm α0) (SSet.yonedaEquiv.symm b)
    let w : (Δ[1] ⨯ Em m) _⦋k⦌ := SSet.yonedaEquiv φ
    have hwfst : (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app (Opposite.op ⦋k⦌) w = α0 := by
      change (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app (Opposite.op ⦋k⦌) (SSet.yonedaEquiv φ) = α0
      rw [← SSet.yonedaEquiv_comp, Limits.prod.lift_fst, Equiv.apply_symm_apply]
    have hwsnd : (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app (Opposite.op ⦋k⦌) w = b := by
      change (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app (Opposite.op ⦋k⦌) (SSet.yonedaEquiv φ) = b
      rw [← SSet.yonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply]
    have htoProd : toProd (0, Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩) = Quot.mk (SSetRel (Δ[1] ⨯ Em m)) ⟨k, w, t⟩ := by
      apply eProd.injective
      change eProd (eProd.symm _) = eProd _
      rw [eProd.apply_symm_apply, heProd]
      apply Prod.ext
      · apply eDelta1.injective
        rw [eDelta1.apply_symm_apply]
        change stdSimplexHomeomorphUnitInterval.symm 0 = eDelta1 (Quot.mk (SSetRel Δ[1]) ⟨k, (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app _ w, t⟩)
        rw [hwfst]
        have hrel : Quot.mk (SSetRel Δ[1]) ⟨k, α0, t⟩ =
            Quot.mk (SSetRel Δ[1]) ⟨1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              stdSimplex.map (⦋k⦌.const ⦋1⦌ 0).toOrderHom t⟩ := by
          refine Quot.sound ⟨k, 1, ⦋k⦌.const ⦋1⦌ 0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t, ?_, rfl⟩
          refine congrArg (fun u => (⟨k, u, t⟩ : SSetCells Δ[1])) ?_
          apply SSet.stdSimplex.objEquiv.injective
          change ⦋k⦌.const ⦋1⦌ 0 ≫ 𝟙 ⦋1⦌ = ⦋k⦌.const ⦋1⦌ 0
          simp
        rw [hrel, ← heDelta1, eDelta1.apply_symm_apply]
        apply stdSimplexHomeomorphUnitInterval.injective
        rw [Homeomorph.apply_symm_apply]
        apply Subtype.ext
        change (0 : ℝ) = (stdSimplex.map (⦋k⦌.const ⦋1⦌ 0).toOrderHom t).val 1
        change (0 : ℝ) = FunOnFinite.linearMap ℝ ℝ (⦋k⦌.const ⦋1⦌ 0).toOrderHom t.val 1
        rw [FunOnFinite.linearMap_apply_apply]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        exfalso
        have hmem : (0 : Fin 2) = 1 := (Finset.mem_filter.mp hj).2
        exact absurd hmem (by decide)
      · change Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩ = Quot.mk (SSetRel (Em m)) ⟨k, (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app _ w, t⟩
        rw [hwsnd]
    change realMap (contractSimp m) (toProd (0, Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩)) = _
    rw [htoProd]
    change Quot.mk (SSetRel (Em m)) ⟨k, (contractSimp m).app _ w, t⟩ = Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩
    refine congrArg (fun u => Quot.mk (SSetRel (Em m)) ⟨k, u, t⟩) ?_
    apply Subtype.ext; funext v
    change (if ∀ r : Fin (m + 1), (SSet.stdSimplex.objEquiv ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app _ w)).toOrderHom
      (v.toOrderHom r) = 0 then ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app _ w).1 v else 0) = b.1 v
    rw [hwfst, hwsnd]
    have hall : ∀ r : Fin (m + 1), (SSet.stdSimplex.objEquiv α0).toOrderHom (v.toOrderHom r) = 0 := fun _ => by
      simp [α0]
    rw [if_pos hall]
  have h1 : ∀ e, H (1, e) = baseEm m := by
    intro e
    refine Quot.inductionOn e fun ⟨k, b, t⟩ => ?_
    let α1 : Δ[1] _⦋k⦌ := SSet.stdSimplex.objEquiv.symm (⦋k⦌.const ⦋1⦌ 1)
    let φ : Δ[k] ⟶ Δ[1] ⨯ Em m :=
      Limits.prod.lift (SSet.yonedaEquiv.symm α1) (SSet.yonedaEquiv.symm b)
    let w : (Δ[1] ⨯ Em m) _⦋k⦌ := SSet.yonedaEquiv φ
    have hwfst : (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app (Opposite.op ⦋k⦌) w = α1 := by
      change (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app (Opposite.op ⦋k⦌) (SSet.yonedaEquiv φ) = α1
      rw [← SSet.yonedaEquiv_comp, Limits.prod.lift_fst, Equiv.apply_symm_apply]
    have hwsnd : (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app (Opposite.op ⦋k⦌) w = b := by
      change (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app (Opposite.op ⦋k⦌) (SSet.yonedaEquiv φ) = b
      rw [← SSet.yonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply]
    have htoProd : toProd (1, Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩) = Quot.mk (SSetRel (Δ[1] ⨯ Em m)) ⟨k, w, t⟩ := by
      apply eProd.injective
      change eProd (eProd.symm _) = eProd _
      rw [eProd.apply_symm_apply, heProd]
      apply Prod.ext
      · apply eDelta1.injective
        rw [eDelta1.apply_symm_apply]
        change stdSimplexHomeomorphUnitInterval.symm 1 = eDelta1 (Quot.mk (SSetRel Δ[1]) ⟨k, (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app _ w, t⟩)
        rw [hwfst]
        have hrel : Quot.mk (SSetRel Δ[1]) ⟨k, α1, t⟩ =
            Quot.mk (SSetRel Δ[1]) ⟨1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
              stdSimplex.map (⦋k⦌.const ⦋1⦌ 1).toOrderHom t⟩ := by
          refine Quot.sound ⟨k, 1, ⦋k⦌.const ⦋1⦌ 1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t, ?_, rfl⟩
          refine congrArg (fun u => (⟨k, u, t⟩ : SSetCells Δ[1])) ?_
          apply SSet.stdSimplex.objEquiv.injective
          change ⦋k⦌.const ⦋1⦌ 1 ≫ 𝟙 ⦋1⦌ = ⦋k⦌.const ⦋1⦌ 1
          simp
        rw [hrel, ← heDelta1, eDelta1.apply_symm_apply]
        apply stdSimplexHomeomorphUnitInterval.injective
        rw [Homeomorph.apply_symm_apply]
        apply Subtype.ext
        change (1 : ℝ) = (stdSimplex.map (⦋k⦌.const ⦋1⦌ 1).toOrderHom t).val 1
        change (1 : ℝ) = FunOnFinite.linearMap ℝ ℝ (⦋k⦌.const ⦋1⦌ 1).toOrderHom t.val 1
        rw [FunOnFinite.linearMap_apply_apply]
        have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => (⦋k⦌.const ⦋1⦌ 1).toOrderHom j = 1) = Finset.univ := by
          ext j; simp
        rw [hfilt, t.property.2]
      · change Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩ = Quot.mk (SSetRel (Em m)) ⟨k, (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app _ w, t⟩
        rw [hwsnd]
    change realMap (contractSimp m) (toProd (1, Quot.mk (SSetRel (Em m)) ⟨k, b, t⟩)) = baseEm m
    rw [htoProd]
    have hzero : (contractSimp m).app (Opposite.op ⦋k⦌) w = zeroEm m (Opposite.op ⦋k⦌) := by
      apply Subtype.ext; funext v
      change (if ∀ r : Fin (m + 1), (SSet.stdSimplex.objEquiv ((Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app _ w)).toOrderHom
        (v.toOrderHom r) = 0 then ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app _ w).1 v else 0) = 0
      rw [hwfst]
      have hne : ¬ (∀ r : Fin (m + 1), (SSet.stdSimplex.objEquiv α1).toOrderHom (v.toOrderHom r) = 0) := by
        intro hall
        have h0 := hall 0
        have hval : (SSet.stdSimplex.objEquiv α1).toOrderHom (v.toOrderHom 0) = 1 := by
          simp [α1]
        rw [hval] at h0
        exact absurd h0 (by decide)
      rw [if_neg hne]
    change Quot.mk (SSetRel (Em m)) ⟨k, (contractSimp m).app (Opposite.op ⦋k⦌) w, t⟩ = baseEm m
    rw [hzero]
    have hrel0 : Quot.mk (SSetRel (Em m)) ⟨k, zeroEm m (Opposite.op ⦋k⦌), t⟩ =
        Quot.mk (SSetRel (Em m)) ⟨0, zeroEm m (Opposite.op ⦋0⦌),
          stdSimplex.map (⦋k⦌.const ⦋0⦌ 0).toOrderHom t⟩ :=
      Quot.sound ⟨k, 0, ⦋k⦌.const ⦋0⦌ 0, zeroEm m (Opposite.op ⦋0⦌), t, rfl, rfl⟩
    rw [hrel0, Subsingleton.elim (stdSimplex.map (⦋k⦌.const ⦋0⦌ 0).toOrderHom t) default]
    rfl
  have hbase : ∀ s, H (s, baseEm m) = baseEm m := by
    intro s
    let t1 : Delta 1 := stdSimplexHomeomorphUnitInterval.symm s
    let φ : Δ[1] ⟶ Δ[1] ⨯ Em m :=
      Limits.prod.lift (𝟙 Δ[1]) (SSet.yonedaEquiv.symm (zeroEm m (Opposite.op ⦋1⦌)))
    let w : (Δ[1] ⨯ Em m) _⦋1⦌ := SSet.yonedaEquiv φ
    have hwfst : (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app (Opposite.op ⦋1⦌) w =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      change (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv φ) = _
      rw [← SSet.yonedaEquiv_comp, Limits.prod.lift_fst]
      apply SSet.stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hwsnd : (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app (Opposite.op ⦋1⦌) w =
        zeroEm m (Opposite.op ⦋1⦌) := by
      change (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv φ) = _
      rw [← SSet.yonedaEquiv_comp, Limits.prod.lift_snd, Equiv.apply_symm_apply]
    have htoProd : toProd (s, baseEm m) = Quot.mk (SSetRel (Δ[1] ⨯ Em m)) ⟨1, w, t1⟩ := by
      apply eProd.injective
      change eProd (eProd.symm _) = eProd _
      rw [eProd.apply_symm_apply, heProd]
      apply Prod.ext
      · change eDelta1.symm t1 = Quot.mk (SSetRel Δ[1]) ⟨1, (Limits.prod.fst : Δ[1] ⨯ Em m ⟶ Δ[1]).app _ w, t1⟩
        rw [heDelta1, hwfst]
      · change baseEm m = Quot.mk (SSetRel (Em m)) ⟨1, (Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app _ w, t1⟩
        rw [hwsnd]
        have hrel0 : Quot.mk (SSetRel (Em m)) ⟨1, zeroEm m (Opposite.op ⦋1⦌), t1⟩ =
            Quot.mk (SSetRel (Em m)) ⟨0, zeroEm m (Opposite.op ⦋0⦌),
              stdSimplex.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom t1⟩ :=
          Quot.sound ⟨1, 0, ⦋1⦌.const ⦋0⦌ 0, zeroEm m (Opposite.op ⦋0⦌), t1, rfl, rfl⟩
        rw [hrel0, Subsingleton.elim (stdSimplex.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom t1) default]
        rfl
    change realMap (contractSimp m) (toProd (s, baseEm m)) = baseEm m
    rw [htoProd]
    have hzero : (contractSimp m).app (Opposite.op ⦋1⦌) w = zeroEm m (Opposite.op ⦋1⦌) := by
      apply Subtype.ext; funext v
      change (if _ then ((Limits.prod.snd : Δ[1] ⨯ Em m ⟶ Em m).app _ w).1 v else 0) = 0
      rw [hwsnd]
      simp [zeroEm]
    change Quot.mk (SSetRel (Em m)) ⟨1, (contractSimp m).app (Opposite.op ⦋1⦌) w, t1⟩ = baseEm m
    rw [hzero]
    have hrel0 : Quot.mk (SSetRel (Em m)) ⟨1, zeroEm m (Opposite.op ⦋1⦌), t1⟩ =
        Quot.mk (SSetRel (Em m)) ⟨0, zeroEm m (Opposite.op ⦋0⦌),
          stdSimplex.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom t1⟩ :=
      Quot.sound ⟨1, 0, ⦋1⦌.const ⦋0⦌ 0, zeroEm m (Opposite.op ⦋0⦌), t1, rfl, rfl⟩
    rw [hrel0, Subsingleton.elim (stdSimplex.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom t1) default]
    rfl
  exact ⟨H, h0, h1, hbase⟩

-- ============================================================================
-- Part E: Long exact sequence step from Serre fibration + PointedContraction
-- ============================================================================

lemma pathConnected_of_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : PathConnectedSpace X) (f : C(X, Y)) (hsurj : Function.Surjective f) :
    PathConnectedSpace Y := by
  obtain ⟨x0⟩ := hX.nonempty
  refine pathConnectedSpace_iff_univ.mpr ⟨f x0, Set.mem_univ _, fun y _ => ?_⟩
  rw [joinedIn_univ]
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨γ⟩ := hX.joined x0 x
  exact ⟨γ.map f.continuous⟩

lemma pathConnected_of_surj_contr {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {e0 : E} (hc : PointedContraction E e0) (p : C(E, B)) (hsurj : Function.Surjective p) :
    PathConnectedSpace B := by
  have hE : PathConnectedSpace E := by
    refine pathConnectedSpace_iff_univ.mpr ⟨e0, Set.mem_univ _, fun x _ => ?_⟩
    rw [joinedIn_univ]
    exact Joined.symm ⟨{
      toFun := fun s => hc.H (s, x)
      continuous_toFun := hc.H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := hc.h0 x
      target' := hc.h1 x }⟩
  exact pathConnected_of_surj hE p hsurj

lemma cons_mem_boundary {k : ℕ} {p : I × (I^Fin k)} :
    Fin.cons (α := fun _ : Fin (k + 1) => I) p.1 p.2 ∈ Cube.boundary (Fin (k + 1)) ↔
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin k) := by
  change (∃ i : Fin (k + 1), Fin.cons (α := fun _ : Fin (k + 1) => I) p.1 p.2 i = 0 ∨
    Fin.cons (α := fun _ : Fin (k + 1) => I) p.1 p.2 i = 1) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i hi
    · exact (Fin.cons_zero _ _ ▸ h).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr ⟨j, by simpa only [Fin.cons_succ] using h⟩)
  · rintro (h | h | ⟨j, hj⟩)
    · exact ⟨0, Or.inl (by simpa only [Fin.cons_zero])⟩
    · exact ⟨0, Or.inr (by simpa only [Fin.cons_zero])⟩
    · exact ⟨j.succ, by simpa only [Fin.cons_succ]⟩

lemma null_of_fibration_contr {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {e0 : E} {b0 : B} (hc : PointedContraction E e0) (p : C(E, B)) (hp0 : p e0 = b0)
    (k : ℕ)
    (hlift : ∀ (g : C(I^Fin k, E)) (h : C(I × (I^Fin k), B)),
      (∀ t, h (0, t) = p (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin k) → h (s, t) = p (g t)) →
      ∃ l : C(I × (I^Fin k), E),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin k) → l (s, t) = g t) ∧
        (∀ s t, p (l (s, t)) = h (s, t)))
    (hF : ∀ w : GenLoop (Fin k) {e : E // p e = b0} ⟨e0, hp0⟩,
      w.val.HomotopicRel (ContinuousMap.const _ ⟨e0, hp0⟩) (Cube.boundary (Fin k))) :
    Subsingleton (HomotopyGroup.Pi (k + 1) B b0) := by
  refine ⟨fun a b => ?_⟩
  have hnull : ∀ g : GenLoop (Fin (k + 1)) B b0,
      g.val.HomotopicRel (ContinuousMap.const _ b0) (Cube.boundary (Fin (k + 1))) := by
    intro g
    let g0 : C(I^Fin k, E) := ContinuousMap.const _ e0
    let h : C(I × (I^Fin k), B) :=
      ⟨fun q => g.val (Fin.cons q.1 q.2),
        g.val.continuous.comp (continuous_pi fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero] using continuous_fst
          · simpa only [Fin.cons_succ] using (show Continuous fun q : I × (I^Fin k) => q.2 j
              from (continuous_apply j).comp continuous_snd))⟩
    have hh0 : ∀ t, h (0, t) = p (g0 t) := fun t =>
      (GenLoop.boundary g (Fin.cons 0 t) (cons_mem_boundary (p := (0, t)).mpr (Or.inl rfl))).trans hp0.symm
    have hhbd : ∀ s t, t ∈ Cube.boundary (Fin k) → h (s, t) = p (g0 t) := fun s t ht =>
      (GenLoop.boundary g (Fin.cons s t) (cons_mem_boundary (p := (s, t)).mpr (Or.inr (Or.inr ht)))).trans hp0.symm
    obtain ⟨l, hl0, hlbd, hlp⟩ := hlift g0 h hh0 hhbd
    have htop_mem : ∀ t : I^Fin k, p (l (1, t)) = b0 := fun t =>
      (hlp 1 t).trans (GenLoop.boundary g (Fin.cons 1 t) (cons_mem_boundary (p := (1, t)).mpr (Or.inr (Or.inl rfl))))
    let w : GenLoop (Fin k) {e : E // p e = b0} ⟨e0, hp0⟩ :=
      ⟨⟨fun t => ⟨l (1, t), htop_mem t⟩,
        Continuous.subtype_mk (l.continuous.comp (continuous_const.prodMk continuous_id)) htop_mem⟩,
        fun t ht => Subtype.ext (hlbd 1 t ht)⟩
    obtain ⟨G⟩ := hF w
    let clamp (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r
    have hclamp_cont : Continuous clamp := continuous_projIcc
    let Lfun : (I^Fin (k + 1)) → E := fun t =>
      if (t 0 : ℝ) ≤ 1 / 2 then
        l (clamp (2 * (t 0 : ℝ)), Fin.tail t)
      else
        (G (clamp (2 * (t 0 : ℝ) - 1), Fin.tail t)).val
    have hLcont : Continuous Lfun := by
      let S1 : Set (I^Fin (k + 1)) := {t | (t 0 : ℝ) ≤ 1 / 2}
      let S2 : Set (I^Fin (k + 1)) := {t | 1 / 2 ≤ (t 0 : ℝ)}
      have hS1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp (continuous_apply 0)) continuous_const
      have hS2 : IsClosed S2 := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply 0))
      have hcov : S1 ∪ S2 = Set.univ := by
        ext t; simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
      have htail : Continuous (fun t : I^Fin (k + 1) => Fin.tail t) :=
        continuous_pi fun j => continuous_apply j.succ
      have hf1 : Continuous (fun t : I^Fin (k + 1) => l (clamp (2 * (t 0 : ℝ)), Fin.tail t)) :=
        l.continuous.comp ((hclamp_cont.comp (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply (0 : Fin (k + 1)))))).prodMk htail)
      have hf2 : Continuous (fun t : I^Fin (k + 1) => (G (clamp (2 * (t 0 : ℝ) - 1), Fin.tail t)).val) :=
        continuous_subtype_val.comp (G.continuous.comp ((hclamp_cont.comp
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply (0 : Fin (k + 1))))).sub continuous_const)).prodMk htail))
      have hcont1 : ContinuousOn Lfun S1 := hf1.continuousOn.congr fun t ht => by
        have ht' : (t 0 : ℝ) ≤ 1 / 2 := ht
        change (if (t 0 : ℝ) ≤ 1 / 2 then _ else _) = _
        rw [if_pos ht']
      have hcont2 : ContinuousOn Lfun S2 := hf2.continuousOn.congr fun t ht => by
        have ht' : 1 / 2 ≤ (t 0 : ℝ) := ht
        dsimp only [Lfun]
        split_ifs with hle
        · have heq : (t 0 : ℝ) = 1 / 2 := le_antisymm hle ht'
          have hc1 : clamp (2 * (t 0 : ℝ)) = 1 := by
            apply Subtype.ext; simp [clamp, heq]
          have hc0 : clamp (2 * (t 0 : ℝ) - 1) = 0 := by
            apply Subtype.ext; simp [clamp, heq]
          rw [hc1, hc0]
          exact (congrArg Subtype.val (G.toHomotopy.apply_zero (Fin.tail t))).symm
        · rfl
      rw [← continuousOn_univ, ← hcov]
      exact hcont1.union_of_isClosed hcont2 hS1 hS2
    let L : C(I^Fin (k + 1), E) := ⟨Lfun, hLcont⟩
    have hLbd : ∀ t ∈ Cube.boundary (Fin (k + 1)), L t = e0 := by
      intro t ht
      have ht' : Fin.cons (t 0) (Fin.tail t) ∈ Cube.boundary (Fin (k + 1)) := by
        simpa [Fin.cons_self_tail] using ht
      rcases cons_mem_boundary (p := (t 0, Fin.tail t)).mp ht' with h0 | h1 | htb
      · dsimp only at h0
        change (if (t 0 : ℝ) ≤ 1 / 2 then _ else _) = e0
        have hle : (t 0 : ℝ) ≤ 1 / 2 := by rw [h0]; norm_num
        rw [if_pos hle]
        have hc0 : clamp (2 * (t 0 : ℝ)) = 0 := by apply Subtype.ext; simp [clamp, h0]
        rw [hc0]; exact hl0 (Fin.tail t)
      · dsimp only at h1
        change (if (t 0 : ℝ) ≤ 1 / 2 then _ else _) = e0
        have hgt : ¬ ((t 0 : ℝ) ≤ 1 / 2) := by rw [h1]; norm_num
        rw [if_neg hgt]
        have hc1 : clamp (2 * (t 0 : ℝ) - 1) = 1 := by apply Subtype.ext; simp [clamp, h1]; norm_num
        rw [hc1]; exact congrArg Subtype.val (G.toHomotopy.apply_one (Fin.tail t))
      · change (if (t 0 : ℝ) ≤ 1 / 2 then _ else _) = e0
        split_ifs
        · exact hlbd _ _ htb
        · exact (congrArg Subtype.val (G.prop' _ _ htb)).trans (hlbd 1 _ htb)
    have hpL_null : (p.comp L).HomotopicRel (ContinuousMap.const _ b0) (Cube.boundary (Fin (k + 1))) := by
      refine ⟨{
        toFun := fun q => p (hc.H (q.1, L q.2))
        continuous_toFun := p.continuous.comp (hc.H.continuous.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))
        map_zero_left := fun t => by simp [hc.h0]
        map_one_left := fun t => by simp [hc.h1, hp0]
        prop' := fun s t ht => by simp [hLbd t ht, hc.hbase] }⟩
    have hg_pL : g.val.HomotopicRel (p.comp L) (Cube.boundary (Fin (k + 1))) := by
      let rep : I × (I^Fin (k + 1)) → I^Fin (k + 1) := fun q =>
        Fin.cons (clamp ((1 + (q.1 : ℝ)) * (q.2 0 : ℝ))) (Fin.tail q.2)
      have hrep_cont : Continuous rep := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · have h0cont : Continuous (fun q : I × (I^Fin (k + 1)) =>
              clamp ((1 + (q.1 : ℝ)) * (q.2 0 : ℝ))) :=
            hclamp_cont.comp
              ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
                (continuous_subtype_val.comp ((continuous_apply (0 : Fin (k + 1))).comp continuous_snd)))
          simpa only [rep, Fin.cons_zero] using h0cont
        · have hjcont : Continuous (fun q : I × (I^Fin (k + 1)) => q.2 j.succ) :=
            (continuous_apply j.succ).comp continuous_snd
          simpa only [rep, Fin.cons_succ, Fin.tail] using hjcont
      refine ⟨{
        toFun := fun q => g.val (rep q)
        continuous_toFun := g.val.continuous.comp hrep_cont
        map_zero_left := fun t => by
          have hcl : clamp ((1 + (0 : ℝ)) * (t 0 : ℝ)) = t 0 := by
            apply Subtype.ext
            simp only [clamp, add_zero, one_mul, Set.coe_projIcc]
            rw [min_eq_right (t 0).2.2, max_eq_right (t 0).2.1]
          change g.val (Fin.cons (clamp ((1 + (0 : ℝ)) * (t 0 : ℝ))) (Fin.tail t)) = g.val t
          rw [hcl, Fin.cons_self_tail]
        map_one_left := fun t => by
          change g.val (Fin.cons (clamp ((1 + (1 : ℝ)) * (t 0 : ℝ))) (Fin.tail t)) = p (Lfun t)
          dsimp only [Lfun]
          split_ifs with hle
          · rw [hlp]
            have h2 : clamp ((1 + (1 : ℝ)) * (t 0 : ℝ)) = clamp (2 * (t 0 : ℝ)) := by
              congr 1; ring
            rw [h2]; rfl
          · rw [(G _).property]
            have h1 : clamp ((1 + (1 : ℝ)) * (t 0 : ℝ)) = 1 := by
              apply Subtype.ext
              simp only [clamp, Set.coe_projIcc, Set.Icc.coe_one]
              have hge : (1 : ℝ) ≤ (1 + 1) * (t 0 : ℝ) := by linarith
              rw [min_eq_left hge, max_eq_right zero_le_one]
            rw [h1]
            exact GenLoop.boundary g _ (cons_mem_boundary (p := (1, Fin.tail t)).mpr (Or.inr (Or.inl rfl)))
        prop' := fun s t ht => by
          have ht' : Fin.cons (t 0) (Fin.tail t) ∈ Cube.boundary (Fin (k + 1)) := by
            simpa [Fin.cons_self_tail] using ht
          have hgb : g.val t = b0 := GenLoop.boundary g t ht
          change g.val (rep (s, t)) = g.val t
          rw [hgb]
          rcases cons_mem_boundary (p := (t 0, Fin.tail t)).mp ht' with h0 | h1 | htb
          · dsimp only at h0
            have hcl : clamp ((1 + (s : ℝ)) * (t 0 : ℝ)) = 0 := by
              apply Subtype.ext; simp [clamp, h0]
            change g.val (Fin.cons (clamp ((1 + (s : ℝ)) * (t 0 : ℝ))) (Fin.tail t)) = b0
            rw [hcl]
            exact GenLoop.boundary g _ (cons_mem_boundary (p := (0, Fin.tail t)).mpr (Or.inl rfl))
          · dsimp only at h1
            have hcl : clamp ((1 + (s : ℝ)) * (t 0 : ℝ)) = 1 := by
              apply Subtype.ext
              simp only [clamp, h1, Set.Icc.coe_one, mul_one, Set.coe_projIcc]
              have hge : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith [s.2.1]
              rw [min_eq_left hge, max_eq_right zero_le_one]
            change g.val (Fin.cons (clamp ((1 + (s : ℝ)) * (t 0 : ℝ))) (Fin.tail t)) = b0
            rw [hcl]
            exact GenLoop.boundary g _ (cons_mem_boundary (p := (1, Fin.tail t)).mpr (Or.inr (Or.inl rfl)))
          · exact GenLoop.boundary g _ (cons_mem_boundary (p := (_, Fin.tail t)).mpr (Or.inr (Or.inr htb))) }⟩
    exact hg_pL.trans hpL_null
  refine Quotient.inductionOn₂ a b fun f g => Quotient.sound ((hnull f).trans (hnull g).symm)

lemma pi_zero_null_of_pathConnected {F : Type} [TopologicalSpace F] {f0 : F}
    (hpc : PathConnectedSpace F) (w : GenLoop (Fin 0) F f0) :
    w.val.HomotopicRel (ContinuousMap.const _ f0) (Cube.boundary (Fin 0)) := by
  have hj : Joined (w.val default) f0 := hpc.joined (w.val default) f0
  obtain ⟨γ⟩ := hj
  refine ⟨{
    toFun := fun q => γ q.1
    continuous_toFun := γ.continuous.comp continuous_fst
    map_zero_left := fun t => by
      have ht : t = default := Subsingleton.elim t default
      rw [ht]; exact γ.source
    map_one_left := fun _ => γ.target
    prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i }⟩

lemma subsingleton_pi_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : X ≃ₜ Y) (he : e x = y) (n : ℕ)
    (h : Subsingleton (HomotopyGroup.Pi n X x)) :
    Subsingleton (HomotopyGroup.Pi n Y y) := by
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun f g => ?_
  have hnull : ∀ u : GenLoop (Fin n) Y y,
      u.val.HomotopicRel (ContinuousMap.const _ y) (Cube.boundary (Fin n)) := by
    intro u
    let u' : GenLoop (Fin n) X x :=
      ⟨(⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp u.val,
        fun t ht => by
          have hub : u.val t = y := GenLoop.boundary u t ht
          change e.symm (u.val t) = x
          rw [hub, ← he, e.symm_apply_apply]⟩
    have hu' : u'.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin n)) :=
      Quotient.exact (@Subsingleton.elim _ h ⟦u'⟧ ⟦GenLoop.const⟧)
    obtain ⟨F⟩ := hu'.comp_continuousMap ⟨e, e.continuous⟩
    refine ⟨F.cast ?_ ?_⟩
    · apply ContinuousMap.ext; intro t
      change e (e.symm (u.val t)) = u.val t
      exact e.apply_symm_apply (u.val t)
    · apply ContinuousMap.ext; intro _
      exact he
  exact Quotient.sound ((hnull f).trans (hnull g).symm)

lemma pathConnected_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : PathConnectedSpace X) : PathConnectedSpace Y :=
  pathConnected_of_surj h ⟨e, e.continuous⟩ e.surjective

-- Fiber homeomorphism: Real (Km m) ≃ₜ {x : Real (Em m) // realMap (coboundary m) x = baseKm (m + 1)}
abbrev CobFiber (m : ℕ) : Type :=
  {x : Real (Em m) // realMap (coboundary m) x = baseKm (m + 1)}

lemma coboundary_baseEm (m : ℕ) : realMap (coboundary m) (baseEm m) = baseKm (m + 1) := by
  change Quot.mk (SSetRel (Km (m + 1))) ⟨0, (coboundary m).app (Opposite.op ⦋0⦌) (zeroEm m (Opposite.op ⦋0⦌)), default⟩ =
    Quot.mk (SSetRel (Km (m + 1))) ⟨0, zeroKm (m + 1) (Opposite.op ⦋0⦌), default⟩
  refine congrArg (fun u => Quot.mk (SSetRel (Km (m + 1))) ⟨0, u, default⟩) ?_
  apply Subtype.ext; funext w
  change ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val * (0 : ℤ) = 0
  simp

def fiberHomeo (m : ℕ)
    (hEmb : ∀ (S : SSet.{0}) (A : S.Subcomplex), Topology.IsClosedEmbedding (realMap A.ι))
    (hPre : ∀ (M B : SSet.{0}) (q : M ⟶ B) (A : B.Subcomplex) (z : Real M),
      realMap q z ∈ Set.range (realMap A.ι) → z ∈ Set.range (realMap (A.preimage q).ι)) :
    { e : Real (Km m) ≃ₜ CobFiber m // e (baseKm m) = ⟨baseEm m, coboundary_baseEm m⟩ } := by
  let A : (Km (m + 1)).Subcomplex :=
    { obj := fun n => {zeroKm (m + 1) n}
      map := fun f c hc => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hc ⊢
        subst hc
        apply Subtype.ext; funext v; rfl }
  have hRangeA : Set.range (realMap A.ι) = {baseKm (m + 1)} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      refine Quot.inductionOn x fun ⟨k, ⟨c, hc⟩, t⟩ => ?_
      change Quot.mk (SSetRel (Km (m + 1))) ⟨k, c, t⟩ = baseKm (m + 1)
      have hc' : c = zeroKm (m + 1) (Opposite.op ⦋k⦌) := hc
      rw [hc']
      have hrel : Quot.mk (SSetRel (Km (m + 1))) ⟨k, zeroKm (m + 1) (Opposite.op ⦋k⦌), t⟩ =
          Quot.mk (SSetRel (Km (m + 1))) ⟨0, zeroKm (m + 1) (Opposite.op ⦋0⦌),
            stdSimplex.map (⦋k⦌.const ⦋0⦌ 0).toOrderHom t⟩ :=
        Quot.sound ⟨k, 0, ⦋k⦌.const ⦋0⦌ 0, zeroKm (m + 1) (Opposite.op ⦋0⦌), t, rfl, rfl⟩
      rw [hrel, Subsingleton.elim (stdSimplex.map (⦋k⦌.const ⦋0⦌ 0).toOrderHom t) default]
      rfl
    · rintro rfl
      exact ⟨Quot.mk (SSetRel A) ⟨0, ⟨zeroKm (m + 1) (Opposite.op ⦋0⦌), rfl⟩, default⟩, rfl⟩
  let MA : (Em m).Subcomplex := A.preimage (coboundary m)
  let eSSet : Km m ≅ (MA : SSet.{0}) :=
    { hom :=
        { app := fun n => TypeCat.ofHom fun c =>
            ⟨⟨c.1, c.2.1⟩, by
              change (coboundary m).app n ⟨c.1, c.2.1⟩ = zeroKm (m + 1) n
              apply Subtype.ext; funext w
              exact c.2.2 w⟩
          naturality := fun _ _ _ => by ext c; rfl }
      inv :=
        { app := fun n => TypeCat.ofHom fun b =>
            ⟨b.1.1, b.1.2, fun w => by
              have hb : (coboundary m).app n b.1 = zeroKm (m + 1) n := b.2
              exact congrFun (congrArg Subtype.val hb) w⟩
          naturality := fun _ _ _ => by ext b; rfl }
      hom_inv_id := by ext n c; rfl
      inv_hom_id := by ext n b; rfl }
  have hRangeMA : Set.range (realMap MA.ι) =
      Set.ofPred (fun x : Real (Em m) => realMap (coboundary m) x = baseKm (m + 1)) := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      have hmem : realMap (coboundary m) (realMap MA.ι y) ∈ Set.range (realMap A.ι) := by
        refine Quot.inductionOn y fun ⟨k, ⟨b, hb⟩, t⟩ => ?_
        exact ⟨Quot.mk (SSetRel A) ⟨k, ⟨(coboundary m).app _ b, hb⟩, t⟩, rfl⟩
      rw [hRangeA, Set.mem_singleton_iff] at hmem
      exact hmem
    · intro hx
      apply hPre (Em m) (Km (m + 1)) (coboundary m) A x
      rw [hRangeA, Set.mem_singleton_iff]
      exact hx
  have hEmbMA := hEmb (Em m) MA
  let eRange : Real MA ≃ₜ Set.range (realMap MA.ι) :=
    hEmbMA.isEmbedding.toHomeomorph
  let eSet : Set.range (realMap MA.ι) ≃ₜ CobFiber m :=
    Homeomorph.setCongr hRangeMA
  refine ⟨(realHomeoOfIso eSSet).trans (eRange.trans eSet), ?_⟩
  apply Subtype.ext
  rfl

-- Master assembly theorem
theorem main_from_helpers
    (hEmb : ∀ (S : SSet.{0}) (A : S.Subcomplex), Topology.IsClosedEmbedding (realMap A.ι))
    (hPre : ∀ (M B : SSet.{0}) (q : M ⟶ B) (A : B.Subcomplex) (z : Real M),
      realMap q z ∈ Set.range (realMap A.ι) → z ∈ Set.range (realMap (A.preimage q).ι))
    (eProd : ∀ (Y : SSet.{0}), Real (Δ[1] ⨯ Y) ≃ₜ Real Δ[1] × Real Y)
    (heProd : ∀ (Y : SSet.{0}) (z : Real (Δ[1] ⨯ Y)),
      eProd Y z = (realMap Limits.prod.fst z, realMap Limits.prod.snd z))
    (eDelta1 : Real Δ[1] ≃ₜ Delta 1)
    (heDelta1 : ∀ t, eDelta1.symm t = Quot.mk (SSetRel Δ[1]) ⟨1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t⟩)
    (hLift : ∀ (M B : SSet.{0}) (q : M ⟶ B),
      (∀ (k : ℕ) (s : Δ[k] ⟶ B),
        ∃ (F : SSet.{0}) (e : Limits.pullback q s ≅ Δ[k] ⨯ F),
          e.hom ≫ Limits.prod.fst = Limits.pullback.snd q s) →
      ∀ (n : ℕ) (g : C(I^Fin n, Real M)) (h : C(I × (I^Fin n), Real B)),
        (∀ t, h (0, t) = realMap q (g t)) →
        (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = realMap q (g t)) →
        ∃ l : C(I × (I^Fin n), Real M),
          (∀ t, l (0, t) = g t) ∧
          (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
          (∀ s t, realMap q (l (s, t)) = h (s, t))) :
    let k0 : SSet.toTop.obj (Km 3) :=
      TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app (Km 3)).app (Opposite.op ⦋0⦌) (zeroKm 3 (Opposite.op ⦋0⦌)))
    Subsingleton (HomotopyGroup.Pi 1 (SSet.toTop.obj (Km 3)) k0) ∧
    Subsingleton (HomotopyGroup.Pi 2 (SSet.toTop.obj (Km 3)) k0) ∧
    ∀ n : ℕ, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n (SSet.toTop.obj (Km 3)) k0) := by
  let hContr : ∀ m : ℕ, PointedContraction (Real (Em m)) (baseEm m) := fun m =>
    pointedContraction_Em m (eProd (Em m)) (heProd (Em m)) eDelta1 heDelta1
  -- Level 0 -> Level 1
  have hpc1 : PathConnectedSpace (Real (Km 1)) :=
    pathConnected_of_surj_contr (hContr 0) (realMap (coboundary 0)) (coboundary_real_surjective 0)
  have hpi1_ge2 : ∀ n : ℕ, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n (Real (Km 1)) (baseKm 1)) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨eF, heF⟩ := fiberHomeo 0 hEmb hPre
    have hFsub : Subsingleton (HomotopyGroup.Pi (k + 1) (CobFiber 0) ⟨baseEm 0, coboundary_baseEm 0⟩) :=
      subsingleton_pi_of_homeo eF heF (k + 1) (subsingleton_pi_km0 (k + 1) (by omega))
    exact null_of_fibration_contr (hContr 0) (realMap (coboundary 0)) (coboundary_baseEm 0) (k + 1)
      (hLift (Em 0) (Km 1) (coboundary 0) (coboundary_simplexWiseTrivial 0) (k + 1))
      (fun w => Quotient.exact (@Subsingleton.elim _ hFsub ⟦w⟧ ⟦GenLoop.const⟧))
  -- Level 1 -> Level 2
  have hpc2 : PathConnectedSpace (Real (Km 2)) :=
    pathConnected_of_surj_contr (hContr 1) (realMap (coboundary 1)) (coboundary_real_surjective 1)
  have hpi2_1 : Subsingleton (HomotopyGroup.Pi 1 (Real (Km 2)) (baseKm 2)) := by
    obtain ⟨eF, _⟩ := fiberHomeo 1 hEmb hPre
    have hFpc : PathConnectedSpace (CobFiber 1) :=
      pathConnected_of_homeo eF hpc1
    exact null_of_fibration_contr (hContr 1) (realMap (coboundary 1)) (coboundary_baseEm 1) 0
      (hLift (Em 1) (Km 2) (coboundary 1) (coboundary_simplexWiseTrivial 1) 0)
      (pi_zero_null_of_pathConnected hFpc)
  have hpi2_ge3 : ∀ n : ℕ, 3 ≤ n → Subsingleton (HomotopyGroup.Pi n (Real (Km 2)) (baseKm 2)) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨eF, heF⟩ := fiberHomeo 1 hEmb hPre
    have hFsub : Subsingleton (HomotopyGroup.Pi (k + 2) (CobFiber 1) ⟨baseEm 1, coboundary_baseEm 1⟩) :=
      subsingleton_pi_of_homeo eF heF (k + 2) (hpi1_ge2 (k + 2) (by omega))
    exact null_of_fibration_contr (hContr 1) (realMap (coboundary 1)) (coboundary_baseEm 1) (k + 2)
      (hLift (Em 1) (Km 2) (coboundary 1) (coboundary_simplexWiseTrivial 1) (k + 2))
      (fun w => Quotient.exact (@Subsingleton.elim _ hFsub ⟦w⟧ ⟦GenLoop.const⟧))
  -- Level 2 -> Level 3
  have hpi3_1 : Subsingleton (HomotopyGroup.Pi 1 (Real (Km 3)) (baseKm 3)) := by
    obtain ⟨eF, _⟩ := fiberHomeo 2 hEmb hPre
    have hFpc : PathConnectedSpace (CobFiber 2) :=
      pathConnected_of_homeo eF hpc2
    exact null_of_fibration_contr (hContr 2) (realMap (coboundary 2)) (coboundary_baseEm 2) 0
      (hLift (Em 2) (Km 3) (coboundary 2) (coboundary_simplexWiseTrivial 2) 0)
      (pi_zero_null_of_pathConnected hFpc)
  have hpi3_2 : Subsingleton (HomotopyGroup.Pi 2 (Real (Km 3)) (baseKm 3)) := by
    obtain ⟨eF, heF⟩ := fiberHomeo 2 hEmb hPre
    have hFsub : Subsingleton (HomotopyGroup.Pi 1 (CobFiber 2) ⟨baseEm 2, coboundary_baseEm 2⟩) :=
      subsingleton_pi_of_homeo eF heF 1 hpi2_1
    exact null_of_fibration_contr (hContr 2) (realMap (coboundary 2)) (coboundary_baseEm 2) 1
      (hLift (Em 2) (Km 3) (coboundary 2) (coboundary_simplexWiseTrivial 2) 1)
      (fun w => Quotient.exact (@Subsingleton.elim _ hFsub ⟦w⟧ ⟦GenLoop.const⟧))
  have hpi3_ge4 : ∀ n : ℕ, 4 ≤ n → Subsingleton (HomotopyGroup.Pi n (Real (Km 3)) (baseKm 3)) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨eF, heF⟩ := fiberHomeo 2 hEmb hPre
    have hFsub : Subsingleton (HomotopyGroup.Pi (k + 3) (CobFiber 2) ⟨baseEm 2, coboundary_baseEm 2⟩) :=
      subsingleton_pi_of_homeo eF heF (k + 3) (hpi2_ge3 (k + 3) (by omega))
    exact null_of_fibration_contr (hContr 2) (realMap (coboundary 2)) (coboundary_baseEm 2) (k + 3)
      (hLift (Em 2) (Km 3) (coboundary 2) (coboundary_simplexWiseTrivial 2) (k + 3))
      (fun w => Quotient.exact (@Subsingleton.elim _ hFsub ⟦w⟧ ⟦GenLoop.const⟧))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact subsingleton_pi_of_homeo (realHomeoToTop (Km 3)) (realHomeoToTop_mk_zero (Km 3) _) 1 hpi3_1
  · exact subsingleton_pi_of_homeo (realHomeoToTop (Km 3)) (realHomeoToTop_mk_zero (Km 3) _) 2 hpi3_2
  · intro n hn
    exact subsingleton_pi_of_homeo (realHomeoToTop (Km 3)) (realHomeoToTop_mk_zero (Km 3) _) n (hpi3_ge4 n hn)



end

end Tower

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  haveI : T2Space (OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.Real (SSet.stdSimplex.obj (SimplexCategory.mk 1))) :=
    (OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.realDeltaHomeo 1).isEmbedding.t2Space
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1
  exact OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.main_from_helpers
    (fun S A => OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.realMap_subcomplex_isClosedEmbedding A)
    (fun M B q A z hz => (OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.realMap_preimage_iff q A z).mp hz)
    (fun Y => OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.realProdHomeo (SSet.stdSimplex.obj (SimplexCategory.mk 1)) Y)
    (fun Y z => OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.realProdHomeo_apply (SSet.stdSimplex.obj (SimplexCategory.mk 1)) Y z)
    (OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.realDeltaHomeo 1)
    (fun _ => rfl)
    OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.simplexWiseTrivial_cubeLift
