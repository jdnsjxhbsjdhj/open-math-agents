import OMAReductions.R_mo_379489_R1_H3_R1
import Mathlib

/-!
# Proof of mo-379489.R1.H3.R1.H2 (Spatial localization of 3D δ-tubes via 5 × 5 × 5 grid coloring)

Given a finite family `Ω ⊆ S²` of directions, centers `c : S² → ℝ³`, a measurable shading `V`,
and `δ ∈ (0, 1/2]`, we assign each `ω ∈ Ω` to the integer cell `m = ⌊c ω⌋ ∈ ℤ³` and color `m`
by `m mod 5 ∈ (ZMod 5)³` (`125` colors). By pigeonhole, one color class `Ω' ⊆ Ω` retains at
least `|Ω| / 125` directions. Since each `δ`-tube lies in `m + [-3/2, 5/2]³` (width `4 < 5`),
the boxes of distinct cells in the same color class are pairwise disjoint. Translating each cell
by `-m` produces centers `‖c' ω‖ ≤ √3 ≤ 2` and a union shading `V'` with `volume V' ≤ volume V`
preserving every tube's overlap volume.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1 OMA.R_mo_379489_R1_H3_R1 MeasureTheory Set Metric
open scoped ENNReal

namespace OMA.P_mo_379489_R1_H3_R1_H2

private noncomputable def cell (a : Space 3) : Fin 3 → ℤ :=
  fun i => ⌊a i⌋

private noncomputable def shiftVec (m : Fin 3 → ℤ) : Space 3 :=
  WithLp.toLp 2 (fun i : Fin 3 => (m i : ℝ))

private def color (m : Fin 3 → ℤ) : Fin 3 → ZMod 5 :=
  fun i => (m i : ZMod 5)

private def cellBox (m : Fin 3 → ℤ) : Set (Space 3) :=
  {x : Space 3 | ∀ i : Fin 3, (m i : ℝ) - 3 / 2 ≤ x i ∧ x i ≤ (m i : ℝ) + 5 / 2}

private lemma measurableSet_cellBox (m : Fin 3 → ℤ) : MeasurableSet (cellBox m) := by
  have heq : cellBox m =
      ⋂ i : Fin 3, (fun x : Space 3 => x i) ⁻¹' Icc ((m i : ℝ) - 3 / 2) ((m i : ℝ) + 5 / 2) := by
    ext x
    simp [cellBox, mem_Icc]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma tube_subset_cellBox {δ : ℝ} (hδ : δ ≤ 1 / 2) (ω : Direction 3) (a : Space 3) :
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (a + t • (ω : Space 3)) ≤ δ} ⊆
      cellBox (cell a) := by
  rintro x ⟨t, ⟨ht0, ht1⟩, hdist⟩ i
  have hcoord : |x i - (a i + t * (ω : Space 3) i)| ≤ δ := by
    have h1 : ‖(x - (a + t • (ω : Space 3))) i‖ ≤ ‖x - (a + t • (ω : Space 3))‖ :=
      PiLp.norm_apply_le _ i
    rw [← dist_eq_norm] at h1
    have h2 : (x - (a + t • (ω : Space 3))) i = x i - (a i + t * (ω : Space 3) i) := by
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h2, Real.norm_eq_abs] at h1
    exact h1.trans hdist
  have hωi : |(ω : Space 3) i| ≤ 1 := by
    have h1 : ‖(ω : Space 3) i‖ ≤ ‖(ω : Space 3)‖ := PiLp.norm_apply_le _ i
    have hnorm : ‖(ω : Space 3)‖ = 1 := by simpa using ω.2
    rw [hnorm, Real.norm_eq_abs] at h1
    exact h1
  have htω : |t * (ω : Space 3) i| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith
  have hfl1 : ((cell a i : ℤ) : ℝ) ≤ a i := Int.floor_le (a i)
  have hfl2 : a i < ((cell a i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (a i)
  have hcoord' := abs_le.mp hcoord
  have htω' := abs_le.mp htω
  constructor <;> linarith

private lemma cellBox_disjoint {m₁ m₂ : Fin 3 → ℤ} (hcol : color m₁ = color m₂) (hne : m₁ ≠ m₂) :
    Disjoint (cellBox m₁) (cellBox m₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i : Fin 3, m₁ i ≠ m₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hmod : (m₁ i : ZMod 5) = (m₂ i : ZMod 5) := congrFun hcol i
  have hdvd : (5 : ℤ) ∣ m₂ i - m₁ i := (ZMod.intCast_eq_intCast_iff_dvd_sub (m₁ i) (m₂ i) 5).mp hmod
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact hi (sub_eq_zero.mp hk).symm
  have hgap_int : (5 : ℤ) ≤ m₂ i - m₁ i ∨ (5 : ℤ) ≤ m₁ i - m₂ i := by
    omega
  have h1 := hx₁ i
  have h2 := hx₂ i
  rcases hgap_int with hge | hge
  · have hgeR : (5 : ℝ) ≤ (m₂ i : ℝ) - (m₁ i : ℝ) := by exact_mod_cast hge
    linarith
  · have hgeR : (5 : ℝ) ≤ (m₁ i : ℝ) - (m₂ i : ℝ) := by exact_mod_cast hge
    linarith

private lemma norm_sub_shiftVec_le_two (a : Space 3) :
    ‖a - shiftVec (cell a)‖ ≤ 2 := by
  have hsq : ‖a - shiftVec (cell a)‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 3, ‖(a - shiftVec (cell a)) i‖ ^ 2 ≤ 1 := by
      intro i
      have hsub : (a - shiftVec (cell a)) i = a i - (⌊a i⌋ : ℝ) := rfl
      rw [hsub, Real.norm_eq_abs, sq_abs]
      have h0 : 0 ≤ a i - (⌊a i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (a i))
      have h1 : a i - (⌊a i⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (a i)]
      nlinarith
    calc ∑ i : Fin 3, ‖(a - shiftVec (cell a)) i‖ ^ 2
        ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = 3 := by simp
      _ ≤ 4 := by norm_num
  nlinarith [norm_nonneg (a - shiftVec (cell a))]

end OMA.P_mo_379489_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1.H2 := by
  open OMA.P_mo_379489_R1_H3_R1_H2 in
  intro δ _hδpos hδhalf Ω c V hVmeas _hsep
  classical
  let fib : (Fin 3 → ZMod 5) → Finset (Direction 3) :=
    fun col => Ω.filter (fun ω => color (cell (c ω)) = col)
  have hsum_card : ∑ col : Fin 3 → ZMod 5, (fib col).card = Ω.card := by
    simpa [fib] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := Ω) (t := (Finset.univ : Finset (Fin 3 → ZMod 5)))
        (g := fun ω => color (cell (c ω))))
  have hcard_colors : Fintype.card (Fin 3 → ZMod 5) = 125 := by
    simp [Fintype.card_fun, ZMod.card]
  have hex_col : ∃ col : Fin 3 → ZMod 5, (Ω.card : ℝ) / 125 ≤ ((fib col).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ col : Fin 3 → ZMod 5, ((fib col).card : ℝ) <
        ∑ _col : Fin 3 → ZMod 5, ((Ω.card : ℝ) / 125) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun col _ => hnot col
    have hlhs : ∑ col : Fin 3 → ZMod 5, ((fib col).card : ℝ) = (Ω.card : ℝ) := by
      exact_mod_cast hsum_card
    have hrhs : ∑ _col : Fin 3 → ZMod 5, ((Ω.card : ℝ) / 125) = (Ω.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, hcard_colors, nsmul_eq_mul]
      ring
    linarith
  obtain ⟨col₀, hcol₀⟩ := hex_col
  let Ω' : Finset (Direction 3) := fib col₀
  let c' : Direction 3 → Space 3 := fun ω => c ω - shiftVec (cell (c ω))
  let M : Finset (Fin 3 → ℤ) := Ω'.image (fun ω => cell (c ω))
  let V' : Set (Space 3) :=
    ⋃ m ∈ M, (fun x : Space 3 => x + shiftVec m) ⁻¹' (V ∩ cellBox m)
  have hV'meas : MeasurableSet V' := by
    refine MeasurableSet.biUnion M.countable_toSet fun m _ => ?_
    exact (hVmeas.inter (measurableSet_cellBox m)).preimage (continuous_add_right _).measurable
  have hM_col : ∀ m ∈ M, color m = col₀ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨ω, hω, rfl⟩
    exact (Finset.mem_filter.mp hω).2
  have hdisj : Set.PairwiseDisjoint (M : Set (Fin 3 → ℤ)) (fun m => V ∩ cellBox m) := by
    intro m₁ hm₁ m₂ hm₂ hne
    have hbox := cellBox_disjoint ((hM_col m₁ hm₁).trans (hM_col m₂ hm₂).symm) hne
    exact hbox.mono inter_subset_right inter_subset_right
  have hV'vol : volume V' ≤ volume V := by
    calc volume V'
        ≤ ∑ m ∈ M, volume ((fun x : Space 3 => x + shiftVec m) ⁻¹' (V ∩ cellBox m)) :=
          measure_biUnion_finset_le M _
      _ = ∑ m ∈ M, volume (V ∩ cellBox m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          exact measure_preimage_add_right volume (shiftVec m) (V ∩ cellBox m)
      _ = volume (⋃ m ∈ M, (V ∩ cellBox m)) :=
          (measure_biUnion_finset hdisj (fun m _ => hVmeas.inter (measurableSet_cellBox m))).symm
      _ ≤ volume V := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  refine ⟨Ω', c', V', Finset.filter_subset _ _, hV'meas, hV'vol,
    fun ω _ => norm_sub_shiftVec_le_two (c ω), hcol₀, ?_⟩
  intro ω hω
  let m : Fin 3 → ℤ := cell (c ω)
  have hmM : m ∈ M := Finset.mem_image.mpr ⟨ω, hω, rfl⟩
  have hsub :
      (fun x : Space 3 => x + shiftVec m) ⁻¹'
        ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ∩ V) ⊆
      {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c' ω + t • (ω : Space 3)) ≤ δ} ∩ V' := by
    rintro x ⟨hxtube, hxV⟩
    refine ⟨?_, ?_⟩
    · rcases hxtube with ⟨t, ht, hdist⟩
      refine ⟨t, ht, ?_⟩
      have heq : x - (c' ω + t • (ω : Space 3)) = (x + shiftVec m) - (c ω + t • (ω : Space 3)) := by
        dsimp [c', m]
        abel
      rw [dist_eq_norm, heq, ← dist_eq_norm]
      exact hdist
    · refine mem_iUnion₂.mpr ⟨m, hmM, ?_⟩
      exact ⟨hxV, tube_subset_cellBox hδhalf ω (c ω) hxtube⟩
  calc volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ∩ V)
      = volume ((fun x : Space 3 => x + shiftVec m) ⁻¹'
          ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ∩ V)) :=
        (measure_preimage_add_right volume (shiftVec m) _).symm
    _ ≤ volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c' ω + t • (ω : Space 3)) ≤ δ} ∩ V') :=
        measure_mono hsub
