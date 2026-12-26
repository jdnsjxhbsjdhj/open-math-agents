import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R2
import Mathlib
-- Credit: @MonMothma1ABY

/-! Greg Martin's compactness argument for shrinking target squares.
   As in @faddat's finite-prefix proof (#181602), use one start point and angle per piece.
   Here each stage packs every piece. We take a single subsequence for all rigid motions
   and keep the underlying shapes fixed when analyzing their interiors. -/

/- Closedness of the nonoverlap condition for pairs of rigid motions -/

open Mathoverflow34145 Set Topology

namespace ShrinkingSquares

-- The inverse-motion argument of @faddat (#181602), with arbitrary source sets.
lemma motion_closed (A B : Set (ℝ × ℝ)) :
    IsClosed {z : ((ℝ × ℝ) × Real.Angle) × ((ℝ × ℝ) × Real.Angle) |
      interior (rigidMotion z.1.1 z.1.2 '' A) ∩ interior (rigidMotion z.2.1 z.2.2 '' B) = ∅} := by
  let P := (ℝ × ℝ) × Real.Angle
  let back (u : (ℝ × ℝ) × Real.Angle) (x : ℝ × ℝ) :=
    ((x.1 - u.1.1) * u.2.cos + (x.2 - u.1.2) * u.2.sin,
     (x.2 - u.1.2) * u.2.cos - (x.1 - u.1.1) * u.2.sin)
  have hc (x : ℝ × ℝ) : Continuous (fun u => back u x) := by
    have c : Continuous (fun u : (ℝ × ℝ) × Real.Angle => u.2.cos) :=
      Real.Angle.continuous_cos.comp continuous_snd
    have s : Continuous (fun u : (ℝ × ℝ) × Real.Angle => u.2.sin) :=
      Real.Angle.continuous_sin.comp continuous_snd
    unfold back
    fun_prop
  have inside (u : (ℝ × ℝ) × Real.Angle) (S : Set (ℝ × ℝ)) :
      interior (rigidMotion u.1 u.2 '' S) = back u ⁻¹' interior S := by
    have h := Real.Angle.cos_sq_add_sin_sq u.2
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := rigidMotion u.1 u.2
        invFun := back u
        left_inv := by
          intro x
          simp only [back, rigidMotion]
          ext
          · linear_combination x.1 * h
          · linear_combination x.2 * h
        right_inv := by
          intro x
          simp only [back, rigidMotion]
          ext
          · linear_combination (x.1 - u.1.1) * h
          · linear_combination (x.2 - u.1.2) * h
        continuous_toFun := by unfold rigidMotion; fun_prop
        continuous_invFun := by unfold back; fun_prop }
    exact (e.image_interior S).symm.trans (e.image_eq_preimage_symm _)
  rw [← isOpen_compl_iff]
  have he : {z : P × P | interior (rigidMotion z.1.1 z.1.2 '' A) ∩
      interior (rigidMotion z.2.1 z.2.2 '' B) = ∅}ᶜ =
      ⋃ x : ℝ × ℝ, ((fun z : P × P => back z.1 x) ⁻¹' interior A) ∩
        ((fun z : P × P => back z.2 x) ⁻¹' interior B) := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, inside, ← Set.nonempty_iff_ne_empty,
      mem_iUnion, mem_inter_iff, mem_preimage]
    rfl
  rw [he]
  exact isOpen_iUnion fun x =>
    (isOpen_interior.preimage ((hc x).comp continuous_fst)).inter
      (isOpen_interior.preimage ((hc x).comp continuous_snd))

end ShrinkingSquares

namespace ShrinkingSquares

open Mathoverflow34145 Set Filter Topology

abbrev Pose := (ℝ × ℝ) × Real.Angle

def shape (n : ℕ) : Set (ℝ × ℝ) :=
  scale (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2)) '' unitSquare

def pose (c : Configuration) (n : ℕ) : Pose :=
  ((c.rect n).start, (c.rect n).rotation)

noncomputable def placed (s : ℕ → Pose) : Configuration where
  rect n := ⟨1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 2), (s n).1, (s n).2⟩
  rect_width _ := rfl
  rect_height _ := rfl

lemma fixed_shape (c : Configuration) (n : ℕ) :
    (c.rect n).toSet = rigidMotion (pose c n).1 (pose c n).2 '' shape n := by
  unfold Rectangle.toSet
  rw [c.rect_width, c.rect_height]
  rfl

lemma moving_point (x : ℝ × ℝ) :
    Continuous (fun u : Pose => rigidMotion u.1 u.2 x) := by
  have hcos := Real.Angle.continuous_cos.comp (continuous_snd : Continuous (fun u : Pose => u.2))
  have hsin := Real.Angle.continuous_sin.comp (continuous_snd : Continuous (fun u : Pose => u.2))
  unfold rigidMotion
  exact ((continuous_fst.fst.add (continuous_const.mul hcos)).sub
    (continuous_const.mul hsin)).prodMk
    ((continuous_fst.snd.add (continuous_const.mul hsin)).add (continuous_const.mul hcos))

/-- All the angles and both coordinates converge along the same subsequence. -/
lemma extract_poses (c : ℕ → Configuration)
    (h : ∀ k n, ((c k).rect n).toSet ⊆
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 + 1 / ((k : ℝ) + 1) ∧
        0 ≤ p.2 ∧ p.2 ≤ 1 + 1 / ((k : ℝ) + 1)}) :
    ∃ (s : ℕ → Pose) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ n, Tendsto (fun j => pose (c (φ j)) n) atTop (𝓝 (s n)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let B : Set Pose := (Icc 0 2 ×ˢ Icc 0 2) ×ˢ univ
  have hK : IsCompact (Set.pi univ (fun _ : ℕ => B)) :=
    isCompact_univ_pi fun _ => (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hin : ∀ k, pose (c k) ∈ Set.pi univ (fun _ : ℕ => B) := by
    intro k n _
    have hp : ((c k).rect n).start ∈ ((c k).rect n).toSet := by
      refine ⟨(0, 0), ⟨(0, 0), by simp [unitSquare], by simp [scale]⟩, ?_⟩
      simp [rigidMotion]
    obtain ⟨hx, hx', hy, hy'⟩ := h k n hp
    have hb : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    change (((c k).rect n).start, ((c k).rect n).rotation) ∈ B
    exact ⟨⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩, mem_univ _⟩
  obtain ⟨s, _, φ, hφ, hs⟩ := hK.tendsto_subseq hin
  exact ⟨s, φ, hφ, tendsto_pi_nhds.mp hs⟩


theorem transfer : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2.H2 := by
  intro h
  choose c hc hpack using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨s, φ, hφ, hs⟩ := extract_poses c hc
  have hedge : Tendsto (fun j => 1 + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add (1 : ℝ)
  refine ⟨placed s, ?_, ?_⟩
  · -- Follow a fixed point of the unrotated shape along the subsequence.
    intro n
    rw [fixed_shape]
    rintro _ ⟨x, hx, rfl⟩
    let y := fun j => rigidMotion (pose (c (φ j)) n).1 (pose (c (φ j)) n).2 x
    have hlim : Tendsto y atTop (𝓝 (rigidMotion (s n).1 (s n).2 x)) :=
      ((moving_point x).tendsto _).comp (hs n)
    have hy (j : ℕ) : 0 ≤ (y j).1 ∧ (y j).1 ≤ 1 + 1 / ((φ j : ℝ) + 1) ∧
        0 ≤ (y j).2 ∧ (y j).2 ≤ 1 + 1 / ((φ j : ℝ) + 1) := by
      apply hc (φ j) n
      rw [fixed_shape]
      exact ⟨x, hx, rfl⟩
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ((continuous_fst.tendsto _).comp hlim) (fun j => (hy j).1),
      le_of_tendsto_of_tendsto' ((continuous_fst.tendsto _).comp hlim) hedge (fun j => (hy j).2.1),
      le_of_tendsto_of_tendsto' tendsto_const_nhds ((continuous_snd.tendsto _).comp hlim) (fun j => (hy j).2.2.1),
      le_of_tendsto_of_tendsto' ((continuous_snd.tendsto _).comp hlim) hedge (fun j => (hy j).2.2.2)⟩
  · -- Interior disjointness is closed for each pair of fixed shapes.
    intro m n hmn
    rw [fixed_shape, fixed_shape]
    apply (motion_closed (shape m) (shape n)).mem_of_tendsto
      ((hs m).prodMk_nhds (hs n))
    refine Eventually.of_forall fun j => ?_
    have hdis := hpack (φ j) hmn
    dsimp only at hdis
    rw [fixed_shape, fixed_shape] at hdis
    exact hdis

end ShrinkingSquares

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2.H2 :=
  ShrinkingSquares.transfer

