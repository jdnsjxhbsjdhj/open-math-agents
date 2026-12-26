import OMAStatements.S_mo_344078
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
-- Credit: @NotAnonymous33
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open OMA.S_mo_344078 Set in
theorem OMA.solution : type_of% @OMA.S_mo_344078.main := by
  intro X V E _ _ _ _ _ _ _ _ _ A R hcont sep m p reach
  -- the parallel tensors form a subspace
  let P : Submodule ℝ E := ⟨⟨⟨parallel A R, fun hf hg u v h => by
    simpa [valAt] using congrArg₂ (· + ·) (hf u v h) (hg u v h)⟩, fun u v _ => by
    simp [valAt]⟩, fun c _ hg u v h => by simpa [valAt] using congrArg (c * ·) (hg u v h)⟩
  -- it is finite dimensional: a parallel tensor is determined by its values at the points p i
  have : FiniteDimensional ℝ P := .of_injective (V₂ := Fin m → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (LinearMap.pi fun i => A (p i) ∘ₗ P.subtype)
    fun f g h => Subtype.ext <| sep _ _ fun w => by
      obtain ⟨i, v, hv⟩ := reach w
      rw [f.2 w _ hv, g.2 w _ hv]
      exact congr($h i v v)
  -- boxes of parallel tensors are compact: the diagonal values give a closed embedding of P
  have box (l r : X × V → ℝ) :
      IsCompact {g | parallel A R g ∧ ∀ w, valAt A w g ∈ Icc (l w) (r w)} := by
    convert ((LinearMap.isClosedEmbedding_of_injective
      (f := LinearMap.pi fun w => ((A w.1).flip w.2).flip w.2 ∘ₗ P.subtype)
      (LinearMap.ker_eq_bot.mpr fun f g h => Subtype.ext (sep _ _ (congrFun h)))).isCompact_preimage
      (isCompact_pi_infinite fun w => isCompact_Icc (a := l w) (b := r w))).image
      continuous_subtype_val using 1
    ext g
    exact ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, fun ⟨f, h, e⟩ => e ▸ ⟨f.2, h⟩⟩
  refine ⟨fun S hS => ⟨fun hs => ⟨hs.isClosed, fun w =>
    hs.exists_bound_of_continuousOn (hcont w).continuousOn⟩, fun ⟨hcl, hb⟩ => ?_⟩,
    fun h a b hh hp ha _ => ⟨box _ _, fun g hg x v hv =>
    (mul_pos ha (hp x v hv)).trans_le (hg.2 (x, v)).1, fun c hc =>
    ⟨P.smul_mem c hh, fun ⟨x, v⟩ => ?_⟩⟩, fun S w hl hs => ?_⟩
  · choose C hC using hb
    exact (box _ C).of_isClosed_subset hcl fun g hg => ⟨hS g hg, fun w => abs_le.mp (hC w g hg)⟩
  · by_cases hv : v = 0 <;> simp [valAt, hv]
    constructor <;> nlinarith [hc.1, hc.2, hp x v hv]
  · obtain ⟨C, hC⟩ := hs.bddAbove_image (hcont w).continuousOn
    obtain ⟨g, hg, h⟩ := hl (|C| + 1) (by positivity)
    linarith [hC ⟨g, hg, rfl⟩, le_abs_self C]
