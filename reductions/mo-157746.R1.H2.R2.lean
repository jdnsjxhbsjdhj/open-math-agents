import OMAReductions.R_mo_157746_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Compact-range Arzelà-Ascoli reduction of `mo-157746.R1.H2`

We reduce sequential precompactness in `C(ℝ≥0, State L)` of periodic 2D Navier-Stokes solutions
(`OMA.R_mo_157746_R1.H2`) to:

- `H1`: Uniform precompactness in `State L` of the trajectories `u_j(t)` (a single compact set `K`
  containing `u_j(t)` for all `j` and `t`, reflecting the uniform `H¹` periodic enstrophy bound and
  Rellich-Kondrachov compactness on `[0, L]^2`).
- `H2`: Weak-to-strong equicontinuity: any sequence of weak solutions `u_j` with convergent forcing
  `f_j → f₀` whose values remain inside a single compact subset `K ⊆ State L` is equicontinuous on
  `ℝ≥0` (proved directly from `IsSolution` and compact weak-to-strong topology coincidence on
  `K ∩ Solenoidal L`, with no time-derivative PDE estimate required).

In `main`, `H1` and `H2` combine via Mathlib's `ArzelaAscoli` theorem and first-countability of
`C(ℝ≥0, State L)` to extract a convergent subsequence in `Trajectory L`.
-/

namespace OMA.R_mo_157746_R1_H2_R2

open OMA.S_mo_157746 Filter Topology MeasureTheory
open scoped NNReal

private lemma firstCountable_trajectory (L : ℝ) : FirstCountableTopology (Trajectory L) := by
  let incl : ∀ k : ℕ, C(Set.Icc (0 : ℝ≥0) (k : ℝ≥0), ℝ≥0) :=
    fun _ => ⟨Subtype.val, continuous_subtype_val⟩
  let π : Trajectory L → ∀ k : ℕ, C(Set.Icc (0 : ℝ≥0) (k : ℝ≥0), State L) :=
    fun v k => v.comp (incl k)
  have hπ_cont : Continuous π :=
    continuous_pi fun k => ContinuousMap.continuous_precomp (incl k)
  have hπ_ind : Topology.IsInducing π := by
    rw [Topology.isInducing_iff_nhds]
    intro v
    refine le_antisymm hπ_cont.continuousAt.tendsto.le_comap ?_
    rw [← Filter.tendsto_id', ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨M, _, hM⟩ := hK.exists_isMaxOn hKne continuousOn_id
      let k : ℕ := Nat.ceil (M : ℝ)
      have hK_sub : K ⊆ Set.Icc (0 : ℝ≥0) (k : ℝ≥0) := fun x hx => by
        refine ⟨zero_le, ?_⟩
        have hxM : x ≤ M := hM hx
        rw [← NNReal.coe_le_coe]
        exact (NNReal.coe_le_coe.mpr hxM).trans (Nat.le_ceil (M : ℝ))
      have htend_k : Tendsto (fun w : Trajectory L => π w k) (comap π (𝓝 (π v))) (𝓝 (π v k)) :=
        (continuous_apply k).continuousAt.tendsto.comp (tendsto_comap (f := π))
      have hunif_k : TendstoUniformly
          (fun (w : Trajectory L) (x : Set.Icc (0 : ℝ≥0) (k : ℝ≥0)) => w x.1)
          (fun x => v x.1) (comap π (𝓝 (π v))) := by
        have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp htend_k
          Set.univ isCompact_univ
        rwa [tendstoUniformlyOn_univ] at h
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif_k ε hε] with w hw x hx
      exact hw ⟨x, hK_sub hx⟩
  exact hπ_ind.firstCountableTopology

/-- Uniform spatial precompactness in `State L` of sequences of periodic 2D Navier-Stokes solutions
with convergent forcing `f_j → f₀` and positive convergent period `P_j → P₀`. -/
def H1 : Prop :=
  ∀ (L ν : ℝ), 0 < L → 0 < ν →
    ∀ (f : ℕ → Solenoidal L) (f₀ : Solenoidal L)
      (P : ℕ → {P : ℝ≥0 // 0 < P}) (P₀ : {P : ℝ≥0 // 0 < P})
      (u : ℕ → Trajectory L),
      Tendsto f atTop (𝓝 f₀) →
      Tendsto P atTop (𝓝 P₀) →
      (∀ j, IsSolution ν (f j).1 (u j)) →
      (∀ j t, u j (t + (P j).1) = u j t) →
      ∃ K : Set (State L), IsCompact K ∧ ∀ j t, u j t ∈ K

/-- Weak-to-strong equicontinuity: any sequence of weak 2D Navier-Stokes solutions with convergent
forcing `f_j → f₀` whose trajectories remain in a single compact subset of `State L` is
equicontinuous on `ℝ≥0`. -/
def H2 : Prop :=
  ∀ (L ν : ℝ), 0 < L → 0 < ν →
    ∀ (f : ℕ → Solenoidal L) (f₀ : Solenoidal L) (u : ℕ → Trajectory L),
      Tendsto f atTop (𝓝 f₀) →
      (∀ j, IsSolution ν (f j).1 (u j)) →
      (∃ K : Set (State L), IsCompact K ∧ ∀ j t, u j t ∈ K) →
      Equicontinuous (fun j (t : ℝ≥0) => u j t)

theorem main : H1 → H2 → OMA.R_mo_157746_R1.H2 := by
  intro h1 h2 L ν hL hν f f₀ P P₀ u hf hP hsol hper
  obtain ⟨Q, hQ_comp, hQ_mem⟩ := h1 L ν hL hν f f₀ P P₀ u hf hP hsol hper
  have heq : Equicontinuous (fun j (t : ℝ≥0) => u j t) :=
    h2 L ν hL hν f f₀ u hf hsol ⟨Q, hQ_comp, hQ_mem⟩
  let F : Trajectory L → (ℝ≥0 → State L) := fun v => v
  have hclemb : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K} ∘ F) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    change IsClosed (Set.range (ContinuousMap.toUniformOnFunIsCompact :
      Trajectory L → UniformOnFun ℝ≥0 (State L) {K | IsCompact K}))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hcomp : IsCompact (closure (Set.range u)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := F) (𝔖 := {K : Set ℝ≥0 | IsCompact K}) (fun _ hK => hK) hclemb ?_ ?_
    · intro K _
      let g : Set.range u → ℕ := fun x => x.2.choose
      have hcomp_eq : F ∘ ((↑) : Set.range u → Trajectory L) = (fun j (t : ℝ≥0) => u j t) ∘ g := by
        funext x t
        change x.1 t = u x.2.choose t
        rw [x.2.choose_spec]
      rw [hcomp_eq]
      exact (heq.comp g).equicontinuousOn K
    · intro K _ t _
      refine ⟨Q, hQ_comp, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hQ_mem j t
  have : FirstCountableTopology (Trajectory L) := firstCountable_trajectory L
  obtain ⟨u₀, _, φ, hφ_mono, hu_tend⟩ :=
    hcomp.tendsto_subseq (fun j => subset_closure (Set.mem_range_self j))
  exact ⟨φ, u₀, hφ_mono, hu_tend⟩

end OMA.R_mo_157746_R1_H2_R2
