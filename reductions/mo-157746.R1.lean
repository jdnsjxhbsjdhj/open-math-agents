import OMAStatements.S_mo_157746
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of MO 157746 to weak-limit stability, periodic compactness, and generic non-persistence

We reduce generic closedness of the union of `kT`-periodic 2D Navier-Stokes trajectories to three
independent analytical statements about periodic weak solutions on the square torus `[0, L]^2`:

- `H1`: Sequential closedness of `IsSolution` in `State L × Trajectory L` (weak-limit stability in
  the `L²` and compact-open topologies).
- `H2`: Precompactness in `C(ℝ≥0, L²)` of sequences of `P_j`-periodic solutions with convergent
  forcing `f_j → f₀` and positive convergent period `P_j → P₀`.
- `H3`: Density of the complement of the set of forcing-period pairs `(f, P)` admitting a
  `P`-periodic solution with oscillation at least `1 / (n + 1)` over `[0, P]`.

Given `H1` and `H2`, each oscillation-bounded periodic set is closed in
`Solenoidal L × {P : ℝ≥0 // 0 < P}`. Together with `H3`, its complement is open and dense.
Pulling back along `(f, T) ↦ (f, k * T)` for `k > 0` and taking the countable intersection over
`(k, n)` yields a residual set of `(f, T)` on which every `kT`-periodic solution is constant; the
set of constant solutions is always closed in the solution space.
-/

namespace OMA.R_mo_157746_R1

open OMA.S_mo_157746 Filter Topology MeasureTheory
open scoped NNReal

private lemma periodic_add_mul {L : ℝ} {u : Trajectory L} {P : ℝ≥0}
    (hu : ∀ t : ℝ≥0, u (t + P) = u t) (t : ℝ≥0) :
    ∀ q : ℕ, u (t + (q : ℝ≥0) * P) = u t
  | 0 => by simp
  | q + 1 => by
    have hstep : t + ((q + 1 : ℕ) : ℝ≥0) * P = (t + (q : ℝ≥0) * P) + P := by
      push_cast
      ring
    rw [hstep, hu, periodic_add_mul hu t q]

private lemma periodic_reduce_le {L : ℝ} {u : Trajectory L} {P : ℝ≥0}
    (hu : ∀ t : ℝ≥0, u (t + P) = u t) (hP : 0 < P) (t₀ : ℝ≥0) :
    ∃ t₁ : ℝ≥0, t₁ ≤ P ∧ u t₁ = u t₀ := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := NNReal.coe_pos.mpr hP
  set q : ℕ := Nat.floor ((t₀ : ℝ) / (P : ℝ))
  have hq_le : (q : ℝ) ≤ (t₀ : ℝ) / (P : ℝ) :=
    Nat.floor_le (div_nonneg t₀.coe_nonneg hP_pos.le)
  have hq_lt : (t₀ : ℝ) / (P : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul_le : (q : ℝ≥0) * P ≤ t₀ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (le_div_iff₀ hP_pos).mp hq_le
  refine ⟨t₀ - (q : ℝ≥0) * P, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_sub hmul_le]
    push_cast
    have hlt : (t₀ : ℝ) < ((q : ℝ) + 1) * (P : ℝ) := (div_lt_iff₀ hP_pos).mp hq_lt
    linarith
  · have hadd : (t₀ - (q : ℝ≥0) * P) + (q : ℝ≥0) * P = t₀ := tsub_add_cancel_of_le hmul_le
    rw [← periodic_add_mul hu (t₀ - (q : ℝ≥0) * P) q, hadd]

private lemma isClosed_constant_solutions {L ν : ℝ} (f : State L) :
    IsClosed {u : {v : Trajectory L // IsSolution ν f v} | ∀ t : ℝ≥0, u.1 t = u.1 0} := by
  have heq : {u : {v : Trajectory L // IsSolution ν f v} | ∀ t : ℝ≥0, u.1 t = u.1 0} =
      ⋂ t : ℝ≥0, {u : {v : Trajectory L // IsSolution ν f v} | u.1 t = u.1 0} := by
    ext u
    simp
  rw [heq]
  refine isClosed_iInter fun t => isClosed_eq ?_ ?_
  · exact (continuous_eval_const t).comp continuous_subtype_val
  · exact (continuous_eval_const 0).comp continuous_subtype_val

/-- Weak-limit stability of 2D Navier-Stokes weak solutions: if `f_j → f₀` in `L²` and `u_j → u₀`
in the compact-open topology on `C(ℝ≥0, L²)`, then `IsSolution ν f₀ u₀`. -/
def H1 : Prop :=
  ∀ (L ν : ℝ), 0 < L → 0 < ν →
    ∀ (f : ℕ → State L) (f₀ : State L) (u : ℕ → Trajectory L) (u₀ : Trajectory L),
      Tendsto f atTop (𝓝 f₀) →
      Tendsto u atTop (𝓝 u₀) →
      (∀ j, IsSolution ν (f j) (u j)) →
      IsSolution ν f₀ u₀

/-- Parabolic precompactness of periodic 2D Navier-Stokes solutions: any sequence of `P_j`-periodic
solutions with convergent forcing `f_j → f₀` and convergent positive period `P_j → P₀` admits a
convergent subsequence in `C(ℝ≥0, L²)`. -/
def H2 : Prop :=
  ∀ (L ν : ℝ), 0 < L → 0 < ν →
    ∀ (f : ℕ → Solenoidal L) (f₀ : Solenoidal L)
      (P : ℕ → {P : ℝ≥0 // 0 < P}) (P₀ : {P : ℝ≥0 // 0 < P})
      (u : ℕ → Trajectory L),
      Tendsto f atTop (𝓝 f₀) →
      Tendsto P atTop (𝓝 P₀) →
      (∀ j, IsSolution ν (f j).1 (u j)) →
      (∀ j t, u j (t + (P j).1) = u j t) →
      ∃ (φ : ℕ → ℕ) (u₀ : Trajectory L), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀)

/-- Generic non-persistence of fixed-period non-constant orbits: for every `n`, the set of
forcing-period pairs `(f, P)` with no `P`-periodic solution of oscillation at least `1 / (n + 1)`
over `[0, P]` is dense in `Solenoidal L × {P : ℝ≥0 // 0 < P}`. -/
def H3 : Prop :=
  ∀ (L ν : ℝ), 0 < L → 0 < ν →
    ∀ n : ℕ, Dense {p : Solenoidal L × {P : ℝ≥0 // 0 < P} |
      ∃ u : Trajectory L, IsSolution ν p.1.1 u ∧
        (∀ t : ℝ≥0, u (t + p.2.1) = u t) ∧
        ∃ t : ℝ≥0, t ≤ p.2.1 ∧ (1 : ℝ) / ((n : ℝ) + 1) ≤ dist (u t) (u 0)}ᶜ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_157746.main := by
  intro h1 h2 h3 L ν hL hν
  let S : ℕ → Set (Solenoidal L × {P : ℝ≥0 // 0 < P}) := fun n =>
    {p | ∃ u : Trajectory L, IsSolution ν p.1.1 u ∧
      (∀ t : ℝ≥0, u (t + p.2.1) = u t) ∧
      ∃ t : ℝ≥0, t ≤ p.2.1 ∧ (1 : ℝ) / ((n : ℝ) + 1) ≤ dist (u t) (u 0)}
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := by
    intro n
    refine IsSeqClosed.isClosed ?_
    intro p p₀ hp htend
    have hf_tend : Tendsto (fun j => (p j).1) atTop (𝓝 p₀.1) :=
      continuous_fst.continuousAt.tendsto.comp htend
    have hP_tend : Tendsto (fun j => (p j).2) atTop (𝓝 p₀.2) :=
      continuous_snd.continuousAt.tendsto.comp htend
    choose u hu_sol hu_per ht_ex using hp
    choose t ht_le ht_dist using ht_ex
    obtain ⟨φ, u₀, hφ_mono, hu_tend⟩ :=
      h2 L ν hL hν (fun j => (p j).1) p₀.1 (fun j => (p j).2) p₀.2 u hf_tend hP_tend hu_sol hu_per
    have hfφ_tend : Tendsto (fun j => ((p (φ j)).1).1) atTop (𝓝 p₀.1.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp (hf_tend.comp hφ_mono.tendsto_atTop)
    have hPφ_tend : Tendsto (fun j => ((p (φ j)).2).1) atTop (𝓝 p₀.2.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp (hP_tend.comp hφ_mono.tendsto_atTop)
    have hu₀_sol : IsSolution ν p₀.1.1 u₀ :=
      h1 L ν hL hν (fun j => ((p (φ j)).1).1) p₀.1.1 (u ∘ φ) u₀ hfφ_tend hu_tend
        (fun j => hu_sol (φ j))
    have hu₀_per : ∀ s : ℝ≥0, u₀ (s + p₀.2.1) = u₀ s := by
      intro s
      have hpair1 : Tendsto (fun j => (u (φ j), s + ((p (φ j)).2).1)) atTop (𝓝 (u₀, s + p₀.2.1)) :=
        hu_tend.prodMk_nhds (tendsto_const_nhds.add hPφ_tend)
      have h1_lim : Tendsto (fun j => (u (φ j)) (s + ((p (φ j)).2).1)) atTop (𝓝 (u₀ (s + p₀.2.1))) :=
        continuous_eval.continuousAt.tendsto.comp hpair1
      have h2_lim : Tendsto (fun j => (u (φ j)) s) atTop (𝓝 (u₀ s)) :=
        (continuous_eval_const s).continuousAt.tendsto.comp hu_tend
      have h2_lim' : Tendsto (fun j => (u (φ j)) (s + ((p (φ j)).2).1)) atTop (𝓝 (u₀ s)) := by
        simpa only [hu_per] using h2_lim
      exact tendsto_nhds_unique h1_lim h2_lim'
    have hP_ev : ∀ᶠ j in atTop, ((p (φ j)).2).1 ≤ p₀.2.1 + 1 := by
      have hlt : p₀.2.1 < p₀.2.1 + 1 := lt_add_one p₀.2.1
      exact (hPφ_tend.eventually (gt_mem_nhds hlt)).mono fun j hj => hj.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp hP_ev
    have ht_mem : ∀ j : ℕ, t (φ (j + N)) ∈ Set.Icc (0 : ℝ≥0) (p₀.2.1 + 1) := fun j =>
      ⟨zero_le, (ht_le (φ (j + N))).trans (hN (j + N) (Nat.le_add_left N j))⟩
    obtain ⟨t₀, _, ψ, hψ_mono, htψ_tend⟩ := isCompact_Icc.tendsto_subseq ht_mem
    set σ : ℕ → ℕ := fun j => φ (ψ j + N)
    have hshift_mono : StrictMono (fun j => ψ j + N) := fun a b hab =>
      Nat.add_lt_add_right (hψ_mono hab) N
    have ht₀_le : t₀ ≤ p₀.2.1 :=
      le_of_tendsto_of_tendsto htψ_tend (hPφ_tend.comp hshift_mono.tendsto_atTop)
        (Eventually.of_forall fun j => ht_le (σ j))
    have huσ_tend : Tendsto (fun j => u (σ j)) atTop (𝓝 u₀) :=
      hu_tend.comp hshift_mono.tendsto_atTop
    have heval_t : Tendsto (fun j => (u (σ j)) (t (σ j))) atTop (𝓝 (u₀ t₀)) :=
      continuous_eval.continuousAt.tendsto.comp (huσ_tend.prodMk_nhds htψ_tend)
    have heval_0 : Tendsto (fun j => (u (σ j)) 0) atTop (𝓝 (u₀ 0)) :=
      (continuous_eval_const 0).continuousAt.tendsto.comp huσ_tend
    have hdist_tend : Tendsto (fun j => dist ((u (σ j)) (t (σ j))) ((u (σ j)) 0))
        atTop (𝓝 (dist (u₀ t₀) (u₀ 0))) :=
      heval_t.dist heval_0
    have hdist_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ dist (u₀ t₀) (u₀ 0) :=
      ge_of_tendsto hdist_tend (Eventually.of_forall fun j => ht_dist (σ j))
    exact ⟨u₀, hu₀_sol, hu₀_per, t₀, ht₀_le, hdist_ge⟩
  let scale : (k : ℕ) → 0 < k →
      (Solenoidal L × {T : ℝ≥0 // 0 < T}) ≃ₜ (Solenoidal L × {P : ℝ≥0 // 0 < P}) :=
    fun k hk =>
      { toFun := fun p => (p.1, ⟨(k : ℝ≥0) * p.2.1, mul_pos (Nat.cast_pos.mpr hk) p.2.2⟩)
        invFun := fun p => (p.1, ⟨p.2.1 / (k : ℝ≥0), div_pos p.2.2 (Nat.cast_pos.mpr hk)⟩)
        left_inv := fun p => by
          ext
          · rfl
          · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
            change ((k : ℝ) * (p.2.1 : ℝ)) / (k : ℝ) = (p.2.1 : ℝ)
            field_simp
        right_inv := fun p => by
          ext
          · rfl
          · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
            change (k : ℝ) * ((p.2.1 : ℝ) / (k : ℝ)) = (p.2.1 : ℝ)
            field_simp
        continuous_toFun := by
          refine Continuous.prodMk continuous_fst ?_
          exact Continuous.subtype_mk
            (continuous_const.mul (continuous_subtype_val.comp continuous_snd)) _
        continuous_invFun := by
          refine Continuous.prodMk continuous_fst ?_
          exact Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_snd).div_const _) _ }
  let G : Set (Solenoidal L × {T : ℝ≥0 // 0 < T}) :=
    ⋂ p : {k : ℕ // 0 < k} × ℕ, (scale p.1.1 p.1.2) ⁻¹' (S p.2)ᶜ
  have hG_res : G ∈ residual (Solenoidal L × {T : ℝ≥0 // 0 < T}) := by
    refine countable_iInter_mem.mpr fun ⟨⟨k, hk⟩, n⟩ => ?_
    have hopen : IsOpen (S n)ᶜ := (hS_closed n).isOpen_compl
    have hdense : Dense (S n)ᶜ := h3 L ν hL hν n
    let e := scale k hk
    have hopen' : IsOpen (e ⁻¹' (S n)ᶜ) := hopen.preimage e.continuous
    have hdense' : Dense (e ⁻¹' (S n)ᶜ) := by
      have himg : e ⁻¹' (S n)ᶜ = e.symm '' (S n)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro hx
          exact ⟨e x, hx, e.symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
      rw [himg]
      exact e.symm.surjective.denseRange.dense_image e.symm.continuous hdense
    exact residual_of_dense_open hopen' hdense'
  refine Filter.mem_of_superset hG_res ?_
  intro p hp
  have hset_eq :
      {u : {v : Trajectory L // IsSolution ν p.1.1 v} |
        ∃ k : ℕ, 0 < k ∧ ∀ t : ℝ≥0, u.1 (t + (k : ℝ≥0) * p.2.1) = u.1 t} =
      {u : {v : Trajectory L // IsSolution ν p.1.1 v} | ∀ t : ℝ≥0, u.1 t = u.1 0} := by
    ext u
    constructor
    · rintro ⟨k, hk, hper⟩ t₀
      by_contra hne
      have hP_pos : (0 : ℝ≥0) < (k : ℝ≥0) * p.2.1 := mul_pos (Nat.cast_pos.mpr hk) p.2.2
      obtain ⟨t₁, ht₁_le, ht₁_eq⟩ := periodic_reduce_le hper hP_pos t₀
      have hdist_pos : 0 < dist (u.1 t₁) (u.1 0) := by
        rw [ht₁_eq]
        exact dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdist_pos
      have hnotmem : scale k hk p ∉ S n := Set.mem_iInter.mp hp (⟨k, hk⟩, n)
      apply hnotmem
      exact ⟨u.1, u.2, hper, t₁, ht₁_le, hn.le⟩
    · intro hconst
      refine ⟨1, Nat.one_pos, fun t => ?_⟩
      rw [hconst (t + ((1 : ℕ) : ℝ≥0) * p.2.1), hconst t]
  change IsClosed _
  rw [hset_eq]
  exact isClosed_constant_solutions p.1.1

end OMA.R_mo_157746_R1
