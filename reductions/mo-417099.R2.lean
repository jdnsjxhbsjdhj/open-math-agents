import OMAStatements.S_mo_417099
import Mathlib

-- Credit: @erubboli
namespace OMA.R_mo_417099_R2

open OMA.S_mo_417099 Set Metric Filter Topology

/-- A discrete trapping criterion. The test on W only uses the two
endpoints of collision-free trajectories defined for one unit of time. -/
def H1 : Prop := ∃ q v : ℝ → Fin 3 → E, IsSolOn univ q v ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t, q (t+T) = q t ∧ v (t+T) = v t) ∧
    ∀ η : ℝ, 0 < η → ∃ (W : Set ((Fin 3 → E) × (Fin 3 → E))) (δ : ℝ), 0 < δ ∧
      (∀ z : (Fin 3 → E) × (Fin 3 → E), (∑ i, z.1 i) = ∑ i, q 0 i →
        (∑ i, z.2 i) = ∑ i, v 0 i → dist z (q 0, v 0) < δ → z ∈ W) ∧
      (∀ x y : ℝ → Fin 3 → E, IsSolOn (Icc 0 1) x y →
        (x 0, y 0) ∈ W → (x 1, y 1) ∈ W) ∧
      ∀ z ∈ W, ∃ R : E ≃ₗᵢ[ℝ] E, ∃ s : ℝ,
        dist ((fun i => R (z.1 i)), (fun i => R (z.2 i))) (q s, v s) < η

/-- Uniform local regularity along any collision-free periodic solution. -/
def H2 : Prop := ∀ q v : ℝ → Fin 3 → E, IsSolOn univ q v →
    (∃ T : ℝ, 0 < T ∧ ∀ t, q (t+T) = q t ∧ v (t+T) = v t) →
    ∃ (K : NNReal) (r : ℝ), 0 < r ∧ ∀ t : ℝ, LipschitzOnWith K
      (fun z : (Fin 3 → E) × (Fin 3 → E) => (z.2, acc z.1)) (ball (q t, v t) r)

lemma uniform_balls {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (S : Set V) (hc : IsCompact S) (smooth : ∀ x ∈ S, ContDiffAt ℝ 1 F x) :
    ∃ (K : NNReal) (r : ℝ), 0 < r ∧ ∀ x ∈ S, LipschitzOnWith K F (ball x r) := by
  apply hc.induction_on (p := fun A => ∃ (K : NNReal) (r : ℝ), 0 < r ∧
    ∀ x ∈ A, LipschitzOnWith K F (ball x r))
  · exact ⟨0,1,one_pos, by simp⟩
  · rintro s t sub ⟨K,r,hr,h⟩
    exact ⟨K,r,hr, fun x hx => h x (sub hx)⟩
  · rintro s t ⟨K,r,hr,h⟩ ⟨L,a,ha,g⟩
    refine ⟨max K L, min r a, lt_min hr ha, fun x hx => ?_⟩
    rcases hx with hx|hx
    · exact ((h x hx).mono (ball_subset_ball (min_le_left _ _))).weaken (le_max_left _ _)
    · exact ((g x hx).mono (ball_subset_ball (min_le_right _ _))).weaken (le_max_right _ _)
  · intro x hx
    obtain ⟨K,U,hu,h⟩ := (smooth x hx).exists_lipschitzOnWith
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨ball x (r/2), nhdsWithin_le_nhds (ball_mem_nhds x (by positivity)), K,
      r/2, by positivity, fun y hy => h.mono ?_⟩
    exact (ball_subset_ball' (by linarith [mem_ball.mp hy] : r/2 + dist y x ≤ r)).trans sub

lemma trajectory {S : Set ℝ} {q v : ℝ → Fin 3 → E} (h : IsSolOn S q v) (t : ℝ) (ht : t ∈ S) :
    HasDerivWithinAt (fun u => (q u, v u)) (v t, acc (q t)) S t := by
  have a : HasDerivWithinAt q (v t) S t := hasDerivWithinAt_pi.mpr fun i => ((h t ht).2 i).1
  have b : HasDerivWithinAt v (acc (q t)) S t := hasDerivWithinAt_pi.mpr fun i => ((h t ht).2 i).2
  exact a.prodMk b

lemma regular : H2 := by
  rintro q v h ⟨T, hT, per⟩
  let X := fun t => (q t, v t)
  have periodic : Function.Periodic X T := fun t => Prod.ext (per t).1 (per t).2
  have cont : Continuous X := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivWithinAt_univ.mp (trajectory h t (mem_univ _))).continuousAt
  let F := fun z : (Fin 3 → E) × (Fin 3 → E) => (z.2, acc z.1)
  have smooth : ∀ z ∈ range X, ContDiffAt ℝ 1 F z := by
    rintro _ ⟨t,rfl⟩
    apply ContDiffAt.prodMk (by fun_prop : ContDiffAt ℝ 1 Prod.snd (X t))
    apply contDiffAt_pi.mpr
    intro i
    unfold acc
    apply ContDiffAt.sum
    intro j hj
    let g := fun z : (Fin 3 → E) × (Fin 3 → E) => z.1 j - z.1 i
    have nz : g (X t) ≠ 0 := sub_ne_zero.mpr ((h t (mem_univ _)).1 j i (Finset.mem_erase.mp hj).1)
    have cg : ContDiffAt ℝ 1 g (X t) := by unfold g; fun_prop
    exact (((cg.norm ℝ nz).pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))).smul cg
  obtain ⟨K,r,hr,lip⟩ := uniform_balls F _ (periodic.compact_of_continuous hT.ne' cont) smooth
  exact ⟨K,r,hr, fun t => lip _ (mem_range_self t)⟩

lemma acc_rot (R : E ≃ₗᵢ[ℝ] E) (x : Fin 3 → E) (i : Fin 3) :
    R (acc x i) = acc (fun j => R (x j)) i := by
  unfold acc
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ← map_sub, R.norm_map]

lemma rotate {q v : ℝ → Fin 3 → E} (h : IsSolOn (Ici 0) q v) (R : E ≃ₗᵢ[ℝ] E) :
    IsSolOn (Ici 0) (fun t i => R (q t i)) (fun t i => R (v t i)) := by
  intro t ht
  refine ⟨fun i j hij => R.injective.ne ((h t ht).1 i j hij), fun i => ?_⟩
  obtain ⟨a,b⟩ := (h t ht).2 i
  constructor
  · exact R.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t a
  · rw [← acc_rot]
    exact R.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt t b

lemma shift {q v : ℝ → Fin 3 → E} {S : Set ℝ} (h : IsSolOn S q v)
    (a : ℝ) (maps : MapsTo (fun t => a+t) (Ici 0) S) :
    IsSolOn (Ici 0) (fun t => q (a+t)) (fun t => v (a+t)) := by
  intro t ht
  obtain ⟨sep,hder⟩ := h (a+t) (maps ht)
  have d : HasDerivWithinAt (fun x : ℝ => a+x) 1 (Ici 0) t :=
    ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
  refine ⟨sep, fun i => ?_⟩
  simpa only [Function.comp_def, one_smul] using
    And.intro ((hder i).1.scomp t d maps) ((hder i).2.scomp t d maps)

/-- Compare only up to the first possible exit. In particular no bound on
the acceleration of the perturbed trajectory outside the tube is needed. -/
lemma one_unit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (f g : ℝ → V) (K : NNReal) (r ε : ℝ)
    (lip : ∀ t, LipschitzOnWith K F (ball (g t) r)) (hr : 0 < r)
    (df : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (F (f t)) (Ici 0) t)
    (dg : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (F (g t)) (Ici 0) t)
    (start : dist (f 0) (g 0) < min r ε / Real.exp K) :
    ∀ t ∈ Icc (0 : ℝ) 1, dist (f t) (g t) < ε := by
  have cf : ContinuousOn f (Icc 0 1) := fun t ht =>
    (df t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have cg : ContinuousOn g (Icc 0 1) := fun t ht =>
    (dg t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  let bad := {t : ℝ | t ∈ Icc 0 1 ∧ min r ε ≤ dist (f t) (g t)}
  have closed : IsClosed bad := isClosed_Icc.isClosed_le continuousOn_const (fun t ht => (cf t ht).dist (cg t ht))
  have compact : IsCompact bad := isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
  intro t ht
  by_contra! far
  obtain ⟨b, hb, first⟩ := compact.exists_isLeast ⟨t, ht, (min_le_right r ε).trans far⟩
  have hb' : b ∈ Icc 0 1 := hb.1
  have inside (u : ℝ) (hu : u ∈ Ico 0 b) : f u ∈ ball (g u) r := by
    apply mem_ball.mpr
    by_contra! outside
    exact hu.2.not_ge (first (show u ∈ bad from
      ⟨⟨hu.1, hu.2.le.trans hb'.2⟩, (min_le_left _ _).trans outside⟩))
  have est := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F)
    (s := fun u => ball (g u) r) (K := K) (a := 0) (b := b)
    (fun u _ => lip u) (cf.mono (Icc_subset_Icc_right hb'.2))
    (fun u hu => (df u hu.1).mono (Ici_subset_Ici.mpr hu.1)) inside
    (cg.mono (Icc_subset_Icc_right hb'.2))
    (fun u hu => (dg u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ => mem_ball_self hr) le_rfl b (right_mem_Icc.mpr hb'.1)
  have small := (lt_div_iff₀ (Real.exp_pos _)).mp start
  have cmp : Real.exp ((K:ℝ) * (b-0)) ≤ Real.exp K := by
    rw [sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right K.coe_nonneg hb'.2)
  exact (not_lt_of_ge hb.2) (lt_of_le_of_lt
    (est.trans (mul_le_mul_of_nonneg_left cmp dist_nonneg)) small)

lemma from_time {q v : ℝ → Fin 3 → E} (h : IsSolOn (Ici 0) q v) (k : ℕ) :
    IsSolOn (Ici 0) (fun t => q (k+t)) (fun t => v (k+t)) :=
  shift h k (fun t ht => add_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ t from ht))

lemma segment {q v : ℝ → Fin 3 → E} (h : IsSolOn (Ici 0) q v) : IsSolOn (Icc 0 1) q v := by
  intro t ht
  refine ⟨(h t ht.1).1, fun i => ?_⟩
  obtain ⟨a,b⟩ := (h t ht.1).2 i
  exact ⟨a.mono Icc_subset_Ici_self, b.mono Icc_subset_Ici_self⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_417099.main := by
  rintro ⟨q,v,h,period,traps⟩ reg
  obtain ⟨K,r,hr,lip⟩ := reg q v h period
  refine ⟨q,v,h,period, fun ε he => ?_⟩
  obtain ⟨W,δ,hδ,entry,step,close⟩ := traps (min r ε / Real.exp K) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x y sol hq hv start t ht
  have sample (k : ℕ) : (x k, y k) ∈ W := by
    induction k with
    | zero => simpa using entry (x 0, y 0) hq hv start
    | succ k ih =>
      simpa using step _ _ (segment (from_time sol k)) (by simpa using ih)
  let k := ⌊t⌋₊
  obtain ⟨R,s,hs⟩ := close _ (sample k)
  have ref := shift h s (fun _ _ => mem_univ _)
  have pert := rotate (from_time sol k) R
  let f := fun a : ℝ => ((fun i => R (x (k+a) i)), (fun i => R (y (k+a) i)))
  let g := fun a : ℝ => (q (s+a), v (s+a))
  have start' : dist (f 0) (g 0) < min r ε / Real.exp K := by simpa [f,g] using hs
  have ht' : t - k ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht), by unfold k; linarith [Nat.lt_floor_add_one t]⟩
  have est := one_unit (fun z : (Fin 3 → E) × (Fin 3 → E) => (z.2, acc z.1))
    f g K r ε (fun a => lip (s+a)) hr (trajectory pert) (trajectory ref) start' _ ht'
  refine ⟨R,s+(t-k),?_⟩
  simpa only [f,g,add_sub_cancel] using est

end OMA.R_mo_417099_R2
