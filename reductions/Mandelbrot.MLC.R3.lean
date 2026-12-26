import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Regular

/-!
# Finite orbit chains for the quadratic Mandelbrot set

A finite escape test keeps a parameter when the first iterates of zero stay in
the closed disk of radius two. The reduction asks about short steps between
surviving parameters inside a prescribed parameter disk.
-/

-- Credit: @realNgandiLover

namespace OMA.R_Mandelbrot_MLC_R3

open Set Filter Metric Mandelbrot
open scoped Topology
open Relation

private theorem chains_of_component {X : Type*} [MetricSpace X] (x y : X)
    (hy : y ∈ connectedComponent x) (ε : ℝ) (hε : 0 < ε) :
    ReflTransGen (fun a b : X => dist a b < ε) x y := by
  let U := {z : X | ReflTransGen (fun a b : X => dist a b < ε) x z}
  have hU : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro z hz
      refine ⟨ε, hε, ?_⟩
      intro w hw hreach
      exact hz (hreach.tail (mem_ball.mp hw))
    · apply Metric.isOpen_iff.mpr
      intro z hz
      refine ⟨ε, hε, ?_⟩
      intro w hw
      exact hz.tail (by simpa only [dist_comm] using mem_ball.mp hw)
  exact hU.connectedComponent_subset (show x ∈ U from .refl) hy

/-- In a compact metric space two points are in the same component precisely when
finite chains of arbitrarily small mesh join them. -/
theorem component_iff_chains {X : Type*} [MetricSpace X] [CompactSpace X] (x y : X) :
    y ∈ connectedComponent x ↔
      ∀ ε : ℝ, 0 < ε → ReflTransGen (fun a b : X => dist a b < ε) x y := by
  constructor
  · exact chains_of_component x y
  · intro chains
    rw [connectedComponent_eq_iInter_isClopen]
    apply mem_iInter.mpr
    intro U
    obtain ⟨δ, hδ, widen⟩ :=
      U.property.1.isClosed.isCompact.exists_thickening_subset_open U.property.1.isOpen Subset.rfl
    have stay (z : X) (p : ReflTransGen (fun a b : X => dist a b < δ) x z) : z ∈ U.val := by
      induction p with
      | refl => exact U.property.2
      | tail _ h ih =>
        exact widen (mem_thickening_iff.mpr ⟨_, ih, (dist_comm _ _).trans_lt h⟩)
    exact stay y (chains δ hδ)

/-- A decreasing sequence of closed sets in a compact first stage eventually
lies in every open set containing its intersection. -/
private theorem eventually_inside {X : Type*} [TopologicalSpace X] (K : ℕ → Set X)
    (hm : Antitone K) (hc : IsCompact (K 0)) (hcl : ∀ n, IsClosed (K n))
    {U : Set X} (hu : IsOpen U) (hsub : (⋂ n, K n) ⊆ U) : ∃ n, K n ⊆ U := by
  have empty : (K 0 ∩ Uᶜ) ∩ (⋂ n, K n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz.1.2 (hsub hz.2)
  obtain ⟨n, hn⟩ := (hc.inter_right hu.isClosed_compl).elim_directed_family_closed
    K hcl empty hm.directed_ge
  refine ⟨n, fun z hz => ?_⟩
  by_contra hout
  exact eq_empty_iff_forall_notMem.mp hn z ⟨⟨hm (Nat.zero_le n) hz, hout⟩, hz⟩

/-- Finite-stage chains detect components of the compact intersection. -/
def H1 : Prop :=
  ∀ (K : ℕ → Set ℂ), Antitone K → IsCompact (K 0) → (∀ n, IsClosed (K n)) →
    ∀ (x y : ↥(⋂ n, K n)),
      (∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ReflTransGen (fun a b : ℂ => a ∈ K n ∧ b ∈ K n ∧ dist a b < ε) x.val y.val) →
      y ∈ connectedComponent x

theorem finite_stage_detection : H1 := by
  classical
  intro K hm hc hcl x y chains
  let S := ⋂ n, K n
  have hS : IsCompact S := hc.of_isClosed_subset (isClosed_iInter hcl) (iInter_subset K 0)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  apply (component_iff_chains (x : S) (y : S)).mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨n, hn⟩ := eventually_inside K hm hc hcl
    (isOpen_thickening (δ := δ) (E := S)) (self_subset_thickening hδ S)
  have near (z : ℂ) (hz : z ∈ K n) : ∃ v : S, dist z v.val < δ := by
    obtain ⟨v, hv, h⟩ := mem_thickening_iff.mp (hn hz)
    exact ⟨⟨v, hv⟩, h⟩
  let project (z : ℂ) : S :=
    if h : z ∈ S then ⟨z, h⟩ else if h' : z ∈ K n then (near z h').choose else x
  have fixed (v : S) : project v.val = v := by
    simp [project, v.property]
  have approx (z : ℂ) (hz : z ∈ K n) : dist z (project z).val < δ := by
    by_cases h : z ∈ S
    · simpa [project, h] using hδ
    · simpa [project, h, hz] using (near z hz).choose_spec
  have step (a b : ℂ) (hab : a ∈ K n ∧ b ∈ K n ∧ dist a b < δ) :
      dist (project a) (project b) < ε := by
    have ha := approx a hab.1
    have hb := approx b hab.2.1
    have tri := dist_triangle4 (project a).val a b (project b).val
    rw [dist_comm (project a).val a] at tri
    change dist (project a).val (project b).val < ε
    dsimp [δ] at ha hb hab
    linarith [hab.2.2]
  have moved := ReflTransGen.lift
    (r := fun a b : ℂ => a ∈ K n ∧ b ∈ K n ∧ dist a b < δ)
    (p := fun a b : S => dist a b < ε) project step x.val y.val (chains n δ hδ)
  simpa only [Function.onFun, fixed] using moved

/-- For an outer disk choose one inner radius. At every requested depth and mesh
there must be a later escape test after which surviving nearby pairs can be
joined by a finite chain of that mesh in the outer disk at the requested depth. -/
def H2 : Prop :=
  let survives := fun (n : ℕ) (z : ℂ) => ∀ k ≤ n, ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2
  ∀ (x : ℂ) (R : ℝ), 0 < R → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
    ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ N ≥ n, survives N x →
      ∀ y ∈ closedBall x r, survives N y →
        ReflTransGen (fun a b : ℂ => (a ∈ closedBall x R ∧ survives n a) ∧
          (b ∈ closedBall x R ∧ survives n b) ∧ dist a b < ε) x y


private theorem orbit_bound_of_mem (z : ℂ) (hz : z ∈ mandelbrotSet) (k : ℕ) :
    ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2 := by
  rw [mandelbrotSet_eq] at hz
  exact hz k

private theorem continuous_critical_iterate (k : ℕ) :
    Continuous (fun z : ℂ => (fun w : ℂ => w ^ 2 + z)^[k] 0) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow 2).add continuous_id

/-- The truncated escape sets in any fixed closed parameter disk form a compact
decreasing approximation to the corresponding part of the Mandelbrot set. -/
theorem disk_escape_stages (x : ℂ) (R : ℝ) :
    let K := fun n : ℕ => {z ∈ closedBall x R | ∀ k ≤ n, ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2}
    Antitone K ∧ IsCompact (K 0) ∧ (∀ n, IsClosed (K n)) ∧
      (⋂ n, K n) = closedBall x R ∩ mandelbrotSet := by
  let K := fun n : ℕ => {z ∈ closedBall x R | ∀ k ≤ n, ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2}
  have closed (n : ℕ) : IsClosed (K n) := by
    have eqn : K n = closedBall x R ∩
        ⋂ k : ℕ, ⋂ (_ : k ≤ n), {z : ℂ | ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2} := by
      ext z
      simp [K]
    rw [eqn]
    exact isClosed_closedBall.inter (isClosed_iInter fun k =>
      isClosed_iInter fun _ => isClosed_le (continuous_critical_iterate k).norm continuous_const)
  refine ⟨fun _ _ hij z hz => ⟨hz.1, fun k hk => hz.2 k (hk.trans hij)⟩,
    (isCompact_closedBall x R).of_isClosed_subset (closed 0) (fun _ hz => hz.1), closed, ?_⟩
  ext z
  rw [mem_iInter, mem_inter_iff, mandelbrotSet_eq]
  exact ⟨fun h => ⟨(h 0).1, fun k => (h k).2 k le_rfl⟩,
    fun h n => ⟨h.1, fun k _ => h.2 k⟩⟩

/-- The finite orbit condition gives a connected neighborhood inside each
prescribed neighborhood of a Mandelbrot parameter. -/
theorem main : H1 → H2 → type_of% @Mandelbrot.MLC := by
  intro detect localChains
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨r, hr, hrR, test⟩ := localChains x.val R hR
  let survives := fun (n : ℕ) (z : ℂ) => ∀ k ≤ n, ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2
  let K := fun n : ℕ => {z ∈ closedBall x.val R | survives n z}
  obtain ⟨hm, hc, hcl, hlim⟩ := disk_escape_stages x.val R
  have in_limit (z : ℂ) : z ∈ (⋂ n, K n) ↔ z ∈ closedBall x.val R ∧ z ∈ mandelbrotSet := by
    rw [show (⋂ n, K n) = closedBall x.val R ∩ mandelbrotSet from hlim]
    rfl
  let center : ↥(⋂ n, K n) := ⟨x.val, (in_limit _).2 ⟨mem_closedBall_self hR.le, x.property⟩⟩
  let includePoint (z : ↥(⋂ n, K n)) : mandelbrotSet := ⟨z.val, ((in_limit z.val).1 z.property).2⟩
  have continuous_inclusion : Continuous includePoint := continuous_subtype_val.subtype_mk _
  refine ⟨includePoint '' connectedComponent center, ?_,
    isPreconnected_connectedComponent.image includePoint continuous_inclusion.continuousOn, ?_⟩
  · apply Filter.mem_of_superset (closedBall_mem_nhds x hr)
    intro y hy
    have hyR : y.val ∈ closedBall x.val R := (mem_closedBall.mp hy).trans hrR
    let point : ↥(⋂ n, K n) := ⟨y.val, (in_limit _).2 ⟨hyR, y.property⟩⟩
    refine ⟨point, detect K hm hc hcl center point ?_, rfl⟩
    intro n ε hε
    obtain ⟨N, _, hN⟩ := test n ε hε
    have survive_all (z : mandelbrotSet) : survives N z.val :=
      fun k _ => orbit_bound_of_mem z.val z.property k
    exact hN (survive_all x) y.val hy (survive_all y)
  · rintro _ ⟨z, _, rfl⟩
    exact hRU (((in_limit z.val).1 z.property).1)

/-- Every preconnected set admits finite chains at every positive mesh. -/
private theorem ambient_chain {S T : Set ℂ} (hS : IsPreconnected S) (hST : S ⊆ T)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ReflTransGen (fun a b : ℂ => a ∈ T ∧ b ∈ T ∧ dist a b < ε) x y := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let u : S := ⟨x, hx⟩
  let v : S := ⟨y, hy⟩
  have hv : v ∈ connectedComponent u := by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  exact ReflTransGen.lift (r := fun a b : S => dist a b < ε)
    (p := fun a b : ℂ => a ∈ T ∧ b ∈ T ∧ dist a b < ε) (fun z : S => z.val)
    (fun a b hab => ⟨hST a.property, hST b.property, hab⟩) u v
    (chains_of_component u v hv ε hε)

/-- Conversely, local connectedness forces the finite orbit condition, including
uniformity in the later depth for all points in the chosen inner disk. -/
theorem finite_orbit_condition_of_mlc (hloc : LocallyConnectedSpace mandelbrotSet) : H2 := by
  classical
  intro x R hR
  let survives := fun (n : ℕ) (z : ℂ) => ∀ k ≤ n, ‖(fun w : ℂ => w ^ 2 + z)^[k] 0‖ ≤ 2
  by_cases hx : x ∈ mandelbrotSet
  · let center : mandelbrotSet := ⟨x, hx⟩
    obtain ⟨C, hCx, hC, hCR⟩ := locallyConnectedSpace_iff_connected_subsets.mp hloc center
      (closedBall center R) (closedBall_mem_nhds center hR)
    obtain ⟨ρ, hρ, hρC⟩ := nhds_basis_closedBall.mem_iff.mp hCx
    let r := min ρ R
    have hr : 0 < r := lt_min hρ hR
    have hrR : r ≤ R := min_le_right _ _
    let S : Set ℂ := Subtype.val '' C
    have hS : IsPreconnected S := hC.image _ continuous_subtype_val.continuousOn
    have hxS : x ∈ S := ⟨center, mem_of_mem_nhds hCx, rfl⟩
    have cover (z : ℂ) (hz : z ∈ closedBall x r ∩ mandelbrotSet) : z ∈ S := by
      let p : mandelbrotSet := ⟨z, hz.2⟩
      have hp : p ∈ closedBall center ρ := (mem_closedBall.mp hz.1).trans (min_le_left _ _)
      exact ⟨p, hρC hp, rfl⟩
    refine ⟨r, hr, hrR, ?_⟩
    intro n ε hε
    let K := fun m : ℕ => {z ∈ closedBall x r | survives m z}
    let T := {z ∈ closedBall x R | survives n z}
    obtain ⟨hm, hc, hcl, hlim⟩ := disk_escape_stages x r
    have all_near : (⋂ m, K m) ⊆ thickening ε S := by
      rw [show (⋂ m, K m) = closedBall x r ∩ mandelbrotSet from hlim]
      exact (fun z hz => self_subset_thickening hε S (cover z hz))
    obtain ⟨m, hmS⟩ := eventually_inside K hm hc hcl isOpen_thickening all_near
    refine ⟨max m n, le_max_right _ _, fun _ y hy hyN => ?_⟩
    have hyK : y ∈ K m := ⟨hy, fun k hk => hyN k (hk.trans (le_max_left _ _))⟩
    obtain ⟨z, hzS, dyz⟩ := mem_thickening_iff.mp (hmS hyK)
    have hST : S ⊆ T := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hCR hp, fun k _ => orbit_bound_of_mem p.val p.property k⟩
    have hyT : y ∈ T := ⟨(mem_closedBall.mp hy).trans hrR,
      fun k hk => hyN k (hk.trans (le_max_right _ _))⟩
    exact (ambient_chain hS hST hxS hzS hε).tail
      ⟨hST hzS, hyT, (dist_comm _ _).trans_lt dyz⟩
  · rw [mandelbrotSet_eq] at hx
    change ¬ ∀ k : ℕ, ‖(fun w : ℂ => w ^ 2 + x)^[k] 0‖ ≤ 2 at hx
    push Not at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨R, hR, le_rfl, fun n _ _ =>
      ⟨max k n, le_max_right _ _, fun h => False.elim (hk.not_ge (h k (le_max_left _ _)))⟩⟩

/-- The finite orbit-chain condition is precisely the remaining open hypothesis. -/
theorem mlc_iff_finite_orbit_chains : LocallyConnectedSpace mandelbrotSet ↔ H2 :=
  ⟨finite_orbit_condition_of_mlc, main finite_stage_detection⟩

end OMA.R_Mandelbrot_MLC_R3
