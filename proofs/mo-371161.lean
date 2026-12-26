import OMAStatements.S_mo_371161
import Mathlib
open OMA.S_mo_371161 Topology Manifold Metric Set
open scoped ContDiff
namespace OMA_Helpers

def cel : ℕ → Type
  | 0 => Fin 3
  | 1 => Unit
  | _ => Empty

def pt : Fin 3 → ℝ := ![-1, 1, 5]

def seg : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun v := v 0
  invFun x := fun _ => x
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' v hv := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hv
    exact abs_lt.mp (hv 0)
  map_target' x hx := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun _ => abs_lt.mpr hx
  left_inv' v _ := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv' _ _ := rfl

noncomputable def mp : (n : ℕ) → cel n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, i => PartialEquiv.single 0 (pt i)
  | 1, _ => seg
  | (_ + 2), i => nomatch i

theorem im0 (i : cel 0) (s : Set (Fin 0 → ℝ)) (hs : 0 ∈ s) : mp 0 i '' s = {pt i} := by
  ext y
  constructor
  · rintro ⟨v, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, hs, rfl⟩

theorem mem0 (i : cel 0) (y : ℝ) : y ∈ mp 0 i '' closedBall 0 1 ↔ y = pt i := by
  rw [im0 i _ (by simp), mem_singleton_iff]

theorem im1 (i : cel 1) : mp 1 i '' ball 0 1 = Ioo (-1) 1 := seg.image_source_eq_target

theorem im1c (i : cel 1) : mp 1 i '' closedBall 0 1 = Icc (-1) 1 := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hv
    exact abs_le.mp (hv 0)
  · intro hy
    refine ⟨fun _ => y, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun _ => abs_le.mpr hy

def S : Set ℝ := Icc (-1) 1 ∪ {5}

theorem pt_not (i : Fin 3) : pt i ∉ Ioo (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [pt]

theorem pt_mem (i : Fin 3) : pt i ∈ S := by
  fin_cases i <;> norm_num [pt, S]

theorem pt_inj : Function.Injective pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [pt] at h)

noncomputable def cw : Topology.CWComplex S := by
  refine Topology.CWComplex.mkFinite S cel mp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (IsEmpty Empty)
  · rintro (_ | _ | n)
    · exact inferInstanceAs (Finite (Fin 3))
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite Empty)
  · rintro (_ | _ | n) i
    · ext v
      rw [Subsingleton.elim v 0]
      simp [mp]
    · rfl
    · exact nomatch i
  · rintro (_ | _ | n) i
    · exact continuousOn_const
    · exact (continuous_apply (0 : Fin 1)).continuousOn
    · exact nomatch i
  · rintro (_ | _ | n) i
    · exact continuousOn_const
    · exact (continuous_pi fun _ => continuous_id).continuousOn
    · exact nomatch i
  · rintro ⟨_ | _ | n, i⟩ - ⟨_ | _ | m, j⟩ - h
    · change Disjoint (mp 0 i '' ball 0 1) (mp 0 j '' ball 0 1)
      rw [im0 _ _ (by simp), im0 _ _ (by simp), disjoint_singleton]
      intro h'
      exact h (by rw [pt_inj h'])
    · change Disjoint (mp 0 i '' ball 0 1) (mp 1 j '' ball 0 1)
      rw [im0 _ _ (by simp), im1, disjoint_singleton_left]
      exact pt_not i
    · exact nomatch j
    · change Disjoint (mp 1 i '' ball 0 1) (mp 0 j '' ball 0 1)
      rw [im0 _ _ (by simp), im1, disjoint_singleton_right]
      exact pt_not j
    · exact (h rfl).elim
    · exact nomatch j
    all_goals exact nomatch i
  · rintro (_ | _ | n) i
    · intro v hv
      have h0 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
      have h1 : ‖v‖ = 0 := by rw [Subsingleton.elim v 0]; exact norm_zero
      linarith
    · intro v hv
      have hv' : |v 0| = 1 := by
        rw [mem_sphere_zero_iff_norm] at hv
        rw [← hv, Pi.norm_def]
        simp
      simp only [mem_iUnion]
      rcases (abs_eq zero_le_one).mp hv' with h | h
      · exact ⟨0, Nat.zero_lt_one, (1 : Fin 3), (mem0 (1 : Fin 3) _).mpr h⟩
      · exact ⟨0, Nat.zero_lt_one, (0 : Fin 3), (mem0 (0 : Fin 3) _).mpr h⟩
    · exact nomatch i
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨_ | _ | n, i, h⟩
      · exact (mem0 i y).mp h ▸ pt_mem i
      · exact Or.inl ((im1c i).subset h)
      · exact nomatch i
    · rintro (h | h)
      · exact ⟨1, (), (im1c ()).superset h⟩
      · exact ⟨0, (2 : Fin 3), (mem0 (2 : Fin 3) y).mpr h⟩

theorem not_primitive {m : ℕ} (hm : 1 < m) (M : Type) [TopologicalSpace M] :
    ¬ PrimitiveSpace m M := by
  intro h
  apply h
  let b : S := ⟨5, Or.inr rfl⟩
  refine ⟨ℝ, inferInstance, inferInstance, S, cw, 1, one_pos, hm, ⟨()⟩, ?_,
    fun _ => b, continuous_const, ?_⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j from hj)
    exact inferInstanceAs (IsEmpty Empty)
  · intro k D f H hf hH h0
    refine ⟨fun w => f w.1, hf.comp continuous_fst, fun _ => rfl, ?_⟩
    rintro ⟨z, t⟩
    have hb : IsClopen ({b} : Set S) := by
      refine ⟨isClosed_singleton, ?_⟩
      have : ({b} : Set S) = Subtype.val ⁻¹' Ioi (2 : ℝ) := by
        ext ⟨y, hy⟩
        constructor
        · intro he
          have h5 : y = 5 := congrArg Subtype.val he
          change 2 < y
          linarith
        · intro h2
          change 2 < y at h2
          rcases hy with hy | hy
          · linarith [hy.2]
          · exact Subtype.ext hy
      rw [this]
      exact isOpen_Ioi.preimage continuous_subtype_val
    have hc : Continuous fun t : unitInterval => H (z, t) := by fun_prop
    have hu := (hb.preimage hc).eq_univ ⟨0, h0 z⟩
    have : t ∈ (fun t : unitInterval => H (z, t)) ⁻¹' {b} := hu ▸ mem_univ t
    exact this.symm

theorem dim_zero (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [ChartedSpace (E 0) Y] :
    ProjectiveComplex 0 Y := by
  have : DiscreteTopology Y := ChartedSpace.discreteTopology (E 0) Y
  have h : (Set.univ : Set Y).Subsingleton :=
    isPreconnected_univ.isDiscrete_iff_subsingleton.mp (isDiscrete_univ_iff.mpr inferInstance)
  refine ⟨0, fun _ => 1, fun x y _ => h (Set.mem_univ x) (Set.mem_univ y), ?_⟩
  intro x
  exact ⟨0, by simp, analyticAt_const, fun _ _ _ => Subsingleton.elim _ _⟩

theorem not_requested (G : Type) [Group G] : ¬ RequestedRealization G := by
  rintro ⟨n, M, t, _, _, _, c, _, x, _, _, hp, hn⟩
  cases n with
  | zero => exact hn (dim_zero M)
  | succ n => exact not_primitive (by omega) M hp

theorem kahler_zero : HasKahlerMetric 0 (E 0) := by
  refine ⟨fun _ => univ, fun _ _ => 0, fun x => ⟨isOpen_univ, mem_univ _, ?_⟩,
    fun _ _ _ _ => contDiffAt_const, fun _ _ _ v hv => (hv (Subsingleton.elim _ _)).elim, ?_⟩
  · intro y _
    rw [Subsingleton.elim y x]
    exact mem_chart_source _ x
  · intro x y p _ _ v
    simp [leviQuad]

theorem kahler_unit : KahlerGroup Unit := by
  let x : E 0 := 0
  have : Unique (FundamentalGroup (E 0) x) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨0, E 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, x, kahler_zero, ⟨MulEquiv.ofUnique⟩, kahler_zero⟩

theorem one_rel : OneRelator Unit := by
  refine ⟨Unit, FreeGroup.of (), FreeGroup.of_ne_one _, ?_⟩
  have h : ∀ a : PresentedGroup {FreeGroup.of ()}, a = 1 := by
    intro a
    have : MonoidHom.id (PresentedGroup {FreeGroup.of ()}) = 1 := by
      apply PresentedGroup.ext
      intro u
      exact PresentedGroup.one_of_mem (rels := {FreeGroup.of ()}) rfl
    exact DFunLike.congr_fun this a
  have : Unique (PresentedGroup {FreeGroup.of ()}) := ⟨⟨1⟩, h⟩
  exact ⟨MulEquiv.ofUnique⟩

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371161.main) := by
  rintro (h | h)
  · exact OMA_Helpers.not_requested Unit (h Unit OMA_Helpers.kahler_unit)
  · exact OMA_Helpers.not_requested Unit (h Unit OMA_Helpers.kahler_unit OMA_Helpers.one_rel)
