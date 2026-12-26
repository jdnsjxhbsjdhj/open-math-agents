import OMAStatements.S_mo_152447
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_152447 Topology Filter

private theorem choiceMetric {G : Type} [MetricSpace G] (f : C(G, ℝ)) :
    Compatible (fun x y => max (min 1 (dist x y)) (dist (f x) (f y))) := by
  refine ⟨fun _ _ => le_max_of_le_right dist_nonneg, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have h' := (le_max_left _ _).trans h.le
      exact eq_of_dist_eq_zero (le_antisymm ((min_le_iff.mp h').resolve_left one_pos.not_ge)
        dist_nonneg)
    · rintro rfl
      simp
  · intro x y
    dsimp only
    rw [dist_comm x y,dist_comm (f x) (f y)]
  · intro x y z
    apply max_le
    · refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
      rcases le_total 1 (dist x y) with h|h
      · rw [min_eq_left h]
        exact le_add_of_le_of_nonneg (min_le_left _ _) (le_min zero_le_one dist_nonneg)
      rw [min_eq_right h]
      rcases le_total 1 (dist y z) with k|k
      · rw [min_eq_left k]
        exact le_add_of_nonneg_of_le dist_nonneg (min_le_left _ _)
      rw [min_eq_right k]
      exact (min_le_right _ _).trans (dist_triangle _ _ _)
    · exact (dist_triangle _ (f y) _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨min 1 ε, lt_min one_pos hε, fun y hy => hsub ?_⟩
      rw [Metric.mem_ball, dist_comm]
      have h := (le_max_left _ _).trans_lt hy
      exact (lt_min_iff.mp ((min_lt_iff.mp h).resolve_left (min_le_left _ _).not_gt)).2
    · intro hs
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨ε,hε,h⟩ := hs x hx
      have hc : Continuous (fun y => max (min 1 (dist x y)) (dist (f x) (f y))) :=
        (continuous_const.min (continuous_const.dist continuous_id)).max
          (continuous_const.dist f.continuous)
      exact mem_of_superset (hc.continuousAt (gt_mem_nhds (by simpa using hε))) (fun y => h y)

private theorem contractPow {K : Type} [NormedField K] [IsUltrametricDist K]
    (x y : K) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1) - y^(n+1) = x * (x^n - y^n) + y^n * (x-y) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rwa [norm_mul,hx,one_mul]
    · simp [norm_mul,norm_pow,hy]

theorem OMA.solution : type_of% @OMA.S_mo_152447.main := by
  constructor
  · intro p hp G g m i hi
    constructor
    · refine ⟨_, choiceMetric (0 : C(G, ℝ)), fun x => ?_⟩
      exact max_le (min_le_left _ _) (by simp)
    let K := PadicComplex p
    have roots (n : ℕ) : ∃ z : K, IsPrimitiveRoot z (2^(n+1)) :=
      HasEnoughRootsOfUnity.exists_primitiveRoot K _
    choose z hz using roots
    have unit (n : ℕ) : ‖z n‖ = 1 := by
      have he := congrArg norm (hz n).pow_eq_one
      rwa [norm_pow,norm_one,pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)] at he
    have sep (m n : ℕ) (hmn : m < n) : ‖(1:K) - (-1)‖ ≤ dist (z m) (z n) := by
      have hm : z m ^ (2^n) = 1 :=
        ((hz m).pow_eq_one_iff_dvd _).mpr (pow_dvd_pow 2 hmn)
      have hn : z n ^ (2^n) = -1 :=
        (IsPrimitiveRoot.pow (by positivity) (hz n) (pow_succ 2 n)).eq_neg_one_of_two_right
      refine le_trans ?_ (dist_eq_norm (z m) (z n)).ge
      simpa only [hm,hn] using contractPow (z m) (z n) (unit m) (unit n) (2^n)
    have hz' : IsClosedEmbedding z := by
      apply Metric.isClosedEmbedding_of_pairwise_le_dist
        (norm_pos_iff.mpr (sub_ne_zero.mpr (show (1:K) ≠ -1 by norm_num)))
      intro m n h
      rcases lt_or_gt_of_ne h with h|h
      · exact sep m n h
      rw [dist_comm]
      exact sep n m h
    let u (n : ℕ) : Kˣ := Units.mk0 (z n) ((hz n).ne_zero (by positivity))
    have hu : IsClosedEmbedding u := IsClosedEmbedding.of_comp Units.isEmbedding_val₀ hz'
    let e : ℕ → G := i ∘ u
    have he : IsClosedEmbedding e := hi.comp hu
    let a : C(ℕ, ℝ) := ⟨fun n => n, continuous_of_discreteTopology⟩
    obtain ⟨f,hf⟩ := a.exists_extension he
    refine ⟨_, choiceMetric f, fun B => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (B + f 1)
    refine ⟨e n, ⟨2^(n+1), by positivity, ?_⟩, ?_⟩
    · have ht : u n ^ (2^(n+1)) = 1 := by
        apply Units.ext
        exact (hz n).pow_eq_one
      change i (u n) ^ _ = _
      rw [← map_pow,ht,map_one]
    · have eq : f (e n) = n := DFunLike.congr_fun hf n
      apply lt_max_of_lt_right
      rw [Real.dist_eq,eq]
      exact lt_of_lt_of_le (by linarith : B < (n:ℝ) - f 1) (le_abs_self _)
  · intro X m h u leave
    obtain ⟨x,y,hxy⟩ := exists_pair_ne X
    have hit (a : X) : ∀ᶠ n in atTop, u n = a := by
      have ha : ({a} : Set X)ᶜ ≠ Set.univ := by
        intro he
        have h : a ∈ ({a} : Set X)ᶜ := he.symm ▸ Set.mem_univ a
        exact h (Set.mem_singleton a)
      simpa using leave _ isClosed_singleton.isOpen_compl ha
    obtain ⟨n,hx,hy⟩ := ((hit x).and (hit y)).exists
    exact hxy (hx.symm.trans hy)
