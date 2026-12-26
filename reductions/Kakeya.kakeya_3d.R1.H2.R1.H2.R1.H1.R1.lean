import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
Base case and self-improvement for the discrete Wang-Zahl estimate

`Loc ε` (written out in both hypotheses) is the shaded tube-union estimate with loss `δ ^ ε`, for tubes whose base points lie
in the ball of radius `2` about the origin.

- `H1`: the base case `Loc ε` for every `ε > 1`. This is the classical L2 (Cordoba) argument.
- `H2`: self-improvement of the exponent. If `Loc ε'` holds for every `ε' > ε`, where
  `0 < ε ≤ 1`, then `Loc` holds for some exponent strictly below `ε`. This step carries the
  whole depth of the Wang-Zahl theorem (arXiv:2502.17655), whose proof is also an induction on
  the exponent. It is not an elementary step.
- `main`: proves the passage from localized to arbitrary base points (unit grid, bounded
  overlap `729`, absorbed in half of the exponent), proves that `Loc` is monotone in the
  exponent, and runs the infimum argument.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1

open MeasureTheory Metric

/-- Base case: the L2 argument gives every exponent above `1`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 < ε →
  ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

/-- Self-improvement of the exponent on `(0, 1]` (the deep Wang-Zahl step). -/
def H2 : Prop :=
  let Loc : ℝ → Prop := fun ε =>
  ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ ε' : ℝ, ε < ε' → Loc ε') → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ Loc ε''

theorem loc_mono {ε ε' : ℝ} (h : (∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (hle : ε ≤ ε') :
    (∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨η, hη, δ₀, hδ₀, H⟩ := h
  refine ⟨η, hη, min δ₀ 1, lt_min hδ₀ one_pos, ?_⟩
  intro δ hδ hlt u V a Y hu hV hs ha hY
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (H δ hδ (hlt.trans_le (min_le_left _ _)) u V a Y hu hV hs ha hY)
  have h1 : δ ^ ε' ≤ δ ^ ε :=
    Real.rpow_le_rpow_of_exponent_ge hδ (hlt.trans_le (min_le_right _ _)).le hle
  gcongr

theorem loc_all (Loc : ℝ → Prop) (hmono : ∀ ε ε' : ℝ, Loc ε → ε ≤ ε' → Loc ε')
    (h1 : ∀ ε : ℝ, 1 < ε → Loc ε)
    (h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ ε' : ℝ, ε < ε' → Loc ε') →
      ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ Loc ε'') (ε : ℝ) (hε : 0 < ε) : Loc ε := by
  by_contra hno
  let A : Set ℝ := {t | 0 < t ∧ Loc t}
  have hbdd : BddBelow A := ⟨0, fun t ht => ht.1.le⟩
  have hne : A.Nonempty := ⟨2, two_pos, h1 2 one_lt_two⟩
  have hup : ∀ t, sInf A < t → Loc t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
    exact hmono _ _ hs.2 hst.le
  have hεs : ε ≤ sInf A := by
    by_contra hlt
    exact hno (hup ε (not_le.mp hlt))
  have hs1 : sInf A ≤ 1 := by
    refine le_of_forall_gt_imp_ge_of_dense ?_
    intro t ht
    exact csInf_le hbdd ⟨one_pos.trans ht, h1 t ht⟩
  obtain ⟨s, hs0, hs, hL⟩ := h2 (sInf A) (hε.trans_le hεs) hs1 hup
  exact absurd (csInf_le hbdd ⟨hs0, hL⟩) (not_le.mpr hs)

theorem base_offset (x : EuclideanSpace ℝ (Fin 3)) : ‖x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊x i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  have h : ∀ i : Fin 3, ‖(x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊x i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))) i‖ ^ 2 ≤ 1 := by
    intro i
    have e : (x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊x i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))) i = x i - (⌊x i⌋ : ℝ) := rfl
    rw [e, Real.norm_eq_abs, sq_abs]
    have h1 := Int.floor_le (x i)
    have h2 := Int.lt_floor_add_one (x i)
    nlinarith
  calc ∑ i, ‖(x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊x i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ ≤ 2 ^ 2 := by simp; norm_num

theorem mem_seg {a v z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ affineSegment ℝ a (a + v) ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t • v := by
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp [AffineMap.lineMap_apply, add_comm]⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, by simp [AffineMap.lineMap_apply, add_comm]⟩

theorem mem_tube {a v x : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} :
    x ∈ Metric.thickening δ (affineSegment ℝ a (a + v)) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖x - (a + t • v)‖ < δ := by
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨z, hz, hd⟩
    obtain ⟨t, h0, h1, rfl⟩ := mem_seg.mp hz
    exact ⟨t, h0, h1, by rwa [← dist_eq_norm]⟩
  · rintro ⟨t, h0, h1, h⟩
    exact ⟨_, mem_seg.mpr ⟨t, h0, h1, rfl⟩, by rwa [dist_eq_norm]⟩

/-- A point of a tube is close to the lattice point of the base point. -/
theorem cell_near {a v x : EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hv : ‖v‖ = 1) (hδ : δ < 1)
    (hx : x ∈ Metric.thickening δ (affineSegment ℝ a (a + v))) :
    (fun i : Fin 3 => ⌊a i⌋) ∈ Fintype.piFinset (fun i : Fin 3 => Finset.Icc (⌊x i⌋ - 4) (⌊x i⌋ + 4)) := by
  obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
  have hn : ‖x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊a i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))‖ < 4 := by
    have e : x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊a i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3)) = (x - (a + t • v)) + t • v + (a - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊a i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))) := by abel
    have h2 : ‖t • v‖ ≤ 1 := by rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg h0]; linarith
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    have := base_offset a
    linarith
  rw [Fintype.mem_piFinset]
  intro i
  have hi : |x i - (⌊a i⌋ : ℝ)| < 4 := by
    have := (PiLp.norm_apply_le (x - (WithLp.toLp 2 (fun i : Fin 3 => ((⌊a i⌋ : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 3))) i).trans_lt hn
    rwa [Real.norm_eq_abs] at this
  rw [abs_lt] at hi
  have hf1 := Int.floor_le (x i)
  have hf2 := Int.lt_floor_add_one (x i)
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊x i⌋ - 4 : ℤ) : ℝ) < ((⌊a i⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp this
    omega
  · have : ((⌊a i⌋ : ℤ) : ℝ) < ((⌊x i⌋ + 5 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.mp this
    omega

/-- Bounded overlap gives a bound for the sum of volumes. -/
theorem sum_volume_le {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (U : ι → Set (EuclideanSpace ℝ (Fin 3))) (hU : ∀ k ∈ K, MeasurableSet (U k))
    (F : EuclideanSpace ℝ (Fin 3) → Finset ι) (N : ℕ) (hF : ∀ x, (F x).card ≤ N)
    (hUF : ∀ k ∈ K, ∀ x ∈ U k, k ∈ F x) :
    ∑ k ∈ K, volume (U k) ≤ (N : ENNReal) * volume (⋃ k ∈ K, U k) := by
  classical
  have hm : MeasurableSet (⋃ k ∈ K, U k) := Finset.measurableSet_biUnion K hU
  calc ∑ k ∈ K, volume (U k)
      = ∑ k ∈ K, ∫⁻ x, (U k).indicator (1 : EuclideanSpace ℝ (Fin 3) → ENNReal) x := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [lintegral_indicator_one (hU k hk)]
    _ = ∫⁻ x, ∑ k ∈ K, (U k).indicator (1 : EuclideanSpace ℝ (Fin 3) → ENNReal) x := by
        rw [lintegral_finsetSum' K]
        intro k hk
        exact (measurable_one.indicator (hU k hk)).aemeasurable
    _ ≤ ∫⁻ x, (N : ENNReal) * (⋃ k ∈ K, U k).indicator (1 : EuclideanSpace ℝ (Fin 3) → ENNReal) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ ⋃ k ∈ K, U k
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
          calc ∑ k ∈ K, (U k).indicator (1 : EuclideanSpace ℝ (Fin 3) → ENNReal) x
              = ∑ k ∈ K, if x ∈ U k then (1 : ENNReal) else 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp [Set.indicator_apply]
            _ = ((K.filter fun k => x ∈ U k).card : ENNReal) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  nsmul_eq_mul, mul_one]
            _ ≤ (N : ENNReal) := by
                refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (hF x))
                intro k hk
                rw [Finset.mem_filter] at hk
                exact hUF k hk.1 x hk.2
        · have : ∀ k ∈ K, (U k).indicator (1 : EuclideanSpace ℝ (Fin 3) → ENNReal) x = 0 := by
            intro k hk
            refine Set.indicator_of_notMem (fun h => hx ?_) _
            exact Set.mem_iUnion₂.mpr ⟨k, hk, h⟩
          rw [Finset.sum_eq_zero this]
          exact zero_le
    _ = (N : ENNReal) * volume (⋃ k ∈ K, U k) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hm), lintegral_indicator_one hm]

/-- Passage from localized base points to arbitrary base points. -/
theorem globalize (h : ∀ ε : ℝ, 0 < ε →
    (∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨η, hη, δ₀, hδ₀, H⟩ := h (ε / 2) (half_pos hε)
  refine ⟨η, hη, min δ₀ (min 1 ((1 / 729 : ℝ) ^ (2 / ε))),
    lt_min hδ₀ (lt_min one_pos (by positivity)), ?_⟩
  intro δ hδ hlt u V a Y hu hV hs hY
  have hlt0 : δ < δ₀ := hlt.trans_le (min_le_left _ _)
  have hlt1 : δ < 1 := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt2 : δ < (1 / 729 : ℝ) ^ (2 / ε) :=
    hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : δ ^ (ε / 2) ≤ 1 / 729 := by
    calc δ ^ (ε / 2) ≤ ((1 / 729 : ℝ) ^ (2 / ε)) ^ (ε / 2) :=
          Real.rpow_le_rpow hδ.le hlt2.le (half_pos hε).le
      _ = 1 / 729 := by
          rw [← Real.rpow_mul (by norm_num)]
          have : 2 / ε * (ε / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
  let c : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℤ) := fun v => fun i => ⌊a v i⌋
  let K : Finset (Fin 3 → ℤ) := V.image c
  let W : (Fin 3 → ℤ) → Finset (EuclideanSpace ℝ (Fin 3)) := fun k => V.filter fun v => c v = k
  let U : (Fin 3 → ℤ) → Set (EuclideanSpace ℝ (Fin 3)) := fun k => ⋃ v ∈ W k, Y v
  have hWV : ∀ k v, v ∈ W k → v ∈ V ∧ c v = k := fun k v hv => Finset.mem_filter.mp hv
  have hUm : ∀ k ∈ K, MeasurableSet (U k) := fun k _ =>
    Finset.measurableSet_biUnion _ fun v hv => (hY v (hWV k v hv).1).1
  have hloc : ∀ k ∈ K, ENNReal.ofReal (δ ^ (ε / 2) * ((W k).card : ℝ) * δ ^ 2) ≤ volume (U k) := by
    intro k _
    have key := H δ hδ hlt0 u (W k) (fun v => a v - (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))) (fun v => (fun x => x + (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))) ⁻¹' Y v) hu
      (fun v hv => hV v (hWV k v hv).1)
      (fun v hv w hw => hs v (hWV k v hv).1 w (hWV k w hw).1)
      (fun v hv => by
        rw [mem_closedBall_zero_iff, ← (hWV k v hv).2]
        exact base_offset (a v))
      (fun v hv => by
        obtain ⟨m, hsub, hvol⟩ := hY v (hWV k v hv).1
        refine ⟨(measurable_add_const (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))) m, ?_, ?_⟩
        · intro x hx
          obtain ⟨t, h0, h1, ht⟩ := mem_tube.mp (hsub hx)
          refine mem_tube.mpr ⟨t, h0, h1, ?_⟩
          have e : x - (a v - (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3)) + t • v) = x + (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3)) - (a v + t • v) := by abel
          rwa [e]
        · rwa [measure_preimage_add_right])
    have e : (⋃ v ∈ W k, (fun x => x + (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))) ⁻¹' Y v) = (fun x => x + (WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ)) : EuclideanSpace ℝ (Fin 3))) ⁻¹' U k := by
      simp only [U, Set.preimage_iUnion]
    rw [e, measure_preimage_add_right] at key
    exact key
  have hover := sum_volume_le K U hUm
    (fun x => Fintype.piFinset (fun i : Fin 3 => Finset.Icc (⌊x i⌋ - 4) (⌊x i⌋ + 4))) 729
    (by
      intro x
      rw [Fintype.card_piFinset]
      have : ∀ i : Fin 3, (Finset.Icc (⌊x i⌋ - 4) (⌊x i⌋ + 4)).card = 9 := by
        intro i
        rw [Int.card_Icc]
        omega
      simp [this])
    (by
      intro k _ x hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨hvV, hck⟩ := hWV k v hv
      rw [← hck]
      exact cell_near (hV v hvV).1 hlt1 ((hY v hvV).2.1 hxv))
  have hUU : (⋃ k ∈ K, U k) ⊆ ⋃ v ∈ V, Y v := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hxk
    exact Set.mem_iUnion₂.mpr ⟨v, (hWV k v hv).1, hxv⟩
  have hcard : (V.card : ℝ) = ∑ k ∈ K, ((W k).card : ℝ) := by
    rw [Finset.card_eq_sum_card_image c V]
    push_cast
    rfl
  have hsum : ENNReal.ofReal (δ ^ (ε / 2) * (V.card : ℝ) * δ ^ 2) ≤
      ((729 : ℕ) : ENNReal) * volume (⋃ v ∈ V, Y v) := by
    calc ENNReal.ofReal (δ ^ (ε / 2) * (V.card : ℝ) * δ ^ 2)
        = ∑ k ∈ K, ENNReal.ofReal (δ ^ (ε / 2) * ((W k).card : ℝ) * δ ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), hcard,
            Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ k ∈ K, volume (U k) := Finset.sum_le_sum hloc
      _ ≤ _ := hover
      _ ≤ _ := by gcongr
  have hsplit : δ ^ ε = δ ^ (ε / 2) * δ ^ (ε / 2) := by
    rw [← Real.rpow_add hδ, add_halves]
  have h729 : ((729 : ℕ) : ENNReal) * ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤
      ((729 : ℕ) : ENNReal) * volume (⋃ v ∈ V, Y v) := by
    refine le_trans ?_ hsum
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hsplit]
    have hp : 0 ≤ δ ^ (ε / 2) * (V.card : ℝ) * δ ^ 2 := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hsmall hp]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h729

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  exact globalize (loc_all _ (fun _ _ h hle => loc_mono h hle) h1 h2)

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1
