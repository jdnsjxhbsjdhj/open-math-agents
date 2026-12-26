import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Sticky versus non-sticky split of the post-Wolff self-improvement

For a tube with direction `v` and base point `a v`, its neighbours at scale `r = (1/2)^j` are the
tubes `w` with `‖w - v‖ ≤ r` and `‖a w - a v‖ ≤ r` (they lie in a common fat tube of width about
`r`). Since directions are `δ`-separated, there are at most about `(r / δ)^2` of them.

- `H1`: sticky case. If every tube has at least `δ^ζ (r/δ)^2` neighbours at every dyadic scale
  `r ≥ δ`, then the tube-union estimate holds with loss `δ^ε`. The hypothesis says that the family
  is covered by about `r^(-2)` fat tubes at each scale. This is the Sticky Kakeya Theorem
  (Wang-Zahl, Sticky Kakeya sets and the sticky Kakeya conjecture, arXiv:2210.09581).
  There is no induction hypothesis on the exponent.
- `H2`: non-sticky case. If there is one dyadic scale `r ≥ δ` at which every tube has at most
  `δ^ζ (r/δ)^2` neighbours, then the exponent `ε` of the induction hypothesis improves. This is
  the new part of Wang-Zahl, arXiv:2502.17655 (the non-sticky arrangements).
- `main`: a general family is neither sticky nor uniformly non-sticky. A greedy removal argument
  (`peel`) gives either a sticky subfamily with half of the tubes, or, after a pigeonhole over the
  `O(log(1/δ))` dyadic scales and a Markov step, a subfamily with a `1 / O(log(1/δ))` share of the
  tubes which is non-sticky at one scale for every tube. The logarithm is absorbed in the exponent.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open MeasureTheory Metric

/-- Sticky case: at every dyadic scale each tube has almost maximally many close neighbours. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
  ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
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
      (∀ v ∈ V, ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j →
        δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
          ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

/-- Non-sticky case: if at one dyadic scale all tubes have few close neighbours, then the
exponent of the induction hypothesis improves. -/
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
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Loc ε') →
  ∀ ζ : ℝ, 0 < ζ →
  ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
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
      (∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
        ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
          δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) →
      ENNReal.ofReal (δ ^ ε'' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

/-- Greedy removal. `C` is the sticky core; `R i` collects the points removed at scale `i`. -/
theorem peel {α : Type*} [DecidableEq α] (S : Finset ℕ) (N : ℕ → α → α → Prop)
    [∀ i, DecidableRel (N i)] (hsymm : ∀ i x y, N i x y → N i y x) (t : ℕ → ℝ) :
    ∀ V : Finset α, ∃ (C : Finset α) (R : ℕ → Finset α), C ⊆ V ∧ (∀ i, R i ⊆ V) ∧
      (∀ v ∈ C, ∀ i ∈ S, t i ≤ ((C.filter (N i v)).card : ℝ)) ∧
      (V.card : ℝ) ≤ C.card + ∑ i ∈ S, ((R i).card : ℝ) ∧
      ∀ i, ∑ v ∈ R i, (((R i).filter (N i v)).card : ℝ) ≤ 2 * t i * (R i).card := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    by_cases hst : ∀ v ∈ V, ∀ i ∈ S, t i ≤ ((V.filter (N i v)).card : ℝ)
    · exact ⟨V, fun _ => ∅, Finset.Subset.refl _, by simp, hst, by simp, by simp⟩
    · push Not at hst
      obtain ⟨v0, hv0, i0, hi0, hlt⟩ := hst
      obtain ⟨C, R, hC, hR, hs, hc, hp⟩ := ih (V.erase v0) (Finset.erase_ssubset hv0)
      have hnot : v0 ∉ R i0 := fun h => Finset.notMem_erase v0 V (hR i0 h)
      refine ⟨C, Function.update R i0 (insert v0 (R i0)), hC.trans (Finset.erase_subset _ _),
        ?_, hs, ?_, ?_⟩
      · intro i
        by_cases h : i = i0
        · subst h
          rw [Function.update_self]
          exact Finset.insert_subset hv0 ((hR i).trans (Finset.erase_subset _ _))
        · rw [Function.update_of_ne h]
          exact (hR i).trans (Finset.erase_subset _ _)
      · have e : ∑ i ∈ S, ((Function.update R i0 (insert v0 (R i0)) i).card : ℝ) =
            ∑ i ∈ S, ((R i).card : ℝ) + 1 := by
          rw [← Finset.add_sum_erase S _ hi0, ← Finset.add_sum_erase S (fun i => ((R i).card : ℝ)) hi0]
          rw [Function.update_self, Finset.card_insert_of_notMem hnot]
          have : ∑ i ∈ S.erase i0, ((Function.update R i0 (insert v0 (R i0)) i).card : ℝ) =
              ∑ i ∈ S.erase i0, ((R i).card : ℝ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [this]
          push_cast
          ring
        have hcard : (V.card : ℝ) = ((V.erase v0).card : ℝ) + 1 := by
          rw [← Finset.card_erase_add_one hv0]
          push_cast
          ring
        rw [e, hcard]
        linarith
      · intro i
        by_cases h : i = i0
        · subst h
          rw [Function.update_self, Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot]
          have h1 : (((insert v0 (R i)).filter (N i v0)).card : ℝ) ≤ t i := by
            refine le_trans ?_ hlt.le
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.insert_subset hv0 ((hR i).trans (Finset.erase_subset _ _))))
          have h2 : ∑ v ∈ R i, (((insert v0 (R i)).filter (N i v)).card : ℝ) ≤
              ∑ v ∈ R i, (((R i).filter (N i v)).card : ℝ) + t i := by
            have h3 : ∀ v ∈ R i, (((insert v0 (R i)).filter (N i v)).card : ℝ) ≤
                (((R i).filter (N i v)).card : ℝ) + if N i v0 v then 1 else 0 := by
              intro v _
              rw [Finset.filter_insert]
              by_cases hn : N i v v0
              · rw [if_pos hn, if_pos (hsymm _ _ _ hn)]
                exact_mod_cast Finset.card_insert_le _ _
              · rw [if_neg hn]
                have : (0 : ℝ) ≤ if N i v0 v then 1 else 0 := by split_ifs <;> norm_num
                linarith
            refine (Finset.sum_le_sum h3).trans ?_
            rw [Finset.sum_add_distrib, Finset.sum_boole]
            have h4 : (((R i).filter (N i v0)).card : ℝ) ≤ t i := by
              refine le_trans ?_ hlt.le
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
                ((hR i).trans (Finset.erase_subset _ _)))
            linarith
          have := hp i
          push_cast
          linarith
        · rw [Function.update_of_ne h]
          exact hp i

/-- Dichotomy: a large sticky subfamily, or a large subfamily that is sparse at one scale. -/
theorem dich {α : Type*} [DecidableEq α] (S : Finset ℕ) (N : ℕ → α → α → Prop)
    [∀ i, DecidableRel (N i)] (hsymm : ∀ i x y, N i x y → N i y x) (t : ℕ → ℝ)
    (ht : ∀ i, 0 < t i) (V : Finset α) :
    (∃ C ⊆ V, (V.card : ℝ) ≤ 2 * C.card ∧
      ∀ v ∈ C, ∀ i ∈ S, t i ≤ ((C.filter (N i v)).card : ℝ)) ∨
    ∃ i ∈ S, ∃ W ⊆ V, (V.card : ℝ) ≤ 4 * S.card * W.card ∧
      ∀ v ∈ W, ((W.filter (N i v)).card : ℝ) ≤ 4 * t i := by
  obtain ⟨C, R, hC, hR, hs, hc, hp⟩ := peel S N hsymm t V
  by_cases hbig : (V.card : ℝ) ≤ 2 * C.card
  · exact Or.inl ⟨C, hC, hbig, hs⟩
  · right
    have hsum : (V.card : ℝ) / 2 < ∑ i ∈ S, ((R i).card : ℝ) := by linarith
    have hex : ∃ i ∈ S, (V.card : ℝ) ≤ 2 * S.card * (R i).card := by
      by_contra hno
      push Not at hno
      have hSpos : 0 < (S.card : ℝ) := by
        rcases S.eq_empty_or_nonempty with h | h
        · subst h
          simp only [Finset.sum_empty] at hsum
          have : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
          linarith
        · exact_mod_cast h.card_pos
      have h1 : ∑ i ∈ S, (2 * (S.card : ℝ) * (R i).card) ≤ ∑ _i ∈ S, (V.card : ℝ) :=
        Finset.sum_le_sum fun i hi => (hno i hi).le
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
      nlinarith
    obtain ⟨i, hi, hcard⟩ := hex
    let W := (R i).filter fun v => (((R i).filter (N i v)).card : ℝ) ≤ 4 * t i
    refine ⟨i, hi, W, (Finset.filter_subset _ _).trans (hR i), ?_, ?_⟩
    · have hsplit : (W.card : ℝ) +
          (((R i).filter fun v => ¬ (((R i).filter (N i v)).card : ℝ) ≤ 4 * t i).card : ℝ) =
          (R i).card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not
          (s := R i) (fun v => (((R i).filter (N i v)).card : ℝ) ≤ 4 * t i)
      have hm : (((R i).filter fun v => ¬ (((R i).filter (N i v)).card : ℝ) ≤ 4 * t i).card : ℝ)
          * (4 * t i) ≤ 2 * t i * (R i).card := by
        refine le_trans ?_ (hp i)
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun v hv => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _)
        exact (not_le.mp (Finset.mem_filter.mp hv).2).le
      have hti := ht i
      have hhalf : ((R i).card : ℝ) ≤ 2 * W.card := by
        have : (((R i).filter fun v => ¬ (((R i).filter (N i v)).card : ℝ) ≤ 4 * t i).card : ℝ)
            * 2 ≤ (R i).card := by
          refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 2 * t i)
          linarith
        linarith
      have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      calc (V.card : ℝ) ≤ 2 * S.card * (R i).card := hcard
        _ ≤ 2 * S.card * (2 * W.card) := by gcongr
        _ = _ := by ring
    · intro v hv
      refine le_trans ?_ (Finset.mem_filter.mp hv).2
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- The logarithmic loss is absorbed by any positive power. -/
theorem log_absorb (κ : ℝ) (hκ : 0 < κ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < d →
    δ ^ κ * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1 := by
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hκ
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto
    rw [Real.zero_rpow hκ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun x : ℝ => -(4 / Real.log 2) * (Real.log x * x ^ κ) + 4 * x ^ κ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (h1.const_mul (-(4 / Real.log 2))).add (h2.const_mul 4)
  have h4 := h3.eventually (gt_mem_nhds (zero_lt_one (α := ℝ)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h4
  obtain ⟨r, hr, H⟩ := h4
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun δ hδ hlt => ?_⟩
  have := H (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hlt.trans_le (min_le_left _ _)) hδ
  refine le_trans (le_of_eq ?_) this.le
  rw [Real.logb, one_div, Real.log_inv]
  ring

/-- Weakening the density exponent of a shading. -/
theorem dens {δ η η' : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : η ≤ η') {m : ENNReal}
    (hm : ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ m) : ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ m := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hm
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h) (by positivity)

/-- Passing from a subfamily of share `1 / K` back to the family. -/
theorem back {δ e m κ K n k : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 ≤ k) (he : e ≤ m)
    (hK : δ ^ κ * K ≤ 1) (hn : n ≤ K * k) :
    δ ^ (m + κ) * n * δ ^ 2 ≤ δ ^ e * k * δ ^ 2 := by
  have h1 : δ ^ m ≤ δ ^ e := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he
  have h2 : 0 < δ ^ m := Real.rpow_pos_of_pos hδ _
  have h3 : 0 < δ ^ κ := Real.rpow_pos_of_pos hδ _
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Real.rpow_add hδ]
  calc δ ^ m * δ ^ κ * n ≤ δ ^ m * δ ^ κ * (K * k) := by gcongr
    _ = δ ^ m * k * (δ ^ κ * K) := by ring
    _ ≤ δ ^ m * k * 1 := by gcongr
    _ ≤ δ ^ e * k := by rw [mul_one]; gcongr

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  dsimp only [OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2]
  intro ε hε hε2 hup
  obtain ⟨ζ, hζ, η₁, hη₁, d₁, hd₁, G1⟩ := h1 (ε / 2) (by linarith) (by linarith)
  obtain ⟨ε₂, hε₂, hlt₂, η₂, hη₂, d₂, hd₂, G2⟩ := h2 ε hε hε2 hup (ζ / 2) (by linarith)
  have hm : max (ε / 2) ε₂ < ε := max_lt (by linarith) hlt₂
  have hm0 : 0 < max (ε / 2) ε₂ := lt_max_of_lt_right hε₂
  set m := max (ε / 2) ε₂ with hmdef
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (ε - m) / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; linarith
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb κ hκ
  obtain ⟨d₄, hd₄, hd₄1, G4⟩ := log_absorb (ζ / 2) (by linarith)
  refine ⟨m + κ, by linarith, by rw [hκdef]; linarith, min η₁ η₂, lt_min hη₁ hη₂,
    min (min d₁ d₂) (min d₃ d₄), lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄), ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY
  obtain ⟨hl12, hl34⟩ := lt_min_iff.mp hlt
  obtain ⟨hl1, hl2⟩ := lt_min_iff.mp hl12
  obtain ⟨hl3, hl4⟩ := lt_min_iff.mp hl34
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
  have hinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg (by norm_num) hinv
  let J : ℕ := ⌊Real.logb 2 (1 / δ)⌋₊
  let S : Finset ℕ := (Finset.range (J + 1)).filter fun j => δ ≤ (1 / 2 : ℝ) ^ j
  have hSmem : ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → j ∈ S := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hj⟩
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
      le_div_iff₀ hδ]
    calc (2 : ℝ) ^ j * δ ≤ 2 ^ j * (1 / 2) ^ j := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have hScard : (S.card : ℝ) ≤ Real.logb 2 (1 / δ) + 1 := by
    have h5 : (S.card : ℝ) ≤ (J : ℝ) + 1 := by
      have := Finset.card_filter_le (Finset.range (J + 1)) fun j => δ ≤ (1 / 2 : ℝ) ^ j
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h6 : (J : ℝ) ≤ Real.logb 2 (1 / δ) := Nat.floor_le hlog
    linarith
  let N : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop := fun j v w =>
    ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j
  have hnc : ∀ (W : Finset (EuclideanSpace ℝ (Fin 3))) (j : ℕ) (v : EuclideanSpace ℝ (Fin 3)),
      {w | w ∈ W ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard =
        (W.filter (N j v)).card := by
    intro W j v
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
  have hsub : ∀ W ⊆ V, volume (⋃ v ∈ W, Y v) ≤ volume (⋃ v ∈ V, Y v) := fun W hW =>
    measure_mono (Set.biUnion_subset_biUnion_left fun _ h => hW h)
  rcases dich S N (fun j x y h => ⟨by rw [norm_sub_rev]; exact h.1, by rw [norm_sub_rev]; exact h.2⟩)
    (fun j => δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) (fun j => by positivity) V with
    ⟨C, hC, hcard, hst⟩ | ⟨j, hj, W, hW, hcard, hns⟩
  · have key := G1 δ hδ hl1 u C a Y hu (fun v hv => hV v (hC hv))
      (fun v hv w hw => hsep v (hC hv) w (hC hw)) (fun v hv => ha v (hC hv))
      (fun v hv => ⟨(hY v (hC hv)).1, (hY v (hC hv)).2.1,
        dens hδ hδ1 (min_le_left _ _) (hY v (hC hv)).2.2⟩)
      (fun v hv j hj => by
        rw [hnc]
        exact hst v hv j (hSmem j hj))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans (hsub C hC))
    refine back hδ hδ1 (Nat.cast_nonneg _) (le_max_left _ _) ?_ hcard
    refine le_trans ?_ (G3 δ hδ hl3)
    gcongr
    linarith
  · have key := G2 δ hδ hl2 u W a Y hu (fun v hv => hV v (hW hv))
      (fun v hv w hw => hsep v (hW hv) w (hW hw)) (fun v hv => ha v (hW hv))
      (fun v hv => ⟨(hY v (hW hv)).1, (hY v (hW hv)).2.1,
        dens hδ hδ1 (min_le_right _ _) (hY v (hW hv)).2.2⟩)
      ⟨j, (Finset.mem_filter.mp hj).2, fun v hv => by
        rw [hnc]
        refine (hns v hv).trans ?_
        have h7 : δ ^ (ζ / 2) * 4 ≤ 1 := by
          refine le_trans ?_ (G4 δ hδ hl4)
          gcongr
          linarith
        have h8 : δ ^ ζ = δ ^ (ζ / 2) * δ ^ (ζ / 2) := by
          rw [← Real.rpow_add hδ, add_halves]
        have h9 : 0 ≤ δ ^ (ζ / 2) * ((1 / 2) ^ j / δ) ^ 2 := by positivity
        rw [h8]
        nlinarith [mul_le_mul_of_nonneg_right h7 h9]⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans (hsub W hW))
    refine back hδ hδ1 (Nat.cast_nonneg _) (le_max_right _ _) ?_ hcard
    refine le_trans ?_ (G3 δ hδ hl3)
    gcongr

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
