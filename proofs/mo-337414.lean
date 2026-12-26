import OMAStatements.S_mo_337414
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Real

noncomputable section

namespace OMA.P_mo_337414

open OMA.S_mo_337414
open Set Filter Metric Topology Cardinal
open scoped Classical

/-! ### Section 1. Iterated power-set cardinals and local neighborhood-base character -/

private def IterPow : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (IterPow n)

private def kappa (n : ℕ) : Cardinal.{0} := #(IterPow n)

private lemma kappa_zero : kappa 0 = ℵ₀ := mk_nat

private lemma kappa_succ (n : ℕ) : kappa (n + 1) = 2 ^ kappa n := mk_set

private lemma kappa_strictMono : StrictMono kappa :=
  strictMono_nat_of_lt_succ fun n => by
    rw [kappa_succ]
    exact Cardinal.cantor (kappa n)

private lemma kappa_mono : Monotone kappa := kappa_strictMono.monotone

private lemma aleph0_le_kappa (n : ℕ) : ℵ₀ ≤ kappa n := by
  rw [← kappa_zero]
  exact kappa_mono (Nat.zero_le n)

private lemma fun_nat_card_le_kappa_succ (n : ℕ) :
    #(ℕ × ℕ × (IterPow n → ℕ)) ≤ kappa (n + 1) := by
  have hinf : ℵ₀ ≤ kappa n := aleph0_le_kappa n
  have hfun : #(IterPow n → ℕ) ≤ 2 ^ kappa n := by
    rw [mk_pi, prod_const, lift_id, lift_id, mk_nat]
    exact (power_le_power_right hinf).trans_eq (power_self_eq hinf)
  have h2inf : ℵ₀ ≤ 2 ^ kappa n := hinf.trans (Cardinal.cantor (kappa n)).le
  rw [mk_prod, lift_id, lift_id, mk_prod, lift_id, lift_id, mk_nat, kappa_succ]
  calc ℵ₀ * (ℵ₀ * #(IterPow n → ℕ))
      ≤ ℵ₀ * (ℵ₀ * (2 ^ kappa n)) :=
        mul_le_mul_right (mul_le_mul_right hfun ℵ₀) ℵ₀
    _ = ℵ₀ * (2 ^ kappa n) := congrArg (ℵ₀ * ·)
        ((mul_comm ℵ₀ (2 ^ kappa n)).trans (Cardinal.mul_eq_left h2inf h2inf aleph0_pos.ne'))
    _ = 2 ^ kappa n :=
        (mul_comm ℵ₀ (2 ^ kappa n)).trans (Cardinal.mul_eq_left h2inf h2inf aleph0_pos.ne')

/-- `HasBaseLE E q κ` means `nhds q` in `E` admits a neighborhood basis of cardinality `≤ κ`. -/
private def HasBaseLE (E : Type) [TopologicalSpace E] (q : E) (κ : Cardinal.{0}) : Prop :=
  ∃ (ι : Type) (s : ι → Set E), #ι ≤ κ ∧ (nhds q).HasBasis (fun _ : ι => True) s

private lemma hasBaseLE_mono {E : Type} [TopologicalSpace E] {q : E} {κ₁ κ₂ : Cardinal.{0}}
    (h : HasBaseLE E q κ₁) (hle : κ₁ ≤ κ₂) : HasBaseLE E q κ₂ := by
  rcases h with ⟨ι, s, hι, hb⟩
  exact ⟨ι, s, hι.trans hle, hb⟩

private lemma hasBaseLE_of_firstCountable {E : Type} [TopologicalSpace E]
    (q : E) [(nhds q).IsCountablyGenerated] (n : ℕ) : HasBaseLE E q (kappa n) := by
  obtain ⟨s, hs⟩ := (nhds q).exists_antitone_basis
  exact ⟨ℕ, s, by rw [mk_nat]; exact aleph0_le_kappa n, hs.toHasBasis⟩

private lemma hasBaseLE_homeomorph {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (q : E) (κ : Cardinal.{0}) :
    HasBaseLE E q κ ↔ HasBaseLE F (e q) κ := by
  constructor
  · rintro ⟨ι, s, hι, hb⟩
    refine ⟨ι, fun i => e '' s i, hι, ?_⟩
    rw [← e.map_nhds_eq q]
    exact hb.map e
  · rintro ⟨ι, s, hι, hb⟩
    refine ⟨ι, fun i => e.symm '' s i, hι, ?_⟩
    have hq : q = e.symm (e q) := (e.symm_apply_apply q).symm
    rw [hq, ← e.symm.map_nhds_eq (e q)]
    exact hb.map e.symm

private lemma hasBaseLE_open_iff {E : Type} [TopologicalSpace E] {U : Set E} (hU : IsOpen U)
    (q : U) (κ : Cardinal.{0}) :
    HasBaseLE U q κ ↔ HasBaseLE E q.1 κ := by
  constructor
  · rintro ⟨ι, s, hι, hb⟩
    refine ⟨ι, fun i => Subtype.val '' s i, hι, ?_⟩
    refine ⟨fun t => ?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq q, Filter.mem_map, hb.mem_iff]
    simp only [true_and, image_subset_iff]
  · rintro ⟨ι, s, hι, hb⟩
    refine ⟨ι, fun i => Subtype.val ⁻¹' s i, hι, ?_⟩
    rw [nhds_induced]
    exact hb.comap Subtype.val

private lemma hasBaseLE_of_openEmbedding {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} (hf : IsOpenEmbedding f) (q : E) (κ : Cardinal.{0}) :
    HasBaseLE E q κ ↔ HasBaseLE F (f q) κ := by
  constructor
  · rintro ⟨ι, s, hι, hb⟩
    refine ⟨ι, fun i => f '' s i, hι, ?_⟩
    refine ⟨fun t => ?_⟩
    rw [← hf.map_nhds_eq q, Filter.mem_map, hb.mem_iff]
    simp only [true_and, image_subset_iff]
  · rintro ⟨ι, s, hι, hb⟩
    refine ⟨ι, fun i => f ⁻¹' s i, hι, ?_⟩
    rw [hf.isInducing.nhds_eq_comap]
    exact hb.comap f

/-- `IsUnb E q` means every open neighborhood of `q` contains points of arbitrarily large local
character (exceeding `kappa n` for every `n`). -/
private def IsUnb (E : Type) [TopologicalSpace E] (q : E) : Prop :=
  ∀ (n : ℕ) (U : Set E), IsOpen U → q ∈ U → ∃ q' ∈ U, ¬ HasBaseLE E q' (kappa n)

private lemma isUnb_homeomorph {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (q : E) : IsUnb E q ↔ IsUnb F (e q) := by
  constructor
  · intro h n V hV hqV
    obtain ⟨q', hq'U, hnb⟩ := h n (e ⁻¹' V) (hV.preimage e.continuous) hqV
    exact ⟨e q', hq'U, fun hb => hnb ((hasBaseLE_homeomorph e q' (kappa n)).mpr hb)⟩
  · intro h n U hU hqU
    have h1 := h n (e.symm ⁻¹' U) (hU.preimage e.symm.continuous)
      (by simpa using hqU)
    obtain ⟨w, hw, hnb⟩ := h1
    refine ⟨e.symm w, hw, fun hb => hnb ?_⟩
    have := (hasBaseLE_homeomorph e (e.symm w) (kappa n)).mp hb
    simpa using this

private lemma isUnb_of_openEmbedding {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} (hf : IsOpenEmbedding f) (q : E) :
    IsUnb E q ↔ IsUnb F (f q) := by
  constructor
  · intro h n V hV hqV
    obtain ⟨q', hq', hnb⟩ := h n (f ⁻¹' V) (hV.preimage hf.continuous) hqV
    exact ⟨f q', hq', fun hb => hnb ((hasBaseLE_of_openEmbedding hf q' (kappa n)).mpr hb)⟩
  · intro h n U hU hqU
    obtain ⟨w, hw, hnb⟩ := h n (f '' U) (hf.isOpenMap U hU) ⟨q, hqU, rfl⟩
    rcases hw with ⟨q', hq'U, rfl⟩
    exact ⟨q', hq'U, fun hb => hnb ((hasBaseLE_of_openEmbedding hf q' (kappa n)).mp hb)⟩

/-- First singular character stratum: bounded-character points with local character strictly
between `kappa 1` and `kappa 2`. -/
private def Stratum0 (E : Type) [TopologicalSpace E] : Set E :=
  {q : E | ¬ IsUnb E q ∧ ¬ HasBaseLE E q (kappa 1) ∧ HasBaseLE E q (kappa 2)}

private lemma mem_stratum0_homeomorph {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (q : E) : q ∈ Stratum0 E ↔ e q ∈ Stratum0 F := by
  simp only [Stratum0, mem_ofPred_eq, isUnb_homeomorph e, hasBaseLE_homeomorph e]

private lemma mem_stratum0_of_openEmbedding {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} (hf : IsOpenEmbedding f) (q : E) :
    q ∈ Stratum0 E ↔ f q ∈ Stratum0 F := by
  simp only [Stratum0, mem_ofPred_eq, isUnb_of_openEmbedding hf, hasBaseLE_of_openEmbedding hf]

/-! ### Section 2. The pointed 2-dimensional CW complex `(CounterX, x₀)` and `(Bool, false)` -/

private abbrev Plane2 := Fin 2 → ℝ
private abbrev OpenDisk2 := (Metric.ball (0 : Plane2) 1 : Set Plane2)
private abbrev ClosedDisk2 := (Metric.closedBall (0 : Plane2) 1 : Set Plane2)
private abbrev PetalIdx (m : ℕ) := IterPow (3 * m + 1)

/-- The counterexample 2-dimensional CW complex: a closed interval `[0, 1]` (basepoint `0`) with,
for each `m : ℕ`, a bouquet of `kappa (3m + 1)` 2-spheres attached at `z_m = 1 / (m + 2)`. -/
private inductive CounterX : Type
  | base (s : unitInterval)
  | petal (m : ℕ) (γ : PetalIdx m) (u : OpenDisk2)

private def x0 : CounterX := CounterX.base 0

private def zVal (m : ℕ) : unitInterval :=
  ⟨1 / ((m : ℝ) + 2),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩⟩

private lemma zVal_pos (m : ℕ) : (0 : ℝ) < (zVal m).1 := by
  dsimp [zVal]; positivity

private lemma zVal_lt_one (m : ℕ) : (zVal m).1 < 1 := by
  dsimp [zVal]
  rw [div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma zVal_ne_zero (m : ℕ) : zVal m ≠ 0 :=
  fun h => (zVal_pos m).ne' (congrArg Subtype.val h)

private lemma zVal_injective : Function.Injective zVal := by
  intro m₁ m₂ h
  have h1 : (1 : ℝ) / ((m₁ : ℝ) + 2) = 1 / ((m₂ : ℝ) + 2) := congrArg Subtype.val h
  rw [one_div, one_div, inv_inj] at h1
  exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))

private def zPt (m : ℕ) : CounterX := CounterX.base (zVal m)

private lemma zPt_ne_x0 (m : ℕ) : zPt m ≠ x0 := by
  intro h
  exact zVal_ne_zero m (CounterX.base.inj h)

private def cell2Fun (m : ℕ) (γ : PetalIdx m) (v : Plane2) : CounterX :=
  if hv : v ∈ Metric.ball (0 : Plane2) 1 then CounterX.petal m γ ⟨v, hv⟩ else zPt m

private instance instTopCounterX : TopologicalSpace CounterX where
  IsOpen U :=
    IsOpen (CounterX.base ⁻¹' U) ∧
      ∀ (m : ℕ) (γ : PetalIdx m),
        IsOpen ((fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, fun _ _ => isOpen_univ⟩
  isOpen_inter _ _ hU hV :=
    ⟨hU.1.inter hV.1, fun m γ => (hU.2 m γ).inter (hV.2 m γ)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun m γ => ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).2 m γ

private lemma isOpen_counterX_iff (U : Set CounterX) :
    IsOpen U ↔
      IsOpen (CounterX.base ⁻¹' U) ∧
        ∀ (m : ℕ) (γ : PetalIdx m),
          IsOpen ((fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' U) :=
  Iff.rfl

private lemma isClosed_counterX_iff (F : Set CounterX) :
    IsClosed F ↔
      IsClosed (CounterX.base ⁻¹' F) ∧
        ∀ (m : ℕ) (γ : PetalIdx m),
          IsClosed ((fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' F) := by
  rw [← isOpen_compl_iff, isOpen_counterX_iff]
  simp only [preimage_compl, isOpen_compl_iff]

private lemma continuous_base : Continuous CounterX.base :=
  continuous_def.mpr fun _ hU => hU.1

private lemma continuous_cell2_sub (m : ℕ) (γ : PetalIdx m) :
    Continuous (fun v : ClosedDisk2 => cell2Fun m γ v.1) :=
  continuous_def.mpr fun _ hU => hU.2 m γ

private lemma continuousOn_cell2 (m : ℕ) (γ : PetalIdx m) :
    ContinuousOn (cell2Fun m γ) (Metric.closedBall (0 : Plane2) 1) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_cell2_sub m γ)

private lemma isOpenEmbedding_petal (m : ℕ) (γ : PetalIdx m) :
    IsOpenEmbedding (CounterX.petal m γ) := by
  have hinj : Function.Injective (CounterX.petal m γ) := fun _ _ h =>
    (CounterX.petal.inj h).2.2
  have hcont : Continuous (CounterX.petal m γ) := by
    have hsub : Continuous (fun u : OpenDisk2 =>
        (⟨u.1, Metric.ball_subset_closedBall u.2⟩ : ClosedDisk2)) :=
      continuous_subtype_val.subtype_mk _
    have hcomp := (continuous_cell2_sub m γ).comp hsub
    refine hcomp.congr fun u => ?_
    simp only [Function.comp_apply, cell2Fun, dif_pos u.2]
  have hopen : IsOpenMap (CounterX.petal m γ) := by
    intro W hW
    rw [isOpen_counterX_iff]
    refine ⟨?_, fun m' γ' => ?_⟩
    · convert isOpen_empty
      ext s; simp
    · by_cases hm : m' = m
      · subst hm
        by_cases hγ : γ' = γ
        · subst hγ
          have hW' : IsOpen (Subtype.val '' W : Set Plane2) :=
            Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap W hW
          have hpre : (fun v : ClosedDisk2 => cell2Fun m' γ' v.1) ⁻¹' (CounterX.petal m' γ' '' W) =
              Subtype.val ⁻¹' (Subtype.val '' W) := by
            ext ⟨v, hv⟩
            simp only [mem_preimage, mem_image, cell2Fun]
            by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
            · rw [dif_pos hvb]
              constructor
              · rintro ⟨u, hu, heq⟩
                exact ⟨u, hu, congrArg Subtype.val (hinj heq)⟩
              · rintro ⟨u, hu, rfl⟩
                exact ⟨u, hu, rfl⟩
            · rw [dif_neg hvb]
              constructor
              · rintro ⟨u, _, heq⟩; cases heq
              · rintro ⟨u, _, rfl⟩; exact absurd u.2 hvb
          rw [hpre]
          exact hW'.preimage continuous_subtype_val
        · convert isOpen_empty
          ext ⟨v, hv⟩
          simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
            not_and, cell2Fun]
          intro u _ heq
          by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
          · rw [dif_pos hvb] at heq
            exact hγ (eq_of_heq (CounterX.petal.inj heq).2.1).symm
          · rw [dif_neg hvb] at heq; cases heq
      · convert isOpen_empty
        ext ⟨v, hv⟩
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
          not_and, cell2Fun]
        intro u _ heq
        by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
        · rw [dif_pos hvb] at heq
          exact hm (CounterX.petal.inj heq).1.symm
        · rw [dif_neg hvb] at heq; cases heq
  exact .of_continuous_injective_isOpenMap hcont hinj hopen

private lemma counterX_t1 : T1Space CounterX := by
  refine ⟨fun x => ?_⟩
  rw [isClosed_counterX_iff]
  cases x with
  | base s =>
    refine ⟨?_, fun m γ => ?_⟩
    · have : CounterX.base ⁻¹' {CounterX.base s} = {s} := by
        ext t; simp [CounterX.base.injEq]
      rw [this]; exact isClosed_singleton
    · by_cases hs : s = zVal m
      · subst hs
        have : (fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' {CounterX.base (zVal m)} =
            Subtype.val ⁻¹' (Metric.ball (0 : Plane2) 1)ᶜ := by
          ext ⟨v, hv⟩
          simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, cell2Fun, zPt]
          split_ifs with hvb
          · simp [hvb]
          · simp [hvb]
        rw [this]
        exact Metric.isOpen_ball.isClosed_compl.preimage continuous_subtype_val
      · have : (fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' {CounterX.base s} = ∅ := by
          ext ⟨v, hv⟩
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
            cell2Fun, zPt]
          split_ifs
          · intro h; cases h
          · intro h; exact hs (CounterX.base.inj h).symm
        rw [this]; exact isClosed_empty
  | petal m γ u =>
    refine ⟨?_, fun m' γ' => ?_⟩
    · have : CounterX.base ⁻¹' {CounterX.petal m γ u} = ∅ := by ext t; simp
      rw [this]; exact isClosed_empty
    · by_cases hm : m' = m
      · subst hm
        by_cases hγ : γ' = γ
        · subst hγ
          have : (fun v : ClosedDisk2 => cell2Fun m' γ' v.1) ⁻¹' {CounterX.petal m' γ' u} =
              {⟨u.1, Metric.ball_subset_closedBall u.2⟩} := by
            ext ⟨v, hv⟩
            simp only [mem_preimage, mem_singleton_iff, cell2Fun, Subtype.mk.injEq]
            by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
            · rw [dif_pos hvb]
              constructor
              · intro h
                have hu : (⟨v, hvb⟩ : OpenDisk2) = u :=
                  (CounterX.petal.inj h).2.2
                exact congrArg Subtype.val hu
              · rintro rfl; rfl
            · rw [dif_neg hvb]
              exact Iff.intro (fun h => nomatch h)
                (fun h => False.elim (hvb (by rw [h]; exact u.2)))
          rw [this]; exact isClosed_singleton
        · have : (fun v : ClosedDisk2 => cell2Fun m' γ' v.1) ⁻¹' {CounterX.petal m' γ u} = ∅ := by
            ext ⟨v, hv⟩
            simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, cell2Fun]
            split_ifs
            · intro h; exact hγ (eq_of_heq (CounterX.petal.inj h).2.1)
            · intro h; cases h
          rw [this]; exact isClosed_empty
      · have : (fun v : ClosedDisk2 => cell2Fun m' γ' v.1) ⁻¹' {CounterX.petal m γ u} = ∅ := by
          ext ⟨v, hv⟩
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, cell2Fun]
          split_ifs
          · intro h; exact hm (CounterX.petal.inj h).1
          · intro h; cases h
        rw [this]; exact isClosed_empty

private lemma counterX_base_open_of_disjoint (V : Set unitInterval) (hV : IsOpen V)
    (hdisj : ∀ m : ℕ, zVal m ∉ V) : IsOpen (CounterX.base '' V) := by
  rw [isOpen_counterX_iff]
  refine ⟨?_, fun m γ => ?_⟩
  · rwa [preimage_image_eq V fun _ _ => CounterX.base.inj]
  · convert isOpen_empty
    ext ⟨v, hv⟩
    simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and,
      cell2Fun, zPt]
    intro s hs heq
    by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
    · rw [dif_pos hvb] at heq; exact nomatch heq
    · rw [dif_neg hvb] at heq; exact hdisj m ((CounterX.base.inj heq) ▸ hs)

private lemma counterX_base_open_extend (V : Set unitInterval) (hV : IsOpen V) :
    IsOpen (CounterX.base '' V ∪
      ⋃ (m : ℕ) (_ : zVal m ∈ V) (γ : PetalIdx m), range (CounterX.petal m γ)) := by
  rw [isOpen_counterX_iff]
  refine ⟨?_, fun m γ => ?_⟩
  · have : CounterX.base ⁻¹' (CounterX.base '' V ∪
        ⋃ (m : ℕ) (_ : zVal m ∈ V) (γ : PetalIdx m), range (CounterX.petal m γ)) = V := by
      ext s
      simp only [mem_preimage, mem_union, mem_image, CounterX.base.injEq, exists_eq_right,
        mem_iUnion, mem_range, reduceCtorEq, exists_false, or_false]
    rwa [this]
  · by_cases hm : zVal m ∈ V
    · convert isOpen_univ
      ext ⟨v, hv⟩
      simp only [mem_preimage, mem_union, mem_image, mem_iUnion, mem_range, mem_univ, iff_true,
        cell2Fun, zPt]
      by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
      · rw [dif_pos hvb]; exact Or.inr ⟨m, hm, γ, ⟨v, hvb⟩, rfl⟩
      · rw [dif_neg hvb]; exact Or.inl ⟨zVal m, hm, rfl⟩
    · convert isOpen_empty
      ext ⟨v, hv⟩
      simp only [mem_preimage, mem_union, mem_image, mem_iUnion, mem_range, mem_empty_iff_false,
        iff_false, cell2Fun, zPt]
      by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
      · rw [dif_pos hvb]
        rintro (⟨s, _, h⟩ | ⟨m', hm', γ', u, h⟩)
        · cases h
        · exact hm ((CounterX.petal.inj h).1 ▸ hm')
      · rw [dif_neg hvb]
        rintro (⟨s, hs, h⟩ | ⟨m', _, γ', u, h⟩)
        · exact hm ((CounterX.base.inj h) ▸ hs)
        · cases h

private def cell0Map (i : Fin 2) : PartialEquiv (Fin 0 → ℝ) CounterX where
  toFun _ := if i = 0 then CounterX.base 0 else CounterX.base 1
  invFun _ := 0
  source := Metric.ball 0 1
  target := {if i = 0 then CounterX.base 0 else CounterX.base 1}
  map_source' _ _ := mem_singleton _
  map_target' _ _ := Metric.mem_ball_self zero_lt_one
  left_inv' x _ := Subsingleton.elim 0 x
  right_inv' _ hx := (mem_singleton_iff.mp hx).symm

private def clampUnit (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma clampUnit_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (clampUnit r).1 = r := by
  simp [clampUnit, min_eq_right h1, max_eq_right h0]

private def cell1Map : PartialEquiv (Fin 1 → ℝ) CounterX where
  toFun v := CounterX.base (clampUnit ((v 0 + 1) / 2))
  invFun x := match x with
    | CounterX.base s => fun _ => 2 * s.1 - 1
    | CounterX.petal _ _ _ => 0
  source := Metric.ball 0 1
  target := CounterX.base '' {s : unitInterval | 0 < s.1 ∧ s.1 < 1}
  map_source' v hv := by
    have hv' : |v 0| < 1 := by
      simpa [pi_norm_lt_iff zero_lt_one] using hv
    rw [abs_lt] at hv'
    refine ⟨clampUnit ((v 0 + 1) / 2), ?_, rfl⟩
    rw [mem_ofPred_eq, clampUnit_of_mem (by linarith) (by linarith)]
    constructor <;> linarith
  map_target' := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one, Real.norm_eq_abs]
    intro _
    rw [abs_lt]; constructor <;> linarith
  left_inv' v hv := by
    have hv' : |v 0| < 1 := by simpa [pi_norm_lt_iff zero_lt_one] using hv
    rw [abs_lt] at hv'
    funext j
    change 2 * (clampUnit ((v 0 + 1) / 2)).1 - 1 = v j
    rw [Subsingleton.elim j 0, clampUnit_of_mem (by linarith : 0 ≤ (v 0 + 1) / 2) (by linarith)]
    ring
  right_inv' := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    congr 1; apply Subtype.ext
    rw [clampUnit_of_mem (by linarith) (by linarith)]
    ring

private def cell2Map (idx : Σ m : ℕ, PetalIdx m) : PartialEquiv Plane2 CounterX where
  toFun := cell2Fun idx.1 idx.2
  invFun x := match x with
    | CounterX.petal m γ u => if m = idx.1 ∧ HEq γ idx.2 then u.1 else 0
    | CounterX.base _ => 0
  source := Metric.ball 0 1
  target := range (CounterX.petal idx.1 idx.2)
  map_source' v hv := by
    simp only [cell2Fun, dif_pos hv]
    exact mem_range_self _
  map_target' := by
    rintro _ ⟨u, rfl⟩
    simp [u.2]
  left_inv' v hv := by
    simp only [cell2Fun, dif_pos hv, true_and, heq_eq_eq, ↓reduceIte]
  right_inv' := by
    rintro _ ⟨u, rfl⟩
    simp only [cell2Fun, dif_pos u.2, true_and, heq_eq_eq, ↓reduceIte]

private def counterXCell : ℕ → Type
  | 0 => Fin 2
  | 1 => Unit
  | 2 => Σ m : ℕ, PetalIdx m
  | _ + 3 => PEmpty

private def counterXMap : (n : ℕ) → counterXCell n → PartialEquiv (Fin n → ℝ) CounterX
  | 0, i => cell0Map i
  | 1, () => cell1Map
  | 2, idx => cell2Map idx
  | _ + 3, e => e.elim

private lemma cell1_image_closedBall :
    cell1Map '' Metric.closedBall (0 : Fin 1 → ℝ) 1 = range CounterX.base := by
  ext x
  constructor
  · rintro ⟨v, _, rfl⟩; exact mem_range_self _
  · rintro ⟨s, rfl⟩
    refine ⟨fun _ => 2 * s.1 - 1, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
        Real.norm_eq_abs]
      intro _; rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2]
    · change CounterX.base (clampUnit (((2 * s.1 - 1) + 1) / 2)) = CounterX.base s
      congr 1; apply Subtype.ext
      rw [clampUnit_of_mem (by linarith [s.2.1]) (by linarith [s.2.2])]; ring

private instance instCWCounterX : CWComplex (Set.univ : Set CounterX) where
  cell := counterXCell
  map := counterXMap
  source_eq n i := by
    match n, i with
    | 0, _ => rfl
    | 1, () => rfl
    | 2, _ => rfl
    | _ + 3, e => exact e.elim
  continuousOn n i := by
    match n, i with
    | 0, _ => exact continuous_const.continuousOn
    | 1, () =>
      refine (continuous_base.comp ?_).continuousOn
      exact (continuous_const.max (continuous_const.min
        (((continuous_apply 0).add continuous_const).div_const 2))).subtype_mk _
    | 2, idx => exact continuousOn_cell2 idx.1 idx.2
    | _ + 3, e => exact e.elim
  continuousOn_symm n i := by
    match n, i with
    | 0, _ => exact continuous_const.continuousOn
    | 1, () =>
      rw [_root_.continuousOn_iff]
      intro x hx W hW
      rcases hx with ⟨s, hs, rfl⟩
      have hcont_lin : Continuous (fun t : unitInterval => (fun _ : Fin 1 => 2 * t.1 - 1)) :=
        continuous_pi fun _ => (continuous_const.mul continuous_subtype_val).sub continuous_const
      let V : Set unitInterval := (fun t : unitInterval => (fun _ : Fin 1 => 2 * t.1 - 1)) ⁻¹' W
      have hV : IsOpen V := hW.preimage hcont_lin
      let U := CounterX.base '' V ∪
        ⋃ (m : ℕ) (_ : zVal m ∈ V) (γ : PetalIdx m), range (CounterX.petal m γ)
      intro hsW
      refine ⟨U, counterX_base_open_extend V hV, Or.inl ⟨s, hsW, rfl⟩, ?_⟩
      · rintro _ ⟨hU, t, _, rfl⟩
        rcases hU with ⟨t', ht', heq⟩ | hpet
        · cases CounterX.base.inj heq
          exact ht'
        · simp only [mem_iUnion, mem_range, reduceCtorEq, exists_false] at hpet
    | 2, idx =>
      have hemb := isOpenEmbedding_petal idx.1 idx.2
      rw [_root_.continuousOn_iff]
      intro x hx W hW
      rcases hx with ⟨u, rfl⟩
      have hWu : IsOpen (Subtype.val ⁻¹' W : Set OpenDisk2) :=
        hW.preimage continuous_subtype_val
      intro huW
      have hsymm : ∀ u₀ : OpenDisk2,
          (counterXMap 2 idx).symm (CounterX.petal idx.1 idx.2 u₀) = u₀.1 := fun u₀ => by
        show (if idx.1 = idx.1 ∧ HEq idx.2 idx.2 then u₀.1 else 0) = u₀.1; simp
      refine ⟨CounterX.petal idx.1 idx.2 '' (Subtype.val ⁻¹' W), hemb.isOpenMap _ hWu,
        ⟨u, by show u.1 ∈ W; rwa [← hsymm u], rfl⟩, ?_⟩
      rintro _ ⟨⟨u', hu', rfl⟩, _⟩
      show (counterXMap 2 idx).symm (CounterX.petal idx.1 idx.2 u') ∈ W
      rw [hsymm u']; exact hu'
    | _ + 3, e => exact e.elim
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    match n₁, i₁, n₂, i₂ with
    | 0, (j₁ : Fin 2), 0, (j₂ : Fin 2) =>
      rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, h₂⟩
      change (if j₂ = 0 then CounterX.base 0 else CounterX.base 1) =
        (if j₁ = 0 then CounterX.base 0 else CounterX.base 1) at h₂
      apply hne; refine Sigma.ext rfl (heq_of_eq ?_)
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exfalso; simpa using CounterX.base.inj h₂
      · exfalso; simpa using CounterX.base.inj h₂
      · rfl
    | 0, (j : Fin 2), 1, () =>
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases (cell1Map.image_source_eq_target ▸ hx₂) with ⟨s, ⟨hs0, hs1⟩, heq⟩
      change CounterX.base s = (if j = 0 then CounterX.base 0 else CounterX.base 1) at heq
      by_cases hj : j = 0
      · rw [if_pos hj] at heq
        have h0 : s.1 = 0 := congrArg Subtype.val (CounterX.base.inj heq); linarith
      · rw [if_neg hj] at heq
        have h0 : s.1 = 1 := congrArg Subtype.val (CounterX.base.inj heq); linarith
    | 1, (), 0, (j : Fin 2) =>
      rcases hx₂ with ⟨_, _, rfl⟩
      rcases (cell1Map.image_source_eq_target ▸ hx₁) with ⟨s, ⟨hs0, hs1⟩, heq⟩
      change CounterX.base s = (if j = 0 then CounterX.base 0 else CounterX.base 1) at heq
      by_cases hj : j = 0
      · rw [if_pos hj] at heq
        have h0 : s.1 = 0 := congrArg Subtype.val (CounterX.base.inj heq); linarith
      · rw [if_neg hj] at heq
        have h0 : s.1 = 1 := congrArg Subtype.val (CounterX.base.inj heq); linarith
    | 1, (), 1, () => exact hne rfl
    | 0, (j : Fin 2), 2, idx =>
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases ((cell2Map idx).image_source_eq_target ▸ hx₂) with ⟨u, heq⟩
      change CounterX.petal idx.1 idx.2 u =
        (if j = 0 then CounterX.base 0 else CounterX.base 1) at heq
      by_cases hj : j = 0
      · rw [if_pos hj] at heq; exact nomatch heq
      · rw [if_neg hj] at heq; exact nomatch heq
    | 2, idx, 0, (j : Fin 2) =>
      rcases hx₂ with ⟨_, _, rfl⟩
      rcases ((cell2Map idx).image_source_eq_target ▸ hx₁) with ⟨u, heq⟩
      change CounterX.petal idx.1 idx.2 u =
        (if j = 0 then CounterX.base 0 else CounterX.base 1) at heq
      by_cases hj : j = 0
      · rw [if_pos hj] at heq; exact nomatch heq
      · rw [if_neg hj] at heq; exact nomatch heq
    | 1, (), 2, idx =>
      rcases (cell1Map.image_source_eq_target ▸ hx₁) with ⟨_, _, rfl⟩
      rcases ((cell2Map idx).image_source_eq_target ▸ hx₂) with ⟨_, e₂⟩; exact nomatch e₂
    | 2, idx, 1, () =>
      rcases (cell1Map.image_source_eq_target ▸ hx₂) with ⟨_, _, rfl⟩
      rcases ((cell2Map idx).image_source_eq_target ▸ hx₁) with ⟨_, e₁⟩; exact nomatch e₁
    | 2, ⟨m₁, γ₁⟩, 2, ⟨m₂, γ₂⟩ =>
      rcases ((cell2Map ⟨m₁, γ₁⟩).image_source_eq_target ▸ hx₁) with ⟨u₁, rfl⟩
      rcases ((cell2Map ⟨m₂, γ₂⟩).image_source_eq_target ▸ hx₂) with ⟨u₂, e₂⟩
      rcases CounterX.petal.inj e₂ with ⟨rfl, hγ, _⟩
      cases eq_of_heq hγ
      exact hne rfl
    | _ + 3, e, _, _ => exact e.elim
    | 0, _, _ + 3, e => exact e.elim
    | 1, _, _ + 3, e => exact e.elim
    | 2, _, _ + 3, e => exact e.elim
  mapsTo' n i := by
    match n, i with
    | 0, _ =>
      refine ⟨fun _ => ∅, fun v hv => ?_⟩
      rw [Subsingleton.elim v 0, Metric.mem_sphere, dist_self] at hv; norm_num at hv
    | 1, () =>
      let I1 : (m : ℕ) → Finset (counterXCell m)
        | 0 => ({0, 1} : Finset (Fin 2))
        | _ + 1 => ∅
      refine ⟨I1, fun v hv => ?_⟩
      have hv1 : |v 0| = 1 := by
        simp only [Metric.mem_sphere, dist_zero_right] at hv
        have hle : |v 0| ≤ 1 := by
          rw [← Real.norm_eq_abs, ← hv]; exact norm_le_pi_norm v 0
        have hge : 1 ≤ |v 0| := by
          rw [← hv, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
          intro j; fin_cases j; exact le_rfl
        exact le_antisymm hle hge
      rcases eq_or_eq_neg_of_abs_eq hv1 with hpos | hneg
      · refine mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, mem_iUnion₂.mpr
          ⟨(1 : Fin 2), by show (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)); simp, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
        change CounterX.base 1 = CounterX.base (clampUnit ((v 0 + 1) / 2))
        rw [hpos]; congr 1; apply Subtype.ext
        symm; exact (clampUnit_of_mem (by norm_num) (by norm_num)).trans (by norm_num)
      · refine mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, mem_iUnion₂.mpr
          ⟨(0 : Fin 2), by show (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)); simp, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
        change CounterX.base 0 = CounterX.base (clampUnit ((v 0 + 1) / 2))
        rw [hneg]; congr 1; apply Subtype.ext
        symm; exact clampUnit_of_mem (by norm_num) (by norm_num) |>.trans (by norm_num)
    | 2, idx =>
      let I2 : (m : ℕ) → Finset (counterXCell m)
        | 1 => ({()} : Finset Unit)
        | 0 => ∅
        | _ + 2 => ∅
      refine ⟨I2, fun v hv => ?_⟩
      have hnb : v ∉ Metric.ball (0 : Plane2) 1 := by
        rw [Metric.mem_sphere] at hv; rw [Metric.mem_ball, hv]; exact lt_irrefl _
      refine mem_iUnion₂.mpr ⟨1, by omega, mem_iUnion₂.mpr ⟨(), by show () ∈ ({()} : Finset Unit); simp, ?_⟩⟩
      change cell2Fun idx.1 idx.2 v ∈ cell1Map '' Metric.closedBall 0 1
      rw [cell1_image_closedBall, cell2Fun, dif_neg hnb]
      exact mem_range_self _
    | _ + 3, e => exact e.elim
  closed' A _ hA := by
    rw [isClosed_counterX_iff]
    refine ⟨?_, fun m γ => ?_⟩
    · have h1 : IsClosed (A ∩ range CounterX.base) := by
        rw [← cell1_image_closedBall]; exact hA 1 ()
      have hpre : CounterX.base ⁻¹' A = CounterX.base ⁻¹' (A ∩ range CounterX.base) := by
        ext s; simp
      rw [hpre]; exact h1.preimage continuous_base
    · have h2 : IsClosed (A ∩ cell2Fun m γ '' Metric.closedBall 0 1) := hA 2 ⟨m, γ⟩
      have hpre : (fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' A =
          (fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹'
            (A ∩ cell2Fun m γ '' Metric.closedBall 0 1) := by
        ext ⟨v, hv⟩
        exact ⟨fun h => ⟨h, v, hv, rfl⟩, fun h => h.1⟩
      rw [hpre]; exact h2.preimage (continuous_cell2_sub m γ)
  union' := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    cases x with
    | base s =>
      refine ⟨1, (), ?_⟩
      change CounterX.base s ∈ cell1Map '' Metric.closedBall 0 1
      rw [cell1_image_closedBall]; exact mem_range_self s
    | petal m γ u =>
      refine ⟨2, ⟨m, γ⟩, u.1, Metric.ball_subset_closedBall u.2, ?_⟩
      change cell2Fun m γ u.1 = CounterX.petal m γ u
      exact dif_pos u.2

private lemma isZeroCell_x0 : IsZeroCell CounterX x0 := ⟨(0 : Fin 2), rfl⟩

private lemma counterX_punct_pathConnected :
    IsPathConnected ({x : CounterX | x ≠ x0}) := by
  refine ⟨CounterX.base 1, by intro h; simpa using CounterX.base.inj h, ?_⟩
  intro x hx
  have join_base : ∀ s : unitInterval, s ≠ 0 →
      JoinedIn {y : CounterX | y ≠ x0} (CounterX.base 1) (CounterX.base s) := by
    intro s hs
    have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs (Subtype.ext h.symm))
    let f : unitInterval → CounterX := fun t =>
      CounterX.base ⟨(1 - t.1) * 1 + t.1 * s.1,
        ⟨by nlinarith [t.2.1, t.2.2, s.2.1], by nlinarith [t.2.1, t.2.2, s.2.2]⟩⟩
    have hf : Continuous f := continuous_base.comp
      (((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _)
    refine ⟨{ toFun := f, continuous_toFun := hf,
              source' := by change CounterX.base ⟨_, _⟩ = _; congr 1; ext; norm_num,
              target' := by change CounterX.base ⟨_, _⟩ = _; congr 1; ext; simp }, ?_⟩
    intro t heq
    have h0 : (1 - t.1) * 1 + t.1 * s.1 = 0 := congrArg Subtype.val (CounterX.base.inj heq)
    have h1 : 0 ≤ (1 - t.1) * 1 := by nlinarith [t.2.2]
    have h2 : 0 ≤ t.1 * s.1 := mul_nonneg t.2.1 hspos.le
    by_cases ht0 : t.1 = 0
    · linarith
    · have : 0 < t.1 * s.1 := mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) hspos
      linarith
  cases x with
  | base s =>
    exact join_base s (fun hs => hx (by rw [hs]; rfl))
  | petal m γ u =>
    refine (join_base (zVal m) (zVal_ne_zero m)).trans ?_
    let v₁ : Plane2 := fun _ => 1
    let g : unitInterval → ClosedDisk2 := fun t =>
      ⟨(1 - t.1) • v₁ + t.1 • u.1, by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have huj : ‖u.1 j‖ < 1 := by
          have := u.2; rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one] at this
          exact this j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₁, Real.norm_eq_abs] at huj ⊢
        rw [abs_lt] at huj; rw [abs_le]
        constructor <;> nlinarith [t.2.1, t.2.2]⟩
    have hg : Continuous g :=
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)).subtype_mk _
    have hsrc : cell2Fun m γ (g 0).1 = zPt m := by
      have hnb : (g 0).1 ∉ Metric.ball (0 : Plane2) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; intro hlt
        have h0 := (pi_norm_lt_iff zero_lt_one).mp hlt 0
        simp [g, v₁] at h0
      exact dif_neg hnb
    have hdst : cell2Fun m γ (g 1).1 = CounterX.petal m γ u := by
      have heq : (g 1).1 = u.1 := by ext j; simp [g]
      rw [heq]; exact dif_pos u.2
    refine ⟨{ toFun := fun t => cell2Fun m γ (g t).1,
              continuous_toFun := (continuous_cell2_sub m γ).comp hg,
              source' := hsrc, target' := hdst }, ?_⟩
    intro t
    change cell2Fun m γ (g t).1 ≠ x0
    simp only [cell2Fun]
    split_ifs
    · intro h; cases h
    · exact zPt_ne_x0 m

/-- `Bool` with the discrete topology is a `0`-dimensional CW complex with `0`-cell `false`. -/
private def boolCellMap (b : Bool) : PartialEquiv (Fin 0 → ℝ) Bool where
  toFun _ := b
  invFun _ := 0
  source := Metric.ball 0 1
  target := {b}
  map_source' _ _ := mem_singleton b
  map_target' _ _ := Metric.mem_ball_self zero_lt_one
  left_inv' x _ := Subsingleton.elim 0 x
  right_inv' _ hx := (mem_singleton_iff.mp hx).symm

private instance instCWBool : CWComplex (Set.univ : Set Bool) where
  cell n := match n with | 0 => Bool | _ + 1 => PEmpty
  map n := match n with | 0 => boolCellMap | _ + 1 => fun e => e.elim
  source_eq n i := by cases n with | zero => rfl | succ _ => exact i.elim
  continuousOn n i := by
    cases n with | zero => exact continuous_const.continuousOn | succ _ => exact i.elim
  continuousOn_symm n i := by
    cases n with | zero => exact continuous_const.continuousOn | succ _ => exact i.elim
  pairwiseDisjoint' := by
    rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
    cases n₁ with
    | succ _ => exact i₁.elim
    | zero =>
      cases n₂ with
      | succ _ => exact i₂.elim
      | zero =>
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
        exact hne (by congr 1; exact h.symm)
  mapsTo' n i := by
    cases n with
    | succ _ => exact i.elim
    | zero =>
      refine ⟨fun _ => ∅, fun v hv => ?_⟩
      rw [Subsingleton.elim v 0, Metric.mem_sphere, dist_self] at hv; norm_num at hv
  closed' _ _ _ := isClosed_discrete _
  union' := by
    ext b; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨0, b, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

private lemma isZeroCell_false : IsZeroCell Bool false := ⟨false, rfl⟩

/-! ### Section 3. Local cardinal character of `CounterX × (0, 1)` -/

private abbrev OpenI := (Set.Ioo (0 : ℝ) 1 : Set ℝ)

private lemma openI_nonempty : Nonempty OpenI :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

private lemma openI_pathConnected : IsPathConnected (Set.univ : Set OpenI) := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, trivial, ?_⟩
  rintro ⟨y, hy0, hy1⟩ _
  refine ⟨{ toFun := fun t => ⟨(1 - t.1) * (1 / 2) + t.1 * y,
              ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩⟩
            continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul
              continuous_const).add (continuous_subtype_val.mul continuous_const)).subtype_mk _
            source' := by apply Subtype.ext; norm_num
            target' := by apply Subtype.ext; show (1 - (1 : ℝ)) * (1 / 2) + 1 * y = y; ring }, fun _ => trivial⟩

private instance instPathConnOpenI : PathConnectedSpace OpenI :=
  pathConnectedSpace_iff_univ.mpr openI_pathConnected

private lemma hasBaseLE_petal (m : ℕ) (γ : PetalIdx m) (u : OpenDisk2) (t : OpenI) (n : ℕ) :
    HasBaseLE (CounterX × OpenI) (CounterX.petal m γ u, t) (kappa n) := by
  have hemb : IsOpenEmbedding (Prod.map (CounterX.petal m γ) (id : OpenI → OpenI)) :=
    (isOpenEmbedding_petal m γ).prodMap .id
  exact (hasBaseLE_of_openEmbedding hemb (u, t) (kappa n)).mp (hasBaseLE_of_firstCountable (u, t) n)

private lemma exists_isol_zVal {s : unitInterval} (hs0 : s ≠ 0) (hsz : ∀ m : ℕ, s ≠ zVal m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, |(zVal m).1 - s.1| ≥ δ := by
  have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s.1)
  have hfar : ∀ m ≥ N, |(zVal m).1 - s.1| ≥ s.1 / 2 := by
    intro m hm
    have hm1 : (2 : ℝ) / s.1 < (m : ℝ) + 2 :=
      lt_of_lt_of_le hN (by linarith [show (N : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
    have hzm : (zVal m).1 < s.1 / 2 := by
      dsimp [zVal]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hspos).mp hm1
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  let S : Finset ℕ := Finset.range N
  by_cases hS : S.Nonempty
  · obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image (fun m => |(zVal m).1 - s.1|) hS
    have hpos₀ : 0 < |(zVal m₀).1 - s.1| :=
      abs_pos.mpr (sub_ne_zero.mpr fun h => hsz m₀ (Subtype.ext h.symm))
    refine ⟨min (s.1 / 2) |(zVal m₀).1 - s.1|, lt_min (half_pos hspos) hpos₀, fun m => ?_⟩
    by_cases hm : m < N
    · exact (min_le_right _ _).trans (hmin m (Finset.mem_range.mpr hm))
    · exact (min_le_left _ _).trans (hfar m (le_of_not_gt hm))
  · refine ⟨s.1 / 2, half_pos hspos, fun m => hfar m ?_⟩
    by_contra hlt
    exact hS ⟨m, Finset.mem_range.mpr (lt_of_not_ge hlt)⟩

private lemma hasBaseLE_base_reg {s : unitInterval} (hs0 : s ≠ 0) (hsz : ∀ m : ℕ, s ≠ zVal m)
    (t : OpenI) (n : ℕ) :
    HasBaseLE (CounterX × OpenI) (CounterX.base s, t) (kappa n) := by
  obtain ⟨δ, hδ, hisol⟩ := exists_isol_zVal hs0 hsz
  let V : Set unitInterval := {r : unitInterval | |r.1 - s.1| < δ}
  have hV : IsOpen V :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
  have hdisj : ∀ m : ℕ, zVal m ∉ V := fun m hm => not_lt_of_ge (hisol m) hm
  have hU : IsOpen (CounterX.base '' V) := counterX_base_open_of_disjoint V hV hdisj
  have hemb : IsOpenEmbedding (fun r : V => CounterX.base r.1) := by
    refine .of_continuous_injective_isOpenMap (continuous_base.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (CounterX.base.inj h)) ?_
    intro W hW
    have hWV : IsOpen (Subtype.val '' W : Set unitInterval) :=
      hV.isOpenEmbedding_subtypeVal.isOpenMap W hW
    have heq : (fun r : V => CounterX.base r.1) '' W = CounterX.base '' (Subtype.val '' W) := by
      ext x; simp
    rw [heq]
    exact counterX_base_open_of_disjoint _ hWV fun m ⟨r, _, hr⟩ => hdisj m (hr ▸ r.2)
  have hpemb : IsOpenEmbedding (Prod.map (fun r : V => CounterX.base r.1) (id : OpenI → OpenI)) :=
    hemb.prodMap .id
  have hsV : s ∈ V := by simp [V, hδ]
  have hfc : HasBaseLE (V × OpenI) (⟨s, hsV⟩, t) (kappa n) :=
    hasBaseLE_of_firstCountable ((⟨s, hsV⟩ : V), t) n
  exact (hasBaseLE_of_openEmbedding hpemb ((⟨s, hsV⟩ : V), t) (kappa n)).mp hfc

private lemma not_hasBaseLE_zPt (m : ℕ) (t : OpenI) :
    ¬ HasBaseLE (CounterX × OpenI) (zPt m, t) (kappa (3 * m + 1)) := by
  rintro ⟨ι, s, hι, hb⟩
  obtain ⟨f⟩ : Nonempty (ι ↪ PetalIdx m) := Cardinal.le_mk_iff_exists_set.mp hι |> fun ⟨S, hS⟩ =>
    ⟨(Classical.choice (Cardinal.eq.mp hS.symm)).toEmbedding.trans (Function.Embedding.subtype _)⟩
  have hex : ∀ i : ι, ∃ u : OpenDisk2, (CounterX.petal m (f i) u, t) ∈ s i := by
    intro i
    have hmem : s i ∈ nhds (zPt m, t) := hb.mem_of_mem trivial
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, W, hW, hUW⟩
    rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀open, hzU₀⟩
    let v₁ : ClosedDisk2 := ⟨fun _ => 1, by
      simp [Metric.mem_closedBall, dist_zero_right]⟩
    have hv₁ : v₁ ∈ (fun v : ClosedDisk2 => cell2Fun m (f i) v.1) ⁻¹' U₀ := by
      have hnb : v₁.1 ∉ Metric.ball (0 : Plane2) 1 := by
        simp [v₁, Metric.mem_ball, dist_zero_right]
      show cell2Fun m (f i) v₁.1 ∈ U₀
      rw [cell2Fun, dif_neg hnb]; exact hzU₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU₀open.2 m (f i)) v₁ hv₁
    let r : ℝ := max 0 (1 - ε / 2)
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
    let u : OpenDisk2 := ⟨fun _ => r, by
      simp [Metric.mem_ball, dist_zero_right, abs_of_nonneg hr0, hr1]⟩
    have hdist : dist (⟨u.1, Metric.ball_subset_closedBall u.2⟩ : ClosedDisk2) v₁ < ε := by
      change ‖u.1 - v₁.1‖ < ε
      rw [pi_norm_lt_iff hε]
      intro j
      simp only [u, v₁, Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_of_nonpos (by linarith)]
      have : 1 - ε / 2 ≤ r := le_max_right _ _
      linarith
    have huU₀ : cell2Fun m (f i) u.1 ∈ U₀ := hball hdist
    simp only [cell2Fun, dif_pos u.2] at huU₀
    exact ⟨u, hUW ⟨hU₀U huU₀, mem_of_mem_nhds hW⟩⟩
  choose u hu using hex
  let F : Set CounterX := range fun i : ι => CounterX.petal m (f i) (u i)
  have hFclosed : IsClosed F := by
    rw [isClosed_counterX_iff]
    refine ⟨?_, fun m' γ' => ?_⟩
    · convert isClosed_empty
      ext r; simp [F]
    · by_cases hex_i : ∃ i : ι, m' = m ∧ HEq γ' (f i)
      · rcases hex_i with ⟨i₀, rfl, hγ'⟩
        cases eq_of_heq hγ'
        have hsing : (fun v : ClosedDisk2 => cell2Fun m' (f i₀) v.1) ⁻¹' F =
            {⟨(u i₀).1, Metric.ball_subset_closedBall (u i₀).2⟩} := by
          ext ⟨v, hv⟩
          simp only [mem_preimage, F, mem_range, mem_singleton_iff, Subtype.mk.injEq, cell2Fun]
          by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
          · rw [dif_pos hvb]
            constructor
            · rintro ⟨i, heq⟩
              have hfi : f i = f i₀ := eq_of_heq (CounterX.petal.inj heq).2.1
              cases f.injective hfi
              exact (congrArg Subtype.val ((CounterX.petal.inj heq).2.2)).symm
            · rintro rfl; exact ⟨i₀, rfl⟩
          · rw [dif_neg hvb]
            exact Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun h => False.elim (hvb (by rw [h]; exact (u i₀).2)))
        rw [hsing]; exact isClosed_singleton
      · convert isClosed_empty
        ext ⟨v, hv⟩
        simp only [mem_preimage, F, mem_range, mem_empty_iff_false, iff_false, not_exists,
          cell2Fun]
        intro i heq
        split_ifs at heq
        · exact hex_i ⟨i, (CounterX.petal.inj heq).1.symm, (CounterX.petal.inj heq).2.1.symm⟩
        · cases heq
  have hzG : zPt m ∈ Fᶜ := by
    rintro ⟨i, h⟩; cases h
  have hGnhds : Fᶜ ×ˢ (Set.univ : Set OpenI) ∈ nhds (zPt m, t) :=
    (hFclosed.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hzG, trivial⟩
  obtain ⟨i, _, hsub⟩ := hb.mem_iff.mp hGnhds
  exact (hsub (hu i)).1 ⟨i, rfl⟩

private lemma zVal_isol (m : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ k : ℕ, k ≠ m → |(zVal k).1 - (zVal m).1| ≥ δ₀ := by
  let d : ℝ := 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3))
  have hd : 0 < d := by positivity
  refine ⟨d, hd, fun k hkm => ?_⟩
  dsimp [zVal, d]
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rcases Nat.lt_or_gt_of_ne hkm with hlt | hgt
  · have hkle : (k : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      linarith
    have hdiff : 1 / ((k : ℝ) + 2) - 1 / ((m : ℝ) + 2) ≥
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) :=
      sub_le_sub_right (one_div_le_one_div_of_le (by positivity) hkle) _
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [abs_of_nonneg (le_trans (sub_nonneg.mpr
      (one_div_le_one_div_of_le hpos (by linarith))) hdiff)]
    refine le_trans ?_ hdiff
    have hsd : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      field_simp; ring
    rw [hsd]
    exact one_div_le_one_div_of_le (mul_pos hpos hm2) (by nlinarith)
  · have hkge : (m : ℝ) + 3 ≤ (k : ℝ) + 2 := by
      have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      linarith
    have hdiff : 1 / ((m : ℝ) + 2) - 1 / ((k : ℝ) + 2) ≥
        1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) :=
      sub_le_sub_left (one_div_le_one_div_of_le hm3 hkge) _
    have hsub : 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) =
        1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
      field_simp; ring
    rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith [hsub])]
    linarith [hsub]

private lemma hasBaseLE_zPt (m : ℕ) (t : OpenI) :
    HasBaseLE (CounterX × OpenI) (zPt m, t) (kappa (3 * m + 2)) := by
  obtain ⟨δ₀, hδ₀, hisol⟩ := zVal_isol m
  let famX : ℕ × (PetalIdx m → ℕ) → Set CounterX := fun ⟨k, g⟩ =>
    CounterX.base '' {s : unitInterval | |s.1 - (zVal m).1| < min δ₀ (1 / ((k : ℝ) + 1))} ∪
      ⋃ γ : PetalIdx m, CounterX.petal m γ ''
        {u : OpenDisk2 | 1 - 1 / ((g γ : ℝ) + 1) < ‖u.1‖}
  have hfamX_open : ∀ p, IsOpen (famX p) := by
    rintro ⟨k, g⟩
    rw [isOpen_counterX_iff]
    refine ⟨?_, fun m' γ' => ?_⟩
    · have : CounterX.base ⁻¹' famX ⟨k, g⟩ =
          {s : unitInterval | |s.1 - (zVal m).1| < min δ₀ (1 / ((k : ℝ) + 1))} := by
        ext s
        simp only [famX, mem_preimage, mem_union, mem_image, CounterX.base.injEq, exists_eq_right,
          mem_iUnion, reduceCtorEq, and_false, exists_false, or_false]
      rw [this]
      exact isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
    · by_cases hm : m' = m
      · subst hm
        have hpre : (fun v : ClosedDisk2 => cell2Fun m' γ' v.1) ⁻¹' famX ⟨k, g⟩ =
            {v : ClosedDisk2 | 1 - 1 / ((g γ' : ℝ) + 1) < ‖v.1‖} := by
          ext ⟨v, hv⟩
          simp only [famX, mem_preimage, mem_union, mem_image, mem_iUnion, mem_ofPred_eq,
            cell2Fun, zPt]
          by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
          · rw [dif_pos hvb]
            constructor
            · rintro (⟨_, _, h⟩ | ⟨γ, u, hu, h⟩)
              · cases h
              · have hγ : γ = γ' := eq_of_heq (CounterX.petal.inj h).2.1
                subst hγ
                have hu' : u = ⟨v, hvb⟩ := (CounterX.petal.inj h).2.2
                subst hu'; exact hu
            · intro hlt
              exact Or.inr ⟨γ', ⟨v, hvb⟩, hlt, rfl⟩
          · rw [dif_neg hvb]
            have hnorm1 : 1 ≤ ‖v‖ := by
              simpa [Metric.mem_ball, dist_zero_right] using hvb
            have hpos : (0 : ℝ) < 1 / ((g γ' : ℝ) + 1) := by positivity
            have hposk : (0 : ℝ) < min δ₀ (1 / ((k : ℝ) + 1)) := lt_min hδ₀ (by positivity)
            refine ⟨fun _ => by linarith, fun _ => Or.inl ⟨zVal m', by simpa using hposk, rfl⟩⟩
        rw [hpre]
        exact isOpen_lt continuous_const continuous_subtype_val.norm
      · convert isOpen_empty
        ext ⟨v, hv⟩
        simp only [famX, mem_preimage, mem_union, mem_image, mem_iUnion, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, cell2Fun, zPt]
        by_cases hvb : v ∈ Metric.ball (0 : Plane2) 1
        · rw [dif_pos hvb]
          rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩)
          · cases h
          · exact hm (CounterX.petal.inj h).1.symm
        · rw [dif_neg hvb]
          rintro (⟨s, hs, h⟩ | ⟨_, _, _, h⟩)
          · cases CounterX.base.inj h
            exact not_lt_of_ge (hisol m' hm) (lt_of_lt_of_le hs (min_le_left _ _))
          · cases h
  have hfamX_mem : ∀ p, zPt m ∈ famX p := fun ⟨k, _⟩ =>
    Or.inl ⟨zVal m, by show |(zVal m).1 - (zVal m).1| < _; rw [sub_self, abs_zero]; exact lt_min hδ₀ (by positivity), rfl⟩
  have hfamX_sub : ∀ U : Set CounterX, IsOpen U → zPt m ∈ U → ∃ p, famX p ⊆ U := by
    intro U hU hzU
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hU.1 (zVal m) hzU
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε₁)
    have hklt : 1 / ((k : ℝ) + 1) < ε₁ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε₁).mp hk
      linarith
    have hγex : ∀ γ : PetalIdx m, ∃ n : ℕ, ∀ u : OpenDisk2,
        1 - 1 / ((n : ℝ) + 1) < ‖u.1‖ → CounterX.petal m γ u ∈ U := by
      intro γ
      let W : Set ClosedDisk2 := (fun v : ClosedDisk2 => cell2Fun m γ v.1) ⁻¹' U
      have hW : IsOpen W := hU.2 m γ
      by_contra hno
      push Not at hno
      choose u hu_gt hu_not using hno
      have hseq_in : ∀ n, (⟨(u n).1, Metric.ball_subset_closedBall (u n).2⟩ : ClosedDisk2) ∈ Wᶜ := by
        intro n hn
        apply hu_not n
        have : cell2Fun m γ (u n).1 ∈ U := hn
        simpa [cell2Fun, dif_pos (u n).2] using this
      have : CompactSpace ClosedDisk2 :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane2) 1)
      obtain ⟨v₀, hv₀W, φ, hφmono, hφtend⟩ :=
        hW.isClosed_compl.isCompact.tendsto_subseq hseq_in
      have hval_tend : Tendsto (fun n => (u (φ n)).1) atTop (nhds v₀.1) :=
        Filter.Tendsto.comp (g := (Subtype.val : ClosedDisk2 → Plane2))
          (continuous_subtype_val.tendsto v₀) hφtend
      have hnorm_tend : Tendsto (fun n => ‖(u (φ n)).1‖) atTop (nhds ‖v₀.1‖) :=
        (continuous_norm.tendsto v₀.1).comp hval_tend
      have hle1 : ‖v₀.1‖ ≤ 1 := by
        have hv2 : v₀.1 ∈ Metric.closedBall (0 : Plane2) 1 := v₀.2
        rwa [Metric.mem_closedBall, dist_zero_right] at hv2
      have hge1 : 1 ≤ ‖v₀.1‖ := by
        have hlhs : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((φ n : ℝ) + 1)) atTop (nhds 1) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (nhds 0) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
            refine ⟨K, fun n hn => ?_⟩
            rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).mp hK
            have hKn : (K : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast le_trans hn (hφmono.id_le n)
            nlinarith
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        exact le_of_tendsto_of_tendsto hlhs hnorm_tend
          (Filter.Eventually.of_forall fun n => (hu_gt (φ n)).le)
      have hv₀_not_ball : v₀.1 ∉ Metric.ball (0 : Plane2) 1 := by
        simp [Metric.mem_ball, dist_zero_right, hge1]
      apply hv₀W
      show cell2Fun m γ v₀.1 ∈ U
      rw [cell2Fun, dif_neg hv₀_not_ball]; exact hzU
    choose g hg using hγex
    refine ⟨⟨k, g⟩, ?_⟩
    rintro _ (⟨s, hs, rfl⟩ | hpet)
    · apply hb₁
      exact lt_of_lt_of_le hs (min_le_right _ _) |>.trans hklt
    · simp only [mem_iUnion, mem_image] at hpet
      rcases hpet with ⟨γ, u, hu, rfl⟩
      exact hg γ u hu
  let ι := ℕ × ℕ × (PetalIdx m → ℕ)
  let fam : ι → Set (CounterX × OpenI) := fun ⟨j, k, g⟩ =>
    famX ⟨k, g⟩ ×ˢ {r : OpenI | |r.1 - t.1| < 1 / ((j : ℝ) + 1)}
  refine ⟨ι, fam, fun_nat_card_le_kappa_succ (3 * m + 1), ⟨fun S => ?_⟩⟩
  simp only [true_and]
  constructor
  · intro hS
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hS
    rcases hS with ⟨U, hU, W, hW, hUW⟩
    rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀open, hzU₀⟩
    obtain ⟨⟨k, g⟩, hkg⟩ := hfamX_sub U₀ hU₀open hzU₀
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε₂)
    have hjlt : 1 / ((j : ℝ) + 1) < ε₂ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε₂).mp hj
      linarith
    refine ⟨⟨j, k, g⟩, fun ⟨x, r⟩ ⟨hx, hr⟩ => hUW ⟨hU₀U (hkg hx), hb₂ (lt_trans hr hjlt)⟩⟩
  · rintro ⟨⟨j, k, g⟩, hsub⟩
    refine Filter.mem_of_superset ?_ hsub
    refine ((hfamX_open ⟨k, g⟩).prod ?_).mem_nhds ⟨hfamX_mem ⟨k, g⟩, by simp; positivity⟩
    exact isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const

private lemma isUnb_prod_iff (x : CounterX) (t : OpenI) :
    IsUnb (CounterX × OpenI) (x, t) ↔ x = x0 := by
  constructor
  · intro hunb
    cases x with
    | petal m γ u =>
      exfalso
      let U := range (CounterX.petal m γ) ×ˢ (Set.univ : Set OpenI)
      have hU : IsOpen U := (isOpenEmbedding_petal m γ).isOpen_range.prod isOpen_univ
      obtain ⟨⟨_, t'⟩, ⟨⟨u', rfl⟩, _⟩, hnb⟩ := hunb 0 U hU ⟨mem_range_self u, trivial⟩
      exact hnb (hasBaseLE_petal m γ u' t' 0)
    | base s =>
      by_contra hs0
      have hsne : s ≠ 0 := fun h => hs0 (by rw [h]; rfl)
      by_cases hex : ∃ m : ℕ, s = zVal m
      · rcases hex with ⟨m, rfl⟩
        obtain ⟨δ₀, hδ₀, hisol⟩ := zVal_isol m
        let δ : ℝ := min δ₀ ((zVal m).1 / 2)
        have hδ : 0 < δ := lt_min hδ₀ (half_pos (zVal_pos m))
        let V : Set unitInterval := {r : unitInterval | |r.1 - (zVal m).1| < δ}
        have hV : IsOpen V :=
          isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
        let U := CounterX.base '' V ∪
          ⋃ (k : ℕ) (_ : zVal k ∈ V) (γ : PetalIdx k), range (CounterX.petal k γ)
        have hU : IsOpen U := counterX_base_open_extend V hV
        have hzU : zPt m ∈ U := Or.inl ⟨zVal m, by simp [V, hδ], rfl⟩
        obtain ⟨⟨x', t'⟩, ⟨hx'U, _⟩, hnb⟩ :=
          hunb (3 * m + 2) (U ×ˢ Set.univ) (hU.prod isOpen_univ) ⟨hzU, trivial⟩
        apply hnb
        rcases hx'U with ⟨r, hrV, rfl⟩ | hpet
        · have hr0 : r ≠ 0 := by
            intro h; subst h
            have h1 : (zVal m).1 < (zVal m).1 / 2 := by
              have hlt1 : |(0 : unitInterval).1 - (zVal m).1| < (zVal m).1 / 2 :=
                lt_of_lt_of_le hrV (min_le_right _ _)
              have h0z : |(0 : unitInterval).1 - (zVal m).1| = (zVal m).1 := by
                change |0 - (zVal m).1| = _; rw [zero_sub, abs_neg, abs_of_pos (zVal_pos m)]
              rwa [h0z] at hlt1
            have := zVal_pos m; linarith
          by_cases hrm : r = zVal m
          · subst hrm; exact hasBaseLE_zPt m t'
          · refine hasBaseLE_base_reg hr0 (fun k hk => ?_) t' (3 * m + 2)
            subst hk
            have hkm : k ≠ m := fun h => hrm (h ▸ rfl)
            exact not_lt_of_ge (hisol k hkm) (lt_of_lt_of_le hrV (min_le_left _ _))
        · simp only [mem_iUnion, mem_range] at hpet
          rcases hpet with ⟨k, _, γ, u, rfl⟩
          exact hasBaseLE_petal k γ u t' (3 * m + 2)
      · push Not at hex
        obtain ⟨δ, hδ, hisol⟩ := exists_isol_zVal hsne hex
        let δ' : ℝ := min δ (s.1 / 2)
        have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hsne (Subtype.ext h.symm))
        have hδ' : 0 < δ' := lt_min hδ (half_pos hspos)
        let V : Set unitInterval := {r : unitInterval | |r.1 - s.1| < δ'}
        have hV : IsOpen V :=
          isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
        have hdisj : ∀ m, zVal m ∉ V := fun m hm =>
          not_lt_of_ge (hisol m) (lt_of_lt_of_le hm (min_le_left _ _))
        let U := (CounterX.base '' V) ×ˢ (Set.univ : Set OpenI)
        have hU : IsOpen U := (counterX_base_open_of_disjoint V hV hdisj).prod isOpen_univ
        obtain ⟨⟨_, t'⟩, ⟨⟨r, hrV, rfl⟩, _⟩, hnb⟩ :=
          hunb 0 U hU ⟨⟨s, by simp [V, hδ'], rfl⟩, trivial⟩
        have hr0 : r ≠ 0 := by
          intro h; subst h
          have hlt1 : |(0 : unitInterval).1 - s.1| < s.1 / 2 := lt_of_lt_of_le hrV (min_le_right _ _)
          have h0s : |(0 : unitInterval).1 - s.1| = s.1 := by
            change |0 - s.1| = _; rw [zero_sub, abs_neg, abs_of_pos hspos]
          linarith
        exact hnb (hasBaseLE_base_reg hr0 (fun m hm => hdisj m (hm ▸ hrV)) t' 0)
  · rintro rfl n U hU hxU
    have hslice : IsOpen {x : CounterX | (x, t) ∈ U} :=
      hU.preimage (Continuous.prodMk_left t)
    have h0in : (0 : unitInterval) ∈ CounterX.base ⁻¹' {x : CounterX | (x, t) ∈ U} := hxU
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hslice.1 0 h0in
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    let m := max n M
    have hzm : dist (zVal m) 0 < ε := by
      change |(zVal m).1 - 0| < ε
      rw [sub_zero, abs_of_pos (zVal_pos m)]
      dsimp [zVal]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hM
      have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n M
      nlinarith
    have hmem : (zPt m, t) ∈ U := hb hzm
    refine ⟨(zPt m, t), hmem, fun hle => not_hasBaseLE_zPt m t ?_⟩
    exact hasBaseLE_mono hle (kappa_mono (by have := le_max_left n M; omega))

private lemma hasBaseLE_of_avoid_zPt {x : CounterX} (hx0 : x ≠ x0)
    {N : ℕ} (havoid : ∀ m ≥ N, x ≠ zPt m) (t : OpenI) :
    HasBaseLE (CounterX × OpenI) (x, t) (kappa (3 * N + 2)) := by
  cases x with
  | petal m γ u => exact hasBaseLE_petal m γ u t (3 * N + 2)
  | base s =>
    have hs0 : s ≠ 0 := fun h => hx0 (by rw [h]; rfl)
    by_cases hex : ∃ m : ℕ, s = zVal m
    · rcases hex with ⟨m, rfl⟩
      have hmN : m < N := by
        by_contra hge
        exact havoid m (le_of_not_gt hge) rfl
      exact hasBaseLE_mono (hasBaseLE_zPt m t) (kappa_mono (by omega))
    · push Not at hex
      exact hasBaseLE_base_reg hs0 hex t (3 * N + 2)

private lemma stratum0_prod_iff (x : CounterX) (t : OpenI) :
    (x, t) ∈ Stratum0 (CounterX × OpenI) ↔ x = zPt 0 := by
  constructor
  · rintro ⟨hnunb, hnot1, hle2⟩
    cases x with
    | petal m γ u => exact absurd (hasBaseLE_petal m γ u t 1) hnot1
    | base s =>
      by_cases hs0 : s = 0
      · subst hs0
        exact absurd ((isUnb_prod_iff x0 t).mpr rfl) hnunb
      · by_cases hex : ∃ m : ℕ, s = zVal m
        · rcases hex with ⟨m, rfl⟩
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · rfl
          · exfalso
            apply not_hasBaseLE_zPt m t
            exact hasBaseLE_mono hle2 (kappa_mono (by omega))
        · push Not at hex
          exact absurd (hasBaseLE_base_reg hs0 hex t 1) hnot1
  · rintro rfl
    refine ⟨fun hu => zPt_ne_x0 0 ((isUnb_prod_iff (zPt 0) t).mp hu),
      not_hasBaseLE_zPt 0 t, hasBaseLE_zPt 0 t⟩

private abbrev PunctX := {x : CounterX | x ≠ x0}

private lemma isOpen_punctX : IsOpen ({x : CounterX | x ≠ x0}) := by
  have : T1Space CounterX := counterX_t1
  exact isClosed_singleton.isOpen_compl

private instance instPathConnPunctX : PathConnectedSpace PunctX := by
  rcases counterX_punct_pathConnected with ⟨b, hb, hjoin⟩
  refine pathConnectedSpace_iff_univ.mpr ⟨⟨b, hb⟩, trivial, ?_⟩
  rintro ⟨y, hy⟩ _
  rcases hjoin hy with ⟨γ, hγ⟩
  exact ⟨{ toFun := fun t => ⟨γ t, hγ t⟩
           continuous_toFun := γ.continuous_toFun.subtype_mk _
           source' := Subtype.ext γ.source
           target' := Subtype.ext γ.target }, fun _ => trivial⟩

private lemma isOpenEmbedding_punctProd :
    IsOpenEmbedding (fun p : PunctX × OpenI => (p.1.1, p.2)) :=
  isOpen_punctX.isOpenEmbedding_subtypeVal.prodMap .id

private lemma not_isUnb_punctProd (p : PunctX × OpenI) :
    ¬ IsUnb (PunctX × OpenI) p := by
  rw [isUnb_of_openEmbedding isOpenEmbedding_punctProd, isUnb_prod_iff]
  exact p.1.2

private lemma stratum0_punctProd_iff (p : PunctX × OpenI) :
    p ∈ Stratum0 (PunctX × OpenI) ↔ p.1.1 = zPt 0 := by
  rw [mem_stratum0_of_openEmbedding isOpenEmbedding_punctProd, stratum0_prod_iff]

/-! ### Section 4. Analysis of `Σ(CounterX × Bool)` and `Σ(CounterX ∨ Bool) ∪_α C(CounterX ∧ Bool)` -/

private def toUnit (t : OpenI) : unitInterval :=
  ⟨t.1, ⟨t.2.1.le, t.2.2.le⟩⟩

private lemma toUnit_ne_zero (t : OpenI) : toUnit t ≠ 0 :=
  fun h => t.2.1.ne' (congrArg Subtype.val h)

private lemma toUnit_ne_one (t : OpenI) : toUnit t ≠ 1 :=
  fun h => t.2.2.ne (congrArg Subtype.val h)

private lemma isOpenEmbedding_toUnit : IsOpenEmbedding toUnit := by
  have hinj : Function.Injective toUnit := fun a b h =>
    Subtype.ext (congrArg (fun u : unitInterval => u.1) h)
  have hcont : Continuous toUnit := continuous_subtype_val.subtype_mk _
  have hopen : IsOpenMap toUnit := by
    intro W hW
    have hWR : IsOpen (Subtype.val '' W : Set ℝ) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap W hW
    have heq : toUnit '' W = Subtype.val ⁻¹' (Subtype.val '' W) := by
      ext s
      simp only [mem_image, mem_preimage, toUnit]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, hts⟩
        refine ⟨t, ht, Subtype.ext hts⟩
    rw [heq]
    exact hWR.preimage continuous_subtype_val
  exact .of_continuous_injective_isOpenMap hcont hinj hopen

private lemma isOpen_susp_iff {A : Type} [TopologicalSpace A] {a₀ : A}
    (S : Set (ReducedSuspension A a₀)) :
    IsOpen S ↔ IsOpen (Quot.mk (reducedSuspRel A a₀) ⁻¹' S) := Iff.rfl

private lemma isOpen_cone_iff {A : Type} [TopologicalSpace A] {a₀ : A}
    (S : Set (ReducedCone A a₀)) :
    IsOpen S ↔ IsOpen (Quot.mk (reducedConeRel A a₀) ⁻¹' S) := Iff.rfl

private lemma isOpen_wedge_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (S : Set (Wedge X Y x₀ y₀)) :
    IsOpen S ↔ IsOpen (Quot.mk (wedgeRel X Y x₀ y₀) ⁻¹' S) := Iff.rfl

private lemma isOpen_mcone_iff {A : Type} [TopologicalSpace A] {a₀ : A}
    {B : Type} [TopologicalSpace B] {α : A → B} (S : Set (MappingCone A a₀ B α)) :
    IsOpen S ↔ IsOpen (Quot.mk (mappingConeRel A a₀ B α) ⁻¹' S) := Iff.rfl

private lemma quot_eq_of_collapsed {A : Type} {P : A → Prop}
    {r : A → A → Prop} (hr : ∀ a b, r a b ↔ P a ∧ P b) {a b : A} :
    Quot.mk r a = Quot.mk r b ↔ a = b ∨ (P a ∧ P b) := by
  constructor
  · intro h
    have hgen : Relation.EqvGen r a b := Quot.eq.mp h
    clear h
    induction hgen with
    | rel x y hxy => exact Or.inr ((hr x y).mp hxy)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  · rintro (rfl | hab)
    · rfl
    · exact Quot.sound ((hr a b).mpr hab)

private lemma susp_mk_eq_iff {A : Type} [TopologicalSpace A] (a₀ : A)
    (p q : A × unitInterval) :
    (Quot.mk (reducedSuspRel A a₀) p : ReducedSuspension A a₀) =
      (Quot.mk (reducedSuspRel A a₀) q : ReducedSuspension A a₀) ↔
      p = q ∨ ((p.1 = a₀ ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = a₀ ∨ q.2 = 0 ∨ q.2 = 1)) :=
  quot_eq_of_collapsed fun _ _ => Iff.rfl

private lemma susp_mk_eq_base_iff {A : Type} [TopologicalSpace A] (a₀ : A)
    (p : A × unitInterval) :
    (Quot.mk (reducedSuspRel A a₀) p : ReducedSuspension A a₀) = suspBase A a₀ ↔
      p.1 = a₀ ∨ p.2 = 0 ∨ p.2 = 1 := by
  refine (susp_mk_eq_iff a₀ p (a₀, 0)).trans ⟨?_, fun h => Or.inr ⟨h, Or.inl rfl⟩⟩
  rintro (rfl | ⟨h, _⟩)
  · exact Or.inl rfl
  · exact h

private lemma cone_mk_eq_iff {A : Type} [TopologicalSpace A] (a₀ : A)
    (p q : A × unitInterval) :
    Quot.mk (reducedConeRel A a₀) p = Quot.mk (reducedConeRel A a₀) q ↔
      p = q ∨ ((p.1 = a₀ ∨ p.2 = 0) ∧ (q.1 = a₀ ∨ q.2 = 0)) :=
  quot_eq_of_collapsed fun _ _ => Iff.rfl

private lemma smash_mk_eq_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (p q : X × Y) :
    Quot.mk (smashRel X Y x₀ y₀) p = Quot.mk (smashRel X Y x₀ y₀) q ↔
      p = q ∨ ((p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)) :=
  quot_eq_of_collapsed fun _ _ => Iff.rfl

private lemma wedge_mk_eq_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (u v : X ⊕ Y) :
    Quot.mk (wedgeRel X Y x₀ y₀) u = Quot.mk (wedgeRel X Y x₀ y₀) v ↔
      u = v ∨ (u = Sum.inl x₀ ∨ u = Sum.inr y₀) ∧ (v = Sum.inl x₀ ∨ v = Sum.inr y₀) := by
  constructor
  · intro h
    have hgen := Quot.eq.mp h; clear h
    induction hgen with
    | rel a b hab =>
      rcases hab with ⟨rfl, rfl⟩
      exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  · rintro (rfl | ⟨hu, hv⟩)
    · rfl
    · have hbase : Quot.mk (wedgeRel X Y x₀ y₀) (Sum.inl x₀) =
          Quot.mk (wedgeRel X Y x₀ y₀) (Sum.inr y₀) := Quot.sound ⟨rfl, rfl⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hbase
      · exact hbase.symm
      · rfl

private def mappingConeRep {A : Type} [TopologicalSpace A] (a₀ : A)
    {B : Type} (b₀ : B) (α : A → B) :
    B ⊕ ReducedCone A a₀ → B ⊕ {p : A × unitInterval // p.1 ≠ a₀ ∧ 0 < p.2.1 ∧ p.2.1 < 1}
  | Sum.inl b => Sum.inl b
  | Sum.inr c =>
    if h1 : ∃ p : A × unitInterval,
        c = (Quot.mk (reducedConeRel A a₀) p : ReducedCone A a₀) ∧
          p.1 ≠ a₀ ∧ 0 < p.2.1 ∧ p.2.1 < 1
    then Sum.inr ⟨Classical.choose h1, (Classical.choose_spec h1).2⟩
    else if h2 : ∃ a : A, a ≠ a₀ ∧ c = (Quot.mk (reducedConeRel A a₀) (a, 1) : ReducedCone A a₀)
    then Sum.inl (α (Classical.choose h2))
    else Sum.inl b₀

private lemma mappingConeRep_inr {A : Type} [TopologicalSpace A] (a₀ : A)
    {B : Type} (b₀ : B) (α : A → B) (c : ReducedCone A a₀) :
    mappingConeRep a₀ b₀ α (Sum.inr c) =
      if h1 : ∃ p : A × unitInterval,
          c = (Quot.mk (reducedConeRel A a₀) p : ReducedCone A a₀) ∧
            p.1 ≠ a₀ ∧ 0 < p.2.1 ∧ p.2.1 < 1
      then Sum.inr ⟨Classical.choose h1, (Classical.choose_spec h1).2⟩
      else if h2 : ∃ a : A, a ≠ a₀ ∧ c = (Quot.mk (reducedConeRel A a₀) (a, 1) : ReducedCone A a₀)
      then Sum.inl (α (Classical.choose h2))
      else Sum.inl b₀ := rfl

private lemma mappingCone_eq_iff {A : Type} [TopologicalSpace A] (a₀ : A)
    {B : Type} [TopologicalSpace B] (b₀ : B) (α : A → B) (hα : α a₀ = b₀)
    (u v : B ⊕ ReducedCone A a₀) :
    (Quot.mk (mappingConeRel A a₀ B α) u : MappingCone A a₀ B α) =
      Quot.mk (mappingConeRel A a₀ B α) v ↔
      mappingConeRep a₀ b₀ α u = mappingConeRep a₀ b₀ α v := by
  have hrep_cone1 : ∀ a : A,
      mappingConeRep a₀ b₀ α (Sum.inr (Quot.mk (reducedConeRel A a₀) (a, 1))) =
        Sum.inl (α a) := by
    intro a
    have hno1 : ¬ ∃ p : A × unitInterval,
        (Quot.mk (reducedConeRel A a₀) (a, 1) : ReducedCone A a₀) = Quot.mk _ p ∧
          p.1 ≠ a₀ ∧ 0 < p.2.1 ∧ p.2.1 < 1 := by
      rintro ⟨p, heq, hp1, hp0, hplt⟩
      rcases (cone_mk_eq_iff a₀ (a, 1) p).mp heq with heq | ⟨_, hq⟩
      · have : (1 : ℝ) = p.2.1 := congrArg (fun z : A × unitInterval => z.2.1) heq
        linarith
      · exact hq.elim hp1 fun h0 => hp0.ne' (congrArg Subtype.val h0)
    by_cases ha : a = a₀
    · subst ha
      have hno2 : ¬ ∃ a' : A, a' ≠ a ∧
          (Quot.mk (reducedConeRel A a) (a, 1) : ReducedCone A a) = Quot.mk _ (a', 1) := by
        rintro ⟨a', ha', heq⟩
        rcases (cone_mk_eq_iff a (a, 1) (a', 1)).mp heq with heq | ⟨_, hq⟩
        · exact ha' (congrArg Prod.fst heq).symm
        · exact hq.elim ha' fun h0 => one_ne_zero (congrArg Subtype.val h0)
      exact (mappingConeRep_inr a b₀ α _).trans ((dif_neg hno1).trans ((dif_neg hno2).trans (congrArg Sum.inl hα.symm)))
    · have hex2 : ∃ a' : A, a' ≠ a₀ ∧
          (Quot.mk (reducedConeRel A a₀) (a, 1) : ReducedCone A a₀) = Quot.mk _ (a', 1) :=
        ⟨a, ha, rfl⟩
      have hspec := Classical.choose_spec hex2
      have hca : Classical.choose hex2 = a := by
        rcases (cone_mk_eq_iff a₀ (a, 1) (Classical.choose hex2, 1)).mp hspec.2 with heq | ⟨h1, _⟩
        · exact (congrArg Prod.fst heq).symm
        · exact h1.elim (fun h => absurd h ha) (fun h => absurd (congrArg Subtype.val h) one_ne_zero)
      exact (mappingConeRep_inr a₀ b₀ α _).trans ((dif_neg hno1).trans ((dif_pos hex2).trans (congrArg (fun z => Sum.inl (α z)) hca)))
  have hmk_eq_rep : ∀ w : B ⊕ ReducedCone A a₀,
      (Quot.mk (mappingConeRel A a₀ B α) w : MappingCone A a₀ B α) =
        match mappingConeRep a₀ b₀ α w with
        | Sum.inl b => Quot.mk _ (Sum.inl b)
        | Sum.inr p => Quot.mk _ (Sum.inr (Quot.mk _ p.1)) := by
    intro w
    cases w with
    | inl b => rfl
    | inr c =>
      dsimp only [mappingConeRep]
      by_cases h1 : ∃ p : A × unitInterval,
          c = (Quot.mk (reducedConeRel A a₀) p : ReducedCone A a₀) ∧
            p.1 ≠ a₀ ∧ 0 < p.2.1 ∧ p.2.1 < 1
      · rw [dif_pos h1]; exact congrArg (fun x => Quot.mk _ (Sum.inr x)) (Classical.choose_spec h1).1
      · rw [dif_neg h1]
        by_cases h2 : ∃ a : A, a ≠ a₀ ∧
            c = (Quot.mk (reducedConeRel A a₀) (a, 1) : ReducedCone A a₀)
        · rw [dif_pos h2]
          refine (congrArg (fun x => Quot.mk _ (Sum.inr x)) (Classical.choose_spec h2).2).trans ?_
          exact (Quot.sound ⟨Classical.choose h2, rfl, rfl⟩).symm
        · rw [dif_neg h2]
          obtain ⟨⟨a, t⟩, rfl⟩ := Quot.exists_rep c
          have hcol : a = a₀ ∨ t = 0 := by
            by_contra hnc; push Not at hnc
            by_cases ht1 : t = 1
            · subst ht1; exact h2 ⟨a, hnc.1, rfl⟩
            · exact h1 ⟨(a, t), rfl, hnc.1,
                lt_of_le_of_ne t.2.1 (fun h => hnc.2 (Subtype.ext h.symm)),
                lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))⟩
          have hc0 : (Quot.mk (reducedConeRel A a₀) (a, t) : ReducedCone A a₀) =
              Quot.mk (reducedConeRel A a₀) (a₀, 1) := Quot.sound ⟨hcol, Or.inl rfl⟩
          rw [hc0, ← hα]; exact (Quot.sound ⟨a₀, rfl, rfl⟩).symm
  constructor
  · intro h
    have hgen := Quot.eq.mp h; clear h
    induction hgen with
    | rel x y hxy => rcases hxy with ⟨a, rfl, rfl⟩; exact (hrep_cone1 a).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h; rw [hmk_eq_rep u, hmk_eq_rep v, h]

private def smash_bool_homeomorph :
    CounterX ≃ₜ Smash CounterX Bool x0 false := by
  let toF : CounterX → Smash CounterX Bool x0 false := fun x =>
    Quot.mk (smashRel CounterX Bool x0 false) (x, true)
  let invF : Smash CounterX Bool x0 false → CounterX :=
    Quot.lift (fun p : CounterX × Bool => if p.2 = true then p.1 else x0) (by
      rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨h₁, h₂⟩
      have eval_zero : ∀ x b, x = x0 ∨ b = false → (if b = true then x else x0) = x0 := by
        rintro x (_ | _) h
        · rfl
        · rcases h with rfl | h; rfl; cases h
      rw [eval_zero x₁ b₁ h₁, eval_zero x₂ b₂ h₂])
  have hleft : Function.LeftInverse invF toF := fun x => rfl
  have hright : Function.RightInverse invF toF := by
    intro q
    obtain ⟨⟨x, b⟩, rfl⟩ := Quot.exists_rep q
    cases b with
    | true => rfl
    | false =>
      change Quot.mk _ (x0, true) = Quot.mk _ (x, false)
      exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
  have hcont_to : Continuous toF :=
    continuous_quot_mk.comp (Continuous.prodMk_left true)
  have hcont_inv : Continuous invF := by
    refine continuous_quot_lift _ ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨x, b⟩
    have hopen_b : IsOpen (Set.univ ×ˢ ({b} : Set Bool) : Set (CounterX × Bool)) :=
      isOpen_univ.prod (isOpen_discrete _)
    cases b with
    | true =>
      refine ContinuousAt.congr continuous_fst.continuousAt ?_
      filter_upwards [hopen_b.mem_nhds ⟨trivial, rfl⟩] with ⟨y, c⟩ ⟨_, hc⟩
      cases hc; rfl
    | false =>
      refine ContinuousAt.congr (continuous_const (y := x0)).continuousAt ?_
      filter_upwards [hopen_b.mem_nhds ⟨trivial, rfl⟩] with ⟨y, c⟩ ⟨_, hc⟩
      cases hc; rfl
  exact { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright,
          continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

private lemma smash_bool_x0 :
    smash_bool_homeomorph x0 = smashBase CounterX Bool x0 false :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

private abbrev ProdSusp := ReducedSuspension (CounterX × Bool) (x0, false)
private abbrev pStar : ProdSusp := suspBase (CounterX × Bool) (x0, false)

private def embU0 (p : PunctX × OpenI) : ProdSusp :=
  Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((p.1.1, false), toUnit p.2)

private def embU1 (p : CounterX × OpenI) : ProdSusp :=
  Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((p.1, true), toUnit p.2)

private lemma isOpenEmbedding_embU0 : IsOpenEmbedding embU0 := by
  have hnot : ∀ p : PunctX × OpenI,
      ¬ ((p.1.1, false) = (x0, false) ∨ toUnit p.2 = 0 ∨ toUnit p.2 = 1) := by
    rintro ⟨x, t⟩ (h | h | h)
    · exact x.2 (congrArg Prod.fst h)
    · exact toUnit_ne_zero t h
    · exact toUnit_ne_one t h
  have hinj : Function.Injective embU0 := by
    intro p q h
    rcases (susp_mk_eq_iff (x0, false) _ _).mp h with h | ⟨hp, _⟩
    · have hx : p.1 = q.1 := Subtype.ext (congrArg (fun z => z.1.1) h)
      have ht : p.2 = q.2 := Subtype.ext (congrArg (fun z => z.2.1) h)
      exact Prod.ext hx ht
    · exact absurd hp (hnot p)
  have hcont : Continuous embU0 :=
    continuous_quot_mk.comp
      ((continuous_subtype_val.comp continuous_fst |>.prodMk continuous_const).prodMk
        (isOpenEmbedding_toUnit.continuous.comp continuous_snd))
  have hopen : IsOpenMap embU0 := by
    intro W hW
    rw [isOpen_susp_iff]
    have hmap : IsOpenEmbedding
        (fun p : PunctX × OpenI => (((p.1.1, false) : CounterX × Bool), toUnit p.2)) := by
      have h1 : IsOpenEmbedding (fun x : PunctX => ((x.1, false) : CounterX × Bool)) := by
        refine .of_continuous_injective_isOpenMap
          (continuous_subtype_val.prodMk continuous_const)
          (fun a b h => Subtype.ext (congrArg Prod.fst h)) ?_
        intro S hS
        have hSX : IsOpen (Subtype.val '' S : Set CounterX) :=
          isOpen_punctX.isOpenEmbedding_subtypeVal.isOpenMap S hS
        have : (fun x : PunctX => (x.1, false)) '' S =
            (Subtype.val '' S) ×ˢ ({false} : Set Bool) := by
          ext ⟨x, b⟩; cases b <;> simp
        rw [this]; exact hSX.prod (isOpen_discrete _)
      exact h1.prodMap isOpenEmbedding_toUnit
    have hsat : Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ⁻¹' (embU0 '' W) =
        (fun p : PunctX × OpenI => ((p.1.1, false), toUnit p.2)) '' W := by
      ext r
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hpW, heq⟩
        rcases (susp_mk_eq_iff (x0, false) _ r).mp heq with rfl | ⟨hp, _⟩
        · exact ⟨p, hpW, rfl⟩
        · exact absurd hp (hnot p)
      · rintro ⟨p, hpW, rfl⟩; exact ⟨p, hpW, rfl⟩
    exact hsat.symm ▸ hmap.isOpenMap W hW
  exact .of_continuous_injective_isOpenMap hcont hinj hopen

private lemma isOpenEmbedding_embU1 : IsOpenEmbedding embU1 := by
  have hnot : ∀ p : CounterX × OpenI,
      ¬ ((p.1, true) = (x0, false) ∨ toUnit p.2 = 0 ∨ toUnit p.2 = 1) := by
    rintro ⟨x, t⟩ (h | h | h)
    · cases congrArg Prod.snd h
    · exact toUnit_ne_zero t h
    · exact toUnit_ne_one t h
  have hinj : Function.Injective embU1 := by
    intro p q h
    rcases (susp_mk_eq_iff (x0, false) _ _).mp h with h | ⟨hp, _⟩
    · exact Prod.ext (congrArg (fun z => z.1.1) h) (Subtype.ext (congrArg (fun z => z.2.1) h))
    · exact absurd hp (hnot p)
  have hcont : Continuous embU1 :=
    continuous_quot_mk.comp
      ((continuous_fst.prodMk continuous_const).prodMk
        (isOpenEmbedding_toUnit.continuous.comp continuous_snd))
  have hopen : IsOpenMap embU1 := by
    intro W hW
    rw [isOpen_susp_iff]
    have h1 : IsOpenEmbedding (fun x : CounterX => ((x, true) : CounterX × Bool)) := by
      refine .of_continuous_injective_isOpenMap
        (continuous_id.prodMk continuous_const)
        (fun a b h => congrArg Prod.fst h) ?_
      intro S hS
      have : (fun x : CounterX => (x, true)) '' S = S ×ˢ ({true} : Set Bool) := by
        ext ⟨x, b⟩; cases b <;> simp
      rw [this]; exact hS.prod (isOpen_discrete _)
    have hmap := h1.prodMap isOpenEmbedding_toUnit
    have hsat : Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ⁻¹' (embU1 '' W) =
        (fun p : CounterX × OpenI => ((p.1, true), toUnit p.2)) '' W := by
      ext r
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨p, hpW, heq⟩
        rcases (susp_mk_eq_iff (x0, false) _ r).mp heq with rfl | ⟨hp, _⟩
        · exact ⟨p, hpW, rfl⟩
        · exact absurd hp (hnot p)
      · rintro ⟨p, hpW, rfl⟩; exact ⟨p, hpW, rfl⟩
    exact hsat.symm ▸ hmap.isOpenMap W hW
  exact .of_continuous_injective_isOpenMap hcont hinj hopen

private lemma prodSusp_trichotomy (w : ProdSusp) :
    w = pStar ∨ w ∈ range embU0 ∨ w ∈ range embU1 := by
  obtain ⟨⟨⟨x, b⟩, t⟩, rfl⟩ := Quot.exists_rep w
  by_cases ht : t = 0 ∨ t = 1
  · left; exact (susp_mk_eq_base_iff (x0, false) _).mpr (Or.inr ht)
  · push Not at ht
    let t' : OpenI := ⟨t.1, lt_of_le_of_ne t.2.1 (fun h => ht.1 (Subtype.ext h.symm)),
      lt_of_le_of_ne t.2.2 (fun h => ht.2 (Subtype.ext h))⟩
    cases b with
    | true => exact Or.inr (Or.inr ⟨(x, t'), rfl⟩)
    | false =>
      by_cases hx : x = x0
      · subst hx; left; exact (susp_mk_eq_base_iff (x0, false) _).mpr (Or.inl rfl)
      · exact Or.inr (Or.inl ⟨(⟨x, hx⟩, t'), rfl⟩)

private lemma prodSusp_disjoint :
    pStar ∉ range embU0 ∧ pStar ∉ range embU1 ∧ Disjoint (range embU0) (range embU1) := by
  refine ⟨?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro ⟨⟨x, t⟩, h⟩
    replace h := (susp_mk_eq_base_iff (x0, false) _).mp h
    rcases h with h | h | h
    · exact x.2 (congrArg Prod.fst h)
    · exact toUnit_ne_zero t h
    · exact toUnit_ne_one t h
  · rintro ⟨⟨x, t⟩, h⟩
    replace h := (susp_mk_eq_base_iff (x0, false) _).mp h
    rcases h with h | h | h
    · cases congrArg Prod.snd h
    · exact toUnit_ne_zero t h
    · exact toUnit_ne_one t h
  · rintro _ ⟨⟨x, t⟩, rfl⟩ ⟨⟨y, s⟩, h⟩
    replace h := (susp_mk_eq_iff (x0, false) _ _).mp h
    rcases h with h | ⟨h1, _⟩
    · cases congrArg (fun z => z.1.2) h
    · rcases h1 with h1 | h1 | h1
      · cases congrArg Prod.snd h1
      · exact toUnit_ne_zero s h1
      · exact toUnit_ne_one s h1

private lemma prodSusp_pStar_char (w : ProdSusp) :
    w ∈ closure (Stratum0 ProdSusp) ∧ IsUnb ProdSusp w ↔ w = pStar := by
  have half : OpenI := ⟨1 / 2, by norm_num, by norm_num⟩
  constructor
  · rintro ⟨hcl, hunb⟩
    rcases prodSusp_trichotomy w with rfl | ⟨p, rfl⟩ | ⟨⟨x, t⟩, rfl⟩
    · rfl
    · exfalso
      exact not_isUnb_punctProd p ((isUnb_of_openEmbedding isOpenEmbedding_embU0 p).mpr hunb)
    · exfalso
      have hx : x = x0 :=
        (isUnb_prod_iff x t).mp ((isUnb_of_openEmbedding isOpenEmbedding_embU1 (x, t)).mpr hunb)
      subst hx
      have : T1Space CounterX := counterX_t1
      let G : Set CounterX := ({zPt 0} : Set CounterX)ᶜ
      have hGopen : IsOpen G := isClosed_singleton.isOpen_compl
      have hxG : x0 ∈ G := (zPt_ne_x0 0).symm
      let O : Set ProdSusp := embU1 '' (G ×ˢ Set.univ)
      have hOopen : IsOpen O := isOpenEmbedding_embU1.isOpenMap _ (hGopen.prod isOpen_univ)
      have hwO : embU1 (x0, t) ∈ O := ⟨(x0, t), ⟨hxG, trivial⟩, rfl⟩
      obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.mp hcl O hOopen hwO
      rcases hyO with ⟨⟨x', t'⟩, ⟨hx'G, _⟩, rfl⟩
      have hx'z : x' = zPt 0 := (stratum0_prod_iff x' t').mp
        ((mem_stratum0_of_openEmbedding isOpenEmbedding_embU1 (x', t')).mpr hyS)
      exact hx'G hx'z
  · rintro rfl
    refine ⟨mem_closure_iff.mpr fun O hO hpO => ?_, fun n O hO hpO => ?_⟩
    · have hcont : Continuous (fun s : unitInterval =>
          Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((zPt 0, true), s)) :=
        continuous_quot_mk.comp (Continuous.prodMk_right (zPt 0, true))
      have h0 : (0 : unitInterval) ∈ (fun s : unitInterval =>
          Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((zPt 0, true), s)) ⁻¹' O := by
        have heq : Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((zPt 0, true), 0) =
            pStar := (susp_mk_eq_base_iff _ _).mpr (Or.inr (Or.inl rfl))
        show Quot.mk _ _ ∈ O; rwa [heq]
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hcont) 0 h0
      let r : ℝ := min (1 / 2) (ε / 2)
      have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let t : OpenI := ⟨r, hr0, hr1⟩
      have hdist : dist (toUnit t) 0 < ε := by
        change |r - 0| < ε
        rw [sub_zero, abs_of_pos hr0]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨embU1 (zPt 0, t), hb hdist,
        (mem_stratum0_of_openEmbedding isOpenEmbedding_embU1 (zPt 0, t)).mp
          ((stratum0_prod_iff (zPt 0) t).mpr rfl)⟩
    · have hcont : Continuous (fun s : unitInterval =>
          Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((zPt n, true), s)) :=
        continuous_quot_mk.comp (Continuous.prodMk_right (zPt n, true))
      have h0 : (0 : unitInterval) ∈ (fun s : unitInterval =>
          Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((zPt n, true), s)) ⁻¹' O := by
        have heq : Quot.mk (reducedSuspRel (CounterX × Bool) (x0, false)) ((zPt n, true), 0) =
            pStar := (susp_mk_eq_base_iff _ _).mpr (Or.inr (Or.inl rfl))
        show Quot.mk _ _ ∈ O; rwa [heq]
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hcont) 0 h0
      let r : ℝ := min (1 / 2) (ε / 2)
      have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let t : OpenI := ⟨r, hr0, hr1⟩
      have hdist : dist (toUnit t) 0 < ε := by
        change |r - 0| < ε
        rw [sub_zero, abs_of_pos hr0]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨embU1 (zPt n, t), hb hdist, fun hle => not_hasBaseLE_zPt n t ?_⟩
      exact hasBaseLE_mono
        ((hasBaseLE_of_openEmbedding isOpenEmbedding_embU1 (zPt n, t) (kappa n)).mpr hle)
        (kappa_mono (by omega))

private abbrev Wdg := Wedge CounterX Bool x0 false
private abbrev wBase : Wdg := wedgeBase CounterX Bool x0 false
private abbrev WdgSusp := ReducedSuspension Wdg wBase
private abbrev sStar : WdgSusp := suspBase Wdg wBase
private abbrev Sm := Smash CounterX Bool x0 false
private abbrev smBase : Sm := smashBase CounterX Bool x0 false

private def wdgV0 (p : PunctX × OpenI) : WdgSusp :=
  Quot.mk (reducedSuspRel Wdg wBase) (Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inl p.1.1),
    toUnit p.2)

private def wdgV1 (t : OpenI) : WdgSusp :=
  Quot.mk (reducedSuspRel Wdg wBase) (Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true),
    toUnit t)

private lemma wdg_inl_ne_base (x : PunctX) :
    Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inl x.1) ≠ wBase := by
  intro h
  rw [wBase, wedgeBase, wedge_mk_eq_iff] at h
  rcases h with h | ⟨h1, _⟩
  · exact x.2 (Sum.inl.inj h)
  · rcases h1 with h1 | h1
    · exact x.2 (Sum.inl.inj h1)
    · cases h1

private lemma wdg_inr_true_ne_base :
    Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true) ≠ wBase := by
  intro h
  rw [wBase, wedgeBase, wedge_mk_eq_iff] at h
  rcases h with h | ⟨h1, _⟩
  · cases h
  · rcases h1 with h1 | h1 <;> cases h1

private lemma wdgSusp_trichotomy (w : WdgSusp) :
    w = sStar ∨ w ∈ range wdgV0 ∨ w ∈ range wdgV1 := by
  obtain ⟨⟨q, t⟩, rfl⟩ := Quot.exists_rep w
  obtain ⟨u, rfl⟩ := Quot.exists_rep q
  by_cases ht : t = 0 ∨ t = 1
  · left; exact (susp_mk_eq_base_iff wBase _).mpr (Or.inr ht)
  · push Not at ht
    let t' : OpenI := ⟨t.1, lt_of_le_of_ne t.2.1 (fun h => ht.1 (Subtype.ext h.symm)),
      lt_of_le_of_ne t.2.2 (fun h => ht.2 (Subtype.ext h))⟩
    cases u with
    | inl x =>
      by_cases hx : x = x0
      · subst hx; left; exact (susp_mk_eq_base_iff wBase _).mpr (Or.inl rfl)
      · exact Or.inr (Or.inl ⟨(⟨x, hx⟩, t'), rfl⟩)
    | inr b =>
      cases b with
      | false =>
        left; refine (susp_mk_eq_base_iff wBase _).mpr ?_
        exact Or.inl (Quot.sound ⟨rfl, rfl⟩).symm
      | true => exact Or.inr (Or.inr ⟨t', rfl⟩)

private lemma wdgV0_injective : Function.Injective wdgV0 := by
  rintro ⟨x, t⟩ ⟨y, s⟩ h
  replace h := (susp_mk_eq_iff wBase _ _).mp h
  rcases h with h | ⟨h1, _⟩
  · have hq := congrArg Prod.fst h
    replace hq := (wedge_mk_eq_iff x0 false _ _).mp hq
    have hx : x = y := by
      rcases hq with hq | ⟨hq1, _⟩
      · exact Subtype.ext (Sum.inl.inj hq)
      · rcases hq1 with hq1 | hq1
        · exact absurd (Sum.inl.inj hq1) x.2
        · cases hq1
    exact Prod.ext hx (Subtype.ext (congrArg (fun z => z.2.1) h))
  · rcases h1 with h1 | h1 | h1
    · exact absurd h1 (wdg_inl_ne_base x)
    · exact absurd h1 (toUnit_ne_zero t)
    · exact absurd h1 (toUnit_ne_one t)

private lemma wdgV1_injective : Function.Injective wdgV1 := by
  intro t s h
  replace h := (susp_mk_eq_iff wBase _ _).mp h
  rcases h with h | ⟨h1, _⟩
  · exact Subtype.ext (congrArg (fun z => z.2.1) h)
  · rcases h1 with h1 | h1 | h1
    · exact absurd h1 wdg_inr_true_ne_base
    · exact absurd h1 (toUnit_ne_zero t)
    · exact absurd h1 (toUnit_ne_one t)

private lemma wdgSusp_disjoint :
    sStar ∉ range wdgV0 ∧ sStar ∉ range wdgV1 ∧ Disjoint (range wdgV0) (range wdgV1) := by
  refine ⟨?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro ⟨⟨x, t⟩, h⟩
    replace h := (susp_mk_eq_base_iff wBase _).mp h
    rcases h with h | h | h
    · exact wdg_inl_ne_base x h
    · exact toUnit_ne_zero t h
    · exact toUnit_ne_one t h
  · rintro ⟨t, h⟩
    replace h := (susp_mk_eq_base_iff wBase _).mp h
    rcases h with h | h | h
    · exact wdg_inr_true_ne_base h
    · exact toUnit_ne_zero t h
    · exact toUnit_ne_one t h
  · rintro _ ⟨⟨x, t⟩, rfl⟩ ⟨s, h⟩
    replace h := (susp_mk_eq_iff wBase _ _).mp h
    rcases h with h | ⟨h1, _⟩
    · have hq := congrArg Prod.fst h
      replace hq := (wedge_mk_eq_iff x0 false _ _).mp hq
      rcases hq with hq | ⟨hq1, _⟩
      · cases hq
      · rcases hq1 with hq1 | hq1 <;> cases hq1
    · rcases h1 with h1 | h1 | h1
      · exact wdg_inr_true_ne_base h1
      · exact toUnit_ne_zero s h1
      · exact toUnit_ne_one s h1

private lemma isOpen_wdgV0_image (W : Set (PunctX × OpenI)) (hW : IsOpen W) :
    IsOpen (wdgV0 '' W) := by
  rw [isOpen_susp_iff]
  have h1 : IsOpenEmbedding
      (fun x : PunctX => Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inl x.1)) := by
    refine .of_continuous_injective_isOpenMap
      (continuous_quot_mk.comp (continuous_inl.comp continuous_subtype_val))
      (fun a b h => by
        replace h := (wedge_mk_eq_iff x0 false _ _).mp h
        rcases h with h | ⟨h1, _⟩
        · exact Subtype.ext (Sum.inl.inj h)
        · rcases h1 with h1 | h1
          · exact absurd (Sum.inl.inj h1) a.2
          · cases h1) ?_
    intro S hS
    change IsOpen (Quot.mk (wedgeRel CounterX Bool x0 false) ⁻¹'
      ((fun x : PunctX => (Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inl x.1) : Wdg)) '' S))
    have hSX : IsOpen (Subtype.val '' S : Set CounterX) :=
      isOpen_punctX.isOpenEmbedding_subtypeVal.isOpenMap S hS
    have hsat : Quot.mk (wedgeRel CounterX Bool x0 false) ⁻¹'
        ((fun x : PunctX => Quot.mk _ (Sum.inl x.1)) '' S) = Sum.inl '' (Subtype.val '' S) := by
      ext u
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨a, ha, heq⟩
        replace heq := (wedge_mk_eq_iff x0 false _ _).mp heq
        rcases heq with rfl | ⟨h1, _⟩
        · exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
        · rcases h1 with h1 | h1
          · exact absurd (Sum.inl.inj h1) a.2
          · cases h1
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    rw [hsat]; exact isOpenMap_inl _ hSX
  have hmap := h1.prodMap isOpenEmbedding_toUnit
  have hsat : Quot.mk (reducedSuspRel Wdg wBase) ⁻¹' (wdgV0 '' W) =
      (fun p : PunctX × OpenI => (Quot.mk _ (Sum.inl p.1.1), toUnit p.2)) '' W := by
    ext r
    change (∃ p ∈ W, wdgV0 p = Quot.mk (reducedSuspRel Wdg wBase) r) ↔
      ∃ p ∈ W, ((Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inl p.1.1) : Wdg), toUnit p.2) = r
    constructor
    · rintro ⟨p, hp, heq⟩
      replace heq := (susp_mk_eq_iff _ _ _).mp heq
      rcases heq with rfl | ⟨h1, _⟩
      · exact ⟨p, hp, rfl⟩
      · rcases h1 with h1 | h1 | h1
        · exact absurd h1 (wdg_inl_ne_base p.1)
        · exact absurd h1 (toUnit_ne_zero p.2)
        · exact absurd h1 (toUnit_ne_one p.2)
    · rintro ⟨p, hp, heq⟩; rw [← heq]; exact ⟨p, hp, rfl⟩
  exact hsat.symm ▸ hmap.isOpenMap W hW

private lemma isOpen_wdgV1_image (W : Set OpenI) (hW : IsOpen W) :
    IsOpen (wdgV1 '' W) := by
  rw [isOpen_susp_iff]
  have hsing : IsOpen ({Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true)} : Set Wdg) := by
    rw [isOpen_wedge_iff]
    have : Quot.mk (wedgeRel CounterX Bool x0 false) ⁻¹'
        {Quot.mk _ (Sum.inr true)} = Sum.inr '' ({true} : Set Bool) := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_image, wedge_mk_eq_iff]
      constructor
      · rintro (rfl | ⟨_, h2⟩)
        · exact ⟨true, rfl, rfl⟩
        · rcases h2 with h2 | h2 <;> cases h2
      · rintro ⟨_, rfl, rfl⟩; exact Or.inl rfl
    exact this.symm ▸ isOpenMap_inr _ (isOpen_discrete _)
  have hsat : Quot.mk (reducedSuspRel Wdg wBase) ⁻¹' (wdgV1 '' W) =
      ({Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true)} : Set Wdg) ×ˢ (toUnit '' W) := by
    ext ⟨q, s⟩
    simp only [mem_image, mem_prod]
    change (∃ t ∈ W, wdgV1 t = Quot.mk _ (q, s)) ↔ q = _ ∧ _
    constructor
    · rintro ⟨t, ht, heq⟩
      replace heq := (susp_mk_eq_iff _ _ _).mp heq
      rcases heq with heq | ⟨h1, _⟩
      · exact ⟨(congrArg Prod.fst heq).symm, t, ht, congrArg Prod.snd heq⟩
      · rcases h1 with h1 | h1 | h1
        · exact absurd h1 wdg_inr_true_ne_base
        · exact absurd h1 (toUnit_ne_zero t)
        · exact absurd h1 (toUnit_ne_one t)
    · rintro ⟨rfl, t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  exact hsat.symm ▸ hsing.prod (isOpenEmbedding_toUnit.isOpenMap W hW)

private lemma isClosed_wdgV1_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsClosed (wdgV1 '' {t : OpenI | a ≤ t.1 ∧ t.1 ≤ b}) := by
  rw [← isOpen_compl_iff, isOpen_susp_iff]
  change IsOpen ((Quot.mk (reducedSuspRel Wdg wBase) ⁻¹'
    (wdgV1 '' {t : OpenI | a ≤ t.1 ∧ t.1 ≤ b}))ᶜ)
  rw [isOpen_compl_iff]
  have hsing : IsClosed ({Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true)} : Set Wdg) := by
    rw [← isOpen_compl_iff, isOpen_wedge_iff]
    change IsOpen ((Quot.mk (wedgeRel CounterX Bool x0 false) ⁻¹'
      ({Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true)} : Set Wdg))ᶜ)
    rw [isOpen_compl_iff]
    have : Quot.mk (wedgeRel CounterX Bool x0 false) ⁻¹' {Quot.mk _ (Sum.inr true)} =
        (Sum.inl '' (Set.univ : Set CounterX) ∪ Sum.inr '' ({false} : Set Bool))ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_union, mem_image, mem_univ,
        true_and, wedge_mk_eq_iff]
      cases u with
      | inl x => simp
      | inr c => cases c <;> simp
    exact this.symm ▸ isClosed_compl_iff.mpr
      ((isOpenMap_inl _ isOpen_univ).union (isOpenMap_inr _ (isOpen_discrete _)))
  have hsat : Quot.mk (reducedSuspRel Wdg wBase) ⁻¹'
      (wdgV1 '' {t : OpenI | a ≤ t.1 ∧ t.1 ≤ b}) =
      ({Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true)} : Set Wdg) ×ˢ
        {s : unitInterval | a ≤ s.1 ∧ s.1 ≤ b} := by
    ext ⟨q, s⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod]
    change (∃ t : OpenI, (a ≤ t.1 ∧ t.1 ≤ b) ∧ wdgV1 t = Quot.mk _ (q, s)) ↔
      q = Quot.mk (wedgeRel CounterX Bool x0 false) (Sum.inr true) ∧ a ≤ s.1 ∧ s.1 ≤ b
    constructor
    · rintro ⟨t, ⟨hta, htb⟩, heq⟩
      replace heq := (susp_mk_eq_iff _ _ _).mp heq
      rcases heq with heq | ⟨h1, _⟩
      · have hs : toUnit t = s := congrArg Prod.snd heq
        exact ⟨(congrArg Prod.fst heq).symm, hs ▸ hta, hs ▸ htb⟩
      · rcases h1 with h1 | h1 | h1
        · exact absurd h1 wdg_inr_true_ne_base
        · exact absurd h1 (toUnit_ne_zero t)
        · exact absurd h1 (toUnit_ne_one t)
    · rintro ⟨rfl, hsa, hsb⟩
      let t : OpenI := ⟨s.1, lt_of_lt_of_le ha hsa, lt_of_le_of_lt hsb hb⟩
      exact ⟨t, ⟨hsa, hsb⟩, rfl⟩
  rw [hsat]
  exact hsing.prod ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const))

private lemma main_false :
    ¬ (∃ α : Sm → WdgSusp, Continuous α ∧ α smBase = sStar ∧
        Nonempty (ProdSusp ≃ₜ MappingCone Sm smBase WdgSusp α)) := by
  rintro ⟨α, hαcont, hαbase, ⟨hraw⟩⟩
  let Z := MappingCone Sm smBase WdgSusp α
  let h : Z ≃ₜ ProdSusp := hraw.symm
  let β : CounterX → WdgSusp := α ∘ smash_bool_homeomorph
  have hβcont : Continuous β := hαcont.comp smash_bool_homeomorph.continuous
  have hβ0 : β x0 = sStar := by
    change α (smash_bool_homeomorph x0) = sStar
    rw [smash_bool_x0, hαbase]
  let inS : WdgSusp → Z := fun w => Quot.mk (mappingConeRel Sm smBase WdgSusp α) (Sum.inl w)
  let inC : CounterX × unitInterval → Z := fun p =>
    Quot.mk (mappingConeRel Sm smBase WdgSusp α)
      (Sum.inr (Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph p.1, p.2)))
  let zStar : Z := inS sStar
  have hinS_cont : Continuous inS := continuous_quot_mk.comp continuous_inl
  have hinC_cont : Continuous inC :=
    continuous_quot_mk.comp (continuous_inr.comp (continuous_quot_mk.comp
      (smash_bool_homeomorph.continuous.prodMap continuous_id)))
  have hinC_one : ∀ x : CounterX, inC (x, 1) = inS (β x) := fun x =>
    (Quot.sound ⟨smash_bool_homeomorph x, rfl, rfl⟩).symm
  have hinC_zero : ∀ x : CounterX, inC (x, 0) = zStar := by
    intro x
    have hc : Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x, 0) =
        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, 1) :=
      Quot.sound ⟨Or.inr rfl, Or.inl smash_bool_x0⟩
    change Quot.mk _ (Sum.inr _) = zStar
    rw [hc]; exact (hinC_one x0).trans (congrArg inS hβ0)
  have hinS_inj : Function.Injective inS := by
    intro w₁ w₂ heq
    have := (mappingCone_eq_iff smBase sStar α hαbase (Sum.inl w₁) (Sum.inl w₂)).mp heq
    exact Sum.inl.inj this
  let embC : PunctX × OpenI → Z := fun p => inC (p.1.1, toUnit p.2)
  have hsm_ne : ∀ x : PunctX, smash_bool_homeomorph x.1 ≠ smBase := by
    intro x heq
    exact x.2 (smash_bool_homeomorph.injective (heq.trans smash_bool_x0.symm))
  have hembC_disj_inS : ∀ (p : PunctX × OpenI) (w : WdgSusp), embC p ≠ inS w := by
    intro p w heq
    have h1 := (mappingCone_eq_iff smBase sStar α hαbase _ (Sum.inl w)).mp heq
    have hex : ∃ q : Sm × unitInterval,
        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph p.1.1, toUnit p.2) =
          Quot.mk _ q ∧ q.1 ≠ smBase ∧ 0 < q.2.1 ∧ q.2.1 < 1 :=
      ⟨(smash_bool_homeomorph p.1.1, toUnit p.2), rfl, hsm_ne p.1, p.2.2.1, p.2.2.2⟩
    exact nomatch (dif_pos hex).symm.trans ((mappingConeRep_inr smBase sStar α _).symm.trans h1)
  have hembC_inj : Function.Injective embC := by
    intro p q heq
    have h1 := (mappingCone_eq_iff smBase sStar α hαbase _ _).mp heq
    have hexp : ∃ r : Sm × unitInterval,
        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph p.1.1, toUnit p.2) =
          Quot.mk _ r ∧ r.1 ≠ smBase ∧ 0 < r.2.1 ∧ r.2.1 < 1 :=
      ⟨(smash_bool_homeomorph p.1.1, toUnit p.2), rfl, hsm_ne p.1, p.2.2.1, p.2.2.2⟩
    have hexq : ∃ r : Sm × unitInterval,
        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph q.1.1, toUnit q.2) =
          Quot.mk _ r ∧ r.1 ≠ smBase ∧ 0 < r.2.1 ∧ r.2.1 < 1 :=
      ⟨(smash_bool_homeomorph q.1.1, toUnit q.2), rfl, hsm_ne q.1, q.2.2.1, q.2.2.2⟩
    replace h1 := (dif_pos hexp).symm.trans (((mappingConeRep_inr smBase sStar α _).symm.trans h1).trans ((mappingConeRep_inr smBase sStar α _).trans (dif_pos hexq)))
    have h1' : Classical.choose hexp = Classical.choose hexq :=
      congrArg Subtype.val (Sum.inr.inj h1)
    have hce : Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph p.1.1, toUnit p.2) =
        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph q.1.1, toUnit q.2) :=
      ((Classical.choose_spec hexp).1.trans (congrArg (Quot.mk _) h1')).trans
        (Classical.choose_spec hexq).1.symm
    replace hce := (cone_mk_eq_iff _ _ _).mp hce
    rcases hce with hce | ⟨hp, _⟩
    · have hx : p.1 = q.1 :=
        Subtype.ext (smash_bool_homeomorph.injective (congrArg Prod.fst hce))
      have ht : p.2 = q.2 := Subtype.ext (congrArg (fun z => z.2.1) hce)
      exact Prod.ext hx ht
    · rcases hp with hp | hp
      · exact absurd hp (hsm_ne p.1)
      · exact absurd hp (toUnit_ne_zero p.2)
  have hZ_open_iff : ∀ O : Set Z, IsOpen O ↔
      IsOpen (inS ⁻¹' O) ∧ IsOpen (inC ⁻¹' O) := by
    intro O
    refine ⟨fun hO => ⟨hO.preimage hinS_cont, hO.preimage hinC_cont⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [isOpen_mcone_iff, isOpen_sum_iff]
    refine ⟨h1, ?_⟩
    rw [isOpen_cone_iff]
    let heqv : CounterX × unitInterval ≃ₜ Sm × unitInterval :=
      smash_bool_homeomorph.prodCongr (Homeomorph.refl unitInterval)
    exact heqv.isOpenMap _ h2 |> fun h3 => by
      convert h3 using 1
      ext ⟨a, t⟩
      simp only [mem_preimage, mem_image, Prod.exists]
      constructor
      · intro ha
        refine ⟨smash_bool_homeomorph.symm a, t, ?_, by simp [heqv]⟩
        show Quot.mk _ (Sum.inr (Quot.mk _ (smash_bool_homeomorph (smash_bool_homeomorph.symm a), t))) ∈ O
        rw [smash_bool_homeomorph.apply_symm_apply]; exact ha
      · rintro ⟨x, s, hx, hxs⟩
        have hxa : smash_bool_homeomorph x = a := congrArg Prod.fst hxs
        have hst : s = t := congrArg Prod.snd hxs
        subst hxa; subst hst; exact hx
  -- Helper to construct open subsets of Z from an open G ⊆ WdgSusp with sStar ∉ G
  have mkOpenZ : ∀ G : Set WdgSusp, IsOpen G → sStar ∉ G →
      IsOpen (inS '' G ∪ inC '' ((β ⁻¹' G) ×ˢ {s : unitInterval | 0 < s.1})) := by
    intro G hG hnot
    let O := inS '' G ∪ inC '' ((β ⁻¹' G) ×ˢ {s : unitInterval | 0 < s.1})
    have hx0_not : x0 ∉ β ⁻¹' G := fun h => hnot (hβ0 ▸ h)
    have hinS_pre : inS ⁻¹' O = G := by
      ext w
      simp only [O, mem_preimage, mem_union, mem_image, Prod.exists]
      constructor
      · rintro (⟨w', hw', heq⟩ | ⟨x, s, ⟨hxG, hspos⟩, heq⟩)
        · exact (hinS_inj heq) ▸ hw'
        · by_cases hs1 : s = (1 : unitInterval)
          · subst hs1; rw [hinC_one] at heq; exact (hinS_inj heq) ▸ hxG
          · have hxne : x ≠ x0 := fun h => hx0_not (h ▸ hxG)
            have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
            exact absurd heq (hembC_disj_inS (⟨x, hxne⟩, ⟨s.1, hspos, hslt⟩) w)
      · intro hw; exact Or.inl ⟨w, hw, rfl⟩
    have hinC_pre : inC ⁻¹' O = (β ⁻¹' G) ×ˢ {s : unitInterval | 0 < s.1} := by
      ext ⟨x, s⟩
      simp only [O, mem_preimage, mem_union, mem_image, mem_prod, mem_ofPred_eq, Prod.exists]
      constructor
      · rintro (⟨w, hw, heq⟩ | ⟨x', s', ⟨hx'G, hs'pos⟩, heq⟩)
        · by_cases hs0 : s = 0
          · subst hs0; rw [hinC_zero] at heq
            exact absurd ((hinS_inj heq) ▸ hw) hnot
          · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
            by_cases hx : x = x0
            · subst hx
              have hc : inC (x0, s) = zStar := by
                have hce : Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, s) =
                    Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, 0) :=
                  Quot.sound ⟨Or.inl smash_bool_x0, Or.inr rfl⟩
                change Quot.mk _ (Sum.inr _) = zStar
                rw [hce]; exact hinC_zero x0
              rw [hc] at heq
              exact absurd ((hinS_inj heq) ▸ hw) hnot
            · by_cases hs1 : s = (1 : unitInterval)
              · subst hs1; rw [hinC_one] at heq
                exact ⟨(hinS_inj heq).symm ▸ hw, zero_lt_one⟩
              · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
                exact absurd heq.symm (hembC_disj_inS (⟨x, hx⟩, ⟨s.1, hspos, hslt⟩) w)
        · have hx'ne : x' ≠ x0 := fun h => hx0_not (h ▸ hx'G)
          by_cases hs'1 : s' = 1
          · subst hs'1; rw [hinC_one] at heq
            by_cases hs1 : s = 1
            · subst hs1; rw [hinC_one] at heq
              exact ⟨(hinS_inj heq) ▸ hx'G, zero_lt_one⟩
            · by_cases hs0 : s = 0
              · subst hs0; rw [hinC_zero] at heq
                exact absurd ((hinS_inj heq) ▸ hx'G) hnot
              · by_cases hx : x = x0
                · subst hx
                  have hc : inC (x0, s) = zStar := by
                    have hce : Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, s) =
                        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, 0) :=
                      Quot.sound ⟨Or.inl smash_bool_x0, Or.inr rfl⟩
                    change Quot.mk _ (Sum.inr _) = zStar; rw [hce]; exact hinC_zero x0
                  rw [hc] at heq; exact absurd ((hinS_inj heq) ▸ hx'G) hnot
                · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
                  have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
                  exact absurd heq.symm (hembC_disj_inS (⟨x, hx⟩, ⟨s.1, hspos, hslt⟩) (β x'))
          · have hs'lt : s'.1 < 1 := lt_of_le_of_ne s'.2.2 (fun h => hs'1 (Subtype.ext h))
            let p' : PunctX × OpenI := (⟨x', hx'ne⟩, ⟨s'.1, hs'pos, hs'lt⟩)
            by_cases hs1 : s = 1
            · subst hs1; rw [hinC_one] at heq; exact absurd heq (hembC_disj_inS p' (β x))
            · by_cases hs0 : s = 0
              · subst hs0; rw [hinC_zero] at heq; exact absurd heq (hembC_disj_inS p' sStar)
              · by_cases hx : x = x0
                · subst hx
                  have hc : inC (x0, s) = zStar := by
                    have hce : Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, s) =
                        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, 0) :=
                      Quot.sound ⟨Or.inl smash_bool_x0, Or.inr rfl⟩
                    change Quot.mk _ (Sum.inr _) = zStar; rw [hce]; exact hinC_zero x0
                  rw [hc] at heq; exact absurd heq (hembC_disj_inS p' sStar)
                · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
                  have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
                  have hp := @hembC_inj p' (⟨x, hx⟩, ⟨s.1, hspos, hslt⟩) heq
                  have hxx : x' = x := congrArg (fun z => z.1.1) hp
                  subst hxx; exact ⟨hx'G, hspos⟩
      · intro h; exact Or.inr ⟨x, s, h, rfl⟩
    rw [hZ_open_iff, hinS_pre, hinC_pre]
    exact ⟨hG, (hG.preimage hβcont).prod (isOpen_lt continuous_const continuous_subtype_val)⟩
  have hinC_x0 : ∀ s : unitInterval, inC (x0, s) = zStar := by
    intro s
    have hce : Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, s) =
        Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x0, 0) :=
      Quot.sound ⟨Or.inl smash_bool_x0, Or.inr rfl⟩
    change Quot.mk _ (Sum.inr _) = zStar; rw [hce]; exact hinC_zero x0
  have hembC_open : IsOpenEmbedding embC := by
    have hcont : Continuous embC :=
      hinC_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (isOpenEmbedding_toUnit.continuous.comp continuous_snd))
    refine .of_continuous_injective_isOpenMap hcont hembC_inj ?_
    intro W hW
    rw [hZ_open_iff]
    refine ⟨?_, ?_⟩
    · convert isOpen_empty
      ext w; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro p _ h; exact hembC_disj_inS p w h
    · have hmap := isOpen_punctX.isOpenEmbedding_subtypeVal.prodMap isOpenEmbedding_toUnit
      have hsat : inC ⁻¹' (embC '' W) =
          (fun p : PunctX × OpenI => (p.1.1, toUnit p.2)) '' W := by
        ext ⟨x, s⟩
        simp only [mem_preimage, mem_image]
        constructor
        · rintro ⟨p, hp, heq⟩
          by_cases hx : x = x0
          · subst hx; rw [hinC_x0] at heq; exact absurd heq (hembC_disj_inS p sStar)
          · by_cases hs0 : s = 0
            · subst hs0; rw [hinC_zero] at heq; exact absurd heq (hembC_disj_inS p sStar)
            · by_cases hs1 : s = (1 : unitInterval)
              · subst hs1; rw [hinC_one] at heq; exact absurd heq (hembC_disj_inS p (β x))
              · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
                have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
                have hpq : p = (⟨x, hx⟩, ⟨s.1, hspos, hslt⟩) := hembC_inj heq
                refine ⟨p, hp, ?_⟩; rw [hpq]; exact Prod.ext rfl (Subtype.ext rfl)
        · rintro ⟨p, hp, heq⟩; rw [← heq]; exact ⟨p, hp, rfl⟩
      exact hsat.symm ▸ hmap.isOpenMap W hW
  have hZ_decomp : ∀ z : Z,
      z = zStar ∨ z ∈ range (inS ∘ wdgV0) ∨ z ∈ range (inS ∘ wdgV1) ∨ z ∈ range embC := by
    intro z
    obtain ⟨u, rfl⟩ := Quot.exists_rep z
    cases u with
    | inl w =>
      rcases wdgSusp_trichotomy w with rfl | ⟨p, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨p, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
    | inr c =>
      obtain ⟨⟨a, s⟩, rfl⟩ := Quot.exists_rep c
      obtain ⟨x, rfl⟩ := smash_bool_homeomorph.surjective a
      change inC (x, s) = _ ∨ _
      by_cases hx : x = x0
      · subst hx; exact Or.inl (hinC_x0 s)
      · by_cases hs0 : s = 0
        · subst hs0; exact Or.inl (hinC_zero x)
        · by_cases hs1 : s = (1 : unitInterval)
          · subst hs1
            have hc1 : Quot.mk (mappingConeRel Sm smBase WdgSusp α)
                (Sum.inr (Quot.mk (reducedConeRel Sm smBase) (smash_bool_homeomorph x, 1))) =
                inS (β x) := hinC_one x
            rcases wdgSusp_trichotomy (β x) with h0 | ⟨p, hp⟩ | ⟨t, ht⟩
            · exact Or.inl (hc1.trans (congrArg inS h0))
            · exact Or.inr (Or.inl ⟨p, (congrArg inS hp).trans hc1.symm⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨t, (congrArg inS ht).trans hc1.symm⟩))
          · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
            have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
            exact Or.inr (Or.inr (Or.inr ⟨(⟨x, hx⟩, ⟨s.1, hspos, hslt⟩), rfl⟩))
  -- Step 1: h zStar = pStar
  have hzStar_cl : zStar ∈ closure (Stratum0 Z) := by
    rw [_root_.mem_closure_iff]
    intro O hO hzO
    have hcont : Continuous (fun s : unitInterval => inC (zPt 0, s)) :=
      hinC_cont.comp (Continuous.prodMk_right (zPt 0))
    have h0 : (0 : unitInterval) ∈ (fun s : unitInterval => inC (zPt 0, s)) ⁻¹' O := by
      simpa [hinC_zero (zPt 0)] using hzO
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hcont) 0 h0
    let r : ℝ := min (1 / 2) (ε / 2)
    have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p : PunctX × OpenI := (⟨zPt 0, zPt_ne_x0 0⟩, ⟨r, hr0, hr1⟩)
    have hdist : dist (toUnit p.2) 0 < ε := by
      change |r - 0| < ε; rw [sub_zero, abs_of_pos hr0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨embC p, hb hdist,
      (mem_stratum0_of_openEmbedding hembC_open p).mp ((stratum0_punctProd_iff p).mpr rfl)⟩
  have hzStar_unb : IsUnb Z zStar := by
    intro n O hO hzO
    have hcont : Continuous (fun s : unitInterval => inC (zPt n, s)) :=
      hinC_cont.comp (Continuous.prodMk_right (zPt n))
    have h0 : (0 : unitInterval) ∈ (fun s : unitInterval => inC (zPt n, s)) ⁻¹' O := by
      simpa [hinC_zero (zPt n)] using hzO
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hcont) 0 h0
    let r : ℝ := min (1 / 2) (ε / 2)
    have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p : PunctX × OpenI := (⟨zPt n, zPt_ne_x0 n⟩, ⟨r, hr0, hr1⟩)
    have hdist : dist (toUnit p.2) 0 < ε := by
      change |r - 0| < ε; rw [sub_zero, abs_of_pos hr0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨embC p, hb hdist, fun hle => not_hasBaseLE_zPt n p.2 ?_⟩
    have h1 := (hasBaseLE_of_openEmbedding hembC_open p (kappa n)).mpr hle
    have h2 := (hasBaseLE_of_openEmbedding isOpenEmbedding_punctProd p (kappa n)).mp h1
    exact hasBaseLE_mono h2 (kappa_mono (by omega))
  have hh_star : h zStar = pStar := by
    apply (prodSusp_pStar_char (h zStar)).mp
    refine ⟨?_, (isUnb_homeomorph h zStar).mp hzStar_unb⟩
    have hseq : h '' Stratum0 Z = Stratum0 ProdSusp := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact (mem_stratum0_homeomorph h z).mp hz
      · intro hw; refine ⟨h.symm w, ?_, h.apply_symm_apply w⟩
        rw [mem_stratum0_homeomorph h, h.apply_symm_apply]; exact hw
    rw [← hseq, ← h.image_closure]
    exact ⟨zStar, hzStar_cl, rfl⟩
  -- Step 2: Connected-component decomposition of Z \ {zStar} ≃ₜ ProdSusp \ {pStar} = U0 ⊔ U1
  let V0 : Set Z := range (inS ∘ wdgV0)
  let V1 : Set Z := range (inS ∘ wdgV1)
  let VC : Set Z := range embC
  let U0 : Set ProdSusp := range embU0
  let U1 : Set ProdSusp := range embU1
  have hhalf : OpenI := ⟨1 / 2, by norm_num, by norm_num⟩
  let hp0 : PunctX × OpenI := (⟨zPt 0, zPt_ne_x0 0⟩, hhalf)
  have hV0_conn : IsConnected V0 := by
    have hcont : Continuous (inS ∘ wdgV0) := hinS_cont.comp
      (continuous_quot_mk.comp
        ((continuous_quot_mk.comp (continuous_inl.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (isOpenEmbedding_toUnit.continuous.comp continuous_snd)))
    exact isConnected_range hcont
  have hV1_conn : IsConnected V1 := by
    have hcont : Continuous (inS ∘ wdgV1) := hinS_cont.comp
      (continuous_quot_mk.comp
        (continuous_const.prodMk (isOpenEmbedding_toUnit.continuous.comp continuous_id)))
    exact isConnected_range hcont
  have hVC_conn : IsConnected VC := isConnected_range hembC_open.continuous
  have hU0_open : IsOpen U0 := isOpenEmbedding_embU0.isOpen_range
  have hU1_open : IsOpen U1 := isOpenEmbedding_embU1.isOpen_range
  have hU0_conn : IsConnected U0 := isConnected_range isOpenEmbedding_embU0.continuous
  have hU1_conn : IsConnected U1 := by
    have hne : U1.Nonempty := ⟨embU1 (x0, hhalf), mem_range_self _⟩
    have hXconn : IsPathConnected (Set.univ : Set CounterX) := by
      refine ⟨x0, trivial, fun x _ => ?_⟩
      by_cases hx : x = x0
      · subst hx; exact JoinedIn.refl trivial
      · have h01 : JoinedIn Set.univ x0 (CounterX.base 1) :=
          ⟨{ toFun := CounterX.base, continuous_toFun := continuous_base,
             source' := rfl, target' := rfl }, fun _ => trivial⟩
        obtain ⟨γ, _⟩ := counterX_punct_pathConnected.joinedIn _
          (show CounterX.base 1 ≠ x0 from fun h => by simpa using CounterX.base.inj h) x hx
        exact h01.trans ⟨γ, fun _ => trivial⟩
    have : PathConnectedSpace CounterX := pathConnectedSpace_iff_univ.mpr hXconn
    exact isConnected_range isOpenEmbedding_embU1.continuous
  have hcl_hit : ∀ x : CounterX, x ≠ x0 → inS (β x) ∈ closure VC := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro O hO hβO
    have hcont : Continuous (fun s : unitInterval => inC (x, s)) :=
      hinC_cont.comp (Continuous.prodMk_right x)
    have h1 : (1 : unitInterval) ∈ (fun s : unitInterval => inC (x, s)) ⁻¹' O := by
      simpa [hinC_one x] using hβO
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hcont) 1 h1
    let r : ℝ := max (1 / 2) (1 - ε / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    let p : PunctX × OpenI := (⟨x, hx⟩, ⟨r, hr0, hr1⟩)
    have hdist : dist (toUnit p.2) 1 < ε := by
      change |r - 1| < ε; rw [abs_of_neg (by linarith)]
      have : 1 - ε / 2 ≤ r := le_max_right _ _; linarith
    exact ⟨embC p, hb hdist, mem_range_self p⟩
  have hV_union : V0 ∪ V1 ∪ VC = {zStar}ᶜ := by
    ext z
    simp only [mem_union, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ((⟨p, rfl⟩ | ⟨t, rfl⟩) | ⟨p, rfl⟩)
      · intro h; exact wdgSusp_disjoint.1 ⟨p, hinS_inj h⟩
      · intro h; exact wdgSusp_disjoint.2.1 ⟨t, hinS_inj h⟩
      · exact fun h => hembC_disj_inS p sStar h
    · intro hne
      rcases hZ_decomp z with rfl | h0 | h1 | hc
      · exact absurd rfl hne
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr hc
  have hU_union : U0 ∪ U1 = {pStar}ᶜ := by
    ext w
    simp only [mem_union, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro (h0 | h1)
      · rintro rfl; exact prodSusp_disjoint.1 h0
      · rintro rfl; exact prodSusp_disjoint.2.1 h1
    · intro hne
      rcases prodSusp_trichotomy w with rfl | h0 | h1
      · exact absurd rfl hne
      · exact Or.inl h0
      · exact Or.inr h1
  have hh_compl : h '' {zStar}ᶜ = {pStar}ᶜ := by
    ext w; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; intro heq; exact hz (h.injective (heq.trans hh_star.symm))
    · intro hw; refine ⟨h.symm w, fun heq => hw ?_, h.apply_symm_apply w⟩
      rw [← h.apply_symm_apply w, heq, hh_star]
  have not_conn_pcompl : ¬ IsPreconnected ({pStar}ᶜ : Set ProdSusp) := by
    intro hpc
    have hsub : ({pStar}ᶜ : Set ProdSusp) ⊆ U0 ∪ U1 := hU_union.symm.subset
    have hn0 : (({pStar}ᶜ : Set ProdSusp) ∩ U0).Nonempty :=
      ⟨embU0 hp0, by rw [← hU_union]; exact Or.inl (mem_range_self _), mem_range_self _⟩
    have hn1 : (({pStar}ᶜ : Set ProdSusp) ∩ U1).Nonempty :=
      ⟨embU1 (x0, hhalf), by rw [← hU_union]; exact Or.inr (mem_range_self _), mem_range_self _⟩
    obtain ⟨w, _, hw0, hw1⟩ := hpc U0 U1 hU0_open hU1_open hsub hn0 hn1
    exact Set.disjoint_left.mp prodSusp_disjoint.2.2 hw0 hw1
  have hno_hit0 : ¬ ∃ x : CounterX, β x ∈ range wdgV0 := by
    rintro ⟨x, hx0⟩
    have hxne : x ≠ x0 := fun h => wdgSusp_disjoint.1 (hβ0 ▸ h ▸ hx0)
    have h0C_conn : IsConnected (V0 ∪ VC) := by
      have h1 : IsConnected (VC ∪ {inS (β x)}) :=
        ⟨hVC_conn.1.mono subset_union_left,
          hVC_conn.2.subset_closure subset_union_left
            (union_subset subset_closure (singleton_subset_iff.mpr (hcl_hit x hxne)))⟩
      have h2 : (V0 ∩ (VC ∪ {inS (β x)})).Nonempty := by
        rcases hx0 with ⟨p, hp⟩
        exact ⟨inS (β x), ⟨p, congrArg inS hp⟩, Or.inr rfl⟩
      have hu12 : IsConnected (V0 ∪ (VC ∪ {inS (β x)})) :=
        ⟨hV0_conn.1.mono subset_union_left, hV0_conn.2.union' h2 h1.2⟩
      have hset : V0 ∪ VC = V0 ∪ (VC ∪ {inS (β x)}) := by
        rcases hx0 with ⟨p, hp⟩
        have hmem : inS (β x) ∈ V0 := ⟨p, show inS (wdgV0 p) = inS (β x) from congrArg inS hp⟩
        ext z; simp only [mem_union, mem_singleton_iff]
        exact ⟨fun hz => hz.elim Or.inl (fun hc => Or.inr (Or.inl hc)),
          fun hz => hz.elim Or.inl (fun hc => hc.elim Or.inr (fun he => he ▸ Or.inl hmem))⟩
      rwa [hset]
    by_cases hhit1 : ∃ y : CounterX, β y ∈ range wdgV1
    · rcases hhit1 with ⟨y, hy1⟩
      have hyne : y ≠ x0 := fun h => wdgSusp_disjoint.2.1 (hβ0 ▸ h ▸ hy1)
      have h1C_conn : IsConnected (V1 ∪ VC) := by
        have h1 : IsConnected (VC ∪ {inS (β y)}) :=
          ⟨hVC_conn.1.mono subset_union_left,
            hVC_conn.2.subset_closure subset_union_left
              (union_subset subset_closure (singleton_subset_iff.mpr (hcl_hit y hyne)))⟩
        rcases hy1 with ⟨t, ht⟩
        have hmem : inS (β y) ∈ V1 := ⟨t, congrArg inS ht⟩
        have h2 : (V1 ∩ (VC ∪ {inS (β y)})).Nonempty := ⟨inS (β y), hmem, Or.inr rfl⟩
        have hu12 : IsConnected (V1 ∪ (VC ∪ {inS (β y)})) :=
          ⟨hV1_conn.1.mono subset_union_left, hV1_conn.2.union' h2 h1.2⟩
        have hset : V1 ∪ VC = V1 ∪ (VC ∪ {inS (β y)}) := by
          ext z; simp only [mem_union, mem_singleton_iff]
          exact ⟨fun hz => hz.elim Or.inl (fun hc => Or.inr (Or.inl hc)),
            fun hz => hz.elim Or.inl (fun hc => hc.elim Or.inr (fun he => he ▸ Or.inl hmem))⟩
        rwa [hset]
      have hall : IsConnected ({zStar}ᶜ : Set Z) := by
        have hun : (V0 ∪ VC) ∪ (V1 ∪ VC) = {zStar}ᶜ := by
          rw [← hV_union]; ext z; simp only [mem_union]; tauto
        rw [← hun]
        have h12 : ((V0 ∪ VC) ∩ (V1 ∪ VC)).Nonempty :=
          ⟨embC hp0, Or.inr (mem_range_self _), Or.inr (mem_range_self _)⟩
        exact ⟨h0C_conn.1.mono subset_union_left, h0C_conn.2.union' h12 h1C_conn.2⟩
      exact not_conn_pcompl (hh_compl ▸ (hall.image h h.continuous.continuousOn).2)
    · have hβ_miss1 : β ⁻¹' range wdgV1 = ∅ := by
        ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hy => hhit1 ⟨y, hy⟩
      have hV1_open : IsOpen V1 := by
        have hm := mkOpenZ (range wdgV1) (image_univ (f := wdgV1) ▸ isOpen_wdgV1_image Set.univ isOpen_univ)
          wdgSusp_disjoint.2.1
        rw [hβ_miss1, empty_prod, image_empty, union_empty] at hm
        simpa [V1, Set.range_comp] using hm
      have hembV1 : IsOpenEmbedding (inS ∘ wdgV1) := by
        have hcont : Continuous (inS ∘ wdgV1) := hinS_cont.comp
          (continuous_quot_mk.comp
            (continuous_const.prodMk (isOpenEmbedding_toUnit.continuous.comp continuous_id)))
        refine .of_continuous_injective_isOpenMap hcont (hinS_inj.comp wdgV1_injective) ?_
        intro W hW
        have hm := mkOpenZ (wdgV1 '' W) (isOpen_wdgV1_image W hW)
          (fun h => wdgSusp_disjoint.2.1 (image_subset_range _ _ h))
        have hem : β ⁻¹' (wdgV1 '' W) = ∅ :=
          subset_eq_empty (preimage_mono (image_subset_range _ _)) hβ_miss1
        rw [hem, empty_prod, image_empty, union_empty, ← image_comp] at hm
        exact hm
      have hV1_first : ∀ z ∈ V1, HasBaseLE Z z (kappa 1) := by
        rintro _ ⟨t, rfl⟩
        exact (hasBaseLE_of_openEmbedding hembV1 t (kappa 1)).mp (hasBaseLE_of_firstCountable t 1)
      have hhV1_open : IsOpen (h '' V1) := h.isOpenMap V1 hV1_open
      have hhV1_sub : h '' V1 ⊆ U0 ∪ U1 := by
        rw [hU_union, ← hh_compl]
        exact image_mono (by rw [← hV_union]; exact fun z hz => Or.inl (Or.inr hz))
      -- Show V0 ∪ VC is open directly
      have h0C_open' : IsOpen (V0 ∪ VC) := by
        have hm := mkOpenZ (range wdgV0)
          (by simpa using isOpen_wdgV0_image Set.univ isOpen_univ) wdgSusp_disjoint.1
        have hun : (inS '' range wdgV0 ∪
            inC '' ((β ⁻¹' range wdgV0) ×ˢ {s : unitInterval | 0 < s.1})) ∪ VC = V0 ∪ VC := by
          ext z; simp only [mem_union, mem_image, mem_prod, mem_preimage, mem_ofPred_eq,
            Prod.exists]
          constructor
          · rintro ((⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨y, s, ⟨hy, hspos⟩, rfl⟩) | hvc)
            · exact Or.inl ⟨p, rfl⟩
            · by_cases hs1 : s = (1 : unitInterval)
              · subst hs1; rw [hinC_one]; rcases hy with ⟨p, hp⟩
                exact Or.inl ⟨p, congrArg inS hp⟩
              · have hyne : y ≠ x0 := fun h => wdgSusp_disjoint.1 (hβ0 ▸ h ▸ hy)
                have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
                exact Or.inr ⟨(⟨y, hyne⟩, ⟨s.1, hspos, hslt⟩), rfl⟩
            · exact Or.inr hvc
          · rintro (⟨p, rfl⟩ | hvc)
            · exact Or.inl (Or.inl ⟨wdgV0 p, mem_range_self p, rfl⟩)
            · exact Or.inr hvc
        rw [← hun]; exact hm.union hembC_open.isOpen_range
      have hV1_disj : Disjoint V1 (V0 ∪ VC) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, rfl⟩ (⟨p, h⟩ | ⟨p, h⟩)
        · exact Set.disjoint_left.mp wdgSusp_disjoint.2.2 (mem_range_self p)
            ⟨t, (hinS_inj h).symm⟩
        · exact hembC_disj_inS p (wdgV1 t) h
      -- Either U0 ⊆ h '' V1 or U1 ⊆ h '' V1
      have hmeet : (U0 ∩ h '' V1).Nonempty ∨ (U1 ∩ h '' V1).Nonempty := by
        have hw : h (inS (wdgV1 hhalf)) ∈ U0 ∪ U1 := hhV1_sub ⟨_, mem_range_self _, rfl⟩
        rcases hw with h0 | h1
        · exact Or.inl ⟨_, h0, _, mem_range_self _, rfl⟩
        · exact Or.inr ⟨_, h1, _, mem_range_self _, rfl⟩
      rcases hmeet with hm0 | hm1
      · have hU0_sub : U0 ⊆ h '' V1 := by
          by_contra hnsub
          obtain ⟨u, hu0, hun⟩ := Set.not_subset.mp hnsub
          have hu_other : u ∈ h '' (V0 ∪ VC) := by
            have : u ∈ h '' {zStar}ᶜ := by rw [hh_compl, ← hU_union]; exact Or.inl hu0
            rcases this with ⟨z, hz, rfl⟩
            rw [← hV_union] at hz
            refine ⟨z, ?_, rfl⟩
            rcases hz with (h0 | h1) | hc
            · exact Or.inl h0
            · exact absurd ⟨z, h1, rfl⟩ hun
            · exact Or.inr hc
          obtain ⟨w, _, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩ :=
            hU0_conn.2 (h '' V1) (h '' (V0 ∪ VC)) hhV1_open (h.isOpenMap _ h0C_open')
              (fun y hy => by
                have : y ∈ h '' {zStar}ᶜ := by rw [hh_compl, ← hU_union]; exact Or.inl hy
                rcases this with ⟨z, hz, rfl⟩
                rw [← hV_union] at hz
                rcases hz with (h0 | h1) | hc
                · exact Or.inr ⟨z, Or.inl h0, rfl⟩
                · exact Or.inl ⟨z, h1, rfl⟩
                · exact Or.inr ⟨z, Or.inr hc, rfl⟩)
              hm0 ⟨u, hu0, hu_other⟩
          cases h.injective heq
          exact Set.disjoint_left.mp hV1_disj hz₁ hz₂
        rcases hU0_sub (mem_range_self hp0) with ⟨z, hzV1, heq⟩
        have hb1 : HasBaseLE ProdSusp (embU0 hp0) (kappa 1) :=
          heq ▸ (hasBaseLE_homeomorph h z (kappa 1)).mp (hV1_first z hzV1)
        have hb2 := (hasBaseLE_of_openEmbedding isOpenEmbedding_embU0 hp0 (kappa 1)).mpr hb1
        have hb3 := (hasBaseLE_of_openEmbedding isOpenEmbedding_punctProd hp0 (kappa 1)).mp hb2
        have hb4 : HasBaseLE (CounterX × OpenI) (zPt 0, hhalf) (kappa (3 * 0 + 1)) := hb3
        exact not_hasBaseLE_zPt 0 hhalf hb4
      · have hU1_sub : U1 ⊆ h '' V1 := by
          by_contra hnsub
          obtain ⟨u, hu1, hun⟩ := Set.not_subset.mp hnsub
          have hu_other : u ∈ h '' (V0 ∪ VC) := by
            have : u ∈ h '' {zStar}ᶜ := by rw [hh_compl, ← hU_union]; exact Or.inr hu1
            rcases this with ⟨z, hz, rfl⟩
            rw [← hV_union] at hz
            refine ⟨z, ?_, rfl⟩
            rcases hz with (h0 | h1) | hc
            · exact Or.inl h0
            · exact absurd ⟨z, h1, rfl⟩ hun
            · exact Or.inr hc
          obtain ⟨w, _, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩ :=
            hU1_conn.2 (h '' V1) (h '' (V0 ∪ VC)) hhV1_open (h.isOpenMap _ h0C_open')
              (fun y hy => by
                have : y ∈ h '' {zStar}ᶜ := by rw [hh_compl, ← hU_union]; exact Or.inr hy
                rcases this with ⟨z, hz, rfl⟩
                rw [← hV_union] at hz
                rcases hz with (h0 | h1) | hc
                · exact Or.inr ⟨z, Or.inl h0, rfl⟩
                · exact Or.inl ⟨z, h1, rfl⟩
                · exact Or.inr ⟨z, Or.inr hc, rfl⟩)
              hm1 ⟨u, hu1, hu_other⟩
          cases h.injective heq
          exact Set.disjoint_left.mp hV1_disj hz₁ hz₂
        rcases hU1_sub (mem_range_self (zPt 0, hhalf)) with ⟨z, hzV1, heq⟩
        have hb1 : HasBaseLE ProdSusp (embU1 (zPt 0, hhalf)) (kappa 1) :=
          heq ▸ (hasBaseLE_homeomorph h z (kappa 1)).mp (hV1_first z hzV1)
        have hb2 :=
          (hasBaseLE_of_openEmbedding isOpenEmbedding_embU1 (zPt 0, hhalf) (kappa 1)).mpr hb1
        exact not_hasBaseLE_zPt 0 hhalf hb2
  -- Hence β ⁻¹' range wdgV0 = ∅, so V0 is open in Z and W1 = V1 ∪ VC is open in Z!
  have hβ_miss0 : β ⁻¹' range wdgV0 = ∅ := by
    ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun hx => hno_hit0 ⟨x, hx⟩
  have hembV0 : IsOpenEmbedding (inS ∘ wdgV0) := by
    have hcont : Continuous (inS ∘ wdgV0) := hinS_cont.comp
      (continuous_quot_mk.comp
        ((continuous_quot_mk.comp (continuous_inl.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (isOpenEmbedding_toUnit.continuous.comp continuous_snd)))
    refine .of_continuous_injective_isOpenMap hcont (hinS_inj.comp wdgV0_injective) ?_
    intro W hW
    have hm := mkOpenZ (wdgV0 '' W) (isOpen_wdgV0_image W hW)
      (fun h => wdgSusp_disjoint.1 (image_subset_range _ _ h))
    have hem : β ⁻¹' (wdgV0 '' W) = ∅ :=
      subset_eq_empty (preimage_mono (image_subset_range _ _)) hβ_miss0
    rw [hem, empty_prod, image_empty, union_empty, ← image_comp] at hm
    exact hm
  have hV0_not_unb : ∀ z ∈ V0, ¬ IsUnb Z z := by
    rintro _ ⟨p, rfl⟩
    rw [← isUnb_of_openEmbedding hembV0 p]
    exact not_isUnb_punctProd p
  have hVC_not_unb : ∀ z ∈ VC, ¬ IsUnb Z z := by
    rintro _ ⟨p, rfl⟩
    rw [← isUnb_of_openEmbedding hembC_open p]
    exact not_isUnb_punctProd p
  -- Step 3: Pull back the unbounded-character arc {(x0, t) | t ∈ (0, 1)} ⊆ U1 into V1!
  let L : Set Z := h.symm '' (embU1 '' ({x0} ×ˢ (Set.univ : Set OpenI)))
  have hL_sub_V1 : L ⊆ V1 := by
    rintro _ ⟨_, ⟨⟨_, t⟩, ⟨rfl, _⟩, rfl⟩, rfl⟩
    have hunbE : IsUnb ProdSusp (embU1 (x0, t)) :=
      (isUnb_of_openEmbedding isOpenEmbedding_embU1 (x0, t)).mp ((isUnb_prod_iff x0 t).mpr rfl)
    have hunbZ : IsUnb Z (h.symm (embU1 (x0, t))) :=
      (isUnb_homeomorph h.symm (embU1 (x0, t))).mp hunbE
    have hne : h.symm (embU1 (x0, t)) ≠ zStar := by
      intro heq
      apply prodSusp_disjoint.2.1
      refine ⟨(x0, t), ?_⟩
      rw [← hh_star, ← heq, h.apply_symm_apply]
    rcases hZ_decomp (h.symm (embU1 (x0, t))) with h0 | h0 | h1 | hc
    · exact absurd h0 hne
    · exact absurd hunbZ (hV0_not_unb _ h0)
    · exact h1
    · exact absurd hunbZ (hVC_not_unb _ hc)
  have hL_conn : IsConnected L := by
    have harc : IsConnected (Set.univ : Set OpenI) := openI_pathConnected.isConnected
    have hcont : Continuous (fun t : OpenI => h.symm (embU1 (x0, t))) :=
      h.symm.continuous.comp (isOpenEmbedding_embU1.continuous.comp (Continuous.prodMk_right x0))
    have heq : L = range (fun t : OpenI => h.symm (embU1 (x0, t))) := by
      ext z; simp [L]
    rw [heq]; exact isConnected_range hcont
  -- (inS ∘ wdgV1) : OpenI → Z is a topological embedding!
  let ι1 : OpenI → Z := inS ∘ wdgV1
  have hι1_inj : Function.Injective ι1 := hinS_inj.comp wdgV1_injective
  have hι1_ind : Topology.IsInducing ι1 := by
    rw [isInducing_iff_nhds]
    intro t
    refine le_antisymm ?_ ?_
    · have hcont : Continuous ι1 := hinS_cont.comp
        (continuous_quot_mk.comp
          (continuous_const.prodMk (isOpenEmbedding_toUnit.continuous.comp continuous_id)))
      exact hcont.continuousAt.le_comap
    · intro S hS
      rcases _root_.mem_nhds_iff.mp hS with ⟨W, hWS, hWopen, htW⟩
      let Ω := inS '' (wdgV1 '' W) ∪
        inC '' ((β ⁻¹' (wdgV1 '' W)) ×ˢ {s : unitInterval | 0 < s.1})
      have hΩopen : IsOpen Ω := mkOpenZ (wdgV1 '' W) (isOpen_wdgV1_image W hWopen)
        (fun h => wdgSusp_disjoint.2.1 (image_subset_range _ _ h))
      have htΩ : ι1 t ∈ Ω := Or.inl ⟨wdgV1 t, ⟨t, htW, rfl⟩, rfl⟩
      refine Filter.mem_of_superset (Filter.preimage_mem_comap (hΩopen.mem_nhds htΩ)) ?_
      intro s hs
      apply hWS
      rcases hs with ⟨_, ⟨s', hs'W, rfl⟩, heq⟩ | ⟨⟨x, r⟩, ⟨hxW, hrpos⟩, heq⟩
      · exact (hι1_inj heq) ▸ hs'W
      · by_cases hr1 : r = 1
        · subst hr1; rw [hinC_one] at heq
          rcases hxW with ⟨s', hs'W, hβeq⟩
          have : ι1 s' = ι1 s := (congrArg inS hβeq).trans heq
          exact (hι1_inj this) ▸ hs'W
        · have hxne : x ≠ x0 := fun h => by
            subst h
            have hxW' : β x0 ∈ wdgV1 '' W := hxW
            rw [hβ0] at hxW'
            exact wdgSusp_disjoint.2.1 (image_subset_range _ _ hxW')
          have hrpos' : 0 < r.1 := hrpos
          have hrlt : r.1 < 1 := lt_of_le_of_ne r.2.2 (fun h => hr1 (Subtype.ext h))
          exact absurd heq (hembC_disj_inS (⟨x, hxne⟩, ⟨r.1, hrpos', hrlt⟩) (wdgV1 s))
  -- Therefore J := Subtype.val '' (ι1 ⁻¹' L) ⊆ (0, 1) is connected and contains two distinct points!
  let J : Set OpenI := ι1 ⁻¹' L
  have hJ_conn : IsConnected J := by
    have himg : ι1 '' J = L := image_preimage_eq_of_subset hL_sub_V1
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := hL_conn.1
      rcases hL_sub_V1 hz with ⟨t, rfl⟩
      exact ⟨t, hz⟩
    · intro U V hU hV hsub hJU hJV
      rcases hι1_ind.isOpen_iff.mp hU with ⟨U', hU', rfl⟩
      rcases hι1_ind.isOpen_iff.mp hV with ⟨V', hV', rfl⟩
      have hsub' : L ⊆ U' ∪ V' := by
        rw [← himg]; rintro _ ⟨s, hs, rfl⟩; exact hsub hs
      have hLU : (L ∩ U').Nonempty := by
        rcases hJU with ⟨s, hs, hsU⟩; exact ⟨ι1 s, himg ▸ ⟨s, hs, rfl⟩, hsU⟩
      have hLV : (L ∩ V').Nonempty := by
        rcases hJV with ⟨s, hs, hsV⟩; exact ⟨ι1 s, himg ▸ ⟨s, hs, rfl⟩, hsV⟩
      rcases hL_conn.2 U' V' hU' hV' hsub' hLU hLV with ⟨z, hzL, hzU, hzV⟩
      rcases hL_sub_V1 hzL with ⟨s, hs⟩; rw [← hs] at hzL hzU hzV
      exact ⟨s, hzL, hzU, hzV⟩
  let tA : OpenI := ⟨1 / 3, by norm_num, by norm_num⟩
  let tB : OpenI := ⟨2 / 3, by norm_num, by norm_num⟩
  have hzA : h.symm (embU1 (x0, tA)) ∈ L := ⟨_, ⟨(x0, tA), ⟨rfl, trivial⟩, rfl⟩, rfl⟩
  have hzB : h.symm (embU1 (x0, tB)) ∈ L := ⟨_, ⟨(x0, tB), ⟨rfl, trivial⟩, rfl⟩, rfl⟩
  rcases hL_sub_V1 hzA with ⟨sA, hsA⟩
  rcases hL_sub_V1 hzB with ⟨sB, hsB⟩
  have hsA_ne_sB : sA.1 ≠ sB.1 := by
    intro heq
    have hsAB : sA = sB := Subtype.ext heq
    subst hsAB
    have hemb_eq : embU1 (x0, tA) = embU1 (x0, tB) :=
      h.symm.injective (hsA.symm.trans hsB)
    have htAB : tA = tB := (Prod.mk.inj (isOpenEmbedding_embU1.injective hemb_eq)).2
    have : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val htAB
    norm_num at this
  let a : ℝ := min sA.1 sB.1
  let b : ℝ := max sA.1 sB.1
  have hab : a < b := by
    rcases lt_or_gt_of_ne hsA_ne_sB with hlt | hgt
    · exact (min_eq_left hlt.le).trans_lt (hlt.trans_eq (max_eq_right hlt.le).symm)
    · exact (min_eq_right hgt.le).trans_lt (hgt.trans_eq (max_eq_left hgt.le).symm)
  have ha0 : 0 < a := lt_min sA.2.1 sB.2.1
  have hb1 : b < 1 := max_lt sA.2.2 sB.2.2
  have hJR_conn : IsConnected (Subtype.val '' J : Set ℝ) :=
    hJ_conn.image Subtype.val continuous_subtype_val.continuousOn
  have haJ : a ∈ (Subtype.val '' J : Set ℝ) := by
    rcases min_cases sA.1 sB.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨sA, by show (inS ∘ wdgV1) sA ∈ L; rwa [hsA], h1.symm⟩
    · exact ⟨sB, by show (inS ∘ wdgV1) sB ∈ L; rwa [hsB], h1.symm⟩
  have hbJ : b ∈ (Subtype.val '' J : Set ℝ) := by
    rcases max_cases sA.1 sB.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨sA, by show (inS ∘ wdgV1) sA ∈ L; rwa [hsA], h1.symm⟩
    · exact ⟨sB, by show (inS ∘ wdgV1) sB ∈ L; rwa [hsB], h1.symm⟩
  have hIcc_sub : Set.Icc a b ⊆ Subtype.val '' J := hJR_conn.Icc_subset haJ hbJ
  have hIcc_unb : ∀ t : OpenI, a ≤ t.1 → t.1 ≤ b → IsUnb Z (ι1 t) := by
    intro t hta htb
    rcases hIcc_sub ⟨hta, htb⟩ with ⟨t', ht'J, heq⟩
    cases Subtype.ext heq
    rcases ht'J with ⟨_, ⟨⟨_, u⟩, ⟨rfl, _⟩, rfl⟩, hzeq⟩
    have hunbE : IsUnb ProdSusp (embU1 (x0, u)) :=
      (isUnb_of_openEmbedding isOpenEmbedding_embU1 (x0, u)).mp ((isUnb_prod_iff x0 u).mpr rfl)
    exact hzeq ▸ (isUnb_homeomorph h.symm (embU1 (x0, u))).mp hunbE
  -- Step 4: Construct the local neighborhood Ω of ι1 pMid and derive the cardinal contradiction!
  let K : Set WdgSusp := wdgV1 '' {t : OpenI | a ≤ t.1 ∧ t.1 ≤ b}
  have hK_closed : IsClosed K := isClosed_wdgV1_Icc ha0 hb1
  have hx0_notK : x0 ∉ β ⁻¹' K := by
    intro hx; rw [mem_preimage, hβ0] at hx
    exact wdgSusp_disjoint.2.1 (image_subset_range _ _ hx)
  have hKcompl_open : IsOpen ((β ⁻¹' K)ᶜ) := (hK_closed.preimage hβcont).isOpen_compl
  obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hKcompl_open.1 0 hx0_notK
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hz_avoid : ∀ m ≥ N, zPt m ∉ β ⁻¹' K := by
    intro m hm
    apply hbδ
    change |(zVal m).1 - 0| < δ
    rw [sub_zero, abs_of_pos (zVal_pos m)]; dsimp [zVal]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ).mp hN
    have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let Bset : Set OpenI := {t : OpenI | a < t.1 ∧ t.1 < b}
  have hBset_open : IsOpen Bset :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  let B : Set WdgSusp := wdgV1 '' Bset
  have hBK : B ⊆ K := image_mono fun _ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩
  let Ω : Set Z := inS '' B ∪ inC '' ((β ⁻¹' B) ×ˢ {s : unitInterval | 0 < s.1})
  have hΩ_open : IsOpen Ω := mkOpenZ B (isOpen_wdgV1_image Bset hBset_open)
    (fun h => wdgSusp_disjoint.2.1 (image_subset_range _ _ h))
  let pMid : OpenI := ⟨(a + b) / 2, by linarith, by linarith⟩
  have hpMid_B : pMid ∈ Bset := ⟨by change a < (a + b) / 2; linarith,
    by change (a + b) / 2 < b; linarith⟩
  have hpMid_Ω : ι1 pMid ∈ Ω := Or.inl ⟨wdgV1 pMid, ⟨pMid, hpMid_B, rfl⟩, rfl⟩
  have hΩ_dichot : ∀ z ∈ Ω, IsUnb Z z ∨ HasBaseLE Z z (kappa (3 * N + 2)) := by
    rintro z (⟨_, ⟨t, ⟨hta, htb⟩, rfl⟩, rfl⟩ | ⟨⟨x, s⟩, ⟨hxB, hspos⟩, rfl⟩)
    · exact Or.inl (hIcc_unb t hta.le htb.le)
    · by_cases hs1 : s = (1 : unitInterval)
      · subst hs1; rw [hinC_one]
        dsimp only at hxB
        rcases hxB with ⟨t, ⟨hta, htb⟩, hβeq⟩
        rw [← hβeq]; exact Or.inl (hIcc_unb t hta.le htb.le)
      · right
        have hxK : x ∈ β ⁻¹' K := hBK hxB
        have hxne : x ≠ x0 := fun h => hx0_notK (h ▸ hxK)
        have havoid : ∀ m ≥ N, x ≠ zPt m := fun m hm h => hz_avoid m hm (h ▸ hxK)
        have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 (fun h => hs1 (Subtype.ext h))
        let p : PunctX × OpenI := (⟨x, hxne⟩, ⟨s.1, hspos, hslt⟩)
        have h1 : HasBaseLE (CounterX × OpenI) (x, p.2) (kappa (3 * N + 2)) :=
          hasBaseLE_of_avoid_zPt hxne havoid p.2
        have h2 :=
          (hasBaseLE_of_openEmbedding isOpenEmbedding_punctProd p (kappa (3 * N + 2))).mpr h1
        exact (hasBaseLE_of_openEmbedding hembC_open p (kappa (3 * N + 2))).mp h2
  -- Map Ω to ProdSusp around h (ι1 pMid) = embU1 (x0, u₀) and pick m ≥ N + 1 with zPt m inside!
  have hpMid_J : pMid ∈ J := by
    rcases hIcc_sub ⟨hpMid_B.1.le, hpMid_B.2.le⟩ with ⟨t', ht'J, heq⟩
    cases Subtype.ext heq; exact ht'J
  rcases hpMid_J with ⟨_, ⟨⟨_, u₀⟩, ⟨rfl, _⟩, rfl⟩, hmid_eq⟩
  have hhmid : h (ι1 pMid) = embU1 (x0, u₀) := by
    rw [← hmid_eq, h.apply_symm_apply]
  let U' : Set CounterX := {x : CounterX | embU1 (x, u₀) ∈ h '' Ω}
  have hU'_open : IsOpen U' :=
    (h.isOpenMap Ω hΩ_open).preimage
      (isOpenEmbedding_embU1.continuous.comp (Continuous.prodMk_left u₀))
  have hx0_U' : x0 ∈ U' := ⟨ι1 pMid, hpMid_Ω, hhmid⟩
  obtain ⟨η, hη, hbη⟩ := Metric.isOpen_iff.mp hU'_open.1 0 hx0_U'
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  let m : ℕ := max (N + 1) M
  have hzm_U' : zPt m ∈ U' := by
    apply hbη
    change |(zVal m).1 - 0| < η
    rw [sub_zero, abs_of_pos (zVal_pos m)]; dsimp [zVal]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hη).mp hM
    have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (N + 1) M
    nlinarith
  rcases hzm_U' with ⟨z, hzΩ, hzeq⟩
  rcases hΩ_dichot z hzΩ with hunb | hbase
  · have hunbE : IsUnb ProdSusp (embU1 (zPt m, u₀)) :=
      hzeq ▸ (isUnb_homeomorph h z).mp hunb
    have hunbP := (isUnb_of_openEmbedding isOpenEmbedding_embU1 (zPt m, u₀)).mpr hunbE
    exact zPt_ne_x0 m ((isUnb_prod_iff (zPt m) u₀).mp hunbP)
  · have hbE : HasBaseLE ProdSusp (embU1 (zPt m, u₀)) (kappa (3 * N + 2)) :=
      hzeq ▸ (hasBaseLE_homeomorph h z (kappa (3 * N + 2))).mp hbase
    have hbP := (hasBaseLE_of_openEmbedding isOpenEmbedding_embU1 (zPt m, u₀)
      (kappa (3 * N + 2))).mpr hbE
    have hNm : N + 1 ≤ m := le_max_left (N + 1) M
    exact not_hasBaseLE_zPt m u₀ (hasBaseLE_mono hbP (kappa_mono (by omega)))

end OMA.P_mo_337414

/-- Disproof of MathOverflow 337414: there exist pointed CW complexes `(X, x₀)` (2-dimensional) and
`(Y, y₀) = (S⁰, false)` (0-dimensional) with `0`-cell basepoints for which no pointed continuous
map `α : X ∧ Y → Σ(X ∨ Y)` yields a homeomorphism `Σ(X × Y) ≃ₜ Σ(X ∨ Y) ∪_α C(X ∧ Y)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337414.main) := by
  intro hmain
  exact OMA.P_mo_337414.main_false
    (hmain OMA.P_mo_337414.CounterX Bool OMA.P_mo_337414.x0 false
      OMA.P_mo_337414.isZeroCell_x0 OMA.P_mo_337414.isZeroCell_false)

end
