import OMAReductions.R_mo_361723_R1
import Mathlib

-- Credit: @GusEllerm

namespace P_mo_361723_R1_H1

open CategoryTheory Limits AlgebraicTopology Topology Set
open OMA.S_mo_361723
open scoped unitInterval

/-! ### Part 1: H₀(Y; ℤ) ≅ ℤ implies PathConnectedSpace Y -/

private lemma pathConnectedSpace_of_H0_iso_int (Y : TopCat.{0})
    (h0 : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj Y ≅
      ModuleCat.of ℤ ℤ)) :
    PathConnectedSpace Y := by
  classical
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let e : (∐ fun (_ : ZerothHomotopy Y) => R) ≅ R :=
    (TopCat.singularHomology₀Iso Y R).symm ≪≫ h0.some
  have hne_pi0 : Nonempty (ZerothHomotopy Y) := by
    by_contra hempty
    have : IsEmpty (ZerothHomotopy Y) := not_nonempty_iff.mp hempty
    have hid0 : (𝟙 (∐ fun (_ : ZerothHomotopy Y) => R)) = 0 := by
      apply Limits.Sigma.hom_ext
      intro i
      exact IsEmpty.elim inferInstance i
    have hR0 : (𝟙 R) = 0 := by
      calc 𝟙 R = e.inv ≫ 𝟙 (∐ fun (_ : ZerothHomotopy Y) => R) ≫ e.hom := by simp
        _ = e.inv ≫ 0 ≫ e.hom := by rw [hid0]
        _ = 0 := by simp
    have h10 : (1 : ℤ) = 0 := by
      have := congrArg (fun f : R ⟶ R => f (1 : ℤ)) hR0
      simp at this
    exact one_ne_zero h10
  have hsub_pi0 : Subsingleton (ZerothHomotopy Y) := by
    constructor
    intro a b
    by_contra hab
    let Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)
    let inlM : R ⟶ Q := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
    let inrM : R ⟶ Q := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
    let p : (∐ fun (_ : ZerothHomotopy Y) => R) ⟶ Q :=
      Limits.Sigma.desc fun c =>
        if c = a then inlM else if c = b then inrM else 0
    have hpa : Limits.Sigma.ι (fun (_ : ZerothHomotopy Y) => R) a ≫ p = inlM := by
      simp [p]
    have hpb : Limits.Sigma.ι (fun (_ : ZerothHomotopy Y) => R) b ≫ p = inrM := by
      simp [p, Ne.symm hab]
    let f : R ⟶ Q := e.inv ≫ p
    let m : ℤ := (Limits.Sigma.ι (fun (_ : ZerothHomotopy Y) => R) a ≫ e.hom).hom (1 : ℤ)
    let n : ℤ := (Limits.Sigma.ι (fun (_ : ZerothHomotopy Y) => R) b ≫ e.hom).hom (1 : ℤ)
    have hfm : f.hom m = ((1 : ℤ), (0 : ℤ)) := by
      change (Limits.Sigma.ι (fun (_ : ZerothHomotopy Y) => R) a ≫ e.hom ≫ e.inv ≫ p).hom (1 : ℤ) =
        ((1 : ℤ), (0 : ℤ))
      rw [Iso.hom_inv_id_assoc, hpa]
      rfl
    have hfn : f.hom n = ((0 : ℤ), (1 : ℤ)) := by
      change (Limits.Sigma.ι (fun (_ : ZerothHomotopy Y) => R) b ≫ e.hom ≫ e.inv ≫ p).hom (1 : ℤ) =
        ((0 : ℤ), (1 : ℤ))
      rw [Iso.hom_inv_id_assoc, hpb]
      rfl
    have hfm_lin : m • f.hom (1 : ℤ) = ((1 : ℤ), (0 : ℤ)) := by
      have h := f.hom.map_smul m (1 : ℤ)
      rw [smul_eq_mul, mul_one] at h
      exact h.symm.trans hfm
    have hfn_lin : n • f.hom (1 : ℤ) = ((0 : ℤ), (1 : ℤ)) := by
      have h := f.hom.map_smul n (1 : ℤ)
      rw [smul_eq_mul, mul_one] at h
      exact h.symm.trans hfn
    have hm1 : m * (f.hom (1 : ℤ)).1 = 1 := congrArg Prod.fst hfm_lin
    have hm2 : m * (f.hom (1 : ℤ)).2 = 0 := congrArg Prod.snd hfm_lin
    have hn2 : n * (f.hom (1 : ℤ)).2 = 1 := congrArg Prod.snd hfn_lin
    have hm0 : m ≠ 0 := by intro h; simp [h] at hm1
    have hf2 : (f.hom (1 : ℤ)).2 = 0 := (mul_eq_zero.mp hm2).resolve_left hm0
    simp [hf2] at hn2
  have hneY : Nonempty Y := by
    obtain ⟨c⟩ := hne_pi0
    obtain ⟨y, _⟩ := Quotient.exists_rep c
    exact ⟨y⟩
  refine ⟨hneY, fun x y => ?_⟩
  have hq : (⟦x⟧ : ZerothHomotopy Y) = ⟦y⟧ := hsub_pi0.elim _ _
  exact Quotient.exact hq

/-! ### Part 2: Two-open-set Van Kampen for simply connected open cover -/

private noncomputable def linearSubpath {X : Type*} [TopologicalSpace X]
    {x₀ x₁ : X} (γ : Path x₀ x₁) (a b : I) : Path (γ a) (γ b) where
  toFun s := γ ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    have ha1 : (a : ℝ) ≤ 1 := a.2.2
    have hb0 : 0 ≤ (b : ℝ) := b.2.1
    have hb1 : (b : ℝ) ≤ 1 := b.2.2
    constructor <;> nlinarith⟩
  continuous_toFun := by
    refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by
    congr 1
    apply Subtype.ext
    simp
  target' := by
    congr 1
    apply Subtype.ext
    simp

private lemma linearSubpath_trans_homotopic {X : Type*} [TopologicalSpace X]
    {x₀ x₁ : X} (γ : Path x₀ x₁) (a b c : I) :
    ((linearSubpath γ a b).trans (linearSubpath γ b c)).Homotopic (linearSubpath γ a c) := by
  let φ₁ : I → I := fun s =>
    if h : (s : ℝ) ≤ 1 / 2 then
      ⟨(1 - 2 * (s : ℝ)) * (a : ℝ) + (2 * (s : ℝ)) * (b : ℝ), by
        have hs0 : 0 ≤ (s : ℝ) := s.2.1
        have ha0 : 0 ≤ (a : ℝ) := a.2.1
        have ha1 : (a : ℝ) ≤ 1 := a.2.2
        have hb0 : 0 ≤ (b : ℝ) := b.2.1
        have hb1 : (b : ℝ) ≤ 1 := b.2.2
        constructor <;> nlinarith⟩
    else
      ⟨(1 - (2 * (s : ℝ) - 1)) * (b : ℝ) + (2 * (s : ℝ) - 1) * (c : ℝ), by
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hb0 : 0 ≤ (b : ℝ) := b.2.1
        have hb1 : (b : ℝ) ≤ 1 := b.2.2
        have hc0 : 0 ≤ (c : ℝ) := c.2.1
        have hc1 : (c : ℝ) ≤ 1 := c.2.2
        constructor <;> nlinarith⟩
  let φ₂ : I → I := fun s =>
    ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ), by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have ha0 : 0 ≤ (a : ℝ) := a.2.1
      have ha1 : (a : ℝ) ≤ 1 := a.2.2
      have hc0 : 0 ≤ (c : ℝ) := c.2.1
      have hc1 : (c : ℝ) ≤ 1 := c.2.2
      constructor <;> nlinarith⟩
  have hφ₁_cont : Continuous φ₁ := by
    refine Continuous.subtype_mk ?_ _
    have hcont_val : Continuous (fun s : I =>
        if (s : ℝ) ≤ 1 / 2 then
          (1 - 2 * (s : ℝ)) * (a : ℝ) + (2 * (s : ℝ)) * (b : ℝ)
        else
          (1 - (2 * (s : ℝ) - 1)) * (b : ℝ) + (2 * (s : ℝ) - 1) * (c : ℝ)) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
      intro s hs
      rw [hs]
      ring
    convert hcont_val using 1
    ext s
    change (φ₁ s : ℝ) =
      if (s : ℝ) ≤ 1 / 2 then
        (1 - 2 * (s : ℝ)) * (a : ℝ) + (2 * (s : ℝ)) * (b : ℝ)
      else
        (1 - (2 * (s : ℝ) - 1)) * (b : ℝ) + (2 * (s : ℝ) - 1) * (c : ℝ)
    by_cases h : (s : ℝ) ≤ 1 / 2
    · rw [if_pos h]; dsimp only [φ₁]; rw [dif_pos h]
    · rw [if_neg h]; dsimp only [φ₁]; rw [dif_neg h]
  have hφ₂_cont : Continuous φ₂ := by
    refine Continuous.subtype_mk (by fun_prop) _
  have htrans_eq : ∀ s : I, ((linearSubpath γ a b).trans (linearSubpath γ b c)) s = γ (φ₁ s) := by
    intro s
    simp only [Path.trans_apply, linearSubpath, Path.coe_mk_mk, φ₁]
    split_ifs with h
    · rfl
    · rfl
  refine ⟨{
    toFun := fun p => γ ⟨(1 - (p.1 : ℝ)) * (φ₁ p.2 : ℝ) + (p.1 : ℝ) * (φ₂ p.2 : ℝ), by
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have h10 : 0 ≤ (φ₁ p.2 : ℝ) := (φ₁ p.2).2.1
      have h11 : (φ₁ p.2 : ℝ) ≤ 1 := (φ₁ p.2).2.2
      have h20 : 0 ≤ (φ₂ p.2 : ℝ) := (φ₂ p.2).2.1
      have h21 : (φ₂ p.2 : ℝ) ≤ 1 := (φ₂ p.2).2.2
      constructor <;> nlinarith⟩
    continuous_toFun := by
      refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
      have h1 : Continuous (fun p : I × I => (φ₁ p.2 : ℝ)) :=
        continuous_subtype_val.comp (hφ₁_cont.comp continuous_snd)
      have h2 : Continuous (fun p : I × I => (φ₂ p.2 : ℝ)) :=
        continuous_subtype_val.comp (hφ₂_cont.comp continuous_snd)
      have h0 : Continuous (fun p : I × I => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h0).mul h1).add (h0.mul h2)
    map_zero_left := fun s => by
      change γ _ = ((linearSubpath γ a b).trans (linearSubpath γ b c)) s
      rw [htrans_eq s]
      congr 1
      apply Subtype.ext
      simp
    map_one_left := fun s => by
      change γ _ = linearSubpath γ a c s
      simp only [linearSubpath, Path.coe_mk_mk]
      congr 1
      apply Subtype.ext
      simp [φ₂]
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · have h1 : (φ₁ 0 : ℝ) = (a : ℝ) := by
          dsimp only [φ₁]
          rw [dif_pos (by norm_num)]
          norm_num
        have h2 : (φ₂ 0 : ℝ) = (a : ℝ) := by simp [φ₂]
        change γ _ = ((linearSubpath γ a b).trans (linearSubpath γ b c)) 0
        rw [Path.source]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [h1, h2]
        ring
      · have h1 : (φ₁ 1 : ℝ) = (c : ℝ) := by
          dsimp only [φ₁]
          rw [dif_neg (by norm_num)]
          norm_num
        have h2 : (φ₂ 1 : ℝ) = (c : ℝ) := by simp [φ₂]
        change γ _ = ((linearSubpath γ a b).trans (linearSubpath γ b c)) 1
        rw [Path.target]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [h1, h2]
        ring
  }⟩

private lemma simplyConnectedSpace_of_two_open_cover {X : Type*} [TopologicalSpace X]
    {U W : Set X} (hU_open : IsOpen U) (hW_open : IsOpen W)
    (hcov : U ∪ W = Set.univ)
    (hU_sc : IsSimplyConnected U) (hW_sc : IsSimplyConnected W)
    (hUW_pc : IsPathConnected (U ∩ W)) :
    SimplyConnectedSpace X := by
  classical
  obtain ⟨x₀, hx₀U, hx₀W⟩ := hUW_pc.nonempty
  have hpcX : PathConnectedSpace X := by
    refine ⟨⟨x₀⟩, fun x y => ?_⟩
    have join_x₀ : ∀ z : X, Joined x₀ z := by
      intro z
      have hz : z ∈ U ∪ W := hcov.symm ▸ trivial
      rcases hz with hzU | hzW
      · exact (hU_sc.isPathConnected.joinedIn x₀ hx₀U z hzU).joined
      · exact (hW_sc.isPathConnected.joinedIn x₀ hx₀W z hzW).joined
    exact (join_x₀ x).symm.trans (join_x₀ y)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpcX, fun x γ => ?_⟩
  -- Reduce to loops based at `x₀ ∈ U ∩ W`.
  suffices hbase : ∀ α : Path x₀ x₀, α.Homotopic (Path.refl x₀) by
    obtain ⟨q⟩ := hpcX.joined x₀ x
    have h1 := hbase ((q.trans γ).trans q.symm)
    let Q {a b : X} (f : Path a b) : Path.Homotopic.Quotient a b := ⟦f⟧
    have hq : ((Q q).trans (Q γ)).trans (Q q).symm = Path.Homotopic.Quotient.refl x₀ :=
      Quotient.sound h1
    rw [← Path.Homotopic.Quotient.eq]
    change Q γ = Path.Homotopic.Quotient.refl x
    calc Q γ
        = (Q q).symm.trans ((((Q q).trans (Q γ)).trans (Q q).symm).trans (Q q)) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
            rw [← Path.Homotopic.Quotient.trans_assoc (Q q).symm (Q q),
              Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
              Path.Homotopic.Quotient.trans_refl]
      _ = (Q q).symm.trans ((Path.Homotopic.Quotient.refl x₀).trans (Q q)) := by rw [hq]
      _ = Path.Homotopic.Quotient.refl x := by simp
  intro α
  -- Lebesgue number lemma on `I` for the 2-set open cover `{α⁻¹(U), α⁻¹(W)}`.
  let cov : Bool → Set I := fun b => if b then α ⁻¹' U else α ⁻¹' W
  have hcov_open : ∀ b : Bool, IsOpen (cov b) := by
    intro b
    cases b
    · exact hW_open.preimage α.continuous
    · exact hU_open.preimage α.continuous
  have hcov_sub : (Set.univ : Set I) ⊆ ⋃ b : Bool, cov b := by
    intro t _
    have ht : α t ∈ U ∪ W := hcov.symm ▸ trivial
    rcases ht with htU | htW
    · exact Set.mem_iUnion.mpr ⟨true, htU⟩
    · exact Set.mem_iUnion.mpr ⟨false, htW⟩
  obtain ⟨δ, hδpos, hleb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hcov_open hcov_sub
  let N : ℕ := Nat.floor (1 / δ) + 1
  have hN_lt : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < δ := by
    have hNgt : 1 / δ < ((N + 1 : ℕ) : ℝ) := by
      have hfl : 1 / δ < (Nat.floor (1 / δ) : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
      have hcast : ((N + 1 : ℕ) : ℝ) = (Nat.floor (1 / δ) : ℝ) + 2 := by
        simp only [N]
        push_cast
        ring
      linarith
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδpos).mp hNgt
    linarith
  let grid (k : ℕ) : I :=
    ⟨min 1 ((k : ℝ) / ((N + 1 : ℕ) : ℝ)), by
      constructor
      · exact le_min zero_le_one (by positivity)
      · exact min_le_left _ _⟩
  have hgrid0 : grid 0 = 0 := by
    apply Subtype.ext
    simp [grid]
  have hgridN : grid (N + 1) = 1 := by
    apply Subtype.ext
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    simp only [grid, Nat.cast_add, Nat.cast_one, div_self hne, min_self, Set.Icc.coe_one]
  -- Each piece `[grid k, grid (k+1)]` (`k ≤ N`) maps entirely into `U` or entirely into `W`.
  have hpiece : ∀ k ≤ N,
      (∀ s : I, linearSubpath α (grid k) (grid (k + 1)) s ∈ U) ∨
      (∀ s : I, linearSubpath α (grid k) (grid (k + 1)) s ∈ W) := by
    intro k hk
    obtain ⟨b, hb⟩ := hleb (grid k) trivial
    have hball : ∀ s : I,
        (⟨(1 - (s : ℝ)) * (grid k : ℝ) + (s : ℝ) * (grid (k + 1) : ℝ), by
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hs1 : (s : ℝ) ≤ 1 := s.2.2
          have ha0 : 0 ≤ (grid k : ℝ) := (grid k).2.1
          have ha1 : (grid k : ℝ) ≤ 1 := (grid k).2.2
          have hb0 : 0 ≤ (grid (k + 1) : ℝ) := (grid (k + 1)).2.1
          have hb1 : (grid (k + 1) : ℝ) ≤ 1 := (grid (k + 1)).2.2
          constructor <;> nlinarith⟩ : I) ∈ Metric.ball (grid k) δ := by
      intro s
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hk1 : ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (show k ≤ N + 1 by omega)
      have hk2 : (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (show k + 1 ≤ N + 1 by omega)
      have hg1 : (grid k : ℝ) = (k : ℝ) / ((N + 1 : ℕ) : ℝ) := min_eq_right hk1
      have hg2 : (grid (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := min_eq_right hk2
      have hdiff : ((1 - (s : ℝ)) * (grid k : ℝ) + (s : ℝ) * (grid (k + 1) : ℝ)) - (grid k : ℝ) =
          (s : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) := by
        rw [hg1, hg2]
        push_cast
        ring
      rw [hdiff, abs_of_nonneg (by have := s.2.1; positivity)]
      calc (s : ℝ) * (1 / ((N + 1 : ℕ) : ℝ))
          ≤ 1 * (1 / ((N + 1 : ℕ) : ℝ)) := by
            gcongr; exact s.2.2
        _ = 1 / ((N + 1 : ℕ) : ℝ) := one_mul _
        _ < δ := hN_lt
    cases b with
    | true =>
        left
        intro s
        exact hb (hball s)
    | false =>
        right
        intro s
        exact hb (hball s)
  -- For each `k`, pick a path `p k` from `x₀` to `α (grid k)` inside `U ∩ W` (if in both), `U`, or `W`.
  have hp_exists : ∀ k : ℕ, ∃ p : Path x₀ (α (grid k)),
      (α (grid k) ∈ U → ∀ s, p s ∈ U) ∧ (α (grid k) ∈ W → ∀ s, p s ∈ W) := by
    intro k
    by_cases hU : α (grid k) ∈ U
    · by_cases hW : α (grid k) ∈ W
      · obtain ⟨p, hp⟩ := hUW_pc.joinedIn x₀ ⟨hx₀U, hx₀W⟩ (α (grid k)) ⟨hU, hW⟩
        exact ⟨p, fun _ s => (hp s).1, fun _ s => (hp s).2⟩
      · obtain ⟨p, hp⟩ := hU_sc.isPathConnected.joinedIn x₀ hx₀U (α (grid k)) hU
        exact ⟨p, fun _ s => hp s, fun h => False.elim (hW h)⟩
    · have hW : α (grid k) ∈ W := by
        have h : α (grid k) ∈ U ∪ W := by rw [hcov]; trivial
        exact h.resolve_left hU
      obtain ⟨p, hp⟩ := hW_sc.isPathConnected.joinedIn x₀ hx₀W (α (grid k)) hW
      exact ⟨p, fun h => False.elim (hU h), fun _ s => hp s⟩
  choose p hpU hpW using hp_exists
  -- Helper: any loop at `x₀` staying inside `U` or inside `W` is null-homotopic.
  have hloop_null : ∀ (β : Path x₀ x₀),
      ((∀ s, β s ∈ U) ∨ (∀ s, β s ∈ W)) → β.Homotopic (Path.refl x₀) := by
    intro β hβ
    rcases hβ with hβU | hβW
    · obtain ⟨F, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hU_sc).2 x₀ β hβU
      exact ⟨F⟩
    · obtain ⟨F, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hW_sc).2 x₀ β hβW
      exact ⟨F⟩
  -- Every elementary triangle loop `p k * subpath k (k+1) * (p (k+1))⁻¹` is null-homotopic!
  have htri_null : ∀ k ≤ N,
      (((p k).trans (linearSubpath α (grid k) (grid (k + 1)))).trans (p (k + 1)).symm).Homotopic
        (Path.refl x₀) := by
    intro k hk
    rcases hpiece k hk with hsegU | hsegW
    · apply hloop_null
      left
      have hkU : α (grid k) ∈ U := by simpa [linearSubpath] using hsegU 0
      have hk1U : α (grid (k + 1)) ∈ U := by simpa [linearSubpath] using hsegU 1
      intro s
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact hpU k hkU _
      · exact hsegU _
      · exact hpU (k + 1) hk1U _
    · apply hloop_null
      right
      have hkW : α (grid k) ∈ W := by simpa [linearSubpath] using hsegW 0
      have hk1W : α (grid (k + 1)) ∈ W := by simpa [linearSubpath] using hsegW 1
      intro s
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact hpW k hkW _
      · exact hsegW _
      · exact hpW (k + 1) hk1W _
  -- Induction on `k ≤ N + 1`: `p 0 * subpath 0 k * (p k)⁻¹ ≃ refl x₀`.
  have htelescope : ∀ k ≤ N + 1,
      (((p 0).trans (linearSubpath α (grid 0) (grid k))).trans (p k).symm).Homotopic
        (Path.refl x₀) := by
    intro k hk
    induction k with
    | zero =>
        have hsub0 : linearSubpath α (grid 0) (grid 0) = Path.refl (α (grid 0)) := by
          ext s
          simp [linearSubpath]
          congr 1
          apply Subtype.ext
          ring
        rw [hsub0, ← Path.Homotopic.Quotient.eq]
        simp
    | succ k ih =>
        have hkN : k ≤ N := by omega
        have hih := ih (by omega)
        have htri := htri_null k hkN
        have hjoin := linearSubpath_trans_homotopic α (grid 0) (grid k) (grid (k + 1))
        let q {a b : X} (f : Path a b) : Path.Homotopic.Quotient a b := ⟦f⟧
        have hihq : Path.Homotopic.Quotient.trans
            (Path.Homotopic.Quotient.trans (q (p 0)) (q (linearSubpath α (grid 0) (grid k))))
            (Path.Homotopic.Quotient.symm (q (p k))) = Path.Homotopic.Quotient.refl x₀ :=
          Quotient.sound hih
        have htriq : Path.Homotopic.Quotient.trans
            (Path.Homotopic.Quotient.trans (q (p k)) (q (linearSubpath α (grid k) (grid (k + 1)))))
            (Path.Homotopic.Quotient.symm (q (p (k + 1)))) = Path.Homotopic.Quotient.refl x₀ :=
          Quotient.sound htri
        have hjoinq : Path.Homotopic.Quotient.trans
            (q (linearSubpath α (grid 0) (grid k)))
            (q (linearSubpath α (grid k) (grid (k + 1)))) =
            q (linearSubpath α (grid 0) (grid (k + 1))) :=
          Quotient.sound hjoin
        rw [← Path.Homotopic.Quotient.eq]
        change Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.trans (q (p 0)) (q (linearSubpath α (grid 0) (grid (k + 1)))))
          (Path.Homotopic.Quotient.symm (q (p (k + 1)))) = Path.Homotopic.Quotient.refl x₀
        calc Path.Homotopic.Quotient.trans
              (Path.Homotopic.Quotient.trans (q (p 0)) (q (linearSubpath α (grid 0) (grid (k + 1)))))
              (Path.Homotopic.Quotient.symm (q (p (k + 1))))
            = Path.Homotopic.Quotient.trans
                (Path.Homotopic.Quotient.trans
                  (Path.Homotopic.Quotient.trans (q (p 0)) (q (linearSubpath α (grid 0) (grid k))))
                  (Path.Homotopic.Quotient.symm (q (p k))))
                (Path.Homotopic.Quotient.trans
                  (Path.Homotopic.Quotient.trans (q (p k))
                    (q (linearSubpath α (grid k) (grid (k + 1)))))
                  (Path.Homotopic.Quotient.symm (q (p (k + 1))))) := by
              rw [← hjoinq]
              simp only [Path.Homotopic.Quotient.trans_assoc]
              congr 2
              rw [← Path.Homotopic.Quotient.trans_assoc (q (p k)).symm (q (p k)),
                Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
          _ = Path.Homotopic.Quotient.trans
                (Path.Homotopic.Quotient.refl x₀) (Path.Homotopic.Quotient.refl x₀) := by
              rw [hihq, htriq]
          _ = Path.Homotopic.Quotient.refl x₀ := by simp
  -- Specialize to `k = N + 1` and cancel the loops `p 0` and `p (N + 1)` (which stay in `U`).
  have hfull := htelescope (N + 1) le_rfl
  have h0eq : α (grid 0) = x₀ := by rw [hgrid0, α.source]
  have h1eq : α (grid (N + 1)) = x₀ := by rw [hgridN, α.target]
  let p0' : Path x₀ x₀ := (p 0).cast rfl h0eq.symm
  let pN' : Path x₀ x₀ := (p (N + 1)).cast rfl h1eq.symm
  have hp0_null : p0'.Homotopic (Path.refl x₀) := by
    apply hloop_null
    left
    intro s
    exact hpU 0 (by rw [h0eq]; exact hx₀U) s
  have hpN_null : pN'.Homotopic (Path.refl x₀) := by
    apply hloop_null
    left
    intro s
    exact hpU (N + 1) (by rw [h1eq]; exact hx₀U) s
  have hsub_eq : (linearSubpath α (grid 0) (grid (N + 1))).cast h0eq.symm h1eq.symm = α := by
    ext s
    simp only [Path.cast_coe, linearSubpath, Path.coe_mk_mk, hgrid0, hgridN]
    congr 1
    apply Subtype.ext
    simp
  have hfull' : ((p0'.trans α).trans pN'.symm).Homotopic (Path.refl x₀) := by
    have hcast : ((p0'.trans ((linearSubpath α (grid 0) (grid (N + 1))).cast h0eq.symm h1eq.symm)).trans pN'.symm) =
        (((p 0).trans (linearSubpath α (grid 0) (grid (N + 1)))).trans (p (N + 1)).symm) := by
      ext s
      simp [p0', pN', Path.trans_apply, Path.symm_apply]
    rw [← hsub_eq, hcast]
    exact hfull
  let q {a b : X} (f : Path a b) : Path.Homotopic.Quotient a b := ⟦f⟧
  have hp0q : q p0' = Path.Homotopic.Quotient.refl x₀ := Quotient.sound hp0_null
  have hpNq : q pN' = Path.Homotopic.Quotient.refl x₀ := Quotient.sound hpN_null
  have hfq : Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.trans (q p0') (q α)) (Path.Homotopic.Quotient.symm (q pN')) =
      Path.Homotopic.Quotient.refl x₀ := Quotient.sound hfull'
  have hrefl_symm : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
    change q (Path.refl x₀).symm = q (Path.refl x₀)
    rw [Path.refl_symm]
  rw [hp0q, hpNq, hrefl_symm] at hfq
  rw [← Path.Homotopic.Quotient.eq]
  change q α = Path.Homotopic.Quotient.refl x₀
  simpa using hfq

/-! ### Part 3: Geometry of `cliqueRealization (suspension G)` -/

private lemma suspension_adj_iff {V : Type} (G : SimpleGraph V) (a b : V ⊕ Bool) :
    (suspension G).Adj a b ↔
      match a, b with
      | .inl v, .inl w => G.Adj v w
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr _, .inr _ => False := by
  cases a with
  | inl v =>
      cases b with
      | inl w =>
          simp only [suspension, SimpleGraph.fromRel_adj]
          constructor
          · rintro ⟨_, h | h⟩
            · exact h
            · exact h.symm
          · intro hadj
            exact ⟨fun heq => G.ne_of_adj hadj (Sum.inl.inj heq), Or.inl hadj⟩
      | inr b => simp [suspension, SimpleGraph.fromRel_adj]
  | inr a =>
      cases b with
      | inl w => simp [suspension, SimpleGraph.fromRel_adj]
      | inr b => simp [suspension, SimpleGraph.fromRel_adj]

private lemma not_both_poles_pos {V : Type} [Fintype V] {G : SimpleGraph V}
    {x : cliqueRealization (suspension G)}
    (hT : 0 < x.1 (.inr true)) (hF : 0 < x.1 (.inr false)) : False := by
  have hadj := x.2.2 (.inr true) (.inr false) (fun h => by cases h) hT hF
  rw [suspension_adj_iff] at hadj
  exact hadj

private def polePoint {V : Type} [Fintype V] (G : SimpleGraph V) (b : Bool) :
    cliqueRealization (suspension G) :=
  ⟨fun p => match p with | Sum.inl _ => 0 | Sum.inr c => if c = b then 1 else 0, by
    refine ⟨⟨fun p => ?_, ?_⟩, ?_⟩
    · cases p with
      | inl _ => norm_num
      | inr c => dsimp only; split_ifs <;> norm_num
    · rw [Fintype.sum_sum_type, Fintype.sum_bool]
      cases b <;> simp
    · intro u v huv hu hv
      cases u with
      | inl _ => norm_num at hu
      | inr cu =>
          cases v with
          | inl _ => norm_num at hv
          | inr cv =>
              dsimp only at hu hv
              split_ifs at hu hv with h1 h2
              · subst h1; subst h2; exact (huv rfl).elim
              · norm_num at hv
              · norm_num at hu
              · norm_num at hu⟩

private def swapSus {V : Type} [Fintype V] (G : SimpleGraph V) :
    cliqueRealization (suspension G) ≃ₜ cliqueRealization (suspension G) :=
  let sw : V ⊕ Bool ≃ V ⊕ Bool := Equiv.sumCongr (Equiv.refl V) Equiv.boolNot
  let f : cliqueRealization (suspension G) → cliqueRealization (suspension G) := fun x =>
    ⟨fun p => x.1 (sw p), by
      refine ⟨⟨fun p => x.2.1.1 (sw p), ?_⟩, ?_⟩
      · simpa using Equiv.sum_comp sw x.1 |>.trans x.2.1.2
      · intro u v huv hu hv
        have hadj := x.2.2 (sw u) (sw v) (fun h => huv (sw.injective h)) hu hv
        cases u <;> cases v <;> simp [sw, suspension_adj_iff] at hadj ⊢
        exact hadj⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun p => ?_
    exact (continuous_apply (sw p)).comp continuous_subtype_val
  have hf_inv : Function.Involutive f := by
    intro x
    apply Subtype.ext
    ext p
    cases p with
    | inl v => rfl
    | inr b => cases b <;> rfl
  { toFun := f
    invFun := f
    left_inv := hf_inv
    right_inv := hf_inv
    continuous_toFun := hf_cont
    continuous_invFun := hf_cont }

private noncomputable def retractSouth {V : Type} [Fintype V] (G : SimpleGraph V)
    (s : I) (x : {x : cliqueRealization (suspension G) // x.1 (.inr false) < 1}) :
    cliqueRealization (suspension G) :=
  ⟨fun p =>
    match p with
    | .inl v => x.1.1 (.inl v) * (1 + (s : ℝ) * x.1.1 (.inr false) / (1 - x.1.1 (.inr false)))
    | .inr true => x.1.1 (.inr true)
    | .inr false => (1 - (s : ℝ)) * x.1.1 (.inr false), by
    have hF_nn : 0 ≤ x.1.1 (.inr false) := x.1.2.1.1 (.inr false)
    have hF_lt : x.1.1 (.inr false) < 1 := x.2
    have h1mF : 0 < 1 - x.1.1 (.inr false) := sub_pos.mpr hF_lt
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hfac_pos : 0 < 1 + (s : ℝ) * x.1.1 (.inr false) / (1 - x.1.1 (.inr false)) := by
      have : 0 ≤ (s : ℝ) * x.1.1 (.inr false) / (1 - x.1.1 (.inr false)) := by positivity
      linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p
      cases p with
      | inl v => exact mul_nonneg (x.1.2.1.1 (.inl v)) hfac_pos.le
      | inr b =>
          cases b
          · exact mul_nonneg (sub_nonneg.mpr hs1) hF_nn
          · exact x.1.2.1.1 (.inr true)
    · have hsum_orig :
          (∑ v : V, x.1.1 (.inl v)) + x.1.1 (.inr false) + x.1.1 (.inr true) = 1 := by
        have h := x.1.2.1.2
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at h
        linarith
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      dsimp only
      rw [← Finset.sum_mul]
      by_cases hF0 : x.1.1 (.inr false) = 0
      · rw [hF0] at hsum_orig ⊢
        simp only [mul_zero, zero_div, add_zero, mul_one] at hsum_orig ⊢
        linarith
      · have hFpos : 0 < x.1.1 (.inr false) := lt_of_le_of_ne hF_nn (Ne.symm hF0)
        have hT0 : x.1.1 (.inr true) = 0 := by
          by_contra hTne
          have hTpos : 0 < x.1.1 (.inr true) :=
            lt_of_le_of_ne (x.1.2.1.1 (.inr true)) (Ne.symm hTne)
          exact not_both_poles_pos hTpos hFpos
        rw [hT0] at hsum_orig ⊢
        have hVsum : ∑ v : V, x.1.1 (.inl v) = 1 - x.1.1 (.inr false) := by linarith
        rw [hVsum]
        have hne : 1 - x.1.1 (.inr false) ≠ 0 := h1mF.ne'
        field_simp [hne]
        ring
    · intro u v huv hu hv
      have hu_orig : 0 < x.1.1 u := by
        cases u with
        | inl w => exact (mul_pos_iff_of_pos_right hfac_pos).mp hu
        | inr b =>
            cases b
            · have : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr hs1
              exact pos_of_mul_pos_right hu this
            · exact hu
      have hv_orig : 0 < x.1.1 v := by
        cases v with
        | inl w => exact (mul_pos_iff_of_pos_right hfac_pos).mp hv
        | inr b =>
            cases b
            · have : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr hs1
              exact pos_of_mul_pos_right hv this
            · exact hv
      exact x.1.2.2 u v huv hu_orig hv_orig⟩

private lemma retractSouth_continuous {V : Type} [Fintype V] (G : SimpleGraph V) :
    Continuous (fun p : I × {x : cliqueRealization (suspension G) // x.1 (Sum.inr false) < 1} =>
      retractSouth G p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun q => ?_
  have hS : Continuous (fun p : I × {x : cliqueRealization (suspension G) // x.1 (Sum.inr false) < 1} =>
      p.2.1.1 (Sum.inr false)) :=
    (continuous_apply (Sum.inr false)).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hs : Continuous (fun p : I × {x : cliqueRealization (suspension G) // x.1 (Sum.inr false) < 1} =>
      (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  cases q with
  | inl v =>
      have hv : Continuous (fun p : I × {x : cliqueRealization (suspension G) // x.1 (Sum.inr false) < 1} =>
          p.2.1.1 (Sum.inl v)) :=
        (continuous_apply (Sum.inl v)).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      have hden : Continuous (fun p : I × {x : cliqueRealization (suspension G) // x.1 (Sum.inr false) < 1} =>
          1 - p.2.1.1 (Sum.inr false)) := continuous_const.sub hS
      have hdiv : Continuous (fun p : I × {x : cliqueRealization (suspension G) // x.1 (Sum.inr false) < 1} =>
          (p.1 : ℝ) * p.2.1.1 (Sum.inr false) / (1 - p.2.1.1 (Sum.inr false))) :=
        (hs.mul hS).div hden (fun p => sub_ne_zero.mpr p.2.2.ne')
      exact hv.mul (continuous_const.add hdiv)
  | inr b =>
      cases b
      · exact (continuous_const.sub hs).mul hS
      · exact (continuous_apply (Sum.inr true)).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))

private lemma contractible_openUpper {V : Type} [Fintype V] (G : SimpleGraph V) :
    ContractibleSpace {x : cliqueRealization (suspension G) // x.1 (.inr false) < 1} := by
  let U := {x : cliqueRealization (suspension G) // x.1 (.inr false) < 1}
  let eN : U := ⟨polePoint G true, by simp [polePoint]⟩
  -- Stage 2: straight-line contraction to `eN` for points with `y (.inr false) = 0`.
  let coneN (s : I) (y : cliqueRealization (suspension G)) (hy : y.1 (.inr false) = 0) :
      cliqueRealization (suspension G) :=
    ⟨fun q => (1 - (s : ℝ)) * y.1 q + (s : ℝ) * (polePoint G true).1 q, by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      refine ⟨⟨fun q => add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (y.2.1.1 q))
          (mul_nonneg hs0 ((polePoint G true).2.1.1 q)), ?_⟩, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          y.2.1.2, (polePoint G true).2.1.2]
        ring
      · intro u v huv hu hv
        have hnotF : ∀ w, 0 < (1 - (s : ℝ)) * y.1 w + (s : ℝ) * (polePoint G true).1 w →
            w ≠ .inr false := by
          intro w hw hwf
          subst hwf
          simp [hy, polePoint] at hw
        have huF := hnotF u hu
        have hvF := hnotF v hv
        cases u with
        | inl u' =>
            cases v with
            | inl v' =>
                have hu' : 0 < y.1 (.inl u') := by
                  simp [polePoint] at hu
                  exact pos_of_mul_pos_right hu (sub_nonneg.mpr hs1)
                have hv' : 0 < y.1 (.inl v') := by
                  simp [polePoint] at hv
                  exact pos_of_mul_pos_right hv (sub_nonneg.mpr hs1)
                exact y.2.2 (.inl u') (.inl v') huv hu' hv'
            | inr b =>
                rw [suspension_adj_iff]
                trivial
        | inr a =>
            cases v with
            | inl v' =>
                rw [suspension_adj_iff]
                trivial
            | inr b =>
                cases a <;> cases b
                · exact (huF rfl).elim
                · exact (huF rfl).elim
                · exact (hvF rfl).elim
                · exact (huv rfl).elim⟩
  have hret1_F0 : ∀ x : U, (retractSouth G 1 x).1 (.inr false) = 0 := by
    intro x
    simp [retractSouth]
  have hret_lt : ∀ (s : I) (x : U), (retractSouth G s x).1 (.inr false) < 1 := by
    intro s x
    simp only [retractSouth]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hF0 : 0 ≤ x.1.1 (.inr false) := x.1.2.1.1 (.inr false)
    have hF1 : x.1.1 (.inr false) < 1 := x.2
    nlinarith
  have hcone_lt : ∀ (s : I) (x : U), (coneN s (retractSouth G 1 x) (hret1_F0 x)).1 (.inr false) < 1 := by
    intro s x
    simp [coneN, polePoint, hret1_F0 x]
  let Hfun (t : I) (x : U) : U :=
    if h : (t : ℝ) ≤ 1 / 2 then
      ⟨retractSouth G ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ x,
       hret_lt _ x⟩
    else
      ⟨coneN ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
        (retractSouth G 1 x) (hret1_F0 x),
       hcone_lt _ x⟩
  have hH_cont : Continuous (fun p : I × U => Hfun p.1 p.2) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_pi fun q => ?_
    have h1 : Continuous (fun p : I × U =>
        (retractSouth G ⟨max 0 (min 1 (2 * (p.1 : ℝ))), by
          constructor
          · exact le_max_left _ _
          · exact max_le zero_le_one (min_le_left _ _)⟩ p.2).1 q) := by
      have hc1 : Continuous (fun p : I × U =>
          (⟨max 0 (min 1 (2 * (p.1 : ℝ))), by
            constructor
            · exact le_max_left _ _
            · exact max_le zero_le_one (min_le_left _ _)⟩ : I)) :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_const.mul
          (continuous_subtype_val.comp continuous_fst)))) _
      exact (continuous_apply q).comp (continuous_subtype_val.comp
        ((retractSouth_continuous G).comp (hc1.prodMk continuous_snd)))
    have h2 : Continuous (fun p : I × U =>
        (1 - (2 * (p.1 : ℝ) - 1)) * (retractSouth G 1 p.2).1 q +
        (2 * (p.1 : ℝ) - 1) * (polePoint G true).1 q) := by
      have hr1 : Continuous (fun p : I × U => (retractSouth G 1 p.2).1 q) :=
        (continuous_apply q).comp (continuous_subtype_val.comp
          ((retractSouth_continuous G).comp (continuous_const.prodMk continuous_snd)))
      have ht : Continuous (fun p : I × U => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ((continuous_const.mul ht).sub continuous_const)).mul hr1).add
        (((continuous_const.mul ht).sub continuous_const).mul continuous_const)
    have hglue := Continuous.if_le h1 h2 (continuous_subtype_val.comp continuous_fst)
      (continuous_const : Continuous (fun _ : I × U => (1 / 2 : ℝ))) (fun p hp => by
        change (p.1 : ℝ) = 1 / 2 at hp
        have h2p : 2 * (p.1 : ℝ) = 1 := by linarith
        have hclamp : (⟨max 0 (min 1 (2 * (p.1 : ℝ))), by
            constructor
            · exact le_max_left _ _
            · exact max_le zero_le_one (min_le_left _ _)⟩ : I) = 1 := by
          apply Subtype.ext
          simp [h2p]
        rw [hclamp, h2p]
        ring)
    convert hglue using 1
    ext p
    change (Hfun p.1 p.2).1.1 q =
      if (p.1 : ℝ) ≤ 1 / 2 then
        (retractSouth G ⟨max 0 (min 1 (2 * (p.1 : ℝ))), _⟩ p.2).1 q
      else
        (1 - (2 * (p.1 : ℝ) - 1)) * (retractSouth G 1 p.2).1 q +
          (2 * (p.1 : ℝ) - 1) * (polePoint G true).1 q
    by_cases h : (p.1 : ℝ) ≤ 1 / 2
    · rw [if_pos h]
      dsimp only [Hfun]
      rw [dif_pos h]
      have harg : (⟨2 * (p.1 : ℝ), by constructor <;> linarith [p.1.2.1]⟩ : I) =
          ⟨max 0 (min 1 (2 * (p.1 : ℝ))), by
            constructor
            · exact le_max_left _ _
            · exact max_le zero_le_one (min_le_left _ _)⟩ := by
        apply Subtype.ext
        have h0 : 0 ≤ 2 * (p.1 : ℝ) := by linarith [p.1.2.1]
        have h1' : 2 * (p.1 : ℝ) ≤ 1 := by linarith
        simp [min_eq_right h1', max_eq_right h0]
      change (retractSouth G _ p.2).1 q = (retractSouth G _ p.2).1 q
      rw [harg]
    · rw [if_neg h]
      dsimp only [Hfun]
      rw [dif_neg h]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨eN, ⟨{
    toFun := fun p => Hfun p.1 p.2
    continuous_toFun := hH_cont
    map_zero_left := fun x => by
      apply Subtype.ext
      apply Subtype.ext
      ext q
      have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [Hfun, hle, ↓reduceDIte, retractSouth]
      cases q with
      | inl v => simp
      | inr b => cases b <;> simp
    map_one_left := fun x => by
      apply Subtype.ext
      apply Subtype.ext
      ext q
      have hn : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [Hfun, hn, ↓reduceDIte, coneN, eN]
      simp
      ring
  }⟩⟩

end P_mo_361723_R1_H1

open CategoryTheory Limits AlgebraicTopology Topology Set
open OMA.S_mo_361723 P_mo_361723_R1_H1
open scoped unitInterval

theorem OMA.solution : OMA.R_mo_361723_R1.H1 := by
  intro V _ G h0
  -- Step 1: `cliqueRealization G` is path-connected from `H₀(G) ≅ ℤ`.
  have hpcG : PathConnectedSpace ↥(cliqueRealization G) :=
    pathConnectedSpace_of_H0_iso_int (TopCat.of ↥(cliqueRealization G)) h0
  -- Step 2: Open cover `U, W` of `cliqueRealization (suspension G)`.
  let SG := ↥(cliqueRealization (suspension G))
  let U : Set SG := {x : SG | x.1 (.inr false) < 1}
  let W : Set SG := {x : SG | x.1 (.inr true) < 1}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply (Sum.inr false)).comp continuous_subtype_val) continuous_const
  have hW_open : IsOpen W :=
    isOpen_lt ((continuous_apply (Sum.inr true)).comp continuous_subtype_val) continuous_const
  have hcov : U ∪ W = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true, U, W, mem_ofPred_eq]
    by_contra h
    push Not at h
    have hF1 : 1 ≤ x.1 (.inr false) := h.1
    have hT1 : 1 ≤ x.1 (.inr true) := h.2
    exact not_both_poles_pos (by linarith) (by linarith)
  have hU_sc : IsSimplyConnected U := by
    have : ContractibleSpace U := contractible_openUpper G
    exact SimplyConnectedSpace.ofContractible U
  have hW_sc : IsSimplyConnected W := by
    have hpre : (swapSus G) ⁻¹' U = W := by
      ext x
      exact Iff.rfl
    rw [← hpre]
    exact (swapSus G).isSimplyConnected_preimage.mpr hU_sc
  -- Step 3: `U ∩ W` is path-connected because it deformation-retracts onto the equator `≃ cliqueRealization G`.
  let eqEmb : ↥(cliqueRealization G) → SG := fun y =>
    ⟨fun p => match p with | .inl v => y.1 v | .inr _ => 0, by
      refine ⟨⟨fun p => by cases p with | inl v => exact y.2.1.1 v | inr _ => exact le_rfl, ?_⟩, ?_⟩
      · rw [Fintype.sum_sum_type, Fintype.sum_bool]
        simpa using y.2.1.2
      · intro u v huv hu hv
        cases u with
        | inl u' =>
            cases v with
            | inl v' =>
                rw [suspension_adj_iff]
                exact y.2.2 u' v' (fun h => huv (congrArg Sum.inl h)) hu hv
            | inr _ => simp at hv
        | inr _ => simp at hu⟩
  have heqEmb_cont : Continuous eqEmb := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun p => ?_
    cases p with
    | inl v => exact (continuous_apply v).comp continuous_subtype_val
    | inr _ => exact continuous_const
  have heqEmb_mem : ∀ y, eqEmb y ∈ U ∩ W := fun y => by
    simp [U, W, eqEmb]
  have htoEq : ∀ x ∈ U ∩ W, ∃ y : ↥(cliqueRealization G), JoinedIn (U ∩ W) x (eqEmb y) := by
    intro x ⟨hxU, hxW⟩
    by_cases hF0 : x.1 (.inr false) = 0
    · -- `x` lies in the north cone (`x S = 0`, `x N < 1`); apply `swapSus G` and `retractSouth`!
      let x' : SG := swapSus G x
      have hx'U : x'.1 (.inr false) < 1 := hxW
      have hx'T0 : x'.1 (.inr true) = 0 := hF0
      let z : SG := swapSus G (retractSouth G 1 ⟨x', hx'U⟩)
      have hzF : z.1 (.inr false) = 0 := by simp [z, swapSus, retractSouth, hx'T0]
      have hzT : z.1 (.inr true) = 0 := by simp [z, swapSus, retractSouth]
      let y : ↥(cliqueRealization G) :=
        ⟨fun v => z.1 (.inl v), by
          refine ⟨⟨fun v => z.2.1.1 (.inl v), ?_⟩, ?_⟩
          · have h := z.2.1.2
            rw [Fintype.sum_sum_type, Fintype.sum_bool, hzF, hzT] at h
            linarith
          · intro u v huv hu hv
            have hadj := z.2.2 (.inl u) (.inl v) (fun h => huv (Sum.inl.inj h)) hu hv
            rwa [suspension_adj_iff] at hadj⟩
      have hzy : z = eqEmb y := by
        apply Subtype.ext
        ext p
        cases p with
        | inl v => rfl
        | inr b => cases b <;> simp [eqEmb, hzF, hzT]
      refine ⟨y, ⟨{
        toFun := fun s => swapSus G (retractSouth G s ⟨x', hx'U⟩)
        continuous_toFun := (swapSus G).continuous.comp
          ((retractSouth_continuous G).comp (continuous_id.prodMk continuous_const))
        source' := by
          have h0 : retractSouth G 0 ⟨x', hx'U⟩ = x' := by
            apply Subtype.ext; ext p
            cases p with
            | inl v => simp [retractSouth]
            | inr b => cases b <;> simp [retractSouth]
          rw [h0]
          exact (swapSus G).left_inv x
        target' := hzy
      }, fun s => ?_⟩⟩
      constructor
      · simp [U, swapSus, retractSouth, hx'T0]
      · change (1 - (s : ℝ)) * x'.1 (Sum.inr false) < 1
        have hs0 : 0 ≤ (s : ℝ) := s.2.1
        have h0 : 0 ≤ x'.1 (Sum.inr false) := x'.2.1.1 (Sum.inr false)
        nlinarith
    · -- `x` has `x S > 0`, hence `x N = 0`; retract directly via `retractSouth`!
      have hFpos : 0 < x.1 (.inr false) := lt_of_le_of_ne (x.2.1.1 (.inr false)) (Ne.symm hF0)
      have hT0 : x.1 (.inr true) = 0 := by
        by_contra hTne
        have hTpos : 0 < x.1 (.inr true) := lt_of_le_of_ne (x.2.1.1 (.inr true)) (Ne.symm hTne)
        exact not_both_poles_pos hTpos hFpos
      let z : SG := retractSouth G 1 ⟨x, hxU⟩
      have hzF : z.1 (.inr false) = 0 := by simp [z, retractSouth]
      have hzT : z.1 (.inr true) = 0 := by simp [z, retractSouth, hT0]
      let y : ↥(cliqueRealization G) :=
        ⟨fun v => z.1 (.inl v), by
          refine ⟨⟨fun v => z.2.1.1 (.inl v), ?_⟩, ?_⟩
          · have h := z.2.1.2
            rw [Fintype.sum_sum_type, Fintype.sum_bool, hzF, hzT] at h
            linarith
          · intro u v huv hu hv
            have hadj := z.2.2 (.inl u) (.inl v) (fun h => huv (Sum.inl.inj h)) hu hv
            rwa [suspension_adj_iff] at hadj⟩
      have hzy : z = eqEmb y := by
        apply Subtype.ext
        ext p
        cases p with
        | inl v => rfl
        | inr b => cases b <;> simp [eqEmb, hzF, hzT]
      refine ⟨y, ⟨{
        toFun := fun s => retractSouth G s ⟨x, hxU⟩
        continuous_toFun := (retractSouth_continuous G).comp (continuous_id.prodMk continuous_const)
        source' := by
          apply Subtype.ext; ext p
          cases p with
          | inl v => simp [retractSouth]
          | inr b => cases b <;> simp [retractSouth]
        target' := hzy
      }, fun s => ?_⟩⟩
      constructor
      · change (1 - (s : ℝ)) * x.1 (Sum.inr false) < 1
        have hs0 : 0 ≤ (s : ℝ) := s.2.1
        have hxU' : x.1 (Sum.inr false) < 1 := hxU
        nlinarith
      · simp [W, retractSouth, hT0]
  have hUW_pc : IsPathConnected (U ∩ W) := by
    obtain ⟨y₀⟩ := hpcG.nonempty
    refine ⟨eqEmb y₀, heqEmb_mem y₀, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := htoEq x hx
    obtain ⟨γ⟩ := hpcG.joined y₀ y
    have heq_join : JoinedIn (U ∩ W) (eqEmb y₀) (eqEmb y) :=
      ⟨γ.map heqEmb_cont, fun s => heqEmb_mem (γ s)⟩
    exact heq_join.trans hy.symm
  exact simplyConnectedSpace_of_two_open_cover hU_open hW_open hcov hU_sc hW_sc hUW_pc
