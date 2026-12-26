import OMAStatements.S_mo_456023
import Mathlib

open Filter Topology OMA.S_mo_456023

namespace OMA_H_S

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma const (L : AddSubgroup V) (hd : IsDiscrete (L : Set V)) {X : Type} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (D : X → V) (hc : ContinuousOn D S) (hm : ∀ x ∈ S, D x ∈ L) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    D x = D y := by
  exact hS.constant_of_mapsTo hd hc hm hx hy

lemma lift (L : AddSubgroup V) (hd : IsDiscrete (L : Set V)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → V ⧸ L) (hf : f ∈ An E L) : ∃ G : E → V, Differentiable ℂ G ∧ ∀ x, f x = (G x : V ⧸ L) := by
  have cov := (AddSubgroup.isAddQuotientCoveringMap_of_comm L hd).isCoveringMap
  have hfc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, hx, F, hF, h⟩ := hf x
    have h1 : ContinuousAt (fun y => (F y : V ⧸ L)) x :=
      continuous_quotient_mk'.continuousAt.comp (hF.continuousOn.continuousAt (hU.mem_nhds hx))
    exact h1.congr (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (h y hy).symm)
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨f, hfc⟩ 0 v hv
  have hG' : ∀ x, f x = (G x : V ⧸ L) := fun x => (congrFun hG x).symm
  refine ⟨G, fun x => ?_, hG'⟩
  obtain ⟨U, hU, hx, F, hF, h⟩ := hf x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx
  have hmem : ∀ y ∈ Metric.ball x r, G y - F y ∈ L := by
    intro y hy
    have : (G y : V ⧸ L) = (F y : V ⧸ L) := (hG' y).symm.trans (h y (hb hy))
    have := (QuotientAddGroup.eq.1 this.symm)
    rwa [neg_add_eq_sub] at this
  have heq : ∀ y ∈ Metric.ball x r, G y = F y + (G x - F x) := by
    intro y hy
    have := const L hd (convex_ball x r).isPreconnected (fun y => G y - F y)
      (G.continuous.continuousOn.sub (hF.continuousOn.mono hb)) hmem hy (Metric.mem_ball_self hr)
    rw [← this]; abel
  have h2 : DifferentiableAt ℂ (fun y => F y + (G x - F x)) x :=
    (hF.differentiableAt (hU.mem_nhds hx)).add_const _
  exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) heq)

lemma mkAn (L : AddSubgroup V) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E → V) (hG : Differentiable ℂ G) :
    (fun x => (G x : V ⧸ L)) ∈ An E L :=
  fun _ => ⟨Set.univ, isOpen_univ, trivial, G, hG.differentiableOn, fun _ _ => rfl⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_456023.main := by
  intro V _ _ L hd
  have hline : ∀ v : V, (fun z : ℂ => ((z • v : V) : V ⧸ L)) ∈ An ℂ L := fun v =>
    OMA_H_S.mkAn L _ (differentiable_id.smul_const v)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have htop : (An ℂ L).map (d1 L) = ⊤ := by
      rw [eq_top_iff]
      intro t _
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
      exact ⟨_, hline v, by simp [d1]⟩
    unfold H0
    rw [htop]
    exact QuotientAddGroup.subsingleton_quotient_top
  · rintro g ⟨f, hf, rfl⟩
    obtain ⟨G, hG, h⟩ := OMA_H_S.lift L hd f hf
    have e : d2 L f = fun t => ((G (1 - t, t) - G (0, t) + G (t, 0) : V) : V ⧸ L) := by
      funext t; simp [d2, h]
    refine ⟨?_, ?_⟩
    · rw [e]
      apply OMA_H_S.mkAn
      exact ((hG.comp (((differentiable_const 1).sub differentiable_id).prodMk differentiable_id)).sub
        (hG.comp ((differentiable_const 0).prodMk differentiable_id))).add
        (hG.comp (differentiable_id.prodMk (differentiable_const 0)))
    · show d1 L (d2 L f) = 0
      simp [d1, d2]
  · have hl : ∀ z : Z1 L, ∃ G : ℂ → V, Differentiable ℂ G ∧ ∀ x, z.1 x = (G x : V ⧸ L) := fun z =>
      OMA_H_S.lift L hd z.1 z.2.1
    choose G hG hGz using hl
    have hmem : ∀ z, G z 1 - G z 0 ∈ L := by
      intro z
      have h0 : z.1 1 - z.1 0 = 0 := z.2.2
      rw [hGz z 1, hGz z 0, ← QuotientAddGroup.mk_sub] at h0
      exact (QuotientAddGroup.eq_zero_iff _).1 h0
    have huniq : ∀ (z : Z1 L) (F : ℂ → V), Continuous F → (∀ t, z.1 t = (F t : V ⧸ L)) → F 1 - F 0 = G z 1 - G z 0 := by
      intro z F hF h
      have := OMA_H_S.const L hd isPreconnected_univ (fun t => F t - G z t) (hF.sub (hG z).continuous).continuousOn
        (fun t _ => by
          have := QuotientAddGroup.eq.1 ((hGz z t).symm.trans (h t))
          rwa [neg_add_eq_sub] at this) (Set.mem_univ 1) (Set.mem_univ 0)
      rw [sub_eq_sub_iff_sub_eq_sub] at this
      exact this
    let φ : Z1 L →+ L := AddMonoidHom.mk' (fun z => ⟨G z 1 - G z 0, hmem z⟩) (by
      intro a b
      apply Subtype.ext
      have := huniq (a + b) (fun t => G a t + G b t) ((hG a).continuous.add (hG b).continuous)
        (fun t => by
          show a.1 t + b.1 t = _
          rw [hGz a t, hGz b t, QuotientAddGroup.mk_add])
      show G (a + b) 1 - G (a + b) 0 = (G a 1 - G a 0) + (G b 1 - G b 0)
      rw [← this]; abel)
    have hs : Function.Surjective φ := by
      rintro ⟨l, hlL⟩
      have h1 : (l : V ⧸ L) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hlL
      let z : Z1 L := ⟨_, hline l, by
        show d1 L _ = 0
        simp [d1, h1]⟩
      refine ⟨z, Subtype.ext ?_⟩
      have := huniq z (fun t => t • l) (continuous_id.smul continuous_const) (fun _ => rfl)
      show G z 1 - G z 0 = l
      rw [← this]; simp
    have hk : φ.ker = ((An (ℂ × ℂ) L).map (d2 L)).addSubgroupOf (Z1 L) := by
      ext z
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
      constructor
      · intro h
        have h10 : G z 1 = G z 0 := sub_eq_zero.1 (congrArg Subtype.val h)
        let g : ℂ → V := fun t => G z t - G z 0
        have hg : Differentiable ℂ g := (hG z).sub_const _
        let H : ℂ × ℂ → V := fun p => p.1 • g (p.1 + p.2) + (1 - p.1 - p.2) • g p.1 + G z 0
        have hH : Differentiable ℂ H :=
          ((differentiable_fst.smul (hg.comp (differentiable_fst.add differentiable_snd))).add
            ((((differentiable_const 1).sub differentiable_fst).sub differentiable_snd).smul
              (hg.comp differentiable_fst))).add_const _
        refine ⟨_, OMA_H_S.mkAn L H hH, ?_⟩
        funext t
        rw [hGz z t]
        show ((H (1 - t, t) : V) : V ⧸ L) - (H (0, t) : V ⧸ L) + (H (t, 0) : V ⧸ L) = _
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
        congr 1
        have g0 : g 0 = 0 := sub_self _
        have g1 : g 1 = 0 := sub_eq_zero.2 h10
        have a : H (1 - t, t) = G z 0 := by simp [H, g1]
        have b : H (0, t) = G z 0 := by simp [H, g0]
        have c : H (t, 0) = G z t := by
          simp only [H, add_zero, sub_zero, ← add_smul, add_sub_cancel, one_smul]
          simp [g]
        rw [a, b, c]; abel
      · rintro ⟨f, hf, e⟩
        obtain ⟨K, hK, h⟩ := OMA_H_S.lift L hd f hf
        have := huniq z (fun t => K (1 - t, t) - K (0, t) + K (t, 0))
          (by
            have := hK.continuous
            fun_prop)
          (fun t => by rw [← e]; simp [d2, h])
        apply Subtype.ext
        show G z 1 - G z 0 = 0
        rw [← this]
        simp
    let e : H1 L ≃+ L := (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)
    refine ⟨e, fun z F hF h => ?_⟩
    show G z 1 - G z 0 = F 1 - F 0
    exact (huniq z F hF h).symm
  · rintro f hf ⟨a, ha⟩ t
    obtain ⟨G, hG, h⟩ := OMA_H_S.lift L hd f hf
    have := hd.to_subtype
    obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ l ∈ L, ‖l‖ < ε → l = 0 := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set L)) 0 rfl
      refine ⟨ε, hε, fun l hl hn => ?_⟩
      have : (⟨l, hl⟩ : L) ∈ Metric.ball (0 : L) ε := by
        rw [Metric.mem_ball, dist_zero_right]; exact hn
      exact congrArg Subtype.val (hb this)
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
    have hn : (QuotientAddGroup.mk : V → V ⧸ L) '' Metric.ball v (ε/4) ∈ 𝓝 (v : V ⧸ L) :=
      (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨v, Metric.mem_ball_self (by linarith), rfl⟩
    have hev := ha hn
    rw [Filter.mem_map, ← Metric.cobounded_eq_cocompact] at hev
    obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm.mem_iff).1 hev
    let S : Set ℂ := {z | max R 0 < ‖z‖}
    have hS : IsPreconnected S := by
      have e : S = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioi (max R 0) ×ˢ Set.univ) := by
        ext z
        constructor
        · intro hz
          exact ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
        · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
          have h0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
          show max R 0 < ‖(r:ℂ) * Complex.exp (θ * Complex.I)‖
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
          exact hr
      rw [e]
      exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
    have hex : ∀ z, ∃ l, z ∈ S → l ∈ L ∧ ‖G z - v - l‖ < ε/4 := by
      intro z
      by_cases hz : z ∈ S
      · have : f z ∈ (QuotientAddGroup.mk : V → V ⧸ L) '' Metric.ball v (ε/4) :=
          hR (show R ≤ ‖z‖ from le_of_lt (lt_of_le_of_lt (le_max_left _ _) hz))
        obtain ⟨w, hw, e⟩ := this
        have := QuotientAddGroup.eq.1 (e.trans (h z))
        rw [neg_add_eq_sub] at this
        refine ⟨G z - w, fun _ => ⟨this, ?_⟩⟩
        have e2 : G z - v - (G z - w) = w - v := by abel
        rw [e2, ← dist_eq_norm]; exact hw
      · exact ⟨0, fun h => absurd h hz⟩
    choose l hl using hex
    have hlc : ContinuousOn l S := by
      intro z hz
      have h1 : ∀ᶠ y in 𝓝[S] z, ‖G y - G z‖ < ε/4 := by
        apply nhdsWithin_le_nhds
        have := Metric.tendsto_nhds.1 (hG.continuous.tendsto z) (ε/4) (by linarith)
        simp only [dist_eq_norm] at this
        exact this
      have h2 : ∀ᶠ y in 𝓝[S] z, l z = l y := by
        filter_upwards [h1, self_mem_nhdsWithin] with y hy hyS
        have key : l y - l z = (G z - v - l z) - (G y - v - l y) + (G y - G z) := by abel
        have : ‖l y - l z‖ < ε := by
          rw [key]
          have n1 := norm_add_le ((G z - v - l z) - (G y - v - l y)) (G y - G z)
          have n2 := norm_sub_le (G z - v - l z) (G y - v - l y)
          have := (hl z hz).2
          have := (hl y hyS).2
          linarith
        exact (sub_eq_zero.1 (hsep _ (L.sub_mem (hl y hyS).1 (hl z hz).1) this)).symm
      exact tendsto_const_nhds.congr' h2
    obtain ⟨z0, hz0⟩ : ∃ z0, z0 ∈ S := by
      refine ⟨((max R 0 + 1 : ℝ) : ℂ), ?_⟩
      show max R 0 < ‖_‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hbd : Bornology.IsBounded (Set.range G) := by
      have h1 := (isCompact_closedBall (0:ℂ) (max R 0)).image hG.continuous
      refine (h1.isBounded.union (Metric.isBounded_ball (x := v + l z0) (r := ε))).subset ?_
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ S
      · right
        have e := OMA_H_S.const L hd hS l hlc (fun y hy => (hl y hy).1) hz hz0
        rw [Metric.mem_ball, dist_eq_norm, ← e, ← sub_sub]
        have := (hl z hz).2
        linarith
      · left
        refine ⟨z, ?_, rfl⟩
        rw [mem_closedBall_zero_iff]
        exact not_lt.1 hz
    rw [h t, h 0, hG.apply_eq_apply_of_bounded hbd t 0]
  · intro c
    constructor
    · intro hc
      induction hc using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
        simp
      | zero => simp
      | add x y _ _ hx hy =>
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hy, add_zero]
      | neg x _ hx =>
        have : (-x).sum (fun _ n => n) = -(x.sum fun _ n => n) := by
          simp [Finsupp.sum, Finsupp.support_neg]
        rw [this, hx, neg_zero]
    · intro hc
      have key : ∀ c : (V ⧸ L) →₀ ℤ, c - Finsupp.single 0 (c.sum fun _ n => n) ∈
          AddSubgroup.closure {b | ∃ f ∈ An ℂ L, b = Finsupp.single (f 1) 1 - Finsupp.single (f 0) 1} := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          have := add_mem ha hb
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.single_add]
          convert this using 1
          abel
        | single p n =>
          rw [Finsupp.sum_single_index rfl]
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective p
          have h1 : Finsupp.single (v : V ⧸ L) (1:ℤ) - Finsupp.single 0 1 ∈
              AddSubgroup.closure {b | ∃ f ∈ An ℂ L, b = Finsupp.single (f 1) 1 - Finsupp.single (f 0) 1} :=
            AddSubgroup.subset_closure ⟨_, hline v, by simp⟩
          have := zsmul_mem h1 n
          simpa [smul_sub] using this
      have := key c
      rwa [hc, Finsupp.single_zero, sub_zero] at this
