import OMAStatements.S_mo_100423
import Mathlib

namespace OMA_Helpers
open Module OMA.S_mo_100423

variable {K : Type*} [Field K]

theorem extIso {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    [FiniteDimensional K W] [FiniteDimensional K W'] (h : finrank K W = finrank K W')
    (A : Submodule K W) (f : A →ₗ[K] W') (hf : Function.Injective f) :
    ∃ g : W ≃ₗ[K] W', ∀ a : A, g a = f a := by
  obtain ⟨C, hC⟩ := A.exists_isCompl
  obtain ⟨C', hC'⟩ := (LinearMap.range f).exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  have h3 := LinearMap.finrank_range_of_inj hf
  let e : C ≃ₗ[K] C' := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hC).symm.trans
    (((LinearEquiv.ofInjective f hf).prodCongr e).trans (Submodule.prodEquivOfIsCompl _ _ hC')), ?_⟩
  intro a
  simp

theorem factor {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (f : A →ₗ[K] B) (h : A →ₗ[K] C)
    (hk : ∀ x, f x = 0 → h x = 0) : ∃ k : B →ₗ[K] C, ∀ x, k (f x) = h x := by
  obtain ⟨k, hk'⟩ := LinearMap.exists_extend
    (((LinearMap.ker f).liftQ h (fun x hx => hk x hx)) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨k, fun x => ?_⟩
  have := LinearMap.congr_fun hk' (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simp at this
  exact this.trans (Submodule.liftQ_apply _ _ _)

theorem rankIso {A B A' B' : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K A'] [FiniteDimensional K B']
    (hA : finrank K A = finrank K A') (hB : finrank K B = finrank K B')
    (f : A →ₗ[K] B) (f' : A' →ₗ[K] B')
    (hr : finrank K (LinearMap.range f) = finrank K (LinearMap.range f')) :
    ∃ (a : A ≃ₗ[K] A') (b : B ≃ₗ[K] B'), ∀ x, f' (a x) = b (f x) := by
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := f'.finrank_range_add_finrank_ker
  let e : LinearMap.ker f ≃ₗ[K] LinearMap.ker f' := LinearEquiv.ofFinrankEq _ _ (by omega)
  obtain ⟨a, ha⟩ := extIso hA (LinearMap.ker f) ((LinearMap.ker f').subtype ∘ₗ e.toLinearMap)
    (Subtype.val_injective.comp e.injective)
  have key : ∀ x, f x = 0 ↔ f' (a x) = 0 := by
    intro x
    constructor
    · intro hx
      have := ha ⟨x, hx⟩
      simp at this
      rw [this]
      exact (e ⟨x, hx⟩).2
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨a x, hx⟩
      have h3 := ha y
      simp [hy] at h3
      rw [← h3]
      exact y.2
  obtain ⟨k, hk⟩ := factor f (f' ∘ₗ a.toLinearMap) (fun x hx => (key x).1 hx)
  obtain ⟨b, hb⟩ := extIso hB (LinearMap.range f) (k ∘ₗ (LinearMap.range f).subtype) (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, x, rfl⟩ hx
    have h4 : k (f x) = 0 := hx
    rw [hk] at h4
    exact Subtype.ext ((key x).2 h4))
  refine ⟨a, b, fun x => ?_⟩
  have := hb ⟨f x, x, rfl⟩
  have h5 := hk x
  simp at this h5
  rw [this, h5]

theorem lift {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (V W V' W' : Submodule K E) (hW : finrank K W = finrank K W')
    (a : V ≃ₗ[K] V') (b : (E ⧸ W) ≃ₗ[K] (E ⧸ W'))
    (hab : ∀ v : V, W'.mkQ (a v) = b (W.mkQ v)) :
    ∃ g : E ≃ₗ[K] E, (∀ v : V, g v = a v) ∧ W.map (g : E →ₗ[K] E) = W' ∧
      ∀ x, W'.mkQ (g x) = b (W.mkQ x) := by
  have hmem : ∀ v : V, (v : E) ∈ W → (a v : E) ∈ W' := by
    intro v hv
    have := hab v
    rw [(Submodule.Quotient.mk_eq_zero W).2 hv |> (show W.mkQ (v:E) = 0 from ·), map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero W').1 this
  let i : (V.comap W.subtype) →ₗ[K] V :=
    { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨γ, hγ⟩ := extIso hW (V.comap W.subtype)
    ((V'.subtype ∘ₗ a.toLinearMap ∘ₗ i).codRestrict W' (fun x => hmem _ x.1.2)) (by
      intro x y hxy
      have h1 := congrArg Subtype.val hxy
      have h2 : (a (i x) : E) = a (i y) := h1
      have h3 := a.injective (Subtype.ext h2)
      have h4 : (x.1.1 : E) = y.1.1 := congrArg (fun z : V => (z : E)) h3
      exact Subtype.ext (Subtype.ext h4))
  obtain ⟨g1, hg1⟩ := factor (V.subtype.coprod W.subtype)
    ((V'.subtype ∘ₗ a.toLinearMap).coprod (W'.subtype ∘ₗ γ.toLinearMap)) (by
      rintro ⟨v, w⟩ h
      have h0 : (v : E) + w = 0 := by simpa using h
      have h1 : (w : E) = -v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      have hw : (w : E) ∈ V := by rw [h1]; exact V.neg_mem v.2
      have h2 := congrArg Subtype.val (hγ ⟨w, hw⟩)
      have h3 : (γ w : E) = a ⟨w, hw⟩ := h2
      have h4 : (⟨w, hw⟩ : V) = -v := Subtype.ext h1
      rw [h4] at h3
      simp [h3])
  have hgV : ∀ v : V, g1 v = a v := fun v => by simpa using hg1 (v, 0)
  have hgW : ∀ w : W, g1 w = γ w := fun w => by simpa using hg1 (0, w)
  obtain ⟨S, hS⟩ := W'.mkQ.exists_rightInverse_of_surjective W'.range_mkQ
  have hS' : ∀ y, W'.mkQ (S y) = y := fun y => LinearMap.congr_fun hS y
  let g : E →ₗ[K] E := g1 + S ∘ₗ (b.toLinearMap ∘ₗ W.mkQ - W'.mkQ ∘ₗ g1)
  have hg : ∀ x, g x = g1 x + S (b (W.mkQ x) - W'.mkQ (g1 x)) := fun x => rfl
  have hV : ∀ v : V, g v = a v := fun v => by rw [hg, hgV, hab, sub_self, map_zero, add_zero]
  have hWz : ∀ w : W, W.mkQ (w : E) = 0 := fun w => (Submodule.Quotient.mk_eq_zero W).2 w.2
  have hWz' : ∀ w : W', W'.mkQ (w : E) = 0 := fun w => (Submodule.Quotient.mk_eq_zero W').2 w.2
  have hW2 : ∀ w : W, g w = γ w := fun w => by
    rw [hg, hgW, hWz, hWz', map_zero, sub_self, map_zero, add_zero]
  have hq : ∀ x, W'.mkQ (g x) = b (W.mkQ x) := fun x => by
    rw [hg, map_add, hS']; abel
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hq x
    rw [hx, map_zero] at h1
    have h2 : W.mkQ x = 0 := b.injective (by rw [← h1, map_zero])
    have h3 : x ∈ W := (Submodule.Quotient.mk_eq_zero W).1 h2
    have h4 := hW2 ⟨x, h3⟩
    have h5 : γ ⟨x, h3⟩ = 0 := Subtype.ext (h4.symm.trans hx)
    exact congrArg Subtype.val (γ.injective (h5.trans (map_zero γ).symm))
  refine ⟨LinearEquiv.ofInjectiveEndo g hinj, hV, ?_, hq⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := hW2 ⟨x, hx⟩
    change g x ∈ W'
    rw [this]; exact (γ _).2
  · intro hy
    refine ⟨γ.symm ⟨y, hy⟩, (γ.symm ⟨y, hy⟩).2, ?_⟩
    change g _ = y
    rw [hW2]; simp

theorem exSub {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (W : Submodule K E) (k : ℕ) (hk : k ≤ finrank K W) :
    ∃ S : Submodule K E, S ≤ W ∧ finrank K S = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  refine ⟨(Submodule.span K (Set.range f)).map W.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]

variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem finQ (p : Point K E) : finrank K (E ⧸ p.W) = 2 := by
  have := p.W.finrank_quotient_add_finrank
  have := p.dimW
  omega

theorem meet_two {V W : Submodule K E} (hV : finrank K V = 2) :
    finrank K (V ⊓ W : Submodule K E) = 2 ↔ V ≤ W := by
  constructor
  · intro h
    have := Submodule.eq_of_le_of_finrank_eq (inf_le_left : V ⊓ W ≤ V) (h.trans hV.symm)
    exact inf_eq_left.1 this
  · intro h
    rw [inf_eq_left.2 h, hV]

theorem zero_iff (p : Point K E) (t : K) (ht : p.W.mkQ ∘ₗ p.V.subtype = t • p.phi) :
    t = 0 ↔ meetDim p = 2 := by
  unfold meetDim
  rw [meet_two p.dimV]
  constructor
  · rintro rfl v hv
    have := LinearMap.congr_fun ht ⟨v, hv⟩
    simpa using this
  · intro h
    by_contra h0
    apply p.phi_ne
    ext v
    have := LinearMap.congr_fun ht v
    have h1 : p.W.mkQ (v : E) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (h v.2)
    have h2 : t • p.phi v = 0 := by rw [← h1]; exact this.symm
    simpa [h0] using h2

theorem rank_add (p : Point K E) (h : meetDim p ≠ 2) : meetDim p + phiRank p = 2 := by
  obtain ⟨t, ht⟩ := p.incidence
  have h0 : t ≠ 0 := fun h1 => h ((zero_iff p t ht).1 h1)
  have h1 := p.phi.finrank_range_add_finrank_ker
  rw [p.dimV] at h1
  have h2 : (LinearMap.ker p.phi).map p.V.subtype = p.V ⊓ p.W := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2, (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
      have := LinearMap.congr_fun ht v
      simpa [hv] using this
    · rintro ⟨hx, hx'⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have := LinearMap.congr_fun ht ⟨x, hx⟩
      have h3 : p.W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx'
      have h4 : t • p.phi ⟨x, hx⟩ = 0 := by rw [← h3]; exact this.symm
      simpa [h0] using h4
  have h3 : finrank K (p.V ⊓ p.W : Submodule K E) = finrank K (LinearMap.ker p.phi) := by
    rw [← h2, Submodule.finrank_map_subtype_eq]
  unfold meetDim phiRank
  omega

theorem rank_bd (p : Point K E) : 1 ≤ phiRank p ∧ phiRank p ≤ 2 := by
  constructor
  · unfold phiRank
    rw [Nat.one_le_iff_ne_zero]
    intro h
    exact p.phi_ne (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h))
  · have := LinearMap.finrank_range_le p.phi
    rw [p.dimV] at this
    exact this

theorem orbit_iff (p q : Point K E) :
    SameOrbit p q ↔ meetDim p = meetDim q ∧ phiRank p = phiRank q := by
  constructor
  · rintro ⟨g, hV, hV', hW, s, hs, h⟩
    constructor
    · unfold meetDim
      rw [← hV', ← hW, ← Submodule.map_inf _ g.injective]
      exact (LinearEquiv.finrank_map_eq g _).symm
    · unfold phiRank
      have : LinearMap.range q.phi = (LinearMap.range p.phi).map
          (Submodule.Quotient.equiv p.W q.W g hW : (E ⧸ p.W) →ₗ[K] (E ⧸ q.W)) := by
        ext y
        constructor
        · rintro ⟨⟨v', hv'⟩, rfl⟩
          have h1 := hv'
          rw [← hV'] at h1
          obtain ⟨v, hv, rfl⟩ := h1
          refine ⟨p.phi (s • ⟨v, hv⟩), ⟨_, rfl⟩, ?_⟩
          rw [map_smul, map_smul]
          exact (h ⟨v, hv⟩).symm
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          refine ⟨s⁻¹ • ⟨g v, hV v v.2⟩, ?_⟩
          rw [map_smul, h, smul_smul, inv_mul_cancel₀ hs, one_smul]
          rfl
      rw [this]
      exact (LinearEquiv.finrank_map_eq _ _).symm
  · rintro ⟨hd, hr⟩
    obtain ⟨t, ht⟩ := p.incidence
    obtain ⟨t', ht'⟩ := q.incidence
    obtain ⟨a, b, hab⟩ := rankIso (p.dimV.trans q.dimV.symm) ((finQ p).trans (finQ q).symm)
      p.phi q.phi hr
    have hz : t = 0 ↔ t' = 0 := by rw [zero_iff p t ht, zero_iff q t' ht', hd]
    obtain ⟨u, hu, htu⟩ : ∃ u : K, u ≠ 0 ∧ t' = u * t := by
      by_cases h : t = 0
      · exact ⟨1, one_ne_zero, by rw [h, hz.1 h, mul_zero]⟩
      · exact ⟨t' / t, div_ne_zero (fun h' => h (hz.2 h')) h, by field_simp⟩
    have hc : ∀ v : p.V, p.W.mkQ (v : E) = t • p.phi v := fun v => LinearMap.congr_fun ht v
    have hc' : ∀ v : q.V, q.W.mkQ (v : E) = t' • q.phi v := fun v => LinearMap.congr_fun ht' v
    obtain ⟨g, hgV, hgW, hgq⟩ := lift p.V p.W q.V q.W
      (by have := p.dimW; have := q.dimW; omega) a
      (b.trans (LinearEquiv.smulOfNeZero K _ u hu)) (by
        intro v
        rw [hc', hab, hc, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul,
          smul_smul, htu])
    refine ⟨g, fun v hv => ?_, ?_, hgW, u⁻¹, inv_ne_zero hu, ?_⟩
    · rw [hgV ⟨v, hv⟩]; exact (a _).2
    · ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        change g v ∈ q.V
        rw [hgV ⟨v, hv⟩]; exact (a _).2
      · intro hy
        refine ⟨a.symm ⟨y, hy⟩, (a.symm ⟨y, hy⟩).2, ?_⟩
        change g _ = y
        rw [hgV]; simp
    · intro v
      have h1 : ∀ y, Submodule.Quotient.equiv p.W q.W g hgW y = u • b y := by
        intro y
        obtain ⟨x, rfl⟩ := p.W.mkQ_surjective y
        exact hgq x
      rw [h1, smul_smul, inv_mul_cancel₀ hu, one_smul, ← hab]
      congr 1
      exact Subtype.ext (hgV v)

theorem exPoint (V W : Submodule K E) (hV : finrank K V = 2) (hW : finrank K W + 2 = finrank K E)
    (h : finrank K (V ⊓ W : Submodule K E) ≠ 2) :
    ∃ p : Point K E, meetDim p = finrank K (V ⊓ W : Submodule K E) := by
  refine ⟨⟨V, W, W.mkQ ∘ₗ V.subtype, hV, hW, ?_, 1, (one_smul _ _).symm⟩, rfl⟩
  intro h0
  apply h
  rw [meet_two hV]
  intro v hv
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h0 ⟨v, hv⟩)

theorem classify (hE : 4 ≤ finrank K E) (d r : ℕ) :
    (∃ p : Point K E, meetDim p = d ∧ phiRank p = r) ↔
      (d = 0 ∧ r = 2) ∨ (d = 1 ∧ r = 1) ∨ (d = 2 ∧ r = 2) ∨ (d = 2 ∧ r = 1) := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    have h1 := rank_bd p
    by_cases h : meetDim p = 2
    · omega
    · have := rank_add p h
      omega
  · obtain ⟨W, -, hW⟩ := exSub (⊤ : Submodule K E) (finrank K E - 2) (by rw [finrank_top]; omega)
    have hW2 : finrank K W + 2 = finrank K E := by omega
    obtain ⟨C, hC⟩ := W.exists_isCompl
    have hC2 := Submodule.finrank_add_eq_of_isCompl hC
    have hCW : C ⊓ W = ⊥ := by rw [inf_comm]; exact hC.inf_eq_bot
    obtain ⟨V, hVW, hV⟩ := exSub W 2 (by omega)
    have hQ : finrank K (E ⧸ W) = 2 := by
      have := W.finrank_quotient_add_finrank
      omega
    let e : V ≃ₗ[K] (E ⧸ W) := LinearEquiv.ofFinrankEq _ _ (hV.trans hQ.symm)
    have hz : W.mkQ ∘ₗ V.subtype = 0 := by
      ext v
      exact (Submodule.Quotient.mk_eq_zero _).2 (hVW v.2)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h0 : finrank K (C ⊓ W : Submodule K E) = 0 := by rw [hCW, finrank_bot]
      obtain ⟨p, hp⟩ := exPoint C W (by omega) hW2 (by omega)
      have := rank_add p (by omega)
      exact ⟨p, by omega, by omega⟩
    · obtain ⟨L, hL, hL1⟩ := exSub W 1 (by omega)
      obtain ⟨M, hM, hM1⟩ := exSub C 1 (by omega)
      have hMW : M ⊓ W = ⊥ := eq_bot_iff.2 (hCW ▸ inf_le_inf_right W hM)
      have hLM : L ⊓ M = ⊥ := eq_bot_iff.2 (by
        rw [← hMW, inf_comm]; exact inf_le_inf_left M hL)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq L M
      rw [hLM, finrank_bot] at h2
      have h1 : finrank K ((L ⊔ M) ⊓ W : Submodule K E) = 1 := by
        rw [sup_inf_assoc_of_le M hL, hMW, sup_bot_eq, hL1]
      obtain ⟨p, hp⟩ := exPoint (L ⊔ M) W (by omega) hW2 (by omega)
      have := rank_add p (by omega)
      exact ⟨p, by omega, by omega⟩
    · have hr : finrank K (LinearMap.range (e : V →ₗ[K] (E ⧸ W))) = 2 := by
        rw [LinearEquiv.range, finrank_top, hQ]
      refine ⟨⟨V, W, e, hV, hW2, ?_, 0, by rw [hz, zero_smul]⟩, (meet_two hV).2 hVW, hr⟩
      intro h0
      rw [h0, LinearMap.range_zero, finrank_bot] at hr
      omega
    · obtain ⟨y, hy⟩ := finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank K (E ⧸ W))
      let c : V ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
      let f : V →ₗ[K] K := LinearMap.proj 0 ∘ₗ c.toLinearMap
      have hf : f ≠ 0 := by
        intro h0
        have := LinearMap.congr_fun h0 (c.symm (fun _ => 1))
        simp [f] at this
      have hr : finrank K (LinearMap.range (f.smulRight y)) = 1 := by
        rw [LinearMap.range_smulRight_apply hf, finrank_span_singleton hy]
      refine ⟨⟨V, W, f.smulRight y, hV, hW2, ?_, 0, by rw [hz, zero_smul]⟩,
        (meet_two hV).2 hVW, hr⟩
      intro h0
      rw [h0, LinearMap.range_zero, finrank_bot] at hr
      omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_100423.main := by
  refine ⟨fun K E _ _ _ _ => ⟨OMA_Helpers.orbit_iff, OMA_Helpers.classify⟩, ?_, ?_⟩
  · intro R _ t a b c
    simp [Matrix.det_fin_two]
    ring
  · intro R _
    constructor
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
