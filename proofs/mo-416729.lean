import OMAStatements.S_mo_416729
import Mathlib

namespace OMA.P_mo_416729

open OMA.S_mo_416729

/-! ### Pillar 1: Slice Site `El(X)` & Free-Condensed-Abelian Adjunction -/

section Pillar1

private def elGlobalSecEquivNat (X : CHPresheaf) (A : CHAbPresheaf) :
    ElGlobalSec (pullbackToEl X A) ≃ CHNat X (forgetAb A) where
  toFun s :=
    { app := fun T x => s.val ⟨T, x⟩
      naturality := fun {S T} f x =>
        (s.compat (a := ⟨S, X.map f x⟩) (b := ⟨T, x⟩) ⟨f, rfl⟩).symm }
  invFun φ :=
    { val := fun e => φ.app e.base e.sec
      compat := fun {a b} f => by
        change (forgetAb A).map f.map (φ.app b.base b.sec) = φ.app a.base a.sec
        rw [← φ.naturality f.map b.sec, f.comm] }
  left_inv s := by
    cases s
    rfl
  right_inv φ := by
    cases φ
    rfl

private noncomputable def elGlobalSecEquivAbNat (X : CHPresheaf) (A : CHAbPresheaf) :
    ElGlobalSec (pullbackToEl X A) ≃+ CHAbNat (FreeAbPresheaf X) A where
  toFun s :=
    { app := fun T =>
        { toFun := fun (v : X.obj T →₀ ℤ) => v.sum (fun x k => k • (s.val ⟨T, x⟩ : A.obj T))
          map_zero' := Finsupp.sum_zero_index
          map_add' := fun v w =>
            Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _) }
      naturality := fun {S T} f (v : X.obj T →₀ ℤ) => by
        let sv : X.obj S → A.obj S := fun y => s.val ⟨S, y⟩
        let tv : X.obj T → A.obj T := fun x => s.val ⟨T, x⟩
        change (Finsupp.mapDomain (X.map f) v).sum (fun y k => k • sv y) =
          A.map f (v.sum (fun x k => k • tv x))
        rw [Finsupp.sum_mapDomain_index (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)]
        rw [map_finsuppSum]
        apply Finsupp.sum_congr
        intro x _
        rw [map_zsmul]
        have hcomp : A.map f (tv x) = sv (X.map f x) :=
          s.compat (a := ⟨S, X.map f x⟩) (b := ⟨T, x⟩) ⟨f, rfl⟩
        rw [hcomp] }
  invFun φ :=
    { val := fun e => φ.app e.base (Finsupp.single e.sec 1)
      compat := fun {a b} f => by
        change A.map f.map (φ.app b.base (Finsupp.single b.sec 1)) =
          φ.app a.base (Finsupp.single a.sec 1)
        rw [← φ.naturality f.map (Finsupp.single b.sec 1)]
        change φ.app a.base (Finsupp.mapDomain (X.map f.map) (Finsupp.single b.sec 1)) =
          φ.app a.base (Finsupp.single a.sec 1)
        rw [Finsupp.mapDomain_single, f.comm] }
  left_inv s := by
    cases s with
    | mk val compat =>
      change ElGlobalSec.mk _ _ = ElGlobalSec.mk val compat
      congr 1
      funext ⟨T, sec⟩
      let sv : X.obj T → A.obj T := fun x => val ⟨T, x⟩
      change (Finsupp.single sec 1).sum (fun x k => k • sv x) = sv sec
      rw [Finsupp.sum_single_index (zero_zsmul _), one_zsmul]
  right_inv φ := by
    cases φ with
    | mk app nat =>
      change CHAbNat.mk _ _ = CHAbNat.mk app nat
      congr 1
      funext T
      apply AddMonoidHom.ext
      intro (v : X.obj T →₀ ℤ)
      let g : (X.obj T →₀ ℤ) →+ A.obj T := app T
      change v.sum (fun x k => k • g (Finsupp.single x 1)) = g v
      have h1 : v.sum (fun x k => k • g (Finsupp.single x 1)) =
          g (v.sum (fun x k => k • Finsupp.single x (1 : ℤ))) := by
        rw [map_finsuppSum]
        apply Finsupp.sum_congr
        intro x _
        rw [map_zsmul]
      rw [h1]
      congr 1
      have h2 : (fun (x : X.obj T) (k : ℤ) => k • Finsupp.single x (1 : ℤ)) =
          (fun (x : X.obj T) (k : ℤ) => Finsupp.single x k) := by
        funext x k
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h2, Finsupp.sum_single]
  map_add' s t := by
    change CHAbNat.mk _ _ = CHAbNat.mk _ _
    congr 1
    funext T
    apply AddMonoidHom.ext
    intro (v : X.obj T →₀ ℤ)
    let sv : X.obj T → A.obj T := fun x => s.val ⟨T, x⟩
    let tv : X.obj T → A.obj T := fun x => t.val ⟨T, x⟩
    change v.sum (fun x k => k • (sv x + tv x)) =
      v.sum (fun x k => k • sv x) + v.sum (fun x k => k • tv x)
    simp only [smul_add, Finsupp.sum_add]

theorem pillar1_adj :
    ∀ (X : CHPresheaf) (A : CHAbPresheaf),
      Nonempty (ElGlobalSec (pullbackToEl X A) ≃ CHNat X (forgetAb A)) ∧
      Nonempty (ElGlobalSec (pullbackToEl X A) ≃+ CHAbNat (FreeAbPresheaf X) A) :=
  fun X A => ⟨⟨elGlobalSecEquivNat X A⟩, ⟨elGlobalSecEquivAbNat X A⟩⟩

theorem pillar1_exact :
    ∀ (X : CHPresheaf) (A B C : CHAbPresheaf) (φ : CHAbNat A B) (ψ : CHAbNat B C),
      (∀ T, Function.Injective (φ.app T) ∧
        AddMonoidHom.ker (ψ.app T) = AddMonoidHom.range (φ.app T) ∧
        Function.Surjective (ψ.app T)) →
      ∀ e : ElObj X, Function.Injective (pullbackMap X φ e) ∧
        AddMonoidHom.ker (pullbackMap X ψ e) = AddMonoidHom.range (pullbackMap X φ e) ∧
        Function.Surjective (pullbackMap X ψ e) :=
  fun _ _ _ _ _ _ hex e => hex e.base

end Pillar1

/-! ### Pillar 2: Condensed Sheaf Condition & Compactly Generated Full Faithfulness -/

section Pillar2

theorem pillar2_sheaf :
    ∀ (S : Type) [TopologicalSpace S] (T : CompHausObj) (n : ℕ) (U : Fin n → CompHausObj)
        (f : ∀ k : Fin n, C((U k).carrier, T.carrier)),
      (∀ t : T.carrier, ∃ (k : Fin n) (x : (U k).carrier), f k x = t) →
      ∀ (g : ∀ k : Fin n, C((U k).carrier, S)),
        (∀ (k l : Fin n) (x : (U k).carrier) (y : (U l).carrier), f k x = f l y → g k x = g l y) →
        ∃! h : C(T.carrier, S), ∀ k : Fin n, h.comp (f k) = g k := by
  intro S _ T n U f hsurj g hcompat
  let hFun : T.carrier → S := fun t =>
    g (hsurj t).choose (hsurj t).choose_spec.choose
  have hhFun_eq : ∀ (k : Fin n) (x : (U k).carrier), hFun (f k x) = g k x := by
    intro k x
    have hspec := (hsurj (f k x)).choose_spec.choose_spec
    exact hcompat _ k _ x hspec
  have hhFun_cont : Continuous hFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : hFun ⁻¹' C = ⋃ k : Fin n, (f k) '' ((g k) ⁻¹' C) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro ht
        rcases hsurj t with ⟨k, x, hkx⟩
        refine ⟨k, x, ?_, hkx⟩
        rw [← hhFun_eq k x, hkx]
        exact ht
      · rintro ⟨k, x, hx, rfl⟩
        rw [hhFun_eq k x]
        exact hx
    rw [hpre]
    apply isClosed_iUnion_of_finite
    intro k
    have hcl : IsClosed ((g k) ⁻¹' C) := hC.preimage (g k).continuous
    have hcomp : IsCompact ((f k) '' ((g k) ⁻¹' C)) :=
      hcl.isCompact.image (f k).continuous
    exact hcomp.isClosed
  refine ⟨⟨hFun, hhFun_cont⟩, ?_, ?_⟩
  · intro k
    ext x
    exact hhFun_eq k x
  · intro h' hh'
    ext t
    rcases hsurj t with ⟨k, x, rfl⟩
    have h1 := congrArg (fun m : C((U k).carrier, S) => m x) (hh' k)
    change h' (f k x) = g k x at h1
    rw [h1, ← hhFun_eq k x]
    rfl

private def ptCH : CompHausObj where
  carrier := PUnit
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance

theorem pillar2_fullyFaithful :
    ∀ (S₁ S₂ : Type) [TopologicalSpace S₁] [TopologicalSpace S₂],
      IsCompactlyGenerated S₁ →
      Nonempty (C(S₁, S₂) ≃ CHNat (condensedOfTop S₁) (condensedOfTop S₂)) := by
  intro S₁ S₂ _ _ hCG
  have hnat_eval : ∀ (φ : CHNat (condensedOfTop S₁) (condensedOfTop S₂))
      (T : CompHausObj) (h : C(T.carrier, S₁)) (t : T.carrier),
      ContinuousMap.toFun (φ.app T h) t =
        ContinuousMap.toFun (φ.app ptCH (ContinuousMap.const PUnit (h t))) PUnit.unit := by
    intro φ T h t
    let c : C(ptCH.carrier, T.carrier) := ContinuousMap.const PUnit t
    have hn := φ.naturality c h
    have hcomp : (condensedOfTop S₁).map c h = ContinuousMap.const PUnit (h t) := by
      apply ContinuousMap.ext; intro _; rfl
    have hval := congrArg (fun m : C(PUnit, S₂) => m PUnit.unit) hn
    rw [hcomp] at hval
    exact hval.symm
  refine ⟨{
    toFun := fun f =>
      { app := fun T h => f.comp h
        naturality := fun _ _ => ContinuousMap.comp_assoc _ _ _ }
    invFun := fun φ =>
      let fFun : S₁ → S₂ := fun x =>
        ContinuousMap.toFun (φ.app ptCH (ContinuousMap.const PUnit x)) PUnit.unit
      ⟨fFun, by
        rw [continuous_iff_isClosed]
        intro C hC
        apply hCG
        intro T h
        let φTh : C(T.carrier, S₂) := φ.app T h
        have hpre : h ⁻¹' (fFun ⁻¹' C) = φTh ⁻¹' C := by
          ext t
          simp only [Set.mem_preimage]
          have heq : fFun (h t) = φTh t := (hnat_eval φ T h t).symm
          rw [heq]
        rw [hpre]
        exact hC.preimage φTh.continuous⟩
    left_inv := fun f => by
      ext x
      rfl
    right_inv := fun φ => by
      cases φ with
      | mk app nat =>
        change CHNat.mk _ _ = CHNat.mk app nat
        congr 1
        funext T h
        apply ContinuousMap.ext
        intro t
        exact (hnat_eval ⟨app, nat⟩ T h t).symm }⟩

end Pillar2

/-! ### Pillar 3: Stone–Čech Projective Covers & Gleason Projectivity in `CHaus` -/

section Pillar3

private noncomputable def ultrExtendFun {α : Type} {K : CompHausObj} (f : α → K.carrier)
    (u : Ultrafilter α) : K.carrier :=
  (isCompact_univ.ultrafilter_le_nhds (u.map f) (by simp)).choose

private lemma ultrExtendFun_spec {α : Type} {K : CompHausObj} (f : α → K.carrier)
    (u : Ultrafilter α) :
    ((u.map f : Ultrafilter K.carrier) : Filter K.carrier) ≤ nhds (ultrExtendFun f u) :=
  (isCompact_univ.ultrafilter_le_nhds (u.map f) (by simp)).choose_spec.2

private lemma ultrExtendFun_pure {α : Type} {K : CompHausObj} (f : α → K.carrier) (a : α) :
    ultrExtendFun f (pure a) = f a := by
  have h1 : Filter.Tendsto (id : K.carrier → K.carrier) (pure (f a)) (nhds (ultrExtendFun f (pure a))) := by
    change Filter.map id (pure (f a)) ≤ nhds (ultrExtendFun f (pure a))
    rw [Filter.map_id]
    simpa [Ultrafilter.map_pure] using ultrExtendFun_spec f (pure a)
  have h2 : Filter.Tendsto (id : K.carrier → K.carrier) (pure (f a)) (nhds (f a)) := by
    change Filter.map id (pure (f a)) ≤ nhds (f a)
    rw [Filter.map_id]
    exact pure_le_nhds (f a)
  exact tendsto_nhds_unique h1 h2

private lemma ultrExtendFun_continuous {α : Type} {K : CompHausObj} (f : α → K.carrier) :
    Continuous (ultrExtendFun f) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hu₀
  have hU_nhds : U ∈ nhds (ultrExtendFun f u₀) := hU.mem_nhds hu₀
  obtain ⟨V, hV_nhds, hV_cl, hVU⟩ := exists_mem_nhds_isClosed_subset hU_nhds
  have hfV : f ⁻¹' V ∈ u₀ := ultrExtendFun_spec f u₀ hV_nhds
  let W : Set (Ultrafilter α) := {u : Ultrafilter α | f ⁻¹' V ∈ u}
  have hW_open : IsOpen W := ultrafilter_isOpen_basic (f ⁻¹' V)
  have hW_nhds : W ∈ nhds u₀ := hW_open.mem_nhds hfV
  refine Filter.mem_of_superset hW_nhds ?_
  intro u hu
  apply hVU
  by_contra hnotV
  have hVc : Vᶜ ∈ nhds (ultrExtendFun f u) := hV_cl.isOpen_compl.mem_nhds hnotV
  have hVc_u : (f ⁻¹' V)ᶜ ∈ u := ultrExtendFun_spec f u hVc
  exact Ultrafilter.compl_notMem_iff.mpr hu hVc_u

private noncomputable def ultrExtend {α : Type} {K : CompHausObj} (f : α → K.carrier) :
    C((ultrCH α).carrier, K.carrier) :=
  ⟨ultrExtendFun f, ultrExtendFun_continuous f⟩

private lemma ultr_ext_eq {α : Type} {L : CompHausObj}
    (g₁ g₂ : C((ultrCH α).carrier, L.carrier))
    (h : ∀ a : α, g₁ (pure a) = g₂ (pure a)) :
    g₁ = g₂ := by
  have hdense : DenseRange (pure : α → Ultrafilter α) := denseRange_pure
  exact ContinuousMap.ext (congrFun (hdense.equalizer g₁.continuous g₂.continuous (funext h)))

theorem pillar3_cover :
    ∀ T : CompHausObj,
      ∃ ε : C((ultrCH T.carrier).carrier, T.carrier), Function.Surjective ε := by
  intro T
  refine ⟨ultrExtend (K := T) id, ?_⟩
  intro t
  exact ⟨pure t, ultrExtendFun_pure id t⟩

theorem pillar3_proj :
    ∀ (α : Type) (K L : CompHausObj) (q : C(K.carrier, L.carrier)),
      Function.Surjective q →
      ∀ f : C((ultrCH α).carrier, L.carrier),
        ∃ fLift : C((ultrCH α).carrier, K.carrier), q.comp fLift = f := by
  intro α K L q hq f
  let s : α → K.carrier := fun a => (hq (f (pure a))).choose
  have hs : ∀ a : α, q (s a) = f (pure a) := fun a => (hq (f (pure a))).choose_spec
  let fLift : C((ultrCH α).carrier, K.carrier) := ultrExtend s
  refine ⟨fLift, ?_⟩
  apply ultr_ext_eq
  intro a
  change q (ultrExtendFun s (pure a)) = f (pure a)
  rw [ultrExtendFun_pure, hs]

theorem pillar3_split :
    ∀ (α : Type) (n : ℕ) (U : Fin n → CompHausObj)
        (f : ∀ k : Fin n, C((U k).carrier, (ultrCH α).carrier)),
      (∀ t : (ultrCH α).carrier, ∃ (k : Fin n) (x : (U k).carrier), f k x = t) →
      ∃ s : C((ultrCH α).carrier, (sigmaCH U).carrier),
        ∀ t : (ultrCH α).carrier, f (s t).1 (s t).2 = t := by
  intro α n U f hsurj
  let q : C((sigmaCH U).carrier, (ultrCH α).carrier) :=
    ⟨fun p => f p.1 p.2, continuous_sigma (fun k => (f k).continuous)⟩
  have hq : Function.Surjective q := by
    intro t
    rcases hsurj t with ⟨k, x, hkx⟩
    exact ⟨⟨k, x⟩, hkx⟩
  obtain ⟨s, hs⟩ := pillar3_proj α (sigmaCH U) (ultrCH α) q hq (ContinuousMap.id _)
  refine ⟨s, ?_⟩
  intro t
  exact congrArg (fun m : C((ultrCH α).carrier, (ultrCH α).carrier) => m t) hs

end Pillar3

/-! ### Pillar 4: Exact Vanishing of Čech $H^1$ on Stone–Čech Projectives -/

section Pillar4

theorem pillar4 :
    ∀ (A : CHAbPresheaf) (α : Type) (n : ℕ) (U : Fin n → CompHausObj)
        (f : ∀ k : Fin n, C((U k).carrier, (ultrCH α).carrier)),
      (∀ t : (ultrCH α).carrier, ∃ (k : Fin n) (x : (U k).carrier), f k x = t) →
      let q : C((sigmaCH U).carrier, (ultrCH α).carrier) :=
        ⟨fun p => f p.1 p.2, continuous_sigma (fun k => (f k).continuous)⟩
      ∀ θ : A.obj (fiberProd2 q),
        A.map (fp3_23 q) θ - A.map (fp3_13 q) θ + A.map (fp3_12 q) θ = 0 →
        ∃ η : A.obj (sigmaCH U), θ = A.map (fp2_snd q) η - A.map (fp2_fst q) η := by
  intro A α n U f hsurj q θ hcocycle
  obtain ⟨s, hs⟩ := pillar3_split α n U f hsurj
  have hqs : ∀ t : (ultrCH α).carrier, q (s t) = t := hs
  let diagS : C((sigmaCH U).carrier, (fiberProd2 q).carrier) :=
    ⟨fun x => ⟨(x, s (q x)), (hqs (q x)).symm⟩,
      Continuous.subtype_mk
        (continuous_id.prodMk (s.continuous.comp q.continuous)) _⟩
  let lift3 : C((fiberProd2 q).carrier, (fiberProd3 q).carrier) :=
    ⟨fun p => ⟨(p.1.1, p.1.2, s (q p.1.1)), ⟨p.2, by rw [← p.2, hqs]⟩⟩,
      Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (s.continuous.comp (q.continuous.comp (continuous_fst.comp continuous_subtype_val))))) _⟩
  have h23 : (fp3_23 q).comp lift3 = diagS.comp (fp2_snd q) := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change s (q p.1.1) = s (q p.1.2)
      rw [p.2]
  have h13 : (fp3_13 q).comp lift3 = diagS.comp (fp2_fst q) := by
    apply ContinuousMap.ext; intro p; rfl
  have h12 : (fp3_12 q).comp lift3 = ContinuousMap.id (fiberProd2 q).carrier := by
    apply ContinuousMap.ext; intro p; rfl
  have hpull := congrArg (A.map lift3) hcocycle
  rw [map_zero, map_add, map_sub] at hpull
  rw [← A.map_comp, ← A.map_comp, ← A.map_comp] at hpull
  rw [h23, h13, h12, A.map_id, A.map_comp, A.map_comp] at hpull
  refine ⟨-(A.map diagS θ), ?_⟩
  rw [map_neg, map_neg]
  have h1 : θ = -(A.map (fp2_snd q) (A.map diagS θ) - A.map (fp2_fst q) (A.map diagS θ)) :=
    eq_neg_of_add_eq_zero_right hpull
  calc θ = -(A.map (fp2_snd q) (A.map diagS θ) - A.map (fp2_fst q) (A.map diagS θ)) := h1
    _ = -A.map (fp2_snd q) (A.map diagS θ) - -A.map (fp2_fst q) (A.map diagS θ) := by abel

end Pillar4

end OMA.P_mo_416729

open OMA.S_mo_416729 OMA.P_mo_416729

theorem OMA.solution : type_of% @OMA.S_mo_416729.main :=
  ⟨pillar1_adj, pillar1_exact, pillar2_sheaf, pillar2_fullyFaithful,
   pillar3_cover, pillar3_proj, pillar3_split, pillar4⟩

