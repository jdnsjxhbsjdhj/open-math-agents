import OMAStatements.S_mo_434865
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

private lemma sheaf_pushforward_mem_canonical {C : Type*} [Category* C]
    (J : GrothendieckTopology C) [J.Subcanonical] (c : C) (S : Sieve c) (hS : S ∈ J c) :
    S.functorPushforward J.yoneda ∈ canonicalTopology (Sheaf J (Type _)) (J.yoneda.obj c) := by
  refine mem_finestTopology_of_forall_isSheafFor ?_
  rintro _ ⟨G, rfl⟩ Y f x hx
  -- For each d : C and s : Y(d), pull back S along (⟨yonedaEquiv.symm s⟩ ≫ f) : J.yoneda d ⟶ J.yoneda c
  let uOf : ∀ (d : C), Y.obj.obj (op d) → (d ⟶ c) := fun d s =>
    J.yonedaFullyFaithful.preimage (⟨yonedaEquiv.symm s⟩ ≫ f)
  have huOf_map : ∀ (d : C) (s : Y.obj.obj (op d)),
      J.yoneda.map (uOf d s) = (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj d ⟶ Y) ≫ f := fun d s =>
    J.yonedaFullyFaithful.map_preimage _
  have huOf_nat : ∀ {d1 d2 : C} (v : d1 ⟶ d2) (s : Y.obj.obj (op d2)),
      uOf d1 (Y.obj.map v.op s) = v ≫ uOf d2 s := fun {d1 d2} v s => by
    apply J.yonedaFullyFaithful.map_injective
    rw [huOf_map, J.yoneda.map_comp, huOf_map, ← Category.assoc]
    congr 1; apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [yonedaEquiv]
  -- Local amalgamation on S.pullback (uOf d s) ∈ J d for each s : Y(d)
  have hloc : ∀ (d : C) (s : Y.obj.obj (op d)),
      ∃! a : G.obj.obj (op d),
        ∀ {e : C} (v : e ⟶ d) (hv : S (v ≫ uOf d s)),
          yonedaEquiv (x (J.yoneda.map v ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj d ⟶ Y))
            ⟨e, v ≫ uOf d s, 𝟙 _, hv, by
              rw [Category.id_comp, J.yoneda.map_comp, huOf_map, Category.assoc]⟩).hom =
          G.obj.map v.op a := by
    intro d s
    have hG := (isSheaf_iff_isSheaf_of_type J G.obj).1 G.property (S.pullback (uOf d s))
      (J.pullback_stable (uOf d s) hS)
    let xs : Presieve.FamilyOfElements G.obj (S.pullback (uOf d s)).arrows := fun {e} v hv =>
      yonedaEquiv (x (J.yoneda.map v ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj d ⟶ Y))
        ⟨e, v ≫ uOf d s, 𝟙 _, hv, by
          rw [Category.id_comp, J.yoneda.map_comp, huOf_map, Category.assoc]⟩).hom
    have hxs : xs.Compatible := by
      intro e1 e2 e0 h1 h2 v1 v2 hv1 hv2 hcomm
      have hc := hx (J.yoneda.map h1) (J.yoneda.map h2)
        ⟨e1, v1 ≫ uOf d s, 𝟙 _, hv1, by
          rw [Category.id_comp, J.yoneda.map_comp, huOf_map, Category.assoc]⟩
        ⟨e2, v2 ≫ uOf d s, 𝟙 _, hv2, by
          rw [Category.id_comp, J.yoneda.map_comp, huOf_map, Category.assoc]⟩
        (by rw [← Category.assoc, ← Category.assoc, ← J.yoneda.map_comp, ← J.yoneda.map_comp, hcomm])
      have hv := congrArg (fun φ : J.yoneda.obj e0 ⟶ G => yonedaEquiv φ.hom) hc
      have hmap : ∀ {a b : C} (u : a ⟶ b) (θ : J.yoneda.obj b ⟶ G),
          yonedaEquiv (J.yoneda.map u ≫ θ).hom = G.obj.map u.op (yonedaEquiv θ.hom) :=
        fun {a b} u θ => by
          have h := congrArg (fun k : (yoneda.obj b).obj (op b) ⟶ G.obj.obj (op a) => k (𝟙 b)) (θ.hom.naturality u.op)
          simpa [yonedaEquiv] using h
      rw [← hmap, ← hmap]; exact hv
    obtain ⟨a, ha, hau⟩ := hG xs hxs
    exact ⟨a, fun v hv => (ha v hv).symm, fun y hy => hau y fun {e} v hv => (hy v hv).symm⟩
  choose αfun hα_amalg hα_uniq using hloc
  let α : Y.obj ⟶ G.obj :=
    { app := fun d => TypeCat.ofHom (fun s => αfun d.unop s)
      naturality := fun {d1 d2} w => by
        ext s
        change αfun d2.unop (Y.obj.map w s) = G.obj.map w (αfun d1.unop s)
        symm
        apply hα_uniq d2.unop (Y.obj.map w s)
        intro e v hv
        have hvw : S ((v ≫ w.unop) ≫ uOf d1.unop s) := by
          rwa [Category.assoc, ← huOf_nat]
        have heq_arr : J.yoneda.map v ≫ (⟨yonedaEquiv.symm (Y.obj.map w s)⟩ : J.yoneda.obj d2.unop ⟶ Y) =
            J.yoneda.map (v ≫ w.unop) ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj d1.unop ⟶ Y) := by
          rw [J.yoneda.map_comp, Category.assoc]
          congr 1; apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [yonedaEquiv]
        have h1 := hα_amalg d1.unop s (v ≫ w.unop) hvw
        rw [← Functor.map_comp_apply, show w ≫ v.op = (v ≫ w.unop).op from rfl, ← h1]
        congr 2; congr 1 }
  refine ⟨⟨α⟩, ?_, ?_⟩
  · -- Amalgamation
    intro H φ hφ
    apply Sheaf.hom_ext; apply NatTrans.ext; funext d; ext s
    let hs : J.yoneda.obj d.unop ⟶ H := ⟨yonedaEquiv.symm s⟩
    let t : Y.obj.obj d := (hs ≫ φ).hom.app d (𝟙 d.unop)
    have ht_eq : t = φ.hom.app d s := by simp [t, hs, yonedaEquiv]
    have hts : hs ≫ φ = (⟨yonedaEquiv.symm t⟩ : J.yoneda.obj d.unop ⟶ Y) := by
      apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [t, yonedaEquiv]
    change αfun d.unop (φ.hom.app d s) = (x φ hφ).hom.app d s
    rw [← ht_eq]
    have hL : (x φ hφ).hom.app d s = yonedaEquiv (hs ≫ x φ hφ).hom := by
      simp [hs, yonedaEquiv]
    rw [hL]
    symm
    apply hα_uniq d.unop t
    intro e v hv
    have hmem_v : ((S.functorPushforward J.yoneda).pullback f)
        (J.yoneda.map v ≫ (⟨yonedaEquiv.symm t⟩ : J.yoneda.obj d.unop ⟶ Y)) :=
      ⟨e, v ≫ uOf d.unop t, 𝟙 (J.yoneda.obj e), hv, by
        rw [Category.id_comp, J.yoneda.map_comp, huOf_map, Category.assoc]⟩
    have hc := hx (f₁ := φ) (f₂ := J.yoneda.map v ≫ (⟨yonedaEquiv.symm t⟩ : J.yoneda.obj d.unop ⟶ Y))
      (J.yoneda.map v ≫ hs) (𝟙 (J.yoneda.obj e)) hφ hmem_v
      (by rw [Category.assoc, hts, Category.id_comp])
    have he := congrArg (fun ψ : J.yoneda.obj e ⟶ G => yonedaEquiv ψ.hom) hc
    have hcomp_eq : yonedaEquiv (J.yoneda.map v ≫ (hs ≫ x φ hφ)).hom =
        G.obj.map v.op (yonedaEquiv (hs ≫ x φ hφ).hom) := by
      have h := congrArg (fun k : (yoneda.obj d.unop).obj d ⟶ G.obj.obj (op e) => k (𝟙 d.unop))
        ((hs ≫ x φ hφ).hom.naturality v.op)
      simpa [yonedaEquiv] using h
    rw [← hcomp_eq]
    simpa [Category.assoc] using he.symm
  · -- Uniqueness
    intro ψ hψ
    apply Sheaf.hom_ext; apply NatTrans.ext; funext d; ext s
    apply hα_uniq d.unop s
    intro e v hv
    have hmem : ((S.functorPushforward J.yoneda).pullback f)
        (J.yoneda.map v ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj d.unop ⟶ Y)) :=
      ⟨e, v ≫ uOf d.unop s, 𝟙 _, hv, by
        rw [Category.id_comp, J.yoneda.map_comp, huOf_map, Category.assoc]⟩
    have h1 := hψ _ hmem
    have h2 := congrArg (fun θ : J.yoneda.obj e ⟶ G => yonedaEquiv θ.hom) h1
    simpa [yonedaEquiv] using h2.symm

private lemma ofArrows_rep_mem_canonical {C : Type*} [Category* C]
    (J : GrothendieckTopology C) [J.Subcanonical] (F : Sheaf J (Type _)) :
    Sieve.ofArrows
      (fun p : Σ c : C, F.obj.obj (op c) => J.yoneda.obj p.1)
      (fun p => (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ F)) ∈
      canonicalTopology (Sheaf J (Type _)) F := by
  refine mem_finestTopology_of_forall_isSheafFor ?_
  rintro _ ⟨G, rfl⟩ Y f x hx
  let T := Sieve.ofArrows
    (fun p : Σ c : C, F.obj.obj (op c) => J.yoneda.obj p.1)
    (fun p => (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ F))
  have hmem_rep : ∀ (c : C) (s : Y.obj.obj (op c)),
      (T.pullback f) (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c ⟶ Y) := fun c s => by
    let t : F.obj.obj (op c) := ((⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c ⟶ Y) ≫ f).hom.app (op c) (𝟙 c)
    have ht : (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c ⟶ Y) ≫ f =
        𝟙 (J.yoneda.obj c) ≫ (⟨yonedaEquiv.symm t⟩ : J.yoneda.obj c ⟶ F) := by
      rw [Category.id_comp]; apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [t, yonedaEquiv]
    change T ((⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c ⟶ Y) ≫ f)
    rw [ht]
    exact Sieve.downward_closed T (Sieve.ofArrows_mk _ _ ⟨c, t⟩) _
  let α : Y.obj ⟶ G.obj :=
    { app := fun c => TypeCat.ofHom (fun s =>
        yonedaEquiv (x (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s)).hom)
      naturality := fun {c d} u => by
        ext s
        have hcomm : J.yoneda.map u.unop ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) =
            𝟙 (J.yoneda.obj d.unop) ≫ (⟨yonedaEquiv.symm (Y.obj.map u s)⟩ : J.yoneda.obj d.unop ⟶ Y) := by
          apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [yonedaEquiv]
        have hc := hx (J.yoneda.map u.unop) (𝟙 (J.yoneda.obj d.unop))
          (hmem_rep c.unop s) (hmem_rep d.unop (Y.obj.map u s)) hcomm
        have hv := congrArg (fun φ : J.yoneda.obj d.unop ⟶ G => yonedaEquiv φ.hom) hc
        have hmap : ∀ {a b : C} (w : a ⟶ b) (θ : J.yoneda.obj b ⟶ G),
            yonedaEquiv (J.yoneda.map w ≫ θ).hom = G.obj.map w.op (yonedaEquiv θ.hom) :=
          fun {a b} w θ => by
            have h := congrArg (fun k : (yoneda.obj b).obj (op b) ⟶ G.obj.obj (op a) => k (𝟙 b)) (θ.hom.naturality w.op)
            simpa [yonedaEquiv] using h
        change yonedaEquiv (x (⟨yonedaEquiv.symm (Y.obj.map u s)⟩ : J.yoneda.obj d.unop ⟶ Y) (hmem_rep d.unop (Y.obj.map u s))).hom =
          G.obj.map u (yonedaEquiv (x (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s)).hom)
        have hv1 : yonedaEquiv (J.yoneda.map u.unop ≫ x (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s)).hom =
            G.obj.map u (yonedaEquiv (x (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s)).hom) :=
          hmap u.unop (x (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s))
        rw [← hv1]
        have hv2 : (J.yoneda.map u.unop ≫ x (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s)) =
            x (⟨yonedaEquiv.symm (Y.obj.map u s)⟩ : J.yoneda.obj d.unop ⟶ Y) (hmem_rep d.unop (Y.obj.map u s)) := by
          simpa using hc
        exact congrArg (fun θ : J.yoneda.obj d.unop ⟶ G => yonedaEquiv θ.hom) hv2.symm }
  refine ⟨⟨α⟩, ?_, ?_⟩
  · intro H φ hφ
    apply Sheaf.hom_ext; apply NatTrans.ext; funext d; ext s
    let hs : J.yoneda.obj d.unop ⟶ H := ⟨yonedaEquiv.symm s⟩
    let t : Y.obj.obj d := (hs ≫ φ).hom.app d (𝟙 d.unop)
    have ht_eq : hs ≫ φ = (⟨yonedaEquiv.symm t⟩ : J.yoneda.obj d.unop ⟶ Y) := by
      apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [t, yonedaEquiv]
    have hc := hx hs (𝟙 (J.yoneda.obj d.unop)) hφ (hmem_rep d.unop t) (by rw [Category.id_comp, ht_eq])
    have hv := congrArg (fun ψ : J.yoneda.obj d.unop ⟶ G => yonedaEquiv ψ.hom) hc
    have ht_s : t = φ.hom.app d s := by simp [t, hs, yonedaEquiv]
    change α.app d (φ.hom.app d s) = (x φ hφ).hom.app d s
    rw [← ht_s]
    have hL : (x φ hφ).hom.app d s = yonedaEquiv (hs ≫ x φ hφ).hom := by simp [hs, yonedaEquiv]
    rw [hL]
    simpa [α, yonedaEquiv] using hv.symm
  · intro ψ hψ
    apply Sheaf.hom_ext; apply NatTrans.ext; funext c; ext s
    have h1 := hψ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ Y) (hmem_rep c.unop s)
    have h2 := congrArg (fun φ : J.yoneda.obj c.unop ⟶ G => yonedaEquiv φ.hom) h1
    simpa [α, yonedaEquiv] using h2

theorem OMA.solution : type_of% @OMA.S_mo_434865.main := by
  intro C _ J _
  let E := Sheaf J (Type _)
  let Y : E ⥤ Sheaf (canonicalTopology E) (Type _) := (canonicalTopology E).yoneda
  have hpush := sheaf_pushforward_mem_canonical J
  have hrep := ofArrows_rep_mem_canonical J
  let Robj : Sheaf (canonicalTopology E) (Type _) → E := fun G =>
    ⟨J.yoneda.op ⋙ G.obj, by
      rw [isSheaf_iff_isSheaf_of_type]
      intro c S hS
      have hGT := (isSheaf_iff_isSheaf_of_type (canonicalTopology E) G.obj).1 G.property
        (S.functorPushforward J.yoneda) (hpush c S hS)
      intro x hx
      let y : Presieve.FamilyOfElements G.obj (S.functorPushforward J.yoneda).arrows :=
        fun {H} φ hφ =>
          let e₀ := hφ.choose
          let u := hφ.choose_spec.choose
          let g := hφ.choose_spec.choose_spec.choose
          let hu := hφ.choose_spec.choose_spec.choose_spec.1
          G.obj.map g.op (x u hu)
      have hy_eq : ∀ {H : E} {e₀ : C} {u : e₀ ⟶ c} {g : H ⟶ J.yoneda.obj e₀}
          (hu : S u) (hφ : (S.functorPushforward J.yoneda) (g ≫ J.yoneda.map u)),
          y (g ≫ J.yoneda.map u) hφ = G.obj.map g.op (x u hu) := by
        intro H e₀ u g hu hφ
        dsimp only [y]
        set e₁ := hφ.choose
        set u₁ := hφ.choose_spec.choose
        set g₁ := hφ.choose_spec.choose_spec.choose
        set hu₁ := hφ.choose_spec.choose_spec.choose_spec.1
        have hfac : g ≫ J.yoneda.map u = g₁ ≫ J.yoneda.map u₁ :=
          hφ.choose_spec.choose_spec.choose_spec.2
        have hTH := (isSheaf_iff_isSheaf_of_type (canonicalTopology E) G.obj).1 G.property _ (hrep H)
        refine hTH.isSeparatedFor.ext fun K ψ hψ => ?_
        rcases hψ with ⟨Z, h, _, ⟨p⟩, rfl⟩
        let v : p.1 ⟶ e₀ := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) ≫ g)
        let v₁ : p.1 ⟶ e₁ := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) ≫ g₁)
        have hcomm : v ≫ u = v₁ ≫ u₁ := by
          apply J.yonedaFullyFaithful.map_injective
          rw [J.yoneda.map_comp, J.yoneda.map_comp,
            J.yonedaFullyFaithful.map_preimage, J.yonedaFullyFaithful.map_preimage]
          simp [Category.assoc, hfac]
        have hc := hx v v₁ hu hu₁ hcomm
        have hmc : ∀ {A B D : E} (a : A ⟶ B) (b : B ⟶ D) (z : G.obj.obj (op D)),
            G.obj.map a.op (G.obj.map b.op z) = G.obj.map (a ≫ b).op z :=
          fun a b z => (Functor.map_comp_apply G.obj b.op a.op z).symm
        have hl : G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H)) (G.obj.map g₁.op (x u₁ hu₁)) =
            G.obj.map (J.yoneda.map v₁).op (x u₁ hu₁) :=
          (hmc (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) g₁ (x u₁ hu₁)).trans
            (by rw [J.yonedaFullyFaithful.map_preimage])
        have hr : G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H)) (G.obj.map g.op (x u hu)) =
            G.obj.map (J.yoneda.map v).op (x u hu) :=
          (hmc (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) g (x u hu)).trans
            (by rw [J.yonedaFullyFaithful.map_preimage])
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hl, hr]
        exact congrArg (G.obj.map h.op) hc.symm
      have hy : y.Compatible := by
        intro H1 H2 H0 h1 h2 φ1 φ2 hφ1 hφ2 hcomm
        have hTH0 := (isSheaf_iff_isSheaf_of_type (canonicalTopology E) G.obj).1 G.property _ (hrep H0)
        refine hTH0.isSeparatedFor.ext fun K ψ hψ => ?_
        rcases hψ with ⟨Z, h, _, ⟨p⟩, rfl⟩
        rcases hφ1 with ⟨e1, u1, g1, hu1, rfl⟩
        rcases hφ2 with ⟨e2, u2, g2, hu2, rfl⟩
        have hy1 := hy_eq (H := H1) (e₀ := e1) (u := u1) (g := g1) hu1 ⟨e1, u1, g1, hu1, rfl⟩
        have hy2 := hy_eq (H := H2) (e₀ := e2) (u := u2) (g := g2) hu2 ⟨e2, u2, g2, hu2, rfl⟩
        rw [hy1, hy2]
        let v1 : p.1 ⟶ e1 := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0) ≫ h1 ≫ g1)
        let v2 : p.1 ⟶ e2 := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0) ≫ h2 ≫ g2)
        have hcu : v1 ≫ u1 = v2 ≫ u2 := by
          apply J.yonedaFullyFaithful.map_injective
          rw [J.yoneda.map_comp, J.yoneda.map_comp,
            J.yonedaFullyFaithful.map_preimage, J.yonedaFullyFaithful.map_preimage]
          simp [Category.assoc, hcomm]
        have hc := hx v1 v2 hu1 hu2 hcu
        have hmc : ∀ {A B D : E} (a : A ⟶ B) (b : B ⟶ D) (z : G.obj.obj (op D)),
            G.obj.map a.op (G.obj.map b.op z) = G.obj.map (a ≫ b).op z :=
          fun a b z => (Functor.map_comp_apply G.obj b.op a.op z).symm
        have h1' : (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0) ≫ h1 ≫ g1 = J.yoneda.map v1 :=
          (J.yonedaFullyFaithful.map_preimage _).symm
        have h2' : (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0) ≫ h2 ≫ g2 = J.yoneda.map v2 :=
          (J.yonedaFullyFaithful.map_preimage _).symm
        have hmap1 : G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0))
            (G.obj.map h1.op (G.obj.map g1.op (x u1 hu1))) =
            G.obj.map (J.yoneda.map v1).op (x u1 hu1) := by
          rw [hmc, hmc, Category.assoc, h1']
        have hmap2 : G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0))
            (G.obj.map h2.op (G.obj.map g2.op (x u2 hu2))) =
            G.obj.map (J.yoneda.map v2).op (x u2 hu2) := by
          rw [hmc, hmc, Category.assoc, h2']
        have hstep1 : G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0) ≫ h.op)
            (G.obj.map h1.op (G.obj.map g1.op (x u1 hu1))) =
            G.obj.map h.op (G.obj.map (J.yoneda.map v1).op (x u1 hu1)) := by
          rw [Functor.map_comp_apply, hmap1]
        have hstep2 : G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0) ≫ h.op)
            (G.obj.map h2.op (G.obj.map g2.op (x u2 hu2))) =
            G.obj.map h.op (G.obj.map (J.yoneda.map v2).op (x u2 hu2)) := by
          rw [Functor.map_comp_apply, hmap2]
        change G.obj.map (h ≫ (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0)).op
            (G.obj.map h1.op (G.obj.map g1.op (x u1 hu1))) =
          G.obj.map (h ≫ (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H0)).op
            (G.obj.map h2.op (G.obj.map g2.op (x u2 hu2)))
        rw [op_comp, hstep1, hstep2]
        exact congrArg (G.obj.map h.op) hc
      obtain ⟨a, ha_amalg, ha_uniq⟩ := hGT y hy
      refine ⟨a, ?_, ?_⟩
      · intro d u hu
        have hmem : (S.functorPushforward J.yoneda) (𝟙 (J.yoneda.obj d) ≫ J.yoneda.map u) :=
          ⟨d, u, 𝟙 _, hu, rfl⟩
        have h1 := ha_amalg (𝟙 (J.yoneda.obj d) ≫ J.yoneda.map u) hmem
        rw [hy_eq (H := J.yoneda.obj d) (e₀ := d) (u := u) (g := 𝟙 (J.yoneda.obj d)) hu hmem] at h1
        simpa using h1
      · intro a' ha'
        apply ha_uniq
        intro H φ hφ
        rcases hφ with ⟨e₀, u, g, hu, rfl⟩
        have h1 : G.obj.map (J.yoneda.map u).op a' = x u hu := ha' u hu
        rw [hy_eq hu ⟨e₀, u, g, hu, rfl⟩, op_comp, Functor.map_comp_apply, h1]⟩
  let R : Sheaf (canonicalTopology E) (Type _) ⥤ E :=
    { obj := Robj
      map := fun {G₁ G₂} η => ⟨Functor.whiskerLeft J.yoneda.op η.hom⟩
      map_id := fun _ => by apply Sheaf.hom_ext; rfl
      map_comp := fun _ _ => by apply Sheaf.hom_ext; rfl }
  let counitMap : ∀ (G : Sheaf (canonicalTopology E) (Type _)) (H : E),
      G.obj.obj (op H) → (H ⟶ R.obj G) := fun G H x =>
    ⟨{ app := fun c => TypeCat.ofHom (fun s =>
         G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H)) x)
       naturality := fun {c d} u => by
         ext s
         change G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm (H.obj.map u s)⟩ : J.yoneda.obj d.unop ⟶ H)) x =
           G.obj.map (J.yoneda.map u.unop).op (G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H)) x)
         rw [← Functor.map_comp_apply, ← op_comp]
         have hmor : (⟨yonedaEquiv.symm (H.obj.map u s)⟩ : J.yoneda.obj d.unop ⟶ H) =
             J.yoneda.map u.unop ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H) := by
           apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [yonedaEquiv]
         exact congrArg (fun k : J.yoneda.obj d.unop ⟶ H => G.obj.map k.op x) hmor }⟩
  have hcounit_bij : ∀ (G : Sheaf (canonicalTopology E) (Type _)) (H : E),
      Function.Bijective (counitMap G H) := by
    intro G H
    have hTH := (isSheaf_iff_isSheaf_of_type (canonicalTopology E) G.obj).1 G.property _ (hrep H)
    constructor
    · intro x1 x2 hx
      refine hTH.isSeparatedFor.ext fun K φ hφ => ?_
      rcases hφ with ⟨Z, h, _, ⟨⟨c, s⟩⟩, rfl⟩
      have hcs : (counitMap G H x1).hom.app (op c) s = (counitMap G H x2).hom.app (op c) s :=
        ConcreteCategory.congr_hom (congrArg (fun ψ : H ⟶ R.obj G => ψ.hom.app (op c)) hx) s
      change G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c ⟶ H)) x1 =
        G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c ⟶ H)) x2 at hcs
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hcs]
    · intro α
      let TH := Sieve.ofArrows (fun p : Σ c : C, H.obj.obj (op c) => J.yoneda.obj p.1)
        (fun p => (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H))
      have hmem_of : ∀ {K : E} {φ : K ⟶ H}, TH φ →
          ∃ (p : Σ c : C, H.obj.obj (op c)) (h : K ⟶ J.yoneda.obj p.1),
            h ≫ (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) = φ := by
        intro K φ hφ
        rcases hφ with ⟨Z, h, _, ⟨p⟩, rfl⟩
        exact ⟨p, h, rfl⟩
      let fam : Presieve.FamilyOfElements G.obj TH.arrows := fun {K} φ hφ =>
        let p := (hmem_of hφ).choose
        let h := (hmem_of hφ).choose_spec.choose
        G.obj.map h.op (α.hom.app (op p.1) p.2)
      have hfam_eq : ∀ {K : E} {p : Σ c : C, H.obj.obj (op c)} {h : K ⟶ J.yoneda.obj p.1}
          (hφ : TH (h ≫ ⟨yonedaEquiv.symm p.2⟩)),
          fam (h ≫ ⟨yonedaEquiv.symm p.2⟩) hφ = G.obj.map h.op (α.hom.app (op p.1) p.2) := by
        intro K p h hφ
        dsimp only [fam]
        set p₁ := (hmem_of hφ).choose
        set h₁ := (hmem_of hφ).choose_spec.choose
        have hfac : h ≫ (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) =
            h₁ ≫ (⟨yonedaEquiv.symm p₁.2⟩ : J.yoneda.obj p₁.1 ⟶ H) :=
          (hmem_of hφ).choose_spec.choose_spec.symm
        have hTK := (isSheaf_iff_isSheaf_of_type (canonicalTopology E) G.obj).1 G.property _ (hrep K)
        refine hTK.isSeparatedFor.ext fun L ψ hψ => ?_
        rcases hψ with ⟨Z, g, _, ⟨q⟩, rfl⟩
        let v : q.1 ⟶ p.1 := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K) ≫ h)
        let v₁ : q.1 ⟶ p₁.1 := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K) ≫ h₁)
        have hsec : H.obj.map v.op p.2 = H.obj.map v₁.op p₁.2 := by
          have he : J.yoneda.map v ≫ (⟨yonedaEquiv.symm p.2⟩ : J.yoneda.obj p.1 ⟶ H) =
              J.yoneda.map v₁ ≫ (⟨yonedaEquiv.symm p₁.2⟩ : J.yoneda.obj p₁.1 ⟶ H) := by
            rw [J.yonedaFullyFaithful.map_preimage, J.yonedaFullyFaithful.map_preimage]
            simp [Category.assoc, hfac]
          have hv := congrArg (fun φ : J.yoneda.obj q.1 ⟶ H => yonedaEquiv φ.hom) he
          simpa [yonedaEquiv] using hv
        have hn := (ConcreteCategory.congr_hom (α.hom.naturality v.op) p.2).symm
        have hn₁ := (ConcreteCategory.congr_hom (α.hom.naturality v₁.op) p₁.2).symm
        change G.obj.map (J.yoneda.map v).op (α.hom.app (op p.1) p.2) =
          α.hom.app (op q.1) (H.obj.map v.op p.2) at hn
        change G.obj.map (J.yoneda.map v₁).op (α.hom.app (op p₁.1) p₁.2) =
          α.hom.app (op q.1) (H.obj.map v₁.op p₁.2) at hn₁
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        congr 1
        rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp,
          ← J.yonedaFullyFaithful.map_preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K) ≫ h₁),
          ← J.yonedaFullyFaithful.map_preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K) ≫ h)]
        change G.obj.map (J.yoneda.map v₁).op (α.hom.app (op p₁.1) p₁.2) =
          G.obj.map (J.yoneda.map v).op (α.hom.app (op p.1) p.2)
        rw [hn₁, hn, hsec]
      have hfam_compat : fam.Compatible := by
        intro K1 K2 K0 k1 k2 φ1 φ2 hφ1 hφ2 hcomm
        have hTK0 := (isSheaf_iff_isSheaf_of_type (canonicalTopology E) G.obj).1 G.property _ (hrep K0)
        refine hTK0.isSeparatedFor.ext fun L ψ hψ => ?_
        rcases hψ with ⟨Z, g, _, ⟨q⟩, rfl⟩
        rcases hφ1 with ⟨Z1, h1, _, ⟨p1⟩, rfl⟩
        rcases hφ2 with ⟨Z2, h2, _, ⟨p2⟩, rfl⟩
        have hf1 := hfam_eq (K := K1) (p := p1) (h := h1) (Sieve.downward_closed TH (Sieve.ofArrows_mk _ _ p1) h1)
        have hf2 := hfam_eq (K := K2) (p := p2) (h := h2) (Sieve.downward_closed TH (Sieve.ofArrows_mk _ _ p2) h2)
        rw [hf1, hf2]
        let v1 : q.1 ⟶ p1.1 := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K0) ≫ k1 ≫ h1)
        let v2 : q.1 ⟶ p2.1 := J.yonedaFullyFaithful.preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K0) ≫ k2 ≫ h2)
        have hsec : H.obj.map v1.op p1.2 = H.obj.map v2.op p2.2 := by
          have he : J.yoneda.map v1 ≫ (⟨yonedaEquiv.symm p1.2⟩ : J.yoneda.obj p1.1 ⟶ H) =
              J.yoneda.map v2 ≫ (⟨yonedaEquiv.symm p2.2⟩ : J.yoneda.obj p2.1 ⟶ H) := by
            rw [J.yonedaFullyFaithful.map_preimage, J.yonedaFullyFaithful.map_preimage]
            simp [Category.assoc, hcomm]
          have hv := congrArg (fun φ : J.yoneda.obj q.1 ⟶ H => yonedaEquiv φ.hom) he
          simpa [yonedaEquiv] using hv
        have hn1 := (ConcreteCategory.congr_hom (α.hom.naturality v1.op) p1.2).symm
        have hn2 := (ConcreteCategory.congr_hom (α.hom.naturality v2.op) p2.2).symm
        change G.obj.map (J.yoneda.map v1).op (α.hom.app (op p1.1) p1.2) =
          α.hom.app (op q.1) (H.obj.map v1.op p1.2) at hn1
        change G.obj.map (J.yoneda.map v2).op (α.hom.app (op p2.1) p2.2) =
          α.hom.app (op q.1) (H.obj.map v2.op p2.2) at hn2
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        congr 1
        simp only [← Functor.map_comp_apply, ← op_comp]
        change G.obj.map ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K0) ≫ k1 ≫ h1).op (α.hom.app (op p1.1) p1.2) =
          G.obj.map ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K0) ≫ k2 ≫ h2).op (α.hom.app (op p2.1) p2.2)
        rw [← J.yonedaFullyFaithful.map_preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K0) ≫ k1 ≫ h1),
          ← J.yonedaFullyFaithful.map_preimage ((⟨yonedaEquiv.symm q.2⟩ : J.yoneda.obj q.1 ⟶ K0) ≫ k2 ≫ h2)]
        rw [hn1, hn2, hsec]
      obtain ⟨x, hx_amalg, _⟩ := hTH fam hfam_compat
      refine ⟨x, ?_⟩
      apply Sheaf.hom_ext; apply NatTrans.ext; funext c; ext s
      have hgen : TH (𝟙 (J.yoneda.obj c.unop) ≫ ⟨yonedaEquiv.symm s⟩) :=
        Sieve.downward_closed TH (Sieve.ofArrows_mk _ _ ⟨c.unop, s⟩) _
      have hval := hx_amalg (𝟙 (J.yoneda.obj c.unop) ≫ ⟨yonedaEquiv.symm s⟩) hgen
      have he := hfam_eq (p := ⟨c.unop, s⟩) (h := 𝟙 (J.yoneda.obj c.unop)) hgen
      simpa [counitMap, he] using hval
  let unitIso : 𝟭 E ≅ Y ⋙ R :=
    NatIso.ofComponents
      (fun F =>
        let ni : F.obj ≅ (Y.obj F |> R.obj).obj :=
          NatIso.ofComponents
            (fun c => Equiv.toIso
              { toFun := fun s => (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ F)
                invFun := fun φ => yonedaEquiv φ.hom
                left_inv := fun s => yonedaEquiv.apply_symm_apply s
                right_inv := fun φ => Sheaf.hom_ext (yonedaEquiv.symm_apply_apply φ.hom) })
            (fun {c d} u => by
              ext s
              change (⟨yonedaEquiv.symm (F.obj.map u s)⟩ : J.yoneda.obj d.unop ⟶ F) =
                J.yoneda.map u.unop ≫ (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ F)
              apply Sheaf.hom_ext; apply yonedaEquiv.injective; simp [yonedaEquiv])
        { hom := ⟨ni.hom⟩, inv := ⟨ni.inv⟩,
          hom_inv_id := Sheaf.hom_ext ni.hom_inv_id,
          inv_hom_id := Sheaf.hom_ext ni.inv_hom_id })
      (fun {F₁ F₂} f => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext c; ext s
        change (⟨yonedaEquiv.symm (f.hom.app c s)⟩ : J.yoneda.obj c.unop ⟶ F₂) =
          (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ F₁) ≫ f
        apply Sheaf.hom_ext; apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact congrArg (f.hom.app c) (yonedaEquiv.apply_symm_apply s).symm)
  let counitIso : R ⋙ Y ≅ 𝟭 (Sheaf (canonicalTopology E) (Type _)) :=
    NatIso.ofComponents
      (fun G =>
        let ni : ((R ⋙ Y).obj G).obj ≅ G.obj :=
          NatIso.ofComponents
            (fun H => (Equiv.toIso (Equiv.ofBijective (counitMap G H.unop) (hcounit_bij G H.unop))).symm)
            (fun {H₁ H₂} f => by
              ext α
              apply (hcounit_bij G H₂.unop).1
              have h1 := (Equiv.ofBijective (counitMap G H₂.unop) (hcounit_bij G H₂.unop)).apply_symm_apply
                (f.unop ≫ α)
              have h2 := (Equiv.ofBijective (counitMap G H₁.unop) (hcounit_bij G H₁.unop)).apply_symm_apply α
              have hnat : ∀ x : G.obj.obj (op H₁.unop),
                  counitMap G H₂.unop (G.obj.map f x) = f.unop ≫ counitMap G H₁.unop x := fun x => by
                apply Sheaf.hom_ext; apply NatTrans.ext; funext c; ext s
                change G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H₂.unop)) (G.obj.map f x) =
                  G.obj.map (Quiver.Hom.op (⟨yonedaEquiv.symm (f.unop.hom.app c s)⟩ : J.yoneda.obj c.unop ⟶ H₁.unop)) x
                rw [← Functor.map_comp_apply]
                have hf_eq : f ≫ Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H₂.unop) =
                    Quiver.Hom.op (⟨yonedaEquiv.symm (f.unop.hom.app c s)⟩ : J.yoneda.obj c.unop ⟶ H₁.unop) := by
                  have h' : (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H₂.unop) ≫ f.unop =
                      (⟨yonedaEquiv.symm (f.unop.hom.app c s)⟩ : J.yoneda.obj c.unop ⟶ H₁.unop) := by
                    apply Sheaf.hom_ext; apply yonedaEquiv.injective
                    rw [Equiv.apply_symm_apply]
                    exact congrArg (f.unop.hom.app c) (yonedaEquiv.apply_symm_apply s)
                  exact congrArg Quiver.Hom.op h'
                rw [hf_eq]
              exact h1.trans ((congrArg (f.unop ≫ ·) h2.symm).trans (hnat _).symm))
        { hom := ⟨ni.hom⟩, inv := ⟨ni.inv⟩,
          hom_inv_id := Sheaf.hom_ext ni.hom_inv_id,
          inv_hom_id := Sheaf.hom_ext ni.inv_hom_id })
      (fun {G₁ G₂} η => by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext H; ext α
        apply (hcounit_bij G₂ H.unop).1
        have h1 := (Equiv.ofBijective (counitMap G₂ H.unop) (hcounit_bij G₂ H.unop)).apply_symm_apply
          (α ≫ R.map η)
        have h2 := (Equiv.ofBijective (counitMap G₁ H.unop) (hcounit_bij G₁ H.unop)).apply_symm_apply α
        have hnat : ∀ x : G₁.obj.obj (op H.unop),
            counitMap G₂ H.unop (η.hom.app H x) = counitMap G₁ H.unop x ≫ R.map η := fun x => by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext c; ext s
          exact (ConcreteCategory.congr_hom (η.hom.naturality (Quiver.Hom.op (⟨yonedaEquiv.symm s⟩ : J.yoneda.obj c.unop ⟶ H.unop))) x).symm
        exact h1.trans ((congrArg (· ≫ R.map η) h2.symm).trans (hnat _).symm))
  let eqv : E ≌ Sheaf (canonicalTopology E) (Type _) :=
    CategoryTheory.Equivalence.mk Y R unitIso counitIso
  exact ⟨eqv.isEquivalence_functor, hpush, hrep⟩
