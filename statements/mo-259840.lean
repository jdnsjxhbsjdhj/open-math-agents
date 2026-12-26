import Mathlib

/-!
# Extension by Zero `j_!` for Open Embeddings and Commutation with Verdier Duality

Source: https://mathoverflow.net/q/259840
The claim combines the question (exactness of `j_!` for an open embedding `j : U ↪ X`, edited
into the question body) and the self-answer (score 2) establishing the sheaf-theoretic chain
`j_!(D_U F) ≃ j_!(D_U j^{-1} G) ≃ j_!(j^{-1} D_M G) ≃ (D_M G)_U` for `G = j_! F`, plus
preservation of any sheaf property closed under `D_M` and `(-)_U`.

Conventions mapped to Mathlib:
- `AbShPre X := (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}` models presheaves of abelian
  groups on a topological space `X : Type u`; `IsSheaf F` is the explicit Čech gluing condition.
- `opensPre U W` is `j^{-1}(W)` and `opensImg U V` is `j(V)` for an open `U : Opens X`.
- `extByZero U F` is the sheaf `j_! F` whose sections over `W` are sections of `F` over
  `U ∩ W` that vanish on an open neighborhood in `W` of every point of `W \ U`.
- `resU U G` is the restriction `j^{-1} G`, and `subZero U G` is `G_U`, the subsheaf of sections
  of `G` vanishing locally near every point of `W \ U`.
- We prove: (1) `j_!` preserves sheaves; (2) the adjunction `Hom(j_! F, G) ≃ Hom(F, j^{-1} G)`
  for any sheaf `G`; (3) `j^{-1} (j_! F) ≅ F`; (4) `j_! (j^{-1} G) ≅ G_U` for any sheaf `G`;
  (5) `j_!` preserves short exact sequences of sheaves (sectionwise injectivity, middle
  exactness, and local surjectivity); and (6) the answer's isomorphism chain
  `j_!(D_U F) ≅ (D_M (j_! F))_U` and preservation of any isomorphism-invariant class `P` closed
  under `D_M` and `(-)_U`.

What is not stated: the real-analytic manifold structure, subanalytic subsets, the derived
category `D^b_{ℝc}(k_M)`, and the concrete construction of Verdier duality `D_U, D_M` (which are
taken abstractly as functors commuting with `j^{-1}` and preserving sheaves).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_259840

open CategoryTheory TopologicalSpace

/-- Presheaves of abelian groups on a topological space `X`. -/
abbrev AbShPre (X : Type u) [TopologicalSpace X] :=
  (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}

/-- Explicit sheaf gluing condition for a presheaf of abelian groups. -/
def IsSheaf {X : Type u} [TopologicalSpace X] (F : AbShPre X) : Prop :=
  ∀ (W : Opens X) (ι : Type u) (V : ι → Opens X) (hle : ∀ i, V i ≤ W),
    (∀ x ∈ W, ∃ i, x ∈ V i) →
    ∀ (s : ∀ i, F.obj (Opposite.op (V i))),
      (∀ i j,
        F.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (s i) =
        F.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (s j)) →
      ∃! t : F.obj (Opposite.op W),
        ∀ i, F.map (homOfLE (hle i)).op t = s i

/-- Preimage of an open set `W ⊆ X` in the open subspace `U`. -/
def opensPre {X : Type u} [TopologicalSpace X] (U W : Opens X) : Opens U :=
  ⟨Subtype.val ⁻¹' (W : Set X), W.isOpen.preimage continuous_subtype_val⟩

/-- Monotonicity of `opensPre`. -/
def opensPreMono {X : Type u} [TopologicalSpace X] {U V W : Opens X} (h : V ≤ W) :
    opensPre U V ≤ opensPre U W :=
  fun _ hx => h hx

/-- Image of an open set `V ⊆ U` in `X`. -/
def opensImg {X : Type u} [TopologicalSpace X] (U : Opens X) (V : Opens U) : Opens X :=
  ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩

/-- Sections of `F` on `U ∩ W` vanishing on an open neighborhood of each point in `W \ U`. -/
def extByZeroSub {X : Type u} [TopologicalSpace X] (U : Opens X) (F : AbShPre U)
    (W : Opens X) : AddSubgroup (F.obj (Opposite.op (opensPre U W))) where
  carrier := { s | ∀ x ∈ W, x ∉ U → ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W,
    F.map (homOfLE (opensPreMono h)).op s = 0 }
  zero_mem' x hx _ := ⟨W, hx, le_rfl, map_zero _⟩
  add_mem' {a b} ha hb x hx hxU := by
    obtain ⟨O₁, h1x, h1le, h1z⟩ := ha x hx hxU
    obtain ⟨O₂, h2x, h2le, h2z⟩ := hb x hx hxU
    refine ⟨O₁ ⊓ O₂, ⟨h1x, h2x⟩, inf_le_left.trans h1le, ?_⟩
    rw [map_add]
    have z1 : F.map (homOfLE (opensPreMono (U := U) (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W))).op a = 0 := by
      have hEq : (homOfLE (opensPreMono (U := U) (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W))).op =
          (homOfLE (opensPreMono (U := U) h1le)).op ≫
          (homOfLE (opensPreMono (U := U) (inf_le_left : O₁ ⊓ O₂ ≤ O₁))).op := rfl
      rw [hEq, Functor.map_comp_apply, h1z, map_zero]
    have z2 : F.map (homOfLE (opensPreMono (U := U) (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W))).op b = 0 := by
      have hEq : (homOfLE (opensPreMono (U := U) (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W))).op =
          (homOfLE (opensPreMono (U := U) h2le)).op ≫
          (homOfLE (opensPreMono (U := U) (inf_le_right : O₁ ⊓ O₂ ≤ O₂))).op := rfl
      rw [hEq, Functor.map_comp_apply, h2z, map_zero]
    rw [z1, z2, add_zero]
  neg_mem' {a} ha x hx hxU := by
    obtain ⟨O, hxO, hle, hz⟩ := ha x hx hxU
    exact ⟨O, hxO, hle, by rw [map_neg, hz, neg_zero]⟩

/-- Extension by zero `j_! F` along the open embedding `j : U ↪ X`. -/
def extByZero {X : Type u} [TopologicalSpace X] (U : Opens X) (F : AbShPre U) : AbShPre X where
  obj W := AddCommGrpCat.of (extByZeroSub U F W.unop)
  map {W₁ W₂} h := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨F.map (homOfLE (opensPreMono (leOfHom h.unop))).op s.1,
      fun x hxW₂ hxU => by
        obtain ⟨O, hxO, hOW₁, hz⟩ := s.2 x (leOfHom h.unop hxW₂) hxU
        refine ⟨O ⊓ W₂.unop, ⟨hxO, hxW₂⟩, inf_le_right, ?_⟩
        rw [← Functor.map_comp_apply]
        have hEq : (homOfLE (opensPreMono (U := U) (leOfHom h.unop))).op ≫
            (homOfLE (opensPreMono (U := U) (inf_le_right : O ⊓ W₂.unop ≤ W₂.unop))).op =
            (homOfLE (opensPreMono (U := U) hOW₁)).op ≫
            (homOfLE (opensPreMono (U := U) (inf_le_left : O ⊓ W₂.unop ≤ O))).op := rfl
        rw [hEq, Functor.map_comp_apply, hz, map_zero]⟩)
    (fun a b => Subtype.ext (map_add _ a.1 b.1))
  map_id W := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1) (F.map_id (Opposite.op (opensPre U W.unop)))
  map_comp {W₁ W₂ W₃} f g := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1) (F.map_comp
      (homOfLE (opensPreMono (U := U) (leOfHom f.unop))).op
      (homOfLE (opensPreMono (U := U) (leOfHom g.unop))).op)

/-- Action of `j_!` on morphisms of presheaves. -/
def extByZeroMap {X : Type u} [TopologicalSpace X] (U : Opens X)
    {F₁ F₂ : AbShPre U} (α : F₁ ⟶ F₂) : extByZero U F₁ ⟶ extByZero U F₂ where
  app W := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨α.app (Opposite.op (opensPre U W.unop)) s.1,
      fun x hxW hxU => by
        obtain ⟨O, hxO, hOW, hz⟩ := s.2 x hxW hxU
        refine ⟨O, hxO, hOW, ?_⟩
        have hn := congrArg (fun φ => φ s.1)
          (α.naturality (homOfLE (opensPreMono hOW)).op)
        refine hn.symm.trans ?_
        change α.app _ (F₁.map (homOfLE (opensPreMono hOW)).op s.1) = 0
        rw [hz, map_zero]⟩)
    (fun a b => Subtype.ext (map_add _ a.1 b.1))
  naturality {W₁ W₂} h := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1)
      (α.naturality (homOfLE (opensPreMono (U := U) (leOfHom h.unop))).op)

/-- Restriction `j^{-1} G` along the open embedding `j : U ↪ X`. -/
def resU {X : Type u} [TopologicalSpace X] (U : Opens X) (G : AbShPre X) : AbShPre U where
  obj V := G.obj (Opposite.op (opensImg U V.unop))
  map {V₁ V₂} h := G.map (homOfLE (fun _ ⟨z, hz, heq⟩ => ⟨z, leOfHom h.unop hz, heq⟩ :
    opensImg U V₂.unop ≤ opensImg U V₁.unop)).op
  map_id V := G.map_id (Opposite.op (opensImg U V.unop))
  map_comp {V₁ V₂ V₃} f g := G.map_comp
    (homOfLE (fun _ ⟨z, hz, heq⟩ => ⟨z, leOfHom f.unop hz, heq⟩ :
      opensImg U V₂.unop ≤ opensImg U V₁.unop)).op
    (homOfLE (fun _ ⟨z, hz, heq⟩ => ⟨z, leOfHom g.unop hz, heq⟩ :
      opensImg U V₃.unop ≤ opensImg U V₂.unop)).op

/-- Sections of `G` on `W` vanishing locally near every point of `W \ U`. -/
def subZeroSub {X : Type u} [TopologicalSpace X] (U : Opens X) (G : AbShPre X)
    (W : Opens X) : AddSubgroup (G.obj (Opposite.op W)) where
  carrier := { s | ∀ x ∈ W, x ∉ U → ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W,
    G.map (homOfLE h).op s = 0 }
  zero_mem' x hx _ := ⟨W, hx, le_rfl, map_zero _⟩
  add_mem' {a b} ha hb x hx hxU := by
    obtain ⟨O₁, h1x, h1le, h1z⟩ := ha x hx hxU
    obtain ⟨O₂, h2x, h2le, h2z⟩ := hb x hx hxU
    refine ⟨O₁ ⊓ O₂, ⟨h1x, h2x⟩, inf_le_left.trans h1le, ?_⟩
    rw [map_add]
    have z1 : G.map (homOfLE (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W)).op a = 0 := by
      have hEq : (homOfLE (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W)).op =
          (homOfLE h1le).op ≫ (homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)).op := rfl
      rw [hEq, Functor.map_comp_apply, h1z, map_zero]
    have z2 : G.map (homOfLE (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W)).op b = 0 := by
      have hEq : (homOfLE (inf_le_left.trans h1le : O₁ ⊓ O₂ ≤ W)).op =
          (homOfLE h2le).op ≫ (homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)).op := rfl
      rw [hEq, Functor.map_comp_apply, h2z, map_zero]
    rw [z1, z2, add_zero]
  neg_mem' {a} ha x hx hxU := by
    obtain ⟨O, hxO, hle, hz⟩ := ha x hx hxU
    exact ⟨O, hxO, hle, by rw [map_neg, hz, neg_zero]⟩

/-- The subsheaf `G_U` of sections of `G` supported in `U` (vanishing locally outside `U`). -/
def subZero {X : Type u} [TopologicalSpace X] (U : Opens X) (G : AbShPre X) : AbShPre X where
  obj W := AddCommGrpCat.of (subZeroSub U G W.unop)
  map {W₁ W₂} h := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨G.map (homOfLE (leOfHom h.unop)).op s.1,
      fun x hxW₂ hxU => by
        obtain ⟨O, hxO, hOW₁, hz⟩ := s.2 x (leOfHom h.unop hxW₂) hxU
        refine ⟨O ⊓ W₂.unop, ⟨hxO, hxW₂⟩, inf_le_right, ?_⟩
        rw [← Functor.map_comp_apply]
        have hEq : (homOfLE (leOfHom h.unop)).op ≫
            (homOfLE (inf_le_right : O ⊓ W₂.unop ≤ W₂.unop)).op =
            (homOfLE hOW₁).op ≫ (homOfLE (inf_le_left : O ⊓ W₂.unop ≤ O)).op := rfl
        rw [hEq, Functor.map_comp_apply, hz, map_zero]⟩)
    (fun a b => Subtype.ext (map_add _ a.1 b.1))
  map_id W := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1) (G.map_id W)
  map_comp f g := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun φ => φ s.1) (G.map_comp f g)

/-- Local surjectivity (epimorphism condition for sheaves of abelian groups). -/
def IsLocallySurj {X : Type u} [TopologicalSpace X] {F G : AbShPre X} (β : F ⟶ G) : Prop :=
  ∀ (W : Opens X) (s : G.obj (Opposite.op W)) (x : X), x ∈ W →
    ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W, ∃ t : F.obj (Opposite.op O),
      β.app (Opposite.op O) t = G.map (homOfLE h).op s

/-- For an open embedding `j : U ↪ X`: `j_!` preserves sheaves, is left adjoint to `j^{-1}`,
satisfies `j^{-1} j_! ≅ id` and `j_! j^{-1} ≅ (-)_U`, is exact on short exact sequences of
sheaves, and satisfies the duality-commutation chain `j_!(D_U F) ≅ (D_M (j_! F))_U`. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] (U : Opens X), (∀ (F : AbShPre U), IsSheaf F → IsSheaf (extByZero U F)) ∧ (∀ (F : AbShPre U) (G : AbShPre X), IsSheaf G → Nonempty ((extByZero U F ⟶ G) ≃ (F ⟶ resU U G))) ∧ (∀ (F : AbShPre U), Nonempty (resU U (extByZero U F) ≅ F)) ∧ (∀ (G : AbShPre X), IsSheaf G → Nonempty (extByZero U (resU U G) ≅ subZero U G)) ∧ (∀ (F₁ F₂ F₃ : AbShPre U) (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃), IsSheaf F₁ → IsSheaf F₂ → (∀ V s, α.app V s = 0 → s = 0) → (∀ V s, β.app V s = 0 → ∀ x ∈ V.unop, ∃ O : Opens U, x ∈ O ∧ ∃ h : O ≤ V.unop, ∃ t : F₁.obj (Opposite.op O), α.app (Opposite.op O) t = F₂.map (homOfLE h).op s) → (∀ V t, β.app V (α.app V t) = 0) → IsLocallySurj β → (∀ W s, (extByZeroMap U α).app W s = 0 → s = 0) ∧ (∀ W t, (extByZeroMap U β).app W ((extByZeroMap U α).app W t) = 0) ∧ (∀ W s, (extByZeroMap U β).app W s = 0 → ∃ t, (extByZeroMap U α).app W t = s) ∧ IsLocallySurj (extByZeroMap U β)) ∧ (∀ (DU : AbShPre U ⥤ AbShPre U) (DM : AbShPre X ⥤ AbShPre X), (∀ G, IsSheaf G → IsSheaf (DM.obj G)) → (∀ G, IsSheaf G → Nonempty (DU.obj (resU U G) ≅ resU U (DM.obj G))) → ∀ (F : AbShPre U), IsSheaf F → Nonempty (extByZero U (DU.obj F) ≅ subZero U (DM.obj (extByZero U F))) ∧ ∀ (P : AbShPre X → Prop), (∀ G₁ G₂, Nonempty (G₁ ≅ G₂) → P G₁ → P G₂) → (∀ G, P G → P (DM.obj G)) → (∀ G, P G → P (subZero U G)) → P (extByZero U F) → P (extByZero U (DU.obj F))) := by sorry

end OMA.S_mo_259840
