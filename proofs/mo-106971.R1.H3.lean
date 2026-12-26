import OMAReductions.R_mo_106971_R1
import Mathlib.Analysis.Normed.Module.FiniteDimension

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H3

open OMA.S_mo_106971 OMA.R_mo_106971_R1 Set
open scoped Classical

noncomputable section

local instance : TopologicalSpace TOP := S_mo_106971.instTopologicalSpaceTOP

variable {m k l : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (fam : Family k) (t : Delta m) (c : Cells)

def restrictFamily : Family m :=
  ⟨fun s => fam (stdSimplex.map φ s), fam.2.comp (stdSimplex.continuous_map φ)⟩

/-- The simplex identifications before imposing the coset relation. -/
def SimplexRelation (a b : Cells) : Prop :=
  ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
    a = ⟨m, restrictFamily f u, t⟩ ∧ b = ⟨k, u, stdSimplex.map f t⟩

theorem SimplexRelation.simplex :
    SimplexRelation ⟨m, restrictFamily φ fam, t⟩ ⟨k, fam, stdSimplex.map φ t⟩ :=
  ⟨_, _, _, _, _, rfl, rfl⟩

abbrev TopRealization := Quot SimplexRelation

def PLFamily : Prop := LocallyPL (fun s v => fam s v) ∧ LocallyPL (fun s v => (fam s).symm v)

abbrev PLCells := Σ k : ℕ, Σ _ : {fam : Family k // PLFamily fam}, Delta k

def forgetPL (c : PLCells) : Cells := ⟨c.1, c.2.1.1, c.2.2⟩

def PLSimplexRelation (c d : PLCells) : Prop := SimplexRelation (forgetPL c) (forgetPL d)

abbrev PLRealization := Quot PLSimplexRelation

def includePL : C(PLRealization, TopRealization) :=
  ⟨Quot.map forgetPL fun _ _ => id, continuous_quot_map _ <| continuous_sigma fun k =>
    continuous_sigma fun u => show Continuous fun t : Delta k => (⟨k, u.1, t⟩ : Cells) from
      continuous_sigmaMk.comp (continuous_sigmaMk (i := u.1))⟩

def project : C(TopRealization, Realization) :=
  ⟨Quot.map id (by rintro _ _ ⟨_, _, f, u, t, rfl, rfl⟩; exact .simplex f u t),
    continuous_quot_map _ continuous_id⟩

def identityFamily : Family k := .const _ (.refl _)

theorem identityPL : PLFamily (@identityFamily k) := by
  refine ⟨?_, ?_⟩ <;> exact fun _ _ => ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => .snd,
    fun _ => ⟨0, Fin.elim0, by simp⟩, fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => rfl⟩

abbrev quotientBase : Realization := Quot.mk _ ⟨0, identityFamily, stdSimplex.vertex 0⟩

abbrev Fiber := {x : TopRealization // project x = quotientBase}

theorem pl_projects_to_base : ∀ x, project (includePL x) = quotientBase :=
  Quot.ind fun ⟨_, ⟨fam, h⟩, t⟩ => (Quot.sound (Gluing.coset fam identityFamily t h.2 h.1)).trans <|
    (Quot.sound (Gluing.simplex (.const _ (0 : Fin 1)) identityFamily t)).trans <|
      congrArg (fun s => Quot.mk Gluing ⟨0, identityFamily, s⟩) (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

def includeFiber : C(PLRealization, Fiber) :=
  ⟨fun x => ⟨includePL x, pl_projects_to_base x⟩, includePL.2.subtype_mk _⟩

theorem polyhedron_closed {P : Set (Ambient k)} : Polyhedron P → IsClosed P
  | ⟨_, f, h⟩ => h ▸
    isClosed_le (continuous_pi fun i => (f i).continuous_of_finiteDimensional) continuous_const

theorem polyhedron_preimage {P : Set (Ambient k)} (g : Ambient m →ᵃ[ℝ] Ambient k) :
    Polyhedron P → Polyhedron (g ⁻¹' P)
  | ⟨d, f, h⟩ => h ▸ ⟨d, fun i => (f i).comp g, rfl⟩

theorem polyhedron_inter {P Q : Set (Ambient k)} :
    Polyhedron P → Polyhedron Q → Polyhedron (P ∩ Q)
  | ⟨_, f, hf⟩, ⟨_, g, hg⟩ => ⟨_, Fin.append f g, by ext; simp [hf, hg, Fin.forall_fin_add]⟩

theorem restrictFamily_comp (ψ : Fin (k + 1) →o Fin (l + 1)) (fam : Family l) :
    restrictFamily φ (restrictFamily ψ fam) = restrictFamily (ψ.comp φ) fam :=
  ContinuousMap.ext fun t => congrArg fam (stdSimplex.map_comp_apply φ ψ t)

theorem locallyPL_restrict {f : Delta k → E → E} (hf : LocallyPL f) :
    LocallyPL fun t v => f (stdSimplex.map φ t) v := fun z hz => by
  let A := (FunOnFinite.linearMap ℝ ℝ ⇑φ).toAffineMap.prodMap (AffineMap.id ℝ E)
  obtain ⟨U, hU, hAz, d, P, fP, hP, cover, eq⟩ := hf (A z) (stdSimplex.map φ ⟨z.1, hz⟩).2
  exact ⟨A ⁻¹' U, hU.preimage A.continuous_of_finiteDimensional, hAz, d, (A ⁻¹' P ·),
    fun i => (fP i).comp A, fun i => polyhedron_preimage A (hP i),
    fun w hw => cover (A w) ⟨hw.1, (stdSimplex.map φ ⟨w.1, hw.2⟩).2⟩,
    fun i t => eq i (stdSimplex.map φ t)⟩

theorem plFamily_restrict (h : PLFamily fam) : PLFamily (restrictFamily φ fam) :=
  ⟨locallyPL_restrict φ h.1, locallyPL_restrict φ h.2⟩

theorem plFamily_of_surj_restrict (hφ : Function.Surjective φ)
    (h : PLFamily (restrictFamily φ fam)) : PLFamily fam := by
  choose s hs using hφ
  let sec : Fin (k + 1) →o Fin (m + 1) :=
    ⟨s, StrictMono.monotone fun i j h => φ.monotone.reflect_lt (by rwa [hs, hs])⟩
  have e : ⇑(φ.comp sec) = id := funext hs
  rw [← show restrictFamily (φ.comp sec) fam = fam from ContinuousMap.ext fun t =>
    congrArg fam (by rw [e, stdSimplex.map_id_apply]), ← restrictFamily_comp]
  exact plFamily_restrict sec _ h

theorem locallyPL_compose {f g : Delta k → E → E}
    (hf : LocallyPL f) (hg : LocallyPL g) : LocallyPL fun t v => f t (g t v) := by
  intro z hz
  obtain ⟨U, hU, hzU, m, P, A, hP, coverP, eqP⟩ := hg z hz
  obtain ⟨V, hV, hzV, n, Q, B, hQ, coverQ, eqQ⟩ := hf (z.1, g ⟨z.1, hz⟩ z.2) hz
  let F : Fin m → Ambient k →ᵃ[ℝ] Ambient k := fun i => (AffineMap.fst (k := ℝ)).prod (A i)
  let e := @finProdFinEquiv m n
  refine ⟨U ∩ ⋂ i, ((P i)ᶜ ∪ F i ⁻¹' V), hU.inter <| isOpen_iInter_of_finite fun i =>
    (polyhedron_closed (hP i)).isOpen_compl.union (hV.preimage (F i).continuous_of_finiteDimensional),
    ⟨hzU, mem_iInter.2 fun i => (em _).symm.imp_right fun hi =>
      show (z.1, A i z) ∈ V from eqP i ⟨z.1, hz⟩ z.2 ⟨hzU, hi⟩ ▸ hzV⟩,
    m * n, fun l => P (e.symm l).1 ∩ F (e.symm l).1 ⁻¹' Q (e.symm l).2,
    fun l => (B (e.symm l).2).comp (F (e.symm l).1),
    fun l => polyhedron_inter (hP _) (polyhedron_preimage _ (hQ _)), ?_, ?_⟩
  · rintro w ⟨⟨hw, hW⟩, hwD⟩
    obtain ⟨i, hi⟩ := coverP w ⟨hw, hwD⟩
    obtain ⟨j, hj⟩ := coverQ (F i w) ⟨(mem_iInter.1 hW i).resolve_left (· hi), hwD⟩
    exact ⟨e (i, j), by simpa using And.intro hi hj⟩
  · rintro l t v ⟨⟨hU', hW⟩, hP', hQ'⟩
    exact (congrArg (f t) (eqP _ t v ⟨hU', hP'⟩)).trans
      (eqQ _ t _ ⟨(mem_iInter.1 hW _).resolve_left (· hP'), hQ'⟩)

theorem plFamily_of_coset {a b : Family k} (h : LocallyPL fun s v => (a s).symm (b s v))
    (h' : LocallyPL fun s v => (b s).symm (a s v)) (ha : PLFamily a) : PLFamily b :=
  ⟨by simpa using locallyPL_compose ha.1 h, by simpa using locallyPL_compose h' ha.2⟩

abbrev Face (k : ℕ) := {s : Finset (Fin (k + 1)) // s.Nonempty}

def Face.dim (f : Face k) : ℕ := f.val.card - 1

theorem Face.card_eq (f : Face k) : f.val.card = f.dim + 1 :=
  (Nat.sub_add_cancel f.2.card_pos).symm

def Face.embed (f : Face k) : Fin (f.dim + 1) ↪o Fin (k + 1) :=
  f.val.orderEmbOfFin f.card_eq

def Face.op (f : Face k) : Fin (f.dim + 1) →o Fin (k + 1) :=
  ⟨f.embed, f.embed.monotone⟩

theorem Face.embed_mem (f : Face k) (i : Fin (f.dim + 1)) :
    f.op i ∈ f.val := Finset.orderEmbOfFin_mem f.val f.card_eq i

theorem Face.range_op (f : Face k) : range f.op = f.val :=
  Finset.range_orderEmbOfFin f.val f.card_eq

def supportFace : Face m :=
  ⟨Finset.univ.filter (0 < t ·), Finset.filter_nonempty_iff.2 (Finset.exists_lt_of_sum_lt (by simp))⟩

theorem mem_supportFace (i : Fin (m + 1)) : i ∈ (supportFace t).val ↔ 0 < t i := by
  simp [supportFace]

def supportPoint : Delta (supportFace t).dim := by
  let f := supportFace t
  refine ⟨fun i => t (f.op i), (fun i => t.2.1 _), ?_⟩
  have eq : Finset.univ.map f.embed.toEmbedding = f.val :=
    Finset.map_orderEmbOfFin_univ _ _
  change Finset.sum Finset.univ (fun i => t (f.embed i)) = 1
  have sumEq : ∑ i, t (f.embed i) = ∑ i ∈ f.val, t i := by
    rw [← eq, Finset.sum_map]
    rfl
  rw [sumEq, ← t.2.2]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    le_antisymm (le_of_not_gt ((mem_supportFace t i).not.mp hi)) (t.2.1 i)

theorem map_apply_injective (hφ : Function.Injective φ) (i : Fin (m + 1)) :
    stdSimplex.map φ t (φ i) = t i := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single i (fun j hmem hne => ?_) (by simp)
  exact False.elim (hne (hφ (Finset.mem_filter.mp hmem).2))

theorem map_supportPoint : stdSimplex.map (supportFace t).op (supportPoint t) = t := by
  apply Subtype.ext
  funext i
  let f := supportFace t
  by_cases hi : i ∈ f.val
  · obtain ⟨j, rfl⟩ : i ∈ range f.op := f.range_op.symm ▸ hi
    exact map_apply_injective f.op (supportPoint t) f.embed.injective j
  · have hz : t i = 0 := le_antisymm (le_of_not_gt ((mem_supportFace t i).not.mp hi)) (t.2.1 i)
    have hn : ∀ j, f.op j ≠ i := fun j hj => hi (hj ▸ f.embed_mem j)
    change stdSimplex.map f.op (supportPoint t) i = t i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hz]
    exact Finset.sum_eq_zero (fun j hj => False.elim (hn j (Finset.mem_filter.mp hj).2))

theorem support_map_iff (j : Fin (k + 1)) :
    0 < stdSimplex.map φ t j ↔ ∃ i, 0 < t i ∧ φ i = j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_pos_iff_of_nonneg fun i _ => stdSimplex.zero_le t i]
  simp [and_comm]

def faceMap :
    Fin ((supportFace t).dim + 1) →o Fin ((supportFace (stdSimplex.map φ t)).dim + 1) :=
  let a := (supportFace t).val.orderIsoOfFin (supportFace t).card_eq
  let b := (supportFace (stdSimplex.map φ t)).val.orderIsoOfFin (supportFace _).card_eq
  ⟨fun i => b.symm ⟨φ (a i), (mem_supportFace _ _).2 ((support_map_iff φ t _).2
      ⟨a i, (mem_supportFace t _).1 (a i).2, rfl⟩)⟩,
    fun _ _ hij => b.symm.monotone (φ.monotone (a.monotone hij))⟩

theorem faceMap_comp :
    (supportFace (stdSimplex.map φ t)).op.comp (faceMap φ t) = φ.comp (supportFace t).op := by
  apply OrderHom.ext
  funext i
  change (((supportFace (stdSimplex.map φ t)).val.orderIsoOfFin
    (supportFace (stdSimplex.map φ t)).card_eq) _) = (φ ((supportFace t).op i))
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

theorem faceMap_surj : Function.Surjective (faceMap φ t) := by
  intro j
  let f := supportFace t
  let g := supportFace (stdSimplex.map φ t)
  obtain ⟨i, hi, he⟩ := (support_map_iff φ t (g.op j)).1
    ((mem_supportFace _ _).1 (g.embed_mem j))
  obtain ⟨l, hl⟩ : i ∈ range f.op := f.range_op.symm ▸ (mem_supportFace t i).2 hi
  refine ⟨l, g.embed.injective ?_⟩
  have h := congrFun (congrArg DFunLike.coe (faceMap_comp φ t)) l
  change g.op (faceMap φ t l) = φ (f.op l) at h
  exact h.trans ((congrArg φ hl).trans he)

theorem map_supportPoint_faceMap :
    stdSimplex.map (faceMap φ t) (supportPoint t) = supportPoint (stdSimplex.map φ t) := by
  let g := supportFace (stdSimplex.map φ t)
  apply Subtype.ext
  funext j
  have h1 := map_apply_injective g.op
    (stdSimplex.map (faceMap φ t) (supportPoint t)) g.embed.injective j
  have h2 := map_apply_injective g.op (supportPoint (stdSimplex.map φ t)) g.embed.injective j
  change stdSimplex.map (faceMap φ t) (supportPoint t) j =
    supportPoint (stdSimplex.map φ t) j
  apply h1.symm.trans
  apply Eq.trans _ h2
  rw [stdSimplex.map_comp_apply (faceMap φ t) g.op, map_supportPoint]
  have hf : g.op ∘ faceMap φ t = φ ∘ (supportFace t).op :=
    congrArg DFunLike.coe (faceMap_comp φ t)
  rw [hf, ← stdSimplex.map_comp_apply, map_supportPoint]

def normalize : Cells :=
  ⟨(supportFace c.2.2).dim, restrictFamily (supportFace c.2.2).op c.2.1, supportPoint c.2.2⟩

theorem normalize_rel : SimplexRelation (normalize c) c := by
  have h := SimplexRelation.simplex (supportFace c.2.2).op c.2.1 (supportPoint c.2.2)
  rw [map_supportPoint] at h
  exact h

theorem normalize_simplex :
    SimplexRelation (normalize ⟨m, restrictFamily φ fam, t⟩)
      (normalize ⟨k, fam, stdSimplex.map φ t⟩) := by
  have h := SimplexRelation.simplex (faceMap φ t)
    (restrictFamily (supportFace (stdSimplex.map φ t)).op fam) (supportPoint t)
  rw [restrictFamily_comp, faceMap_comp, ← restrictFamily_comp, map_supportPoint_faceMap] at h
  exact h

def PLAtPoint : Prop := PLFamily (normalize c).2.1

theorem plAt_simplex :
    PLAtPoint ⟨m, restrictFamily φ fam, t⟩ ↔ PLAtPoint ⟨k, fam, stdSimplex.map φ t⟩ := by
  change PLFamily (restrictFamily (supportFace t).op (restrictFamily φ fam)) ↔
    PLFamily (restrictFamily (supportFace (stdSimplex.map φ t)).op fam)
  rw [restrictFamily_comp, ← faceMap_comp, ← restrictFamily_comp]
  exact ⟨plFamily_of_surj_restrict _ _ (faceMap_surj φ t), plFamily_restrict _ _⟩

theorem plAt_gluing {a b : Cells} : Gluing a b → (PLAtPoint a ↔ PLAtPoint b)
  | .coset _ _ t h h' =>
    ⟨plFamily_of_coset (locallyPL_restrict (supportFace t).op h)
      (locallyPL_restrict (supportFace t).op h'),
     plFamily_of_coset (locallyPL_restrict (supportFace t).op h')
      (locallyPL_restrict (supportFace t).op h)⟩
  | .simplex φ fam t => plAt_simplex φ fam t

def quotientPLAt : Realization → Prop :=
  Quot.lift PLAtPoint fun _ _ h => propext (plAt_gluing h)

def normalizeInPL (hp : PLAtPoint c) : PLRealization :=
  Quot.mk _ ⟨_, ⟨(normalize c).2.1, hp⟩, (normalize c).2.2⟩

def plChoice : Option PLRealization :=
  if hp : PLAtPoint c then some (normalizeInPL c hp) else none

theorem plChoice_eq {a b : Cells} (h : SimplexRelation a b) : plChoice a = plChoice b := by
  obtain ⟨_, _, φ, fam, t, rfl, rfl⟩ := h
  exact dite_congr (propext (plAt_simplex φ fam t))
    (fun _ => congrArg some (Quot.sound (normalize_simplex φ fam t))) fun _ => rfl

def normalizePL : TopRealization → Option PLRealization :=
  Quot.lift plChoice fun _ _ => plChoice_eq

theorem normalizePL_include : ∀ x, normalizePL (includePL x) = some x :=
  Quot.ind fun ⟨k, ⟨fam, hf⟩, t⟩ =>
    (dif_pos (plFamily_restrict _ _ hf : PLAtPoint ⟨k, fam, t⟩)).trans
      (congrArg some (Quot.sound (normalize_rel ⟨k, fam, t⟩)))

theorem injective_includePL : Function.Injective includePL := fun x y h => by
  simpa [normalizePL_include] using congrArg normalizePL h

theorem plAt_fiber (h : project (Quot.mk _ c) = quotientBase) : PLAtPoint c :=
  show quotientPLAt (project (Quot.mk _ c)) from h ▸ plFamily_restrict _ _ identityPL

theorem include_normalizeInPL (h : PLAtPoint c) :
    includePL (normalizeInPL c h) = Quot.mk _ c := Quot.sound (normalize_rel c)

theorem surjective_includeFiber : Function.Surjective includeFiber := by
  rintro ⟨x, hx⟩
  induction x using Quot.ind
  exact ⟨_, Subtype.ext (include_normalizeInPL _ (plAt_fiber _ hx))⟩

def faceClosedSet (C : Set PLRealization) (f : Face k) : Set (Delta k) :=
  if hf : PLFamily (restrictFamily f.op fam) then
    stdSimplex.map f.op '' ((fun t => Quot.mk PLSimplexRelation ⟨f.dim, ⟨_, hf⟩, t⟩) ⁻¹' C)
  else ∅

theorem eq_faceClosedSet (C : Set PLRealization) :
    (fun t => Quot.mk SimplexRelation ⟨k, fam, t⟩) ⁻¹' (includePL '' C) =
      ⋃ f, faceClosedSet fam C f := by
  ext t
  constructor
  · rintro ⟨x, hx, ex⟩
    have ha : PLFamily (restrictFamily (supportFace t).op fam) := plAt_fiber ⟨k, fam, t⟩
      ((congrArg project ex.symm).trans (pl_projects_to_base x))
    refine mem_iUnion.2 ⟨supportFace t, ?_⟩
    rw [faceClosedSet, dif_pos ha]
    refine ⟨supportPoint t, ?_, map_supportPoint t⟩
    change normalizeInPL ⟨k, fam, t⟩ ha ∈ C
    rwa [injective_includePL ((include_normalizeInPL ⟨k, fam, t⟩ ha).trans ex.symm)]
  · intro h
    obtain ⟨f, hf⟩ := mem_iUnion.1 h
    by_cases hpl : PLFamily (restrictFamily f.op fam)
    · rw [faceClosedSet, dif_pos hpl] at hf
      obtain ⟨s, hs, rfl⟩ := hf
      exact ⟨_, hs, Quot.sound (SimplexRelation.simplex f.op fam s)⟩
    · simp [faceClosedSet, hpl] at hf

theorem faceClosedSet_closed {C : Set PLRealization}
    (hC : IsClosed C) (f : Face k) : IsClosed (faceClosedSet fam C f) := by
  by_cases hf : PLFamily (restrictFamily f.op fam)
  · rw [faceClosedSet, dif_pos hf]
    exact ((hC.preimage (continuous_quot_mk.comp (continuous_sigmaMk.comp
      continuous_sigmaMk))).isCompact.image (stdSimplex.continuous_map f.op)).isClosed
  · simp [faceClosedSet, hf]

theorem closedMap_includePL : IsClosedMap includePL := fun C hc =>
  isQuotientMap_quot_mk.isClosed_preimage.1 <| isClosed_sigma_iff.2 fun k =>
    isClosed_sigma_iff.2 fun fam =>
      show IsClosed ((fun t => Quot.mk SimplexRelation ⟨k, fam, t⟩) ⁻¹' (includePL '' C)) from
        eq_faceClosedSet fam C ▸ isClosed_iUnion_of_finite (faceClosedSet_closed fam hc)

def fiberHomeomorph : PLRealization ≃ₜ Fiber :=
  (Equiv.ofBijective _ ⟨fun _ _ h => injective_includePL (congrArg Subtype.val h),
    surjective_includeFiber⟩).toHomeomorphOfContinuousClosed includeFiber.2
    (closedMap_includePL.codRestrict fun x => (includeFiber x).2)

end

end OMA.P_mo_106971_R1_H3

theorem OMA.solution : OMA.R_mo_106971_R1.H3 :=
  fun x => by
    change ∃ e : OMA.P_mo_106971_R1_H3.PLRealization ≃ₜ
      {t // OMA.P_mo_106971_R1_H3.project t =
        OMA.P_mo_106971_R1_H3.project (OMA.P_mo_106971_R1_H3.includePL x)},
      ∀ z, (e z).val = OMA.P_mo_106971_R1_H3.includePL z
    rw [OMA.P_mo_106971_R1_H3.pl_projects_to_base x]
    exact ⟨OMA.P_mo_106971_R1_H3.fiberHomeomorph, fun _ => rfl⟩
