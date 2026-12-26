import OMAStatements.S_mo_80344

open CategoryTheory Simplicial SSet Opposite

namespace OMA.S_mo_80344

variable {G : Type 1} [SmallGroupoid G]

/-- 给定从同一对象到各顶点的箭头，用逆箭头写出整个单形。 -/
private noncomputable def coneSimplex {n : ℕ} (P : Fin (n + 1) → G) {B : G} (t : ∀ a, B ⟶ P a) :
    ComposableArrows G n where
  obj := P
  map {a b} _ := inv (t a) ≫ t b
  map_id _ := by simp
  map_comp _ _ := by simp

private lemma recover (G : Type 1) [SmallGroupoid G] :
    Nonempty (SSet.hoFunctor.obj (nerve G) ≅ Cat.of G) :=
  ⟨nerveFunctorCompHoFunctorIso.app (Cat.of G)⟩

variable {n : ℕ} {i a b c : Fin (n + 3)}

/-- 顶点 a 与 b 在角的某个共同面里。 -/
private def Room (i a b : Fin (n + 3)) : Prop :=
  ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b

private def vertex (i a : Fin (n + 3)) : (Λ[n + 2, i] : SSet.{1}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm a, by simp⟩

private lemma spokeRoom (i a : Fin (n + 3)) : Room i i a := by
  obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range _ i).mp (vertex i a).property
  exact ⟨j, hji, hji, fun h => hj ⟨0, h.symm⟩⟩

private lemma Room.flip (r : Room i a b) : Room i b a := by
  obtain ⟨j, h, ha, hb⟩ := r
  exact ⟨j, h, hb, ha⟩

private def segment (hab : a ≤ b) (r : Room i a b) :
    SSet.Edge (vertex i a) (vertex i b) := by
  refine SSet.Edge.mk ⟨stdSimplex.edge (n + 2) a b hab, ?_⟩ ?_ ?_
  · obtain ⟨j, h, ha, hb⟩ := r
    refine (mem_horn_iff_notMem_range _ i).mpr ⟨j, h, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    · exact ha hk.symm
    · exact hb hk.symm
  · apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k
    rfl
  · apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k
    rfl

variable (σ : (Λ[n + 2, i] : SSet) ⟶ nerve G)

private def objAt (a : Fin (n + 3)) : G :=
  nerveEquiv (σ.app _ (vertex i a))

private def along (hab : a ≤ b) (r : Room i a b) : objAt σ a ⟶ objAt σ b :=
  nerve.homEquiv ((segment hab r).map σ)

/-- 同一面里的三个顶点给出的三角形编码箭头的复合。 -/
private lemma triangle (hab : a ≤ b) (hbc : b ≤ c)
    (j : Fin (n + 3)) (hi : j ≠ i) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    along σ hab ⟨j, hi, ha, hb⟩ ≫ along σ hbc ⟨j, hi, hb, hc⟩ =
      along σ (hab.trans hbc) ⟨j, hi, ha, hc⟩ := by
  let t : (Λ[n + 2, i] : SSet.{1}) _⦋2⦌ :=
    ⟨stdSimplex.triangle a b c hab hbc, by
      refine (mem_horn_iff_notMem_range _ i).mpr ⟨j, hi, ?_⟩
      rintro ⟨k, hk⟩
      fin_cases k
      · exact ha hk.symm
      · exact hb hk.symm
      · exact hc hk.symm⟩
  let d : SSet.Edge.CompStruct (segment hab (i := i) ⟨j, hi, ha, hb⟩)
      (segment hbc ⟨j, hi, hb, hc⟩)
      (segment (hab.trans hbc) ⟨j, hi, ha, hc⟩) := by
    refine SSet.Edge.CompStruct.mk t ?_ ?_ ?_ <;>
      apply Subtype.ext <;> apply SSet.stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
  exact nerve.homEquiv_comp (d.map σ)

/-- 把方向朝向 i 的边反转，得到从 i 到每个顶点的箭头。 -/
private noncomputable def spoke (a : Fin (n + 3)) : objAt σ i ⟶ objAt σ a :=
  if h : i ≤ a then along σ h (spokeRoom i a)
  else inv (along σ (le_of_not_ge h) (spokeRoom i a).flip)

private lemma along_eq (hab : a ≤ b) (r : Room i a b) :
    along σ hab r = inv (spoke σ a) ≫ spoke σ b := by
  obtain ⟨j, hi, ha, hb⟩ := r
  unfold spoke
  by_cases hia : i ≤ a
  · rw [dif_pos hia, dif_pos (hia.trans hab)]
    rw [← triangle σ hia hab j hi hi ha hb]
    simp
  rw [dif_neg hia]
  by_cases hib : i ≤ b
  · rw [dif_pos hib, IsIso.inv_inv]
    exact (triangle σ (le_of_not_ge hia) hib j hi ha hi hb).symm
  rw [dif_neg hib, IsIso.inv_inv]
  rw [← triangle σ hab (le_of_not_ge hib) j hi ha hb hi]
  simp

private noncomputable def extensionMap : Δ[n + 2] ⟶ nerve G :=
  SSet.yonedaEquiv.symm (coneSimplex (objAt σ) (spoke σ))

private lemma segment_agreement (hab : a ≤ b) (r : Room i a b) :
    σ.app _ (segment hab r).edge =
      (Λ[n + 2, i].ι ≫ extensionMap σ).app _ (segment hab r).edge := by
  calc
    _ = ComposableArrows.mk₁ (along σ hab r) :=
      ((nerve.mk₁_homEquiv_apply ((segment hab r).map σ)).trans
        (ComposableArrows.mk₁_hom _)).symm
    _ = _ := by
      rw [along_eq]
      exact ComposableArrows.mk₁_hom
        ((extensionMap σ).app _ (stdSimplex.edge (n + 2) a b hab))

private lemma edge_agreement (e : (Λ[n + 2, i] : SSet.{1}) _⦋1⦌) :
    σ.app _ e = (Λ[n + 2, i].ι ≫ extensionMap σ).app _ e := by
  have h : e.val 0 ≤ e.val 1 := stdSimplex.monotone_apply e.val (by decide : (0 : Fin 2) ≤ 1)
  obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range _ i).mp e.property
  have r : Room i (e.val 0) (e.val 1) :=
    ⟨j, hj, fun h0 => hj' ⟨0, h0.symm⟩, fun h1 => hj' ⟨1, h1.symm⟩⟩
  have he : (segment h r).edge = e := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  exact he ▸ segment_agreement σ h r

/-- 每个已知面的维数为正，故由脊上的边唯一确定。 -/
private lemma extension_spec :
    σ = Λ[n + 2, i].ι ≫ extensionMap σ := by
  apply horn.hom_ext
  intro j hj
  apply (Nerve.strictSegal G).spineInjective
  apply SSet.Path.ext'
  intro k
  change (nerve G).map (SimplexCategory.mkOfSucc k).op (σ.app _ (horn.face i j hj)) =
    (nerve G).map (SimplexCategory.mkOfSucc k).op
      ((Λ[n + 2, i].ι ≫ extensionMap σ).app _ (horn.face i j hj))
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact edge_agreement σ _

private lemma kanNerve (G : Type 1) [SmallGroupoid G] : KanComplex (nerve G) := by
  apply KanComplex.iff.mpr
  intro m k f hf
  cases m with
  | zero =>
    obtain ⟨j, hj⟩ := exists_ne k
    refine ⟨SSet.const (SSet.yonedaEquiv (f j hj)), ?_⟩
    intro l hl
    have : l = j := by omega
    subst l
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  | succ m =>
    obtain ⟨φ, hφ⟩ := hf.exists_desc
    refine ⟨extensionMap φ, ?_⟩
    intro j hj
    rw [← hφ j hj, ← horn.ι_ι k j hj, Category.assoc, ← extension_spec φ]

end OMA.S_mo_80344

open OMA.S_mo_80344

theorem OMA.solution : type_of% @OMA.S_mo_80344.main := by
  intro X
  exact ⟨kanNerve (GeometricPoint X), recover (GeometricPoint X)⟩
