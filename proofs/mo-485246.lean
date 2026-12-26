import OMAStatements.S_mo_485246
import Mathlib

open CategoryTheory Limits Simplicial MonoidalCategory OMA.S_mo_485246

namespace S485246

abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

noncomputable def circle : SSet.{0} :=
  pushout (SSet.boundary 1).ι (SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary 1 : SSet.{0}))

noncomputable def torus (m : ℕ) : SSet.{0} :=
  match m with
  | 0 => Δ[0]
  | k + 1 => torus k ⊗ circle

noncomputable def qc : (Δ[1] : SSet.{0}) ⟶ circle := pushout.inl _ _

noncomputable abbrev bt : ((SSet.boundary 1 : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from _

lemma circle_isPushout : IsPushout (SSet.boundary 1).ι bt qc (pushout.inr _ _) :=
  IsPushout.of_hasPushout _ _

lemma circle_push (k : ℕ) : IsPushout ((SSet.boundary 1).ι.app (Opposite.op ⦋k⦌))
    (bt.app (Opposite.op ⦋k⦌)) (qc.app (Opposite.op ⦋k⦌)) ((pushout.inr _ _ : _ ⟶ circle).app
      (Opposite.op ⦋k⦌)) := circle_isPushout.map
  ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (Opposite.op ⦋k⦌))

lemma sub0 (k : ℕ) (x y : (Δ[0] : SSet.{0}) _⦋k⦌) : x = y :=
  SSet.stdSimplex.objEquiv.injective (by ext; simp)

/-- a constant simplex of the interval -/
noncomputable def cst (k : ℕ) (j : Fin 2) : (Δ[1] : SSet.{0}) _⦋k⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋k⦌ ⦋1⦌ j)

lemma cst_apply (k : ℕ) (j : Fin 2) (i : Fin (k + 1)) : cst k j i = j := rfl

lemma cst_mem (k : ℕ) (j : Fin 2) : cst k j ∈ (SSet.boundary 1).obj (Opposite.op ⦋k⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  refine ⟨j + 1, ?_⟩
  rintro ⟨i, hi⟩
  rw [cst_apply] at hi
  revert hi
  fin_cases j <;> decide

lemma qc_surj (k : ℕ) (x : circle _⦋k⦌) : ∃ y : (Δ[1] : SSet.{0}) _⦋k⦌, qc.app _ y = x := by
  rcases Types.eq_or_eq_of_isPushout (circle_push k) x with ⟨y, h⟩ | ⟨y, h⟩
  · exact ⟨y, h⟩
  · refine ⟨cst k 0, ?_⟩
    have := ConcreteCategory.congr_hom (circle_push k).w ⟨cst k 0, cst_mem k 0⟩
    refine Eq.trans this (Eq.trans ?_ h)
    exact congrArg _ (sub0 k _ _)

lemma qc_cst (k : ℕ) : qc.app _ (cst k 0) = qc.app _ (cst k 1) := by
  have h0 := ConcreteCategory.congr_hom (circle_push k).w ⟨cst k 0, cst_mem k 0⟩
  have h1 := ConcreteCategory.congr_hom (circle_push k).w ⟨cst k 1, cst_mem k 1⟩
  exact h0.trans ((congrArg _ (sub0 k _ _)).trans h1.symm)

/-- differences of labels: a small model of the classifying space of the integers -/
def BZ : SSet.{0} where
  obj n := { c : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ℤ //
    ∀ i j k, c i j + c j k = c i k }
  map f := ↾fun c => ⟨fun i j => c.1 (f.unop.toOrderHom i) (f.unop.toOrderHom j),
    fun i j k => c.2 _ _ _⟩

noncomputable def BZ0 (X : SSet.{0}) : X ⟶ BZ where
  app n := ↾fun _ => ⟨fun _ _ => 0, fun _ _ _ => rfl⟩

noncomputable def BZ1 : (Δ[1] : SSet.{0}) ⟶ BZ where
  app n := ↾fun s => ⟨fun i j => (((SSet.stdSimplex.objEquiv s).toOrderHom j).val : ℤ) -
    ((SSet.stdSimplex.objEquiv s).toOrderHom i).val, fun i j k => by ring⟩

lemma boundary_const {n : ℕ} (x : (Δ[1] : SSet.{0}) _⦋n⦌)
    (hx : x ∈ (SSet.boundary 1).obj (Opposite.op ⦋n⦌)) (i j : Fin (n + 1)) : x i = x j := by
  obtain ⟨l, hl⟩ := (SSet.mem_boundary_iff_notMem_range x).1 hx
  have h1 : x i ≠ l := fun h => hl ⟨i, h⟩
  have h2 : x j ≠ l := fun h => hl ⟨j, h⟩
  generalize x i = a at *
  generalize x j = b at *
  omega

lemma BZ_eq : (SSet.boundary 1).ι ≫ BZ1 = bt ≫ BZ0 _ := by
  ext ⟨n⟩ x
  obtain ⟨n⟩ := n
  apply Subtype.ext
  funext i j
  have h3 := boundary_const x.1 x.2 i j
  change ((x.1 j).val : ℤ) - (x.1 i).val = 0
  rw [h3, sub_self]

noncomputable def θ : circle ⟶ BZ := circle_isPushout.desc BZ1 (BZ0 _) BZ_eq

/-- the difference of the labels of two vertices of a simplex of the circle -/
noncomputable def lab {k : ℕ} (s : circle _⦋k⦌) (i j : Fin (k + 1)) : ℤ :=
  (θ.app (Opposite.op ⦋k⦌) s).1 i j

lemma lab_add {k : ℕ} (s : circle _⦋k⦌) (i j l) : lab s i j + lab s j l = lab s i l :=
  (θ.app (Opposite.op ⦋k⦌) s).2 i j l

lemma lab_δ {k : ℕ} (s : circle _⦋k + 1⦌) (a : Fin (k + 2)) (i j : Fin (k + 1)) :
    lab (circle.δ a s) i j = lab s (a.succAbove i) (a.succAbove j) := by
  have h := ConcreteCategory.congr_hom (θ.naturality (SimplexCategory.δ a).op) s
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

lemma lab_q {k : ℕ} (s : (Δ[1] : SSet.{0}) _⦋k⦌) (i j : Fin (k + 1)) :
    lab (qc.app _ s) i j = ((s j).val : ℤ) - (s i).val := by
  have h : qc ≫ θ = BZ1 := circle_isPushout.inl_desc _ _ _
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋k⦌)) s
  exact congrFun (congrFun (congrArg Subtype.val h') i) j

/-- the top tcup product cocycle on the torus -/
noncomputable def tcup (m : ℕ) : (torus m) _⦋m⦌ → ℤ :=
  match m with
  | 0 => fun _ => 1
  | m + 1 => fun x =>
    tcup m ((torus m).δ (Fin.last (m + 1)) (show (torus m ⊗ circle) _⦋m + 1⦌ from x).1) *
      lab (show (torus m ⊗ circle) _⦋m + 1⦌ from x).2 (Fin.last m).castSucc (Fin.last (m + 1))

lemma tcup_succ (m : ℕ) (y : (torus m) _⦋m + 1⦌) (s : circle _⦋m + 1⦌) :
    tcup (m + 1) (show (torus m ⊗ circle) _⦋m + 1⦌ from (y, s)) =
      tcup m ((torus m).δ (Fin.last (m + 1)) y) * lab s (Fin.last m).castSucc (Fin.last (m + 1)) := rfl

lemma tcup_cocycle (m : ℕ) (x : (torus m) _⦋m + 1⦌) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) * tcup m ((torus m).δ i x) = 0 := by
  induction m with
  | zero => simp [tcup, Fin.sum_univ_succ]
  | succ m ih =>
    obtain ⟨y, s⟩ : (torus m ⊗ circle) _⦋m + 2⦌ := x
    have hδ : ∀ i : Fin (m + 3), tcup (m + 1) ((torus (m + 1)).δ i
        (show (torus m ⊗ circle) _⦋m + 2⦌ from (y, s))) =
        tcup m ((torus m).δ (Fin.last (m + 1)) ((torus m).δ i y)) *
          lab (circle.δ i s) (Fin.last m).castSucc (Fin.last (m + 1)) := fun i => rfl
    have hih := ih ((torus m).δ (Fin.last (m + 2)) y)
    have hdd : ∀ i : Fin (m + 2), (torus m).δ (Fin.last (m + 1)) ((torus m).δ i.castSucc y) =
        (torus m).δ i ((torus m).δ (Fin.last (m + 2)) y) := fun i =>
      (ConcreteCategory.congr_hom ((torus m).δ_comp_δ (Fin.le_last i)) y).symm
    change ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) * tcup (m + 1) ((torus (m + 1)).δ i
        (show (torus m ⊗ circle) _⦋m + 2⦌ from (y, s))) = 0
    simp only [hδ]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc] at hih
    simp only [hdd]
    have hl : (torus m).δ (Fin.last (m + 1)) ((torus m).δ (Fin.last (m + 2)) y) =
      (torus m).δ (Fin.last (m + 1)) ((torus m).δ (Fin.last (m + 2)) y) := rfl
    have e1 : ∀ i : Fin (m + 1), lab (circle.δ i.castSucc.castSucc s) (Fin.last m).castSucc
        (Fin.last (m + 1)) = lab s (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) := by
      intro i
      rw [lab_δ]
      congr 1
      · rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega
      · rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega
    have e2 : lab (circle.δ (Fin.last (m + 1)).castSucc s) (Fin.last m).castSucc
        (Fin.last (m + 1)) = lab s (Fin.last m).castSucc.castSucc (Fin.last (m + 2)) := by
      rw [lab_δ]
      congr 1
      · rw [Fin.succAbove_of_castSucc_lt]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega
      · rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega
    have e3 : lab (circle.δ (Fin.last (m + 2)) s) (Fin.last m).castSucc
        (Fin.last (m + 1)) = lab s (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc := by
      rw [lab_δ]
      congr 1
      · rw [Fin.succAbove_of_castSucc_lt]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega
      · rw [Fin.succAbove_of_castSucc_lt]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega
    have e4 := lab_add s (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc (Fin.last (m + 2))
    simp only [e1]
    rw [e2, e3, ← e4]
    have e5 : ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.castSucc.castSucc : ℕ) *
        (tcup m ((torus m).δ i.castSucc ((torus m).δ (Fin.last (m + 2)) y)) *
          lab s (Fin.last (m + 1)).castSucc (Fin.last (m + 2))) =
        (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.castSucc : ℕ) *
          tcup m ((torus m).δ i.castSucc ((torus m).δ (Fin.last (m + 2)) y))) *
          lab s (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc]
      rfl
    rw [e5, eq_neg_of_add_eq_zero_left hih]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    ring


/-- the functional on chains given by a function on simplices -/
noncomputable def cof {X : SSet.{0}} {n : ℕ} (φ : X _⦋n⦌ → ℤ) : (X.chainComplex Z).X n ⟶ Z :=
  (X.isColimitChainComplexXCofan Z n).desc (Cofan.mk _ (fun x => φ x • 𝟙 Z))

lemma ι_cof {X : SSet.{0}} {n : ℕ} (φ : X _⦋n⦌ → ℤ) (x : X _⦋n⦌) :
    X.ιChainComplex (R := Z) x ≫ cof φ = φ x • 𝟙 Z :=
  (X.isColimitChainComplexXCofan Z n).fac _ ⟨x⟩

lemma d_cof {X : SSet.{0}} {n : ℕ} (φ : X _⦋n⦌ → ℤ)
    (h : ∀ x : X _⦋n + 1⦌, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * φ (X.δ i x) = 0) :
    (X.chainComplex Z).d (n + 1) n ≫ cof φ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, comp_zero]
  simp only [Preadditive.zsmul_comp, ι_cof, smul_smul]
  rw [← Finset.sum_smul, h, zero_smul]

/-- the homotopy of the inclusion of the torus with itself which winds around the circle -/
noncomputable def wind (X : SSet.{0}) : SSet.Homotopy (SSet.ι₀ ≫ (X ◁ qc)) (SSet.ι₀ ≫ (X ◁ qc)) where
  h := X ◁ qc
  h₀ := rfl
  h₁ := by
    refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Prod.ext rfl (qc_cst n).symm
  rel := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact False.elim x.1.2

lemma wind_h (X : SSet.{0}) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    (wind X).toSimplicialObjectHomotopy.h i x =
      (show (X ⊗ circle) _⦋n + 1⦌ from
        (X.σ i x, qc.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc))) := by
  refine Prod.ext ?_ rfl
  exact SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.σ i)

lemma tcup_wind (m : ℕ) (i : Fin (m + 1)) (x : (torus m) _⦋m⦌) :
    tcup (m + 1) ((wind (torus m)).toSimplicialObjectHomotopy.h i x) =
      if i = Fin.last m then tcup m x else 0 := by
  rw [wind_h]
  refine (tcup_succ m _ _).trans ?_
  rw [lab_q]
  split_ifs with h
  · subst h
    have e : (torus m).δ (Fin.last (m + 1)) ((torus m).σ (Fin.last m) x) = x :=
      ConcreteCategory.congr_hom ((torus m).δ_comp_σ_succ (i := Fin.last m)) x
    rw [e, SSet.stdSimplex.objMk₁_of_le_castSucc, SSet.stdSimplex.objMk₁_of_castSucc_lt]
    · simp
    · simp [Fin.lt_def]
    · simp [Fin.le_def]
  · have hi : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) (fun h' => h (Fin.ext h'))
    rw [SSet.stdSimplex.objMk₁_of_le_castSucc, SSet.stdSimplex.objMk₁_of_le_castSucc]
    · simp
    · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
    · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega

lemma wind_hom_cof (m : ℕ) :
    ((wind (torus m)).chainComplexMap Z).hom m (m + 1) ≫ cof (X := torus m ⊗ circle) (tcup (m + 1)) =
      -((-1 : ℤ) ^ m • cof (tcup m)) := by
  have e : ((wind (torus m)).chainComplexMap Z).hom m (m + 1) =
    -∑ k : Fin (m + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      ((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ m
  rw [e]
  apply SSet.chainComplex_hom_ext
  intro x
  have h1 : ∀ k : Fin (m + 1), (torus m).ιChainComplex (R := Z) x ≫
      (((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k ≫
        cof (X := torus m ⊗ circle) (tcup (m + 1))) =
      (if k = Fin.last m then tcup m x else 0) • 𝟙 Z := by
    intro k
    have h2 : (torus m).ιChainComplex (R := Z) x ≫
      ((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k =
      (torus m ⊗ circle).ιChainComplex (R := Z)
        ((wind (torus m)).toSimplicialObjectHomotopy.h k x) := by
      exact (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
      ((ι_cof _ _).trans ?_))
    rw [tcup_wind]
  rw [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.comp_zsmul, ι_cof]
  congr 1
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h1, if_pos rfl]
    rfl
  · intro k _ hk
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h1, if_neg hk, zero_smul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- the fundamental class of the torus -/
lemma fund (m : ℕ) : ∃ z : Z ⟶ ((torus m).chainComplex Z).X m,
    (∀ j, z ≫ ((torus m).chainComplex Z).d m j = 0) ∧
    (z ≫ cof (tcup m) = 𝟙 Z ∨ z ≫ cof (tcup m) = -𝟙 Z) := by
  induction m with
  | zero =>
    let x : (torus 0) _⦋0⦌ := (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[0] : SSet.{0}) _⦋0⦌)
    refine ⟨(torus 0).ιChainComplex x, fun j => ?_, Or.inl ?_⟩
    · rw [((torus 0).chainComplex Z).shape _ _ (by simp), comp_zero]
    · rw [ι_cof]
      exact one_smul _ _
  | succ m ih =>
    obtain ⟨z, hz, h⟩ := ih
    let H := (wind (torus m)).chainComplexMap Z
    refine ⟨z ≫ H.hom m (m + 1), fun j => ?_, ?_⟩
    · by_cases hj : j = m
      · subst hj
        have hc := H.comm j
        rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (j + 1) j by simp)] at hc
        have hc2 : dNext j H.hom + H.hom j (j + 1) ≫
          ((torus j ⊗ circle).chainComplex Z).d (j + 1) j = 0 := by
          exact add_eq_right.1 hc.symm
        have hn : z ≫ dNext j H.hom = 0 := by
          change z ≫ (((torus j).chainComplex Z).d j _ ≫ H.hom _ j) = 0
          rw [← Category.assoc, hz, zero_comp]
        have h3 := z ≫= hc2
        rw [Preadditive.comp_add, hn, zero_add, comp_zero] at h3
        exact (Category.assoc _ _ _).trans h3
      · rw [((torus (m + 1)).chainComplex Z).shape _ _ (by
          simp only [ComplexShape.down_Rel]; omega), comp_zero]
    · have e : (z ≫ H.hom m (m + 1)) ≫ cof (X := torus (m + 1)) (tcup (m + 1)) =
          -((-1 : ℤ) ^ m • (z ≫ cof (tcup m))) := by
        refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (wind_hom_cof m)).trans ?_)
        rw [Preadditive.comp_neg, Preadditive.comp_zsmul]
      have e' := e
      rcases neg_one_pow_eq_or ℤ m with hs | hs <;> rcases h with h | h <;>
        rw [hs, h] at e' <;> simp at e'
      · exact Or.inr e'
      · exact Or.inl e'
      · exact Or.inl e'
      · exact Or.inr e'



noncomputable def labG {n : SimplexCategoryᵒᵖ} (s : circle.obj n) (i j : Fin (n.unop.len + 1)) : ℤ :=
  (θ.app n s).1 i j

lemma labG_add {n : SimplexCategoryᵒᵖ} (s : circle.obj n) (i j l) :
    labG s i j + labG s j l = labG s i l := (θ.app n s).2 i j l

lemma labG_map {n k : SimplexCategoryᵒᵖ} (f : n ⟶ k) (s : circle.obj n) (i j) :
    labG (circle.map f s) i j = labG s (f.unop.toOrderHom i) (f.unop.toOrderHom j) := by
  have h := ConcreteCategory.congr_hom (θ.naturality f) s
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

/-- the cup product of two labels -/
noncomputable def two {n : SimplexCategoryᵒᵖ} (a b : circle.obj n) : cocycles 2 n.unop.len :=
  ⟨fun t => labG a (t 0) (t 1) * labG b (t 1) (t 2), fun t => by
    rw [Fin.sum_univ_four]
    change (-1 : ℤ) ^ 0 * (labG a (t 1) (t 2) * labG b (t 2) (t 3)) +
      (-1) ^ 1 * (labG a (t 0) (t 2) * labG b (t 2) (t 3)) +
      (-1) ^ 2 * (labG a (t 0) (t 1) * labG b (t 1) (t 3)) +
      (-1) ^ 3 * (labG a (t 0) (t 1) * labG b (t 1) (t 2)) = 0
    rw [← labG_add a (t 0) (t 1) (t 2), ← labG_add b (t 1) (t 2) (t 3)]
    ring⟩

/-- the map from the four-torus to `X` -/
noncomputable def Tm : torus 4 ⟶ U.obj X where
  app n := ↾fun x : ((((Δ[0] ⊗ circle) ⊗ circle) ⊗ circle) ⊗ circle : SSet.{0}).obj n =>
    (two x.1.1.1.2 x.1.1.2, two x.1.2 x.2, 0)
  naturality n k f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext (Subtype.ext (funext fun t => ?_)) (Prod.ext (Subtype.ext (funext fun t => ?_)) rfl)
    · exact congrArg₂ (· * ·) (labG_map f _ _ _) (labG_map f _ _ _)
    · exact congrArg₂ (· * ·) (labG_map f _ _ _) (labG_map f _ _ _)

/-- evaluation of the last component on the fundamental simplex -/
def ev (x : (U.obj X) _⦋4⦌) : ℤ :=
  (show cocycles 2 4 × cocycles 2 4 × cocycles 4 4 from x).2.2.1 id

/-- evaluation of the cup product of the first two components -/
def kap (x : (U.obj X) _⦋4⦌) : ℤ :=
  (cup (show cocycles 2 4 × cocycles 2 4 × cocycles 4 4 from x).1
    (show cocycles 2 4 × cocycles 2 4 × cocycles 4 4 from x).2.1).1 id

lemma ev_cocycle (x : (U.obj X) _⦋4 + 1⦌) :
    ∑ i : Fin (4 + 2), (-1 : ℤ) ^ (i : ℕ) * ev ((U.obj X).δ i x) = 0 :=
  (show cocycles 2 5 × cocycles 2 5 × cocycles 4 5 from x).2.2.2 id

lemma kap_cocycle (x : (U.obj X) _⦋4 + 1⦌) :
    ∑ i : Fin (4 + 2), (-1 : ℤ) ^ (i : ℕ) * kap ((U.obj X).δ i x) = 0 := by
  have h : ∀ i, kap ((U.obj X).δ i x) = (cup
    (show cocycles 2 5 × cocycles 2 5 × cocycles 4 5 from x).1
    (show cocycles 2 5 × cocycles 2 5 × cocycles 4 5 from x).2.1).1 (id ∘ i.succAbove) := by
    intro i
    have e : ∀ a b c : Fin 5, i.succAbove ∘ ![a, b, c] =
        ![i.succAbove a, i.succAbove b, i.succAbove c] := by
      intro a b c
      funext j
      fin_cases j <;> rfl
    change (show cocycles 2 5 × cocycles 2 5 × cocycles 4 5 from x).1.1 (i.succAbove ∘ ![0, 1, 2]) *
      (show cocycles 2 5 × cocycles 2 5 × cocycles 4 5 from x).2.1.1 (i.succAbove ∘ ![2, 3, 4]) = _
    rw [e, e]
    rfl
  simp only [h]
  exact (cup _ _).2 id

lemma ev_twist (x : (U.obj X) _⦋4⦌) : ev (twist.app _ x) = ev x + kap x := rfl

lemma kap_T (x : (torus 4) _⦋4⦌) : kap (Tm.app _ x) = tcup 4 x := by
  obtain ⟨⟨⟨⟨x0, a⟩, b⟩, c⟩, d⟩ : ((((Δ[0] ⊗ circle) ⊗ circle) ⊗ circle) ⊗ circle : SSet.{0}) _⦋4⦌ := x
  have h1 : kap (Tm.app _ (show (torus 4) _⦋4⦌ from ((((x0, a), b), c), d))) =
    (lab a 0 1 * lab b 1 2) * (lab c 2 3 * lab d 3 4) := rfl
  have h2 : tcup 4 (show (torus 4) _⦋4⦌ from ((((x0, a), b), c), d)) =
    (((1 * lab (circle.δ (Fin.last 2) (circle.δ (Fin.last 3) (circle.δ (Fin.last 4) a))) 0 1) *
      lab (circle.δ (Fin.last 3) (circle.δ (Fin.last 4) b)) 1 2) *
      lab (circle.δ (Fin.last 4) c) 2 3) * lab d 3 4 := rfl
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [lab_δ]
  have e1 : lab a ((Fin.last 4).succAbove ((Fin.last 3).succAbove ((Fin.last 2).succAbove 0)))
    ((Fin.last 4).succAbove ((Fin.last 3).succAbove ((Fin.last 2).succAbove 1))) = lab a 0 1 := rfl
  have e2 : lab b ((Fin.last 4).succAbove ((Fin.last 3).succAbove 1))
    ((Fin.last 4).succAbove ((Fin.last 3).succAbove 2)) = lab b 1 2 := rfl
  have e3 : lab c ((Fin.last 4).succAbove 2) ((Fin.last 4).succAbove 3) = lab c 2 3 := rfl
  rw [e1, e2, e3]
  ring

lemma cof_add {Y : SSet.{0}} {n : ℕ} (f g : Y _⦋n⦌ → ℤ) :
    cof (fun x => f x + g x) = cof f + cof g := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Preadditive.comp_add, ι_cof, ι_cof, ι_cof, add_smul]

lemma cof_mul {Y : SSet.{0}} {n : ℕ} (k : ℤ) (f : Y _⦋n⦌ → ℤ) :
    cof (fun x => k * f x) = k • cof f := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Preadditive.comp_zsmul, ι_cof, ι_cof, mul_smul]

lemma map_cof {Y W : SSet.{0}} (g : Y ⟶ W) {n : ℕ} (f : W _⦋n⦌ → ℤ) :
    (SSet.chainComplexMap g Z).f n ≫ cof f = cof (fun x => f (g.app _ x)) := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ι_chainComplexMap_f_assoc, ι_cof, ι_cof]

/-- homotopic maps have the same value on cycles -/
lemma homotopic_eval {Y W : SSet.{0}} {g h : Y ⟶ W} (H : SSet.Homotopy g h) {n : ℕ}
    (z : Z ⟶ (Y.chainComplex Z).X n) (hz : ∀ j, z ≫ (Y.chainComplex Z).d n j = 0)
    (f : W _⦋n⦌ → ℤ)
    (hf : ∀ x : W _⦋n + 1⦌, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * f (W.δ i x) = 0) :
    z ≫ cof (fun x => f (g.app _ x)) = z ≫ cof (fun x => f (h.app _ x)) := by
  have hc := (H.chainComplexMap Z).comm n
  rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)] at hc
  have hn : z ≫ dNext n (H.chainComplexMap Z).hom = 0 := by
    change z ≫ ((Y.chainComplex Z).d n _ ≫ (H.chainComplexMap Z).hom _ n) = 0
    rw [← Category.assoc, hz, zero_comp]
  rw [← map_cof, ← map_cof, hc, Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc z, hn, zero_comp, zero_add, Category.assoc, d_cof f hf,
    comp_zero, comp_zero, zero_add]

lemma map_cycle {Y W : SSet.{0}} (g : Y ⟶ W) {n : ℕ}
    (z : Z ⟶ (Y.chainComplex Z).X n) (hz : ∀ j, z ≫ (Y.chainComplex Z).d n j = 0) (j : ℕ) :
    (z ≫ (SSet.chainComplexMap g Z).f n) ≫ (W.chainComplex Z).d n j = 0 := by
  rw [Category.assoc, (SSet.chainComplexMap g Z).comm, ← Category.assoc, hz, zero_comp]

/-- doubling -/
abbrev dbl (A : SimplicialObject AddCommGrpCat.{0}) : U.obj A ⟶ U.obj A := U.map (𝟙 A + 𝟙 A)

lemma dbl_app (A : SimplicialObject AddCommGrpCat.{0}) (a : (U.obj A) _⦋4⦌) :
    (dbl A).app _ a = (show A.obj (Opposite.op ⦋4⦌) from a) + (show A.obj (Opposite.op ⦋4⦌) from a) :=
  rfl

lemma map_dbl {A B : SimplicialObject AddCommGrpCat.{0}} (w : A ⟶ B) (a : (U.obj A) _⦋4⦌) :
    (U.map w).app _ ((dbl A).app _ a) = (dbl B).app _ ((U.map w).app _ a) := by
  rw [dbl_app, dbl_app]
  exact map_add (w.app (Opposite.op ⦋4⦌)).hom _ _

lemma ev_dbl (x : (U.obj X) _⦋4⦌) : ev ((dbl X).app _ x) = 2 * ev x := (two_mul (ev x)).symm

lemma kap_dbl (x : (U.obj X) _⦋4⦌) : kap ((dbl X).app _ x) = 4 * kap x := by
  let y : cocycles 2 4 × cocycles 2 4 × cocycles 4 4 := x
  change (y.1.1 _ + y.1.1 _) * (y.2.1.1 _ + y.2.1.1 _) = 4 * (y.1.1 _ * y.2.1.1 _)
  ring

theorem no_fraction (A : SimplicialObject AddCommGrpCat.{0}) (w φ : A ⟶ X) (s : U.obj X ⟶ U.obj A)
    (H1 : SSet.Homotopy (s ≫ U.map w) (𝟙 (U.obj X)))
    (H2 : SSet.Homotopy (U.map w ≫ twist) (U.map φ)) : False := by
  obtain ⟨z, hz, h⟩ := fund 4
  let y := z ≫ (SSet.chainComplexMap Tm Z).f 4
  have hy : ∀ j, y ≫ ((U.obj X).chainComplex Z).d 4 j = 0 := map_cycle Tm z hz
  obtain ⟨ζ, hζe⟩ : ∃ ζ, ζ = y ≫ (SSet.chainComplexMap s Z).f 4 := ⟨_, rfl⟩
  have hζ : ∀ j, ζ ≫ ((U.obj A).chainComplex Z).d 4 j = 0 := by
    rw [hζe]
    exact map_cycle s y hy
  have hζ2 : ∀ j, (ζ ≫ (SSet.chainComplexMap (dbl A) Z).f 4) ≫ ((U.obj A).chainComplex Z).d 4 j = 0 :=
    map_cycle _ ζ hζ
  have r1 := homotopic_eval H2 ζ hζ ev ev_cocycle
  have r2 := homotopic_eval H2 _ hζ2 ev ev_cocycle
  rw [Category.assoc, Category.assoc, map_cof, map_cof] at r2
  have a1 : cof (fun x : (U.obj A) _⦋4⦌ => ev ((U.map w ≫ twist).app _ x)) =
      cof (fun x => ev ((U.map w).app _ x)) + cof (fun x => kap ((U.map w).app _ x)) :=
    cof_add _ _
  have a2 : cof (fun x : (U.obj A) _⦋4⦌ => ev ((U.map w ≫ twist).app _ ((dbl A).app _ x))) =
      (2 : ℤ) • cof (fun x => ev ((U.map w).app _ x)) +
        (4 : ℤ) • cof (fun x => kap ((U.map w).app _ x)) := by
    rw [← cof_mul, ← cof_mul, ← cof_add]
    congr 1
    funext x
    change ev ((U.map w).app _ ((dbl A).app _ x)) + kap ((U.map w).app _ ((dbl A).app _ x)) = _
    rw [map_dbl, ev_dbl, kap_dbl]
  have a3 : cof (fun x : (U.obj A) _⦋4⦌ => ev ((U.map φ).app _ ((dbl A).app _ x))) =
      (2 : ℤ) • cof (fun x => ev ((U.map φ).app _ x)) := by
    rw [← cof_mul]
    congr 1
    funext x
    rw [map_dbl, ev_dbl]
  have r3 := homotopic_eval H1 y hy kap kap_cocycle
  have a4 : ζ ≫ cof (fun x => kap ((U.map w).app _ x)) = z ≫ cof (tcup 4) := by
    have b1 : ζ ≫ cof (fun x => kap ((U.map w).app _ x)) =
        y ≫ cof (fun x => kap ((s ≫ U.map w).app _ x)) := by
      rw [hζe]
      exact (Category.assoc _ _ _).trans (congrArg (y ≫ ·) (map_cof s _))
    have b2 : y ≫ cof (fun x => kap (NatTrans.app (𝟙 (U.obj X)) _ x)) = z ≫ cof (tcup 4) := by
      refine (Category.assoc _ _ _).trans (congrArg (z ≫ ·) ((map_cof Tm _).trans ?_))
      congr 1
      funext x
      exact kap_T x
    exact b1.trans (r3.trans b2)
  rw [a1, Preadditive.comp_add, a4] at r1
  rw [a2, a3, Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, a4, ← r1, smul_add, add_right_inj] at r2
  have r4 : (4 : ℤ) = 2 := by
    have hval : ∀ k l : ℤ, k • (z ≫ cof (tcup 4)) = l • (z ≫ cof (tcup 4)) → k = l := by
      intro k l hkl
      have hkl' := ConcreteCategory.congr_hom hkl (1 : ℤ)
      rcases h with h | h
      · rw [h] at hkl'
        have : k * 1 = l * 1 := hkl'
        simpa using this
      · rw [h] at hkl'
        have : k * -1 = l * -1 := hkl'
        simpa using this
    exact hval 4 2 r2
  norm_num at r4

/-- the inverse of the twist -/
def untwist : U.obj X ⟶ U.obj X where
  app n := ↾fun x : cocycles 2 n.unop.len × cocycles 2 n.unop.len × cocycles 4 n.unop.len =>
    (x.1, x.2.1, x.2.2 - cup x.1 x.2.1)
  naturality n k f := by
    have h := twist.naturality f
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    let x' : cocycles 2 n.unop.len × cocycles 2 n.unop.len × cocycles 4 n.unop.len := x
    have hx := ConcreteCategory.congr_hom h x
    have h2 : pull 4 f.unop.toOrderHom x'.2.2 + cup (pull 2 f.unop.toOrderHom x'.1)
        (pull 2 f.unop.toOrderHom x'.2.1) =
        pull 4 f.unop.toOrderHom (x'.2.2 + cup x'.1 x'.2.1) :=
      congrArg (fun q : cocycles 2 k.unop.len × cocycles 2 k.unop.len × cocycles 4 k.unop.len =>
        q.2.2) hx
    rw [map_add, add_right_inj] at h2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change pull 4 f.unop.toOrderHom x'.2.2 - cup (pull 2 f.unop.toOrderHom x'.1)
        (pull 2 f.unop.toOrderHom x'.2.1) =
        pull 4 f.unop.toOrderHom (x'.2.2 - cup x'.1 x'.2.1)
    rw [map_sub, h2]

lemma twist_iso : IsIso twist := by
  refine ⟨untwist, ?_, ?_⟩
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))

end S485246

theorem OMA.solution : type_of% @OMA.S_mo_485246.main :=
  ⟨S485246.twist_iso, fun A w φ s ⟨H1⟩ ⟨H2⟩ => S485246.no_fraction A w φ s H1 H2⟩
