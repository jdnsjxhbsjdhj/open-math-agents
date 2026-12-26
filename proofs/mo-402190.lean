import OMAStatements.S_mo_402190
import Mathlib

open CategoryTheory Limits Simplicial MonoidalCategory OMA.S_mo_402190

namespace S402190

abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- normalized chains -/
noncomputable abbrev NC (X : SSet.{0}) : Conn := X.normalizedChainComplex Z

lemma mono_N {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (k : ℕ) :
    Mono ((SSet.normalizedChainComplexMap i Z).f k) := by
  classical
  have hinj : Function.Injective (i.app (Opposite.op ⦋k⦌)) :=
    (mono_iff_injective _).1 inferInstance
  let r : (NC B).X k ⟶ (NC A).X k :=
    (B.isColimitCofanNormalizedChainComplex Z k).desc
      (Cofan.mk _ (fun x : B.nonDegenerate k =>
        if h : ∃ a, i.app (Opposite.op ⦋k⦌) a = x.1 then
          A.ιNormalizedChainComplex (R := Z) h.choose else 0))
  have hr : (SSet.normalizedChainComplexMap i Z).f k ≫ r = 𝟙 _ := by
    apply SSet.normalizedChainComplex_hom_ext
    intro x hx
    have hx' : i.app _ x ∈ B.nonDegenerate k := (SSet.nonDegenerate_iff_of_mono i x).2 hx
    rw [SSet.ι_normalizedChainComplexMap_f_assoc, Category.comp_id]
    have h1 : B.ιNormalizedChainComplex (R := Z) (i.app _ x) ≫ r = _ :=
      (B.isColimitCofanNormalizedChainComplex Z k).fac _ ⟨⟨_, hx'⟩⟩
    rw [h1]
    have h : ∃ a, i.app (Opposite.op ⦋k⦌) a = i.app _ x := ⟨x, rfl⟩
    have h2 : h.choose = x := hinj h.choose_spec
    change (if h : ∃ a, i.app (Opposite.op ⦋k⦌) a = i.app _ x then
          A.ιNormalizedChainComplex (R := Z) h.choose else 0) = _
    rw [dif_pos h, h2]
  exact mono_of_mono_fac hr

lemma isPushout_N {A B C D : SSet.{0}} {i : A ⟶ B} {j : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}
    (h : IsPushout i j u v) (k : ℕ) :
    IsPushout ((SSet.normalizedChainComplexMap i Z).f k)
      ((SSet.normalizedChainComplexMap j Z).f k) ((SSet.normalizedChainComplexMap u Z).f k)
      ((SSet.normalizedChainComplexMap v Z).f k) := by
  classical
  have ht : ∀ m : ℕ, IsPushout (i.app (Opposite.op ⦋m⦌)) (j.app (Opposite.op ⦋m⦌))
      (u.app (Opposite.op ⦋m⦌)) (v.app (Opposite.op ⦋m⦌)) := fun m =>
    h.map ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (Opposite.op ⦋m⦌))
  have hcomm : ∀ x, u.app (Opposite.op ⦋k⦌) (i.app _ x) = v.app _ (j.app _ x) := fun x =>
    ConcreteCategory.congr_hom (ht k).w x
  have hsq : CommSq ((SSet.normalizedChainComplexMap i Z).f k)
      ((SSet.normalizedChainComplexMap j Z).f k) ((SSet.normalizedChainComplexMap u Z).f k)
      ((SSet.normalizedChainComplexMap v Z).f k) := ⟨by
    apply SSet.normalizedChainComplex_hom_ext
    intro x hx
    simp only [SSet.ι_normalizedChainComplexMap_f_assoc, SSet.ι_normalizedChainComplexMap_f, hcomm]⟩
  have key : ∀ s : PushoutCocone ((SSet.normalizedChainComplexMap i Z).f k)
      ((SSet.normalizedChainComplexMap j Z).f k), ∃ d : (NC D).X k ⟶ s.pt,
      (SSet.normalizedChainComplexMap u Z).f k ≫ d = s.inl ∧
      (SSet.normalizedChainComplexMap v Z).f k ≫ d = s.inr := by
    intro s
    have hc := s.condition
    let w : D.obj (Opposite.op ⦋k⦌) ⟶ (Z ⟶ s.pt) := (ht k).desc
      (↾fun x => B.ιNormalizedChainComplex (R := Z) x ≫ s.inl)
      (↾fun y => C.ιNormalizedChainComplex (R := Z) y ≫ s.inr) (by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have := A.ιNormalizedChainComplex (R := Z) x ≫= hc
        rw [SSet.ι_normalizedChainComplexMap_f_assoc, SSet.ι_normalizedChainComplexMap_f_assoc]
          at this
        exact this)
    have wu : ∀ x, w (u.app _ x) = B.ιNormalizedChainComplex (R := Z) x ≫ s.inl := fun x =>
      ConcreteCategory.congr_hom ((ht k).inl_desc _ _ _) x
    have wv : ∀ x, w (v.app _ x) = C.ιNormalizedChainComplex (R := Z) x ≫ s.inr := fun x =>
      ConcreteCategory.congr_hom ((ht k).inr_desc _ _ _) x
    have wd : ∀ x ∈ D.degenerate k, w x = 0 := by
      intro x hx
      obtain _ | k := k
      · simp at hx
      · simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hx
        obtain ⟨l, y, rfl⟩ := hx
        rcases Types.eq_or_eq_of_isPushout (ht k) y with ⟨b, rfl⟩ | ⟨c, rfl⟩
        · have e : D.σ l (u.app _ b) = u.app _ (B.σ l b) :=
            (ConcreteCategory.congr_hom (u.naturality (SimplexCategory.σ l).op) b).symm
          rw [e, wu, SSet.ιNormalizedChainComplex_eq_zero _ _ (B.σ_mem_degenerate l b), zero_comp]
        · have e : D.σ l (v.app _ c) = v.app _ (C.σ l c) :=
            (ConcreteCategory.congr_hom (v.naturality (SimplexCategory.σ l).op) c).symm
          rw [e, wv, SSet.ιNormalizedChainComplex_eq_zero _ _ (C.σ_mem_degenerate l c), zero_comp]
    let d : (NC D).X k ⟶ s.pt := (D.isColimitCofanNormalizedChainComplex Z k).desc
      (Cofan.mk _ (fun x : D.nonDegenerate k => w x.1))
    have hd : ∀ x, D.ιNormalizedChainComplex (R := Z) x ≫ d = w x := by
      intro x
      by_cases hx : x ∈ D.degenerate k
      · rw [SSet.ιNormalizedChainComplex_eq_zero _ _ hx, zero_comp, wd x hx]
      · exact (D.isColimitCofanNormalizedChainComplex Z k).fac _ ⟨⟨x, hx⟩⟩
    refine ⟨d, ?_, ?_⟩
    · apply SSet.normalizedChainComplex_hom_ext
      intro x _
      rw [SSet.ι_normalizedChainComplexMap_f_assoc, hd, wu]
    · apply SSet.normalizedChainComplex_hom_ext
      intro x _
      rw [SSet.ι_normalizedChainComplexMap_f_assoc, hd, wv]
  refine ⟨hsq, ⟨PushoutCocone.IsColimit.mk _ (fun s => (key s).choose)
    (fun s => (key s).choose_spec.1) (fun s => (key s).choose_spec.2) (fun s m h1 h2 => ?_)⟩⟩
  apply SSet.normalizedChainComplex_hom_ext
  intro x _
  rcases Types.eq_or_eq_of_isPushout (ht k) x with ⟨b, rfl⟩ | ⟨c, rfl⟩
  · rw [← SSet.ι_normalizedChainComplexMap_f_assoc, ← SSet.ι_normalizedChainComplexMap_f_assoc]
    exact congrArg _ (h1.trans (key s).choose_spec.1.symm)
  · rw [← SSet.ι_normalizedChainComplexMap_f_assoc, ← SSet.ι_normalizedChainComplexMap_f_assoc]
    exact congrArg _ (h2.trans (key s).choose_spec.2.symm)

/-- elements of a pushout square with a mono of abelian groups -/
lemma ab_square {P Q R S : AddCommGrpCat.{0}} {i : P ⟶ Q} {j : P ⟶ R} {u : Q ⟶ S} {v : R ⟶ S}
    (h : IsPushout i j u v) :
    (∀ b c, u b = v c → ∃ a, i a = b ∧ j a = c) ∧ ∀ s, ∃ b c, s = u b + v c := by
  constructor
  · intro b c hbc
    let K : AddSubgroup (Q × R) := (i.hom.prod (-j.hom)).range
    let α : Q ⟶ AddCommGrpCat.of ((Q × R) ⧸ K) :=
      AddCommGrpCat.ofHom ((QuotientAddGroup.mk' K).comp (AddMonoidHom.inl Q R))
    let β : R ⟶ AddCommGrpCat.of ((Q × R) ⧸ K) :=
      AddCommGrpCat.ofHom ((QuotientAddGroup.mk' K).comp (AddMonoidHom.inr Q R))
    have hαβ : i ≫ α = j ≫ β := by
      ext p
      refine (QuotientAddGroup.eq_iff_sub_mem (N := K)).2 ⟨p, ?_⟩
      exact Prod.ext (sub_zero _).symm (zero_sub _).symm
    have e1 : h.desc α β hαβ (u b) = α b := ConcreteCategory.congr_hom (h.inl_desc α β hαβ) b
    have e2 : h.desc α β hαβ (v c) = β c := ConcreteCategory.congr_hom (h.inr_desc α β hαβ) c
    have e3 : α b = β c := by rw [← e1, ← e2, hbc]
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_iff_sub_mem (N := K)).1 e3
    refine ⟨a, (congrArg Prod.fst ha).trans (sub_zero _), ?_⟩
    have h2 : -(j a) = 0 - c := congrArg Prod.snd ha
    rw [zero_sub] at h2
    exact neg_injective h2
  · intro s
    let W : AddSubgroup S := u.hom.range ⊔ v.hom.range
    let q : S ⟶ AddCommGrpCat.of (S ⧸ W) := AddCommGrpCat.ofHom (QuotientAddGroup.mk' W)
    have hq : q = 0 := by
      apply h.hom_ext
      · ext x
        exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left ⟨x, rfl⟩)
      · ext x
        exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_right ⟨x, rfl⟩)
    have hs : s ∈ W := (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hq s)
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 hs
    exact ⟨b, c, e.symm⟩

lemma homotopic_N {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Nonempty (_root_.Homotopy (SSet.normalizedChainComplexMap f Z)
      (SSet.normalizedChainComplexMap g Z)) :=
  ⟨((H.chainComplexMap Z).compLeft (X.fromNormalizedChainComplex Z)).compRight
    (Y.toNormalizedChainComplex Z) |>.trans (_root_.Homotopy.ofEq (by
      simp [SSet.normalizedChainComplexMap])) |> fun q =>
      (_root_.Homotopy.ofEq (by simp [SSet.normalizedChainComplexMap])).trans q⟩



/-- the underlying element -/
def val {c : ℕ} {N : Conn} {k : ℕ} (z : ((shift c).obj N).X k) : N.X (k + c) :=
  Subtype.val (p := fun x => x ∈ part N c k) z

variable {c : ℕ} {N N' : Conn} {k : ℕ}

lemma val_ext {z z' : ((shift c).obj N).X k} (h : val z = val z') : z = z' := Subtype.ext h

lemma val_zero : val (0 : ((shift c).obj N).X k) = 0 := rfl

lemma val_add (z z' : ((shift c).obj N).X k) : val (z + z') = val z + val z' := rfl

lemma val_sub (z z' : ((shift c).obj N).X k) : val (z - z') = val z - val z' := rfl

lemma val_f (f : N ⟶ N') (z : ((shift c).obj N).X k) :
    val (((shift c).map f).f k z) = f.f (k + c) (val z) := rfl

lemma val_d (z : ((shift c).obj N).X (k + 1)) :
    val (((shift c).obj N).d (k + 1) k z) = N.d (k + 1 + c) (k + c) (val z) := by
  have h : ((shift c).obj N).d (k + 1) k = AddCommGrpCat.ofHom (partD N c k) :=
    ChainComplex.of_d (fun k => AddCommGrpCat.of (part N c k))
      (fun k => AddCommGrpCat.ofHom (partD N c k)) k
  rw [h]
  rfl

lemma cycle_iff (z : ((shift c).obj N).X k) :
    ((shift c).obj N).d k (k - 1) z = 0 ↔ N.d (k + c) (k + c - 1) (val z) = 0 := by
  obtain _ | k := k
  · constructor
    · intro _
      exact Subtype.property (p := fun x => x ∈ part N c 0) z rfl
    · intro _
      rw [((shift c).obj N).shape _ _ (by simp)]
      rfl
  · have e : k + 1 + c - 1 = k + c := by omega
    rw [e]
    change ((shift c).obj N).d (k + 1) k z = 0 ↔ _
    rw [← val_d]
    exact ⟨fun h => by rw [h, val_zero], fun h => val_ext h⟩

/-- elements of positive degree -/
def up (c : ℕ) (N : Conn) (k : ℕ) (x : N.X (k + 1 + c)) : ((shift c).obj N).X (k + 1) :=
  Subtype.mk (p := fun x => x ∈ part N c (k + 1)) x (fun h => absurd h (Nat.succ_ne_zero k))

lemma val_up (x : N.X (k + 1 + c)) : val (up c N k x) = x := rfl

/-- cycles -/
def cyc (c : ℕ) (N : Conn) (k : ℕ) (x : N.X (k + c)) (h : N.d (k + c) (k + c - 1) x = 0) :
    ((shift c).obj N).X k :=
  Subtype.mk (p := fun x => x ∈ part N c k) x (fun _ => h)

lemma val_cyc (x : N.X (k + c)) (h) : val (cyc c N k x h) = x := rfl

lemma same_of_homotopy (c : ℕ) {N N' : Conn} {f g : N ⟶ N'} (H : _root_.Homotopy f g) :
    SameOnHomotopy ((shift c).map f) ((shift c).map g) := by
  intro k z hz
  rw [cycle_iff] at hz
  refine ⟨up c N' k (H.hom (k + c) (k + 1 + c) (val z)), ?_⟩
  apply val_ext
  rw [val_d, val_sub, val_f, val_f, val_up]
  have h := ConcreteCategory.congr_hom (H.comm (k + c)) (val z)
  have h0 : (dNext (k + c) H.hom) (val z) = 0 := by
    change H.hom ((ComplexShape.down ℕ).next (k + c)) (k + c)
      (N.d (k + c) ((ComplexShape.down ℕ).next (k + c)) (val z)) = 0
    have : (ComplexShape.down ℕ).next (k + c) = k + c - 1 := by
      rcases Nat.eq_zero_or_pos (k + c) with h | h
      · rw [h]; exact ChainComplex.next_nat_zero
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        rw [hm]; exact ChainComplex.next_nat_succ m
    rw [this, hz, map_zero]
  have h1 : (prevD (k + c) H.hom) (val z) =
      N'.d (k + 1 + c) (k + c) (H.hom (k + c) (k + 1 + c) (val z)) := by
    rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (k + 1 + c) (k + c) by
      simp only [ComplexShape.down_Rel]; omega)]
    rfl
  have h2 : f.f (k + c) (val z) = (dNext (k + c) H.hom) (val z) + (prevD (k + c) H.hom) (val z)
      + g.f (k + c) (val z) := h
  rw [h2, h0, h1]
  abel

/-- excision at the level of complexes -/
lemma excisive (c : ℕ) {A B C D : Conn} {i : A ⟶ B} {j : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}
    (w : i ≫ u = j ≫ v) (hi : ∀ k, Function.Injective (i.f k))
    (h1 : ∀ k b c, u.f k b = v.f k c → ∃ a, i.f k a = b ∧ j.f k a = c)
    (h2 : ∀ k s, ∃ b c, s = u.f k b + v.f k c) :
    IsHomotopyPullback ((shift c).map i) ((shift c).map j) ((shift c).map u)
      ((shift c).map v) := by
  have cm : ∀ {K L : Conn} (f : K ⟶ L) (a b : ℕ) (x : K.X a),
      L.d a b (f.f a x) = f.f b (K.d a b x) :=
    fun f a b x => ConcreteCategory.congr_hom (f.comm a b) x
  have dd : ∀ (K : Conn) (a b e : ℕ) (x : K.X a), K.d b e (K.d a b x) = 0 :=
    fun K a b e x => ConcreteCategory.congr_hom (K.d_comp_d a b e) x
  refine ⟨by rw [← Functor.map_comp, w, Functor.map_comp], ?_, ?_⟩
  · intro k z hz l' m' n' e1 e2 e3
    replace e1 := congrArg val e1
    replace e3 := congrArg val e3
    rw [val_f, val_d] at e1
    rw [val_sub, val_sub, val_f, val_f, val_d, val_zero] at e3
    obtain ⟨β, γ, hn⟩ := h2 _ (val n')
    rw [hn, map_add, cm, cm] at e3
    obtain ⟨a, ha, _⟩ := h1 _ (val l' - B.d _ _ β) (val m' + C.d _ _ γ) (by
        rw [map_sub, map_add]
        rw [sub_eq_zero, sub_eq_iff_eq_add] at e3
        rw [sub_eq_iff_eq_add, e3]
        abel)
    refine ⟨up c A k a, ?_⟩
    apply val_ext
    rw [val_d, val_up]
    apply hi
    rw [e1, ← cm, ha, map_sub, dd, sub_zero]
  · intro k l m n hl hm hn
    rw [cycle_iff] at hl hm
    replace hn := congrArg val hn
    rw [val_d, val_sub, val_f, val_f] at hn
    obtain ⟨β, γ, hs⟩ := h2 _ (val n)
    rw [hs, map_add, cm, cm] at hn
    obtain ⟨a, ha, ha'⟩ := h1 _ (val l - B.d _ _ β) (val m + C.d _ _ γ) (by
        rw [map_sub, map_add, sub_eq_iff_eq_add]
        rw [eq_sub_iff_add_eq] at hn
        rw [← hn]
        abel)
    have hda : A.d (k + c) (k + c - 1) a = 0 := by
      apply hi
      rw [← cm, ha, map_sub, hl, dd, sub_zero, map_zero]
    refine ⟨cyc c A k a hda, up c B k β, up c C k (-γ), 0, ?_, ?_, ?_, ?_⟩
    · rw [cycle_iff, val_cyc]
      exact hda
    · apply val_ext
      rw [val_add, val_f, val_d, val_up, val_cyc, ha, sub_add_cancel]
    · apply val_ext
      rw [val_add, val_f, val_d, val_up, val_cyc, ha', map_neg]
      abel
    · apply val_ext
      rw [map_zero, sub_zero, val_sub, val_f, val_f, val_up, val_up, map_neg, hs]
      abel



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

instance : Epi qc := by
  rw [NatTrans.epi_iff_epi_app]
  rintro ⟨k⟩
  rw [epi_iff_surjective]
  exact qc_surj k.len

instance circle_finite : circle.Finite := SSet.finite_of_epi qc

instance torus_finite (m : ℕ) : (torus m).Finite := by
  induction m with
  | zero => exact inferInstanceAs ((Δ[0] : SSet.{0}).Finite)
  | succ m ih => exact inferInstanceAs ((torus m ⊗ circle).Finite)

instance : circle.HasDimensionLT 2 := SSet.hasDimensionLT_of_epi qc 2

lemma torus_dim (m : ℕ) : (torus m).HasDimensionLT (m + 1) := by
  induction m with
  | zero => exact inferInstanceAs ((Δ[0] : SSet.{0}).HasDimensionLT 1)
  | succ m ih =>
    have := ih
    exact SSet.hasDimensionLT_prod (torus m) circle (m + 1) 2 (m + 2)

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

/-- the top cup product cocycle on the torus -/
noncomputable def cup (m : ℕ) : (torus m) _⦋m⦌ → ℤ :=
  match m with
  | 0 => fun _ => 1
  | m + 1 => fun x =>
    cup m ((torus m).δ (Fin.last (m + 1)) (show (torus m ⊗ circle) _⦋m + 1⦌ from x).1) *
      lab (show (torus m ⊗ circle) _⦋m + 1⦌ from x).2 (Fin.last m).castSucc (Fin.last (m + 1))

lemma cup_succ (m : ℕ) (y : (torus m) _⦋m + 1⦌) (s : circle _⦋m + 1⦌) :
    cup (m + 1) (show (torus m ⊗ circle) _⦋m + 1⦌ from (y, s)) =
      cup m ((torus m).δ (Fin.last (m + 1)) y) * lab s (Fin.last m).castSucc (Fin.last (m + 1)) := rfl

lemma cup_cocycle (m : ℕ) (x : (torus m) _⦋m + 1⦌) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) * cup m ((torus m).δ i x) = 0 := by
  induction m with
  | zero => simp [cup, Fin.sum_univ_succ]
  | succ m ih =>
    obtain ⟨y, s⟩ : (torus m ⊗ circle) _⦋m + 2⦌ := x
    have hδ : ∀ i : Fin (m + 3), cup (m + 1) ((torus (m + 1)).δ i
        (show (torus m ⊗ circle) _⦋m + 2⦌ from (y, s))) =
        cup m ((torus m).δ (Fin.last (m + 1)) ((torus m).δ i y)) *
          lab (circle.δ i s) (Fin.last m).castSucc (Fin.last (m + 1)) := fun i => rfl
    have hih := ih ((torus m).δ (Fin.last (m + 2)) y)
    have hdd : ∀ i : Fin (m + 2), (torus m).δ (Fin.last (m + 1)) ((torus m).δ i.castSucc y) =
        (torus m).δ i ((torus m).δ (Fin.last (m + 2)) y) := fun i =>
      (ConcreteCategory.congr_hom ((torus m).δ_comp_δ (Fin.le_last i)) y).symm
    change ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) * cup (m + 1) ((torus (m + 1)).δ i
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
        (cup m ((torus m).δ i.castSucc ((torus m).δ (Fin.last (m + 2)) y)) *
          lab s (Fin.last (m + 1)).castSucc (Fin.last (m + 2))) =
        (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.castSucc : ℕ) *
          cup m ((torus m).δ i.castSucc ((torus m).δ (Fin.last (m + 2)) y))) *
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

lemma cup_wind (m : ℕ) (i : Fin (m + 1)) (x : (torus m) _⦋m⦌) :
    cup (m + 1) ((wind (torus m)).toSimplicialObjectHomotopy.h i x) =
      if i = Fin.last m then cup m x else 0 := by
  rw [wind_h]
  refine (cup_succ m _ _).trans ?_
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
    ((wind (torus m)).chainComplexMap Z).hom m (m + 1) ≫ cof (X := torus m ⊗ circle) (cup (m + 1)) =
      -((-1 : ℤ) ^ m • cof (cup m)) := by
  have e : ((wind (torus m)).chainComplexMap Z).hom m (m + 1) =
    -∑ k : Fin (m + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      ((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ m
  rw [e]
  apply SSet.chainComplex_hom_ext
  intro x
  have h1 : ∀ k : Fin (m + 1), (torus m).ιChainComplex (R := Z) x ≫
      (((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k ≫
        cof (X := torus m ⊗ circle) (cup (m + 1))) =
      (if k = Fin.last m then cup m x else 0) • 𝟙 Z := by
    intro k
    have h2 : (torus m).ιChainComplex (R := Z) x ≫
      ((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k =
      (torus m ⊗ circle).ιChainComplex (R := Z)
        ((wind (torus m)).toSimplicialObjectHomotopy.h k x) := by
      exact (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
      ((ι_cof _ _).trans ?_))
    rw [cup_wind]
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
    (z ≫ cof (cup m) = 𝟙 Z ∨ z ≫ cof (cup m) = -𝟙 Z) := by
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
    · have e : (z ≫ H.hom m (m + 1)) ≫ cof (X := torus (m + 1)) (cup (m + 1)) =
          -((-1 : ℤ) ^ m • (z ≫ cof (cup m))) := by
        refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (wind_hom_cof m)).trans ?_)
        rw [Preadditive.comp_neg, Preadditive.comp_zsmul]
      have e' := e
      rcases neg_one_pow_eq_or ℤ m with hs | hs <;> rcases h with h | h <;>
        rw [hs, h] at e' <;> simp at e'
      · exact Or.inr e'
      · exact Or.inl e'
      · exact Or.inl e'
      · exact Or.inr e'

lemma nonboundary_aux {C N : Conn} (tn : C ⟶ N) (fr : N ⟶ C) (H : _root_.Homotopy (tn ≫ fr) (𝟙 C))
    (m : ℕ) (φ : C.X m ⟶ Z) (hd : C.d (m + 1) m ≫ φ = 0) (z : Z ⟶ C.X m)
    (hz : ∀ j, z ≫ C.d m j = 0) (h : z ≫ φ = 𝟙 Z ∨ z ≫ φ = -𝟙 Z) :
    ∃ x : N.X m, (∀ j, N.d m j x = 0) ∧ ∀ w : N.X (m + 1), N.d (m + 1) m w ≠ x := by
  refine ⟨(z ≫ tn.f m) (1 : ℤ), fun j => ?_, fun w hw => ?_⟩
  · have h1 : (z ≫ tn.f m) ≫ N.d m j = 0 := by
      rw [Category.assoc, tn.comm, ← Category.assoc, hz, zero_comp]
    exact ConcreteCategory.congr_hom h1 (1 : ℤ)
  · have hc := H.comm m
    rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (m + 1) m by simp)] at hc
    have hn : z ≫ dNext m H.hom = 0 := by
      change z ≫ (C.d m _ ≫ H.hom _ m) = 0
      rw [← Category.assoc, hz, zero_comp]
    have h1 : (z ≫ tn.f m) ≫ fr.f m ≫ φ = z ≫ φ := by
      have hc' : tn.f m ≫ fr.f m = dNext m H.hom + H.hom m (m + 1) ≫
        C.d (m + 1) m + 𝟙 _ := hc
      have : (z ≫ tn.f m) ≫ fr.f m ≫ φ = z ≫ (tn.f m ≫ fr.f m) ≫ φ := by
        simp only [Category.assoc]
      rw [this, hc', Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add,
        Preadditive.comp_add, ← Category.assoc z, hn, zero_comp, zero_add,
        Category.assoc (H.hom m (m + 1)), hd,
        comp_zero, comp_zero, zero_add, Category.id_comp]
    have h3 : N.d (m + 1) m ≫ fr.f m ≫ φ = 0 := by
      rw [← Category.assoc, ← fr.comm, Category.assoc, hd, comp_zero]
    have h2 : (fr.f m ≫ φ) ((z ≫ tn.f m) (1 : ℤ)) = 0 := by
      rw [← hw]
      exact ConcreteCategory.congr_hom h3 w
    have h4 : (z ≫ φ) (1 : ℤ) = (0 : ℤ) :=
      (ConcreteCategory.congr_hom h1 (1 : ℤ)).symm.trans h2
    rcases h with h | h
    · rw [h] at h4
      exact one_ne_zero (α := ℤ) h4
    · rw [h] at h4
      exact neg_ne_zero.2 (one_ne_zero (α := ℤ)) h4

lemma nonboundary (m : ℕ) : ∃ x : (NC (torus m)).X m, (∀ j, (NC (torus m)).d m j x = 0) ∧
    ∀ w : (NC (torus m)).X (m + 1), (NC (torus m)).d (m + 1) m w ≠ x := by
  obtain ⟨z, hz, h⟩ := fund m
  exact nonboundary_aux _ _
    ((torus m).homotopyEquivNormalizedChainComplex Z).homotopyHomInvId m (cof (cup m))
    (d_cof (cup m) (cup_cocycle m)) z hz h

end S402190

theorem OMA.solution : type_of% @OMA.S_mo_402190.main := by
  intro n hn
  have zero_case : ∀ X : SSet.{0}, X.HasDimensionLT (n + 1) →
      OMA.S_mo_402190.Contractible ((OMA.S_mo_402190.F (n + 1)).obj X) := by
    intro X hX k z _
    refine ⟨0, ?_⟩
    rw [map_zero]
    apply S402190.val_ext
    have h : Limits.IsZero ((X.normalizedChainComplex S402190.Z).X (k + (n + 1))) :=
      X.isZero_normalizedChainComplex_X_of_hasDimensionLT _ (k + (n + 1)) (n + 1) (by omega)
    have := AddCommGrpCat.subsingleton_of_isZero h
    exact @Subsingleton.elim _ this _ _
  refine ⟨fun X Y f g ⟨H⟩ => ?_, ?_, fun A B C D i j u v hi h => ?_, ⟨S402190.torus_finite n, ?_⟩,
    S402190.torus_finite (n + 1), fun hc => ?_⟩
  · obtain ⟨H'⟩ := S402190.homotopic_N H
    exact S402190.same_of_homotopy (n + 1) H'
  · have : (Δ[0] : SSet.{0}).HasDimensionLT 1 := inferInstance
    exact zero_case _ (SSet.hasDimensionLT_of_le _ 1 (n + 1) (by omega))
  · have hi' := hi
    have hp := fun k => S402190.isPushout_N h k
    refine S402190.excisive (n + 1) ?_ (fun k => ?_) (fun k => (S402190.ab_square (hp k)).1)
      (fun k => (S402190.ab_square (hp k)).2)
    · ext k : 1
      exact (hp k).w
    · have := S402190.mono_N i k
      exact (AddCommGrpCat.mono_iff_injective _).1 this
  · exact zero_case _ (S402190.torus_dim n)
  · have key : ∀ a b : ℕ, a = n + 1 → b = n + 1 + 1 →
        ∃ x : (S402190.NC (OMA.S_mo_402190.torus (n + 1))).X a,
          (∀ j, (S402190.NC (OMA.S_mo_402190.torus (n + 1))).d a j x = 0) ∧
          ∀ w : (S402190.NC (OMA.S_mo_402190.torus (n + 1))).X b,
            (S402190.NC (OMA.S_mo_402190.torus (n + 1))).d b a w ≠ x := by
      rintro _ _ rfl rfl
      exact S402190.nonboundary (n + 1)
    obtain ⟨x, hx, hw⟩ := key (0 + (n + 1)) (0 + 1 + (n + 1)) (by omega) (by omega)
    obtain ⟨w, h⟩ := hc 0 (S402190.cyc (n + 1) _ 0 x (hx _)) ((S402190.cycle_iff _).2 (hx _))
    apply hw (S402190.val w)
    have h' := congrArg S402190.val h
    exact (S402190.val_d w).symm.trans h'
