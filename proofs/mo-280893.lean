import OMAStatements.S_mo_280893
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_280893
universe u v

theorem hom_ext' {C : Type u} [Category.{v} C] {G : C} {X Y : CosliceObj G}
    (f g : CosliceHom X Y) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem hom_ext {C : Type u} [Category.{v} C] {G : C} {X Y : CosliceObj G} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := hom_ext' f g h

theorem retr {C : Type u} [Category.{v} C] {G : C} {A B A' B' : CosliceObj G}
    {f : A ⟶ B} {g : A' ⟶ B'} (h : IsRetract f g) : IsRetract f.hom g.hom := by
  obtain ⟨iA, rA, iB, rB, h1, h2, h3, h4⟩ := h
  exact ⟨iA.hom, rA.hom, iB.hom, rB.hom, congrArg CosliceHom.hom h1, congrArg CosliceHom.hom h2,
    congrArg CosliceHom.hom h3, congrArg CosliceHom.hom h4⟩

theorem llp {C : Type u} [Category.{v} C] {G : C} {A B X Y : CosliceObj G}
    {l : A ⟶ B} {r : X ⟶ Y} (h : LLP l.hom r.hom) : LLP l r := by
  intro a b hab
  obtain ⟨k, h1, h2⟩ := h a.hom b.hom (congrArg CosliceHom.hom hab)
  exact ⟨⟨k, by rw [← l.w, Category.assoc, h1, a.w]⟩, hom_ext h1, hom_ext h2⟩

theorem model {C : Type u} [Category.{v} C] (G : C)
    (W Cof Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop) (M : IsModelStructure W Cof Fib) :
    IsModelStructure (createdClass (G := G) W) (createdClass (G := G) Cof)
      (createdClass (G := G) Fib) where
  two_of_three_comp f g := M.two_of_three_comp f.hom g.hom
  two_of_three_left f g := M.two_of_three_left f.hom g.hom
  two_of_three_right f g := M.two_of_three_right f.hom g.hom
  retract_W h := M.retract_W (retr h)
  retract_Cof h := M.retract_Cof (retr h)
  retract_Fib h := M.retract_Fib (retr h)
  lift_cof_acfib l r h1 h2 h3 := llp (M.lift_cof_acfib l.hom r.hom h1 h2 h3)
  lift_accof_fib l r h1 h2 h3 := llp (M.lift_accof_fib l.hom r.hom h1 h2 h3)
  factor_cof_acfib {X Y} f := by
    obtain ⟨Z, i, p, h, h'⟩ := M.factor_cof_acfib f.hom
    exact ⟨⟨Z, X.hom ≫ i⟩, ⟨i, rfl⟩, ⟨p, by rw [Category.assoc, h, f.w]⟩, hom_ext h, h'⟩
  factor_accof_fib {X Y} f := by
    obtain ⟨Z, i, p, h, h'⟩ := M.factor_accof_fib f.hom
    exact ⟨⟨Z, X.hom ≫ i⟩, ⟨i, rfl⟩, ⟨p, by rw [Category.assoc, h, f.w]⟩, hom_ext h, h'⟩

theorem univ {G A : Type u} [Group G] [CommGroup A] (g : G →* A) :
    ∃! h : AbGrp G →* A, h.comp (QuotientGroup.mk' (commutator G)) = g := by
  refine ⟨QuotientGroup.lift (commutator G) g (Abelianization.commutator_subset_ker g), ?_, ?_⟩
  · ext x; rfl
  · intro h hh
    ext x
    exact DFunLike.congr_fun hh x

theorem iso {G H : Type u} [Group G] [Group H] (f : G →* H) :
    Nonempty (AbGrp (H ⧸ Subgroup.normalClosure (Set.range f)) ≃* (AbGrp H ⧸ (abMap f).range)) := by
  let K := Subgroup.normalClosure (Set.range f)
  let q : H →* (AbGrp H ⧸ (abMap f).range) :=
    (QuotientGroup.mk' (abMap f).range).comp (QuotientGroup.mk' (commutator H))
  have hq : K ≤ q.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    exact (QuotientGroup.eq_one_iff _).2 ⟨(QuotientGroup.mk x : AbGrp G), rfl⟩
  let q1 : H ⧸ K →* (AbGrp H ⧸ (abMap f).range) := QuotientGroup.lift K q hq
  obtain ⟨F, hF, -⟩ := univ q1
  let r : AbGrp H →* AbGrp (H ⧸ K) := abMap (QuotientGroup.mk' K)
  have hr : (abMap f).range ≤ r.ker := by
    rintro _ ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H x =>
      have h1 : (QuotientGroup.mk (f x) : H ⧸ K) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨x, rfl⟩)
      change (QuotientGroup.mk (QuotientGroup.mk (f x) : H ⧸ K) : AbGrp (H ⧸ K)) = 1
      rw [h1]; rfl
  let R : (AbGrp H ⧸ (abMap f).range) →* AbGrp (H ⧸ K) := QuotientGroup.lift _ r hr
  have hF' : ∀ x : H ⧸ K, F (QuotientGroup.mk x) = q1 x := fun x => DFunLike.congr_fun hF x
  refine ⟨MulEquiv.mk ⟨F, R, ?_, ?_⟩ F.map_mul⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction x using QuotientGroup.induction_on with
      | H x => rw [hF']; rfl
  · intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      induction x using QuotientGroup.induction_on with
      | H x => exact hF' _

theorem mk0 {A : ChainCx.{u}} {n : ℕ} (z : (A.d n).ker) :
    (QuotientAddGroup.mk z : Homol A n) = 0 ↔ ∃ y, A.d (n + 1) y = z.1 :=
  QuotientAddGroup.eq_zero_iff z

theorem mkeq {A : ChainCx.{u}} {n : ℕ} (z w : (A.d n).ker) (y : A.X (n + 2))
    (h : A.d (n + 1) y = w.1 - z.1) :
    (QuotientAddGroup.mk z : Homol A n) = QuotientAddGroup.mk w := by
  refine QuotientAddGroup.eq.2 ⟨y, h.trans ?_⟩
  change _ = -z.1 + w.1
  abel

variable {A B : ChainCx.{u}} (φ : ChainMap A B) (n : ℕ)

theorem ex1 : (coneInclHomol φ n).ker = (homolMap φ (n + 1)).range := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨b, hb⟩ := z
    constructor
    · intro h
      obtain ⟨⟨a', b'⟩, h⟩ := (mk0 _).1 h
      have h1 : -A.d (n + 1) a' = 0 := congrArg Prod.fst h
      have h2 : φ.f (n + 2) a' + B.d (n + 2) b' = b := congrArg Prod.snd h
      refine ⟨QuotientAddGroup.mk ⟨a', neg_eq_zero.1 h1⟩, ?_⟩
      refine mkeq _ _ b' ?_
      change B.d (n + 2) b' = b - φ.f (n + 2) a'
      rw [← h2]; abel
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using QuotientAddGroup.induction_on with
      | H a =>
        obtain ⟨a, ha⟩ := a
        refine (mk0 _).2 ⟨(a, 0), ?_⟩
        apply Prod.ext
        · change -A.d (n + 1) a = 0
          rw [show A.d (n + 1) a = 0 from ha, neg_zero]
        · change φ.f (n + 2) a + B.d (n + 2) 0 = φ.f (n + 2) a
          rw [map_zero, add_zero]

theorem ex2 : (coneDelta φ n).ker = (coneInclHomol φ n).range := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨⟨a, b⟩, hb⟩ := z
    have hb2 : φ.f (n + 1) a + B.d (n + 1) b = 0 := congrArg Prod.snd hb
    constructor
    · intro h
      obtain ⟨a', h⟩ := (mk0 _).1 h
      change A.d (n + 1) a' = a at h
      refine ⟨QuotientAddGroup.mk ⟨b + φ.f (n + 2) a', ?_⟩, ?_⟩
      · change B.d (n + 1) (b + φ.f (n + 2) a') = 0
        rw [map_add, φ.comm, h]
        exact (add_comm _ _).trans hb2
      · refine mkeq _ _ (-a', 0) ?_
        apply Prod.ext
        · change -A.d (n + 1) (-a') = a - 0
          rw [map_neg, h, neg_neg, sub_zero]
        · change φ.f (n + 2) (-a') + B.d (n + 2) 0 = b - (b + φ.f (n + 2) a')
          rw [map_neg, map_zero]; abel
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using QuotientAddGroup.induction_on with
      | H c => exact (mk0 _).2 ⟨0, map_zero _⟩

theorem ex3 : (homolMap φ n).ker = (coneDelta φ n).range := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨a, ha⟩ := z
    constructor
    · intro h
      obtain ⟨b, h⟩ := (mk0 _).1 h
      change B.d (n + 1) b = φ.f (n + 1) a at h
      refine ⟨QuotientAddGroup.mk ⟨(a, -b), ?_⟩, rfl⟩
      apply Prod.ext
      · change -A.d n a = 0
        rw [show A.d n a = 0 from ha, neg_zero]
      · change φ.f (n + 1) a + B.d (n + 1) (-b) = 0
        rw [map_neg, h, add_neg_cancel]
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using QuotientAddGroup.induction_on with
      | H c =>
        obtain ⟨⟨a, b⟩, hb⟩ := c
        have hb2 : φ.f (n + 1) a + B.d (n + 1) b = 0 := congrArg Prod.snd hb
        refine (mk0 _).2 ⟨-b, ?_⟩
        change B.d (n + 1) (-b) = φ.f (n + 1) a
        rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hb2).symm

end OMA_Helpers

open OMA_Helpers OMA.S_mo_280893 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_280893.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ G T toT uniqT W Cof Fib M
    refine ⟨model G W Cof Fib M, fun X => Iff.rfl, fun X => Iff.rfl, fun X => ⟨?_, ?_⟩⟩
    · refine ⟨cosliceFromInit X, rfl, fun g _ => hom_ext ?_⟩
      exact (Category.id_comp _).symm.trans g.w
    · exact ⟨cosliceToTerm toT uniqT X, rfl, fun g _ => hom_ext (uniqT _ _)⟩
  · intro G H _ _ f
    exact ⟨fun g => univ g, iso f⟩
  · intro A B φ n
    refine ⟨fun b h => congrArg Prod.snd h, fun a => ⟨(a, 0), rfl⟩, ?_, ex1 φ n, ex2 φ n, ex3 φ n⟩
    rintro ⟨a, b⟩
    constructor
    · intro h
      exact ⟨b, Prod.ext (Eq.symm h) rfl⟩
    · rintro ⟨c, h⟩
      exact (congrArg Prod.fst h).symm
