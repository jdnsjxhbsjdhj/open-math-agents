import OMAStatements.S_mo_152048

open OMA.S_mo_152048

namespace OMA
universe u v
variable {O : Type u} {S : O → O → O → Prop} {G : Type v} [AddCommGroup G]

private theorem rel (a b c : O) (h : S a b c) : cl O S b = cl O S a + cl O S c := by
  apply sub_eq_zero.mp
  rw [← sub_sub]
  change (QuotientAddGroup.mk' (k0Rel O S)) (_ - _ - _) = 0
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨a,b,c,h,rfl⟩)

private noncomputable def lift (f : O → G) (hf : ∀ a b c, S a b c → f b = f a + f c) :
    K0 O S →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨a,b,c,h,rfl⟩
    simp [hf a b c h])

private theorem lift_cl (f : O → G) (hf : ∀ a b c, S a b c → f b = f a + f c) (a : O) :
    lift f hf (cl O S a) = f a := by
  exact (QuotientAddGroup.lift_mk' (k0Rel O S) _ (FreeAbelianGroup.of a)).trans (FreeAbelianGroup.lift_apply_of f a)

private theorem hom_ext {f g : K0 O S →+ G} (h : ∀ a, f (cl O S a) = g (cl O S a)) : f = g := by
  have eq : f.comp (QuotientAddGroup.mk' _) = g.comp (QuotientAddGroup.mk' (k0Rel O S)) :=
    FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (k0Rel O S) x
  exact DFunLike.congr_fun eq y

private theorem extend {f g : K0 O S → G}
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (h : ∀ a, f (cl O S a) = g (cl O S a)) (x : K0 O S) : f x = g x :=
  DFunLike.congr_fun (hom_ext (f := AddMonoidHom.mk' f hf) (g := AddMonoidHom.mk' g hg) h) x

private noncomputable def product (m : O → O → O) (h : IsBiExact O S m) :
    K0 O S →+ (K0 O S →+ K0 O S) :=
  lift (fun a => lift (fun b => cl O S (m a b)) (fun b c d e => rel _ _ _ (h.2 a b c d e)))
    (fun a b c e => hom_ext (fun d => by
      simp only [AddMonoidHom.add_apply, lift_cl]
      exact rel _ _ _ (h.1 a b c d e)))

private theorem product_cl (m : O → O → O) (h : IsBiExact O S m) (a b : O) :
    product m h (cl O S a) (cl O S b) = cl O S (m a b) := by
  simp only [product, lift_cl]

private theorem build (m : O → O → O) (e : O) (h : IsBiExact O S m)
    (ha : ∀ a b c, cl O S (m (m a b) c) = cl O S (m a (m b c)))
    (hl : ∀ a, cl O S (m e a) = cl O S a) (hr : ∀ a, cl O S (m a e) = cl O S a) :
    ∃ R : Ring (K0 O S),
      R.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel O S) ∧
      R.one = cl O S e ∧ ∀ a b, R.mul (cl O S a) (cl O S b) = cl O S (m a b) := by
  let p := product m h
  have pc := product_cl m h
  have left (x y z : K0 O S) : p x (y+z) = p x y + p x z := map_add (p x) y z
  have right (x y z : K0 O S) : p (x+y) z = p x z + p y z := by simp [map_add]
  refine ⟨{ (inferInstance : AddCommGroup (K0 O S)) with
    mul := fun x y => p x y
    one := cl O S e
    left_distrib := left
    right_distrib := right
    zero_mul := fun x => by change p 0 x = 0; simp
    mul_zero := fun x => map_zero (p x)
    one_mul := extend (left _) (fun _ _ => rfl) (fun a => (pc e a).trans (hl a))
    mul_one := extend (fun x y => right x y _) (fun _ _ => rfl) (fun a => (pc a e).trans (hr a))
    mul_assoc := ?_ }, rfl, rfl, pc⟩
  change ∀ x y z, p (p x y) z = p x (p y z)
  intro x y z
  refine extend (f := fun a => p (p a y) z) (g := fun a => p a (p y z)) (fun a b => by simp only [right]) (fun a b => right a b _) (fun a => ?_) x
  refine extend (f := fun b => p (p (cl O S a) b) z) (g := fun b => p (cl O S a) (p b z)) (fun b c => by simp only [left, right]) (fun b c => by simp only [right, left]) (fun b => ?_) y
  refine extend (f := fun c => p (p (cl O S a) (cl O S b)) c)
    (g := fun c => p (cl O S a) (p (cl O S b) c)) (left _)
    (fun c d => (congrArg (p (cl O S a)) (left _ c d)).trans (left _ _ _)) (fun c => ?_) z
  simpa only [p, product_cl] using ha a b c

private theorem mulLaws (R : Ring (K0 O S))
    (hR : R.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel O S)) :
    let plus := @Add.add _ (QuotientAddGroup.Quotient.addCommGroup (k0Rel O S)).toAdd
    (∀ x y z, R.mul (plus x y) z = plus (R.mul x z) (R.mul y z)) ∧
    (∀ x y z, R.mul x (plus y z) = plus (R.mul x y) (R.mul x z)) := by
  dsimp only
  have ha := congrArg (fun g : AddCommGroup (K0 O S) => @Add.add _ g.toAdd) hR
  exact ⟨by rw [← ha]; exact R.right_distrib, by rw [← ha]; exact R.left_distrib⟩

private theorem quotientHomAdd {P : Type u} {T : P → P → P → Prop}
    (f : K0 O S →+ K0 P T) (a b : K0 O S) :
    f (a+b) = f a + f b := map_add f a b

private theorem quotientHomZero {P : Type u} {T : P → P → P → Prop}
    (f : K0 O S →+ K0 P T) : f 0 = 0 := map_zero f

private theorem functorial {P : Type u} {T : P → P → P → Prop}
    (R : Ring (K0 O S)) (U : Ring (K0 P T))
    (hR : R.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel O S))
    (hU : U.toAddCommGroup = QuotientAddGroup.Quotient.addCommGroup (k0Rel P T))
    (m : O → O → O) (n : P → P → P) (e : O) (d : P)
    (he : R.one = cl O S e) (hm : ∀ a b, R.mul (cl O S a) (cl O S b) = cl O S (m a b))
    (hd : U.one = cl P T d) (hn : ∀ a b, U.mul (cl P T a) (cl P T b) = cl P T (n a b))
    (F : O → P) (hF : ∀ a b c, S a b c → T (F a) (F b) (F c))
    (h1 : cl P T (F e) = cl P T d)
    (h2 : ∀ a b, cl P T (F (m a b)) = cl P T (n (F a) (F b))) :
    ∃! f : @RingHom _ _ R.toNonAssocSemiring U.toNonAssocSemiring,
      ∀ a, f (cl O S a) = cl P T (F a) := by
  let f := lift (fun a => cl P T (F a)) (fun a b c h => rel _ _ _ (hF a b c h))
  have fc (a : O) : f (cl O S a) = cl P T (F a) := lift_cl _ _ _
  have ha := congrArg (fun g : AddCommGroup (K0 O S) => @Add.add _ g.toAdd) hR
  have hb := congrArg (fun g : AddCommGroup (K0 P T) => @Add.add _ g.toAdd) hU
  have hza := congrArg (fun g : AddCommGroup (K0 O S) => @Zero.zero _ g.toZero) hR
  have hzb := congrArg (fun g : AddCommGroup (K0 P T) => @Zero.zero _ g.toZero) hU
  have fa := quotientHomAdd f
  have fz := quotientHomZero f
  have mul_eq (x y : K0 O S) : f (R.mul x y) = U.mul (f x) (f y) := by
    refine extend (f := fun a => f (R.mul a y)) (g := fun a => U.mul (f a) (f y))
      (fun a b => (congrArg (fun t => f t) ((mulLaws R hR).1 a b y)).trans (fa _ _))
      (fun a b => (congrArg (fun t => U.mul t (f y)) (fa a b)).trans ((mulLaws U hU).1 _ _ _)) (fun a => ?_) x
    refine extend (f := fun b => f (R.mul (cl O S a) b)) (g := fun b => U.mul (f (cl O S a)) (f b))
      (fun b c => (congrArg (fun t => f t) ((mulLaws R hR).2 (cl O S a) b c)).trans (fa _ _))
      (fun b c => (congrArg (U.mul (f (cl O S a))) (fa b c)).trans ((mulLaws U hU).2 _ _ _)) (fun b => ?_) y
    simpa only [hm, fc, hn] using h2 a b
  refine ⟨{ toFun := f
            map_one' := by change f R.one = U.one; rw [he, hd, fc, h1]
            map_mul' := mul_eq
            map_zero' := by change f R.zero = U.zero; rw [hza, hzb]; exact fz
            map_add' := fun x y => by change f (R.add x y) = U.add (f x) (f y); rw [ha, hb]; exact fa x y },
    fc, ?_⟩
  intro g hg
  apply DFunLike.ext
  intro x
  change g x = f x
  exact extend (f := fun a => g a) (g := f) (fun a b => by
    have eq := g.map_add' a b
    change g (R.add a b) = U.add (g a) (g b) at eq
    rw [ha, hb] at eq
    exact eq) fa (fun a => (hg a).trans (fc a).symm) x

private noncomputable def addClass (A : Type u) [AddMonoid A] :
    A →+ K0 A (fun a b c => b = a + c) :=
  AddMonoidHom.mk' (cl A _) (fun a b => rel _ _ _ rfl)

private noncomputable def realize {f : K0 O S →+ G} (g : G →+ K0 O S)
    (hl : ∀ a, g (f (cl O S a)) = cl O S a) (hr : ∀ z, f (g z) = z) :
    K0 O S ≃+ G :=
  AddEquiv.ofBijective f ⟨(show Function.LeftInverse g f from fun x =>
    DFunLike.congr_fun (hom_ext (f := g.comp f) (g := AddMonoidHom.id _) hl) x).injective,
    fun z => ⟨g z, hr z⟩⟩

private noncomputable def transport {B : Type v} [Ring B] (e : K0 O S ≃+ B) : Ring (K0 O S) := by
  let p (x y : K0 O S) := e.symm (e x * e y)
  have hp (x y : K0 O S) : e (p x y) = e x * e y := e.apply_symm_apply _
  exact { (inferInstance : AddCommGroup (K0 O S)) with
    mul := p
    one := e.symm 1
    mul_assoc := fun a b c => e.injective (by
      change e (p (p a b) c) = e (p a (p b c))
      simp only [hp, mul_assoc])
    one_mul := fun a => e.injective (by
      change e (p (e.symm 1) a) = e a
      simp [hp])
    mul_one := fun a => e.injective (by
      change e (p a (e.symm 1)) = e a
      simp [hp])
    zero_mul := fun a => e.injective (by
      change e (p 0 a) = e 0
      simp [hp])
    mul_zero := fun a => e.injective (by
      change e (p a 0) = e 0
      simp [hp])
    left_distrib := fun a b c => e.injective (by
      change e (p a (b+c)) = e (p a b + p a c)
      simp [hp, mul_add])
    right_distrib := fun a b c => e.injective (by
      change e (p (a+b) c) = e (p a c + p b c)
      simp [hp, add_mul]) }

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_152048.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro O S
    refine ⟨rel, ?_, ?_⟩
    · intro G _ f hf
      exact ⟨lift f hf, lift_cl f hf, fun g hg => hom_ext (fun a => (hg a).trans (lift_cl f hf a).symm)⟩
    · intro f g h
      exact hom_ext (fun a => hom_ext (h a))
  · intro O S m e h ha hl hr
    obtain ⟨R, hR, he, hm⟩ := build m e h ha hl hr
    refine ⟨R, hR, he, hm, ?_, ?_⟩
    · intro T hT _ ht
      intro x y
      refine extend (f := fun a => T.mul a y) (g := fun a => R.mul a y)
        (fun a b => (mulLaws T hT).1 a b y) (fun a b => (mulLaws R hR).1 a b y) (fun a => ?_) x
      exact extend (f := T.mul (cl O S a)) (g := R.mul (cl O S a))
        ((mulLaws T hT).2 _) ((mulLaws R hR).2 _) (fun b => (ht a b).trans (hm a b).symm) y
    · intro hc x y
      refine extend (f := fun a => R.mul a y) (g := fun a => R.mul y a) (fun a b => (mulLaws R hR).1 a b y) ((mulLaws R hR).2 y) (fun a => ?_) x
      exact extend (f := R.mul (cl O S a)) (g := fun b => R.mul b (cl O S a))
        ((mulLaws R hR).2 _) (fun b c => (mulLaws R hR).1 b c _)
        (fun b => by rw [hm, hm, hc]) y
  · intro O P S T R U m n e d hR hU he hm hd hn F hF h1 h2
    exact functorial R U hR hU m n e d he hm hd hn F hF h1 h2
  · let S := fun a b c : ℕ => b = a + c
    let f : K0 ℕ S →+ ℤ := lift (fun n : ℕ => (n : ℤ)) (fun a b c h => by exact_mod_cast h)
    let g : ℤ →+ K0 ℕ S := AddMonoidHom.mk' (fun z => z • cl ℕ S 1) (fun a b => add_zsmul _ _ _)
    have fc (n : ℕ) : f (cl ℕ S n) = n := lift_cl _ _ _
    let e := realize g (f := f) (fun n => by
      rw [fc]
      change (n : ℤ) • cl ℕ S 1 = addClass ℕ n
      rw [natCast_zsmul, ← show addClass ℕ 1 = cl ℕ S 1 from rfl, ← map_nsmul]
      simp) (fun z => by
      change f (z • cl ℕ S 1) = z
      rw [map_zsmul, fc]
      simp)
    have ec (n : ℕ) : e (cl ℕ S n) = n := fc n
    have hm (x y : K0 ℕ S) : e ((transport e).mul x y) = e x * e y := e.apply_symm_apply _
    refine ⟨transport e, e, rfl, e.injective ((e.apply_symm_apply 1).trans (ec 1).symm), ?_, ec, hm⟩
    intro a b
    apply e.injective
    change e ((transport e).mul (cl ℕ S a) (cl ℕ S b)) = e (cl ℕ S (a*b))
    rw [hm, ec, ec, ec, Nat.cast_mul]
  · let A := ℕ × ℕ
    let S := fun a b c : A => b.1 = a.1 + c.1 ∧ b.2 = a.2 + c.2
    let f : K0 A S →+ RepC2 := lift (fun p : A => ⟨p.1, p.2⟩) (fun a b c h => by
      change RepC2.mk b.1 b.2 = RepC2.mk (↑a.1 + ↑c.1) (↑a.2 + ↑c.2)
      exact congrArg₂ RepC2.mk (by exact_mod_cast h.1) (by exact_mod_cast h.2))
    let g : RepC2 →+ K0 A S := AddMonoidHom.mk'
      (fun z => z.even • cl A S (1,0) + z.odd • cl A S (0,1)) (fun a b => by
        change (a.even+b.even) • _ + (a.odd+b.odd) • _ = _
        simp only [add_zsmul]
        ac_rfl)
    have fc (p : A) : f (cl A S p) = ⟨p.1, p.2⟩ := lift_cl _ _ _
    let ac : A →+ K0 A S := AddMonoidHom.mk' (cl A S) (fun a b => rel _ _ _ ⟨rfl,rfl⟩)
    let even : RepC2 →+ ℤ := AddMonoidHom.mk' RepC2.even (fun _ _ => rfl)
    let odd : RepC2 →+ ℤ := AddMonoidHom.mk' RepC2.odd (fun _ _ => rfl)
    let e := realize g (f := f) (fun p => by
      rw [fc]
      change (p.1 : ℤ) • ac (1,0) + (p.2 : ℤ) • ac (0,1) = ac p
      rw [natCast_zsmul, natCast_zsmul, ← map_nsmul, ← map_nsmul, ← map_add]
      congr 1
      apply Prod.ext
      · change p.1 • (1 : ℕ) + p.2 • 0 = p.1
        simp
      · change p.1 • (0 : ℕ) + p.2 • 1 = p.2
        simp) (fun z => by
      change f (z.even • cl A S (1,0) + z.odd • cl A S (0,1)) = z
      rw [map_add, map_zsmul, map_zsmul, fc, fc]
      have aux (a b : RepC2) (h₁ : even a = even b) (h₂ : odd a = odd b) : a = b := by
        cases a; cases b
        exact congrArg₂ RepC2.mk h₁ h₂
      apply aux <;> simp only [map_add, map_zsmul, Int.natCast_zero, Int.natCast_one]
      · change z.even • (1 : ℤ) + z.odd • 0 = z.even
        simp
      · change z.even • (0 : ℤ) + z.odd • 1 = z.odd
        simp)
    have ec (p : A) : e (cl A S p) = ⟨p.1, p.2⟩ := fc p
    have hm (x y : K0 A S) : e ((transport e).mul x y) = e x * e y := e.apply_symm_apply _
    refine ⟨transport e, e, rfl, e.injective ((e.apply_symm_apply 1).trans (ec (1,0)).symm), ?_, ec, hm⟩
    intro p q
    apply e.injective
    rw [hm, ec, ec, ec]
    change RepC2.mk _ _ = RepC2.mk _ _
    push_cast
    rfl
