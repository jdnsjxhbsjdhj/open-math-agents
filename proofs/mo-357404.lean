import OMAStatements.S_mo_357404

namespace OMA.S_mo_357404.Sol8

open CategoryTheory Limits

theorem part1 {A : Type*} [Category A] [Preadditive A] {P : Type*} [Category P] [Preadditive P]
    {Q : Type*} [Category Q] [Preadditive Q]
    {EA EP EQ : Type} [AddCommGroup EA] [AddCommGroup EP] [AddCommGroup EQ] (tA : Trace A EA)
    (tP : Trace P EP) (tQ : Trace Q EQ)
    (res : A ⥤ P) (push : A ⥤ Q) (resE : EA →+ EP) (pushE : EA →+ EQ)
    (hr : ∀ (a : A) (f : a ⟶ a), resE (tA.t a f) = tP.t _ (res.map f))
    (hp : ∀ (a : A) (f : a ⟶ a), pushE (tA.t a f) = tQ.t _ (push.map f))
    (a : A) (g : a ⟶ a) (u : P) (G : Type) [Fintype G] [DecidableEq G] (i : G → (u ⟶ res.obj a))
    (p : G → (res.obj a ⟶ u)) (s : G → G)
    (hip : ∀ x y, i x ≫ p y = if x = y then 𝟙 u else 0) (hsum : ∑ x, p x ≫ i x = 𝟙 _)
    (hg : ∀ x, i x ≫ res.map g = i (s x)) (hs : ∀ x, s x ≠ x)
    (hpush : push.map g = 𝟙 _) (hinj : Function.Injective pushE) :
    Fintype.card G • tP.t u (𝟙 u) = 0 := by
  have h1 : tA.t a g = tA.t a (𝟙 a) := by
    apply hinj
    rw [hp, hp, hpush, push.map_id]
  have e1 : tP.t _ (res.map g) = 0 := by
    have : res.map g = ∑ x, p x ≫ i (s x) := by
      rw [← Category.id_comp (res.map g), ← hsum, Preadditive.sum_comp]
      simp [Category.assoc, hg]
    rw [this, map_sum]
    apply Finset.sum_eq_zero
    intro x _
    rw [tP.comm, hip, if_neg (hs x)]
    simp
  have e2 : tP.t _ (𝟙 (res.obj a)) = Fintype.card G • tP.t u (𝟙 u) := by
    rw [← hsum, map_sum]
    have : ∀ x, tP.t _ (p x ≫ i x) = tP.t u (𝟙 u) := by
      intro x
      rw [tP.comm, hip, if_pos rfl]
    simp [this]
  rw [← e2, ← res.map_id, ← hr, ← h1, hr, e1]

theorem hom_ext {R : Type} [Ring R] {a b : FreeMod R} {f g : a ⟶ b} (h : f.mat = g.mat) : f = g := by
  change FreeMod.Hom.mk f.mat = FreeMod.Hom.mk g.mat
  rw [h]

theorem comp_mat {R : Type} [Ring R] {a b c : FreeMod R} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).mat = f.mat * g.mat := rfl

theorem id_mat {R : Type} [Ring R] (a : FreeMod R) : (𝟙 a : a ⟶ a).mat = 1 := rfl

theorem add_mat {R : Type} [Ring R] {a b : FreeMod R} (f g : a ⟶ b) : (f + g).mat = f.mat + g.mat := rfl

theorem zero_mat {R : Type} [Ring R] {a b : FreeMod R} : (0 : a ⟶ b).mat = 0 := rfl

theorem sum_mat {R : Type} [Ring R] {a b : FreeMod R} {ι : Type} (s : Finset ι) (f : ι → (a ⟶ b)) :
    (∑ x ∈ s, f x).mat = ∑ x ∈ s, (f x).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mat, ih]

noncomputable def resF (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    FreeMod (MonoidAlgebra ℤ G) ⥤ FreeMod ℤ where
  obj a := ⟨a.I × G, inferInstance, inferInstance⟩
  map f := ⟨fun x y => (f.mat x.1 y.1).coeff (x.2⁻¹ * y.2)⟩
  map_id a := by
    apply hom_ext
    funext x y
    rw [id_mat, id_mat]
    rcases x with ⟨i, g⟩
    rcases y with ⟨j, h⟩
    by_cases hij : i = j
    · subst hij
      by_cases hgh : g = h
      · subst hgh
        simp [Matrix.one_apply, MonoidAlgebra.one_def]
      · have : g⁻¹ * h ≠ 1 := by
          intro e; apply hgh; rw [inv_mul_eq_one] at e; exact e
        simp [Matrix.one_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single_apply, hgh, this,
          Ne.symm this]
    · simp [Matrix.one_apply, hij]
  map_comp f g := by
    apply hom_ext
    funext x z
    change (∑ j, f.mat x.1 j * g.mat j z.1).coeff (x.2⁻¹ * z.2) = ∑ y : (_ × G),
      (f.mat x.1 y.1).coeff (x.2⁻¹ * y.2) * (g.mat y.1 z.1).coeff (y.2⁻¹ * z.2)
    rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
    apply Fintype.sum_equiv (Equiv.mulLeft x.2)
    intro a
    simp [mul_assoc]

instance (G : Type) [Group G] [Fintype G] [DecidableEq G] : (resF G).Additive where
  map_add {_ _ f g} := by
    apply hom_ext
    rw [add_mat]
    funext x y
    simp [resF, add_mat, MonoidAlgebra.coeff_add]
    rfl

theorem part2 (T : TraceInvariant) (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hinj : Function.Injective (T.map (extend (augmentation G)))) :
    Fintype.card G • (T.tr (FreeMod ℤ)).t (rankOne ℤ) (𝟙 _) = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_ne (1 : G)
  let a : FreeMod (MonoidAlgebra ℤ G) := rankOne _
  let g : a ⟶ a := ⟨fun _ _ => MonoidAlgebra.single σ 1⟩
  let i : G → (rankOne ℤ ⟶ (resF G).obj a) := fun x => ⟨fun _ y => if y.2 = x then 1 else 0⟩
  let p : G → ((resF G).obj a ⟶ rankOne ℤ) := fun x => ⟨fun y _ => if y.2 = x then 1 else 0⟩
  refine part1 (T.tr _) (T.tr _) (T.tr _) (resF G) (extend (augmentation G))
    (T.map (resF G)) (T.map (extend (augmentation G)))
    (fun a f => T.natural _ a f) (fun a f => T.natural _ a f) a g (rankOne ℤ) G i p
    (fun x => x * σ) ?_ ?_ ?_ ?_ ?_ hinj
  · intro x y
    apply hom_ext
    rw [comp_mat]
    funext u v
    rw [Matrix.mul_apply]
    change ∑ y : Unit × G, _ = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    split_ifs with hxy
    · subst hxy
      rw [id_mat]
      change _ = (1 : Matrix Unit Unit ℤ) () ()
      simp [i, p]
    · rw [zero_mat]
      apply Finset.sum_eq_zero
      intro z _
      by_cases h1 : z = x
      · subst h1
        simp [i, p, hxy]
      · simp [i, p, h1]
  · apply hom_ext
    rw [sum_mat, id_mat]
    funext u v
    rw [Matrix.sum_apply]
    change ∑ x : G, ∑ w : Unit, (if u.2 = x then (1:ℤ) else 0) * (if v.2 = x then 1 else 0) =
      (1 : Matrix (Unit × G) (Unit × G) ℤ) u v
    obtain ⟨⟨⟩, y⟩ := u
    obtain ⟨⟨⟩, y'⟩ := v
    simp [Matrix.one_apply]
    by_cases h : y = y'
    · subst h
      simp only [if_true]
      exact (Matrix.one_apply_eq (α := ℤ) (((), y) : Unit × G)).symm
    · simp [h, eq_comm]
      refine (Matrix.one_apply_ne (α := ℤ) (i := (((), y) : Unit × G)) (j := ((), y')) ?_).symm
      simp [h]
  · intro x
    apply hom_ext
    rw [comp_mat]
    funext u v
    rw [Matrix.mul_apply]
    change ∑ y : Unit × G, _ = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    obtain ⟨⟨⟩, l⟩ := v
    change ∑ h : G, (if h = x then (1:ℤ) else 0) * (MonoidAlgebra.single σ (1:ℤ)).coeff (h⁻¹ * l) = _
    simp [i, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_inv_mul_iff_mul_eq, eq_comm]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro x h
    apply hσ
    simpa using h
  · apply hom_ext
    funext u v
    rw [id_mat]
    change augmentation G (MonoidAlgebra.single σ 1) = (1 : Matrix Unit Unit ℤ) () ()
    simp [augmentation]

end OMA.S_mo_357404.Sol8

open OMA.S_mo_357404.Sol8 in
theorem OMA.solution : type_of% @OMA.S_mo_357404.main := by
  refine ⟨fun A _ _ P _ _ Q _ _ EA EP EQ _ _ _ tA tP tQ res push resE pushE hr hp a g u G _ _ i p s
    hip hsum hg hs hpush hinj => part1 tA tP tQ res push resE pushE hr hp a g u G i p s hip hsum hg hs
    hpush hinj, fun T G _ _ _ h => part2 T G h, ?_⟩
  rintro ⟨T, hT, e, he⟩
  have h := part2 T (Multiplicative (ZMod 2)) (hT _).1
  have := congrArg e h
  rw [map_nsmul, he, map_zero] at this
  simp at this
