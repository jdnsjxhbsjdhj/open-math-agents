import OMAStatements.S_mo_132057

open OMA.S_mo_132057

namespace OMA.P_mo_132057

universe u

variable {M N P : Type u} [Group M] [Group N] [Group P] [MulDistribMulAction P M]
  [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P)

lemma ten_mul_left (m m' : M) (n : N) :
    ten X Y (m * m') n = ten X Y (X.bd m • m') (X.bd m • n) * ten X Y m n := by
  have h : FreeGroup.of (m * m', n) *
      (FreeGroup.of (X.bd m • m', X.bd m • n) * FreeGroup.of (m, n))⁻¹ ∈ rels X Y :=
    Or.inl ⟨m, m', n, rfl⟩
  have h1 := PresentedGroup.one_of_mem h
  rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h1
  exact h1

lemma ten_mul_right (m : M) (n n' : N) :
    ten X Y m (n * n') = ten X Y m n * ten X Y (Y.bd n • m) (Y.bd n • n') := by
  have h : FreeGroup.of (m, n * n') *
      (FreeGroup.of (m, n) * FreeGroup.of (Y.bd n • m, Y.bd n • n'))⁻¹ ∈ rels X Y :=
    Or.inr ⟨m, n, n', rfl⟩
  have h1 := PresentedGroup.one_of_mem h
  rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at h1
  exact h1

/-- homomorphisms out of the tensor product -/
def lift {G : Type u} [Group G] (f : M → N → G)
    (h1 : ∀ m m' n, f (m * m') n = f (X.bd m • m') (X.bd m • n) * f m n)
    (h2 : ∀ m n n', f m (n * n') = f m n * f (Y.bd n • m) (Y.bd n • n')) : Tensor X Y →* G :=
  PresentedGroup.toGroup (f := fun p : M × N => f p.1 p.2) (by
    rintro r (⟨m, m', n, rfl⟩ | ⟨m, n, n', rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h1, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h2, mul_inv_cancel])

lemma lift_ten {G : Type u} [Group G] (f : M → N → G) (h1 h2) (m : M) (n : N) :
    lift X Y f h1 h2 (ten X Y m n) = f m n := PresentedGroup.toGroup.of _

lemma hom_ext {G : Type u} [Group G] {f g : Tensor X Y →* G}
    (h : ∀ m n, f (ten X Y m n) = g (ten X Y m n)) : f = g :=
  PresentedGroup.ext fun x => h x.1 x.2

/-- induction on the generators -/
lemma ind {p : Tensor X Y → Prop} (h0 : ∀ m n, p (ten X Y m n)) (h1 : p 1)
    (h2 : ∀ s t, p s → p t → p (s * t)) (h3 : ∀ t, p t → p t⁻¹) (t : Tensor X Y) : p t := by
  let H : Subgroup (Tensor X Y) :=
    { carrier := {t | p t}, mul_mem' := fun {a b} ha hb => h2 a b ha hb, one_mem' := h1,
      inv_mem' := fun {a} ha => h3 a ha }
  have : H = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨⟨m, n⟩, rfl⟩
    exact h0 m n
  exact (this ▸ Subgroup.mem_top t : t ∈ H)

/-- the action of one element -/
def act (p : P) : Tensor X Y →* Tensor X Y :=
  lift X Y (fun m n => ten X Y (p • m) (p • n))
    (fun m m' n => by
      rw [smul_mul', ten_mul_left, X.equivariant]
      simp only [smul_smul, inv_mul_cancel_right])
    (fun m n n' => by
      rw [smul_mul', ten_mul_right, Y.equivariant]
      simp only [smul_smul, inv_mul_cancel_right])

lemma act_ten (p : P) (m : M) (n : N) : act X Y p (ten X Y m n) = ten X Y (p • m) (p • n) :=
  lift_ten X Y _ _ _ m n

instance tAct : MulDistribMulAction P (Tensor X Y) where
  smul p t := act X Y p t
  one_smul t := by
    change act X Y 1 t = t
    have : act X Y 1 = MonoidHom.id _ := hom_ext X Y fun m n => by
      rw [act_ten, one_smul, one_smul]; rfl
    rw [this]; rfl
  mul_smul p q t := by
    change act X Y (p * q) t = act X Y p (act X Y q t)
    have : act X Y (p * q) = (act X Y p).comp (act X Y q) := hom_ext X Y fun m n => by
      rw [MonoidHom.comp_apply, act_ten, act_ten, act_ten, mul_smul, mul_smul]
    rw [this]; rfl
  smul_mul p s t := map_mul (act X Y p) s t
  smul_one p := map_one (act X Y p)

lemma smul_ten (p : P) (m : M) (n : N) : p • ten X Y m n = ten X Y (p • m) (p • n) :=
  act_ten X Y p m n

lemma tml (m m' : M) (n : N) :
    ten X Y (m * m') n = X.bd m • ten X Y m' n * ten X Y m n := by
  rw [ten_mul_left, smul_ten]

lemma tmr (m : M) (n n' : N) :
    ten X Y m (n * n') = ten X Y m n * Y.bd n • ten X Y m n' := by
  rw [ten_mul_right, smul_ten]

/-- the map to M -/
def lam : Tensor X Y →* M :=
  lift X Y (fun m n => m * (Y.bd n • m)⁻¹)
    (fun m m' n => by
      rw [Y.equivariant, smul_smul, inv_mul_cancel_right, mul_smul, X.peiffer, X.peiffer, smul_mul']
      group)
    (fun m n n' => by
      rw [Y.equivariant, smul_smul, inv_mul_cancel_right, map_mul]
      group)

/-- the map to N -/
def lam' : Tensor X Y →* N :=
  lift X Y (fun m n => (X.bd m • n) * n⁻¹)
    (fun m m' n => by
      rw [X.equivariant, smul_smul, inv_mul_cancel_right, map_mul]
      group)
    (fun m n n' => by
      rw [X.equivariant, smul_smul, inv_mul_cancel_right, mul_smul, Y.peiffer, Y.peiffer, smul_mul']
      group)

lemma lam_ten (m : M) (n : N) : lam X Y (ten X Y m n) = m * (Y.bd n • m)⁻¹ := lift_ten X Y _ _ _ m n

lemma lam'_ten (m : M) (n : N) : lam' X Y (ten X Y m n) = (X.bd m • n) * n⁻¹ :=
  lift_ten X Y _ _ _ m n

lemma lam_smul (p : P) (t : Tensor X Y) : lam X Y (p • t) = p • lam X Y t := by
  have : (lam X Y).comp (act X Y p) = (MulDistribMulAction.toMonoidHom M p).comp (lam X Y) :=
    hom_ext X Y fun m n => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulDistribMulAction.toMonoidHom_apply]
      rw [act_ten, lam_ten, lam_ten, Y.equivariant, smul_mul', smul_inv', smul_smul, smul_smul,
        inv_mul_cancel_right]
  exact DFunLike.congr_fun this t

lemma lam'_smul (p : P) (t : Tensor X Y) : lam' X Y (p • t) = p • lam' X Y t := by
  have : (lam' X Y).comp (act X Y p) = (MulDistribMulAction.toMonoidHom N p).comp (lam' X Y) :=
    hom_ext X Y fun m n => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulDistribMulAction.toMonoidHom_apply]
      rw [act_ten, lam'_ten, lam'_ten, X.equivariant, smul_mul', smul_inv', smul_smul, smul_smul,
        inv_mul_cancel_right]
  exact DFunLike.congr_fun this t

lemma bd_ten (m : M) (n : N) :
    X.bd (lam X Y (ten X Y m n)) = X.bd m * Y.bd n * (Y.bd n * X.bd m)⁻¹ := by
  rw [lam_ten, map_mul, map_inv, X.equivariant]; group

lemma comm (t : Tensor X Y) : X.bd (lam X Y t) = Y.bd (lam' X Y t) := by
  have : X.bd.comp (lam X Y) = Y.bd.comp (lam' X Y) := hom_ext X Y fun m n => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, bd_ten, lam'_ten, map_mul, map_inv,
      Y.equivariant]
    group
  exact DFunLike.congr_fun this t

/-- interchange, from the two expansions of (m m') ⊗ (n n') -/
lemma interchange (m m' : M) (n n' : N) :
    (X.bd m * Y.bd n) • ten X Y m' n' * ten X Y m n =
      ten X Y m n * (Y.bd n * X.bd m) • ten X Y m' n' := by
  have e1 : ten X Y (m * m') (n * n') = X.bd m • ten X Y m' n *
      (((X.bd m * Y.bd n) • ten X Y m' n' * ten X Y m n) * Y.bd n • ten X Y m n') := by
    rw [tml, tmr, tmr, smul_mul', mul_smul]; simp only [mul_assoc]
  have e2 : ten X Y (m * m') (n * n') = X.bd m • ten X Y m' n *
      ((ten X Y m n * (Y.bd n * X.bd m) • ten X Y m' n') * Y.bd n • ten X Y m n') := by
    rw [tmr, tml, tml, smul_mul', mul_smul]; simp only [mul_assoc]
  exact mul_right_cancel (mul_left_cancel (e1.symm.trans e2))

lemma peiffer_ten (m : M) (n : N) (t : Tensor X Y) :
    X.bd (lam X Y (ten X Y m n)) • t = ten X Y m n * t * (ten X Y m n)⁻¹ := by
  have : act X Y (X.bd (lam X Y (ten X Y m n))) = (MulAut.conj (ten X Y m n)).toMonoidHom :=
    hom_ext X Y fun m' n' => by
      change X.bd (lam X Y (ten X Y m n)) • ten X Y m' n' = ten X Y m n * ten X Y m' n' * _
      have h := interchange X Y m ((Y.bd n * X.bd m)⁻¹ • m') n ((Y.bd n * X.bd m)⁻¹ • n')
      rw [← smul_ten, smul_smul, smul_smul, mul_inv_cancel, one_smul] at h
      rw [bd_ten, ← h, mul_inv_cancel_right]
  exact DFunLike.congr_fun this t

lemma peiffer (s t : Tensor X Y) : X.bd (lam X Y s) • t = s * t * s⁻¹ := by
  revert t
  refine ind X Y (p := fun s => ∀ t, X.bd (lam X Y s) • t = s * t * s⁻¹) ?_ ?_ ?_ ?_ s
  · exact fun m n t => peiffer_ten X Y m n t
  · intro t; rw [map_one, map_one, one_smul]; group
  · intro a b ha hb t
    rw [map_mul, map_mul, mul_smul, hb, ha]; group
  · intro a ha t
    rw [map_inv, map_inv, inv_smul_eq_iff, ha]; group

lemma one_ten (n : N) : ten X Y 1 n = 1 := by
  have h := tml X Y 1 1 n
  rw [mul_one, map_one, one_smul] at h
  exact (mul_eq_left.1 h.symm)

lemma ten_one (m : M) : ten X Y m 1 = 1 := by
  have h := tmr X Y m 1 1
  rw [mul_one, map_one, one_smul] at h
  exact (mul_eq_left.1 h.symm)

lemma h_lam (t : Tensor X Y) (n : N) : ten X Y (lam X Y t) n = t * (Y.bd n • t)⁻¹ := by
  refine ind X Y (p := fun t => ten X Y (lam X Y t) n = t * (Y.bd n • t)⁻¹) ?_ ?_ ?_ ?_ t
  · intro m n₀
    have hb := lam_ten X Y m n₀
    set t := ten X Y m n₀ with ht
    set b := Y.bd n₀ • m with hbd
    have h1 : ten X Y m n = t * ten X Y b n * t⁻¹ * ten X Y (lam X Y t) n := by
      rw [← peiffer, ← tml, hb, inv_mul_cancel_right]
    have h2 : ten X Y m n * Y.bd n • t = t * ten X Y b n := by
      rw [ht, ← tmr]
      have h3 : n * n₀ = n₀ * (Y.bd n₀)⁻¹ • n := by
        rw [← map_inv, Y.peiffer]; group
      rw [h3, ten_mul_right, smul_inv_smul]
    have h3 : ten X Y (lam X Y t) n = t * (ten X Y b n)⁻¹ * t⁻¹ * ten X Y m n := by
      rw [h1]; group
    rw [h3, eq_mul_inv_iff_mul_eq, mul_assoc, h2]; group
  · rw [map_one, one_ten, smul_one]; group
  · intro a b ha hb
    rw [map_mul, tml, ha, hb, peiffer, smul_mul']; group
  · intro a ha
    have h1 := tml X Y (lam X Y a)⁻¹ (lam X Y a) n
    rw [inv_mul_cancel, one_ten, ha, map_inv, ← map_inv (lam X Y), ← map_inv X.bd, ← map_inv (lam X Y),
      peiffer] at h1
    rw [← mul_right_inj, ← h1, smul_inv']; group
  
lemma h_lam' (m : M) (t : Tensor X Y) : ten X Y m (lam' X Y t) = (X.bd m • t) * t⁻¹ := by
  refine ind X Y (p := fun t => ten X Y m (lam' X Y t) = (X.bd m • t) * t⁻¹) ?_ ?_ ?_ ?_ t
  · intro m₀ n
    have hb := lam'_ten X Y m₀ n
    set t := ten X Y m₀ n with ht
    set b := X.bd m₀ • n with hbd
    have h1 : ten X Y m b = ten X Y m (lam' X Y t) * (t * ten X Y m n * t⁻¹) := by
      rw [← peiffer, comm, ← tmr, hb, inv_mul_cancel_right]
    have h2 : ten X Y m b * t = X.bd m • t * ten X Y m n := by
      rw [ht, ← tml]
      have h3 : m * m₀ = m₀ * (X.bd m₀)⁻¹ • m := by
        rw [← map_inv, X.peiffer]; group
      rw [h3, ten_mul_left, smul_inv_smul]
    have h3 : ten X Y m (lam' X Y t) = ten X Y m b * t * (ten X Y m n)⁻¹ * t⁻¹ := by
      rw [h1]; group
    rw [h3, h2]; group
  · rw [map_one, ten_one, smul_one]; group
  · intro a b ha hb
    rw [map_mul, tmr, ha, hb, ← comm, peiffer, smul_mul']; group
  · intro a ha
    have h1 := tmr X Y m (lam' X Y a) (lam' X Y a)⁻¹
    rw [mul_inv_cancel, ten_one, ha, ← comm, peiffer] at h1
    rw [map_inv, smul_inv']
    have h2 : ten X Y m (lam' X Y a)⁻¹ = a⁻¹ * (X.bd m • a * a⁻¹)⁻¹ *
        (X.bd m • a * a⁻¹ * (a * ten X Y m (lam' X Y a)⁻¹ * a⁻¹)) * a := by group
    rw [h2, ← h1]; group

/-- the crossed square of the tensor product -/
def sq : CrossedSquare X Y (Tensor X Y) where
  lam := lam X Y
  lam' := lam' X Y
  h := ten X Y
  lam_smul := lam_smul X Y
  lam'_smul := lam'_smul X Y
  comm := comm X Y
  peiffer := peiffer X Y
  lam_h := lam_ten X Y
  lam'_h := lam'_ten X Y
  h_lam := h_lam X Y
  h_lam' := h_lam' X Y
  h_mul_left := tml X Y
  h_mul_right := tmr X Y
  h_smul p m n := (smul_ten X Y p m n).symm

lemma triv (h : Subsingleton M ∨ Subsingleton N) : Subsingleton (Tensor X Y) := by
  have h1 : ∀ t : Tensor X Y, t = 1 := by
    refine ind X Y ?_ rfl ?_ ?_
    · intro m n
      rcases h with h | h
      · rw [Subsingleton.elim m 1, one_ten]
      · rw [Subsingleton.elim n 1, ten_one]
    · rintro s t rfl rfl; exact mul_one _
    · rintro t rfl; exact inv_one
  exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩

end OMA.P_mo_132057

namespace OMA.P_mo_132057

universe u

variable {M N P : Type u} [CommGroup M] [CommGroup N] [Group P] [MulDistribMulAction P M]
  [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P)

lemma classical (hP : Subsingleton P) :
    ∃ e : Additive (Tensor X Y) ≃+ TensorProduct ℤ (Additive M) (Additive N),
        ∀ m n, e (Additive.ofMul (ten X Y m n)) =
          TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n) := by
  have hM : ∀ (p : P) (m : M), p • m = m := fun p m => by rw [Subsingleton.elim p 1, one_smul]
  have hN : ∀ (p : P) (n : N), p • n = n := fun p n => by rw [Subsingleton.elim p 1, one_smul]
  have hT : ∀ (p : P) (t : Tensor X Y), p • t = t := fun p t => by
    rw [Subsingleton.elim p 1, one_smul]
  have hcomm : ∀ s t : Tensor X Y, s * t = t * s := fun s t => by
    have h := peiffer X Y s t
    rw [hT] at h
    rw [eq_mul_inv_iff_mul_eq] at h
    exact h.symm
  let _ : AddCommGroup (Additive (Tensor X Y)) :=
    { (inferInstance : AddGroup (Additive (Tensor X Y))) with
      add_comm := fun a b => congrArg Additive.ofMul (hcomm a.toMul b.toMul) }
  let f : Tensor X Y →* Multiplicative (TensorProduct ℤ (Additive M) (Additive N)) :=
    lift X Y (fun m n => Multiplicative.ofAdd
      (TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n)))
      (fun m m' n => by
        rw [hM, hN, ofMul_mul, TensorProduct.add_tmul, ofAdd_add, mul_comm])
      (fun m n n' => by
        rw [hM, hN, ofMul_mul, TensorProduct.tmul_add, ofAdd_add])
  have hf : ∀ m n, f (ten X Y m n) = Multiplicative.ofAdd
      (TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n)) := lift_ten X Y _ _ _
  let b : Additive M →+ Additive N →+ Additive (Tensor X Y) :=
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => Additive.ofMul (ten X Y m.toMul n.toMul))
      (fun n n' => by
        change Additive.ofMul (ten X Y _ (n.toMul * n'.toMul)) = _
        rw [tmr, hT]; rfl))
      (fun m m' => by
        refine AddMonoidHom.ext fun n => ?_
        change Additive.ofMul (ten X Y (m.toMul * m'.toMul) (Additive.toMul n)) = _
        rw [tml, hT, hcomm]; rfl)
  let g : TensorProduct ℤ (Additive M) (Additive N) →+ Additive (Tensor X Y) :=
    TensorProduct.liftAddHom b (fun r m n => by simp)
  have hg : ∀ m n, g (TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n)) =
      Additive.ofMul (ten X Y m n) := fun m n => rfl
  have h1 : ∀ t : Tensor X Y, g (f t).toAdd = Additive.ofMul t := by
    refine ind X Y ?_ ?_ ?_ ?_
    · intro m n; rw [hf]; exact hg m n
    · rw [map_one]; exact map_zero g
    · intro s t hs ht
      rw [map_mul, toAdd_mul, map_add, hs, ht]; rfl
    · intro t ht
      rw [map_inv, toAdd_inv, map_neg, ht]; rfl
  have h2 : ∀ z, (f (g z).toMul).toAdd = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact congrArg Multiplicative.toAdd (map_one f)
    | tmul m n => exact congrArg Multiplicative.toAdd (hf m.toMul n.toMul)
    | add x y hx hy =>
      rw [map_add, toMul_add, map_mul, toAdd_mul, hx, hy]
  refine ⟨{ toFun := fun t => (f t.toMul).toAdd, invFun := g, left_inv := fun t => h1 t.toMul,
            right_inv := h2, map_add' := fun s t => ?_ }, fun m n => ?_⟩
  · rw [toMul_add, map_mul, toAdd_mul]
  · exact congrArg Multiplicative.toAdd (hf m n)

end OMA.P_mo_132057

open OMA.P_mo_132057 in
theorem OMA.solution : type_of% @OMA.S_mo_132057.main := by
  refine ⟨?_, fun M N P _ _ _ _ _ X Y hP => classical X Y hP⟩
  intro M N P _ _ _ _ _ X Y
  refine ⟨⟨tAct X Y, sq X Y, rfl, smul_ten X Y, ?_⟩, triv X Y⟩
  intro M' N' P' L' _ _ _ _ _ _ _ X' Y' S α β γ hα hβ hα' hβ'
  let φ : Tensor X Y →* L' := OMA.P_mo_132057.lift X Y (fun m n => S.h (α m) (β n))
    (fun m m' n => by
      rw [map_mul, S.h_mul_left, hα', hβ', S.h_smul, hα])
    (fun m n n' => by
      rw [map_mul, S.h_mul_right, hα', hβ', S.h_smul, hβ])
  have hφ : ∀ m n, φ (ten X Y m n) = S.h (α m) (β n) := lift_ten X Y _ _ _
  refine ⟨φ, ⟨?_, ?_, ?_, hφ⟩, ?_⟩
  · intro t
    have : S.lam.comp φ = α.comp (lam X Y) := hom_ext X Y fun m n => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, S.lam_h, lam_ten, map_mul, map_inv, hα', hβ]
    exact DFunLike.congr_fun this t
  · intro t
    have : S.lam'.comp φ = β.comp (lam' X Y) := hom_ext X Y fun m n => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, S.lam'_h, lam'_ten, map_mul, map_inv, hβ',
        hα]
    exact DFunLike.congr_fun this t
  · intro p t
    have : φ.comp (act X Y p) = (MulDistribMulAction.toMonoidHom L' (γ p)).comp φ :=
      hom_ext X Y fun m n => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulDistribMulAction.toMonoidHom_apply]
        rw [act_ten, hφ, hφ, hα', hβ', S.h_smul]
    exact DFunLike.congr_fun this t
  · rintro ψ ⟨_, _, _, hψ⟩
    exact hom_ext X Y fun m n => (hψ m n).trans (hφ m n).symm
