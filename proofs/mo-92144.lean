import OMAStatements.S_mo_92144

open OMA.S_mo_92144
open scoped TensorProduct

namespace OMA.P92144

variable {R : Type} [CommRing R] {s : R ≃+* R} {α : R}

theorem mem_inv (x : R) : x ∈ Inv s ↔ s x = x := Iff.rfl

theorem two_cancel (h : IsRefl s α) {x : R} (hx : 2 * x = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := h.two.exists_left_inv
  calc x = (c * 2) * x := by rw [hc, one_mul]
    _ = c * (2 * x) := by ring
    _ = 0 := by rw [hx, mul_zero]

theorem free (h : IsRefl s α) (f : R) : ∃! p : Inv s × Inv s, f = p.1 + p.2 * α := by
  obtain ⟨c, hc⟩ := h.two.exists_left_inv
  have hs2 : s 2 = 2 := by rw [map_ofNat]
  have hsc : s c = c := by
    have h1 : s c * 2 = 1 := by
      have := congrArg s hc
      rwa [map_mul, hs2, map_one] at this
    calc s c = s c * (c * 2) := by rw [hc, mul_one]
      _ = (s c * 2) * c := by ring
      _ = c := by rw [h1, one_mul]
  obtain ⟨g, hg⟩ := h.dvd f
  have hsg : s g = g := by
    have h1 := congrArg s hg
    rw [map_sub, h.invol, map_mul, h.neg] at h1
    have h2 : α * (s g - g) = 0 := by linear_combination h1 + hg
    exact sub_eq_zero.1 (h.reg _ h2)
  refine ⟨(⟨c * (f + s f), ?_⟩, ⟨c * g, ?_⟩), ?_, ?_⟩
  · rw [mem_inv, map_mul, map_add, h.invol, hsc]; ring
  · rw [mem_inv, map_mul, hsc, hsg]
  · show f = c * (f + s f) + c * g * α
    linear_combination (-f) * hc + c * hg
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hf
    rw [mem_inv] at hx hy
    replace hf : f = x + y * α := hf
    have hsf : s f = x - y * α := by
      rw [hf, map_add, map_mul, hx, hy, h.neg]; ring
    have e1 : x = c * (f + s f) := by
      rw [hsf, hf]; linear_combination (-x) * hc
    have e2 : y = c * g := by
      have h3 : α * (g - 2 * y) = 0 := by
        rw [hsf, hf] at hg
        linear_combination -hg
      have h4 := sub_eq_zero.1 (h.reg _ h3)
      rw [h4]; linear_combination (-y) * hc
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

/-- The coordinates of an element of `R` in the basis 1, α. -/
noncomputable def coord (h : IsRefl s α) : (Inv s × Inv s) ≃ₗ[Inv s] R :=
  LinearEquiv.ofBijective
    { toFun := fun p => (p.1 : R) + p.2 * α
      map_add' := fun p q => by
        show ((p.1 + q.1 : Inv s) : R) + ((p.2 + q.2 : Inv s) : R) * α = _
        push_cast; ring
      map_smul' := fun c p => by
        show ((c * p.1 : Inv s) : R) + ((c * p.2 : Inv s) : R) * α = (c : R) * _
        push_cast; ring }
    ⟨fun p q hpq => (free h ((q.1 : R) + q.2 * α)).unique (y₁ := p) (y₂ := q) hpq.symm rfl, fun f => by
      obtain ⟨p, hp, -⟩ := free h f
      exact ⟨p, hp.symm⟩⟩

theorem coord_apply (h : IsRefl s α) (p : Inv s × Inv s) : coord h p = (p.1 : R) + p.2 * α := rfl

/-- `s` as a map of algebras over the invariants. -/
def sA (s : R ≃+* R) : R →ₐ[Inv s] R :=
  { (s : R →+* R) with commutes' := fun c => c.2 }

theorem sA_apply (x : R) : sA s x = s x := rfl

noncomputable def loc (s : R ≃+* R) : R ⊗[Inv s] R →ₐ[Inv s] R × R :=
  Algebra.TensorProduct.lift ((AlgHom.id (Inv s) R).prod (AlgHom.id (Inv s) R)) ((AlgHom.id (Inv s) R).prod (sA s))
    (fun _ _ => Commute.all _ _)

theorem loc_tmul (a b : R) : loc s (a ⊗ₜ b) = (a * b, a * s b) := by
  unfold loc
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

theorem smul_eq (c : Inv s) (x : R) : c • x = (c : R) * x := rfl

theorem normal_form (h : IsRefl s α) (x : R ⊗[Inv s] R) : ∃ a b : R, x = a ⊗ₜ 1 + b ⊗ₜ α := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]⟩
  | tmul a r =>
    obtain ⟨p, hp, -⟩ := free h r
    refine ⟨p.1 • a, p.2 • a, ?_⟩
    rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add, smul_eq, smul_eq, mul_one, ← hp]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    refine ⟨a + a', b + b', ?_⟩
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
    abel

theorem loc_normal (h : IsRefl s α) (a b : R) : loc s (a ⊗ₜ 1 + b ⊗ₜ α) = (a + b * α, a - b * α) := by
  rw [map_add, loc_tmul, loc_tmul, map_one, h.neg]
  exact Prod.ext (by show a * 1 + b * α = a + b * α; ring) (by show a * 1 + b * -α = a - b * α; ring)

theorem loc_inj (h : IsRefl s α) : Function.Injective (loc s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := normal_form h x
  rw [loc_normal h] at hx
  have h1 : a + b * α = 0 := congrArg Prod.fst hx
  have h2 : a - b * α = 0 := congrArg Prod.snd hx
  have ha : a = 0 := two_cancel h (by linear_combination h1 + h2)
  have hb : b = 0 := h.reg _ (by rw [ha] at h1; linear_combination h1)
  rw [ha, hb, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]

theorem loc_range (h : IsRefl s α) (p : R × R) : (∃ x, loc s x = p) ↔ α ∣ p.1 - p.2 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, rfl⟩ := normal_form h x
    rw [loc_normal h]
    exact ⟨2 * b, by ring⟩
  · rintro ⟨g, hg⟩
    obtain ⟨c, hc⟩ := h.two.exists_left_inv
    refine ⟨(c * (p.1 + p.2)) ⊗ₜ 1 + (c * g) ⊗ₜ α, ?_⟩
    rw [loc_normal h]
    refine Prod.ext ?_ ?_
    · show c * (p.1 + p.2) + c * g * α = p.1
      linear_combination p.1 * hc - c * hg
    · show c * (p.1 + p.2) - c * g * α = p.2
      linear_combination p.2 * hc + c * hg

/-- The decomposition of the convolution square. -/
noncomputable def dec (h : IsRefl s α) :
    R ⊗[Inv s] (R ⊗[Inv s] R) ≃ₗ[Inv s] (R ⊗[Inv s] R) × (R ⊗[Inv s] R) :=
  (TensorProduct.congr (LinearEquiv.refl (Inv s) R)
    ((TensorProduct.congr (coord h).symm (LinearEquiv.refl (Inv s) R)).trans
      ((TensorProduct.prodLeft (Inv s) (Inv s) (Inv s) (Inv s) R).trans
        ((TensorProduct.lid (Inv s) R).prodCongr (TensorProduct.lid (Inv s) R))))).trans
    (TensorProduct.prodRight (Inv s) (Inv s) R R R)

theorem dec_tmul (h : IsRefl s α) (a c : R) (p : Inv s × Inv s) :
    dec h (a ⊗ₜ (coord h p ⊗ₜ c)) = (a ⊗ₜ (p.1 • c), a ⊗ₜ (p.2 • c)) := by
  unfold dec
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨p1, p2⟩ := p
  simp only [TensorProduct.prodLeft_tmul, LinearEquiv.prodCongr_apply, TensorProduct.lid_tmul, TensorProduct.prodRight_tmul]

theorem dec_mul (h : IsRefl s α) (a b : R) (x : R ⊗[Inv s] (R ⊗[Inv s] R)) :
    dec h ((a ⊗ₜ (1 ⊗ₜ b)) * x) = ((a ⊗ₜ b) * (dec h x).1, (a ⊗ₜ b) * (dec h x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, Prod.fst_zero, Prod.snd_zero, mul_zero]; rfl
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, Prod.fst_add, Prod.snd_add, mul_add, mul_add]; rfl
  | tmul a' y =>
    induction y using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, mul_zero, map_zero, Prod.fst_zero, Prod.snd_zero, mul_zero]; rfl
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, mul_add, map_add, hx, hy, map_add, Prod.fst_add, Prod.snd_add, mul_add, mul_add]; rfl
    | tmul r c =>
      obtain ⟨p, rfl⟩ := (coord h).surjective r
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, dec_tmul, dec_tmul]
      refine Prod.ext ?_ ?_
      · show (a * a') ⊗ₜ (p.1 • (b * c)) = (a ⊗ₜ b) * (a' ⊗ₜ (p.1 • c))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm]
      · show (a * a') ⊗ₜ (p.2 • (b * c)) = (a ⊗ₜ b) * (a' ⊗ₜ (p.2 • c))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm]

theorem gl_refl (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    IsRefl (MvPolynomial.renameEquiv K (Equiv.swap i j)).toRingEquiv
      (MvPolynomial.X i - MvPolynomial.X j) := by
  have happ : ∀ f : MvPolynomial (Fin n) K, (MvPolynomial.renameEquiv K (Equiv.swap i j)).toRingEquiv f =
      MvPolynomial.rename (Equiv.swap i j) f := fun f => rfl
  refine ⟨fun f => ?_, ?_, fun f hf => ?_, fun f => ?_, ?_⟩
  · rw [happ, happ, MvPolynomial.rename_rename]
    have : (Equiv.swap i j : Fin n → Fin n) ∘ (Equiv.swap i j) = id := by
      funext x; exact Equiv.swap_apply_self i j x
    rw [this, MvPolynomial.rename_id_apply]
  · rw [happ, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · rcases mul_eq_zero.1 hf with h | h
    · exact absurd (MvPolynomial.X_injective (sub_eq_zero.1 h)) hij
    · exact h
  · rw [happ, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    set I : Ideal (MvPolynomial (Fin n) K) := Ideal.span {MvPolynomial.X i - MvPolynomial.X j}
    have hI : (Ideal.Quotient.mkₐ K I) (MvPolynomial.X i) = (Ideal.Quotient.mkₐ K I) (MvPolynomial.X j) :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
    have key : (Ideal.Quotient.mkₐ K I) =
        (Ideal.Quotient.mkₐ K I).comp (MvPolynomial.rename (Equiv.swap i j)) := by
      refine MvPolynomial.algHom_ext fun k => ?_
      rw [AlgHom.comp_apply, MvPolynomial.rename_X]
      by_cases hk : k = i
      · rw [hk, Equiv.swap_apply_left, hI]
      · by_cases hk' : k = j
        · rw [hk', Equiv.swap_apply_right, hI]
        · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
    exact DFunLike.congr_fun key f
  · have : (2 : MvPolynomial (Fin n) K) = MvPolynomial.C (2 : K) := (map_ofNat MvPolynomial.C 2).symm
    rw [this]
    exact (IsUnit.mk0 _ h2).map MvPolynomial.C

end OMA.P92144

open OMA.P92144 in
theorem OMA.solution : type_of% @OMA.S_mo_92144.main := by
  refine ⟨fun R _ s α h => ⟨free h, ⟨(loc s : R ⊗[Inv s] R →+* R × R), loc_tmul, loc_inj h, loc_range h⟩,
    ⟨(dec h).toAddEquiv, dec_mul h⟩⟩, gl_refl⟩
