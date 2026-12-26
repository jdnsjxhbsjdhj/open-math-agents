import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3

/-! Twisting preserves the rational points of order two. Split off the free part
to count their contribution to the index of doubling. -/
open EllipticCurveRank WeierstrassCurve Module

private theorem split_bound {G F T X : Type} [AddCommGroup G] [AddCommGroup F]
    [AddCommGroup T] [Module.Free ℤ F] [Module.Finite ℤ F] [Finite T]
    (e : G ≃+ F × T) (f : X → G) (hf : Function.Injective f)
    (ht : ∀ x, (2 : ℕ) • f x = 0) :
    2 ^ finrank ℤ G * Nat.card X ≤ (nsmulAddMonoidHom (α := G) 2).range.index := by
  let π := LinearMap.fst ℤ F T
  have hz : finrank ℤ (F × T) = finrank ℤ F := by
    have hk : LinearMap.ker π ≤ Submodule.torsion ℤ (F × T) := by
      rintro ⟨a,b⟩ (ha : a = 0)
      subst a
      refine ⟨⟨(Nat.card T : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.card_pos.ne')⟩, ?_⟩
      simp [Submonoid.smul_def, card_nsmul_eq_zero']
    rw [← finrank_quotient_eq_of_le_torsion hk]
    exact (π.quotKerEquivOfSurjective (fun a => ⟨(a,0), rfl⟩)).finrank_eq
  have hr : (nsmulAddMonoidHom (α := F × T) 2).range =
      (nsmulAddMonoidHom (α := F) 2).range.prod (nsmulAddMonoidHom (α := T) 2).range := by
    ext ⟨a,b⟩
    simp only [AddSubgroup.mem_prod, AddMonoidHom.mem_range, Prod.exists, Prod.mk.injEq,
      nsmulAddMonoidHom_apply, Prod.smul_mk]
    aesop
  rw [e.toIntLinearEquiv.finrank_eq, hz,
    ← AddSubgroup.index_map_equiv _ e, AddEquiv.map_range_nsmulAddMonoidHom, hr,
    AddSubgroup.index_prod, AddSubgroup.index_range_nsmul, AddSubgroup.index_range]
  have h (x : X) : (2 : ℕ) • e (f x) = 0 := by rw [← map_nsmul, ht, map_zero]
  have h0 (x : X) : (e (f x)).1 = 0 := by
    apply AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree (by decide : 2 ≠ 0)
    rw [map_zero]
    exact congrArg Prod.fst (h x)
  refine Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (fun x => ⟨(e (f x)).2, congrArg Prod.snd (h x)⟩) ?_)
  intro x y hxy
  exact hf (e.injective (Prod.ext ((h0 x).trans (h0 y).symm) (congrArg Subtype.val hxy)))

private theorem quotient_bound {G X : Type} [AddCommGroup G] [Module.Finite ℤ G]
    (f : X → G) (hf : Function.Injective f) (ht : ∀ x, (2 : ℕ) • f x = 0) :
    2 ^ finrank ℤ G * Nat.card X ≤ (nsmulAddMonoidHom (α := G) 2).range.index := by
  classical
  let := Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ G)
  obtain ⟨n, ι, inst, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let instZ (i : ι) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let a := DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))
  let := Finite.of_injective a a.injective
  exact split_bound e f hf ht

open Affine.Point

private lemma ordinate_zero {E : RatEllipticCurve} {x y : ℚ}
    {h : E.toWeierstrass.Nonsingular x y} (ht : (2 : ℕ) • some x y h = 0) : y = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, neg_some, some.injEq] at ht
  have hy := ht.2
  simp only [Affine.negY, RatEllipticCurve.toWeierstrass, zero_mul, sub_zero] at hy
  linarith

private lemma root_twist {E : RatEllipticCurve} {d : ℤ} (hd : d ≠ 0) {x y : ℚ}
    (h : E.toWeierstrass.Nonsingular x y) (ht : (2 : ℕ) • some x y h = 0) :
    (E.quadraticTwist d).Nonsingular (d * x) 0 := by
  let := E.isElliptic_quadraticTwist hd
  have hy := ordinate_zero ht
  subst y
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff] at h ⊢
  simp only [RatEllipticCurve.toWeierstrass, RatEllipticCurve.quadraticTwist,
    zero_mul, add_zero] at h ⊢
  linear_combination (d : ℚ)^3 * h

private def twistTwo (E : RatEllipticCurve) {d : ℤ} (hd : d ≠ 0) :
    {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} → (E.quadraticTwist d).Point
  | ⟨.zero, _⟩ => .zero
  | ⟨.some x _ h, ht⟩ => .some (d * x) 0 (root_twist hd h ht)

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3.H1 := by
  intro E d hd hfg
  refine quotient_bound (twistTwo E hd) ?_ ?_
  · rintro ⟨_ | ⟨x,y,h⟩, hp⟩ ⟨_ | ⟨u,v,j⟩, hq⟩ heq <;> simp [twistTwo] at heq ⊢
    exact ⟨heq.resolve_right hd,
      (ordinate_zero hp).trans (ordinate_zero hq).symm⟩
  · rintro ⟨_ | ⟨x,y,h⟩, hp⟩
    · change (2 : ℕ) • (0 : (E.quadraticTwist d).Point) = 0
      simp
    · rw [twistTwo, two_smul]
      apply add_self_of_Y_eq
      simp [Affine.negY, RatEllipticCurve.quadraticTwist]
