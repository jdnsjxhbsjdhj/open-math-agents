import OMAStatements.S_mo_410441

open OMA.S_mo_410441

namespace OMA.P410441

/-! ### Finite fields -/

theorem part1 (K L : Type) [Field K] [Fintype K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (χ χ' : Gal(L/K) →* ℤˣ) (h : FiniteLevelGal χ) (h' : FiniteLevelGal χ')
    (hF : χ (FiniteField.frobeniusAlgEquivOfAlgebraic K L) = χ' (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) :
    χ = χ' := by
  obtain ⟨E, hE, h1⟩ := h
  obtain ⟨E', hE', h1'⟩ := h'
  have hfd : FiniteDimensional K (E ⊔ E' : IntermediateField K L) := IntermediateField.finiteDimensional_sup E E'
  generalize hM : E ⊔ E' = M at hfd
  have hEM : E ≤ M := hM ▸ le_sup_left
  have hEM' : E' ≤ M := hM ▸ le_sup_right
  have hfin : Finite M := Module.finite_of_finite K
  ext σ
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K M).2 (σ.restrictNormal M)
  have hfr : ∀ (k : ℕ) (x : L), (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ k) x = x ^ (Fintype.card K ^ k) := by
    intro k x
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hσ : ∀ x ∈ M, σ x = (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ (n : ℕ)) x := by
    intro x hx
    have h2 := σ.restrictNormal_commutes M ⟨x, hx⟩
    have h3 : (σ.restrictNormal M) ⟨x, hx⟩ = ⟨x, hx⟩ ^ (Fintype.card K ^ (n : ℕ)) := by
      rw [← hn]
      show (FiniteField.frobeniusAlgEquivOfAlgebraic K M ^ (n : ℕ)) _ = _
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    rw [h3] at h2
    rw [hfr]
    exact h2.symm
  have hfix : ∀ x ∈ M, ((FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ (n : ℕ))⁻¹ * σ) x = x := by
    intro x hx
    rw [AlgEquiv.mul_apply, hσ x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have e1 := h1 _ fun x hx => hfix x (hEM hx)
  have e2 := h1' _ fun x hx => hfix x (hEM' hx)
  rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at e1 e2
  rw [← e1, ← e2, hF]

/-! ### Automorphisms of the roots of unity -/

/-- The restriction of a field automorphism. -/
noncomputable def autOf (σ : Gal(AlgebraicClosure ℚ/ℚ)) : MulAut Mu where
  toFun x := ⟨Units.map (σ : AlgebraicClosure ℚ →* AlgebraicClosure ℚ) x.1, MonoidHom.isOfFinOrder _ x.2⟩
  invFun x := ⟨Units.map (σ.symm : AlgebraicClosure ℚ →* AlgebraicClosure ℚ) x.1, MonoidHom.isOfFinOrder _ x.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Units.ext
    exact σ.symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    apply Units.ext
    exact σ.apply_symm_apply _
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul _ _ _

theorem autOf_coe (σ : Gal(AlgebraicClosure ℚ/ℚ)) (x : Mu) :
    (((autOf σ x : Mu) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = σ ((x : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) := rfl

theorem mu_ext {x y : Mu} (h : ((x : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = ((y : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)) :
    x = y := Subtype.ext (Units.ext h)

theorem exists_prim (n : ℕ) (hn : 0 < n) : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n

theorem part2 (n a : ℕ) (hn : 0 < n) (ha : a.Coprime n) :
    ∃ φ : MulAut Mu, ∀ ζ : Mu, ζ ^ n = 1 → φ ζ = ζ ^ a := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_prim n hn
  have hc : IsConjRoot ℚ (ζ ^ a) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn,
      ← Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime a ha) hn]
  have hN : Normal ℚ (AlgebraicClosure ℚ) := by
    have h : @Normal ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
      @IsAlgClosure.normal ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance
    convert h
    exact Subsingleton.elim _ _
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  refine ⟨autOf σ, fun x hx => mu_ext ?_⟩
  have hx1 : ((x : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) ^ n = 1 := by
    have := congrArg (fun y : Mu => ((y : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)) hx
    simpa using this
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hx1
  have hp : (((x ^ a : Mu) : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) =
      ((x : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) ^ a := by simp
  rw [autOf_coe, hp, ← hi, map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]

/-- A generator of the `n`-th roots of unity inside `μ`. -/
theorem exists_gen (n : ℕ) (hn : 0 < n) :
    ∃ ζ : Mu, IsPrimitiveRoot ζ n ∧ ∀ x : Mu, x ^ n = 1 → ∃ i : ℕ, x = ζ ^ i := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_prim n hn
  have hu : IsPrimitiveRoot (hζ.isUnit hn.ne').unit n := hζ.isUnit_unit hn.ne'
  have ht : (hζ.isUnit hn.ne').unit ∈ CommGroup.torsion (AlgebraicClosure ℚ)ˣ :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hu.pow_eq_one⟩
  refine ⟨⟨_, ht⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 hu, fun x hx => ?_⟩
  have hx1 : ((x : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) ^ n = 1 := by
    have := congrArg (fun y : Mu => ((y : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)) hx
    simpa using this
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hx1
  refine ⟨i, mu_ext ?_⟩
  rw [← hi]
  simp

theorem pow_eq_iff {ζ : Mu} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (i j : ℕ) :
    ζ ^ i = ζ ^ j ↔ (i : ZMod p) = (j : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact pow_eq_pow_iff_modEq

/-! ### Quadratic characters -/

theorem exists_char (p : ℕ) [Fact p.Prime] : ∃ χ : MulAut Mu →* ℤˣ, FiniteLevelMu χ ∧
    ∀ (φ : MulAut Mu) (a : ℕ), (∀ x : Mu, x ^ p = 1 → φ x = x ^ a) → ((χ φ : ℤˣ) : ℤ) = quadraticChar (ZMod p) (a : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨ζ, hζ, hgen⟩ := exists_gen p hp
  have hex : ∀ φ : MulAut Mu, ∃ i : ℕ, φ ζ = ζ ^ i := fun φ => by
    apply hgen
    rw [← map_pow, hζ.pow_eq_one, map_one]
  choose e he using hex
  let A : MulAut Mu →* ZMod p :=
    { toFun := fun φ => (e φ : ZMod p)
      map_one' := by
        have h : ζ ^ e 1 = ζ ^ 1 := by rw [← he 1, pow_one]; rfl
        have := (pow_eq_iff hζ _ _).1 h
        rwa [Nat.cast_one] at this
      map_mul' := fun φ ψ => by
        have h : ζ ^ e (φ * ψ) = ζ ^ (e φ * e ψ) := by
          rw [← he (φ * ψ), MulAut.mul_apply, he ψ, map_pow, he φ, ← pow_mul]
        have := (pow_eq_iff hζ _ _).1 h
        rwa [Nat.cast_mul] at this }
  let χ : MulAut Mu →* ℤˣ := ((quadraticChar (ZMod p)).toMonoidHom.comp A).toHomUnits
  have hχ : ∀ (φ : MulAut Mu) (a : ℕ), (∀ x : Mu, x ^ p = 1 → φ x = x ^ a) →
      ((χ φ : ℤˣ) : ℤ) = quadraticChar (ZMod p) (a : ZMod p) := by
    intro φ a h
    have h1 : ζ ^ e φ = ζ ^ a := by rw [← he φ, h ζ hζ.pow_eq_one]
    show quadraticChar (ZMod p) (e φ : ZMod p) = _
    rw [(pow_eq_iff hζ _ _).1 h1]
  refine ⟨χ, ⟨p, hp, fun φ h => ?_⟩, hχ⟩
  apply Units.ext
  rw [hχ φ 1 fun x hx => by rw [h x hx, pow_one], Nat.cast_one, map_one, Units.val_one]

theorem separate {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hpq : p ≠ q)
    {χ χ' : MulAut Mu →* ℤˣ}
    (h : ∀ (φ : MulAut Mu) (a : ℕ), (∀ x : Mu, x ^ p = 1 → φ x = x ^ a) → ((χ φ : ℤˣ) : ℤ) = quadraticChar (ZMod p) (a : ZMod p))
    (h' : ∀ (φ : MulAut Mu) (a : ℕ), (∀ x : Mu, x ^ q = 1 → φ x = x ^ a) → ((χ' φ : ℤˣ) : ℤ) = quadraticChar (ZMod q) (a : ZMod q)) :
    χ ≠ χ' := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hco : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  obtain ⟨m, hm1, hm2⟩ := Nat.chineseRemainder hco g.val 1
  have e1 : (m : ZMod p) = g := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hm1, ZMod.natCast_zmod_val]
  have e2 : (m : ZMod q) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hm2, Nat.cast_one]
  have c1 : m.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, e1]
    rintro rfl
    rw [MulChar.map_zero] at hg
    norm_num at hg
  have c2 : m.Coprime q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, e2]
    exact one_ne_zero
  obtain ⟨φ, hφ⟩ := part2 (p * q) m (Nat.mul_pos hp.pos hq.pos) (Nat.Coprime.mul_right c1 c2)
  intro heq
  have h1 := h φ m fun x hx => hφ x (by rw [pow_mul, hx, one_pow])
  have h2 := h' φ m fun x hx => hφ x (by rw [mul_comm, pow_mul, hx, one_pow])
  rw [heq, h2, e1, e2, hg, map_one] at h1
  norm_num at h1

theorem part3 : {χ : MulAut Mu →* ℤˣ | FiniteLevelMu χ}.Infinite := by
  have hinf : Infinite {p : ℕ // p.Prime ∧ p ≠ 2} := by
    have h1 : ({p : ℕ | p.Prime} \ {2}).Infinite := Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
    exact h1.to_subtype
  have hc : ∀ p : {p : ℕ // p.Prime ∧ p ≠ 2}, ∃ χ : MulAut Mu →* ℤˣ, FiniteLevelMu χ ∧
      ∀ (φ : MulAut Mu) (a : ℕ), (∀ x : Mu, x ^ (p : ℕ) = 1 → φ x = x ^ a) →
        ∀ _ : Fact (p : ℕ).Prime, ((χ φ : ℤˣ) : ℤ) = quadraticChar (ZMod p) (a : ZMod p) := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨p.2.1⟩
    obtain ⟨χ, h1, h2⟩ := exists_char p
    exact ⟨χ, h1, fun φ a h _ => h2 φ a h⟩
  choose c hc1 hc2 using hc
  refine Set.infinite_of_injective_forall_mem (f := c) ?_ hc1
  intro p q hpq
  by_contra hne
  have i1 : Fact (p : ℕ).Prime := ⟨p.2.1⟩
  have i2 : Fact (q : ℕ).Prime := ⟨q.2.1⟩
  exact separate p.2.2 (fun h => hne (Subtype.ext h)) (fun φ a h => hc2 p φ a h i1) (fun φ a h => hc2 q φ a h i2) hpq

theorem part4 (S : Finset (MulAut Mu)) :
    ∃ χ : MulAut Mu →* ℤˣ, FiniteLevelMu χ ∧ χ ≠ 1 ∧ ∀ φ ∈ S, χ φ = 1 := by
  have hinf : Infinite {χ : MulAut Mu →* ℤˣ | FiniteLevelMu χ} := part3.to_subtype
  obtain ⟨χ, χ', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun (χ : {χ : MulAut Mu →* ℤˣ | FiniteLevelMu χ}) (φ : S) => χ.1 φ.1)
  obtain ⟨n, hn, h⟩ := χ.2
  obtain ⟨n', hn', h'⟩ := χ'.2
  refine ⟨χ.1 / χ'.1, ⟨n * n', Nat.mul_pos hn hn', fun φ hφ => ?_⟩, ?_, fun φ hφ => ?_⟩
  · rw [MonoidHom.div_apply, h φ fun ζ hζ => hφ ζ (by rw [pow_mul, hζ, one_pow]),
      h' φ fun ζ hζ => hφ ζ (by rw [mul_comm, pow_mul, hζ, one_pow]), div_one]
  · intro h1
    exact hne (Subtype.ext (div_eq_one.1 h1))
  · rw [MonoidHom.div_apply, div_eq_one]
    exact congrFun heq ⟨φ, hφ⟩

end OMA.P410441

theorem OMA.solution : type_of% @OMA.S_mo_410441.main :=
  ⟨fun K L _ _ _ _ _ => OMA.P410441.part1 K L, OMA.P410441.part2, OMA.P410441.part3, OMA.P410441.part4⟩
