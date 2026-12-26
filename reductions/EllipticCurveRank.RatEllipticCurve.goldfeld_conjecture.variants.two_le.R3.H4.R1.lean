import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3

/-! Compare stable finite Selmer images with the two-torsion layers of the primary Selmer group. -/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1

open EllipticCurveRank Filter CategoryTheory ContinuousCohomology TopRep WeierstrassCurve
open scoped Classical Topology

noncomputable section
local instance (W : Affine ℚ) : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩

private abbrev idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
private abbrev ρ (W : Affine ℚ) := W.galoisRepresentation.ρ
private abbrev K (W : Affine ℚ) (m : ℕ) : AddSubgroup W.galoisRepresentation.V := (nsmulAddMonoidHom m).ker
private abbrev rep (W : Affine ℚ) (m : ℕ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨ρ W σ P.1,
      (by change m • ρ W σ P.1 = 0; rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero])⟩,
      Subtype.ext (map_zero _)⟩ (fun _ _ ↦ Subtype.ext (map_add _ _ _)) : K W m →+ K W m).toIntLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change ρ W 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change ρ W (σ * τ) P.1 = ρ W σ (ρ W τ P.1); simp))
private def incl (W : Affine ℚ) (m : ℕ) : res idG (rep W m) ⟶ W.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨(K W m).subtype.toIntLinearMap, continuous_of_discreteTopology⟩,
        fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
private def mul2 (W : Affine ℚ) (k : ℕ) : res idG (rep W (2 ^ (k + 1))) ⟶ rep W 2 :=
    ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨(2 ^ k : ℕ) • P.1,
      (by change 2 • ((2 ^ k : ℕ) • P.1) = 0; rw [← mul_nsmul, ← pow_succ]; exact P.2)⟩,
      Subtype.ext (smul_zero _)⟩ (fun _ _ ↦ Subtype.ext (smul_add _ _ _)) :
      K W (2 ^ (k + 1)) →+ K W 2).toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ by ext P; exact (map_nsmul (ρ W σ) (2 ^ k) P.1).symm⟩

private abbrev down (W : Affine ℚ) (k : ℕ) :=
  (map idG (mul2 W k) 1).hom.toAddMonoidHom

private abbrev forgetTorsion (W : Affine ℚ) (k : ℕ) :=
  (map idG (incl W (2 ^ (k + 1))) 1).hom.toAddMonoidHom

private def sel (W : Affine ℚ) (k : ℕ) :=
  W.tateShafarevich.comap (forgetTorsion W k)

private def stableSel (W : Affine ℚ) :=
  ⨅ k : ℕ, (sel W k).map (down W k)

private def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨Ideal.primaryComponent.map I (V.ρ σ).toLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change V.ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change V.ρ (σ * τ) P.1 = V.ρ σ (V.ρ τ P.1); simp))

/-- The preimage of the Tate–Shafarevich subgroup in the first cohomology of the geometric
2-primary torsion. -/
private def selmerTwoInf (W : Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (primaryTwoRep W)) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let K := Ideal.primaryComponent V.V (Ideal.span {(2 : ℤ)})
  let rep := primaryTwoRep W
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let inc : res idG rep ⟶ V :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨K.subtype, continuous_subtype_val⟩, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let φ : continuousCohomology 1 rep →+ continuousCohomology 1 V :=
    (map idG inc 1).hom.toAddMonoidHom
  W.tateShafarevich.comap φ


private abbrev primary (W : Affine ℚ) :=
  Ideal.primaryComponent W.galoisRepresentation.V (Ideal.span {(2 : ℤ)})

private lemma mem_primary_of_killed (W : Affine ℚ) (n : ℕ)
    (x : W.galoisRepresentation.V) (hx : (2 ^ n : ℕ) • x = 0) :
    x ∈ primary W := by
  apply (Ideal.primaryComponent_mem _ _ x).2
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  have ha : a.1 ∈ Ideal.span {(2 : ℤ) ^ n} := by
    rw [← Ideal.span_singleton_pow]
    exact a.2
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  change a.1 • x = 0
  rw [hb, mul_comm, mul_smul]
  have hz : (2 : ℤ) ^ n • x = 0 := by exact_mod_cast hx
  rw [hz, smul_zero]

private def toPrimary (W : Affine ℚ) (n : ℕ) : res idG (rep W (2 ^ n)) ⟶ primaryTwoRep W :=
  ofHom ⟨⟨(AddMonoidHom.mk ⟨fun P ↦ ⟨P.1, mem_primary_of_killed W n P.1 P.2⟩,
    Subtype.ext rfl⟩ (fun _ _ ↦ Subtype.ext rfl) :
    K W (2 ^ n) →+ primary W).toIntLinearMap, continuous_of_discreteTopology⟩,
    fun _ ↦ by ext P; rfl⟩

private abbrev toPrimaryH1 (W : Affine ℚ) (n : ℕ) :=
  (map idG (toPrimary W n) 1).hom.toAddMonoidHom

private abbrev torsionCard (E : RatEllipticCurve) :=
  Nat.card {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0}

/-- The two-torsion subgroup of the image of multiplication by two to the given power. -/
private def layer (W : Affine ℚ) (k : ℕ) : AddSubgroup (selmerTwoInf W) :=
  (nsmulAddMonoidHom (2 ^ k)).range ⊓ (nsmulAddMonoidHom 2).ker

/-- The independent cyclic subgroup criterion for Selmer corank at least two. -/
private def corankAtLeastTwo (W : Affine ℚ) : Prop :=
  ∀ k : ℕ, ∃ f : (ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) →+ selmerTwoInf W,
    Function.Injective f

private lemma zmod_two_cases (k : ℕ) (z : ZMod (2 ^ (k + 1)))
    (hz : (2 : ℕ) • z = 0) : z = 0 ∨ z = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
  let b : ℕ := 2 ^ k
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : 2 ^ (k + 1) = 2 * b := pow_succ' 2 k
  letI : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have hv : z.val < 2 * b := (ZMod.val_lt z).trans_le hm.le
  have hcast : ((2 * z.val : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id, ← nsmul_eq_mul]
    exact hz
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have ht' := ht.trans (congrArg (fun n : ℕ ↦ n * t) hm)
  rw [mul_assoc] at ht'
  have hvt : z.val = b * t := by omega
  have hlt : t < 2 := by
    apply Nat.lt_of_mul_lt_mul_left
    rw [← hvt, mul_comm b 2]
    exact hv
  have hi : t = 0 ∨ t = 1 := by omega
  rcases hi with rfl | rfl
  · left
    rw [mul_zero] at hvt
    exact (ZMod.val_eq_zero z).mp hvt
  · right
    rw [mul_one] at hvt
    calc
      z = (z.val : ZMod (2 ^ (k + 1))) := by rw [ZMod.natCast_val, ZMod.cast_id]
      _ = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by rw [hvt]

private def cyclicMap {A : Type*} [AddCommGroup A]
    (n : ℕ) (a : A) (ha : n • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, by simpa using ha⟩

private lemma cyclicMap_apply_nat {A : Type*} [AddCommGroup A]
    (n : ℕ) (a : A) (ha : n • a = 0) (i : ℕ) :
    cyclicMap n a ha (i : ZMod n) = i • a := by
  simpa [cyclicMap] using
    (ZMod.lift_coe (n := n) ⟨zmultiplesHom A a, by simpa using ha⟩ (i : ℤ))

private theorem two_cyclic_lifts {A : Type*} [AddCommGroup A]
    (k : ℕ) (a b : A)
    (ha : (2 ^ (k + 1) : ℕ) • a = 0) (hb : (2 ^ (k + 1) : ℕ) • b = 0)
    (hx : (2 ^ k : ℕ) • a ≠ 0) (hy : (2 ^ k : ℕ) • b ≠ 0)
    (hxy : (2 ^ k : ℕ) • a ≠ (2 ^ k : ℕ) • b) :
    ∃ f : (ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) →+ A, Function.Injective f := by
  classical
  let m : ℕ := 2 ^ (k + 1)
  let f := (cyclicMap m a ha).coprod (cyclicMap m b hb)
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_⟩
  intro z hz
  by_contra hnz
  have hpow : ∃ j : ℕ, (2 ^ j : ℕ) • z = 0 := by
    have hall (c : ZMod m) : m • c = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact ⟨k + 1, Prod.ext (hall z.1) (hall z.2)⟩
  have hj : Nat.find hpow ≠ 0 := by
    intro hj
    have h := Nat.find_spec hpow
    rw [hj, pow_zero, one_nsmul] at h
    exact hnz h
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hj
  let w := (2 ^ j : ℕ) • z
  have hw : w ≠ 0 := Nat.find_min hpow (by omega)
  have hf : f w = 0 := by
    change f ((2 ^ j : ℕ) • z) = 0
    rw [map_nsmul, hz, smul_zero]
  have hw2 : (2 : ℕ) • w = 0 := by
    change (2 : ℕ) • ((2 ^ j : ℕ) • z) = 0
    rw [← mul_nsmul, ← pow_succ]
    change (2 ^ j.succ : ℕ) • z = 0
    rw [← hj]
    exact Nat.find_spec hpow
  have hw1 := zmod_two_cases k w.1 (congrArg Prod.fst hw2)
  have hw2' := zmod_two_cases k w.2 (congrArg Prod.snd hw2)
  change cyclicMap m a ha w.1 + cyclicMap m b hb w.2 = 0 at hf
  rcases hw1 with h1 | h1 <;> rcases hw2' with h2 | h2
  · exact hw (Prod.ext h1 h2)
  · apply hy
    rwa [h1, h2, map_zero, zero_add, cyclicMap_apply_nat] at hf
  · apply hx
    rwa [h1, h2, map_zero, add_zero, cyclicMap_apply_nat] at hf
  · rw [h1, h2, cyclicMap_apply_nat, cyclicMap_apply_nat] at hf
    have hz' : (2 : ℕ) • ((2 ^ k : ℕ) • b) = 0 := by
      rw [← mul_nsmul, ← pow_succ]
      exact hb
    have hb' : (2 ^ k : ℕ) • b = -((2 ^ k : ℕ) • b) := by
      rw [← add_eq_zero_iff_eq_neg, ← two_nsmul]
      exact hz'
    exact hxy ((add_eq_zero_iff_eq_neg.mp hf).trans hb'.symm)

private lemma torsion_finite (E : RatEllipticCurve) :
    Finite {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} := by
  let W := E.toWeierstrass
  let f : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C (E.A : ℚ) * Polynomial.X +
    Polynomial.C (E.B : ℚ)
  have hf : f ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 3) h
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
    norm_num at hc
  haveI : Finite {x : ℚ // f.eval x = 0} :=
    (f.finite_setOfPred_isRoot hf).to_subtype
  have hy {x y : ℚ} {h : W.Nonsingular x y}
      (ht : (2 : ℕ) • Affine.Point.some x y h = 0) : y = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at ht
    have hyy : y = -y := by
      simpa [W, RatEllipticCurve.toWeierstrass, Affine.negY] using ht.2
    linarith
  have hr {x : ℚ} (h : W.Nonsingular x 0) : f.eval x = 0 := by
    have he := (W.equation_iff x 0).mp h.1
    simp [W, RatEllipticCurve.toWeierstrass] at he
    simpa [f] using he.symm
  let emb : {P : W.Point // (2 : ℕ) • P = 0} → Option {x : ℚ // f.eval x = 0} :=
    fun
    | ⟨.zero, _⟩ => none
    | ⟨.some x y h, ht⟩ => some ⟨x, hr ((hy ht) ▸ h)⟩
  refine Finite.of_injective emb ?_
  rintro ⟨_ | ⟨x, y, h⟩, hx⟩ ⟨_ | ⟨x', y', h'⟩, hx'⟩ he
  · rfl
  · cases he
  · cases he
  · apply Subtype.ext
    rw [Affine.Point.some.injEq]
    exact ⟨congrArg Subtype.val (Option.some.inj he), (hy hx).trans (hy hx').symm⟩

private lemma large_range {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (f : G →+ A) {t : ℕ} (ht : 0 < t) (hker : Nat.card f.ker ≤ t)
    (hG : 4 * t ≤ Nat.card G) : 4 ≤ Nat.card f.range := by
  have h := f.ker.card_mul_index
  rw [AddSubgroup.index_ker] at h
  by_contra! hlt
  have hm := Nat.mul_le_mul hker (show Nat.card f.range ≤ 3 by omega)
  omega

private lemma two_nonzero_of_card {G : Type*} [AddGroup G] [Finite G]
    (h : 4 ≤ Nat.card G) : ∃ x y : G, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  classical
  by_contra! hc
  let f : G → Bool := fun y ↦ decide (y ≠ 0)
  have hf : Function.Injective f := by
    intro y z hyz
    by_cases hy : y = 0 <;> by_cases hz : z = 0
    · exact hy.trans hz.symm
    · simp [f, hy, hz] at hyz
    · simp [f, hy, hz] at hyz
    · exact hc y z hy hz
  have hn := Nat.card_le_card_of_injective f hf
  norm_num [Nat.card_eq_fintype_card] at hn
  omega

/-- Bound the kernel of the change of coefficients from geometric two-torsion to
geometric two-primary torsion. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), d ≠ 0 →
    Finite (toPrimaryH1 (E.quadraticTwist d) 1).ker ∧
    Nat.card (toPrimaryH1 (E.quadraticTwist d) 1).ker ≤ torsionCard E

/-- The image of the stable finite-level Selmer group lies in every two-torsion layer. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), d ≠ 0 →
    ∀ (x : stableSel (E.quadraticTwist d)) (k : ℕ),
      ∃ y : layer (E.quadraticTwist d) k, y.1.1 = toPrimaryH1 (E.quadraticTwist d) 1 x.1

/-- Smith assigns density one half to each of coranks zero and one. Their complement has density
zero among twists indexed by all nonzero integers. See Theorem 1.1 and Notation 1.8 in
arXiv:2503.17619. -/
def H3 : Prop :=
  ∀ E : RatEllipticCurve, atTop.Tendsto
    (fun H ↦ ({d ∈ RatEllipticCurve.twistIndexLE H | corankAtLeastTwo (E.quadraticTwist d)}.ncard /
      (RatEllipticCurve.twistIndexLE H).ncard : ℝ)) (𝓝 0)

theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3.H4 := by
  intro hker hcompat hsmith E
  change atTop.Tendsto
    (fun H ↦ ({d ∈ RatEllipticCurve.twistIndexLE H |
      4 * torsionCard E ≤ Nat.card (stableSel (E.quadraticTwist d))}.ncard /
      (RatEllipticCurve.twistIndexLE H).ncard : ℝ)) (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ (hsmith E)
  refine Eventually.of_forall fun H ↦ ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hfin : (RatEllipticCurve.twistIndexLE H).Finite :=
    (Set.finite_Icc (-(H : ℤ)) H).subset fun _ hd ↦ abs_le.mp hd.2
  refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (hfin.subset fun _ h ↦ h.1))
  intro d ⟨hd, hcard⟩
  refine ⟨hd, ?_⟩
  change 4 * torsionCard E ≤ Nat.card (stableSel (E.quadraticTwist d)) at hcard
  let W := E.quadraticTwist d
  let f := (toPrimaryH1 W 1).comp (stableSel W).subtype
  have := torsion_finite E
  let : Nonempty {P : E.toWeierstrass.Point // (2 : ℕ) • P = 0} :=
    ⟨⟨0, nsmul_zero 2⟩⟩
  have ht : 0 < torsionCard E := Nat.card_pos
  have hS : Finite (stableSel W) :=
    Nat.finite_of_card_ne_zero ((lt_of_lt_of_le (by omega : 0 < 4 * torsionCard E) hcard).ne')
  have hF : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hK : Finite (toPrimaryH1 W 1).ker := (hker E d hd.1).1
  have hker' : Nat.card f.ker ≤ torsionCard E := by
    refine (Nat.card_le_card_of_injective
      (fun x : f.ker ↦ (⟨x.1.1, x.2⟩ : (toPrimaryH1 W 1).ker)) ?_).trans (hker E d hd.1).2
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun x : (toPrimaryH1 W 1).ker ↦ x.1) hxy))
  have hrange := large_range f ht hker' hcard
  obtain ⟨x, y, hx, hy, hxy⟩ := two_nonzero_of_card hrange
  intro k
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  obtain ⟨u, hu⟩ := hcompat E d hd.1 a k
  obtain ⟨v, hv⟩ := hcompat E d hd.1 b k
  have hu' : u.1.1 = x.1 := hu.trans ha
  have hv' : v.1.1 = y.1 := hv.trans hb
  have hu0 : u ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    rw [← hu', h]
    rfl
  have hv0 : v ≠ 0 := by
    intro h
    apply hy
    apply Subtype.ext
    rw [← hv', h]
    rfl
  have huv : u ≠ v := by
    intro h
    apply hxy
    apply Subtype.ext
    rw [← hu', ← hv', h]
  obtain ⟨c, hc⟩ := u.2.1
  obtain ⟨e, he⟩ := v.2.1
  change (2 ^ k : ℕ) • c = u.1 at hc
  change (2 ^ k : ℕ) • e = v.1 at he
  have hc' : (2 ^ (k + 1) : ℕ) • c = 0 := by
    rw [pow_succ, mul_nsmul, hc]
    exact u.2.2
  have he' : (2 ^ (k + 1) : ℕ) • e = 0 := by
    rw [pow_succ, mul_nsmul, he]
    exact v.2.2
  exact two_cyclic_lifts k c e hc' he'
    (fun h ↦ hu0 (Subtype.ext (hc.symm.trans h)))
    (fun h ↦ hv0 (Subtype.ext (he.symm.trans h)))
    (fun h ↦ huv (Subtype.ext (hc.symm.trans (h.trans he))))

end
end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1
