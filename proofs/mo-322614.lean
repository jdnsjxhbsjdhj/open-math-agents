import OMAStatements.S_mo_322614

open OMA.S_mo_322614

def tupAct (G : Type) [Group G] (p n : ℕ) : MulAction G (Tup G p n) where
  smul g t := ⟨fun i => g * t.1 i * g⁻¹, by
    constructor
    · intro i j
      exact (t.2.1 i j).map (MulAut.conj g)
    · intro i
      obtain ⟨k, hk⟩ := t.2.2 i
      exact ⟨k, by rw [conj_pow, hk]; group⟩⟩
  one_smul t := by
    apply Subtype.ext
    funext i
    show 1 * t.1 i * 1⁻¹ = t.1 i
    group
  mul_smul a b t := by
    apply Subtype.ext
    funext i
    show a * b * t.1 i * (a * b)⁻¹ = a * (b * t.1 i * b⁻¹) * a⁻¹
    group

theorem burnside (G : Type) [Group G] [Finite G] (p n : ℕ) :
    Nat.card (Quot (Conj G p n)) * Nat.card G =
      Nat.card {x : Tup G p n × G // ∀ i, Commute x.2 (x.1.1 i)} := by
  letI := tupAct G p n
  haveI : Finite (Tup G p n) := by unfold Tup; infer_instance
  have hrel : ∀ a b : Tup G p n, Conj G p n a b ↔ (MulAction.orbitRel G (Tup G p n)) b a := by
    intro a b
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext (funext fun i => (hg i).symm)⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, fun i => by rw [← hg]; rfl⟩
  have e1 : Quot (Conj G p n) ≃ Quotient (MulAction.orbitRel G (Tup G p n)) :=
    Quot.congr (Equiv.refl _) (fun a b => by
      rw [hrel]
      exact ⟨fun h => (MulAction.orbitRel G (Tup G p n)).symm h,
        fun h => (MulAction.orbitRel G (Tup G p n)).symm h⟩)
  have e2 := MulAction.sigmaFixedByEquivOrbitsProdGroup G (Tup G p n)
  have e3 : (Σ g : G, MulAction.fixedBy (Tup G p n) g) ≃
      {x : Tup G p n × G // ∀ i, Commute x.2 (x.1.1 i)} :=
    { toFun := fun s => ⟨(s.2.1, s.1), fun i => by
        have h : s.1 * s.2.1.1 i * s.1⁻¹ = s.2.1.1 i := congrFun (congrArg Subtype.val s.2.2) i
        exact mul_inv_eq_iff_eq_mul.1 h⟩
      invFun := fun x => ⟨x.1.2, x.1.1, by
        apply Subtype.ext
        funext i
        show x.1.2 * x.1.1.1 i * x.1.2⁻¹ = x.1.1.1 i
        exact mul_inv_eq_iff_eq_mul.2 (x.2 i)⟩
      left_inv := fun s => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e1, ← Nat.card_prod, ← Nat.card_congr e2, Nat.card_congr e3]

theorem cyc (p n : ℕ) (hp : p.Prime) :
    Nat.card (Quot (Conj (Multiplicative (ZMod p)) p n)) = p ^ n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : ∀ x : Multiplicative (ZMod p), x ^ p ^ 1 = 1 := by
    intro x
    have h : p • Multiplicative.toAdd x = 0 := by simp
    rw [pow_one]
    exact congrArg Multiplicative.ofAdd h
  let e : Quot (Conj (Multiplicative (ZMod p)) p n) ≃ (Fin n → Multiplicative (ZMod p)) :=
    { toFun := Quot.lift (fun t => t.1) (by
        rintro a b ⟨g, hg⟩
        funext i
        rw [hg i, mul_comm g, mul_inv_cancel_right])
      invFun := fun t => Quot.mk _ ⟨t, fun i j => mul_comm _ _, fun i => ⟨1, hpow _⟩⟩
      left_inv := by
        intro q
        induction q using Quot.ind
        rfl
      right_inv := fun t => rfl }
  rw [Nat.card_congr e, Nat.card_fun]
  simp

theorem rk (R : Type) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (d : ℕ) (g : PowerSeries R)
    (hg : (PowerSeries.map (IsLocalRing.residue R) g).order = (d : ℕ∞)) :
    Module.Free R (PowerSeries R ⧸ Ideal.span {g}) ∧
      Module.finrank R (PowerSeries R ⧸ Ideal.span {g}) = d := by
  have h0 : PowerSeries.map (IsLocalRing.residue R) g ≠ 0 := by
    intro h
    rw [h, PowerSeries.order_zero] at hg
    exact ENat.top_ne_coe d hg
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization h0
  have hdeg : f.natDegree = d := by
    have hI : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have := H.natDegree_eq_toNat_order_map_of_ne_top hI
    have h2 : (PowerSeries.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) g).order =
        (d : ℕ∞) := hg
    rw [this, h2]
    rfl
  have hm : f.Monic := H.isDistinguishedAt.monic
  let pb := AdjoinRoot.powerBasis' hm
  have e : AdjoinRoot f ≃ₗ[R] PowerSeries R ⧸ Ideal.span {g} := H.algEquivQuotient.toLinearEquiv
  have b := pb.basis.map e
  refine ⟨Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact hdeg

theorem OMA.solution : type_of% @OMA.S_mo_322614.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _ p n hp g hg
    obtain ⟨h1, h2⟩ := rk R (p ^ n) g hg
    exact ⟨h1, h2.trans (cyc p n hp).symm⟩
  · intro p n hp
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨cyc p n hp, ?_, fun hn => ?_⟩
    · have e : ConjClasses (Multiplicative (ZMod p)) ≃ Multiplicative (ZMod p) :=
        (ConjClasses.mkEquiv (α := Multiplicative (ZMod p))).symm
      rw [Nat.card_congr e]
      simp
    · calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  · intro G _ _ p n
    exact burnside G p n
  · intro G _ p hG
    let mk1 : G → Tup G p 1 := fun x =>
      ⟨fun _ => x, fun _ _ => Commute.refl x, fun _ => hG x⟩
    have h1 : ∀ t : Tup G p 1, mk1 (t.1 0) = t := by
      intro t
      apply Subtype.ext
      funext i
      rw [Subsingleton.elim i 0]
    let e : Quot (Conj G p 1) ≃ ConjClasses G :=
      { toFun := Quot.lift (fun t => ConjClasses.mk (t.1 0)) (by
          rintro a b ⟨g, hg⟩
          exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, (hg 0).symm⟩))
        invFun := Quotient.lift (fun x => Quot.mk _ (mk1 x)) (by
          intro a b hab
          obtain ⟨c, hc⟩ := isConj_iff.1 hab
          exact Quot.sound ⟨c, fun _ => hc.symm⟩)
        left_inv := by
          intro q
          induction q using Quot.ind with
          | mk t => exact congrArg (Quot.mk _) (h1 t)
        right_inv := by
          intro q
          induction q using Quot.ind
          rfl }
    exact Nat.card_congr e
