import OMAReductions.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Deathtr0yer

namespace OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_1911_12345 MvPolynomial

section MonoidBridge

noncomputable section

private abbrev Exponents (σ : Type) := σ →₀ ℕ

private def quad {σ : Type} (a b : σ) : Exponents σ :=
  Finsupp.single a 1 + Finsupp.single b 1

private def quadRelation {σ τ : Type} (w : Exponents σ →+ Exponents τ)
    (u v : Exponents σ) : Prop :=
  w u = w v ∧ ∃ a b c d : σ, u = quad a b ∧ v = quad c d

private def quadCongruence {σ τ : Type} (w : Exponents σ →+ Exponents τ) :
    AddCon (Exponents σ) :=
  addConGen (quadRelation w)

private abbrev monoidMap (K : Type) [Field K] {A B : Type} [AddCommMonoid A]
    [AddCommMonoid B] (w : A →+ B) :=
  AddMonoidAlgebra.mapDomainAlgHom K K w

private theorem monoidMap_single (K : Type) [Field K] {A B : Type}
    [AddCommMonoid A] [AddCommMonoid B] (w : A →+ B) (u : A) :
    monoidMap K w (AddMonoidAlgebra.single u 1) = AddMonoidAlgebra.single (w u) 1 :=
  AddMonoidAlgebra.mapDomain_single

private theorem quad_monomial (K : Type) [Field K] {σ : Type} (a b : σ) :
    (monomial (quad a b) 1 : MvPolynomial σ K) = X a * X b := by
  simp [quad, MvPolynomial.X, monomial_mul]

private abbrev toricKernel (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (monoidMap K w).toRingHom

private def quadraticIdeal (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) : Ideal (MvPolynomial σ K) :=
  Ideal.span {p | p ∈ toricKernel K w ∧ ∃ a b c d : σ,
    p = X a * X b - X c * X d}

private theorem quad_binomial_iff (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (u v : Exponents σ) :
    (monomial u 1 - monomial v 1 : MvPolynomial σ K) ∈ toricKernel K w ↔ w u = w v := by
  change monoidMap K w
    (AddMonoidAlgebra.single u 1 - AddMonoidAlgebra.single v 1) = 0 ↔ _
  rw [map_sub, monoidMap_single, monoidMap_single, sub_eq_zero]
  exact (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : K) ≠ 0)).eq_iff

private theorem quad_span_le_quotient_ker (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) :
    quadraticIdeal K w ≤ RingHom.ker (monoidMap K (quadCongruence w).mk').toRingHom := by
  apply Ideal.span_le.mpr
  rintro p ⟨hp, a, b, c, d, rfl⟩
  rw [← quad_monomial K a b, ← quad_monomial K c d] at hp ⊢
  have hrel : quadCongruence w (quad a b) (quad c d) :=
    AddConGen.Rel.of _ _ ⟨(quad_binomial_iff K w _ _).mp hp, a, b, c, d, rfl, rfl⟩
  have hq : (quadCongruence w).mk' (quad a b) = (quadCongruence w).mk' (quad c d) :=
    (AddCon.eq _).mpr hrel
  change monoidMap K (quadCongruence w).mk'
    (AddMonoidAlgebra.single (quad a b) 1 - AddMonoidAlgebra.single (quad c d) 1) = 0
  rw [map_sub, monoidMap_single, monoidMap_single, hq, sub_self]

private theorem all_equal_weights_related (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (h : toricKernel K w = quadraticIdeal K w) :
    AddCon.ker w ≤ quadCongruence w := by
  intro u v huv
  have hp := (quad_binomial_iff K w u v).mpr huv
  rw [h] at hp
  have hq := quad_span_le_quotient_ker K w hp
  change monoidMap K (quadCongruence w).mk'
    (AddMonoidAlgebra.single u 1 - AddMonoidAlgebra.single v 1) = 0 at hq
  rw [map_sub, monoidMap_single, monoidMap_single, sub_eq_zero] at hq
  exact (AddCon.eq _).mp
    (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : K) ≠ 0) hq)

private theorem weights_related_imp_generate (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (h : AddCon.ker w ≤ quadCongruence w) :
    toricKernel K w = quadraticIdeal K w := by
  let I := quadraticIdeal K w
  let q : MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ I := Ideal.Quotient.mkₐ K I
  let m : Exponents σ →+ Additive (MvPolynomial σ K ⧸ I) :=
    ((q : MvPolynomial σ K →* MvPolynomial σ K ⧸ I).comp
      (MvPolynomial.monomialOneHom K σ)).toAdditiveRight
  have hm : quadCongruence w ≤ AddCon.ker m := by
    apply AddCon.addConGen_le.mpr
    rintro _ _ ⟨he, a, b, c, d, rfl, rfl⟩
    change q (monomial (quad a b) 1) = q (monomial (quad c d) 1)
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨(quad_binomial_iff K w _ _).mpr he, a, b, c, d,
      by rw [quad_monomial K, quad_monomial K]⟩
  let c := AddCon.ker w
  let μ := c.lift m (h.trans hm)
  let μₐ := AddMonoidAlgebra.lift K (MvPolynomial σ K ⧸ I) c.Quotient
    μ.toMultiplicativeLeft
  have hcomp : μₐ.comp (monoidMap K c.mk') = q := by
    apply MvPolynomial.algHom_ext
    intro a
    change μₐ (monoidMap K c.mk' (AddMonoidAlgebra.single (Finsupp.single a 1) 1)) = q (X a)
    rw [monoidMap_single]
    simp only [μₐ, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  let w' := c.lift w le_rfl
  have hwinj : Function.Injective w' := by
    intro u v huv
    obtain ⟨a, rfl⟩ := c.mk'_surjective u
    obtain ⟨b, rfl⟩ := c.mk'_surjective v
    exact (AddCon.eq _).mpr huv
  have hwcomp : (monoidMap K w').comp (monoidMap K c.mk') = monoidMap K w := by
    rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
    rfl
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hp => hp.1)
  intro p hp
  have he : monoidMap K w p = 0 := hp
  have hz : monoidMap K c.mk' p = 0 := by
    apply AddMonoidAlgebra.mapDomain_injective hwinj (R := K)
    change (monoidMap K w') ((monoidMap K c.mk') p) = (monoidMap K w') 0
    rw [← AlgHom.comp_apply, hwcomp, he, map_zero]
  have hq : q p = 0 := by
    rw [← hcomp, AlgHom.comp_apply, hz, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

private def stableWeight {V : Type} (G : SimpleGraph V) (s : StableSet G) :
    Exponents (Option V) :=
  Finsupp.single none 1 + ∑ v ∈ s.1, Finsupp.single (some v) 1

private def stableWeightMap {V : Type} (G : SimpleGraph V) :
    Exponents (StableSet G) →+ Exponents (Option V) :=
  Finsupp.liftAddHom fun s =>
    { toFun := fun n => n • stableWeight G s
      map_zero' := zero_nsmul _
      map_add' := fun m n => add_nsmul (stableWeight G s) m n }

private theorem stable_toricMap (K : Type) [Field K] {V : Type} (G : SimpleGraph V) :
    toricMap K G = monoidMap K (stableWeightMap G) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [toricMap, aeval_X]
  change X none * ∏ v ∈ s.1, X (some v) =
    monoidMap K (stableWeightMap G) (AddMonoidAlgebra.single (Finsupp.single s 1) 1)
  rw [monoidMap_single]
  have hw : stableWeightMap G (Finsupp.single s 1) = stableWeight G s := by
    simp [stableWeightMap]
  rw [hw]
  change X none * ∏ v ∈ s.1, X (some v) = monomial (stableWeight G s) 1
  have hprod (t : Finset V) :
      (∏ v ∈ t, X (some v) : MvPolynomial (Option V) K) =
        monomial (∑ v ∈ t, Finsupp.single (some v) 1) 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
      simp [MvPolynomial.X, monomial_mul]
  rw [hprod]
  simp [stableWeight, MvPolynomial.X, monomial_mul]

end

end MonoidBridge


section Toric

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private noncomputable def weight (m : Multiset (StableSet G)) : Option V →₀ ℕ :=
  Finsupp.single none m.card +
    ∑ v : V, Finsupp.single (some v) (m.filter fun S => v ∈ S.1).card

private lemma weight_zero : weight (0 : Multiset (StableSet G)) = 0 := by
  ext x; simp [weight]

private lemma weight_none (m : Multiset (StableSet G)) : weight m none = m.card := by
  simp only [weight, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.finsetSum_apply]
  have hz : ∀ v ∈ (Finset.univ : Finset V),
      (Finsupp.single (some v) (m.filter fun S => v ∈ S.1).card) (none : Option V) = 0 :=
    fun v _ => Finsupp.single_eq_of_ne (Option.some_ne_none v).symm
  rw [Finset.sum_eq_zero hz, add_zero]

private lemma weight_some (m : Multiset (StableSet G)) (v : V) :
    weight m (some v) = (m.filter fun S => v ∈ S.1).card := by
  simp only [weight, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_of_ne (Option.some_ne_none v), zero_add, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hne; exact Finsupp.single_eq_of_ne (by simpa using hne.symm)
  · intro hv; exact absurd (Finset.mem_univ v) hv

private lemma weight_cons (S : StableSet G) (m : Multiset (StableSet G)) :
    weight (S ::ₘ m) =
      Finsupp.single none 1 + (∑ v ∈ S.1, Finsupp.single (some v) 1) + weight m := by
  ext x
  cases x with
  | none =>
    simp only [Finsupp.coe_add, Pi.add_apply, weight_none, Finsupp.single_eq_same,
      Finsupp.finsetSum_apply, Multiset.card_cons]
    have hz : ∀ v ∈ S.1, (Finsupp.single (some v) (1 : ℕ)) (none : Option V) = 0 :=
      fun v _ => Finsupp.single_eq_of_ne (Option.some_ne_none v).symm
    rw [Finset.sum_eq_zero hz]
    omega
  | some v =>
    have hsum1 : (∑ w ∈ S.1, (Finsupp.single (some w) (1 : ℕ)) (some v)) =
        if v ∈ S.1 then 1 else 0 := by
      by_cases hv : v ∈ S.1
      · rw [Finset.sum_eq_single v
          (fun w _ hne => Finsupp.single_eq_of_ne (by simpa using hne.symm))
          (fun h => absurd hv h)]
        simp [hv]
      · rw [Finset.sum_eq_zero (fun w hw => Finsupp.single_eq_of_ne
          (by intro heq; exact hv (Option.some.inj heq ▸ hw)))]
        simp [hv]
    simp only [Finsupp.coe_add, Pi.add_apply, weight_some,
      Finsupp.single_eq_of_ne (Option.some_ne_none v), zero_add, Finsupp.finsetSum_apply,
      hsum1, Multiset.filter_cons]
    by_cases hv : v ∈ S.1
    · simp only [hv, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
    · simp only [hv, ↓reduceIte, zero_add]

private lemma weight_add (m₁ m₂ : Multiset (StableSet G)) :
    weight (m₁ + m₂) = weight m₁ + weight m₂ := by
  ext x
  cases x with
  | none => simp [weight_none]
  | some v => simp [weight_some, Multiset.filter_add]

private lemma weight_pair_some (S T : StableSet G) (v : V) :
    weight (S ::ₘ T ::ₘ 0) (some v) =
      (if v ∈ S.1 then 1 else 0) + (if v ∈ T.1 then 1 else 0) := by
  simp only [weight_some, Multiset.filter_cons, Multiset.filter_zero]
  by_cases hS : v ∈ S.1 <;> by_cases hT : v ∈ T.1 <;> simp [hS, hT]


private noncomputable def toMS (e : StableSet G →₀ ℕ) : Multiset (StableSet G) :=
  e.sum (fun S k => Multiset.replicate k S)

end Toric

/-! ### Part 3: Combinatorial characterization via quadratic moves -/

section QuadMoves

private def QuadStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m₁ m₂ : Multiset (StableSet G)) : Prop :=
  ∃ S T S' T' : StableSet G, ∃ r : Multiset (StableSet G),
    weight (S ::ₘ T ::ₘ 0) = weight (S' ::ₘ T' ::ₘ 0) ∧
    m₁ = S ::ₘ T ::ₘ r ∧ m₂ = S' ::ₘ T' ::ₘ r

private lemma quadStep_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ : Multiset (StableSet G)} (h : QuadStep G m₁ m₂) : QuadStep G m₂ m₁ := by
  obtain ⟨S, T, S', T', r, hw, h1, h2⟩ := h
  exact ⟨S', T', S, T, r, hw.symm, h2, h1⟩

private lemma eqvGen_add_right {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ : Multiset (StableSet G)} (h : Relation.EqvGen (QuadStep G) m₁ m₂)
    (t : Multiset (StableSet G)) :
    Relation.EqvGen (QuadStep G) (m₁ + t) (m₂ + t) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨S, T, S', T', r, hw, hx, hy⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨S, T, S', T', r + t, hw,
      by rw [hx, Multiset.cons_add, Multiset.cons_add],
      by rw [hy, Multiset.cons_add, Multiset.cons_add]⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma eqvGen_add_left {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (t : Multiset (StableSet G)) {m₁ m₂ : Multiset (StableSet G)}
    (h : Relation.EqvGen (QuadStep G) m₁ m₂) :
    Relation.EqvGen (QuadStep G) (t + m₁) (t + m₂) := by
  rw [add_comm t m₁, add_comm t m₂]
  exact eqvGen_add_right h t

private lemma eqvGen_cons {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : StableSet G) {m₁ m₂ : Multiset (StableSet G)}
    (h : Relation.EqvGen (QuadStep G) m₁ m₂) :
    Relation.EqvGen (QuadStep G) (S ::ₘ m₁) (S ::ₘ m₂) := by
  have := eqvGen_add_left ({S} : Multiset (StableSet G)) h
  simpa using this

private lemma eqvGen_add {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ n₁ n₂ : Multiset (StableSet G)}
    (h1 : Relation.EqvGen (QuadStep G) m₁ m₂)
    (h2 : Relation.EqvGen (QuadStep G) n₁ n₂) :
    Relation.EqvGen (QuadStep G) (m₁ + n₁) (m₂ + n₂) :=
  Relation.EqvGen.trans _ _ _ (eqvGen_add_right h1 n₁) (eqvGen_add_left m₂ h2)

private lemma eqvGen_lift {α β : Type*} {rα : α → α → Prop} {rβ : β → β → Prop}
    {γ : Type*} (proj : α → β) (inv : α → γ)
    (hstep : ∀ x y a, rβ x y → proj a = x →
      ∃ a', proj a' = y ∧ inv a' = inv a ∧ Relation.EqvGen rα a a')
    (hstep_symm : ∀ x y a, rβ x y → proj a = y →
      ∃ a', proj a' = x ∧ inv a' = inv a ∧ Relation.EqvGen rα a a')
    {x y : β} (h : Relation.EqvGen rβ x y) :
    ∀ a, (proj a = x → ∃ a', proj a' = y ∧ inv a' = inv a ∧ Relation.EqvGen rα a a') ∧
         (proj a = y → ∃ a', proj a' = x ∧ inv a' = inv a ∧ Relation.EqvGen rα a a') := by
  induction h with
  | rel u v huv =>
    intro a
    exact ⟨hstep u v a huv, hstep_symm u v a huv⟩
  | refl u =>
    intro a
    exact ⟨fun ha => ⟨a, ha, rfl, Relation.EqvGen.refl a⟩,
           fun ha => ⟨a, ha, rfl, Relation.EqvGen.refl a⟩⟩
  | symm u v _ ih =>
    intro a
    exact (ih a).symm
  | trans u v w _ _ ih1 ih2 =>
    intro a
    constructor
    · intro ha
      obtain ⟨b, hb, hbi, hab⟩ := (ih1 a).1 ha
      obtain ⟨c, hc, hci, hbc⟩ := (ih2 b).1 hb
      exact ⟨c, hc, hci.trans hbi, Relation.EqvGen.trans _ _ _ hab hbc⟩
    · intro ha
      obtain ⟨b, hb, hbi, hab⟩ := (ih2 a).2 ha
      obtain ⟨c, hc, hci, hbc⟩ := (ih1 b).2 hb
      exact ⟨c, hc, hci.trans hbi, Relation.EqvGen.trans _ _ _ hab hbc⟩

private lemma multiset_map_cons_eq {α β : Type*} [DecidableEq α]
    {f : α → β} {m : Multiset α} {a : β} {t : Multiset β}
    (h : m.map f = a ::ₘ t) :
    ∃ s m₀, m = s ::ₘ m₀ ∧ f s = a ∧ m₀.map f = t := by
  have ha : a ∈ m.map f := by rw [h]; exact Multiset.mem_cons_self a t
  obtain ⟨s, hs, hfs⟩ := Multiset.mem_map.mp ha
  refine ⟨s, m.erase s, (Multiset.cons_erase hs).symm, hfs, ?_⟩
  have hmap : (s ::ₘ m.erase s).map f = a ::ₘ t := by
    rw [Multiset.cons_erase hs, h]
  rw [Multiset.map_cons, hfs] at hmap
  exact (Multiset.cons_inj_right a).mp hmap

private noncomputable def toExp {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (m : Multiset (StableSet G)) : StableSet G →₀ ℕ :=
  (m.map fun S => Finsupp.single S 1).sum

private lemma toExp_zero {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    toExp (0 : Multiset (StableSet G)) = 0 := by simp [toExp]

private lemma toExp_cons {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (S : StableSet G) (m : Multiset (StableSet G)) :
    toExp (S ::ₘ m) = Finsupp.single S 1 + toExp m := by simp [toExp]

private lemma toMS_eq_sum_of_subset {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (e : StableSet G →₀ ℕ) (s : Finset (StableSet G)) (hs : e.support ⊆ s) :
    toMS e = ∑ S ∈ s, Multiset.replicate (e S) S := by
  unfold toMS Finsupp.sum
  exact Finset.sum_subset hs fun S _ hnot => by
    dsimp only
    rw [Finsupp.notMem_support_iff.mp hnot, Multiset.replicate_zero]

private lemma toMS_add {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (e₁ e₂ : StableSet G →₀ ℕ) :
    toMS (e₁ + e₂) = toMS e₁ + toMS e₂ := by
  set s := e₁.support ∪ e₂.support
  have h12 : (e₁ + e₂).support ⊆ s := Finsupp.support_add
  rw [toMS_eq_sum_of_subset (e₁ + e₂) s h12,
      toMS_eq_sum_of_subset e₁ s Finset.subset_union_left,
      toMS_eq_sum_of_subset e₂ s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finsupp.add_apply, Multiset.replicate_add]

private lemma toMS_single_one {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (S : StableSet G) :
    toMS (Finsupp.single S 1) = {S} := by
  rw [toMS_eq_sum_of_subset (Finsupp.single S 1) {S} Finsupp.support_single_subset]
  simp

private lemma toMS_toExp {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (m : Multiset (StableSet G)) :
    toMS (toExp m) = m := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [toExp_zero]
    simp [toMS]
  | cons S m ih =>
    rw [toExp_cons, toMS_add, toMS_single_one, ih, Multiset.singleton_add]

private lemma toExp_toMS {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (e : StableSet G →₀ ℕ) :
    toExp (toMS e) = e := by
  have hadd : ∀ m₁ m₂ : Multiset (StableSet G), toExp (m₁ + m₂) = toExp m₁ + toExp m₂ := by
    intro m₁ m₂; simp [toExp]
  have hsum : ∀ (s : Finset (StableSet G)) (f : StableSet G → Multiset (StableSet G)),
      toExp (∑ S ∈ s, f S) = ∑ S ∈ s, toExp (f S) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [toExp_zero]
    | @insert S s hS ih =>
      rw [Finset.sum_insert hS, Finset.sum_insert hS, hadd, ih]
  have hrep : ∀ (k : ℕ) (S : StableSet G), toExp (Multiset.replicate k S) = Finsupp.single S k := by
    intro k S
    induction k with
    | zero => simp [toExp_zero]
    | succ k ih =>
      rw [Multiset.replicate_succ, toExp_cons, ih, ← Finsupp.single_add, add_comm]
  rw [toMS_eq_sum_of_subset e e.support (Finset.Subset.refl _), hsum]
  ext T
  rw [Finsupp.finsetSum_apply]
  by_cases hT : T ∈ e.support
  · rw [Finset.sum_eq_single T]
    · rw [hrep, Finsupp.single_eq_same]
    · intro S _ hne; rw [hrep, Finsupp.single_eq_of_ne hne.symm]
    · intro hn; exact absurd hT hn
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hT).symm
    · intro S hS
      have hne : S ≠ T := fun h => hT (h ▸ hS)
      rw [hrep, Finsupp.single_eq_of_ne hne.symm]

private lemma stableWeightMap_toExp {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (m : Multiset (StableSet G)) :
    stableWeightMap G (toExp m) = weight m := by
  induction m using Multiset.induction_on with
  | empty => simp [toExp_zero, weight_zero]
  | cons S m ih =>
    rw [toExp_cons, map_add, ih, weight_cons]
    have hs : stableWeightMap G (Finsupp.single S 1) = stableWeight G S := by
      simp [stableWeightMap]
    rw [hs]; rfl

private lemma weight_toMS {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (e : StableSet G →₀ ℕ) :
    weight (toMS e) = stableWeightMap G e := by
  rw [← stableWeightMap_toExp, toExp_toMS]

private def eqvAddCon {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AddCon (StableSet G →₀ ℕ) where
  r u v := Relation.EqvGen (QuadStep G) (toMS u) (toMS v)
  iseqv := ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
            fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩
  add' := fun {_ _ _ _} h1 h2 => by
    rw [toMS_add, toMS_add]
    exact eqvGen_add h1 h2

private theorem quad_iff_eqvGen {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) ↔
      ∀ m₁ m₂ : Multiset (StableSet G), weight m₁ = weight m₂ →
        Relation.EqvGen (QuadStep G) m₁ m₂ := by
  unfold IsGeneratedByQuadraticBinomials toricIdeal
  rw [stable_toricMap]
  constructor
  · intro h m₁ m₂ hw
    have hle : AddCon.ker (stableWeightMap G) ≤ quadCongruence (stableWeightMap G) :=
      all_equal_weights_related (ZMod 2) (stableWeightMap G) h
    have hle2 : quadCongruence (stableWeightMap G) ≤ eqvAddCon G := by
      apply AddCon.addConGen_le.mpr
      rintro _ _ ⟨hwq, a, b, c, d, rfl, rfl⟩
      have hq1 : toMS (quad a b) = a ::ₘ b ::ₘ 0 := by
        simp [quad, toMS_add, toMS_single_one]
      have hq2 : toMS (quad c d) = c ::ₘ d ::ₘ 0 := by
        simp [quad, toMS_add, toMS_single_one]
      have hw' : weight (a ::ₘ b ::ₘ 0) = weight (c ::ₘ d ::ₘ 0) := by
        rw [← hq1, ← hq2, weight_toMS, weight_toMS, hwq]
      change Relation.EqvGen (QuadStep G) (toMS (quad a b)) (toMS (quad c d))
      rw [hq1, hq2]
      exact Relation.EqvGen.rel _ _ ⟨a, b, c, d, 0, hw', rfl, rfl⟩
    have hker : AddCon.ker (stableWeightMap G) (toExp m₁) (toExp m₂) := by
      change stableWeightMap G (toExp m₁) = stableWeightMap G (toExp m₂)
      rw [stableWeightMap_toExp, stableWeightMap_toExp, hw]
    have heqv := hle2 (hle hker)
    change Relation.EqvGen (QuadStep G) (toMS (toExp m₁)) (toMS (toExp m₂)) at heqv
    rwa [toMS_toExp, toMS_toExp] at heqv
  · intro h
    apply weights_related_imp_generate (ZMod 2) (stableWeightMap G)
    intro u v huv
    have hw : weight (toMS u) = weight (toMS v) := by
      rw [weight_toMS, weight_toMS]; exact huv
    have heqv := h (toMS u) (toMS v) hw
    have hrel : ∀ x y : Multiset (StableSet G), Relation.EqvGen (QuadStep G) x y →
        quadCongruence (stableWeightMap G) (toExp x) (toExp y) := by
      intro x y hxy
      induction hxy with
      | rel x y hstep =>
        obtain ⟨S, T, S', T', r, hws, hx, hy⟩ := hstep
        have hx' : toExp x = quad S T + toExp r := by
          rw [hx, toExp_cons, toExp_cons, quad, add_assoc]
        have hy' : toExp y = quad S' T' + toExp r := by
          rw [hy, toExp_cons, toExp_cons, quad, add_assoc]
        have hws' : stableWeightMap G (quad S T) = stableWeightMap G (quad S' T') := by
          have h1 : toExp (S ::ₘ T ::ₘ 0) = quad S T := by
            simp only [toExp_cons, toExp_zero, add_zero, quad]
          have h2 : toExp (S' ::ₘ T' ::ₘ 0) = quad S' T' := by
            simp only [toExp_cons, toExp_zero, add_zero, quad]
          rw [← h1, ← h2, stableWeightMap_toExp, stableWeightMap_toExp, hws]
        have hq : quadCongruence (stableWeightMap G) (quad S T) (quad S' T') :=
          AddConGen.Rel.of _ _ ⟨hws', S, T, S', T', rfl, rfl⟩
        rw [hx', hy']
        exact (quadCongruence (stableWeightMap G)).add hq
          ((quadCongruence (stableWeightMap G)).refl _)
      | refl x => exact (quadCongruence (stableWeightMap G)).refl _
      | symm x y _ ih => exact (quadCongruence (stableWeightMap G)).symm ih
      | trans x y z _ _ ih1 ih2 => exact (quadCongruence (stableWeightMap G)).trans ih1 ih2
    have hres := hrel (toMS u) (toMS v) heqv
    rwa [toExp_toMS, toExp_toMS] at hres

end QuadMoves

/-! ### Part 4: Even pairs, contractions, Kempe equivalence (Bertschi 1990) -/

section KempeBridge

private def IsIndPath {V : Type} (G : SimpleGraph V) (N : ℕ) (q : Fin (N + 1) → V) : Prop :=
  Function.Injective q ∧
  ∀ i j : Fin (N + 1), G.Adj (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

private def EvenPair {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧
  ∀ (N : ℕ) (q : Fin (N + 1) → V), IsIndPath G N q →
    q ⟨0, Nat.zero_lt_succ N⟩ = u → q ⟨N, Nat.lt_succ_self N⟩ = v → Even N

open scoped Classical in
private def contractGraph {V : Type} (G : SimpleGraph V) (z w : V) :
    SimpleGraph {x : V // x ≠ w} where
  Adj a b := a ≠ b ∧
    if a.1 = z then G.Adj z b.1 ∨ G.Adj w b.1
    else if b.1 = z then G.Adj a.1 z ∨ G.Adj a.1 w
    else G.Adj a.1 b.1
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
    by_cases ha : a.1 = z <;> by_cases hb : b.1 = z <;>
      simp only [ha, hb, ↓reduceIte] at h ⊢ <;> tauto⟩⟩
  loopless := ⟨fun a ⟨h, _⟩ => h rfl⟩

open scoped Classical in
private lemma contract_adj_of_ne {V : Type} {G : SimpleGraph V} {z w : V}
    {a b : {x : V // x ≠ w}} (ha : a.1 ≠ z) (hb : b.1 ≠ z) :
    (contractGraph G z w).Adj a b ↔ G.Adj a.1 b.1 := by
  simp only [contractGraph, ha, hb, ↓reduceIte]
  exact ⟨fun h => h.2, fun h => ⟨fun heq => G.loopless.irrefl a.1 (heq ▸ h), h⟩⟩

open scoped Classical in
private lemma contract_adj_left {V : Type} {G : SimpleGraph V} {z w : V}
    {a b : {x : V // x ≠ w}} (ha : a.1 = z) (hb : b.1 ≠ z) :
    (contractGraph G z w).Adj a b ↔ G.Adj z b.1 ∨ G.Adj w b.1 := by
  simp only [contractGraph, ha, ↓reduceIte]
  exact ⟨fun h => h.2, fun h => ⟨fun heq => hb (congrArg Subtype.val heq ▸ ha), h⟩⟩

open scoped Classical in
private lemma contract_adj_right {V : Type} {G : SimpleGraph V} {z w : V}
    {a b : {x : V // x ≠ w}} (ha : a.1 ≠ z) (hb : b.1 = z) :
    (contractGraph G z w).Adj a b ↔ G.Adj a.1 z ∨ G.Adj a.1 w := by
  simp only [contractGraph, ha, hb, ↓reduceIte]
  exact ⟨fun h => h.2, fun h => ⟨fun heq => ha (congrArg Subtype.val heq ▸ hb), h⟩⟩

private inductive IsEvenContractile : ∀ {V : Type}, SimpleGraph V → Prop
  | clique {V : Type} (G : SimpleGraph V) (hc : ∀ u v : V, u ≠ v → G.Adj u v) : IsEvenContractile G
  | step {V : Type} (G : SimpleGraph V) (x y : V) (hep : EvenPair G x y)
      (hrest : IsEvenContractile (contractGraph G x y)) : IsEvenContractile G

private lemma exists_seq_of_walk {V : Type} {G : SimpleGraph V} {D : Set V}
    {a b : ↥D} (p : (G.induce D).Walk a b) :
    ∃ (N : ℕ) (q : Fin (N + 1) → V),
      (∀ i : Fin (N + 1), q i ∈ D) ∧ q ⟨0, Nat.zero_lt_succ N⟩ = a.1 ∧
      q ⟨N, Nat.lt_succ_self N⟩ = b.1 ∧
      ∀ i : Fin N, G.Adj (q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction p with
  | @nil u => exact ⟨0, fun _ => u.1, fun _ => u.2, rfl, rfl, fun i => Fin.elim0 i⟩
  | @cons u v w huv p ih =>
    obtain ⟨N, q, hD, hq0, hqN, hadj⟩ := ih
    let q' : Fin (N + 2) → V := fun i =>
      if h : i.val = 0 then u.1 else q ⟨i.val - 1, by omega⟩
    refine ⟨N + 1, q', ?_, by simp [q'], by simp [q', hqN], ?_⟩
    · intro i; dsimp only [q']; split_ifs
      · exact u.2
      · exact hD _
    · intro i; dsimp only [q']
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, show (0 : ℕ) + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        rw [hq0]; exact huv
      · simp only [hi, ↓reduceDIte, show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have := hadj ⟨i.val - 1, by omega⟩
        convert this using 2; exact Fin.ext (by dsimp only; omega)

private lemma exists_indPath_of_reachable_induce {V : Type} {G : SimpleGraph V} {D : Set V}
    {a b : V} (ha : a ∈ D) (hb : b ∈ D) (hreach : (G.induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ (N : ℕ) (q : Fin (N + 1) → V),
      (∀ i : Fin (N + 1), q i ∈ D) ∧ IsIndPath G N q ∧
      q ⟨0, Nat.zero_lt_succ N⟩ = a ∧ q ⟨N, Nat.lt_succ_self N⟩ = b := by
  classical
  let Good : ℕ → Prop := fun N =>
    ∃ q : Fin (N + 1) → V, (∀ i : Fin (N + 1), q i ∈ D) ∧
      q ⟨0, Nat.zero_lt_succ N⟩ = a ∧ q ⟨N, Nat.lt_succ_self N⟩ = b ∧
      ∀ i : Fin N, G.Adj (q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  have hex : ∃ N, Good N := by
    obtain ⟨wk⟩ := hreach
    obtain ⟨N, q, hD, hq0, hqN, hadj⟩ := exists_seq_of_walk wk
    exact ⟨N, q, hD, hq0, hqN, hadj⟩
  let N := Nat.find hex
  have hmin : ∀ M < N, ¬ Good M := fun M hM => Nat.find_min hex hM
  obtain ⟨q, hD, hq0, hqN, hqadj⟩ := Nat.find_spec hex
  have hq_inj : Function.Injective q := by
    by_contra hni
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    have : ∃ u v : Fin (N + 1), u.val < v.val ∧ q u = q v := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    obtain ⟨u, v, huv, hquv⟩ := this
    let M := N - (v.val - u.val)
    refine hmin M (by omega) ⟨fun t =>
      if t.val ≤ u.val then q ⟨t.val, by omega⟩ else q ⟨t.val + (v.val - u.val), by omega⟩,
      fun t => by dsimp only; split_ifs <;> exact hD _,
      by simpa using hq0,
      by by_cases hvN : v.val = N
         · simp only [show M ≤ u.val by omega, ↓reduceIte]
           have heq : (⟨M, by omega⟩ : Fin (N + 1)) = u := Fin.ext (by dsimp only [M]; omega)
           rw [heq, hquv, show v = ⟨N, Nat.lt_succ_self N⟩ from Fin.ext hvN, hqN]
         · simp only [show ¬ (M ≤ u.val) by omega, ↓reduceIte]
           have heq : (⟨M + (v.val - u.val), by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
             Fin.ext (by dsimp only [M]; omega)
           rw [heq, hqN],
      fun t => ?_⟩
    by_cases ht : t.val < u.val
    · simp only [show t.val ≤ u.val by omega, show t.val + 1 ≤ u.val by omega, ↓reduceIte]
      exact hqadj ⟨t.val, by omega⟩
    · by_cases hte : t.val = u.val
      · simp only [show t.val ≤ u.val by omega, show ¬ (t.val + 1 ≤ u.val) by omega, ↓reduceIte]
        have h1 : (⟨t.val, by omega⟩ : Fin (N + 1)) = u := Fin.ext hte
        have h2 : (⟨t.val + 1 + (v.val - u.val), by omega⟩ : Fin (N + 1)) = ⟨v.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, hquv, h2]; exact hqadj ⟨v.val, by omega⟩
      · simp only [show ¬ (t.val ≤ u.val) by omega, show ¬ (t.val + 1 ≤ u.val) by omega, ↓reduceIte]
        have := hqadj ⟨t.val + (v.val - u.val), by omega⟩
        convert this using 2; exact Fin.ext (by dsimp only; omega)
  have hq_ind : IsIndPath G N q := by
    refine ⟨hq_inj, fun i j => ?_⟩
    have hdir : ∀ u v : Fin (N + 1), u.val ≤ v.val → (G.Adj (q u) (q v) ↔ u.val + 1 = v.val) := by
      intro u v huv
      constructor
      · intro hadj
        by_contra hne1
        have hgap : v.val - u.val ≥ 2 := by
          by_contra hlt; have : u = v := Fin.ext (by omega)
          rw [this] at hadj; exact G.loopless.irrefl _ hadj
        let M := N - (v.val - u.val - 1)
        refine hmin M (by omega) ⟨fun t =>
          if t.val ≤ u.val then q ⟨t.val, by omega⟩ else q ⟨t.val + (v.val - u.val - 1), by omega⟩,
          fun t => by dsimp only; split_ifs <;> exact hD _,
          by simpa using hq0,
          by simp only [show ¬ (M ≤ u.val) by omega, ↓reduceIte]
             have heq : (⟨M + (v.val - u.val - 1), by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
               Fin.ext (by dsimp only [M]; omega)
             rw [heq, hqN],
          fun t => ?_⟩
        by_cases ht : t.val < u.val
        · simp only [show t.val ≤ u.val by omega, show t.val + 1 ≤ u.val by omega, ↓reduceIte]
          exact hqadj ⟨t.val, by omega⟩
        · by_cases hte : t.val = u.val
          · simp only [show t.val ≤ u.val by omega, show ¬ (t.val + 1 ≤ u.val) by omega, ↓reduceIte]
            convert hadj using 2
            · exact Fin.ext hte
            · exact Fin.ext (by dsimp only; omega)
          · simp only [show ¬ (t.val ≤ u.val) by omega, show ¬ (t.val + 1 ≤ u.val) by omega, ↓reduceIte]
            have := hqadj ⟨t.val + (v.val - u.val - 1), by omega⟩
            convert this using 2; exact Fin.ext (by dsimp only; omega)
      · intro h1
        have := hqadj ⟨u.val, by omega⟩
        convert this using 2; exact Fin.ext h1.symm
    by_cases huv : i.val ≤ j.val
    · rw [hdir i j huv]; omega
    · rw [G.adj_comm, hdir j i (by omega)]; omega
  exact ⟨N, q, hD, hq_ind, hq0, hqN⟩

private lemma reachable_induce_congr {V : Type} {G : SimpleGraph V} {D₁ D₂ : Set V}
    (heq : ∀ v, v ∈ D₁ ↔ v ∈ D₂) {a b : V} (ha₁ : a ∈ D₁) (hb₁ : b ∈ D₁)
    (h : (G.induce D₁).Reachable ⟨a, ha₁⟩ ⟨b, hb₁⟩) :
    (G.induce D₂).Reachable ⟨a, (heq a).mp ha₁⟩ ⟨b, (heq b).mp hb₁⟩ := by
  obtain ⟨wk⟩ := h
  suffices ∀ {p q : ↥D₁}, (G.induce D₁).Walk p q →
      (G.induce D₂).Reachable ⟨p.1, (heq p.1).mp p.2⟩ ⟨q.1, (heq q.1).mp q.2⟩ from this wk
  intro p q w
  induction w with
  | @nil p => exact SimpleGraph.Reachable.refl _
  | @cons p q r hpq _ ih =>
    exact (SimpleGraph.Adj.reachable (G := G.induce D₂)
      (u := ⟨p.1, (heq p.1).mp p.2⟩) (v := ⟨q.1, (heq q.1).mp q.2⟩) hpq).trans ih

private lemma reachable_induce_cast {V : Type} {G : SimpleGraph V} {D : Set V}
    {a a' b b' : V} (ha : a ∈ D) (ha' : a' ∈ D) (hb : b ∈ D) (hb' : b' ∈ D)
    (hea : a = a') (heb : b = b')
    (h : (G.induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (G.induce D).Reachable ⟨a', ha'⟩ ⟨b', hb'⟩ := by
  subst hea; subst heb; exact h

private def KempeStep {V : Type} {G : SimpleGraph V} {k : ℕ}
    (f g : G.Coloring (Fin k)) : Prop :=
  ∃ (μ η : Fin k) (u : V) (hu : f u = μ ∨ f u = η), μ ≠ η ∧
    let D : Set V := {v : V | f v = μ ∨ f v = η}
    let K : Set V := {v : V | ∃ hv : v ∈ D, (G.induce D).Reachable ⟨u, hu⟩ ⟨v, hv⟩}
    ∀ v : V, g v = by classical exact if v ∈ K then (if f v = μ then η else μ) else f v

private lemma kempe_switch_build {V : Type} {G : SimpleGraph V} {k : ℕ}
    (f : G.Coloring (Fin k)) (μ η : Fin k) (hμν : μ ≠ η) (u : V) (hu : f u = μ ∨ f u = η) :
    let D : Set V := {v : V | f v = μ ∨ f v = η}
    let K : Set V := {v : V | ∃ hv : v ∈ D, (G.induce D).Reachable ⟨u, hu⟩ ⟨v, hv⟩}
    ∃ g : G.Coloring (Fin k), KempeStep f g ∧
      ∀ v : V, g v = by classical exact if v ∈ K then (if f v = μ then η else μ) else f v := by
  classical
  intro D K
  let fn : V → Fin k := fun v => if v ∈ K then (if f v = μ then η else μ) else f v
  have hval : ∀ {a b : V}, G.Adj a b → fn a ≠ fn b := by
    intro a b hab
    have hfne : f a ≠ f b := f.valid hab
    dsimp only [fn]
    by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
    · have haD := haK.1; have hbD := hbK.1
      simp only [haK, hbK, ↓reduceIte]
      rcases haD with ha | ha <;> rcases hbD with hb | hb
      · exact absurd (ha.trans hb.symm) hfne
      · simp [ha, hb, hμν.symm]
      · simp [ha, hb, hμν, hμν.symm]
      · exact absurd (ha.trans hb.symm) hfne
    · simp only [haK, hbK, ↓reduceIte]
      have hb_notD : b ∉ D := fun hbD => hbK ⟨hbD, haK.2.trans (SimpleGraph.Adj.reachable (G := G.induce D) (u := ⟨a, haK.1⟩) (v := ⟨b, hbD⟩) hab)⟩
      obtain ⟨h1, h2⟩ := not_or.mp hb_notD
      split_ifs
      · exact fun heq => h2 heq.symm
      · exact fun heq => h1 heq.symm
    · simp only [haK, hbK, ↓reduceIte]
      have ha_notD : a ∉ D := fun haD => haK ⟨haD, hbK.2.trans (SimpleGraph.Adj.reachable (G := G.induce D) (u := ⟨b, hbK.1⟩) (v := ⟨a, haD⟩) hab.symm)⟩
      obtain ⟨h1, h2⟩ := not_or.mp ha_notD
      split_ifs
      · exact fun heq => h2 heq
      · exact fun heq => h1 heq
    · simp only [haK, hbK, ↓reduceIte]; exact hfne
  exact ⟨⟨fn, hval⟩, ⟨μ, η, u, hu, hμν, fun _ => rfl⟩, fun _ => rfl⟩

private lemma kempe_swap_clique {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : ∀ u v : V, u ≠ v → G.Adj u v) (f : G.Coloring (Fin k))
    (μ η : Fin k) (hμν : μ ≠ η) (u : V) (hu : f u = μ ∨ f u = η) :
    ∃ g : G.Coloring (Fin k), KempeStep f g ∧
      ∀ v : V, g v = if f v = μ then η else if f v = η then μ else f v := by
  classical
  obtain ⟨g, hstep, hg⟩ := kempe_switch_build f μ η hμν u hu
  refine ⟨g, hstep, fun v => ?_⟩
  rw [hg v]
  by_cases hvD : f v = μ ∨ f v = η
  · have hvK : v ∈ {x : V | ∃ hx : x ∈ {w : V | f w = μ ∨ f w = η},
        (G.induce {w : V | f w = μ ∨ f w = η}).Reachable ⟨u, hu⟩ ⟨x, hx⟩} := by
      refine ⟨hvD, ?_⟩
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (hc u v huv)
    simp only [hvK, ↓reduceIte]
    rcases hvD with h | h <;> simp [h]
  · have hnvK : v ∉ {x : V | ∃ hx : x ∈ {w : V | f w = μ ∨ f w = η},
        (G.induce {w : V | f w = μ ∨ f w = η}).Reachable ⟨u, hu⟩ ⟨x, hx⟩} := fun ⟨h, _⟩ => hvD h
    obtain ⟨h1, h2⟩ := not_or.mp hvD
    simp [h1, h2]

private theorem ec_kempe_equiv_aux : ∀ {V : Type} {G : SimpleGraph V},
    IsEvenContractile G → ∀ [Fintype V] {k : ℕ} (f g : G.Coloring (Fin k)),
      Relation.EqvGen KempeStep f g := by
  intro V G hec
  induction hec with
  | @clique W H hc =>
    intro _ k f g
    classical
    have hgen : ∀ d : ℕ, ∀ f₀ : H.Coloring (Fin k),
        (Finset.univ.filter fun v : W => f₀ v ≠ g v).card ≤ d →
        Relation.EqvGen KempeStep f₀ g := by
      intro d
      induction d with
      | zero =>
        intro f₀ hd
        have heq : f₀ = g := DFunLike.ext f₀ g fun v => by
          by_contra hne
          have hmem : v ∈ Finset.univ.filter (fun x : W => f₀ x ≠ g x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
          have hpos : 0 < (Finset.univ.filter fun x : W => f₀ x ≠ g x).card :=
            Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        rw [heq]; exact Relation.EqvGen.refl g
      | succ d ih =>
        intro f₀ hd
        by_cases hz : (Finset.univ.filter fun x : W => f₀ x ≠ g x).card = 0
        · have heq : f₀ = g := DFunLike.ext f₀ g fun v => by
            by_contra hne
            have hpos : 0 < (Finset.univ.filter fun x : W => f₀ x ≠ g x).card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩⟩
            omega
          rw [heq]; exact Relation.EqvGen.refl g
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
          have hune : f₀ u ≠ g u := (Finset.mem_filter.mp hu).2
          obtain ⟨f₁, hst, hf₁⟩ := kempe_swap_clique hc f₀ (f₀ u) (g u) hune u (Or.inl rfl)
          have hss : (Finset.univ.filter fun x : W => f₁ x ≠ g x) ⊂
              (Finset.univ.filter fun x : W => f₀ x ≠ g x) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · have hxf : f₁ x ≠ g x := (Finset.mem_filter.mp hx).2
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ x, fun h0 => ?_⟩
              have hx1 := hf₁ x
              by_cases h1 : f₀ x = f₀ u
              · have : x = u := by by_contra hxu; exact f₀.valid (hc x u hxu) h1
                subst this; exact hune h0
              · by_cases h2 : f₀ x = g u
                · have : x = u := by by_contra hxu; exact g.valid (hc x u hxu) (h0.symm.trans h2)
                  subst this; exact hune h0
                · rw [if_neg h1, if_neg h2] at hx1; exact hxf (hx1.trans h0)
            · have hum : u ∈ Finset.univ.filter (fun x : W => f₁ x ≠ g x) := by rw [heq]; exact hu
              have h1 := hf₁ u; simp at h1
              exact (Finset.mem_filter.mp hum).2 h1
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hst)
            (ih f₁ (by have := Finset.card_lt_card hss; omega))
    exact hgen _ f le_rfl
  | @step W H x y hep _ ih =>
    intro _ k f g
    classical
    let H' := contractGraph H x y
    let x' : {v : W // v ≠ y} := ⟨x, hep.1⟩
    have halign : ∀ h : H.Coloring (Fin k),
        ∃ h' : H.Coloring (Fin k), h' x = h' y ∧ Relation.EqvGen KempeStep h h' := by
      intro h
      by_cases hxy : h x = h y
      · exact ⟨h, hxy, Relation.EqvGen.refl h⟩
      · obtain ⟨h', hstep, hh'⟩ := kempe_switch_build h (h x) (h y) hxy x (Or.inl rfl)
        let D : Set W := {v : W | h v = h x ∨ h v = h y}
        have hy_not : y ∉ {v : W | ∃ hv : v ∈ D, (H.induce D).Reachable ⟨x, Or.inl rfl⟩ ⟨v, hv⟩} := by
          rintro ⟨hyD, hreach⟩
          obtain ⟨N, q, hqD, hq_ind, hq0, hqN⟩ := exists_indPath_of_reachable_induce (D := D) (Or.inl rfl) hyD hreach
          have hflip : ∀ i : ℕ, (hi : i ≤ N) →
              (Even i ∧ h (q ⟨i, by omega⟩) = h x) ∨ (Odd i ∧ h (q ⟨i, by omega⟩) = h y) := by
            intro i
            induction i with
            | zero => intro _; exact Or.inl ⟨Even.zero, by rw [hq0]⟩
            | succ i ih' =>
              intro hi
              have hadj : H.Adj (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩) :=
                (hq_ind.2 _ _).mpr (Or.inl rfl)
              have hne := h.valid hadj
              rcases ih' (by omega) with ⟨he, hi0⟩ | ⟨ho, hi1⟩
              · rcases hqD ⟨i + 1, by omega⟩ with h0 | h1
                · exact absurd (hi0.trans h0.symm) hne
                · exact Or.inr ⟨by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega, h1⟩
              · rcases hqD ⟨i + 1, by omega⟩ with h0 | h1
                · exact Or.inl ⟨by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega, h0⟩
                · exact absurd (hi1.trans h1.symm) hne
          have hNe := hep.2.2 N q hq_ind hq0 hqN
          rcases hflip N le_rfl with ⟨_, hNx⟩ | ⟨hNo, _⟩
          · rw [hqN] at hNx; exact hxy hNx.symm
          · rw [Nat.even_iff] at hNe; rw [Nat.odd_iff] at hNo; omega
        refine ⟨h', ?_, Relation.EqvGen.rel _ _ hstep⟩
        rw [hh' x, hh' y]
        have hx_in : x ∈ {v : W | ∃ hv : v ∈ D, (H.induce D).Reachable ⟨x, Or.inl rfl⟩ ⟨v, hv⟩} :=
          ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩
        rw [if_pos hx_in, if_neg hy_not, if_pos rfl]
    let desc : ∀ h : H.Coloring (Fin k), h x = h y → H'.Coloring (Fin k) := fun h hxy =>
      ⟨fun v => h v.1, by
        intro a b hab
        by_cases ha : a.1 = x
        · have hb : b.1 ≠ x := fun hb => H'.loopless.irrefl a (Subtype.ext (ha.trans hb.symm) ▸ hab)
          rcases (contract_adj_left ha hb).mp hab with h1 | h2
          · rw [ha]; exact h.valid h1
          · rw [ha, hxy]; exact h.valid h2
        · by_cases hb : b.1 = x
          · rcases (contract_adj_right ha hb).mp hab with h1 | h2
            · rw [hb]; exact h.valid h1
            · rw [hb, hxy]; exact h.valid h2
          · exact h.valid ((contract_adj_of_ne ha hb).mp hab)⟩
    let lift : H'.Coloring (Fin k) → H.Coloring (Fin k) := fun h =>
      ⟨fun v => if hv : v = y then h x' else h ⟨v, hv⟩, by
        intro a b hab
        by_cases ha : a = y
        · rw [ha] at hab
          have hb : b ≠ y := (H.ne_of_adj hab).symm
          have hbx : b ≠ x := fun hbx => hep.2.1 (hbx ▸ hab.symm)
          simp only [ha, ↓reduceDIte, hb]
          exact h.valid ((contract_adj_left (a := x') (b := ⟨b, hb⟩) rfl hbx).mpr (Or.inr hab))
        · by_cases hb : b = y
          · rw [hb] at hab
            have hax : a ≠ x := fun hax => hep.2.1 (hax ▸ hab)
            simp only [ha, hb, ↓reduceDIte]
            exact h.valid ((contract_adj_right (a := ⟨a, ha⟩) (b := x') hax rfl).mpr (Or.inr hab))
          · simp only [ha, hb, ↓reduceDIte]
            by_cases hax : a = x
            · have hbx : b ≠ x := fun hbx => H.loopless.irrefl x (by rw [hax, hbx] at hab; exact hab)
              exact h.valid ((contract_adj_left (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hax hbx).mpr (Or.inl (hax ▸ hab)))
            · by_cases hbx : b = x
              · exact h.valid ((contract_adj_right (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hax hbx).mpr (Or.inl (hbx ▸ hab)))
              · exact h.valid ((contract_adj_of_ne (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hax hbx).mpr hab)⟩
    have hlift_desc : ∀ (h : H.Coloring (Fin k)) (hxy : h x = h y), lift (desc h hxy) = h := by
      intro h hxy; apply DFunLike.ext; intro v; dsimp only [lift, desc]
      by_cases hv : v = y
      · subst hv; simpa [x'] using hxy
      · simp [hv]
    have hlift_step : ∀ {h₁ h₂ : H'.Coloring (Fin k)}, KempeStep h₁ h₂ →
        Relation.EqvGen KempeStep (lift h₁) (lift h₂) := by
      intro h₁ h₂ ⟨μ, η, u, hu, hμν, hh₂⟩
      let D' : Set {v : W // v ≠ y} := {v | h₁ v = μ ∨ h₁ v = η}
      let K' : Set {v : W // v ≠ y} := {v | ∃ hv : v ∈ D', (H'.induce D').Reachable ⟨u, hu⟩ ⟨v, hv⟩}
      let D : Set W := {v | lift h₁ v = μ ∨ lift h₁ v = η}
      have hlift_eq_mem : ∀ v : W, v ∈ D ↔ (∃ hv : v ≠ y, (⟨v, hv⟩ : {w : W // w ≠ y}) ∈ D') ∨ (v = y ∧ x' ∈ D') := by
        intro v; dsimp only [D, D', lift]
        by_cases hv : v = y
        · subst hv; simp
        · simp [hv]
      have hproj_walk : ∀ {p q : ↥D}, (H.induce D).Walk p q →
          ∃ (hp : (if h : p.1 = y then x' else ⟨p.1, h⟩) ∈ D')
            (hq : (if h : q.1 = y then x' else ⟨q.1, h⟩) ∈ D'),
            (H'.induce D').Reachable ⟨_, hp⟩ ⟨_, hq⟩ := by
        intro p q wk
        induction wk with
        | @nil p =>
          have hpD' : (if h : p.1 = y then x' else ⟨p.1, h⟩) ∈ D' := by
            rcases (hlift_eq_mem p.1).mp p.2 with ⟨hv, hD'⟩ | ⟨hv, hD'⟩
            · simpa [hv] using hD'
            · simpa [hv] using hD'
          exact ⟨hpD', hpD', SimpleGraph.Reachable.refl _⟩
        | @cons p q r hpq _ ihw =>
          obtain ⟨hqD', hrD', hrest⟩ := ihw
          have hpD' : (if h : p.1 = y then x' else ⟨p.1, h⟩) ∈ D' := by
            rcases (hlift_eq_mem p.1).mp p.2 with ⟨hv, hD'⟩ | ⟨hv, hD'⟩
            · simpa [hv] using hD'
            · simpa [hv] using hD'
          refine ⟨hpD', hrD', ?_⟩
          have hpq_ne : p.1 ≠ q.1 := H.ne_of_adj hpq
          by_cases hpeq : (if h : p.1 = y then x' else ⟨p.1, h⟩) = (if h : q.1 = y then x' else ⟨q.1, h⟩)
          · have : (⟨_, hpD'⟩ : ↥D') = ⟨_, hqD'⟩ := Subtype.ext hpeq
            rwa [this]
          · refine (SimpleGraph.Adj.reachable (G := H'.induce D') ?_).trans hrest
            show H'.Adj _ _
            by_cases hp : p.1 = y
            · have hq : q.1 ≠ y := fun hq => hpq_ne (hp.trans hq.symm)
              have hqx : q.1 ≠ x := fun hqx => hep.2.1 (by rw [← hqx, ← hp]; exact hpq.symm)
              simp only [dif_pos hp, dif_neg hq]
              exact (contract_adj_left (a := x') (b := ⟨q.1, hq⟩) rfl hqx).mpr (Or.inr (by show H.Adj y q.1; rw [← hp]; exact hpq))
            · by_cases hq : q.1 = y
              · have hpx : p.1 ≠ x := fun hpx => hep.2.1 (by rw [← hpx, ← hq]; exact hpq)
                simp only [dif_neg hp, dif_pos hq]
                exact (contract_adj_right (a := ⟨p.1, hp⟩) (b := x') hpx rfl).mpr (Or.inr (by show H.Adj p.1 y; rw [← hq]; exact hpq))
              · simp only [dif_neg hp, dif_neg hq]
                by_cases hpx : p.1 = x
                · have hqx : q.1 ≠ x := fun hqx => hpq_ne (hpx.trans hqx.symm)
                  exact (contract_adj_left (a := ⟨p.1, hp⟩) (b := ⟨q.1, hq⟩) hpx hqx).mpr (Or.inl (hpx ▸ hpq))
                · by_cases hqx : q.1 = x
                  · exact (contract_adj_right (a := ⟨p.1, hp⟩) (b := ⟨q.1, hq⟩) hpx hqx).mpr (Or.inl (hqx ▸ hpq))
                  · exact (contract_adj_of_ne (a := ⟨p.1, hp⟩) (b := ⟨q.1, hq⟩) hpx hqx).mpr hpq
      have hproj_reach : ∀ {a b : W} (ha : a ∈ D) (hb : b ∈ D),
          (H.induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
          ∃ (hpa : (if h : a = y then x' else ⟨a, h⟩) ∈ D')
            (hpb : (if h : b = y then x' else ⟨b, h⟩) ∈ D'),
            (H'.induce D').Reachable ⟨_, hpa⟩ ⟨_, hpb⟩ := by
        intro a b ha hb ⟨wk⟩
        exact hproj_walk wk
      by_cases hxK' : x' ∈ K'
      · have hxD : x ∈ D := by
          rcases hxK'.1 with h | h <;> simp [D, lift, hep.1, x', h]
        have hyD : y ∈ D := by
          rcases hxK'.1 with h | h <;> simp [D, lift, h]
        let Kx : Set W := {v | ∃ hv : v ∈ D, (H.induce D).Reachable ⟨x, hxD⟩ ⟨v, hv⟩}
        let Ky : Set W := {v | ∃ hv : v ∈ D, (H.induce D).Reachable ⟨y, hyD⟩ ⟨v, hv⟩}
        have hlift_reach : ∀ v : {w : W // w ≠ y}, v ∈ K' → v.1 ∈ Kx ∨ v.1 ∈ Ky := by
          intro v hvK'
          have hr' : (H'.induce D').Reachable ⟨x', hxK'.1⟩ ⟨v, hvK'.1⟩ := hxK'.2.symm.trans hvK'.2
          obtain ⟨N, q, hqD', hq_ind, hq0, hqN⟩ := exists_indPath_of_reachable_induce hxK'.1 hvK'.1 hr'
          by_cases hN0 : N = 0
          · subst hN0
            have hvx : v = x' := by rw [← hqN, ← hq0]
            left; rw [hvx]; exact ⟨hxD, SimpleGraph.Reachable.refl _⟩
          · have hq_not_x : ∀ i : ℕ, 0 < i → (hi : i ≤ N) → q ⟨i, by omega⟩ ≠ x' := by
              intro i hi0 hiN heq
              rw [← hq0] at heq
              have := congrArg Fin.val (hq_ind.1 heq); dsimp only at this; omega
            have hq_memD : ∀ i : ℕ, (hi : i ≤ N) → 0 < i → (q ⟨i, by omega⟩).1 ∈ D := by
              intro i hi hi0
              exact (hlift_eq_mem _).mpr (Or.inl ⟨(q ⟨i, by omega⟩).2, hqD' _⟩)
            have hchain : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi : i ≤ N) →
                (H.induce D).Reachable ⟨(q ⟨1, by omega⟩).1, hq_memD 1 (by omega) (by omega)⟩
                  ⟨(q ⟨i, by omega⟩).1, hq_memD i hi (by omega)⟩ := by
              intro i
              induction i with
              | zero => intro h; omega
              | succ i ihi =>
                intro _ hi
                by_cases hi0 : i = 0
                · subst hi0; exact SimpleGraph.Reachable.refl _
                · refine (ihi (by omega) (by omega)).trans (SimpleGraph.Adj.reachable ?_)
                  have ha := (hq_ind.2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩).mpr (Or.inl rfl)
                  exact (contract_adj_of_ne (fun h => hq_not_x i (by omega) (by omega) (Subtype.ext h))
                    (fun h => hq_not_x (i + 1) (by omega) hi (Subtype.ext h))).mp ha
            have h01 : H.Adj x (q ⟨1, by omega⟩).1 ∨ H.Adj y (q ⟨1, by omega⟩).1 := by
              have ha := (hq_ind.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
              rw [hq0] at ha
              exact (contract_adj_left (a := x') rfl (fun h => hq_not_x 1 (by omega) (by omega) (Subtype.ext h))).mp ha
            have h1N := hchain N (by omega) le_rfl
            have hv_eq : (q ⟨N, by omega⟩).1 = v.1 := congrArg Subtype.val hqN
            rcases h01 with hx1 | hy1
            · left
              exact ⟨hv_eq ▸ hq_memD N le_rfl (by omega),
                (SimpleGraph.Adj.reachable (G := H.induce D) (u := ⟨x, hxD⟩)
                  (v := ⟨(q ⟨1, by omega⟩).1, hq_memD 1 (by omega) (by omega)⟩) hx1).trans
                  (reachable_induce_cast _ _ _ _ rfl hv_eq h1N)⟩
            · right
              exact ⟨hv_eq ▸ hq_memD N le_rfl (by omega),
                (SimpleGraph.Adj.reachable (G := H.induce D) (u := ⟨y, hyD⟩)
                  (v := ⟨(q ⟨1, by omega⟩).1, hq_memD 1 (by omega) (by omega)⟩) hy1).trans
                  (reachable_induce_cast _ _ _ _ rfl hv_eq h1N)⟩
        have hmem_iff : ∀ v : W, (v ∈ Kx ∨ v ∈ Ky) ↔
            (if h : v = y then x' else ⟨v, h⟩) ∈ K' := by
          intro v
          constructor
          · rintro (⟨hvD, hr⟩ | ⟨hvD, hr⟩)
            · obtain ⟨hxD', hvD', hr'⟩ := hproj_reach hxD hvD hr
              have hpx : (if h : x = y then x' else ⟨x, h⟩) = x' := by simp [hep.1, x']
              exact ⟨hvD', hxK'.2.trans (reachable_induce_cast hxD' hxK'.1 hvD' hvD' hpx rfl hr')⟩
            · obtain ⟨hyD', hvD', hr'⟩ := hproj_reach hyD hvD hr
              have hpy : (if h : y = y then x' else ⟨y, h⟩) = x' := by simp
              exact ⟨hvD', hxK'.2.trans (reachable_induce_cast hyD' hxK'.1 hvD' hvD' hpy rfl hr')⟩
          · intro hK'
            by_cases hv : v = y
            · subst hv; exact Or.inr ⟨hyD, SimpleGraph.Reachable.refl _⟩
            · simp only [hv, ↓reduceDIte] at hK'
              exact hlift_reach ⟨v, hv⟩ hK'
        obtain ⟨hmid, hst1, hhmid⟩ := kempe_switch_build (lift h₁) μ η hμν x (by simpa [D] using hxD)
        by_cases hyKx : y ∈ Kx
        · have hKeq : ∀ v : W, v ∈ Kx ↔ (v ∈ Kx ∨ v ∈ Ky) := fun v =>
            ⟨Or.inl, fun h => h.elim id fun ⟨hvD, hr⟩ => ⟨hvD, hyKx.2.trans hr⟩⟩
          have heq_h : hmid = lift h₂ := DFunLike.ext hmid (lift h₂) fun v => by
            rw [hhmid v]
            have hK_iff : v ∈ Kx ↔ (if h : v = y then x' else ⟨v, h⟩) ∈ K' :=
              (hKeq v).trans (hmem_iff v)
            by_cases hv : v = y
            · rw [hv] at hK_iff ⊢
              simp only [↓reduceDIte] at hK_iff
              have hl1 : lift h₁ y = h₁ x' := dif_pos rfl
              rw [show lift h₂ y = h₂ x' from dif_pos rfl, hh₂ x',
                if_pos (hK_iff.mpr hxK'), if_pos hxK']
              exact if_congr (by rw [hl1]) rfl rfl
            · simp only [hv, ↓reduceDIte] at hK_iff
              have hl1 : lift h₁ v = h₁ ⟨v, hv⟩ := dif_neg hv
              rw [show lift h₂ v = h₂ ⟨v, hv⟩ from dif_neg hv, hh₂ ⟨v, hv⟩]
              by_cases hkx : v ∈ Kx
              · rw [if_pos hkx, if_pos (hK_iff.mp hkx)]
                exact if_congr (by rw [hl1]) rfl rfl
              · rw [if_neg hkx, if_neg (mt hK_iff.mpr hkx)]
                exact hl1
          rw [← heq_h]; exact Relation.EqvGen.rel _ _ hst1
        · -- second switch on Ky in hmid
          have hmid_y : hmid y = lift h₁ y := by rw [hhmid y]; exact if_neg hyKx
          have hyD_mid : hmid y = μ ∨ hmid y = η := by rwa [hmid_y]
          obtain ⟨hfin, hst2, hhfin⟩ := kempe_switch_build hmid μ η hμν y hyD_mid
          let Dmid : Set W := {v | hmid v = μ ∨ hmid v = η}
          have hDmid_iff : ∀ v : W, v ∈ Dmid ↔ v ∈ D := by
            intro v; change (hmid v = μ ∨ hmid v = η) ↔ (lift h₁ v = μ ∨ lift h₁ v = η)
            rw [hhmid v]
            by_cases hv : v ∈ Kx
            · rw [if_pos hv]
              rcases hv.1 with h | h <;> simp [h, hμν, hμν.symm]
            · rw [if_neg hv]
          have hKy_eq : ∀ v : W,
              (∃ hv : v ∈ Dmid, (H.induce Dmid).Reachable ⟨y, hyD_mid⟩ ⟨v, hv⟩) ↔ v ∈ Ky := by
            intro v
            constructor
            · rintro ⟨hv, hr⟩
              exact ⟨(hDmid_iff v).mp hv, reachable_induce_congr hDmid_iff hyD_mid hv hr⟩
            · rintro ⟨hv, hr⟩
              exact ⟨(hDmid_iff v).mpr hv, reachable_induce_congr (fun w => (hDmid_iff w).symm) hyD hv hr⟩
          have hdisj_xy : ∀ v : W, ¬ (v ∈ Kx ∧ v ∈ Ky) := fun v ⟨h1, h2⟩ =>
            hyKx ⟨hyD, h1.2.trans h2.2.symm⟩
          have heq_h : hfin = lift h₂ := DFunLike.ext hfin (lift h₂) fun v => by
            rw [hhfin v]
            have hk_iff := hKy_eq v
            have hv_mid := hhmid v
            have hm := hmem_iff v
            trans (if v ∈ Ky then (if lift h₁ v = μ then η else μ) else if v ∈ Kx then (if lift h₁ v = μ then η else μ) else lift h₁ v)
            · by_cases hky : v ∈ Ky
              · have hnkx : v ∉ Kx := fun h => hdisj_xy v ⟨h, hky⟩
                have hdm : v ∈ {w : W | ∃ hw : w ∈ Dmid, (H.induce Dmid).Reachable ⟨y, hyD_mid⟩ ⟨w, hw⟩} := hk_iff.mpr hky
                rw [if_pos hky]
                trans (if hmid v = μ then η else μ)
                · exact if_pos hdm
                · rw [hv_mid.trans (if_neg hnkx)]
              · have hdm : v ∉ {w : W | ∃ hw : w ∈ Dmid, (H.induce Dmid).Reachable ⟨y, hyD_mid⟩ ⟨w, hw⟩} := mt hk_iff.mp hky
                rw [if_neg hky]
                trans (hmid v)
                · exact if_neg hdm
                · by_cases hkx : v ∈ Kx
                  · rw [if_pos hkx]; exact hv_mid.trans (if_pos hkx)
                  · rw [if_neg hkx]; exact hv_mid.trans (if_neg hkx)
            · by_cases hv : v = y
              · have hl1 : lift h₁ y = h₁ x' := dif_pos rfl
                have hky : y ∈ Ky := ⟨hyD, SimpleGraph.Reachable.refl _⟩
                rw [hv, show lift h₂ y = h₂ x' from dif_pos rfl, hh₂ x', if_pos hky, if_pos hxK']
                by_cases hc : h₁ x' = μ
                · rw [if_pos (hl1.trans hc), if_pos hc]
                · rw [if_neg (mt hl1.symm.trans hc), if_neg hc]
              · simp only [hv, ↓reduceDIte] at hm
                have hl1 : lift h₁ v = h₁ ⟨v, hv⟩ := dif_neg hv
                rw [show lift h₂ v = h₂ ⟨v, hv⟩ from dif_neg hv, hh₂ ⟨v, hv⟩]
                by_cases hkx : v ∈ Kx
                · have hnky : v ∉ Ky := fun h => hdisj_xy v ⟨hkx, h⟩
                  rw [if_neg hnky, if_pos hkx, if_pos (hm.mp (Or.inl hkx))]
                  by_cases hc : h₁ ⟨v, hv⟩ = μ
                  · rw [if_pos (hl1.trans hc), if_pos hc]
                  · rw [if_neg (mt hl1.symm.trans hc), if_neg hc]
                · by_cases hky : v ∈ Ky
                  · rw [if_pos hky, if_pos (hm.mp (Or.inr hky))]
                    by_cases hc : h₁ ⟨v, hv⟩ = μ
                    · rw [if_pos (hl1.trans hc), if_pos hc]
                    · rw [if_neg (mt hl1.symm.trans hc), if_neg hc]
                  · have hnk' : (⟨v, hv⟩ : {w : W // w ≠ y}) ∉ K' := fun h => (hm.mpr h).elim hkx hky
                    rw [if_neg hky, if_neg hkx, if_neg hnk']
                    exact hl1
          rw [← heq_h]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hst1) (Relation.EqvGen.rel _ _ hst2)
      · -- x' ∉ K': single Kempe switch on u.1 in H!
        have huD : u.1 ∈ D := by rcases hu with h | h <;> simp [D, lift, u.2, h]
        obtain ⟨hmid, hst, hhmid⟩ := kempe_switch_build (lift h₁) μ η hμν u.1 huD
        let Ku : Set W := {v | ∃ hv : v ∈ D, (H.induce D).Reachable ⟨u.1, huD⟩ ⟨v, hv⟩}
        have hKu_iff : ∀ v : W, v ∈ Ku ↔ ∃ hv : v ≠ y, (⟨v, hv⟩ : {w : W // w ≠ y}) ∈ K' := by
          intro v
          constructor
          · rintro ⟨hvD, hr⟩
            obtain ⟨huD', hvD', hr'⟩ := hproj_reach huD hvD hr
            have hpu : (if h : u.1 = y then x' else ⟨u.1, h⟩) = u := by simp [u.2]
            have hvu : (if h : v = y then x' else ⟨v, h⟩) ∈ K' :=
              ⟨hvD', reachable_induce_cast huD' hu hvD' hvD' hpu rfl hr'⟩
            by_cases hvy : v = y
            · subst hvy; simp at hvu; exact absurd hvu hxK'
            · exact ⟨hvy, by simpa [hvy] using hvu⟩
          · rintro ⟨hvy, hvK'⟩
            obtain ⟨N, q, hqD', hq_ind, hq0, hqN⟩ := exists_indPath_of_reachable_induce (D := D') hu hvK'.1 hvK'.2
            have hq_not_x : ∀ i : ℕ, (hi : i ≤ N) → q ⟨i, by omega⟩ ≠ x' := fun i hi heq =>
              let hqi : q ⟨i, by omega⟩ ∈ D' := hqD' ⟨i, by omega⟩
              have hxi : x' ∈ D' := heq ▸ hqi
              hxK' ⟨hxi, by
                have hsub : ∀ j : ℕ, (hj : j ≤ i) →
                    (H'.induce D').Reachable ⟨u, hu⟩ ⟨q ⟨j, by omega⟩, hqD' ⟨j, by omega⟩⟩ := by
                  intro j; induction j with
                  | zero => intro _; exact (show (⟨q ⟨0, by omega⟩, hqD' ⟨0, by omega⟩⟩ : ↥D') = ⟨u, hu⟩ from Subtype.ext hq0) ▸ SimpleGraph.Reachable.refl _
                  | succ j ihj => intro hj; exact (ihj (by omega)).trans (SimpleGraph.Adj.reachable ((hq_ind.2 ⟨j, by omega⟩ ⟨j + 1, by omega⟩).mpr (Or.inl rfl)))
                exact reachable_induce_cast (D := D') hu hu hqi hxi rfl heq (hsub i le_rfl)⟩
            have hq_memD : ∀ i : ℕ, (hi : i ≤ N) → (q ⟨i, by omega⟩).1 ∈ D := fun i hi =>
              (hlift_eq_mem _).mpr (Or.inl ⟨(q ⟨i, by omega⟩).2, hqD' _⟩)
            have hchain : ∀ i : ℕ, (hi : i ≤ N) →
                (H.induce D).Reachable ⟨u.1, huD⟩ ⟨(q ⟨i, by omega⟩).1, hq_memD i hi⟩ := by
              intro i; induction i with
              | zero =>
                intro _
                have h0eq : (q ⟨0, by omega⟩).1 = u.1 := congrArg Subtype.val hq0
                exact reachable_induce_cast huD huD huD (hq_memD 0 (by omega)) rfl h0eq.symm (SimpleGraph.Reachable.refl _)
              | succ i ihi =>
                intro hi
                refine (ihi (by omega)).trans (SimpleGraph.Adj.reachable ?_)
                exact (contract_adj_of_ne (fun h => hq_not_x i (by omega) (Subtype.ext h))
                  (fun h => hq_not_x (i + 1) hi (Subtype.ext h))).mp
                    ((hq_ind.2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩).mpr (Or.inl rfl))
            have hv_eq : (q ⟨N, by omega⟩).1 = v := congrArg Subtype.val hqN
            exact ⟨hv_eq ▸ hq_memD N le_rfl,
              reachable_induce_cast huD huD (hq_memD N le_rfl) (hv_eq ▸ hq_memD N le_rfl) rfl hv_eq (hchain N le_rfl)⟩
        have heq_h : hmid = lift h₂ := DFunLike.ext hmid (lift h₂) fun v => by
          rw [hhmid v]
          by_cases hv : v = y
          · have hl1 : lift h₁ y = h₁ x' := dif_pos rfl
            have hny : y ∉ Ku := fun h => by obtain ⟨h1, _⟩ := (hKu_iff y).mp h; exact h1 rfl
            rw [hv, show lift h₂ y = h₂ x' from dif_pos rfl, hh₂ x', if_neg hny, if_neg hxK']
            exact hl1
          · have hl1 : lift h₁ v = h₁ ⟨v, hv⟩ := dif_neg hv
            rw [show lift h₂ v = h₂ ⟨v, hv⟩ from dif_neg hv, hh₂ ⟨v, hv⟩]
            have hiff : v ∈ Ku ↔ (⟨v, hv⟩ : {w : W // w ≠ y}) ∈ K' := by
              rw [hKu_iff v]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩
            by_cases hku : v ∈ Ku
            · rw [if_pos hku, if_pos (hiff.mp hku)]
              exact if_congr (by rw [hl1]) rfl rfl
            · rw [if_neg hku, if_neg (mt hiff.mpr hku)]
              exact hl1
        rw [← heq_h]; exact Relation.EqvGen.rel _ _ hst
    have hlift_eqv : ∀ {h₁ h₂ : H'.Coloring (Fin k)}, Relation.EqvGen KempeStep h₁ h₂ →
        Relation.EqvGen KempeStep (lift h₁) (lift h₂) := by
      intro h₁ h₂ hr
      induction hr with
      | rel _ _ hst => exact hlift_step hst
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ihr => exact Relation.EqvGen.symm _ _ ihr
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    obtain ⟨f', hfxy, hfrel⟩ := halign f
    obtain ⟨g', hgxy, hgrel⟩ := halign g
    have hmid := hlift_eqv (ih (desc f' hfxy) (desc g' hgxy))
    rw [hlift_desc f' hfxy, hlift_desc g' hgxy] at hmid
    exact Relation.EqvGen.trans _ _ _ hfrel (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ hgrel))

private theorem ec_kempe_equiv {V : Type} [Fintype V] {G : SimpleGraph V}
    (hec : IsEvenContractile G) {k : ℕ} (f g : G.Coloring (Fin k)) :
    Relation.EqvGen KempeStep f g :=
  ec_kempe_equiv_aux hec f g

/-! ### Part 5: Replication graphs & Ohsugi-Tsuchiya Theorem `quadgene` -/

private def repGraph {V : Type} (G : SimpleGraph V) (a : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (a v)) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private theorem repGraph_forbid_twinFree {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    {a : V → ℕ}
    (htf : ∀ x y : W, x ≠ y → F.Adj x y → ∃ z : W, z ≠ x ∧ z ≠ y ∧ ¬ (F.Adj x z ↔ F.Adj y z))
    (h : Nonempty (F ↪g repGraph G a)) : Nonempty (F ↪g G) := by
  obtain ⟨e⟩ := h
  have hinj : Function.Injective (fun x : W => (e x).1) := by
    intro x y hxy
    by_contra hne
    have hadj : F.Adj x y := e.map_rel_iff.mp ⟨fun h => hne (e.injective h), Or.inl hxy⟩
    obtain ⟨z, hzx, hzy, hdiff⟩ := htf x y hne hadj
    by_cases hzx_eq : (e z).1 = (e x).1
    · have h1 : F.Adj x z := e.map_rel_iff.mp ⟨fun h => hzx (e.injective h).symm, Or.inl hzx_eq.symm⟩
      have h2 : F.Adj y z := e.map_rel_iff.mp ⟨fun h => hzy (e.injective h).symm, Or.inl (hxy.symm.trans hzx_eq.symm)⟩
      exact hdiff ⟨fun _ => h2, fun _ => h1⟩
    · have h1 : F.Adj x z ↔ G.Adj (e x).1 (e z).1 := by
        rw [← e.map_rel_iff]
        have hnez : e x ≠ e z := fun h => hzx (e.injective h).symm
        exact ⟨fun h => h.2.resolve_left (Ne.symm hzx_eq), fun h => ⟨hnez, Or.inr h⟩⟩
      have h2 : F.Adj y z ↔ G.Adj (e y).1 (e z).1 := by
        rw [← e.map_rel_iff]
        have hnez : e y ≠ e z := fun h => hzy (e.injective h).symm
        have hne1 : (e y).1 ≠ (e z).1 := fun h => hzx_eq (h.symm.trans hxy.symm)
        exact ⟨fun h => h.2.resolve_left hne1, fun h => ⟨hnez, Or.inr h⟩⟩
      dsimp only at hxy; exact hdiff (by rw [h1, h2, hxy])
  refine ⟨⟨⟨fun x => (e x).1, hinj⟩, ?_⟩⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => absurd h (F.loopless.irrefl _)⟩
  · have hne1 : (e x).1 ≠ (e y).1 := fun h => hxy (hinj h)
    have hnee : e x ≠ e y := fun h => hxy (e.injective h)
    show G.Adj (e x).1 (e y).1 ↔ F.Adj x y
    rw [← e.map_rel_iff]
    exact ⟨fun h => ⟨hnee, Or.inr h⟩, fun h => h.2.resolve_left hne1⟩

private lemma card_fin_filter_get {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (L : List α),
      (Finset.univ.filter fun c : Fin L.length => p (L[c.val]'c.isLt)).card =
      (L.filter fun x => decide (p x)).length
  | [] => by simp
  | x :: xs => by
    let s := Finset.univ.filter fun c : Fin xs.length => p (xs[c.val]'c.isLt)
    let t := s.map (Fin.succEmb xs.length)
    have h0_not : (0 : Fin (xs.length + 1)) ∉ t := by
      simp [t]
    have ht_card : t.card = s.card := Finset.card_map _
    have hih : s.card = (xs.filter fun y => decide (p y)).length := card_fin_filter_get p xs
    rw [List.filter_cons]
    by_cases hx : p x
    · have heq : (Finset.univ.filter fun c : Fin (xs.length + 1) => p ((x :: xs)[c.val]'c.isLt)).card =
          (insert 0 t).card := by
        congr 1; ext c; refine Fin.cases ?_ ?_ c
        · simp [hx]
        · intro j; simp [t, s]
      trans (insert 0 t).card
      · exact heq
      · rw [Finset.card_insert_of_notMem h0_not, ht_card, hih]; simp [hx]
    · have heq : (Finset.univ.filter fun c : Fin (xs.length + 1) => p ((x :: xs)[c.val]'c.isLt)).card =
          t.card := by
        congr 1; ext c; refine Fin.cases ?_ ?_ c
        · simp [hx, h0_not]
        · intro j; simp [t, s]
      trans t.card
      · exact heq
      · rw [ht_card, hih]; simp [hx]

private theorem quad_of_replication_kempe {V : Type} [Fintype V] (G : SimpleGraph V)
    (hkempe : ∀ (a : V → ℕ) (k : ℕ) (f g : (repGraph G a).Coloring (Fin k)),
      Relation.EqvGen KempeStep f g) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
  classical
  rw [quad_iff_eqvGen]
  intro m₁ m₂ hw
  set k := m₁.card
  have hcard2 : m₂.card = k := by
    have := congrArg (fun f => f none) hw; simp [weight_none] at this; exact this.symm
  let a : V → ℕ := fun v => weight m₁ (some v)
  let colToS {k' : ℕ} (h : (repGraph G a).Coloring (Fin k')) (c : Fin k') : StableSet G :=
    ⟨Finset.univ.filter fun v : V => ∃ i : Fin (a v), h ⟨v, i⟩ = c, by
      intro u hu v hv huv hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      obtain ⟨i, hi⟩ := hu.2; obtain ⟨j, hj⟩ := hv.2
      exact h.valid ⟨fun h0 => huv (congrArg Sigma.fst h0), Or.inr hadj⟩ (hi.trans hj.symm)⟩
  let colToMS {k' : ℕ} (h : (repGraph G a).Coloring (Fin k')) : Multiset (StableSet G) :=
    Finset.univ.val.map (colToS h)
  have hbuild : ∀ (m : Multiset (StableSet G)), m.card = k → (∀ v : V, weight m (some v) = a v) →
      ∃ h : (repGraph G a).Coloring (Fin k), colToMS h = m := by
    intro m hm hwm
    let L : List (StableSet G) := m.toList
    have hLlen : L.length = k := by simp [L, hm]
    let posSet : ∀ v : V, Finset (Fin k) := fun v => Finset.univ.filter fun c => v ∈ (L[c.val]'(by omega)).1
    have hposCard : ∀ v : V, (posSet v).card = a v := by
      intro v
      rw [← hwm v, weight_some, ← Multiset.coe_toList m]
      have h1 : (Finset.univ.filter fun c : Fin k => v ∈ (L[c.val]'(by omega)).1).card =
          (L.filter fun S => decide (v ∈ S.1)).length := by
        have hlen := card_fin_filter_get (fun S : StableSet G => v ∈ S.1) L
        rw [← hlen]
        exact Finset.card_bij (fun c _ => ⟨c.val, by omega⟩)
          (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj, Fin.ext rfl⟩)
      rw [Multiset.filter_coe, Multiset.coe_card]; simpa [L, decide_eq_true_eq] using h1
    let eqv : ∀ v : V, Fin (a v) ≃ ↥(posSet v) := fun v =>
      (Fintype.equivFinOfCardEq (by simp [hposCard v])).symm
    let fn : (Σ v : V, Fin (a v)) → Fin k := fun p => (eqv p.1 p.2).1
    have hval : ∀ {p q : Σ v : V, Fin (a v)}, (repGraph G a).Adj p q → fn p ≠ fn q := by
      intro p q ⟨hne, hor⟩ heq
      dsimp only [fn] at heq
      rcases hor with hv | hadj
      · obtain ⟨pv, pi⟩ := p; obtain ⟨qv, qi⟩ := q; dsimp only at hv; subst hv
        exact hne (by congr 1; exact (eqv pv).injective (Subtype.ext heq))
      · have hp : p.1 ∈ (L[(eqv p.1 p.2).1.val]'(by omega)).1 := (Finset.mem_filter.mp (eqv p.1 p.2).2).2
        have hq : q.1 ∈ (L[(eqv q.1 q.2).1.val]'(by omega)).1 := (Finset.mem_filter.mp (eqv q.1 q.2).2).2
        have hq' : q.1 ∈ (L[(eqv p.1 p.2).1.val]'(by omega)).1 := by
          convert hq using 3; exact congrArg Fin.val heq
        exact (L[(eqv p.1 p.2).1.val]'(by omega)).2 hp hq' (G.ne_of_adj hadj) hadj
    let col : (repGraph G a).Coloring (Fin k) := ⟨fn, hval⟩
    refine ⟨col, ?_⟩
    have hS_eq : ∀ c : Fin k, colToS col c = L[c.val]'(by omega) := by
      intro c; apply Subtype.ext; ext v
      simp only [colToS, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : v ∈ (L[(eqv v i).1.val]'(by omega)).1 := (Finset.mem_filter.mp (eqv v i).2).2
        have hci : (eqv v i).1 = c := hi
        convert hmem using 3; exact congrArg Fin.val hci.symm
      · intro hv
        have hc : c ∈ posSet v := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hv⟩
        exact ⟨(eqv v).symm ⟨c, hc⟩, by show (eqv v ((eqv v).symm ⟨c, hc⟩)).1 = c; simp⟩
    rw [← Multiset.coe_toList m]
    change (Finset.univ.val.map (colToS col)) = (L : Multiset (StableSet G))
    rw [Multiset.map_congr rfl fun c _ => hS_eq c]
    have hlist : (List.finRange k).map (fun c : Fin k => L[c.val]'(by omega)) = L :=
      List.ext_getElem (by simp [hLlen]) (fun i h1 h2 => by simp)
    calc (Finset.univ.val.map fun c : Fin k => L[c.val]'(by omega))
        = (List.finRange k : Multiset (Fin k)).map (fun c => L[c.val]'(by omega)) := by
          rw [Finset.val_univ_fin k]
      _ = L := by rw [Multiset.map_coe, hlist]
  have hstep_quad : ∀ {h₁ h₂ : (repGraph G a).Coloring (Fin k)}, KempeStep h₁ h₂ →
      Relation.EqvGen (QuadStep G) (colToMS h₁) (colToMS h₂) := by
    intro h₁ h₂ ⟨μ, η, u, hu, hμν, hh₂⟩
    let D : Set (Σ v : V, Fin (a v)) := {p | h₁ p = μ ∨ h₁ p = η}
    let K : Set (Σ v : V, Fin (a v)) := {p | ∃ hp : p ∈ D, ((repGraph G a).induce D).Reachable ⟨u, hu⟩ ⟨p, hp⟩}
    let r : Multiset (StableSet G) := ((Finset.univ.erase μ).erase η).val.map (colToS h₁)
    have hmem_other : ∀ c : Fin k, c ≠ μ → c ≠ η → colToS h₂ c = colToS h₁ c := by
      intro c hcμ hcη; apply Subtype.ext; ext v
      simp only [colToS, Finset.mem_filter, Finset.mem_univ, true_and]
      refine exists_congr fun i => ?_
      rw [hh₂ ⟨v, i⟩]
      by_cases hk : (⟨v, i⟩ : Σ w : V, Fin (a w)) ∈ K
      · have h12 : h₁ ⟨v, i⟩ = μ ∨ h₁ ⟨v, i⟩ = η := hk.1
        rw [if_pos hk]
        rcases h12 with h1 | h2
        · rw [if_pos h1]
          exact ⟨fun h => absurd h.symm hcη, fun h => absurd (h.symm.trans h1) hcμ⟩
        · rw [if_neg (show h₁ ⟨v, i⟩ ≠ μ from h2.symm ▸ hμν.symm)]
          exact ⟨fun h => absurd h.symm hcμ, fun h => absurd (h.symm.trans h2) hcη⟩
      · rw [if_neg hk]
    have hsplit : ∀ h : (repGraph G a).Coloring (Fin k),
        colToMS h = colToS h μ ::ₘ colToS h η ::ₘ ((Finset.univ.erase μ).erase η).val.map (colToS h) := by
      intro h
      have h1 : μ ∈ (Finset.univ : Finset (Fin k)).val := Finset.mem_univ μ
      have h2 : η ∈ ((Finset.univ : Finset (Fin k)).erase μ).val :=
        Finset.mem_erase.mpr ⟨hμν.symm, Finset.mem_univ η⟩
      change (Finset.univ.val.map (colToS h)) = _
      have hval : (Finset.univ : Finset (Fin k)).val =
          μ ::ₘ η ::ₘ ((Finset.univ.erase μ).erase η).val := by
        rw [← Multiset.cons_erase h1, ← Finset.erase_val, ← Multiset.cons_erase h2, ← Finset.erase_val]
      rw [hval]
      simp
    have hwpair : weight (colToS h₁ μ ::ₘ colToS h₁ η ::ₘ 0) =
        weight (colToS h₂ μ ::ₘ colToS h₂ η ::ₘ 0) := by
      ext z
      cases z with
      | none => simp [weight_none]
      | some v =>
        rw [weight_pair_some, weight_pair_some]
        have hcnt : ∀ h : (repGraph G a).Coloring (Fin k),
            (if v ∈ (colToS h μ).1 then 1 else 0) + (if v ∈ (colToS h η).1 then 1 else 0) =
              (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = μ ∨ h ⟨v, i⟩ = η).card := by
          intro h
          have hdisj : Disjoint (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = μ)
              (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = η) :=
            Finset.disjoint_filter.mpr fun i _ h1 h2 => hμν (h1.symm.trans h2)
          have hcard_le1 : ∀ c : Fin k, (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = c).card =
              if ∃ i : Fin (a v), h ⟨v, i⟩ = c then 1 else 0 := by
            intro c
            by_cases hex : ∃ i : Fin (a v), h ⟨v, i⟩ = c
            · have ⟨i₀, hi₀⟩ := hex
              rw [if_pos hex]
              have : (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = c) = {i₀} := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                refine ⟨fun hi => ?_, fun h0 => h0 ▸ hi₀⟩
                by_contra hne
                exact h.valid (show (repGraph G a).Adj ⟨v, i⟩ ⟨v, i₀⟩ from ⟨fun h0 => hne (eq_of_heq (Sigma.mk.inj h0).2), Or.inl rfl⟩) (hi.trans hi₀.symm)
              rw [this]; simp
            · simp only [hex, ↓reduceIte, Finset.card_eq_zero]
              rw [Finset.filter_eq_empty_iff]; push Not at hex; exact fun i _ => hex i
          have hunion : (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = μ ∨ h ⟨v, i⟩ = η) =
              (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = μ) ∪
              (Finset.univ.filter fun i : Fin (a v) => h ⟨v, i⟩ = η) := by
            ext i; simp
          rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_le1 μ, hcard_le1 η]
          simp [colToS]
        rw [hcnt h₁, hcnt h₂]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hh₂ ⟨v, i⟩]
        by_cases hk : (⟨v, i⟩ : Σ w : V, Fin (a w)) ∈ K
        · rw [if_pos hk]
          rcases hk.1 with h1 | h2
          · simp [h1]
          · simp [h2, hμν.symm]
        · rw [if_neg hk]
    rw [hsplit h₁, hsplit h₂]
    have hr_eq : ((Finset.univ.erase μ).erase η).val.map (colToS h₂) = r :=
      Multiset.map_congr rfl fun c hc => by
        have hc' : c ∈ (Finset.univ.erase μ).erase η := hc
        exact hmem_other c (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc')) (Finset.ne_of_mem_erase hc')
    rw [hr_eq]
    exact Relation.EqvGen.rel _ _ ⟨colToS h₁ μ, colToS h₁ η, colToS h₂ μ, colToS h₂ η, r, hwpair, rfl, rfl⟩
  obtain ⟨f, hf⟩ := hbuild m₁ rfl (fun _ => rfl)
  obtain ⟨g, hg⟩ := hbuild m₂ hcard2 (fun v => by rw [← hw])
  have heq : Relation.EqvGen KempeStep f g := hkempe a k f g
  have hrel : Relation.EqvGen (QuadStep G) (colToMS f) (colToMS g) := by
    clear hf hg
    induction heq with
    | rel _ _ hst => exact hstep_quad hst
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  rwa [hf, hg] at hrel

private lemma cycleGraph_adj_val_iff {k : ℕ} (hk : 2 ≤ k) (u v : Fin k) :
    (SimpleGraph.cycleGraph k).Adj u v ↔
      u.val = (v.val + 1) % k ∨ v.val = (u.val + 1) % k := by
  have : NeZero k := ⟨by omega⟩
  have h1 : ∀ a b : Fin k, (a - b).val = 1 ↔ a.val = (b.val + 1) % k := by
    intro a b
    have hval1 : (1 : Fin k).val = 1 := by change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have heq : a - b = 1 := Fin.ext (by rw [h, hval1])
      have ha : a = b + 1 := eq_add_of_sub_eq' heq
      rw [ha, Fin.val_add, hval1]
    · intro h
      have ha : a = b + 1 := Fin.ext (by rw [h, Fin.val_add, hval1])
      have heq : a - b = 1 := by rw [ha]; simp
      rw [heq, hval1]
  rw [SimpleGraph.cycleGraph_adj', h1 u v, h1 v u]

private lemma next_mod_val {k n : ℕ} (hn : n < k) :
    (n + 1) % k = if n + 1 = k then 0 else n + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_no_true_twins (k : ℕ) (hk : 5 ≤ k) :
    ∀ x y : Fin k, x ≠ y → (SimpleGraph.cycleGraph k).Adj x y →
      ∃ z : Fin k, z ≠ x ∧ z ≠ y ∧ ¬ ((SimpleGraph.cycleGraph k).Adj x z ↔ (SimpleGraph.cycleGraph k).Adj y z) := by
  intro x y _ hadj
  have hx := x.isLt; have hy := y.isLt
  have hdist := (cycleGraph_adj_val_iff (by omega) x y).mp hadj
  rcases hdist with hxy | hyx
  · let z : Fin k := ⟨(x.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    refine ⟨z, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp only [z] at this
      rw [next_mod_val hx] at this; split_ifs at this <;> omega
    · intro h; have := congrArg Fin.val h; dsimp only [z] at this
      rw [next_mod_val hx] at this; rw [next_mod_val hy] at hxy
      split_ifs at this hxy <;> omega
    · intro hiff
      have hxz : (SimpleGraph.cycleGraph k).Adj x z :=
        (cycleGraph_adj_val_iff (by omega) x z).mpr (Or.inr rfl)
      have hyz := (cycleGraph_adj_val_iff (by omega) y z).mp (hiff.mp hxz)
      dsimp only [z] at hyz
      rw [next_mod_val hx] at hyz
      rw [next_mod_val hy] at hxy
      rcases hyz with h1 | h2
      · split_ifs at h1 hxy <;>
          first
          | (rw [show (0 + 1) % k = 1 from Nat.mod_eq_of_lt (by omega)] at h1; omega)
          | (rw [next_mod_val (by omega : x.val + 1 < k)] at h1; split_ifs at h1 <;> omega)
      · rw [next_mod_val hy] at h2
        split_ifs at h2 hxy <;> omega
  · let z : Fin k := ⟨(y.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    refine ⟨z, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp only [z] at this
      rw [next_mod_val hy] at this; rw [next_mod_val hx] at hyx
      split_ifs at this hyx <;> omega
    · intro h; have := congrArg Fin.val h; dsimp only [z] at this
      rw [next_mod_val hy] at this; split_ifs at this <;> omega
    · intro hiff
      have hyz : (SimpleGraph.cycleGraph k).Adj y z :=
        (cycleGraph_adj_val_iff (by omega) y z).mpr (Or.inr rfl)
      have hxz := (cycleGraph_adj_val_iff (by omega) x z).mp (hiff.mpr hyz)
      dsimp only [z] at hxz
      rw [next_mod_val hy] at hxz
      rw [next_mod_val hx] at hyx
      rcases hxz with h1 | h2
      · split_ifs at h1 hyx <;>
          first
          | (rw [show (0 + 1) % k = 1 from Nat.mod_eq_of_lt (by omega)] at h1; omega)
          | (rw [next_mod_val (by omega : y.val + 1 < k)] at h1; split_ifs at h1 <;> omega)
      · rw [next_mod_val hx] at h2
        split_ifs at h2 hyx <;> omega

private lemma compl_cycleGraph_no_true_twins (k : ℕ) (hk : 5 ≤ k) :
    ∀ x y : Fin k, x ≠ y → (SimpleGraph.cycleGraph k)ᶜ.Adj x y →
      ∃ z : Fin k, z ≠ x ∧ z ≠ y ∧ ¬ ((SimpleGraph.cycleGraph k)ᶜ.Adj x z ↔ (SimpleGraph.cycleGraph k)ᶜ.Adj y z) := by
  intro x y hne hxy_c
  have hx := x.isLt; have hy := y.isLt
  let z : Fin k := ⟨(x.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let z2 : Fin k := ⟨(x.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hz_val : z.val = if x.val + 1 = k then 0 else x.val + 1 := next_mod_val hx
  have hz2_val : z2.val = if x.val = 0 then k - 1 else x.val - 1 := by
    dsimp only [z2]
    split_ifs with h0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    · rw [show x.val + k - 1 = (x.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hxz : (SimpleGraph.cycleGraph k).Adj x z :=
    (cycleGraph_adj_val_iff (by omega) x z).mpr (Or.inr rfl)
  have hxz2 : (SimpleGraph.cycleGraph k).Adj x z2 := by
    apply (cycleGraph_adj_val_iff (by omega) x z2).mpr
    left; rw [hz2_val]; split_ifs with h0
    · rw [h0, show k - 1 + 1 = k by omega, Nat.mod_self]
    · rw [show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
  by_cases hyz : (SimpleGraph.cycleGraph k).Adj y z
  · refine ⟨z2, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; rw [hz2_val] at this; split_ifs at this <;> omega
    · intro h
      rw [h.symm] at hyz
      have h1 := (cycleGraph_adj_val_iff (by omega) z2 z).mp hyz
      rw [hz_val, hz2_val] at h1
      rcases h1 with h1 | h1 <;> rw [next_mod_val (by omega)] at h1 <;> split_ifs at h1 <;> omega
    · intro hiff
      have hyz2 : (SimpleGraph.cycleGraph k).Adj y z2 := by
        by_contra hnot; exact (hiff.mpr ⟨by intro h; exact hxy_c.2 (h.symm ▸ hxz2), hnot⟩).2 hxz2
      have h1 := (cycleGraph_adj_val_iff (by omega) y z).mp hyz
      have h2 := (cycleGraph_adj_val_iff (by omega) y z2).mp hyz2
      have hneq : x.val ≠ y.val := fun h => hne (Fin.ext h)
      rw [hz_val] at h1; rw [hz2_val] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [next_mod_val (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
      · rw [next_mod_val (by omega)] at h1; rw [next_mod_val hy] at h2; split_ifs at h1 h2 <;> omega
      · rw [next_mod_val hy] at h1; rw [next_mod_val (by omega)] at h2; split_ifs at h1 h2 <;> omega
      · rw [next_mod_val hy] at h1 h2; split_ifs at h1 h2 <;> omega
  · refine ⟨z, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; rw [hz_val] at this; split_ifs at this <;> omega
    · intro h; exact hxy_c.2 (h.symm ▸ hxz)
    · intro hiff
      exact (hiff.mpr ⟨by intro h; exact hxy_c.2 (h.symm ▸ hxz), hyz⟩).2 hxz


private def prismGraph (L : Fin 3 → ℕ) : SimpleGraph (Σ p : Fin 3, Fin (L p + 1)) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
    (x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = 0) ∨ (x.2.val = L x.1 ∧ y.2.val = L y.1)))

private lemma prismGraph_adj (L : Fin 3 → ℕ) (x y : Σ p : Fin 3, Fin (L p + 1)) :
    (prismGraph L).Adj x y ↔
      (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
      (x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = 0) ∨ (x.2.val = L x.1 ∧ y.2.val = L y.1))) := by
  simp only [prismGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨hp, hv⟩ | ⟨hp, hv⟩
      · exact Or.inl ⟨hp, Or.inl hv⟩
      · exact Or.inr ⟨hp, hv⟩
    · rcases h with ⟨hp, hv⟩ | ⟨hp, hv⟩
      · exact Or.inl ⟨hp.symm, Or.inr hv⟩
      · exact Or.inr ⟨hp.symm, hv.elim (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩)⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl; rcases h with ⟨_, h1 | h1⟩ | ⟨hp, _⟩ <;> omega
    · rcases h with ⟨hp, h1 | h1⟩ | ⟨hp, hv⟩
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · exact Or.inr (Or.inl ⟨hp.symm, h1⟩)
      · exact Or.inl (Or.inr ⟨hp, hv⟩)

private lemma prismGraph_no_true_twins (L : Fin 3 → ℕ) (hL : ∀ p, 1 ≤ L p) :
    ∀ x y : Σ p : Fin 3, Fin (L p + 1), x ≠ y → (prismGraph L).Adj x y →
      ∃ z : Σ p : Fin 3, Fin (L p + 1), z ≠ x ∧ z ≠ y ∧
        ¬ ((prismGraph L).Adj x z ↔ (prismGraph L).Adj y z) := by
  intro x y _ hadj
  rcases (prismGraph_adj L x y).mp hadj with ⟨hp, hstep⟩ | ⟨hp, hend⟩
  · let q : Fin 3 := ⟨(x.1.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hq : q ≠ x.1 := by
      intro h; have := congrArg Fin.val h; dsimp only [q] at this; have := x.1.isLt; omega
    by_cases hx0 : x.2.val = 0
    · let z : Σ p : Fin 3, Fin (L p + 1) := ⟨q, ⟨0, Nat.zero_lt_succ _⟩⟩
      refine ⟨z, fun h => hq (congrArg Sigma.fst h), fun h => hq ((congrArg Sigma.fst h).trans hp.symm), ?_⟩
      intro hiff
      have hxz : (prismGraph L).Adj x z := (prismGraph_adj L x z).mpr (Or.inr ⟨hq.symm, Or.inl ⟨hx0, rfl⟩⟩)
      rcases (prismGraph_adj L y z).mp (hiff.mp hxz) with ⟨he, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact hq (he.symm.trans hp.symm)
      · omega
      · have := hL q; dsimp only [z] at h2; omega
    · by_cases hy0 : y.2.val = 0
      · let z : Σ p : Fin 3, Fin (L p + 1) := ⟨q, ⟨0, Nat.zero_lt_succ _⟩⟩
        refine ⟨z, fun h => hq (congrArg Sigma.fst h), fun h => hq ((congrArg Sigma.fst h).trans hp.symm), ?_⟩
        intro hiff
        have hyz : (prismGraph L).Adj y z :=
          (prismGraph_adj L y z).mpr (Or.inr ⟨fun he => hq (he.symm.trans hp.symm), Or.inl ⟨hy0, rfl⟩⟩)
        rcases (prismGraph_adj L x z).mp (hiff.mpr hyz) with ⟨he, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact hq he.symm
        · omega
        · have := hL q; dsimp only [z] at h2; omega
      · rcases hstep with hlt | hgt
        · let z : Σ p : Fin 3, Fin (L p + 1) := ⟨x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩⟩
          refine ⟨z,
            fun h => by have hv : z.2.val = x.2.val := congrArg (fun t => t.2.val) h; dsimp only [z] at hv; omega,
            fun h => by have hv : z.2.val = y.2.val := congrArg (fun t => t.2.val) h; dsimp only [z] at hv; omega,
            fun hiff => by
              have hxz : (prismGraph L).Adj x z := (prismGraph_adj L x z).mpr (Or.inl ⟨rfl, Or.inr (by dsimp only [z]; omega)⟩)
              rcases (prismGraph_adj L y z).mp (hiff.mp hxz) with ⟨_, h1 | h1⟩ | ⟨hne, _⟩
              · dsimp only [z] at h1; omega
              · dsimp only [z] at h1; omega
              · exact hne hp.symm⟩
        · let z : Σ p : Fin 3, Fin (L p + 1) := ⟨x.1, ⟨y.2.val - 1, by have := y.2.isLt; omega⟩⟩
          refine ⟨z,
            fun h => by have hv : z.2.val = x.2.val := congrArg (fun t => t.2.val) h; dsimp only [z] at hv; omega,
            fun h => by have hv : z.2.val = y.2.val := congrArg (fun t => t.2.val) h; dsimp only [z] at hv; omega,
            fun hiff => by
              have hyz : (prismGraph L).Adj y z := (prismGraph_adj L y z).mpr (Or.inl ⟨hp.symm, Or.inr (by dsimp only [z]; omega)⟩)
              rcases (prismGraph_adj L x z).mp (hiff.mpr hyz) with ⟨_, h1 | h1⟩ | ⟨hne, _⟩
              · dsimp only [z] at h1; omega
              · dsimp only [z] at h1; omega
              · exact hne rfl⟩
  · rcases hend with ⟨hx0, hy0⟩ | ⟨hxL, hyL⟩
    · let z : Σ p : Fin 3, Fin (L p + 1) := ⟨x.1, ⟨1, by have := hL x.1; omega⟩⟩
      refine ⟨z,
        fun h => by have hv : z.2.val = x.2.val := congrArg (fun t => t.2.val) h; dsimp only [z] at hv; omega,
        fun h => hp (show z.fst = y.fst from congrArg Sigma.fst h),
        fun hiff => by
          have hxz : (prismGraph L).Adj x z := (prismGraph_adj L x z).mpr (Or.inl ⟨rfl, Or.inl (by dsimp only [z]; omega)⟩)
          rcases (prismGraph_adj L y z).mp (hiff.mp hxz) with ⟨he, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · exact hp he.symm
          · dsimp only [z] at h2; omega
          · have := hL y.1; omega⟩
    · let z : Σ p : Fin 3, Fin (L p + 1) := ⟨x.1, ⟨L x.1 - 1, by have := hL x.1; omega⟩⟩
      refine ⟨z,
        fun h => by have hv : z.2.val = x.2.val := congrArg (fun t => t.2.val) h; have := hL x.1; dsimp only [z] at hv; omega,
        fun h => hp (show z.fst = y.fst from congrArg Sigma.fst h),
        fun hiff => by
          have hxz : (prismGraph L).Adj x z := (prismGraph_adj L x z).mpr (Or.inl ⟨rfl, Or.inr (by have := hL x.1; dsimp only [z]; omega)⟩)
          rcases (prismGraph_adj L y z).mp (hiff.mp hxz) with ⟨he, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact hp he.symm
          · have := hL y.1; omega
          · have := hL x.1; dsimp only [z] at h2; omega⟩

private lemma prismGraph_same_parity {V : Type} [Fintype V] {G : SimpleGraph V}
    (hno : ¬ HasOddHole G) {L : Fin 3 → ℕ} (hL : ∀ p, 1 ≤ L p)
    (e : prismGraph L ↪g G) (p q : Fin 3) (hpq : p ≠ q) : Even (L p + L q) := by
  by_contra hne
  have hodd : Odd (L p + L q) := Nat.not_even_iff_odd.mp hne
  have hA : 1 ≤ L p := hL p
  have hB : 1 ≤ L q := hL q
  have h3 : 3 ≤ L p + L q := by rw [Nat.odd_iff] at hodd; omega
  let k := L p + L q + 2
  let f : Fin k → Σ r : Fin 3, Fin (L r + 1) := fun i =>
    if hi : i.val ≤ L p then ⟨p, ⟨i.val, by omega⟩⟩
    else ⟨q, ⟨L p + L q + 1 - i.val, by omega⟩⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext (congrArg (fun t => t.2.val) hij)
    · exact absurd (congrArg Sigma.fst hij) hpq
    · exact absurd (congrArg Sigma.fst hij) hpq.symm
    · have hv : L p + L q + 1 - i.val = L p + L q + 1 - j.val := congrArg (fun t => t.2.val) hij
      exact Fin.ext (by omega)
  have hdir : ∀ u v : Fin k, u.val < v.val →
      ((prismGraph L).Adj (f u) (f v) ↔ (SimpleGraph.cycleGraph k).Adj u v) := by
    intro u v huv
    rw [prismGraph_adj, cycleGraph_adj_val_iff (by omega), next_mod_val u.isLt, next_mod_val v.isLt]
    dsimp only [f]
    by_cases hu : u.val ≤ L p <;> by_cases hv : v.val ≤ L p
    · rw [dif_pos hu, dif_pos hv]; dsimp only
      simp only [ne_eq, not_true_eq_false, false_and, or_false, true_and]
      split_ifs <;> omega
    · rw [dif_pos hu, dif_neg hv]; dsimp only
      simp only [hpq, ne_eq, not_false_eq_true, true_and, false_and, false_or]
      split_ifs <;> omega
    · omega
    · rw [dif_neg hu, dif_neg hv]; dsimp only
      simp only [ne_eq, not_true_eq_false, false_and, or_false, true_and]
      split_ifs <;> omega
  have hf_adj : ∀ {u v : Fin k}, (prismGraph L).Adj (f u) (f v) ↔ (SimpleGraph.cycleGraph k).Adj u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      exact ⟨fun h => absurd h ((prismGraph L).loopless.irrefl _),
             fun h => absurd h ((SimpleGraph.cycleGraph k).loopless.irrefl _)⟩
    · rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
      · exact hdir u v h
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.cycleGraph k)]
        exact hdir v u h
  exact hno ⟨k, by omega, by rw [Nat.odd_iff] at hodd ⊢; omega, ⟨e.comp ⟨⟨f, hf_inj⟩, hf_adj⟩⟩⟩

private lemma oddStretcher_of_odd_prism {V : Type} [Fintype V] {G : SimpleGraph V}
    (hno : ¬ HasOddHole G) (hns : ¬ HasOddStretcher G)
    (L : Fin 3 → ℕ) (hL : ∀ p, 1 ≤ L p) (e : prismGraph L ↪g G) :
    ∀ p : Fin 3, 2 ≤ L p ∧ Even (L p) := by
  have h01 : Even (L 0 + L 1) := prismGraph_same_parity hno hL e 0 1 (by decide)
  have h02 : Even (L 0 + L 2) := prismGraph_same_parity hno hL e 0 2 (by decide)
  have hE0 : Even (L 0) := by
    by_contra h0
    have ho0 : Odd (L 0) := Nat.not_even_iff_odd.mp h0
    have ho1 : Odd (L 1) := by rw [Nat.even_iff] at h01; rw [Nat.odd_iff] at ho0 ⊢; omega
    have ho2 : Odd (L 2) := by rw [Nat.even_iff] at h02; rw [Nat.odd_iff] at ho0 ⊢; omega
    let s := (L 0 + 1) / 2
    let t := (L 1 + 1) / 2
    let u := (L 2 + 1) / 2
    have hL0 := hL 0; have hL1 := hL 1; have hL2 := hL 2
    have hs : 2 * s = L 0 + 1 := by rw [Nat.odd_iff] at ho0; omega
    have ht : 2 * t = L 1 + 1 := by rw [Nat.odd_iff] at ho1; omega
    have hu : 2 * u = L 2 + 1 := by rw [Nat.odd_iff] at ho2; omega
    have hlen : ∀ p : Fin 3, stretcherLen s t u p = L p + 1 := by
      intro p; fin_cases p
      · simpa [stretcherLen] using hs
      · simpa [stretcherLen] using ht
      · simpa [stretcherLen] using hu
    let gf : (Σ p : Fin 3, Fin (stretcherLen s t u p)) → (Σ p : Fin 3, Fin (L p + 1)) :=
      fun x => ⟨x.1, ⟨x.2.val, by rw [← hlen x.1]; exact x.2.isLt⟩⟩
    have hg_inj : Function.Injective gf := by
      rintro ⟨p1, ⟨a1, h1⟩⟩ ⟨p2, ⟨a2, h2⟩⟩ heq
      have hp : p1 = p2 := congrArg Sigma.fst heq
      subst hp
      have ha : a1 = a2 := congrArg (fun z => z.2.val) heq
      subst ha; rfl
    have hg_adj : ∀ {x y : Σ p : Fin 3, Fin (stretcherLen s t u p)},
        (prismGraph L).Adj (gf x) (gf y) ↔ (oddStretcher s t u).Adj x y := by
      intro x y
      rw [prismGraph_adj, oddStretcher, SimpleGraph.fromRel_adj]
      have hxlen := hlen x.1
      have hylen := hlen y.1
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rintro rfl; rcases h with ⟨_, h1 | h1⟩ | ⟨hp, _⟩ <;> omega
        · rcases h with ⟨hp, h1 | h1⟩ | ⟨hp, hv⟩
          · exact Or.inl (Or.inl ⟨hp, h1⟩)
          · exact Or.inr (Or.inl ⟨hp.symm, h1⟩)
          · rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Or.inr (Or.inl ⟨hp, h1, h2⟩))
            · exact Or.inl (Or.inr (Or.inr ⟨hp, by dsimp only [gf] at h1 ⊢; omega, by dsimp only [gf] at h2 ⊢; omega⟩))
      · rintro ⟨_, h | h⟩
        · rcases h with ⟨hp, h1⟩ | ⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩
          · exact Or.inl ⟨hp, Or.inl h1⟩
          · exact Or.inr ⟨hp, Or.inl ⟨h1, h2⟩⟩
          · exact Or.inr ⟨hp, Or.inr ⟨by dsimp only [gf]; omega, by dsimp only [gf]; omega⟩⟩
        · rcases h with ⟨hp, h1⟩ | ⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩
          · exact Or.inl ⟨hp.symm, Or.inr h1⟩
          · exact Or.inr ⟨hp.symm, Or.inl ⟨h2, h1⟩⟩
          · exact Or.inr ⟨hp.symm, Or.inr ⟨by dsimp only [gf]; omega, by dsimp only [gf]; omega⟩⟩
    exact hns ⟨s, t, u, by dsimp only [s]; omega, by dsimp only [t]; omega, by dsimp only [u]; omega, ⟨e.comp ⟨⟨gf, hg_inj⟩, hg_adj⟩⟩⟩
  have hE1 : Even (L 1) := by rw [Nat.even_iff] at h01 hE0 ⊢; omega
  have hE2 : Even (L 2) := by rw [Nat.even_iff] at h02 hE0 ⊢; omega
  intro p; fin_cases p
  · change 2 ≤ L 0 ∧ Even (L 0); exact ⟨by have := hL 0; rw [Nat.even_iff] at hE0; omega, hE0⟩
  · change 2 ≤ L 1 ∧ Even (L 1); exact ⟨by have := hL 1; rw [Nat.even_iff] at hE1; omega, hE1⟩
  · change 2 ≤ L 2 ∧ Even (L 2); exact ⟨by have := hL 2; rw [Nat.even_iff] at hE2; omega, hE2⟩

private lemma contractGraph_eq_fromRel {W : Type} (H : SimpleGraph W) (x y : W) :
    contractGraph H x y =
      SimpleGraph.fromRel (fun a b : {z : W // z ≠ y} =>
        (a.1 = x ∧ b.1 ≠ x ∧ (H.Adj x b.1 ∨ H.Adj y b.1)) ∨
        (a.1 ≠ x ∧ b.1 ≠ x ∧ H.Adj a.1 b.1)) := by
  ext a b
  simp only [contractGraph, SimpleGraph.fromRel_adj]
  by_cases hne : a = b
  · simp [hne]
  · simp only [hne, ne_eq, not_false_eq_true, true_and]
    by_cases ha : a.1 = x <;> by_cases hb : b.1 = x
    · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte, false_and, true_and, false_or, not_false_eq_true, not_true_eq_false, SimpleGraph.adj_comm (G := H) (u := a.1)]
      tauto
    · simp only [ha, hb, ↓reduceIte, false_and, true_and, false_or, not_false_eq_true]
      exact ⟨Or.inl, fun h => h.elim id SimpleGraph.Adj.symm⟩

end KempeBridge


/-- Corollary 1.3 of Maffray-Trotignon (2006, arXiv:1309.0438): every finite graph with no odd hole,
no antihole, and no prism is even-contractile (impredicative induction principle). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ HasOddHole G →
    ¬ HasAntihole G →
    ¬ (∃ L : Fin 3 → ℕ, (∀ p, 1 ≤ L p) ∧
      Nonempty ((SimpleGraph.fromRel fun x y : Σ p : Fin 3, Fin (L p + 1) =>
        (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
        (x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = 0) ∨ (x.2.val = L x.1 ∧ y.2.val = L y.1)))) ↪g G)) →
    ∀ P : (∀ {W : Type}, SimpleGraph W → Prop),
      (∀ {W : Type} (H : SimpleGraph W), (∀ u v : W, u ≠ v → H.Adj u v) → P H) →
      (∀ {W : Type} (H : SimpleGraph W) (x y : W),
        x ≠ y → ¬ H.Adj x y →
        (∀ (N : ℕ) (q : Fin (N + 1) → W), Function.Injective q →
          (∀ i j, H.Adj (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
          q ⟨0, Nat.zero_lt_succ N⟩ = x → q ⟨N, Nat.lt_succ_self N⟩ = y → Even N) →
        P (SimpleGraph.fromRel fun a b : {z : W // z ≠ y} =>
          (a.1 = x ∧ b.1 ≠ x ∧ (H.Adj x b.1 ∨ H.Adj y b.1)) ∨
          (a.1 ≠ x ∧ b.1 ≠ x ∧ H.Adj a.1 b.1)) → P H) →
      P G

/-- Residual even-hole atoms containing an induced even prism (all three paths of even edge length >= 2). -/
def H2 : Prop :=
∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    G.cliqueNum = 3 →
    (∀ v : V, ∃ w : V, w ≠ v ∧ ¬ G.Adj v w) →
    (∀ v : V, ¬ G.IsClique (G.neighborSet v)) →
    (∀ C : Set V, G.IsClique C → ∀ A B : Set V, A.Nonempty → B.Nonempty →
      A ∩ B = ∅ → A ∪ B = Cᶜ → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
    (∀ u v : V, u ≠ v → G.Adj u v →
      ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)) →
    ¬ (∀ (k : ℕ) (hk : 5 ≤ k), Odd k → ∀ f : Fin k → V, Function.Injective f →
      (∀ i : Fin k, G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
      ∃ a₁ b₁ a₂ b₂ : Fin k,
        a₁ < b₁ ∧ a₁.val + 1 ≠ b₁.val ∧ ¬ (a₁.val = 0 ∧ b₁.val + 1 = k) ∧ G.Adj (f a₁) (f b₁) ∧
        a₂ < b₂ ∧ a₂.val + 1 ≠ b₂.val ∧ ¬ (a₂.val = 0 ∧ b₂.val + 1 = k) ∧ G.Adj (f a₂) (f b₂) ∧
        (a₁, b₁) ≠ (a₂, b₂)) →
    ¬ (∃ e : V ≃ Fin (Fintype.card V), ∀ a b c d : V,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d →
      ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b d → ¬ (e a < e b ∧ e d < e c)) →
    (∃ k : ℕ, 6 ≤ k ∧ Even k ∧ Nonempty (SimpleGraph.cycleGraph k ↪g G)) →
    ¬ (∃ a b c d x : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ x ∧ b ≠ c ∧ b ≠ d ∧ b ≠ x ∧ c ≠ d ∧ c ≠ x ∧ d ≠ x ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj c x ∧ G.Adj d x ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d) →
    (∃ L : Fin 3 → ℕ, (∀ p, 2 ≤ L p ∧ Even (L p)) ∧
      Nonempty ((SimpleGraph.fromRel fun x y : Σ p : Fin 3, Fin (L p + 1) =>
        (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
        (x.1 ≠ y.1 ∧ ((x.2.val = 0 ∧ y.2.val = 0) ∨ (x.2.val = L x.1 ∧ y.2.val = L y.1)))) ↪g G)) →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

theorem main : H1 → H2 → OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hnbip hperf hfree h5 hω huniv hnosimp hcut htwin hnotmey hpo hev hdart
  by_cases hp : ∃ L : Fin 3 → ℕ, (∀ p, 1 ≤ L p) ∧ Nonempty (prismGraph L ↪g G)
  · obtain ⟨L, hL, ⟨e⟩⟩ := hp
    exact h2 V G hnbip hperf hfree h5 hω huniv hnosimp hcut htwin hnotmey hpo hev hdart
      ⟨L, oddStretcher_of_odd_prism hfree.1 hfree.2.2 L hL e, ⟨e⟩⟩
  · refine quad_of_replication_kempe G fun a k f g => ?_
    have hEC : IsEvenContractile (repGraph G a) :=
      h1 (Σ v : V, Fin (a v)) (repGraph G a)
        (fun ⟨m, hm, ho, hemb⟩ => hfree.1 ⟨m, hm, ho, repGraph_forbid_twinFree (cycleGraph_no_true_twins m hm) hemb⟩)
        (fun ⟨m, hm, hemb⟩ => hfree.2.1 ⟨m, hm, repGraph_forbid_twinFree (compl_cycleGraph_no_true_twins m hm) hemb⟩)
        (fun ⟨L, hL, hemb⟩ => hp ⟨L, hL, repGraph_forbid_twinFree (prismGraph_no_true_twins L hL) hemb⟩)
        (fun {W} H => IsEvenContractile H)
        (fun {W} H hc => IsEvenContractile.clique H hc)
        (fun {W} H x y hxy hna heven hrest =>
          IsEvenContractile.step H x y ⟨hxy, hna, fun N q hq h0 hN => heven N q hq.1 hq.2 h0 hN⟩ (by rw [contractGraph_eq_fromRel]; exact hrest))
    exact ec_kempe_equiv hEC f g

end OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H2_R1_H2_R1
