import OMAReductions.R_arxiv_1911_12345_R1_H2_R1_H2_R1

-- Credit: @Deathtr0yer

/-!
# Reduction of `arxiv-1911.12345.R1.H2.R1.H2.R1.H3`

We unconditionally eliminate **all perfectly orderable graphs** from `4 ≤ G.cliqueNum`
(Theorem `thm:perfectorder` of Ohsugi-Shibata-Tsuchiya, arXiv:1911.12345, Bull. LMS 2023)
via a Grobner-free, polytope-free Chvatal greedy `QuadStep` proof (`perforder_toric_quad`).
Combined with the clique-cutset elimination in `R1`, this eliminates all `P_5`-free weakly
chordal graphs, all bull-free atoms, all complements of chordal bipartite graphs, and all
generalized split graphs without antiholes (asymptotically almost all perfect graphs).

We then partition the remaining non-Meyniel, non-perfectly-orderable atoms into three
literature-aligned classes (see Ohsugi-Tsuchiya, arXiv:2303.12824, Theorem `thm:app`):
* `H1`: weakly chordal atoms (no even holes; proved via even-pair contractibility and
  Kempe equivalence in arXiv:2303.12824, Theorem `thm:app(c)`).
* `H2`: atoms with an even hole that are dart-free (proved in arXiv:2303.12824,
  Theorem `thm:app(a)` via Linhares Sales-Maffray 2004).
* `H3`: residual atoms with an even hole and an induced dart.
-/

namespace OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H3_R1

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

/-! ### Part 4: Perfectly orderable graphs (Chvatal greedy + direct `QuadStep`) -/

section PerfOrder

private def IsPerfectOrder {V : Type} {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) : Prop :=
  ∀ a b c d : V,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d →
    ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b d →
    ¬ (e a < e b ∧ e d < e c)

open scoped Classical in
private noncomputable def gsetAux {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) (U : Set V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 =>
    let prev := gsetAux G e U k
    if h : k < n then
      let v := e.symm ⟨k, h⟩
      if v ∈ U ∧ ∀ u ∈ prev, ¬ G.Adj u v then insert v prev else prev
    else prev

private lemma gsetAux_isIndep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) (U : Set V) :
    ∀ k : ℕ, G.IsIndepSet (gsetAux G e U k : Set V) := by
  classical
  intro k
  induction k with
  | zero => simp [gsetAux]
  | succ k ih =>
    dsimp only [gsetAux]
    split_ifs with hk hcond
    · intro a ha b hb hab hadj
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact hcond.2 b hb hadj.symm
      · exact hcond.2 a ha hadj
      · exact ih ha hb hab hadj
    · exact ih
    · exact ih

private lemma gsetAux_subset {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) (U : Set V) :
    ∀ k : ℕ, ∀ v ∈ gsetAux G e U k, v ∈ U ∧ (e v).val < k := by
  classical
  intro k
  induction k with
  | zero => simp [gsetAux]
  | succ k ih =>
    intro v hv
    dsimp only [gsetAux] at hv
    split_ifs at hv with hk hcond
    · rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · refine ⟨hcond.1, ?_⟩
        simp only [Equiv.apply_symm_apply]; omega
      · obtain ⟨hU, hlt⟩ := ih v hv
        exact ⟨hU, by omega⟩
    · obtain ⟨hU, hlt⟩ := ih v hv
      exact ⟨hU, by omega⟩
    · obtain ⟨hU, hlt⟩ := ih v hv
      exact ⟨hU, by omega⟩

private lemma gsetAux_mono {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) (U : Set V) {k m : ℕ} (hkm : k ≤ m) :
    gsetAux G e U k ⊆ gsetAux G e U m := by
  classical
  induction m with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ m ih =>
    by_cases hke : k = m + 1
    · rw [hke]
    · have hsub := ih (by omega)
      dsimp only [gsetAux]
      split_ifs
      · exact hsub.trans (Finset.subset_insert _ _)
      · exact hsub
      · exact hsub

private lemma mem_gsetAux_iff_step {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) (U : Set V) {k : ℕ} (hk : k < n) :
    e.symm ⟨k, hk⟩ ∈ gsetAux G e U (k + 1) ↔
      e.symm ⟨k, hk⟩ ∈ U ∧ ∀ u ∈ gsetAux G e U k, ¬ G.Adj u (e.symm ⟨k, hk⟩) := by
  classical
  dsimp only [gsetAux]
  simp only [hk, ↓reduceDIte]
  split_ifs with hcond
  · exact ⟨fun _ => hcond, fun _ => Finset.mem_insert_self _ _⟩
  · constructor
    · intro hmem
      have := (gsetAux_subset G e U k _ hmem).2
      simp only [Equiv.apply_symm_apply] at this; omega
    · intro hc; exact absurd hc hcond

private lemma mem_gsetAux_iff {V : Type} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) (U : Set V) {k m : ℕ} (hk : k < n) (hkm : k < m) :
    e.symm ⟨k, hk⟩ ∈ gsetAux G e U m ↔
      e.symm ⟨k, hk⟩ ∈ U ∧ ∀ u ∈ gsetAux G e U k, ¬ G.Adj u (e.symm ⟨k, hk⟩) := by
  classical
  rw [← mem_gsetAux_iff_step G e U hk]
  constructor
  · intro hmem
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hke : k = m
      · subst m; exact hmem
      · dsimp only [gsetAux] at hmem
        split_ifs at hmem with hm hcond
        · rw [Finset.mem_insert] at hmem
          rcases hmem with heq | hmem
          · have := congrArg (fun x => (e x).val) heq
            simp only [Equiv.apply_symm_apply] at this; omega
          · exact ih (by omega) hmem
        · exact ih (by omega) hmem
        · exact ih (by omega) hmem
  · intro hmem
    exact gsetAux_mono G e U (by omega) hmem

private lemma gset_hits_edges {V : Type} [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} {e : V ≃ Fin n} (hpo : IsPerfectOrder G e)
    (S₁ S₂ : StableSet G) :
    let U : Set V := (S₁.1 : Set V) ∪ (S₂.1 : Set V)
    let S := gsetAux G e U n
    ∀ b c : V, b ∈ U → c ∈ U → G.Adj b c → b ∈ S ∨ c ∈ S := by
  classical
  intro U S b c hb hc hbc
  by_contra hnone
  push Not at hnone
  obtain ⟨hbn, hcn⟩ := hnone
  have htri : ∀ x y z : V, x ∈ U → y ∈ U → z ∈ U →
      G.Adj x y → G.Adj y z → G.Adj x z → False := by
    intro x y z hx hy hz hxy hyz hxz
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact S₁.2 hx hy (G.ne_of_adj hxy) hxy
    · exact S₁.2 hx hy (G.ne_of_adj hxy) hxy
    · exact S₁.2 hx hz (G.ne_of_adj hxz) hxz
    · exact S₂.2 hy hz (G.ne_of_adj hyz) hyz
    · exact S₁.2 hy hz (G.ne_of_adj hyz) hyz
    · exact S₂.2 hx hz (G.ne_of_adj hxz) hxz
    · exact S₂.2 hx hy (G.ne_of_adj hxy) hxy
    · exact S₂.2 hx hy (G.ne_of_adj hxy) hxy
  have hstep : ∀ x y : V, x ∈ U → y ∈ U → G.Adj x y → x ∉ S → y ∉ S → e x < e y → False := by
    intro x y hx hy hxy hxn hyn hlt
    have hx_ex : ∃ a ∈ gsetAux G e U (e x).val, G.Adj a x := by
      have hm := mem_gsetAux_iff G e U (e x).isLt (e x).isLt
      simp only [Fin.eta, Equiv.symm_apply_apply] at hm
      by_contra hno; push Not at hno
      exact hxn (hm.mpr ⟨hx, hno⟩)
    have hy_ex : ∃ d ∈ gsetAux G e U (e y).val, G.Adj d y := by
      have hm := mem_gsetAux_iff G e U (e y).isLt (e y).isLt
      simp only [Fin.eta, Equiv.symm_apply_apply] at hm
      by_contra hno; push Not at hno
      exact hyn (hm.mpr ⟨hy, hno⟩)
    obtain ⟨a, ha_mem, hax⟩ := hx_ex
    obtain ⟨d, hd_mem, hdy⟩ := hy_ex
    have ⟨haU, ha_lt⟩ := gsetAux_subset G e U (e x).val a ha_mem
    have ⟨hdU, hd_lt⟩ := gsetAux_subset G e U (e y).val d hd_mem
    have haS : a ∈ S := gsetAux_mono G e U (le_of_lt (e x).isLt) ha_mem
    have hdS : d ∈ S := gsetAux_mono G e U (le_of_lt (e y).isLt) hd_mem
    have hna_y : ¬ G.Adj a y := fun hay => htri a x y haU hx hy hax hxy hay
    have hnd_x : ¬ G.Adj d x := fun hdx => htri d x y hdU hx hy hdx hxy hdy
    have hna_d : ¬ G.Adj a d := fun had => gsetAux_isIndep G e U n haS hdS (G.ne_of_adj had) had
    have had_ne : a ≠ d := fun h => by subst h; exact hna_y hdy
    have hbd_ne : x ≠ d := fun h => by subst h; exact hna_d hax
    have hlt_ax : e a < e x := ha_lt
    have hlt_dy : e d < e y := hd_lt
    have hac_ne : a ≠ y := fun h => by subst h; exact lt_asymm hlt_ax hlt
    exact hpo a x y d
      (G.ne_of_adj hax) hac_ne had_ne (G.ne_of_adj hxy) hbd_ne (G.ne_of_adj hdy).symm
      hax hxy hdy.symm hna_y hna_d (fun h => hnd_x h.symm) ⟨hlt_ax, hlt_dy⟩
  rcases lt_or_gt_of_ne (fun h => G.ne_of_adj hbc (e.injective h)) with hlt | hgt
  · exact hstep b c hb hc hbc hbn hcn hlt
  · exact hstep c b hc hb hbc.symm hcn hbn hgt

private lemma perforder_pair_step {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} {e : V ≃ Fin n} (hpo : IsPerfectOrder G e)
    (S₁ S₂ : StableSet G) :
    let U : Set V := (S₁.1 : Set V) ∪ (S₂.1 : Set V)
    let S : StableSet G := ⟨gsetAux G e U n, gsetAux_isIndep G e U n⟩
    ∃ T : StableSet G, weight (S₁ ::ₘ S₂ ::ₘ 0) = weight (S ::ₘ T ::ₘ 0) := by
  classical
  intro U S
  have hisol : ∀ v : V, v ∈ S₁.1 → v ∈ S₂.1 → v ∈ S.1 := by
    intro v hv1 hv2
    have hm := mem_gsetAux_iff G e U (e v).isLt (e v).isLt
    simp only [Fin.eta, Equiv.symm_apply_apply] at hm
    refine hm.mpr ⟨Or.inl hv1, fun u hu hadj => ?_⟩
    rcases (gsetAux_subset G e U (e v).val u hu).1 with hu1 | hu2
    · exact S₁.2 hu1 hv1 (G.ne_of_adj hadj) hadj
    · exact S₂.2 hu2 hv2 (G.ne_of_adj hadj) hadj
  let T : StableSet G :=
    ⟨Finset.univ.filter fun v => (v ∈ S₁.1 ∧ v ∈ S₂.1) ∨ ((v ∈ S₁.1 ∨ v ∈ S₂.1) ∧ v ∉ S.1), by
      intro b hb c hc hbc hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hb hc
      have hb_not : b ∉ S.1 := by
        rcases hb.2 with ⟨hb1, hb2⟩ | ⟨_, hbn⟩
        · exfalso
          have hcU : c ∈ U := by
            rcases hc.2 with ⟨h1, _⟩ | ⟨h12, _⟩
            · exact Or.inl h1
            · exact h12
          rcases hcU with hc1 | hc2
          · exact S₁.2 hb1 hc1 hbc hadj
          · exact S₂.2 hb2 hc2 hbc hadj
        · exact hbn
      have hc_not : c ∉ S.1 := by
        rcases hc.2 with ⟨hc1, hc2⟩ | ⟨_, hcn⟩
        · exfalso
          have hbU : b ∈ U := by
            rcases hb.2 with ⟨h1, _⟩ | ⟨h12, _⟩
            · exact Or.inl h1
            · exact h12
          rcases hbU with hb1 | hb2
          · exact S₁.2 hb1 hc1 hbc hadj
          · exact S₂.2 hb2 hc2 hbc hadj
        · exact hcn
      have hbU : b ∈ U := by
        rcases hb.2 with ⟨h1, _⟩ | ⟨h12, _⟩
        · exact Or.inl h1
        · exact h12
      have hcU : c ∈ U := by
        rcases hc.2 with ⟨h1, _⟩ | ⟨h12, _⟩
        · exact Or.inl h1
        · exact h12
      rcases gset_hits_edges hpo S₁ S₂ b c hbU hcU hadj with h | h
      · exact hb_not h
      · exact hc_not h⟩
  refine ⟨T, ?_⟩
  ext x
  cases x with
  | none => simp [weight_none]
  | some v =>
    rw [weight_pair_some, weight_pair_some]
    by_cases h1 : v ∈ S₁.1 <;> by_cases h2 : v ∈ S₂.1
    · have hvS : v ∈ S.1 := hisol v h1 h2
      simp [T, hvS, h1, h2]
    · by_cases hvS : v ∈ S.1 <;> simp [T, hvS, h1, h2]
    · by_cases hvS : v ∈ S.1 <;> simp [T, hvS, h1, h2]
    · have hvS : v ∉ S.1 := fun h => by
        rcases (gsetAux_subset G e U n v h).1 with hs | hs
        · exact h1 hs
        · exact h2 hs
      simp [T, hvS, h1, h2]


private lemma eqvGen_weight_eq {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m₁ m₂ : Multiset (StableSet G)} (h : Relation.EqvGen (QuadStep G) m₁ m₂) :
    weight m₁ = weight m₂ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨S, T, S', T', r, hw, rfl, rfl⟩ := hxy
    have h1 : weight (S ::ₘ T ::ₘ r) = weight (S ::ₘ T ::ₘ 0) + weight r := by
      simpa using weight_add (S ::ₘ T ::ₘ 0) r
    have h2 : weight (S' ::ₘ T' ::ₘ r) = weight (S' ::ₘ T' ::ₘ 0) + weight r := by
      simpa using weight_add (S' ::ₘ T' ::ₘ 0) r
    rw [h1, h2, hw]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perforder_toric_quad {V : Type} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (e : V ≃ Fin n) (hpo : IsPerfectOrder G e) :
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
  classical
  rw [quad_iff_eqvGen]
  have hmove : ∀ (m : Multiset (StableSet G)), m.card ≠ 0 →
      let U : Set V := {v : V | 0 < weight m (some v)}
      let S : StableSet G := ⟨gsetAux G e U n, gsetAux_isIndep G e U n⟩
      ∃ m' : Multiset (StableSet G), S ∈ m' ∧ Relation.EqvGen (QuadStep G) m m' := by
    intro m hne U S
    have hstep_idx : ∀ i : ℕ, (hi : i ≤ n) →
        ∃ m_i : Multiset (StableSet G), Relation.EqvGen (QuadStep G) m m_i ∧
          ∃ T ∈ m_i, ∀ k : ℕ, (hk : k < i) →
            (e.symm ⟨k, by omega⟩ ∈ T.1 ↔ e.symm ⟨k, by omega⟩ ∈ S.1) := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨T, hTm⟩ := Multiset.exists_mem_of_ne_zero (s := m) (by intro h; rw [h] at hne; simp at hne)
        exact ⟨m, Relation.EqvGen.refl _, T, hTm, fun _ hk => by omega⟩
      | succ i ih =>
        intro hi
        have hin : i < n := by omega
        obtain ⟨m_i, hrel, S₁, hS₁m, hagree⟩ := ih (by omega)
        have hwm_i : weight m_i = weight m := (eqvGen_weight_eq hrel).symm
        let vi : V := e.symm ⟨i, hin⟩
        by_cases hvi_S : vi ∈ S.1
        · by_cases hvi_1 : vi ∈ S₁.1
          · refine ⟨m_i, hrel, S₁, hS₁m, fun k hk => ?_⟩
            by_cases hki : k = i
            · subst hki; simp [vi, hvi_1, hvi_S]
            · exact hagree k (by omega)
          · have hpos : 0 < weight m_i (some vi) := by
              rw [hwm_i]; exact (gsetAux_subset G e U n vi hvi_S).1
            rw [weight_some, Multiset.card_pos_iff_exists_mem] at hpos
            obtain ⟨S₂, hS₂⟩ := hpos
            obtain ⟨hS₂m, hvi_2⟩ := Multiset.mem_filter.mp hS₂
            have hne12 : S₁ ≠ S₂ := fun h => hvi_1 (h ▸ hvi_2)
            set r₀ := m_i.erase S₁
            have hS₂r : S₂ ∈ r₀ := (Multiset.mem_erase_of_ne hne12.symm).mpr hS₂m
            set rm := r₀.erase S₂
            have hmi_eq : m_i = S₁ ::ₘ S₂ ::ₘ rm := by
              calc m_i = S₁ ::ₘ r₀ := (Multiset.cons_erase hS₁m).symm
                _ = S₁ ::ₘ S₂ ::ₘ rm := by rw [(Multiset.cons_erase hS₂r).symm]
            let U12 : Set V := (S₁.1 : Set V) ∪ (S₂.1 : Set V)
            let S' : StableSet G := ⟨gsetAux G e U12 n, gsetAux_isIndep G e U12 n⟩
            obtain ⟨T', hwpair⟩ := perforder_pair_step hpo S₁ S₂
            have hU12_sub : ∀ v : V, v ∈ U12 → v ∈ U := by
              rintro v (h | h)
              · change 0 < weight m (some v)
                rw [← hwm_i, weight_some, Multiset.card_pos_iff_exists_mem]
                exact ⟨S₁, Multiset.mem_filter.mpr ⟨hS₁m, h⟩⟩
              · change 0 < weight m (some v)
                rw [← hwm_i, weight_some, Multiset.card_pos_iff_exists_mem]
                exact ⟨S₂, Multiset.mem_filter.mpr ⟨hS₂m, h⟩⟩
            have hagree' : ∀ k : ℕ, (hk : k < i + 1) →
                (e.symm ⟨k, by omega⟩ ∈ S'.1 ↔ e.symm ⟨k, by omega⟩ ∈ S.1) := by
              intro k
              induction k using Nat.strong_induction_on with
              | h k ihk =>
                intro hk
                have hkn : k < n := by omega
                have hprev_eq : ∀ u : V, u ∈ gsetAux G e U12 k ↔ u ∈ gsetAux G e U k := by
                  intro u
                  constructor
                  · intro hu
                    have hult := (gsetAux_subset G e U12 k u hu).2
                    have hmemS' : u ∈ S'.1 := gsetAux_mono G e U12 (le_of_lt hkn) hu
                    have hmemS : u ∈ S.1 := by
                      have := ihk (e u).val hult (by omega)
                      simpa [Equiv.symm_apply_apply] using this.mp (by simpa [Equiv.symm_apply_apply] using hmemS')
                    rw [show u = e.symm ⟨(e u).val, (e u).isLt⟩ by simp] at hmemS ⊢
                    rw [mem_gsetAux_iff G e U (e u).isLt (by omega)]
                    exact (mem_gsetAux_iff G e U (e u).isLt (e u).isLt).mp hmemS
                  · intro hu
                    have hult := (gsetAux_subset G e U k u hu).2
                    have hmemS : u ∈ S.1 := gsetAux_mono G e U (le_of_lt hkn) hu
                    have hmemS' : u ∈ S'.1 := by
                      have := ihk (e u).val hult (by omega)
                      simpa [Equiv.symm_apply_apply] using this.mpr (by simpa [Equiv.symm_apply_apply] using hmemS)
                    rw [show u = e.symm ⟨(e u).val, (e u).isLt⟩ by simp] at hmemS' ⊢
                    rw [mem_gsetAux_iff G e U12 (e u).isLt (by omega)]
                    exact (mem_gsetAux_iff G e U12 (e u).isLt (e u).isLt).mp hmemS'
                dsimp only [S']
                rw [mem_gsetAux_iff G e U12 hkn hkn, mem_gsetAux_iff G e U hkn hkn]
                constructor
                · rintro ⟨h12, hno⟩
                  exact ⟨hU12_sub _ h12, fun u hu => hno u ((hprev_eq u).mpr hu)⟩
                · rintro ⟨hU, hno⟩
                  refine ⟨?_, fun u hu => hno u ((hprev_eq u).mp hu)⟩
                  by_cases hki : k = i
                  · subst hki; exact Or.inr hvi_2
                  · left
                    exact (hagree k (by omega)).mpr ((mem_gsetAux_iff G e U hkn hkn).mpr ⟨hU, hno⟩)
            have hstep : Relation.EqvGen (QuadStep G) m_i (S' ::ₘ T' ::ₘ rm) := by
              rw [hmi_eq]; exact Relation.EqvGen.rel _ _ ⟨S₁, S₂, S', T', rm, hwpair, rfl, rfl⟩
            exact ⟨S' ::ₘ T' ::ₘ rm, Relation.EqvGen.trans _ _ _ hrel hstep,
              S', by simp, hagree'⟩
        · have hvi_n1 : vi ∉ S₁.1 := by
            by_cases hU : vi ∈ U
            · intro h1
              have hnot : ¬ (∀ u ∈ gsetAux G e U i, ¬ G.Adj u vi) := fun hall =>
                hvi_S ((mem_gsetAux_iff G e U hin hin).mpr ⟨hU, hall⟩)
              push Not at hnot
              obtain ⟨u, hu, hadj⟩ := hnot
              have hult : (e u).val < i := (gsetAux_subset G e U i u hu).2
              have huS : u ∈ S.1 := gsetAux_mono G e U (le_of_lt hin) hu
              have hu1 : u ∈ S₁.1 := by
                have := (hagree (e u).val hult).mpr (by simpa [Equiv.symm_apply_apply] using huS)
                simpa [Equiv.symm_apply_apply] using this
              exact S₁.2 hu1 h1 (G.ne_of_adj hadj) hadj
            · intro h1
              exact hU (by
                change 0 < weight m (some vi)
                rw [← hwm_i, weight_some, Multiset.card_pos_iff_exists_mem]
                exact ⟨S₁, Multiset.mem_filter.mpr ⟨hS₁m, h1⟩⟩)
          refine ⟨m_i, hrel, S₁, hS₁m, fun k hk => ?_⟩
          by_cases hki : k = i
          · subst hki; simp [vi, hvi_n1, hvi_S]
          · exact hagree k (by omega)
    obtain ⟨m', hrel, T, hTm, hagree⟩ := hstep_idx n le_rfl
    have hTS : T = S := by
      apply Subtype.ext; ext v
      have := hagree (e v).val (e v).isLt
      simpa [Equiv.symm_apply_apply] using this
    exact ⟨m', hTS ▸ hTm, hrel⟩
  have go : ∀ d : ℕ, ∀ m₁ m₂ : Multiset (StableSet G),
      m₁.card = d → weight m₁ = weight m₂ → Relation.EqvGen (QuadStep G) m₁ m₂ := by
    intro d
    induction d with
    | zero =>
      intro m₁ m₂ h1 hw
      have h2 : m₂.card = 0 := by
        have := congrArg (fun f => f none) hw; simp [weight_none, h1] at this; exact this.symm
      rw [Multiset.card_eq_zero.mp h1, Multiset.card_eq_zero.mp h2]
      exact Relation.EqvGen.refl 0
    | succ d ih =>
      intro m₁ m₂ h1 hw
      have h2 : m₂.card = d + 1 := by
        have := congrArg (fun f => f none) hw; simp [weight_none, h1] at this; exact this.symm
      obtain ⟨m₁', hS1, hrel1⟩ := hmove m₁ (by omega)
      obtain ⟨m₂', hS2, hrel2⟩ := hmove m₂ (by omega)
      have hU_eq : ({v : V | 0 < weight m₁ (some v)} : Set V) = {v : V | 0 < weight m₂ (some v)} := by
        ext v; simp [hw]
      let S : StableSet G := ⟨gsetAux G e {v : V | 0 < weight m₁ (some v)} n, gsetAux_isIndep _ _ _ _⟩
      have hS2' : S ∈ m₂' := by
        have hSeq : (⟨gsetAux G e {v : V | 0 < weight m₂ (some v)} n, gsetAux_isIndep _ _ _ _⟩ : StableSet G) = S := by
          apply Subtype.ext; dsimp only [S]; rw [hU_eq]
        rwa [← hSeq]
      set r₁ := m₁'.erase S
      set r₂ := m₂'.erase S
      have hm1_eq : m₁' = S ::ₘ r₁ := (Multiset.cons_erase hS1).symm
      have hm2_eq : m₂' = S ::ₘ r₂ := (Multiset.cons_erase hS2').symm
      have hwm : weight m₁' = weight m₂' :=
        (eqvGen_weight_eq hrel1).symm.trans (hw.trans (eqvGen_weight_eq hrel2))
      have hwr : weight r₁ = weight r₂ := by
        rw [hm1_eq, hm2_eq, weight_cons, weight_cons] at hwm
        ext q; have := congrArg (fun f => f q) hwm
        simp only [Finsupp.coe_add, Pi.add_apply] at this; omega
      have hcr1 : r₁.card = d := by
        have hcm : m₁'.card = m₁.card := by
          simpa [weight_none] using congrArg (fun f => f none) (eqvGen_weight_eq hrel1).symm
        rw [hm1_eq, Multiset.card_cons, h1] at hcm; omega
      have hmid : Relation.EqvGen (QuadStep G) m₁' m₂' := by
        rw [hm1_eq, hm2_eq]; exact eqvGen_cons S (ih r₁ r₂ hcr1 hwr)
      exact Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ hrel2))
  exact fun m₁ m₂ hw => go m₁.card m₁ m₂ rfl hw

end PerfOrder

/-! ### Part 5: Partition of non-Meyniel, non-perfectly-orderable atoms -/

/-- Weakly chordal residual atoms (no even hole; arXiv:2303.12824, Theorem `thm:app(c)`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    4 ≤ G.cliqueNum →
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
    (∀ k : ℕ, 6 ≤ k → Even k → ¬ Nonempty (SimpleGraph.cycleGraph k ↪g G)) →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

/-- Dart-free residual atoms containing an even hole (arXiv:2303.12345 / 2303.12824, Theorem `thm:app(a)`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    4 ≤ G.cliqueNum →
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
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

/-- Residual atoms containing both an even hole and an induced dart. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
    5 ≤ Fintype.card V →
    4 ≤ G.cliqueNum →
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
    (∃ a b c d x : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ x ∧ b ≠ c ∧ b ≠ d ∧ b ≠ x ∧ c ≠ d ∧ c ≠ x ∧ d ≠ x ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj c x ∧ G.Adj d x ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d) →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 V _ G hnbip hperf hfree h5 hω huniv hnosimp hcut htwin hnotmey
  by_cases hpo : ∃ e : V ≃ Fin (Fintype.card V), ∀ a b c d : V,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d →
      ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b d → ¬ (e a < e b ∧ e d < e c)
  · obtain ⟨e, he⟩ := hpo
    exact perforder_toric_quad G e he
  · by_cases hev : ∃ k : ℕ, 6 ≤ k ∧ Even k ∧ Nonempty (SimpleGraph.cycleGraph k ↪g G)
    · by_cases hdart : ∃ a b c d x : V,
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ x ∧ b ≠ c ∧ b ≠ d ∧ b ≠ x ∧ c ≠ d ∧ c ≠ x ∧ d ≠ x ∧
          G.Adj a b ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj c x ∧ G.Adj d x ∧
          ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧ ¬ G.Adj c d
      · exact h3 V G hnbip hperf hfree h5 hω huniv hnosimp hcut htwin hnotmey hpo hev hdart
      · exact h2 V G hnbip hperf hfree h5 hω huniv hnosimp hcut htwin hnotmey hpo hev hdart
    · push Not at hev
      exact h1 V G hnbip hperf hfree h5 hω huniv hnosimp hcut htwin hnotmey hpo
        (fun k hk he ⟨f⟩ => (hev k hk he).false f)

end OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H3_R1
