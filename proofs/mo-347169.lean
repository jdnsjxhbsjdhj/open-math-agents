import OMAStatements.S_mo_347169

namespace OMA.P_mo_347169

open OMA.S_mo_347169

variable {Λ P A ι : Type} [CommRing Λ] [CommRing P] [Algebra Λ P] [CommRing A] [Algebra Λ A]

lemma mul_zero_of {J : Ideal A} (hJ : J ^ 2 = ⊥) {x y : A} (hx : x ∈ J) (hy : y ∈ J) : x * y = 0 := by
  have h := Ideal.mul_mem_mul hx hy
  rw [← pow_two, hJ] at h
  exact Ideal.mem_bot.1 h

lemma sub_isDer {J : Ideal A} (hJ : J ^ 2 = ⊥) {φ : P →ₐ[Λ] A ⧸ J} {ψ ψ' : P →ₐ[Λ] A} (h : Lifts J φ ψ)
    (h' : Lifts J φ ψ') : IsDer J φ (ψ'.toLinearMap - ψ.toLinearMap) := by
  have hmem : ∀ p, ψ' p - ψ p ∈ J := fun p => Ideal.Quotient.eq.1 ((h' p).trans (h p).symm)
  refine ⟨hmem, fun p q a b ha hb => ?_⟩
  show ψ' (p * q) - ψ (p * q) = a * (ψ' q - ψ q) + b * (ψ' p - ψ p)
  have h1 : a - ψ' p ∈ J := Ideal.Quotient.eq.1 (ha.trans (h' p).symm)
  have h2 : b - ψ q ∈ J := Ideal.Quotient.eq.1 (hb.trans (h q).symm)
  have e1 := mul_zero_of hJ h1 (hmem q)
  have e2 := mul_zero_of hJ h2 (hmem p)
  rw [map_mul, map_mul]
  linear_combination -e1 - e2

lemma der_one {J : Ideal A} {φ : P →ₐ[Λ] A ⧸ J} {D : P →ₗ[Λ] A} (hD : IsDer J φ D) : D 1 = 0 := by
  have h := hD.2 1 1 1 1 (by rw [map_one, map_one]) (by rw [map_one, map_one])
  rw [mul_one, one_mul] at h
  linear_combination -h

/-- A lift plus a derivation is a lift. -/
lemma exists_add {J : Ideal A} (hJ : J ^ 2 = ⊥) {φ : P →ₐ[Λ] A ⧸ J} {ψ : P →ₐ[Λ] A} (h : Lifts J φ ψ)
    {D : P →ₗ[Λ] A} (hD : IsDer J φ D) : ∃ ψ' : P →ₐ[Λ] A, Lifts J φ ψ' ∧ ∀ p, ψ' p = ψ p + D p := by
  refine ⟨AlgHom.ofLinearMap (ψ.toLinearMap + D) ?_ ?_, ?_, fun p => rfl⟩
  · show ψ 1 + D 1 = 1
    rw [der_one hD, map_one, add_zero]
  · intro p q
    show ψ (p * q) + D (p * q) = (ψ p + D p) * (ψ q + D q)
    rw [hD.2 p q (ψ p) (ψ q) (h p) (h q), map_mul]
    linear_combination -(mul_zero_of hJ (hD.1 p) (hD.1 q))
  · intro p
    show Ideal.Quotient.mk J (ψ p + D p) = φ p
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 (hD.1 p), add_zero]
    exact h p

lemma neg_isDer {J : Ideal A} {φ : P →ₐ[Λ] A ⧸ J} {D : P →ₗ[Λ] A} (hD : IsDer J φ D) : IsDer J φ (-D) := by
  refine ⟨fun p => J.neg_mem (hD.1 p), fun p q a b ha hb => ?_⟩
  rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, hD.2 p q a b ha hb]
  ring

lemma exists_lifts [Algebra.FormallySmooth Λ P] {J : Ideal A} (hJ : J ^ 2 = ⊥) (φ : P →ₐ[Λ] A ⧸ J) :
    ∃ ψ, Lifts J φ ψ := by
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩ φ
  exact ⟨ψ, fun p => DFunLike.congr_fun hψ p⟩

lemma part1 [Algebra.FormallySmooth Λ P] (f : ι → P) {J : Ideal A} (hJ : J ^ 2 = ⊥) {φ : P →ₐ[Λ] A ⧸ J}
    (hφ : φ ∈ Points f (A ⧸ J)) :
    (∃ ψ, Lifts J φ ψ) ∧ ∃! o : Obs f J φ,
      (∀ ψ, Lifts J φ ψ → ∀ v : ι → J, (∀ i, (v i : A) = ψ (f i)) → o = QuotientAddGroup.mk v) ∧
      (o = 0 ↔ ∃ ψ ∈ Points f A, Lifts J φ ψ) := by
  obtain ⟨ψ, hψ⟩ := exists_lifts hJ φ
  have hmem : ∀ i, ψ (f i) ∈ J := fun i => Ideal.Quotient.eq_zero_iff_mem.1 ((hψ _).trans (hφ i))
  refine ⟨⟨ψ, hψ⟩, QuotientAddGroup.mk fun i => ⟨ψ (f i), hmem i⟩, ⟨?_, ?_⟩, ?_⟩
  · intro ψ' hψ' v hv
    refine QuotientAddGroup.eq.2 ⟨_, sub_isDer hJ hψ hψ', fun i => ?_⟩
    show -ψ (f i) + (v i : A) = ψ' (f i) - ψ (f i)
    rw [hv]; ring
  · constructor
    · intro h
      obtain ⟨D, hD, hv⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
      obtain ⟨ψ', h1, h2⟩ := exists_add hJ hψ (neg_isDer hD)
      refine ⟨ψ', fun i => ?_, h1⟩
      have h3 : ψ (f i) = D (f i) := hv i
      rw [h2, LinearMap.neg_apply, ← h3, add_neg_cancel]
    · rintro ⟨ψ', h1, h2⟩
      refine (QuotientAddGroup.eq_zero_iff _).2 ⟨_, sub_isDer hJ h2 hψ, fun i => ?_⟩
      show ψ (f i) = ψ (f i) - ψ' (f i)
      rw [h1 i, sub_zero]
  · rintro o ⟨ho, -⟩
    exact ho ψ hψ _ fun i => rfl

lemma part2 (f : ι → P) {J : Ideal A} (hJ : J ^ 2 = ⊥) {φ : P →ₐ[Λ] A ⧸ J} {ψ : P →ₐ[Λ] A} (hψ : ψ ∈ Points f A)
    (hl : Lifts J φ ψ) (g : P → A) :
    (∃ ψ' ∈ Points f A, Lifts J φ ψ' ∧ ∀ p, ψ' p = ψ p + g p) ↔
      ∃ D : P →ₗ[Λ] A, IsDer J φ D ∧ (∀ i, D (f i) = 0) ∧ ∀ p, g p = D p := by
  constructor
  · rintro ⟨ψ', h1, h2, h3⟩
    refine ⟨_, sub_isDer hJ hl h2, fun i => ?_, fun p => ?_⟩
    · show ψ' (f i) - ψ (f i) = 0
      rw [h1 i, hψ i, sub_zero]
    · show g p = ψ' p - ψ p
      rw [h3]; ring
  · rintro ⟨D, hD, h0, hg⟩
    obtain ⟨ψ', h1, h2⟩ := exists_add hJ hl hD
    refine ⟨ψ', fun i => ?_, h1, fun p => by rw [h2, hg]⟩
    rw [h2, h0, hψ i, add_zero]

lemma part3 (f : ι → P) (J : Ideal A) (φ : P →ₐ[Λ] A ⧸ J) (κ : Type) :
    ∃ e : Obs (Sum.elim f (fun _ : κ => 0)) J φ ≃+ Obs f J φ × (κ → J),
      ∀ (v : ι → J) (w : κ → J), e (QuotientAddGroup.mk (Sum.elim v w)) = (QuotientAddGroup.mk v, w) := by
  let g : (ι ⊕ κ → J) →+ Obs f J φ × (κ → J) :=
    { toFun := fun u => (QuotientAddGroup.mk fun i => u (Sum.inl i), fun j => u (Sum.inr j))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hker : boundary (Sum.elim f (fun _ : κ => 0)) J φ = g.ker := by
    ext u
    rw [AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨D, hD, hu⟩
      refine Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ⟨D, hD, fun i => hu (Sum.inl i)⟩) (funext fun j => Subtype.ext ?_)
      exact (hu (Sum.inr j)).trans (map_zero D)
    · intro h
      obtain ⟨D, hD, hu⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst h)
      refine ⟨D, hD, ?_⟩
      rintro (i | j)
      · exact hu i
      · have h1 : u (Sum.inr j) = 0 := congrFun (congrArg Prod.snd h) j
        rw [h1]
        exact (map_zero D).symm
  have hsurj : Function.Surjective g := by
    rintro ⟨o, w⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective o
    exact ⟨Sum.elim v w, rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj),
    fun v w => rfl⟩

end OMA.P_mo_347169

open OMA.S_mo_347169 OMA.P_mo_347169 in
theorem OMA.solution : type_of% @OMA.S_mo_347169.main := by
  intro Λ P A ι _ _ _ _ _ _ f J hJ φ hφ
  refine ⟨part1 f hJ hφ, fun ψ hψ hl g => part2 f hJ hψ hl g, fun κ => ⟨fun B _ _ => ?_, part3 f J φ κ⟩⟩
  ext ψ
  constructor
  · exact fun h i => h (Sum.inl i)
  · rintro h (i | j)
    · exact h i
    · exact map_zero ψ
