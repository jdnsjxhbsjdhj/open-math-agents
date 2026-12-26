import OMAStatements.S_mo_203667

/-!
# Reduction R2 for mo-203667: finite fields, finitely generated groups, square-zero elements

* H1 (known theorem of Connell): the group algebra of a torsion-free group over a field is prime.
* H2 (the open core): for a finitely generated, torsion-free, residually finite group without
  unique products and a finite field, the group algebra has no nonzero element of square zero.

Bridge: a pair of zero divisors lives over a finitely generated subgroup and over a finitely
generated subring `A` of `K`. Since `A` is a Jacobson domain, a maximal ideal avoids a product of
two chosen nonzero coefficients, and its residue field is finite. So there are zero divisors over a
finite field. With unique products this is impossible. Otherwise primeness turns `a * b = 0` into a
nonzero element `b * c * a` of square zero.
-/

namespace OMA.R_mo_203667_R2

/-- Group algebras of torsion-free groups are prime (Connell). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, g ≠ 1 → orderOf g = 0) →
    ∀ (K : Type) [Field K], ∀ a b : MonoidAlgebra K G, a ≠ 0 → b ≠ 0 →
      ∃ c : MonoidAlgebra K G, a * c * b ≠ 0

/-- No nonzero square-zero elements: finite coefficient field, finitely generated torsion-free
residually finite group without unique products. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → (∀ g : G, g ≠ 1 → orderOf g = 0) →
    (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.index ≠ 0 ∧ g ∉ N) →
    ¬ UniqueProds G →
    ∀ (K : Type) [Field K], Finite K → ∀ a : MonoidAlgebra K G, a * a = 0 → a = 0

/-- The integers form a Jacobson ring. -/
theorem jacobsonInt : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_jacobson_bot] at hx
    have h1 := Int.isUnit_iff.1 (hx 3)
    have h2 := Int.isUnit_iff.1 (hx (-3))
    rw [Ideal.mem_bot]
    omega
  · have : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field that is a finitely generated ring is finite. -/
theorem finite_field_of_finiteType (L : Type) [Field L] (hft : (Int.castRingHom L).FiniteType) :
    Finite L := by
  have := jacobsonInt
  have : Algebra.FiniteType ℤ L := by
    rw [← RingHom.finiteType_algebraMap]
    rw [RingHom.ext_int (algebraMap ℤ L) (Int.castRingHom L)]
    exact hft
  have hfin : Module.Finite ℤ L := finite_of_finite_type_of_isJacobsonRing ℤ L
  obtain ⟨p, hp⟩ := CharP.exists L
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : CharZero L := CharP.charP_to_charZero L
    have hint : Algebra.IsIntegral ℤ L := Algebra.IsIntegral.of_finite ℤ L
    have hf : IsField ℤ :=
      isField_of_isIntegral_of_isField (R := ℤ) (S := L)
        (by simpa using (Int.cast_injective (α := L))) (Field.toIsField L)
    exact Int.not_isField hf
  refine Module.finite_of_fg_torsion L ?_
  intro x
  refine ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp0)⟩, ?_⟩
  change (p : ℤ) • x = 0
  rw [zsmul_eq_mul]
  simp

/-- A nonzero element of a finitely generated subring of a field survives in a finite field. -/
theorem exists_finite_residue {K : Type} [Field K] (A : Subalgebra ℤ K) (hA : A.FG) (x : A)
    (hx : x ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : Finite L) (f : A →+* L), f x ≠ 0 := by
  have hJZ := jacobsonInt
  have hft : Algebra.FiniteType ℤ A := A.fg_iff_finiteType.1 hA
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  have hjac : (⊥ : Ideal A).jacobson = ⊥ := by
    rw [← Ideal.radical_eq_jacobson]
    exact (Ideal.isPrime_bot (α := A)).radical
  have hx' : x ∉ (⊥ : Ideal A).jacobson := by
    rw [hjac]
    simpa using hx
  rw [Ideal.jacobson, Ideal.mem_sInf] at hx'
  push Not at hx'
  obtain ⟨m, ⟨-, hm⟩, hxm⟩ := hx'
  let iF : Field (A ⧸ m) := Ideal.Quotient.field m
  have hsurj : ((Ideal.Quotient.mk m).comp (algebraMap ℤ A)).FiniteType :=
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
      (RingHom.finiteType_algebraMap.2 hft)
  rw [RingHom.ext_int ((Ideal.Quotient.mk m).comp (algebraMap ℤ A)) (Int.castRingHom (A ⧸ m))]
    at hsurj
  have hfin : Finite (A ⧸ m) := finite_field_of_finiteType (A ⧸ m) hsurj
  refine ⟨A ⧸ m, iF, hfin, Ideal.Quotient.mk m, ?_⟩
  rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]

/-- Zero divisors over a field give zero divisors over a finite field, for the same group. -/
theorem descend_field {G : Type} [Group G] {K : Type} [Field K] {a b : MonoidAlgebra K G}
    (hab : a * b = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (a' b' : MonoidAlgebra L G),
      a' * b' = 0 ∧ a' ≠ 0 ∧ b' ≠ 0 := by
  classical
  let S : Finset K := a.coeff.support.image a.coeff ∪ b.coeff.support.image b.coeff
  let A : Subalgebra ℤ K := Algebra.adjoin ℤ (S : Set K)
  have hA : A.FG := ⟨S, rfl⟩
  have memA (g : G) : a.coeff g ∈ A := by
    by_cases h : a.coeff g = 0
    · rw [h]; exact A.zero_mem
    · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))))
  have memB (g : G) : b.coeff g ∈ A := by
    by_cases h : b.coeff g = 0
    · rw [h]; exact A.zero_mem
    · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))))
  let ι : A →+* K := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨a₀, ha₀⟩ : a ∈ Set.range (MonoidAlgebra.map (M := G) (ι : A →+ K)) := by
    rw [MonoidAlgebra.range_map]; exact fun g => ⟨⟨_, memA g⟩, rfl⟩
  obtain ⟨b₀, hb₀⟩ : b ∈ Set.range (MonoidAlgebra.map (M := G) (ι : A →+ K)) := by
    rw [MonoidAlgebra.range_map]; exact fun g => ⟨⟨_, memB g⟩, rfl⟩
  have hinj : Function.Injective (MonoidAlgebra.mapRingHom G ι) :=
    MonoidAlgebra.map_injective (ι : A →+ K) hι
  have ha₁ : MonoidAlgebra.mapRingHom G ι a₀ = a := ha₀
  have hb₁ : MonoidAlgebra.mapRingHom G ι b₀ = b := hb₀
  have h0 : a₀ * b₀ = 0 := hinj (by rw [map_mul, ha₁, hb₁, hab, map_zero])
  have ha0 : a₀ ≠ 0 := by rintro rfl; exact ha (by rw [← ha₁, map_zero])
  have hb0 : b₀ ≠ 0 := by rintro rfl; exact hb (by rw [← hb₁, map_zero])
  obtain ⟨g, hg⟩ : ∃ g, a₀.coeff g ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (by ext g; simpa using h g)
  obtain ⟨k, hk⟩ : ∃ k, b₀.coeff k ≠ 0 := by
    by_contra h; push Not at h; exact hb0 (by ext g; simpa using h g)
  obtain ⟨L, iL, fL, f, hf⟩ := exists_finite_residue A hA (a₀.coeff g * b₀.coeff k)
    (mul_ne_zero hg hk)
  rw [map_mul] at hf
  refine ⟨L, iL, fL, MonoidAlgebra.mapRingHom G f a₀, MonoidAlgebra.mapRingHom G f b₀, ?_, ?_, ?_⟩
  · rw [← map_mul, h0, map_zero]
  · intro h
    apply left_ne_zero_of_mul hf
    rw [← MonoidAlgebra.coeff_mapRingHom, h]; rfl
  · intro h
    apply right_ne_zero_of_mul hf
    rw [← MonoidAlgebra.coeff_mapRingHom, h]; rfl

/-- Zero divisors live over a finitely generated subgroup. -/
theorem descend_group {G : Type} [Group G] {K : Type} [Field K] {a b : MonoidAlgebra K G}
    (hab : a * b = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ H : Subgroup G, H.FG ∧ ∃ a' b' : MonoidAlgebra K H, a' * b' = 0 ∧ a' ≠ 0 ∧ b' ≠ 0 := by
  classical
  let T : Finset G := a.coeff.support ∪ b.coeff.support
  let H : Subgroup G := Subgroup.closure (T : Set G)
  have hi : Function.Injective H.subtype := H.subtype_injective
  have hsa : (↑a.coeff.support : Set G) ⊆ Set.range H.subtype := fun g hg =>
    ⟨⟨g, Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ hg))⟩, rfl⟩
  have hsb : (↑b.coeff.support : Set G) ⊆ Set.range H.subtype := fun g hg =>
    ⟨⟨g, Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _ hg))⟩, rfl⟩
  have ea := MonoidAlgebra.mapDomain_comapDomain hsa hi
  have eb := MonoidAlgebra.mapDomain_comapDomain hsb hi
  refine ⟨H, ⟨T, rfl⟩, MonoidAlgebra.comapDomain H.subtype hi a,
    MonoidAlgebra.comapDomain H.subtype hi b, ?_, ?_, ?_⟩
  · apply MonoidAlgebra.mapDomain_injective hi
    rw [MonoidAlgebra.mapDomain_mul, ea, eb, hab, MonoidAlgebra.mapDomain_zero]
  · intro h; rw [h, MonoidAlgebra.mapDomain_zero] at ea; exact ha ea.symm
  · intro h; rw [h, MonoidAlgebra.mapDomain_zero] at eb; exact hb eb.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_203667.main := by
  intro h1 h2 G _ htf hrf K _ a₀ b₀ hab₀
  by_contra hne
  push Not at hne
  obtain ⟨H, hH, a₁, b₁, hab₁, ha₁, hb₁⟩ := descend_group hab₀ hne.1 hne.2
  obtain ⟨L, _, hL, a, b, hab, ha, hb⟩ := descend_field hab₁ ha₁ hb₁
  have htf' : ∀ g : H, g ≠ 1 → orderOf g = 0 := by
    intro g hg
    rw [← Subgroup.orderOf_coe]
    exact htf g (by simpa using hg)
  have hrf' : ∀ g : H, g ≠ 1 → ∃ N : Subgroup H, N.Normal ∧ N.index ≠ 0 ∧ g ∉ N := by
    intro g hg
    obtain ⟨N, hN, hi, hgN⟩ := hrf g (by simpa using hg)
    have : N.FiniteIndex := ⟨hi⟩
    exact ⟨N.subgroupOf H, inferInstance, Subgroup.FiniteIndex.index_ne_zero,
      by rwa [Subgroup.mem_subgroupOf]⟩
  by_cases hu : UniqueProds H
  · rcases mul_eq_zero.1 hab with h | h
    · exact ha h
    · exact hb h
  · obtain ⟨c, hc⟩ := h1 H htf' L b a hb ha
    apply hc
    refine h2 H ((Group.fg_iff_subgroup_fg H).2 hH) htf' hrf' hu L hL _ ?_
    calc b * c * a * (b * c * a) = b * c * (a * b) * (c * a) := by noncomm_ring
      _ = 0 := by rw [hab]; simp

end OMA.R_mo_203667_R2
