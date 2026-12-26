import OMAReductions.R_zariski_cancellation_affine_three_space_R1_H1_R1
-- Credit: @longvvy
-- Fiber descent adapted from the OMA Arxiv.2208.14736 dim_two proof.
-- Kernel construction adapted from the parent reduction.
namespace OMA.AstraPlane
open Polynomial
section Fibers

variable {R A : Type*} [CommRing R] [UniqueFactorizationMonoid R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]

/-- Every element becomes a polynomial in `z` upon clearing a scalar denominator. -/
def GenericGenerator (z : A) : Prop :=
  ∀ a : A, ∃ d : R, d ≠ 0 ∧ algebraMap R A d * a ∈ Algebra.adjoin R {z}

/-- If the polynomial subalgebra is saturated at every prime of the base, clearing
scalar denominators proves that a generic generator is an actual generator. -/
theorem adjoin_eq_top_of_saturated {z : A} (hgen : GenericGenerator (R := R) z)
    (hsat : ∀ p : R, Prime p → ∀ F : R[X],
      algebraMap R A p ∣ Polynomial.aeval z F → C p ∣ F) :
    Algebra.adjoin R ({z} : Set A) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨d, hd, ha⟩ := hgen a
  let S := Algebra.adjoin R ({z} : Set A)
  have cancel (q : R) : q ≠ 0 → algebraMap R A q * a ∈ S → a ∈ S := by
    induction q using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ q hunit =>
      intro _ h
      obtain ⟨u, rfl⟩ := hunit
      simpa [← mul_assoc, ← map_mul] using
        S.mul_mem (S.algebraMap_mem (↑u⁻¹ : R)) h
    | h₃ q p hq hprime ih =>
      intro _ h
      apply ih hq
      have hF : algebraMap R A (p * q) * a ∈ (Polynomial.aeval (R := R) z).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact h
      obtain ⟨F, hF⟩ := hF
      change Polynomial.aeval z F = algebraMap R A (p * q) * a at hF
      obtain ⟨G, rfl⟩ := hsat p hprime F ⟨_, hF.trans (by rw [map_mul, mul_assoc])⟩
      have hcancel : algebraMap R A p ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hprime.ne_zero
      rw [map_mul, Polynomial.aeval_C, map_mul, mul_assoc, mul_right_inj' hcancel] at hF
      exact hF ▸ Polynomial.aeval_mem_adjoin_singleton R z
  exact cancel d hd ha

/-- A local slice with a nonzero scalar derivative can be improved whenever its
residue is scalar. Factorization in the base makes the improvements terminate.
The fiber hypothesis says that every polynomial relation in a prime fiber either
vanishes coefficientwise or makes the residue of the chosen element a scalar. -/
theorem exists_generator_of_fiber_condition (D : A →ₗ[R] A) (hD₁ : D 1 = 0)
    (hstart : ∃ (c : R) (z : A), c ≠ 0 ∧ D z = algebraMap R A c ∧
      GenericGenerator (R := R) z)
    (hcontract : ∀ p : R, Prime p → ∀ c : R, algebraMap R A p ∣ algebraMap R A c → p ∣ c)
    (hfiber : ∀ p : R, Prime p → ∀ (z : A) (F : R[X]),
      algebraMap R A p ∣ Polynomial.aeval z F →
        C p ∣ F ∨ ∃ r : R, algebraMap R A p ∣ z - algebraMap R A r) :
    ∃ z : A, Algebra.adjoin R ({z} : Set A) = ⊤ := by
  classical
  let M : Set R := {c | ∃ z : A, c ≠ 0 ∧ D z = algebraMap R A c ∧ GenericGenerator (R := R) z}
  obtain ⟨c, ⟨z, hc, hDz, hgen⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min M hstart
  refine ⟨z, adjoin_eq_top_of_saturated hgen (fun p hp F hF ↦ ?_)⟩
  rcases hfiber p hp z F hF with h | ⟨r, w, hw⟩
  · exact h
  exfalso
  have hrepr : z = algebraMap R A p * w + algebraMap R A r := sub_eq_iff_eq_add.mp hw
  have hDr : D (algebraMap R A r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hD₁, smul_zero]
  have hD : algebraMap R A c = algebraMap R A p * D w := by
    rw [← hDz, hrepr, map_add, hDr, add_zero, ← Algebra.smul_def, map_smul, Algebra.smul_def]
  obtain ⟨c', hpc⟩ := hcontract p hp c ⟨_, hD⟩
  have hc' : c' ≠ 0 := by intro h; simp [hpc, h] at hc
  have hp' : algebraMap R A p ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hp.ne_zero
  have hDw : D w = algebraMap R A c' := by
    rw [hpc, map_mul, mul_right_inj' hp'] at hD
    exact hD.symm
  have hle : Algebra.adjoin R ({z} : Set A) ≤ Algebra.adjoin R ({w} : Set A) := by
    apply Algebra.adjoin_le
    rintro a (rfl : a = z)
    rw [hrepr]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.self_mem_adjoin_singleton R w)) (Subalgebra.algebraMap_mem _ _)
  apply hmin c' ⟨w, hc', hDw, fun a ↦ ?_⟩ ⟨hc', p, hp.not_isUnit, hpc.trans (mul_comm _ _)⟩
  obtain ⟨d, hd, hda⟩ := hgen a
  exact ⟨d, hd, hle hda⟩

end Fibers

private theorem scalar_of_algClosed_algebraic {F D : Type*} [Field F] [IsAlgClosed F]
    [CommRing D] [IsDomain D] [Algebra F D] {a : D} (h : IsAlgebraic F a) :
    ∃ c : F, algebraMap F D c = a := by
  have hint := h.isIntegral
  have hm := minpoly.monic hint
  have hd := IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hint)
  have he := minpoly.aeval F a
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, hm.leadingCoeff, C_1, one_mul,
    Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg,
    ← map_neg] at he
  exact ⟨_, he.symm⟩

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [IsDomain A]
/-- Factors of a nonzero member of a factorially closed subring lie in the subring. -/
def FactoriallyClosed (S : Subalgebra k A) : Prop :=
  ∀ x y : A, x * y ≠ 0 → x * y ∈ S → x ∈ S ∧ y ∈ S

namespace FactoriallyClosed

variable {S : Subalgebra k A}

omit [IsDomain A] in
theorem dvd_iff (hS : FactoriallyClosed S) {a b : S} :
    ((a : A) ∣ (b : A)) ↔ a ∣ b := by
  refine ⟨?_, map_dvd S.val⟩
  by_cases hb : b = 0
  · simp [hb]
  rintro ⟨x, hx⟩
  have hn : (b : A) ≠ 0 := fun h ↦ hb (Subtype.ext h)
  have h := hS a x (hx ▸ hn) (hx ▸ b.property)
  exact ⟨⟨x,h.2⟩, Subtype.ext hx⟩

omit [IsDomain A] in
theorem isUnit_iff (hS : FactoriallyClosed S) {a : S} : IsUnit (a : A) ↔ IsUnit a := by
  simpa only [isUnit_iff_dvd_one, Subalgebra.coe_one] using (hS.dvd_iff (a := a) (b := 1))

omit [IsDomain A] in
theorem irreducible_val (hS : FactoriallyClosed S) {a : S} (ha : Irreducible a) :
    Irreducible (a : A) := by
  refine ⟨fun h ↦ ha.not_isUnit (hS.isUnit_iff.mp h), ?_⟩
  intro x y hxy
  have hn : (a : A) ≠ 0 := fun h ↦ ha.ne_zero (Subtype.ext h)
  obtain ⟨hx, hy⟩ := hS x y (hxy ▸ hn) (hxy ▸ a.property)
  have he : a = (⟨x,hx⟩ : S) * ⟨y,hy⟩ := Subtype.ext hxy
  exact (ha.isUnit_or_isUnit he).imp (fun h ↦ h.map S.val) (fun h ↦ h.map S.val)

theorem factorial [UniqueFactorizationMonoid A] (hS : FactoriallyClosed S) :
    UniqueFactorizationMonoid S := by
  have hwf : WfDvdMonoid S := ⟨InvImage.wf Subtype.val wellFounded_dvdNotUnit |>.mono
    (fun {a b} ⟨hn, u, hu, h⟩ ↦ ⟨fun h ↦ hn (Subtype.ext h), u.val,
      fun h ↦ hu (hS.isUnit_iff.mp h), congrArg Subtype.val h⟩)⟩
  refine { irreducible_iff_prime := ⟨fun ha ↦ ?_, fun h ↦ h.irreducible⟩ }
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS.irreducible_val ha)
  refine ⟨ha.ne_zero, ha.not_isUnit, fun x y h ↦ ?_⟩
  exact (hprime.dvd_or_dvd (hS.dvd_iff.mpr h)).imp hS.dvd_iff.mp hS.dvd_iff.mp

end FactoriallyClosed

private def lndKer {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {a : A | D a = 0}
  mul_mem' := by
    intro a b ha hb
    change D (a * b) = 0
    rw [D.leibniz a b, ha, hb]
    simp
  one_mem' := by change D 1 = 0; simp
  add_mem' := by
    intro a b ha hb
    change D (a + b) = 0
    rw [D.map_add, ha, hb, add_zero]
  zero_mem' := by change D 0 = 0; simp
  algebraMap_mem' c := by change D (algebraMap ℂ A c) = 0; exact D.map_algebraMap c

private lemma deriv_mul_ker {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {b : A} (hb : D b = 0) (a : A) : D (b * a) = b * D a := by
  rw [D.leibniz b a, hb]
  simp
variable {B : Type} [CommRing B] [Algebra ℂ B] [IsDomain B]
variable (D : Derivation ℂ B B)

private def overKer : Derivation (lndKer D) B B where
  toFun := D
  map_add' := D.map_add
  map_smul' c x := deriv_mul_ker D c.property x
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

omit [IsDomain B] in
private lemma primitive (z : B) (P : (lndKer D)[X]) :
    ∃ b ∈ Algebra.adjoin (lndKer D) ({z} : Set B), D b = aeval z P * D z := by
  let S := lndKer D
  let T := Algebra.adjoin S ({z} : Set B)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨b,hb,eb⟩ := hp
    obtain ⟨c,hc,ec⟩ := hq
    exact ⟨b+c,T.add_mem hb hc,by rw [map_add, eb, ec, map_add, add_mul]⟩
  | monomial n c =>
    let u := algebraMap ℂ B ((n+1 : ℕ) : ℂ)⁻¹
    have hu : u ∈ T := T.algebraMap_mem (algebraMap ℂ S _)
    refine ⟨u * ((c : B) * z^(n+1)), T.mul_mem hu (T.mul_mem (T.algebraMap_mem c)
      (T.pow_mem (Algebra.self_mem_adjoin_singleton S z) _)), ?_⟩
    rw [deriv_mul_ker D (D.map_algebraMap _), deriv_mul_ker D c.property,
      D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, aeval_monomial]
    have h : u * ((n+1 : ℕ) : B) = 1 := by
      have hne : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa [u] using congrArg (algebraMap ℂ B) (inv_mul_cancel₀ hne)
    change _ = (c : B) * z^n * D z
    linear_combination (c : B) * z^n * D z * h

private lemma generic (hn : ∀ b : B, ∃ m : ℕ, (⇑D)^[m] b = 0)
    (z : B) (hz : D z ≠ 0) (hz' : D (D z) = 0) :
    GenericGenerator (R := lndKer D) z := by
  let S := lndKer D
  let T := Algebra.adjoin S ({z} : Set B)
  intro b
  obtain ⟨m,hm⟩ := hn b
  induction m generalizing b with
  | zero =>
    change b = 0 at hm
    exact ⟨1, one_ne_zero, by rw [hm,mul_zero]; exact T.zero_mem⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hm
    obtain ⟨d,hd,he⟩ := ih (D b) hm
    rw [Algebra.adjoin_singleton_eq_range_aeval] at he
    obtain ⟨P,hP⟩ := he
    obtain ⟨v,hv,ev⟩ := primitive D z P
    let a : S := ⟨D z,hz'⟩
    refine ⟨a*d, mul_ne_zero (fun h => hz (congrArg Subtype.val h)) hd, ?_⟩
    have h : D (algebraMap S B (a*d) * b - v) = 0 := by
      change aeval z P = (d : B) * D b at hP
      have h0 : D (algebraMap S B (a*d)) = 0 := (a*d).property
      rw [map_sub,deriv_mul_ker D h0,ev,hP,map_mul]
      change D z * (d : B) * D b - ((d : B) * D b) * D z = 0
      ring
    simpa using T.add_mem (T.algebraMap_mem (⟨_,h⟩ : S)) hv


omit [IsDomain B] in
private lemma localSlice (hn : ∀ b : B, ∃ m : ℕ, (⇑D)^[m] b = 0)
    (b : B) (hb : D b ≠ 0) : ∃ z : B, D z ≠ 0 ∧ D (D z) = 0 := by
  obtain ⟨m,hm⟩ := hn b
  induction m generalizing b with
  | zero => exact (hb (by change b = 0 at hm; simp [hm])).elim
  | succ m ih =>
    by_cases h : D (D b) = 0
    · exact ⟨b,hb,h⟩
    rw [Function.iterate_succ_apply] at hm
    exact ih (D b) h hm

private lemma transSlice (z : B) (hz : D z ≠ 0) :
    Transcendental (lndKer D) z := by
  let S := lndKer D
  suffices ∀ P : S[X], aeval z P = 0 → P = 0 by
    rintro ⟨P,hP,e⟩
    exact hP (this P e)
  intro P
  induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    intro e
    have hc : P = C (P.coeff 0) := by
      by_cases h : P.natDegree = 0
      · exact eq_C_of_natDegree_eq_zero h
      have : CharZero S := ⟨by
        intro m n he
        apply (Nat.cast_injective (R := ℂ))
        apply (algebraMap ℂ S).injective
        rw [map_natCast,map_natCast]; exact he⟩
      apply eq_C_of_derivative_eq_zero
      apply ih _ ((natDegree_derivative_lt h).trans_eq hdeg) _ rfl
      have hd := (overKer D).map_aeval P z
      rw [e, map_zero, smul_eq_mul] at hd
      exact (mul_eq_zero.mp hd.symm).resolve_right hz
    rw [hc, aeval_C] at e
    exact hc.trans (by rw [show P.coeff 0 = 0 from Subtype.ext e, map_zero])

private lemma factorialKernel (z : B) (hz : D z ≠ 0)
    (hg : GenericGenerator (R := lndKer D) z) : FactoriallyClosed (lndKer D) := by
  let S := lndKer D
  have inj := transcendental_iff_injective.mp (transSlice D z hz)
  suffices ∀ x y : B, x*y ≠ 0 → x*y ∈ S → x ∈ S by
    intro x y h e
    exact ⟨this x y h e,this y x (by rwa [mul_comm]) (by rwa [mul_comm])⟩
  intro x y h e
  obtain ⟨d,hd,hP⟩ := hg x
  obtain ⟨f,hf,hQ⟩ := hg y
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hP hQ
  obtain ⟨P,hP⟩ := hP
  obtain ⟨Q,hQ⟩ := hQ
  change aeval z P = (d : B)*x at hP
  change aeval z Q = (f : B)*y at hQ
  let r : S := ⟨x*y,e⟩
  have he : P*Q = C (d*f*r) := by
    apply inj
    rw [map_mul,hP,hQ,aeval_C]
    change _ = (d : B)*(f : B)*(x*y)
    ring
  have hne : P*Q ≠ 0 := by
    rw [he]
    exact C_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd hf) (fun u => h (congrArg Subtype.val u)))
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hne
  have hdeg := congrArg natDegree he
  rw [natDegree_mul hp hq,natDegree_C] at hdeg
  rw [eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega),aeval_C] at hP
  have ht : D ((d : B)*x) = 0 := hP ▸ (show D (algebraMap S B (P.coeff 0)) = 0 from (P.coeff 0).property)
  rw [deriv_mul_ker D d.property] at ht
  exact (mul_eq_zero.mp ht).resolve_left (fun u => hd (Subtype.ext u))

private lemma relativeDegree (z : B) (hz : D z ≠ 0)
    (hgen : GenericGenerator (R := lndKer D) z) : Algebra.trdeg (lndKer D) B = 1 := by
  let S := lndKer D
  have hztr := transSlice D z hz
  let x : Unit → B := fun _ ↦ z
  let T := Algebra.adjoin S (Set.range x)
  have hi : AlgebraicIndependent S x := algebraicIndependent_unique_type_iff.mpr hztr
  have halg : Algebra.IsAlgebraic T B := by
    constructor
    intro a
    obtain ⟨d, hd, hda⟩ := hgen a
    let d' : T := ⟨algebraMap S B d, T.algebraMap_mem d⟩
    have hmem : algebraMap S B d * a ∈ T := by simpa [T, x, Set.range_const] using hda
    let a' : T := ⟨algebraMap S B d * a, hmem⟩
    refine ⟨C d' * X - C a', ?_, ?_⟩
    · intro he
      have he₁ := congrArg (fun P : T[X] ↦ P.coeff 1) he
      have he' : d' = 0 := by simpa using he₁
      exact hd (Subtype.ext (congrArg (fun q : T ↦ (q : B)) he'))
    · simp [d', a']
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  apply Cardinal.lift_injective.{0,0}
  simpa [x] using hb.lift_cardinalMk_eq_trdeg.symm

theorem injective_of_transcendental_image {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    {D : Type} [CommRing D] [Algebra k D] (f : R →ₐ[k] D)
    (hdeg : Algebra.trdeg k R = 1) {y : R} (hy : Transcendental k (f y)) :
    Function.Injective f := by
  have hyR : Transcendental k y := fun h ↦ hy (h.algHom f)
  have hi : AlgebraicIndependent k (fun _ : Unit ↦ y) := algebraicIndependent_unique_type_iff.mpr hyR
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hdeg])
  let S := Algebra.adjoin k (Set.range fun _ : Unit ↦ y)
  have hRange : Set.range (fun _ : Unit ↦ y) = ({y} : Set R) := Set.range_const
  have halg : Algebra.IsAlgebraic S R := hb.isAlgebraic
  have hS : Function.Injective (fun a : S ↦ f a.val) := by
    intro a b hab
    have ha : (a : R) ∈ (Polynomial.aeval (R := k) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, ← hRange]; exact a.property
    have hb' : (b : R) ∈ (Polynomial.aeval (R := k) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, ← hRange]; exact b.property
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb'
    change Polynomial.aeval (R := k) y p = a.val at hp
    change Polynomial.aeval (R := k) y q = b.val at hq
    apply Subtype.ext
    rw [← hp, ← hq]
    congr 1
    apply (transcendental_iff_injective.mp hy)
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hp, hq]
    exact hab
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨s, hs, hd⟩ := (halg.1 a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  have hz : f s.val = 0 := by simpa [ha] using (map_dvd f hd)
  exact hs (hS (by simpa using hz))


private lemma fibers [UniqueFactorizationMonoid B] (S : Subalgebra ℂ B)
    (hs : FactoriallyClosed S) (ht : Algebra.trdeg ℂ S = 1)
    (p : S) (hp : Prime p) (z : B) (F : S[X])
    (h : algebraMap S B p ∣ aeval z F) :
    C p ∣ F ∨ ∃ r : S, algebraMap S B p ∣ z - algebraMap S B r := by
  have hpB : Prime (p : B) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hs.irreducible_val hp.irreducible)
  let I := Ideal.span ({(p : B)} : Set B)
  have : I.IsPrime := (Ideal.span_singleton_prime hpB.ne_zero).mpr hpB
  let q := Ideal.Quotient.mkₐ ℂ I
  have zero (x : B) : q x = 0 ↔ algebraMap S B p ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have res (r : S) : ∃ c : ℂ, p ∣ r - algebraMap ℂ S c := by
    let f := q.comp S.val
    have ha : IsAlgebraic ℂ (f r) := by
      by_contra hn
      apply hp.ne_zero
      apply injective_of_transcendental_image f ht hn
      rw [map_zero]
      exact (zero _).mpr (dvd_refl _)
    obtain ⟨c,hc⟩ := scalar_of_algClosed_algebraic ha
    refine ⟨c,hs.dvd_iff.mp ((zero _).mp ?_)⟩
    change f (r - algebraMap ℂ S c) = 0
    rw [map_sub,f.commutes,hc,sub_self]
  have liftP (P : S[X]) : ∃ Q : ℂ[X], C p ∣ P - Q.map (algebraMap ℂ S) := by
    induction P using Polynomial.induction_on with
    | C r =>
      obtain ⟨c,hc⟩ := res r
      exact ⟨C c,by rw [map_C,← map_sub];exact map_dvd C hc⟩
    | add P Q hP hQ =>
      obtain ⟨u,hu⟩ := hP
      obtain ⟨v,hv⟩ := hQ
      exact ⟨u+v,by rw [Polynomial.map_add,add_sub_add_comm];exact dvd_add hu hv⟩
    | monomial n r ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*X,?_⟩
      rw [Polynomial.map_mul,map_X,pow_succ,← mul_assoc,← sub_mul]
      exact dvd_mul_of_dvd_left hu _
  obtain ⟨Q,hQ⟩ := liftP F
  by_cases h0 : Q = 0
  · left; simpa [h0] using hQ
  right
  have hv : IsAlgebraic ℂ (q z) := by
    refine ⟨Q,h0,?_⟩
    rw [aeval_algHom_apply,zero]
    have hd := map_dvd (aeval (R := S) z) hQ
    rw [aeval_C,map_sub,aeval_map_algebraMap] at hd
    exact (dvd_sub_right h).mp hd
  obtain ⟨c,hc⟩ := scalar_of_algClosed_algebraic hv
  refine ⟨algebraMap ℂ S c,(zero _).mp ?_⟩
  rw [map_sub,← IsScalarTower.algebraMap_apply ℂ S B,q.commutes,hc,sub_self]


/-- The remaining one-dimensional characterization. -/
def CurveCriterion : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra.FiniteType ℂ R], (∀ u : R, IsUnit u → ∃ c : ℂ, algebraMap ℂ R c = u) →
    Algebra.trdeg ℂ R = 1 → Nonempty (R ≃ₐ[ℂ] ℂ[X])

theorem plane_of_curve (curve : CurveCriterion) :
    OMA.R_zariski_cancellation_affine_three_space_R1_H1_R1.H2 := by
  intro B _ _ _ _ _ hu ht
  rintro ⟨D,b,hn,hb⟩
  obtain ⟨z,hz,hz'⟩ := localSlice D hn b hb
  let S := lndKer D
  have hg := generic D hn z hz hz'
  have hs : FactoriallyClosed S := factorialKernel D z hz hg
  have : UniqueFactorizationMonoid S := hs.factorial
  have hr : Algebra.trdeg S B = 1 := relativeDegree D z hz hg
  have htS : Algebra.trdeg ℂ S = 1 := by
    apply Cardinal.add_one_inj.mp
    rw [← hr, trdeg_add_eq, ht, hr]
    norm_num
  let a : S := ⟨D z,hz'⟩
  obtain ⟨w,hw⟩ := exists_generator_of_fiber_condition (overKer D).toLinearMap
    (overKer D).map_one_eq_zero ⟨a,z,fun h => hz (congrArg Subtype.val h),rfl,hg⟩
    (fun _ _ _ => hs.dvd_iff.mp) (fibers S hs htS)
  have hsurj : Function.Surjective (aeval (R := S) w) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
  have hnw : D w ≠ 0 := by
    intro he
    obtain ⟨P,hP⟩ := hsurj z
    apply hz
    change overKer D z = 0
    rw [← hP,Derivation.map_aeval,show overKer D w = 0 from he,smul_zero]
  let e : S[X] ≃ₐ[ℂ] B := (AlgEquiv.ofBijective (aeval (R := S) w)
    ⟨transcendental_iff_injective.mp (transSlice D w hnw),hsurj⟩).restrictScalars ℂ
  let r : B →ₐ[ℂ] S := ((aeval (R := S) (0 : S)).restrictScalars ℂ).comp e.symm.toAlgHom
  have : Algebra.FiniteType ℂ S :=
    Algebra.FiniteType.of_surjective r (fun x => ⟨e (C x),by simp [r]⟩)
  have huS : ∀ u : S, IsUnit u → ∃ c : ℂ, algebraMap ℂ S c = u := by
    intro u h
    obtain ⟨c,hc⟩ := hu _ (h.map S.val)
    exact ⟨c,Subtype.ext hc⟩
  obtain ⟨f⟩ := curve S huS htS
  let g := (MvPolynomial.finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))
  exact ⟨e.symm.trans ((Polynomial.mapAlgEquiv f).trans g.symm)⟩

section Curve
open IsDedekindDomain
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K : Type} [Field K] [Algebra ℂ K]

private lemma algebraicOver (ht : Algebra.trdeg ℂ K = 1) {x : K}
    (hx : Transcendental ℂ x) : Algebra.IsAlgebraic (Algebra.adjoin ℂ {x}) K := by
  have hi : AlgebraicIndependent ℂ (fun _ : Unit ↦ x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hb := hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [ht])
  have e : Set.range (fun _ : Unit ↦ x) = {x} := Set.range_const
  have h := hb.isAlgebraic
  rw [e] at h
  exact h

private lemma integralIn (V : ValuationSubring K)
    (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ V) {x y : K} (hx : x ∈ V)
    (hy : IsIntegral (Algebra.adjoin ℂ {x}) y) : y ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  apply (Subring.integralClosure_subring_le_iff (S := Algebra.adjoin ℂ {x})
    (T := V.toSubring)).mpr _ (show y ∈ integralClosure (Algebra.adjoin ℂ {x}) K from hy)
  intro z hz
  change z ∈ Algebra.adjoin ℂ {x} at hz
  induction hz using Algebra.adjoin_induction with
  | mem a ha => exact (show a = x from ha).symm ▸ hx
  | algebraMap c => exact hc c
  | add _ _ _ _ h₁ h₂ => exact V.toSubring.add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact V.toSubring.mul_mem h₁ h₂

-- Every valuation ring containing the constants contains either x or its inverse.
private lemma bothCharts {x y : K} (h : IsIntegral (Algebra.adjoin ℂ {x}) y)
    (h' : IsIntegral (Algebra.adjoin ℂ {x⁻¹}) y) : ∃ c : ℂ, algebraMap ℂ K c = y := by
  apply scalar_of_algClosed_algebraic
  suffices y ∈ (integralClosure ℂ K).toSubring from (show IsIntegral ℂ y from this).isAlgebraic
  by_contra he
  obtain ⟨V,hV,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn he
  have hc (c : ℂ) : algebraMap ℂ K c ∈ V := hV ((integralClosure ℂ K).algebraMap_mem c)
  apply hn
  exact (V.mem_or_inv_mem x).elim (fun hx => integralIn V hc hx h)
    (fun hx => integralIn V hc hx h')

private abbrev Place (L : Type) [Field L] := Valuation L (WithZero (Multiplicative ℤ))

-- On a single affine chart, only finitely many places are poles of the given generators.
private lemma chart [Algebra.EssFiniteType ℂ K] (ht : Algebra.trdeg ℂ K = 1)
    {x : K} (hx : Transcendental ℂ x) (s : Finset K) :
    ∃ W : Set (Place K), W.Finite ∧ (∀ v ∈ W, ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) ∧
      ∀ y ∈ Algebra.adjoin ℂ (s : Set K), (∀ v ∈ W, v y ≤ 1) →
        IsIntegral (Algebra.adjoin ℂ {x}) y := by
  classical
  let A := Algebra.adjoin ℂ {x}
  let F := IntermediateField.adjoin ℂ {x}
  let T := integralClosure A K
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (aeval (R := ℂ) x).rangeRestrict_surjective
  have : Algebra.IsAlgebraic A K := algebraicOver ht hx
  have : Algebra.IsAlgebraic F K :=
    Algebra.IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective A F)
  have : Algebra.EssFiniteType F K := .of_comp ℂ F K
  have : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsDedekindDomain T := integralClosure.isDedekindDomain A F K
  have : IsFractionRing T K := IsIntegralClosure.isFractionRing_of_finite_extension A F K T
  let U := ⋃ z ∈ s, HeightOneSpectrum.Support T z
  have hU : U.Finite := s.finite_toSet.biUnion fun z _ => HeightOneSpectrum.Support.finite T z
  let w : HeightOneSpectrum T → Place K := fun q => q.valuation K
  have hc (q : HeightOneSpectrum T) (c : ℂ) : w q (algebraMap ℂ K c) ≤ 1 :=
    q.valuation_le_one (algebraMap A T (algebraMap ℂ A c))
  refine ⟨w '' U, hU.image w, ?_, ?_⟩
  · rintro _ ⟨q,_,rfl⟩
    exact hc q
  intro y hy hv
  suffices y ∈ (algebraMap T K).range by
    obtain ⟨z,rfl⟩ := this
    exact z.property
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro q
  by_cases hq : q ∈ U
  · exact hv _ ⟨q,hq,rfl⟩
  change w q y ≤ 1
  clear hv
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    exact le_of_not_gt fun e => hq (Set.mem_iUnion₂.mpr ⟨z,hz,e⟩)
  | algebraMap c => exact hc q c
  | add a b _ _ ha hb => exact ((w q).map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]

omit [IsDomain R] in
private lemma existsTrans (ht : Algebra.trdeg ℂ R = 1) : ∃ x : R, Transcendental ℂ x := by
  by_contra! h
  have ha : Algebra.IsAlgebraic ℂ R := ⟨fun x => by
    by_contra hn
    exact h x hn⟩
  exact one_ne_zero (ht.symm.trans (trdeg_eq_zero_iff.mpr ha))

-- Combine the two charts to detect constants in the original affine ring.
omit [IsDomain R] in
private lemma places [Algebra.EssFiniteType ℂ K] [Algebra.FiniteType ℂ R]
    (i : R →ₐ[ℂ] K) (ht : Algebra.trdeg ℂ K = 1) :
    ∃ W : Set (Place K), W.Finite ∧ (∀ v ∈ W, ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1) ∧
      ∀ y : R, (∀ v ∈ W, v (i y) ≤ 1) → ∃ c : ℂ, algebraMap ℂ K c = i y := by
  classical
  obtain ⟨x,hx⟩ := existsTrans ht
  have hx' : Transcendental ℂ x⁻¹ := fun h => hx (by simpa using h.inv)
  obtain ⟨t,ht'⟩ := (Algebra.FiniteType.out (R := ℂ) (A := R))
  let s := t.image i
  have hmem (y : R) : i y ∈ Algebra.adjoin ℂ (s : Set K) := by
    have hl : (⊤ : Subalgebra ℂ R) ≤ (Algebra.adjoin ℂ (s : Set K)).comap i := by
      rw [← ht']
      apply Algebra.adjoin_le
      intro z hz
      exact Algebra.subset_adjoin (show i z ∈ (s : Set K) from Finset.mem_image_of_mem _ hz)
    exact hl (show y ∈ (⊤ : Subalgebra ℂ R) from trivial)
  obtain ⟨W,hW,hc,hw⟩ := chart ht hx s
  obtain ⟨U,hU,hd,hu⟩ := chart ht hx' s
  refine ⟨W ∪ U,hW.union hU,fun v hv => hv.elim (hc v) (hd v),fun y h =>
    bothCharts (hw (i y) (hmem y) fun v hv => h v (.inl hv))
      (hu (i y) (hmem y) fun v hv => h v (.inr hv))⟩

private lemma residue (ht : Algebra.trdeg ℂ R = 1) {b : R} (hb : Prime b)
    {a : R} (ha : ¬ b ∣ a) (y : R) : ∃ c : ℂ, b ∣ y - algebraMap ℂ R c * a := by
  let I := Ideal.span ({b} : Set R)
  have : I.IsPrime := (Ideal.span_singleton_prime hb.ne_zero).mpr hb
  let q := Ideal.Quotient.mkₐ ℂ I
  have zero (z : R) : q z = 0 ↔ b ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have res (z : R) : ∃ c : ℂ, algebraMap ℂ (R ⧸ I) c = q z := by
    apply scalar_of_algClosed_algebraic
    by_contra hn
    apply hb.ne_zero
    apply injective_of_transcendental_image q ht hn
    rw [map_zero]
    exact (zero _).mpr (dvd_refl _)
  obtain ⟨d,hd⟩ := res a
  obtain ⟨c,hc⟩ := res y
  have hd0 : d ≠ 0 := by
    intro e
    exact ha ((zero _).mp (by rw [← hd,e,map_zero]))
  refine ⟨c/d, (zero _).mp ?_⟩
  rw [map_sub,map_mul,q.commutes,← hd,← hc,← map_mul,div_mul_cancel₀ _ hd0,sub_self]

omit [IsDomain R] in
private lemma nonconstant (hu : ∀ u : R, IsUnit u → ∃ c : ℂ, algebraMap ℂ R c = u)
    {x : R} (hx : Transcendental ℂ x) (c : ℂ) :
    x - algebraMap ℂ R c ≠ 0 ∧ ¬ IsUnit (x - algebraMap ℂ R c) := by
  have h (d : ℂ) (e : x - algebraMap ℂ R c = algebraMap ℂ R d) : False := by
    apply hx
    rw [sub_eq_iff_eq_add.mp e,← map_add]
    exact (isIntegral_algebraMap).isAlgebraic
  refine ⟨fun e => h 0 (by rwa [map_zero]),fun e => ?_⟩
  obtain ⟨d,hd⟩ := hu _ e
  exact h d hd.symm

-- Choose prime divisors over distinct real scalars with equal values at all selected places.
omit [IsDomain R] in
private lemma pigeon [UniqueFactorizationMonoid R] (i : R →ₐ[ℂ] K)
    (hu : ∀ u : R, IsUnit u → ∃ c : ℂ, algebraMap ℂ R c = u)
    (ht : Algebra.trdeg ℂ R = 1) {W : Set (Place K)} (hW : W.Finite) :
    ∃ a b : R, Prime b ∧ ¬ b ∣ a ∧ ∀ v ∈ W, v (i a) = v (i b) := by
  classical
  obtain ⟨x,hx⟩ := existsTrans ht
  have hp (c : ℝ) : ∃ p : R, Prime p ∧ p ∣ x - algebraMap ℂ R (c : ℂ) := by
    obtain ⟨hn,hu'⟩ := nonconstant hu hx (c : ℂ)
    obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu' hn
    exact ⟨p,UniqueFactorizationMonoid.irreducible_iff_prime.mp hp,hd⟩
  choose p hprime hd using hp
  let f : ℝ → W → WithZero (Multiplicative ℤ) := fun c v => v.val (i (p c))
  have : Finite W := hW
  have : Countable (WithZero (Multiplicative ℤ)) := inferInstanceAs (Countable (Option ℤ))
  have hn : ¬ Function.Injective f := fun h => not_countable (α := ℝ) h.countable
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨c,d,e,ne⟩ := hn
  refine ⟨p c,p d,hprime d,?_,fun v hv => congrFun e ⟨v,hv⟩⟩
  intro h
  have hdv := dvd_sub (hd d) (h.trans (hd c))
  rw [sub_sub_sub_cancel_left,← map_sub] at hdv
  have hne : (c : ℂ) - d ≠ 0 := sub_ne_zero.mpr (fun e => ne (Complex.ofReal_injective e))
  exact (hprime d).not_isUnit (isUnit_of_dvd_unit hdv (hne.isUnit.map _))

omit [IsDomain R] in
private lemma clearPower (i : R →ₐ[ℂ] K) {b : R} {u : K} (a : R)
    (he : u * i b = i a) {z : K} (hz : z ∈ Algebra.adjoin ℂ {u}) :
    ∃ (n : ℕ) (r : R), z * i b ^ n = i r := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    change x = u at hx
    exact ⟨1,a,by rw [hx,pow_one,he]⟩
  | algebraMap c => exact ⟨0,algebraMap ℂ R c,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,r,hr⟩ := hx
    obtain ⟨m,s,hs⟩ := hy
    refine ⟨n+m,r*b^m+s*b^n,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,← hr,← hs,pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n,r,hr⟩ := hx
    obtain ⟨m,s,hs⟩ := hy
    refine ⟨n+m,r*s,?_⟩
    rw [map_mul,← hr,← hs,pow_add]
    ring

-- Cancel the leading term at b using the scalar residue of r modulo b.
private lemma lowerPole (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    (ht : Algebra.trdeg ℂ R = 1) (W : Set (Place K))
    (hc : ∀ v ∈ W, ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1)
    (hconst : ∀ y : R, (∀ v ∈ W, v (i y) ≤ 1) → ∃ c : ℂ, algebraMap ℂ K c = i y)
    {a b : R} (hb : Prime b) (ha : ¬ b ∣ a) {u : K} (he : u * i b = i a)
    (hv : ∀ v ∈ W, v u ≤ 1)
    (n : ℕ) (z : K) (r : R) (hr : z * i b ^ n = i r)
    (hz : ∀ v ∈ W, v z ≤ 1) : z ∈ Algebra.adjoin ℂ {u} := by
  let D := Algebra.adjoin ℂ {u}
  have hn := (map_ne_zero_iff i hi).mpr hb.ne_zero
  induction n generalizing z r with
  | zero =>
    rw [pow_zero,mul_one] at hr
    obtain ⟨c,h⟩ := hconst r (by rwa [← hr])
    rw [hr,← h]
    exact D.algebraMap_mem c
  | succ n ih =>
    obtain ⟨c,s,hs⟩ := residue ht hb (show ¬ b ∣ a^(n+1) from
      fun h => ha (hb.dvd_of_dvd_pow h)) r
    let t := algebraMap ℂ K c * u^(n+1)
    have ht' : t ∈ D := D.mul_mem (D.algebraMap_mem c)
      (D.pow_mem (Algebra.self_mem_adjoin_singleton ℂ u) _)
    have hsub : (z - t) * i b ^ n = i s := by
      apply mul_right_cancel₀ hn
      rw [mul_assoc,← pow_succ,sub_mul,hr]
      dsimp [t]
      rw [mul_assoc,← mul_pow,he,← i.commutes,← map_pow,← map_mul,← map_sub,hs,map_mul,mul_comm]
    have hbound (v : Place K) (h : v ∈ W) : v (z - t) ≤ 1 := by
      apply (v.map_sub _ _).trans
      apply max_le (hz v h)
      dsimp [t]
      rw [map_mul,map_pow]
      exact mul_le_one' (hc v h c) (pow_le_one₀ zero_le (hv v h))
    simpa using D.add_mem (ih _ s hsub hbound) ht'

-- An integral multiple over ℂ[u] is bounded at all selected places. Clearing powers of b
-- then puts it in the scope of the pole induction.
private lemma rational (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    (ht : Algebra.trdeg ℂ R = 1) (htK : Algebra.trdeg ℂ K = 1) (W : Set (Place K))
    (hc : ∀ v ∈ W, ∀ c : ℂ, v (algebraMap ℂ K c) ≤ 1)
    (hconst : ∀ y : R, (∀ v ∈ W, v (i y) ≤ 1) → ∃ c : ℂ, algebraMap ℂ K c = i y)
    {a b : R} (hb : Prime b) (ha : ¬ b ∣ a) {u : K} (he : u * i b = i a)
    (hv : ∀ v ∈ W, v u ≤ 1) (f : R) :
    i f ∈ IntermediateField.adjoin ℂ {u} := by
  have hu : Transcendental ℂ u := by
    intro h
    obtain ⟨c,hc'⟩ := scalar_of_algClosed_algebraic h
    apply ha
    refine ⟨algebraMap ℂ R c,hi ?_⟩
    rw [map_mul,i.commutes,hc',mul_comm,he]
  obtain ⟨d,hd,hd'⟩ := ((algebraicOver htK hu).1 (i f)).exists_integral_multiple
  rw [Algebra.smul_def] at hd'
  obtain ⟨n,r,hr⟩ := clearPower i a he d.property
  have h : (d.val * i f) * i b ^ n = i (r*f) := by rw [map_mul,← hr]; ring
  have hmem := lowerPole i hi ht W hc hconst hb ha he hv n _ _ h
    (fun v h => (v.mem_valuationSubring_iff _).mp
      (integralIn v.valuationSubring (hc v h) (hv v h) hd'))
  let E := IntermediateField.adjoin ℂ {u}
  have hl : Algebra.adjoin ℂ {u} ≤ E.toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin _ _
  have hn : d.val ≠ 0 := fun e => hd (Subtype.ext e)
  exact (show d.val * i f / d.val ∈ E from E.div_mem (hl hmem) (hl d.property)) |>
    fun h => by rwa [mul_div_cancel_left₀ _ hn] at h

omit [IsDomain R] in
private lemma unitForm (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    {a b : R} {u : K} (he : u * i b = i a) (c : ℂ)
    (hcop : IsCoprime (a - algebraMap ℂ R c * b) b)
    {z : K} {n m : ℕ} {r : R} (hr : z * i b ^ n = i r)
    (hz : (u - algebraMap ℂ K c) * z = i b ^ m) :
    IsUnit (a - algebraMap ℂ R c * b) := by
  apply (hcop.pow_right (n := m + (n+1))).isUnit_of_dvd
  refine ⟨r, hi ?_⟩
  rw [map_pow,map_mul,map_sub,map_mul,i.commutes,← he,← hr,pow_add,← hz,pow_succ]
  ring

-- A denominator root must cancel unless the corresponding linear form is a unit.
omit [IsDomain R] in
private lemma removeRoot (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    {a b : R} {u : K} (he : u * i b = i a)
    (hcop : ∀ c : ℂ, IsCoprime (a - algebraMap ℂ R c * b) b)
    (hnu : ∀ c : ℂ, ¬ IsUnit (a - algebraMap ℂ R c * b))
    (f : R) (P Q : ℂ[X]) (e : aeval u P * i f = aeval u Q) (c : ℂ)
    (hc : P.IsRoot c) : Q.IsRoot c := by
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hc
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := Q)
  rw [hp,map_mul,map_sub,aeval_X,aeval_C] at e
  have h := congrArg (aeval u) hq
  rw [map_sub,aeval_C,map_mul,map_sub,aeval_X,aeval_C] at h
  change Q.eval c = 0
  by_contra hn
  let d := (Q.eval c)⁻¹
  let z := (aeval u p * i f - aeval u q) * algebraMap ℂ K d
  have hz : (u - algebraMap ℂ K c) * z = i b ^ 0 := by
    dsimp [z,d]
    rw [← mul_assoc,mul_sub,← mul_assoc,e,← h,sub_sub_cancel,← map_mul,
      mul_inv_cancel₀ hn,map_one,pow_zero]
  obtain ⟨n,r,hr⟩ := clearPower i a he (aeval_mem_adjoin_singleton ℂ u (p := p))
  obtain ⟨m,s,hs⟩ := clearPower i a he (aeval_mem_adjoin_singleton ℂ u (p := q))
  apply hnu c
  apply unitForm i hi he c (hcop c) (n := n+m)
    (r := (r*f*b^m-s*b^n)*algebraMap ℂ R d) _ hz
  simp only [map_mul,map_sub,map_pow,i.commutes,← hr,← hs,pow_add]
  dsimp [z]
  ring

-- Cancel all linear factors of a denominator by induction on its degree.
omit [IsDomain R] in
private lemma regular (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    {a b : R} {u : K} (he : u * i b = i a)
    (hcop : ∀ c : ℂ, IsCoprime (a - algebraMap ℂ R c * b) b)
    (hnu : ∀ c : ℂ, ¬ IsUnit (a - algebraMap ℂ R c * b))
    (f : R) (hf : i f ∈ IntermediateField.adjoin ℂ {u}) :
    i f ∈ Algebra.adjoin ℂ {u} := by
  let D := Algebra.adjoin ℂ {u}
  obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hf
  by_cases h : y = 0
  · rw [e,h,div_zero]
    exact D.zero_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx hy
  obtain ⟨P,rfl⟩ := hy
  obtain ⟨Q,rfl⟩ := hx
  change i f = aeval u Q / aeval u P at e
  have h' : aeval u P ≠ 0 := h
  clear h
  rename' h' => h
  have eq : aeval u P * i f = aeval u Q := by rw [mul_comm,e,div_mul_cancel₀ _ h]
  clear e
  induction nd : P.natDegree using Nat.strong_induction_on generalizing P Q with
  | h n ih =>
    by_cases hd : P.degree = 0
    · rw [eq_C_of_degree_eq_zero hd,aeval_C] at eq h
      have h0 : P.coeff 0 ≠ 0 := fun h' => h (by rw [h',map_zero])
      have eh : i f = algebraMap ℂ K (P.coeff 0)⁻¹ * aeval u Q := by
        rw [← eq,← mul_assoc,← map_mul,inv_mul_cancel₀ h0,map_one,one_mul]
      rw [eh]
      exact D.mul_mem (D.algebraMap_mem _) (aeval_mem_adjoin_singleton ℂ u)
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_root P hd
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (removeRoot i hi he hcop hnu f P Q eq c hc)
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hc
    rw [hp,map_mul] at h
    rw [hp,hq,map_mul,map_mul,mul_assoc] at eq
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    have hp0 : p ≠ 0 := fun h' => h₂ (by rw [h',map_zero])
    rw [hp,natDegree_mul (X_sub_C_ne_zero c) hp0,natDegree_X_sub_C] at nd
    exact ih p.natDegree (by omega) p q h₂ (mul_left_cancel₀ h₁ eq) rfl

private lemma transPrime {b : R} (hb : Prime b) : Transcendental ℂ b := by
  intro h
  obtain ⟨c,rfl⟩ := scalar_of_algClosed_algebraic h
  have hc : c ≠ 0 := fun e => hb.ne_zero (by rw [e,map_zero])
  exact hb.not_isUnit (hc.isUnit.map _)

-- If every form were a nonunit, b would be a polynomial in u. Any root of this
-- nonconstant polynomial would then give a form dividing a power of b, a contradiction.
private lemma findUnit (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    (ht : Algebra.trdeg ℂ R = 1) {a b : R} (hb : Prime b) (ha : ¬ b ∣ a)
    {u : K} (he : u * i b = i a) (hf : i b ∈ IntermediateField.adjoin ℂ {u}) :
    ∃ c : ℂ, IsUnit (a - algebraMap ℂ R c * b) := by
  have cop (c : ℂ) : IsCoprime (a - algebraMap ℂ R c * b) b := by
    have h : ¬ b ∣ a - algebraMap ℂ R c * b :=
      fun hd => ha ((dvd_sub_left (dvd_mul_left b (algebraMap ℂ R c))).mp hd)
    obtain ⟨d,s,hs⟩ := residue ht hb h 1
    exact ⟨algebraMap ℂ R d,s,by rw [mul_comm s,← hs]; ring⟩
  by_contra! hn
  have h := regular i hi he cop hn b hf
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨P,hP⟩ := h
  change aeval u P = i b at hP
  have hd : P.degree ≠ 0 := by
    intro hd
    rw [eq_C_of_degree_eq_zero hd,aeval_C,← i.commutes] at hP
    apply transPrime hb
    rw [← hi hP]
    exact isIntegral_algebraMap.isAlgebraic
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root P hd
  obtain ⟨p,rfl⟩ := dvd_iff_isRoot.mpr hc
  rw [map_mul,map_sub,aeval_X,aeval_C] at hP
  obtain ⟨n,r,hr⟩ := clearPower i a he
    (show aeval u p ∈ Algebra.adjoin ℂ {u} from aeval_mem_adjoin_singleton ℂ u)
  exact hn c (unitForm i hi he c (cop c) hr (m := 1) (by rwa [pow_one]))

-- A constant unit a − cb makes u a rational function of b. Apply cancellation again
-- to b itself, since each b − c is a nonunit.
private lemma finishCurve (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    (hu : ∀ u : R, IsUnit u → ∃ c : ℂ, algebraMap ℂ R c = u)
    {a b : R} (hb : Prime b) {u : K} (he : u * i b = i a)
    (hunit : ∃ c : ℂ, IsUnit (a - algebraMap ℂ R c * b))
    (hf : ∀ f : R, i f ∈ IntermediateField.adjoin ℂ {u}) :
    Nonempty (R ≃ₐ[ℂ] ℂ[X]) := by
  obtain ⟨c,hc⟩ := hunit
  obtain ⟨d,hd⟩ := hu _ hc
  let E := IntermediateField.adjoin ℂ {i b}
  have hle : IntermediateField.adjoin ℂ {u} ≤ E := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have hne := (map_ne_zero_iff i hi).mpr hb.ne_zero
    have h : u = algebraMap ℂ K c + algebraMap ℂ K d / i b := by
      apply mul_right_cancel₀ hne
      rw [he,add_mul,div_mul_cancel₀ _ hne,← i.commutes,← i.commutes,hd,map_sub,map_mul]
      ring
    rw [h]
    exact E.add_mem (E.algebraMap_mem _) (E.div_mem (E.algebraMap_mem _)
      (IntermediateField.mem_adjoin_simple_self _ _))
  have surj : Function.Surjective (aeval (R := ℂ) b) := by
    intro f
    have h := regular i hi (a := b) (b := 1) (u := i b) (by simp)
      (fun c => ⟨0,1,by simp⟩)
      (fun c => by rw [mul_one]; exact (nonconstant hu (transPrime hb) c).2)
      f (hle (hf f))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨P,hP⟩ := h
    exact ⟨P,hi (by rw [← aeval_algHom_apply]; exact hP)⟩
  exact ⟨(AlgEquiv.ofBijective (aeval (R := ℂ) b)
    ⟨transcendental_iff_injective.mp (transPrime hb),surj⟩).symm⟩

private lemma curveInField [Algebra.EssFiniteType ℂ K] [Algebra.FiniteType ℂ R]
    [UniqueFactorizationMonoid R] (i : R →ₐ[ℂ] K) (hi : Function.Injective i)
    (hu : ∀ u : R, IsUnit u → ∃ c : ℂ, algebraMap ℂ R c = u)
    (ht : Algebra.trdeg ℂ R = 1) (htK : Algebra.trdeg ℂ K = 1) :
    Nonempty (R ≃ₐ[ℂ] ℂ[X]) := by
  obtain ⟨W,hW,hc,hconst⟩ := places i htK
  obtain ⟨a,b,hb,ha,hval⟩ := pigeon i hu ht hW
  let u := i a / i b
  have hn := (map_ne_zero_iff i hi).mpr hb.ne_zero
  have he : u * i b = i a := div_mul_cancel₀ _ hn
  have hv (v : Place K) (h : v ∈ W) : v u ≤ 1 := by
    dsimp [u]
    rw [v.map_div,hval v h,div_self ((v.ne_zero_iff).mpr hn)]
  have hf := rational i hi ht htK W hc hconst hb ha he hv
  exact finishCurve i hi hu hb he (findUnit i hi ht hb ha he (hf b)) hf

end Curve

theorem curveCriterion : CurveCriterion := by
  intro R _ _ _ _ _ hu ht
  let K := FractionRing R
  have htK : Algebra.trdeg ℂ K = 1 := by
    rw [← trdeg_add_eq ℂ R,ht,trdeg_eq_zero_iff.mpr
      (IsLocalization.isAlgebraic K (nonZeroDivisors R)),add_zero]
  exact curveInField (Algebra.algHom ℂ R K) (IsFractionRing.injective R K) hu ht htK

end OMA.AstraPlane

theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R1_H1_R1.H2 :=
  OMA.AstraPlane.plane_of_curve OMA.AstraPlane.curveCriterion
