import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

open CategoryTheory CategoryTheory.Abelian

-- Credit: @bigdegenenergy

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

open OMA.S_mo_289562

open CategoryTheory.Limits

namespace DegreeCompletion

noncomputable section

open PowerSeries

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]

/-- Series whose coefficient in degree i belongs to the homogeneous group A i. -/
private def completion : Subring (PowerSeries R) where
  carrier := {f | ∀ i : ℕ, coeff i f ∈ A i}
  one_mem' := by
    intro i
    cases i with
    | zero => rw [coeff_zero_one]; exact SetLike.GradedOne.one_mem
    | succ i => simp [coeff_one]
  mul_mem' := by
    intro f g hf hg i
    rw [coeff_mul]
    refine (A i).sum_mem ?_
    intro p hp
    obtain ⟨j, k⟩ := p
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst i
    exact SetLike.GradedMul.mul_mem (hf j) (hg k)
  zero_mem' := by intro i; simpa using (A i).zero_mem
  add_mem' := by
    intro f g hf hg i
    rw [map_add]
    exact (A i).add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    rw [map_neg]
    exact (A i).neg_mem (hf i)

private def constant : completion A →+* A 0 :=
  ((PowerSeries.constantCoeff (R := R)).comp (completion A).subtype).codRestrict
    (SetLike.GradeZero.subsemiring A) (fun f ↦ by
      change constantCoeff (f : PowerSeries R) ∈ A 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact f.2 0)

lemma constant_surjective : Function.Surjective (constant A) := by
  intro x
  refine ⟨⟨C (x : R), ?_⟩, ?_⟩
  · intro i
    cases i with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using x.2
    | succ i => simp
  · apply Subtype.ext
    exact constantCoeff_C (x : R)

private lemma inverse_mem (f : completion A) :
    PowerSeries.invOfUnit (f : PowerSeries R) 1 ∈ completion A := by
  change ∀ i : ℕ, coeff i (invOfUnit (f : PowerSeries R) 1) ∈ A i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [coeff_invOfUnit]
    by_cases hi : i = 0
    · subst i
      simp only [if_true, inv_one, Units.val_one]
      exact SetLike.GradedOne.one_mem
    · simp only [hi, if_false, inv_one, Units.val_one, neg_mul, one_mul]
      apply (A i).neg_mem
      refine (A i).sum_mem ?_
      intro p hp
      obtain ⟨j, k⟩ := p
      have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hk : k < i
      · rw [if_pos hk, ← heq]
        exact SetLike.GradedMul.mul_mem (f.2 j) (ih k hk)
      · rw [if_neg hk]
        exact (A i).zero_mem

private lemma isUnit_of_constant_eq_one (f : completion A) (h : constant A f = 1) :
    IsUnit f := by
  have h' : PowerSeries.constantCoeff (f : PowerSeries R) = ↑(1 : Rˣ) :=
    congrArg Subtype.val h
  let g : completion A := ⟨invOfUnit (f : PowerSeries R) 1, inverse_mem A f⟩
  exact ⟨⟨f, g, Subtype.ext (mul_invOfUnit _ _ h'), Subtype.ext (invOfUnit_mul _ _ h')⟩, rfl⟩

lemma ker_constant_le_jacobson : RingHom.ker (constant A) ≤ Ring.jacobson (completion A) := by
  intro f hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra hn
  obtain ⟨r, i, hi, hri⟩ := hI.exists_inv hn
  have he : i = 1 - r * f := by
    have hh := congrArg (fun x => x - r * f) hri
    simpa [add_sub_cancel_left] using hh
  rw [he] at hi
  have hconst : constant A (1 - r * f) = 1 := by
    rw [map_sub, map_mul, RingHom.mem_ker.mp hf, mul_zero, map_one, sub_zero]
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hi (isUnit_of_constant_eq_one A _ hconst))

private def completionResidue : completion A →+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (constant A)

lemma completionResidue_surjective : Function.Surjective (completionResidue A) :=
  Ideal.Quotient.mk_surjective.comp (constant_surjective A)

lemma ker_completionResidue : RingHom.ker (completionResidue A) =
    Ring.jacobson (completion A) := by
  let _ : RingHomSurjective (constant A) := ⟨constant_surjective A⟩
  change Ideal.comap (constant A) (RingHom.ker (Ideal.Quotient.mk (Ring.jacobson (A 0)))) = _
  rw [Ideal.mk_ker]
  exact Module.comap_jacobson_of_ker_le (f := (constant A).toSemilinearMap)
    (constant_surjective A) (ker_constant_le_jacobson A)

private def completionResidueEquiv :
    (completion A ⧸ Ring.jacobson (completion A)) ≃+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.quotEquivOfEq (ker_completionResidue A).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completionResidue_surjective A))

lemma semilocal_completion [IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0))] :
    IsSemisimpleRing (completion A ⧸ Ring.jacobson (completion A)) :=
  (completionResidueEquiv A).symm.isSemisimpleRing


private def homogeneousSeries (i : ℕ) : A i →+ completion A where
  toFun x := ⟨monomial i (x : R), fun j => by
    by_cases h : j = i
    · subst j
      simpa [coeff_monomial_same] using x.2
    · simp [coeff_monomial, h]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (monomial i) (x : R) (y : R))

private def homogeneousSum : (DirectSum ℕ fun i => ↥(A i)) →+* completion A :=
  DirectSum.toSemiring (homogeneousSeries A)
    (Subtype.ext (by
      apply PowerSeries.ext
      intro n
      change coeff n (monomial 0 (1 : R)) = coeff n 1
      rw [coeff_monomial, coeff_one]))
    (fun a b => Subtype.ext (monomial_mul_monomial _ _ _ _).symm)

private def includeRing : R →+* completion A :=
  (homogeneousSum A).comp (DirectSum.decomposeRingEquiv A).toRingHom

@[simp]
lemma coeff_includeRing (r : R) (i : ℕ) :
    coeff i (includeRing A r : PowerSeries R) = (DirectSum.decompose A r i : R) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ r
  · simp
  · intro j x
    have he : includeRing A (x : R) =
        homogeneousSum A (DirectSum.of (fun j => ↥(A j)) j x) := by
      change homogeneousSum A (DirectSum.decompose A (x : R)) = _
      rw [DirectSum.decompose_coe]
    rw [he, homogeneousSum, DirectSum.toSemiring_of]
    change coeff i (monomial j (x : R)) = _
    by_cases h : i = j
    · subst i
      simp [coeff_monomial_same, DirectSum.of_eq_same]
    · rw [coeff_monomial, if_neg h, DirectSum.decompose_of_mem_ne A x.2 (Ne.symm h)]
  · intro x y hx hy
    rw [map_add, Subring.coe_add, map_add, hx, hy, DirectSum.decompose_add]
    rfl

lemma includeRing_injective : Function.Injective (includeRing A) := by
  intro x y h
  apply (DirectSum.decompose A).injective
  ext i
  simpa only [coeff_includeRing] using congrArg (fun f : completion A => coeff i (f : PowerSeries R)) h

@[simp]
lemma constant_includeRing (r : R) : constant A (includeRing A r) = GradedRing.projZeroRingHom' A r := by
  apply Subtype.ext
  change constantCoeff (includeRing A r : PowerSeries R) = (DirectSum.decompose A r 0 : R)
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_includeRing]


private abbrev c (f : completion A) (i : ℕ) : R := coeff i (f : PowerSeries R)

private lemma coeff_monomial_mul' (f : PowerSeries R) (a : R) (d k : ℕ) :
    coeff k (monomial d a * f) = if d ≤ k then a * coeff (k - d) f else 0 := by
  classical
  rw [coeff_mul]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single (d, k - d)]
    · simp [coeff_monomial_same]
    · intro p hp hpne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hfst : p.1 ≠ d := fun he => hpne (Prod.ext he (by omega))
      simp [coeff_monomial, hfst]
    · exact fun hh => (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hfst : p.1 ≠ d := by omega
    simp [coeff_monomial, hfst]

private def lowestTerms (I : Ideal (completion A)) : Set R :=
  {a | ∃ f ∈ I, ∃ d : ℕ, (∀ k < d, c A f k = 0) ∧ c A f d = a}

private lemma finiteLowestTerms [IsNoetherianRing R] (I : Ideal (completion A)) :
    ∃ (m : ℕ) (f : Fin m → completion A) (d : Fin m → ℕ),
      (∀ i, f i ∈ I) ∧
      (∀ i k, k < d i → c A (f i) k = 0) ∧
      Ideal.span (lowestTerms A I) = Ideal.span (Set.range fun i => c A (f i) (d i)) := by
  classical
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg R).mp inferInstance (Ideal.span (lowestTerms A I))
  have hs' : (s : Set R) ⊆ Submodule.span R (lowestTerms A I) := by
    change (s : Set R) ⊆ Ideal.span (lowestTerms A I)
    rw [← hs]
    exact Submodule.subset_span
  obtain ⟨t, hts, hst⟩ := Submodule.subset_span_finite_of_subset_span hs'
  let e := (Fintype.equivFin {x : R // x ∈ t}).symm
  have hterm : ∀ j, (e j : R) ∈ lowestTerms A I := fun j => hts (e j).2
  choose f hf d hzero hc using hterm
  refine ⟨_, f, d, hf, hzero, ?_⟩
  have hct : Set.range (fun i => c A (f i) (d i)) = (t : Set R) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      simpa [hc j] using (e j).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      dsimp only
      rw [hc, e.apply_symm_apply]
  rw [hct]
  exact le_antisymm (hs ▸ Submodule.span_le.mpr hst) (Ideal.span_mono hts)

private lemma splitCoefficient {m : ℕ} (f : Fin m → completion A) (d : Fin m → ℕ)
    (q : R) (n : ℕ) (hq : q ∈ A n)
    (h : q ∈ Ideal.span (Set.range fun i => c A (f i) (d i))) :
    ∃ a : Fin m → R,
      (∀ i, a i ∈ A (n - d i)) ∧
      (∀ i, n < d i → a i = 0) ∧
      ∑ i, a i * c A (f i) (d i) = q := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let a : Fin m → R := fun i => if d i ≤ n then DirectSum.decompose A (b i) (n - d i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : d i ≤ n
    · simpa only [a, if_pos hi] using (DirectSum.decompose A (b i) (n - d i)).2
    · simp [a, hi]
  · intro i hi
    simp [a, Nat.not_le.mpr hi]
  · have eqn := congrArg (GradedRing.proj A n) hb
    rw [map_sum, GradedRing.proj_apply, DirectSum.decompose_of_mem_same A hq] at eqn
    rw [← eqn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [GradedRing.proj_apply, a]
    by_cases hi : d i ≤ n
    · rw [if_pos hi]
      exact (DirectSum.coe_decompose_mul_of_right_mem_of_le A ((f i).2 (d i)) hi).symm
    · rw [if_neg hi, zero_mul]
      exact (DirectSum.coe_decompose_mul_of_right_mem_of_not_le A ((f i).2 (d i)) hi).symm


private lemma partialSeriesCoeff (d n k : ℕ) (a : ℕ → R)
    (hz : ∀ j < d, a j = 0) (hk : k + d < n) :
    coeff k (∑ j ∈ Finset.range n, monomial (j - d) (a j)) = a (k + d) := by
  rw [map_sum, Finset.sum_eq_single (k + d)]
  · rw [show k + d - d = k by omega, coeff_monomial_same]
  · intro j _ hj
    by_cases h : j < d
    · simp [hz j h]
    · have hp : k ≠ j - d := by omega
      simp [coeff_monomial, hp]
  · simp [hk]

private lemma coeff_mul_partial (f : completion A) (d k : ℕ)
    (hf : ∀ j < d, c A f j = 0) (a : ℕ → R) (ha : ∀ j < d, a j = 0) :
    coeff k ((∑ j ∈ Finset.range (k + 1), monomial (j - d) (a j)) * (f : PowerSeries R)) =
      coeff k (PowerSeries.mk (fun j => a (j + d)) * (f : PowerSeries R)) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h : p.2 < d
  · simp only [hf p.2 h, mul_zero]
  · rw [partialSeriesCoeff d (k + 1) p.1 a ha (by omega), coeff_mk]

private theorem generatedByLowestTerms {m : ℕ} (I : Ideal (completion A))
    (f : Fin m → completion A) (d : Fin m → ℕ) (hf : ∀ i, f i ∈ I)
    (hzero : ∀ i k, k < d i → c A (f i) k = 0)
    (hspan : Ideal.span (lowestTerms A I) = Ideal.span (Set.range fun i => c A (f i) (d i))) :
    Ideal.span (Set.range f) = I := by
  classical
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)) ?_
  intro g hg
  let Low (n : ℕ) := {v : I // ∀ k < n, c A v.1 k = 0}
  have hchoice (n : ℕ) (z : Low n) :
      ∃ a : Fin m → R,
        (∀ i, a i ∈ A (n - d i)) ∧ (∀ i, n < d i → a i = 0) ∧
          ∑ i, a i * c A (f i) (d i) = c A z.1.1 n := by
    apply splitCoefficient A f d _ n (z.1.1.2 n)
    rw [← hspan]
    exact Ideal.subset_span ⟨z.1.1, z.1.2, n, z.2, rfl⟩
  choose a ha haz has using hchoice
  let correction (n : ℕ) (z : Low n) : completion A :=
    ∑ i, homogeneousSeries A (n - d i) ⟨a n z i, ha n z i⟩ * f i
  have corrMem (n : ℕ) (z : Low n) : correction n z ∈ I :=
    I.sum_mem (fun i _ => I.mul_mem_left _ (hf i))
  have corrCoeff (n : ℕ) (z : Low n) (k : ℕ) (hk : k ≤ n) :
      c A (correction n z) k = if k = n then c A z.1.1 n else 0 := by
    change coeff k (((correction n z) : completion A) : PowerSeries R) = _
    unfold correction
    rw [← Subring.coe_subtype, map_sum, map_sum]
    simp only [Subring.coe_subtype, Subring.coe_mul]
    change (∑ i, coeff k (monomial (n - d i) (a n z i) * (f i : PowerSeries R))) = _
    simp only [coeff_monomial_mul']
    by_cases heq : k = n
    · subst k
      rw [if_pos rfl, ← has n z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (by omega : n - d i ≤ n)]
      by_cases hi : d i ≤ n
      · rw [show n - (n - d i) = d i by omega]
      · simp [haz n z i (by omega : n < d i)]
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · by_cases hi : d i ≤ n
        · have hkd : k - (n - d i) < d i := by omega
          change a n z i * c A (f i) (k - (n - d i)) = 0
          rw [hzero i _ hkd, mul_zero]
        · simp [haz n z i (by omega : n < d i)]
      · rfl
  let truncStep (n : ℕ) (z : Low n) : Low (n + 1) :=
    ⟨⟨z.1.1 - correction n z, I.sub_mem z.1.2 (corrMem n z)⟩, fun k hk => by
      change c A (z.1.1 - correction n z) k = 0
      have hs : c A (z.1.1 - correction n z) k = c A z.1.1 k - c A (correction n z) k :=
        map_sub (coeff k) (z.1.1 : PowerSeries R) (correction n z : PowerSeries R)
      rw [hs, corrCoeff n z k (by omega : k ≤ n)]
      by_cases he : k = n
      · subst k; simp
      · rw [if_neg he, z.2 k (by omega), sub_zero]⟩
  let residual : ∀ n, Low n := fun n =>
    Nat.rec (motive := Low) ⟨⟨g, hg⟩, fun k hk => (Nat.not_lt_zero k hk).elim⟩ truncStep n
  let b (i : Fin m) : completion A :=
    ⟨PowerSeries.mk (fun j => a (j + d i) (residual (j + d i)) i), fun j => by
      rw [coeff_mk]
      simpa using ha (j + d i) (residual (j + d i)) i⟩
  have telescoping (n : ℕ) :
      g = (residual n).1.1 + ∑ j ∈ Finset.range n, correction j (residual j) := by
    induction n with
    | zero => simp [residual]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, add_right_comm]
      change g = ((residual n).1.1 - correction n (residual n) +
        correction n (residual n)) + ∑ j ∈ Finset.range n, correction j (residual j)
      rw [sub_add_cancel]
      exact ih
  have eq_sum : g = ∑ i, b i * f i := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro k
    have hcoef := congrArg (fun u : completion A => c A u k) (telescoping (k + 1))
    have hres : c A (residual (k + 1)).1.1 k = 0 := (residual (k + 1)).2 k (Nat.lt_succ_self _)
    change c A g k = c A (∑ i, b i * f i) k
    conv_lhs => rw [hcoef]
    have hadd (x y : completion A) : c A (x + y) k = c A x k + c A y k :=
      map_add (coeff k) (x : PowerSeries R) (y : PowerSeries R)
    rw [hadd, hres, zero_add]
    simp only [correction]
    rw [Finset.sum_comm]
    change ((coeff k).toAddMonoidHom.comp (completion A).subtype.toAddMonoidHom) (∑ i, _) =
      ((coeff k).toAddMonoidHom.comp (completion A).subtype.toAddMonoidHom) (∑ i, _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change coeff k (((∑ j ∈ Finset.range (k + 1), _) : completion A) : PowerSeries R) = _
    rw [← Subring.coe_subtype, map_sum]
    simp only [Subring.coe_subtype, Subring.coe_mul, ← Finset.sum_mul]
    change coeff k ((∑ j ∈ Finset.range (k + 1),
      monomial (j - d i) (a j (residual j) i)) * (f i : PowerSeries R)) =
        coeff k (PowerSeries.mk (fun j => a (j + d i) (residual (j + d i)) i) *
          (f i : PowerSeries R))
    exact coeff_mul_partial A (f i) (d i) k (hzero i)
      (fun j => a j (residual j) i) (fun j hj => haz j (residual j) i hj)
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨b, eq_sum.symm⟩

theorem isNoetherianRing_completion [IsNoetherianRing R] :
    IsNoetherianRing (completion A) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨m, f, d, hf, hz, hs⟩ := finiteLowestTerms A I
  exact Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨m, f, generatedByLowestTerms A I f d hf hz hs⟩


private def oppositeGrade (i : ℕ) : AddSubgroup Rᵐᵒᵖ :=
  (A i).comap (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom

private def oppositeGradeEquiv (i : ℕ) : A i ≃+ oppositeGrade A i where
  toFun x := ⟨MulOpposite.op x.1, x.2⟩
  invFun x := ⟨x.1.unop, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance gradedRingOppositeGrade : GradedRing (oppositeGrade A) where
  one_mem := show (1 : R) ∈ A 0 from SetLike.GradedOne.one_mem
  mul_mem {i j} {x y} hx hy := by
    change y.unop * x.unop ∈ A (i + j)
    rw [Nat.add_comm i j]
    exact SetLike.GradedMul.mul_mem (show y.unop ∈ A j from hy) (show x.unop ∈ A i from hx)
  toDecomposition := by
    let e := DirectSum.congrAddEquiv (oppositeGradeEquiv A)
    let f := e.toAddMonoidHom.comp ((DirectSum.decomposeAddEquiv A).toAddMonoidHom.comp
      (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)
    have he : (DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom =
        (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply]
      change DirectSum.coeAddMonoidHom (oppositeGrade A)
          (DirectSum.map (fun j => (oppositeGradeEquiv A j).toAddMonoidHom) (DirectSum.of (fun j => ↥(A j)) i a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    have hreal : ∀ x : Rᵐᵒᵖ, DirectSum.coeAddMonoidHom (oppositeGrade A) (f x) = x := by
      intro x
      change ((DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom)
          (DirectSum.decompose A x.unop) = x
      rw [he]
      exact congrArg MulOpposite.op ((DirectSum.decompose A).left_inv x.unop)
    refine DirectSum.Decomposition.ofAddHom (oppositeGrade A) f (AddMonoidHom.ext hreal) ?_
    apply AddMonoidHom.ext
    intro x
    have hf : Function.Surjective f :=
      (e.surjective.comp (DirectSum.decompose A).surjective).comp MulOpposite.opEquiv.symm.surjective
    obtain ⟨t, rfl⟩ := hf x
    change f (DirectSum.coeAddMonoidHom (oppositeGrade A) (f t)) = f t
    rw [hreal]

@[simp]
lemma proj_oppositeGrade (q : ℕ) (x : R) :
    GradedRing.proj (oppositeGrade A) q (MulOpposite.op x) =
      MulOpposite.op (GradedRing.proj A q x) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ x
  · simp
  · intro j a
    have ha : MulOpposite.op (a : R) ∈ oppositeGrade A j := a.2
    simp only [GradedRing.proj_apply]
    by_cases h : j = q
    · subst j
      rw [DirectSum.decompose_of_mem_same _ ha, DirectSum.decompose_of_mem_same A a.2]
    · rw [DirectSum.decompose_of_mem_ne _ ha h, DirectSum.decompose_of_mem_ne A a.2 h]
      rfl
  · intro a b ha hb
    rw [MulOpposite.op_add, map_add, ha, hb, map_add, MulOpposite.op_add]

private def oppositeCompletionEquiv : completion (oppositeGrade A) ≃+* (completion A)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨PowerSeries.mk (fun i => (c (oppositeGrade A) f i).unop), by
    intro i
    rw [coeff_mk]
    exact f.2 i⟩
  invFun f := ⟨PowerSeries.mk (fun i => MulOpposite.op (c A f.unop i)), by
    intro i
    rw [coeff_mk]
    exact f.unop.2 i⟩
  left_inv f := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op, MulOpposite.op_unop]
  right_inv f := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op, MulOpposite.op_unop]
  map_add' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f + g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop) +
        PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop))
    simp only [coeff_mk, c, Subring.coe_add, map_add, MulOpposite.unop_add]
  map_mul' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f * g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop) *
        PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop))
    simp only [coeff_mk, c, Subring.coe_mul, coeff_mul]
    change (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, _) = _
    rw [map_sum]
    simp only [MulOpposite.opAddEquiv_symm_apply, MulOpposite.unop_mul]
    exact Finset.Nat.sum_antidiagonal_swap (f := fun p =>
      (c (oppositeGrade A) g p.1).unop * (c (oppositeGrade A) f p.2).unop)

theorem isNoetherianRing_op_completion [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing (completion A)ᵐᵒᵖ := by
  letI := isNoetherianRing_completion (oppositeGrade A)
  exact isNoetherianRing_of_ringEquiv _ (oppositeCompletionEquiv A)

end

end DegreeCompletion

private lemma projDim_le_iff (R : Type) [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)


private theorem finitePiPd (R : Type) [Ring R] {ι : Type} [Fintype ι]
    (F : ι → ModuleCat.{0} R) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLE (F i) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (∀ i, F i)) n := by
  letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  refine @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (ModuleCat.biproductIsoPi F) (n + 1) ?_
  apply HasProjectiveDimensionLT.mk
  intro k hk N e
  let eqv := Ext.biproductAddEquiv (biproduct.isBilimit F) N k
  apply eqv.injective
  rw [map_zero]
  funext i
  letI := h i
  exact (eqv e i).eq_zero_of_hasProjectiveDimensionLT (n + 1) hk

private theorem semisimplePd (R D : Type) [Ring R] [Ring D] [IsSemisimpleRing D]
    (f : R →+* D) (hf : Function.Surjective f) (n : ℕ)
    (h : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) :
    letI : Module R D := Module.compHom D f
    projDim R (ModuleCat.of R D) ≤ (n : ℕ∞) := by
  letI : Module R D := Module.compHom D f
  letI : RingHomSurjective f := ⟨hf⟩
  obtain ⟨m, V, e, hV⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp D D
  letI (i : Fin m) : Module R (V i) := Module.compHom (V i) f
  let F (i : Fin m) : ModuleCat.{0} R := ModuleCat.of R (V i)
  have hF (i : Fin m) : HasProjectiveDimensionLE (F i) n := by
    let l : (V i) →ₛₗ[f] (V i) :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    letI : IsSimpleModule R (V i) :=
      (l.isSimpleModule_iff_of_bijective Function.bijective_id).2 (hV i)
    exact (projDim_le_iff R (F i) n).1 (h (V i))
  let eD : D ≃ₗ[D] (∀ i : Fin m, V i) :=
    e.trans DFinsupp.linearEquivFunOnFintype
  let eR : D ≃ₗ[R] (∀ i : Fin m, V i) :=
    { toAddEquiv := eD.toAddEquiv, map_smul' := fun r x ↦ eD.map_smul (f r) x }
  letI := finitePiPd R F n hF
  exact (projDim_le_iff R _ n).2
    (hasProjectiveDimensionLT_of_iso eR.symm.toModuleIso (n + 1))

/-- The degree-zero semisimple quotient, regarded as a left module over the graded ring. -/
private def residue (R : Type) [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] : ModuleCat.{0} R :=
  let f := (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (GradedRing.projZeroRingHom' A)
  letI := Module.compHom (A 0 ⧸ Ring.jacobson (A 0)) f
  ModuleCat.of R (A 0 ⧸ Ring.jacobson (A 0))

/-- A homogeneous right ideal is closed under every homogeneous projection. -/
private def HomogeneousRight {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) : Prop :=
  ∀ x ∈ J, ∀ i : ℕ, MulOpposite.op (GradedRing.proj A i x.unop) ∈ J


open DegreeCompletion

/-- Ascent to the completion for the degree-zero semisimple quotient.
Complete a graded finite projective resolution degree by degree. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R]
    (A : ℕ → AddSubgroup R) [GradedRing A] (n : ℕ),
    ∀ B : Subring (PowerSeries R),
    (∀ f, f ∈ B ↔ ∀ i : ℕ, PowerSeries.coeff i f ∈ A i) →
    IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0)) →
    projDim R (residue R A) ≤ (n : ℕ∞) →
    projDim B (ModuleCat.of B (B ⧸ Ring.jacobson B)) ≤ (n : ℕ∞)

/-- Descent from the completion for homogeneous cyclic right modules.
For a finite graded presentation, extract a degree-preserving section from a section
of the completed presentation. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (A : ℕ → AddSubgroup R) [GradedRing A] (n : ℕ),
    ∀ B : Subring (PowerSeries R),
    (∀ f, f ∈ B ↔ ∀ i : ℕ, PowerSeries.coeff i f ∈ A i) →
    (∀ K : Submodule Bᵐᵒᵖ Bᵐᵒᵖ,
      projDim Bᵐᵒᵖ (ModuleCat.of Bᵐᵒᵖ (Bᵐᵒᵖ ⧸ K)) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, HomogeneousRight A J →
      projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (n : ℕ∞)

/-- Over a two-sided Noetherian semilocal ring the left projective dimension of the
semisimple quotient bounds the right projective dimension of each cyclic module. -/
def H3 : Prop :=
  ∀ (B : Type) [Ring B] [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ] (n : ℕ),
    IsSemisimpleRing (B ⧸ Ring.jacobson B) →
    projDim B (ModuleCat.of B (B ⧸ Ring.jacobson B)) ≤ (n : ℕ∞) →
    ∀ K : Submodule Bᵐᵒᵖ Bᵐᵒᵖ,
      projDim Bᵐᵒᵖ (ModuleCat.of Bᵐᵒᵖ (Bᵐᵒᵖ ⧸ K)) ≤ (n : ℕ∞)

/-- Transfer from homogeneous quotients to all cyclic quotients using the increasing degree
filtration. The ideal of leading components controls the ideal's projective dimension.
Taking its cyclic quotient adds at most one to the bound. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (A : ℕ → AddSubgroup R) [GradedRing A] (n : ℕ),
    (∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, HomogeneousRight A J →
      projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (↑(n + 1) : ℕ∞)


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 R _ _ _ n _ ⟨A, hA, hs⟩ hsimple J
  let f := (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (GradedRing.projZeroRingHom' A)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp (GradedRing.projZeroRingHom'_surjective A)
  have hres : projDim R (residue R A) ≤ (n : ℕ∞) := semisimplePd R _ f hf n hsimple
  let _ := isNoetherianRing_completion A
  let _ := isNoetherianRing_op_completion A
  have hBC (g : PowerSeries R) :
      g ∈ completion A ↔ ∀ i : ℕ, PowerSeries.coeff i g ∈ A i := Iff.rfl
  have hB := h3 (completion A) n (semilocal_completion A)
    (h1 R A n (completion A) hBC hs hres)
  exact (h4 R A n (h2 R A n (completion A) hBC hB) J).trans_lt (ENat.natCast_lt_top (n + 1))

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
