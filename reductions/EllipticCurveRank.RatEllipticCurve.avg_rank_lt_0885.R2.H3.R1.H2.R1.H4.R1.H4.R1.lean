import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H4.R1.H4
(Scholz reflection theorem: |Cl(Q(sqrt(d)))[3]| <= 3 * |Cl(Q(sqrt(reflect d)))[3]|).

Decomposes Scholz's reflection theorem into four independent pillars:
1. H1: Kummer duality with commuting involutions for finite abelian exponent-3 extensions.
2. H2: Cube-ideal descent across extensions of number fields with ramification index coprime to 3.
3. H3: Upper bound on the cube-ideal group V(F) of a quadratic field F = Q(sqrt(m))
       (|V(F)| <= 3 * |Cl(F)[3]| if m > 0, and |V(F)| <= |Cl(F)[3]| if m < 0, m != -3).
4. H4: Existence of the 3-Hilbert class field for quadratic number fields.

Unconditionally proved inside this file:
- Small/degenerate cases d = 0, d = 1, d = -3 (using IsCyclotomicExtension.Rat.three_pid for d = -3).
- Reduction to squarefree D > 1 and D* = reflect D < 0 (D* != -3).
- Explicit construction of the biquadratic CM field K = Q(sqrt(D), sqrt(-3)), embeddings of
  K_+ = Q(sqrt(D)) and K_- = Q(sqrt(D*)), primitive 3rd root of unity zeta_3 in K, and commuting
  involutions sigma, tau in Aut_Q(K) with fixed-field characterizations.
- Unified compositum L_ext = L(sqrt(-3)) over the 3-Hilbert class field L of F in {K_+, K_-},
  Galois structure, lifting of sigma and tau with exact conjugation actions, and unramifiedness
  of L_ext / K via gcd(2, 3^r) = 1.
- Unified quadratic descent injection from the eigenspaces of V(K) into V(K_+) and V(K_-).
- Full combination yielding q(D) <= q(D*) and q(D*) <= 3 * q(D), hence Scholz's theorem.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1

open Polynomial NumberField Ideal
open scoped Classical

private noncomputable def quadCl3 (m : ℤ) : ℕ :=
  if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) then
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨h⟩
    Nat.card {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) // x ^ 3 = 1}
  else 1

private def reflect (d : ℤ) : ℤ :=
  if (3 : ℤ) ∣ d then -(d / 3) else -3 * d

private lemma reflect_invol_squarefree {d : ℤ} (hd : Squarefree d) :
    reflect (reflect d) = d := by
  unfold reflect
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨k, rfl⟩
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv] at h2
    rcases h2 with ⟨j, hj⟩
    have h33 : (3 : ℤ) * 3 ∣ 3 * k := ⟨-j, by linarith⟩
    have hu : IsUnit (3 : ℤ) := hd 3 h33
    have := Int.isUnit_iff_natAbs_eq.mp hu
    omega
  · rcases h1 with ⟨k, rfl⟩
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv]
    ring
  · have hdiv : (-3 * d) / 3 = -d := by omega
    rw [hdiv]
    ring
  · exact absurd ⟨-d, by ring⟩ h3

private lemma squarefree_int_iff_natAbs {d : ℤ} : Squarefree d ↔ Squarefree d.natAbs := by
  constructor
  · intro hd n hn
    have hZ : ((n : ℤ) * (n : ℤ)) ∣ d := by
      have h1 : ((n * n : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr hn
      rw [Nat.cast_mul] at h1
      exact h1.trans Int.natAbs_dvd_self
    exact Nat.isUnit_iff.mpr (by simpa using Int.isUnit_iff_natAbs_eq.mp (hd (n : ℤ) hZ))
  · intro hd x hx
    have hnat : x.natAbs * x.natAbs ∣ d.natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hx
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.isUnit_iff.mp (hd x.natAbs hnat))

private lemma reflect_squarefree {d : ℤ} (hd : Squarefree d) : Squarefree (reflect d) := by
  unfold reflect
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv]
    rw [squarefree_int_iff_natAbs] at hd ⊢
    rw [Int.natAbs_neg]
    exact hd.squarefree_of_dvd (by rw [Int.natAbs_mul]; exact dvd_mul_left k.natAbs _)
  · rw [squarefree_int_iff_natAbs] at hd ⊢
    have habs : (-3 * d).natAbs = 3 * d.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [habs]
    have h3p : Nat.Prime 3 := by decide
    have hndvd : ¬ (3 ∣ d.natAbs) := fun h => h3 ((Int.ofNat_dvd.mpr h).trans Int.natAbs_dvd_self)
    exact (Nat.squarefree_mul (h3p.coprime_iff_not_dvd.mpr hndvd)).mpr ⟨h3p.squarefree, hd⟩

private lemma quadratic_irreducible_of_no_root {K : Type*} [Field K] (a : K)
    (h : ∀ r : K, r ^ 2 ≠ a) : Irreducible (Polynomial.X ^ 2 - Polynomial.C a) := by
  have hndeg : (Polynomial.X ^ 2 - Polynomial.C a).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hne : Polynomial.X ^ 2 - Polynomial.C a ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) a
  have hev := (Polynomial.mem_roots hne).mp hr
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hev
  exact h r hev

private lemma rat_sq_ne_of_squarefree {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1) (r : ℚ) :
    r ^ 2 ≠ (m : ℚ) := by
  intro hr
  have hden : r.den ≠ 0 := r.den_ne_zero
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = (m : ℚ) := by rwa [Rat.num_div_den]
  have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
  have hmul : (r.num : ℚ) ^ 2 = (m : ℚ) * (r.den : ℚ) ^ 2 := by
    field_simp [hdenQ] at hq; linarith
  have hint : r.num ^ 2 = m * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hdvd : r.den ∣ r.num.natAbs ^ 2 := by
    have h1 : ((r.den : ℤ)) ∣ r.num ^ 2 := ⟨m * r.den, by linarith⟩
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 2) := (r.reduced.symm).pow_right 2
  have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1] at hint
  simp only [Nat.cast_one, one_pow, mul_one] at hint
  have hu : IsUnit r.num := hm r.num ⟨1, by linarith⟩
  have habs : r.num.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
  have hr2 : r.num ^ 2 = 1 := by
    rcases Int.natAbs_eq r.num with h | h <;> rw [h, habs] <;> norm_num
  omega

private lemma quad_poly_irreducible {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) :=
  quadratic_irreducible_of_no_root (m : ℚ) (rat_sq_ne_of_squarefree hm hm1)

private lemma numberField_adjoinRoot_quad (m : ℤ)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by
  haveI : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :=
    (AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num) (m : ℚ))).finite
  exact ⟨⟩

private lemma finrank_adjoinRoot_quad {K : Type*} [Field K] (a : K)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C a))] :
    Module.finrank K (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) = 2 := by
  have hne : Polynomial.X ^ 2 - Polynomial.C a ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) a
  let pb := AdjoinRoot.powerBasis hne
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]

private lemma adjoinRoot_quad_rep {K : Type*} [Field K] (a : K)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C a))]
    (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) :
    ∃ x y : K, z = algebraMap K _ x + algebraMap K _ y * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C a) := by
  have hne : Polynomial.X ^ 2 - Polynomial.C a ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) a
  let pb := AdjoinRoot.powerBasis hne
  let c := pb.basis.repr z
  have hdim : pb.dim = 2 := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]
  refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
  have hsum := (pb.basis.sum_repr z).symm
  rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin pb.dim) (⟨1, by omega⟩ : Fin pb.dim)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (fun i hi => by
      exfalso
      have hlt : i.1 < 2 := by have := i.2; omega
      have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h => hi.2 (Fin.ext h)
      omega)] at hsum
  have h0 : pb.basis ⟨0, by omega⟩ = 1 := by simp [pb.basis_eq_pow]
  have h1 : pb.basis ⟨1, by omega⟩ = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C a) := by
    simp [pb.basis_eq_pow, pb]
  rw [h0, h1] at hsum
  simpa [Algebra.smul_def] using hsum

private lemma quadCl3_pos (m : ℤ) : 1 ≤ quadCl3 m := by
  unfold quadCl3
  split_ifs with h
  · letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨h⟩
    letI : NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :=
      numberField_adjoinRoot_quad m
    haveI : Nonempty {x : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) // x ^ 3 = 1} := ⟨⟨1, one_pow 3⟩⟩
    exact Nat.card_pos
  · exact le_rfl

private lemma quadCl3_one : quadCl3 1 = 1 := by
  unfold quadCl3
  split_ifs with h
  · exfalso
    have hfac : (Polynomial.X ^ 2 - Polynomial.C ((1 : ℤ) : ℚ)) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
      simp only [Int.cast_one, map_one]; ring
    rw [hfac] at h
    rcases h.isUnit_or_isUnit rfl with h1 | h2
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit h1
      rw [Polynomial.natDegree_X_sub_C] at hd; omega
    · have hd := Polynomial.natDegree_eq_zero_of_isUnit h2
      rw [Polynomial.natDegree_X_add_C] at hd; omega
  · rfl

private lemma quadCl3_neg_three : quadCl3 (-3) = 1 := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C ((-3 : ℤ) : ℚ)) := by
    apply quadratic_irreducible_of_no_root
    intro r hr
    norm_num at hr
    linarith [sq_nonneg r]
  unfold quadCl3
  rw [dif_pos hirr]
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ((-3 : ℤ) : ℚ))) := ⟨hirr⟩
  let K3 := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C ((-3 : ℤ) : ℚ))
  letI : NumberField K3 := numberField_adjoinRoot_quad (-3)
  let r : K3 := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C ((-3 : ℤ) : ℚ))
  have hr2 : r ^ 2 = -3 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C ((-3 : ℤ) : ℚ))
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat, sub_eq_zero] at h
    exact h
  let ζ : K3 := (-1 + r) / 2
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp only [ζ]
    have hcalc : ((-1 + r) / 2) ^ 3 = (-1 + 3 * r - 3 * r ^ 2 + r * r ^ 2) / 8 := by ring
    rw [hcalc, hr2]; ring
  have hζne1 : ζ ≠ 1 := by
    intro h1
    have hr3 : r = 3 := by dsimp only [ζ] at h1; linear_combination 2 * h1
    have h9 : (9 : K3) = -3 := by calc (9 : K3) = 3 ^ 2 := by norm_num
      _ = r ^ 2 := by rw [hr3]
      _ = -3 := hr2
    have h12 : (12 : K3) = 0 := by linear_combination h9
    norm_num at h12
  have hζprim : IsPrimitiveRoot ζ 3 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hζ3, fun l hl => ?_⟩
    have hdiv : orderOf ζ ∣ 3 := orderOf_dvd_of_pow_eq_one hζ3
    have hne1 : orderOf ζ ≠ 1 := fun h1 => hζne1 (orderOf_eq_one_iff.mp h1)
    have hord3 : orderOf ζ = 3 := by
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdiv with h1 | h3
      · exact absurd h1 hne1
      · exact h3
    rw [← hord3]
    exact orderOf_dvd_of_pow_eq_one hl
  haveI : IsCyclotomicExtension {3} ℚ K3 := by
    refine ⟨fun {n} hn _ => ?_, fun x => ?_⟩
    · rw [Set.mem_singleton_iff] at hn; subst hn; exact ⟨ζ, hζprim⟩
    · have hζmem : ζ ∈ Algebra.adjoin ℚ {b : K3 | ∃ n : ℕ, n ∈ ({3} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1} :=
        Algebra.subset_adjoin ⟨3, Set.mem_singleton 3, by decide, hζ3⟩
      have hrmem : r ∈ Algebra.adjoin ℚ {b : K3 | ∃ n : ℕ, n ∈ ({3} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1} := by
        have hreq : r = ζ + ζ + 1 := by dsimp only [ζ]; ring
        rw [hreq]
        exact Subalgebra.add_mem _ (Subalgebra.add_mem _ hζmem hζmem) (Subalgebra.one_mem _)
      rcases adjoinRoot_quad_rep ((-3 : ℤ) : ℚ) x with ⟨a, b, rfl⟩
      exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) hrmem)
  haveI : IsPrincipalIdealRing (NumberField.RingOfIntegers K3) :=
    IsCyclotomicExtension.Rat.three_pid K3
  have hcard1 : Fintype.card (ClassGroup (NumberField.RingOfIntegers K3)) = 1 :=
    (NumberField.classNumber_eq_one_iff).mpr inferInstance
  haveI : Subsingleton (ClassGroup (NumberField.RingOfIntegers K3)) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  haveI : Unique {x : ClassGroup (NumberField.RingOfIntegers K3) // x ^ 3 = 1} :=
    ⟨⟨⟨1, one_pow 3⟩⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

private lemma not_sq_eq_neg_three_of_odd_finrank {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L]
    (hF : ∀ r : F, r ^ 2 ≠ -3) (hodd : Odd (Module.finrank F L)) :
    ∀ y : L, y ^ 2 ≠ -3 := by
  intro y hy
  let M : IntermediateField F L := IntermediateField.adjoin F {y}
  have hy_int : IsIntegral F y := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 3, Polynomial.monic_X_pow_add_C 3 (by norm_num), ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat, hy]; ring
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : F)) :=
    quadratic_irreducible_of_no_root (-3 : F) hF
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C (-3 : F)).Monic :=
    Polynomial.monic_X_pow_sub_C (-3 : F) (by norm_num)
  have hmin : minpoly F y = Polynomial.X ^ 2 - Polynomial.C (-3 : F) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
    simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_neg,
      map_ofNat, sub_eq_zero]
    exact hy
  have hdim : Module.finrank F M = 2 := by
    rw [IntermediateField.adjoin.finrank hy_int, hmin, Polynomial.natDegree_X_pow_sub_C]
  have hdvd : 2 ∣ Module.finrank F L := by
    rw [← hdim]
    exact ⟨Module.finrank M L, (Module.finrank_mul_finrank F M L).symm⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)

private lemma odd_card_of_pow_three_eq_one {G : Type*} [Group G] [Finite G]
    (h3 : ∀ g : G, g ^ 3 = 1) : Odd (Nat.card G) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ Nat.card G := by omega
  haveI : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h2
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one (h3 g)
  rw [hg] at hdvd
  omega

private lemma ramificationIdx_le_finrank_ringOfIntegers
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : Ideal (NumberField.RingOfIntegers K)) [p.IsPrime] (hp : p ≠ ⊥)
    (P : Ideal (NumberField.RingOfIntegers L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (NumberField.RingOfIntegers K) ≤ Module.finrank K L := by
  haveI : p.IsMaximal := IsPrime.isMaximal inferInstance hp
  haveI : NoZeroSMulDivisors (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) :=
    ⟨fun {r x} h => by
      rw [Algebra.smul_def] at h
      rcases mul_eq_zero.mp h with hr | hx
      · left; exact FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers K)
          (NumberField.RingOfIntegers L) (by simpa using hr)
      · right; exact hx⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p P hp]
  exact Ideal.ramificationIdx_le_finrank (S := NumberField.RingOfIntegers L) (K := K) (L := L) P

private lemma ramificationIdx_dvd_card_gal_ringOfIntegers
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (p : Ideal (NumberField.RingOfIntegers K)) [p.IsPrime] (hp : p ≠ ⊥)
    (P : Ideal (NumberField.RingOfIntegers L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (NumberField.RingOfIntegers K) ∣ Nat.card (L ≃ₐ[K] L) := by
  haveI : Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers K) K L (NumberField.RingOfIntegers L)
  haveI : IsGaloisGroup (L ≃ₐ[K] L) (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (NumberField.RingOfIntegers K)
      (NumberField.RingOfIntegers L) K L
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p (NumberField.RingOfIntegers L) (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (L ≃ₐ[K] L)] at hfund
  refine ⟨(p.primesOver (NumberField.RingOfIntegers L)).ncard *
    Ideal.inertiaDegIn p (NumberField.RingOfIntegers L), ?_⟩
  linarith [hfund]

private lemma ram_coprime_three_of_finrank_two
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hfin2 : Module.finrank F K = 2) :
    ∀ (p : Ideal (NumberField.RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
      ∃ (P : Ideal (NumberField.RingOfIntegers K)), P.IsPrime ∧ P.LiesOver p ∧
        0 < P.ramificationIdx (NumberField.RingOfIntegers F) ∧
        ¬ (3 ∣ P.ramificationIdx (NumberField.RingOfIntegers F)) := by
  intro p hp hp0
  haveI : p.IsPrime := hp
  haveI : Module.Finite (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers K) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers F) F K (NumberField.RingOfIntegers K)
  haveI : Algebra.IsIntegral (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers K) :=
    Algebra.IsIntegral.of_finite _ _
  obtain ⟨P, _, hP_prime, hP_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal (NumberField.RingOfIntegers K))
      (by simp)
  haveI : P.IsPrime := hP_prime
  haveI : P.LiesOver p := ⟨hP_over.symm⟩
  have hpos : 0 < P.ramificationIdx (NumberField.RingOfIntegers F) :=
    Ideal.ramificationIdx_pos P (NumberField.RingOfIntegers F)
  have hle2 : P.ramificationIdx (NumberField.RingOfIntegers F) ≤ 2 := by
    have := ramificationIdx_le_finrank_ringOfIntegers p hp0 P
    rwa [hfin2] at this
  exact ⟨P, hP_prime, inferInstance, hpos, by omega⟩

private lemma unram_of_compositum
    (F K L Lext : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Field L] [NumberField L] [Field Lext] [NumberField Lext]
    [Algebra F K] [Algebra K Lext] [Algebra F L] [Algebra L Lext] [Algebra F Lext]
    [IsScalarTower F K Lext] [IsScalarTower F L Lext] [IsGalois K Lext]
    (hfinL : Module.finrank L Lext = 2)
    (hexp3 : ∀ g : Lext ≃ₐ[K] Lext, g ^ 3 = 1)
    (hunramL : ∀ (p : Ideal (NumberField.RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
      ∀ (P : Ideal (NumberField.RingOfIntegers L)), P.IsPrime → P.LiesOver p →
        P.ramificationIdx (NumberField.RingOfIntegers F) = 1) :
    ∀ (q : Ideal (NumberField.RingOfIntegers K)), q.IsPrime → q ≠ ⊥ →
      ∃ (Q : Ideal (NumberField.RingOfIntegers Lext)), Q.IsPrime ∧ Q.LiesOver q ∧
        0 < Q.ramificationIdx (NumberField.RingOfIntegers K) ∧
        ¬ (3 ∣ Q.ramificationIdx (NumberField.RingOfIntegers K)) := by
  intro q hq hq0
  haveI : q.IsPrime := hq
  haveI : Module.Finite (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers Lext) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers K) K Lext (NumberField.RingOfIntegers Lext)
  haveI : Algebra.IsIntegral (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers Lext) :=
    Algebra.IsIntegral.of_finite _ _
  obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal (NumberField.RingOfIntegers Lext))
      (by simp)
  haveI : Q.IsPrime := hQ_prime
  haveI : Q.LiesOver q := ⟨hQ_over.symm⟩
  let p : Ideal (NumberField.RingOfIntegers F) := q.under (NumberField.RingOfIntegers F)
  let P : Ideal (NumberField.RingOfIntegers L) := Q.under (NumberField.RingOfIntegers L)
  haveI : p.IsPrime := Ideal.IsPrime.under (NumberField.RingOfIntegers F) q
  haveI : P.IsPrime := Ideal.IsPrime.under (NumberField.RingOfIntegers L) Q
  haveI : q.LiesOver p := ⟨rfl⟩
  haveI : Q.LiesOver P := ⟨rfl⟩
  haveI : P.LiesOver p := by
    refine ⟨?_⟩
    have h1 : Q.under (NumberField.RingOfIntegers F) = p := by
      rw [← Ideal.under_under (A := NumberField.RingOfIntegers F)
        (B := NumberField.RingOfIntegers K) (𝔓 := Q)]
      exact congrArg (Ideal.under (NumberField.RingOfIntegers F)) hQ_over
    have h2 : Q.under (NumberField.RingOfIntegers F) = P.under (NumberField.RingOfIntegers F) :=
      (Ideal.under_under (A := NumberField.RingOfIntegers F)
        (B := NumberField.RingOfIntegers L) (𝔓 := Q)).symm
    exact h1.symm.trans h2
  haveI : Module.Finite (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers K) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers F) F K (NumberField.RingOfIntegers K)
  haveI : Module.Finite (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers L) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers F) F L (NumberField.RingOfIntegers L)
  haveI : Module.Finite (NumberField.RingOfIntegers L) (NumberField.RingOfIntegers Lext) :=
    IsIntegralClosure.finite (NumberField.RingOfIntegers L) L Lext (NumberField.RingOfIntegers Lext)
  have hp0 : p ≠ ⊥ := by
    intro hp_bot
    apply hq0
    haveI : Algebra.IsIntegral (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers K) :=
      Algebra.IsIntegral.of_finite _ _
    exact Ideal.eq_bot_of_comap_eq_bot (R := NumberField.RingOfIntegers F)
      (S := NumberField.RingOfIntegers K) (show q.comap (algebraMap _ _) = ⊥ from hp_bot)
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  have ht1 := Ideal.ramificationIdx_tower (R := NumberField.RingOfIntegers F)
    (S := NumberField.RingOfIntegers K) (T := NumberField.RingOfIntegers Lext) q Q
  have ht2 := Ideal.ramificationIdx_tower (R := NumberField.RingOfIntegers F)
    (S := NumberField.RingOfIntegers L) (T := NumberField.RingOfIntegers Lext) P Q
  have hP1 : P.ramificationIdx (NumberField.RingOfIntegers F) = 1 :=
    hunramL p inferInstance hp0 P inferInstance inferInstance
  have hQL_le : Q.ramificationIdx (NumberField.RingOfIntegers L) ≤ 2 := by
    have := ramificationIdx_le_finrank_ringOfIntegers P hP0 Q
    rwa [hfinL] at this
  have hq_pos : 0 < q.ramificationIdx (NumberField.RingOfIntegers F) :=
    Ideal.ramificationIdx_pos q (NumberField.RingOfIntegers F)
  have hQK_pos : 0 < Q.ramificationIdx (NumberField.RingOfIntegers K) :=
    Ideal.ramificationIdx_pos Q (NumberField.RingOfIntegers K)
  have hQK_le2 : Q.ramificationIdx (NumberField.RingOfIntegers K) ≤ 2 := by
    have : q.ramificationIdx (NumberField.RingOfIntegers F) *
        Q.ramificationIdx (NumberField.RingOfIntegers K) ≤ 2 := by
      rw [← ht1, ht2, hP1, one_mul]; exact hQL_le
    nlinarith
  have hQK_dvd : Q.ramificationIdx (NumberField.RingOfIntegers K) ∣ Nat.card (Lext ≃ₐ[K] Lext) :=
    ramificationIdx_dvd_card_gal_ringOfIntegers q hq0 Q
  have hodd_ext : Odd (Nat.card (Lext ≃ₐ[K] Lext)) := odd_card_of_pow_three_eq_one hexp3
  have hQK_eq1 : Q.ramificationIdx (NumberField.RingOfIntegers K) = 1 := by
    have hnot2 : ¬ (2 ∣ Q.ramificationIdx (NumberField.RingOfIntegers K)) := fun h2 =>
      (Nat.not_even_iff_odd.mpr hodd_ext) (even_iff_two_dvd.mpr (h2.trans hQK_dvd))
    omega
  exact ⟨Q, hQ_prime, inferInstance, by omega, by omega⟩

private lemma quad_no_sqrt_neg_three {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1) (hm3 : m ≠ -3)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∀ r : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), r ^ 2 ≠ -3 := by
  let F := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  let α : F := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  have hα2 : α ^ 2 = (m : F) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at h
    simpa [α] using h
  intro r hr
  rcases adjoinRoot_quad_rep (m : ℚ) r with ⟨a, b, rfl⟩
  change (algebraMap ℚ F a + algebraMap ℚ F b * α) ^ 2 = -3 at hr
  have hα_not_rat : ∀ q : ℚ, α ≠ algebraMap ℚ F q := by
    intro q hq
    have hq2 : q ^ 2 = (m : ℚ) := by
      apply (algebraMap ℚ F).injective
      rw [map_pow, ← hq, hα2]
      exact (map_intCast (algebraMap ℚ F) m).symm
    exact rat_sq_ne_of_squarefree hm hm1 q hq2
  have hexp : (algebraMap ℚ F a + algebraMap ℚ F b * α) ^ 2 =
      algebraMap ℚ F (a ^ 2 + b ^ 2 * (m : ℚ)) + algebraMap ℚ F (2 * a * b) * α := by
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat]
    linear_combination (algebraMap ℚ F b) ^ 2 * hα2
  rw [hexp] at hr
  have h2ab : 2 * a * b = 0 := by
    by_contra hne0
    have hneF : algebraMap ℚ F (2 * a * b) ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr hne0
    have hα_eq : α = algebraMap ℚ F ((-3 - (a ^ 2 + b ^ 2 * (m : ℚ))) / (2 * a * b)) := by
      apply mul_left_cancel₀ hneF
      rw [← map_mul, mul_div_cancel₀ _ hne0, map_sub, map_neg, map_ofNat]
      linear_combination hr
    exact hα_not_rat _ hα_eq
  have hab : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp h2ab with h2a | hb
    · left; linarith
    · right; exact hb
  rcases hab with rfl | rfl
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, zero_mul, map_zero,
      add_zero] at hr
    have hbm : b ^ 2 * (m : ℚ) = -3 := by
      apply (algebraMap ℚ F).injective
      rw [hr, map_neg, map_ofNat]
    have hbne : b ≠ 0 := by intro hb0; rw [hb0] at hbm; norm_num at hbm
    by_cases h3m : (3 : ℤ) ∣ m
    · rcases h3m with ⟨k, rfl⟩
      have hk : (b⁻¹) ^ 2 = ((-k : ℤ) : ℚ) := by
        push_cast at hbm ⊢; field_simp [hbne] at hbm ⊢; linarith
      have hksq : Squarefree (-k) := by
        rw [squarefree_int_iff_natAbs] at hm ⊢; rw [Int.natAbs_neg]
        exact hm.squarefree_of_dvd (by rw [Int.natAbs_mul]; exact dvd_mul_left k.natAbs _)
      have hk1 : -k = 1 := by
        by_contra hne1; exact rat_sq_ne_of_squarefree hksq hne1 b⁻¹ hk
      omega
    · have hbm' : (3 * b⁻¹) ^ 2 = ((-3 * m : ℤ) : ℚ) := by
        push_cast; field_simp [hbne]; linarith
      have h3m_sq : Squarefree (-3 * m) := by
        have := reflect_squarefree hm
        unfold reflect at this
        rwa [if_neg h3m] at this
      have h3m_1 : -3 * m = 1 := by
        by_contra hne1; exact rat_sq_ne_of_squarefree h3m_sq hne1 (3 * b⁻¹) hbm'
      omega
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, mul_zero, map_zero] at hr
    have ha2 : a ^ 2 = -3 := by
      apply (algebraMap ℚ F).injective
      rw [hr, map_neg, map_ofNat]
    linarith [sq_nonneg a]

private lemma fractionalIdeal_map_cube_mul {K : Type*} [Field K] [NumberField K]
    (e : K ≃ₐ[ℚ] K) (x : Kˣ)
    (I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)
    (hI : I ^ 3 = FractionalIdeal.spanSingleton
      (nonZeroDivisors (NumberField.RingOfIntegers K)) (x : K)) :
    ∃ J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K,
      J ^ 3 = FractionalIdeal.spanSingleton
        (nonZeroDivisors (NumberField.RingOfIntegers K)) ((x : K) * e (x : K)) := by
  let R := NumberField.RingOfIntegers K
  let S := nonZeroDivisors R
  let e_ring : R ≃+* R := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eI_sub : Submodule R K :=
    { carrier := e '' (I : Set K)
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, I.val.add_mem ha hb, map_add e a b⟩
      zero_mem' := ⟨0, I.val.zero_mem, map_zero e⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, rfl⟩
        refine ⟨e_ring.symm r • a, I.val.smul_mem _ ha, ?_⟩
        change e (((e_ring.symm r : R) : K) * a) = (r : K) * e a
        rw [map_mul, NumberField.RingOfIntegers.mapRingEquiv_symm_apply]
        simp }
  have hfrac : IsFractional S eI_sub := by
    rcases I.isFractional with ⟨d, hd, hI_d⟩
    refine ⟨e_ring d, ?_, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero] at hd ⊢
      exact (map_ne_zero_iff e_ring e_ring.injective).mpr hd
    · rintro _ ⟨a, ha, rfl⟩
      rcases hI_d a ha with ⟨r, hr⟩
      refine ⟨e_ring r, ?_⟩
      have hr' : (r : K) = (d : K) * a := hr
      change e (r : K) = e (d : K) * e a
      rw [hr', map_mul]
  let eI : FractionalIdeal S K := ⟨eI_sub, hfrac⟩
  have heI_pow : ∀ n : ℕ, ((eI ^ n : FractionalIdeal S K) : Set K) =
      e '' ((I ^ n : FractionalIdeal S K) : Set K) := by
    intro n
    induction n with
    | zero =>
      ext z
      simp only [pow_zero, SetLike.mem_coe, FractionalIdeal.mem_one_iff, Set.mem_image]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨(e_ring.symm r : K), ⟨e_ring.symm r, rfl⟩, by
          change e (e.symm (r : K)) = (r : K); simp⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        exact ⟨e_ring r, rfl⟩
    | succ n ih =>
      rw [pow_succ, pow_succ]
      ext z
      constructor
      · intro hz
        have hz' : z ∈ ((eI ^ n : FractionalIdeal S K) : Submodule R K) * (eI : Submodule R K) := by
          rw [← FractionalIdeal.coe_mul]; exact hz
        exact Submodule.mul_induction_on hz'
          (fun a ha b hb => by
            have ha' : a ∈ ((eI ^ n : FractionalIdeal S K) : Set K) := ha
            rw [ih] at ha'
            rcases ha' with ⟨a₀, ha₀, rfl⟩
            rcases hb with ⟨b₀, hb₀, rfl⟩
            exact ⟨a₀ * b₀, FractionalIdeal.mul_mem_mul ha₀ hb₀, map_mul e a₀ b₀⟩)
          (fun x₁ y₁ hx₁ hy₁ => by
            rcases hx₁ with ⟨x₀, hx₀, rfl⟩
            rcases hy₁ with ⟨y₀, hy₀, rfl⟩
            exact ⟨x₀ + y₀, (I ^ n * I).val.add_mem hx₀ hy₀, map_add e x₀ y₀⟩)
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ ((I ^ n : FractionalIdeal S K) : Submodule R K) * (I : Submodule R K) := by
          rw [← FractionalIdeal.coe_mul]; exact hw
        exact Submodule.mul_induction_on hw'
          (fun a ha b hb => by
            rw [map_mul]
            have ha' : e a ∈ (eI ^ n : FractionalIdeal S K) := by
              change e a ∈ ((eI ^ n : FractionalIdeal S K) : Set K)
              rw [ih]
              exact ⟨a, ha, rfl⟩
            have hb' : e b ∈ eI := ⟨b, hb, rfl⟩
            exact FractionalIdeal.mul_mem_mul ha' hb')
          (fun x₁ y₁ hx₁ hy₁ => by
            rw [map_add]
            exact (eI ^ n * eI).val.add_mem hx₁ hy₁)
  have heI3 : eI ^ 3 = FractionalIdeal.spanSingleton S (e (x : K)) := by
    apply SetLike.ext'
    rw [heI_pow 3, hI]
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_spanSingleton]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      refine ⟨e_ring r, ?_⟩
      change e (r : K) * e (x : K) = e ((r : K) * (x : K))
      exact (map_mul e _ _).symm
    · rintro ⟨r, rfl⟩
      refine ⟨(e_ring.symm r : K) * (x : K), ⟨e_ring.symm r, rfl⟩, ?_⟩
      change e (e.symm (r : K) * (x : K)) = (r : K) * e (x : K)
      rw [map_mul, e.apply_symm_apply]
  refine ⟨I * eI, ?_⟩
  rw [mul_pow, hI, heI3, FractionalIdeal.spanSingleton_mul_spanSingleton]

/-- Unified quadratic descent: injects any subset of `Kˣ / (Kˣ)^3` fixed by an involution `ρ`
(whose fixed field is `Fdst`) and consisting of cube-ideals into `V(Fdst)`. -/
private lemma quadratic_descent_card_le
    (Fdst K : Type) [Field Fdst] [NumberField Fdst] [Field K] [NumberField K] [Algebra Fdst K]
    (ρ : K ≃ₐ[ℚ] K) (hρ2 : ∀ z : K, ρ (ρ z) = z)
    (hfix : ∀ z : K, ρ z = z → ∃ a : Fdst, algebraMap Fdst K a = z)
    (hdesc : ∀ x : Fdstˣ,
      (∃ J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K,
        J ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers K)) (algebraMap Fdst K (x : Fdst))) →
      ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) Fdst,
        I ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) (x : Fdst))
    (P : (Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) → Prop)
    (hP : ∀ u, P u → ∃ x : Kˣ, (x : Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) = u ∧
      (∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K,
        I ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers K)) (x : K)) ∧
      (Units.map ρ.toRingEquiv.toMonoidHom x : Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) = u)
    (hVfin : Finite { u : Fdstˣ ⧸ (powMonoidHom 3 : Fdstˣ →* Fdstˣ).range //
      ∃ x : Fdstˣ, (x : Fdstˣ ⧸ (powMonoidHom 3 : Fdstˣ →* Fdstˣ).range) = u ∧
        ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) Fdst,
          I ^ 3 = FractionalIdeal.spanSingleton
            (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) (x : Fdst) }) :
    Nat.card { u // P u } ≤
      Nat.card { u : Fdstˣ ⧸ (powMonoidHom 3 : Fdstˣ →* Fdstˣ).range //
        ∃ x : Fdstˣ, (x : Fdstˣ ⧸ (powMonoidHom 3 : Fdstˣ →* Fdstˣ).range) = u ∧
          ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) Fdst,
            I ^ 3 = FractionalIdeal.spanSingleton
              (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) (x : Fdst) } := by
  let CK : Subgroup Kˣ := (powMonoidHom 3 : Kˣ →* Kˣ).range
  let CF : Subgroup Fdstˣ := (powMonoidHom 3 : Fdstˣ →* Fdstˣ).range
  let VF := { u : Fdstˣ ⧸ CF //
    ∃ x : Fdstˣ, (x : Fdstˣ ⧸ CF) = u ∧
      ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) Fdst,
        I ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) (x : Fdst) }
  haveI : Finite VF := hVfin
  have hnorm : ∀ x : Kˣ, ∃ w : Fdstˣ, algebraMap Fdst K (w : Fdst) = (x : K) * ρ (x : K) := by
    intro x
    have hfix_prod : ρ ((x : K) * ρ (x : K)) = (x : K) * ρ (x : K) := by
      rw [map_mul, hρ2, mul_comm]
    obtain ⟨a, ha⟩ := hfix _ hfix_prod
    have hne0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero] at ha
      exact mul_ne_zero x.ne_zero ((map_ne_zero ρ).mpr x.ne_zero) ha.symm
    exact ⟨Units.mk0 a hne0, ha⟩
  have hmap : ∀ s : { u // P u }, ∃ v : VF, ∀ x : Kˣ, (x : Kˣ ⧸ CK) = s.1 →
      ∃ w : Fdstˣ, algebraMap Fdst K (w : Fdst) = (x : K) * ρ (x : K) ∧ (w : Fdstˣ ⧸ CF) = v.1 := by
    intro s
    obtain ⟨x₀, hx₀, ⟨I₀, hI₀⟩, _⟩ := hP s.1 s.2
    obtain ⟨w₀, hw₀⟩ := hnorm x₀
    have hJ₀ : ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) Fdst,
        I ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers Fdst)) (w₀ : Fdst) := by
      apply hdesc w₀
      rw [hw₀]
      exact fractionalIdeal_map_cube_mul ρ x₀ I₀ hI₀
    refine ⟨⟨(w₀ : Fdstˣ ⧸ CF), ⟨w₀, rfl, hJ₀⟩⟩, fun x hx => ?_⟩
    obtain ⟨w, hw⟩ := hnorm x
    refine ⟨w, hw, ?_⟩
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp (hx.trans hx₀.symm)
    obtain ⟨d, hd⟩ := hnorm c
    apply QuotientGroup.eq.mpr
    refine ⟨d, ?_⟩
    change d ^ 3 = w⁻¹ * w₀
    apply Units.ext
    apply (algebraMap Fdst K).injective
    rw [Units.val_pow_eq_pow_val, Units.val_mul, map_pow, map_mul, hd, hw₀]
    have hinv_w : algebraMap Fdst K ((w⁻¹ : Fdstˣ) : Fdst) = ((x : K) * ρ (x : K))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hw]
    rw [hinv_w]
    have hcval : (c : K) ^ 3 = (x : K)⁻¹ * (x₀ : K) := by
      have := congrArg Units.val hc; simpa using this
    calc ((c : K) * ρ (c : K)) ^ 3
        = (c : K) ^ 3 * ρ ((c : K) ^ 3) := by rw [mul_pow, map_pow]
      _ = ((x : K)⁻¹ * (x₀ : K)) * ρ ((x : K)⁻¹ * (x₀ : K)) := by rw [hcval]
      _ = ((x : K) * ρ (x : K))⁻¹ * ((x₀ : K) * ρ (x₀ : K)) := by
          rw [map_mul, map_inv₀, mul_inv]; ring
  let f : { u // P u } → VF := fun s => (hmap s).choose
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    obtain ⟨x₁, hx₁, _, hρ₁⟩ := hP s₁.1 s₁.2
    obtain ⟨x₂, hx₂, _, hρ₂⟩ := hP s₂.1 s₂.2
    obtain ⟨w₁, hw₁, hvw₁⟩ := (hmap s₁).choose_spec x₁ hx₁
    obtain ⟨w₂, hw₂, hvw₂⟩ := (hmap s₂).choose_spec x₂ hx₂
    have hw_eq : (w₁ : Fdstˣ ⧸ CF) = (w₂ : Fdstˣ ⧸ CF) := by
      rw [hvw₁, hvw₂]; exact congrArg Subtype.val heq
    obtain ⟨d, hd⟩ := QuotientGroup.eq.mp hw_eq
    have hprod_eq : (x₁ : Kˣ ⧸ CK) ^ 2 = (x₂ : Kˣ ⧸ CK) ^ 2 := by
      have h1 : (Units.map (algebraMap Fdst K).toMonoidHom w₁ : Kˣ ⧸ CK) = (x₁ : Kˣ ⧸ CK) ^ 2 := by
        have hw1' : Units.map (algebraMap Fdst K).toMonoidHom w₁ =
            x₁ * Units.map ρ.toRingEquiv.toMonoidHom x₁ := Units.ext hw₁
        rw [hw1', QuotientGroup.mk_mul, hρ₁, hx₁, sq]
      have h2 : (Units.map (algebraMap Fdst K).toMonoidHom w₂ : Kˣ ⧸ CK) = (x₂ : Kˣ ⧸ CK) ^ 2 := by
        have hw2' : Units.map (algebraMap Fdst K).toMonoidHom w₂ =
            x₂ * Units.map ρ.toRingEquiv.toMonoidHom x₂ := Units.ext hw₂
        rw [hw2', QuotientGroup.mk_mul, hρ₂, hx₂, sq]
      rw [← h1, ← h2]
      apply QuotientGroup.eq.mpr
      refine ⟨Units.map (algebraMap Fdst K).toMonoidHom d, ?_⟩
      change (Units.map (algebraMap Fdst K).toMonoidHom d) ^ 3 =
        (Units.map (algebraMap Fdst K).toMonoidHom w₁)⁻¹ *
          Units.map (algebraMap Fdst K).toMonoidHom w₂
      have hd' : d ^ 3 = w₁⁻¹ * w₂ := hd
      rw [← map_pow, ← map_inv, ← map_mul, hd']
    have hcube1 : ∀ u : Kˣ ⧸ CK, u ^ 3 = 1 := fun u => by
      rcases QuotientGroup.mk_surjective u with ⟨a, rfl⟩
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    apply Subtype.ext
    rw [← hx₁, ← hx₂]
    set u₁ : Kˣ ⧸ CK := (x₁ : Kˣ ⧸ CK)
    set u₂ : Kˣ ⧸ CK := (x₂ : Kˣ ⧸ CK)
    change u₁ = u₂
    have hprod_u : u₁ ^ 2 = u₂ ^ 2 := hprod_eq
    calc u₁
        = 1 * u₁ := (one_mul u₁).symm
      _ = u₁ ^ 3 * u₁ := by rw [hcube1 u₁]
      _ = (u₁ ^ 2) ^ 2 := by rw [← pow_succ, ← pow_mul]
      _ = (u₂ ^ 2) ^ 2 := by rw [hprod_u]
      _ = u₂ ^ 3 * u₂ := by rw [← pow_mul, pow_succ]
      _ = 1 * u₂ := by rw [hcube1 u₂]
      _ = u₂ := one_mul u₂
  exact Nat.card_le_card_of_injective f hf_inj

/-- Unified compositum construction: given `F ⊆ K = F(β)` with `β^2 = -3` and a 3-Hilbert class
field `L / F` with involution `ρL`, constructs `Lext = L(√-3)` as a Galois abelian exponent-3
extension of `K` with lifts `flip3` (fixing `L`, `β ↦ -β`) and `ρL_ext` (extending `ρL`, fixing `β`). -/
private lemma compositum_package
    (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F K] [Algebra F L] [IsScalarTower ℚ F K] [IsScalarTower ℚ F L] [IsGalois F L]
    (hF_no3 : ∀ r : F, r ^ 2 ≠ -3)
    (hfinFK : Module.finrank F K = 2)
    (β : K) (hβ2 : β ^ 2 = -3)
    (hK_span : ∀ z : K, ∃ a b : F, z = algebraMap F K a + algebraMap F K b * β)
    (hcommL : ∀ g h : L ≃ₐ[F] L, g * h = h * g)
    (hexp3L : ∀ g : L ≃ₐ[F] L, g ^ 3 = 1)
    (hunramL : ∀ (p : Ideal (NumberField.RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
      ∀ (P : Ideal (NumberField.RingOfIntegers L)), P.IsPrime → P.LiesOver p →
        P.ramificationIdx (NumberField.RingOfIntegers F) = 1)
    (ρL : L ≃ₐ[ℚ] L) (hρL_conj : ∀ g : L ≃ₐ[F] L, ∀ y : L, ρL (g y) = g⁻¹ (ρL y)) :
    ∃ (Lext : Type) (_ : Field Lext) (_ : NumberField Lext) (_ : Algebra K Lext)
      (_ : IsGalois K Lext) (flip3 ρL_ext : Lext ≃+* Lext),
      (∀ g h : Lext ≃ₐ[K] Lext, g * h = h * g) ∧
      (∀ g : Lext ≃ₐ[K] Lext, g ^ 3 = 1) ∧
      Nat.card (Lext ≃ₐ[K] Lext) = Nat.card (L ≃ₐ[F] L) ∧
      (∀ (q : Ideal (NumberField.RingOfIntegers K)), q.IsPrime → q ≠ ⊥ →
        ∃ (Q : Ideal (NumberField.RingOfIntegers Lext)), Q.IsPrime ∧ Q.LiesOver q ∧
          0 < Q.ramificationIdx (NumberField.RingOfIntegers K) ∧
          ¬ (3 ∣ Q.ramificationIdx (NumberField.RingOfIntegers K))) ∧
      (∀ a : F, flip3 (algebraMap K Lext (algebraMap F K a)) = algebraMap K Lext (algebraMap F K a)) ∧
      flip3 (algebraMap K Lext β) = -algebraMap K Lext β ∧
      (∀ a : F, ρL_ext (algebraMap K Lext (algebraMap F K a)) =
        algebraMap K Lext (algebraMap F K a) → True) ∧
      (∀ a : F, ∀ a' : F, ρL (algebraMap F L a) = algebraMap F L a' →
        ρL_ext (algebraMap K Lext (algebraMap F K a)) = algebraMap K Lext (algebraMap F K a')) ∧
      ρL_ext (algebraMap K Lext β) = algebraMap K Lext β ∧
      (∀ g : Lext ≃ₐ[K] Lext, ∀ y : Lext, flip3 (g y) = g (flip3 y)) ∧
      (∀ g : Lext ≃ₐ[K] Lext, ∀ y : Lext, ρL_ext (g y) = g⁻¹ (ρL_ext y)) := by
  have hodd_gal : Odd (Nat.card (L ≃ₐ[F] L)) := odd_card_of_pow_three_eq_one hexp3L
  have hodd_fin : Odd (Module.finrank F L) := by rwa [← IsGalois.card_aut_eq_finrank F L]
  have hL_no3 : ∀ y : L, y ^ 2 ≠ -3 := not_sq_eq_neg_three_of_odd_finrank hF_no3 hodd_fin
  have hirr_Lext : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : L)) :=
    quadratic_irreducible_of_no_root (-3 : L) hL_no3
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : L))) := ⟨hirr_Lext⟩
  let Lext := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (-3 : L))
  let βL : Lext := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (-3 : L))
  have hβL2 : βL ^ 2 = -3 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (-3 : L))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
    simpa [βL, map_ofNat] using h
  haveI : FiniteDimensional L Lext :=
    (AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num) (-3 : L))).finite
  haveI : FiniteDimensional ℚ Lext := FiniteDimensional.trans ℚ L Lext
  haveI : CharZero Lext := charZero_of_injective_algebraMap (algebraMap L Lext).injective
  haveI : NumberField Lext := ⟨⟩
  -- Build K →ₐ[F] Lext via F-isomorphism K ≃ AdjoinRoot (X^2 + 3 : F[X])
  have hirr_FK : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : F)) :=
    quadratic_irreducible_of_no_root (-3 : F) hF_no3
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : F))) := ⟨hirr_FK⟩
  let K0 := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (-3 : F))
  let toK : K0 →ₐ[F] K :=
    AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (-3 : F)) (Algebra.ofId F K) β (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβ2, map_ofNat])
  have htoK_surj : Function.Surjective toK := by
    intro z
    rcases hK_span z with ⟨a, b, rfl⟩
    refine ⟨algebraMap F K0 a + algebraMap F K0 b * AdjoinRoot.root _, ?_⟩
    rw [map_add, map_mul, toK.commutes, toK.commutes]
    exact congrArg (fun t => algebraMap F K a + algebraMap F K b * t)
      (AdjoinRoot.liftAlgHom_root _ _ _ _)
  let eK : K0 ≃ₐ[F] K := AlgEquiv.ofBijective toK ⟨toK.toRingHom.injective, htoK_surj⟩
  let toLext : K0 →ₐ[F] Lext :=
    AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (-3 : F)) (Algebra.ofId F Lext) βL (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat])
  let embK : K →ₐ[F] Lext := toLext.comp eK.symm.toAlgHom
  have hembK_β : embK β = βL := by
    have h1 : eK (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (-3 : F))) = β := by
      change toK (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (-3 : F))) = β
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    have h2 : eK.symm β = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (-3 : F)) := by
      rw [← h1, eK.symm_apply_apply]
    change toLext (eK.symm β) = βL
    rw [h2]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  letI : Algebra K Lext := embK.toRingHom.toAlgebra
  haveI : IsScalarTower F K Lext := IsScalarTower.of_algebraMap_eq (fun a => (embK.commutes a).symm)
  haveI : FiniteDimensional K Lext := Module.Finite.of_restrictScalars_finite F K Lext
  have hfinK : Module.finrank K Lext = Module.finrank F L := by
    have h1 := Module.finrank_mul_finrank F K Lext
    have h2 := Module.finrank_mul_finrank F L Lext
    rw [hfinFK] at h1
    rw [finrank_adjoinRoot_quad (-3 : L)] at h2
    omega
  -- Lift g : L ≃ₐ[F] L to Lext ≃ₐ[K] Lext fixing βL
  let liftG : (L ≃ₐ[F] L) → (Lext ≃ₐ[K] Lext) := fun g =>
    let f : L →+* Lext := (algebraMap L Lext).comp g.toRingHom
    let h1 : Lext →+* Lext := AdjoinRoot.lift f βL (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat])
    let f' : L →+* Lext := (algebraMap L Lext).comp g.symm.toRingHom
    let h2 : Lext →+* Lext := AdjoinRoot.lift f' βL (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat])
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom h1 h2
      (by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro y
          change h1 (h2 (AdjoinRoot.of _ y)) = AdjoinRoot.of _ y
          dsimp only [h1, h2]
          rw [AdjoinRoot.lift_of, show f' y = AdjoinRoot.of _ (g.symm y) from rfl,
            AdjoinRoot.lift_of]
          simp [f]; rfl
        · change h1 (h2 βL) = βL
          dsimp only [h1, h2, βL]
          rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root])
      (by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro y
          change h2 (h1 (AdjoinRoot.of _ y)) = AdjoinRoot.of _ y
          dsimp only [h1, h2]
          rw [AdjoinRoot.lift_of, show f y = AdjoinRoot.of _ (g y) from rfl,
            AdjoinRoot.lift_of]
          simp [f']; rfl
        · change h2 (h1 βL) = βL
          dsimp only [h1, h2, βL]
          rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root]))
      (fun z => by
        change h1 (embK z) = embK z
        rcases hK_span z with ⟨a, b, rfl⟩
        rw [map_add, map_mul, map_add, map_mul, embK.commutes, embK.commutes, hembK_β]
        have hFfix : ∀ u : F, h1 (algebraMap F Lext u) = algebraMap F Lext u := fun u => by
          rw [IsScalarTower.algebraMap_apply F L Lext]
          change h1 (AdjoinRoot.of _ (algebraMap F L u)) = AdjoinRoot.of _ (algebraMap F L u)
          dsimp only [h1]
          rw [AdjoinRoot.lift_of]
          simp [f, g.commutes]; rfl
        have hβfix : h1 βL = βL := AdjoinRoot.lift_root _
        rw [hFfix a, hFfix b, hβfix])
  have hliftG_L : ∀ (g : L ≃ₐ[F] L) (y : L),
      liftG g (algebraMap L Lext y) = algebraMap L Lext (g y) := fun g y => by
    have hp : Polynomial.eval₂ ((algebraMap L Lext).comp g.toRingHom) βL
        (Polynomial.X ^ 2 - Polynomial.C (-3 : L)) = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat]
    exact AdjoinRoot.lift_of (f := Polynomial.X ^ 2 - Polynomial.C (-3 : L)) hp
  have hliftG_β : ∀ g : L ≃ₐ[F] L, liftG g βL = βL := fun g => by
    have hp : Polynomial.eval₂ ((algebraMap L Lext).comp g.toRingHom) βL
        (Polynomial.X ^ 2 - Polynomial.C (-3 : L)) = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat]
    exact AdjoinRoot.lift_root (f := (Polynomial.X ^ 2 - Polynomial.C (-3 : L))) hp
  have hliftG_inj : Function.Injective liftG := by
    intro g₁ g₂ heq; ext y
    apply (algebraMap L Lext).injective
    rw [← hliftG_L g₁ y, ← hliftG_L g₂ y, heq]
  have hliftG_mul : ∀ g₁ g₂ : L ≃ₐ[F] L, liftG (g₁ * g₂) = liftG g₁ * liftG g₂ := by
    intro g₁ g₂; ext z
    rcases adjoinRoot_quad_rep (-3 : L) z with ⟨u, v, rfl⟩
    simp only [map_add, map_mul]
    change liftG (g₁ * g₂) (algebraMap L Lext u) +
      liftG (g₁ * g₂) (algebraMap L Lext v) * liftG (g₁ * g₂) βL =
      (liftG g₁ * liftG g₂) (algebraMap L Lext u) +
      (liftG g₁ * liftG g₂) (algebraMap L Lext v) * (liftG g₁ * liftG g₂) βL
    simp [hliftG_L, hliftG_β]
  have hliftG_one : liftG 1 = 1 := by
    ext z
    rcases adjoinRoot_quad_rep (-3 : L) z with ⟨u, v, rfl⟩
    simp only [map_add, map_mul]
    change liftG 1 (algebraMap L Lext u) + liftG 1 (algebraMap L Lext v) * liftG 1 βL =
      algebraMap L Lext u + algebraMap L Lext v * βL
    simp [hliftG_L, hliftG_β]
  have hcard_ge : Module.finrank K Lext ≤ Nat.card (Lext ≃ₐ[K] Lext) := by
    rw [hfinK, ← IsGalois.card_aut_eq_finrank F L]
    exact Nat.card_le_card_of_injective liftG hliftG_inj
  have hcard_le : Nat.card (Lext ≃ₐ[K] Lext) ≤ Module.finrank K Lext := by
    have h1 := IntermediateField.finrank_fixedField_eq_card (⊤ : Subgroup (Lext ≃ₐ[K] Lext))
    have h2 := Module.finrank_mul_finrank K
      (IntermediateField.fixedField (⊤ : Subgroup (Lext ≃ₐ[K] Lext))) Lext
    have h3 : 0 < Module.finrank K
        (IntermediateField.fixedField (⊤ : Subgroup (Lext ≃ₐ[K] Lext))) := Module.finrank_pos
    have h4 : Nat.card (Lext ≃ₐ[K] Lext) = Nat.card (⊤ : Subgroup (Lext ≃ₐ[K] Lext)) :=
      Nat.card_congr
        { toFun := fun g => ⟨g, Subgroup.mem_top g⟩
          invFun := fun g => g.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h4, ← h1]; nlinarith
  have hcard_eq : Nat.card (Lext ≃ₐ[K] Lext) = Module.finrank K Lext :=
    le_antisymm hcard_le hcard_ge
  haveI : IsGalois K Lext := IsGalois.of_card_aut_eq_finrank K Lext hcard_eq
  have hliftG_surj : Function.Surjective liftG := by
    letI : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
    letI : Fintype (Lext ≃ₐ[K] Lext) := Fintype.ofFinite _
    exact ((Fintype.bijective_iff_injective_and_card liftG).mpr
      ⟨hliftG_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          hcard_eq, hfinK, IsGalois.card_aut_eq_finrank F L]⟩).2
  have hcomm_ext : ∀ g₁ g₂ : Lext ≃ₐ[K] Lext, g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂
    rcases hliftG_surj g₁ with ⟨a₁, rfl⟩
    rcases hliftG_surj g₂ with ⟨a₂, rfl⟩
    rw [← hliftG_mul, ← hliftG_mul, hcommL]
  have hexp3_ext : ∀ g : Lext ≃ₐ[K] Lext, g ^ 3 = 1 := by
    intro g
    rcases hliftG_surj g with ⟨a, rfl⟩
    have hmk := map_pow (MonoidHom.mk' liftG hliftG_mul) a 3
    exact hmk.symm.trans ((congrArg (MonoidHom.mk' liftG hliftG_mul) (hexp3L a)).trans (map_one _))
  -- Build flip3 (fixes L, βL ↦ -βL) and ρL_ext (extends ρL, fixes βL)
  let flip3_hom : Lext →ₐ[L] Lext :=
    AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (-3 : L)) (Algebra.ofId L Lext) (-βL) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat])
  have hflip3_β0 : flip3_hom βL = -βL := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hflip3_comp : flip3_hom.comp flip3_hom = AlgHom.id L Lext := by
    apply AdjoinRoot.algHom_ext
    change flip3_hom (flip3_hom βL) = βL
    rw [hflip3_β0, map_neg, hflip3_β0, neg_neg]
  let flip3_ae : Lext ≃ₐ[L] Lext := AlgEquiv.ofAlgHom flip3_hom flip3_hom hflip3_comp hflip3_comp
  let flip3 : Lext ≃+* Lext := flip3_ae.toRingEquiv
  have hflip3_L : ∀ y : L, flip3 (algebraMap L Lext y) = algebraMap L Lext y := fun y =>
    flip3_ae.commutes y
  have hflip3_β : flip3 βL = -βL := hflip3_β0
  let fρ : L →+* Lext := (algebraMap L Lext).comp ρL.toRingHom
  let ρext_hom : Lext →+* Lext := AdjoinRoot.lift fρ βL (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat])
  let fρ' : L →+* Lext := (algebraMap L Lext).comp ρL.symm.toRingHom
  let ρext_inv : Lext →+* Lext := AdjoinRoot.lift fρ' βL (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat])
  let ρL_ext : Lext ≃+* Lext := RingEquiv.ofRingHom ρext_hom ρext_inv
    (by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro y
        change ρext_hom (ρext_inv (AdjoinRoot.of _ y)) = AdjoinRoot.of _ y
        dsimp only [ρext_hom, ρext_inv]
        rw [AdjoinRoot.lift_of, show fρ' y = AdjoinRoot.of _ (ρL.symm y) from rfl,
          AdjoinRoot.lift_of]
        simp [fρ]; rfl
      · change ρext_hom (ρext_inv βL) = βL
        dsimp only [ρext_hom, ρext_inv, βL]
        rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root])
    (by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro y
        change ρext_inv (ρext_hom (AdjoinRoot.of _ y)) = AdjoinRoot.of _ y
        dsimp only [ρext_hom, ρext_inv]
        rw [AdjoinRoot.lift_of, show fρ y = AdjoinRoot.of _ (ρL y) from rfl,
          AdjoinRoot.lift_of]
        simp [fρ']; rfl
      · change ρext_inv (ρext_hom βL) = βL
        dsimp only [ρext_hom, ρext_inv, βL]
        rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root])
  have hρp : Polynomial.eval₂ fρ βL (Polynomial.X ^ 2 - Polynomial.C (-3 : L)) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβL2, map_ofNat]
  have hρext_L : ∀ y : L, ρL_ext (algebraMap L Lext y) = algebraMap L Lext (ρL y) := fun y => by
    exact AdjoinRoot.lift_of (f := (Polynomial.X ^ 2 - Polynomial.C (-3 : L))) hρp
  have hρext_β : ρL_ext βL = βL := by
    exact AdjoinRoot.lift_root (f := (Polynomial.X ^ 2 - Polynomial.C (-3 : L))) hρp
  have hflip3_comm : ∀ g : Lext ≃ₐ[K] Lext, ∀ y : Lext, flip3 (g y) = g (flip3 y) := by
    intro g y
    rcases hliftG_surj g with ⟨a, rfl⟩
    rcases adjoinRoot_quad_rep (-3 : L) y with ⟨u, v, rfl⟩
    simp only [map_add, map_mul]
    change flip3 (liftG a (algebraMap L Lext u)) + flip3 (liftG a (algebraMap L Lext v)) * flip3 (liftG a βL) =
      liftG a (flip3 (algebraMap L Lext u)) + liftG a (flip3 (algebraMap L Lext v)) * liftG a (flip3 βL)
    rw [hliftG_L, hliftG_L, hliftG_β, hflip3_L, hflip3_L, hflip3_L, hflip3_L, hliftG_L, hliftG_L,
      hflip3_β]
    simp only [map_neg, hliftG_β]
  have hρext_inv : ∀ g : Lext ≃ₐ[K] Lext, ∀ y : Lext, ρL_ext (g y) = g⁻¹ (ρL_ext y) := by
    intro g y
    rcases hliftG_surj g with ⟨a, rfl⟩
    have hinv_eq : (liftG a)⁻¹ = liftG a⁻¹ :=
      (map_inv (MonoidHom.mk' liftG hliftG_mul) a).symm
    rw [hinv_eq]
    rcases adjoinRoot_quad_rep (-3 : L) y with ⟨u, v, rfl⟩
    simp only [map_add, map_mul]
    change ρL_ext (liftG a (algebraMap L Lext u)) + ρL_ext (liftG a (algebraMap L Lext v)) * ρL_ext (liftG a βL) =
      liftG a⁻¹ (ρL_ext (algebraMap L Lext u)) + liftG a⁻¹ (ρL_ext (algebraMap L Lext v)) * liftG a⁻¹ (ρL_ext βL)
    rw [hliftG_L, hliftG_L, hliftG_β, hρext_L, hρext_L, hρext_L, hρext_L, hliftG_L, hliftG_L,
      hρext_β, hliftG_β, hρL_conj, hρL_conj]
  refine ⟨Lext, inferInstance, inferInstance, inferInstance, inferInstance, flip3, ρL_ext,
    hcomm_ext, hexp3_ext,
    by rw [hcard_eq, hfinK, IsGalois.card_aut_eq_finrank F L],
    unram_of_compositum F K L Lext (finrank_adjoinRoot_quad (-3 : L)) hexp3_ext hunramL,
    fun a => by
      rw [← IsScalarTower.algebraMap_apply F K Lext, IsScalarTower.algebraMap_apply F L Lext, hflip3_L],
    by change flip3 (embK β) = -embK β; rw [hembK_β, hflip3_β],
    fun _ _ => trivial,
    fun a a' ha => by
      rw [← IsScalarTower.algebraMap_apply F K Lext, IsScalarTower.algebraMap_apply F L Lext,
        ← IsScalarTower.algebraMap_apply F K Lext, IsScalarTower.algebraMap_apply F L Lext,
        hρext_L, ha],
    by change ρL_ext (embK β) = embK β; rw [hembK_β, hρext_β],
    hflip3_comm, hρext_inv⟩

private lemma biquad_fix_sigma {Kp K : Type*} [Field Kp] [Field K] [CharZero K]
    [Algebra ℚ K] [Algebra Kp K]
    (β : K) (hβ_ne0 : β ≠ 0) (σ : K ≃ₐ[ℚ] K)
    (hσ_Kp : ∀ a : Kp, σ (algebraMap Kp K a) = algebraMap Kp K a)
    (hσ_β : σ β = -β)
    (hspan : ∀ z : K, ∃ a b : Kp, z = algebraMap Kp K a + algebraMap Kp K b * β) :
    ∀ z : K, σ z = z → ∃ a : Kp, algebraMap Kp K a = z := by
  intro z hz
  rcases hspan z with ⟨a, b, rfl⟩
  rw [map_add, map_mul, hσ_Kp, hσ_Kp, hσ_β] at hz
  have hb0 : algebraMap Kp K b = 0 := by
    have h2bβ : 2 * algebraMap Kp K b * β = 0 := by linear_combination -hz
    rcases mul_eq_zero.mp h2bβ with h2b | hβ0
    · rcases mul_eq_zero.mp h2b with h2 | hb
      · norm_num at h2
      · exact hb
    · exact absurd hβ0 hβ_ne0
  exact ⟨a, by rw [hb0, zero_mul, add_zero]⟩

private lemma biquad_fix_sigma_tau
    {Kp Km K : Type*} [Field Kp] [Field Km] [Field K] [CharZero K]
    [Algebra ℚ Kp] [Algebra ℚ Km] [Algebra ℚ K] [Algebra Kp K] [IsScalarTower ℚ Kp K]
    (D : ℤ) (αp : Kp) (αm : Km) (β γ : K)
    (hαp_ne0 : αp ≠ 0) (hβ2 : β ^ 2 = -3)
    (hKp_no3 : ∀ r : Kp, r ^ 2 ≠ -3)
    (σ τ : K ≃ₐ[ℚ] K) (ιp : Kp ≃ₐ[ℚ] Kp) (embKm : Km →ₐ[ℚ] K)
    (hσ_Kp : ∀ a : Kp, σ (algebraMap Kp K a) = algebraMap Kp K a)
    (hτ_Kp : ∀ a : Kp, τ (algebraMap Kp K a) = algebraMap Kp K (ιp a))
    (hσ_β : σ β = -β) (hτ_β : τ β = β) (hιp_root : ιp αp = -αp)
    (hembKm_root : embKm αm = γ)
    (hγ_eq : γ = if (3 : ℤ) ∣ D then algebraMap Kp K αp * β / 3 else algebraMap Kp K αp * β)
    (hspanK : ∀ z : K, ∃ a b : Kp, z = algebraMap Kp K a + algebraMap Kp K b * β)
    (hspanKp : ∀ a : Kp, ∃ q₀ q₁ : ℚ, a = algebraMap ℚ Kp q₀ + algebraMap ℚ Kp q₁ * αp) :
    ∀ z : K, σ (τ z) = z → ∃ a : Km, embKm a = z := by
  intro z hz
  rcases hspanK z with ⟨a, b, rfl⟩
  rcases hspanKp a with ⟨a₀, a₁, rfl⟩
  rcases hspanKp b with ⟨b₀, b₁, rfl⟩
  have hστ_q : ∀ q₀ q₁ : ℚ,
      σ (τ (algebraMap Kp K (algebraMap ℚ Kp q₀ + algebraMap ℚ Kp q₁ * αp))) =
        algebraMap Kp K (algebraMap ℚ Kp q₀ - algebraMap ℚ Kp q₁ * αp) := fun q₀ q₁ => by
    rw [hτ_Kp, hσ_Kp]; congr 1
    rw [map_add, map_mul, ιp.commutes, ιp.commutes, hιp_root]; ring
  rw [map_add, map_add, map_mul, map_mul, hστ_q, hστ_q, hτ_β, hσ_β] at hz
  have hdiff : algebraMap Kp K (2 * algebraMap ℚ Kp a₁ * αp) +
      algebraMap Kp K (2 * algebraMap ℚ Kp b₀) * β = 0 := by
    have h1 : algebraMap Kp K (algebraMap ℚ Kp a₀ + algebraMap ℚ Kp a₁ * αp) -
        algebraMap Kp K (algebraMap ℚ Kp a₀ - algebraMap ℚ Kp a₁ * αp) =
        algebraMap Kp K (2 * algebraMap ℚ Kp a₁ * αp) := by rw [← map_sub]; congr 1; ring
    have h2 : algebraMap Kp K (algebraMap ℚ Kp b₀ + algebraMap ℚ Kp b₁ * αp) +
        algebraMap Kp K (algebraMap ℚ Kp b₀ - algebraMap ℚ Kp b₁ * αp) =
        algebraMap Kp K (2 * algebraMap ℚ Kp b₀) := by rw [← map_add]; congr 1; ring
    linear_combination -hz - h1 - β * h2
  have hβ_not_Kp : ∀ u : Kp, β ≠ algebraMap Kp K u := fun u hu =>
    hKp_no3 u ((algebraMap Kp K).injective (by rw [map_pow, ← hu, hβ2, map_neg, map_ofNat]))
  have hb0_zero : b₀ = 0 := by
    by_contra hne0
    have h2ne : algebraMap Kp K (2 * algebraMap ℚ Kp b₀) ≠ 0 := by
      intro h0
      have h1 : 2 * algebraMap ℚ Kp b₀ = 0 := (algebraMap Kp K).injective (by simpa using h0)
      have h2 : algebraMap ℚ Kp (2 * b₀) = algebraMap ℚ Kp 0 := by
        rw [map_mul, map_ofNat, map_zero]; exact h1
      have h3 : 2 * b₀ = 0 := (algebraMap ℚ Kp).injective h2
      exact hne0 (by linarith)
    exact hβ_not_Kp (-(2 * algebraMap ℚ Kp a₁ * αp) / (2 * algebraMap ℚ Kp b₀))
      (by rw [map_div₀, map_neg]; field_simp [h2ne]; linear_combination hdiff)
  have ha1_zero : a₁ = 0 := by
    rw [hb0_zero, map_zero, mul_zero, map_zero, zero_mul, add_zero] at hdiff
    have h0 : 2 * algebraMap ℚ Kp a₁ * αp = 0 := (algebraMap Kp K).injective (by simpa using hdiff)
    rcases mul_eq_zero.mp h0 with h2a | hα0
    · have h2 : algebraMap ℚ Kp (2 * a₁) = algebraMap ℚ Kp 0 := by
        rw [map_mul, map_ofNat, map_zero]; exact h2a
      have h3 : 2 * a₁ = 0 := (algebraMap ℚ Kp).injective h2
      linarith
    · exact absurd hα0 hαp_ne0
  rw [ha1_zero, hb0_zero]
  simp only [map_zero, zero_mul, add_zero, zero_add]
  by_cases h3d : (3 : ℤ) ∣ D
  · refine ⟨algebraMap ℚ Km a₀ + algebraMap ℚ Km (3 * b₁) * αm, ?_⟩
    simp only [map_add, map_mul, map_ofNat, embKm.commutes, hembKm_root,
      ← IsScalarTower.algebraMap_apply ℚ Kp K]
    rw [hγ_eq, if_pos h3d]; ring
  · refine ⟨algebraMap ℚ Km a₀ + algebraMap ℚ Km b₁ * αm, ?_⟩
    simp only [map_add, map_mul, embKm.commutes, hembKm_root,
      ← IsScalarTower.algebraMap_apply ℚ Kp K]
    rw [hγ_eq, if_neg h3d]; ring

private lemma biquad_span_Km
    {Kp Km K : Type*} [Field Kp] [Field Km] [Field K] [CharZero K]
    [Algebra ℚ Kp] [Algebra ℚ Km] [Algebra ℚ K] [Algebra Kp K] [Algebra Km K]
    [IsScalarTower ℚ Kp K] [IsScalarTower ℚ Km K]
    (D : ℤ) (αp : Kp) (αm : Km) (β γ : K)
    (hβ2 : β ^ 2 = -3)
    (hαm_img : algebraMap Km K αm = γ)
    (hγ_eq : γ = if (3 : ℤ) ∣ D then algebraMap Kp K αp * β / 3 else algebraMap Kp K αp * β)
    (hspanK : ∀ z : K, ∃ a b : Kp, z = algebraMap Kp K a + algebraMap Kp K b * β)
    (hspanKp : ∀ a : Kp, ∃ q₀ q₁ : ℚ, a = algebraMap ℚ Kp q₀ + algebraMap ℚ Kp q₁ * αp) :
    ∀ z : K, ∃ a b : Km, z = algebraMap Km K a + algebraMap Km K b * β := by
  intro z
  rcases hspanK z with ⟨a, b, rfl⟩
  rcases hspanKp a with ⟨a₀, a₁, rfl⟩
  rcases hspanKp b with ⟨b₀, b₁, rfl⟩
  by_cases h3d : (3 : ℤ) ∣ D
  · refine ⟨algebraMap ℚ Km a₀ + algebraMap ℚ Km (3 * b₁) * αm,
      algebraMap ℚ Km b₀ - algebraMap ℚ Km a₁ * αm, ?_⟩
    simp only [map_add, map_sub, map_mul, map_ofNat, hαm_img,
      ← IsScalarTower.algebraMap_apply ℚ Kp K, ← IsScalarTower.algebraMap_apply ℚ Km K]
    rw [hγ_eq, if_pos h3d]
    linear_combination algebraMap ℚ K a₁ * algebraMap Kp K αp * hβ2 / 3
  · refine ⟨algebraMap ℚ Km a₀ + algebraMap ℚ Km b₁ * αm,
      algebraMap ℚ Km b₀ - algebraMap ℚ Km (a₁ / 3) * αm, ?_⟩
    simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, hαm_img,
      ← IsScalarTower.algebraMap_apply ℚ Kp K, ← IsScalarTower.algebraMap_apply ℚ Km K]
    rw [hγ_eq, if_neg h3d]
    linear_combination algebraMap ℚ K a₁ * algebraMap Kp K αp * hβ2 / 3

set_option maxHeartbeats 800000 in
private lemma biquad_setup (D : ℤ) (hD_sq : Squarefree D) (hD_gt1 : 1 < D)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)))]
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (reflect D : ℚ)))] :
    let Kp := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))
    let Km := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (reflect D : ℚ))
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra Kp K) (_ : IsScalarTower ℚ Kp K)
      (_ : Algebra Km K) (_ : IsScalarTower ℚ Km K)
      (β ζ : K) (σ τ : K ≃ₐ[ℚ] K) (ιp : Kp ≃ₐ[ℚ] Kp) (ιm : Km ≃ₐ[ℚ] Km),
      Module.finrank Kp K = 2 ∧
      Module.finrank Km K = 2 ∧
      β ^ 2 = -3 ∧
      IsPrimitiveRoot ζ 3 ∧
      (∀ z : K, σ (σ z) = z) ∧
      (∀ z : K, τ (τ z) = z) ∧
      (∀ z : K, σ (τ z) = τ (σ z)) ∧
      σ ζ = ζ⁻¹ ∧
      τ ζ = ζ ∧
      σ β = -β ∧
      τ β = β ∧
      (∀ a : Kp, σ (algebraMap Kp K a) = algebraMap Kp K a) ∧
      (∀ a : Kp, τ (algebraMap Kp K a) = algebraMap Kp K (ιp a)) ∧
      (∀ a : Km, τ (algebraMap Km K a) = algebraMap Km K (ιm a)) ∧
      (∀ a : Km, σ (τ (algebraMap Km K a)) = algebraMap Km K a) ∧
      ιp (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))) =
        -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)) ∧
      ιm (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (reflect D : ℚ))) =
        -AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (reflect D : ℚ)) ∧
      (∀ z : K, σ z = z → ∃ a : Kp, algebraMap Kp K a = z) ∧
      (∀ z : K, σ (τ z) = z → ∃ a : Km, algebraMap Km K a = z) ∧
      (∀ z : K, ∃ a b : Kp, z = algebraMap Kp K a + algebraMap Kp K b * β) ∧
      (∀ z : K, ∃ a b : Km, z = algebraMap Km K a + algebraMap Km K b * β) := by
  have hD_ne1 : D ≠ 1 := by omega
  have hD_ne3 : D ≠ -3 := by omega
  set D' : ℤ := reflect D
  let Kp := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))
  let Km := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ))
  letI : NumberField Kp := numberField_adjoinRoot_quad D
  letI : NumberField Km := numberField_adjoinRoot_quad D'
  have hKp_no3 : ∀ r : Kp, r ^ 2 ≠ -3 := quad_no_sqrt_neg_three hD_sq hD_ne1 hD_ne3
  have hirr_K : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : Kp)) :=
    quadratic_irreducible_of_no_root (-3 : Kp) hKp_no3
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : Kp))) := ⟨hirr_K⟩
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (-3 : Kp))
  haveI : FiniteDimensional Kp K :=
    (AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num) (-3 : Kp))).finite
  haveI : FiniteDimensional ℚ K := FiniteDimensional.trans ℚ Kp K
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap Kp K).injective
  haveI : NumberField K := ⟨⟩
  let αp : Kp := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))
  let αm : Km := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ))
  let α : K := algebraMap Kp K αp
  let β : K := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (-3 : Kp))
  have hαp2 : αp ^ 2 = (D : Kp) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
    simpa [αp] using h
  have hαm2 : αm ^ 2 = (D' : Km) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
    simpa [αm] using h
  have hα2 : α ^ 2 = (D : K) := by
    calc α ^ 2 = algebraMap Kp K (αp ^ 2) := (map_pow (algebraMap Kp K) αp 2).symm
      _ = algebraMap Kp K (D : Kp) := congrArg (algebraMap Kp K) hαp2
      _ = (D : K) := map_intCast (algebraMap Kp K) D
  have hβ2 : β ^ 2 = -3 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (-3 : Kp))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
    simpa [β, map_ofNat] using h
  let ζ : K := (-1 + β) / 2
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp only [ζ]
    have hcalc : ((-1 + β) / 2) ^ 3 = (-1 + 3 * β - 3 * β ^ 2 + β * β ^ 2) / 8 := by ring
    rw [hcalc, hβ2]; ring
  have hζne1 : ζ ≠ 1 := by
    intro h1
    have hβ3 : β = 3 := by dsimp only [ζ] at h1; linear_combination 2 * h1
    have h9 : (9 : K) = -3 := by calc (9 : K) = 3 ^ 2 := by norm_num
      _ = β ^ 2 := by rw [hβ3]
      _ = -3 := hβ2
    have h12 : (12 : K) = 0 := by linear_combination h9
    norm_num at h12
  have hζprim : IsPrimitiveRoot ζ 3 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hζ3, fun l hl => ?_⟩
    have hdiv : orderOf ζ ∣ 3 := orderOf_dvd_of_pow_eq_one hζ3
    have hne1 : orderOf ζ ≠ 1 := fun h1 => hζne1 (orderOf_eq_one_iff.mp h1)
    have hord3 : orderOf ζ = 3 := by
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdiv with h1 | h3
      · exact absurd h1 hne1
      · exact h3
    rw [← hord3]; exact orderOf_dvd_of_pow_eq_one hl
  obtain ⟨σ, hσ_Kp, hσ_β, hσ2⟩ : ∃ σ : K ≃ₐ[ℚ] K,
      (∀ a : Kp, σ (algebraMap Kp K a) = algebraMap Kp K a) ∧
      σ β = -β ∧ (∀ z : K, σ (σ z) = z) := by
    let σ_hom : K →ₐ[Kp] K :=
      AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (-3 : Kp)) (Algebra.ofId Kp K) (-β) (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβ2, map_ofNat])
    have hσ_β0 : σ_hom β = -β := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hσ_comp : σ_hom.comp σ_hom = AlgHom.id Kp K := by
      apply AdjoinRoot.algHom_ext
      change σ_hom (σ_hom β) = β
      rw [hσ_β0, map_neg, hσ_β0, neg_neg]
    let σ_ae : K ≃ₐ[Kp] K := AlgEquiv.ofAlgHom σ_hom σ_hom hσ_comp hσ_comp
    exact ⟨σ_ae.restrictScalars ℚ, fun a => σ_ae.commutes a, hσ_β0,
      fun z => DFunLike.congr_fun hσ_comp z⟩
  have hσ_α : σ α = α := hσ_Kp αp
  have hσ_ζ : σ ζ = ζ⁻¹ := by
    have hinv : ζ * ((-1 - β) / 2) = 1 := by
      dsimp only [ζ]
      have hcalc : (-1 + β) / 2 * ((-1 - β) / 2) = (1 - β ^ 2) / 4 := by ring
      rw [hcalc, hβ2]; ring
    have hval : σ ζ = (-1 - β) / 2 := by
      dsimp only [ζ]
      simp only [map_div₀, map_add, map_neg, map_one, map_ofNat, hσ_β]
      ring
    rw [hval]; exact eq_inv_of_mul_eq_one_right hinv
  obtain ⟨ιp, hιp_root, hιp2⟩ : ∃ ιp : Kp ≃ₐ[ℚ] Kp, ιp αp = -αp ∧ ∀ a : Kp, ιp (ιp a) = a := by
    let ιp_hom : Kp →ₐ[ℚ] Kp :=
      AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)) (Algebra.ofId ℚ Kp) (-αp) (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hαp2])
    have hιp_root0 : ιp_hom αp = -αp := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hιp_comp : ιp_hom.comp ιp_hom = AlgHom.id ℚ Kp := by
      apply AdjoinRoot.algHom_ext
      change ιp_hom (ιp_hom αp) = αp
      rw [hιp_root0, map_neg, hιp_root0, neg_neg]
    exact ⟨AlgEquiv.ofAlgHom ιp_hom ιp_hom hιp_comp hιp_comp, hιp_root0,
      fun a => DFunLike.congr_fun hιp_comp a⟩
  obtain ⟨ιm, hιm_root⟩ : ∃ ιm : Km ≃ₐ[ℚ] Km, ιm αm = -αm := by
    let ιm_hom : Km →ₐ[ℚ] Km :=
      AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ)) (Algebra.ofId ℚ Km) (-αm) (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hαm2])
    have hιm_root0 : ιm_hom αm = -αm := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hιm_comp : ιm_hom.comp ιm_hom = AlgHom.id ℚ Km := by
      apply AdjoinRoot.algHom_ext
      change ιm_hom (ιm_hom αm) = αm
      rw [hιm_root0, map_neg, hιm_root0, neg_neg]
    exact ⟨AlgEquiv.ofAlgHom ιm_hom ιm_hom hιm_comp hιm_comp, hιm_root0⟩
  obtain ⟨τ, hτ_Kp', hτ_β, hτ2⟩ : ∃ τ : K ≃ₐ[ℚ] K,
      (∀ a : Kp, τ (algebraMap Kp K a) = algebraMap Kp K (ιp a)) ∧
      τ β = β ∧ (∀ z : K, τ (τ z) = z) := by
    let f_τ : Kp →+* K := (algebraMap Kp K).comp ιp.toRingHom
    let τ_ring : K →+* K := AdjoinRoot.lift f_τ β (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hβ2, map_ofNat])
    have hτ_Kp : ∀ a : Kp, τ_ring (algebraMap Kp K a) = algebraMap Kp K (ιp a) := fun a =>
      AdjoinRoot.lift_of _
    have hτ_β0 : τ_ring β = β := AdjoinRoot.lift_root _
    have hτ_comp : τ_ring.comp τ_ring = RingHom.id K := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro a
        change τ_ring (τ_ring (algebraMap Kp K a)) = algebraMap Kp K a
        rw [hτ_Kp, hτ_Kp, hιp2]
      · change τ_ring (τ_ring β) = β; rw [hτ_β0, hτ_β0]
    let τ0 : K ≃ₐ[ℚ] K :=
      AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom τ_ring τ_ring hτ_comp hτ_comp) (fun q => by
        change τ_ring (algebraMap ℚ K q) = algebraMap ℚ K q
        rw [IsScalarTower.algebraMap_apply ℚ Kp K, hτ_Kp, ιp.commutes])
    exact ⟨τ0, hτ_Kp, hτ_β0, fun z => DFunLike.congr_fun hτ_comp z⟩
  have hτ_α : τ α = -α := by rw [show α = algebraMap Kp K αp from rfl, hτ_Kp', hιp_root, map_neg]
  have hτ_ζ : τ ζ = ζ := by
    dsimp only [ζ]
    simp only [map_div₀, map_add, map_neg, map_one, map_ofNat, hτ_β]
  have hστ_comm : ∀ z : K, σ (τ z) = τ (σ z) := by
    intro z
    rcases adjoinRoot_quad_rep (-3 : Kp) z with ⟨a, b, rfl⟩
    change σ (τ (algebraMap Kp K a + algebraMap Kp K b * β)) =
      τ (σ (algebraMap Kp K a + algebraMap Kp K b * β))
    simp only [map_add, map_mul, hσ_Kp, hτ_Kp', hσ_β, hτ_β, map_neg]
  let γ : K := if (3 : ℤ) ∣ D then α * β / 3 else α * β
  have hγ2 : γ ^ 2 = (D' : K) := by
    dsimp only [γ, D', reflect]
    split_ifs with h3d
    · rcases h3d with ⟨k, hk⟩
      have hdiv : D / 3 = k := by omega
      have hα2k : α ^ 2 = 3 * (k : K) := by
        have hDq : (D : ℚ) = 3 * (k : ℚ) := by exact_mod_cast hk
        calc α ^ 2
            = (D : K) := hα2
          _ = algebraMap ℚ K (D : ℚ) := (map_intCast (algebraMap ℚ K) D).symm
          _ = algebraMap ℚ K (3 * (k : ℚ)) := congrArg (algebraMap ℚ K) hDq
          _ = 3 * algebraMap ℚ K (k : ℚ) := by rw [map_mul, map_ofNat]
          _ = 3 * (k : K) := congrArg (3 * ·) (map_intCast (algebraMap ℚ K) k)
      rw [hdiv]
      have hcalc : (α * β / 3) ^ 2 = α ^ 2 * β ^ 2 / 9 := by ring
      rw [hcalc, hα2k, hβ2]; simp only [Int.cast_neg]; ring
    · have h3Dq : ((-3 * D : ℤ) : ℚ) = -3 * (D : ℚ) := by push_cast; ring
      have hneg3 : (-3 : K) = algebraMap ℚ K (-3 : ℚ) := by simp only [map_neg, map_ofNat]
      calc (α * β) ^ 2
          = α ^ 2 * β ^ 2 := by ring
        _ = (D : K) * (-3 : K) := by rw [hα2, hβ2]
        _ = (-3 : K) * (D : K) := mul_comm _ _
        _ = algebraMap ℚ K (-3 : ℚ) * algebraMap ℚ K (D : ℚ) :=
            congrArg₂ (· * ·) hneg3 (map_intCast (algebraMap ℚ K) D).symm
        _ = algebraMap ℚ K (-3 * (D : ℚ)) := (map_mul (algebraMap ℚ K) _ _).symm
        _ = algebraMap ℚ K ((-3 * D : ℤ) : ℚ) := congrArg (algebraMap ℚ K) h3Dq.symm
        _ = ((-3 * D : ℤ) : K) := map_intCast (algebraMap ℚ K) (-3 * D)
  have hσ_γ : σ γ = -γ := by
    dsimp only [γ]; split_ifs
    · rw [map_div₀, map_mul, map_ofNat, hσ_α, hσ_β]; ring
    · rw [map_mul, hσ_α, hσ_β]; ring
  have hτ_γ : τ γ = -γ := by
    dsimp only [γ]; split_ifs
    · rw [map_div₀, map_mul, map_ofNat, hτ_α, hτ_β]; ring
    · rw [map_mul, hτ_α, hτ_β]; ring
  obtain ⟨embKm, hembKm_root⟩ : ∃ embKm : Km →ₐ[ℚ] K, embKm αm = γ :=
    ⟨AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ)) (Algebra.ofId ℚ K) γ (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; simp [hγ2]),
      AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  have hβ_ne0 : β ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hβ2; norm_num at hβ2
  have hαp_ne0 : αp ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hαp2
    have hD0 : (D : Kp) = 0 := hαp2.symm
    have hD0' : (D : ℚ) = 0 := by
      apply (algebraMap ℚ Kp).injective
      rw [map_intCast, map_zero]; exact hD0
    have : D = 0 := by exact_mod_cast hD0'
    omega
  have hfix_σ : ∀ z : K, σ z = z → ∃ a : Kp, algebraMap Kp K a = z :=
    biquad_fix_sigma β hβ_ne0 σ hσ_Kp hσ_β (adjoinRoot_quad_rep (-3 : Kp))
  have hfix_στ : ∀ z : K, σ (τ z) = z → ∃ a : Km, embKm a = z :=
    biquad_fix_sigma_tau D αp αm β γ hαp_ne0 hβ2 hKp_no3 σ τ ιp embKm
      hσ_Kp hτ_Kp' hσ_β hτ_β hιp_root hembKm_root rfl
      (adjoinRoot_quad_rep (-3 : Kp)) (adjoinRoot_quad_rep (D : ℚ))
  letI : Algebra Km K := embKm.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ Km K := IsScalarTower.of_algebraMap_eq (fun q => (embKm.commutes q).symm)
  haveI : FiniteDimensional Km K := Module.Finite.of_restrictScalars_finite ℚ Km K
  have hfinKmK : Module.finrank Km K = 2 := by
    have h1 := Module.finrank_mul_finrank ℚ Km K
    have h2 := Module.finrank_mul_finrank ℚ Kp K
    rw [finrank_adjoinRoot_quad (D' : ℚ)] at h1
    rw [finrank_adjoinRoot_quad (D : ℚ), finrank_adjoinRoot_quad (-3 : Kp)] at h2
    omega
  have hτ_Km : ∀ a : Km, τ (algebraMap Km K a) = algebraMap Km K (ιm a) := fun a => by
    rcases adjoinRoot_quad_rep (D' : ℚ) a with ⟨q₀, q₁, rfl⟩
    change τ (embKm (algebraMap ℚ Km q₀ + algebraMap ℚ Km q₁ * αm)) =
      embKm (ιm (algebraMap ℚ Km q₀ + algebraMap ℚ Km q₁ * αm))
    simp only [map_add, map_mul, embKm.commutes, τ.commutes, ιm.commutes, hembKm_root,
      hιm_root, map_neg, hτ_γ]
  have hστ_Km : ∀ a : Km, σ (τ (algebraMap Km K a)) = algebraMap Km K a := fun a => by
    rcases adjoinRoot_quad_rep (D' : ℚ) a with ⟨q₀, q₁, rfl⟩
    change σ (τ (embKm (algebraMap ℚ Km q₀ + algebraMap ℚ Km q₁ * αm))) =
      embKm (algebraMap ℚ Km q₀ + algebraMap ℚ Km q₁ * αm)
    simp only [map_add, map_mul, embKm.commutes, τ.commutes, σ.commutes, hembKm_root,
      hτ_γ, map_neg, hσ_γ]
    ring
  have hK_span_Km : ∀ z : K, ∃ a b : Km, z = algebraMap Km K a + algebraMap Km K b * β :=
    biquad_span_Km D αp αm β γ hβ2 hembKm_root rfl
      (adjoinRoot_quad_rep (-3 : Kp)) (adjoinRoot_quad_rep (D : ℚ))
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    β, ζ, σ, τ, ιp, ιm, finrank_adjoinRoot_quad (-3 : Kp), hfinKmK, hβ2, hζprim,
    hσ2, hτ2, hστ_comm, hσ_ζ, hτ_ζ, hσ_β, hτ_β, hσ_Kp, hτ_Kp', hτ_Km, hστ_Km,
    hιp_root, hιm_root, hfix_σ, hfix_στ, adjoinRoot_quad_rep (-3 : Kp), hK_span_Km⟩

-- ============================================================
-- The four sub-hypotheses H1..H4
-- ============================================================

/-- H1: Kummer duality with commuting involutions for finite abelian exponent-3 extensions. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (ζ : K) (_ : IsPrimitiveRoot ζ 3)
    (σ τ : K ≃+* K)
    (_ : ∀ x : K, σ (σ x) = x)
    (_ : ∀ x : K, τ (τ x) = x)
    (_ : ∀ x : K, σ (τ x) = τ (σ x))
    (_ : σ ζ = ζ⁻¹)
    (_ : τ ζ = ζ)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (_ : ∀ g h : L ≃ₐ[K] L, g * h = h * g)
    (_ : ∀ g : L ≃ₐ[K] L, g ^ 3 = 1)
    (σL τL : L ≃+* L)
    (_ : ∀ x : K, σL (algebraMap K L x) = algebraMap K L (σ x))
    (_ : ∀ x : K, τL (algebraMap K L x) = algebraMap K L (τ x))
    (_ : ∀ g : L ≃ₐ[K] L, ∀ y : L, τL (g y) = g⁻¹ (τL y))
    (flip : Bool)
    (_ : ∀ g : L ≃ₐ[K] L, ∀ y : L, σL (g y) = (if flip then g⁻¹ else g) (σL y)),
    let C : Subgroup Kˣ := (powMonoidHom 3 : Kˣ →* Kˣ).range
    Nat.card (L ≃ₐ[K] L) ≤
      Nat.card { u : Kˣ ⧸ C //
        ∃ x : Kˣ, (x : Kˣ ⧸ C) = u ∧
          (∃ y : Lˣ, y ^ 3 = Units.map (algebraMap K L).toMonoidHom x) ∧
          (if flip then (Units.map σ.toMonoidHom x : Kˣ ⧸ C) = u
           else (Units.map σ.toMonoidHom x : Kˣ ⧸ C) = u⁻¹) ∧
          (Units.map τ.toMonoidHom x : Kˣ ⧸ C) = u⁻¹ }

/-- H2: Cube-ideal descent across extensions of number fields with ramification index coprime to 3. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    (∀ (p : Ideal (NumberField.RingOfIntegers K)), p.IsPrime → p ≠ ⊥ →
      ∃ (P : Ideal (NumberField.RingOfIntegers L)), P.IsPrime ∧ P.LiesOver p ∧
        0 < P.ramificationIdx (NumberField.RingOfIntegers K) ∧
        ¬ (3 ∣ P.ramificationIdx (NumberField.RingOfIntegers K))) →
    ∀ (x : Kˣ),
      (∃ J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers L)) L,
        J ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers L)) (algebraMap K L (x : K))) →
      ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K,
        I ^ 3 = FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers K)) (x : K)

/-- H3: Upper bound on the cube-ideal group V(F) of a quadratic field F = Q(sqrt(m)). -/
def H3 : Prop :=
  ∀ (m : ℤ), Squarefree m → m ≠ 1 → m ≠ -3 →
    ∀ (hm : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨hm⟩
    let F := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
    let C : Subgroup Fˣ := (powMonoidHom 3 : Fˣ →* Fˣ).range
    let V := { u : Fˣ ⧸ C //
      ∃ x : Fˣ, (x : Fˣ ⧸ C) = u ∧
        ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F,
          I ^ 3 = FractionalIdeal.spanSingleton
            (nonZeroDivisors (NumberField.RingOfIntegers F)) (x : F) }
    Finite V ∧
    Nat.card V ≤
      (if 0 < m then 3 else 1) *
        Nat.card { c : ClassGroup (NumberField.RingOfIntegers F) // c ^ 3 = 1 }

/-- H4: Existence of the 3-Hilbert class field for quadratic number fields. -/
def H4 : Prop :=
  ∀ (m : ℤ), Squarefree m →
    ∀ (hm : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))),
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨hm⟩
    let F := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : IsScalarTower ℚ F L) (_ : IsGalois F L),
      (∀ g h : L ≃ₐ[F] L, g * h = h * g) ∧
      (∀ g : L ≃ₐ[F] L, g ^ 3 = 1) ∧
      Nat.card (L ≃ₐ[F] L) =
        Nat.card { c : ClassGroup (NumberField.RingOfIntegers F) // c ^ 3 = 1 } ∧
      (∀ (p : Ideal (NumberField.RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
        ∀ (P : Ideal (NumberField.RingOfIntegers L)), P.IsPrime → P.LiesOver p →
          P.ramificationIdx (NumberField.RingOfIntegers F) = 1) ∧
      ∃ ρ : L ≃ₐ[ℚ] L,
        ρ (algebraMap F L (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) =
          - algebraMap F L (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ∧
        ∀ g : L ≃ₐ[F] L, ∀ y : L, ρ (g y) = g⁻¹ (ρ y)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  have scholz_pos_pair : ∀ (D : ℤ), Squarefree D → 1 < D →
      quadCl3 D ≤ quadCl3 (reflect D) ∧ quadCl3 (reflect D) ≤ 3 * quadCl3 D := by
    intro D hD_sq hD_gt1
    have hD_ne1 : D ≠ 1 := by omega
    have hD_ne3 : D ≠ -3 := by omega
    set D' : ℤ := reflect D
    have hD'_sq : Squarefree D' := reflect_squarefree hD_sq
    have hD'_neg : D' < 0 := by
      dsimp only [D', reflect]
      split_ifs with h3d
      · rcases h3d with ⟨k, hk⟩
        have hdiv : (3 * k) / 3 = k := by omega
        omega
      · omega
    have hD'_ne1 : D' ≠ 1 := by omega
    have hD'_ne3 : D' ≠ -3 := by
      intro h
      have hinv := reflect_invol_squarefree hD_sq
      change reflect D' = D at hinv
      rw [h] at hinv
      unfold reflect at hinv
      have : (3 : ℤ) ∣ -3 := ⟨-1, by norm_num⟩
      rw [if_pos this] at hinv
      omega
    have hirr_pos : Irreducible (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)) :=
      quad_poly_irreducible hD_sq hD_ne1
    have hirr_neg : Irreducible (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ)) :=
      quad_poly_irreducible hD'_sq hD'_ne1
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))) := ⟨hirr_pos⟩
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ))) := ⟨hirr_neg⟩
    let Kp := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))
    let Km := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ))
    letI : NumberField Kp := numberField_adjoinRoot_quad D
    letI : NumberField Km := numberField_adjoinRoot_quad D'
    have hqD : quadCl3 D = Nat.card {c : ClassGroup (NumberField.RingOfIntegers Kp) // c ^ 3 = 1} := by
      unfold quadCl3; rw [dif_pos hirr_pos]
    have hqD' : quadCl3 D' = Nat.card {c : ClassGroup (NumberField.RingOfIntegers Km) // c ^ 3 = 1} := by
      unfold quadCl3; rw [dif_pos hirr_neg]
    rw [hqD, hqD']
    have hKp_no3 : ∀ r : Kp, r ^ 2 ≠ -3 := quad_no_sqrt_neg_three hD_sq hD_ne1 hD_ne3
    have hKm_no3 : ∀ r : Km, r ^ 2 ≠ -3 := quad_no_sqrt_neg_three hD'_sq hD'_ne1 hD'_ne3
    obtain ⟨K, hFK, hNFK, hAlgKpK, hTowerKpK, hAlgKmK, hTowerKmK,
      β, ζ, σ, τ, ιp, ιm, hfinKpK, hfinKmK, hβ2, hζprim,
      hσ2, hτ2, hστ_comm, hσ_ζ, hτ_ζ, hσ_β, hτ_β, hσ_Kp, hτ_Kp, hτ_Km, hστ_Km,
      hιp_root, hιm_root, hfix_σ, hfix_στ, hK_span_Kp, hK_span_Km⟩ :=
      biquad_setup D hD_sq hD_gt1
    letI := hFK; letI := hNFK
    letI := hAlgKpK; letI := hTowerKpK
    letI := hAlgKmK; letI := hTowerKmK
    let CK : Subgroup Kˣ := (powMonoidHom 3 : Kˣ →* Kˣ).range
    let στ : K ≃ₐ[ℚ] K := τ.trans σ
    have hστ2 : ∀ z : K, στ (στ z) = z := fun z => by
      change σ (τ (σ (τ z))) = z
      rw [← hστ_comm (τ z), hτ2, hσ2]
    have hdir1 : Nat.card {c : ClassGroup (NumberField.RingOfIntegers Kp) // c ^ 3 = 1} ≤
        Nat.card {c : ClassGroup (NumberField.RingOfIntegers Km) // c ^ 3 = 1} := by
      obtain ⟨L, hFL, hNFL, hAlgL, hTowerL, hGalL, hcommL, hexp3L, hcardL, hunramL,
        ρL, hρL_root, hρL_conj⟩ := h4 D hD_sq hirr_pos
      letI := hFL; letI := hNFL; letI := hAlgL; letI := hTowerL; letI := hGalL
      obtain ⟨Lext, hFLext, hNFLext, hAlgKLext, hGalKLext, flip3, ρL_ext,
        hcomm_ext, hexp3_ext, hcard_ext, hunram_ext,
        hflip3_Kp, hflip3_β, _, hρext_Kp, hρext_β, hflip3_comm, hρext_inv⟩ :=
        compositum_package Kp K L hKp_no3 hfinKpK β hβ2 hK_span_Kp
          hcommL hexp3L hunramL ρL hρL_conj
      letI := hFLext; letI := hNFLext; letI := hAlgKLext; letI := hGalKLext
      have hρL_Kp : ∀ a : Kp, ρL (algebraMap Kp L a) = algebraMap Kp L (ιp a) := fun a => by
        rcases adjoinRoot_quad_rep (D : ℚ) a with ⟨q₀, q₁, rfl⟩
        have hq : ∀ q : ℚ, ρL (algebraMap Kp L (algebraMap ℚ Kp q)) =
            algebraMap Kp L (ιp (algebraMap ℚ Kp q)) := fun q => by
          rw [ιp.commutes, ← IsScalarTower.algebraMap_apply ℚ Kp L, ρL.commutes]
        change ρL (algebraMap Kp L (algebraMap ℚ Kp q₀ + algebraMap ℚ Kp q₁ *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)))) =
          algebraMap Kp L (ιp (algebraMap ℚ Kp q₀ + algebraMap ℚ Kp q₁ *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))))
        simp only [map_add, map_mul]
        rw [hq q₀, hq q₁, hιp_root, map_neg, hρL_root]
      have hσL_ext : ∀ z : K, flip3 (algebraMap K Lext z) = algebraMap K Lext (σ z) := fun z => by
        rcases hK_span_Kp z with ⟨a, b, rfl⟩
        simp only [map_add, map_mul]
        rw [hσ_Kp a, hσ_Kp b, hσ_β, map_neg, hflip3_Kp a, hflip3_Kp b, hflip3_β]
      have hτL_ext : ∀ z : K, ρL_ext (algebraMap K Lext z) = algebraMap K Lext (τ z) := fun z => by
        rcases hK_span_Kp z with ⟨a, b, rfl⟩
        simp only [map_add, map_mul]
        rw [hτ_Kp a, hτ_Kp b, hτ_β, hρext_β, hρext_Kp a (ιp a) (hρL_Kp a),
          hρext_Kp b (ιp b) (hρL_Kp b)]
      have hH1 := h1 K ζ hζprim σ.toRingEquiv τ.toRingEquiv hσ2 hτ2 hστ_comm hσ_ζ hτ_ζ
        Lext hcomm_ext hexp3_ext flip3 ρL_ext hσL_ext hτL_ext hρext_inv false
        (by simpa using hflip3_comm)
      have hH3 := h3 D' hD'_sq hD'_ne1 hD'_ne3 hirr_neg
      have hVM_le : Nat.card { u : Kmˣ ⧸ (powMonoidHom 3 : Kmˣ →* Kmˣ).range //
          ∃ x : Kmˣ, (x : Kmˣ ⧸ (powMonoidHom 3 : Kmˣ →* Kmˣ).range) = u ∧
            ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Km)) Km,
              I ^ 3 = FractionalIdeal.spanSingleton
                (nonZeroDivisors (NumberField.RingOfIntegers Km)) (x : Km) } ≤
          Nat.card {c : ClassGroup (NumberField.RingOfIntegers Km) // c ^ 3 = 1} := by
        have h := hH3.2; rw [if_neg (not_lt.mpr hD'_neg.le), one_mul] at h; exact h
      have hdesc_S1 : Nat.card { u : Kˣ ⧸ CK //
          ∃ x : Kˣ, (x : Kˣ ⧸ CK) = u ∧
            (∃ y : Lextˣ, y ^ 3 = Units.map (algebraMap K Lext).toMonoidHom x) ∧
            (if false then (Units.map σ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = u
             else (Units.map σ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = u⁻¹) ∧
            (Units.map τ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = u⁻¹ } ≤
          Nat.card { u : Kmˣ ⧸ (powMonoidHom 3 : Kmˣ →* Kmˣ).range //
            ∃ x : Kmˣ, (x : Kmˣ ⧸ (powMonoidHom 3 : Kmˣ →* Kmˣ).range) = u ∧
              ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Km)) Km,
                I ^ 3 = FractionalIdeal.spanSingleton
                  (nonZeroDivisors (NumberField.RingOfIntegers Km)) (x : Km) } := by
        apply quadratic_descent_card_le Km K στ hστ2 hfix_στ
          (h2 Km K (ram_coprime_three_of_finrank_two Km K hfinKmK)) _ _ hH3.1
        rintro u ⟨x, hx, ⟨y, hy⟩, hσx, hτx⟩
        refine ⟨x, hx, ?_, ?_⟩
        · apply h2 K Lext hunram_ext x
          refine ⟨FractionalIdeal.spanSingleton
            (nonZeroDivisors (NumberField.RingOfIntegers Lext)) (y : Lext), ?_⟩
          rw [FractionalIdeal.spanSingleton_pow]; congr 1; exact congrArg Units.val hy
        · have hσx' : (Units.map σ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = (x : Kˣ ⧸ CK)⁻¹ := by
            simpa [hx] using hσx
          have hτx' : (Units.map τ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = (x : Kˣ ⧸ CK)⁻¹ := by
            simpa [hx] using hτx
          obtain ⟨a, ha⟩ := QuotientGroup.eq.mp (hτx'.trans (QuotientGroup.mk_inv CK x).symm)
          obtain ⟨b, hb⟩ := QuotientGroup.eq.mp (hσx'.trans (QuotientGroup.mk_inv CK x).symm)
          have hcomp : Units.map στ.toRingEquiv.toMonoidHom x =
              Units.map σ.toRingEquiv.toMonoidHom (Units.map τ.toRingEquiv.toMonoidHom x) := by
            ext; rfl
          rw [← hx]
          apply QuotientGroup.eq.mpr
          refine ⟨Units.map σ.toRingEquiv.toMonoidHom a * b⁻¹, ?_⟩
          change (Units.map σ.toRingEquiv.toMonoidHom a * b⁻¹) ^ 3 =
            (Units.map στ.toRingEquiv.toMonoidHom x)⁻¹ * x
          have ha' : a ^ 3 = (Units.map τ.toRingEquiv.toMonoidHom x)⁻¹ * x⁻¹ := ha
          have hb' : b ^ 3 = (Units.map σ.toRingEquiv.toMonoidHom x)⁻¹ * x⁻¹ := hb
          have hσa : (Units.map σ.toRingEquiv.toMonoidHom a) ^ 3 =
              (Units.map στ.toRingEquiv.toMonoidHom x)⁻¹ * (Units.map σ.toRingEquiv.toMonoidHom x)⁻¹ := by
            rw [← map_pow, ha', map_mul, map_inv, map_inv, ← hcomp]
          have hbi : (b⁻¹) ^ 3 = Units.map σ.toRingEquiv.toMonoidHom x * x := by
            rw [inv_pow, hb', mul_inv_rev, inv_inv, inv_inv, mul_comm]
          rw [mul_pow, hσa, hbi, mul_assoc, ← mul_assoc (Units.map σ.toRingEquiv.toMonoidHom x)⁻¹,
            inv_mul_cancel, one_mul]
      rw [← hcardL, ← hcard_ext]
      exact hH1.trans (hdesc_S1.trans hVM_le)
    have hdir2 : Nat.card {c : ClassGroup (NumberField.RingOfIntegers Km) // c ^ 3 = 1} ≤
        3 * Nat.card {c : ClassGroup (NumberField.RingOfIntegers Kp) // c ^ 3 = 1} := by
      obtain ⟨L, hFL, hNFL, hAlgL, hTowerL, hGalL, hcommL, hexp3L, hcardL, hunramL,
        ρL, hρL_root, hρL_conj⟩ := h4 D' hD'_sq hirr_neg
      letI := hFL; letI := hNFL; letI := hAlgL; letI := hTowerL; letI := hGalL
      obtain ⟨Lext, hFLext, hNFLext, hAlgKLext, hGalKLext, flip3, ρL_ext,
        hcomm_ext, hexp3_ext, hcard_ext, hunram_ext,
        hflip3_Km, hflip3_β, _, hρext_Km, hρext_β, hflip3_comm, hρext_inv⟩ :=
        compositum_package Km K L hKm_no3 hfinKmK β hβ2 hK_span_Km
          hcommL hexp3L hunramL ρL hρL_conj
      letI := hFLext; letI := hNFLext; letI := hAlgKLext; letI := hGalKLext
      have hρL_Km : ∀ a : Km, ρL (algebraMap Km L a) = algebraMap Km L (ιm a) := fun a => by
        rcases adjoinRoot_quad_rep (D' : ℚ) a with ⟨q₀, q₁, rfl⟩
        have hq : ∀ q : ℚ, ρL (algebraMap Km L (algebraMap ℚ Km q)) =
            algebraMap Km L (ιm (algebraMap ℚ Km q)) := fun q => by
          rw [ιm.commutes, ← IsScalarTower.algebraMap_apply ℚ Km L, ρL.commutes]
        change ρL (algebraMap Km L (algebraMap ℚ Km q₀ + algebraMap ℚ Km q₁ *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ)))) =
          algebraMap Km L (ιm (algebraMap ℚ Km q₀ + algebraMap ℚ Km q₁ *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (D' : ℚ))))
        simp only [map_add, map_mul]
        rw [hq q₀, hq q₁, hιm_root, map_neg, hρL_root]
      have hτL_ext : ∀ z : K, ρL_ext (algebraMap K Lext z) = algebraMap K Lext (τ z) := fun z => by
        rcases hK_span_Km z with ⟨a, b, rfl⟩
        simp only [map_add, map_mul]
        rw [hτ_Km a, hτ_Km b, hτ_β, hρext_β, hρext_Km a (ιm a) (hρL_Km a),
          hρext_Km b (ιm b) (hρL_Km b)]
      let σL : Lext ≃+* Lext := ρL_ext.trans flip3
      have hflip3_K : ∀ w : K, flip3 (algebraMap K Lext w) = algebraMap K Lext (σ (τ w)) := fun w => by
        rcases hK_span_Km w with ⟨a, b, rfl⟩
        simp only [map_add, map_mul]
        rw [hflip3_Km a, hflip3_Km b, hflip3_β, hστ_Km a, hστ_Km b, hτ_β, hσ_β, map_neg]
      have hσL_ext : ∀ z : K, σL (algebraMap K Lext z) = algebraMap K Lext (σ z) := fun z => by
        change flip3 (ρL_ext (algebraMap K Lext z)) = algebraMap K Lext (σ z)
        rw [hτL_ext, hflip3_K, hτ2]
      have hσL_inv : ∀ g : Lext ≃ₐ[K] Lext, ∀ y : Lext, σL (g y) = g⁻¹ (σL y) := fun g y => by
        change flip3 (ρL_ext (g y)) = g⁻¹ (flip3 (ρL_ext y))
        rw [hρext_inv, hflip3_comm]
      have hH1 := h1 K ζ hζprim σ.toRingEquiv τ.toRingEquiv hσ2 hτ2 hστ_comm hσ_ζ hτ_ζ
        Lext hcomm_ext hexp3_ext σL ρL_ext hσL_ext hτL_ext hρext_inv true
        (by simpa using hσL_inv)
      have hH3 := h3 D hD_sq hD_ne1 hD_ne3 hirr_pos
      have hVP_le : Nat.card { u : Kpˣ ⧸ (powMonoidHom 3 : Kpˣ →* Kpˣ).range //
          ∃ x : Kpˣ, (x : Kpˣ ⧸ (powMonoidHom 3 : Kpˣ →* Kpˣ).range) = u ∧
            ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Kp)) Kp,
              I ^ 3 = FractionalIdeal.spanSingleton
                (nonZeroDivisors (NumberField.RingOfIntegers Kp)) (x : Kp) } ≤
          3 * Nat.card {c : ClassGroup (NumberField.RingOfIntegers Kp) // c ^ 3 = 1} := by
        have h := hH3.2; rw [if_pos (by omega : 0 < D)] at h; exact h
      have hdesc_S2 : Nat.card { u : Kˣ ⧸ CK //
          ∃ x : Kˣ, (x : Kˣ ⧸ CK) = u ∧
            (∃ y : Lextˣ, y ^ 3 = Units.map (algebraMap K Lext).toMonoidHom x) ∧
            (if true then (Units.map σ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = u
             else (Units.map σ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = u⁻¹) ∧
            (Units.map τ.toRingEquiv.toMonoidHom x : Kˣ ⧸ CK) = u⁻¹ } ≤
          Nat.card { u : Kpˣ ⧸ (powMonoidHom 3 : Kpˣ →* Kpˣ).range //
            ∃ x : Kpˣ, (x : Kpˣ ⧸ (powMonoidHom 3 : Kpˣ →* Kpˣ).range) = u ∧
              ∃ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers Kp)) Kp,
                I ^ 3 = FractionalIdeal.spanSingleton
                  (nonZeroDivisors (NumberField.RingOfIntegers Kp)) (x : Kp) } := by
        apply quadratic_descent_card_le Kp K σ hσ2 hfix_σ
          (h2 Kp K (ram_coprime_three_of_finrank_two Kp K hfinKpK))
          _ _ hH3.1
        rintro u ⟨x, hx, ⟨y, hy⟩, hσx, _⟩
        refine ⟨x, hx, ?_, by simpa using hσx⟩
        apply h2 K Lext hunram_ext x
        refine ⟨FractionalIdeal.spanSingleton
          (nonZeroDivisors (NumberField.RingOfIntegers Lext)) (y : Lext), ?_⟩
        rw [FractionalIdeal.spanSingleton_pow]; congr 1; exact congrArg Units.val hy
      rw [← hcardL, ← hcard_ext]
      exact hH1.trans (hdesc_S2.trans hVP_le)
    exact ⟨hdir1, hdir2⟩
  intro d hd
  change quadCl3 d ≤ 3 * quadCl3 (reflect d)
  have hd0 : d ≠ 0 := hd.ne_zero
  by_cases hd1 : d = 1
  · rw [hd1, quadCl3_one]; have := quadCl3_pos (reflect 1); omega
  by_cases hd3 : d = -3
  · rw [hd3, quadCl3_neg_three]; have := quadCl3_pos (reflect (-3)); omega
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · set D : ℤ := reflect d
    have hD_sq : Squarefree D := reflect_squarefree hd
    have hD_pos : 0 < D := by
      dsimp only [D, reflect]
      split_ifs with h3d
      · rcases h3d with ⟨k, rfl⟩
        have hdiv : (3 * k) / 3 = k := by omega
        omega
      · omega
    have hD_ne1 : D ≠ 1 := by
      intro h1D
      have hinv := reflect_invol_squarefree hd
      change reflect D = d at hinv
      rw [h1D] at hinv; unfold reflect at hinv
      have hnd : ¬ ((3 : ℤ) ∣ 1) := by omega
      rw [if_neg hnd] at hinv; omega
    have hpair := scholz_pos_pair D hD_sq (by omega)
    rw [reflect_invol_squarefree hd] at hpair
    exact hpair.2
  · have hpair := scholz_pos_pair d hd (by omega)
    omega

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1
