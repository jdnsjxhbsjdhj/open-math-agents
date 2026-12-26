import OMAReductions.R_mo_365710_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# The higher rank type C conjecture, relative to the centre

We reduce `OMA.R_mo_365710_R1.H4` to three statements.
* `H1` (Harish-Chandra and Chevalley): the centre of `U(sp_2n)` is a polynomial
  algebra in `n` variables.
* `H2` (Dixmier): the centre of the skew field of fractions of `U(sp_2n)` is the field
  of fractions of the centre of `U(sp_2n)`.
* `H3`: the skew field of fractions of `U(sp_2n)` is generated, as a skew field over its own
  centre, by `n ^ 2` commuting Weyl pairs. This is the open part of the conjecture.

The proof builds the map out of the Weyl algebra, proves that every ring map from a Weyl
algebra (any rank, characteristic zero) to a nontrivial ring is injective, and extends the
map to the skew field of fractions.
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H4_R1

private lemma map_ne_zero_of_inj {A D : Type} [Ring A] [DivisionRing D]
    {h : A →+* D} (hinj : Function.Injective h) {a : A} (ha : a ≠ 0) : h a ≠ 0 := by
  intro h0
  apply ha
  apply hinj
  rw [h0, map_zero]

private lemma right_ore_of_isFractionEmbedding {A D : Type} [Ring A] [DivisionRing D]
    {h : A →+* D} (hh : IsFractionEmbedding h) (a b : A) (hb : b ≠ 0) :
    ∃ u v : A, v ≠ 0 ∧ a * v = b * u := by
  rcases hh.2 ((h b)⁻¹ * h a) with ⟨u, v, hv, hEq⟩
  refine ⟨u, v, hv, ?_⟩
  apply hh.1
  have hb0 : h b ≠ 0 := map_ne_zero_of_inj hh.1 hb
  have hv0 : h v ≠ 0 := map_ne_zero_of_inj hh.1 hv
  have h1 : h b * ((h b)⁻¹ * h a) * h v = h b * (h u * (h v)⁻¹) * h v := by
    rw [hEq]
  have hl : h b * ((h b)⁻¹ * h a) * h v = h a * h v := by
    rw [← mul_assoc (h b) (h b)⁻¹ (h a), mul_inv_cancel₀ hb0, one_mul]
  have hr : h b * (h u * (h v)⁻¹) * h v = h b * h u := by
    rw [mul_assoc (h b) (h u * (h v)⁻¹) (h v), mul_assoc (h u) (h v)⁻¹ (h v),
        inv_mul_cancel₀ hv0, mul_one]
  rw [hl, hr] at h1
  simpa only [map_mul] using h1

private lemma frac_eq_transfer_inj {A D1 D2 : Type} [Ring A] [DivisionRing D1] [DivisionRing D2]
    {h1 : A →+* D1} {h2 : A →+* D2}
    (hh1 : IsFractionEmbedding h1) (hh2 : Function.Injective h2)
    {a b c d : A} (hb : b ≠ 0) (hd : d ≠ 0)
    (heq : h1 a * (h1 b)⁻¹ = h1 c * (h1 d)⁻¹) :
    h2 a * (h2 b)⁻¹ = h2 c * (h2 d)⁻¹ := by
  rcases right_ore_of_isFractionEmbedding hh1 d b hb with ⟨u, v, hv, hdv⟩
  have hb1 : h1 b ≠ 0 := map_ne_zero_of_inj hh1.1 hb
  have hd1 : h1 d ≠ 0 := map_ne_zero_of_inj hh1.1 hd
  have hb2 : h2 b ≠ 0 := map_ne_zero_of_inj hh2 hb
  have hd2 : h2 d ≠ 0 := map_ne_zero_of_inj hh2 hd
  have hv2 : h2 v ≠ 0 := map_ne_zero_of_inj hh2 hv
  have hau : a * u = c * v := by
    apply hh1.1
    have hdv1 : h1 d * h1 v = h1 b * h1 u := by
      simpa only [map_mul] using congrArg h1 hdv
    have hlhs : h1 a * (h1 b)⁻¹ * (h1 b * h1 u) = h1 a * h1 u := by
      rw [mul_assoc (h1 a), ← mul_assoc (h1 b)⁻¹, inv_mul_cancel₀ hb1, one_mul]
    have hrhs : h1 c * (h1 d)⁻¹ * (h1 d * h1 v) = h1 c * h1 v := by
      rw [mul_assoc (h1 c), ← mul_assoc (h1 d)⁻¹, inv_mul_cancel₀ hd1, one_mul]
    have hmul' : h1 a * (h1 b)⁻¹ * (h1 b * h1 u) = h1 c * (h1 d)⁻¹ * (h1 d * h1 v) := by
      rw [← hdv1, heq]
    rw [hlhs, hrhs] at hmul'
    simpa only [map_mul] using hmul'
  have hdv2 : h2 d * h2 v = h2 b * h2 u := by
    simpa only [map_mul] using congrArg h2 hdv
  have hau2 : h2 a * h2 u = h2 c * h2 v := by
    simpa only [map_mul] using congrArg h2 hau
  have hu2 : h2 u = (h2 b)⁻¹ * (h2 d * h2 v) := by
    rw [hdv2, ← mul_assoc, inv_mul_cancel₀ hb2, one_mul]
  calc
    h2 a * (h2 b)⁻¹ = h2 a * (h2 b)⁻¹ * (h2 d * h2 v) * (h2 d * h2 v)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd2 hv2), mul_one]
    _ = h2 a * ((h2 b)⁻¹ * (h2 d * h2 v)) * (h2 d * h2 v)⁻¹ := by
      rw [mul_assoc (h2 a)]
    _ = (h2 a * h2 u) * (h2 d * h2 v)⁻¹ := by rw [← hu2]
    _ = (h2 c * h2 v) * ((h2 v)⁻¹ * (h2 d)⁻¹) := by rw [hau2, mul_inv_rev]
    _ = h2 c * (h2 v * (h2 v)⁻¹) * (h2 d)⁻¹ := by simp only [mul_assoc]
    _ = h2 c * (h2 d)⁻¹ := by rw [mul_inv_cancel₀ hv2, mul_one]

private lemma exists_ringHom_of_isFractionEmbedding_inj
    {A D1 D2 : Type} [Ring A] [DivisionRing D1] [DivisionRing D2]
    {h1 : A →+* D1} {h2 : A →+* D2}
    (hh1 : IsFractionEmbedding h1) (hh2 : Function.Injective h2) :
    ∃ f : D1 →+* D2, ∀ a : A, f (h1 a) = h2 a := by
  classical
  let num : D1 → A := fun x => (hh1.2 x).choose
  let den : D1 → A := fun x => (hh1.2 x).choose_spec.choose
  have hden : ∀ x, den x ≠ 0 := fun x => (hh1.2 x).choose_spec.choose_spec.1
  have hrep : ∀ x, x = h1 (num x) * (h1 (den x))⁻¹ :=
    fun x => (hh1.2 x).choose_spec.choose_spec.2
  let φ : D1 → D2 := fun x => h2 (num x) * (h2 (den x))⁻¹
  have hφ_eq : ∀ x a b, b ≠ 0 → x = h1 a * (h1 b)⁻¹ → φ x = h2 a * (h2 b)⁻¹ := by
    intro x a b hb hx
    exact frac_eq_transfer_inj hh1 hh2 (hden x) hb ((hrep x).symm.trans hx)
  have h1_one_ne : (1 : A) ≠ 0 := by
    intro h0
    have : (1 : D1) = 0 := by simpa only [map_one, map_zero] using congrArg h1 h0
    exact one_ne_zero this
  have hφ_one : φ 1 = 1 := by
    rw [hφ_eq 1 1 1 h1_one_ne (by simp), map_one, inv_one, mul_one]
  have hφ_zero : φ 0 = 0 := by
    rw [hφ_eq 0 0 1 h1_one_ne (by simp), map_zero, zero_mul]
  have hφ_add : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y
    set a := num x; set b := den x; set c := num y; set d := den y
    have hb : b ≠ 0 := hden x
    have hd : d ≠ 0 := hden y
    rcases right_ore_of_isFractionEmbedding hh1 d b hb with ⟨u, v, hv, hdv⟩
    have hb1 : h1 b ≠ 0 := map_ne_zero_of_inj hh1.1 hb
    have hd1 : h1 d ≠ 0 := map_ne_zero_of_inj hh1.1 hd
    have hv1 : h1 v ≠ 0 := map_ne_zero_of_inj hh1.1 hv
    have hb2 : h2 b ≠ 0 := map_ne_zero_of_inj hh2 hb
    have hd2 : h2 d ≠ 0 := map_ne_zero_of_inj hh2 hd
    have hv2 : h2 v ≠ 0 := map_ne_zero_of_inj hh2 hv
    have hdv_ne : d * v ≠ 0 := by
      intro h0
      have : h1 d * h1 v = 0 := by simpa only [map_mul, map_zero] using congrArg h1 h0
      exact mul_ne_zero hd1 hv1 this
    have hdv1 : h1 d * h1 v = h1 b * h1 u := by
      simpa only [map_mul] using congrArg h1 hdv
    have hdv2 : h2 d * h2 v = h2 b * h2 u := by
      simpa only [map_mul] using congrArg h2 hdv
    have hsum1 : x + y = h1 (a * u + c * v) * (h1 (d * v))⁻¹ := by
      rw [hrep x, hrep y, map_add, map_mul, map_mul, map_mul, add_mul]
      have hterm1 : h1 a * (h1 b)⁻¹ = h1 a * h1 u * (h1 d * h1 v)⁻¹ := by
        rw [hdv1, mul_inv_rev, ← mul_assoc (h1 a * h1 u), mul_assoc (h1 a) (h1 u),
            mul_inv_cancel₀ (by
              intro hu0
              have : h1 d * h1 v = 0 := by rw [hdv1, hu0, mul_zero]
              exact mul_ne_zero hd1 hv1 this), mul_one]
      have hterm2 : h1 c * (h1 d)⁻¹ = h1 c * h1 v * (h1 d * h1 v)⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc (h1 c * h1 v), mul_assoc (h1 c) (h1 v),
            mul_inv_cancel₀ hv1, mul_one]
      rw [hterm1, hterm2]
    rw [hφ_eq (x + y) (a * u + c * v) (d * v) hdv_ne hsum1, map_add, map_mul, map_mul, map_mul,
        add_mul]
    have hterm1' : h2 a * h2 u * (h2 d * h2 v)⁻¹ = h2 a * (h2 b)⁻¹ := by
      rw [hdv2, mul_inv_rev, ← mul_assoc (h2 a * h2 u), mul_assoc (h2 a) (h2 u),
          mul_inv_cancel₀ (by
            intro hu0
            have : h2 d * h2 v = 0 := by rw [hdv2, hu0, mul_zero]
            exact mul_ne_zero hd2 hv2 this), mul_one]
    have hterm2' : h2 c * h2 v * (h2 d * h2 v)⁻¹ = h2 c * (h2 d)⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc (h2 c * h2 v), mul_assoc (h2 c) (h2 v),
          mul_inv_cancel₀ hv2, mul_one]
    rw [hterm1', hterm2']
  have hφ_mul : ∀ x y, φ (x * y) = φ x * φ y := by
    intro x y
    set a := num x; set b := den x; set c := num y; set d := den y
    have hb : b ≠ 0 := hden x
    have hd : d ≠ 0 := hden y
    rcases right_ore_of_isFractionEmbedding hh1 c b hb with ⟨u, v, hv, hcv⟩
    have hb1 : h1 b ≠ 0 := map_ne_zero_of_inj hh1.1 hb
    have hd1 : h1 d ≠ 0 := map_ne_zero_of_inj hh1.1 hd
    have hv1 : h1 v ≠ 0 := map_ne_zero_of_inj hh1.1 hv
    have hb2 : h2 b ≠ 0 := map_ne_zero_of_inj hh2 hb
    have hv2 : h2 v ≠ 0 := map_ne_zero_of_inj hh2 hv
    have hdv_ne : d * v ≠ 0 := by
      intro h0
      have : h1 d * h1 v = 0 := by simpa only [map_mul, map_zero] using congrArg h1 h0
      exact mul_ne_zero hd1 hv1 this
    have hcv1 : h1 c * h1 v = h1 b * h1 u := by
      simpa only [map_mul] using congrArg h1 hcv
    have hcv2 : h2 c * h2 v = h2 b * h2 u := by
      simpa only [map_mul] using congrArg h2 hcv
    have hprod1 : x * y = h1 (a * u) * (h1 (d * v))⁻¹ := by
      rw [hrep x, hrep y, map_mul, map_mul, mul_inv_rev]
      have hmid : (h1 b)⁻¹ * h1 c = h1 u * (h1 v)⁻¹ := by
        calc
          (h1 b)⁻¹ * h1 c = (h1 b)⁻¹ * (h1 c * h1 v) * (h1 v)⁻¹ := by
            rw [mul_assoc, mul_assoc (h1 c), mul_inv_cancel₀ hv1, mul_one]
          _ = (h1 b)⁻¹ * (h1 b * h1 u) * (h1 v)⁻¹ := by rw [hcv1]
          _ = h1 u * (h1 v)⁻¹ := by rw [← mul_assoc (h1 b)⁻¹, inv_mul_cancel₀ hb1, one_mul]
      calc
        h1 a * (h1 b)⁻¹ * (h1 c * (h1 d)⁻¹)
            = h1 a * ((h1 b)⁻¹ * h1 c) * (h1 d)⁻¹ := by simp only [mul_assoc]
        _ = h1 a * (h1 u * (h1 v)⁻¹) * (h1 d)⁻¹ := by rw [hmid]
        _ = h1 a * h1 u * ((h1 v)⁻¹ * (h1 d)⁻¹) := by simp only [mul_assoc]
    rw [hφ_eq (x * y) (a * u) (d * v) hdv_ne hprod1, map_mul, map_mul, mul_inv_rev]
    have hmid2 : (h2 b)⁻¹ * h2 c = h2 u * (h2 v)⁻¹ := by
      calc
        (h2 b)⁻¹ * h2 c = (h2 b)⁻¹ * (h2 c * h2 v) * (h2 v)⁻¹ := by
          rw [mul_assoc, mul_assoc (h2 c), mul_inv_cancel₀ hv2, mul_one]
        _ = (h2 b)⁻¹ * (h2 b * h2 u) * (h2 v)⁻¹ := by rw [hcv2]
        _ = h2 u * (h2 v)⁻¹ := by rw [← mul_assoc (h2 b)⁻¹, inv_mul_cancel₀ hb2, one_mul]
    calc
      h2 a * h2 u * ((h2 v)⁻¹ * (h2 d)⁻¹)
          = h2 a * (h2 u * (h2 v)⁻¹) * (h2 d)⁻¹ := by simp only [mul_assoc]
      _ = h2 a * ((h2 b)⁻¹ * h2 c) * (h2 d)⁻¹ := by rw [← hmid2]
      _ = h2 a * (h2 b)⁻¹ * (h2 c * (h2 d)⁻¹) := by simp only [mul_assoc]
  refine ⟨{ toFun := φ, map_one' := hφ_one, map_mul' := hφ_mul,
            map_zero' := hφ_zero, map_add' := hφ_add }, fun a => ?_⟩
  change φ (h1 a) = h2 a
  rw [hφ_eq (h1 a) a 1 h1_one_ne (by simp), map_one, inv_one, mul_one]

private lemma charZero_fractionRing_mvPolynomial
    (K : Type) [Field K] [CharZero K] (s : ℕ) :
    CharZero (FractionRing (MvPolynomial (Fin s) K)) := by
  have hinj1 : Function.Injective (MvPolynomial.C : K →+* MvPolynomial (Fin s) K) :=
    MvPolynomial.C_injective (Fin s) K
  have hinj2 : Function.Injective
      (algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))) :=
    IsFractionRing.injective (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
  have hinj : Function.Injective
      ((algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))).comp
        (MvPolynomial.C : K →+* MvPolynomial (Fin s) K)) :=
    hinj2.comp hinj1
  exact ⟨fun a b h => by
    apply Nat.cast_injective (R := K)
    apply hinj
    simpa only [map_natCast] using h⟩
section Derivatives

open MvPolynomial

/-- An additive subgroup of polynomials that is closed under all partial derivatives and
contains no nonzero constant is zero. -/
private lemma eq_zero_of_pderiv_closed {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (S : Set (MvPolynomial σ R)) (hS : ∀ Q ∈ S, ∀ i, pderiv i Q ∈ S)
    (hC : ∀ c : R, C c ∈ S → c = 0) (Q : MvPolynomial σ R) (hQ : Q ∈ S) : Q = 0 := by
  have key : ∀ N : ℕ, ∀ Q ∈ S, (∀ m : σ →₀ ℕ, N ≤ m.degree → coeff m Q = 0) → Q = 0 := by
    intro N
    induction N with
    | zero =>
      intro Q _ h
      ext m
      simpa using h m (Nat.zero_le _)
    | succ N ih =>
      intro Q hQ h
      have hd : ∀ i, pderiv i Q = 0 := by
        intro i
        refine ih _ (hS Q hQ i) ?_
        intro m hm
        rw [coeff_pderiv, h, zero_mul]
        rw [map_add, Finsupp.degree_single]
        omega
      have hm0 : ∀ m : σ →₀ ℕ, m ≠ 0 → coeff m Q = 0 := by
        intro m hm
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
        have hi' : m i ≠ 0 := by simpa using hi
        have h1 := congrArg (coeff (m - Finsupp.single i 1)) (hd i)
        have hle : Finsupp.single i 1 ≤ m := by
          rw [Finsupp.single_le_iff]; omega
        rw [coeff_pderiv, tsub_add_cancel_of_le hle, coeff_zero] at h1
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 (Nat.cast_add_one_ne_zero _)
      have hQC : Q = C (coeff 0 Q) := by
        classical
        ext m
        by_cases hm : m = 0
        · subst hm; simp
        · rw [hm0 m hm, coeff_C, if_neg (Ne.symm hm)]
      have h0 : coeff 0 Q = 0 := hC _ (hQC ▸ hQ)
      rw [hQC, h0, C_0]
  refine key (Q.support.sup Finsupp.degree + 1) Q hQ ?_
  intro m hm
  by_contra hne
  have := Finset.le_sup (f := Finsupp.degree) (mem_support_iff.mpr hne)
  omega

end Derivatives

section Normal

open MvPolynomial

variable {L A : Type} [Field L] [Ring A] [Algebra L A] {r : ℕ}

private lemma exists_aeval (x : Fin r → A) (hx : ∀ i j, x i * x j = x j * x i) :
    ∃ φ : MvPolynomial (Fin r) L →ₐ[L] A, ∀ i, φ (X i) = x i := by
  let _ : CommRing (Algebra.adjoin L (Set.range x)) :=
    Algebra.adjoinCommRingOfComm L (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hx i j)
  refine ⟨(Algebra.adjoin L (Set.range x)).val.comp
    (aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

variable (x y : Fin r → A) (φ ψ : MvPolynomial (Fin r) L →ₐ[L] A)

/-- Commutator with a derivative generator acts on position polynomials as a derivative. -/
private lemma y_mul_phi (hφ : ∀ i, φ (X i) = x i)
    (hyx : ∀ i j, y i * x j = x j * y i + if i = j then 1 else 0)
    (i : Fin r) (P : MvPolynomial (Fin r) L) :
    y i * φ P = φ P * y i + φ (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, add_zero, ← algebraMap_eq, AlgHom.commutes, Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | mul_X p j hp =>
    have h1 : φ (pderiv i (X j : MvPolynomial (Fin r) L)) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · rw [pderiv_X_of_ne (Ne.symm h), if_neg h, map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, h1, hφ, ← mul_assoc, hp, add_mul,
      mul_assoc, hyx, mul_add]
    noncomm_ring

/-- Commutator with a position generator acts on derivative polynomials as a derivative. -/
private lemma psi_mul_x (hψ : ∀ i, ψ (X i) = y i)
    (hyx : ∀ i j, y i * x j = x j * y i + if i = j then 1 else 0)
    (i : Fin r) (P : MvPolynomial (Fin r) L) :
    ψ P * x i = x i * ψ P + ψ (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, add_zero, ← algebraMap_eq, AlgHom.commutes, Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | mul_X p j hp =>
    have h1 : ψ (pderiv i (X j : MvPolynomial (Fin r) L)) = if j = i then 1 else 0 := by
      by_cases h : j = i
      · subst h; simp
      · rw [pderiv_X_of_ne h, if_neg h, map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, h1, hψ, mul_assoc, hyx, mul_add,
      ← mul_assoc, hp, add_mul]
    noncomm_ring

/-- Normal ordering: coefficients in the positions, variables for the derivatives. -/
private noncomputable def nf : MvPolynomial (Fin r) (MvPolynomial (Fin r) L) →+ A :=
  (Finsupp.liftAddHom fun β => (AddMonoidHom.mulRight (ψ (monomial β 1))).comp
    (φ : MvPolynomial (Fin r) L →+ A)).comp
    { toFun := AddMonoidAlgebra.coeff
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private lemma nf_monomial (β : Fin r →₀ ℕ) (P : MvPolynomial (Fin r) L) :
    nf φ ψ (monomial β P) = φ P * ψ (monomial β 1) := by
  change Finsupp.liftAddHom _ (Finsupp.single β P) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

private lemma nf_mul_x (hφ : ∀ i, φ (X i) = x i) (hψ : ∀ i, ψ (X i) = y i)
    (hx : ∀ i j, x i * x j = x j * x i)
    (hyx : ∀ i j, y i * x j = x j * y i + if i = j then 1 else 0)
    (i : Fin r) (Q : MvPolynomial (Fin r) (MvPolynomial (Fin r) L)) :
    nf φ ψ Q * x i = x i * nf φ ψ Q + nf φ ψ (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | monomial β P =>
    have hc : φ P * x i = x i * φ P := by rw [← hφ, ← map_mul, mul_comm, map_mul]
    have h2 : φ (P * (β i : MvPolynomial (Fin r) L)) * ψ (monomial (β - Finsupp.single i 1) 1) =
        φ P * ψ (pderiv i (monomial β 1)) := by
      rw [pderiv_monomial, one_mul, map_mul, map_natCast, mul_assoc]
      congr 1
      rw [← map_natCast ψ, ← map_mul]
      congr 1
      rw [← map_natCast (C : L →+* MvPolynomial (Fin r) L), C_mul_monomial, mul_one]
    rw [pderiv_monomial, nf_monomial, nf_monomial, h2, mul_assoc,
      psi_mul_x x y ψ hψ hyx, mul_add, ← mul_assoc, hc, mul_assoc]

/-- The normal ordering map is injective in every nontrivial ring with a Weyl system. -/
private lemma nf_eq_zero [CharZero L] [Nontrivial A]
    (hφ : ∀ i, φ (X i) = x i) (hψ : ∀ i, ψ (X i) = y i)
    (hx : ∀ i j, x i * x j = x j * x i)
    (hyx : ∀ i j, y i * x j = x j * y i + if i = j then 1 else 0)
    (Q : MvPolynomial (Fin r) (MvPolynomial (Fin r) L)) (hQ : nf φ ψ Q = 0) : Q = 0 := by
  have hφ0 : ∀ P : MvPolynomial (Fin r) L, φ P = 0 → P = 0 := by
    intro P hP
    refine eq_zero_of_pderiv_closed {P | φ P = 0} ?_ ?_ P hP
    · intro P hP i
      have h := y_mul_phi x y φ hφ hyx i P
      rw [Set.mem_ofPred_eq] at hP ⊢
      rw [hP, mul_zero, zero_mul, zero_add] at h
      exact h.symm
    · intro c hc
      have hc' : algebraMap L A c = 0 := by
        rw [Set.mem_ofPred_eq, ← algebraMap_eq, AlgHom.commutes] at hc
        exact hc
      exact (map_eq_zero (algebraMap L A)).mp hc'
  refine eq_zero_of_pderiv_closed {Q | nf φ ψ Q = 0} ?_ ?_ Q hQ
  · intro Q hQ i
    have h := nf_mul_x x y φ ψ hφ hψ hx hyx i Q
    rw [Set.mem_ofPred_eq] at hQ ⊢
    rw [hQ, mul_zero, zero_mul, zero_add] at h
    exact h.symm
  · intro P hP
    apply hφ0
    rw [Set.mem_ofPred_eq, C_apply, nf_monomial] at hP
    simpa using hP

private lemma nf_range_x (hφ : ∀ i, φ (X i) = x i) (i : Fin r) (a : A)
    (ha : a ∈ (nf φ ψ).range) : x i * a ∈ (nf φ ψ).range := by
  rcases ha with ⟨Q, rfl⟩
  refine ⟨C (X i) * Q, ?_⟩
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial β P => rw [C_mul_monomial, nf_monomial, nf_monomial, map_mul, hφ, mul_assoc]

private lemma nf_range_c (c : L) (a : A)
    (ha : a ∈ (nf φ ψ).range) : algebraMap L A c * a ∈ (nf φ ψ).range := by
  rcases ha with ⟨Q, rfl⟩
  refine ⟨C (C c) * Q, ?_⟩
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial β P =>
    rw [C_mul_monomial, nf_monomial, nf_monomial, map_mul, ← algebraMap_eq, AlgHom.commutes,
      mul_assoc]

private lemma nf_range_y (hφ : ∀ i, φ (X i) = x i) (hψ : ∀ i, ψ (X i) = y i)
    (hyx : ∀ i j, y i * x j = x j * y i + if i = j then 1 else 0) (i : Fin r) (a : A)
    (ha : a ∈ (nf φ ψ).range) : y i * a ∈ (nf φ ψ).range := by
  rcases ha with ⟨Q, rfl⟩
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial β P =>
    refine ⟨monomial (Finsupp.single i 1 + β) P + monomial β (pderiv i P), ?_⟩
    have h : ψ (monomial (Finsupp.single i 1 + β) 1) = y i * ψ (monomial β 1) := by
      rw [← hψ, ← map_mul, X, monomial_mul, one_mul]
    rw [map_add, nf_monomial, nf_monomial, nf_monomial, h, ← mul_assoc, ← mul_assoc,
      y_mul_phi x y φ hφ hyx, add_mul]

end Normal

section Weyl

variable (L : Type) [Field L] (r : ℕ)

private noncomputable def wx (i : Fin r) : WeylAlgebra L r :=
  RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i))

private noncomputable def wd (i : Fin r) : WeylAlgebra L r :=
  RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))

private lemma wx_comm (i j : Fin r) : wx L r i * wx L r j = wx L r j * wx L r i := by
  change RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inl i) * FreeAlgebra.ι L (.inl j)) =
    RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inl j) * FreeAlgebra.ι L (.inl i))
  exact Quotient.sound (RingCon.le_ringConGen _ _ (WeylRel.positions i j))

private lemma wd_comm (i j : Fin r) : wd L r i * wd L r j = wd L r j * wd L r i := by
  change RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inr i) * FreeAlgebra.ι L (.inr j)) =
    RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inr j) * FreeAlgebra.ι L (.inr i))
  exact Quotient.sound (RingCon.le_ringConGen _ _ (WeylRel.derivatives i j))

private lemma wd_mul_wx (i j : Fin r) :
    wd L r i * wx L r j = wx L r j * wd L r i + if i = j then 1 else 0 := by
  have hrel := Quotient.sound (s := (ringConGen (WeylRel L r)).toSetoid)
    (RingCon.le_ringConGen _ _ (WeylRel.mixed i j))
  change RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inr i) * FreeAlgebra.ι L (.inl j)) =
    RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inl j) * FreeAlgebra.ι L (.inr i) + if i = j then 1 else 0) at hrel
  rw [map_mul, map_add, map_mul] at hrel
  split_ifs at hrel ⊢
  · simpa [wx, wd] using hrel
  · simpa [wx, wd] using hrel

open MvPolynomial in
/-- Every element of the Weyl algebra has a normal form. -/
private lemma weyl_nf_surjective (φ ψ : MvPolynomial (Fin r) L →ₐ[L] WeylAlgebra L r)
    (hφ : ∀ i, φ (X i) = wx L r i) (hψ : ∀ i, ψ (X i) = wd L r i) (a : WeylAlgebra L r) :
    a ∈ (nf φ ψ).range := by
  have hmem : ∀ z : Operators L r, ∀ b ∈ (nf φ ψ).range,
      RingCon.mkₐ L (ringConGen (WeylRel L r)) z * b ∈ (nf φ ψ).range := by
    intro z
    induction z using FreeAlgebra.induction with
    | grade0 c =>
      intro b hb
      rw [AlgHom.commutes]
      exact nf_range_c φ ψ c b hb
    | grade1 g =>
      intro b hb
      cases g with
      | inl i => exact nf_range_x (wx L r) φ ψ hφ i b hb
      | inr i => exact nf_range_y (wx L r) (wd L r) φ ψ hφ hψ (wd_mul_wx L r) i b hb
    | add p q hp hq =>
      intro b hb
      rw [map_add, add_mul]
      exact add_mem (hp b hb) (hq b hb)
    | mul p q hp hq =>
      intro b hb
      rw [map_mul, mul_assoc]
      exact hp _ (hq b hb)
  have h1 : (1 : WeylAlgebra L r) ∈ (nf φ ψ).range := by
    refine ⟨monomial 0 1, ?_⟩
    rw [nf_monomial, map_one, one_mul]
    exact map_one ψ
  rcases Quotient.exists_rep a with ⟨z, rfl⟩
  have h := hmem z 1 h1
  rw [mul_one] at h
  exact h

open MvPolynomial in
/-- An algebra map from a Weyl algebra in characteristic zero to a nontrivial ring is
injective. -/
private lemma weyl_algHom_injective [CharZero L] {A : Type} [Ring A] [Nontrivial A] [Algebra L A]
    (h : WeylAlgebra L r →ₐ[L] A) : Function.Injective h := by
  obtain ⟨φ, hφ⟩ := exists_aeval (L := L) (wx L r) (wx_comm L r)
  obtain ⟨ψ, hψ⟩ := exists_aeval (L := L) (wd L r) (wd_comm L r)
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨Q, rfl⟩ := weyl_nf_surjective L r φ ψ hφ hψ a
  have hcomp : ∀ Q, h (nf φ ψ Q) = nf (h.comp φ) (h.comp ψ) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial β P => rw [nf_monomial, nf_monomial, map_mul]; rfl
  have hQ : Q = 0 := by
    refine nf_eq_zero (fun i => h (wx L r i)) (fun i => h (wd L r i)) (h.comp φ) (h.comp ψ)
      ?_ ?_ ?_ ?_ Q ?_
    · intro i; rw [AlgHom.comp_apply, hφ]
    · intro i; rw [AlgHom.comp_apply, hψ]
    · intro i j; rw [← map_mul, wx_comm, map_mul]
    · intro i j
      rw [← map_mul, wd_mul_wx, map_add, map_mul]
      split_ifs <;> simp
    · rw [← hcomp]; exact ha
  rw [hQ, map_zero]

/-- A Weyl system in an algebra gives an algebra map from the Weyl algebra. -/
private lemma exists_weyl_lift {A : Type} [Ring A] [Algebra L A] (p q : Fin r → A)
    (hp : ∀ i j, p i * p j = p j * p i) (hq : ∀ i j, q i * q j = q j * q i)
    (hqp : ∀ i j, q i * p j = p j * q i + if i = j then 1 else 0) :
    ∃ h : WeylAlgebra L r →ₐ[L] A, (∀ i, h (wx L r i) = p i) ∧ ∀ i, h (wd L r i) = q i := by
  refine ⟨RingCon.liftₐ (ringConGen (WeylRel L r)) (FreeAlgebra.lift L (Sum.elim p q)) (by
    grw [RingCon.ringConGen_le]
    intro a b hab
    cases hab with
    | positions i j => simpa using hp i j
    | derivatives i j => simpa using hq i j
    | mixed i j =>
      have := hqp i j
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij] using this), fun i => ?_, fun i => ?_⟩
  · change FreeAlgebra.lift L (Sum.elim p q) (FreeAlgebra.ι L (.inl i)) = _
    simp
  · change FreeAlgebra.lift L (Sum.elim p q) (FreeAlgebra.ι L (.inr i)) = _
    simp

end Weyl

/-- Harish-Chandra and Chevalley: for `n ≥ 3` the centre of `U(sp_2n)` is a polynomial algebra
in `n` variables. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    Nonempty (MvPolynomial (Fin n) K ≃ₐ[K]
      Subalgebra.center K (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K)))

/-- Every central element of the skew field of fractions of `U(sp_2n)` is a quotient of two
central elements of `U(sp_2n)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra K D]
      (f : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) →ₐ[K] D),
      IsFractionEmbedding f.toRingHom →
      ∀ x ∈ Subring.center D,
        ∃ a ∈ Subalgebra.center K
            (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K)),
          ∃ b ∈ Subalgebra.center K
            (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K)),
            b ≠ 0 ∧ x = f a * (f b)⁻¹

/-- The open part: the skew field of fractions of `U(sp_2n)` contains `n ^ 2` commuting Weyl
pairs that generate it as a skew field over its centre. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 3 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra K D]
      (f : UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K) →ₐ[K] D),
      IsFractionEmbedding f.toRingHom →
      ∃ p q : Fin (n * n) → D,
        (∀ i j, p i * p j = p j * p i) ∧ (∀ i j, q i * q j = q j * q i) ∧
        (∀ i j, q i * p j = p j * q i + if i = j then 1 else 0) ∧
        ∀ S : Subring D, Subring.center D ≤ S → (∀ i, p i ∈ S) → (∀ i, q i ∈ S) →
          (∀ x ∈ S, x⁻¹ ∈ S) → S = ⊤

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1.H4 := by
  intro h1 h2 h3 K _ _ _ n hn D _ _ f hf L W _ _ g hg
  obtain ⟨z⟩ := h1 K n hn
  obtain ⟨p, q, hp, hq, hqp, hgen⟩ := h3 K n hn D f hf
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K n
  have hfinj : Function.Injective f := hf.1
  -- the centre of `U` maps to the centre of `D`
  have hcen : ∀ a ∈ Subalgebra.center K
      (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K)),
      f a ∈ Subring.center D := by
    intro a ha
    rw [Subring.mem_center_iff]
    intro d
    obtain ⟨u, v, hv, rfl⟩ := hf.2 d
    have hv0 : f v ≠ 0 := fun h => hv (hfinj (by rw [h, map_zero]))
    have hau : f u * f a = f a * f u := by
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp ha u]
    have hav : Commute (f v) (f a) := by
      change f v * f a = f a * f v
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp ha v]
    have hav' : (f v)⁻¹ * f a = f a * (f v)⁻¹ := hav.inv_left₀.eq
    change f u * (f v)⁻¹ * f a = f a * (f u * (f v)⁻¹)
    rw [mul_assoc, hav', ← mul_assoc, hau, mul_assoc]
  let θ : MvPolynomial (Fin n) K →+* Subring.center D :=
    ((f.toRingHom.comp (Subalgebra.val _).toRingHom).comp z.toAlgHom.toRingHom).codRestrict
      (Subring.center D) (fun a => hcen _ (z a).2)
  have hθ : ∀ a, (θ a : D) = f (z a : _) := fun a => rfl
  have hθinj : Function.Injective θ := by
    intro a b hab
    apply z.injective
    apply Subtype.ext
    apply hfinj
    rw [← hθ, ← hθ, hab]
  let Θ : L →+* Subring.center D := IsFractionRing.lift hθinj
  have hΘ : ∀ a, Θ (algebraMap (MvPolynomial (Fin n) K) L a) = θ a :=
    fun a => IsFractionRing.lift_algebraMap hθinj a
  let algLD : Algebra L D := RingHom.toAlgebra' ((Subring.center D).subtype.comp Θ) (by
    intro c d
    exact ((Subring.mem_center_iff.mp (Θ c).2) d).symm)
  have halg : ∀ c : L, algebraMap L D c = (Θ c : D) := fun c => rfl
  obtain ⟨h, hhx, hhd⟩ := exists_weyl_lift L (n * n) p q hp hq hqp
  have hhinj : Function.Injective h.toRingHom := weyl_algHom_injective L (n * n) h
  obtain ⟨F, hF⟩ := exists_ringHom_of_isFractionEmbedding_inj hg hhinj
  have hFL : ∀ c : L, F (algebraMap L W c) = (Θ c : D) := by
    intro c
    have h4 := hF (algebraMap L (WeylAlgebra L (n * n)) c)
    have h5 : g.toRingHom (algebraMap L (WeylAlgebra L (n * n)) c) = algebraMap L W c :=
      g.commutes c
    have h6 : h.toRingHom (algebraMap L (WeylAlgebra L (n * n)) c) = algebraMap L D c :=
      h.commutes c
    rw [h5, h6, halg] at h4
    exact h4
  have hrange : F.range = ⊤ := by
    apply hgen
    · intro x hx
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h2 K n hn D f hf x hx
      have key : ∀ (a : _) (ha : a ∈ Subalgebra.center K
          (UniversalEnvelopingAlgebra K (LieAlgebra.Symplectic.sp (Fin n) K))),
          F (algebraMap L W (algebraMap _ L (z.symm ⟨a, ha⟩))) = f a := by
        intro a ha
        rw [hFL, hΘ, hθ, z.apply_symm_apply]
      refine ⟨algebraMap L W (algebraMap _ L (z.symm ⟨a, ha⟩)) *
        (algebraMap L W (algebraMap _ L (z.symm ⟨b, hb⟩)))⁻¹, ?_⟩
      rw [map_mul, map_inv₀, key a ha, key b hb]
    · intro i
      exact ⟨g (wx L (n * n) i), (hF _).trans (hhx i)⟩
    · intro i
      exact ⟨g (wd L (n * n) i), (hF _).trans (hhd i)⟩
    · rintro _ ⟨w, rfl⟩
      exact ⟨w⁻¹, map_inv₀ F w⟩
  have hbij : Function.Bijective F :=
    ⟨F.injective, fun d => by
      have : d ∈ F.range := by rw [hrange]; trivial
      exact this⟩
  refine ⟨RingEquiv.ofBijective F hbij, fun k => ?_⟩
  change F _ = _
  rw [hFL, hΘ, hθ]
  have h7 : (z (MvPolynomial.C k) : UniversalEnvelopingAlgebra K
      (LieAlgebra.Symplectic.sp (Fin n) K)) = algebraMap K _ k := by
    rw [← MvPolynomial.algebraMap_eq, z.commutes]
    rfl
  rw [h7, f.commutes]

end OMA.R_mo_365710_R1_H4_R1
