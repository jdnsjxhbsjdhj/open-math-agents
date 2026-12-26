import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Weyl-generator and automorphism-square reduction of skew-Laurent untwisting for U(sp_4, e_min).

We reduce OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1.H3 to three modular hypotheses:
1. H1: Simplicity of WeylAlgebra L 2 over any characteristic zero field L.
2. H2: Non-vanishing of x1 and q, invariance of g = q * x1^-1 under sigma, and the inner-square
   identity sigma (sigma w) = g^-1 * w * g for all w in W1.
3. H3: Existence of two commuting Weyl pairs (X1, D1), (X2, D2) inside D that generate
   beta x1, beta d1, h, U over beta(L).
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1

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

private lemma weyl_frac_mem_subring {L W D : Type} {r : ℕ} [Field L] [DivisionRing W]
    [Algebra L W] [DivisionRing D]
    (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (α : W →+* D) (S : Subring D) (hinv : ∀ x ∈ S, x⁻¹ ∈ S)
    (hL : ∀ l : L, α (algebraMap L W l) ∈ S)
    (hx : ∀ i : Fin r,
      α (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) ∈ S)
    (hd : ∀ i : Fin r,
      α (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) ∈ S) :
    ∀ w : W, α w ∈ S := by
  have hfree : ∀ p : Operators L r,
      α (g (RingCon.mk' (ringConGen (WeylRel L r)) p)) ∈ S := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 l =>
      have h1 : RingCon.mk' (ringConGen (WeylRel L r)) (algebraMap L (Operators L r) l) =
          algebraMap L (WeylAlgebra L r) l := rfl
      rw [h1, g.commutes]
      exact hL l
    | grade1 x =>
      cases x with
      | inl i => exact hx i
      | inr i => exact hd i
    | add p q hp hq =>
      rw [map_add, map_add, map_add]
      exact S.add_mem hp hq
    | mul p q hp hq =>
      rw [map_mul, map_mul, map_mul]
      exact S.mul_mem hp hq
  have halg : ∀ a : WeylAlgebra L r, α (g a) ∈ S := by
    intro a
    rcases Quotient.exists_rep a with ⟨p, rfl⟩
    exact hfree p
  intro w
  rcases hg.2 w with ⟨a, b, _, rfl⟩
  change α (g a * (g b)⁻¹) ∈ S
  rw [map_mul, map_inv₀]
  exact S.mul_mem (halg a) (hinv _ (halg b))

/-- Simplicity of the 2nd Weyl algebra over any characteristic zero field: every ring
homomorphism into a division ring is injective. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (D : Type) [DivisionRing D]
    (Φ : WeylAlgebra L 2 →+* D), Function.Injective Φ

/-- Structural identities for the endomorphism sigma on W1 = Frac(A_1(K(t_0, t_1))):
non-vanishing of x1 and q, invariance of g = q * x1^-1 under sigma, and the inner-square
identity sigma (sigma w) = g^-1 * w * g. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let L := FractionRing (MvPolynomial (Fin 2) K)
    let pL := algebraMap (MvPolynomial (Fin 2) K) L
    ∀ (W1 : Type) [DivisionRing W1] [Algebra L W1] (g1 : WeylAlgebra L 1 →ₐ[L] W1),
      IsFractionEmbedding g1.toRingHom →
      let q1 := RingCon.mk' (ringConGen (WeylRel L 1))
      let x1 := g1 (q1 (FreeAlgebra.ι L (.inl 0)))
      let d1 := g1 (q1 (FreeAlgebra.ι L (.inr 0)))
      let s := -(2 * d1 * x1)
      let c := algebraMap L W1 (pL (MvPolynomial.X 0))
      let z := algebraMap L W1 (pL (MvPolynomial.X 1))
      let om := x1 + s * s - 1
      let q := z + om * om - 2 * c * om + om - 3 * c - 2 * (om - c) * s
      let s1 := s + 1 - 2 * x1 * q⁻¹ * (om - c)
      ∀ (σ : W1 →+* W1),
        (∀ l : L, σ (algebraMap L W1 l) = algebraMap L W1 l) →
        σ s = s1 → σ x1 = (om + 2 * s + 1) - s1 * s1 + 1 →
        x1 ≠ 0 ∧ q ≠ 0 ∧
        σ (q * x1⁻¹) = q * x1⁻¹ ∧
        ∀ w : W1, σ (σ w) = (q * x1⁻¹)⁻¹ * w * (q * x1⁻¹)

/-- Existence of two commuting Weyl pairs (X1, D1), (X2, D2) inside the skew-Laurent
division ring D that generate beta x1, beta d1, h, U over beta(L). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let L := FractionRing (MvPolynomial (Fin 2) K)
    let pL := algebraMap (MvPolynomial (Fin 2) K) L
    ∀ (W1 : Type) [DivisionRing W1] [Algebra L W1] (g1 : WeylAlgebra L 1 →ₐ[L] W1),
      IsFractionEmbedding g1.toRingHom →
      let q1 := RingCon.mk' (ringConGen (WeylRel L 1))
      let x1 := g1 (q1 (FreeAlgebra.ι L (.inl 0)))
      let d1 := g1 (q1 (FreeAlgebra.ι L (.inr 0)))
      let s := -(2 * d1 * x1)
      let c := algebraMap L W1 (pL (MvPolynomial.X 0))
      let z := algebraMap L W1 (pL (MvPolynomial.X 1))
      let om := x1 + s * s - 1
      let q := z + om * om - 2 * c * om + om - 3 * c - 2 * (om - c) * s
      let s1 := s + 1 - 2 * x1 * q⁻¹ * (om - c)
      ∀ (σ : W1 →+* W1),
        (∀ l : L, σ (algebraMap L W1 l) = algebraMap L W1 l) →
        σ s = s1 → σ x1 = (om + 2 * s + 1) - s1 * s1 + 1 →
        x1 ≠ 0 → q ≠ 0 →
        σ (q * x1⁻¹) = q * x1⁻¹ →
        (∀ w : W1, σ (σ w) = (q * x1⁻¹)⁻¹ * w * (q * x1⁻¹)) →
        ∀ (D : Type) [DivisionRing D] [Algebra K D] (β : W1 →+* D) (h U : D),
          U ≠ 0 →
          (∀ k : K, β (algebraMap L W1 (pL (MvPolynomial.C k))) = algebraMap K D k) →
          (∀ w : W1, h * β w = β w * h) →
          U⁻¹ * h * U = h + 1 →
          (∀ w : W1, U⁻¹ * β w * U = β (σ w)) →
          (∀ S : Subring D, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ w, β w ∈ S) → h ∈ S → U ∈ S → ∀ x, x ∈ S) →
          ∃ (X1 D1 X2 D2 : D),
            X1 * X2 = X2 * X1 ∧
            D1 * D2 = D2 * D1 ∧
            D1 * X1 = X1 * D1 + 1 ∧
            D2 * X2 = X2 * D2 + 1 ∧
            D1 * X2 = X2 * D1 ∧
            D2 * X1 = X1 * D2 ∧
            ∀ S : Subring D,
              (∀ x ∈ S, x⁻¹ ∈ S) →
              (∀ l : L, β (algebraMap L W1 l) ∈ S) →
              X1 ∈ S → D1 ∈ S → X2 ∈ S → D2 ∈ S →
              β x1 ∈ S ∧ β d1 ∈ S ∧ h ∈ S ∧ U ∈ S

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 K _ _ _ L pL W1 _ _ g1 hg1 W2 _ _ g2 hg2
    q1 x1 d1 s c z om q s1 σ hσL hσs hσx1 D _ _ β h U hU hβK hh_comm hUh hconj hgen
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K 2
  rcases h2 K W1 g1 hg1 σ hσL hσs hσx1 with ⟨hx1_ne, hq_ne, hσg, hσ2⟩
  rcases h3 K W1 g1 hg1 σ hσL hσs hσx1 hx1_ne hq_ne hσg hσ2 D β h U hU hβK hh_comm hUh hconj hgen
    with ⟨X1, D1, X2, D2, hX12, hD12, hDX1, hDX2, hD1X2, hD2X1, hgenW⟩
  let βL : L →+* D := β.comp (algebraMap L W1)
  have hβL_central : ∀ (l : L) (x : D), βL l * x = x * βL l := by
    intro l x
    let Zl : Subring D :=
      { carrier := {y : D | βL l * y = y * βL l}
        mul_mem' := fun {a b} ha hb => by
          change βL l * (a * b) = (a * b) * βL l
          rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
        one_mem' := by change βL l * 1 = 1 * βL l; simp
        add_mem' := fun {a b} ha hb => by
          change βL l * (a + b) = (a + b) * βL l
          rw [mul_add, add_mul, ha, hb]
        zero_mem' := by change βL l * 0 = 0 * βL l; simp
        neg_mem' := fun {a} ha => by
          change βL l * (-a) = (-a) * βL l
          rw [mul_neg, neg_mul, ha] }
    have hZl_inv : ∀ y ∈ Zl, y⁻¹ ∈ Zl := by
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0; change βL l * 0⁻¹ = 0⁻¹ * βL l; simp
      · change βL l * y⁻¹ = y⁻¹ * βL l
        calc
          βL l * y⁻¹ = y⁻¹ * (y * βL l) * y⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
          _ = y⁻¹ * (βL l * y) * y⁻¹ := by rw [← hy]
          _ = y⁻¹ * βL l * (y * y⁻¹) := by simp only [mul_assoc]
          _ = y⁻¹ * βL l := by rw [mul_inv_cancel₀ hy0, mul_one]
    have hZl_W1 : ∀ w : W1, β w ∈ Zl := by
      intro w
      change β (algebraMap L W1 l) * β w = β w * β (algebraMap L W1 l)
      rw [← map_mul, ← map_mul, Algebra.commutes l w]
    have hZl_h : h ∈ Zl := by
      change β (algebraMap L W1 l) * h = h * β (algebraMap L W1 l)
      exact (hh_comm (algebraMap L W1 l)).symm
    have hZl_U : U ∈ Zl := by
      change β (algebraMap L W1 l) * U = U * β (algebraMap L W1 l)
      have h1 : U⁻¹ * β (algebraMap L W1 l) * U = β (algebraMap L W1 l) := by
        rw [hconj, hσL]
      calc
        β (algebraMap L W1 l) * U = U * (U⁻¹ * β (algebraMap L W1 l) * U) := by
          simp only [mul_assoc, mul_inv_cancel_left₀ hU]
        _ = U * β (algebraMap L W1 l) := by rw [h1]
    exact hgen Zl hZl_inv hZl_W1 hZl_h hZl_U x
  let _ : Algebra L D := βL.toAlgebra' hβL_central
  let fFree : Operators L 2 →ₐ[L] D :=
    FreeAlgebra.lift L (fun v : Fin 2 ⊕ Fin 2 =>
      match v with
      | .inl 0 => X1
      | .inl 1 => X2
      | .inr 0 => D1
      | .inr 1 => D2)
  have hrel : ∀ a b : Operators L 2, WeylRel L 2 a b → fFree a = fFree b := by
    intro a b hr
    cases hr with
    | positions i j =>
      fin_cases i <;> fin_cases j
      · simp [fFree]
      · simpa [fFree] using hX12
      · simpa [fFree] using hX12.symm
      · simp [fFree]
    | derivatives i j =>
      fin_cases i <;> fin_cases j
      · simp [fFree]
      · simpa [fFree] using hD12
      · simpa [fFree] using hD12.symm
      · simp [fFree]
    | mixed i j =>
      fin_cases i <;> fin_cases j
      · simpa [fFree] using hDX1
      · simpa [fFree] using hD1X2
      · simpa [fFree] using hD2X1
      · simpa [fFree] using hDX2
  have hcon : ringConGen (WeylRel L 2) ≤ RingCon.ker fFree.toRingHom :=
    RingCon.ringConGen_le.2 (fun a b hr => hrel a b hr)
  let ΦRing : WeylAlgebra L 2 →+* D :=
    RingCon.lift (ringConGen (WeylRel L 2)) fFree.toRingHom hcon
  have hΦ_L : ∀ l : L, ΦRing (algebraMap L (WeylAlgebra L 2) l) = βL l := by
    intro l
    change ΦRing (RingCon.mk' (ringConGen (WeylRel L 2)) (algebraMap L (Operators L 2) l)) = βL l
    change fFree (algebraMap L (Operators L 2) l) = βL l
    rw [fFree.commutes l]
    rfl
  have hΦ_inj : Function.Injective ΦRing := h1 L D ΦRing
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 hΦ_inj with ⟨α, hα⟩
  have hα_L : ∀ l : L, α (algebraMap L W2 l) = β (algebraMap L W1 l) := by
    intro l
    rw [← g2.commutes l]
    change α (g2.toRingHom (algebraMap L (WeylAlgebra L 2) l)) = βL l
    rw [hα, hΦ_L]
  have hα_surj : Function.Surjective α := by
    let S : Subring D := α.range
    have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := by
      rintro x ⟨w, rfl⟩
      exact ⟨w⁻¹, map_inv₀ α w⟩
    have hS_L : ∀ l : L, β (algebraMap L W1 l) ∈ S := fun l => ⟨algebraMap L W2 l, hα_L l⟩
    have hS_X1 : X1 ∈ S := by
      refine ⟨g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))), ?_⟩
      change α (g2.toRingHom _) = X1
      rw [hα]
      change fFree (FreeAlgebra.ι L (.inl 0)) = X1
      simp [fFree]
    have hS_X2 : X2 ∈ S := by
      refine ⟨g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1))), ?_⟩
      change α (g2.toRingHom _) = X2
      rw [hα]
      change fFree (FreeAlgebra.ι L (.inl 1)) = X2
      simp [fFree]
    have hS_D1 : D1 ∈ S := by
      refine ⟨g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0))), ?_⟩
      change α (g2.toRingHom _) = D1
      rw [hα]
      change fFree (FreeAlgebra.ι L (.inr 0)) = D1
      simp [fFree]
    have hS_D2 : D2 ∈ S := by
      refine ⟨g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))), ?_⟩
      change α (g2.toRingHom _) = D2
      rw [hα]
      change fFree (FreeAlgebra.ι L (.inr 1)) = D2
      simp [fFree]
    rcases hgenW S hS_inv hS_L hS_X1 hS_D1 hS_X2 hS_D2 with ⟨hS_x1, hS_d1, hS_h, hS_U⟩
    have hS_W1 : ∀ w : W1, β w ∈ S := by
      apply weyl_frac_mem_subring g1 hg1 β S hS_inv hS_L
      · intro i; fin_cases i; exact hS_x1
      · intro i; fin_cases i; exact hS_d1
    intro y
    exact hgen S hS_inv hS_W1 hS_h hS_U y
  let eW2D : W2 ≃+* D := RingEquiv.ofBijective α ⟨α.injective, hα_surj⟩
  refine ⟨eW2D.symm, fun k => ?_⟩
  apply eW2D.injective
  rw [RingEquiv.apply_symm_apply]
  change algebraMap K D k = α (algebraMap L W2 (pL (MvPolynomial.C k)))
  rw [hα_L, hβK]

end OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1
