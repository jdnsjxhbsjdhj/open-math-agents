import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Skew-Laurent reduction of cyclic quadratic descent for U(sp_4, e_min)

We reduce `OMA.R_mo_365710_R1_H3_R1_H4_R1.H4` (cyclic quadratic descent from the explicit
degree-2 extension `DM = W2 + W2 * U` back to `W2 = Frac(WeylAlgebra (K(t_0, t_1)) 2)`)
to three clean hypotheses eliminating the first Weyl pair `(x0, d0)` and the quadratic
relation `U^2 * x1 = x0 * qW2`:
1. `H1`: Existence of a right fraction division ring `W1` and simplicity of `WeylAlgebra L 1`
   over any characteristic zero field `L`.
2. `H2`: Existence of the explicit `L`-linear endomorphism `sigma : W1 ->+* W1` on
   `W1 = Frac(WeylAlgebra (K(t_0, t_1)) 1)` together with `x1 != 0` and `qW != 0`.
3. `H3`: Skew-Laurent untwisting: any division ring `D` generated over `W1` by a commuting
   element `h` and a nonzero shift element `U` with `U^-1 * h * U = h + 1` and
   `U^-1 * beta w * U = beta (sigma w)` is `K`-isomorphic to `W2`.
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1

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

private lemma weyl_frac_eq_on_gens {L W D : Type} {r : ℕ} [Field L] [DivisionRing W]
    [Algebra L W] [DivisionRing D]
    (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (f1 f2 : W →+* D)
    (hL : ∀ l : L, f1 (algebraMap L W l) = f2 (algebraMap L W l))
    (hx : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))))
    (hd : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))))) :
    ∀ w : W, f1 w = f2 w := by
  have hfree : ∀ p : Operators L r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) p)) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) p)) := by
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
      rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul p q hp hq =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, hq]
  have halg : ∀ a : WeylAlgebra L r, f1 (g a) = f2 (g a) := by
    intro a
    rcases Quotient.exists_rep a with ⟨p, rfl⟩
    exact hfree p
  intro w
  rcases hg.2 w with ⟨a, b, _, rfl⟩
  change f1 (g a * (g b)⁻¹) = f2 (g a * (g b)⁻¹)
  rw [map_mul, map_inv₀, map_mul, map_inv₀, halg a, halg b]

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

private lemma weyl_frac_commute_with {L W D : Type} {r : ℕ} [Field L] [DivisionRing W]
    [Algebra L W] [DivisionRing D]
    (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (α : W →+* D) (h : D)
    (hL : ∀ l : L, h * α (algebraMap L W l) = α (algebraMap L W l) * h)
    (hx : ∀ i : Fin r,
      h * α (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) =
      α (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) * h)
    (hd : ∀ i : Fin r,
      h * α (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) =
      α (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) * h) :
    ∀ w : W, h * α w = α w * h := by
  let S : Subring D :=
    { carrier := {x : D | h * x = x * h}
      mul_mem' := by
        intro x y hx' hy'
        change h * (x * y) = (x * y) * h
        rw [← mul_assoc, hx', mul_assoc, hy', ← mul_assoc]
      one_mem' := by change h * 1 = 1 * h; simp
      add_mem' := by
        intro x y hx' hy'
        change h * (x + y) = (x + y) * h
        rw [mul_add, add_mul, hx', hy']
      zero_mem' := by change h * 0 = 0 * h; simp
      neg_mem' := by
        intro x hx'
        change h * (-x) = (-x) * h
        rw [mul_neg, neg_mul, hx'] }
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx'
    by_cases h0 : x = 0
    · subst h0
      change h * 0⁻¹ = 0⁻¹ * h
      simp
    · change h * x⁻¹ = x⁻¹ * h
      calc
        h * x⁻¹ = x⁻¹ * (x * h) * x⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        _ = x⁻¹ * (h * x) * x⁻¹ := by rw [← hx']
        _ = x⁻¹ * h * (x * x⁻¹) := by simp only [mul_assoc]
        _ = x⁻¹ * h := by rw [mul_inv_cancel₀ h0, mul_one]
  exact weyl_frac_mem_subring g hg α S hinv hL hx hd

private noncomputable def embedWeyl1To2 {L : Type} [Field L] :
    WeylAlgebra L 1 →ₐ[L] WeylAlgebra L 2 := by
  let qW2 := RingCon.mk' (ringConGen (WeylRel L 2))
  let fFree : Operators L 1 →ₐ[L] WeylAlgebra L 2 :=
    FreeAlgebra.lift L (fun v : Fin 1 ⊕ Fin 1 =>
      match v with
      | .inl _ => qW2 (FreeAlgebra.ι L (.inl 1))
      | .inr _ => qW2 (FreeAlgebra.ι L (.inr 1)))
  have hrel : ∀ a b : Operators L 1, WeylRel L 1 a b → fFree a = fFree b := by
    intro a b hr
    cases hr with
    | positions i j =>
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply]
    | derivatives i j =>
      simp only [fFree, map_mul, FreeAlgebra.lift_ι_apply]
    | mixed i j =>
      have hij : i = j := Subsingleton.elim i j
      subst hij
      have h2 : qW2 (FreeAlgebra.ι L (.inr 1) * FreeAlgebra.ι L (.inl 1)) =
          qW2 (FreeAlgebra.ι L (.inl 1) * FreeAlgebra.ι L (.inr 1) + if (1 : Fin 2) = 1 then 1 else 0) :=
        Quotient.sound' (RingConGen.Rel.of _ _ (WeylRel.mixed (K := L) (r := 2) 1 1))
      simpa only [fFree, qW2, map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, ↓reduceIte]
        using h2
  have hcon : ringConGen (WeylRel L 1) ≤ RingCon.ker fFree.toRingHom :=
    RingCon.ringConGen_le.2 (fun a b hr => hrel a b hr)
  let φRing : WeylAlgebra L 1 →+* WeylAlgebra L 2 :=
    RingCon.lift (ringConGen (WeylRel L 1)) fFree.toRingHom hcon
  exact
    { toRingHom := φRing
      commutes' := fun l => by
        change φRing (RingCon.mk' (ringConGen (WeylRel L 1)) (algebraMap L (Operators L 1) l)) = _
        change fFree (algebraMap L (Operators L 1) l) = _
        exact fFree.commutes l }

private lemma embedWeyl1To2_inl {L : Type} [Field L] :
    embedWeyl1To2 (RingCon.mk' (ringConGen (WeylRel L 1))
      (FreeAlgebra.ι L (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
      RingCon.mk' (ringConGen (WeylRel L 2))
        (FreeAlgebra.ι L (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2)) := by
  change FreeAlgebra.lift L _ (FreeAlgebra.ι L (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)) = _
  rw [FreeAlgebra.lift_ι_apply]

private lemma embedWeyl1To2_inr {L : Type} [Field L] :
    embedWeyl1To2 (RingCon.mk' (ringConGen (WeylRel L 1))
      (FreeAlgebra.ι L (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1))) =
      RingCon.mk' (ringConGen (WeylRel L 2))
        (FreeAlgebra.ι L (Sum.inr (1 : Fin 2) : Fin 2 ⊕ Fin 2)) := by
  change FreeAlgebra.lift L _ (FreeAlgebra.ι L (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) = _
  rw [FreeAlgebra.lift_ι_apply]

/-- Existence of a right fraction division ring and simplicity for the 1st Weyl algebra
over any characteristic zero field `L`. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L],
    (∃ (W1 : Type) (_ : DivisionRing W1) (_ : Algebra L W1) (g1 : WeylAlgebra L 1 →ₐ[L] W1),
      IsFractionEmbedding g1.toRingHom) ∧
    (∀ (D : Type) [DivisionRing D] (Φ : WeylAlgebra L 1 →+* D), Function.Injective Φ)

/-- Existence of the explicit `L`-linear endomorphism `sigma : W1 ->+* W1` on the
1st Weyl division ring over `K(t_0, t_1)`, together with non-vanishing of `x1` and `qW`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let L := FractionRing (MvPolynomial (Fin 2) K)
    ∀ (W1 : Type) [DivisionRing W1] [Algebra L W1] (g1 : WeylAlgebra L 1 →ₐ[L] W1),
      IsFractionEmbedding g1.toRingHom →
      let qW1 := RingCon.mk' (ringConGen (WeylRel L 1))
      let x1 := g1 (qW1 (FreeAlgebra.ι L (.inl 0)))
      let d1 := g1 (qW1 (FreeAlgebra.ι L (.inr 0)))
      let sW := -(2 * d1 * x1)
      let cW := algebraMap L W1 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 0))
      let zW := algebraMap L W1 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 1))
      let omW := x1 + sW * sW - 1
      let qW := zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW
      let s1 := sW + 1 - 2 * x1 * qW⁻¹ * (omW - cW)
      ∃ (σ : W1 →+* W1),
        x1 ≠ 0 ∧ qW ≠ 0 ∧
        (∀ l : L, σ (algebraMap L W1 l) = algebraMap L W1 l) ∧
        σ sW = s1 ∧
        σ x1 = (omW + 2 * sW + 1) - s1 * s1 + 1

/-- Skew-Laurent untwisting: any division ring `D` generated over `W1 = Frac(A_1(K(t_0, t_1)))`
by a commuting element `h` and a nonzero element `U` satisfying `U^-1 * h * U = h + 1` and
`U^-1 * beta w * U = beta (sigma w)` is `K`-isomorphic to `W2 = Frac(A_2(K(t_0, t_1)))`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let L := FractionRing (MvPolynomial (Fin 2) K)
    let pL := algebraMap (MvPolynomial (Fin 2) K) L
    ∀ (W1 : Type) [DivisionRing W1] [Algebra L W1] (g1 : WeylAlgebra L 1 →ₐ[L] W1),
      IsFractionEmbedding g1.toRingHom →
      ∀ (W2 : Type) [DivisionRing W2] [Algebra L W2] (g2 : WeylAlgebra L 2 →ₐ[L] W2),
        IsFractionEmbedding g2.toRingHom →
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
          ∀ (D : Type) [DivisionRing D] [Algebra K D] (β : W1 →+* D) (h U : D),
            U ≠ 0 →
            (∀ k : K, β (algebraMap L W1 (pL (MvPolynomial.C k))) = algebraMap K D k) →
            (∀ w : W1, h * β w = β w * h) →
            U⁻¹ * h * U = h + 1 →
            (∀ w : W1, U⁻¹ * β w * U = β (σ w)) →
            (∀ S : Subring D, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ w, β w ∈ S) → h ∈ S → U ∈ S → ∀ x, x ∈ S) →
            ∃ (e : D ≃+* W2), ∀ k : K, e (algebraMap K D k) = algebraMap L W2 (pL (MvPolynomial.C k))

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 K _ _ _ L W2 _ _ g2 hg2 DM _ _ α U hU hαK hspan
    qW2 x0 d0 x1 d1 hW sW cW zW omW qW2_elem s1 hU_L hU2x1 hUx0 hUhW hUsW hUx1
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K 2
  rcases h1 L with ⟨⟨W1, instDivW1, instAlgW1, g1, hg1⟩, hsimp1⟩
  let _ : DivisionRing W1 := instDivW1
  let _ : Algebra L W1 := instAlgW1
  set qW1 := RingCon.mk' (ringConGen (WeylRel L 1))
  set x1_1 := g1 (qW1 (FreeAlgebra.ι L (.inl 0)))
  set d1_1 := g1 (qW1 (FreeAlgebra.ι L (.inr 0)))
  set sW_1 := -(2 * d1_1 * x1_1)
  set cW_1 := algebraMap L W1 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 0))
  set zW_1 := algebraMap L W1 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 1))
  set omW_1 := x1_1 + sW_1 * sW_1 - 1
  set qW_1 := zW_1 + omW_1 * omW_1 - 2 * cW_1 * omW_1 + omW_1 - 3 * cW_1 - 2 * (omW_1 - cW_1) * sW_1
  set s1_1 := sW_1 + 1 - 2 * x1_1 * qW_1⁻¹ * (omW_1 - cW_1)
  rcases h2 K W1 g1 hg1 with ⟨σ, hx1_ne, hqW_ne, hσL, hσs, hσx1⟩
  let j12Alg : WeylAlgebra L 1 →ₐ[L] W2 := g2.comp embedWeyl1To2
  have hj12_inj : Function.Injective j12Alg.toRingHom := hsimp1 W2 j12Alg.toRingHom
  rcases exists_ringHom_of_isFractionEmbedding_inj hg1 hj12_inj with ⟨ι12, hι12⟩
  have hι12_L : ∀ l : L, ι12 (algebraMap L W1 l) = algebraMap L W2 l := by
    intro l
    rw [← g1.commutes l]
    change ι12 (g1.toRingHom (algebraMap L (WeylAlgebra L 1) l)) = algebraMap L W2 l
    rw [hι12]
    exact j12Alg.commutes l
  have hι12_x1 : ι12 x1_1 = x1 := by
    change ι12 (g1.toRingHom (qW1 (FreeAlgebra.ι L (.inl 0)))) = g2 (qW2 (FreeAlgebra.ι L (.inl 1)))
    rw [hι12]
    change g2 (embedWeyl1To2 (qW1 (FreeAlgebra.ι L (.inl 0)))) = _
    rw [embedWeyl1To2_inl]
  have hι12_d1 : ι12 d1_1 = d1 := by
    change ι12 (g1.toRingHom (qW1 (FreeAlgebra.ι L (.inr 0)))) = g2 (qW2 (FreeAlgebra.ι L (.inr 1)))
    rw [hι12]
    change g2 (embedWeyl1To2 (qW1 (FreeAlgebra.ι L (.inr 0)))) = _
    rw [embedWeyl1To2_inr]
  have hι12_sW : ι12 sW_1 = sW := by
    simp only [sW_1, sW, map_neg, map_mul, map_ofNat, hι12_d1, hι12_x1]
  have hι12_cW : ι12 cW_1 = cW := hι12_L _
  have hι12_zW : ι12 zW_1 = zW := hι12_L _
  have hι12_omW : ι12 omW_1 = omW := by
    simp only [omW_1, omW, map_sub, map_add, map_mul, map_one, hι12_x1, hι12_sW]
  have hι12_qW : ι12 qW_1 = qW2_elem := by
    simp only [qW_1, qW2_elem, map_add, map_sub, map_mul, map_ofNat,
      hι12_zW, hι12_omW, hι12_cW, hι12_sW]
  have hι12_s1 : ι12 s1_1 = s1 := by
    simp only [s1_1, s1, map_sub, map_add, map_mul, map_inv₀, map_one, map_ofNat,
      hι12_sW, hι12_x1, hι12_qW, hι12_omW, hι12_cW]
  let β : W1 →+* DM := α.comp ι12
  have hβK : ∀ k : K, β (algebraMap L W1
      (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.C k))) = algebraMap K DM k := by
    intro k
    change α (ι12 (algebraMap L W1 _)) = _
    rw [hι12_L, hαK]
  have hweyl2 : ∀ {a b : Operators L 2}, WeylRel L 2 a b → qW2 a = qW2 b := fun h =>
    Quotient.sound' (RingConGen.Rel.of _ _ h)
  have hcomm_x0_x1 : x0 * x1 = x1 * x0 := by
    have hr := congrArg g2 (hweyl2 (WeylRel.positions (K := L) (r := 2) (0 : Fin 2) 1))
    simpa only [x0, x1, qW2, map_mul] using hr
  have hcomm_d0_d1 : d0 * d1 = d1 * d0 := by
    have hr := congrArg g2 (hweyl2 (WeylRel.derivatives (K := L) (r := 2) (0 : Fin 2) 1))
    simpa only [d0, d1, qW2, map_mul] using hr
  have hcomm_d0_x1 : d0 * x1 = x1 * d0 := by
    have hr := congrArg g2 (hweyl2 (WeylRel.mixed (K := L) (r := 2) (0 : Fin 2) 1))
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa only [d0, x1, qW2, hne, ↓reduceIte, add_zero, map_mul, map_add, map_zero] using hr
  have hcomm_d1_x0 : d1 * x0 = x0 * d1 := by
    have hr := congrArg g2 (hweyl2 (WeylRel.mixed (K := L) (r := 2) (1 : Fin 2) 0))
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simpa only [d1, x0, qW2, hne, ↓reduceIte, add_zero, map_mul, map_add, map_zero] using hr
  have hcomm_hW_L : ∀ l : L, hW * algebraMap L W2 l = algebraMap L W2 l * hW := by
    intro l
    exact (Algebra.commutes l hW).symm
  have hcomm_hW_x1 : hW * x1 = x1 * hW := by
    calc
      2 * d0 * x0 * x1 = 2 * d0 * (x0 * x1) := by simp only [mul_assoc]
      _ = 2 * d0 * (x1 * x0) := by rw [hcomm_x0_x1]
      _ = 2 * (d0 * x1) * x0 := by simp only [mul_assoc]
      _ = 2 * (x1 * d0) * x0 := by rw [hcomm_d0_x1]
      _ = (2 * x1) * d0 * x0 := by simp only [mul_assoc]
      _ = (x1 * 2) * d0 * x0 := by
        have h2 : (2 : W2) * x1 = x1 * 2 := by noncomm_ring
        rw [h2]
      _ = x1 * (2 * d0 * x0) := by simp only [mul_assoc]
  have hcomm_hW_d1 : hW * d1 = d1 * hW := by
    calc
      2 * d0 * x0 * d1 = 2 * d0 * (x0 * d1) := by simp only [mul_assoc]
      _ = 2 * d0 * (d1 * x0) := by rw [← hcomm_d1_x0]
      _ = 2 * (d0 * d1) * x0 := by simp only [mul_assoc]
      _ = 2 * (d1 * d0) * x0 := by rw [hcomm_d0_d1]
      _ = (2 * d1) * d0 * x0 := by simp only [mul_assoc]
      _ = (d1 * 2) * d0 * x0 := by
        have h2 : (2 : W2) * d1 = d1 * 2 := by noncomm_ring
        rw [h2]
      _ = d1 * (2 * d0 * x0) := by simp only [mul_assoc]
  have hh_comm_W1 : ∀ w : W1, α hW * β w = β w * α hW := by
    have hW2_comm : ∀ w : W1, hW * ι12 w = ι12 w * hW := by
      apply weyl_frac_commute_with g1 hg1 ι12 hW
      · intro l; rw [hι12_L]; exact hcomm_hW_L l
      · intro i; fin_cases i; change hW * ι12 x1_1 = ι12 x1_1 * hW; rw [hι12_x1]; exact hcomm_hW_x1
      · intro i; fin_cases i; change hW * ι12 d1_1 = ι12 d1_1 * hW; rw [hι12_d1]; exact hcomm_hW_d1
    intro w
    change α hW * α (ι12 w) = α (ι12 w) * α hW
    rw [← map_mul, ← map_mul, hW2_comm w]
  have hUh : U⁻¹ * α hW * U = α hW + 1 := by
    rw [hUhW, map_add, map_one]
  let conjU : W1 →+* DM :=
    { toFun := fun w => U⁻¹ * β w * U
      map_one' := by rw [map_one, mul_one, inv_mul_cancel₀ hU]
      map_mul' := fun a b => by
        rw [map_mul]
        simp only [mul_assoc, mul_inv_cancel_left₀ hU]
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_add' := fun a b => by rw [map_add, mul_add, add_mul] }
  have h_charZero_W1 : CharZero W1 :=
    charZero_of_injective_algebraMap (algebraMap L W1).injective
  have h2_ne_W1 : (2 : W1) ≠ 0 := two_ne_zero
  have hx1_ne' : x1_1 ≠ 0 := hx1_ne
  have hqW_ne' : qW_1 ≠ 0 := hqW_ne
  have hd1_eq : d1_1 = -((2 : W1)⁻¹ * sW_1 * x1_1⁻¹) := by
    have h1 : (2 : W1) * d1_1 * x1_1 = -sW_1 := by
      simp only [sW_1, neg_neg]
    calc
      d1_1 = (2 : W1)⁻¹ * ((2 : W1) * d1_1 * x1_1) * x1_1⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel₀ hx1_ne', mul_one, inv_mul_cancel_left₀ h2_ne_W1]
      _ = (2 : W1)⁻¹ * (-sW_1) * x1_1⁻¹ := by rw [h1]
      _ = -((2 : W1)⁻¹ * sW_1 * x1_1⁻¹) := by rw [mul_neg, neg_mul]
  have hσs' : σ sW_1 = s1_1 := hσs
  have hσx1' : σ x1_1 = (omW_1 + 2 * sW_1 + 1) - s1_1 * s1_1 + 1 := hσx1
  have hconj_x1 : conjU x1_1 = (β.comp σ) x1_1 := by
    change U⁻¹ * α (ι12 x1_1) * U = α (ι12 (σ x1_1))
    rw [hι12_x1, hσx1', hUx1]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, hι12_omW, hι12_sW, hι12_s1]
  have hconj_s : conjU sW_1 = (β.comp σ) sW_1 := by
    change U⁻¹ * α (ι12 sW_1) * U = α (ι12 (σ sW_1))
    rw [hι12_sW, hσs', hι12_s1, hUsW]
  have hconj_eq : ∀ w : W1, U⁻¹ * β w * U = β (σ w) := by
    intro w
    change conjU w = (β.comp σ) w
    apply weyl_frac_eq_on_gens g1 hg1 conjU (β.comp σ)
    · intro l
      change U⁻¹ * α (ι12 (algebraMap L W1 l)) * U = α (ι12 (σ (algebraMap L W1 l)))
      rw [hι12_L, hσL, hι12_L, hU_L]
    · intro i
      fin_cases i
      exact hconj_x1
    · intro i
      fin_cases i
      change conjU d1_1 = (β.comp σ) d1_1
      have hmap : ∀ (f : W1 →+* DM) (a b : W1),
          f (-((2 : W1)⁻¹ * a * b⁻¹)) = -((2 : DM)⁻¹ * f a * (f b)⁻¹) := fun f a b => by
        rw [map_neg, map_mul, map_mul, map_inv₀, map_inv₀, map_ofNat]
      rw [hd1_eq, hmap conjU sW_1 x1_1, hmap (β.comp σ) sW_1 x1_1, hconj_s, hconj_x1]
  have hgen : ∀ S : Subring DM, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ w : W1, β w ∈ S) → α hW ∈ S → U ∈ S →
      ∀ x : DM, x ∈ S := by
    intro S hSinv hSβ hSh hSU x
    have hα_qW_ne : α qW2_elem ≠ 0 := by
      rw [← hι12_qW]
      exact map_ne_zero_of_inj β.injective hqW_ne'
    have hα_x1_ne : α x1 ≠ 0 := by
      rw [← hι12_x1]
      exact map_ne_zero_of_inj β.injective hx1_ne'
    have hα_x0_eq : α x0 = U * U * α x1 * (α qW2_elem)⁻¹ := by
      have hmul : U * U * α x1 = α x0 * α qW2_elem := by
        simpa only [map_mul] using hU2x1
      rw [hmul, mul_assoc, mul_inv_cancel₀ hα_qW_ne, mul_one]
    have hα_x0_ne : α x0 ≠ 0 := by
      rw [hα_x0_eq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hU hU) hα_x1_ne) (inv_ne_zero hα_qW_ne)
    have hα_x0_mem : α x0 ∈ S := by
      rw [hα_x0_eq, ← hι12_x1, ← hι12_qW]
      exact S.mul_mem (S.mul_mem (S.mul_mem hSU hSU) (hSβ x1_1)) (hSinv _ (hSβ qW_1))
    have h_charZero_DM : CharZero DM :=
      charZero_of_injective_algebraMap (algebraMap K DM).injective
    have h2_ne_DM : (2 : DM) ≠ 0 := two_ne_zero
    have hα_d0_eq : α d0 = (2 : DM)⁻¹ * α hW * (α x0)⁻¹ := by
      have h1 : α hW = (2 : DM) * α d0 * α x0 := by
        simp only [hW, map_mul, map_ofNat]
      rw [h1]
      simp only [mul_assoc, mul_inv_cancel₀ hα_x0_ne, mul_one, inv_mul_cancel_left₀ h2_ne_DM]
    have h2_mem : (2 : DM) ∈ S := by
      have h2eq : (2 : DM) = 1 + 1 := by norm_num
      rw [h2eq]
      exact S.add_mem S.one_mem S.one_mem
    have hα_d0_mem : α d0 ∈ S := by
      rw [hα_d0_eq]
      exact S.mul_mem (S.mul_mem (hSinv _ h2_mem) hSh) (hSinv _ hα_x0_mem)
    have hSW2 : ∀ w : W2, α w ∈ S := by
      apply weyl_frac_mem_subring g2 hg2 α S hSinv
      · intro l
        rw [← hι12_L l]
        exact hSβ (algebraMap L W1 l)
      · intro i
        fin_cases i
        · exact hα_x0_mem
        · change α x1 ∈ S
          rw [← hι12_x1]
          exact hSβ x1_1
      · intro i
        fin_cases i
        · exact hα_d0_mem
        · change α d1 ∈ S
          rw [← hι12_d1]
          exact hSβ d1_1
    rcases hspan x with ⟨a, b, rfl⟩
    exact S.add_mem (hSW2 a) (S.mul_mem (hSW2 b) hSU)
  exact h3 K W1 g1 hg1 W2 g2 hg2 σ hσL hσs hσx1 DM β (α hW) U hU hβK hh_comm_W1 hUh hconj_eq hgen

end OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1
