import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Schwinger involution and embedded minimal W-algebra identities inside W2

We prove `OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2`: inside any right fraction
division ring `W2` of `WeylAlgebra L 2` where `L = Frac(K[c, z])`, the explicit Schwinger
involution `tau` exists as a ring automorphism of `W2`, and the embedded minimal finite
W-algebra generators satisfy all required commutation, non-vanishing, conjugation, and
recovery identities.
-/

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

noncomputable section

section FracHelpers

private lemma map_ne_zero_of_inj {A D : Type} [Ring A] [DivisionRing D]
    {h : A →+* D} (hinj : Function.Injective h) {a : A} (ha : a ≠ 0) : h a ≠ 0 := by
  intro h0
  apply ha
  apply hinj
  rw [h0, map_zero]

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

private lemma weyl2_ringHom_of_gens {L B : Type} [Field L] [DivisionRing B] [Algebra L B]
    (X1 D1 X2 D2 : B)
    (hX12 : X1 * X2 = X2 * X1) (hD12 : D1 * D2 = D2 * D1)
    (hDX1 : D1 * X1 = X1 * D1 + 1) (hDX2 : D2 * X2 = X2 * D2 + 1)
    (hD1X2 : D1 * X2 = X2 * D1) (hD2X1 : D2 * X1 = X1 * D2) :
    ∃ Φ : WeylAlgebra L 2 →+* B,
      (∀ l : L, Φ (algebraMap L (WeylAlgebra L 2) l) = algebraMap L B l) ∧
      Φ (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))) = X1 ∧
      Φ (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1))) = X2 ∧
      Φ (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0))) = D1 ∧
      Φ (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))) = D2 := by
  let fFree : Operators L 2 →ₐ[L] B :=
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
  let Φ : WeylAlgebra L 2 →+* B :=
    RingCon.lift (ringConGen (WeylRel L 2)) fFree.toRingHom hcon
  refine ⟨Φ, fun l => ?_, by simp [Φ, fFree], by simp [Φ, fFree],
    by simp [Φ, fFree], by simp [Φ, fFree]⟩
  change fFree (algebraMap L (Operators L 2) l) = algebraMap L B l
  rw [fFree.commutes l]

end FracHelpers

section Weyl2Simple

variable {L : Type} [Field L]

private abbrev W2A (L : Type) [Field L] := WeylAlgebra L 2
private abbrev mkW (L : Type) [Field L] : Operators L 2 →+* W2A L :=
  RingCon.mk' (ringConGen (WeylRel L 2))

private def x0 (L : Type) [Field L] : W2A L := mkW L (FreeAlgebra.ι L (.inl 0))
private def x1 (L : Type) [Field L] : W2A L := mkW L (FreeAlgebra.ι L (.inl 1))
private def d0 (L : Type) [Field L] : W2A L := mkW L (FreeAlgebra.ι L (.inr 0))
private def d1 (L : Type) [Field L] : W2A L := mkW L (FreeAlgebra.ι L (.inr 1))

private lemma weyl_rel {a b : Operators L 2} (h : WeylRel L 2 a b) : mkW L a = mkW L b :=
  Quotient.sound' (RingConGen.Rel.of _ _ h)

private lemma comm_x0_x1 : Commute (x0 L) (x1 L) := by
  change x0 L * x1 L = x1 L * x0 L
  simpa only [x0, x1, map_mul] using weyl_rel (WeylRel.positions (K := L) (r := 2) 0 1)

private lemma comm_d0_d1 : Commute (d0 L) (d1 L) := by
  change d0 L * d1 L = d1 L * d0 L
  simpa only [d0, d1, map_mul] using weyl_rel (WeylRel.derivatives (K := L) (r := 2) 0 1)

private lemma comm_d0_x1 : Commute (d0 L) (x1 L) := by
  change d0 L * x1 L = x1 L * d0 L
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 0 1)
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simpa only [d0, x1, hne, ↓reduceIte, add_zero, map_mul] using h

private lemma comm_d1_x0 : Commute (d1 L) (x0 L) := by
  change d1 L * x0 L = x0 L * d1 L
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 1 0)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simpa only [d1, x0, hne, ↓reduceIte, add_zero, map_mul] using h

private lemma rel_d0_x0 : d0 L * x0 L = x0 L * d0 L + 1 := by
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 0 0)
  simpa only [d0, x0, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma rel_d1_x1 : d1 L * x1 L = x1 L * d1 L + 1 := by
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 1 1)
  simpa only [d1, x1, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma alg_comm (c : L) (w : W2A L) : algebraMap L (W2A L) c * w = w * algebraMap L (W2A L) c :=
  Algebra.commutes c w

private lemma comm_pow_gen {R : Type} [Ring R] {a b : R} (h : a * b = b * a + 1) :
    ∀ n : ℕ, a * b ^ n = b ^ n * a + (n : R) * b ^ (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [h]
    | succ m =>
      have hk : m + 1 - 1 = m := by omega
      have hk2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [pow_succ', ← mul_assoc, h, add_mul, one_mul, mul_assoc, ih]
      rw [hk, hk2, mul_add, ← mul_assoc b (b ^ (m + 1)), ← pow_succ']
      have hcomm : b * ((m + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) * b := by
        exact (Nat.cast_comm (m + 1) b).symm
      rw [← mul_assoc b ((m + 1 : ℕ) : R), hcomm, mul_assoc ((m + 1 : ℕ) : R), ← pow_succ']
      push_cast
      noncomm_ring

private lemma pow_comm_gen {R : Type} [Ring R] {a b : R} (h : a * b = b * a + 1) :
    ∀ n : ℕ, a ^ n * b = b * a ^ n + (n : R) * a ^ (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [h]
    | succ m =>
      have hk : m + 1 - 1 = m := by omega
      have hk2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [pow_succ, mul_assoc, h, mul_add, mul_one, ← mul_assoc, ih]
      rw [hk, hk2, add_mul, mul_assoc b, ← pow_succ]
      rw [mul_assoc ((m + 1 : ℕ) : R), ← pow_succ]
      push_cast
      noncomm_ring

private abbrev Mon := Fin 4 →₀ ℕ
private abbrev e (i : Fin 4) : Mon := Finsupp.single i 1
private lemma e_self (i : Fin 4) : e i i = 1 := Finsupp.single_eq_same
private lemma e_ne {i j : Fin 4} (h : i ≠ j) : e i j = 0 := Finsupp.single_eq_of_ne h.symm

private def monVal (L : Type) [Field L] (m : Mon) : W2A L :=
  x0 L ^ (m 0) * x1 L ^ (m 1) * d0 L ^ (m 2) * d1 L ^ (m 3)

private def nfVal (L : Type) [Field L] (f : Mon →₀ L) : W2A L :=
  f.sum (fun m c => algebraMap L (W2A L) c * monVal L m)

private lemma nfVal_zero : nfVal L 0 = 0 := by simp [nfVal]

private lemma nfVal_add (f g : Mon →₀ L) : nfVal L (f + g) = nfVal L f + nfVal L g := by
  unfold nfVal
  apply Finsupp.sum_add_index'
  · intro m; simp
  · intro m c1 c2; rw [map_add, add_mul]

private lemma nfVal_single (m : Mon) (c : L) :
    nfVal L (Finsupp.single m c) = algebraMap L (W2A L) c * monVal L m := by
  unfold nfVal
  rw [Finsupp.sum_single_index]
  simp

private lemma nfVal_smul (a : L) (f : Mon →₀ L) :
    nfVal L (a • f) = algebraMap L (W2A L) a * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [nfVal_zero]
  | add f g hf hg => rw [smul_add, nfVal_add, nfVal_add, mul_add, hf, hg]
  | single m c =>
    rw [Finsupp.smul_single, nfVal_single, nfVal_single, smul_eq_mul, map_mul, mul_assoc]

private lemma monVal_mul_d1 (m : Mon) : monVal L m * d1 L = monVal L (m + e 3) := by
  unfold monVal
  have h0 : (m + e 3) 0 = m 0 := by simp
  have h1 : (m + e 3) 1 = m 1 := by simp
  have h2 : (m + e 3) 2 = m 2 := by simp
  have h3 : (m + e 3) 3 = m 3 + 1 := by simp
  rw [h0, h1, h2, h3, pow_succ, mul_assoc]

private lemma monVal_mul_d0 (m : Mon) : monVal L m * d0 L = monVal L (m + e 2) := by
  unfold monVal
  have h0 : (m + e 2) 0 = m 0 := by simp
  have h1 : (m + e 2) 1 = m 1 := by simp
  have h2 : (m + e 2) 2 = m 2 + 1 := by simp
  have h3 : (m + e 2) 3 = m 3 := by simp
  have hc : Commute (d1 L ^ (m 3)) (d0 L) := (Commute.symm comm_d0_d1).pow_left (m 3)
  rw [h0, h1, h2, h3, mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), hc.eq,
      ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
      mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), ← pow_succ]

private lemma monVal_mul_x1 (m : Mon) :
    monVal L m * x1 L =
      monVal L (m + e 1) +
      (if m 3 = 0 then 0 else algebraMap L (W2A L) (m 3 : L) * monVal L (m - e 3)) := by
  have h0 : (m + e 1) 0 = m 0 := by simp
  have h1 : (m + e 1) 1 = m 1 + 1 := by simp
  have h2 : (m + e 1) 2 = m 2 := by simp
  have h3 : (m + e 1) 3 = m 3 := by simp
  have hc_d0x1 : Commute (d0 L ^ m 2) (x1 L) := (comm_d0_x1 (L := L)).pow_left (m 2)
  have hd1x1 : d1 L ^ m 3 * x1 L = x1 L * d1 L ^ m 3 + (m 3 : W2A L) * d1 L ^ (m 3 - 1) :=
    pow_comm_gen (rel_d1_x1 (L := L)) (m 3)
  have hmain : monVal L m * x1 L =
      monVal L (m + e 1) +
      (m 3 : W2A L) * (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2 * d1 L ^ (m 3 - 1)) := by
    unfold monVal
    rw [h0, h1, h2, h3, mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), hd1x1, mul_add]
    congr 1
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
          mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), hc_d0x1.eq,
          ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc (x0 L ^ m 0), ← pow_succ]
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
          ← Nat.cast_comm (m 3) (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), mul_assoc]
  rw [hmain]
  split_ifs with hm3
  · simp [hm3]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 3) 0 = m 0 := by simp
    have hs1 : (m - e 3) 1 = m 1 := by simp
    have hs2 : (m - e 3) 2 = m 2 := by simp
    have hs3 : (m - e 3) 3 = m 3 - 1 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma monVal_mul_x0 (m : Mon) :
    monVal L m * x0 L =
      monVal L (m + e 0) +
      (if m 2 = 0 then 0 else algebraMap L (W2A L) (m 2 : L) * monVal L (m - e 2)) := by
  have h0 : (m + e 0) 0 = m 0 + 1 := by simp
  have h1 : (m + e 0) 1 = m 1 := by simp
  have h2 : (m + e 0) 2 = m 2 := by simp
  have h3 : (m + e 0) 3 = m 3 := by simp
  have hc_d1x0 : Commute (d1 L ^ m 3) (x0 L) := (comm_d1_x0 (L := L)).pow_left (m 3)
  have hc_x1x0 : Commute (x1 L ^ m 1) (x0 L) := (Commute.symm (comm_x0_x1 (L := L))).pow_left (m 1)
  have hd0x0 : d0 L ^ m 2 * x0 L = x0 L * d0 L ^ m 2 + (m 2 : W2A L) * d0 L ^ (m 2 - 1) :=
    pow_comm_gen (rel_d0_x0 (L := L)) (m 2)
  have hmain : monVal L m * x0 L =
      monVal L (m + e 0) +
      (m 2 : W2A L) * (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ (m 2 - 1) * d1 L ^ m 3) := by
    unfold monVal
    rw [h0, h1, h2, h3, mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), hc_d1x0.eq,
        ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
        mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), hd0x0, mul_add, add_mul]
    congr 1
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc (x0 L ^ m 0), hc_x1x0.eq,
          ← mul_assoc (x0 L ^ m 0), ← pow_succ]
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1),
          ← Nat.cast_comm (m 2) (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc ((m 2 : W2A L)),
          mul_assoc ((m 2 : W2A L))]
  rw [hmain]
  split_ifs with hm2
  · simp [hm2]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 2) 0 = m 0 := by simp
    have hs1 : (m - e 2) 1 = m 1 := by simp
    have hs2 : (m - e 2) 2 = m 2 - 1 := by simp
    have hs3 : (m - e 2) 3 = m 3 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma nfVal_surjective : Function.Surjective (nfVal L) := by
  have hmul_gen : ∀ (f : Mon →₀ L) (g : Fin 2 ⊕ Fin 2),
      ∃ f' : Mon →₀ L, nfVal L f' = nfVal L f * mkW L (FreeAlgebra.ι L g) := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [nfVal_zero]⟩
    | add f1 f2 h1 h2 =>
      rcases h1 with ⟨f1', hf1⟩
      rcases h2 with ⟨f2', hf2⟩
      exact ⟨f1' + f2', by rw [nfVal_add, hf1, hf2, nfVal_add, add_mul]⟩
    | single m c =>
      rw [nfVal_single]
      cases g with
      | inl i =>
        fin_cases i
        · change ∃ f', nfVal L f' = algebraMap L (W2A L) c * monVal L m * x0 L
          rw [mul_assoc, monVal_mul_x0]
          by_cases hm2 : m 2 = 0
          · refine ⟨Finsupp.single (m + e 0) c, ?_⟩
            simp [hm2, nfVal_single]
          · refine ⟨Finsupp.single (m + e 0) c +
                Finsupp.single (m - e 2) (c * (m 2 : L)), ?_⟩
            rw [nfVal_add, nfVal_single, nfVal_single, if_neg hm2, mul_add, map_mul, mul_assoc]
        · change ∃ f', nfVal L f' = algebraMap L (W2A L) c * monVal L m * x1 L
          rw [mul_assoc, monVal_mul_x1]
          by_cases hm3 : m 3 = 0
          · refine ⟨Finsupp.single (m + e 1) c, ?_⟩
            simp [hm3, nfVal_single]
          · refine ⟨Finsupp.single (m + e 1) c +
                Finsupp.single (m - e 3) (c * (m 3 : L)), ?_⟩
            rw [nfVal_add, nfVal_single, nfVal_single, if_neg hm3, mul_add, map_mul, mul_assoc]
      | inr i =>
        fin_cases i
        · change ∃ f', nfVal L f' = algebraMap L (W2A L) c * monVal L m * d0 L
          refine ⟨Finsupp.single (m + e 2) c, ?_⟩
          rw [nfVal_single, mul_assoc, monVal_mul_d0]
        · change ∃ f', nfVal L f' = algebraMap L (W2A L) c * monVal L m * d1 L
          refine ⟨Finsupp.single (m + e 3) c, ?_⟩
          rw [nfVal_single, mul_assoc, monVal_mul_d1]
  have hmul_free : ∀ (q : Operators L 2) (f : Mon →₀ L),
      ∃ f' : Mon →₀ L, nfVal L f' = nfVal L f * mkW L q := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 a =>
      intro f
      refine ⟨a • f, ?_⟩
      have h1 : mkW L (algebraMap L (Operators L 2) a) = algebraMap L (W2A L) a := rfl
      rw [h1, nfVal_smul, alg_comm]
    | grade1 g => intro f; exact hmul_gen f g
    | add p q hp hq =>
      intro f
      rcases hp f with ⟨f1, hf1⟩
      rcases hq f with ⟨f2, hf2⟩
      exact ⟨f1 + f2, by rw [nfVal_add, hf1, hf2, map_add, mul_add]⟩
    | mul p q hp hq =>
      intro f
      rcases hp f with ⟨f1, hf1⟩
      rcases hq f1 with ⟨f2, hf2⟩
      exact ⟨f2, by rw [hf2, hf1, map_mul, mul_assoc]⟩
  intro w
  rcases Quotient.exists_rep w with ⟨q, rfl⟩
  rcases hmul_free q (Finsupp.single (0 : Mon) (1 : L)) with ⟨f', hf'⟩
  refine ⟨f', ?_⟩
  have h1 : nfVal L (Finsupp.single (0 : Mon) (1 : L)) = 1 := by
    rw [nfVal_single, map_one, one_mul]
    simp [monVal]
  rw [hf', h1, one_mul]
  rfl

private def derivF (L : Type) [Field L] (i : Fin 4) (f : Mon →₀ L) : Mon →₀ L :=
  f.sum (fun m c => if m i = 0 then 0 else Finsupp.single (m - e i) ((m i : L) * c))

private lemma derivF_zero (i : Fin 4) : derivF L i 0 = 0 := by simp [derivF]

private lemma derivF_add (i : Fin 4) (f g : Mon →₀ L) :
    derivF L i (f + g) = derivF L i f + derivF L i g := by
  unfold derivF
  apply Finsupp.sum_add_index'
  · intro m; split_ifs <;> simp
  · intro m c1 c2
    split_ifs
    · simp
    · rw [mul_add, Finsupp.single_add]

private lemma derivF_single (i : Fin 4) (m : Mon) (c : L) :
    derivF L i (Finsupp.single m c) =
      if m i = 0 then 0 else Finsupp.single (m - e i) ((m i : L) * c) := by
  unfold derivF
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma x0_mul_monVal (m : Mon) : x0 L * monVal L m = monVal L (m + e 0) := by
  unfold monVal
  have h0 : (m + e 0) 0 = m 0 + 1 := by simp
  have h1 : (m + e 0) 1 = m 1 := by simp
  have h2 : (m + e 0) 2 = m 2 := by simp
  have h3 : (m + e 0) 3 = m 3 := by simp
  rw [h0, h1, h2, h3, pow_succ']
  simp only [mul_assoc]

private lemma x1_mul_monVal (m : Mon) : x1 L * monVal L m = monVal L (m + e 1) := by
  unfold monVal
  have h0 : (m + e 1) 0 = m 0 := by simp
  have h1 : (m + e 1) 1 = m 1 + 1 := by simp
  have h2 : (m + e 1) 2 = m 2 := by simp
  have h3 : (m + e 1) 3 = m 3 := by simp
  have hc : Commute (x1 L) (x0 L ^ m 0) := (Commute.symm (comm_x0_x1 (L := L))).pow_right (m 0)
  rw [h0, h1, h2, h3, ← mul_assoc (x1 L), ← mul_assoc (x1 L), ← mul_assoc (x1 L), hc.eq,
      mul_assoc (x0 L ^ m 0), ← pow_succ']

private lemma d0_mul_monVal (m : Mon) :
    d0 L * monVal L m =
      monVal L (m + e 2) +
      (if m 0 = 0 then 0 else algebraMap L (W2A L) (m 0 : L) * monVal L (m - e 0)) := by
  have h0 : (m + e 2) 0 = m 0 := by simp
  have h1 : (m + e 2) 1 = m 1 := by simp
  have h2 : (m + e 2) 2 = m 2 + 1 := by simp
  have h3 : (m + e 2) 3 = m 3 := by simp
  have hc_d0x1 : Commute (d0 L) (x1 L ^ m 1) := (comm_d0_x1 (L := L)).pow_right (m 1)
  have hd0x0 : d0 L * x0 L ^ m 0 = x0 L ^ m 0 * d0 L + (m 0 : W2A L) * x0 L ^ (m 0 - 1) :=
    comm_pow_gen (rel_d0_x0 (L := L)) (m 0)
  have hmain : d0 L * monVal L m =
      monVal L (m + e 2) +
      (m 0 : W2A L) * (x0 L ^ (m 0 - 1) * x1 L ^ m 1 * d0 L ^ m 2 * d1 L ^ m 3) := by
    unfold monVal
    rw [h0, h1, h2, h3, ← mul_assoc (d0 L), ← mul_assoc (d0 L), ← mul_assoc (d0 L), hd0x0,
        add_mul, add_mul, add_mul]
    congr 1
    · rw [mul_assoc (x0 L ^ m 0), hc_d0x1.eq, ← mul_assoc (x0 L ^ m 0),
          mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), ← pow_succ']
    · simp only [mul_assoc]
  rw [hmain]
  split_ifs with hm0
  · simp [hm0]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 0) 0 = m 0 - 1 := by simp
    have hs1 : (m - e 0) 1 = m 1 := by simp
    have hs2 : (m - e 0) 2 = m 2 := by simp
    have hs3 : (m - e 0) 3 = m 3 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma d1_mul_monVal (m : Mon) :
    d1 L * monVal L m =
      monVal L (m + e 3) +
      (if m 1 = 0 then 0 else algebraMap L (W2A L) (m 1 : L) * monVal L (m - e 1)) := by
  have h0 : (m + e 3) 0 = m 0 := by simp
  have h1 : (m + e 3) 1 = m 1 := by simp
  have h2 : (m + e 3) 2 = m 2 := by simp
  have h3 : (m + e 3) 3 = m 3 + 1 := by simp
  have hc_d1x0 : Commute (d1 L) (x0 L ^ m 0) := (comm_d1_x0 (L := L)).pow_right (m 0)
  have hc_d1d0 : Commute (d1 L) (d0 L ^ m 2) := (Commute.symm (comm_d0_d1 (L := L))).pow_right (m 2)
  have hd1x1 : d1 L * x1 L ^ m 1 = x1 L ^ m 1 * d1 L + (m 1 : W2A L) * x1 L ^ (m 1 - 1) :=
    comm_pow_gen (rel_d1_x1 (L := L)) (m 1)
  have hmain : d1 L * monVal L m =
      monVal L (m + e 3) +
      (m 1 : W2A L) * (x0 L ^ m 0 * x1 L ^ (m 1 - 1) * d0 L ^ m 2 * d1 L ^ m 3) := by
    unfold monVal
    rw [h0, h1, h2, h3, ← mul_assoc (d1 L), ← mul_assoc (d1 L), ← mul_assoc (d1 L), hc_d1x0.eq,
        mul_assoc (x0 L ^ m 0), hd1x1, mul_add, add_mul, add_mul]
    congr 1
    · rw [← mul_assoc (x0 L ^ m 0), mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), hc_d1d0.eq,
          ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
          ← pow_succ']
    · rw [← mul_assoc (x0 L ^ m 0), ← Nat.cast_comm (m 1) (x0 L ^ m 0)]
      simp only [mul_assoc]
  rw [hmain]
  split_ifs with hm1
  · simp [hm1]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 1) 0 = m 0 := by simp
    have hs1 : (m - e 1) 1 = m 1 - 1 := by simp
    have hs2 : (m - e 1) 2 = m 2 := by simp
    have hs3 : (m - e 1) 3 = m 3 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma nfVal_deriv0 (f : Mon →₀ L) :
    nfVal L (derivF L 0 f) = d0 L * nfVal L f - nfVal L f * d0 L := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (d0 L), ← alg_comm c (d0 L), mul_assoc,
        d0_mul_monVal, mul_assoc, monVal_mul_d0, mul_add]
    split_ifs with hm0
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 0 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_deriv1 (f : Mon →₀ L) :
    nfVal L (derivF L 1 f) = d1 L * nfVal L f - nfVal L f * d1 L := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (d1 L), ← alg_comm c (d1 L), mul_assoc,
        d1_mul_monVal, mul_assoc, monVal_mul_d1, mul_add]
    split_ifs with hm1
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 1 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_deriv2 (f : Mon →₀ L) :
    nfVal L (derivF L 2 f) = nfVal L f * x0 L - x0 L * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (x0 L), ← alg_comm c (x0 L),
        mul_assoc (algebraMap L (W2A L) c) (x0 L), x0_mul_monVal,
        mul_assoc (algebraMap L (W2A L) c), monVal_mul_x0, mul_add]
    split_ifs with hm2
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 2 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_deriv3 (f : Mon →₀ L) :
    nfVal L (derivF L 3 f) = nfVal L f * x1 L - x1 L * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (x1 L), ← alg_comm c (x1 L),
        mul_assoc (algebraMap L (W2A L) c) (x1 L), x1_mul_monVal,
        mul_assoc (algebraMap L (W2A L) c), monVal_mul_x1, mul_add]
    split_ifs with hm3
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 3 : L) c, map_mul, mul_assoc]
      abel

private def monDeg (m : Mon) : ℕ := m 0 + m 1 + m 2 + m 3
private def degF (f : Mon →₀ L) : ℕ := f.support.sup monDeg

private lemma derivF_apply (i : Fin 4) (f : Mon →₀ L) (m : Mon) :
    derivF L i f m = ((m i + 1 : ℕ) : L) * f (m + e i) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero]
  | add f g hf hg => simp only [derivF_add, Finsupp.add_apply, hf, hg, mul_add]
  | single m0 c =>
    rw [derivF_single]
    by_cases h0 : m0 i = 0
    · rw [if_pos h0, Finsupp.zero_apply]
      have hne : m + e i ≠ m0 := by
        intro heq
        have hval : (m + e i) i = m0 i := congrArg (fun x => x i) heq
        simp only [Finsupp.add_apply, e_self, h0] at hval
        omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · rw [if_neg h0]
      by_cases heq : m0 - e i = m
      · have hm0 : m0 = m + e i := by
          ext j
          have hj := congrArg (fun x => x j) heq
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_self] at hj ⊢
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_ne (Ne.symm hji),
              Nat.sub_zero, add_zero] at hj ⊢
            exact hj
        subst hm0
        rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        simp only [Finsupp.add_apply, e_self]
      · have hne : m + e i ≠ m0 := by
          intro h
          apply heq
          ext j
          have hj := congrArg (fun x => x j) h
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_self] at hj ⊢
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_ne (Ne.symm hji),
              Nat.sub_zero, add_zero] at hj ⊢
            exact hj.symm
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne, mul_zero]

private lemma degF_derivF_lt (i : Fin 4) (f : Mon →₀ L) (hd : 0 < degF f) :
    degF (derivF L i f) < degF f := by
  refine (Finset.sup_lt_iff hd).mpr (fun m hm => ?_)
  rw [Finsupp.mem_support_iff, derivF_apply] at hm
  have hne : f (m + e i) ≠ 0 := by
    intro h0; exact hm (by rw [h0, mul_zero])
  have hmem : m + e i ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hle : monDeg (m + e i) ≤ degF f := Finset.le_sup hmem
  have hstep : monDeg (m + e i) = monDeg m + 1 := by
    fin_cases i <;> simp [monDeg, e] <;> omega
  omega

private lemma ker_nfVal_eq_zero [CharZero L] {D : Type} [DivisionRing D] (Φ : W2A L →+* D) :
    ∀ n : ℕ, ∀ f : Mon →₀ L, degF f ≤ n → Φ (nfVal L f) = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hΦ
    by_contra hne
    have hzero : ∀ m ∈ f.support, m = 0 := by
      intro m hm
      have hle : monDeg m ≤ 0 := le_trans (Finset.le_sup hm) hdeg
      unfold monDeg at hle
      ext j
      fin_cases j <;> simp <;> omega
    have hf0 : f = Finsupp.single 0 (f 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hm).symm]
        by_contra hfm
        exact hm (hzero m (Finsupp.mem_support_iff.mpr hfm))
    have hc_ne : f 0 ≠ 0 := by
      intro hc0
      apply hne
      rw [hf0, hc0, Finsupp.single_zero]
    have hval : nfVal L f = algebraMap L (W2A L) (f 0) := by
      nth_rw 1 [hf0]
      rw [nfVal_single]
      have : monVal L 0 = 1 := by simp [monVal]
      rw [this, mul_one]
    have h1 : (1 : D) = 0 := by
      have h1w : algebraMap L (W2A L) (f 0 * (f 0)⁻¹) = 1 := by
        rw [mul_inv_cancel₀ hc_ne, map_one]
      calc
        (1 : D) = Φ 1 := (map_one Φ).symm
        _ = Φ (algebraMap L (W2A L) (f 0 * (f 0)⁻¹)) := by rw [h1w]
        _ = Φ (algebraMap L (W2A L) (f 0)) * Φ (algebraMap L (W2A L) (f 0)⁻¹) := by
          rw [map_mul, map_mul]
        _ = 0 * Φ (algebraMap L (W2A L) (f 0)⁻¹) := by rw [← hval, hΦ]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  | succ k ih =>
    intro f hdeg hΦ
    by_cases hd0 : degF f = 0
    · exact ih f (by omega) hΦ
    · have hpos : 0 < degF f := Nat.pos_of_ne_zero hd0
      have hderiv_zero : ∀ i : Fin 4, derivF L i f = 0 := by
        intro i
        have hlt : degF (derivF L i f) < degF f := degF_derivF_lt i f hpos
        apply ih (derivF L i f) (by omega)
        fin_cases i
        · change Φ (nfVal L (derivF L 0 f)) = 0
          rw [nfVal_deriv0, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
        · change Φ (nfVal L (derivF L 1 f)) = 0
          rw [nfVal_deriv1, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
        · change Φ (nfVal L (derivF L 2 f)) = 0
          rw [nfVal_deriv2, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
        · change Φ (nfVal L (derivF L 3 f)) = 0
          rw [nfVal_deriv3, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
      by_contra hne
      have hnonempty : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      rcases Finset.exists_mem_eq_sup f.support hnonempty monDeg with ⟨m0, hm0_mem, hm0_deg⟩
      have hm0_pos : 0 < monDeg m0 := by rw [← hm0_deg]; exact hpos
      have hex_i : ∃ i : Fin 4, 0 < m0 i := by
        unfold monDeg at hm0_pos
        by_contra hall
        push Not at hall
        have h0 : m0 0 = 0 := Nat.eq_zero_of_le_zero (hall 0)
        have h1 : m0 1 = 0 := Nat.eq_zero_of_le_zero (hall 1)
        have h2 : m0 2 = 0 := Nat.eq_zero_of_le_zero (hall 2)
        have h3 : m0 3 = 0 := Nat.eq_zero_of_le_zero (hall 3)
        omega
      rcases hex_i with ⟨i, hi⟩
      let m1 : Mon := m0 - e i
      have hm1_add : m1 + e i = m0 := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [m1, Finsupp.add_apply, Finsupp.tsub_apply, e_self]
          omega
        · simp only [m1, Finsupp.add_apply, Finsupp.tsub_apply, e_ne (Ne.symm hji),
            Nat.sub_zero, add_zero]
      have hval := congrArg (fun g : Mon →₀ L => g m1) (hderiv_zero i)
      rw [derivF_apply, Finsupp.zero_apply, hm1_add] at hval
      have hc_ne : ((m1 i + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hfm0_ne : f m0 ≠ 0 := Finsupp.mem_support_iff.mp hm0_mem
      exact mul_ne_zero hc_ne hfm0_ne hval

private lemma weyl2_injective [CharZero L] {D : Type} [DivisionRing D] (Φ : W2A L →+* D) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases nfVal_surjective (L := L) w with ⟨f, rfl⟩
  have hf0 : f = 0 := ker_nfVal_eq_zero Φ (degF f) f le_rfl hw
  rw [hf0, nfVal_zero]

end Weyl2Simple

section DiffRep2

variable (L : Type) [Field L]

private lemma pderiv_comm (i j : Fin 2) (f : MvPolynomial (Fin 2) L) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial s a =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
        MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : s - Finsupp.single j 1 - Finsupp.single i 1 =
          s - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext k
        simp only [Finsupp.tsub_apply]
        omega
      have h2 : (s - Finsupp.single j (1 : ℕ)) i = s i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Nat.sub_zero]
      have h3 : (s - Finsupp.single i (1 : ℕ)) j = s j := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]
      rw [h1, h2, h3]
      congr 1
      ring

private def diffRep2 : W2A L →ₐ[L] Module.End L (MvPolynomial (Fin 2) L) :=
  RingCon.liftₐ (ringConGen (WeylRel L 2))
    (FreeAlgebra.lift L (Sum.elim
      (fun i => LinearMap.mulLeft L (MvPolynomial.X i))
      (fun i => (MvPolynomial.pderiv i).toLinearMap))) <| by
    grw [RingCon.ringConGen_le]
    intro a b h
    cases h with
    | positions i j =>
      apply LinearMap.ext
      intro f
      simp [Module.End.mul_apply, LinearMap.mulLeft_apply, mul_left_comm]
    | derivatives i j =>
      apply LinearMap.ext
      intro f
      simpa [Module.End.mul_apply] using pderiv_comm L i j f
    | mixed i j =>
      apply LinearMap.ext
      intro f
      by_cases hij : i = j
      · subst hij
        simp [Module.End.mul_apply, LinearMap.mulLeft_apply, add_comm]
      · simp [Module.End.mul_apply, LinearMap.mulLeft_apply,
          MvPolynomial.pderiv_X_of_ne (Ne.symm hij), hij]

private lemma diffRep2_x0 (f : MvPolynomial (Fin 2) L) :
    diffRep2 L (x0 L) f = MvPolynomial.X 0 * f := by
  have h : diffRep2 L (RingCon.mkₐ L (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))) =
      LinearMap.mulLeft L (MvPolynomial.X 0) := by simp [diffRep2]
  exact congrArg (fun φ : Module.End L (MvPolynomial (Fin 2) L) => φ f) h

private lemma diffRep2_x1 (f : MvPolynomial (Fin 2) L) :
    diffRep2 L (x1 L) f = MvPolynomial.X 1 * f := by
  have h : diffRep2 L (RingCon.mkₐ L (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1))) =
      LinearMap.mulLeft L (MvPolynomial.X 1) := by simp [diffRep2]
  exact congrArg (fun φ : Module.End L (MvPolynomial (Fin 2) L) => φ f) h

private lemma diffRep2_d0 (f : MvPolynomial (Fin 2) L) :
    diffRep2 L (d0 L) f = MvPolynomial.pderiv 0 f := by
  have h : diffRep2 L (RingCon.mkₐ L (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0))) =
      (MvPolynomial.pderiv 0).toLinearMap := by simp [diffRep2]
  exact congrArg (fun φ : Module.End L (MvPolynomial (Fin 2) L) => φ f) h

private lemma diffRep2_d1 (f : MvPolynomial (Fin 2) L) :
    diffRep2 L (d1 L) f = MvPolynomial.pderiv 1 f := by
  have h : diffRep2 L (RingCon.mkₐ L (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))) =
      (MvPolynomial.pderiv 1).toLinearMap := by simp [diffRep2]
  exact congrArg (fun φ : Module.End L (MvPolynomial (Fin 2) L) => φ f) h

private lemma diffRep2_nW_one :
    diffRep2 L (x0 L * d0 L + x1 L * d1 L) 1 = 0 := by
  simp [map_add, map_mul, Module.End.mul_apply, diffRep2_x0, diffRep2_x1, diffRep2_d0, diffRep2_d1]

private lemma diffRep2_nW_X0 :
    diffRep2 L (x0 L * d0 L + x1 L * d1 L) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp [map_add, map_mul, Module.End.mul_apply, diffRep2_x0, diffRep2_x1, diffRep2_d0, diffRep2_d1,
    MvPolynomial.pderiv_X_of_ne hne]

private lemma diffRep2_aeval_nW_one (p : Polynomial L) :
    diffRep2 L (Polynomial.aeval (x0 L * d0 L + x1 L * d1 L) p) 1 = MvPolynomial.C (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, map_add]
  | monomial n a =>
    cases n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C, AlgHom.commutes,
        Polynomial.eval_C]
      change a • (1 : MvPolynomial (Fin 2) L) = MvPolynomial.C a
      rw [Algebra.smul_def, mul_one]
      rfl
    | succ k =>
      have hpow : Polynomial.monomial (k + 1) a = Polynomial.monomial k a * Polynomial.X := by
        rw [Polynomial.monomial_mul_X]
      rw [hpow, map_mul, map_mul, Module.End.mul_apply, Polynomial.aeval_X,
          diffRep2_nW_one, map_zero, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, map_zero]

private lemma diffRep2_aeval_nW_X0 (p : Polynomial L) :
    diffRep2 L (Polynomial.aeval (x0 L * d0 L + x1 L * d1 L) p) (MvPolynomial.X 0) =
      MvPolynomial.C (p.eval 1) * MvPolynomial.X 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, map_add, add_mul]
  | monomial n a =>
    induction n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C, AlgHom.commutes,
        Polynomial.eval_C]
      change a • (MvPolynomial.X 0 : MvPolynomial (Fin 2) L) =
        MvPolynomial.C a * MvPolynomial.X 0
      rw [Algebra.smul_def]
      rfl
    | succ k ih =>
      have hpow : Polynomial.monomial (k + 1) a = Polynomial.monomial k a * Polynomial.X := by
        rw [Polynomial.monomial_mul_X]
      rw [hpow, map_mul, map_mul, Module.End.mul_apply, Polynomial.aeval_X,
          diffRep2_nW_X0, Polynomial.eval_mul, Polynomial.eval_X, mul_one, ih]

end DiffRep2

section AlgHelpers

private lemma inv_shift_of_shift {R : Type} [DivisionRing R] {A B C : R}
    (h : A * B = C * A) (hB : B ≠ 0) (hC : C ≠ 0) :
    A * B⁻¹ = C⁻¹ * A := by
  apply mul_left_cancel₀ hC
  apply mul_right_cancel₀ hB
  calc
    C * (A * B⁻¹) * B = C * A * (B⁻¹ * B) := by simp only [mul_assoc]
    _ = C * A := by rw [inv_mul_cancel₀ hB, mul_one]
    _ = A * B := h.symm
    _ = C * (C⁻¹ * A) * B := by rw [← mul_assoc C C⁻¹, mul_inv_cancel₀ hC, one_mul]

private lemma inv_comm_of_comm {R : Type} [DivisionRing R] {A B : R}
    (h : A * B = B * A) (hB : B ≠ 0) :
    A * B⁻¹ = B⁻¹ * A :=
  inv_shift_of_shift h hB hB

private lemma nat_inv_comm {R : Type} [DivisionRing R] (n : ℕ) (hn : (n : R) ≠ 0) (A : R) :
    A * (n : R)⁻¹ = (n : R)⁻¹ * A :=
  inv_comm_of_comm (Nat.cast_comm n A).symm hn

private lemma central_comm {L R : Type} [Field L] [DivisionRing R] [Algebra L R]
    (l : L) (x : R) : algebraMap L R l * x = x * algebraMap L R l :=
  Algebra.commutes l x

end AlgHelpers


section ModularSteps

private lemma step1_NH_comm {W2 : Type} [DivisionRing W2]
    (X Y DX DY N E H M : W2)
    (hXY : X * Y = Y * X) (hDXDY : DX * DY = DY * DX)
    (hDXX : DX * X = X * DX + 1) (hDYY : DY * Y = Y * DY + 1)
    (hDXY : DX * Y = Y * DX) (hDYX : DY * X = X * DY)
    (hN : N = X * DX + Y * DY) (hE : E = X * DY)
    (hH : H = X * DX - Y * DY) (hM : M = N + 1) :
    N * X = X * (N + 1) ∧ N * Y = Y * (N + 1) ∧
    X * N = (N - 1) * X ∧ Y * N = (N - 1) * Y ∧
    DX * N = (N + 1) * DX ∧ DY * N = (N + 1) * DY ∧
    N * H = H * N ∧ M * H = H * M ∧
    H * X = X * (H + 1) ∧ H * DY = DY * (H + 1) ∧
    H * E = E * H + 2 * E ∧ E * X = X * E ∧
    E * DY = DY * E ∧ E * N = N * E ∧ E * M = M * E ∧
    DY * (X * DX) = (X * DX) * DY ∧ DY * (Y * DY) = (Y * DY + 1) * DY := by
  have hXDX_YDY : (X * DX) * (Y * DY) = (Y * DY) * (X * DX) := by
    calc
      (X * DX) * (Y * DY) = X * (DX * Y) * DY := by simp only [mul_assoc]
      _ = X * (Y * DX) * DY := by rw [hDXY]
      _ = (X * Y) * (DX * DY) := by simp only [mul_assoc]
      _ = (Y * X) * (DY * DX) := by rw [hXY, hDXDY]
      _ = Y * (X * DY) * DX := by simp only [mul_assoc]
      _ = Y * (DY * X) * DX := by rw [← hDYX]
      _ = (Y * DY) * (X * DX) := by simp only [mul_assoc]
  have hXDX_X : (X * DX) * X = X * (X * DX + 1) := by rw [mul_assoc, hDXX]
  have hYDY_X : (Y * DY) * X = X * (Y * DY) := by
    calc
      (Y * DY) * X = Y * (DY * X) := by simp only [mul_assoc]
      _ = Y * (X * DY) := by rw [hDYX]
      _ = (Y * X) * DY := by simp only [mul_assoc]
      _ = (X * Y) * DY := by rw [hXY]
      _ = X * (Y * DY) := by simp only [mul_assoc]
  have hXDX_Y : (X * DX) * Y = Y * (X * DX) := by
    calc
      (X * DX) * Y = X * (DX * Y) := by simp only [mul_assoc]
      _ = X * (Y * DX) := by rw [hDXY]
      _ = (X * Y) * DX := by simp only [mul_assoc]
      _ = (Y * X) * DX := by rw [hXY]
      _ = Y * (X * DX) := by simp only [mul_assoc]
  have hYDY_Y : (Y * DY) * Y = Y * (Y * DY + 1) := by rw [mul_assoc, hDYY]
  have hDX_XDX : DX * (X * DX) = (X * DX + 1) * DX := by rw [← mul_assoc, hDXX]
  have hDX_YDY : DX * (Y * DY) = (Y * DY) * DX := by
    calc
      DX * (Y * DY) = (DX * Y) * DY := by simp only [mul_assoc]
      _ = (Y * DX) * DY := by rw [hDXY]
      _ = Y * (DX * DY) := by simp only [mul_assoc]
      _ = Y * (DY * DX) := by rw [hDXDY]
      _ = (Y * DY) * DX := by simp only [mul_assoc]
  have hDY_XDX : DY * (X * DX) = (X * DX) * DY := by
    calc
      DY * (X * DX) = (DY * X) * DX := by simp only [mul_assoc]
      _ = (X * DY) * DX := by rw [hDYX]
      _ = X * (DY * DX) := by simp only [mul_assoc]
      _ = X * (DX * DY) := by rw [hDXDY]
      _ = (X * DX) * DY := by simp only [mul_assoc]
  have hDY_YDY : DY * (Y * DY) = (Y * DY + 1) * DY := by rw [← mul_assoc, hDYY]
  have hNX : N * X = X * (N + 1) := by
    rw [hN, add_mul, hXDX_X, hYDY_X]; noncomm_ring
  have hNY : N * Y = Y * (N + 1) := by
    rw [hN, add_mul, hXDX_Y, hYDY_Y]; noncomm_ring
  have hXN : X * N = (N - 1) * X := by
    have h1 : X * N + X = N * X := by rw [hNX, mul_add, mul_one]
    calc X * N = N * X - X := eq_sub_of_add_eq h1
      _ = (N - 1) * X := by noncomm_ring
  have hYN : Y * N = (N - 1) * Y := by
    have h1 : Y * N + Y = N * Y := by rw [hNY, mul_add, mul_one]
    calc Y * N = N * Y - Y := eq_sub_of_add_eq h1
      _ = (N - 1) * Y := by noncomm_ring
  have hDXN : DX * N = (N + 1) * DX := by
    rw [hN, mul_add, hDX_XDX, hDX_YDY]; noncomm_ring
  have hDYN : DY * N = (N + 1) * DY := by
    rw [hN, mul_add, hDY_XDX, hDY_YDY]; noncomm_ring
  have hNH : N * H = H * N := by
    rw [hN, hH, add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, hXDX_YDY]; abel
  have hMH : M * H = H * M := by
    rw [hM, add_mul, mul_add, one_mul, mul_one, hNH]
  have hHX : H * X = X * (H + 1) := by
    rw [hH, sub_mul, hXDX_X, hYDY_X]; noncomm_ring
  have hHDY : H * DY = DY * (H + 1) := by
    have h1 : DY * H = (H - 1) * DY := by
      rw [hH, mul_sub, hDY_XDX, hDY_YDY]; noncomm_ring
    calc H * DY = DY * H + DY := by rw [h1]; noncomm_ring
      _ = DY * (H + 1) := by noncomm_ring
  have hHE : H * E = E * H + 2 * E := by
    rw [hE]
    calc
      H * (X * DY) = (H * X) * DY := by simp only [mul_assoc]
      _ = X * (H + 1) * DY := by rw [hHX]
      _ = X * (H * DY) + X * DY := by noncomm_ring
      _ = X * (DY * (H + 1)) + X * DY := by rw [hHDY]
      _ = (X * DY) * H + 2 * (X * DY) := by noncomm_ring
  have hEX : E * X = X * E := by rw [hE, mul_assoc, hDYX, ← mul_assoc]
  have hEDY : E * DY = DY * E := by rw [hE, ← mul_assoc, hDYX]
  have hEN : E * N = N * E := by
    rw [hE]
    calc
      (X * DY) * N = X * (DY * N) := by simp only [mul_assoc]
      _ = X * ((N + 1) * DY) := by rw [hDYN]
      _ = (X * (N + 1)) * DY := by simp only [mul_assoc]
      _ = (N * X) * DY := by rw [← hNX]
      _ = N * (X * DY) := by simp only [mul_assoc]
  have hEM : E * M = M * E := by
    rw [hM, mul_add, add_mul, mul_one, one_mul, hEN]
  exact ⟨hNX, hNY, hXN, hYN, hDXN, hDYN, hNH, hMH, hHX, hHDY, hHE, hEX, hEDY, hEN, hEM,
    hDY_XDX, hDY_YDY⟩

private lemma step2_ab_comm {W2 : Type} [DivisionRing W2] [CharZero W2]
    (X Y DX DY c z N a b a1 E H M : W2)
    (hc_comm : ∀ w : W2, w * c = c * w)
    (hz_comm : ∀ w : W2, w * z = z * w)
    (hN_ne : N ≠ 0) (hN1_ne : N + 1 ≠ 0) (hN2_ne : N + 2 ≠ 0) (hN3_ne : N + 3 ≠ 0)
    (ha : a = 4⁻¹ * N * (N + 3) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
    (hb : b = 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * c + 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹)
    (ha1 : a1 = 4⁻¹ * (N + 1) * (N + 4) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 2)⁻¹ * (N + 3)⁻¹)
    (hM : M = N + 1)
    (_hNX : N * X = X * (N + 1)) (_hNY : N * Y = Y * (N + 1))
    (hXN : X * N = (N - 1) * X) (hYN : Y * N = (N - 1) * Y)
    (hDXN : DX * N = (N + 1) * DX) (hDYN : DY * N = (N + 1) * DY)
    (hEN : E * N = N * E) (hNH : N * H = H * N) :
    X * a = b * X ∧ Y * a = b * Y ∧ DX * b = a * DX ∧ DY * b = a * DY ∧
    DX * a = a1 * DX ∧ DY * a = a1 * DY ∧
    E * a = a * E ∧ H * a = a * H ∧ M * a = a * M := by
  have h2_ne : (2 : W2) ≠ 0 := two_ne_zero
  have h4_ne : (4 : W2) ≠ 0 := by norm_num
  have hzc_comm : ∀ w : W2, w * (z - c) = (z - c) * w := fun w => by
    rw [mul_sub, sub_mul, hz_comm, hc_comm]
  have h2i_comm : ∀ w : W2, w * (2 : W2)⁻¹ = (2 : W2)⁻¹ * w := fun w => nat_inv_comm 2 h2_ne w
  have h4i_comm : ∀ w : W2, w * (4 : W2)⁻¹ = (4 : W2)⁻¹ * w := fun w => nat_inv_comm 4 h4_ne w
  have hshift_down : ∀ Z : W2, Z * N = (N - 1) * Z → Z * a = b * Z := by
    intro Z hZN
    have hZN1 : Z * (N + 1) = N * Z := by
      calc Z * (N + 1) = Z * N + Z := by noncomm_ring
        _ = (N - 1) * Z + Z := by rw [hZN]
        _ = N * Z := by noncomm_ring
    have hZN2 : Z * (N + 2) = (N + 1) * Z := by
      calc Z * (N + 2) = Z * N + 2 * Z := by noncomm_ring
        _ = (N - 1) * Z + 2 * Z := by rw [hZN]
        _ = (N + 1) * Z := by noncomm_ring
    have hZN3 : Z * (N + 3) = (N + 2) * Z := by
      calc Z * (N + 3) = Z * N + 3 * Z := by noncomm_ring
        _ = (N - 1) * Z + 3 * Z := by rw [hZN]
        _ = (N + 2) * Z := by noncomm_ring
    have hi1 : Z * (N + 1)⁻¹ = N⁻¹ * Z := inv_shift_of_shift hZN1 hN1_ne hN_ne
    have hi2 : Z * (N + 2)⁻¹ = (N + 1)⁻¹ * Z := inv_shift_of_shift hZN2 hN2_ne hN1_ne
    rw [ha, hb, mul_add, mul_sub, add_mul, sub_mul]
    congr 1
    · congr 1
      · calc
          Z * (4⁻¹ * N * (N + 3)) = (Z * 4⁻¹) * N * (N + 3) := by simp only [mul_assoc]
          _ = 4⁻¹ * (Z * N) * (N + 3) := by rw [h4i_comm]; simp only [mul_assoc]
          _ = 4⁻¹ * (N - 1) * (Z * (N + 3)) := by rw [hZN]; simp only [mul_assoc]
          _ = 4⁻¹ * (N - 1) * (N + 2) * Z := by rw [hZN3]; simp only [mul_assoc]
      · calc
          Z * (2⁻¹ * c) = (Z * 2⁻¹) * c := by simp only [mul_assoc]
          _ = 2⁻¹ * (Z * c) := by rw [h2i_comm]; simp only [mul_assoc]
          _ = 2⁻¹ * c * Z := by rw [hc_comm]; simp only [mul_assoc]
    · calc
        Z * (4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
            = (Z * 4⁻¹) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ := by simp only [mul_assoc]
        _ = 4⁻¹ * (Z * (z - c)) * (N + 1)⁻¹ * (N + 2)⁻¹ := by rw [h4i_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (Z * (N + 1)⁻¹) * (N + 2)⁻¹ := by rw [hzc_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * N⁻¹ * (Z * (N + 2)⁻¹) := by rw [hi1]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹ * Z := by rw [hi2]; simp only [mul_assoc]
  have hshift_up_b : ∀ Z : W2, Z * N = (N + 1) * Z → Z * b = a * Z := by
    intro Z hZN
    have hZNm1 : Z * (N - 1) = N * Z := by
      calc Z * (N - 1) = Z * N - Z := by noncomm_ring
        _ = (N + 1) * Z - Z := by rw [hZN]
        _ = N * Z := by noncomm_ring
    have hZN1 : Z * (N + 1) = (N + 2) * Z := by
      calc Z * (N + 1) = Z * N + Z := by noncomm_ring
        _ = (N + 1) * Z + Z := by rw [hZN]
        _ = (N + 2) * Z := by noncomm_ring
    have hZN2 : Z * (N + 2) = (N + 3) * Z := by
      calc Z * (N + 2) = Z * N + 2 * Z := by noncomm_ring
        _ = (N + 1) * Z + 2 * Z := by rw [hZN]
        _ = (N + 3) * Z := by noncomm_ring
    have hi0 : Z * N⁻¹ = (N + 1)⁻¹ * Z := inv_shift_of_shift hZN hN_ne hN1_ne
    have hi1 : Z * (N + 1)⁻¹ = (N + 2)⁻¹ * Z := inv_shift_of_shift hZN1 hN1_ne hN2_ne
    rw [ha, hb, mul_add, mul_sub, add_mul, sub_mul]
    congr 1
    · congr 1
      · calc
          Z * (4⁻¹ * (N - 1) * (N + 2)) = (Z * 4⁻¹) * (N - 1) * (N + 2) := by simp only [mul_assoc]
          _ = 4⁻¹ * (Z * (N - 1)) * (N + 2) := by rw [h4i_comm]; simp only [mul_assoc]
          _ = 4⁻¹ * N * (Z * (N + 2)) := by rw [hZNm1]; simp only [mul_assoc]
          _ = 4⁻¹ * N * (N + 3) * Z := by rw [hZN2]; simp only [mul_assoc]
      · calc
          Z * (2⁻¹ * c) = (Z * 2⁻¹) * c := by simp only [mul_assoc]
          _ = 2⁻¹ * (Z * c) := by rw [h2i_comm]; simp only [mul_assoc]
          _ = 2⁻¹ * c * Z := by rw [hc_comm]; simp only [mul_assoc]
    · calc
        Z * (4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹)
            = (Z * 4⁻¹) * (z - c) * N⁻¹ * (N + 1)⁻¹ := by simp only [mul_assoc]
        _ = 4⁻¹ * (Z * (z - c)) * N⁻¹ * (N + 1)⁻¹ := by rw [h4i_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (Z * N⁻¹) * (N + 1)⁻¹ := by rw [hzc_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (N + 1)⁻¹ * (Z * (N + 1)⁻¹) := by rw [hi0]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ * Z := by rw [hi1]; simp only [mul_assoc]
  have hshift_up_a : ∀ Z : W2, Z * N = (N + 1) * Z → Z * a = a1 * Z := by
    intro Z hZN
    have hZN1 : Z * (N + 1) = (N + 2) * Z := by
      calc Z * (N + 1) = Z * N + Z := by noncomm_ring
        _ = (N + 1) * Z + Z := by rw [hZN]
        _ = (N + 2) * Z := by noncomm_ring
    have hZN2 : Z * (N + 2) = (N + 3) * Z := by
      calc Z * (N + 2) = Z * N + 2 * Z := by noncomm_ring
        _ = (N + 1) * Z + 2 * Z := by rw [hZN]
        _ = (N + 3) * Z := by noncomm_ring
    have hZN3 : Z * (N + 3) = (N + 4) * Z := by
      calc Z * (N + 3) = Z * N + 3 * Z := by noncomm_ring
        _ = (N + 1) * Z + 3 * Z := by rw [hZN]
        _ = (N + 4) * Z := by noncomm_ring
    have hi1 : Z * (N + 1)⁻¹ = (N + 2)⁻¹ * Z := inv_shift_of_shift hZN1 hN1_ne hN2_ne
    have hi2 : Z * (N + 2)⁻¹ = (N + 3)⁻¹ * Z := inv_shift_of_shift hZN2 hN2_ne hN3_ne
    rw [ha, ha1, mul_add, mul_sub, add_mul, sub_mul]
    congr 1
    · congr 1
      · calc
          Z * (4⁻¹ * N * (N + 3)) = (Z * 4⁻¹) * N * (N + 3) := by simp only [mul_assoc]
          _ = 4⁻¹ * (Z * N) * (N + 3) := by rw [h4i_comm]; simp only [mul_assoc]
          _ = 4⁻¹ * (N + 1) * (Z * (N + 3)) := by rw [hZN]; simp only [mul_assoc]
          _ = 4⁻¹ * (N + 1) * (N + 4) * Z := by rw [hZN3]; simp only [mul_assoc]
      · calc
          Z * (2⁻¹ * c) = (Z * 2⁻¹) * c := by simp only [mul_assoc]
          _ = 2⁻¹ * (Z * c) := by rw [h2i_comm]; simp only [mul_assoc]
          _ = 2⁻¹ * c * Z := by rw [hc_comm]; simp only [mul_assoc]
    · calc
        Z * (4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
            = (Z * 4⁻¹) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ := by simp only [mul_assoc]
        _ = 4⁻¹ * (Z * (z - c)) * (N + 1)⁻¹ * (N + 2)⁻¹ := by rw [h4i_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (Z * (N + 1)⁻¹) * (N + 2)⁻¹ := by rw [hzc_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (N + 2)⁻¹ * (Z * (N + 2)⁻¹) := by rw [hi1]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (N + 2)⁻¹ * (N + 3)⁻¹ * Z := by rw [hi2]; simp only [mul_assoc]
  have hcomm_a : ∀ w : W2, w * N = N * w → w * a = a * w := by
    intro w hwN
    have hwN1 : w * (N + 1) = (N + 1) * w := by rw [mul_add, add_mul, hwN, mul_one, one_mul]
    have hwN2 : w * (N + 2) = (N + 2) * w := by
      have h2w : w * (2 : W2) = 2 * w := by noncomm_ring
      rw [mul_add, add_mul, hwN, h2w]
    have hwN3 : w * (N + 3) = (N + 3) * w := by
      have h3w : w * (3 : W2) = 3 * w := by noncomm_ring
      rw [mul_add, add_mul, hwN, h3w]
    have hwi1 : w * (N + 1)⁻¹ = (N + 1)⁻¹ * w := inv_comm_of_comm hwN1 hN1_ne
    have hwi2 : w * (N + 2)⁻¹ = (N + 2)⁻¹ * w := inv_comm_of_comm hwN2 hN2_ne
    rw [ha, mul_add, mul_sub, add_mul, sub_mul]
    congr 1
    · congr 1
      · calc
          w * (4⁻¹ * N * (N + 3)) = (w * 4⁻¹) * N * (N + 3) := by simp only [mul_assoc]
          _ = 4⁻¹ * (w * N) * (N + 3) := by rw [h4i_comm]; simp only [mul_assoc]
          _ = 4⁻¹ * N * (w * (N + 3)) := by rw [hwN]; simp only [mul_assoc]
          _ = 4⁻¹ * N * (N + 3) * w := by rw [hwN3]; simp only [mul_assoc]
      · calc
          w * (2⁻¹ * c) = (w * 2⁻¹) * c := by simp only [mul_assoc]
          _ = 2⁻¹ * (w * c) := by rw [h2i_comm]; simp only [mul_assoc]
          _ = 2⁻¹ * c * w := by rw [hc_comm]; simp only [mul_assoc]
    · calc
        w * (4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
            = (w * 4⁻¹) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ := by simp only [mul_assoc]
        _ = 4⁻¹ * (w * (z - c)) * (N + 1)⁻¹ * (N + 2)⁻¹ := by rw [h4i_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (w * (N + 1)⁻¹) * (N + 2)⁻¹ := by rw [hzc_comm]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (N + 1)⁻¹ * (w * (N + 2)⁻¹) := by rw [hwi1]; simp only [mul_assoc]
        _ = 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ * w := by rw [hwi2]; simp only [mul_assoc]
  exact ⟨hshift_down X hXN, hshift_down Y hYN, hshift_up_b DX hDXN, hshift_up_b DY hDYN,
    hshift_up_a DX hDXN, hshift_up_a DY hDYN,
    hcomm_a E hEN, hcomm_a H hNH.symm, hcomm_a M (by rw [hM]; noncomm_ring)⟩

private lemma step3_poly_ne_and_ab_ids {L W2 : Type} [Field L] [CharZero L]
    [DivisionRing W2] [Algebra L W2]
    (g2 : WeylAlgebra L 2 →ₐ[L] W2) (hg2 : IsFractionEmbedding g2.toRingHom)
    (cL zL : L) (hzc_ne : zL - cL ≠ 0) (hz5c_ne : zL - 5 * cL ≠ 0)
    (X DY c z N a b U o M : W2)
    (hX : X = g2 (x0 L)) (hDY : DY = g2 (d1 L))
    (hc : c = algebraMap L W2 cL) (hz : z = algebraMap L W2 zL)
    (hN_g2 : N = g2 (x0 L * d0 L + x1 L * d1 L))
    (hN_ne : N ≠ 0) (hN1_ne : N + 1 ≠ 0) (hN2_ne : N + 2 ≠ 0)
    (ha : a = 4⁻¹ * N * (N + 3) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
    (hb : b = 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * c + 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹)
    (hU : U = X + a * DY) (ho : o = N * (N + 2)) (hM : M = N + 1) :
    a ≠ 0 ∧ b ≠ 0 ∧ U ≠ 0 ∧
    (a - b) * M + (a + b) = o - c ∧
    2 * (a + b) * (M * M) + 2 * (a - b) * M = z + o * o - 2 * c * o + o - 3 * c := by
  have : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
  have h2_ne : (2 : W2) ≠ 0 := two_ne_zero
  have h4_ne : (4 : W2) ≠ 0 := by norm_num
  have hc_comm : ∀ w : W2, w * c = c * w := fun w => by rw [hc]; exact (Algebra.commutes cL w).symm
  have hz_comm : ∀ w : W2, w * z = z * w := fun w => by rw [hz]; exact (Algebra.commutes zL w).symm
  have hzc_comm : ∀ w : W2, w * (z - c) = (z - c) * w := fun w => by
    rw [mul_sub, sub_mul, hz_comm, hc_comm]
  have h2i_comm : ∀ w : W2, w * (2 : W2)⁻¹ = (2 : W2)⁻¹ * w := fun w => nat_inv_comm 2 h2_ne w
  have h4i_comm : ∀ w : W2, w * (4 : W2)⁻¹ = (4 : W2)⁻¹ * w := fun w => nat_inv_comm 4 h4_ne w
  have h42i : (4 : W2) * (2 : W2)⁻¹ = 2 := by
    apply mul_right_cancel₀ h2_ne
    rw [mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]; norm_num
  let nW : WeylAlgebra L 2 := x0 L * d0 L + x1 L * d1 L
  have hg2_aeval : ∀ p : Polynomial L, g2 (Polynomial.aeval nW p) = Polynomial.aeval N p := by
    intro p; rw [hN_g2, Polynomial.aeval_algHom_apply]
  have hne_of_diff : ∀ (u : WeylAlgebra L 2) (f : MvPolynomial (Fin 2) L),
      diffRep2 L u f ≠ 0 → g2 u ≠ 0 := by
    intro u f hfu hgu
    apply hfu
    have hu0 : u = 0 := hg2.1 (by change g2 u = g2 0; rw [hgu, map_zero])
    rw [hu0, map_zero]; rfl
  have hpoly_ne_zero_of_eval0 : ∀ p : Polynomial L, p.eval 0 ≠ 0 → Polynomial.aeval N p ≠ 0 := by
    intro p hp0
    rw [← hg2_aeval p]
    apply hne_of_diff _ 1
    rw [diffRep2_aeval_nW_one]
    intro hC
    exact hp0 (MvPolynomial.C_injective (Fin 2) L (by rw [hC, map_zero]))
  let Pa_poly : Polynomial L :=
    Polynomial.X * (Polynomial.X + 3) * (Polynomial.X + 1) * (Polynomial.X + 2) -
    2 * Polynomial.C cL * (Polynomial.X + 1) * (Polynomial.X + 2) +
    Polynomial.C (zL - cL)
  let Pb_poly : Polynomial L :=
    (Polynomial.X - 1) * (Polynomial.X + 2) * Polynomial.X * (Polynomial.X + 1) -
    2 * Polynomial.C cL * Polynomial.X * (Polynomial.X + 1) +
    Polynomial.C (zL - cL)
  have hN1_N2 : (N + 1) * (N + 2) = (N + 2) * (N + 1) := by
    rw [show (2 : W2) = 1 + 1 by norm_num]; noncomm_ring
  have hN_N1 : N * (N + 1) = (N + 1) * N := by noncomm_ring
  have hPa_eq : 4 * (N + 1) * (N + 2) * a = Polynomial.aeval N Pa_poly := by
    have h4N12 : 4 * (N + 1) * (N + 2) * (4⁻¹ : W2) = (N + 1) * (N + 2) := by
      have h1 : (N + 1) * (N + 2) * (4⁻¹ : W2) = 4⁻¹ * ((N + 1) * (N + 2)) := h4i_comm _
      rw [mul_assoc (4 : W2), mul_assoc (4 : W2), h1, ← mul_assoc (4 : W2),
          mul_inv_cancel₀ h4_ne, one_mul]
    have h42N12 : 4 * (N + 1) * (N + 2) * ((2⁻¹ : W2) * c) = 2 * c * (N + 1) * (N + 2) := by
      have h1 : (N + 1) * (N + 2) * (2⁻¹ : W2) = 2⁻¹ * ((N + 1) * (N + 2)) := h2i_comm _
      calc
        4 * (N + 1) * (N + 2) * (2⁻¹ * c)
            = (4 * ((N + 1) * (N + 2) * 2⁻¹)) * c := by simp only [mul_assoc]
        _ = (4 * 2⁻¹) * ((N + 1) * (N + 2) * c) := by rw [h1]; simp only [mul_assoc]
        _ = 2 * (c * ((N + 1) * (N + 2))) := by rw [h42i, hc_comm]
        _ = 2 * c * (N + 1) * (N + 2) := by simp only [mul_assoc]
    have hinv_cancel : (N + 1) * (N + 2) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ = z - c := by
      calc
        (N + 1) * (N + 2) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹
            = (z - c) * ((N + 1) * (N + 2)) * (N + 1)⁻¹ * (N + 2)⁻¹ := by
              rw [hzc_comm ((N + 1) * (N + 2))]
        _ = (z - c) * (N + 2) * ((N + 1) * (N + 1)⁻¹) * (N + 2)⁻¹ := by
              rw [hN1_N2]; simp only [mul_assoc]
        _ = (z - c) * ((N + 2) * (N + 2)⁻¹) := by rw [mul_inv_cancel₀ hN1_ne, mul_one, mul_assoc]
        _ = z - c := by rw [mul_inv_cancel₀ hN2_ne, mul_one]
    have ht1 : 4 * (N + 1) * (N + 2) * (4⁻¹ * N * (N + 3)) = N * (N + 3) * (N + 1) * (N + 2) := by
      calc
        4 * (N + 1) * (N + 2) * (4⁻¹ * N * (N + 3))
            = (4 * (N + 1) * (N + 2) * 4⁻¹) * N * (N + 3) := by simp only [mul_assoc]
        _ = (N + 1) * (N + 2) * N * (N + 3) := by rw [h4N12]
        _ = N * (N + 3) * (N + 1) * (N + 2) := by noncomm_ring
    have ht3 : 4 * (N + 1) * (N + 2) * (4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹) = z - c := by
      calc
        4 * (N + 1) * (N + 2) * (4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
            = (4 * (N + 1) * (N + 2) * 4⁻¹) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ := by
              simp only [mul_assoc]
        _ = (N + 1) * (N + 2) * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ := by rw [h4N12]
        _ = z - c := hinv_cancel
    rw [ha, mul_add, mul_sub, ht1, h42N12, ht3]
    dsimp only [Pa_poly]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, hc, hz]
  have hPb_eq : 4 * N * (N + 1) * b = Polynomial.aeval N Pb_poly := by
    have h4N01 : 4 * N * (N + 1) * (4⁻¹ : W2) = N * (N + 1) := by
      have h1 : N * (N + 1) * (4⁻¹ : W2) = 4⁻¹ * (N * (N + 1)) := h4i_comm _
      rw [mul_assoc (4 : W2), mul_assoc (4 : W2), h1, ← mul_assoc (4 : W2),
          mul_inv_cancel₀ h4_ne, one_mul]
    have h42N01 : 4 * N * (N + 1) * ((2⁻¹ : W2) * c) = 2 * c * N * (N + 1) := by
      have h1 : N * (N + 1) * (2⁻¹ : W2) = 2⁻¹ * (N * (N + 1)) := h2i_comm _
      calc
        4 * N * (N + 1) * (2⁻¹ * c)
            = (4 * (N * (N + 1) * 2⁻¹)) * c := by simp only [mul_assoc]
        _ = (4 * 2⁻¹) * (N * (N + 1) * c) := by rw [h1]; simp only [mul_assoc]
        _ = 2 * (c * (N * (N + 1))) := by rw [h42i, hc_comm]
        _ = 2 * c * N * (N + 1) := by simp only [mul_assoc]
    have hinv_cancel : N * (N + 1) * (z - c) * N⁻¹ * (N + 1)⁻¹ = z - c := by
      calc
        N * (N + 1) * (z - c) * N⁻¹ * (N + 1)⁻¹
            = (z - c) * (N * (N + 1)) * N⁻¹ * (N + 1)⁻¹ := by rw [hzc_comm (N * (N + 1))]
        _ = (z - c) * (N + 1) * (N * N⁻¹) * (N + 1)⁻¹ := by rw [hN_N1]; simp only [mul_assoc]
        _ = (z - c) * ((N + 1) * (N + 1)⁻¹) := by rw [mul_inv_cancel₀ hN_ne, mul_one, mul_assoc]
        _ = z - c := by rw [mul_inv_cancel₀ hN1_ne, mul_one]
    have ht1 : 4 * N * (N + 1) * (4⁻¹ * (N - 1) * (N + 2)) = (N - 1) * (N + 2) * N * (N + 1) := by
      calc
        4 * N * (N + 1) * (4⁻¹ * (N - 1) * (N + 2))
            = (4 * N * (N + 1) * 4⁻¹) * (N - 1) * (N + 2) := by simp only [mul_assoc]
        _ = N * (N + 1) * (N - 1) * (N + 2) := by rw [h4N01]
        _ = (N - 1) * (N + 2) * N * (N + 1) := by noncomm_ring
    have ht3 : 4 * N * (N + 1) * (4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹) = z - c := by
      calc
        4 * N * (N + 1) * (4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹)
            = (4 * N * (N + 1) * 4⁻¹) * (z - c) * N⁻¹ * (N + 1)⁻¹ := by simp only [mul_assoc]
        _ = N * (N + 1) * (z - c) * N⁻¹ * (N + 1)⁻¹ := by rw [h4N01]
        _ = z - c := hinv_cancel
    rw [hb, mul_add, mul_sub, ht1, h42N01, ht3]
    dsimp only [Pb_poly]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, hc, hz]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h0 : Polynomial.aeval N Pa_poly = 0 := by rw [← hPa_eq, ha0, mul_zero]
    apply hpoly_ne_zero_of_eval0 Pa_poly _ h0
    have hev : Pa_poly.eval 0 = zL - 5 * cL := by
      dsimp only [Pa_poly]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]
      ring
    rw [hev]; exact hz5c_ne
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : Polynomial.aeval N Pb_poly = 0 := by rw [← hPb_eq, hb0, mul_zero]
    apply hpoly_ne_zero_of_eval0 Pb_poly _ h0
    have hev : Pb_poly.eval 0 = zL - cL := by
      dsimp only [Pb_poly]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]
      ring
    rw [hev]; exact hzc_ne
  have hU_ne : U ≠ 0 := by
    intro hU0
    let pU : Polynomial L := 4 * (Polynomial.X + 1) * (Polynomial.X + 2)
    let uW : WeylAlgebra L 2 := Polynomial.aeval nW pU * x0 L + Polynomial.aeval nW Pa_poly * d1 L
    have huW_eq : g2 uW = 4 * (N + 1) * (N + 2) * U := by
      dsimp only [uW]
      rw [map_add g2, map_mul g2, map_mul g2, hg2_aeval, hg2_aeval, ← hX, ← hDY,
          hU, mul_add, ← mul_assoc (4 * (N + 1) * (N + 2)), hPa_eq]
      congr 1
      dsimp only [pU]
      simp only [map_mul, map_add, map_ofNat, map_one, Polynomial.aeval_X]
    have h0 : g2 uW = 0 := by rw [huW_eq, hU0, mul_zero]
    apply hne_of_diff uW 1 _ h0
    dsimp only [uW]
    rw [map_add (diffRep2 L), map_mul (diffRep2 L), map_mul (diffRep2 L),
        LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
        diffRep2_x0, mul_one, diffRep2_d1, MvPolynomial.pderiv_one, map_zero, add_zero,
        diffRep2_aeval_nW_X0]
    have hev : pU.eval 1 = (24 : L) := by
      dsimp only [pU]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      norm_num
    rw [hev]
    have h24_ne : (MvPolynomial.C (24 : L) : MvPolynomial (Fin 2) L) ≠ 0 := by
      intro hC
      have h24L : (24 : L) = 0 := MvPolynomial.C_injective (Fin 2) L (by rw [hC, map_zero])
      norm_num at h24L
    exact mul_ne_zero h24_ne (MvPolynomial.X_ne_zero 0)
  let Dden : W2 := 4 * N * (N + 1) * (N + 2)
  have hDden_ne : Dden ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h4_ne hN_ne) hN1_ne) hN2_ne
  have hDden_a : Dden * a = Polynomial.aeval N (Polynomial.X * Pa_poly) := by
    have h1 : Dden = N * (4 * (N + 1) * (N + 2)) := by dsimp only [Dden]; noncomm_ring
    rw [h1, mul_assoc, hPa_eq, map_mul, Polynomial.aeval_X]
  have hDden_b : Dden * b = Polynomial.aeval N ((Polynomial.X + 2) * Pb_poly) := by
    have h1 : Dden = (N + 2) * (4 * N * (N + 1)) := by dsimp only [Dden]; noncomm_ring
    have h2 : Polynomial.aeval N (Polynomial.X + 2 : Polynomial L) = N + 2 := by
      simp only [map_add, Polynomial.aeval_X, map_ofNat]
    rw [h1, mul_assoc, hPb_eq, map_mul (Polynomial.aeval N), h2]
  let Dden_poly : Polynomial L := 4 * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2)
  have hDden_poly : Dden = Polynomial.aeval N Dden_poly := by
    dsimp only [Dden, Dden_poly]
    simp only [map_mul, map_add, map_ofNat, map_one, Polynomial.aeval_X]
  have hab_lin : (a - b) * M + (a + b) = o - c := by
    apply mul_left_cancel₀ hDden_ne
    have hL_eq : Dden * ((a - b) * M + (a + b)) =
        Polynomial.aeval N ((Polynomial.X * Pa_poly - (Polynomial.X + 2) * Pb_poly) *
          (Polynomial.X + 1) + (Polynomial.X * Pa_poly + (Polynomial.X + 2) * Pb_poly)) := by
      rw [mul_add, ← mul_assoc, mul_sub, mul_add, hDden_a, hDden_b, hM]
      simp only [map_add, map_sub, map_mul, map_one, Polynomial.aeval_X]
    have hR_eq : Dden * (o - c) =
        Polynomial.aeval N (Dden_poly * (Polynomial.X * (Polynomial.X + 2) - Polynomial.C cL)) := by
      rw [hDden_poly, ho]
      simp only [map_mul, map_sub, map_add, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C, hc]
    rw [hL_eq, hR_eq]
    congr 1
    dsimp only [Pa_poly, Pb_poly, Dden_poly]
    rw [map_sub]
    ring
  have hab_quad : 2 * (a + b) * (M * M) + 2 * (a - b) * M =
      z + o * o - 2 * c * o + o - 3 * c := by
    apply mul_left_cancel₀ hDden_ne
    have h2D : Dden * (2 : W2) = 2 * Dden := by noncomm_ring
    have hL_eq : Dden * (2 * (a + b) * (M * M) + 2 * (a - b) * M) =
        Polynomial.aeval N (2 * (Polynomial.X * Pa_poly + (Polynomial.X + 2) * Pb_poly) *
          ((Polynomial.X + 1) * (Polynomial.X + 1)) +
          2 * (Polynomial.X * Pa_poly - (Polynomial.X + 2) * Pb_poly) * (Polynomial.X + 1)) := by
      have h1 : Dden * (2 * (a + b) * (M * M) + 2 * (a - b) * M) =
          2 * (Dden * a + Dden * b) * (M * M) + 2 * (Dden * a - Dden * b) * M := by
        have h2a : Dden * (2 * (a + b)) = 2 * (Dden * a + Dden * b) := by
          rw [← mul_assoc, h2D, mul_assoc, mul_add]
        have h2b : Dden * (2 * (a - b)) = 2 * (Dden * a - Dden * b) := by
          rw [← mul_assoc, h2D, mul_assoc, mul_sub]
        rw [mul_add, ← mul_assoc Dden (2 * (a + b)), h2a, ← mul_assoc Dden (2 * (a - b)), h2b]
      rw [h1, hDden_a, hDden_b, hM]
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
    let o_poly : Polynomial L := Polynomial.X * (Polynomial.X + 2)
    have hR_eq : Dden * (z + o * o - 2 * c * o + o - 3 * c) =
        Polynomial.aeval N (Dden_poly * (Polynomial.C zL + o_poly * o_poly -
          2 * Polynomial.C cL * o_poly + o_poly - 3 * Polynomial.C cL)) := by
      rw [hDden_poly, ho]
      simp only [o_poly, map_add, map_sub, map_mul, map_ofNat, Polynomial.aeval_X,
        Polynomial.aeval_C, hc, hz]
    rw [hL_eq, hR_eq]
    congr 1
    dsimp only [Pa_poly, Pb_poly, Dden_poly, o_poly]
    rw [map_sub]
    ring
  exact ⟨ha_ne, hb_ne, hU_ne, hab_lin, hab_quad⟩

private lemma step4_build_tau {L W2 : Type} [Field L] [CharZero L]
    [DivisionRing W2] [Algebra L W2]
    (g2 : WeylAlgebra L 2 →ₐ[L] W2) (hg2 : IsFractionEmbedding g2.toRingHom)
    (cL zL : L)
    (X Y DX DY c z N a b a1 E H U M W : W2)
    (hX : X = g2 (x0 L)) (hY : Y = g2 (x1 L)) (hDX : DX = g2 (d0 L)) (hDY : DY = g2 (d1 L))
    (hc : c = algebraMap L W2 cL) (hz : z = algebraMap L W2 zL)
    (hXY : X * Y = Y * X) (hDXDY : DX * DY = DY * DX)
    (hDXX : DX * X = X * DX + 1) (hDYY : DY * Y = Y * DY + 1)
    (hDXY : DX * Y = Y * DX) (hDYX : DY * X = X * DY)
    (hN : N = X * DX + Y * DY)
    (ha : a = 4⁻¹ * N * (N + 3) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹)
    (hb : b = 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * c + 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹)
    (hE : E = X * DY) (hH : H = X * DX - Y * DY)
    (hU : U = X + a * DY) (hM : M = N + 1) (hW : W = X - a * DY)
    (hN_ne : N ≠ 0) (hN1_ne : N + 1 ≠ 0) (hN2_ne : N + 2 ≠ 0)
    (ha_ne : a ≠ 0) (hb_ne : b ≠ 0)
    (hXa : X * a = b * X) (hYa : Y * a = b * Y)
    (hDXb : DX * b = a * DX) (hDYb : DY * b = a * DY)
    (hDXa : DX * a = a1 * DX) (hDYa : DY * a = a1 * DY) :
    ∃ τ : W2 →+* W2,
      (∀ l : L, τ (algebraMap L W2 l) = algebraMap L W2 l) ∧
      τ X = a * DY ∧ τ Y = -(a * DX) ∧ τ DX = -(b⁻¹ * Y) ∧ τ DY = b⁻¹ * X ∧
      (∀ w : W2, τ (τ w) = w) ∧
      τ E = E ∧ τ H = H ∧ τ U = U ∧ τ M = -M ∧ τ W = -W := by
  have hbi_X : b⁻¹ * X = X * a⁻¹ := (inv_shift_of_shift hXa ha_ne hb_ne).symm
  have hbi_Y : b⁻¹ * Y = Y * a⁻¹ := (inv_shift_of_shift hYa ha_ne hb_ne).symm
  have hDX_bi : DX * b⁻¹ = a⁻¹ * DX := inv_shift_of_shift hDXb hb_ne ha_ne
  have hDY_bi : DY * b⁻¹ = a⁻¹ * DY := inv_shift_of_shift hDYb hb_ne ha_ne
  let tX : W2 := a * DY
  let tY : W2 := -(a * DX)
  let tDX : W2 := -(b⁻¹ * Y)
  let tDY : W2 := b⁻¹ * X
  have htX_tY : tX * tY = tY * tX := by
    dsimp only [tX, tY]; rw [mul_neg, neg_mul]; congr 1
    calc
      (a * DY) * (a * DX) = a * (DY * a) * DX := by simp only [mul_assoc]
      _ = a * a1 * (DY * DX) := by rw [hDYa]; simp only [mul_assoc]
      _ = a * a1 * (DX * DY) := by rw [hDXDY]
      _ = a * (a1 * DX) * DY := by simp only [mul_assoc]
      _ = a * (DX * a) * DY := by rw [hDXa]
      _ = (a * DX) * (a * DY) := by simp only [mul_assoc]
  have htDX_tDY : tDX * tDY = tDY * tDX := by
    dsimp only [tDX, tDY]; rw [neg_mul, mul_neg]; congr 1
    calc
      (b⁻¹ * Y) * (b⁻¹ * X) = b⁻¹ * Y * (X * a⁻¹) := by rw [hbi_X]
      _ = b⁻¹ * (Y * X) * a⁻¹ := by simp only [mul_assoc]
      _ = b⁻¹ * (X * Y) * a⁻¹ := by rw [hXY]
      _ = b⁻¹ * X * (Y * a⁻¹) := by simp only [mul_assoc]
      _ = (b⁻¹ * X) * (b⁻¹ * Y) := by rw [← hbi_Y]
  have htDX_tX_val : tDX * tX = -(Y * DY) := by
    dsimp only [tDX, tX]; rw [neg_mul]; congr 1
    calc
      (b⁻¹ * Y) * (a * DY) = b⁻¹ * (Y * a) * DY := by simp only [mul_assoc]
      _ = (b⁻¹ * b) * (Y * DY) := by rw [hYa]; simp only [mul_assoc]
      _ = Y * DY := by rw [inv_mul_cancel₀ hb_ne, one_mul]
  have htX_tDX_val : tX * tDX = -(Y * DY + 1) := by
    dsimp only [tDX, tX]; rw [mul_neg]; congr 1
    calc
      (a * DY) * (b⁻¹ * Y) = a * (DY * b⁻¹) * Y := by simp only [mul_assoc]
      _ = (a * a⁻¹) * (DY * Y) := by rw [hDY_bi]; simp only [mul_assoc]
      _ = DY * Y := by rw [mul_inv_cancel₀ ha_ne, one_mul]
      _ = Y * DY + 1 := hDYY
  have htDY_tY_val : tDY * tY = -(X * DX) := by
    dsimp only [tDY, tY]; rw [mul_neg]; congr 1
    calc
      (b⁻¹ * X) * (a * DX) = b⁻¹ * (X * a) * DX := by simp only [mul_assoc]
      _ = (b⁻¹ * b) * (X * DX) := by rw [hXa]; simp only [mul_assoc]
      _ = X * DX := by rw [inv_mul_cancel₀ hb_ne, one_mul]
  have htY_tDY_val : tY * tDY = -(X * DX + 1) := by
    dsimp only [tDY, tY]; rw [neg_mul]; congr 1
    calc
      (a * DX) * (b⁻¹ * X) = a * (DX * b⁻¹) * X := by simp only [mul_assoc]
      _ = (a * a⁻¹) * (DX * X) := by rw [hDX_bi]; simp only [mul_assoc]
      _ = DX * X := by rw [mul_inv_cancel₀ ha_ne, one_mul]
      _ = X * DX + 1 := hDXX
  have htDX_tX : tDX * tX = tX * tDX + 1 := by rw [htDX_tX_val, htX_tDX_val]; abel
  have htDY_tY : tDY * tY = tY * tDY + 1 := by rw [htDY_tY_val, htY_tDY_val]; abel
  have htDX_tY : tDX * tY = tY * tDX := by
    dsimp only [tDX, tY]; rw [neg_mul_neg, neg_mul_neg]
    calc
      (b⁻¹ * Y) * (a * DX) = b⁻¹ * (Y * a) * DX := by simp only [mul_assoc]
      _ = (b⁻¹ * b) * (Y * DX) := by rw [hYa]; simp only [mul_assoc]
      _ = Y * DX := by rw [inv_mul_cancel₀ hb_ne, one_mul]
      _ = DX * Y := hDXY.symm
      _ = (a * a⁻¹) * (DX * Y) := by rw [mul_inv_cancel₀ ha_ne, one_mul]
      _ = a * (a⁻¹ * DX) * Y := by simp only [mul_assoc]
      _ = a * (DX * b⁻¹) * Y := by rw [← hDX_bi]
      _ = (a * DX) * (b⁻¹ * Y) := by simp only [mul_assoc]
  have htX_tDY_val : tX * tDY = X * DY := by
    dsimp only [tX, tDY]
    calc
      (a * DY) * (b⁻¹ * X) = a * (DY * b⁻¹) * X := by simp only [mul_assoc]
      _ = (a * a⁻¹) * (DY * X) := by rw [hDY_bi]; simp only [mul_assoc]
      _ = DY * X := by rw [mul_inv_cancel₀ ha_ne, one_mul]
      _ = X * DY := hDYX
  have htDY_tX_val : tDY * tX = X * DY := by
    dsimp only [tX, tDY]
    calc
      (b⁻¹ * X) * (a * DY) = b⁻¹ * (X * a) * DY := by simp only [mul_assoc]
      _ = (b⁻¹ * b) * (X * DY) := by rw [hXa]; simp only [mul_assoc]
      _ = X * DY := by rw [inv_mul_cancel₀ hb_ne, one_mul]
  have htDY_tX : tDY * tX = tX * tDY := htDY_tX_val.trans htX_tDY_val.symm
  rcases weyl2_ringHom_of_gens (L := L) tX tDX tY tDY
      htX_tY htDX_tDY htDX_tX htDY_tY htDX_tY htDY_tX with
    ⟨Φτ, hΦτL, hΦτX, hΦτY, hΦτDX, hΦτDY⟩
  have hΦτ_inj : Function.Injective Φτ := weyl2_injective Φτ
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 hΦτ_inj with ⟨τ, hτ_g2⟩
  have hτL : ∀ l : L, τ (algebraMap L W2 l) = algebraMap L W2 l := by
    intro l
    calc
      τ (algebraMap L W2 l) = τ (g2.toRingHom (algebraMap L (WeylAlgebra L 2) l)) := by
        rw [← g2.commutes l]; rfl
      _ = Φτ (algebraMap L (WeylAlgebra L 2) l) := hτ_g2 _
      _ = algebraMap L W2 l := hΦτL l
  have hτX : τ X = a * DY := by rw [hX]; exact (hτ_g2 (x0 L)).trans hΦτX
  have hτY : τ Y = -(a * DX) := by rw [hY]; exact (hτ_g2 (x1 L)).trans hΦτY
  have hτDX : τ DX = -(b⁻¹ * Y) := by rw [hDX]; exact (hτ_g2 (d0 L)).trans hΦτDX
  have hτDY : τ DY = b⁻¹ * X := by rw [hDY]; exact (hτ_g2 (d1 L)).trans hΦτDY
  have hτc : τ c = c := by rw [hc]; exact hτL cL
  have hτz : τ z = z := by rw [hz]; exact hτL zL
  have hτN : τ N = -N - 2 := by
    rw [hN, map_add, map_mul, map_mul, hτX, hτDX, hτY, hτDY]
    change tX * tDX + tY * tDY = _
    rw [htX_tDX_val, htY_tDY_val, show (2 : W2) = 1 + 1 by norm_num]
    abel
  have hτH : τ H = H := by
    rw [hH, map_sub, map_mul, map_mul, hτX, hτDX, hτY, hτDY]
    change tX * tDX - tY * tDY = _
    rw [htX_tDX_val, htY_tDY_val]
    abel
  have hτE : τ E = E := by
    rw [hE, map_mul, hτX, hτDY]
    exact htX_tDY_val
  have hτM : τ M = -M := by
    rw [hM, map_add, map_one, hτN, show (2 : W2) = 1 + 1 by norm_num]
    abel
  have hN_N1 : N * (N + 1) = (N + 1) * N := by noncomm_ring
  have hN1_N2 : (N + 1) * (N + 2) = (N + 2) * (N + 1) := by
    rw [show (2 : W2) = 1 + 1 by norm_num]; noncomm_ring
  have hN_inv_comm : (N + 1)⁻¹ * N⁻¹ = N⁻¹ * (N + 1)⁻¹ :=
    inv_comm_of_comm (inv_comm_of_comm hN_N1 hN1_ne).symm hN_ne
  have hN12_inv_comm : (N + 2)⁻¹ * (N + 1)⁻¹ = (N + 1)⁻¹ * (N + 2)⁻¹ :=
    inv_comm_of_comm (inv_comm_of_comm hN1_N2 hN2_ne).symm hN1_ne
  have hτa : τ a = b := by
    rw [ha, hb]
    simp only [map_add, map_sub, map_mul, map_inv₀, map_one, map_ofNat, hτc, hτz, hτN]
    have ht1 : (4 : W2)⁻¹ * (-N - 2) * (-N - 2 + 3) = 4⁻¹ * (N - 1) * (N + 2) := by noncomm_ring
    have heq1 : (-N - 2 + 1 : W2) = -(N + 1) := by
      rw [show (2 : W2) = 1 + 1 by norm_num]; abel
    have heq2 : (-N - 2 + 2 : W2) = -N := by abel
    have ht3 : (-N - 2 + 1)⁻¹ * (-N - 2 + 2)⁻¹ = N⁻¹ * (N + 1)⁻¹ := by
      rw [heq1, heq2, inv_neg, inv_neg, neg_mul_neg, hN_inv_comm]
    rw [ht1, mul_assoc (4⁻¹ * (z - c)), ht3, ← mul_assoc (4⁻¹ * (z - c))]
  have hτb : τ b = a := by
    rw [ha, hb]
    simp only [map_add, map_sub, map_mul, map_inv₀, map_one, map_ofNat, hτc, hτz, hτN]
    have ht1 : (4 : W2)⁻¹ * (-N - 2 - 1) * (-N - 2 + 2) = 4⁻¹ * N * (N + 3) := by noncomm_ring
    have heq0 : (-N - 2 : W2) = -(N + 2) := by abel
    have heq1 : (-N - 2 + 1 : W2) = -(N + 1) := by
      rw [show (2 : W2) = 1 + 1 by norm_num]; abel
    have ht3 : (-N - 2)⁻¹ * (-N - 2 + 1)⁻¹ = (N + 1)⁻¹ * (N + 2)⁻¹ := by
      rw [heq1, heq0, inv_neg, inv_neg, neg_mul_neg, hN12_inv_comm]
    rw [ht1, mul_assoc (4⁻¹ * (z - c)), ht3, ← mul_assoc (4⁻¹ * (z - c))]
  have hτ2 : ∀ w : W2, τ (τ w) = w := by
    apply weyl_frac_eq_on_gens g2 hg2 (τ.comp τ) (RingHom.id W2)
    · intro l; change τ (τ (algebraMap L W2 l)) = algebraMap L W2 l; rw [hτL, hτL]
    · intro i; fin_cases i
      · change τ (τ (g2 (x0 L))) = g2 (x0 L)
        rw [← hX, hτX, map_mul, hτa, hτDY, ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]
      · change τ (τ (g2 (x1 L))) = g2 (x1 L)
        rw [← hY, hτY, map_neg, map_mul, hτa, hτDX, mul_neg, neg_neg, ← mul_assoc,
            mul_inv_cancel₀ hb_ne, one_mul]
    · intro i; fin_cases i
      · change τ (τ (g2 (d0 L))) = g2 (d0 L)
        rw [← hDX, hτDX, map_neg, map_mul, map_inv₀, hτb, hτY, mul_neg, neg_neg, ← mul_assoc,
            inv_mul_cancel₀ ha_ne, one_mul]
      · change τ (τ (g2 (d1 L))) = g2 (d1 L)
        rw [← hDY, hτDY, map_mul, map_inv₀, hτb, hτX, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
  have hτU : τ U = U := by
    rw [hU, map_add, map_mul, hτX, hτa, hτDY, ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul, add_comm]
  have hτW : τ W = -W := by
    rw [hW, map_sub, map_mul, hτX, hτa, hτDY, ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]; abel
  exact ⟨τ, hτL, hτX, hτY, hτDX, hτDY, hτ2, hτE, hτH, hτU, hτM, hτW⟩

private lemma step5_schwinger_ids {W2 : Type} [DivisionRing W2]
    (τ : W2 →+* W2)
    (X Y DX DY c z N a b E H U s o x q M W : W2)
    (hc_comm : ∀ w : W2, w * c = c * w) (hz_comm : ∀ w : W2, w * z = z * w)
    (hDXDY : DX * DY = DY * DX) (hDYY : DY * Y = Y * DY + 1) (hDYX : DY * X = X * DY)
    (hN : N = X * DX + Y * DY) (hE : E = X * DY) (hH : H = X * DX - Y * DY)
    (hU : U = X + a * DY) (hW : W = X - a * DY)
    (hs : s = U⁻¹ * (2 * E * (Y - a * DX) + U * H - U))
    (ho : o = N * (N + 2)) (hx : x = o - s * s + 1)
    (hq : q = z + o * o - 2 * c * o + o - 3 * c - 2 * (o - c) * s)
    (hM : M = N + 1)
    (hU_ne : U ≠ 0)
    (hNX : N * X = X * (N + 1)) (hDYN : DY * N = (N + 1) * DY)
    (hDY_XDX : DY * (X * DX) = (X * DX) * DY) (hDY_YDY : DY * (Y * DY) = (Y * DY + 1) * DY)
    (hMH : M * H = H * M) (hHX : H * X = X * (H + 1)) (hHDY : H * DY = DY * (H + 1))
    (hEX : E * X = X * E) (hEDY : E * DY = DY * E) (hEM : E * M = M * E)
    (hXa : X * a = b * X) (hEa : E * a = a * E) (hHa : H * a = a * H) (hMa : M * a = a * M)
    (hτU : τ U = U) (hτM : τ M = -M) (hτW : τ W = -W)
    (hab_lin : (a - b) * M + (a + b) = o - c)
    (hab_quad : 2 * (a + b) * (M * M) + 2 * (a - b) * M = z + o * o - 2 * c * o + o - 3 * c) :
    U * s = W * M ∧ τ s = s ∧ M * M = o + 1 ∧ M * U = U * M + W ∧ M * W = W * M + U ∧
    M * M * U = U * (M * M + 1 + 2 * s) ∧ M * M * s - s * (M * M) = 2 * x ∧
    U * E = E * U ∧ E * s = s * E ∧ E * x = x * E ∧
    U⁻¹ * H * U = H + 1 ∧ H * s = s * H ∧ H * x = x * H ∧
    U * s * U = U * U * (s + 1) - 2 * E * (o - c) ∧ U * U * x = E * q := by
  have hDY_N1 : DY * (N + 1) = (N + 2) * DY := by
    calc DY * (N + 1) = DY * N + DY := by noncomm_ring
      _ = (N + 1) * DY + DY := by rw [hDYN]
      _ = (N + 2) * DY := by noncomm_ring
  have hUs_rhs : 2 * E * (Y - a * DX) + U * H - U = W * M := by
    have hEY : E * Y = X * (Y * DY + 1) := by rw [hE, mul_assoc, hDYY]
    have hEaDX : E * (a * DX) = a * (X * DX) * DY := by
      calc
        E * (a * DX) = (E * a) * DX := by simp only [mul_assoc]
        _ = a * (E * DX) := by rw [hEa]; simp only [mul_assoc]
        _ = a * (X * (DY * DX)) := by rw [hE]; simp only [mul_assoc]
        _ = a * (X * (DX * DY)) := by rw [← hDXDY]
        _ = a * (X * DX) * DY := by simp only [mul_assoc]
    have hDYH : DY * H = (X * DX - Y * DY - 1) * DY := by
      rw [hH, mul_sub, hDY_XDX, hDY_YDY]; noncomm_ring
    calc
      2 * E * (Y - a * DX) + U * H - U
          = 2 * (E * Y) - 2 * (E * (a * DX)) + (X + a * DY) * H - (X + a * DY) := by
            rw [hU]; noncomm_ring
      _ = 2 * (X * (Y * DY + 1)) - 2 * (a * (X * DX) * DY) +
            X * (X * DX - Y * DY) + a * (DY * H) - X - a * DY := by
            rw [hEY, hEaDX, hH]; noncomm_ring
      _ = X * (X * DX + Y * DY + 1) - a * ((X * DX + Y * DY + 2) * DY) := by
            rw [hDYH]; noncomm_ring
      _ = X * (N + 1) - a * ((N + 2) * DY) := by rw [hN]
      _ = X * (N + 1) - a * (DY * (N + 1)) := by rw [← hDY_N1]
      _ = W * M := by rw [hW, hM]; noncomm_ring
  have hUs : U * s = W * M := by rw [hs, mul_inv_cancel_left₀ hU_ne, hUs_rhs]
  have hτs : τ s = s := by
    apply mul_left_cancel₀ hU_ne
    calc
      U * τ s = τ U * τ s := by rw [hτU]
      _ = τ (U * s) := (map_mul τ U s).symm
      _ = τ (W * M) := by rw [hUs]
      _ = τ W * τ M := map_mul τ W M
      _ = (-W) * (-M) := by rw [hτW, hτM]
      _ = W * M := neg_mul_neg W M
      _ = U * s := hUs.symm
  have hMX : M * X = X * (M + 1) := by
    rw [hM]
    calc (N + 1) * X = N * X + X := by noncomm_ring
      _ = X * (N + 1) + X := by rw [hNX]
      _ = X * (N + 1 + 1) := by noncomm_ring
  have hMDY : M * DY = DY * (M - 1) := by
    have h1 : DY * M = (M + 1) * DY := by rw [hM, hDY_N1]; noncomm_ring
    calc M * DY = DY * M - DY := by rw [h1]; noncomm_ring
      _ = DY * (M - 1) := by noncomm_ring
  have hMU : M * U = U * M + W := by
    rw [hU, hW]
    calc
      M * (X + a * DY) = M * X + (M * a) * DY := by noncomm_ring
      _ = X * (M + 1) + a * (M * DY) := by rw [hMX, hMa, mul_assoc]
      _ = X * (M + 1) + a * (DY * (M - 1)) := by rw [hMDY]
      _ = (X + a * DY) * M + (X - a * DY) := by noncomm_ring
  have hMW : M * W = W * M + U := by
    rw [hU, hW]
    calc
      M * (X - a * DY) = M * X - (M * a) * DY := by noncomm_ring
      _ = X * (M + 1) - a * (M * DY) := by rw [hMX, hMa, mul_assoc]
      _ = X * (M + 1) - a * (DY * (M - 1)) := by rw [hMDY]
      _ = (X - a * DY) * M + (X + a * DY) := by noncomm_ring
  have hM2 : M * M = o + 1 := by rw [hM, ho]; noncomm_ring
  have hM2U : M * M * U = U * (M * M + 1 + 2 * s) := by
    calc
      M * M * U = M * (M * U) := by simp only [mul_assoc]
      _ = M * (U * M + W) := by rw [hMU]
      _ = (M * U) * M + M * W := by noncomm_ring
      _ = (U * M + W) * M + (W * M + U) := by rw [hMU, hMW]
      _ = U * (M * M + 1) + 2 * (W * M) := by noncomm_ring
      _ = U * (M * M + 1) + 2 * (U * s) := by rw [← hUs]
      _ = U * (M * M + 1 + 2 * s) := by noncomm_ring
  have hM2W : M * M * W = W * (M * M + 1) + 2 * U * M := by
    calc
      M * M * W = M * (M * W) := by simp only [mul_assoc]
      _ = M * (W * M + U) := by rw [hMW]
      _ = (M * W) * M + M * U := by noncomm_ring
      _ = (W * M + U) * M + (U * M + W) := by rw [hMW, hMU]
      _ = W * (M * M + 1) + 2 * U * M := by noncomm_ring
  have hM2s : M * M * s - s * (M * M) = 2 * x := by
    have h1 : U * (M * M * s + s + 2 * (s * s)) = U * (s * (M * M) + s + 2 * (M * M)) := by
      calc
        U * (M * M * s + s + 2 * (s * s)) = (U * (M * M + 1 + 2 * s)) * s := by noncomm_ring
        _ = (M * M * U) * s := by rw [← hM2U]
        _ = M * M * (U * s) := by simp only [mul_assoc]
        _ = (M * M * W) * M := by rw [hUs]; simp only [mul_assoc]
        _ = (W * (M * M + 1) + 2 * U * M) * M := by rw [hM2W]
        _ = (W * M) * (M * M + 1) + 2 * U * (M * M) := by noncomm_ring
        _ = (U * s) * (M * M + 1) + 2 * U * (M * M) := by rw [← hUs]
        _ = U * (s * (M * M) + s + 2 * (M * M)) := by noncomm_ring
    have h2 : M * M * s + s + 2 * (s * s) = s * (M * M) + s + 2 * (M * M) :=
      mul_left_cancel₀ hU_ne h1
    have hx_eq : x = M * M - s * s := by rw [hx, hM2]; abel
    rw [hx_eq]
    have h3 := congrArg (fun t => t - s * (M * M) - s - 2 * (s * s)) h2
    calc
      M * M * s - s * (M * M)
          = M * M * s + s + 2 * (s * s) - s * (M * M) - s - 2 * (s * s) := by abel
      _ = s * (M * M) + s + 2 * (M * M) - s * (M * M) - s - 2 * (s * s) := h3
      _ = 2 * (M * M - s * s) := by noncomm_ring
  have hEU : U * E = E * U := by
    rw [hU]
    calc
      (X + a * DY) * E = X * E + a * (DY * E) := by noncomm_ring
      _ = E * X + a * (E * DY) := by rw [hEX, hEDY]
      _ = E * X + (E * a) * DY := by rw [← mul_assoc a E DY, ← hEa, mul_assoc]
      _ = E * (X + a * DY) := by noncomm_ring
  have hEW : E * W = W * E := by
    rw [hW]
    calc
      E * (X - a * DY) = E * X - (E * a) * DY := by noncomm_ring
      _ = X * E - a * (E * DY) := by rw [hEX, hEa, mul_assoc]
      _ = X * E - a * (DY * E) := by rw [hEDY]
      _ = (X - a * DY) * E := by noncomm_ring
  have hEs : E * s = s * E := by
    apply mul_left_cancel₀ hU_ne
    calc
      U * (E * s) = (U * E) * s := by simp only [mul_assoc]
      _ = E * (U * s) := by rw [hEU]; simp only [mul_assoc]
      _ = E * (W * M) := by rw [hUs]
      _ = (E * W) * M := by simp only [mul_assoc]
      _ = W * (E * M) := by rw [hEW]; simp only [mul_assoc]
      _ = (W * M) * E := by rw [hEM]; simp only [mul_assoc]
      _ = U * (s * E) := by rw [← hUs]; simp only [mul_assoc]
  have hEo : E * o = o * E := by
    have h1 : o = M * M - 1 := by rw [hM2]; abel
    rw [h1, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hEM, mul_assoc, hEM, ← mul_assoc]
  have hEx : E * x = x * E := by
    rw [hx, mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, hEo,
        ← mul_assoc E s s, hEs, mul_assoc s E s, hEs, ← mul_assoc]
  have hHU : H * U = U * (H + 1) := by
    rw [hU]
    calc
      H * (X + a * DY) = H * X + (H * a) * DY := by noncomm_ring
      _ = X * (H + 1) + a * (H * DY) := by rw [hHX, hHa, mul_assoc]
      _ = X * (H + 1) + a * (DY * (H + 1)) := by rw [hHDY]
      _ = (X + a * DY) * (H + 1) := by noncomm_ring
  have hHW : H * W = W * (H + 1) := by
    rw [hW]
    calc
      H * (X - a * DY) = H * X - (H * a) * DY := by noncomm_ring
      _ = X * (H + 1) - a * (H * DY) := by rw [hHX, hHa, mul_assoc]
      _ = X * (H + 1) - a * (DY * (H + 1)) := by rw [hHDY]
      _ = (X - a * DY) * (H + 1) := by noncomm_ring
  have hUHU : U⁻¹ * H * U = H + 1 := by rw [mul_assoc, hHU, inv_mul_cancel_left₀ hU_ne]
  have hHs : H * s = s * H := by
    have hUH_sub : U * H = (H - 1) * U := by
      have h1 : U * H + U = H * U := by rw [hHU, mul_add, mul_one]
      calc U * H = H * U - U := eq_sub_of_add_eq h1
        _ = (H - 1) * U := by noncomm_ring
    have hWH_sub : (H - 1) * W = W * H := by
      calc (H - 1) * W = H * W - W := by noncomm_ring
        _ = W * (H + 1) - W := by rw [hHW]
        _ = W * H := by noncomm_ring
    apply mul_left_cancel₀ hU_ne
    calc
      U * (H * s) = (U * H) * s := by simp only [mul_assoc]
      _ = (H - 1) * (U * s) := by rw [hUH_sub]; simp only [mul_assoc]
      _ = ((H - 1) * W) * M := by rw [hUs]; simp only [mul_assoc]
      _ = W * (H * M) := by rw [hWH_sub]; simp only [mul_assoc]
      _ = (W * M) * H := by rw [← hMH]; simp only [mul_assoc]
      _ = U * (s * H) := by rw [← hUs]; simp only [mul_assoc]
  have hHo : H * o = o * H := by
    have h1 : o = M * M - 1 := by rw [hM2]; abel
    rw [h1, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, ← hMH, mul_assoc, ← hMH, ← mul_assoc]
  have hHx : H * x = x * H := by
    rw [hx, mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, hHo,
        ← mul_assoc H s s, hHs, mul_assoc s H s, hHs, ← mul_assoc]
  have hX_aDY : X * (a * DY) = b * E := by rw [← mul_assoc, hXa, mul_assoc, ← hE]
  have haDY_X : (a * DY) * X = a * E := by rw [mul_assoc, hDYX, ← hE]
  have hUW_sub_WU : U * W - W * U = 2 * (a - b) * E := by
    have h1 : U * W = X * X - b * E + a * E - (a * DY) * (a * DY) := by
      rw [hU, hW]
      calc
        (X + a * DY) * (X - a * DY)
            = X * X - X * (a * DY) + (a * DY) * X - (a * DY) * (a * DY) := by noncomm_ring
        _ = X * X - b * E + a * E - (a * DY) * (a * DY) := by rw [hX_aDY, haDY_X]
    have h2 : W * U = X * X + b * E - a * E - (a * DY) * (a * DY) := by
      rw [hU, hW]
      calc
        (X - a * DY) * (X + a * DY)
            = X * X + X * (a * DY) - (a * DY) * X - (a * DY) * (a * DY) := by noncomm_ring
        _ = X * X + b * E - a * E - (a * DY) * (a * DY) := by rw [hX_aDY, haDY_X]
    rw [h1, h2]; noncomm_ring
  have hU2_sub_W2 : U * U - W * W = 2 * (a + b) * E := by
    have h1 : U * U = X * X + b * E + a * E + (a * DY) * (a * DY) := by
      rw [hU]
      calc
        (X + a * DY) * (X + a * DY)
            = X * X + X * (a * DY) + (a * DY) * X + (a * DY) * (a * DY) := by noncomm_ring
        _ = X * X + b * E + a * E + (a * DY) * (a * DY) := by rw [hX_aDY, haDY_X]
    have h2 : W * W = X * X - b * E - a * E + (a * DY) * (a * DY) := by
      rw [hW]
      calc
        (X - a * DY) * (X - a * DY)
            = X * X - X * (a * DY) - (a * DY) * X + (a * DY) * (a * DY) := by noncomm_ring
        _ = X * X - b * E - a * E + (a * DY) * (a * DY) := by rw [hX_aDY, haDY_X]
    rw [h1, h2]; noncomm_ring
  have hUsU : U * s * U = U * U * (s + 1) - 2 * E * (o - c) := by
    have hdiff : U * U * (s + 1) - U * s * U = 2 * E * (o - c) := by
      have hLHS : U * U * (s + 1) = U * W * M + U * U := by
        calc
          U * U * (s + 1) = U * (U * s) + U * U := by noncomm_ring
          _ = U * (W * M) + U * U := by rw [hUs]
          _ = U * W * M + U * U := by simp only [mul_assoc]
      have hRHS : U * s * U = W * U * M + W * W := by
        calc
          U * s * U = W * (M * U) := by rw [hUs]; simp only [mul_assoc]
          _ = W * (U * M + W) := by rw [hMU]
          _ = W * U * M + W * W := by noncomm_ring
      calc
        U * U * (s + 1) - U * s * U = (U * W - W * U) * M + (U * U - W * W) := by
          rw [hLHS, hRHS]; noncomm_ring
        _ = 2 * (a - b) * E * M + 2 * (a + b) * E := by rw [hUW_sub_WU, hU2_sub_W2]
        _ = 2 * (a - b) * (M * E) + 2 * (a + b) * E := by rw [mul_assoc (2 * (a - b)), hEM]
        _ = 2 * ((a - b) * M + (a + b)) * E := by noncomm_ring
        _ = 2 * (o - c) * E := by rw [hab_lin]
        _ = 2 * ((o - c) * E) := by simp only [mul_assoc]
        _ = 2 * (E * (o - c)) := by
              have hocE : (o - c) * E = E * (o - c) := by rw [sub_mul, mul_sub, hEo, hc_comm]
              rw [hocE]
        _ = 2 * E * (o - c) := by simp only [mul_assoc]
    calc
      U * s * U = U * U * (s + 1) - (U * U * (s + 1) - U * s * U) := by abel
      _ = U * U * (s + 1) - 2 * E * (o - c) := by rw [hdiff]
  have hU2x : U * U * x = E * q := by
    have hUsUs1 : (U * s) * (U * s) = U * U * (s * s) + U * U * s - 2 * E * (o - c) * s := by
      calc
        (U * s) * (U * s) = (U * s * U) * s := by simp only [mul_assoc]
        _ = (U * U * (s + 1) - 2 * E * (o - c)) * s := by rw [hUsU]
        _ = U * U * (s * s) + U * U * s - 2 * E * (o - c) * s := by noncomm_ring
    have hUsUs2 : (U * s) * (U * s) = W * W * (M * M) + W * U * M := by
      calc
        (U * s) * (U * s) = W * (M * W) * M := by rw [hUs]; simp only [mul_assoc]
        _ = W * (W * M + U) * M := by rw [hMW]
        _ = W * W * (M * M) + W * U * M := by noncomm_ring
    have hU2s2 : U * U * (s * s) =
        W * W * (M * M) + W * U * M - U * W * M + 2 * E * (o - c) * s := by
      have hU2s : U * U * s = U * W * M := by rw [mul_assoc, hUs, ← mul_assoc]
      have hEq : U * U * (s * s) + U * W * M - 2 * E * (o - c) * s =
          W * W * (M * M) + W * U * M := by
        rw [← hU2s, ← hUsUs1, hUsUs2]
      have h3 := congrArg (fun t => t - U * W * M + 2 * E * (o - c) * s) hEq
      calc
        U * U * (s * s) = U * U * (s * s) + U * W * M - 2 * E * (o - c) * s -
            U * W * M + 2 * E * (o - c) * s := by abel
        _ = W * W * (M * M) + W * U * M - U * W * M + 2 * E * (o - c) * s := h3
    have hx_eq : x = M * M - s * s := by rw [hx, hM2]; abel
    have hEM2 : E * (M * M) = (M * M) * E := by
      rw [← mul_assoc, hEM, mul_assoc, hEM, ← mul_assoc]
    calc
      U * U * x = U * U * (M * M) - U * U * (s * s) := by rw [hx_eq, mul_sub]
      _ = (U * U - W * W) * (M * M) + (U * W - W * U) * M - 2 * E * (o - c) * s := by
            rw [hU2s2]; noncomm_ring
      _ = 2 * (a + b) * E * (M * M) + 2 * (a - b) * E * M - 2 * E * (o - c) * s := by
            rw [hU2_sub_W2, hUW_sub_WU]
      _ = 2 * (a + b) * ((M * M) * E) + 2 * (a - b) * (M * E) - 2 * E * (o - c) * s := by
            rw [mul_assoc (2 * (a + b)), hEM2, mul_assoc (2 * (a - b)), hEM]
      _ = (2 * (a + b) * (M * M) + 2 * (a - b) * M) * E - 2 * E * (o - c) * s := by noncomm_ring
      _ = (z + o * o - 2 * c * o + o - 3 * c) * E - 2 * E * (o - c) * s := by rw [hab_quad]
      _ = E * (z + o * o - 2 * c * o + o - 3 * c) - E * (2 * (o - c) * s) := by
            have hE_p : (z + o * o - 2 * c * o + o - 3 * c) * E =
                E * (z + o * o - 2 * c * o + o - 3 * c) := by
              have h2E : (2 : W2) * E = E * 2 := by noncomm_ring
              have h3E : (3 : W2) * E = E * 3 := by noncomm_ring
              have hEo2 : (o * o) * E = E * (o * o) := by
                rw [mul_assoc, ← hEo, ← mul_assoc, ← hEo, mul_assoc]
              have h2coE : (2 * c * o) * E = E * (2 * c * o) := by
                calc
                  (2 * c * o) * E = 2 * c * (o * E) := by simp only [mul_assoc]
                  _ = 2 * (c * E) * o := by rw [← hEo]; simp only [mul_assoc]
                  _ = (2 * E) * (c * o) := by rw [← hc_comm]; simp only [mul_assoc]
                  _ = E * (2 * c * o) := by rw [h2E]; simp only [mul_assoc]
              have h3cE : (3 * c) * E = E * (3 * c) := by
                calc (3 * c) * E = 3 * (c * E) := by simp only [mul_assoc]
                  _ = (3 * E) * c := by rw [← hc_comm]; simp only [mul_assoc]
                  _ = E * (3 * c) := by rw [h3E]; simp only [mul_assoc]
              rw [sub_mul, add_mul, sub_mul, add_mul, mul_sub, mul_add, mul_sub, mul_add,
                  hz_comm, hEo2, h2coE, hEo, h3cE]
            have h2E : (2 : W2) * E = E * 2 := by noncomm_ring
            rw [hE_p, h2E]
            simp only [mul_assoc]
      _ = E * q := by rw [hq, ← mul_sub]
  exact ⟨hUs, hτs, hM2, hMU, hMW, hM2U, hM2s, hEU, hEs, hEx, hUHU, hHs, hHx, hUsU, hU2x⟩

private lemma step6_final_ids {L W2 : Type} [Field L] [CharZero L]
    [DivisionRing W2] [Algebra L W2]
    (g2 : WeylAlgebra L 2 →ₐ[L] W2) (hg2 : IsFractionEmbedding g2.toRingHom)
    (cL zL : L) (hdisc_ne : (zL - 3 * cL) ^ 2 - 4 * cL ^ 2 ≠ 0)
    (X Y DX DY c z N a E H U s o x d q r M W : W2)
    (hc : c = algebraMap L W2 cL) (hz : z = algebraMap L W2 zL)
    (hN_g2 : N = g2 (x0 L * d0 L + x1 L * d1 L))
    (hN : N = X * DX + Y * DY) (hE : E = X * DY) (hH : H = X * DX - Y * DY)
    (hU : U = X + a * DY) (hW : W = X - a * DY)
    (ho : o = N * (N + 2)) (hx : x = o - s * s + 1) (hd : d = -(2⁻¹ * s * x⁻¹))
    (hq : q = z + o * o - 2 * c * o + o - 3 * c - 2 * (o - c) * s)
    (hr : r = s + 1 - 2 * x * q⁻¹ * (o - c)) (hM : M = N + 1)
    (hX_ne : X ≠ 0) (hDY_ne : DY ≠ 0) (hE_ne : E ≠ 0) (hU_ne : U ≠ 0) (hM_ne : M ≠ 0)
    (hUs : U * s = W * M) (hM2 : M * M = o + 1)
    (hMU : M * U = U * M + W) (hMW : M * W = W * M + U)
    (hM2U : M * M * U = U * (M * M + 1 + 2 * s)) (hM2s : M * M * s - s * (M * M) = 2 * x)
    (hEs : E * s = s * E) (hEx : E * x = x * E)
    (hHs : H * s = s * H) (hHx : H * x = x * H)
    (hUsU : U * s * U = U * U * (s + 1) - 2 * E * (o - c)) (hU2x : U * U * x = E * q) :
    x ≠ 0 ∧ d * x = x * d + 1 ∧ E * d = d * E ∧ H * d = d * H ∧
    U⁻¹ * s * U = r ∧ U⁻¹ * x * U = (o + 2 * s + 1) - r * r + 1 ∧
    M * U * M⁻¹ = U + U * s * (o + 1)⁻¹ ∧ M * (U * s) * M⁻¹ = U * s + U ∧
    X = 2⁻¹ * (U + U * s * (o + 1)⁻¹ * M) ∧ DY = X⁻¹ * E ∧
    DX = 2⁻¹ * X⁻¹ * (H + M - 1) ∧ Y = 2⁻¹ * (M - 1 - H) * DY⁻¹ := by
  have : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
  have h2_ne : (2 : W2) ≠ 0 := two_ne_zero
  have hc_comm : ∀ w : W2, w * c = c * w := fun w => by rw [hc]; exact (Algebra.commutes cL w).symm
  have h2i_comm : ∀ w : W2, w * (2 : W2)⁻¹ = (2 : W2)⁻¹ * w := fun w => nat_inv_comm 2 h2_ne w
  let nW : WeylAlgebra L 2 := x0 L * d0 L + x1 L * d1 L
  have hg2_aeval : ∀ p : Polynomial L, g2 (Polynomial.aeval nW p) = Polynomial.aeval N p := by
    intro p; rw [hN_g2, Polynomial.aeval_algHom_apply]
  have hpoly_ne_zero_of_eval0 : ∀ p : Polynomial L, p.eval 0 ≠ 0 → Polynomial.aeval N p ≠ 0 := by
    intro p hp0
    rw [← hg2_aeval p]
    intro hgu
    have hu0 : Polynomial.aeval nW p = 0 := hg2.1 (by change g2 _ = g2 0; rw [hgu, map_zero])
    have hdiff0 : diffRep2 L (Polynomial.aeval nW p) 1 = 0 := by rw [hu0, map_zero]; rfl
    rw [diffRep2_aeval_nW_one] at hdiff0
    exact hp0 (MvPolynomial.C_injective (Fin 2) L (by rw [hdiff0, map_zero]))
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hq0 : q = 0 := by
      have hEq0 : E * q = 0 := by rw [← hU2x, hx0, mul_zero]
      exact (mul_eq_zero.mp hEq0).resolve_left hE_ne
    have hM2s_comm : M * M * s = s * (M * M) := by
      have h0 : M * M * s - s * (M * M) = 0 := by rw [hM2s, hx0, mul_zero]
      exact sub_eq_zero.mp h0
    have hos_comm : o * s = s * o := by
      have h1 : o = M * M - 1 := by rw [hM2]; abel
      rw [h1, sub_mul, mul_sub, one_mul, mul_one, hM2s_comm]
    let A0 : W2 := z + o * o - 2 * c * o + o - 3 * c
    let B0 : W2 := 2 * (o - c)
    have hAB : A0 = B0 * s := by
      have h1 : A0 - B0 * s = 0 := by dsimp only [A0, B0]; rw [← hq0, hq]
      exact sub_eq_zero.mp h1
    have hBs_comm : B0 * s = s * B0 := by
      have h2s : (2 : W2) * s = s * 2 := by noncomm_ring
      calc
        B0 * s = 2 * ((o - c) * s) := by dsimp only [B0]; simp only [mul_assoc]
        _ = 2 * (s * (o - c)) := by rw [sub_mul, mul_sub, hos_comm, ← hc_comm s]; noncomm_ring
        _ = (2 * s) * (o - c) := by simp only [mul_assoc]
        _ = s * B0 := by rw [h2s]; dsimp only [B0]; simp only [mul_assoc]
    have hs2_eq : s * s = o + 1 := by
      have h1 : (o + 1) - s * s = 0 := by
        have hx1 : o - s * s + 1 = (o + 1) - s * s := by abel
        rw [← hx1, ← hx]; exact hx0
      exact (sub_eq_zero.mp h1).symm
    have hpoly_zero : A0 * A0 - B0 * B0 * (o + 1) = 0 := by
      calc
        A0 * A0 - B0 * B0 * (o + 1) = (B0 * s) * (B0 * s) - B0 * B0 * (s * s) := by
          rw [hAB, hs2_eq]
        _ = B0 * (s * B0) * s - B0 * B0 * (s * s) := by simp only [mul_assoc]
        _ = B0 * (B0 * s) * s - B0 * B0 * (s * s) := by rw [← hBs_comm]
        _ = 0 := by noncomm_ring
    let o_poly : Polynomial L := Polynomial.X * (Polynomial.X + 2)
    let A0_poly : Polynomial L :=
      Polynomial.C zL + o_poly * o_poly - 2 * Polynomial.C cL * o_poly + o_poly -
        3 * Polynomial.C cL
    let B0_poly : Polynomial L := 2 * (o_poly - Polynomial.C cL)
    let disc_poly : Polynomial L := A0_poly * A0_poly - B0_poly * B0_poly * (o_poly + 1)
    have hdisc_aeval : Polynomial.aeval N disc_poly = 0 := by
      have h1 : Polynomial.aeval N disc_poly = A0 * A0 - B0 * B0 * (o + 1) := by
        dsimp only [disc_poly, A0_poly, B0_poly, o_poly, A0, B0]
        rw [ho]
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one, Polynomial.aeval_X,
          Polynomial.aeval_C, hc, hz]
      rw [h1, hpoly_zero]
    apply hpoly_ne_zero_of_eval0 disc_poly _ hdisc_aeval
    have hev : disc_poly.eval 0 = (zL - 3 * cL) ^ 2 - 4 * cL ^ 2 := by
      dsimp only [disc_poly, A0_poly, B0_poly, o_poly]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]
      ring
    rw [hev]; exact hdisc_ne
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 : U * U * x = 0 := by rw [hU2x, hq0, mul_zero]
    exact mul_ne_zero (mul_ne_zero hU_ne hU_ne) hx_ne h0
  have hdx : d * x = x * d + 1 := by
    have hxs : x * s = s * x + 2 * x := by
      have hx_eq : x = M * M - s * s := by rw [hx, hM2]; abel
      have h1 : x * s - s * x = M * M * s - s * (M * M) := by rw [hx_eq]; noncomm_ring
      calc x * s = s * x + (x * s - s * x) := by abel
        _ = s * x + 2 * x := by rw [h1, hM2s]
    rw [hd]
    calc
      -(2⁻¹ * s * x⁻¹) * x = -(2⁻¹ * s * (x⁻¹ * x)) := by simp only [mul_assoc, neg_mul]
      _ = -(2⁻¹ * s) := by rw [inv_mul_cancel₀ hx_ne, mul_one]
      _ = -(2⁻¹ * (s * x + 2 * x) * x⁻¹) + 1 := by
            have h2i2 : (2 : W2)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2_ne
            have ht1 : (2 : W2)⁻¹ * (s * x) * x⁻¹ = 2⁻¹ * s := by
              rw [mul_assoc (2⁻¹ : W2) (s * x) x⁻¹, mul_assoc s x x⁻¹, mul_inv_cancel₀ hx_ne, mul_one]
            have ht2 : (2 : W2)⁻¹ * (2 * x) * x⁻¹ = 1 := by
              rw [← mul_assoc (2⁻¹ : W2) 2 x, h2i2, one_mul, mul_inv_cancel₀ hx_ne]
            rw [mul_add, add_mul, ht1, ht2]
            abel
      _ = -(2⁻¹ * (x * s) * x⁻¹) + 1 := by rw [← hxs]
      _ = -((x * 2⁻¹) * s * x⁻¹) + 1 := by rw [h2i_comm x, mul_assoc (2⁻¹ : W2) x s]
      _ = x * -(2⁻¹ * s * x⁻¹) + 1 := by simp only [mul_neg, mul_assoc]
  have hEd : E * d = d * E := by
    have hExi : E * x⁻¹ = x⁻¹ * E := inv_comm_of_comm hEx hx_ne
    rw [hd, mul_neg, neg_mul]; congr 1
    calc
      E * (2⁻¹ * s * x⁻¹) = (E * 2⁻¹) * s * x⁻¹ := by simp only [mul_assoc]
      _ = 2⁻¹ * (E * s) * x⁻¹ := by rw [h2i_comm]; simp only [mul_assoc]
      _ = 2⁻¹ * s * (E * x⁻¹) := by rw [hEs]; simp only [mul_assoc]
      _ = 2⁻¹ * s * x⁻¹ * E := by rw [hExi]; simp only [mul_assoc]
  have hHd : H * d = d * H := by
    have hHxi : H * x⁻¹ = x⁻¹ * H := inv_comm_of_comm hHx hx_ne
    rw [hd, mul_neg, neg_mul]; congr 1
    calc
      H * (2⁻¹ * s * x⁻¹) = (H * 2⁻¹) * s * x⁻¹ := by simp only [mul_assoc]
      _ = 2⁻¹ * (H * s) * x⁻¹ := by rw [h2i_comm]; simp only [mul_assoc]
      _ = 2⁻¹ * s * (H * x⁻¹) := by rw [hHs]; simp only [mul_assoc]
      _ = 2⁻¹ * s * x⁻¹ * H := by rw [hHxi]; simp only [mul_assoc]
  have hUr : U⁻¹ * s * U = r := by
    have hU2r : U * U * r = U * s * U := by
      have h2U2 : (U * U) * (2 : W2) = 2 * (U * U) := by noncomm_ring
      calc
        U * U * r = U * U * (s + 1) - (U * U * 2) * x * q⁻¹ * (o - c) := by
          rw [hr]; noncomm_ring
        _ = U * U * (s + 1) - 2 * (U * U * x) * q⁻¹ * (o - c) := by
          rw [h2U2]; simp only [mul_assoc]
        _ = U * U * (s + 1) - 2 * E * (q * q⁻¹) * (o - c) := by
          rw [hU2x]; simp only [mul_assoc]
        _ = U * U * (s + 1) - 2 * E * (o - c) := by rw [mul_inv_cancel₀ hq_ne, mul_one]
        _ = U * s * U := hUsU.symm
    have hsU : s * U = U * r := by
      apply mul_left_cancel₀ hU_ne
      rw [← mul_assoc, ← hU2r, mul_assoc]
    rw [mul_assoc, hsU, inv_mul_cancel_left₀ hU_ne]
  have hUxU : U⁻¹ * x * U = (o + 2 * s + 1) - r * r + 1 := by
    have hx_eq : x = M * M - s * s := by rw [hx, hM2]; abel
    have hUM2U : U⁻¹ * (M * M) * U = M * M + 1 + 2 * s := by
      rw [mul_assoc, hM2U, inv_mul_cancel_left₀ hU_ne]
    have hUs2U : U⁻¹ * (s * s) * U = r * r := by
      calc
        U⁻¹ * (s * s) * U = (U⁻¹ * s * U) * (U⁻¹ * s * U) := by
          simp only [mul_assoc, mul_inv_cancel_left₀ hU_ne]
        _ = r * r := by rw [hUr]
    calc
      U⁻¹ * x * U = U⁻¹ * (M * M) * U - U⁻¹ * (s * s) * U := by rw [hx_eq]; noncomm_ring
      _ = (M * M + 1 + 2 * s) - r * r := by rw [hUM2U, hUs2U]
      _ = (o + 2 * s + 1) - r * r + 1 := by rw [hM2]; abel
  have hMUM : M * U * M⁻¹ = U + U * s * (o + 1)⁻¹ := by
    have h1 : U * s * (o + 1)⁻¹ = W * M⁻¹ := by
      rw [hUs, ← hM2, mul_inv_rev, ← mul_assoc, mul_assoc W M M⁻¹, mul_inv_cancel₀ hM_ne, mul_one]
    rw [h1, hMU, add_mul, mul_assoc, mul_inv_cancel₀ hM_ne, mul_one]
  have hMUsM : M * (U * s) * M⁻¹ = U * s + U := by
    calc
      M * (U * s) * M⁻¹ = (M * W) * (M * M⁻¹) := by rw [hUs]; simp only [mul_assoc]
      _ = (W * M + U) * 1 := by rw [hMW, mul_inv_cancel₀ hM_ne]
      _ = U * s + U := by rw [mul_one, hUs]
  have hX_rec : X = 2⁻¹ * (U + U * s * (o + 1)⁻¹ * M) := by
    have h1 : U * s * (o + 1)⁻¹ * M = W := by
      rw [hUs, ← hM2, mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel₀ hM_ne, inv_mul_cancel₀ hM_ne, mul_one]
    rw [h1]
    have hUW : U + W = 2 * X := by rw [hU, hW]; noncomm_ring
    rw [hUW, ← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
  have hDY_rec : DY = X⁻¹ * E := by rw [hE, inv_mul_cancel_left₀ hX_ne]
  have hDX_rec : DX = 2⁻¹ * X⁻¹ * (H + M - 1) := by
    have hHM : H + M - 1 = 2 * X * DX := by rw [hH, hM, hN]; noncomm_ring
    have h2X : X⁻¹ * (2 : W2) = 2 * X⁻¹ := by noncomm_ring
    rw [hHM]
    calc
      DX = (2⁻¹ * 2) * (X⁻¹ * X) * DX := by rw [inv_mul_cancel₀ h2_ne, inv_mul_cancel₀ hX_ne]; simp
      _ = 2⁻¹ * (2 * X⁻¹) * X * DX := by simp only [mul_assoc]
      _ = 2⁻¹ * (X⁻¹ * 2) * X * DX := by rw [← h2X]
      _ = 2⁻¹ * X⁻¹ * (2 * X * DX) := by simp only [mul_assoc]
  have hY_rec : Y = 2⁻¹ * (M - 1 - H) * DY⁻¹ := by
    have hHM : M - 1 - H = 2 * Y * DY := by rw [hH, hM, hN]; noncomm_ring
    rw [hHM]
    calc
      Y = (2⁻¹ * 2) * Y * (DY * DY⁻¹) := by
        rw [inv_mul_cancel₀ h2_ne, mul_inv_cancel₀ hDY_ne, one_mul, mul_one]
      _ = 2⁻¹ * (2 * Y * DY) * DY⁻¹ := by simp only [mul_assoc]
  exact ⟨hx_ne, hdx, hEd, hHd, hUr, hUxU, hMUM, hMUsM, hX_rec, hDY_rec, hDX_rec, hY_rec⟩

end ModularSteps

end

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

open OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro K _ _ _ L pL W2 _ _ g2 hg2 g X Y DX DY c z
  have : CharZero L := charZero_fractionRing_mvPolynomial K 2
  have : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
  let q2 : Operators L 2 →+* WeylAlgebra L 2 := RingCon.mk' (ringConGen (WeylRel L 2))
  have hweyl : ∀ {u v : Operators L 2}, WeylRel L 2 u v → g2 (q2 u) = g2 (q2 v) := fun h =>
    congrArg g2 (Quotient.sound' (RingConGen.Rel.of _ _ h))
  have hXY : X * Y = Y * X := by
    simpa only [X, Y, g, q2, map_mul] using hweyl (WeylRel.positions (K := L) (r := 2) 0 1)
  have hDXDY : DX * DY = DY * DX := by
    simpa only [DX, DY, g, q2, map_mul] using hweyl (WeylRel.derivatives (K := L) (r := 2) 0 1)
  have hDXX : DX * X = X * DX + 1 := by
    simpa only [DX, X, g, q2, ↓reduceIte, map_mul, map_add, map_one] using
      hweyl (WeylRel.mixed (K := L) (r := 2) 0 0)
  have hDYY : DY * Y = Y * DY + 1 := by
    simpa only [DY, Y, g, q2, ↓reduceIte, map_mul, map_add, map_one] using
      hweyl (WeylRel.mixed (K := L) (r := 2) 1 1)
  have hDXY : DX * Y = Y * DX := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa only [DX, Y, g, q2, hne, ↓reduceIte, add_zero, map_mul, map_add, map_zero] using
      hweyl (WeylRel.mixed (K := L) (r := 2) 0 1)
  have hDYX : DY * X = X * DY := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simpa only [DY, X, g, q2, hne, ↓reduceIte, add_zero, map_mul, map_add, map_zero] using
      hweyl (WeylRel.mixed (K := L) (r := 2) 1 0)
  -- Scalar independence in L
  let cL : L := pL (MvPolynomial.X 0)
  let zL : L := pL (MvPolynomial.X 1)
  have hpL_inj : Function.Injective pL := IsFractionRing.injective (MvPolynomial (Fin 2) K) L
  have hzc_ne : zL - cL ≠ 0 := by
    intro h0
    have h1 : (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 0 :=
      hpL_inj (by rw [map_sub, map_zero]; exact h0)
    have h2 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h1
    simp at h2
  have hz5c_ne : zL - 5 * cL ≠ 0 := by
    intro h0
    have h1 : (MvPolynomial.X 1 - 5 * MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 0 :=
      hpL_inj (by rw [map_sub, map_mul, map_ofNat, map_zero]; exact h0)
    have h2 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h1
    simp at h2
  have hdisc_ne : (zL - 3 * cL) ^ 2 - 4 * cL ^ 2 ≠ 0 := by
    intro h0
    have h1 : ((MvPolynomial.X 1 - 3 * MvPolynomial.X 0) ^ 2 -
        4 * (MvPolynomial.X 0) ^ 2 : MvPolynomial (Fin 2) K) = 0 :=
      hpL_inj (by simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero]; exact h0)
    have h2 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) h1
    simp at h2
  -- Define target elements
  set N : W2 := X * DX + Y * DY with hN_def
  set a : W2 := 4⁻¹ * N * (N + 3) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ with ha_def
  set b : W2 := 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * c + 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹ with hb_def
  set a1 : W2 := 4⁻¹ * (N + 1) * (N + 4) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 2)⁻¹ * (N + 3)⁻¹ with ha1_def
  set E : W2 := X * DY with hE_def
  set H : W2 := X * DX - Y * DY with hH_def
  set U : W2 := X + a * DY with hU_def
  set W : W2 := X - a * DY with hW_def
  set s : W2 := U⁻¹ * (2 * E * (Y - a * DX) + U * H - U) with hs_def
  set o : W2 := N * (N + 2) with ho_def
  set x : W2 := o - s * s + 1 with hx_def
  set d : W2 := -(2⁻¹ * s * x⁻¹) with hd_def
  set q : W2 := z + o * o - 2 * c * o + o - 3 * c - 2 * (o - c) * s with hq_def
  set r : W2 := s + 1 - 2 * x * q⁻¹ * (o - c) with hr_def
  set M : W2 := N + 1 with hM_def
  -- Basic non-vanishing via diffRep2
  have hne_of_diff : ∀ (u : WeylAlgebra L 2) (f : MvPolynomial (Fin 2) L),
      diffRep2 L u f ≠ 0 → g2 u ≠ 0 := by
    intro u f hfu hgu
    apply hfu
    have hu0 : u = 0 := hg2.1 (by change g2 u = g2 0; rw [hgu, map_zero])
    rw [hu0, map_zero]; rfl
  have hN_g2 : N = g2 (x0 L * d0 L + x1 L * d1 L) := by
    rw [hN_def, map_add, map_mul, map_mul]; rfl
  have hpoly_ne0 : ∀ p : Polynomial L, p.eval 0 ≠ 0 → Polynomial.aeval N p ≠ 0 := by
    intro p hp0
    have h1 : g2 (Polynomial.aeval (x0 L * d0 L + x1 L * d1 L) p) = Polynomial.aeval N p := by
      rw [hN_g2, Polynomial.aeval_algHom_apply]
    rw [← h1]
    apply hne_of_diff _ 1
    rw [diffRep2_aeval_nW_one]
    intro hC; exact hp0 (MvPolynomial.C_injective (Fin 2) L (by rw [hC, map_zero]))
  have hX_ne : X ≠ 0 := hne_of_diff (x0 L) 1 (by rw [diffRep2_x0, mul_one]; exact MvPolynomial.X_ne_zero 0)
  have hDY_ne : DY ≠ 0 := hne_of_diff (d1 L) (MvPolynomial.X 1) (by rw [diffRep2_d1, MvPolynomial.pderiv_X_self]; exact one_ne_zero)
  have hE_ne : E ≠ 0 := by rw [hE_def]; exact mul_ne_zero hX_ne hDY_ne
  have hN_ne : N ≠ 0 := by
    rw [hN_g2]
    exact hne_of_diff _ (MvPolynomial.X 0) (by rw [diffRep2_nW_X0]; exact MvPolynomial.X_ne_zero 0)
  have hN1_ne : N + 1 ≠ 0 := by
    have h1 : N + 1 = Polynomial.aeval N (Polynomial.X + 1 : Polynomial L) := by
      simp only [map_add, Polynomial.aeval_X, map_one]
    rw [h1]; exact hpoly_ne0 _ (by simp)
  have hM_ne : M ≠ 0 := by rw [hM_def]; exact hN1_ne
  have hN2_ne : N + 2 ≠ 0 := by
    have h1 : N + 2 = Polynomial.aeval N (Polynomial.X + 2 : Polynomial L) := by
      simp only [map_add, Polynomial.aeval_X, map_ofNat]
    rw [h1]; exact hpoly_ne0 _ (by norm_num)
  have hN3_ne : N + 3 ≠ 0 := by
    have h1 : N + 3 = Polynomial.aeval N (Polynomial.X + 3 : Polynomial L) := by
      simp only [map_add, Polynomial.aeval_X, map_ofNat]
    rw [h1]; exact hpoly_ne0 _ (by norm_num)
  have hc_comm : ∀ w : W2, w * c = c * w := fun w => (Algebra.commutes cL w).symm
  have hz_comm : ∀ w : W2, w * z = z * w := fun w => (Algebra.commutes zL w).symm
  -- Run modular steps 1 through 6
  rcases step1_NH_comm X Y DX DY N E H M hXY hDXDY hDXX hDYY hDXY hDYX hN_def hE_def hH_def hM_def with
    ⟨hNX, hNY, hXN, hYN, hDXN, hDYN, hNH, hMH, hHX, hHDY, hHE, hEX, hEDY, hEN, hEM,
     hDY_XDX, hDY_YDY⟩
  rcases step2_ab_comm X Y DX DY c z N a b a1 E H M hc_comm hz_comm hN_ne hN1_ne hN2_ne hN3_ne
      ha_def hb_def ha1_def hM_def hNX hNY hXN hYN hDXN hDYN hEN hNH with
    ⟨hXa, hYa, hDXb, hDYb, hDXa, hDYa, hEa, hHa, hMa⟩
  rcases step3_poly_ne_and_ab_ids g2 hg2 cL zL hzc_ne hz5c_ne X DY c z N a b U o M
      rfl rfl rfl rfl hN_g2 hN_ne hN1_ne hN2_ne ha_def hb_def hU_def ho_def hM_def with
    ⟨ha_ne, hb_ne, hU_ne, hab_lin, hab_quad⟩
  rcases step4_build_tau g2 hg2 cL zL X Y DX DY c z N a b a1 E H U M W
      rfl rfl rfl rfl rfl rfl hXY hDXDY hDXX hDYY hDXY hDYX hN_def ha_def hb_def
      hE_def hH_def hU_def hM_def hW_def hN_ne hN1_ne hN2_ne ha_ne hb_ne
      hXa hYa hDXb hDYb hDXa hDYa with
    ⟨τ, hτL, hτX, hτY, hτDX, hτDY, hτ2, hτE, hτH, hτU, hτM, hτW⟩
  rcases step5_schwinger_ids τ X Y DX DY c z N a b E H U s o x q M W hc_comm hz_comm
      hDXDY hDYY hDYX hN_def hE_def hH_def hU_def hW_def hs_def ho_def hx_def hq_def hM_def
      hU_ne hNX hDYN hDY_XDX hDY_YDY hMH hHX hHDY hEX hEDY hEM hXa hEa hHa hMa
      hτU hτM hτW hab_lin hab_quad with
    ⟨hUs, hτs, hM2, hMU, hMW, hM2U, hM2s, hEU, hEs, hEx, hUHU, hHs, hHx, hUsU, hU2x⟩
  rcases step6_final_ids g2 hg2 cL zL hdisc_ne X Y DX DY c z N a E H U s o x d q r M W
      rfl rfl hN_g2 hN_def hE_def hH_def hU_def hW_def ho_def hx_def hd_def hq_def hr_def hM_def
      hX_ne hDY_ne hE_ne hU_ne hM_ne hUs hM2 hMU hMW hM2U hM2s hEs hEx hHs hHx hUsU hU2x with
    ⟨hx_ne, hdx, hEd, hHd, hUr, hUxU, hMUM, hMUsM, hX_rec, hDY_rec, hDX_rec, hY_rec⟩
  exact ⟨τ, N, a, b, E, H, U, s, o, x, d, q, r, M,
    hN_def, ha_def, hb_def, hE_def, hH_def, hU_def, hs_def, ho_def, hx_def, hd_def, hq_def, hr_def, hM_def,
    hτL, hτX, hτY, hτDX, hτDY, hτ2,
    hτE, hτH, hτU, hτs, hτM,
    hE_ne, hU_ne, hx_ne, hM_ne,
    hdx, hEx, hEd,
    hHE, hHx, hHd,
    hEU, hUHU, hU2x,
    hUr, hUxU,
    hM2, hMH,
    hMUM, hMUsM,
    hX_rec, hDY_rec, hDX_rec, hY_rec⟩
