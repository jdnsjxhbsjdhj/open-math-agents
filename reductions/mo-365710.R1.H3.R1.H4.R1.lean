import OMAReductions.R_mo_365710_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Index-2 Weyl splitting and cyclic quadratic descent for the minimal finite W-algebra of sp_4

We reduce `OMA.R_mo_365710_R1_H3_R1.H4` (the Gelfand-Kirillov conjecture for the
6-generator minimal finite W-algebra `M = U(sp_4(K), e_min)`) to four modular hypotheses:
1. `H1`: Existence of a right fraction division ring `DM` of `M` with non-vanishing
   `E, U, A, Q` and algebraic independence of the two central elements `C, Z` over `K`.
2. `H2`: Explicit even-subalgebra Weyl homomorphism `WeylAlgebra (K(t_0, t_1)) 2 →+* DM`
   and exact cyclic quadratic extension relations for `U` inside `DM`.
3. `H3`: Simplicity (injectivity of ring homomorphisms into division rings) for
   `WeylAlgebra L 2` over a characteristic zero field `L`.
4. `H4`: Cyclic quadratic descent from the explicit degree-2 extension `DM = W2 + W2 * U`
   back to `W2 = Frac(WeylAlgebra (K(t_0, t_1)) 2)`.
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H3_R1_H4_R1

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

private lemma isFractionEmbedding_comp_ringEquiv
    {A W D : Type} [Ring A] [DivisionRing W] [DivisionRing D]
    {g : A →+* W} (hg : IsFractionEmbedding g) (e : W ≃+* D) :
    IsFractionEmbedding (e.toRingHom.comp g) := by
  refine ⟨e.injective.comp hg.1, fun x => ?_⟩
  rcases hg.2 (e.symm x) with ⟨a, b, hb, hEq⟩
  refine ⟨a, b, hb, ?_⟩
  have h1 : x = e (g a * (g b)⁻¹) := by
    rw [← hEq, RingEquiv.apply_symm_apply]
  rw [h1, map_mul, map_inv₀]
  rfl

private lemma conj_preserves_range_weyl
    {L W2 DM : Type} [Field L] [DivisionRing W2] [Algebra L W2] [DivisionRing DM]
    (g2 : WeylAlgebra L 2 →ₐ[L] W2) (hg2 : IsFractionEmbedding g2.toRingHom)
    (α : W2 →+* DM) (U : DM) (hU : U ≠ 0)
    (hL : ∀ l : L, ∃ y : W2, U⁻¹ * α (algebraMap L W2 l) * U = α y)
    (hx : ∀ i : Fin 2, ∃ y : W2,
      U⁻¹ * α (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl i)))) * U = α y)
    (hd : ∀ i : Fin 2, ∃ y : W2,
      U⁻¹ * α (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr i)))) * U = α y) :
    ∀ w : W2, ∃ y : W2, U⁻¹ * α w * U = α y := by
  have hmul : ∀ {x1 x2 : DM}, (∃ y, U⁻¹ * x1 * U = α y) → (∃ y, U⁻¹ * x2 * U = α y) →
      ∃ y, U⁻¹ * (x1 * x2) * U = α y := by
    rintro x1 x2 ⟨y1, hy1⟩ ⟨y2, hy2⟩
    refine ⟨y1 * y2, ?_⟩
    rw [map_mul, ← hy1, ← hy2]
    have hUU : U * U⁻¹ = 1 := mul_inv_cancel₀ hU
    calc
      U⁻¹ * (x1 * x2) * U = U⁻¹ * x1 * (U * U⁻¹) * x2 * U := by
        rw [hUU, mul_one]; simp only [mul_assoc]
      _ = (U⁻¹ * x1 * U) * (U⁻¹ * x2 * U) := by simp only [mul_assoc]
  have hadd : ∀ {x1 x2 : DM}, (∃ y, U⁻¹ * x1 * U = α y) → (∃ y, U⁻¹ * x2 * U = α y) →
      ∃ y, U⁻¹ * (x1 + x2) * U = α y := by
    rintro x1 x2 ⟨y1, hy1⟩ ⟨y2, hy2⟩
    exact ⟨y1 + y2, by rw [map_add, ← hy1, ← hy2, mul_add, add_mul]⟩
  have hgen_free : ∀ p : Operators L 2,
      ∃ y : W2, U⁻¹ * α (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) p)) * U = α y := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 l =>
      have h1 : RingCon.mk' (ringConGen (WeylRel L 2)) (algebraMap L (Operators L 2) l) =
          algebraMap L (WeylAlgebra L 2) l := rfl
      have h2 : g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (algebraMap L (Operators L 2) l)) =
          algebraMap L W2 l := by
        rw [h1, g2.commutes]
      rw [h2]
      exact hL l
    | grade1 x =>
      cases x with
      | inl i => exact hx i
      | inr i => exact hd i
    | add p q hp hq =>
      rw [map_add, map_add, map_add]
      exact hadd hp hq
    | mul p q hp hq =>
      rw [map_mul, map_mul, map_mul]
      exact hmul hp hq
  have hgen : ∀ a : WeylAlgebra L 2, ∃ y : W2, U⁻¹ * α (g2 a) * U = α y := by
    intro a
    rcases Quotient.exists_rep a with ⟨p, rfl⟩
    exact hgen_free p
  intro w
  rcases hg2.2 w with ⟨a, b, _, rfl⟩
  change ∃ y : W2, U⁻¹ * α (g2 a * (g2 b)⁻¹) * U = α y
  rcases hgen a with ⟨ya, hya⟩
  rcases hgen b with ⟨yb, hyb⟩
  refine ⟨ya * yb⁻¹, ?_⟩
  rw [map_mul, map_inv₀, map_mul, map_inv₀, ← hya, ← hyb]
  have hinv : (U⁻¹ * α (g2 b) * U)⁻¹ = U⁻¹ * (α (g2 b))⁻¹ * U := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  rw [hinv]
  simp only [mul_assoc, mul_inv_cancel_left₀ hU]

private lemma mem_quad_span_of_gens
    {K W2 DM : Type} [Field K] [DivisionRing W2] [DivisionRing DM] [Algebra K DM]
    {rM : FreeAlgebra K (Fin 6) → FreeAlgebra K (Fin 6) → Prop}
    (ι : (ringConGen rM).Quotient →ₐ[K] DM) (hι : IsFractionEmbedding ι.toRingHom)
    (α : W2 →+* DM) (U : DM) (hU : U ≠ 0) (γ : W2) (hU2 : U * U = α γ)
    (hconj : ∀ w : W2, ∃ y : W2, U⁻¹ * α w * U = α y)
    (hK : ∀ k : K, ∃ w : W2, algebraMap K DM k = α w)
    (hgens : ∀ i : Fin 6, ∃ a b : W2,
      ι (RingCon.mk' (ringConGen rM) (FreeAlgebra.ι K i)) = α a + α b * U) :
    ∀ x : DM, ∃ a b : W2, x = α a + α b * U := by
  classical
  let φ : W2 → W2 := fun w => (hconj w).choose
  have hφ : ∀ w : W2, U⁻¹ * α w * U = α (φ w) := fun w => (hconj w).choose_spec
  have hαU : ∀ w : W2, α w * U = U * α (φ w) := by
    intro w
    calc
      α w * U = (U * U⁻¹) * α w * U := by rw [mul_inv_cancel₀ hU, one_mul]
      _ = U * (U⁻¹ * α w * U) := by simp only [mul_assoc]
      _ = U * α (φ w) := by rw [hφ w]
  have hUα : ∀ w : W2, U * α w = α (γ * φ w * γ⁻¹) * U := by
    intro w
    have h1 : U * α w = (U * U) * (U⁻¹ * α w * U) * (U * U)⁻¹ * U := by
      rw [mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel_left₀ hU, inv_mul_cancel₀ hU, mul_one]
    rw [h1, hU2, hφ w, map_mul, map_mul, map_inv₀]
  have hS_add : ∀ {x y : DM}, (∃ a b : W2, x = α a + α b * U) →
      (∃ a b : W2, y = α a + α b * U) → ∃ a b : W2, x + y = α a + α b * U := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    rw [map_add, map_add, add_mul]
    abel
  have hS_mul : ∀ {x y : DM}, (∃ a b : W2, x = α a + α b * U) →
      (∃ a b : W2, y = α a + α b * U) → ∃ a b : W2, x * y = α a + α b * U := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    refine ⟨a1 * a2 + b1 * (γ * φ b2 * γ⁻¹) * γ, a1 * b2 + b1 * (γ * φ a2 * γ⁻¹), ?_⟩
    have ht1 : α b1 * U * α a2 = α (b1 * (γ * φ a2 * γ⁻¹)) * U := by
      rw [mul_assoc, hUα a2, ← mul_assoc, ← map_mul]
    have ht2 : α b1 * U * (α b2 * U) = α (b1 * (γ * φ b2 * γ⁻¹) * γ) := by
      calc
        α b1 * U * (α b2 * U) = α b1 * (U * α b2) * U := by simp only [mul_assoc]
        _ = α b1 * (α (γ * φ b2 * γ⁻¹) * U) * U := by rw [hUα b2]
        _ = α b1 * α (γ * φ b2 * γ⁻¹) * (U * U) := by simp only [mul_assoc]
        _ = α (b1 * (γ * φ b2 * γ⁻¹) * γ) := by rw [hU2]; simp only [map_mul, map_inv₀]
    have ht3 : α a1 * (α b2 * U) = α (a1 * b2) * U := by rw [← mul_assoc, ← map_mul]
    rw [add_mul, mul_add, mul_add, ht1, ht2, ht3, ← map_mul (f := α) a1 a2,
        map_add, map_add, add_mul]
    abel
  have hS_inv : ∀ {x : DM}, (∃ a b : W2, x = α a + α b * U) →
      ∃ a b : W2, x⁻¹ = α a + α b * U := by
    rintro x ⟨a, b, rfl⟩
    by_cases hb : b = 0
    · subst hb
      refine ⟨a⁻¹, 0, ?_⟩
      simp only [map_zero, zero_mul, add_zero, map_inv₀]
    · by_cases hx0 : α a + α b * U = 0
      · refine ⟨0, 0, ?_⟩
        rw [hx0, inv_zero, map_zero, zero_mul, add_zero]
      · set w : W2 := b⁻¹ * a
        have hfac : α a + α b * U = α b * (α w + U) := by
          rw [mul_add, ← map_mul, mul_inv_cancel_left₀ hb]
        have hwU_ne : α w + U ≠ 0 := by
          intro h0
          apply hx0
          rw [hfac, h0, mul_zero]
        by_cases hconj0 : U - α (φ w) = 0
        · have hUeq : U = α (φ w) := sub_eq_zero.mp hconj0
          have hsum : α a + α b * U = α (a + b * φ w) := by
            rw [hUeq, map_add, map_mul]
          refine ⟨(a + b * φ w)⁻¹, 0, ?_⟩
          rw [hsum, map_inv₀, map_zero, zero_mul, add_zero]
        · have hprod : (α w + U) * (U - α (φ w)) = α (γ - w * φ w) := by
            rw [add_mul, mul_sub, mul_sub, hαU w, hU2, map_sub, map_mul (f := α) w (φ w)]
            abel
          have hαden : α (γ - w * φ w) ≠ 0 := by
            rw [← hprod]
            exact mul_ne_zero hwU_ne hconj0
          have hinv_wU : (α w + U)⁻¹ = (U - α (φ w)) * α (γ - w * φ w)⁻¹ := by
            apply mul_left_cancel₀ hwU_ne
            rw [mul_inv_cancel₀ hwU_ne, ← mul_assoc, hprod, map_inv₀, mul_inv_cancel₀ hαden]
          have hS_inv_wU : ∃ a1 b1 : W2, (α w + U)⁻¹ = α a1 + α b1 * U := by
            rw [hinv_wU]
            apply hS_mul
            · exact ⟨-(φ w), 1, by rw [map_neg, map_one, one_mul]; abel⟩
            · exact ⟨(γ - w * φ w)⁻¹, 0, by rw [map_zero, zero_mul, add_zero]⟩
          rw [hfac, mul_inv_rev]
          exact hS_mul hS_inv_wU ⟨b⁻¹, 0, by rw [map_inv₀, map_zero, zero_mul, add_zero]⟩
  have hS_free : ∀ p : FreeAlgebra K (Fin 6),
      ∃ a b : W2, ι (RingCon.mk' (ringConGen rM) p) = α a + α b * U := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 k =>
      rcases hK k with ⟨w, hw⟩
      have h1 : RingCon.mk' (ringConGen rM) (algebraMap K (FreeAlgebra K (Fin 6)) k) =
          algebraMap K (ringConGen rM).Quotient k := rfl
      refine ⟨w, 0, ?_⟩
      rw [h1, ι.commutes, hw, map_zero, zero_mul, add_zero]
    | grade1 i => exact hgens i
    | add p q hp hq =>
      rw [map_add, map_add]
      exact hS_add hp hq
    | mul p q hp hq =>
      rw [map_mul, map_mul]
      exact hS_mul hp hq
  have hS_algM : ∀ m : (ringConGen rM).Quotient, ∃ a b : W2, ι m = α a + α b * U := by
    intro m
    rcases Quotient.exists_rep m with ⟨p, rfl⟩
    exact hS_free p
  intro x
  rcases hι.2 x with ⟨a, b, _, rfl⟩
  exact hS_mul (hS_algM a) (hS_inv (hS_algM b))

/-- Existence of a right fraction division ring of `M` with non-vanishing `E, U, A, Q`
and algebraic independence of the central generators `C, Z` over `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let ιM := FreeAlgebra.ι K (X := Fin 6)
    let rM : FreeAlgebra K (Fin 6) → FreeAlgebra K (Fin 6) → Prop := fun a b =>
      (∃ i : Fin 6, a = ιM 5 * ιM i ∧ b = ιM i * ιM 5) ∨
      (a = ιM 2 * ιM 0 ∧ b = ιM 0 * ιM 2 + 2 * ιM 0) ∨
      (a = ιM 2 * ιM 1 ∧ b = ιM 1 * ιM 2 - 2 * ιM 1) ∨
      (a = ιM 0 * ιM 1 ∧ b = ιM 1 * ιM 0 + ιM 2) ∨
      (a = ιM 2 * ιM 3 ∧ b = ιM 3 * ιM 2 + ιM 3) ∨
      (a = ιM 2 * ιM 4 ∧ b = ιM 4 * ιM 2 - ιM 4) ∨
      (a = ιM 0 * ιM 3 ∧ b = ιM 3 * ιM 0) ∨
      (a = ιM 0 * ιM 4 ∧ b = ιM 4 * ιM 0 + ιM 3) ∨
      (a = ιM 1 * ιM 3 ∧ b = ιM 3 * ιM 1 + ιM 4) ∨
      (a = ιM 1 * ιM 4 ∧ b = ιM 4 * ιM 1) ∨
      (a = ιM 3 * ιM 4 ∧ b = ιM 4 * ιM 3 + 2 * (ιM 0 * ιM 1 + ιM 1 * ιM 0) + ιM 2 * ιM 2 - ιM 5)
    let M := (ringConGen rM).Quotient
    ∃ (DM : Type) (_ : DivisionRing DM) (_ : Algebra K DM) (ι : M →ₐ[K] DM),
      IsFractionEmbedding ι.toRingHom ∧
      let g := fun i => ι (RingCon.mk' (ringConGen rM) (ιM i))
      let E := g 0; let F := g 1; let H := g 2; let U := g 3; let V := g 4; let C := g 5
      let Ω := 2 * (E * F + F * E) + H * H
      let s := U⁻¹ * (2 * E * V + U * H - U)
      let A := Ω - s * s + 1
      let Z := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V - Ω * Ω + 2 * C * Ω + Ω + C
      let Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
      E ≠ 0 ∧ U ≠ 0 ∧ A ≠ 0 ∧ Q ≠ 0 ∧
      ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
        ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) ≠ 0

/-- Explicit even-subalgebra Weyl homomorphism `WeylAlgebra (K(t_0, t_1)) 2 →+* DM`
and cyclic quadratic extension relations for `U` inside `DM = Frac(M)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (DM : Type) [DivisionRing DM] [Algebra K DM] (E F H U V C : DM),
    C * E = E * C → C * F = F * C → C * H = H * C → C * U = U * C → C * V = V * C →
    H * E = E * H + 2 * E → H * F = F * H - 2 * F → E * F = F * E + H →
    H * U = U * H + U → H * V = V * H - V →
    E * U = U * E → E * V = V * E + U → F * U = U * F + V → F * V = V * F →
    U * V = V * U + 2 * (E * F + F * E) + H * H - C →
    let L := FractionRing (MvPolynomial (Fin 2) K)
    let Ω := 2 * (E * F + F * E) + H * H
    let s := U⁻¹ * (2 * E * V + U * H - U)
    let A := Ω - s * s + 1
    let Z := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V - Ω * Ω + 2 * C * Ω + Ω + C
    let Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
    E ≠ 0 → U ≠ 0 → A ≠ 0 → Q ≠ 0 →
    (∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
      ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) ≠ 0) →
    let qW := RingCon.mk' (ringConGen (WeylRel L 2))
    let aL := algebraMap L (WeylAlgebra L 2)
    let pL := algebraMap (MvPolynomial (Fin 2) K) L
    ∃ (Φ : WeylAlgebra L 2 →+* DM),
      (∀ k : K, Φ (aL (pL (MvPolynomial.C k))) = algebraMap K DM k) ∧
      Φ (aL (pL (MvPolynomial.X 0))) = C ∧ Φ (aL (pL (MvPolynomial.X 1))) = Z ∧
      Φ (qW (FreeAlgebra.ι L (.inl 0))) = E ∧
      Φ (qW (FreeAlgebra.ι L (.inr 0))) = (2 : DM)⁻¹ * H * E⁻¹ ∧
      Φ (qW (FreeAlgebra.ι L (.inl 1))) = A ∧
      Φ (qW (FreeAlgebra.ι L (.inr 1))) = -((2 : DM)⁻¹ * s * A⁻¹) ∧
      (∀ l : L, U⁻¹ * Φ (aL l) * U = Φ (aL l)) ∧
      U * U * A = E * Q ∧ U⁻¹ * E * U = E ∧ U⁻¹ * H * U = H + 1 ∧
      U⁻¹ * s * U = s + 1 - 2 * A * Q⁻¹ * (Ω - C) ∧
      U⁻¹ * A * U = (Ω + 2 * s + 1) - (U⁻¹ * s * U) * (U⁻¹ * s * U) + 1

/-- Simplicity of the 2nd Weyl algebra over a characteristic zero field: every ring
homomorphism into a division ring is injective. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (D : Type) [DivisionRing D]
    (Φ : WeylAlgebra L 2 →+* D), Function.Injective Φ

/-- Cyclic quadratic descent: the explicit degree-2 cyclic division-ring extension
`DM = W2 + W2 * U` with `U^2 = x_0 * Q * x_1^-1` and explicit conjugation on `W2`
is K-isomorphic to `W2 = Frac(WeylAlgebra (K(t_0, t_1)) 2)`. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    let L := FractionRing (MvPolynomial (Fin 2) K)
    ∀ (W2 : Type) [DivisionRing W2] [Algebra L W2] (g2 : WeylAlgebra L 2 →ₐ[L] W2),
      IsFractionEmbedding g2.toRingHom →
      ∀ (DM : Type) [DivisionRing DM] [Algebra K DM] (α : W2 →+* DM) (U : DM),
        U ≠ 0 →
        (∀ k : K, α (algebraMap L W2
          (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.C k))) = algebraMap K DM k) →
        (∀ x : DM, ∃ a b : W2, x = α a + α b * U) →
        let qW := RingCon.mk' (ringConGen (WeylRel L 2))
        let x0 := g2 (qW (FreeAlgebra.ι L (.inl 0)))
        let d0 := g2 (qW (FreeAlgebra.ι L (.inr 0)))
        let x1 := g2 (qW (FreeAlgebra.ι L (.inl 1)))
        let d1 := g2 (qW (FreeAlgebra.ι L (.inr 1)))
        let hW := 2 * d0 * x0
        let sW := -(2 * d1 * x1)
        let cW := algebraMap L W2 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 0))
        let zW := algebraMap L W2 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 1))
        let omW := x1 + sW * sW - 1
        let qW2 := zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW
        let s1 := sW + 1 - 2 * x1 * qW2⁻¹ * (omW - cW)
        (∀ l : L, U⁻¹ * α (algebraMap L W2 l) * U = α (algebraMap L W2 l)) →
        U * U * α x1 = α (x0 * qW2) →
        U⁻¹ * α x0 * U = α x0 →
        U⁻¹ * α hW * U = α (hW + 1) →
        U⁻¹ * α sW * U = α s1 →
        U⁻¹ * α x1 * U = α ((omW + 2 * sW + 1) - s1 * s1 + 1) →
        ∃ (e : DM ≃+* W2), ∀ k : K,
          e (algebraMap K DM k) =
            algebraMap L W2 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.C k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_365710_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 K _ _ _ L ιM rM M W2 _ _ g2 hg2
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K 2
  rcases h1 K with ⟨DM, instDivDM, instAlgDM, ι, hι, hE, hU, hA, hQ, hCZ⟩
  let _ : DivisionRing DM := instDivDM
  let _ : Algebra K DM := instAlgDM
  set g := fun i : Fin 6 => ι (RingCon.mk' (ringConGen rM) (ιM i))
  set E := g 0
  set F := g 1
  set H := g 2
  set U := g 3
  set V := g 4
  set C := g 5
  set Ω := 2 * (E * F + F * E) + H * H
  set s := U⁻¹ * (2 * E * V + U * H - U)
  set A := Ω - s * s + 1
  set Z := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V - Ω * Ω + 2 * C * Ω + Ω + C
  set Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
  have hrel : ∀ {a b : FreeAlgebra K (Fin 6)}, rM a b →
      ι (RingCon.mk' (ringConGen rM) a) = ι (RingCon.mk' (ringConGen rM) b) := fun hr =>
    congrArg ι (Quotient.sound' (RingConGen.Rel.of _ _ hr))
  have hCE : C * E = E * C := by
    simpa only [E, C, g, map_mul] using hrel (Or.inl ⟨0, rfl, rfl⟩)
  have hCF : C * F = F * C := by
    simpa only [F, C, g, map_mul] using hrel (Or.inl ⟨1, rfl, rfl⟩)
  have hCH : C * H = H * C := by
    simpa only [H, C, g, map_mul] using hrel (Or.inl ⟨2, rfl, rfl⟩)
  have hCU : C * U = U * C := by
    simpa only [U, C, g, map_mul] using hrel (Or.inl ⟨3, rfl, rfl⟩)
  have hCV : C * V = V * C := by
    simpa only [V, C, g, map_mul] using hrel (Or.inl ⟨4, rfl, rfl⟩)
  have hHE : H * E = E * H + 2 * E := by
    simpa only [E, H, g, map_mul, map_add, map_ofNat] using hrel (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hHF : H * F = F * H - 2 * F := by
    simpa only [F, H, g, map_mul, map_sub, map_ofNat] using
      hrel (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hEF_rel : E * F = F * E + H := by
    simpa only [E, F, H, g, map_mul, map_add] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hHU : H * U = U * H + U := by
    simpa only [H, U, g, map_mul, map_add] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hHV : H * V = V * H - V := by
    simpa only [H, V, g, map_mul, map_sub] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hEU : E * U = U * E := by
    simpa only [E, U, g, map_mul] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have hEV : E * V = V * E + U := by
    simpa only [E, U, V, g, map_mul, map_add] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  have hFU : F * U = U * F + V := by
    simpa only [F, U, V, g, map_mul, map_add] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
  have hFV : F * V = V * F := by
    simpa only [F, V, g, map_mul] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
  have hUV : U * V = V * U + 2 * (E * F + F * E) + H * H - C := by
    simpa only [E, F, H, U, V, C, g, map_mul, map_add, map_sub, map_ofNat] using
      hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
  rcases h2 K DM E F H U V C hCE hCF hCH hCU hCV hHE hHF hEF_rel hHU hHV hEU hEV hFU hFV hUV
      hE hU hA hQ hCZ with
    ⟨Φ, hΦK, hΦX0, hΦX1, hΦx0, hΦd0, hΦx1, hΦd1, hUL, hU2A, hUE, hUH, hUs, hUA⟩
  have hΦ_inj : Function.Injective Φ := h3 L DM Φ
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 hΦ_inj with ⟨α, hα⟩
  set qW := RingCon.mk' (ringConGen (WeylRel L 2))
  set x0 := g2 (qW (FreeAlgebra.ι L (.inl 0)))
  set d0 := g2 (qW (FreeAlgebra.ι L (.inr 0)))
  set x1 := g2 (qW (FreeAlgebra.ι L (.inl 1)))
  set d1 := g2 (qW (FreeAlgebra.ι L (.inr 1)))
  set hW := 2 * d0 * x0
  set sW := -(2 * d1 * x1)
  set cW := algebraMap L W2 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 0))
  set zW := algebraMap L W2 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 1))
  set omW := x1 + sW * sW - 1
  set qW2 := zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW
  set s1 := sW + 1 - 2 * x1 * qW2⁻¹ * (omW - cW)
  have _ : CharZero DM := charZero_of_injective_algebraMap (algebraMap K DM).injective
  have h2_ne_DM : (2 : DM) ≠ 0 := two_ne_zero
  have hα' : ∀ a : WeylAlgebra L 2, α (g2 a) = Φ a := fun a => hα a
  have hα_L : ∀ l : L, α (algebraMap L W2 l) = Φ (algebraMap L (WeylAlgebra L 2) l) := by
    intro l
    rw [← g2.commutes l, hα']
  have hαK : ∀ k : K, α (algebraMap L W2
      (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.C k))) = algebraMap K DM k := by
    intro k
    rw [hα_L, hΦK k]
  have hαx0 : α x0 = E := by rw [hα', hΦx0]
  have hαd0 : α d0 = (2 : DM)⁻¹ * H * E⁻¹ := by rw [hα', hΦd0]
  have hαx1 : α x1 = A := by rw [hα', hΦx1]
  have hαd1 : α d1 = -((2 : DM)⁻¹ * s * A⁻¹) := by rw [hα', hΦd1]
  have hαcW : α cW = C := by rw [hα_L, hΦX0]
  have hαzW : α zW = Z := by rw [hα_L, hΦX1]
  have hαhW : α hW = H := by
    simp only [hW, map_mul, map_ofNat, hαd0, hαx0]
    rw [← mul_assoc (2 : DM), ← mul_assoc (2 : DM), mul_inv_cancel₀ h2_ne_DM, one_mul,
        mul_assoc H E⁻¹ E, inv_mul_cancel₀ hE, mul_one]
  have hαsW : α sW = s := by
    simp only [sW, map_neg, map_mul, map_ofNat, hαd1, hαx1, mul_neg, neg_mul, neg_neg]
    rw [← mul_assoc (2 : DM), ← mul_assoc (2 : DM), mul_inv_cancel₀ h2_ne_DM, one_mul,
        mul_assoc s A⁻¹ A, inv_mul_cancel₀ hA, mul_one]
  have hαomW : α omW = Ω := by
    simp only [omW, map_sub, map_add, map_mul, map_one, hαx1, hαsW, A]
    abel
  have hαqW2 : α qW2 = Q := by
    simp only [qW2, Q, map_add, map_sub, map_mul, map_ofNat, hαzW, hαomW, hαcW, hαsW]
  have hαs1 : α s1 = U⁻¹ * s * U := by
    rw [hUs]
    simp only [s1, map_sub, map_add, map_mul, map_inv₀, map_one, map_ofNat,
      hαsW, hαx1, hαqW2, hαomW, hαcW]
    rfl
  have hU_L : ∀ l : L, U⁻¹ * α (algebraMap L W2 l) * U = α (algebraMap L W2 l) := by
    intro l
    rw [hα_L, hUL l]
  have hU2x1 : U * U * α x1 = α (x0 * qW2) := by
    rw [hαx1, map_mul, hαx0, hαqW2, hU2A]
  have hUx0 : U⁻¹ * α x0 * U = α x0 := by rw [hαx0, hUE]
  have hUhW : U⁻¹ * α hW * U = α (hW + 1) := by rw [hαhW, map_add, map_one, hαhW, hUH]
  have hUsW : U⁻¹ * α sW * U = α s1 := by rw [hαsW, hαs1]
  have hUx1 : U⁻¹ * α x1 * U = α ((omW + 2 * sW + 1) - s1 * s1 + 1) := by
    rw [hαx1, hUA]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, hαomW, hαsW, hαs1]
    rfl
  have h2comm : U⁻¹ * (2 : DM)⁻¹ * U = (2 : DM)⁻¹ := by
    have h2U : (2 : DM) * U = U * 2 := by noncomm_ring
    have : (2 : DM)⁻¹ * U = U * (2 : DM)⁻¹ := by
      apply mul_left_cancel₀ h2_ne_DM
      rw [← mul_assoc (2 : DM) (2 : DM)⁻¹ U, mul_inv_cancel₀ h2_ne_DM, one_mul,
          ← mul_assoc (2 : DM) U (2 : DM)⁻¹, h2U, mul_assoc U (2 : DM) (2 : DM)⁻¹,
          mul_inv_cancel₀ h2_ne_DM, mul_one]
    rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]
  have hUd0 : ∃ y : W2, U⁻¹ * α d0 * U = α y := by
    refine ⟨(2 : W2)⁻¹ * (hW + 1) * x0⁻¹, ?_⟩
    rw [hαd0, map_mul, map_mul, map_inv₀, map_inv₀, map_ofNat, map_add, map_one, hαhW, hαx0]
    have hUEinv : U⁻¹ * E⁻¹ * U = E⁻¹ := by
      have h1 : (U⁻¹ * E * U)⁻¹ = U⁻¹ * E⁻¹ * U := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      rw [← h1, hUE]
    calc
      U⁻¹ * ((2 : DM)⁻¹ * H * E⁻¹) * U
          = (U⁻¹ * (2 : DM)⁻¹ * U) * (U⁻¹ * H * U) * (U⁻¹ * E⁻¹ * U) := by
            simp only [mul_assoc, mul_inv_cancel_left₀ hU]
      _ = (2 : DM)⁻¹ * (H + 1) * E⁻¹ := by rw [h2comm, hUH, hUEinv]
  have hUd1 : ∃ y : W2, U⁻¹ * α d1 * U = α y := by
    set A' := (omW + 2 * sW + 1) - s1 * s1 + 1
    refine ⟨-((2 : W2)⁻¹ * s1 * A'⁻¹), ?_⟩
    have hαA' : α A' = U⁻¹ * A * U := by rw [← hαx1, hUx1]
    have hUAinv : U⁻¹ * A⁻¹ * U = (U⁻¹ * A * U)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    rw [hαd1, map_neg, map_mul, map_mul, map_inv₀, map_inv₀, map_ofNat, hαs1, hαA', ← hUAinv]
    rw [mul_neg, neg_mul]
    congr 1
    calc
      U⁻¹ * ((2 : DM)⁻¹ * s * A⁻¹) * U
          = (U⁻¹ * (2 : DM)⁻¹ * U) * (U⁻¹ * s * U) * (U⁻¹ * A⁻¹ * U) := by
            simp only [mul_assoc, mul_inv_cancel_left₀ hU]
      _ = (2 : DM)⁻¹ * (U⁻¹ * s * U) * (U⁻¹ * A⁻¹ * U) := by rw [h2comm]
  have hconj : ∀ w : W2, ∃ y : W2, U⁻¹ * α w * U = α y := by
    apply conj_preserves_range_weyl g2 hg2 α U hU
    · intro l; exact ⟨algebraMap L W2 l, hU_L l⟩
    · intro i
      fin_cases i
      · exact ⟨x0, hUx0⟩
      · exact ⟨_, hUx1⟩
    · intro i
      fin_cases i
      · exact hUd0
      · exact hUd1
  have hU2 : U * U = α (x0 * qW2 * x1⁻¹) := by
    rw [map_mul, map_inv₀, ← hU2x1, mul_assoc, hαx1, mul_inv_cancel₀ hA, mul_one]
  have hF_in : ∃ w : W2, F = α w := by
    refine ⟨(4 : W2)⁻¹ * x0⁻¹ * (omW - hW * hW + 2 * hW), ?_⟩
    have h4E : 4 * E * F = Ω - H * H + 2 * H := by
      have hFE : F * E = E * F - H := eq_sub_of_add_eq hEF_rel.symm
      have h2E : (2 : DM) * (E * F + (E * F - H)) = 4 * E * F - 2 * H := by noncomm_ring
      have hOm : Ω = 4 * E * F + H * H - 2 * H := by
        dsimp only [Ω]; rw [hFE, h2E]; abel
      rw [hOm]; abel
    have h4ne : (4 : DM) ≠ 0 := by norm_num
    rw [map_mul, map_mul, map_inv₀, map_inv₀, map_ofNat, hαx0]
    simp only [map_add, map_sub, map_mul, map_ofNat, hαomW, hαhW]
    rw [← h4E]
    have h4comm : E * (4 : DM) = (4 : DM) * E := by noncomm_ring
    calc
      F = (4 : DM)⁻¹ * (E⁻¹ * (E * (4 * F))) := by
        rw [inv_mul_cancel_left₀ hE, inv_mul_cancel_left₀ h4ne]
      _ = (4 : DM)⁻¹ * E⁻¹ * (4 * E * F) := by
        rw [← mul_assoc (4 : DM)⁻¹ E⁻¹, ← mul_assoc E (4 : DM) F, h4comm]
  have hV_in : ∃ a b : W2, V = α a + α b * U := by
    have hShat : U * s = 2 * E * V + U * H - U := by
      simp only [s, mul_inv_cancel_left₀ hU]
    have h2EV : 2 * E * V = U * (s - H + 1) := by
      rw [mul_add, mul_sub, mul_one, hShat]; abel
    have hEV : V = (2 : DM)⁻¹ * E⁻¹ * (U * (s - H + 1)) := by
      apply mul_left_cancel₀ h2_ne_DM
      apply mul_left_cancel₀ hE
      rw [← mul_assoc E (2 : DM) V]
      have hE2 : E * (2 : DM) = (2 : DM) * E := by noncomm_ring
      rw [hE2, h2EV, mul_assoc (2 : DM)⁻¹ E⁻¹, mul_inv_cancel_left₀ h2_ne_DM,
          mul_inv_cancel_left₀ hE]
    rcases hconj (sW - hW + 1) with ⟨y, hy⟩
    have hUcomm : U * α (sW - hW + 1) = α ((x0 * qW2 * x1⁻¹) * y * (x0 * qW2 * x1⁻¹)⁻¹) * U := by
      have h1 : U * α (sW - hW + 1) =
          (U * U) * (U⁻¹ * α (sW - hW + 1) * U) * (U * U)⁻¹ * U := by
        rw [mul_inv_rev]
        simp only [mul_assoc, mul_inv_cancel_left₀ hU, inv_mul_cancel₀ hU, mul_one]
      rw [h1, hU2, hy]
      simp only [map_mul, map_inv₀]
    refine ⟨0, (2 : W2)⁻¹ * x0⁻¹ * ((x0 * qW2 * x1⁻¹) * y * (x0 * qW2 * x1⁻¹)⁻¹), ?_⟩
    rw [map_zero, zero_add, hEV]
    have hsh : s - H + 1 = α (sW - hW + 1) := by
      simp only [map_add, map_sub, map_one, hαsW, hαhW]
    rw [hsh, hUcomm]
    simp only [map_mul, map_inv₀, map_ofNat, hαx0, mul_assoc]
  have hspan : ∀ x : DM, ∃ a b : W2, x = α a + α b * U := by
    exact mem_quad_span_of_gens (rM := rM) ι hι α U hU (x0 * qW2 * x1⁻¹) hU2 hconj
      (fun k => ⟨algebraMap L W2 (algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.C k)),
        (hαK k).symm⟩)
      (fun i => by
        fin_cases i
        · exact ⟨x0, 0, by change E = _; rw [hαx0, map_zero, zero_mul, add_zero]⟩
        · rcases hF_in with ⟨w, hw⟩
          exact ⟨w, 0, by change F = _; rw [← hw, map_zero, zero_mul, add_zero]⟩
        · exact ⟨hW, 0, by change H = _; rw [hαhW, map_zero, zero_mul, add_zero]⟩
        · exact ⟨0, 1, by change U = _; rw [map_zero, zero_add, map_one, one_mul]⟩
        · exact hV_in
        · exact ⟨cW, 0, by change C = _; rw [hαcW, map_zero, zero_mul, add_zero]⟩)
  rcases h4 K W2 g2 hg2 DM α U hU hαK hspan hU_L hU2x1 hUx0 hUhW hUsW hUx1 with ⟨e, he⟩
  refine ⟨e.toRingHom.comp ι.toRingHom, isFractionEmbedding_comp_ringEquiv hι e, ?_⟩
  intro k
  change e (ι (algebraMap K M k)) = _
  rw [ι.commutes k]
  exact he k

end OMA.R_mo_365710_R1_H3_R1_H4_R1
