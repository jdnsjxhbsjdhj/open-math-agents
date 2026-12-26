import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Schwinger-involution fixed-field reduction of the rank-2 Gelfand-Kirillov conjecture.

We reduce OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 (existence of two commuting Weyl pairs
generating the skew-Laurent division ring D = Frac(U(sp_4, e_min))) to the noncommutative
Noether problem for an explicit involution tau on W2 = Frac(WeylAlgebra (K(c, z)) 2):
  N = X * DX + Y * DY,
  a(N) = (1/4) * N * (N + 3) - (1/2) * c + (1/4) * (z - c) * (N + 1)^-1 * (N + 2)^-1,
  tau(X) = a(N) * DY, tau(Y) = -a(N) * DX, tau(DX) = -a(N - 1)^-1 * Y, tau(DY) = a(N - 1)^-1 * X.

Specifically, we construct an L-isomorphism Psi : D -> W2^tau onto the fixed division ring of tau,
via the Schwinger realization E = X*DY, F = Y*DX, H = X*DX - Y*DY, U = X + a(N)*DY, V = Y - a(N)*DX,
and reduce H3 to three modular hypotheses:
1. H1: Existence of a right fraction division ring and simplicity for WeylAlgebra L 2.
2. H2: Existence and algebraic identities of the Schwinger involution tau and generators inside W2.
3. H3: The fixed division ring W2^tau is generated over L = K(c, z) by two commuting Weyl pairs.
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1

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

private lemma weyl_frac_dual_conj {L W D1 D2 : Type} {r : ℕ}
    [Field L] [DivisionRing W] [Algebra L W] [DivisionRing D1] [DivisionRing D2]
    (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (α1 : W →+* D1) (α2 : W →+* D2)
    (u1 : D1) (hu1 : u1 ≠ 0) (u2 : D2) (hu2 : u2 ≠ 0)
    (hL : ∀ l : L, ∃ y : W,
      u1⁻¹ * α1 (algebraMap L W l) * u1 = α1 y ∧ u2⁻¹ * α2 (algebraMap L W l) * u2 = α2 y)
    (hx : ∀ i : Fin r, ∃ y : W,
      u1⁻¹ * α1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) * u1 = α1 y ∧
      u2⁻¹ * α2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) * u2 = α2 y)
    (hd : ∀ i : Fin r, ∃ y : W,
      u1⁻¹ * α1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) * u1 = α1 y ∧
      u2⁻¹ * α2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) * u2 = α2 y) :
    ∀ w : W, ∃ y : W, u1⁻¹ * α1 w * u1 = α1 y ∧ u2⁻¹ * α2 w * u2 = α2 y := by
  let S : Subring W :=
    { carrier := {w : W | ∃ y : W, u1⁻¹ * α1 w * u1 = α1 y ∧ u2⁻¹ * α2 w * u2 = α2 y}
      mul_mem' := by
        rintro a b ⟨ya, ha1, ha2⟩ ⟨yb, hb1, hb2⟩
        refine ⟨ya * yb, ?_, ?_⟩
        · rw [map_mul, map_mul, ← ha1, ← hb1]
          simp only [mul_assoc, mul_inv_cancel_left₀ hu1]
        · rw [map_mul, map_mul, ← ha2, ← hb2]
          simp only [mul_assoc, mul_inv_cancel_left₀ hu2]
      one_mem' := ⟨1, by rw [map_one, mul_one, inv_mul_cancel₀ hu1],
        by rw [map_one, mul_one, inv_mul_cancel₀ hu2]⟩
      add_mem' := by
        rintro a b ⟨ya, ha1, ha2⟩ ⟨yb, hb1, hb2⟩
        exact ⟨ya + yb, by rw [map_add, map_add, mul_add, add_mul, ha1, hb1],
          by rw [map_add, map_add, mul_add, add_mul, ha2, hb2]⟩
      zero_mem' := ⟨0, by rw [map_zero, mul_zero, zero_mul],
        by rw [map_zero, mul_zero, zero_mul]⟩
      neg_mem' := by
        rintro a ⟨ya, ha1, ha2⟩
        exact ⟨-ya, by rw [map_neg, map_neg, mul_neg, neg_mul, ha1],
          by rw [map_neg, map_neg, mul_neg, neg_mul, ha2]⟩ }
  have hSinv : ∀ w ∈ S, w⁻¹ ∈ S := by
    rintro w ⟨y, hy1, hy2⟩
    refine ⟨y⁻¹, ?_, ?_⟩
    · have h1 : (u1⁻¹ * α1 w * u1)⁻¹ = u1⁻¹ * (α1 w)⁻¹ * u1 := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      rw [map_inv₀, map_inv₀, ← hy1, h1]
    · have h2 : (u2⁻¹ * α2 w * u2)⁻¹ = u2⁻¹ * (α2 w)⁻¹ * u2 := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      rw [map_inv₀, map_inv₀, ← hy2, h2]
  exact weyl_frac_mem_subring g hg (RingHom.id W) S hSinv hL hx hd

private lemma quad_span_subring
    {A B : Type} [DivisionRing A] [DivisionRing B]
    (α : A →+* B) (u : B) (hu : u ≠ 0) (γ : A) (hu2 : u * u = α γ)
    (hconj : ∀ a : A, ∃ b : A, u⁻¹ * α a * u = α b) :
    ∃ S : Subring B,
      (∀ x ∈ S, x⁻¹ ∈ S) ∧
      (∀ x : B, x ∈ S ↔ ∃ a b : A, x = α a + α b * u) := by
  classical
  let φ : A → A := fun w => (hconj w).choose
  have hφ : ∀ w : A, u⁻¹ * α w * u = α (φ w) := fun w => (hconj w).choose_spec
  have hαu : ∀ w : A, α w * u = u * α (φ w) := by
    intro w
    calc
      α w * u = (u * u⁻¹) * α w * u := by rw [mul_inv_cancel₀ hu, one_mul]
      _ = u * (u⁻¹ * α w * u) := by simp only [mul_assoc]
      _ = u * α (φ w) := by rw [hφ w]
  have huα : ∀ w : A, u * α w = α (γ * φ w * γ⁻¹) * u := by
    intro w
    have h1 : u * α w = (u * u) * (u⁻¹ * α w * u) * (u * u)⁻¹ * u := by
      rw [mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel_left₀ hu, inv_mul_cancel₀ hu, mul_one]
    rw [h1, hu2, hφ w, map_mul, map_mul, map_inv₀]
  have hS_add : ∀ {x y : B}, (∃ a b : A, x = α a + α b * u) →
      (∃ a b : A, y = α a + α b * u) → ∃ a b : A, x + y = α a + α b * u := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    rw [map_add, map_add, add_mul]
    abel
  have hS_mul : ∀ {x y : B}, (∃ a b : A, x = α a + α b * u) →
      (∃ a b : A, y = α a + α b * u) → ∃ a b : A, x * y = α a + α b * u := by
    rintro x y ⟨a1, b1, rfl⟩ ⟨a2, b2, rfl⟩
    refine ⟨a1 * a2 + b1 * (γ * φ b2 * γ⁻¹) * γ, a1 * b2 + b1 * (γ * φ a2 * γ⁻¹), ?_⟩
    have ht1 : α b1 * u * α a2 = α (b1 * (γ * φ a2 * γ⁻¹)) * u := by
      rw [mul_assoc, huα a2, ← mul_assoc, ← map_mul]
    have ht2 : α b1 * u * (α b2 * u) = α (b1 * (γ * φ b2 * γ⁻¹) * γ) := by
      calc
        α b1 * u * (α b2 * u) = α b1 * (u * α b2) * u := by simp only [mul_assoc]
        _ = α b1 * (α (γ * φ b2 * γ⁻¹) * u) * u := by rw [huα b2]
        _ = α b1 * α (γ * φ b2 * γ⁻¹) * (u * u) := by simp only [mul_assoc]
        _ = α (b1 * (γ * φ b2 * γ⁻¹) * γ) := by rw [hu2]; simp only [map_mul, map_inv₀]
    have ht3 : α a1 * (α b2 * u) = α (a1 * b2) * u := by rw [← mul_assoc, ← map_mul]
    rw [add_mul, mul_add, mul_add, ht1, ht2, ht3, ← map_mul (f := α) a1 a2,
        map_add, map_add, add_mul]
    abel
  have hS_inv : ∀ {x : B}, (∃ a b : A, x = α a + α b * u) →
      ∃ a b : A, x⁻¹ = α a + α b * u := by
    rintro x ⟨a, b, rfl⟩
    by_cases hb : b = 0
    · subst hb
      refine ⟨a⁻¹, 0, ?_⟩
      simp only [map_zero, zero_mul, add_zero, map_inv₀]
    · by_cases hx0 : α a + α b * u = 0
      · refine ⟨0, 0, ?_⟩
        rw [hx0, inv_zero, map_zero, zero_mul, add_zero]
      · set w : A := b⁻¹ * a
        have hfac : α a + α b * u = α b * (α w + u) := by
          rw [mul_add, ← map_mul, mul_inv_cancel_left₀ hb]
        have hwu_ne : α w + u ≠ 0 := by
          intro h0
          apply hx0
          rw [hfac, h0, mul_zero]
        by_cases hconj0 : u - α (φ w) = 0
        · have hueq : u = α (φ w) := sub_eq_zero.mp hconj0
          have hsum : α a + α b * u = α (a + b * φ w) := by
            rw [hueq, map_add, map_mul]
          refine ⟨(a + b * φ w)⁻¹, 0, ?_⟩
          rw [hsum, map_inv₀, map_zero, zero_mul, add_zero]
        · have hprod : (α w + u) * (u - α (φ w)) = α (γ - w * φ w) := by
            rw [add_mul, mul_sub, mul_sub, hαu w, hu2, map_sub, map_mul (f := α) w (φ w)]
            abel
          have hαden : α (γ - w * φ w) ≠ 0 := by
            rw [← hprod]
            exact mul_ne_zero hwu_ne hconj0
          have hinv_wu : (α w + u)⁻¹ = (u - α (φ w)) * α (γ - w * φ w)⁻¹ := by
            apply mul_left_cancel₀ hwu_ne
            rw [mul_inv_cancel₀ hwu_ne, ← mul_assoc, hprod, map_inv₀, mul_inv_cancel₀ hαden]
          have hS_inv_wu : ∃ a1 b1 : A, (α w + u)⁻¹ = α a1 + α b1 * u := by
            rw [hinv_wu]
            apply hS_mul
            · exact ⟨-(φ w), 1, by rw [map_neg, map_one, one_mul]; abel⟩
            · exact ⟨(γ - w * φ w)⁻¹, 0, by rw [map_zero, zero_mul, add_zero]⟩
          rw [hfac, mul_inv_rev]
          exact hS_mul hS_inv_wu ⟨b⁻¹, 0, by rw [map_inv₀, map_zero, zero_mul, add_zero]⟩
  let S : Subring B :=
    { carrier := {x : B | ∃ a b : A, x = α a + α b * u}
      mul_mem' := fun ha hb => hS_mul ha hb
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := fun ha hb => hS_add ha hb
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, rfl⟩
        exact ⟨-a, -b, by rw [map_neg, map_neg, neg_mul]; abel⟩ }
  exact ⟨S, fun _ hx => hS_inv hx, fun _ => Iff.rfl⟩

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

private lemma betaL_central_of_gen
    {L W1 D : Type} [Field L] [DivisionRing W1] [Algebra L W1] [DivisionRing D]
    (σ : W1 →+* W1) (hσL : ∀ l : L, σ (algebraMap L W1 l) = algebraMap L W1 l)
    (β : W1 →+* D) (h U : D) (hU : U ≠ 0)
    (hh_comm : ∀ w : W1, h * β w = β w * h)
    (hconj : ∀ w : W1, U⁻¹ * β w * U = β (σ w))
    (hgen : ∀ S : Subring D, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ w, β w ∈ S) → h ∈ S → U ∈ S → ∀ x, x ∈ S) :
    ∀ (l : L) (x : D), β (algebraMap L W1 l) * x = x * β (algebraMap L W1 l) := by
  intro l x
  let βL : L →+* D := β.comp (algebraMap L W1)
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
  have hZl_W1 : ∀ w : W1, β w ∈ Zl := fun w => by
    change β (algebraMap L W1 l) * β w = β w * β (algebraMap L W1 l)
    rw [← map_mul, ← map_mul, Algebra.commutes l w]
  have hZl_h : h ∈ Zl := (hh_comm (algebraMap L W1 l)).symm
  have hZl_U : U ∈ Zl := by
    change β (algebraMap L W1 l) * U = U * β (algebraMap L W1 l)
    have h1' : U⁻¹ * β (algebraMap L W1 l) * U = β (algebraMap L W1 l) := by
      rw [hconj, hσL]
    calc
      β (algebraMap L W1 l) * U = U * (U⁻¹ * β (algebraMap L W1 l) * U) := by
        simp only [mul_assoc, mul_inv_cancel_left₀ hU]
      _ = U * β (algebraMap L W1 l) := by rw [h1']
  exact hgen Zl hZl_inv hZl_W1 hZl_h hZl_U x

private lemma build_psi_of_quad
    {W2 D : Type} [DivisionRing W2] [DivisionRing D]
    (αD : W2 →+* D) (αW : W2 →+* W2)
    (U : D) (hU : U ≠ 0) (hU_mem : U ∉ αD.range)
    (UW : W2) (hUW_ne : UW ≠ 0)
    (γ : W2) (hU2D : U * U = αD γ) (hU2W : UW * UW = αW γ)
    (hdual : ∀ w : W2, ∃ y : W2, U⁻¹ * αD w * U = αD y ∧ UW⁻¹ * αW w * UW = αW y)
    (hspanD : ∀ x : D, ∃ a b : W2, x = αD a + αD b * U) :
    ∃ Ψ : D →+* W2, (∀ w : W2, Ψ (αD w) = αW w) ∧ Ψ U = UW := by
  classical
  let χ : W2 → W2 := fun w => (hdual w).choose
  have hχD : ∀ w : W2, U⁻¹ * αD w * U = αD (χ w) := fun w => (hdual w).choose_spec.1
  have hχW : ∀ w : W2, UW⁻¹ * αW w * UW = αW (χ w) := fun w => (hdual w).choose_spec.2
  have huniqD : ∀ a1 b1 a2 b2 : W2,
      αD a1 + αD b1 * U = αD a2 + αD b2 * U → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 heq
    have hb : b1 = b2 := by
      by_contra hne
      have hsub : αD (b1 - b2) * U = αD (a2 - a1) := by
        rw [map_sub, map_sub, sub_mul]
        have h1' := congrArg (fun t => t - αD a1 - αD b2 * U) heq
        calc
          αD b1 * U - αD b2 * U = αD a1 + αD b1 * U - αD a1 - αD b2 * U := by abel
          _ = αD a2 + αD b2 * U - αD a1 - αD b2 * U := h1'
          _ = αD a2 - αD a1 := by abel
      have hbne : b1 - b2 ≠ 0 := sub_ne_zero.mpr hne
      have hαbne : αD (b1 - b2) ≠ 0 := map_ne_zero_of_inj αD.injective hbne
      have hU_eq : U = αD ((b1 - b2)⁻¹ * (a2 - a1)) := by
        apply mul_left_cancel₀ hαbne
        rw [hsub, ← map_mul, mul_inv_cancel_left₀ hbne]
      exact hU_mem ⟨(b1 - b2)⁻¹ * (a2 - a1), hU_eq.symm⟩
    subst hb
    have ha : αD a1 = αD a2 := by
      have := congrArg (fun t => t - αD b1 * U) heq
      simpa only [add_sub_cancel_right] using this
    exact ⟨αD.injective ha, rfl⟩
  let pa : D → W2 := fun x => (hspanD x).choose
  let pb : D → W2 := fun x => (hspanD x).choose_spec.choose
  have hpab : ∀ x : D, x = αD (pa x) + αD (pb x) * U := fun x => (hspanD x).choose_spec.choose_spec
  let Ψfun : D → W2 := fun x => αW (pa x) + αW (pb x) * UW
  have hΨ_eq : ∀ a b : W2, Ψfun (αD a + αD b * U) = αW a + αW b * UW := by
    intro a b
    have h := huniqD (pa (αD a + αD b * U)) (pb (αD a + αD b * U)) a b
      (hpab (αD a + αD b * U)).symm
    simp only [Ψfun, h.1, h.2]
  have hUαD : ∀ w : W2, U * αD w = αD (γ * χ w * γ⁻¹) * U := by
    intro w
    have h1' : U * αD w = (U * U) * (U⁻¹ * αD w * U) * (U * U)⁻¹ * U := by
      rw [mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel_left₀ hU, inv_mul_cancel₀ hU, mul_one]
    rw [h1', hU2D, hχD w, ← map_inv₀ αD, ← map_mul αD, ← map_mul αD]
  have hUαW : ∀ w : W2, UW * αW w = αW (γ * χ w * γ⁻¹) * UW := by
    intro w
    have h1' : UW * αW w = (UW * UW) * (UW⁻¹ * αW w * UW) * (UW * UW)⁻¹ * UW := by
      rw [mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel_left₀ hUW_ne, inv_mul_cancel₀ hUW_ne, mul_one]
    rw [h1', hU2W, hχW w, ← map_inv₀ αW, ← map_mul αW, ← map_mul αW]
  let Ψ : D →+* W2 :=
    { toFun := Ψfun
      map_one' := by
        have h1' : (1 : D) = αD 1 + αD 0 * U := by simp
        rw [h1', hΨ_eq 1 0]; simp
      map_zero' := by
        have h0' : (0 : D) = αD 0 + αD 0 * U := by simp
        rw [h0', hΨ_eq 0 0]; simp
      map_add' := fun x y => by
        rw [hpab x, hpab y]
        have hsum : (αD (pa x) + αD (pb x) * U) + (αD (pa y) + αD (pb y) * U) =
            αD (pa x + pa y) + αD (pb x + pb y) * U := by
          rw [map_add, map_add, add_mul]; abel
        rw [hsum, hΨ_eq, hΨ_eq, hΨ_eq, map_add, map_add, add_mul]; abel
      map_mul' := fun x y => by
        rw [hpab x, hpab y]
        set a1 := pa x; set b1 := pb x; set a2 := pa y; set b2 := pb y
        have hprodD : (αD a1 + αD b1 * U) * (αD a2 + αD b2 * U) =
            αD (a1 * a2 + b1 * (γ * χ b2 * γ⁻¹) * γ) +
            αD (a1 * b2 + b1 * (γ * χ a2 * γ⁻¹)) * U := by
          have ht1 : αD b1 * U * αD a2 = αD (b1 * (γ * χ a2 * γ⁻¹)) * U := by
            rw [mul_assoc, hUαD a2, ← mul_assoc, ← map_mul]
          have ht2 : αD b1 * U * (αD b2 * U) = αD (b1 * (γ * χ b2 * γ⁻¹) * γ) := by
            calc
              αD b1 * U * (αD b2 * U) = αD b1 * (U * αD b2) * U := by simp only [mul_assoc]
              _ = αD b1 * (αD (γ * χ b2 * γ⁻¹) * U) * U := by rw [hUαD b2]
              _ = αD b1 * αD (γ * χ b2 * γ⁻¹) * (U * U) := by simp only [mul_assoc]
              _ = αD (b1 * (γ * χ b2 * γ⁻¹) * γ) := by rw [hU2D]; simp only [map_mul, map_inv₀]
          have ht3 : αD a1 * (αD b2 * U) = αD (a1 * b2) * U := by rw [← mul_assoc, ← map_mul]
          rw [add_mul, mul_add, mul_add, ht1, ht2, ht3, ← map_mul (f := αD) a1 a2,
              map_add, map_add, add_mul]
          abel
        have hprodW : (αW a1 + αW b1 * UW) * (αW a2 + αW b2 * UW) =
            αW (a1 * a2 + b1 * (γ * χ b2 * γ⁻¹) * γ) +
            αW (a1 * b2 + b1 * (γ * χ a2 * γ⁻¹)) * UW := by
          have ht1 : αW b1 * UW * αW a2 = αW (b1 * (γ * χ a2 * γ⁻¹)) * UW := by
            rw [mul_assoc, hUαW a2, ← mul_assoc, ← map_mul]
          have ht2 : αW b1 * UW * (αW b2 * UW) = αW (b1 * (γ * χ b2 * γ⁻¹) * γ) := by
            calc
              αW b1 * UW * (αW b2 * UW) = αW b1 * (UW * αW b2) * UW := by simp only [mul_assoc]
              _ = αW b1 * (αW (γ * χ b2 * γ⁻¹) * UW) * UW := by rw [hUαW b2]
              _ = αW b1 * αW (γ * χ b2 * γ⁻¹) * (UW * UW) := by simp only [mul_assoc]
              _ = αW (b1 * (γ * χ b2 * γ⁻¹) * γ) := by rw [hU2W]; simp only [map_mul, map_inv₀]
          have ht3 : αW a1 * (αW b2 * UW) = αW (a1 * b2) * UW := by rw [← mul_assoc, ← map_mul]
          rw [add_mul, mul_add, mul_add, ht1, ht2, ht3, ← map_mul (f := αW) a1 a2,
              map_add, map_add, add_mul]
          abel
        rw [hprodD, hΨ_eq, hΨ_eq, hΨ_eq, ← hprodW] }
  refine ⟨Ψ, fun w => ?_, ?_⟩
  · change Ψfun (αD w) = αW w
    have : αD w = αD w + αD 0 * U := by simp
    rw [this, hΨ_eq]; simp
  · change Ψfun U = UW
    have : U = αD 0 + αD 1 * U := by simp
    rw [this, hΨ_eq]; simp

private lemma fix_in_psi_of_M0
    {L W1 W2 D : Type} [Field L] [CharZero L]
    [DivisionRing W1] [Algebra L W1] (g1 : WeylAlgebra L 1 →ₐ[L] W1)
    (hg1 : IsFractionEmbedding g1.toRingHom)
    [DivisionRing W2] [Algebra L W2] (g2 : WeylAlgebra L 2 →ₐ[L] W2)
    (hg2 : IsFractionEmbedding g2.toRingHom)
    [DivisionRing D] (β : W1 →+* D) (h U VD : D) (hU : U ≠ 0)
    (hgen : ∀ S : Subring D, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ w, β w ∈ S) → h ∈ S → U ∈ S → ∀ x, x ∈ S)
    (Ψ : D →+* W2) (τ : W2 →+* W2)
    (E H UW sW omW x1W d1W M0 : W2)
    (hM0_ne : M0 ≠ 0)
    (hx1_ne : g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))) ≠ 0)
    (hΨ_L : ∀ l : L, Ψ (β (algebraMap L W1 l)) = algebraMap L W2 l)
    (hΨ_x1 : Ψ (β (g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))))) = x1W)
    (hΨ_d1 : Ψ (β (g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))))) = d1W)
    (hΨ_s : Ψ (β (-(2 * g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) *
      g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0)))))) = sW)
    (hΨ_om : Ψ (β (g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))) +
      (-(2 * g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) *
        g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))))) *
      (-(2 * g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) *
        g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))))) - 1)) = omW)
    (hΨ_VD : Ψ VD = E) (hΨ_h : Ψ h = H) (hΨ_U : Ψ U = UW)
    (hx1W_def : x1W = omW - sW * sW + 1)
    (hd1W_def : d1W = -((2 : W2)⁻¹ * sW * x1W⁻¹))
    (hτL : ∀ l : L, τ (algebraMap L W2 l) = algebraMap L W2 l)
    (hτH : τ H = H) (hτUW : τ UW = UW) (hτsW : τ sW = sW) (hτM0 : τ M0 = -M0)
    (hM02 : M0 * M0 = omW + 1) (hM0H : M0 * H = H * M0)
    (hM0UW : M0 * UW * M0⁻¹ = UW + UW * sW * (omW + 1)⁻¹)
    (hM0UsW : M0 * (UW * sW) * M0⁻¹ = UW * sW + UW)
    (hX_rec : g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))) =
      (2 : W2)⁻¹ * (UW + UW * sW * (omW + 1)⁻¹ * M0))
    (hDY_rec : g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))) =
      (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))))⁻¹ * E)
    (hDX_rec : g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0))) =
      (2 : W2)⁻¹ * (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))))⁻¹ *
        (H + M0 - 1))
    (hY_rec : g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1))) =
      (2 : W2)⁻¹ * (M0 - 1 - H) *
        (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))))⁻¹) :
    (∀ x : D, τ (Ψ x) = Ψ x) ∧ (∀ w : W2, τ w = w → ∃ x : D, Ψ x = w) := by
  have _ : CharZero W1 := charZero_of_injective_algebraMap (algebraMap L W1).injective
  have _ : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
  have h2_ne_W1 : (2 : W1) ≠ 0 := two_ne_zero
  have h2_ne_W2 : (2 : W2) ≠ 0 := two_ne_zero
  set x1 := g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0)))
  set d1 := g1 (RingCon.mk' (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0)))
  set s := -(2 * d1 * x1)
  set om := x1 + s * s - 1
  set X := g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0)))
  set Y := g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1)))
  set DX := g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0)))
  set DY := g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1)))
  have hτ_Ψ : ∀ x : D, τ (Ψ x) = Ψ x := by
    let Tfix : Subring D :=
      { carrier := {x : D | τ (Ψ x) = Ψ x}
        mul_mem' := fun ha hb => by
          change τ (Ψ (_ * _)) = _; rw [map_mul, map_mul, ha, hb]
        one_mem' := by change τ (Ψ 1) = Ψ 1; simp
        add_mem' := fun ha hb => by
          change τ (Ψ (_ + _)) = _; rw [map_add, map_add, ha, hb]
        zero_mem' := by change τ (Ψ 0) = Ψ 0; simp
        neg_mem' := fun ha => by
          change τ (Ψ (-_)) = _; rw [map_neg, map_neg, ha] }
    have hTfix_inv : ∀ x ∈ Tfix, x⁻¹ ∈ Tfix := fun x hx => by
      change τ (Ψ x⁻¹) = Ψ x⁻¹; rw [map_inv₀, map_inv₀, hx]
    have hτ_omW : τ omW = omW := by
      have hom_eq : omW = M0 * M0 - 1 := by rw [hM02]; abel
      rw [hom_eq, map_sub, map_mul, map_one, hτM0, neg_mul_neg]
    have hτ_x1W : τ x1W = x1W := by
      rw [hx1W_def]
      simp only [map_add, map_sub, map_mul, map_one, hτ_omW, hτsW]
    have hτ_d1W : τ d1W = d1W := by
      rw [hd1W_def]
      simp only [map_neg, map_mul, map_inv₀, map_ofNat, hτsW, hτ_x1W]
    intro x
    apply hgen Tfix hTfix_inv
    · apply weyl_frac_mem_subring g1 hg1 β Tfix hTfix_inv
      · intro l; change τ (Ψ (β (algebraMap L W1 l))) = _; rw [hΨ_L, hτL]
      · intro i; fin_cases i; change τ (Ψ (β x1)) = Ψ (β x1); rw [hΨ_x1, hτ_x1W]
      · intro i; fin_cases i; change τ (Ψ (β d1)) = Ψ (β d1); rw [hΨ_d1, hτ_d1W]
    · change τ (Ψ h) = _; rw [hΨ_h, hτH]
    · change τ (Ψ U) = _; rw [hΨ_U, hτUW]
  have hM0_conj_left : ∀ x : D, ∃ y : D, M0 * Ψ x * M0⁻¹ = Ψ y := by
    let TN : Subring D :=
      { carrier := {x : D | ∃ y : D, M0 * Ψ x * M0⁻¹ = Ψ y}
        mul_mem' := by
          rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
          refine ⟨ya * yb, ?_⟩
          rw [map_mul, map_mul, ← ha, ← hb]
          simp only [mul_assoc, inv_mul_cancel_left₀ hM0_ne]
        one_mem' := ⟨1, by rw [map_one, mul_one, mul_inv_cancel₀ hM0_ne]⟩
        add_mem' := by
          rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
          exact ⟨ya + yb, by rw [map_add, map_add, mul_add, add_mul, ha, hb]⟩
        zero_mem' := ⟨0, by rw [map_zero, mul_zero, zero_mul]⟩
        neg_mem' := by
          rintro a ⟨ya, ha⟩
          exact ⟨-ya, by rw [map_neg, map_neg, mul_neg, neg_mul, ha]⟩ }
    have hTN_inv : ∀ x ∈ TN, x⁻¹ ∈ TN := by
      rintro x ⟨y, hy⟩
      refine ⟨y⁻¹, ?_⟩
      have h1' : (M0 * Ψ x * M0⁻¹)⁻¹ = M0 * (Ψ x)⁻¹ * M0⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      rw [map_inv₀, map_inv₀, ← hy, h1']
    have hU_in_TN : U ∈ TN := by
      refine ⟨U + U * β s * (β (om + 1))⁻¹, ?_⟩
      rw [hΨ_U, hM0UW]
      simp only [map_add, map_mul, map_inv₀, map_one, hΨ_U, hΨ_s, hΨ_om]
    have hUs_in_TN : U * β s ∈ TN := by
      refine ⟨U * β s + U, ?_⟩
      rw [map_mul, hΨ_U, hΨ_s, hM0UsW, map_add, map_mul, hΨ_U, hΨ_s]
    have hs_in_TN : β s ∈ TN := by
      have : β s = U⁻¹ * (U * β s) := by rw [inv_mul_cancel_left₀ hU]
      rw [this]
      exact TN.mul_mem (hTN_inv U hU_in_TN) hUs_in_TN
    have hom_in_TN : β om ∈ TN := by
      refine ⟨β om, ?_⟩
      have hcomm : M0 * omW = omW * M0 := by
        have hom_eq : omW = M0 * M0 - 1 := by rw [hM02]; abel
        rw [hom_eq]; noncomm_ring
      rw [hΨ_om, hcomm, mul_assoc, mul_inv_cancel₀ hM0_ne, mul_one]
    have hx1_in_TN : β x1 ∈ TN := by
      have hx1_eq : β x1 = β om - β s * β s + 1 := by
        have h1' : x1 = om - s * s + 1 := by simp only [om]; abel
        simpa only [map_add, map_sub, map_mul, map_one] using congrArg β h1'
      rw [hx1_eq]
      exact TN.add_mem (TN.sub_mem hom_in_TN (TN.mul_mem hs_in_TN hs_in_TN)) TN.one_mem
    have hd1_in_TN : β d1 ∈ TN := by
      have hd1_eq : β d1 = -((2 : D)⁻¹ * β s * (β x1)⁻¹) := by
        have h1' : d1 = -((2 : W1)⁻¹ * s * x1⁻¹) := by
          have h2' : (2 : W1) * d1 * x1 = -s := by simp only [s, neg_neg]
          calc
            d1 = (2 : W1)⁻¹ * ((2 : W1) * d1 * x1) * x1⁻¹ := by
              simp only [mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one,
                inv_mul_cancel_left₀ h2_ne_W1]
            _ = (2 : W1)⁻¹ * (-s) * x1⁻¹ := by rw [h2']
            _ = -((2 : W1)⁻¹ * s * x1⁻¹) := by rw [mul_neg, neg_mul]
        simpa only [map_neg, map_mul, map_inv₀, map_ofNat] using congrArg β h1'
      have h2_TN : (2 : D) ∈ TN := by
        have : (2 : D) = 1 + 1 := by norm_num
        rw [this]; exact TN.add_mem TN.one_mem TN.one_mem
      rw [hd1_eq]
      exact TN.neg_mem (TN.mul_mem (TN.mul_mem (hTN_inv 2 h2_TN) hs_in_TN) (hTN_inv _ hx1_in_TN))
    intro x
    apply hgen TN hTN_inv
    · apply weyl_frac_mem_subring g1 hg1 β TN hTN_inv
      · intro l
        refine ⟨β (algebraMap L W1 l), ?_⟩
        rw [hΨ_L, ← Algebra.commutes l M0, mul_assoc, mul_inv_cancel₀ hM0_ne, mul_one]
      · intro i; fin_cases i; exact hx1_in_TN
      · intro i; fin_cases i; exact hd1_in_TN
    · refine ⟨h, ?_⟩
      rw [hΨ_h, hM0H, mul_assoc, mul_inv_cancel₀ hM0_ne, mul_one]
    · exact hU_in_TN
  have hM02_Ψ : M0 * M0 = Ψ (β (om + 1)) := by
    rw [hM02, map_add, map_one, map_add, map_one, hΨ_om]
  have hM0_conj : ∀ x : D, ∃ y : D, M0⁻¹ * Ψ x * M0 = Ψ y := by
    intro x
    rcases hM0_conj_left x with ⟨y, hy⟩
    refine ⟨(β (om + 1))⁻¹ * y * β (om + 1), ?_⟩
    rw [map_mul, map_mul, map_inv₀, ← hM02_Ψ, ← hy]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hM0_ne]
  rcases quad_span_subring Ψ M0 hM0_ne (β (om + 1)) hM02_Ψ hM0_conj with ⟨SW2, hSW2_inv, hSW2_iff⟩
  have hX_SW2 : X ∈ SW2 := by
    rw [hSW2_iff, hX_rec]
    refine ⟨(2 : D)⁻¹ * U, (2 : D)⁻¹ * (U * β s * (β (om + 1))⁻¹), ?_⟩
    simp only [map_mul, map_inv₀, map_add, map_one, map_ofNat, hΨ_U, hΨ_s, hΨ_om]
    rw [mul_add, mul_assoc (2 : W2)⁻¹]
  have hE_SW2 : E ∈ SW2 := by
    rw [hSW2_iff]; exact ⟨VD, 0, by rw [hΨ_VD]; simp⟩
  have hDY_SW2 : DY ∈ SW2 := by
    rw [hDY_rec]; exact SW2.mul_mem (hSW2_inv X hX_SW2) hE_SW2
  have h2_SW2 : (2 : W2) ∈ SW2 := by
    have : (2 : W2) = 1 + 1 := by norm_num
    rw [this]; exact SW2.add_mem SW2.one_mem SW2.one_mem
  have hH_SW2 : H ∈ SW2 := by
    rw [hSW2_iff]; exact ⟨h, 0, by rw [hΨ_h]; simp⟩
  have hM0_SW2 : M0 ∈ SW2 := by
    rw [hSW2_iff]; exact ⟨0, 1, by simp⟩
  have hDX_SW2 : DX ∈ SW2 := by
    rw [hDX_rec]
    exact SW2.mul_mem (SW2.mul_mem (hSW2_inv 2 h2_SW2) (hSW2_inv X hX_SW2))
      (SW2.sub_mem (SW2.add_mem hH_SW2 hM0_SW2) SW2.one_mem)
  have hY_SW2 : Y ∈ SW2 := by
    rw [hY_rec]
    exact SW2.mul_mem (SW2.mul_mem (hSW2_inv 2 h2_SW2)
      (SW2.sub_mem (SW2.sub_mem hM0_SW2 SW2.one_mem) hH_SW2)) (hSW2_inv DY hDY_SW2)
  have hspanW2 : ∀ w : W2, ∃ a b : D, w = Ψ a + Ψ b * M0 := by
    intro w
    rw [← hSW2_iff]
    exact weyl_frac_mem_subring g2 hg2 (RingHom.id W2) SW2 hSW2_inv
      (fun l => by rw [hSW2_iff]; exact ⟨β (algebraMap L W1 l), 0, by rw [hΨ_L]; simp⟩)
      (fun i => by fin_cases i; exact hX_SW2; exact hY_SW2)
      (fun i => by fin_cases i; exact hDX_SW2; exact hDY_SW2) w
  refine ⟨hτ_Ψ, fun w hτw => ?_⟩
  rcases hspanW2 w with ⟨a, b, rfl⟩
  have h1' : Ψ a - Ψ b * M0 = Ψ a + Ψ b * M0 := by
    have h2' := hτw
    rw [map_add, map_mul, hτ_Ψ a, hτ_Ψ b, hτM0, mul_neg] at h2'
    rw [sub_eq_add_neg]
    exact h2'
  have h2bM : (2 : W2) * (Ψ b * M0) = 0 := by
    have hsub := congrArg (fun t => t - Ψ a + Ψ b * M0) h1'
    have hL' : Ψ a - Ψ b * M0 - Ψ a + Ψ b * M0 = 0 := by abel
    have hR' : Ψ a + Ψ b * M0 - Ψ a + Ψ b * M0 = (2 : W2) * (Ψ b * M0) := by noncomm_ring
    rw [hL', hR'] at hsub
    exact hsub.symm
  have hbM0 : Ψ b * M0 = 0 := (mul_eq_zero.mp h2bM).resolve_left h2_ne_W2
  have hΨb0 : Ψ b = 0 := (mul_eq_zero.mp hbM0).resolve_right hM0_ne
  exact ⟨a, by rw [hΨb0, zero_mul, add_zero]⟩

/-- Existence and simplicity of WeylAlgebra L 2. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L],
    (∃ (W2 : Type) (_ : DivisionRing W2) (_ : Algebra L W2) (g2 : WeylAlgebra L 2 →ₐ[L] W2),
      IsFractionEmbedding g2.toRingHom) ∧
    (∀ (D : Type) [DivisionRing D] (Φ : WeylAlgebra L 2 →+* D), Function.Injective Φ)

/-- Schwinger involution and embedded minimal W-algebra identities inside W2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let L := FractionRing (MvPolynomial (Fin 2) K)
  let pL := algebraMap (MvPolynomial (Fin 2) K) L
  ∀ (W2 : Type) [DivisionRing W2] [Algebra L W2] (g2 : WeylAlgebra L 2 →ₐ[L] W2),
  IsFractionEmbedding g2.toRingHom →
  let g := fun v => g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))
  let X := g (.inl 0); let Y := g (.inl 1); let DX := g (.inr 0); let DY := g (.inr 1)
  let c := algebraMap L W2 (pL (MvPolynomial.X 0)); let z := algebraMap L W2 (pL (MvPolynomial.X 1))
  ∃ (τ : W2 →+* W2) (N a b E H U s o x d q r M : W2),
  N = X * DX + Y * DY ∧
  a = 4⁻¹ * N * (N + 3) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ ∧
  b = 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * c + 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹ ∧
  E = X * DY ∧ H = X * DX - Y * DY ∧ U = X + a * DY ∧
  s = U⁻¹ * (2 * E * (Y - a * DX) + U * H - U) ∧ o = N * (N + 2) ∧
  x = o - s * s + 1 ∧ d = -(2⁻¹ * s * x⁻¹) ∧
  q = z + o * o - 2 * c * o + o - 3 * c - 2 * (o - c) * s ∧
  r = s + 1 - 2 * x * q⁻¹ * (o - c) ∧ M = N + 1 ∧
  (∀ l : L, τ (algebraMap L W2 l) = algebraMap L W2 l) ∧
  τ X = a * DY ∧ τ Y = -(a * DX) ∧ τ DX = -(b⁻¹ * Y) ∧ τ DY = b⁻¹ * X ∧
  (∀ w : W2, τ (τ w) = w) ∧
  τ E = E ∧ τ H = H ∧ τ U = U ∧ τ s = s ∧ τ M = -M ∧
  E ≠ 0 ∧ U ≠ 0 ∧ x ≠ 0 ∧ M ≠ 0 ∧
  d * x = x * d + 1 ∧ E * x = x * E ∧ E * d = d * E ∧
  H * E = E * H + 2 * E ∧ H * x = x * H ∧ H * d = d * H ∧
  U * E = E * U ∧ U⁻¹ * H * U = H + 1 ∧ U * U * x = E * q ∧
  U⁻¹ * s * U = r ∧ U⁻¹ * x * U = (o + 2 * s + 1) - r * r + 1 ∧
  M * M = o + 1 ∧ M * H = H * M ∧
  M * U * M⁻¹ = U + U * s * (o + 1)⁻¹ ∧ M * (U * s) * M⁻¹ = U * s + U ∧
  X = 2⁻¹ * (U + U * s * (o + 1)⁻¹ * M) ∧ DY = X⁻¹ * E ∧
  DX = 2⁻¹ * X⁻¹ * (H + M - 1) ∧ Y = 2⁻¹ * (M - 1 - H) * DY⁻¹

/-- Noncommutative Noether problem for the Schwinger involution tau on W2. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let L := FractionRing (MvPolynomial (Fin 2) K)
  let pL := algebraMap (MvPolynomial (Fin 2) K) L
  ∀ (W2 : Type) [DivisionRing W2] [Algebra L W2] (g2 : WeylAlgebra L 2 →ₐ[L] W2),
  IsFractionEmbedding g2.toRingHom →
  let g := fun v => g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))
  let X := g (.inl 0); let Y := g (.inl 1); let DX := g (.inr 0); let DY := g (.inr 1)
  let c := algebraMap L W2 (pL (MvPolynomial.X 0)); let z := algebraMap L W2 (pL (MvPolynomial.X 1))
  ∀ (N a b : W2),
  N = X * DX + Y * DY →
  a = 4⁻¹ * N * (N + 3) - 2⁻¹ * c + 4⁻¹ * (z - c) * (N + 1)⁻¹ * (N + 2)⁻¹ →
  b = 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * c + 4⁻¹ * (z - c) * N⁻¹ * (N + 1)⁻¹ →
  ∀ (τ : W2 →+* W2),
  (∀ l : L, τ (algebraMap L W2 l) = algebraMap L W2 l) →
  τ X = a * DY → τ Y = -(a * DX) → τ DX = -(b⁻¹ * Y) → τ DY = b⁻¹ * X →
  (∀ w : W2, τ (τ w) = w) →
  ∃ (X1 D1 X2 D2 : W2),
    τ X1 = X1 ∧ τ D1 = D1 ∧ τ X2 = X2 ∧ τ D2 = D2 ∧
    X1 * X2 = X2 * X1 ∧ D1 * D2 = D2 * D1 ∧
    D1 * X1 = X1 * D1 + 1 ∧ D2 * X2 = X2 * D2 + 1 ∧
    D1 * X2 = X2 * D1 ∧ D2 * X1 = X1 * D2 ∧
    ∀ S : Subring W2,
      (∀ x ∈ S, x⁻¹ ∈ S) → (∀ l : L, algebraMap L W2 l ∈ S) →
      X1 ∈ S → D1 ∈ S → X2 ∈ S → D2 ∈ S →
      ∀ w : W2, τ w = w → w ∈ S

theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 K _ _ _ L pL W1 _ _ g1 hg1 q1 x1 d1 s c z om q s1 σ
    hσL hσs hσx1 hx1_ne hq_ne hσg hσ2 D _ _ β h U hU hβK hh_comm hUh hconj hgen
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K 2
  have _ : CharZero D := charZero_of_injective_algebraMap (algebraMap K D).injective
  have h2_ne_D : (2 : D) ≠ 0 := two_ne_zero
  rcases (h1 L).1 with ⟨W2, _, _, g2, hg2⟩
  have _ : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
  have h2_ne_W2 : (2 : W2) ≠ 0 := two_ne_zero
  let q2 := RingCon.mk' (ringConGen (WeylRel L 2))
  let X : W2 := g2 (q2 (FreeAlgebra.ι L (.inl 0)))
  let Y : W2 := g2 (q2 (FreeAlgebra.ι L (.inl 1)))
  let DX : W2 := g2 (q2 (FreeAlgebra.ι L (.inr 0)))
  let DY : W2 := g2 (q2 (FreeAlgebra.ι L (.inr 1)))
  let cW : W2 := algebraMap L W2 (pL (MvPolynomial.X 0))
  let zW : W2 := algebraMap L W2 (pL (MvPolynomial.X 1))
  rcases h2 K W2 g2 hg2 with ⟨τ, N, aN, aNm1, E, H, UW, sW, omW, x1W, d1W, qW, s1W, M0,
    hN_def, haN_def, haNm1_def, hE_def, hH_def, hUW_def, hsW_def, homW_def,
    hx1W_def, hd1W_def, hqW_def, hs1W_def, hM0_def,
    hτL, hτX, hτY, hτDX, hτDY, hτ2,
    hτE, hτH, hτUW, hτsW, hτM0,
    hE_ne, hUW_ne, hx1W_ne, hM0_ne,
    hd1x1W, hEx1W, hEd1W, hHE, hHx1W, hHd1W, hUWE, hUWH, hUW2x1, hUWsW, hUWx1W,
    hM02, hM0H, hM0UW, hM0UsW, hX_rec, hDY_rec, hDX_rec, hY_rec⟩
  -- Centrality of beta(L) in D
  let βL : L →+* D := β.comp (algebraMap L W1)
  have hβL_central : ∀ (l : L) (x : D), βL l * x = x * βL l :=
    betaL_central_of_gen σ hσL β h U hU hh_comm hconj hgen
  let _ : Algebra L D := βL.toAlgebra' hβL_central
  -- Construct VD = U^2 * beta(q * x1^-1)^-1 and d0D = 2^-1 * h * VD^-1 in D
  let gEl : W1 := q * x1⁻¹
  have hgEl_ne : gEl ≠ 0 := mul_ne_zero hq_ne (inv_ne_zero hx1_ne)
  have hβgEl_ne : β gEl ≠ 0 := map_ne_zero_of_inj β.injective hgEl_ne
  let VD : D := U * U * (β gEl)⁻¹
  have hVD_ne : VD ≠ 0 := mul_ne_zero (mul_ne_zero hU hU) (inv_ne_zero hβgEl_ne)
  let d0D : D := (2 : D)⁻¹ * h * VD⁻¹
  have hVD_comm_W1 : ∀ w : W1, VD * β w = β w * VD := by
    intro w
    have hU2w : U⁻¹ * (U⁻¹ * β w * U) * U = β (gEl⁻¹ * w * gEl) := by
      rw [hconj w, hconj (σ w), hσ2 w]
    have hU2w' : β w * (U * U) = (U * U) * β (gEl⁻¹ * w * gEl) := by
      calc
        β w * (U * U) = U * U * (U⁻¹ * (U⁻¹ * β w * U) * U) := by
          simp only [mul_assoc, mul_inv_cancel_left₀ hU]
        _ = U * U * β (gEl⁻¹ * w * gEl) := by rw [hU2w]
    calc
      VD * β w = U * U * (β gEl)⁻¹ * β w := rfl
      _ = U * U * β (gEl⁻¹ * w * gEl) * (β gEl)⁻¹ := by
        simp only [map_mul, map_inv₀, mul_assoc, mul_inv_cancel₀ hβgEl_ne, mul_one]
      _ = β w * (U * U) * (β gEl)⁻¹ := by rw [← hU2w']
      _ = β w * VD := by simp only [VD, mul_assoc]
  have hU_comm_βgEl : U * β gEl = β gEl * U := by
    have h1' : U⁻¹ * β gEl * U = β gEl := by rw [hconj, hσg]
    calc
      U * β gEl = U * (U⁻¹ * β gEl * U) := by rw [h1']
      _ = β gEl * U := by simp only [mul_assoc, mul_inv_cancel_left₀ hU]
  have hU_comm_VD : U * VD = VD * U := by
    have hU_comm_inv : U * (β gEl)⁻¹ = (β gEl)⁻¹ * U := by
      apply mul_left_cancel₀ hβgEl_ne
      rw [← mul_assoc, ← hU_comm_βgEl, mul_assoc, mul_inv_cancel₀ hβgEl_ne, mul_one,
          ← mul_assoc, mul_inv_cancel₀ hβgEl_ne, one_mul]
    calc
      U * VD = U * (U * U * (β gEl)⁻¹) := rfl
      _ = U * U * (U * (β gEl)⁻¹) := by simp only [mul_assoc]
      _ = U * U * ((β gEl)⁻¹ * U) := by rw [hU_comm_inv]
      _ = VD * U := by simp only [VD, mul_assoc]
  have hUh2 : h * VD = VD * (h + 2) := by
    have hhU : h * U = U * (h + 1) := by
      calc
        h * U = U * (U⁻¹ * h * U) := by simp only [mul_assoc, mul_inv_cancel_left₀ hU]
        _ = U * (h + 1) := by rw [hUh]
    have hhU2 : h * (U * U) = (U * U) * (h + 2) := by
      calc
        h * (U * U) = (h * U) * U := by rw [mul_assoc]
        _ = U * (h + 1) * U := by rw [hhU]
        _ = U * (h * U + U) := by rw [mul_assoc, add_mul, one_mul]
        _ = U * (U * (h + 1) + U) := by rw [hhU]
        _ = (U * U) * (h + 2) := by noncomm_ring
    have hh_gEl_inv : h * (β gEl)⁻¹ = (β gEl)⁻¹ * h := by
      apply mul_left_cancel₀ hβgEl_ne
      rw [← mul_assoc, ← hh_comm gEl, mul_assoc, mul_inv_cancel₀ hβgEl_ne, mul_one,
          ← mul_assoc, mul_inv_cancel₀ hβgEl_ne, one_mul]
    have h2_gEl_inv : (2 : D) * (β gEl)⁻¹ = (β gEl)⁻¹ * 2 := by noncomm_ring
    calc
      h * VD = (h * (U * U)) * (β gEl)⁻¹ := by simp only [VD, mul_assoc]
      _ = (U * U) * ((h + 2) * (β gEl)⁻¹) := by rw [hhU2, mul_assoc]
      _ = (U * U) * ((β gEl)⁻¹ * (h + 2)) := by rw [add_mul, hh_gEl_inv, h2_gEl_inv, ← mul_add]
      _ = VD * (h + 2) := by simp only [VD, mul_assoc]
  have hVD_comm_d0D : d0D * VD = VD * d0D + 1 := by
    have h1' : d0D * VD = (2 : D)⁻¹ * h := by
      simp only [d0D, mul_assoc, inv_mul_cancel₀ hVD_ne, mul_one]
    have h2' : VD * d0D = (2 : D)⁻¹ * (h - 2) := by
      have h2comm : VD * (2 : D)⁻¹ = (2 : D)⁻¹ * VD := by
        apply mul_left_cancel₀ h2_ne_D
        have h2v : (2 : D) * VD = VD * 2 := by noncomm_ring
        rw [← mul_assoc, h2v, mul_assoc, mul_inv_cancel₀ h2_ne_D, mul_one,
            ← mul_assoc, mul_inv_cancel₀ h2_ne_D, one_mul]
      have hVh : VD * h = (h - 2) * VD := by
        have hsub : VD * h = h * VD - 2 * VD := by
          have h2v : VD * (2 : D) = 2 * VD := by noncomm_ring
          have h1'' := hUh2
          rw [mul_add, h2v] at h1''
          exact eq_sub_of_add_eq h1''.symm
        calc
          VD * h = h * VD - 2 * VD := hsub
          _ = (h - 2) * VD := by noncomm_ring
      calc
        VD * d0D = (VD * (2 : D)⁻¹) * h * VD⁻¹ := by simp only [d0D, mul_assoc]
        _ = (2 : D)⁻¹ * (VD * h) * VD⁻¹ := by rw [h2comm]; simp only [mul_assoc]
        _ = (2 : D)⁻¹ * ((h - 2) * VD) * VD⁻¹ := by rw [hVh]
        _ = (2 : D)⁻¹ * (h - 2) := by simp only [mul_assoc, mul_inv_cancel₀ hVD_ne, mul_one]
    rw [h1', h2', mul_sub, inv_mul_cancel₀ h2_ne_D, sub_add_cancel]
  have hd0D_comm_W1 : ∀ w : W1, d0D * β w = β w * d0D := by
    intro w
    have h2comm : (2 : D)⁻¹ * β w = β w * (2 : D)⁻¹ := by
      apply mul_left_cancel₀ h2_ne_D
      have h2w : (2 : D) * β w = β w * 2 := by noncomm_ring
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne_D, one_mul,
          ← mul_assoc, h2w, mul_assoc, mul_inv_cancel₀ h2_ne_D, mul_one]
    have hVDinv_comm : VD⁻¹ * β w = β w * VD⁻¹ := by
      apply mul_left_cancel₀ hVD_ne
      rw [← mul_assoc, mul_inv_cancel₀ hVD_ne, one_mul,
          ← mul_assoc, hVD_comm_W1 w, mul_assoc, mul_inv_cancel₀ hVD_ne, mul_one]
    calc
      d0D * β w = (2 : D)⁻¹ * h * (VD⁻¹ * β w) := by simp only [d0D, mul_assoc]
      _ = (2 : D)⁻¹ * (h * β w) * VD⁻¹ := by rw [hVDinv_comm]; simp only [mul_assoc]
      _ = (2 : D)⁻¹ * (β w * h) * VD⁻¹ := by rw [hh_comm w]
      _ = ((2 : D)⁻¹ * β w) * h * VD⁻¹ := by simp only [mul_assoc]
      _ = β w * d0D := by rw [h2comm]; simp only [d0D, mul_assoc]
  have hd1x1_D : β d1 * β x1 = β x1 * β d1 + 1 := by
    have hrel1 : d1 * x1 = x1 * d1 + 1 := by
      have hq : q1 (FreeAlgebra.ι L (.inr 0) * FreeAlgebra.ι L (.inl 0)) =
          q1 (FreeAlgebra.ι L (.inl 0) * FreeAlgebra.ι L (.inr 0) + 1) :=
        Quotient.sound' (RingConGen.Rel.of _ _ (WeylRel.mixed (K := L) (r := 1) (0 : Fin 1) 0))
      simpa only [x1, d1, map_mul, map_add, map_one] using congrArg g1 hq
    simpa only [map_mul, map_add, map_one] using congrArg β hrel1
  -- Build αD : W2 →+* D via WeylAlgebra L 2
  rcases weyl2_ringHom_of_gens (L := L) VD d0D (β x1) (β d1)
      (hVD_comm_W1 x1) (hd0D_comm_W1 d1) hVD_comm_d0D hd1x1_D
      (hd0D_comm_W1 x1) (hVD_comm_W1 d1).symm with
    ⟨ΦD, hΦDL, hΦDX, hΦDY, hΦDDX, hΦDDY⟩
  have hΦD_inj : Function.Injective ΦD := (h1 L).2 D ΦD
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 hΦD_inj with ⟨αD, hαD⟩
  have hαDL : ∀ l : L, αD (algebraMap L W2 l) = β (algebraMap L W1 l) := by
    intro l
    rw [← g2.commutes l]
    change αD (g2.toRingHom (algebraMap L (WeylAlgebra L 2) l)) = βL l
    rw [hαD, hΦDL]
    rfl
  have hαDX : αD X = VD := by change αD (g2.toRingHom _) = VD; rw [hαD, hΦDX]
  have hαDY : αD Y = β x1 := by change αD (g2.toRingHom _) = β x1; rw [hαD, hΦDY]
  have hαDDX : αD DX = d0D := by change αD (g2.toRingHom _) = d0D; rw [hαD, hΦDDX]
  have hαDDY : αD DY = β d1 := by change αD (g2.toRingHom _) = β d1; rw [hαD, hΦDDY]
  -- Case split on whether U ∈ αD.range!
  by_cases hU_mem : U ∈ αD.range
  · -- Degenerate easy case: αD.range already contains VD, d0D, β x1, β d1, h, and U!
    refine ⟨VD, d0D, β x1, β d1, hVD_comm_W1 x1, hd0D_comm_W1 d1, hVD_comm_d0D, hd1x1_D,
      hd0D_comm_W1 x1, (hVD_comm_W1 d1).symm, ?_⟩
    intro S hSinv hSL hSVD hSd0D hSx1 hSd1
    have hS_W2 : ∀ w : W2, αD w ∈ S := by
      apply weyl_frac_mem_subring g2 hg2 αD S hSinv
      · intro l; rw [hαDL l]; exact hSL l
      · intro i; fin_cases i
        · change αD X ∈ S; rw [hαDX]; exact hSVD
        · change αD Y ∈ S; rw [hαDY]; exact hSx1
      · intro i; fin_cases i
        · change αD DX ∈ S; rw [hαDDX]; exact hSd0D
        · change αD DY ∈ S; rw [hαDDY]; exact hSd1
    have h2_mem : (2 : D) ∈ S := by
      have : (2 : D) = 1 + 1 := by norm_num
      rw [this]; exact S.add_mem S.one_mem S.one_mem
    have hh_mem : h ∈ S := by
      have hh_eq : h = 2 * d0D * VD := by
        simp only [d0D, mul_assoc, inv_mul_cancel₀ hVD_ne, mul_one, mul_inv_cancel_left₀ h2_ne_D]
      rw [hh_eq]
      exact S.mul_mem (S.mul_mem h2_mem hSd0D) hSVD
    rcases hU_mem with ⟨wU, hwU⟩
    exact ⟨hSx1, hSd1, hh_mem, hwU ▸ hS_W2 wU⟩
  -- Main case: U ∉ αD.range
  -- Build αW : W2 →+* W2 sending (X, DX, Y, DY) ↦ (E, d0W, x1W, d1W)
  let d0W : W2 := (2 : W2)⁻¹ * H * E⁻¹
  have hd0WE : d0W * E = E * d0W + 1 := by
    have h1' : d0W * E = (2 : W2)⁻¹ * H := by
      simp only [d0W, mul_assoc, inv_mul_cancel₀ hE_ne, mul_one]
    have h2' : E * d0W = (2 : W2)⁻¹ * (H - 2) := by
      have h2comm : E * (2 : W2)⁻¹ = (2 : W2)⁻¹ * E := by
        apply mul_left_cancel₀ h2_ne_W2
        have h2e : (2 : W2) * E = E * 2 := by noncomm_ring
        rw [← mul_assoc, h2e, mul_assoc, mul_inv_cancel₀ h2_ne_W2, mul_one,
            ← mul_assoc, mul_inv_cancel₀ h2_ne_W2, one_mul]
      have hEH : E * H = (H - 2) * E := by
        have hsub : E * H = H * E - 2 * E := eq_sub_of_add_eq hHE.symm
        calc
          E * H = H * E - 2 * E := hsub
          _ = (H - 2) * E := by noncomm_ring
      calc
        E * d0W = (E * (2 : W2)⁻¹) * H * E⁻¹ := by simp only [d0W, mul_assoc]
        _ = (2 : W2)⁻¹ * (E * H) * E⁻¹ := by rw [h2comm]; simp only [mul_assoc]
        _ = (2 : W2)⁻¹ * ((H - 2) * E) * E⁻¹ := by rw [hEH]
        _ = (2 : W2)⁻¹ * (H - 2) := by simp only [mul_assoc, mul_inv_cancel₀ hE_ne, mul_one]
    rw [h1', h2', mul_sub, inv_mul_cancel₀ h2_ne_W2, sub_add_cancel]
  have hd0W_comm : ∀ a : W2, H * a = a * H → E * a = a * E → d0W * a = a * d0W := by
    intro a hHa hEa
    have h2comm : (2 : W2)⁻¹ * a = a * (2 : W2)⁻¹ := by
      apply mul_left_cancel₀ h2_ne_W2
      have h2a : (2 : W2) * a = a * 2 := by noncomm_ring
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne_W2, one_mul,
          ← mul_assoc, h2a, mul_assoc, mul_inv_cancel₀ h2_ne_W2, mul_one]
    have hEinv : E⁻¹ * a = a * E⁻¹ := by
      apply mul_left_cancel₀ hE_ne
      rw [← mul_assoc, mul_inv_cancel₀ hE_ne, one_mul,
          ← mul_assoc, hEa, mul_assoc, mul_inv_cancel₀ hE_ne, mul_one]
    calc
      d0W * a = (2 : W2)⁻¹ * H * (E⁻¹ * a) := by simp only [d0W, mul_assoc]
      _ = (2 : W2)⁻¹ * (H * a) * E⁻¹ := by rw [hEinv]; simp only [mul_assoc]
      _ = (2 : W2)⁻¹ * (a * H) * E⁻¹ := by rw [hHa]
      _ = ((2 : W2)⁻¹ * a) * H * E⁻¹ := by simp only [mul_assoc]
      _ = a * d0W := by rw [h2comm]; simp only [d0W, mul_assoc]
  rcases weyl2_ringHom_of_gens (L := L) E d0W x1W d1W
      hEx1W (hd0W_comm d1W hHd1W hEd1W) hd0WE hd1x1W
      (hd0W_comm x1W hHx1W hEx1W) hEd1W.symm with
    ⟨ΦW, hΦWL, hΦWX, hΦWY, hΦWDX, hΦWDY⟩
  have hΦW_inj : Function.Injective ΦW := (h1 L).2 W2 ΦW
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 hΦW_inj with ⟨αW, hαW⟩
  have hαWL : ∀ l : L, αW (algebraMap L W2 l) = algebraMap L W2 l := by
    intro l
    calc
      αW (algebraMap L W2 l) = αW (g2.toRingHom (algebraMap L (WeylAlgebra L 2) l)) := by
        rw [← g2.commutes l]; rfl
      _ = ΦW (algebraMap L (WeylAlgebra L 2) l) := hαW _
      _ = algebraMap L W2 l := hΦWL l
  have hαWX : αW X = E := by change αW (g2.toRingHom _) = E; rw [hαW, hΦWX]
  have hαWY : αW Y = x1W := by change αW (g2.toRingHom _) = x1W; rw [hαW, hΦWY]
  have hαWDX : αW DX = d0W := by change αW (g2.toRingHom _) = d0W; rw [hαW, hΦWDX]
  have hαWDY : αW DY = d1W := by change αW (g2.toRingHom _) = d1W; rw [hαW, hΦWDY]
  -- Shared conjugation action of U (on αD) and UW (on αW)
  let s2 : W2 := -(2 * DY * Y)
  let om2 : W2 := Y + s2 * s2 - 1
  let q2_el : W2 := zW + om2 * om2 - 2 * cW * om2 + om2 - 3 * cW - 2 * (om2 - cW) * s2
  let s1_2 : W2 := s2 + 1 - 2 * Y * q2_el⁻¹ * (om2 - cW)
  let Y' : W2 := (om2 + 2 * s2 + 1) - s1_2 * s1_2 + 1
  let DY' : W2 := -((2 : W2)⁻¹ * s1_2 * Y'⁻¹)
  have hαD_c : αD cW = β c := hαDL _
  have hαD_z : αD zW = β z := hαDL _
  have hαD_s2 : αD s2 = β s := by
    simp only [s2, s, map_neg, map_mul, map_ofNat, hαDDY, hαDY]
  have hαD_om2 : αD om2 = β om := by
    simp only [om2, om, map_sub, map_add, map_mul, map_one, hαDY, hαD_s2]
  have hαD_q2 : αD q2_el = β q := by
    simp only [q2_el, q, map_sub, map_add, map_mul, map_ofNat, hαD_z, hαD_om2, hαD_c, hαD_s2]
  have hαD_s12 : αD s1_2 = β s1 := by
    simp only [s1_2, s1, map_sub, map_add, map_mul, map_inv₀, map_one, map_ofNat,
      hαD_s2, hαDY, hαD_q2, hαD_om2, hαD_c]
  have hαW_c : αW cW = cW := hαWL _
  have hαW_z : αW zW = zW := hαWL _
  have hαW_s2 : αW s2 = sW := by
    simp only [s2, map_neg, map_mul, map_ofNat, hαWDY, hαWY, hd1W_def, mul_neg, neg_mul, neg_neg]
    rw [← mul_assoc (2 : W2), ← mul_assoc (2 : W2), mul_inv_cancel₀ h2_ne_W2, one_mul,
        mul_assoc sW x1W⁻¹ x1W, inv_mul_cancel₀ hx1W_ne, mul_one]
  have hαW_om2 : αW om2 = omW := by
    simp only [om2, map_sub, map_add, map_mul, map_one, hαWY, hαW_s2, hx1W_def]
    abel
  have hαW_q2 : αW q2_el = qW := by
    rw [hqW_def]
    simp only [q2_el, map_sub, map_add, map_mul, map_ofNat, hαW_z, hαW_om2, hαW_c, hαW_s2]
    rfl
  have hαW_s12 : αW s1_2 = s1W := by
    rw [hs1W_def]
    simp only [s1_2, map_sub, map_add, map_mul, map_inv₀, map_one, map_ofNat,
      hαW_s2, hαWY, hαW_q2, hαW_om2, hαW_c]
    rfl
  have h2_comm_U : U⁻¹ * (2 : D)⁻¹ * U = (2 : D)⁻¹ := by
    have h2u : (2 : D) * U = U * 2 := by noncomm_ring
    have h2iu : (2 : D)⁻¹ * U = U * (2 : D)⁻¹ := by
      apply mul_left_cancel₀ h2_ne_D
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne_D, one_mul,
          ← mul_assoc, h2u, mul_assoc, mul_inv_cancel₀ h2_ne_D, mul_one]
    rw [mul_assoc, h2iu, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]
  have h2_comm_UW : UW⁻¹ * (2 : W2)⁻¹ * UW = (2 : W2)⁻¹ := by
    have h2u : (2 : W2) * UW = UW * 2 := by noncomm_ring
    have h2iu : (2 : W2)⁻¹ * UW = UW * (2 : W2)⁻¹ := by
      apply mul_left_cancel₀ h2_ne_W2
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne_W2, one_mul,
          ← mul_assoc, h2u, mul_assoc, mul_inv_cancel₀ h2_ne_W2, mul_one]
    rw [mul_assoc, h2iu, ← mul_assoc, inv_mul_cancel₀ hUW_ne, one_mul]
  have hdual : ∀ w : W2, ∃ y : W2,
      U⁻¹ * αD w * U = αD y ∧ UW⁻¹ * αW w * UW = αW y := by
    apply weyl_frac_dual_conj g2 hg2 αD αW U hU UW hUW_ne
    · intro l
      refine ⟨algebraMap L W2 l, ?_, ?_⟩
      · rw [hαDL, hconj, hσL]
      · rw [hαWL, mul_assoc, Algebra.commutes l UW, ← mul_assoc, inv_mul_cancel₀ hUW_ne, one_mul]
    · intro i
      fin_cases i
      · refine ⟨X, ?_, ?_⟩
        · change U⁻¹ * αD X * U = αD X
          rw [hαDX, mul_assoc, ← hU_comm_VD, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]
        · change UW⁻¹ * αW X * UW = αW X
          rw [hαWX, mul_assoc, ← hUWE, ← mul_assoc, inv_mul_cancel₀ hUW_ne, one_mul]
      · refine ⟨Y', ?_, ?_⟩
        · change U⁻¹ * αD Y * U = αD Y'
          rw [hαDY, hconj x1, hσx1]
          simp only [Y', map_add, map_sub, map_mul, map_one, map_ofNat, hαD_om2, hαD_s2, hαD_s12]
        · change UW⁻¹ * αW Y * UW = αW Y'
          rw [hαWY, hUWx1W]
          simp only [Y', map_add, map_sub, map_mul, map_one, map_ofNat, hαW_om2, hαW_s2, hαW_s12]
    · intro i
      fin_cases i
      · refine ⟨DX + (2 : W2)⁻¹ * X⁻¹, ?_, ?_⟩
        · change U⁻¹ * αD DX * U = αD (DX + (2 : W2)⁻¹ * X⁻¹)
          rw [hαDDX, map_add, map_mul, map_inv₀, map_inv₀, map_ofNat, hαDDX, hαDX]
          have hUVDinv : U⁻¹ * VD⁻¹ * U = VD⁻¹ := by
            have h1' : (U⁻¹ * VD * U)⁻¹ = U⁻¹ * VD⁻¹ * U := by
              rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
            rw [← h1', mul_assoc, ← hU_comm_VD, ← mul_assoc, inv_mul_cancel₀ hU, one_mul]
          calc
            U⁻¹ * ((2 : D)⁻¹ * h * VD⁻¹) * U
                = (U⁻¹ * (2 : D)⁻¹ * U) * (U⁻¹ * h * U) * (U⁻¹ * VD⁻¹ * U) := by
                  simp only [mul_assoc, mul_inv_cancel_left₀ hU]
            _ = (2 : D)⁻¹ * (h + 1) * VD⁻¹ := by rw [h2_comm_U, hUh, hUVDinv]
            _ = d0D + (2 : D)⁻¹ * VD⁻¹ := by simp only [d0D, mul_add, add_mul, mul_one]
        · change UW⁻¹ * αW DX * UW = αW (DX + (2 : W2)⁻¹ * X⁻¹)
          rw [hαWDX, map_add, map_mul, map_inv₀, map_inv₀, map_ofNat, hαWDX, hαWX]
          have hUWEinv : UW⁻¹ * E⁻¹ * UW = E⁻¹ := by
            have h1' : (UW⁻¹ * E * UW)⁻¹ = UW⁻¹ * E⁻¹ * UW := by
              rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
            rw [← h1', mul_assoc, ← hUWE, ← mul_assoc, inv_mul_cancel₀ hUW_ne, one_mul]
          calc
            UW⁻¹ * ((2 : W2)⁻¹ * H * E⁻¹) * UW
                = (UW⁻¹ * (2 : W2)⁻¹ * UW) * (UW⁻¹ * H * UW) * (UW⁻¹ * E⁻¹ * UW) := by
                  simp only [mul_assoc, mul_inv_cancel_left₀ hUW_ne]
            _ = (2 : W2)⁻¹ * (H + 1) * E⁻¹ := by rw [h2_comm_UW, hUWH, hUWEinv]
            _ = d0W + (2 : W2)⁻¹ * E⁻¹ := by simp only [d0W, mul_add, add_mul, mul_one]
      · refine ⟨DY', ?_, ?_⟩
        · change U⁻¹ * αD DY * U = αD DY'
          have h_charZero_W1 : CharZero W1 :=
            charZero_of_injective_algebraMap (algebraMap L W1).injective
          have h2_ne_W1 : (2 : W1) ≠ 0 := two_ne_zero
          have hd1_eq : d1 = -((2 : W1)⁻¹ * s * x1⁻¹) := by
            have h1' : (2 : W1) * d1 * x1 = -s := by simp only [s, neg_neg]
            calc
              d1 = (2 : W1)⁻¹ * ((2 : W1) * d1 * x1) * x1⁻¹ := by
                simp only [mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one,
                  inv_mul_cancel_left₀ h2_ne_W1]
              _ = (2 : W1)⁻¹ * (-s) * x1⁻¹ := by rw [h1']
              _ = -((2 : W1)⁻¹ * s * x1⁻¹) := by rw [mul_neg, neg_mul]
          have hαDY' : αD Y' = β (σ x1) := by
            rw [hσx1]
            simp only [Y', map_add, map_sub, map_mul, map_one, map_ofNat, hαD_om2, hαD_s2, hαD_s12]
          rw [hαDDY, hconj d1, hd1_eq]
          simp only [DY', map_neg, map_mul, map_inv₀, map_ofNat, hσs, hαD_s12, hαDY']
        · change UW⁻¹ * αW DY * UW = αW DY'
          have hαWY' : αW Y' = UW⁻¹ * x1W * UW := by
            rw [hUWx1W]
            simp only [Y', map_add, map_sub, map_mul, map_one, map_ofNat, hαW_om2, hαW_s2, hαW_s12]
          have hUW_x1inv : UW⁻¹ * x1W⁻¹ * UW = (UW⁻¹ * x1W * UW)⁻¹ := by
            rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
          rw [hαWDY, hd1W_def]
          simp only [DY', map_neg, map_mul, map_inv₀, map_ofNat, hαW_s12, hαWY', ← hUW_x1inv]
          rw [mul_neg, neg_mul]
          congr 1
          calc
            UW⁻¹ * ((2 : W2)⁻¹ * sW * x1W⁻¹) * UW
                = (UW⁻¹ * (2 : W2)⁻¹ * UW) * (UW⁻¹ * sW * UW) * (UW⁻¹ * x1W⁻¹ * UW) := by
                  simp only [mul_assoc, mul_inv_cancel_left₀ hUW_ne]
            _ = (2 : W2)⁻¹ * s1W * (UW⁻¹ * x1W⁻¹ * UW) := by rw [h2_comm_UW, hUWsW]
  let χ : W2 → W2 := fun w => (hdual w).choose
  have hχD : ∀ w : W2, U⁻¹ * αD w * U = αD (χ w) := fun w => (hdual w).choose_spec.1
  have hχW : ∀ w : W2, UW⁻¹ * αW w * UW = αW (χ w) := fun w => (hdual w).choose_spec.2
  let γ : W2 := X * q2_el * Y⁻¹
  have hU2D : U * U = αD γ := by
    simp only [γ, map_mul, map_inv₀, hαDX, hαD_q2, hαDY]
    have hbg : β q * (β x1)⁻¹ = β gEl := by
      simp only [gEl, map_mul, map_inv₀]
    rw [mul_assoc VD, hbg]
    simp only [VD, mul_assoc, inv_mul_cancel₀ hβgEl_ne, mul_one]
  have hU2W : UW * UW = αW γ := by
    simp only [γ, map_mul, map_inv₀, hαWX, hαW_q2, hαWY]
    rw [← hUW2x1, mul_assoc, mul_inv_cancel₀ hx1W_ne, mul_one]
  -- Span D = αD(W2) + αD(W2) * U
  rcases quad_span_subring αD U hU γ hU2D (fun w => ⟨χ w, hχD w⟩) with ⟨SD, hSD_inv, hSD_iff⟩
  have hspanD : ∀ x : D, ∃ a b : W2, x = αD a + αD b * U := by
    intro x
    rw [← hSD_iff]
    apply hgen SD hSD_inv
    · apply weyl_frac_mem_subring g1 hg1 β SD hSD_inv
      · intro l; rw [hSD_iff]; exact ⟨algebraMap L W2 l, 0, by rw [hαDL]; simp⟩
      · intro i; fin_cases i; rw [hSD_iff]; exact ⟨Y, 0, by change β x1 = _; rw [hαDY]; simp⟩
      · intro i; fin_cases i; rw [hSD_iff]; exact ⟨DY, 0, by change β d1 = _; rw [hαDDY]; simp⟩
    · rw [hSD_iff]
      refine ⟨2 * DX * X, 0, ?_⟩
      simp only [map_zero, zero_mul, add_zero, map_mul, map_ofNat, hαDDX, hαDX, d0D]
      rw [← mul_assoc (2 : D), ← mul_assoc (2 : D), mul_inv_cancel₀ h2_ne_D, one_mul,
          mul_assoc h VD⁻¹ VD, inv_mul_cancel₀ hVD_ne, mul_one]
    · rw [hSD_iff]
      exact ⟨0, 1, by simp⟩
  -- Define Ψ : D →+* W2 by Ψ (αD a + αD b * U) = αW a + αW b * UW
  rcases build_psi_of_quad αD αW U hU hU_mem UW hUW_ne γ hU2D hU2W hdual hspanD with
    ⟨Ψ, hΨ_αD, hΨ_U⟩
  have hΨ_L : ∀ l : L, Ψ (β (algebraMap L W1 l)) = algebraMap L W2 l := by
    intro l
    rw [← hαDL l, hΨ_αD, hαWL]
  have hΨ_x1 : Ψ (β x1) = x1W := by rw [← hαDY, hΨ_αD, hαWY]
  have hΨ_d1 : Ψ (β d1) = d1W := by rw [← hαDDY, hΨ_αD, hαWDY]
  have hΨ_s : Ψ (β s) = sW := by rw [← hαD_s2, hΨ_αD, hαW_s2]
  have hΨ_om : Ψ (β om) = omW := by rw [← hαD_om2, hΨ_αD, hαW_om2]
  have hΨ_VD : Ψ VD = E := by rw [← hαDX, hΨ_αD, hαWX]
  have hΨ_h : Ψ h = H := by
    have hh_eq : h = αD (2 * DX * X) := by
      simp only [map_mul, map_ofNat, hαDDX, hαDX, d0D]
      rw [← mul_assoc (2 : D), ← mul_assoc (2 : D), mul_inv_cancel₀ h2_ne_D, one_mul,
          mul_assoc h VD⁻¹ VD, inv_mul_cancel₀ hVD_ne, mul_one]
    rw [hh_eq, hΨ_αD]
    simp only [map_mul, map_ofNat, hαWDX, hαWX, d0W]
    rw [← mul_assoc (2 : W2), ← mul_assoc (2 : W2), mul_inv_cancel₀ h2_ne_W2, one_mul,
        mul_assoc H E⁻¹ E, inv_mul_cancel₀ hE_ne, mul_one]
  rcases fix_in_psi_of_M0 g1 hg1 g2 hg2 β h U VD hU hgen Ψ τ E H UW sW omW x1W d1W M0
      hM0_ne hx1_ne hΨ_L hΨ_x1 hΨ_d1 hΨ_s hΨ_om hΨ_VD hΨ_h hΨ_U hx1W_def hd1W_def
      hτL hτH hτUW hτsW hτM0 hM02 hM0H hM0UW hM0UsW hX_rec hDY_rec hDX_rec hY_rec with
    ⟨hτ_Ψ, hfix_in_Ψ⟩
  -- Apply H3 to get two commuting Weyl pairs inside W2^tau = Ψ(D)
  have h3inst := @h3 K _ _ _ W2 _ _ g2 hg2 N aN aNm1 hN_def haN_def haNm1_def τ hτL hτX hτY hτDX hτDY hτ2
  rcases h3inst with
    ⟨X1W, D1W, X2W, D2W, hτX1, hτD1, hτX2, hτD2,
     hX12W, hD12W, hDX1W, hDX2W, hD1X2W, hD2X1W, hgenW⟩
  rcases hfix_in_Ψ X1W hτX1 with ⟨X1, hX1⟩
  rcases hfix_in_Ψ D1W hτD1 with ⟨D1, hD1⟩
  rcases hfix_in_Ψ X2W hτX2 with ⟨X2, hX2⟩
  rcases hfix_in_Ψ D2W hτD2 with ⟨D2, hD2⟩
  refine ⟨X1, D1, X2, D2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Ψ.injective; rw [map_mul, map_mul, hX1, hX2, hX12W]
  · apply Ψ.injective; rw [map_mul, map_mul, hD1, hD2, hD12W]
  · apply Ψ.injective; rw [map_mul, map_add, map_mul, map_one, hD1, hX1, hDX1W]
  · apply Ψ.injective; rw [map_mul, map_add, map_mul, map_one, hD2, hX2, hDX2W]
  · apply Ψ.injective; rw [map_mul, map_mul, hD1, hX2, hD1X2W]
  · apply Ψ.injective; rw [map_mul, map_mul, hD2, hX1, hD2X1W]
  · intro S hSinv hSL hSX1 hSD1 hSX2 hSD2
    let SW : Subring W2 := S.map Ψ
    have hSW_inv : ∀ y ∈ SW, y⁻¹ ∈ SW := by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨x⁻¹, hSinv x hx, map_inv₀ Ψ x⟩
    have hSW_L : ∀ l : L, algebraMap L W2 l ∈ SW := fun l =>
      ⟨β (algebraMap L W1 l), hSL l, hΨ_L l⟩
    have hSW_all : ∀ w : W2, τ w = w → w ∈ SW :=
      hgenW SW hSW_inv hSW_L
        ⟨X1, hSX1, hX1⟩ ⟨D1, hSD1, hD1⟩ ⟨X2, hSX2, hX2⟩ ⟨D2, hSD2, hD2⟩
    have hmem_of : ∀ x : D, x ∈ S := by
      intro x
      rcases hSW_all (Ψ x) (hτ_Ψ x) with ⟨x', hx', hEq⟩
      exact Ψ.injective hEq ▸ hx'
    exact ⟨hmem_of (β x1), hmem_of (β d1), hmem_of h, hmem_of U⟩

end OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
