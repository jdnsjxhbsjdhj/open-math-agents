import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

private lemma map_ne_zero_of_inj {A D : Type} [Ring A] [DivisionRing D]
    {h : A →+* D} (hinj : Function.Injective h) {a : A} (ha : a ≠ 0) : h a ≠ 0 := by
  intro h0; exact ha (hinj (by rw [h0, map_zero]))

private lemma right_ore_of_isFractionEmbedding {A D : Type} [Ring A] [DivisionRing D]
    {h : A →+* D} (hh : IsFractionEmbedding h) (a b : A) (hb : b ≠ 0) :
    ∃ u v : A, v ≠ 0 ∧ a * v = b * u := by
  rcases hh.2 ((h b)⁻¹ * h a) with ⟨u, v, hv, hEq⟩
  refine ⟨u, v, hv, ?_⟩
  apply hh.1
  have hb0 : h b ≠ 0 := map_ne_zero_of_inj hh.1 hb
  have hv0 : h v ≠ 0 := map_ne_zero_of_inj hh.1 hv
  have h1 : h b * ((h b)⁻¹ * h a) * h v = h b * (h u * (h v)⁻¹) * h v := by rw [hEq]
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
    have hdv1 : h1 d * h1 v = h1 b * h1 u := by simpa only [map_mul] using congrArg h1 hdv
    have hlhs : h1 a * (h1 b)⁻¹ * (h1 b * h1 u) = h1 a * h1 u := by
      rw [mul_assoc (h1 a), ← mul_assoc (h1 b)⁻¹, inv_mul_cancel₀ hb1, one_mul]
    have hrhs : h1 c * (h1 d)⁻¹ * (h1 d * h1 v) = h1 c * h1 v := by
      rw [mul_assoc (h1 c), ← mul_assoc (h1 d)⁻¹, inv_mul_cancel₀ hd1, one_mul]
    have hmul' : h1 a * (h1 b)⁻¹ * (h1 b * h1 u) = h1 c * (h1 d)⁻¹ * (h1 d * h1 v) := by
      rw [← hdv1, heq]
    rw [hlhs, hrhs] at hmul'
    simpa only [map_mul] using hmul'
  have hdv2 : h2 d * h2 v = h2 b * h2 u := by simpa only [map_mul] using congrArg h2 hdv
  have hau2 : h2 a * h2 u = h2 c * h2 v := by simpa only [map_mul] using congrArg h2 hau
  have hu2 : h2 u = (h2 b)⁻¹ * (h2 d * h2 v) := by
    rw [hdv2, ← mul_assoc, inv_mul_cancel₀ hb2, one_mul]
  calc
    h2 a * (h2 b)⁻¹ = h2 a * (h2 b)⁻¹ * (h2 d * h2 v) * (h2 d * h2 v)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd2 hv2), mul_one]
    _ = h2 a * ((h2 b)⁻¹ * (h2 d * h2 v)) * (h2 d * h2 v)⁻¹ := by rw [mul_assoc (h2 a)]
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
    exact one_ne_zero (by simpa only [map_one, map_zero] using congrArg h1 h0 : (1 : D1) = 0)
  have hφ_one : φ 1 = 1 := by
    rw [hφ_eq 1 1 1 h1_one_ne (by simp), map_one, inv_one, mul_one]
  have hφ_zero : φ 0 = 0 := by
    rw [hφ_eq 0 0 1 h1_one_ne (by simp), map_zero, zero_mul]
  have hφ_add : ∀ x y : D1, φ (x + y) = φ x + φ y := by
    intro x y
    rcases hh1.2 x with ⟨a, b, hb, rfl⟩
    rcases hh1.2 y with ⟨c, d, hd, rfl⟩
    rw [hφ_eq _ a b hb rfl, hφ_eq _ c d hd rfl]
    rcases right_ore_of_isFractionEmbedding hh1 d b hb with ⟨u, v, hv, hdv⟩
    have hdv_ne : d * v ≠ 0 := by
      intro h0
      have h10 : h1 d * h1 v = 0 := by simpa only [map_mul, map_zero] using congrArg h1 h0
      exact mul_ne_zero (map_ne_zero_of_inj hh1.1 hd) (map_ne_zero_of_inj hh1.1 hv) h10
    have hb1 : h1 b ≠ 0 := map_ne_zero_of_inj hh1.1 hb
    have hd1 : h1 d ≠ 0 := map_ne_zero_of_inj hh1.1 hd
    have hv1 : h1 v ≠ 0 := map_ne_zero_of_inj hh1.1 hv
    have hb2 : h2 b ≠ 0 := map_ne_zero_of_inj hh2 hb
    have hd2 : h2 d ≠ 0 := map_ne_zero_of_inj hh2 hd
    have hv2 : h2 v ≠ 0 := map_ne_zero_of_inj hh2 hv
    have hdv1 : h1 d * h1 v = h1 b * h1 u := by simpa only [map_mul] using congrArg h1 hdv
    have hdv2 : h2 d * h2 v = h2 b * h2 u := by simpa only [map_mul] using congrArg h2 hdv
    have hsum1 : h1 a * (h1 b)⁻¹ + h1 c * (h1 d)⁻¹ = h1 (a * u + c * v) * (h1 (d * v))⁻¹ := by
      rw [map_add, map_mul, map_mul, map_mul, add_mul, mul_inv_rev]
      congr 1
      · rw [← mul_inv_rev, hdv1, mul_inv_rev]
        have hu1 : h1 u ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hdv1; exact mul_ne_zero hd1 hv1 hdv1
        calc h1 a * (h1 b)⁻¹ = h1 a * (h1 u * (h1 u)⁻¹) * (h1 b)⁻¹ := by
              rw [mul_inv_cancel₀ hu1, mul_one]
          _ = h1 a * h1 u * ((h1 u)⁻¹ * (h1 b)⁻¹) := by simp only [mul_assoc]
      · calc h1 c * (h1 d)⁻¹ = h1 c * (h1 v * (h1 v)⁻¹) * (h1 d)⁻¹ := by
              rw [mul_inv_cancel₀ hv1, mul_one]
          _ = h1 c * h1 v * ((h1 v)⁻¹ * (h1 d)⁻¹) := by simp only [mul_assoc]
    rw [hφ_eq _ (a * u + c * v) (d * v) hdv_ne hsum1,
        map_add, map_mul, map_mul, map_mul, add_mul, mul_inv_rev]
    congr 1
    · rw [← mul_inv_rev, hdv2, mul_inv_rev]
      have hu2 : h2 u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdv2; exact mul_ne_zero hd2 hv2 hdv2
      calc h2 a * h2 u * ((h2 u)⁻¹ * (h2 b)⁻¹) = h2 a * (h2 u * (h2 u)⁻¹) * (h2 b)⁻¹ := by
            simp only [mul_assoc]
        _ = h2 a * (h2 b)⁻¹ := by rw [mul_inv_cancel₀ hu2, mul_one]
    · calc h2 c * h2 v * ((h2 v)⁻¹ * (h2 d)⁻¹) = h2 c * (h2 v * (h2 v)⁻¹) * (h2 d)⁻¹ := by
            simp only [mul_assoc]
        _ = h2 c * (h2 d)⁻¹ := by rw [mul_inv_cancel₀ hv2, mul_one]
  have hφ_mul : ∀ x y : D1, φ (x * y) = φ x * φ y := by
    intro x y
    rcases hh1.2 x with ⟨a, b, hb, rfl⟩
    rcases hh1.2 y with ⟨c, d, hd, rfl⟩
    rw [hφ_eq _ a b hb rfl, hφ_eq _ c d hd rfl]
    rcases right_ore_of_isFractionEmbedding hh1 c b hb with ⟨u, v, hv, hcv⟩
    have hdv_ne : d * v ≠ 0 := by
      intro h0
      have h10 : h1 d * h1 v = 0 := by simpa only [map_mul, map_zero] using congrArg h1 h0
      exact mul_ne_zero (map_ne_zero_of_inj hh1.1 hd) (map_ne_zero_of_inj hh1.1 hv) h10
    have hb1 : h1 b ≠ 0 := map_ne_zero_of_inj hh1.1 hb
    have hv1 : h1 v ≠ 0 := map_ne_zero_of_inj hh1.1 hv
    have hb2 : h2 b ≠ 0 := map_ne_zero_of_inj hh2 hb
    have hv2 : h2 v ≠ 0 := map_ne_zero_of_inj hh2 hv
    have hcv1 : h1 c * h1 v = h1 b * h1 u := by simpa only [map_mul] using congrArg h1 hcv
    have hcv2 : h2 c * h2 v = h2 b * h2 u := by simpa only [map_mul] using congrArg h2 hcv
    have hprod1 : h1 a * (h1 b)⁻¹ * (h1 c * (h1 d)⁻¹) = h1 (a * u) * (h1 (d * v))⁻¹ := by
      rw [map_mul, map_mul, mul_inv_rev]
      have hmid : (h1 b)⁻¹ * h1 c = h1 u * (h1 v)⁻¹ := by
        calc (h1 b)⁻¹ * h1 c = (h1 b)⁻¹ * (h1 c * h1 v) * (h1 v)⁻¹ := by
              rw [mul_assoc, mul_assoc (h1 c), mul_inv_cancel₀ hv1, mul_one]
          _ = (h1 b)⁻¹ * (h1 b * h1 u) * (h1 v)⁻¹ := by rw [hcv1]
          _ = h1 u * (h1 v)⁻¹ := by rw [← mul_assoc (h1 b)⁻¹, inv_mul_cancel₀ hb1, one_mul]
      calc h1 a * (h1 b)⁻¹ * (h1 c * (h1 d)⁻¹)
            = h1 a * ((h1 b)⁻¹ * h1 c) * (h1 d)⁻¹ := by simp only [mul_assoc]
        _ = h1 a * (h1 u * (h1 v)⁻¹) * (h1 d)⁻¹ := by rw [hmid]
        _ = h1 a * h1 u * ((h1 v)⁻¹ * (h1 d)⁻¹) := by simp only [mul_assoc]
    rw [hφ_eq _ (a * u) (d * v) hdv_ne hprod1, map_mul, map_mul, mul_inv_rev]
    have hmid2 : (h2 b)⁻¹ * h2 c = h2 u * (h2 v)⁻¹ := by
      calc (h2 b)⁻¹ * h2 c = (h2 b)⁻¹ * (h2 c * h2 v) * (h2 v)⁻¹ := by
            rw [mul_assoc, mul_assoc (h2 c), mul_inv_cancel₀ hv2, mul_one]
        _ = (h2 b)⁻¹ * (h2 b * h2 u) * (h2 v)⁻¹ := by rw [hcv2]
        _ = h2 u * (h2 v)⁻¹ := by rw [← mul_assoc (h2 b)⁻¹, inv_mul_cancel₀ hb2, one_mul]
    calc h2 a * h2 u * ((h2 v)⁻¹ * (h2 d)⁻¹)
          = h2 a * (h2 u * (h2 v)⁻¹) * (h2 d)⁻¹ := by simp only [mul_assoc]
      _ = h2 a * ((h2 b)⁻¹ * h2 c) * (h2 d)⁻¹ := by rw [← hmid2]
      _ = h2 a * (h2 b)⁻¹ * (h2 c * (h2 d)⁻¹) := by simp only [mul_assoc]
  refine ⟨{ toFun := φ, map_one' := hφ_one, map_mul' := hφ_mul,
            map_zero' := hφ_zero, map_add' := hφ_add }, fun a => ?_⟩
  change φ (h1 a) = h2 a
  rw [hφ_eq (h1 a) a 1 h1_one_ne (by simp), map_one, inv_one, mul_one]

private lemma weyl_frac_eq_on_gens
    {L W D : Type} [Field L] [DivisionRing W] [Algebra L W] [DivisionRing D]
    {r : ℕ} (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (f1 f2 : W →+* D)
    (hL : ∀ l : L, f1 (algebraMap L W l) = f2 (algebraMap L W l))
    (hv : ∀ v : Fin r ⊕ Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L v))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L v)))) :
    ∀ w : W, f1 w = f2 w := by
  have hfree : ∀ a : Operators L r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) a)) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) a)) := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 l =>
      change f1 (g (algebraMap L (WeylAlgebra L r) l)) =
        f2 (g (algebraMap L (WeylAlgebra L r) l))
      rw [g.commutes l]; exact hL l
    | grade1 v => exact hv v
    | add x y hx' hy' => simp only [map_add, hx', hy']
    | mul x y hx' hy' => simp only [map_mul, hx', hy']
  have hA : ∀ a : WeylAlgebra L r, f1 (g a) = f2 (g a) := by
    intro a; induction a using Quotient.inductionOn' with | h x => exact hfree x
  intro w
  rcases hg.2 w with ⟨a, b, _, rfl⟩
  change f1 (g a * (g b)⁻¹) = f2 (g a * (g b)⁻¹)
  rw [map_mul, map_inv₀, map_mul, map_inv₀, hA a, hA b]

private lemma weyl_frac_mem_subring
    {L W : Type} [Field L] [DivisionRing W] [Algebra L W]
    {r : ℕ} (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (S : Subring W) (hSinv : ∀ x ∈ S, x⁻¹ ∈ S)
    (hL : ∀ l : L, algebraMap L W l ∈ S)
    (hv : ∀ v : Fin r ⊕ Fin r, g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L v)) ∈ S) :
    ∀ w : W, w ∈ S := by
  have hfree : ∀ a : Operators L r, g (RingCon.mk' (ringConGen (WeylRel L r)) a) ∈ S := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 l =>
      change g (algebraMap L (WeylAlgebra L r) l) ∈ S
      rw [g.commutes l]; exact hL l
    | grade1 v => exact hv v
    | add x y hx' hy' => rw [map_add, map_add]; exact S.add_mem hx' hy'
    | mul x y hx' hy' => rw [map_mul, map_mul]; exact S.mul_mem hx' hy'
  have hA : ∀ a : WeylAlgebra L r, g a ∈ S := by
    intro a; induction a using Quotient.inductionOn' with | h x => exact hfree x
  intro w
  rcases hg.2 w with ⟨a, b, _, rfl⟩
  exact S.mul_mem (hA a) (hSinv _ (hA b))

section Simplicity

variable {F : Type} [Field F] [CharZero F]

private def wGen (v : Fin 2 ⊕ Fin 2) : WeylAlgebra F 2 :=
  RingCon.mk' (ringConGen (WeylRel F 2)) (FreeAlgebra.ι F v)

private abbrev wX : WeylAlgebra F 2 := wGen (.inl 0)
private abbrev wY : WeylAlgebra F 2 := wGen (.inl 1)
private abbrev wDX : WeylAlgebra F 2 := wGen (.inr 0)
private abbrev wDY : WeylAlgebra F 2 := wGen (.inr 1)

private lemma w_rel {a b : Operators F 2} (h : WeylRel F 2 a b) :
    RingCon.mk' (ringConGen (WeylRel F 2)) a = RingCon.mk' (ringConGen (WeylRel F 2)) b :=
  Quotient.sound' (RingConGen.Rel.of _ _ h)

private lemma wX_wY : (wX : WeylAlgebra F 2) * wY = wY * wX := by
  simpa only [wX, wY, wGen, map_mul] using w_rel (WeylRel.positions (K := F) (r := 2) 0 1)

private lemma wDX_wDY : (wDX : WeylAlgebra F 2) * wDY = wDY * wDX := by
  simpa only [wDX, wDY, wGen, map_mul] using w_rel (WeylRel.derivatives (K := F) (r := 2) 0 1)

private lemma wDX_wX : (wDX : WeylAlgebra F 2) * wX = wX * wDX + 1 := by
  simpa only [wDX, wX, wGen, map_mul, map_add, map_one, ↓reduceIte] using
    w_rel (WeylRel.mixed (K := F) (r := 2) 0 0)

private lemma wDY_wY : (wDY : WeylAlgebra F 2) * wY = wY * wDY + 1 := by
  simpa only [wDY, wY, wGen, map_mul, map_add, map_one, ↓reduceIte] using
    w_rel (WeylRel.mixed (K := F) (r := 2) 1 1)

private lemma wDX_wY : (wDX : WeylAlgebra F 2) * wY = wY * wDX := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simpa only [wDX, wY, wGen, map_mul, map_add, map_zero, hne, ↓reduceIte, add_zero] using
    w_rel (WeylRel.mixed (K := F) (r := 2) 0 1)

private lemma wDY_wX : (wDY : WeylAlgebra F 2) * wX = wX * wDY := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simpa only [wDY, wX, wGen, map_mul, map_add, map_zero, hne, ↓reduceIte, add_zero] using
    w_rel (WeylRel.mixed (K := F) (r := 2) 1 0)

private lemma comm_pow_right {R : Type} [Ring R] {a b : R} (h : a * b = b * a) (n : ℕ) :
    a * b ^ n = b ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc]

private lemma comm_pow_left {R : Type} [Ring R] {a b : R} (h : a * b = b * a) (n : ℕ) :
    a ^ n * b = b * a ^ n := (comm_pow_right h.symm n).symm

private lemma weyl_pow_right {R : Type} [Ring R] {d x : R} (h : d * x = x * d + 1) (n : ℕ) :
    d * x ^ n = x ^ n * d + (n : R) * x ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using h
    | succ k =>
      have hk : k + 1 - 1 = k := rfl
      have hsucc : k + 1 + 1 - 1 = k + 1 := rfl
      rw [pow_succ' x (k + 1), ← mul_assoc, h, add_mul, one_mul, mul_assoc, ih, hk, hsucc]
      rw [mul_add, ← mul_assoc x (x ^ (k + 1)) d, ← pow_succ' x (k + 1)]
      have hxcomm : x * (((k + 1 : ℕ) : R) * x ^ k) = ((k + 1 : ℕ) : R) * x ^ (k + 1) := by
        rw [← mul_assoc, ← Nat.cast_commute (k + 1) x, mul_assoc, ← pow_succ']
      rw [hxcomm]; simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; abel

private lemma weyl_pow_left {R : Type} [Ring R] {d x : R} (h : d * x = x * d + 1) (n : ℕ) :
    d ^ n * x = x * d ^ n + (n : R) * d ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using h
    | succ k =>
      have hk : k + 1 - 1 = k := rfl
      have hsucc : k + 1 + 1 - 1 = k + 1 := rfl
      rw [pow_succ d (k + 1), mul_assoc, h, mul_add, mul_one, ← mul_assoc, ih, hk, hsucc]
      rw [add_mul, mul_assoc x (d ^ (k + 1)) d, ← pow_succ d (k + 1)]
      rw [mul_assoc (((k + 1 : ℕ) : R)) (d ^ k) d, ← pow_succ d k]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; abel

private def normalMon (e : Fin 4 →₀ ℕ) : WeylAlgebra F 2 :=
  (wX : WeylAlgebra F 2) ^ (e 0) * wY ^ (e 1) * wDX ^ (e 2) * wDY ^ (e 3)

private def normalEval (P : (Fin 4 →₀ ℕ) →₀ F) : WeylAlgebra F 2 :=
  P.sum fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e

private lemma normalEval_add (P Q : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (P + Q) = normalEval P + normalEval Q := by
  unfold normalEval
  rw [Finsupp.sum_add_index']
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_single (e : Fin 4 →₀ ℕ) (c : F) :
    normalEval (Finsupp.single e c) = algebraMap F (WeylAlgebra F 2) c * normalMon e := by
  unfold normalEval; rw [Finsupp.sum_single_index]; rw [map_zero, zero_mul]

private lemma normalEval_smul (a : F) (P : (Fin 4 →₀ ℕ) →₀ F) :
    algebraMap F (WeylAlgebra F 2) a * normalEval P = normalEval (a • P) := by
  unfold normalEval
  rw [Finsupp.mul_sum]
  rw [Finsupp.sum_of_support_subset (a • P) Finsupp.support_smul _ (fun e _ => by rw [map_zero, zero_mul])]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private lemma wX_mul_normalMon (e : Fin 4 →₀ ℕ) :
    (wX : WeylAlgebra F 2) * normalMon e = normalMon (e + Finsupp.single 0 1) := by
  unfold normalMon
  have h0 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 0 = e 0 + 1 := by simp
  have h1 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have h2 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have h3 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  rw [h0, h1, h2, h3, pow_succ']; simp only [mul_assoc]

private lemma wY_mul_normalMon (e : Fin 4 →₀ ℕ) :
    (wY : WeylAlgebra F 2) * normalMon e = normalMon (e + Finsupp.single 1 1) := by
  unfold normalMon
  have h0 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have h1 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 1 = e 1 + 1 := by simp
  have h2 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have h3 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  rw [h0, h1, h2, h3, pow_succ' (wY : WeylAlgebra F 2)]
  calc
    (wY : WeylAlgebra F 2) * (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3)
        = (wY * wX ^ e 0) * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 := by simp only [mul_assoc]
    _ = (wX ^ e 0 * wY) * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 := by
        rw [comm_pow_right wX_wY.symm (e 0)]
    _ = wX ^ e 0 * (wY * wY ^ e 1) * wDX ^ e 2 * wDY ^ e 3 := by simp only [mul_assoc]

private lemma wDX_mul_normalMon (e : Fin 4 →₀ ℕ) :
    (wDX : WeylAlgebra F 2) * normalMon e =
      normalMon (e + Finsupp.single 2 1) +
      algebraMap F (WeylAlgebra F 2) (e 0 : F) * normalMon (e - Finsupp.single 0 1) := by
  unfold normalMon
  have h20 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have h21 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have h22 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 2 = e 2 + 1 := by simp
  have h23 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  have hs0 : (e - Finsupp.single (0 : Fin 4) (1 : ℕ)) 0 = e 0 - 1 := by simp
  have hs1 : (e - Finsupp.single (0 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have hs2 : (e - Finsupp.single (0 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have hs3 : (e - Finsupp.single (0 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  rw [h20, h21, h22, h23, hs0, hs1, hs2, hs3, pow_succ' (wDX : WeylAlgebra F 2)]
  have hcast : ((e 0 : ℕ) : WeylAlgebra F 2) = algebraMap F (WeylAlgebra F 2) (e 0 : F) := by simp
  calc
    (wDX : WeylAlgebra F 2) * (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3)
        = (wDX * wX ^ e 0) * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 := by simp only [mul_assoc]
    _ = (wX ^ e 0 * wDX + (e 0 : WeylAlgebra F 2) * wX ^ (e 0 - 1)) *
          wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 := by rw [weyl_pow_right wDX_wX (e 0)]
    _ = wX ^ e 0 * (wDX * wY ^ e 1) * wDX ^ e 2 * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 0 : F) *
          (wX ^ (e 0 - 1) * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3) := by
        rw [hcast]; simp only [add_mul, mul_assoc]
    _ = wX ^ e 0 * wY ^ e 1 * (wDX * wDX ^ e 2) * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 0 : F) *
          (wX ^ (e 0 - 1) * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3) := by
        rw [comm_pow_right wDX_wY (e 1)]; simp only [mul_assoc]

private lemma wDY_mul_normalMon (e : Fin 4 →₀ ℕ) :
    (wDY : WeylAlgebra F 2) * normalMon e =
      normalMon (e + Finsupp.single 3 1) +
      algebraMap F (WeylAlgebra F 2) (e 1 : F) * normalMon (e - Finsupp.single 1 1) := by
  unfold normalMon
  have h30 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have h31 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have h32 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have h33 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 3 = e 3 + 1 := by simp
  have hs0 : (e - Finsupp.single (1 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have hs1 : (e - Finsupp.single (1 : Fin 4) (1 : ℕ)) 1 = e 1 - 1 := by simp
  have hs2 : (e - Finsupp.single (1 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have hs3 : (e - Finsupp.single (1 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  rw [h30, h31, h32, h33, hs0, hs1, hs2, hs3, pow_succ' (wDY : WeylAlgebra F 2)]
  have hcast : ((e 1 : ℕ) : WeylAlgebra F 2) = algebraMap F (WeylAlgebra F 2) (e 1 : F) := by simp
  have hcomm_cast : ∀ a : WeylAlgebra F 2, a * algebraMap F (WeylAlgebra F 2) (e 1 : F) =
      algebraMap F (WeylAlgebra F 2) (e 1 : F) * a := fun a => (Algebra.commutes _ a).symm
  calc
    (wDY : WeylAlgebra F 2) * (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3)
        = (wDY * wX ^ e 0) * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 := by simp only [mul_assoc]
    _ = wX ^ e 0 * (wDY * wY ^ e 1) * wDX ^ e 2 * wDY ^ e 3 := by
        rw [comm_pow_right wDY_wX (e 0)]; simp only [mul_assoc]
    _ = wX ^ e 0 * (wY ^ e 1 * wDY + (e 1 : WeylAlgebra F 2) * wY ^ (e 1 - 1)) *
          wDX ^ e 2 * wDY ^ e 3 := by rw [weyl_pow_right wDY_wY (e 1)]
    _ = wX ^ e 0 * wY ^ e 1 * (wDY * wDX ^ e 2) * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 1 : F) *
          (wX ^ e 0 * wY ^ (e 1 - 1) * wDX ^ e 2 * wDY ^ e 3) := by
        rw [hcast]; simp only [mul_add, add_mul, mul_assoc]; congr 1
        rw [← mul_assoc (wX ^ e 0), hcomm_cast (wX ^ e 0), mul_assoc]
    _ = wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * (wDY * wDY ^ e 3) +
        algebraMap F (WeylAlgebra F 2) (e 1 : F) *
          (wX ^ e 0 * wY ^ (e 1 - 1) * wDX ^ e 2 * wDY ^ e 3) := by
        rw [comm_pow_right wDX_wDY.symm (e 2)]; simp only [mul_assoc]

private lemma normalMon_mul_wDX (e : Fin 4 →₀ ℕ) :
    normalMon e * (wDX : WeylAlgebra F 2) = normalMon (e + Finsupp.single 2 1) := by
  unfold normalMon
  have h20 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have h21 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have h22 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 2 = e 2 + 1 := by simp
  have h23 : (e + Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  rw [h20, h21, h22, h23, pow_succ (wDX : WeylAlgebra F 2)]
  calc
    (wX : WeylAlgebra F 2) ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 * wDX
        = wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * (wDY ^ e 3 * wDX) := by simp only [mul_assoc]
    _ = wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * (wDX * wDY ^ e 3) := by
        rw [comm_pow_left wDX_wDY.symm (e 3)]
    _ = wX ^ e 0 * wY ^ e 1 * (wDX ^ e 2 * wDX) * wDY ^ e 3 := by simp only [mul_assoc]

private lemma normalMon_mul_wDY (e : Fin 4 →₀ ℕ) :
    normalMon e * (wDY : WeylAlgebra F 2) = normalMon (e + Finsupp.single 3 1) := by
  unfold normalMon
  have h30 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have h31 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have h32 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have h33 : (e + Finsupp.single (3 : Fin 4) (1 : ℕ)) 3 = e 3 + 1 := by simp
  rw [h30, h31, h32, h33, pow_succ (wDY : WeylAlgebra F 2)]; simp only [mul_assoc]

private lemma normalMon_mul_wX (e : Fin 4 →₀ ℕ) :
    normalMon e * (wX : WeylAlgebra F 2) =
      normalMon (e + Finsupp.single 0 1) +
      algebraMap F (WeylAlgebra F 2) (e 2 : F) * normalMon (e - Finsupp.single 2 1) := by
  unfold normalMon
  have h00 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 0 = e 0 + 1 := by simp
  have h01 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have h02 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have h03 : (e + Finsupp.single (0 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  have hs0 : (e - Finsupp.single (2 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have hs1 : (e - Finsupp.single (2 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have hs2 : (e - Finsupp.single (2 : Fin 4) (1 : ℕ)) 2 = e 2 - 1 := by simp
  have hs3 : (e - Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  rw [h00, h01, h02, h03, hs0, hs1, hs2, hs3, pow_succ (wX : WeylAlgebra F 2)]
  have hcast : ((e 2 : ℕ) : WeylAlgebra F 2) = algebraMap F (WeylAlgebra F 2) (e 2 : F) := by simp
  have hcomm_cast : ∀ a : WeylAlgebra F 2, a * algebraMap F (WeylAlgebra F 2) (e 2 : F) =
      algebraMap F (WeylAlgebra F 2) (e 2 : F) * a := fun a => (Algebra.commutes _ a).symm
  calc
    (wX : WeylAlgebra F 2) ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 * wX
        = wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * (wDY ^ e 3 * wX) := by simp only [mul_assoc]
    _ = wX ^ e 0 * wY ^ e 1 * (wDX ^ e 2 * wX) * wDY ^ e 3 := by
        rw [comm_pow_left wDY_wX (e 3)]; simp only [mul_assoc]
    _ = wX ^ e 0 * wY ^ e 1 * (wX * wDX ^ e 2 + (e 2 : WeylAlgebra F 2) * wDX ^ (e 2 - 1)) *
          wDY ^ e 3 := by rw [weyl_pow_left wDX_wX (e 2)]
    _ = wX ^ e 0 * (wY ^ e 1 * wX) * wDX ^ e 2 * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 2 : F) *
          (wX ^ e 0 * wY ^ e 1 * wDX ^ (e 2 - 1) * wDY ^ e 3) := by
        rw [hcast]; simp only [mul_add, add_mul, mul_assoc]; congr 1
        rw [← mul_assoc (wX ^ e 0), ← mul_assoc (wX ^ e 0 * wY ^ e 1), hcomm_cast (wX ^ e 0 * wY ^ e 1)]
        simp only [mul_assoc]
    _ = wX ^ e 0 * wX * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 2 : F) *
          (wX ^ e 0 * wY ^ e 1 * wDX ^ (e 2 - 1) * wDY ^ e 3) := by
        rw [comm_pow_left wX_wY.symm (e 1)]; simp only [mul_assoc]

private lemma normalMon_mul_wY (e : Fin 4 →₀ ℕ) :
    normalMon e * (wY : WeylAlgebra F 2) =
      normalMon (e + Finsupp.single 1 1) +
      algebraMap F (WeylAlgebra F 2) (e 3 : F) * normalMon (e - Finsupp.single 3 1) := by
  unfold normalMon
  have h10 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have h11 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 1 = e 1 + 1 := by simp
  have h12 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have h13 : (e + Finsupp.single (1 : Fin 4) (1 : ℕ)) 3 = e 3 := by simp
  have hs0 : (e - Finsupp.single (3 : Fin 4) (1 : ℕ)) 0 = e 0 := by simp
  have hs1 : (e - Finsupp.single (3 : Fin 4) (1 : ℕ)) 1 = e 1 := by simp
  have hs2 : (e - Finsupp.single (3 : Fin 4) (1 : ℕ)) 2 = e 2 := by simp
  have hs3 : (e - Finsupp.single (3 : Fin 4) (1 : ℕ)) 3 = e 3 - 1 := by simp
  rw [h10, h11, h12, h13, hs0, hs1, hs2, hs3, pow_succ (wY : WeylAlgebra F 2)]
  have hcast : ((e 3 : ℕ) : WeylAlgebra F 2) = algebraMap F (WeylAlgebra F 2) (e 3 : F) := by simp
  have hcomm_cast : ∀ a : WeylAlgebra F 2, a * algebraMap F (WeylAlgebra F 2) (e 3 : F) =
      algebraMap F (WeylAlgebra F 2) (e 3 : F) * a := fun a => (Algebra.commutes _ a).symm
  calc
    (wX : WeylAlgebra F 2) ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ e 3 * wY
        = wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * (wDY ^ e 3 * wY) := by simp only [mul_assoc]
    _ = wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * (wY * wDY ^ e 3 + (e 3 : WeylAlgebra F 2) * wDY ^ (e 3 - 1)) := by
        rw [weyl_pow_left wDY_wY (e 3)]
    _ = wX ^ e 0 * wY ^ e 1 * (wDX ^ e 2 * wY) * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 3 : F) *
          (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ (e 3 - 1)) := by
        rw [hcast]; simp only [mul_add, mul_assoc]; congr 1
        rw [← mul_assoc (wX ^ e 0), ← mul_assoc (wX ^ e 0 * wY ^ e 1),
            ← mul_assoc (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2),
            hcomm_cast (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2)]
        simp only [mul_assoc]
    _ = wX ^ e 0 * (wY ^ e 1 * wY) * wDX ^ e 2 * wDY ^ e 3 +
        algebraMap F (WeylAlgebra F 2) (e 3 : F) *
          (wX ^ e 0 * wY ^ e 1 * wDX ^ e 2 * wDY ^ (e 3 - 1)) := by
        rw [comm_pow_left wDX_wY (e 2)]; simp only [mul_assoc]

private lemma normalEval_surj : Function.Surjective (normalEval (F := F)) := by
  let S : Set (WeylAlgebra F 2) := Set.range (normalEval (F := F))
  have h0 : (0 : WeylAlgebra F 2) ∈ S := ⟨0, by simp [normalEval]⟩
  have h1 : (1 : WeylAlgebra F 2) ∈ S := ⟨Finsupp.single 0 1, by simp [normalEval, normalMon]⟩
  have hadd : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S := by
    rintro a b ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P + Q, normalEval_add P Q⟩
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → WeylAlgebra F 2),
      (∀ i ∈ s, f i ∈ S) → (∑ i ∈ s, f i) ∈ S := by
    intro ι s f hf; classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hsmul : ∀ (c : F) {b}, b ∈ S → algebraMap F (WeylAlgebra F 2) c * b ∈ S := by
    rintro c b ⟨P, rfl⟩; exact ⟨c • P, (normalEval_smul c P).symm⟩
  have hX : ∀ {b}, b ∈ S → (wX : WeylAlgebra F 2) * b ∈ S := by
    rintro b ⟨P, rfl⟩; unfold normalEval; rw [Finsupp.sum, Finset.mul_sum]; apply hsum; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wX).symm, mul_assoc, wX_mul_normalMon]
    exact ⟨Finsupp.single _ _, normalEval_single _ _⟩
  have hY : ∀ {b}, b ∈ S → (wY : WeylAlgebra F 2) * b ∈ S := by
    rintro b ⟨P, rfl⟩; unfold normalEval; rw [Finsupp.sum, Finset.mul_sum]; apply hsum; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wY).symm, mul_assoc, wY_mul_normalMon]
    exact ⟨Finsupp.single _ _, normalEval_single _ _⟩
  have hDX : ∀ {b}, b ∈ S → (wDX : WeylAlgebra F 2) * b ∈ S := by
    rintro b ⟨P, rfl⟩; unfold normalEval; rw [Finsupp.sum, Finset.mul_sum]; apply hsum; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wDX).symm, mul_assoc, wDX_mul_normalMon, mul_add,
        ← mul_assoc, ← map_mul]
    exact hadd ⟨Finsupp.single _ _, normalEval_single _ _⟩ ⟨Finsupp.single _ _, normalEval_single _ _⟩
  have hDY : ∀ {b}, b ∈ S → (wDY : WeylAlgebra F 2) * b ∈ S := by
    rintro b ⟨P, rfl⟩; unfold normalEval; rw [Finsupp.sum, Finset.mul_sum]; apply hsum; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wDY).symm, mul_assoc, wDY_mul_normalMon, mul_add,
        ← mul_assoc, ← map_mul]
    exact hadd ⟨Finsupp.single _ _, normalEval_single _ _⟩ ⟨Finsupp.single _ _, normalEval_single _ _⟩
  have hfree : ∀ a : Operators F 2, ∀ b ∈ S,
      RingCon.mk' (ringConGen (WeylRel F 2)) a * b ∈ S := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 c => intro b hb; exact hsmul c hb
    | grade1 v =>
      intro b hb; cases v with
      | inl i => fin_cases i; exact hX hb; exact hY hb
      | inr i => fin_cases i; exact hDX hb; exact hDY hb
    | add x y hx hy => intro b hb; rw [map_add, add_mul]; exact hadd (hx b hb) (hy b hb)
    | mul x y hx hy => intro b hb; rw [map_mul, mul_assoc]; exact hx _ (hy b hb)
  intro a
  induction a using Quotient.inductionOn' with
  | h x =>
    change RingCon.mk' (ringConGen (WeylRel F 2)) x ∈ S
    simpa only [mul_one] using hfree x 1 h1

private noncomputable def diffMon (i : Fin 4) (P : (Fin 4 →₀ ℕ) →₀ F) : (Fin 4 →₀ ℕ) →₀ F :=
  P.sum fun e c => Finsupp.single (e - Finsupp.single i 1) (c * (e i : F))

private lemma diffMon_apply (i : Fin 4) (P : (Fin 4 →₀ ℕ) →₀ F) (e : Fin 4 →₀ ℕ) :
    diffMon i P e = P (e + Finsupp.single i 1) * ((e i + 1 : ℕ) : F) := by
  classical
  unfold diffMon
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  have hterm : ∀ e' : Fin 4 →₀ ℕ,
      (Finsupp.single (e' - Finsupp.single i 1) (P e' * (e' i : F))) e =
      if e' = e + Finsupp.single i 1 then P e' * (e' i : F) else 0 := by
    intro e'; rw [Finsupp.single_apply]
    by_cases h0 : e' i = 0
    · simp only [h0, Nat.cast_zero, mul_zero, ite_self]
    · have hiff : e' - Finsupp.single i 1 = e ↔ e' = e + Finsupp.single i 1 := by
        constructor
        · intro heq; ext j
          have hj := congrArg (fun f : Fin 4 →₀ ℕ => f j) heq
          by_cases hji : j = i
          · subst hji; simp at hj ⊢; omega
          · simp [hji] at hj ⊢; exact hj
        · intro heq; rw [heq]; ext j; simp
      by_cases h : e' = e + Finsupp.single i 1
      · simp [h]
      · simp [h, mt hiff.mp h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · simp
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]

private lemma normalEval_diffMon0 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 0 P) = (wDX : WeylAlgebra F 2) * normalEval P - normalEval P * wDX := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wDX).symm, mul_assoc, wDX_mul_normalMon,
        mul_assoc, normalMon_mul_wDX, mul_add, ← mul_assoc, ← map_mul]; abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_diffMon1 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 1 P) = (wDY : WeylAlgebra F 2) * normalEval P - normalEval P * wDY := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wDY).symm, mul_assoc, wDY_mul_normalMon,
        mul_assoc, normalMon_mul_wDY, mul_add, ← mul_assoc, ← map_mul]; abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_diffMon2 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 2 P) = normalEval P * (wX : WeylAlgebra F 2) - wX * normalEval P := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wX).symm, mul_assoc (algebraMap F (WeylAlgebra F 2) (P e)) wX,
        wX_mul_normalMon, mul_assoc, normalMon_mul_wX, mul_add, ← mul_assoc, ← map_mul]; abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_diffMon3 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 3 P) = normalEval P * (wY : WeylAlgebra F 2) - wY * normalEval P := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wY).symm, mul_assoc (algebraMap F (WeylAlgebra F 2) (P e)) wY,
        wY_mul_normalMon, mul_assoc, normalMon_mul_wY, mul_add, ← mul_assoc, ← map_mul]; abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private def monDeg (e : Fin 4 →₀ ℕ) : ℕ := e 0 + e 1 + e 2 + e 3
private def polyDeg (P : (Fin 4 →₀ ℕ) →₀ F) : ℕ := P.support.sup monDeg

private lemma normalEval_eq_zero_of_map_eq_zero {D : Type} [DivisionRing D]
    (Φ : WeylAlgebra F 2 →+* D) :
    ∀ (d : ℕ) (P : (Fin 4 →₀ ℕ) →₀ F), polyDeg P ≤ d → Φ (normalEval P) = 0 → P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hdeg hΦ; ext e
    by_cases he : e = 0
    · subst he; by_contra hP0
      have hsupp : P.support = {0} := by
        ext x; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hx
          have hle : monDeg x ≤ 0 := le_trans (Finset.le_sup (f := monDeg) (Finsupp.mem_support_iff.mpr hx)) hdeg
          ext i; fin_cases i <;> simp [monDeg] at hle ⊢ <;> omega
        · rintro rfl; exact hP0
      have hneval : normalEval P = algebraMap F (WeylAlgebra F 2) (P 0) := by
        unfold normalEval; rw [Finsupp.sum, hsupp, Finset.sum_singleton]; simp [normalMon]
      rw [hneval] at hΦ
      have h1 : Φ 1 = 0 := by
        have hmul : algebraMap F (WeylAlgebra F 2) (P 0) * algebraMap F (WeylAlgebra F 2) (P 0)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hP0, map_one]
        rw [← hmul, map_mul, hΦ, zero_mul]
      rw [map_one] at h1; exact one_ne_zero h1
    · by_contra hPe
      have hle : monDeg e ≤ 0 := le_trans (Finset.le_sup (f := monDeg) (Finsupp.mem_support_iff.mpr hPe)) hdeg
      apply he; ext i; fin_cases i <;> simp [monDeg] at hle ⊢ <;> omega
  | succ d ih =>
    intro P hdeg hΦ
    have hdiff_deg : ∀ i : Fin 4, polyDeg (diffMon i P) ≤ d := by
      intro i; unfold polyDeg; apply Finset.sup_le; intro e he
      have hne : diffMon i P e ≠ 0 := Finsupp.mem_support_iff.mp he
      rw [diffMon_apply] at hne
      have hPne : P (e + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hne
      have hle : monDeg (e + Finsupp.single i 1) ≤ d + 1 :=
        le_trans (Finset.le_sup (f := monDeg) (Finsupp.mem_support_iff.mpr hPne)) hdeg
      have hinc : monDeg (e + Finsupp.single i 1) = monDeg e + 1 := by
        fin_cases i <;> simp [monDeg] <;> omega
      omega
    have hdiff_zero : ∀ i : Fin 4, diffMon i P = 0 := by
      intro i; apply ih (diffMon i P) (hdiff_deg i)
      fin_cases i
      · change Φ (normalEval (diffMon 0 P)) = 0
        rw [normalEval_diffMon0, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_zero]
      · change Φ (normalEval (diffMon 1 P)) = 0
        rw [normalEval_diffMon1, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_zero]
      · change Φ (normalEval (diffMon 2 P)) = 0
        rw [normalEval_diffMon2, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_zero]
      · change Φ (normalEval (diffMon 3 P)) = 0
        rw [normalEval_diffMon3, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_zero]
    have hdeg0 : polyDeg P ≤ 0 := by
      unfold polyDeg; apply Finset.sup_le; intro e he
      have hPe : P e ≠ 0 := Finsupp.mem_support_iff.mp he
      have hcomp : ∀ i : Fin 4, e i = 0 := by
        intro i; by_contra hi
        let e' : Fin 4 →₀ ℕ := e - Finsupp.single i 1
        have he' : e' + Finsupp.single i 1 = e := by
          ext j; by_cases hji : j = i
          · subst hji; simp [e']; omega
          · simp [e', hji]
        have hval := congrArg (fun Q : (Fin 4 →₀ ℕ) →₀ F => Q e') (hdiff_zero i)
        rw [diffMon_apply, he', Finsupp.zero_apply] at hval
        exact mul_ne_zero hPe (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hval
      simp [monDeg, hcomp 0, hcomp 1, hcomp 2, hcomp 3]
    exact ih P (le_trans hdeg0 (Nat.zero_le d)) hΦ

private lemma weyl2_injective {D : Type} [DivisionRing D] (Φ : WeylAlgebra F 2 →+* D) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rcases normalEval_surj a with ⟨P, rfl⟩
  rw [normalEval_eq_zero_of_map_eq_zero Φ (polyDeg P) P le_rfl ha]; simp [normalEval]

end Simplicity

private lemma freeLiftRingHom {L W : Type} [Field L] [DivisionRing W]
    (alg : L →+* W) (hcomm : ∀ l x, alg l * x = x * alg l) (g : Fin 2 ⊕ Fin 2 → W) :
    ∃ f : Operators L 2 →+* W,
      (∀ l : L, f (algebraMap L (Operators L 2) l) = alg l) ∧
      (∀ v : Fin 2 ⊕ Fin 2, f (FreeAlgebra.ι L v) = g v) := by
  letI : Algebra L W :=
    { smul := fun l x => alg l * x
      algebraMap := alg
      commutes' := hcomm
      smul_def' := fun _ _ => rfl }
  refine ⟨(FreeAlgebra.lift L g).toRingHom, fun l => (FreeAlgebra.lift L g).commutes l, fun v => ?_⟩
  change FreeAlgebra.lift L g (FreeAlgebra.ι L v) = g v
  simp

private lemma extend_scalar_hom {L W : Type} [Field L] [CharZero L] [DivisionRing W] [Algebra L W]
    (g2 : WeylAlgebra L 2 →ₐ[L] W) (hg2 : IsFractionEmbedding g2.toRingHom) (φ : L →+* L) :
    ∃ Φ : W →+* W,
      (∀ l : L, Φ (algebraMap L W l) = algebraMap L W (φ l)) ∧
      (∀ v : Fin 2 ⊕ Fin 2,
        Φ (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) =
        g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) := by
  let g := fun v => g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))
  rcases freeLiftRingHom ((algebraMap L W).comp φ) (fun l x => Algebra.commutes (φ l) x) g with
    ⟨fFree, hfL, hι⟩
  have hXY : g (.inl 0) * g (.inl 1) = g (.inl 1) * g (.inl 0) := by
    simpa only [g, wX, wY, wGen, map_mul] using congrArg g2 (wX_wY (F := L))
  have hDXDY : g (.inr 0) * g (.inr 1) = g (.inr 1) * g (.inr 0) := by
    simpa only [g, wDX, wDY, wGen, map_mul] using congrArg g2 (wDX_wDY (F := L))
  have hDXX : g (.inr 0) * g (.inl 0) = g (.inl 0) * g (.inr 0) + 1 := by
    simpa only [g, wDX, wX, wGen, map_mul, map_add, map_one] using congrArg g2 (wDX_wX (F := L))
  have hDYY : g (.inr 1) * g (.inl 1) = g (.inl 1) * g (.inr 1) + 1 := by
    simpa only [g, wDY, wY, wGen, map_mul, map_add, map_one] using congrArg g2 (wDY_wY (F := L))
  have hDXY : g (.inr 0) * g (.inl 1) = g (.inl 1) * g (.inr 0) := by
    simpa only [g, wDX, wY, wGen, map_mul] using congrArg g2 (wDX_wY (F := L))
  have hDYX : g (.inr 1) * g (.inl 0) = g (.inl 0) * g (.inr 1) := by
    simpa only [g, wDY, wX, wGen, map_mul] using congrArg g2 (wDY_wX (F := L))
  have hrel : ∀ u v : Operators L 2, WeylRel L 2 u v → fFree u = fFree v := by
    intro u v hr
    cases hr with
    | positions i j =>
      simp only [map_mul, hι]
      fin_cases i <;> fin_cases j
      · rfl
      · exact hXY
      · exact hXY.symm
      · rfl
    | derivatives i j =>
      simp only [map_mul, hι]
      fin_cases i <;> fin_cases j
      · rfl
      · exact hDXDY
      · exact hDXDY.symm
      · rfl
    | mixed i j =>
      simp only [map_mul, map_add, map_one, map_zero, hι]
      fin_cases i <;> fin_cases j
      · simpa using hDXX
      · simpa using hDXY
      · simpa using hDYX
      · simpa using hDYY
  have hcon : ringConGen (WeylRel L 2) ≤ RingCon.ker fFree :=
    RingCon.ringConGen_le.2 (fun u v hr => hrel u v hr)
  let ΦW : WeylAlgebra L 2 →+* W := RingCon.lift (ringConGen (WeylRel L 2)) fFree hcon
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 (weyl2_injective ΦW) with ⟨Φ, hΦ⟩
  refine ⟨Φ, fun l => ?_, fun v => ?_⟩
  · have h1 : Φ (algebraMap L W l) = Φ (g2.toRingHom (algebraMap L (WeylAlgebra L 2) l)) := by
      change Φ (algebraMap L W l) = Φ (g2 (algebraMap L (WeylAlgebra L 2) l))
      rw [g2.commutes l]
    have h2 : Φ (g2.toRingHom (algebraMap L (WeylAlgebra L 2) l)) =
        fFree (algebraMap L (Operators L 2) l) := hΦ (algebraMap L (WeylAlgebra L 2) l)
    exact h1.trans (h2.trans (hfL l))
  · have h1 : Φ (g2.toRingHom (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) =
        fFree (FreeAlgebra.ι L v) := hΦ _
    exact h1.trans (hι v)

private lemma subring_span8_inv_closed
    {L W : Type} [Field L] [DivisionRing W] [Algebra L W]
    (hc : L →+* L) (ι : W →+* W)
    (hιL : ∀ l : L, ι (algebraMap L W l) = algebraMap L W (hc l))
    (b8 : Fin 8 → L) (hb0 : b8 0 = 1)
    (hspan : ∀ f : L, ∃ cs : Fin 8 → L, f = ∑ i : Fin 8, hc (cs i) * b8 i) :
    ∃ SF : Subring W,
      (∀ x ∈ SF, x⁻¹ ∈ SF) ∧
      (∀ x : W, x ∈ SF ↔ ∃ c : Fin 8 → W, x = ∑ i : Fin 8, ι (c i) * algebraMap L W (b8 i)) := by
  classical
  let B : Fin 8 → W := fun i => algebraMap L W (b8 i)
  have hB_comm : ∀ (i : Fin 8) (x : W), B i * x = x * B i := fun i x => Algebra.commutes (b8 i) x
  let mulCoef : Fin 8 → Fin 8 → Fin 8 → L := fun i j => (hspan (b8 i * b8 j)).choose
  have hmulCoef : ∀ i j : Fin 8,
      B i * B j = ∑ k : Fin 8, ι (algebraMap L W (mulCoef i j k)) * B k := by
    intro i j
    have h1 := (hspan (b8 i * b8 j)).choose_spec
    have h2 : B i * B j = algebraMap L W (b8 i * b8 j) := by simp only [B, map_mul]
    rw [h2, h1, map_sum]
    apply Finset.sum_congr rfl; intro k _; rw [map_mul, ← hιL]
  let carrier : Set W := {x : W | ∃ c : Fin 8 → W, x = ∑ i : Fin 8, ι (c i) * B i}
  have hzero : (0 : W) ∈ carrier := ⟨fun _ => 0, by simp⟩
  have hone : (1 : W) ∈ carrier := by
    refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [B, hb0]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hadd : ∀ {x y : W}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun i => cx i + cy i, ?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [map_add, add_mul]
  have hneg : ∀ {x : W}, x ∈ carrier → -x ∈ carrier := by
    rintro x ⟨cx, rfl⟩
    refine ⟨fun i => -cx i, ?_⟩
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [map_neg, neg_mul]
  have hmul : ∀ {x y : W}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun k => ∑ i : Fin 8, ∑ j : Fin 8, cx i * cy j * algebraMap L W (mulCoef i j k), ?_⟩
    calc
      (∑ i : Fin 8, ι (cx i) * B i) * (∑ j : Fin 8, ι (cy j) * B j)
          = ∑ i : Fin 8, ∑ j : Fin 8, (ι (cx i) * B i) * (ι (cy j) * B j) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, ι (cx i * cy j) * (B i * B j) := by
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
            rw [map_mul, mul_assoc (ι (cx i)), ← mul_assoc (B i), hB_comm i (ι (cy j)),
                mul_assoc (ι (cy j)), ← mul_assoc (ι (cx i))]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
            ι (cx i * cy j * algebraMap L W (mulCoef i j k)) * B k := by
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
            rw [hmulCoef i j, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; simp only [map_mul, mul_assoc]
      _ = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8,
            ι (cx i * cy j * algebraMap L W (mulCoef i j k)) * B k := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8,
            ι (cx i * cy j * algebraMap L W (mulCoef i j k)) * B k := Finset.sum_comm
      _ = ∑ k : Fin 8, ι (∑ i : Fin 8, ∑ j : Fin 8,
            cx i * cy j * algebraMap L W (mulCoef i j k)) * B k := by
            apply Finset.sum_congr rfl; intro k _
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; rw [map_sum, Finset.sum_mul]
  let SF : Subring W :=
    { carrier := carrier, mul_mem' := hmul, one_mem' := hone,
      add_mem' := hadd, zero_mem' := hzero, neg_mem' := hneg }
  have hW_in_SF : ∀ s : W, ι s ∈ SF := by
    intro s; refine ⟨fun i => if i = 0 then s else 0, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [B, hb0]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  let instSMulW : SMul W SF := ⟨fun s x => ⟨ι s * x.1, SF.mul_mem (hW_in_SF s) x.2⟩⟩
  let instModW : Module W SF :=
    { smul := instSMulW.smul
      one_smul := fun x => Subtype.ext (by change ι 1 * x.1 = x.1; rw [map_one, one_mul])
      mul_smul := fun a b x => Subtype.ext (by change ι (a * b) * x.1 = ι a * (ι b * x.1); rw [map_mul, mul_assoc])
      smul_zero := fun a => Subtype.ext (by change ι a * 0 = 0; rw [mul_zero])
      smul_add := fun a x y => Subtype.ext (by change ι a * (x.1 + y.1) = ι a * x.1 + ι a * y.1; rw [mul_add])
      add_smul := fun a b x => Subtype.ext (by change ι (a + b) * x.1 = ι a * x.1 + ι b * x.1; rw [map_add, add_mul])
      zero_smul := fun x => Subtype.ext (by change ι 0 * x.1 = 0; rw [map_zero, zero_mul]) }
  let evalMap : (Fin 8 → W) →ₗ[W] SF :=
    { toFun := fun c => ⟨∑ i : Fin 8, ι (c i) * B i, ⟨c, rfl⟩⟩
      map_add' := fun c1 c2 => Subtype.ext (by
        change ∑ i : Fin 8, ι (c1 i + c2 i) * B i =
          (∑ i : Fin 8, ι (c1 i) * B i) + (∑ i : Fin 8, ι (c2 i) * B i)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; rw [map_add, add_mul])
      map_smul' := fun s c => Subtype.ext (by
        change ∑ i : Fin 8, ι (s * c i) * B i = ι s * ∑ i : Fin 8, ι (c i) * B i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; rw [map_mul, mul_assoc]) }
  have heval_surj : Function.Surjective evalMap := by
    rintro ⟨x, cx, rfl⟩; exact ⟨cx, rfl⟩
  have : FiniteDimensional W SF := Module.Finite.of_surjective evalMap heval_surj
  have hSF_inv : ∀ x ∈ SF, x⁻¹ ∈ SF := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simpa only [inv_zero] using SF.zero_mem
    · let rmul : SF →ₗ[W] SF :=
        { toFun := fun y => ⟨y.1 * x, SF.mul_mem y.2 hx⟩
          map_add' := fun y1 y2 => Subtype.ext (add_mul y1.1 y2.1 x)
          map_smul' := fun s y => Subtype.ext (by change (ι s * y.1) * x = ι s * (y.1 * x); rw [mul_assoc]) }
      have hrmul_inj : Function.Injective rmul := fun y1 y2 hy =>
        Subtype.ext (mul_right_cancel₀ hx0 (congrArg Subtype.val hy))
      rcases LinearMap.surjective_of_injective hrmul_inj ⟨1, SF.one_mem⟩ with ⟨y, hy⟩
      have hyx : y.1 * x = 1 := congrArg Subtype.val hy
      have hinv_eq : x⁻¹ = y.1 := by
        calc x⁻¹ = 1 * x⁻¹ := (one_mul x⁻¹).symm
          _ = (y.1 * x) * x⁻¹ := by rw [hyx]
          _ = y.1 * (x * x⁻¹) := mul_assoc y.1 x x⁻¹
          _ = y.1 := by rw [mul_inv_cancel₀ hx0, mul_one]
      rw [hinv_eq]; exact y.2
  exact ⟨SF, hSF_inv, fun _ => Iff.rfl⟩

private lemma poly_hc_injective {K : Type} [Field K] [CharZero K] [IsAlgClosed K] :
    let x0 : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let cP : MvPolynomial (Fin 2) K := MvPolynomial.C (2⁻¹ : K) * (x0 * x0 + x1 * x1 - MvPolynomial.C (5 * 2⁻¹))
    let zP : MvPolynomial (Fin 2) K :=
      x0 * x0 * x1 * x1 + MvPolynomial.C (4⁻¹ : K) * (x0 * x0 + x1 * x1) - MvPolynomial.C (19 * 16⁻¹)
    Function.Injective (MvPolynomial.aeval ![cP, zP] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) := by
  intro x0 x1 cP zP
  rw [injective_iff_map_eq_zero]
  intro P hP
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  set a : K := v 0
  set b : K := v 1
  set s0 : K := 2 * a + 5 * 2⁻¹
  set p0 : K := b - 4⁻¹ * s0 + 19 * 16⁻¹
  let qPoly : Polynomial K := Polynomial.X ^ 2 - Polynomial.C s0 * Polynomial.X + Polynomial.C p0
  have hdeg : qPoly.degree ≠ 0 := by
    have hq2 : qPoly.degree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial K).degree = 2 := Polynomial.degree_X_pow 2
      have h2 : (-Polynomial.C s0 * Polynomial.X + Polynomial.C p0 : Polynomial K).degree < 2 := by
        have hlt1 : (-Polynomial.C s0 * Polynomial.X : Polynomial K).degree < 2 := by
          by_cases hs : s0 = 0
          · simp [hs]; exact WithBot.bot_lt_coe 2
          · rw [← map_neg, Polynomial.degree_C_mul_X (neg_ne_zero.mpr hs)]; decide
        have hlt2 : (Polynomial.C p0 : Polynomial K).degree < 2 :=
          lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hlt1 hlt2)
      have hrewrite : qPoly = Polynomial.X ^ 2 + (-Polynomial.C s0 * Polynomial.X + Polynomial.C p0) := by
        simp only [qPoly]; ring
      rw [hrewrite, Polynomial.degree_add_eq_left_of_degree_lt (by rw [h1]; exact h2), h1]
    rw [hq2]; decide
  rcases IsAlgClosed.exists_root qPoly hdeg with ⟨u, hu⟩
  rw [Polynomial.IsRoot.def] at hu
  simp only [qPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hu
  set w : K := s0 - u
  have huw_add : u + w = s0 := by simp only [w]; ring
  have huw_mul : u * w = p0 := by
    have : u * w - p0 = -(u ^ 2 - s0 * u + p0) := by simp only [w]; ring
    rw [hu, neg_zero] at this
    exact sub_eq_zero.mp this
  rcases IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2) with ⟨rx, hrx⟩
  rcases IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2) with ⟨ry, hry⟩
  have hrx2 : rx * rx = u := by simpa [sq] using hrx
  have hry2 : ry * ry = w := by simpa [sq] using hry
  have hc_eval : MvPolynomial.eval ![rx, ry] cP = a := by
    simp only [cP, x0, x1, map_mul, map_sub, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hrx2, hry2, huw_add, s0]
    ring
  have hz_eval : MvPolynomial.eval ![rx, ry] zP = b := by
    simp only [zP, x0, x1, map_mul, map_sub, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hmul4 : rx * rx * ry * ry = p0 := by
      calc rx * rx * ry * ry = (rx * rx) * (ry * ry) := by ring
        _ = u * w := by rw [hrx2, hry2]
        _ = p0 := huw_mul
    rw [hmul4, hrx2, hry2, huw_add]
    simp only [p0]; ring
  have hv_eq : v = fun i => MvPolynomial.eval ![rx, ry] (![cP, zP] i) := by
    ext i; fin_cases i
    · simpa [a] using hc_eval.symm
    · simpa [b] using hz_eval.symm
  have hcomp : ∀ Q : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v Q = MvPolynomial.eval ![rx, ry] (MvPolynomial.aeval ![cP, zP] Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C k =>
      simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one]
    | add p q hp' hq' => simp only [map_add, hp', hq']
    | mul_X p k ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.eval_X, MvPolynomial.aeval_X, congr_fun hv_eq k]
  rw [hcomp P, hP, map_zero]

private lemma poly_span_b8 {K : Type} [Field K] [CharZero K] :
    let x0 : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let cP : MvPolynomial (Fin 2) K := MvPolynomial.C (2⁻¹ : K) * (x0 * x0 + x1 * x1 - MvPolynomial.C (5 * 2⁻¹))
    let zP : MvPolynomial (Fin 2) K :=
      x0 * x0 * x1 * x1 + MvPolynomial.C (4⁻¹ : K) * (x0 * x0 + x1 * x1) - MvPolynomial.C (19 * 16⁻¹)
    let hcP := MvPolynomial.aeval ![cP, zP]
    let b8P : Fin 8 → MvPolynomial (Fin 2) K :=
      ![1, x0, x1, x0 * x1, x0 * x0, x0 * x0 * x0, x0 * x0 * x1, x0 * x0 * x0 * x1]
    ∀ P : MvPolynomial (Fin 2) K, ∃ cs : Fin 8 → MvPolynomial (Fin 2) K,
      P = ∑ i : Fin 8, hcP (cs i) * b8P i := by
  intro x0 x1 cP zP hcP b8P P
  let s1Q : MvPolynomial (Fin 2) K := 2 * MvPolynomial.X 0 + MvPolynomial.C (5 * 2⁻¹)
  let pQ : MvPolynomial (Fin 2) K :=
    MvPolynomial.X 1 - MvPolynomial.C (2⁻¹ : K) * MvPolynomial.X 0 + MvPolynomial.C (9 * 16⁻¹)
  have hC2 : MvPolynomial.C (2⁻¹ : K) * 2 = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have hC4 : MvPolynomial.C (4⁻¹ : K) * 4 = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_ofNat MvPolynomial.C 4, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hC16 : MvPolynomial.C (16⁻¹ : K) * 16 = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_ofNat MvPolynomial.C 16, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hC52 : MvPolynomial.C (5 * 2⁻¹ : K) = (5 : MvPolynomial (Fin 2) K) * MvPolynomial.C (2⁻¹ : K) := by
    rw [map_mul, map_ofNat]
  have hs1 : hcP s1Q = x0 * x0 + x1 * x1 := by
    simp only [hcP, s1Q, cP, map_add, map_mul, map_sub, map_ofNat, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      Matrix.cons_val_zero, hC52]
    linear_combination (x0 * x0 + x1 * x1 - 5 * MvPolynomial.C (2⁻¹ : K)) * hC2
  have hp : hcP pQ = x0 * x0 * x1 * x1 := by
    simp only [hcP, pQ, cP, zP, map_add, map_mul, map_sub, map_ofNat, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h42 : (MvPolynomial.C (4⁻¹ : K) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (2⁻¹ : K) * MvPolynomial.C (2⁻¹ : K) := by
      rw [← map_mul]; congr 1; norm_num
    have h162 : (MvPolynomial.C (16⁻¹ : K) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (4⁻¹ : K) * MvPolynomial.C (4⁻¹ : K) := by
      rw [← map_mul]; congr 1; norm_num
    rw [h162, h42]
    linear_combination -5 * MvPolynomial.C (2⁻¹ : K) ^ 3 * hC2
  have hmulX0 : ∀ i : Fin 8, ∃ cs : Fin 8 → MvPolynomial (Fin 2) K,
      b8P i * x0 = ∑ j : Fin 8, hcP (cs j) * b8P j := by
    intro i; fin_cases i
    · refine ⟨![0, 1, 0, 0, 0, 0, 0, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![0, 0, 0, 0, 1, 0, 0, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![0, 0, 0, 1, 0, 0, 0, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]; ring
    · refine ⟨![0, 0, 0, 0, 0, 0, 1, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]; ring
    · refine ⟨![0, 0, 0, 0, 0, 1, 0, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![-pQ, 0, 0, 0, s1Q, 0, 0, 0], ?_⟩
      simp [Fin.sum_univ_eight, b8P, hs1, hp]; ring
    · refine ⟨![0, 0, 0, 0, 0, 0, 0, 1], ?_⟩; simp [Fin.sum_univ_eight, b8P]; ring
    · refine ⟨![0, 0, -pQ, 0, 0, 0, s1Q, 0], ?_⟩
      simp [Fin.sum_univ_eight, b8P, hs1, hp]; ring
  have hmulX1 : ∀ i : Fin 8, ∃ cs : Fin 8 → MvPolynomial (Fin 2) K,
      b8P i * x1 = ∑ j : Fin 8, hcP (cs j) * b8P j := by
    intro i; fin_cases i
    · refine ⟨![0, 0, 1, 0, 0, 0, 0, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![0, 0, 0, 1, 0, 0, 0, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![s1Q, 0, 0, 0, -1, 0, 0, 0], ?_⟩
      simp [Fin.sum_univ_eight, b8P, hs1]
    · refine ⟨![0, s1Q, 0, 0, 0, -1, 0, 0], ?_⟩
      simp [Fin.sum_univ_eight, b8P, hs1]; ring
    · refine ⟨![0, 0, 0, 0, 0, 0, 1, 0], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![0, 0, 0, 0, 0, 0, 0, 1], ?_⟩; simp [Fin.sum_univ_eight, b8P]
    · refine ⟨![pQ, 0, 0, 0, 0, 0, 0, 0], ?_⟩
      simp [Fin.sum_univ_eight, b8P, hp]
    · refine ⟨![0, pQ, 0, 0, 0, 0, 0, 0], ?_⟩
      simp [Fin.sum_univ_eight, b8P, hp]; ring
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨![MvPolynomial.C k, 0, 0, 0, 0, 0, 0, 0], ?_⟩
    simp [Fin.sum_univ_eight, b8P, hcP]
  | add p q hp' hq' =>
    rcases hp' with ⟨cp, rfl⟩; rcases hq' with ⟨cq, rfl⟩
    refine ⟨fun i => cp i + cq i, ?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [map_add, add_mul]
  | mul_X p k ih =>
    rcases ih with ⟨cp, rfl⟩
    have hstep : ∀ i : Fin 8, ∃ cs : Fin 8 → MvPolynomial (Fin 2) K,
        b8P i * MvPolynomial.X k = ∑ j : Fin 8, hcP (cs j) * b8P j := by
      fin_cases k
      · exact hmulX0
      · exact hmulX1
    choose M hM using hstep
    refine ⟨fun j => ∑ i : Fin 8, cp i * M i j, ?_⟩
    calc
      (∑ i : Fin 8, hcP (cp i) * b8P i) * MvPolynomial.X k
          = ∑ i : Fin 8, hcP (cp i) * (b8P i * MvPolynomial.X k) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [mul_assoc]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, hcP (cp i * M i j) * b8P j := by
            apply Finset.sum_congr rfl; intro i _
            rw [hM i, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; rw [map_mul, mul_assoc]
      _ = ∑ j : Fin 8, ∑ i : Fin 8, hcP (cp i * M i j) * b8P j := Finset.sum_comm
      _ = ∑ j : Fin 8, hcP (∑ i : Fin 8, cp i * M i j) * b8P j := by
            apply Finset.sum_congr rfl; intro j _; rw [map_sum, Finset.sum_mul]

private lemma field_4l_id {F : Type} [Field F] [CharZero F] (x y : F) :
    (4 : F) * (x * x + y * y) = 8 * (2⁻¹ * (x * x + y * y - 5 * 2⁻¹) + 5 * (4 : F)⁻¹) := by
  ring

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro K _ _ _ L pL l1 l2 cF zF b8 W2 _ _ g2 hg2
  have hCharZeroL : CharZero L := by
    have hinj1 : Function.Injective (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) :=
      MvPolynomial.C_injective (Fin 2) K
    have hinj2 : Function.Injective pL := IsFractionRing.injective _ _
    exact ⟨fun m n h => by
      apply Nat.cast_injective (R := K)
      apply hinj2.comp hinj1
      change pL (MvPolynomial.C (m : K)) = pL (MvPolynomial.C (n : K))
      simpa only [map_natCast] using h⟩
  have _ : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
  let x0 : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let cP : MvPolynomial (Fin 2) K := MvPolynomial.C (2⁻¹ : K) * (x0 * x0 + x1 * x1 - MvPolynomial.C (5 * 2⁻¹))
  let zP : MvPolynomial (Fin 2) K :=
    x0 * x0 * x1 * x1 + MvPolynomial.C (4⁻¹ : K) * (x0 * x0 + x1 * x1) - MvPolynomial.C (19 * 16⁻¹)
  let hcP : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval ![cP, zP]
  let b8P : Fin 8 → MvPolynomial (Fin 2) K :=
    ![1, x0, x1, x0 * x1, x0 * x0, x0 * x0 * x0, x0 * x0 * x1, x0 * x0 * x0 * x1]
  have hC_pL : ∀ k : K, pL (MvPolynomial.C k) = (pL.comp MvPolynomial.C) k := fun _ => rfl
  have hpL_cP : pL cP = cF := by
    simp only [cP, cF, x0, x1, l1, l2, map_mul, map_sub, map_add, hC_pL, map_inv₀, map_ofNat]
  have hpL_zP : pL zP = zF := by
    simp only [zP, zF, x0, x1, l1, l2, map_mul, map_sub, map_add, hC_pL, map_inv₀, map_ofNat]
  have hpL_b8 : ∀ i : Fin 8, pL (b8P i) = b8 i := by
    intro i; fin_cases i <;> simp [b8P, b8, x0, x1, l1, l2]
  -- Construct hc : L →+* L via IsFractionRing.lift
  have hhcP_inj : Function.Injective (pL.comp hcP.toRingHom) :=
    (IsFractionRing.injective (MvPolynomial (Fin 2) K) L).comp (poly_hc_injective (K := K))
  let hc : L →+* L := IsFractionRing.lift hhcP_inj
  have hhc_pL : ∀ P : MvPolynomial (Fin 2) K, hc (pL P) = pL (hcP P) := fun P =>
    IsFractionRing.lift_algebraMap hhcP_inj P
  have hhc_l1 : hc l1 = cF := by
    change hc (pL x0) = cF
    rw [hhc_pL]; simpa [hcP, x0] using hpL_cP
  have hhc_l2 : hc l2 = zF := by
    change hc (pL x1) = zF
    rw [hhc_pL]; simpa [hcP, x1] using hpL_zP
  -- Construct D_4 automorphisms γ1P, γ2P, γ3P on MvPolynomial (Fin 2) K and lift to L
  let γ1P : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval ![-x0, x1]
  let γ2P : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval ![x0, -x1]
  let γ3P : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval ![x1, x0]
  have hγ1P_inv : ∀ P, γ1P (γ1P P) = P := by
    intro P
    have hcomp : γ1P.comp γ1P = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [γ1P, x0, x1]
    exact congrArg (fun f => f P) hcomp
  have hγ2P_inv : ∀ P, γ2P (γ2P P) = P := by
    intro P
    have hcomp : γ2P.comp γ2P = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [γ2P, x0, x1]
    exact congrArg (fun f => f P) hcomp
  have hγ3P_inv : ∀ P, γ3P (γ3P P) = P := by
    intro P
    have hcomp : γ3P.comp γ3P = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [γ3P, x0, x1]
    exact congrArg (fun f => f P) hcomp
  have hγ1P_inj : Function.Injective (pL.comp γ1P.toRingHom) :=
    (IsFractionRing.injective _ _).comp (Function.LeftInverse.injective hγ1P_inv)
  have hγ2P_inj : Function.Injective (pL.comp γ2P.toRingHom) :=
    (IsFractionRing.injective _ _).comp (Function.LeftInverse.injective hγ2P_inv)
  have hγ3P_inj : Function.Injective (pL.comp γ3P.toRingHom) :=
    (IsFractionRing.injective _ _).comp (Function.LeftInverse.injective hγ3P_inv)
  let γ1 : L →+* L := IsFractionRing.lift hγ1P_inj
  let γ2 : L →+* L := IsFractionRing.lift hγ2P_inj
  let γ3 : L →+* L := IsFractionRing.lift hγ3P_inj
  have hγ1_pL : ∀ P, γ1 (pL P) = pL (γ1P P) := fun P => IsFractionRing.lift_algebraMap hγ1P_inj P
  have hγ2_pL : ∀ P, γ2 (pL P) = pL (γ2P P) := fun P => IsFractionRing.lift_algebraMap hγ2P_inj P
  have hγ3_pL : ∀ P, γ3 (pL P) = pL (γ3P P) := fun P => IsFractionRing.lift_algebraMap hγ3P_inj P
  have hγ1_l1 : γ1 l1 = -l1 := by change γ1 (pL x0) = -pL x0; rw [hγ1_pL]; simp [γ1P, x0]
  have hγ1_l2 : γ1 l2 = l2 := by change γ1 (pL x1) = pL x1; rw [hγ1_pL]; simp [γ1P, x1]
  have hγ2_l1 : γ2 l1 = l1 := by change γ2 (pL x0) = pL x0; rw [hγ2_pL]; simp [γ2P, x0]
  have hγ2_l2 : γ2 l2 = -l2 := by change γ2 (pL x1) = -pL x1; rw [hγ2_pL]; simp [γ2P, x1]
  have hγ3_l1 : γ3 l1 = l2 := by change γ3 (pL x0) = pL x1; rw [hγ3_pL]; simp [γ3P, x0, x1]
  have hγ3_l2 : γ3 l2 = l1 := by change γ3 (pL x1) = pL x0; rw [hγ3_pL]; simp [γ3P, x0, x1]
  have hγ1P_hcP : ∀ P, γ1P (hcP P) = hcP P := by
    intro P
    have hcomp : γ1P.comp hcP = hcP := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [γ1P, hcP, cP, x0, x1]
      · simp [γ1P, hcP, zP, x0, x1]
    exact congrArg (fun f => f P) hcomp
  have hγ2P_hcP : ∀ P, γ2P (hcP P) = hcP P := by
    intro P
    have hcomp : γ2P.comp hcP = hcP := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [γ2P, hcP, cP, x0, x1]
      · simp [γ2P, hcP, zP, x0, x1]
    exact congrArg (fun f => f P) hcomp
  have hγ3P_hcP : ∀ P, γ3P (hcP P) = hcP P := by
    intro P
    have hcomp : γ3P.comp hcP = hcP := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [γ3P, hcP, cP, x0, x1]; ring
      · simp [γ3P, hcP, zP, x0, x1]; ring
    exact congrArg (fun f => f P) hcomp
  have hγ_hc : ∀ l : L, γ1 (hc l) = hc l ∧ γ2 (hc l) = hc l ∧ γ3 (hc l) = hc l := by
    intro l
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) K)) l with ⟨⟨P, Q⟩, rfl⟩
    have hQ : pL Q ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero Q.2 ((IsFractionRing.injective _ _) (by rw [h0, map_zero]))
    have hmk : IsLocalization.mk' L P Q = pL P * (pL Q)⁻¹ := by
      apply mul_right_cancel₀ hQ
      rw [mul_assoc, inv_mul_cancel₀ hQ, mul_one, mul_comm]
      exact IsLocalization.mk'_spec' L P Q
    dsimp only
    rw [hmk]
    refine ⟨?_, ?_, ?_⟩
    · simp only [map_mul, map_inv₀, hhc_pL, hγ1_pL, hγ1P_hcP]
    · simp only [map_mul, map_inv₀, hhc_pL, hγ2_pL, hγ2P_hcP]
    · simp only [map_mul, map_inv₀, hhc_pL, hγ3_pL, hγ3P_hcP]
  -- Prove spanning of L over hc(L) by b8 using D_4 norm + polynomial Reynolds averaging
  have hspanF : ∀ f : L, ∃ cs : Fin 8 → L, f = ∑ i : Fin 8, hc (cs i) * b8 i := by
    intro f
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) K)) f with ⟨⟨P, Q⟩, rfl⟩
    have hQ0 : (Q : MvPolynomial (Fin 2) K) ≠ 0 := nonZeroDivisors.ne_zero Q.2
    have hQ : pL Q ≠ 0 := fun h0 => hQ0 ((IsFractionRing.injective _ _) (by rw [h0, map_zero]))
    have hmk : IsLocalization.mk' L P Q = pL P * (pL Q)⁻¹ := by
      apply mul_right_cancel₀ hQ
      rw [mul_assoc, inv_mul_cancel₀ hQ, mul_one, mul_comm]; exact IsLocalization.mk'_spec' L P Q
    let GP : Fin 8 → (MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) := fun k =>
      match k with
      | 0 => AlgHom.id K _
      | 1 => γ1P
      | 2 => γ2P
      | 3 => γ1P.comp γ2P
      | 4 => γ3P
      | 5 => γ1P.comp γ3P
      | 6 => γ2P.comp γ3P
      | 7 => γ1P.comp (γ2P.comp γ3P)
    let Q' : MvPolynomial (Fin 2) K :=
      GP 1 Q * GP 2 Q * GP 3 Q * GP 4 Q * GP 5 Q * GP 6 Q * GP 7 Q
    let NQ : MvPolynomial (Fin 2) K := (Q : MvPolynomial (Fin 2) K) * Q'
    have hGP_ne : ∀ k : Fin 8, GP k Q ≠ 0 := by
      intro k
      have hinj : Function.Injective (GP k) := by
        fin_cases k
        · exact Function.injective_id
        · exact Function.LeftInverse.injective hγ1P_inv
        · exact Function.LeftInverse.injective hγ2P_inv
        · exact (Function.LeftInverse.injective hγ1P_inv).comp (Function.LeftInverse.injective hγ2P_inv)
        · exact Function.LeftInverse.injective hγ3P_inv
        · exact (Function.LeftInverse.injective hγ1P_inv).comp (Function.LeftInverse.injective hγ3P_inv)
        · exact (Function.LeftInverse.injective hγ2P_inv).comp (Function.LeftInverse.injective hγ3P_inv)
        · exact (Function.LeftInverse.injective hγ1P_inv).comp
            ((Function.LeftInverse.injective hγ2P_inv).comp (Function.LeftInverse.injective hγ3P_inv))
      intro h0; exact hQ0 (hinj (by rw [h0, map_zero]))
    have hQ'_ne : Q' ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hGP_ne 1) (hGP_ne 2)) (hGP_ne 3)) (hGP_ne 4)) (hGP_ne 5)) (hGP_ne 6)) (hGP_ne 7)
    have hNQ_ne : NQ ≠ 0 := mul_ne_zero hQ0 hQ'_ne
    have hγ12 : ∀ R, γ1P (γ2P R) = γ2P (γ1P R) := by
      intro R
      have h : γ1P.comp γ2P = γ2P.comp γ1P := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [γ1P, γ2P, x0, x1]
      exact congrArg (fun f => f R) h
    have hγ31 : ∀ R, γ3P (γ1P R) = γ2P (γ3P R) := by
      intro R
      have h : γ3P.comp γ1P = γ2P.comp γ3P := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [γ1P, γ2P, γ3P, x0, x1]
      exact congrArg (fun f => f R) h
    have hγ32 : ∀ R, γ3P (γ2P R) = γ1P (γ3P R) := by
      intro R
      have h : γ3P.comp γ2P = γ1P.comp γ3P := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [γ1P, γ2P, γ3P, x0, x1]
      exact congrArg (fun f => f R) h
    have hNQ_γ1 : γ1P NQ = NQ := by
      simp only [NQ, Q', GP, map_mul, AlgHom.comp_apply, hγ1P_inv, hγ12]; ring
    have hNQ_γ2 : γ2P NQ = NQ := by
      simp only [NQ, Q', GP, map_mul, AlgHom.comp_apply, hγ2P_inv, ← hγ12]; ring
    have hNQ_γ3 : γ3P NQ = NQ := by
      simp only [NQ, Q', GP, map_mul, AlgHom.comp_apply, hγ3P_inv, hγ31, hγ32, ← hγ12]; ring
    have hGP_NQ : ∀ k : Fin 8, GP k NQ = NQ := by
      intro k; fin_cases k
      · rfl
      · exact hNQ_γ1
      · exact hNQ_γ2
      · change γ1P (γ2P NQ) = NQ; rw [hNQ_γ2, hNQ_γ1]
      · exact hNQ_γ3
      · change γ1P (γ3P NQ) = NQ; rw [hNQ_γ3, hNQ_γ1]
      · change γ2P (γ3P NQ) = NQ; rw [hNQ_γ3, hNQ_γ2]
      · change γ1P (γ2P (γ3P NQ)) = NQ; rw [hNQ_γ3, hNQ_γ2, hNQ_γ1]
    have hGP_hcP : ∀ (k : Fin 8) (R : MvPolynomial (Fin 2) K), GP k (hcP R) = hcP R := by
      intro k R; fin_cases k
      · rfl
      · exact hγ1P_hcP R
      · exact hγ2P_hcP R
      · change γ1P (γ2P (hcP R)) = hcP R; rw [hγ2P_hcP, hγ1P_hcP]
      · exact hγ3P_hcP R
      · change γ1P (γ3P (hcP R)) = hcP R; rw [hγ3P_hcP, hγ1P_hcP]
      · change γ2P (γ3P (hcP R)) = hcP R; rw [hγ3P_hcP, hγ2P_hcP]
      · change γ1P (γ2P (γ3P (hcP R))) = hcP R; rw [hγ3P_hcP, hγ2P_hcP, hγ1P_hcP]
    rcases poly_span_b8 (K := K) NQ with ⟨csN, hcsN⟩
    have hsum_bP : ∀ i : Fin 8,
        (∑ k : Fin 8, GP k (b8P i)) =
        if i = 0 then (8 : MvPolynomial (Fin 2) K)
        else if i = 4 then 4 * (x0 * x0 + x1 * x1)
        else 0 := by
      intro i; fin_cases i
      · simp [GP, b8P]
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]; ring
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]
      · simp [Fin.sum_univ_eight, GP, b8P, γ1P, γ2P, γ3P, x0, x1]
    have h8NQ : (8 : MvPolynomial (Fin 2) K) * NQ =
        hcP (csN 0) * 8 + hcP (csN 4) * (4 * (x0 * x0 + x1 * x1)) := by
      have hL8 : (8 : MvPolynomial (Fin 2) K) * NQ = ∑ k : Fin 8, GP k NQ := by
        simp [hGP_NQ]
      rw [hL8, hcsN]
      calc
        ∑ k : Fin 8, GP k (∑ i : Fin 8, hcP (csN i) * b8P i)
            = ∑ k : Fin 8, ∑ i : Fin 8, hcP (csN i) * GP k (b8P i) := by
              apply Finset.sum_congr rfl; intro k _
              rw [map_sum]; apply Finset.sum_congr rfl; intro i _; rw [map_mul, hGP_hcP]
        _ = ∑ i : Fin 8, ∑ k : Fin 8, hcP (csN i) * GP k (b8P i) := Finset.sum_comm
        _ = ∑ i : Fin 8, hcP (csN i) * ∑ k : Fin 8, GP k (b8P i) := by
              apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
        _ = hcP (csN 0) * 8 + hcP (csN 4) * (4 * (x0 * x0 + x1 * x1)) := by
              simp [Fin.sum_univ_eight, hsum_bP]
    let DQ : MvPolynomial (Fin 2) K := csN 0 + csN 4 * (MvPolynomial.X 0 + MvPolynomial.C (5 * 4⁻¹))
    have hNQ_eq : NQ = hcP DQ := by
      have h8ne : (8 : MvPolynomial (Fin 2) K) ≠ 0 := by
        intro h0
        have : (8 : K) = 0 := MvPolynomial.C_injective (Fin 2) K (by simpa using h0)
        norm_num at this
      apply mul_left_cancel₀ h8ne
      have hhcDQ : hcP DQ = hcP (csN 0) + hcP (csN 4) * (cP + MvPolynomial.C (5 * 4⁻¹ : K)) := by
        simp only [DQ, map_add, map_mul]
        congr 1
        congr 1
        simp only [hcP, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one, Matrix.cons_val_zero]
      have h4id : (4 : MvPolynomial (Fin 2) K) * (x0 * x0 + x1 * x1) =
          8 * (cP + MvPolynomial.C (5 * 4⁻¹ : K)) := by
        dsimp only [cP]
        have hC2 : MvPolynomial.C (2⁻¹ : K) * 2 = (1 : MvPolynomial (Fin 2) K) := by
          rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
        have hC4 : MvPolynomial.C (4⁻¹ : K) * 4 = (1 : MvPolynomial (Fin 2) K) := by
          rw [← map_ofNat MvPolynomial.C 4, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
        have hC52 : MvPolynomial.C (5 * 2⁻¹ : K) = (5 : MvPolynomial (Fin 2) K) * MvPolynomial.C (2⁻¹ : K) := by
          rw [map_mul, map_ofNat]
        have hC54 : MvPolynomial.C (5 * 4⁻¹ : K) = (5 : MvPolynomial (Fin 2) K) * MvPolynomial.C (4⁻¹ : K) := by
          rw [map_mul, map_ofNat]
        rw [hC52, hC54]
        linear_combination
          (-4 * (x0 * x0 + x1 * x1) + 20 * MvPolynomial.C (2⁻¹ : K) + 10) * hC2 - 10 * hC4
      rw [h8NQ, hhcDQ, h4id]; ring
    have hDQ_ne : pL DQ ≠ 0 := by
      intro h0
      have hDQ0 : DQ = 0 := (IsFractionRing.injective _ _) (by rw [h0, map_zero])
      rw [hDQ0, map_zero] at hNQ_eq; exact hNQ_ne hNQ_eq
    rcases poly_span_b8 (K := K) (P * Q') with ⟨ds, hds⟩
    refine ⟨fun i => pL (ds i) * (pL DQ)⁻¹, ?_⟩
    have hQ'_neL : pL Q' ≠ 0 := fun h0 => hQ'_ne ((IsFractionRing.injective _ _) (by rw [h0, map_zero]))
    have hNQ_neL : pL NQ ≠ 0 := fun h0 => hNQ_ne ((IsFractionRing.injective _ _) (by rw [h0, map_zero]))
    have hfrac : pL P * (pL Q)⁻¹ = pL (P * Q') * (pL NQ)⁻¹ := by
      simp only [NQ, map_mul, mul_inv_rev]
      calc pL P * (pL Q)⁻¹ = pL P * (pL Q' * (pL Q')⁻¹) * (pL Q)⁻¹ := by
            rw [mul_inv_cancel₀ hQ'_neL, mul_one]
        _ = pL P * pL Q' * ((pL Q')⁻¹ * (pL Q)⁻¹) := by ring
    dsimp only
    rw [hmk, hfrac, hds, hNQ_eq, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    have h1 : pL (hcP (ds i) * b8P i) = pL (hcP (ds i)) * pL (b8P i) := map_mul pL _ _
    have h2 : hc (pL (ds i) * (pL DQ)⁻¹) = hc (pL (ds i)) * (hc (pL DQ))⁻¹ := by
      rw [map_mul, map_inv₀]
    change pL (hcP (ds i) * b8P i) * (pL (hcP DQ))⁻¹ = hc (pL (ds i) * (pL DQ)⁻¹) * b8 i
    rw [h1, h2, hhc_pL, hhc_pL, hpL_b8 i]
    ring
  -- Extend hc, γ1, γ2, γ3 to W2 →+* W2
  rcases extend_scalar_hom g2 hg2 hc with ⟨ι, hιL, hιg⟩
  rcases extend_scalar_hom g2 hg2 γ1 with ⟨Γ1, hΓ1L, hΓ1g⟩
  rcases extend_scalar_hom g2 hg2 γ2 with ⟨Γ2, hΓ2L, hΓ2g⟩
  rcases extend_scalar_hom g2 hg2 γ3 with ⟨Γ3, hΓ3L, hΓ3g⟩
  have hΓι : ∀ w : W2, Γ1 (ι w) = ι w ∧ Γ2 (ι w) = ι w ∧ Γ3 (ι w) = ι w := by
    have h1 : ∀ w : W2, Γ1 (ι w) = ι w :=
      weyl_frac_eq_on_gens g2 hg2 (Γ1.comp ι) ι
        (fun l => by change Γ1 (ι (algebraMap L W2 l)) = ι (algebraMap L W2 l); rw [hιL, hΓ1L, (hγ_hc l).1])
        (fun v => by change Γ1 (ι _) = ι _; rw [hιg v, hΓ1g v])
    have h2 : ∀ w : W2, Γ2 (ι w) = ι w :=
      weyl_frac_eq_on_gens g2 hg2 (Γ2.comp ι) ι
        (fun l => by change Γ2 (ι (algebraMap L W2 l)) = ι (algebraMap L W2 l); rw [hιL, hΓ2L, (hγ_hc l).2.1])
        (fun v => by change Γ2 (ι _) = ι _; rw [hιg v, hΓ2g v])
    have h3 : ∀ w : W2, Γ3 (ι w) = ι w :=
      weyl_frac_eq_on_gens g2 hg2 (Γ3.comp ι) ι
        (fun l => by change Γ3 (ι (algebraMap L W2 l)) = ι (algebraMap L W2 l); rw [hιL, hΓ3L, (hγ_hc l).2.2])
        (fun v => by change Γ3 (ι _) = ι _; rw [hιg v, hΓ3g v])
    exact fun w => ⟨h1 w, h2 w, h3 w⟩
  have hΓ1l1 : Γ1 (algebraMap L W2 l1) = -(algebraMap L W2 l1) := by rw [hΓ1L, hγ1_l1, map_neg]
  have hΓ1l2 : Γ1 (algebraMap L W2 l2) = algebraMap L W2 l2 := by rw [hΓ1L, hγ1_l2]
  have hΓ2l1 : Γ2 (algebraMap L W2 l1) = algebraMap L W2 l1 := by rw [hΓ2L, hγ2_l1]
  have hΓ2l2 : Γ2 (algebraMap L W2 l2) = -(algebraMap L W2 l2) := by rw [hΓ2L, hγ2_l2, map_neg]
  have hΓ3l1 : Γ3 (algebraMap L W2 l1) = algebraMap L W2 l2 := by rw [hΓ3L, hγ3_l1]
  have hΓ3l2 : Γ3 (algebraMap L W2 l2) = algebraMap L W2 l1 := by rw [hΓ3L, hγ3_l2]
  -- Prove Galois descent on W2 via subring_span8_inv_closed + 8-element Reynolds sum
  have hΓdesc : ∀ y : W2, Γ1 y = y → Γ2 y = y → Γ3 y = y → ∃ w : W2, ι w = y := by
    intro y hy1 hy2 hy3
    rcases subring_span8_inv_closed hc ι hιL b8 rfl hspanF with ⟨SF, hSF_inv, hSF_iff⟩
    have hL_SF : ∀ f : L, algebraMap L W2 f ∈ SF := by
      intro f; rcases hspanF f with ⟨cs, hcs⟩
      rw [hSF_iff]; refine ⟨fun i => algebraMap L W2 (cs i), ?_⟩
      rw [hcs, map_sum]; apply Finset.sum_congr rfl; intro i _; rw [map_mul, ← hιL]
    have hv_SF : ∀ v : Fin 2 ⊕ Fin 2,
        g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v)) ∈ SF := by
      intro v; rw [hSF_iff]
      refine ⟨fun i => if i = 0 then g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v)) else 0, ?_⟩
      rw [Finset.sum_eq_single (0 : Fin 8)]
      · simp [b8]; exact (hιg v).symm
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hy_SF : y ∈ SF := weyl_frac_mem_subring g2 hg2 SF hSF_inv hL_SF hv_SF y
    rw [hSF_iff] at hy_SF
    rcases hy_SF with ⟨cs, hEq⟩
    let G : Fin 8 → (W2 →+* W2) := fun k =>
      match k with
      | 0 => RingHom.id W2
      | 1 => Γ1
      | 2 => Γ2
      | 3 => Γ1.comp Γ2
      | 4 => Γ3
      | 5 => Γ1.comp Γ3
      | 6 => Γ2.comp Γ3
      | 7 => Γ1.comp (Γ2.comp Γ3)
    have hG_y : ∀ k : Fin 8, G k y = y := by
      intro k; fin_cases k
      · rfl
      · exact hy1
      · exact hy2
      · change Γ1 (Γ2 y) = y; rw [hy2, hy1]
      · exact hy3
      · change Γ1 (Γ3 y) = y; rw [hy3, hy1]
      · change Γ2 (Γ3 y) = y; rw [hy3, hy2]
      · change Γ1 (Γ2 (Γ3 y)) = y; rw [hy3, hy2, hy1]
    have hG_ι : ∀ (k : Fin 8) (u : W2), G k (ι u) = ι u := by
      intro k u; rcases hΓι u with ⟨h1u, h2u, h3u⟩
      fin_cases k
      · rfl
      · exact h1u
      · exact h2u
      · change Γ1 (Γ2 (ι u)) = ι u; rw [h2u, h1u]
      · exact h3u
      · change Γ1 (Γ3 (ι u)) = ι u; rw [h3u, h1u]
      · change Γ2 (Γ3 (ι u)) = ι u; rw [h3u, h2u]
      · change Γ1 (Γ2 (Γ3 (ι u))) = ι u; rw [h3u, h2u, h1u]
    set l1W := algebraMap L W2 l1
    set l2W := algebraMap L W2 l2
    have hsum_b : ∀ i : Fin 8,
        (∑ k : Fin 8, G k (algebraMap L W2 (b8 i))) =
        if i = 0 then (8 : W2)
        else if i = 4 then 4 * (l1W * l1W + l2W * l2W)
        else 0 := by
      intro i; fin_cases i
      · simp [G, b8]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l2]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1]; noncomm_ring
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2]
    have h8sum : (8 : W2) * y = ι (cs 0) * 8 + ι (cs 4) * (4 * (l1W * l1W + l2W * l2W)) := by
      have hL8 : (8 : W2) * y = ∑ k : Fin 8, G k y := by simp [hG_y]
      rw [hL8, hEq]
      calc
        ∑ k : Fin 8, G k (∑ i : Fin 8, ι (cs i) * algebraMap L W2 (b8 i))
            = ∑ k : Fin 8, ∑ i : Fin 8, ι (cs i) * G k (algebraMap L W2 (b8 i)) := by
              apply Finset.sum_congr rfl; intro k _
              rw [map_sum]; apply Finset.sum_congr rfl; intro i _; rw [map_mul, hG_ι]
        _ = ∑ i : Fin 8, ∑ k : Fin 8, ι (cs i) * G k (algebraMap L W2 (b8 i)) := Finset.sum_comm
        _ = ∑ i : Fin 8, ι (cs i) * ∑ k : Fin 8, G k (algebraMap L W2 (b8 i)) := by
              apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
        _ = ι (cs 0) * 8 + ι (cs 4) * (4 * (l1W * l1W + l2W * l2W)) := by
              simp [Fin.sum_univ_eight, hsum_b]
    have h4l : (4 : W2) * (l1W * l1W + l2W * l2W) = 8 * (ι l1W + 5 * (4 : W2)⁻¹) := by
      have hιl1 : ι l1W = algebraMap L W2 cF := by rw [hιL, hhc_l1]
      have hmap := congrArg (algebraMap L W2) (field_4l_id l1 l2)
      rw [hιl1]
      simpa only [l1W, l2W, cF, map_add, map_mul, map_sub, map_inv₀, map_ofNat] using hmap
    have h8comm : ∀ u : W2, ι u * (8 : W2) = 8 * ι u := fun u => by
      simpa only [map_ofNat] using (Algebra.commutes (8 : L) (ι u)).symm
    refine ⟨cs 0 + cs 4 * (l1W + 5 * (4 : W2)⁻¹), ?_⟩
    have h8ne : (8 : W2) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8ne
    rw [h8sum, h4l, h8comm (cs 0)]
    have h8c4 : ι (cs 4) * (8 * (ι l1W + 5 * (4 : W2)⁻¹)) =
        8 * (ι (cs 4) * (ι l1W + 5 * (4 : W2)⁻¹)) := by
      rw [← mul_assoc, h8comm (cs 4), mul_assoc]
    rw [h8c4, ← mul_add]
    simp only [map_add, map_mul, map_inv₀, map_ofNat]
  exact ⟨hc, W2, inferInstance, inferInstance, g2, ι, Γ1, Γ2, Γ3,
    hg2, hhc_l1, hhc_l2, hιL, hιg,
    hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2, hΓι, hΓdesc, hspanF⟩
