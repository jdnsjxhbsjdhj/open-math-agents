import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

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
    have : (1 : D1) = 0 := by simpa only [map_one, map_zero] using congrArg h1 h0
    exact one_ne_zero this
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
    have hsum1 : h1 a * (h1 b)⁻¹ + h1 c * (h1 d)⁻¹ =
        h1 (a * u + c * v) * (h1 (d * v))⁻¹ := by
      rw [map_add, map_mul, map_mul, map_mul, add_mul, mul_inv_rev]
      congr 1
      · rw [← mul_inv_rev, hdv1, mul_inv_rev]
        have hu1 : h1 u ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hdv1; exact mul_ne_zero hd1 hv1 hdv1
        calc
          h1 a * (h1 b)⁻¹ = h1 a * (h1 u * (h1 u)⁻¹) * (h1 b)⁻¹ := by
            rw [mul_inv_cancel₀ hu1, mul_one]
          _ = h1 a * h1 u * ((h1 u)⁻¹ * (h1 b)⁻¹) := by simp only [mul_assoc]
      · calc
          h1 c * (h1 d)⁻¹ = h1 c * (h1 v * (h1 v)⁻¹) * (h1 d)⁻¹ := by
            rw [mul_inv_cancel₀ hv1, mul_one]
          _ = h1 c * h1 v * ((h1 v)⁻¹ * (h1 d)⁻¹) := by simp only [mul_assoc]
    rw [hφ_eq _ (a * u + c * v) (d * v) hdv_ne hsum1,
        map_add, map_mul, map_mul, map_mul, add_mul, mul_inv_rev]
    congr 1
    · rw [← mul_inv_rev, hdv2, mul_inv_rev]
      have hu2 : h2 u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdv2; exact mul_ne_zero hd2 hv2 hdv2
      calc
        h2 a * h2 u * ((h2 u)⁻¹ * (h2 b)⁻¹) = h2 a * (h2 u * (h2 u)⁻¹) * (h2 b)⁻¹ := by
          simp only [mul_assoc]
        _ = h2 a * (h2 b)⁻¹ := by rw [mul_inv_cancel₀ hu2, mul_one]
    · calc
        h2 c * h2 v * ((h2 v)⁻¹ * (h2 d)⁻¹) = h2 c * (h2 v * (h2 v)⁻¹) * (h2 d)⁻¹ := by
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
    rw [hφ_eq _ (a * u) (d * v) hdv_ne hprod1, map_mul, map_mul, mul_inv_rev]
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

private lemma weyl_frac_eq_on_gens
    {L W D : Type} [Field L] [DivisionRing W] [Algebra L W] [DivisionRing D]
    {r : ℕ} (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (f1 f2 : W →+* D)
    (hL : ∀ l : L, f1 (algebraMap L W l) = f2 (algebraMap L W l))
    (hx : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))))
    (hd : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))))) :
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
    | grade1 v => cases v with | inl i => exact hx i | inr i => exact hd i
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
    (hx : ∀ i : Fin r, g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i))) ∈ S)
    (hd : ∀ i : Fin r, g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))) ∈ S) :
    ∀ w : W, w ∈ S := by
  have hfree : ∀ a : Operators L r, g (RingCon.mk' (ringConGen (WeylRel L r)) a) ∈ S := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 l =>
      change g (algebraMap L (WeylAlgebra L r) l) ∈ S
      rw [g.commutes l]; exact hL l
    | grade1 v => cases v with | inl i => exact hx i | inr i => exact hd i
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
    a ^ n * b = b * a ^ n :=
  (comm_pow_right h.symm n).symm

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
  unfold normalEval
  rw [Finsupp.sum_single_index]
  rw [map_zero, zero_mul]

private lemma normalEval_smul (a : F) (P : (Fin 4 →₀ ℕ) →₀ F) :
    algebraMap F (WeylAlgebra F 2) a * normalEval P = normalEval (a • P) := by
  unfold normalEval
  rw [Finsupp.mul_sum]
  rw [Finsupp.sum_of_support_subset (a • P) Finsupp.support_smul _ (fun e _ => by rw [map_zero, zero_mul])]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro e _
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
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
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
      intro b hb
      cases v with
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
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  have hterm : ∀ e' : Fin 4 →₀ ℕ,
      (Finsupp.single (e' - Finsupp.single i 1) (P e' * (e' i : F))) e =
      if e' = e + Finsupp.single i 1 then P e' * (e' i : F) else 0 := by
    intro e'
    rw [Finsupp.single_apply]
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
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · simp
  · have hP0 : P (e + Finsupp.single i 1) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hP0, zero_mul]

private lemma normalEval_diffMon0 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 0 P) = (wDX : WeylAlgebra F 2) * normalEval P - normalEval P * wDX := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wDX).symm, mul_assoc, wDX_mul_normalMon,
        mul_assoc, normalMon_mul_wDX, mul_add, ← mul_assoc, ← map_mul]
    abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_diffMon1 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 1 P) = (wDY : WeylAlgebra F 2) * normalEval P - normalEval P * wDY := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wDY).symm, mul_assoc, wDY_mul_normalMon,
        mul_assoc, normalMon_mul_wDY, mul_add, ← mul_assoc, ← map_mul]
    abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_diffMon2 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 2 P) = normalEval P * (wX : WeylAlgebra F 2) - wX * normalEval P := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wX).symm, mul_assoc (algebraMap F (WeylAlgebra F 2) (P e)) wX,
        wX_mul_normalMon, mul_assoc, normalMon_mul_wX, mul_add, ← mul_assoc, ← map_mul]
    abel
  · intro e; rw [map_zero, zero_mul]
  · intro e c1 c2; rw [map_add, add_mul]

private lemma normalEval_diffMon3 (P : (Fin 4 →₀ ℕ) →₀ F) :
    normalEval (diffMon 3 P) = normalEval P * (wY : WeylAlgebra F 2) - wY * normalEval P := by
  unfold diffMon normalEval
  rw [Finsupp.sum_sum_index]
  · simp_rw [Finsupp.sum_single_index (h := fun e c => algebraMap F (WeylAlgebra F 2) c * normalMon e) (by rw [map_zero, zero_mul])]
    simp only [Finsupp.sum]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← mul_assoc, (Algebra.commutes (P e) wY).symm, mul_assoc (algebraMap F (WeylAlgebra F 2) (P e)) wY,
        wY_mul_normalMon, mul_assoc, normalMon_mul_wY, mul_add, ← mul_assoc, ← map_mul]
    abel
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
    intro P hdeg hΦ
    ext e
    by_cases he : e = 0
    · subst he
      by_contra hP0
      have hsupp : P.support = {0} := by
        ext x
        simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hx
          have hle : monDeg x ≤ 0 := le_trans (Finset.le_sup (f := monDeg) (Finsupp.mem_support_iff.mpr hx)) hdeg
          ext i; fin_cases i <;> simp [monDeg] at hle ⊢ <;> omega
        · rintro rfl; exact hP0
      have hneval : normalEval P = algebraMap F (WeylAlgebra F 2) (P 0) := by
        unfold normalEval
        rw [Finsupp.sum, hsupp, Finset.sum_singleton]
        simp [normalMon]
      rw [hneval] at hΦ
      have h1 : Φ 1 = 0 := by
        have hmul : algebraMap F (WeylAlgebra F 2) (P 0) * algebraMap F (WeylAlgebra F 2) (P 0)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hP0, map_one]
        rw [← hmul, map_mul, hΦ, zero_mul]
      rw [map_one] at h1
      exact one_ne_zero h1
    · by_contra hPe
      have hle : monDeg e ≤ 0 := le_trans (Finset.le_sup (f := monDeg) (Finsupp.mem_support_iff.mpr hPe)) hdeg
      apply he
      ext i; fin_cases i <;> simp [monDeg] at hle ⊢ <;> omega
  | succ d ih =>
    intro P hdeg hΦ
    have hdiff_deg : ∀ i : Fin 4, polyDeg (diffMon i P) ≤ d := by
      intro i
      unfold polyDeg
      apply Finset.sup_le
      intro e he
      have hne : diffMon i P e ≠ 0 := Finsupp.mem_support_iff.mp he
      rw [diffMon_apply] at hne
      have hPne : P (e + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hne
      have hle : monDeg (e + Finsupp.single i 1) ≤ d + 1 :=
        le_trans (Finset.le_sup (f := monDeg) (Finsupp.mem_support_iff.mpr hPne)) hdeg
      have hinc : monDeg (e + Finsupp.single i 1) = monDeg e + 1 := by
        fin_cases i <;> simp [monDeg] <;> omega
      omega
    have hdiff_zero : ∀ i : Fin 4, diffMon i P = 0 := by
      intro i
      apply ih (diffMon i P) (hdiff_deg i)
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
      unfold polyDeg
      apply Finset.sup_le
      intro e he
      have hPe : P e ≠ 0 := Finsupp.mem_support_iff.mp he
      have hcomp : ∀ i : Fin 4, e i = 0 := by
        intro i
        by_contra hi
        let e' : Fin 4 →₀ ℕ := e - Finsupp.single i 1
        have he' : e' + Finsupp.single i 1 = e := by
          ext j; by_cases hji : j = i
          · subst hji; simp [e']; omega
          · simp [e', hji]
        have hval := congrArg (fun Q : (Fin 4 →₀ ℕ) →₀ F => Q e') (hdiff_zero i)
        rw [diffMon_apply, he', Finsupp.zero_apply] at hval
        have hnat : ((e' i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        exact mul_ne_zero hPe hnat hval
      simp [monDeg, hcomp 0, hcomp 1, hcomp 2, hcomp 3]
    exact ih P (le_trans hdeg0 (Nat.zero_le d)) hΦ

private lemma weyl2_injective {D : Type} [DivisionRing D] (Φ : WeylAlgebra F 2 →+* D) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rcases normalEval_surj a with ⟨P, rfl⟩
  have hP := normalEval_eq_zero_of_map_eq_zero Φ (polyDeg P) P le_rfl ha
  rw [hP]; simp [normalEval]

private lemma M_add_ne_zero {W : Type} [DivisionRing W] [Algebra F W]
    (g2 : WeylAlgebra F 2 →ₐ[F] W) (α : F) :
    g2 wX * g2 wDX + g2 wY * g2 wDY + algebraMap F W α ≠ 0 := by
  intro h0
  let e1 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let e2 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
  let P : (Fin 4 →₀ ℕ) →₀ F := Finsupp.single e1 1 + Finsupp.single e2 1 + Finsupp.single 0 α
  have hP_eval : normalEval P = (wX : WeylAlgebra F 2) * wDX + wY * wDY + algebraMap F (WeylAlgebra F 2) α := by
    have h10 : e1 0 = 1 := by simp [e1]
    have h11 : e1 1 = 0 := by simp [e1]
    have h12 : e1 2 = 1 := by simp [e1]
    have h13 : e1 3 = 0 := by simp [e1]
    have h20 : e2 0 = 0 := by simp [e2]
    have h21 : e2 1 = 1 := by simp [e2]
    have h22 : e2 2 = 0 := by simp [e2]
    have h23 : e2 3 = 1 := by simp [e2]
    simp only [P, normalEval_add, normalEval_single, map_one, one_mul, normalMon,
      h10, h11, h12, h13, h20, h21, h22, h23, Finsupp.coe_zero, Pi.zero_apply,
      pow_zero, pow_one, mul_one, one_mul]
  have hgP : g2.toRingHom (normalEval P) = 0 := by
    rw [hP_eval]
    change g2 (wX * wDX + wY * wDY + algebraMap F (WeylAlgebra F 2) α) = 0
    rw [map_add, map_add, map_mul, map_mul, g2.commutes α]
    exact h0
  have hP0 := normalEval_eq_zero_of_map_eq_zero g2.toRingHom (polyDeg P) P le_rfl hgP
  have hval := congrArg (fun Q : (Fin 4 →₀ ℕ) →₀ F => Q e1) hP0
  have hne12 : e2 ≠ e1 := by
    intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h; simp [e1, e2] at this
  have hne01 : (0 : Fin 4 →₀ ℕ) ≠ e1 := by
    intro h; have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h; simp [e1] at this
  simp [P, hne12, hne01] at hval

end Simplicity

private lemma shift_inv {R : Type} [DivisionRing R] {u v t : R}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u * t = t * v) : u⁻¹ * t = t * v⁻¹ := by
  apply mul_left_cancel₀ hu
  rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  apply mul_right_cancel₀ hv
  rw [mul_assoc, mul_assoc t v⁻¹ v, inv_mul_cancel₀ hv, mul_one, h]

private lemma inv_shift {R : Type} [DivisionRing R] {u v t : R}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : t * u = v * t) : t * u⁻¹ = v⁻¹ * t :=
  (shift_inv hv hu h.symm).symm

private lemma poly_factor_a {F : Type} [Field F] [CharZero F] (l1F l2F : F) :
    let cF : F := 2⁻¹ * (l1F * l1F + l2F * l2F - 5 * 2⁻¹)
    let zF : F := l1F * l1F * l2F * l2F + 4⁻¹ * (l1F * l1F + l2F * l2F) - 19 * 16⁻¹
    (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
    (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) *
    (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
    (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) =
    4 * Polynomial.X * (Polynomial.X + 1) *
      (Polynomial.C (4⁻¹ : F) * (Polynomial.X - 1) * (Polynomial.X - 1 + 3) -
       Polynomial.C (2⁻¹ : F) * Polynomial.C cF) +
    Polynomial.C (zF - cF) := by
  intro cF zF
  have h16ne : (16 : Polynomial F) ≠ 0 := by
    rw [← map_ofNat Polynomial.C 16]; exact Polynomial.C_ne_zero.mpr (by norm_num)
  apply mul_left_cancel₀ h16ne
  have h2 : (2 : Polynomial F) * Polynomial.C (2⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h4 : (4 : Polynomial F) * Polynomial.C (4⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 4, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h16 : (16 : Polynomial F) * Polynomial.C (16⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 16, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h4c : (4 : Polynomial F) * Polynomial.C cF =
      2 * (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F) - 5 := by
    simp only [cF, map_add, map_sub, map_mul, map_ofNat]
    linear_combination (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F - 5 * Polynomial.C (2⁻¹ : F)) * 2 * h2 - 5 * h2
  have h16z : (16 : Polynomial F) * Polynomial.C zF =
      16 * Polynomial.C l1F * Polynomial.C l1F * Polynomial.C l2F * Polynomial.C l2F +
      4 * (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F) - 19 := by
    simp only [zF, map_add, map_sub, map_mul, map_ofNat]
    linear_combination (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F) * 4 * h4 - 19 * h16
  have hL : (16 : Polynomial F) *
      ((-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
       (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) *
       (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
       (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) =
      (-2 * Polynomial.X - 1 - 2 * Polynomial.C l1F) *
      (-2 * Polynomial.X - 1 - 2 * Polynomial.C l2F) *
      (2 * Polynomial.X + 1 - 2 * Polynomial.C l1F) *
      (2 * Polynomial.X + 1 - 2 * Polynomial.C l2F) := by
    have t1 : (2 : Polynomial F) * (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) =
        -2 * Polynomial.X - 1 - 2 * Polynomial.C l1F := by linear_combination -h2
    have t2 : (2 : Polynomial F) * (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) =
        -2 * Polynomial.X - 1 - 2 * Polynomial.C l2F := by linear_combination -h2
    have t3 : (2 : Polynomial F) * (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) =
        2 * Polynomial.X + 1 - 2 * Polynomial.C l1F := by linear_combination h2
    have t4 : (2 : Polynomial F) * (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) =
        2 * Polynomial.X + 1 - 2 * Polynomial.C l2F := by linear_combination h2
    calc
      (16 : Polynomial F) * _ =
          ((2 : Polynomial F) * (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F)) *
          ((2 : Polynomial F) * (-Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) *
          ((2 : Polynomial F) * (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l1F)) *
          ((2 : Polynomial F) * (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) := by ring
      _ = _ := by rw [t1, t2, t3, t4]
  rw [hL, map_sub]
  linear_combination
    -(16 * Polynomial.X * (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X - 1 + 3)) * h4
    + (32 * Polynomial.X * (Polynomial.X + 1) * Polynomial.C cF) * h2
    + (8 * Polynomial.X * (Polynomial.X + 1)) * h4c
    + 4 * h4c - h16z

private lemma poly_factor_b {F : Type} [Field F] [CharZero F] (l1F l2F : F) :
    let cF : F := 2⁻¹ * (l1F * l1F + l2F * l2F - 5 * 2⁻¹)
    let zF : F := l1F * l1F * l2F * l2F + 4⁻¹ * (l1F * l1F + l2F * l2F) - 19 * 16⁻¹
    (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
    (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) *
    (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
    (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) =
    4 * (Polynomial.X - 1) * Polynomial.X *
      (Polynomial.C (4⁻¹ : F) * ((Polynomial.X - 1) - 1) * ((Polynomial.X - 1) + 2) -
       Polynomial.C (2⁻¹ : F) * Polynomial.C cF) +
    Polynomial.C (zF - cF) := by
  intro cF zF
  have h16ne : (16 : Polynomial F) ≠ 0 := by
    rw [← map_ofNat Polynomial.C 16]; exact Polynomial.C_ne_zero.mpr (by norm_num)
  apply mul_left_cancel₀ h16ne
  have h2 : (2 : Polynomial F) * Polynomial.C (2⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h4 : (4 : Polynomial F) * Polynomial.C (4⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 4, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h16 : (16 : Polynomial F) * Polynomial.C (16⁻¹ : F) = 1 := by
    rw [← map_ofNat Polynomial.C 16, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h4c : (4 : Polynomial F) * Polynomial.C cF =
      2 * (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F) - 5 := by
    simp only [cF, map_add, map_sub, map_mul, map_ofNat]
    linear_combination (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F - 5 * Polynomial.C (2⁻¹ : F)) * 2 * h2 - 5 * h2
  have h16z : (16 : Polynomial F) * Polynomial.C zF =
      16 * Polynomial.C l1F * Polynomial.C l1F * Polynomial.C l2F * Polynomial.C l2F +
      4 * (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F) - 19 := by
    simp only [zF, map_add, map_sub, map_mul, map_ofNat]
    linear_combination (Polynomial.C l1F * Polynomial.C l1F + Polynomial.C l2F * Polynomial.C l2F) * 4 * h4 - 19 * h16
  have hL : (16 : Polynomial F) *
      ((-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
       (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) *
       (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
       (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) =
      (-2 * (Polynomial.X - 1) - 1 - 2 * Polynomial.C l1F) *
      (-2 * (Polynomial.X - 1) - 1 - 2 * Polynomial.C l2F) *
      (2 * Polynomial.X - 1 - 2 * Polynomial.C l1F) *
      (2 * Polynomial.X - 1 - 2 * Polynomial.C l2F) := by
    have t1 : (2 : Polynomial F) * (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) =
        -2 * (Polynomial.X - 1) - 1 - 2 * Polynomial.C l1F := by linear_combination -h2
    have t2 : (2 : Polynomial F) * (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) =
        -2 * (Polynomial.X - 1) - 1 - 2 * Polynomial.C l2F := by linear_combination -h2
    have t3 : (2 : Polynomial F) * (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) =
        2 * Polynomial.X - 1 - 2 * Polynomial.C l1F := by linear_combination -h2
    have t4 : (2 : Polynomial F) * (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F) =
        2 * Polynomial.X - 1 - 2 * Polynomial.C l2F := by linear_combination -h2
    calc
      (16 : Polynomial F) * _ =
          ((2 : Polynomial F) * (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F)) *
          ((2 : Polynomial F) * (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) *
          ((2 : Polynomial F) * (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F)) *
          ((2 : Polynomial F) * (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) := by ring
      _ = _ := by rw [t1, t2, t3, t4]
  rw [hL, map_sub]
  linear_combination
    -(16 * (Polynomial.X - 1) * Polynomial.X * ((Polynomial.X - 1) - 1) * ((Polynomial.X - 1) + 2)) * h4
    + (32 * (Polynomial.X - 1) * Polynomial.X * Polynomial.C cF) * h2
    + (8 * (Polynomial.X - 1) * Polynomial.X) * h4c
    + 4 * h4c - h16z

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro K _ _ _ F pF W _ _ g2 hg2 A g X Y DX DY l1 l2 s cW zW N a b
    Γ1 Γ2 Γ3 hΓ1l1 hΓ1l2 hΓ2l1 hΓ2l2 hΓ3l1 hΓ3l2 hΓg
  have hCharZeroF : CharZero F := by
    have hinj1 : Function.Injective (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) :=
      MvPolynomial.C_injective (Fin 2) K
    have hinj2 : Function.Injective pF := IsFractionRing.injective _ _
    exact ⟨fun m n h => by
      apply Nat.cast_injective (R := K)
      apply hinj2.comp hinj1
      change pF (MvPolynomial.C (m : K)) = pF (MvPolynomial.C (n : K))
      simpa only [map_natCast] using h⟩
  have _ : CharZero W := charZero_of_injective_algebraMap (algebraMap F W).injective
  have h2ne : (2 : W) ≠ 0 := two_ne_zero
  have h4ne : (4 : W) ≠ 0 := by norm_num
  have h2_eq : (2 : W) = 1 + 1 := by norm_num
  have h3_eq : (3 : W) = 1 + 1 + 1 := by norm_num
  -- Basic Weyl relations in W
  have hXY : X * Y = Y * X := by
    have := congrArg g2 (wX_wY (F := F)); simpa only [X, Y, g, wX, wY, wGen, map_mul] using this
  have hDXDY : DX * DY = DY * DX := by
    have := congrArg g2 (wDX_wDY (F := F)); simpa only [DX, DY, g, wDX, wDY, wGen, map_mul] using this
  have hDXX : DX * X = X * DX + 1 := by
    have := congrArg g2 (wDX_wX (F := F))
    simpa only [DX, X, g, wDX, wX, wGen, map_mul, map_add, map_one] using this
  have hDYY : DY * Y = Y * DY + 1 := by
    have := congrArg g2 (wDY_wY (F := F))
    simpa only [DY, Y, g, wDY, wY, wGen, map_mul, map_add, map_one] using this
  have hDXY : DX * Y = Y * DX := by
    have := congrArg g2 (wDX_wY (F := F)); simpa only [DX, Y, g, wDX, wY, wGen, map_mul] using this
  have hDYX : DY * X = X * DY := by
    have := congrArg g2 (wDY_wX (F := F)); simpa only [DY, X, g, wDY, wX, wGen, map_mul] using this
  set M : W := N + 1
  -- Nonvanishing of M + A α for all α : F
  have hM_ne : ∀ α : F, M + A α ≠ 0 := by
    intro α
    have h1 := M_add_ne_zero g2 (1 + α)
    have h2 : M + A α = g2 wX * g2 wDX + g2 wY * g2 wDY + algebraMap F W (1 + α) := by
      simp only [M, N, A, X, Y, DX, DY, g, wX, wY, wDX, wDY, wGen, map_add, map_one]; abel
    rw [h2]; exact h1
  set l1F : F := pF (MvPolynomial.X 0)
  set l2F : F := pF (MvPolynomial.X 1)
  have hM0_ne : M ≠ 0 := by simpa using hM_ne 0
  have hMp1_ne : M + 1 ≠ 0 := by simpa only [map_one] using hM_ne 1
  have hMm1_ne : M - 1 ≠ 0 := by
    have := hM_ne (-1); rwa [map_neg, map_one, ← sub_eq_add_neg] at this
  have hN_ne : N ≠ 0 := by
    have : N = M - 1 := by simp only [M]; abel
    rw [this]; exact hMm1_ne
  have hNp1_ne : N + 1 ≠ 0 := hM0_ne
  have hNp2_ne : N + 2 ≠ 0 := by
    have : N + 2 = M + 1 := by simp only [M]; rw [h2_eq]; abel
    rw [this]; exact hMp1_ne
  have hf_ne : ∀ (a0 b0 : F), M + A a0 + A b0 ≠ 0 := by
    intro a0 b0; rw [add_assoc, ← map_add]; exact hM_ne (a0 + b0)
  have hm1_ne : M - 2⁻¹ - l1 ≠ 0 := by
    have := hM_ne (-(2⁻¹) - l1F)
    have heq : M + A (-(2⁻¹) - l1F) = M - 2⁻¹ - l1 := by
      simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
    rwa [heq] at this
  have hm2_ne : M - 2⁻¹ - l2 ≠ 0 := by
    have := hM_ne (-(2⁻¹) - l2F)
    have heq : M + A (-(2⁻¹) - l2F) = M - 2⁻¹ - l2 := by
      simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
    rwa [heq] at this
  have hm1p_ne : M - 2⁻¹ + l1 ≠ 0 := by
    have := hM_ne (-(2⁻¹) + l1F)
    have heq : M + A (-(2⁻¹) + l1F) = M - 2⁻¹ + l1 := by
      rw [map_add, map_neg, map_inv₀, map_ofNat]; change M + (-2⁻¹ + l1) = M - 2⁻¹ + l1; abel
    rwa [heq] at this
  have hm2p_ne : M - 2⁻¹ + l2 ≠ 0 := by
    have := hM_ne (-(2⁻¹) + l2F)
    have heq : M + A (-(2⁻¹) + l2F) = M - 2⁻¹ + l2 := by
      rw [map_add, map_neg, map_inv₀, map_ofNat]; change M + (-2⁻¹ + l2) = M - 2⁻¹ + l2; abel
    rwa [heq] at this
  have hp1_ne : M + 2⁻¹ - l1 ≠ 0 := by
    have := hM_ne (2⁻¹ - l1F)
    have heq : M + A (2⁻¹ - l1F) = M + 2⁻¹ - l1 := by
      simp only [A, l1, l1F, map_sub, map_inv₀, map_ofNat]; abel
    rwa [heq] at this
  have hp2_ne : M + 2⁻¹ - l2 ≠ 0 := by
    have := hM_ne (2⁻¹ - l2F)
    have heq : M + A (2⁻¹ - l2F) = M + 2⁻¹ - l2 := by
      simp only [A, l2, l2F, map_sub, map_inv₀, map_ofNat]; abel
    rwa [heq] at this
  have hp1p_ne : M + 2⁻¹ + l1 ≠ 0 := by
    have := hM_ne (2⁻¹ + l1F)
    have heq : M + A (2⁻¹ + l1F) = M + 2⁻¹ + l1 := by
      simp only [A, l1, l1F, map_add, map_inv₀, map_ofNat]; abel
    rwa [heq] at this
  have hp2p_ne : M + 2⁻¹ + l2 ≠ 0 := by
    have := hM_ne (2⁻¹ + l2F)
    have heq : M + A (2⁻¹ + l2F) = M + 2⁻¹ + l2 := by
      simp only [A, l2, l2F, map_add, map_inv₀, map_ofNat]; abel
    rwa [heq] at this
  -- Define h(M), h(M+1), h(-M), h(-(M-1))
  set hM : W := (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) * (2 * M)⁻¹
  set hMp1 : W := (M + 2⁻¹ - l1) * (M + 2⁻¹ - l2) * (2 * (M + 1))⁻¹
  set hNegM : W := (-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) * (2 * (-M))⁻¹
  set hNegMm1 : W := (-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (2 * (-(M - 1)))⁻¹
  have hhM_ne : hM ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1_ne hm2_ne) (inv_ne_zero (mul_ne_zero h2ne hM0_ne))
  have hhMp1_ne : hMp1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp1_ne hp2_ne) (inv_ne_zero (mul_ne_zero h2ne hMp1_ne))
  have hneg_m1 : -M - 2⁻¹ - l1 = -(M + 2⁻¹ + l1) := by abel
  have hneg_m2 : -M - 2⁻¹ - l2 = -(M + 2⁻¹ + l2) := by abel
  have hneg_mm1 : -(M - 1) - 2⁻¹ - l1 = -(M - 2⁻¹ + l1) := by
    have h1 : (2⁻¹ : W) + 2⁻¹ = 1 := by
      apply mul_left_cancel₀ h2ne; rw [mul_add, mul_inv_cancel₀ h2ne]; norm_num
    calc
      -(M - 1) - 2⁻¹ - l1 = -M + (2⁻¹ + 2⁻¹) - 2⁻¹ - l1 := by rw [h1]; abel
      _ = -(M - 2⁻¹ + l1) := by abel
  have hneg_mm2 : -(M - 1) - 2⁻¹ - l2 = -(M - 2⁻¹ + l2) := by
    have h1 : (2⁻¹ : W) + 2⁻¹ = 1 := by
      apply mul_left_cancel₀ h2ne; rw [mul_add, mul_inv_cancel₀ h2ne]; norm_num
    calc
      -(M - 1) - 2⁻¹ - l2 = -M + (2⁻¹ + 2⁻¹) - 2⁻¹ - l2 := by rw [h1]; abel
      _ = -(M - 2⁻¹ + l2) := by abel
  have hhNegM_ne : hNegM ≠ 0 := by
    simp only [hNegM, hneg_m1, hneg_m2]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp1p_ne) (neg_ne_zero.mpr hp2p_ne))
      (inv_ne_zero (mul_ne_zero h2ne (neg_ne_zero.mpr hM0_ne)))
  have hhNegMm1_ne : hNegMm1 ≠ 0 := by
    simp only [hNegMm1, hneg_mm1, hneg_mm2]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm1p_ne) (neg_ne_zero.mpr hm2p_ne))
      (inv_ne_zero (mul_ne_zero h2ne (neg_ne_zero.mpr hMm1_ne)))
  -- Use Polynomial.aeval M : Polynomial F →ₐ[F] W for commutative identities in F[M]
  let ev : Polynomial F →ₐ[F] W := Polynomial.aeval M
  have hev_comm : ∀ p q : Polynomial F, ev p * ev q = ev q * ev p := fun p q => by
    rw [← map_mul, ← map_mul, mul_comm]
  have hev_X : ev Polynomial.X = M := Polynomial.aeval_X M
  have hev_C : ∀ f : F, ev (Polynomial.C f) = A f := fun f => Polynomial.aeval_C M f
  have hcomm_M : ∀ (p : Polynomial F) (u : W), (∃ q : Polynomial F, u = ev q) →
      ev p * u = u * ev p := by
    rintro p u ⟨q, rfl⟩; exact hev_comm p q
  have hcomm_inv : ∀ {u v : W}, u * v = v * u → u ≠ 0 → u⁻¹ * v = v * u⁻¹ := fun h hu =>
    shift_inv hu hu h
  have hM_in : ∀ (α : F), M + A α = ev (Polynomial.X + Polynomial.C α) := fun α => by
    rw [map_add, hev_X, hev_C]
  have hM_ev : M = ev Polynomial.X := hev_X.symm
  have hl1_ev : l1 = ev (Polynomial.C l1F) := (hev_C l1F).symm
  have hl2_ev : l2 = ev (Polynomial.C l2F) := (hev_C l2F).symm
  have hN_ev : N = ev (Polynomial.X - 1) := by
    rw [map_sub, hev_X, map_one]; simp only [M]; abel
  -- Exact factorizations: hNegM * hMp1 = -a and hNegMm1 * hM = -b
  let cF : F := 2⁻¹ * (l1F * l1F + l2F * l2F - 5 * 2⁻¹)
  let zF : F := l1F * l1F * l2F * l2F + 4⁻¹ * (l1F * l1F + l2F * l2F) - 19 * 16⁻¹
  have hcW_ev : cW = ev (Polynomial.C cF) := by
    rw [hev_C]; simp only [cW, s, cF, A, l1, l2, l1F, l2F, map_mul, map_add, map_sub, map_inv₀, map_ofNat]
  have hzW_ev : zW = ev (Polynomial.C zF) := by
    rw [hev_C]; simp only [zW, s, zF, A, l1, l2, l1F, l2F, map_mul, map_add, map_sub, map_inv₀, map_ofNat]
  have hfactor_a : hNegM * hMp1 = -a := by
    have hpoly := poly_factor_a l1F l2F
    have hev_poly := congrArg ev hpoly
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, hev_X, hev_C,
      ← hN_ev, ← hcW_ev, ← hzW_ev, ← hl1_ev, ← hl2_ev] at hev_poly
    simp only [A, map_inv₀, map_ofNat] at hev_poly
    have h4M_ne : (4 : W) * M * (M + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4ne hM0_ne) hMp1_ne
    have h2m_comm : (2 * (-M))⁻¹ * ((M + 2⁻¹ - l1) * (M + 2⁻¹ - l2)) =
        ((M + 2⁻¹ - l1) * (M + 2⁻¹ - l2)) * (2 * (-M))⁻¹ := by
      apply hcomm_inv _ (mul_ne_zero h2ne (neg_ne_zero.mpr hM0_ne))
      have h1 : (2 : W) * (-M) = ev (2 * (-Polynomial.X)) := by simp [hev_X, map_ofNat]
      have h2 : (M + 2⁻¹ - l1) * (M + 2⁻¹ - l2) =
          ev ((Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
              (Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) := by
        simp [hev_X, hev_C, l1, l2, l1F, l2F, A, map_inv₀, map_ofNat]
      rw [h1, h2, hev_comm]
    have hinv_prod : (2 * (-M))⁻¹ * (2 * (M + 1))⁻¹ = -(4 * M * (M + 1))⁻¹ := by
      rw [← mul_inv_rev]
      have heq : (2 * (M + 1)) * (2 * (-M)) = -(4 * M * (M + 1)) := by noncomm_ring
      rw [heq, inv_neg]
    have hLHS : hNegM * hMp1 =
        -((-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) * (M + 2⁻¹ - l1) * (M + 2⁻¹ - l2)) *
        (4 * M * (M + 1))⁻¹ := by
      simp only [hNegM, hMp1]
      calc
        (-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) * (2 * (-M))⁻¹ *
            ((M + 2⁻¹ - l1) * (M + 2⁻¹ - l2) * (2 * (M + 1))⁻¹)
            = (-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) *
                ((2 * (-M))⁻¹ * ((M + 2⁻¹ - l1) * (M + 2⁻¹ - l2))) * (2 * (M + 1))⁻¹ := by
              simp only [mul_assoc]
        _ = (-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) *
                (((M + 2⁻¹ - l1) * (M + 2⁻¹ - l2)) * (2 * (-M))⁻¹) * (2 * (M + 1))⁻¹ := by
              rw [h2m_comm]
        _ = (-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) * (M + 2⁻¹ - l1) * (M + 2⁻¹ - l2) *
                ((2 * (-M))⁻¹ * (2 * (M + 1))⁻¹) := by simp only [mul_assoc]
        _ = -((-M - 2⁻¹ - l1) * (-M - 2⁻¹ - l2) * (M + 2⁻¹ - l1) * (M + 2⁻¹ - l2)) *
                (4 * M * (M + 1))⁻¹ := by rw [hinv_prod, mul_neg, neg_mul]
    have hRHS : a =
        (4 * M * (M + 1) * (4⁻¹ * N * (N + 3) - 2⁻¹ * cW) + (zW - cW)) * (4 * M * (M + 1))⁻¹ := by
      have hcomm1 : (4 * M * (M + 1)) * (4⁻¹ * N * (N + 3) - 2⁻¹ * cW) =
          (4⁻¹ * N * (N + 3) - 2⁻¹ * cW) * (4 * M * (M + 1)) := by
        have h1 : 4 * M * (M + 1) = ev (4 * Polynomial.X * (Polynomial.X + 1)) := by
          simp [hev_X, map_ofNat]
        have h2 : 4⁻¹ * N * (N + 3) - 2⁻¹ * cW =
            ev (Polynomial.C (4⁻¹ : F) * (Polynomial.X - 1) * (Polynomial.X - 1 + 3) -
                Polynomial.C (2⁻¹ : F) * Polynomial.C cF) := by
          simp [hev_C, ← hN_ev, hcW_ev, A, map_inv₀, map_ofNat]
        rw [h1, h2, hev_comm]
      have hinv4 : (4 * M * (M + 1))⁻¹ = 4⁻¹ * M⁻¹ * (M + 1)⁻¹ := by
        calc
          (4 * M * (M + 1))⁻¹ = ((M + 1) * (M * 4))⁻¹ := by
            congr 1; noncomm_ring
          _ = 4⁻¹ * M⁻¹ * (M + 1)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, mul_assoc]
      have hz_comm : (zW - cW) * (4 : W)⁻¹ = (4 : W)⁻¹ * (zW - cW) := by
        have h4 : (4 : W)⁻¹ = A (4⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
        rw [h4, ← Algebra.commutes]
      rw [add_mul, hcomm1, mul_assoc, mul_inv_cancel₀ h4M_ne, mul_one, hinv4]
      have hNp1 : N + 1 = M := rfl
      have hNp2 : N + 2 = M + 1 := by simp only [M]; rw [h2_eq]; abel
      dsimp only [a]; rw [hNp1, hNp2]
      congr 1
      symm
      calc
        (zW - cW) * (4⁻¹ * M⁻¹ * (M + 1)⁻¹)
            = ((zW - cW) * 4⁻¹) * M⁻¹ * (M + 1)⁻¹ := by simp only [mul_assoc]
        _ = (4⁻¹ * (zW - cW)) * M⁻¹ * (M + 1)⁻¹ := by rw [hz_comm]
    rw [hLHS, hev_poly, hRHS, neg_mul]
  have hfactor_b : hNegMm1 * hM = -b := by
    have hpoly := poly_factor_b l1F l2F
    have hev_poly := congrArg ev hpoly
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, hev_X, hev_C,
      ← hN_ev, ← hcW_ev, ← hzW_ev, ← hl1_ev, ← hl2_ev] at hev_poly
    simp only [A, map_inv₀, map_ofNat] at hev_poly
    have h4N_ne : (4 : W) * N * M ≠ 0 := mul_ne_zero (mul_ne_zero h4ne hN_ne) hM0_ne
    have hN_eq : M - 1 = N := by simp only [M]; abel
    have h2n_comm : (2 * (-(M - 1)))⁻¹ * ((M - 2⁻¹ - l1) * (M - 2⁻¹ - l2)) =
        ((M - 2⁻¹ - l1) * (M - 2⁻¹ - l2)) * (2 * (-(M - 1)))⁻¹ := by
      apply hcomm_inv _ (mul_ne_zero h2ne (neg_ne_zero.mpr hMm1_ne))
      have h1 : (2 : W) * (-(M - 1)) = ev (2 * (-(Polynomial.X - 1))) := by simp [hev_X, map_ofNat]
      have h2 : (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) =
          ev ((Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
              (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)) := by
        simp [hev_X, hev_C, l1, l2, l1F, l2F, A, map_inv₀, map_ofNat]
      rw [h1, h2, hev_comm]
    have hinv_prod : (2 * (-(M - 1)))⁻¹ * (2 * M)⁻¹ = -(4 * N * M)⁻¹ := by
      rw [← mul_inv_rev, hN_eq]
      have heq : (2 * M) * (2 * (-N)) = -(4 * N * M) := by
        have hMN : M * N = N * M := by simp only [M]; noncomm_ring
        calc
          2 * M * (2 * (-N)) = -(4 * (M * N)) := by noncomm_ring
          _ = -(4 * (N * M)) := by rw [hMN]
          _ = -(4 * N * M) := by rw [mul_assoc]
      rw [heq, inv_neg]
    have hLHS : hNegMm1 * hM =
        -(-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) *
        (4 * N * M)⁻¹ := by
      simp only [hNegMm1, hM]
      calc
        (-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (2 * (-(M - 1)))⁻¹ *
            ((M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) * (2 * M)⁻¹)
            = (-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) *
                ((2 * (-(M - 1)))⁻¹ * ((M - 2⁻¹ - l1) * (M - 2⁻¹ - l2))) * (2 * M)⁻¹ := by
              simp only [mul_assoc]
        _ = (-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) *
                (((M - 2⁻¹ - l1) * (M - 2⁻¹ - l2)) * (2 * (-(M - 1)))⁻¹) * (2 * M)⁻¹ := by
              rw [h2n_comm]
        _ = (-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) *
                ((2 * (-(M - 1)))⁻¹ * (2 * M)⁻¹) := by simp only [mul_assoc]
        _ = -(-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) *
                (4 * N * M)⁻¹ := by rw [hinv_prod]; noncomm_ring
    have hRHS : b =
        (4 * N * M * (4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * cW) + (zW - cW)) * (4 * N * M)⁻¹ := by
      have hcomm1 : (4 * N * M) * (4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * cW) =
          (4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * cW) * (4 * N * M) := by
        have h1 : 4 * N * M = ev (4 * (Polynomial.X - 1) * Polynomial.X) := by
          simp [hev_X, ← hN_ev, map_ofNat]
        have h2 : 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * cW =
            ev (Polynomial.C (4⁻¹ : F) * ((Polynomial.X - 1) - 1) * ((Polynomial.X - 1) + 2) -
                Polynomial.C (2⁻¹ : F) * Polynomial.C cF) := by
          simp [hev_C, ← hN_ev, hcW_ev, A, map_inv₀, map_ofNat]
        rw [h1, h2, hev_comm]
      have hinv4 : (4 * N * M)⁻¹ = 4⁻¹ * N⁻¹ * M⁻¹ := by
        have hMN : M * N = N * M := by simp only [M]; noncomm_ring
        calc
          (4 * N * M)⁻¹ = (M * (N * 4))⁻¹ := by
            congr 1; rw [← mul_assoc, hMN]; noncomm_ring
          _ = 4⁻¹ * N⁻¹ * M⁻¹ := by rw [mul_inv_rev, mul_inv_rev, mul_assoc]
      have hz_comm : (zW - cW) * (4 : W)⁻¹ = (4 : W)⁻¹ * (zW - cW) := by
        have h4 : (4 : W)⁻¹ = A (4⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
        rw [h4, ← Algebra.commutes]
      rw [add_mul, hcomm1, mul_assoc, mul_inv_cancel₀ h4N_ne, mul_one, hinv4]
      have hNp1 : N + 1 = M := rfl
      dsimp only [b]; rw [hNp1]
      congr 1
      symm
      calc
        (zW - cW) * (4⁻¹ * N⁻¹ * M⁻¹)
            = ((zW - cW) * 4⁻¹) * N⁻¹ * M⁻¹ := by simp only [mul_assoc]
        _ = (4⁻¹ * (zW - cW)) * N⁻¹ * M⁻¹ := by rw [hz_comm]
    have hneg_l : -(-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2) =
        -((-(M - 1) - 2⁻¹ - l1) * (-(M - 1) - 2⁻¹ - l2) * (M - 2⁻¹ - l1) * (M - 2⁻¹ - l2)) := by
      noncomm_ring
    rw [hLHS, hneg_l, hN_eq, hev_poly, hRHS, neg_mul]
  have ha_ne : a ≠ 0 := by
    intro h0; have : hNegM * hMp1 = 0 := by rw [hfactor_a, h0, neg_zero]
    exact mul_ne_zero hhNegM_ne hhMp1_ne this
  have hb_ne : b ≠ 0 := by
    intro h0; have : hNegMm1 * hM = 0 := by rw [hfactor_b, h0, neg_zero]
    exact mul_ne_zero hhNegMm1_ne hhM_ne this
  -- Shift rules for M with X, Y, DX, DY
  have hMX : M * X = X * (M + 1) := by
    simp only [M, N]
    calc
      (X * DX + Y * DY + 1) * X = X * (DX * X) + Y * (DY * X) + X := by noncomm_ring
      _ = X * (X * DX + 1) + Y * (X * DY) + X := by rw [hDXX, hDYX]
      _ = X * (X * DX + 1) + (X * Y) * DY + X := by rw [← mul_assoc Y X DY, hXY]
      _ = X * (X * DX + Y * DY + 1 + 1) := by noncomm_ring
  have hMY : M * Y = Y * (M + 1) := by
    simp only [M, N]
    calc
      (X * DX + Y * DY + 1) * Y = X * (DX * Y) + Y * (DY * Y) + Y := by noncomm_ring
      _ = X * (Y * DX) + Y * (Y * DY + 1) + Y := by rw [hDXY, hDYY]
      _ = (Y * X) * DX + Y * (Y * DY + 1) + Y := by rw [← mul_assoc X Y DX, hXY]
      _ = Y * (X * DX + Y * DY + 1 + 1) := by noncomm_ring
  have hMDX : M * DX = DX * (M - 1) := by
    simp only [M, N]
    calc
      (X * DX + Y * DY + 1) * DX = (X * DX) * DX + Y * (DY * DX) + DX := by noncomm_ring
      _ = (DX * X - 1) * DX + Y * (DX * DY) + DX := by
          have h1 : X * DX = DX * X - 1 := eq_sub_of_add_eq hDXX.symm
          rw [h1, hDXDY]
      _ = (DX * X - 1) * DX + (DX * Y) * DY + DX := by rw [← mul_assoc Y DX DY, hDXY]
      _ = DX * (X * DX + Y * DY + 1 - 1) := by noncomm_ring
  have hMDY : M * DY = DY * (M - 1) := by
    simp only [M, N]
    calc
      (X * DX + Y * DY + 1) * DY = X * (DX * DY) + (Y * DY) * DY + DY := by noncomm_ring
      _ = X * (DY * DX) + (DY * Y - 1) * DY + DY := by
          have h1 : Y * DY = DY * Y - 1 := eq_sub_of_add_eq hDYY.symm
          rw [h1, hDXDY]
      _ = (DY * X) * DX + (DY * Y - 1) * DY + DY := by rw [← mul_assoc X DY DX, hDYX]
      _ = DY * (X * DX + Y * DY + 1 - 1) := by noncomm_ring
  have hNX : N * X = X * (N + 1) := by
    have : (N + 1) * X = X * (N + 1 + 1) := hMX
    calc
      N * X = (N + 1) * X - X := by noncomm_ring
      _ = X * (N + 1 + 1) - X := by rw [this]
      _ = X * (N + 1) := by noncomm_ring
  have hNY : N * Y = Y * (N + 1) := by
    have : (N + 1) * Y = Y * (N + 1 + 1) := hMY
    calc
      N * Y = (N + 1) * Y - Y := by noncomm_ring
      _ = Y * (N + 1 + 1) - Y := by rw [this]
      _ = Y * (N + 1) := by noncomm_ring
  have hNDX : N * DX = DX * (N - 1) := by
    have : (N + 1) * DX = DX * (N + 1 - 1) := hMDX
    calc
      N * DX = (N + 1) * DX - DX := by noncomm_ring
      _ = DX * (N + 1 - 1) - DX := by rw [this]
      _ = DX * (N - 1) := by noncomm_ring
  have hNDY : N * DY = DY * (N - 1) := by
    have : (N + 1) * DY = DY * (N + 1 - 1) := hMDY
    calc
      N * DY = (N + 1) * DY - DY := by noncomm_ring
      _ = DY * (N + 1 - 1) - DY := by rw [this]
      _ = DY * (N - 1) := by noncomm_ring
  -- Shift rules for hM, hMp1, a, b
  have h_shift_lin : ∀ (t : W) (hMt : M * t = t * (M + 1)) (α : F),
      (M + A α) * t = t * (M + 1 + A α) := fun t hMt α => by
    rw [add_mul, hMt, Algebra.commutes α t]; noncomm_ring
  have h_shift_down : ∀ (t : W) (hMt : M * t = t * (M - 1)) (α : F),
      (M + 1 + A α) * t = t * (M + A α) := fun t hMt α => by
    rw [add_mul, add_mul, one_mul, hMt, Algebra.commutes α t]; noncomm_ring
  have hhM_X : hM * X = X * hMp1 := by
    have h1 : (M - 2⁻¹ - l1) * X = X * (M + 2⁻¹ - l1) := by
      have := h_shift_lin X hMX (-(2⁻¹) - l1F)
      have hl : M + A (-(2⁻¹) - l1F) = M - 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hr : M + 1 + A (-(2⁻¹) - l1F) = M + 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l1) = M + (1 - 2⁻¹) - l1 := by abel
          _ = M + 2⁻¹ - l1 := by rw [h21]
      rwa [hl, hr] at this
    have h2 : (M - 2⁻¹ - l2) * X = X * (M + 2⁻¹ - l2) := by
      have := h_shift_lin X hMX (-(2⁻¹) - l2F)
      have hl : M + A (-(2⁻¹) - l2F) = M - 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hr : M + 1 + A (-(2⁻¹) - l2F) = M + 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l2) = M + (1 - 2⁻¹) - l2 := by abel
          _ = M + 2⁻¹ - l2 := by rw [h21]
      rwa [hl, hr] at this
    have h3 : (2 * M)⁻¹ * X = X * (2 * (M + 1))⁻¹ := by
      apply shift_inv (mul_ne_zero h2ne hM0_ne) (mul_ne_zero h2ne hMp1_ne)
      rw [mul_assoc, hMX, ← mul_assoc]; have : (2 : W) * X = X * 2 := by noncomm_ring
      rw [this, mul_assoc]
    simp only [hM, hMp1]
    rw [mul_assoc, h3, ← mul_assoc, mul_assoc (M - 2⁻¹ - l1), h2, ← mul_assoc, h1]; simp only [mul_assoc]
  have hhM_Y : hM * Y = Y * hMp1 := by
    have h1 : (M - 2⁻¹ - l1) * Y = Y * (M + 2⁻¹ - l1) := by
      have := h_shift_lin Y hMY (-(2⁻¹) - l1F)
      have hl : M + A (-(2⁻¹) - l1F) = M - 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hr : M + 1 + A (-(2⁻¹) - l1F) = M + 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l1) = M + (1 - 2⁻¹) - l1 := by abel
          _ = M + 2⁻¹ - l1 := by rw [h21]
      rwa [hl, hr] at this
    have h2 : (M - 2⁻¹ - l2) * Y = Y * (M + 2⁻¹ - l2) := by
      have := h_shift_lin Y hMY (-(2⁻¹) - l2F)
      have hl : M + A (-(2⁻¹) - l2F) = M - 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hr : M + 1 + A (-(2⁻¹) - l2F) = M + 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l2) = M + (1 - 2⁻¹) - l2 := by abel
          _ = M + 2⁻¹ - l2 := by rw [h21]
      rwa [hl, hr] at this
    have h3 : (2 * M)⁻¹ * Y = Y * (2 * (M + 1))⁻¹ := by
      apply shift_inv (mul_ne_zero h2ne hM0_ne) (mul_ne_zero h2ne hMp1_ne)
      rw [mul_assoc, hMY, ← mul_assoc]; have : (2 : W) * Y = Y * 2 := by noncomm_ring
      rw [this, mul_assoc]
    simp only [hM, hMp1]
    rw [mul_assoc, h3, ← mul_assoc, mul_assoc (M - 2⁻¹ - l1), h2, ← mul_assoc, h1]; simp only [mul_assoc]
  have hhMp1_DX : hMp1 * DX = DX * hM := by
    have h1 : (M + 2⁻¹ - l1) * DX = DX * (M - 2⁻¹ - l1) := by
      have := h_shift_down DX hMDX (-(2⁻¹) - l1F)
      have hr : M + A (-(2⁻¹) - l1F) = M - 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hl : M + 1 + A (-(2⁻¹) - l1F) = M + 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l1) = M + (1 - 2⁻¹) - l1 := by abel
          _ = M + 2⁻¹ - l1 := by rw [h21]
      rwa [hl, hr] at this
    have h2 : (M + 2⁻¹ - l2) * DX = DX * (M - 2⁻¹ - l2) := by
      have := h_shift_down DX hMDX (-(2⁻¹) - l2F)
      have hr : M + A (-(2⁻¹) - l2F) = M - 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hl : M + 1 + A (-(2⁻¹) - l2F) = M + 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l2) = M + (1 - 2⁻¹) - l2 := by abel
          _ = M + 2⁻¹ - l2 := by rw [h21]
      rwa [hl, hr] at this
    have h3 : (2 * (M + 1))⁻¹ * DX = DX * (2 * M)⁻¹ := by
      apply shift_inv (mul_ne_zero h2ne hMp1_ne) (mul_ne_zero h2ne hM0_ne)
      rw [mul_assoc, add_mul, one_mul, hMDX]; noncomm_ring
    simp only [hM, hMp1]
    rw [mul_assoc, h3, ← mul_assoc, mul_assoc (M + 2⁻¹ - l1), h2, ← mul_assoc, h1]; simp only [mul_assoc]
  have hhMp1_DY : hMp1 * DY = DY * hM := by
    have h1 : (M + 2⁻¹ - l1) * DY = DY * (M - 2⁻¹ - l1) := by
      have := h_shift_down DY hMDY (-(2⁻¹) - l1F)
      have hr : M + A (-(2⁻¹) - l1F) = M - 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hl : M + 1 + A (-(2⁻¹) - l1F) = M + 2⁻¹ - l1 := by
        simp only [A, l1, l1F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l1) = M + (1 - 2⁻¹) - l1 := by abel
          _ = M + 2⁻¹ - l1 := by rw [h21]
      rwa [hl, hr] at this
    have h2 : (M + 2⁻¹ - l2) * DY = DY * (M - 2⁻¹ - l2) := by
      have := h_shift_down DY hMDY (-(2⁻¹) - l2F)
      have hr : M + A (-(2⁻¹) - l2F) = M - 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]; abel
      have hl : M + 1 + A (-(2⁻¹) - l2F) = M + 2⁻¹ - l2 := by
        simp only [A, l2, l2F, map_sub, map_neg, map_inv₀, map_ofNat]
        have h21 : (1 : W) - 2⁻¹ = 2⁻¹ := by
          apply mul_left_cancel₀ h2ne; rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; norm_num
        calc M + 1 + (-2⁻¹ - l2) = M + (1 - 2⁻¹) - l2 := by abel
          _ = M + 2⁻¹ - l2 := by rw [h21]
      rwa [hl, hr] at this
    have h3 : (2 * (M + 1))⁻¹ * DY = DY * (2 * M)⁻¹ := by
      apply shift_inv (mul_ne_zero h2ne hMp1_ne) (mul_ne_zero h2ne hM0_ne)
      rw [mul_assoc, add_mul, one_mul, hMDY]; noncomm_ring
    simp only [hM, hMp1]
    rw [mul_assoc, h3, ← mul_assoc, mul_assoc (M + 2⁻¹ - l1), h2, ← mul_assoc, h1]; simp only [mul_assoc]
  -- Shift rules for b, a with X, Y, DX, DY
  have hb_shift : ∀ (t : W), N * t = t * (N + 1) → b * t = t * a := by
    intro t hNt
    have hN1t : (N - 1) * t = t * N := by rw [sub_mul, one_mul, hNt, mul_add, mul_one, add_sub_cancel_right]
    have hN2t : (N + 2) * t = t * (N + 3) := by
      rw [add_mul, hNt]; noncomm_ring
    have hNp1t : (N + 1) * t = t * (N + 2) := by
      rw [add_mul, one_mul, hNt]; noncomm_ring
    have hNinv : N⁻¹ * t = t * (N + 1)⁻¹ := shift_inv hN_ne hNp1_ne hNt
    have hNp1inv : (N + 1)⁻¹ * t = t * (N + 2)⁻¹ := shift_inv hNp1_ne hNp2_ne hNp1t
    have hc_t : cW * t = t * cW := by rw [hcW_ev, hev_C, Algebra.commutes]
    have hzc_t : (zW - cW) * t = t * (zW - cW) := by
      rw [hcW_ev, hzW_ev, hev_C, hev_C, ← map_sub, Algebra.commutes]
    have h4inv_t : (4 : W)⁻¹ * t = t * (4 : W)⁻¹ := by
      have : (4 : W)⁻¹ = A (4⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
      rw [this, Algebra.commutes]
    have h2inv_t : (2 : W)⁻¹ * t = t * (2 : W)⁻¹ := by
      have : (2 : W)⁻¹ = A (2⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
      rw [this, Algebra.commutes]
    simp only [b, a]
    rw [add_mul _ _ t, sub_mul _ _ t, mul_add t, mul_sub t]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · rw [mul_assoc, hN2t, ← mul_assoc, mul_assoc 4⁻¹, hN1t, ← mul_assoc, h4inv_t]; simp only [mul_assoc]
    · rw [mul_assoc, hc_t, ← mul_assoc, h2inv_t, mul_assoc]
    · rw [mul_assoc, hNp1inv, ← mul_assoc, mul_assoc (4⁻¹ * (zW - cW)), hNinv,
          ← mul_assoc, mul_assoc 4⁻¹, hzc_t, ← mul_assoc, h4inv_t]; simp only [mul_assoc]
  have hbX : b * X = X * a := hb_shift X hNX
  have hbY : b * Y = Y * a := hb_shift Y hNY
  have ha_shift : ∀ (t : W), N * t = t * (N - 1) → a * t = t * b := by
    intro t hNt
    have hNp1t : (N + 1) * t = t * N := by rw [add_mul, one_mul, hNt, mul_sub, mul_one, sub_add_cancel]
    have hNp2t : (N + 2) * t = t * (N + 1) := by
      rw [add_mul, hNt]; noncomm_ring
    have hNp3t : (N + 3) * t = t * (N + 2) := by
      rw [add_mul, hNt]; noncomm_ring
    have hNp1inv : (N + 1)⁻¹ * t = t * N⁻¹ := shift_inv hNp1_ne hN_ne hNp1t
    have hNp2inv : (N + 2)⁻¹ * t = t * (N + 1)⁻¹ := shift_inv hNp2_ne hNp1_ne hNp2t
    have hc_t : cW * t = t * cW := by rw [hcW_ev, hev_C, Algebra.commutes]
    have hzc_t : (zW - cW) * t = t * (zW - cW) := by
      rw [hcW_ev, hzW_ev, hev_C, hev_C, ← map_sub, Algebra.commutes]
    have h4inv_t : (4 : W)⁻¹ * t = t * (4 : W)⁻¹ := by
      have : (4 : W)⁻¹ = A (4⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
      rw [this, Algebra.commutes]
    have h2inv_t : (2 : W)⁻¹ * t = t * (2 : W)⁻¹ := by
      have : (2 : W)⁻¹ = A (2⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
      rw [this, Algebra.commutes]
    simp only [a, b]
    rw [add_mul _ _ t, sub_mul _ _ t, mul_add t, mul_sub t]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · rw [mul_assoc, hNp3t, ← mul_assoc, mul_assoc 4⁻¹, hNt, ← mul_assoc, h4inv_t]; simp only [mul_assoc]
    · rw [mul_assoc, hc_t, ← mul_assoc, h2inv_t, mul_assoc]
    · rw [mul_assoc, hNp2inv, ← mul_assoc, mul_assoc (4⁻¹ * (zW - cW)), hNp1inv,
          ← mul_assoc, mul_assoc 4⁻¹, hzc_t, ← mul_assoc, h4inv_t]; simp only [mul_assoc]
  have haDX : a * DX = DX * b := ha_shift DX hNDX
  have haDY : a * DY = DY * b := ha_shift DY hNDY
  -- Construct τ : W →+* W by lifting from WeylAlgebra F 2
  let tX : W := a * DY
  let tY : W := -(a * DX)
  let tDX : W := -(b⁻¹ * Y)
  let tDY : W := b⁻¹ * X
  have htXY : tX * tY = tY * tX := by
    simp only [tX, tY, mul_neg, neg_mul]
    congr 1
    calc
      a * DY * (a * DX) = a * DY * (DX * b) := by rw [haDX]
      _ = a * (DY * DX) * b := by simp only [mul_assoc]
      _ = a * (DX * DY) * b := by rw [hDXDY]
      _ = a * DX * (DY * b) := by simp only [mul_assoc]
      _ = a * DX * (a * DY) := by rw [haDY]
  have hb_inv_X : b⁻¹ * X = X * a⁻¹ := shift_inv hb_ne ha_ne hbX
  have hb_inv_Y : b⁻¹ * Y = Y * a⁻¹ := shift_inv hb_ne ha_ne hbY
  have hDX_binv : DX * b⁻¹ = a⁻¹ * DX := inv_shift hb_ne ha_ne haDX.symm
  have hDY_binv : DY * b⁻¹ = a⁻¹ * DY := inv_shift hb_ne ha_ne haDY.symm
  have htDXDY : tDX * tDY = tDY * tDX := by
    simp only [tDX, tDY, mul_neg, neg_mul]
    congr 1
    calc
      b⁻¹ * Y * (b⁻¹ * X) = b⁻¹ * Y * (X * a⁻¹) := by rw [hb_inv_X]
      _ = b⁻¹ * (Y * X) * a⁻¹ := by simp only [mul_assoc]
      _ = b⁻¹ * (X * Y) * a⁻¹ := by rw [hXY]
      _ = b⁻¹ * X * (Y * a⁻¹) := by simp only [mul_assoc]
      _ = b⁻¹ * X * (b⁻¹ * Y) := by rw [hb_inv_Y]
  have htX_tDX : tX * tDX = -(Y * DY + 1) := by
    simp only [tX, tDX, mul_neg]
    congr 1
    calc
      a * DY * (b⁻¹ * Y) = a * (DY * b⁻¹) * Y := by simp only [mul_assoc]
      _ = a * (a⁻¹ * DY) * Y := by rw [hDY_binv]
      _ = DY * Y := by rw [← mul_assoc a a⁻¹ DY, mul_inv_cancel₀ ha_ne, one_mul]
      _ = Y * DY + 1 := hDYY
  have htDX_tX : tDX * tX = -(Y * DY) := by
    simp only [tDX, tX, neg_mul]
    congr 1
    calc
      b⁻¹ * Y * (a * DY) = b⁻¹ * (Y * a) * DY := by simp only [mul_assoc]
      _ = b⁻¹ * (b * Y) * DY := by rw [← hbY]
      _ = Y * DY := by rw [← mul_assoc b⁻¹ b Y, inv_mul_cancel₀ hb_ne, one_mul]
  have htY_tDY : tY * tDY = -(X * DX + 1) := by
    simp only [tY, tDY, neg_mul]
    congr 1
    calc
      a * DX * (b⁻¹ * X) = a * (DX * b⁻¹) * X := by simp only [mul_assoc]
      _ = a * (a⁻¹ * DX) * X := by rw [hDX_binv]
      _ = DX * X := by rw [← mul_assoc a a⁻¹ DX, mul_inv_cancel₀ ha_ne, one_mul]
      _ = X * DX + 1 := hDXX
  have htDY_tY : tDY * tY = -(X * DX) := by
    simp only [tDY, tY, mul_neg]
    congr 1
    calc
      b⁻¹ * X * (a * DX) = b⁻¹ * (X * a) * DX := by simp only [mul_assoc]
      _ = b⁻¹ * (b * X) * DX := by rw [← hbX]
      _ = X * DX := by rw [← mul_assoc b⁻¹ b X, inv_mul_cancel₀ hb_ne, one_mul]
  have htDXX : tDX * tX = tX * tDX + 1 := by rw [htDX_tX, htX_tDX]; abel
  have htDYY : tDY * tY = tY * tDY + 1 := by rw [htDY_tY, htY_tDY]; abel
  have htDXY : tDX * tY = tY * tDX := by
    simp only [tDX, tY, neg_mul_neg]
    calc
      b⁻¹ * Y * (a * DX) = b⁻¹ * (Y * a) * DX := by simp only [mul_assoc]
      _ = b⁻¹ * (b * Y) * DX := by rw [← hbY]
      _ = Y * DX := by rw [← mul_assoc b⁻¹ b Y, inv_mul_cancel₀ hb_ne, one_mul]
      _ = DX * Y := hDXY.symm
      _ = a * (a⁻¹ * DX) * Y := by rw [← mul_assoc a a⁻¹ DX, mul_inv_cancel₀ ha_ne, one_mul]
      _ = a * (DX * b⁻¹) * Y := by rw [hDX_binv]
      _ = a * DX * (b⁻¹ * Y) := by simp only [mul_assoc]
  have htDYX : tDY * tX = tX * tDY := by
    simp only [tDY, tX]
    calc
      b⁻¹ * X * (a * DY) = b⁻¹ * (X * a) * DY := by simp only [mul_assoc]
      _ = b⁻¹ * (b * X) * DY := by rw [← hbX]
      _ = X * DY := by rw [← mul_assoc b⁻¹ b X, inv_mul_cancel₀ hb_ne, one_mul]
      _ = DY * X := hDYX.symm
      _ = a * (a⁻¹ * DY) * X := by rw [← mul_assoc a a⁻¹ DY, mul_inv_cancel₀ ha_ne, one_mul]
      _ = a * (DY * b⁻¹) * X := by rw [hDY_binv]
      _ = a * DY * (b⁻¹ * X) := by simp only [mul_assoc]
  let fFree : Operators F 2 →ₐ[F] W :=
    FreeAlgebra.lift F (fun v : Fin 2 ⊕ Fin 2 =>
      match v with
      | .inl 0 => tX
      | .inl 1 => tY
      | .inr 0 => tDX
      | .inr 1 => tDY)
  have hrel : ∀ u v : Operators F 2, WeylRel F 2 u v → fFree u = fFree v := by
    intro u v hr
    cases hr with
    | positions i j =>
      fin_cases i <;> fin_cases j
      · simp [fFree]
      · simpa [fFree] using htXY
      · simpa [fFree] using htXY.symm
      · simp [fFree]
    | derivatives i j =>
      fin_cases i <;> fin_cases j
      · simp [fFree]
      · simpa [fFree] using htDXDY
      · simpa [fFree] using htDXDY.symm
      · simp [fFree]
    | mixed i j =>
      fin_cases i <;> fin_cases j
      · simpa [fFree] using htDXX
      · simpa [fFree] using htDXY
      · simpa [fFree] using htDYX
      · simpa [fFree] using htDYY
  have hcon : ringConGen (WeylRel F 2) ≤ RingCon.ker fFree.toRingHom :=
    RingCon.ringConGen_le.2 (fun u v hr => hrel u v hr)
  let Φτ : WeylAlgebra F 2 →+* W := RingCon.lift (ringConGen (WeylRel F 2)) fFree.toRingHom hcon
  have hΦτ_inj : Function.Injective Φτ := weyl2_injective Φτ
  rcases exists_ringHom_of_isFractionEmbedding_inj hg2 hΦτ_inj with ⟨τ, hτ⟩
  have hτL : ∀ f : F, τ (A f) = A f := by
    intro f
    calc
      τ (A f) = τ (g2.toRingHom (algebraMap F (WeylAlgebra F 2) f)) := by
        change τ (algebraMap F W f) = τ (g2 (algebraMap F (WeylAlgebra F 2) f))
        rw [g2.commutes f]
      _ = Φτ (algebraMap F (WeylAlgebra F 2) f) := hτ _
      _ = fFree (algebraMap F (Operators F 2) f) := rfl
      _ = A f := fFree.commutes f
  have hτX : τ X = a * DY := by
    change τ (g2.toRingHom wX) = tX; rw [hτ]; change fFree (FreeAlgebra.ι F (.inl 0)) = tX; simp [fFree]
  have hτY : τ Y = -(a * DX) := by
    change τ (g2.toRingHom wY) = tY; rw [hτ]; change fFree (FreeAlgebra.ι F (.inl 1)) = tY; simp [fFree]
  have hτDX : τ DX = -(b⁻¹ * Y) := by
    change τ (g2.toRingHom wDX) = tDX; rw [hτ]; change fFree (FreeAlgebra.ι F (.inr 0)) = tDX; simp [fFree]
  have hτDY : τ DY = b⁻¹ * X := by
    change τ (g2.toRingHom wDY) = tDY; rw [hτ]; change fFree (FreeAlgebra.ι F (.inr 1)) = tDY; simp [fFree]
  have hτN : τ N = -(N + 2) := by
    simp only [N, map_add, map_mul, hτX, hτDX, hτY, hτDY]
    change tX * tDX + tY * tDY = -(X * DX + Y * DY + 2)
    rw [htX_tDX, htY_tDY, h2_eq]; abel
  have hτM : τ M = -M := by
    simp only [M, map_add, map_one, hτN]; rw [h2_eq]; abel
  have hτcW : τ cW = cW := by rw [hcW_ev, hev_C]; exact hτL cF
  have hτzW : τ zW = zW := by rw [hzW_ev, hev_C]; exact hτL zF
  have hτa : τ a = b := by
    have h1 : τ (N + 1) = -(N + 1) := by simpa only [M] using hτM
    have h2 : τ (N + 2) = -N := by rw [map_add, map_ofNat, hτN]; abel
    have h3 : τ (N + 3) = -(N - 1) := by rw [map_add, map_ofNat, hτN, h2_eq, h3_eq]; abel
    have h4 : (-(N + 2)) * (-(N - 1)) = (N - 1) * (N + 2) := by rw [h2_eq]; noncomm_ring
    have h5 : (-(N + 1))⁻¹ * (-N)⁻¹ = N⁻¹ * (N + 1)⁻¹ := by
      have hcomm : N * (N + 1) = (N + 1) * N := by noncomm_ring
      rw [inv_neg, inv_neg, neg_mul_neg, ← mul_inv_rev, hcomm, mul_inv_rev]
    simp only [a, b, map_add, map_sub, map_mul, map_inv₀, map_ofNat, hτcW, hτzW, h1, h2, h3, hτN]
    rw [mul_assoc (4 : W)⁻¹, h4, ← mul_assoc (4 : W)⁻¹, mul_assoc (4⁻¹ * (zW - cW)), h5,
        ← mul_assoc (4⁻¹ * (zW - cW))]
  have hτb : τ b = a := by
    have h1 : τ (N - 1) = -(N + 3) := by rw [map_sub, map_one, hτN, h2_eq, h3_eq]; abel
    have h2 : τ (N + 2) = -N := by rw [map_add, map_ofNat, hτN]; abel
    have h3 : τ (N + 1) = -(N + 1) := by simpa only [M] using hτM
    have h4 : (-(N + 3)) * (-N) = N * (N + 3) := by rw [h3_eq]; noncomm_ring
    have h5 : (-(N + 2))⁻¹ * (-(N + 1))⁻¹ = (N + 1)⁻¹ * (N + 2)⁻¹ := by
      have hcomm : (N + 1) * (N + 2) = (N + 2) * (N + 1) := by rw [h2_eq]; noncomm_ring
      rw [inv_neg, inv_neg, neg_mul_neg, ← mul_inv_rev, hcomm, mul_inv_rev]
    simp only [a, b, map_add, map_sub, map_mul, map_inv₀, map_ofNat, hτcW, hτzW, h1, h2, h3, hτN]
    rw [mul_assoc (4 : W)⁻¹, h4, ← mul_assoc (4 : W)⁻¹, mul_assoc (4⁻¹ * (zW - cW)), h5,
        ← mul_assoc (4⁻¹ * (zW - cW))]
  have hτ2 : ∀ w : W, τ (τ w) = w := by
    apply weyl_frac_eq_on_gens g2 hg2 (τ.comp τ) (RingHom.id W)
    · intro f; change τ (τ (A f)) = A f; rw [hτL, hτL]
    · intro i; fin_cases i
      · change τ (τ X) = X
        rw [hτX, map_mul, hτa, hτDY, ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]
      · change τ (τ Y) = Y
        rw [hτY, map_neg, map_mul, hτa, hτDX, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]
    · intro i; fin_cases i
      · change τ (τ DX) = DX
        rw [hτDX, map_neg, map_mul, map_inv₀, hτb, hτY, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
      · change τ (τ DY) = DY
        rw [hτDY, map_mul, map_inv₀, hτb, hτX, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
  -- Define gauge-transformed Weyl basis (X0, Y0, DX0, DY0) and diagonalized basis (q1, p1, q2, p2)
  let X0 : W := hM⁻¹ * X
  let Y0 : W := hM⁻¹ * Y
  let DX0 : W := hMp1 * DX
  let DY0 : W := hMp1 * DY
  have hhM_inv_X : hM⁻¹ * X = X * hMp1⁻¹ := shift_inv hhM_ne hhMp1_ne hhM_X
  have hhM_inv_Y : hM⁻¹ * Y = Y * hMp1⁻¹ := shift_inv hhM_ne hhMp1_ne hhM_Y
  have hX0Y0 : X0 * Y0 = Y0 * X0 := by
    simp only [X0, Y0]
    calc
      hM⁻¹ * X * (hM⁻¹ * Y) = hM⁻¹ * X * (Y * hMp1⁻¹) := by rw [hhM_inv_Y]
      _ = hM⁻¹ * (X * Y) * hMp1⁻¹ := by simp only [mul_assoc]
      _ = hM⁻¹ * (Y * X) * hMp1⁻¹ := by rw [hXY]
      _ = hM⁻¹ * Y * (X * hMp1⁻¹) := by simp only [mul_assoc]
      _ = hM⁻¹ * Y * (hM⁻¹ * X) := by rw [hhM_inv_X]
  have hDX0DY0 : DX0 * DY0 = DY0 * DX0 := by
    simp only [DX0, DY0]
    calc
      hMp1 * DX * (hMp1 * DY) = hMp1 * DX * (DY * hM) := by rw [hhMp1_DY]
      _ = hMp1 * (DX * DY) * hM := by simp only [mul_assoc]
      _ = hMp1 * (DY * DX) * hM := by rw [hDXDY]
      _ = hMp1 * DY * (DX * hM) := by simp only [mul_assoc]
      _ = hMp1 * DY * (hMp1 * DX) := by rw [hhMp1_DX]
  have hX0DX0 : X0 * DX0 = X * DX := by
    simp only [X0, DX0]
    calc
      hM⁻¹ * X * (hMp1 * DX) = hM⁻¹ * (X * hMp1) * DX := by simp only [mul_assoc]
      _ = hM⁻¹ * (hM * X) * DX := by rw [hhM_X]
      _ = X * DX := by rw [← mul_assoc hM⁻¹ hM X, inv_mul_cancel₀ hhM_ne, one_mul]
  have hY0DY0 : Y0 * DY0 = Y * DY := by
    simp only [Y0, DY0]
    calc
      hM⁻¹ * Y * (hMp1 * DY) = hM⁻¹ * (Y * hMp1) * DY := by simp only [mul_assoc]
      _ = hM⁻¹ * (hM * Y) * DY := by rw [hhM_Y]
      _ = Y * DY := by rw [← mul_assoc hM⁻¹ hM Y, inv_mul_cancel₀ hhM_ne, one_mul]
  have hDX0X0 : DX0 * X0 = X0 * DX0 + 1 := by
    rw [hX0DX0]
    simp only [DX0, X0]
    calc
      hMp1 * DX * (hM⁻¹ * X) = hMp1 * (DX * hM⁻¹) * X := by simp only [mul_assoc]
      _ = hMp1 * (hMp1⁻¹ * DX) * X := by rw [inv_shift hhM_ne hhMp1_ne hhMp1_DX.symm]
      _ = DX * X := by rw [← mul_assoc hMp1 hMp1⁻¹ DX, mul_inv_cancel₀ hhMp1_ne, one_mul]
      _ = X * DX + 1 := hDXX
  have hDY0Y0 : DY0 * Y0 = Y0 * DY0 + 1 := by
    rw [hY0DY0]
    simp only [DY0, Y0]
    calc
      hMp1 * DY * (hM⁻¹ * Y) = hMp1 * (DY * hM⁻¹) * Y := by simp only [mul_assoc]
      _ = hMp1 * (hMp1⁻¹ * DY) * Y := by rw [inv_shift hhM_ne hhMp1_ne hhMp1_DY.symm]
      _ = DY * Y := by rw [← mul_assoc hMp1 hMp1⁻¹ DY, mul_inv_cancel₀ hhMp1_ne, one_mul]
      _ = Y * DY + 1 := hDYY
  have hDX0Y0 : DX0 * Y0 = Y0 * DX0 := by
    simp only [DX0, Y0]
    calc
      hMp1 * DX * (hM⁻¹ * Y) = hMp1 * (DX * hM⁻¹) * Y := by simp only [mul_assoc]
      _ = hMp1 * (hMp1⁻¹ * DX) * Y := by rw [inv_shift hhM_ne hhMp1_ne hhMp1_DX.symm]
      _ = DX * Y := by rw [← mul_assoc hMp1 hMp1⁻¹ DX, mul_inv_cancel₀ hhMp1_ne, one_mul]
      _ = Y * DX := hDXY
      _ = hM⁻¹ * (hM * Y) * DX := by rw [← mul_assoc hM⁻¹ hM Y, inv_mul_cancel₀ hhM_ne, one_mul]
      _ = hM⁻¹ * (Y * hMp1) * DX := by rw [hhM_Y]
      _ = hM⁻¹ * Y * (hMp1 * DX) := by simp only [mul_assoc]
  have hDY0X0 : DY0 * X0 = X0 * DY0 := by
    simp only [DY0, X0]
    calc
      hMp1 * DY * (hM⁻¹ * X) = hMp1 * (DY * hM⁻¹) * X := by simp only [mul_assoc]
      _ = hMp1 * (hMp1⁻¹ * DY) * X := by rw [inv_shift hhM_ne hhMp1_ne hhMp1_DY.symm]
      _ = DY * X := by rw [← mul_assoc hMp1 hMp1⁻¹ DY, mul_inv_cancel₀ hhMp1_ne, one_mul]
      _ = X * DY := hDYX
      _ = hM⁻¹ * (hM * X) * DY := by rw [← mul_assoc hM⁻¹ hM X, inv_mul_cancel₀ hhM_ne, one_mul]
      _ = hM⁻¹ * (X * hMp1) * DY := by rw [hhM_X]
      _ = hM⁻¹ * X * (hMp1 * DY) := by simp only [mul_assoc]
  -- Action of τ on hM, hMp1, X0, Y0, DX0, DY0
  have hτl1 : τ l1 = l1 := hτL l1F
  have hτl2 : τ l2 = l2 := hτL l2F
  have hτhM : τ hM = hNegM := by
    simp only [hM, hNegM, map_mul, map_sub, map_inv₀, map_ofNat, hτM, hτl1, hτl2]
  have hτhMp1 : τ hMp1 = hNegMm1 := by
    have h1 : τ (M + 1) = -(M - 1) := by rw [map_add, map_one, hτM]; abel
    have h2 : -(M - 1) - 2⁻¹ = -M + 2⁻¹ := by
      have h21 : (2⁻¹ : W) + 2⁻¹ = 1 := by
        apply mul_left_cancel₀ h2ne; rw [mul_add, mul_inv_cancel₀ h2ne]; norm_num
      calc -(M - 1) - 2⁻¹ = -M + (2⁻¹ + 2⁻¹) - 2⁻¹ := by rw [h21]; abel
        _ = -M + 2⁻¹ := by abel
    simp only [hMp1, hNegMm1, map_mul, map_sub, map_add, map_inv₀, map_one, map_ofNat, hτM, hτl1, hτl2]
    rw [h2]
    have h3 : -M + 1 = -(M - 1) := by abel
    rw [h3]
  have hτX0 : τ X0 = -DY0 := by
    simp only [X0, DY0, map_mul, map_inv₀, hτhM, hτX]
    have h1 : hNegM⁻¹ * a = -hMp1 := by
      have haeq : a = -(hNegM * hMp1) := by rw [hfactor_a, neg_neg]
      rw [haeq, mul_neg, ← mul_assoc, inv_mul_cancel₀ hhNegM_ne, one_mul]
    rw [← mul_assoc, h1, neg_mul]
  have hτY0 : τ Y0 = DX0 := by
    simp only [Y0, DX0, map_mul, map_inv₀, hτhM, hτY]
    have h1 : hNegM⁻¹ * a = -hMp1 := by
      have haeq : a = -(hNegM * hMp1) := by rw [hfactor_a, neg_neg]
      rw [haeq, mul_neg, ← mul_assoc, inv_mul_cancel₀ hhNegM_ne, one_mul]
    rw [mul_neg, ← mul_assoc, h1, neg_mul, neg_neg]
  have hτDX0 : τ DX0 = Y0 := by
    simp only [DX0, Y0, map_mul, hτhMp1, hτDX]
    have h1 : hNegMm1 * b⁻¹ = -hM⁻¹ := by
      have hbeq : b = -(hNegMm1 * hM) := by rw [hfactor_b, neg_neg]
      rw [hbeq, inv_neg, mul_inv_rev, mul_neg, ← mul_assoc]
      have hcomm : hNegMm1 * hM⁻¹ = hM⁻¹ * hNegMm1 := by
        apply (hcomm_inv _ hhM_ne).symm
        -- hM and hNegMm1 are both rational functions in M over F, wait: check directly via ev
        have h1' : hNegMm1 * hM = -b := hfactor_b
        -- Even simpler: prove b⁻¹ * hNegMm1 = -hM⁻¹ directly!
        have hcomm2 : hM * hNegMm1 = hNegMm1 * hM := by
          have hc1 : ∀ u v : Polynomial F, ev u * ev v = ev v * ev u := hev_comm
          set p1' : Polynomial F := (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
            (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)
          set p2' : Polynomial F := (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
            (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)
          set d1' : Polynomial F := 2 * Polynomial.X
          set d2' : Polynomial F := 2 * (-(Polynomial.X - 1))
          have hhM_eq : hM = ev p1' * (ev d1')⁻¹ := by
            simp [hM, p1', d1', hev_X, hev_C, l1, l2, l1F, l2F, A, map_inv₀, map_ofNat]
          have hhN_eq : hNegMm1 = ev p2' * (ev d2')⁻¹ := by
            simp [hNegMm1, p2', d2', hev_X, hev_C, l1, l2, l1F, l2F, A, map_inv₀, map_ofNat]
          have hd1_ne : ev d1' ≠ 0 := by simp [d1', hev_X, map_ofNat]; exact hM0_ne
          have hd2_ne : ev d2' ≠ 0 := by
            simp [d2', hev_X, map_ofNat]
            exact sub_ne_zero.mpr (fun h => hMm1_ne (sub_eq_zero.mpr h.symm))
          rw [hhM_eq, hhN_eq]
          have c1 : (ev d1')⁻¹ * ev p2' = ev p2' * (ev d1')⁻¹ := hcomm_inv (hc1 d1' p2') hd1_ne
          have c2 : (ev d2')⁻¹ * ev p1' = ev p1' * (ev d2')⁻¹ := hcomm_inv (hc1 d2' p1') hd2_ne
          have c3 : (ev d1')⁻¹ * (ev d2')⁻¹ = (ev d2')⁻¹ * (ev d1')⁻¹ := by
            rw [← mul_inv_rev, ← mul_inv_rev, hc1 d2' d1']
          calc
            ev p1' * (ev d1')⁻¹ * (ev p2' * (ev d2')⁻¹)
                = ev p1' * ((ev d1')⁻¹ * ev p2') * (ev d2')⁻¹ := by simp only [mul_assoc]
            _ = (ev p1' * ev p2') * ((ev d1')⁻¹ * (ev d2')⁻¹) := by rw [c1]; simp only [mul_assoc]
            _ = (ev p2' * ev p1') * ((ev d2')⁻¹ * (ev d1')⁻¹) := by rw [hc1 p1' p2', c3]
            _ = ev p2' * (ev p1' * (ev d2')⁻¹) * (ev d1')⁻¹ := by simp only [mul_assoc]
            _ = ev p2' * (ev d2')⁻¹ * (ev p1' * (ev d1')⁻¹) := by rw [← c2]; simp only [mul_assoc]
        exact hcomm2
      rw [hcomm, mul_assoc hM⁻¹, mul_inv_cancel₀ hhNegMm1_ne, mul_one]
    rw [mul_neg, ← mul_assoc, h1, neg_mul, neg_neg]
  have hτDY0 : τ DY0 = -X0 := by
    simp only [DY0, X0, map_mul, hτhMp1, hτDY]
    have h1 : hNegMm1 * b⁻¹ = -hM⁻¹ := by
      have hbeq : b = -(hNegMm1 * hM) := by rw [hfactor_b, neg_neg]
      rw [hbeq, inv_neg, mul_inv_rev, mul_neg, ← mul_assoc]
      have hcomm : hNegMm1 * hM⁻¹ = hM⁻¹ * hNegMm1 := by
        apply (hcomm_inv _ hhM_ne).symm
        have hc1 : ∀ u v : Polynomial F, ev u * ev v = ev v * ev u := hev_comm
        set p1' : Polynomial F := (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
          (Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)
        set p2' : Polynomial F := (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F) *
          (-(Polynomial.X - 1) - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F)
        set d1' : Polynomial F := 2 * Polynomial.X
        set d2' : Polynomial F := 2 * (-(Polynomial.X - 1))
        have hhM_eq : hM = ev p1' * (ev d1')⁻¹ := by
          simp [hM, p1', d1', hev_X, hev_C, l1, l2, l1F, l2F, A, map_inv₀, map_ofNat]
        have hhN_eq : hNegMm1 = ev p2' * (ev d2')⁻¹ := by
          simp [hNegMm1, p2', d2', hev_X, hev_C, l1, l2, l1F, l2F, A, map_inv₀, map_ofNat]
        have hd1_ne : ev d1' ≠ 0 := by simp [d1', hev_X, map_ofNat]; exact hM0_ne
        have hd2_ne : ev d2' ≠ 0 := by
          simp [d2', hev_X, map_ofNat]
          exact sub_ne_zero.mpr (fun h => hMm1_ne (sub_eq_zero.mpr h.symm))
        rw [hhM_eq, hhN_eq]
        have c1 : (ev d1')⁻¹ * ev p2' = ev p2' * (ev d1')⁻¹ := hcomm_inv (hc1 d1' p2') hd1_ne
        have c2 : (ev d2')⁻¹ * ev p1' = ev p1' * (ev d2')⁻¹ := hcomm_inv (hc1 d2' p1') hd2_ne
        have c3 : (ev d1')⁻¹ * (ev d2')⁻¹ = (ev d2')⁻¹ * (ev d1')⁻¹ := by
          rw [← mul_inv_rev, ← mul_inv_rev, hc1 d2' d1']
        calc
          ev p1' * (ev d1')⁻¹ * (ev p2' * (ev d2')⁻¹)
              = ev p1' * ((ev d1')⁻¹ * ev p2') * (ev d2')⁻¹ := by simp only [mul_assoc]
          _ = (ev p1' * ev p2') * ((ev d1')⁻¹ * (ev d2')⁻¹) := by rw [c1]; simp only [mul_assoc]
          _ = (ev p2' * ev p1') * ((ev d2')⁻¹ * (ev d1')⁻¹) := by rw [hc1 p1' p2', c3]
          _ = ev p2' * (ev p1' * (ev d2')⁻¹) * (ev d1')⁻¹ := by simp only [mul_assoc]
          _ = ev p2' * (ev d2')⁻¹ * (ev p1' * (ev d1')⁻¹) := by rw [← c2]; simp only [mul_assoc]
      rw [hcomm, mul_assoc hM⁻¹, mul_inv_cancel₀ hhNegMm1_ne, mul_one]
    rw [← mul_assoc, h1, neg_mul]
  -- Define q1, p1, q2, p2
  let q1 : W := X0 - DY0
  let p1 : W := 2⁻¹ * (DX0 + Y0)
  let q2 : W := X0 + DY0
  let p2 : W := 2⁻¹ * (DX0 - Y0)
  have h2inv_comm : ∀ u : W, u * (2 : W)⁻¹ = (2 : W)⁻¹ * u := fun u => by
    have : (2 : W)⁻¹ = A (2⁻¹ : F) := by simp [A, map_inv₀, map_ofNat]
    rw [this, ← Algebra.commutes]
  have h2inv_add : (2 : W)⁻¹ + 2⁻¹ = 1 := by
    apply mul_left_cancel₀ h2ne; rw [mul_add, mul_inv_cancel₀ h2ne]; norm_num
  have hq12 : q1 * q2 = q2 * q1 := by
    simp only [q1, q2]
    calc
      (X0 - DY0) * (X0 + DY0) = X0 * X0 + X0 * DY0 - DY0 * X0 - DY0 * DY0 := by noncomm_ring
      _ = X0 * X0 + DY0 * X0 - X0 * DY0 - DY0 * DY0 := by rw [hDY0X0]
      _ = (X0 + DY0) * (X0 - DY0) := by noncomm_ring
  have hp12 : p1 * p2 = p2 * p1 := by
    simp only [p1, p2]
    calc
      2⁻¹ * (DX0 + Y0) * (2⁻¹ * (DX0 - Y0))
          = 2⁻¹ * 2⁻¹ * ((DX0 + Y0) * (DX0 - Y0)) := by
            rw [mul_assoc, ← mul_assoc (DX0 + Y0), h2inv_comm, mul_assoc, mul_assoc]
      _ = 2⁻¹ * 2⁻¹ * (DX0 * DX0 - DX0 * Y0 + Y0 * DX0 - Y0 * Y0) := by congr 1; noncomm_ring
      _ = 2⁻¹ * 2⁻¹ * (DX0 * DX0 - Y0 * DX0 + DX0 * Y0 - Y0 * Y0) := by rw [hDX0Y0]
      _ = 2⁻¹ * 2⁻¹ * ((DX0 - Y0) * (DX0 + Y0)) := by congr 1; noncomm_ring
      _ = 2⁻¹ * (DX0 - Y0) * (2⁻¹ * (DX0 + Y0)) := by
            symm; rw [mul_assoc, ← mul_assoc (DX0 - Y0), h2inv_comm, mul_assoc, mul_assoc]
  have hp1q1 : p1 * q1 = q1 * p1 + 1 := by
    simp only [p1, q1]
    have hcomm : (X0 - DY0) * (2⁻¹ * (DX0 + Y0)) = 2⁻¹ * ((X0 - DY0) * (DX0 + Y0)) := by
      rw [← mul_assoc, h2inv_comm, mul_assoc]
    rw [hcomm, mul_assoc]
    have hinner : (DX0 + Y0) * (X0 - DY0) = (X0 - DY0) * (DX0 + Y0) + 2 := by
      calc
        (DX0 + Y0) * (X0 - DY0) = DX0 * X0 - DX0 * DY0 + Y0 * X0 - Y0 * DY0 := by noncomm_ring
        _ = (X0 * DX0 + 1) - DY0 * DX0 + X0 * Y0 - (DY0 * Y0 - 1) := by
            rw [hDX0X0, hDX0DY0, hX0Y0, eq_sub_of_add_eq hDY0Y0.symm]
        _ = (X0 - DY0) * (DX0 + Y0) + 2 := by rw [h2_eq]; noncomm_ring
    rw [hinner, mul_add, inv_mul_cancel₀ h2ne]
  have hp2q2 : p2 * q2 = q2 * p2 + 1 := by
    simp only [p2, q2]
    have hcomm : (X0 + DY0) * (2⁻¹ * (DX0 - Y0)) = 2⁻¹ * ((X0 + DY0) * (DX0 - Y0)) := by
      rw [← mul_assoc, h2inv_comm, mul_assoc]
    rw [hcomm, mul_assoc]
    have hinner : (DX0 - Y0) * (X0 + DY0) = (X0 + DY0) * (DX0 - Y0) + 2 := by
      calc
        (DX0 - Y0) * (X0 + DY0) = DX0 * X0 + DX0 * DY0 - Y0 * X0 - Y0 * DY0 := by noncomm_ring
        _ = (X0 * DX0 + 1) + DY0 * DX0 - X0 * Y0 - (DY0 * Y0 - 1) := by
            rw [hDX0X0, hDX0DY0, hX0Y0, eq_sub_of_add_eq hDY0Y0.symm]
        _ = (X0 + DY0) * (DX0 - Y0) + 2 := by rw [h2_eq]; noncomm_ring
    rw [hinner, mul_add, inv_mul_cancel₀ h2ne]
  have hp1q2 : p1 * q2 = q2 * p1 := by
    simp only [p1, q2]
    have hcomm : (X0 + DY0) * (2⁻¹ * (DX0 + Y0)) = 2⁻¹ * ((X0 + DY0) * (DX0 + Y0)) := by
      rw [← mul_assoc, h2inv_comm, mul_assoc]
    rw [hcomm, mul_assoc]
    congr 1
    calc
      (DX0 + Y0) * (X0 + DY0) = DX0 * X0 + DX0 * DY0 + Y0 * X0 + Y0 * DY0 := by noncomm_ring
      _ = (X0 * DX0 + 1) + DY0 * DX0 + X0 * Y0 + (DY0 * Y0 - 1) := by
          rw [hDX0X0, hDX0DY0, hX0Y0, eq_sub_of_add_eq hDY0Y0.symm]
      _ = (X0 + DY0) * (DX0 + Y0) := by noncomm_ring
  have hp2q1 : p2 * q1 = q1 * p2 := by
    simp only [p2, q1]
    have hcomm : (X0 - DY0) * (2⁻¹ * (DX0 - Y0)) = 2⁻¹ * ((X0 - DY0) * (DX0 - Y0)) := by
      rw [← mul_assoc, h2inv_comm, mul_assoc]
    rw [hcomm, mul_assoc]
    congr 1
    calc
      (DX0 - Y0) * (X0 - DY0) = DX0 * X0 - DX0 * DY0 - Y0 * X0 + Y0 * DY0 := by noncomm_ring
      _ = (X0 * DX0 + 1) - DY0 * DX0 - X0 * Y0 + (DY0 * Y0 - 1) := by
          rw [hDX0X0, hDX0DY0, hX0Y0, eq_sub_of_add_eq hDY0Y0.symm]
      _ = (X0 - DY0) * (DX0 - Y0) := by noncomm_ring
  have hτq1 : τ q1 = q1 := by simp only [q1, map_sub, hτX0, hτDY0]; abel
  have hτp1 : τ p1 = p1 := by
    simp only [p1, map_mul, map_inv₀, map_ofNat, map_add, hτDX0, hτY0]
    rw [add_comm]
  have hτq2 : τ q2 = -q2 := by simp only [q2, map_add, hτX0, hτDY0]; abel
  have hτp2 : τ p2 = -p2 := by
    simp only [p2, map_mul, map_inv₀, map_ofNat, map_sub, hτDX0, hτY0]; noncomm_ring
  -- Recover X0, DY0, DX0, Y0, M from q1, p1, q2, p2
  have hX0_rec : 2⁻¹ * (q1 + q2) = X0 := by
    dsimp only [q1, q2]
    calc 2⁻¹ * (X0 - DY0 + (X0 + DY0)) = 2⁻¹ * (2 * X0) := by congr 1; rw [h2_eq]; noncomm_ring
      _ = X0 := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hDY0_rec : 2⁻¹ * (q2 - q1) = DY0 := by
    dsimp only [q1, q2]
    calc 2⁻¹ * (X0 + DY0 - (X0 - DY0)) = 2⁻¹ * (2 * DY0) := by congr 1; rw [h2_eq]; noncomm_ring
      _ = DY0 := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hDX0_rec : p1 + p2 = DX0 := by
    dsimp only [p1, p2]
    calc 2⁻¹ * (DX0 + Y0) + 2⁻¹ * (DX0 - Y0) = 2⁻¹ * (2 * DX0) := by rw [h2_eq]; noncomm_ring
      _ = DX0 := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hY0_rec : p1 - p2 = Y0 := by
    dsimp only [p1, p2]
    calc 2⁻¹ * (DX0 + Y0) - 2⁻¹ * (DX0 - Y0) = 2⁻¹ * (2 * Y0) := by rw [h2_eq]; noncomm_ring
      _ = Y0 := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hM_rec : q1 * p2 + q2 * p1 = M := by
    have hcomm1 : (X0 - DY0) * (2⁻¹ * (DX0 - Y0)) = 2⁻¹ * ((X0 - DY0) * (DX0 - Y0)) := by
      rw [← mul_assoc, h2inv_comm, mul_assoc]
    have hcomm2 : (X0 + DY0) * (2⁻¹ * (DX0 + Y0)) = 2⁻¹ * ((X0 + DY0) * (DX0 + Y0)) := by
      rw [← mul_assoc, h2inv_comm, mul_assoc]
    dsimp only [q1, p2, q2, p1]
    rw [hcomm1, hcomm2, ← mul_add]
    have hsum : (X0 - DY0) * (DX0 - Y0) + (X0 + DY0) * (DX0 + Y0) = 2 * (X0 * DX0 + DY0 * Y0) := by
      rw [h2_eq]; noncomm_ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul, hDY0Y0, hX0DX0, hY0DY0]
    simp only [M, N]; abel
  -- Action of Γ1, Γ2, Γ3 on X, Y, DX, DY, M, hM, hMp1, X0, Y0, DX0, DY0, q1, p1, q2, p2
  have hΓX : Γ1 X = X ∧ Γ2 X = X ∧ Γ3 X = X := hΓg (.inl 0)
  have hΓY : Γ1 Y = Y ∧ Γ2 Y = Y ∧ Γ3 Y = Y := hΓg (.inl 1)
  have hΓDX : Γ1 DX = DX ∧ Γ2 DX = DX ∧ Γ3 DX = DX := hΓg (.inr 0)
  have hΓDY : Γ1 DY = DY ∧ Γ2 DY = DY ∧ Γ3 DY = DY := hΓg (.inr 1)
  have hΓ1M : Γ1 M = M := by
    simp only [M, N, map_add, map_mul, map_one, hΓX.1, hΓY.1, hΓDX.1, hΓDY.1]
  have hΓ2M : Γ2 M = M := by
    simp only [M, N, map_add, map_mul, map_one, hΓX.2.1, hΓY.2.1, hΓDX.2.1, hΓDY.2.1]
  have hΓ3M : Γ3 M = M := by
    simp only [M, N, map_add, map_mul, map_one, hΓX.2.2, hΓY.2.2, hΓDX.2.2, hΓDY.2.2]
  have hratio_inv : ∀ (pa pb pc pd : Polynomial F),
      ev pb ≠ 0 → ev pc ≠ 0 → ev pd ≠ 0 →
      (ev pb * ev pc * (ev pd)⁻¹)⁻¹ * (ev pa * ev pc * (ev pd)⁻¹) = ev pa * (ev pb)⁻¹ := by
    intro pa pb pc pd hpb hpc hpd
    rw [mul_inv_rev, mul_inv_rev, inv_inv]
    calc
      ev pd * ((ev pc)⁻¹ * (ev pb)⁻¹) * (ev pa * ev pc * (ev pd)⁻¹)
          = ev pd * (ev pc)⁻¹ * (ev pb)⁻¹ * (ev pa * ev pc) * (ev pd)⁻¹ := by simp only [mul_assoc]
      _ = ev pd * (ev pc)⁻¹ * ((ev pb)⁻¹ * ev pc) * ev pa * (ev pd)⁻¹ := by
          rw [hev_comm pa pc]; simp only [mul_assoc]
      _ = ev pd * ((ev pc)⁻¹ * ev pc) * (ev pb)⁻¹ * ev pa * (ev pd)⁻¹ := by
          rw [hcomm_inv (hev_comm pb pc) hpb]; simp only [mul_assoc]
      _ = (ev pd * (ev pb)⁻¹) * ev pa * (ev pd)⁻¹ := by rw [inv_mul_cancel₀ hpc, mul_one]
      _ = (ev pb)⁻¹ * (ev pd * ev pa) * (ev pd)⁻¹ := by
          rw [← hcomm_inv (hev_comm pb pd) hpb]; simp only [mul_assoc]
      _ = (ev pb)⁻¹ * ev pa * (ev pd * (ev pd)⁻¹) := by
          rw [hev_comm pd pa]; simp only [mul_assoc]
      _ = (ev pb)⁻¹ * ev pa := by rw [mul_inv_cancel₀ hpd, mul_one]
      _ = ev pa * (ev pb)⁻¹ := hcomm_inv (hev_comm pb pa) hpb
  have hratio_dir : ∀ (pa pb pc pd : Polynomial F),
      ev pa ≠ 0 → ev pc ≠ 0 → ev pd ≠ 0 →
      (ev pb * ev pc * (ev pd)⁻¹) * (ev pa * ev pc * (ev pd)⁻¹)⁻¹ = ev pb * (ev pa)⁻¹ := by
    intro pa pb pc pd hpa hpc hpd
    rw [mul_inv_rev, mul_inv_rev, inv_inv]
    calc
      ev pb * ev pc * (ev pd)⁻¹ * (ev pd * ((ev pc)⁻¹ * (ev pa)⁻¹))
          = ev pb * ev pc * ((ev pd)⁻¹ * ev pd) * (ev pc)⁻¹ * (ev pa)⁻¹ := by simp only [mul_assoc]
      _ = ev pb * (ev pc * (ev pc)⁻¹) * (ev pa)⁻¹ := by
          rw [inv_mul_cancel₀ hpd, mul_one]; simp only [mul_assoc]
      _ = ev pb * (ev pa)⁻¹ := by rw [mul_inv_cancel₀ hpc, mul_one]
  set p_m1 : Polynomial F := Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l1F
  set p_m1p : Polynomial F := Polynomial.X - Polynomial.C (2⁻¹ : F) + Polynomial.C l1F
  set p_m2 : Polynomial F := Polynomial.X - Polynomial.C (2⁻¹ : F) - Polynomial.C l2F
  set p_m2p : Polynomial F := Polynomial.X - Polynomial.C (2⁻¹ : F) + Polynomial.C l2F
  set p_p1 : Polynomial F := Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l1F
  set p_p1p : Polynomial F := Polynomial.X + Polynomial.C (2⁻¹ : F) + Polynomial.C l1F
  set p_p2 : Polynomial F := Polynomial.X + Polynomial.C (2⁻¹ : F) - Polynomial.C l2F
  set p_p2p : Polynomial F := Polynomial.X + Polynomial.C (2⁻¹ : F) + Polynomial.C l2F
  set p_2M : Polynomial F := 2 * Polynomial.X
  set p_2Mp1 : Polynomial F := 2 * (Polynomial.X + 1)
  have hev_m1 : ev p_m1 = M - 2⁻¹ - l1 := by simp [p_m1, hev_X, hev_C, l1, l1F, A, map_inv₀, map_ofNat]
  have hev_m1p : ev p_m1p = M - 2⁻¹ + l1 := by simp [p_m1p, hev_X, hev_C, l1, l1F, A, map_inv₀, map_ofNat]
  have hev_m2 : ev p_m2 = M - 2⁻¹ - l2 := by simp [p_m2, hev_X, hev_C, l2, l2F, A, map_inv₀, map_ofNat]
  have hev_m2p : ev p_m2p = M - 2⁻¹ + l2 := by simp [p_m2p, hev_X, hev_C, l2, l2F, A, map_inv₀, map_ofNat]
  have hev_p1 : ev p_p1 = M + 2⁻¹ - l1 := by simp [p_p1, hev_X, hev_C, l1, l1F, A, map_inv₀, map_ofNat]
  have hev_p1p : ev p_p1p = M + 2⁻¹ + l1 := by simp [p_p1p, hev_X, hev_C, l1, l1F, A, map_inv₀, map_ofNat]
  have hev_p2 : ev p_p2 = M + 2⁻¹ - l2 := by simp [p_p2, hev_X, hev_C, l2, l2F, A, map_inv₀, map_ofNat]
  have hev_p2p : ev p_p2p = M + 2⁻¹ + l2 := by simp [p_p2p, hev_X, hev_C, l2, l2F, A, map_inv₀, map_ofNat]
  have hev_2M : ev p_2M = 2 * M := by simp [p_2M, hev_X, map_ofNat]
  have hev_2Mp1 : ev p_2Mp1 = 2 * (M + 1) := by simp [p_2Mp1, hev_X, map_ofNat]
  have hΓ1_hM : (Γ1 hM)⁻¹ * hM = (M - 2⁻¹ - l1) * (M - 2⁻¹ + l1)⁻¹ := by
    have hΓ1h : Γ1 hM = ev p_m1p * ev p_m2 * (ev p_2M)⁻¹ := by
      simp only [hM, map_mul, map_sub, map_inv₀, map_ofNat, hΓ1M, hΓ1l1, hΓ1l2,
        sub_neg_eq_add, hev_m1p, hev_m2, hev_2M]
    have hh : hM = ev p_m1 * ev p_m2 * (ev p_2M)⁻¹ := by simp only [hM, hev_m1, hev_m2, hev_2M]
    rw [hΓ1h, hh, hratio_inv p_m1 p_m1p p_m2 p_2M (hev_m1p ▸ hm1p_ne) (hev_m2 ▸ hm2_ne)
      (hev_2M ▸ mul_ne_zero h2ne hM0_ne), hev_m1, hev_m1p]
  have hΓ1_hMp1 : Γ1 hMp1 * hMp1⁻¹ = (M + 2⁻¹ + l1) * (M + 2⁻¹ - l1)⁻¹ := by
    have hΓ1h : Γ1 hMp1 = ev p_p1p * ev p_p2 * (ev p_2Mp1)⁻¹ := by
      simp only [hMp1, map_mul, map_sub, map_add, map_inv₀, map_one, map_ofNat, hΓ1M, hΓ1l1, hΓ1l2,
        sub_neg_eq_add, hev_p1p, hev_p2, hev_2Mp1]
    have hh : hMp1 = ev p_p1 * ev p_p2 * (ev p_2Mp1)⁻¹ := by simp only [hMp1, hev_p1, hev_p2, hev_2Mp1]
    rw [hΓ1h, hh, hratio_dir p_p1 p_p1p p_p2 p_2Mp1 (hev_p1 ▸ hp1_ne) (hev_p2 ▸ hp2_ne)
      (hev_2Mp1 ▸ mul_ne_zero h2ne hMp1_ne), hev_p1p, hev_p1]
  have hΓ2_hM : (Γ2 hM)⁻¹ * hM = (M - 2⁻¹ - l2) * (M - 2⁻¹ + l2)⁻¹ := by
    have hΓ2h : Γ2 hM = ev p_m2p * ev p_m1 * (ev p_2M)⁻¹ := by
      simp only [hM, map_mul, map_sub, map_inv₀, map_ofNat, hΓ2M, hΓ2l1, hΓ2l2, sub_neg_eq_add]
      rw [← hev_m1, ← hev_m2p, ← hev_2M, hev_comm p_m1 p_m2p]
    have hh : hM = ev p_m2 * ev p_m1 * (ev p_2M)⁻¹ := by
      simp only [hM]; rw [← hev_m1, ← hev_m2, ← hev_2M, hev_comm p_m1 p_m2]
    rw [hΓ2h, hh, hratio_inv p_m2 p_m2p p_m1 p_2M (hev_m2p ▸ hm2p_ne) (hev_m1 ▸ hm1_ne)
      (hev_2M ▸ mul_ne_zero h2ne hM0_ne), hev_m2, hev_m2p]
  have hΓ2_hMp1 : Γ2 hMp1 * hMp1⁻¹ = (M + 2⁻¹ + l2) * (M + 2⁻¹ - l2)⁻¹ := by
    have hΓ2h : Γ2 hMp1 = ev p_p2p * ev p_p1 * (ev p_2Mp1)⁻¹ := by
      simp only [hMp1, map_mul, map_sub, map_add, map_inv₀, map_one, map_ofNat, hΓ2M, hΓ2l1, hΓ2l2, sub_neg_eq_add]
      rw [← hev_p1, ← hev_p2p, ← hev_2Mp1, hev_comm p_p1 p_p2p]
    have hh : hMp1 = ev p_p2 * ev p_p1 * (ev p_2Mp1)⁻¹ := by
      simp only [hMp1]; rw [← hev_p1, ← hev_p2, ← hev_2Mp1, hev_comm p_p1 p_p2]
    rw [hΓ2h, hh, hratio_dir p_p2 p_p2p p_p1 p_2Mp1 (hev_p2 ▸ hp2_ne) (hev_p1 ▸ hp1_ne)
      (hev_2Mp1 ▸ mul_ne_zero h2ne hMp1_ne), hev_p2p, hev_p2]
  have hΓ3_hM : Γ3 hM = hM := by
    simp only [hM, map_mul, map_sub, map_inv₀, map_ofNat, hΓ3M, hΓ3l1, hΓ3l2]
    rw [← hev_m1, ← hev_m2, hev_comm p_m2 p_m1]
  have hΓ3_hMp1 : Γ3 hMp1 = hMp1 := by
    simp only [hMp1, map_mul, map_sub, map_add, map_inv₀, map_one, map_ofNat, hΓ3M, hΓ3l1, hΓ3l2]
    rw [← hev_p1, ← hev_p2, hev_comm p_p2 p_p1]
  have hΓ1X0 : Γ1 X0 = (M - 2⁻¹ - l1) * (M - 2⁻¹ + l1)⁻¹ * X0 := by
    calc
      Γ1 X0 = (Γ1 hM)⁻¹ * X := by simp only [X0, map_mul, map_inv₀, hΓX.1]
      _ = (Γ1 hM)⁻¹ * hM * X0 := by
          simp only [X0, mul_assoc, mul_inv_cancel_left₀ hhM_ne]
      _ = (M - 2⁻¹ - l1) * (M - 2⁻¹ + l1)⁻¹ * X0 := by rw [hΓ1_hM]
  have hΓ1Y0 : Γ1 Y0 = (M - 2⁻¹ - l1) * (M - 2⁻¹ + l1)⁻¹ * Y0 := by
    calc
      Γ1 Y0 = (Γ1 hM)⁻¹ * Y := by simp only [Y0, map_mul, map_inv₀, hΓY.1]
      _ = (Γ1 hM)⁻¹ * hM * Y0 := by
          simp only [Y0, mul_assoc, mul_inv_cancel_left₀ hhM_ne]
      _ = (M - 2⁻¹ - l1) * (M - 2⁻¹ + l1)⁻¹ * Y0 := by rw [hΓ1_hM]
  have hΓ1DX0 : Γ1 DX0 = (M + 2⁻¹ + l1) * (M + 2⁻¹ - l1)⁻¹ * DX0 := by
    calc
      Γ1 DX0 = Γ1 hMp1 * DX := by simp only [DX0, map_mul, hΓDX.1]
      _ = Γ1 hMp1 * hMp1⁻¹ * DX0 := by
          simp only [DX0, mul_assoc, inv_mul_cancel_left₀ hhMp1_ne]
      _ = (M + 2⁻¹ + l1) * (M + 2⁻¹ - l1)⁻¹ * DX0 := by rw [hΓ1_hMp1]
  have hΓ1DY0 : Γ1 DY0 = (M + 2⁻¹ + l1) * (M + 2⁻¹ - l1)⁻¹ * DY0 := by
    calc
      Γ1 DY0 = Γ1 hMp1 * DY := by simp only [DY0, map_mul, hΓDY.1]
      _ = Γ1 hMp1 * hMp1⁻¹ * DY0 := by
          simp only [DY0, mul_assoc, inv_mul_cancel_left₀ hhMp1_ne]
      _ = (M + 2⁻¹ + l1) * (M + 2⁻¹ - l1)⁻¹ * DY0 := by rw [hΓ1_hMp1]
  have hΓ2X0 : Γ2 X0 = (M - 2⁻¹ - l2) * (M - 2⁻¹ + l2)⁻¹ * X0 := by
    calc
      Γ2 X0 = (Γ2 hM)⁻¹ * X := by simp only [X0, map_mul, map_inv₀, hΓX.2.1]
      _ = (Γ2 hM)⁻¹ * hM * X0 := by
          simp only [X0, mul_assoc, mul_inv_cancel_left₀ hhM_ne]
      _ = (M - 2⁻¹ - l2) * (M - 2⁻¹ + l2)⁻¹ * X0 := by rw [hΓ2_hM]
  have hΓ2Y0 : Γ2 Y0 = (M - 2⁻¹ - l2) * (M - 2⁻¹ + l2)⁻¹ * Y0 := by
    calc
      Γ2 Y0 = (Γ2 hM)⁻¹ * Y := by simp only [Y0, map_mul, map_inv₀, hΓY.2.1]
      _ = (Γ2 hM)⁻¹ * hM * Y0 := by
          simp only [Y0, mul_assoc, mul_inv_cancel_left₀ hhM_ne]
      _ = (M - 2⁻¹ - l2) * (M - 2⁻¹ + l2)⁻¹ * Y0 := by rw [hΓ2_hM]
  have hΓ2DX0 : Γ2 DX0 = (M + 2⁻¹ + l2) * (M + 2⁻¹ - l2)⁻¹ * DX0 := by
    calc
      Γ2 DX0 = Γ2 hMp1 * DX := by simp only [DX0, map_mul, hΓDX.2.1]
      _ = Γ2 hMp1 * hMp1⁻¹ * DX0 := by
          simp only [DX0, mul_assoc, inv_mul_cancel_left₀ hhMp1_ne]
      _ = (M + 2⁻¹ + l2) * (M + 2⁻¹ - l2)⁻¹ * DX0 := by rw [hΓ2_hMp1]
  have hΓ2DY0 : Γ2 DY0 = (M + 2⁻¹ + l2) * (M + 2⁻¹ - l2)⁻¹ * DY0 := by
    calc
      Γ2 DY0 = Γ2 hMp1 * DY := by simp only [DY0, map_mul, hΓDY.2.1]
      _ = Γ2 hMp1 * hMp1⁻¹ * DY0 := by
          simp only [DY0, mul_assoc, inv_mul_cancel_left₀ hhMp1_ne]
      _ = (M + 2⁻¹ + l2) * (M + 2⁻¹ - l2)⁻¹ * DY0 := by rw [hΓ2_hMp1]
  have hΓ3X0 : Γ3 X0 = X0 := by simp only [X0, map_mul, map_inv₀, hΓ3_hM, hΓX.2.2]
  have hΓ3Y0 : Γ3 Y0 = Y0 := by simp only [Y0, map_mul, map_inv₀, hΓ3_hM, hΓY.2.2]
  have hΓ3DX0 : Γ3 DX0 = DX0 := by simp only [DX0, map_mul, hΓ3_hMp1, hΓDX.2.2]
  have hΓ3DY0 : Γ3 DY0 = DY0 := by simp only [DY0, map_mul, hΓ3_hMp1, hΓDY.2.2]
  have hΓ3q1 : Γ3 q1 = q1 := by simp only [q1, map_sub, hΓ3X0, hΓ3DY0]
  have hΓ3p1 : Γ3 p1 = p1 := by simp only [p1, map_mul, map_inv₀, map_ofNat, map_add, hΓ3DX0, hΓ3Y0]
  have hΓ3q2 : Γ3 q2 = q2 := by simp only [q2, map_add, hΓ3X0, hΓ3DY0]
  have hΓ3p2 : Γ3 p2 = p2 := by simp only [p2, map_mul, map_inv₀, map_ofNat, map_sub, hΓ3DX0, hΓ3Y0]
  -- Assemble all conclusions
  refine ⟨τ, q1, p1, q2, p2, hτL, hτX, hτY, hτDX, hτDY, hτ2,
    hq12, hp12, hp1q1, hp2q2, hp1q2, hp2q1, hτq1, hτp1, hτq2, hτp2, ?_, ?_⟩
  · dsimp only
    rw [hM_rec, hX0_rec, hDY0_rec, hDX0_rec, hY0_rec]
    exact ⟨hΓ1X0, hΓ1Y0, hΓ1DX0, hΓ1DY0, hΓ2X0, hΓ2Y0, hΓ2DX0, hΓ2DY0, hΓ3q1, hΓ3p1, hΓ3q2, hΓ3p2⟩
  · intro S hSinv hSF hq1S hp1S hq2S hp2S w
    have h2S : (2 : W) ∈ S := (map_ofNat A 2) ▸ hSF 2
    have h2invS : (2 : W)⁻¹ ∈ S := hSinv 2 h2S
    have hX0S : X0 ∈ S := by rw [← hX0_rec]; exact S.mul_mem h2invS (S.add_mem hq1S hq2S)
    have hDY0S : DY0 ∈ S := by rw [← hDY0_rec]; exact S.mul_mem h2invS (S.sub_mem hq2S hq1S)
    have hDX0S : DX0 ∈ S := by rw [← hDX0_rec]; exact S.add_mem hp1S hp2S
    have hY0S : Y0 ∈ S := by rw [← hY0_rec]; exact S.sub_mem hp1S hp2S
    have hMS : M ∈ S := by
      rw [← hM_rec]; exact S.add_mem (S.mul_mem hq1S hp2S) (S.mul_mem hq2S hp1S)
    have hl1S : l1 ∈ S := hSF l1F
    have hl2S : l2 ∈ S := hSF l2F
    have hhMS : hM ∈ S := by
      exact S.mul_mem (S.mul_mem (S.sub_mem (S.sub_mem hMS h2invS) hl1S)
        (S.sub_mem (S.sub_mem hMS h2invS) hl2S)) (hSinv _ (S.mul_mem h2S hMS))
    have hhMp1S : hMp1 ∈ S := by
      exact S.mul_mem (S.mul_mem (S.sub_mem (S.add_mem hMS h2invS) hl1S)
        (S.sub_mem (S.add_mem hMS h2invS) hl2S)) (hSinv _ (S.mul_mem h2S (S.add_mem hMS S.one_mem)))
    have hXS : X ∈ S := by
      have : X = hM * X0 := by simp only [X0, mul_inv_cancel_left₀ hhM_ne]
      rw [this]; exact S.mul_mem hhMS hX0S
    have hYS : Y ∈ S := by
      have : Y = hM * Y0 := by simp only [Y0, mul_inv_cancel_left₀ hhM_ne]
      rw [this]; exact S.mul_mem hhMS hY0S
    have hDXS : DX ∈ S := by
      have : DX = hMp1⁻¹ * DX0 := by simp only [DX0, inv_mul_cancel_left₀ hhMp1_ne]
      rw [this]; exact S.mul_mem (hSinv _ hhMp1S) hDX0S
    have hDYS : DY ∈ S := by
      have : DY = hMp1⁻¹ * DY0 := by simp only [DY0, inv_mul_cancel_left₀ hhMp1_ne]
      rw [this]; exact S.mul_mem (hSinv _ hhMp1S) hDY0S
    exact weyl_frac_mem_subring g2 hg2 S hSinv hSF
      (fun i => by fin_cases i; exact hXS; exact hYS)
      (fun i => by fin_cases i; exact hDXS; exact hDYS) w



