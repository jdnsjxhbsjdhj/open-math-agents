import OMAReductions.R_mo_365710_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H3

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

private lemma exists_ringHom_extend_of_inj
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
    let a := num x
    let b := den x
    let c := num y
    let d := den y
    have hb : b ≠ 0 := hden x
    have hd : d ≠ 0 := hden y
    rcases right_ore_of_isFractionEmbedding hh1 d b hb with ⟨u, v, hv, hdv⟩
    have hdv_ne : d * v ≠ 0 := by
      intro h0
      have hd1 := map_ne_zero_of_inj hh1.1 hd
      have hv1 := map_ne_zero_of_inj hh1.1 hv
      have : h1 d * h1 v = 0 := by simpa only [map_mul, map_zero] using congrArg h1 h0
      exact mul_ne_zero hd1 hv1 this
    have hx : x = h1 a * (h1 b)⁻¹ := hrep x
    have hy : y = h1 c * (h1 d)⁻¹ := hrep y
    have hdv1 : h1 d * h1 v = h1 b * h1 u := by simpa only [map_mul] using congrArg h1 hdv
    have hdv2 : h2 d * h2 v = h2 b * h2 u := by simpa only [map_mul] using congrArg h2 hdv
    have hd1 := map_ne_zero_of_inj hh1.1 hd
    have hv1 := map_ne_zero_of_inj hh1.1 hv
    have hd2 := map_ne_zero_of_inj hh2 hd
    have hv2 := map_ne_zero_of_inj hh2 hv
    have hsum1 : x + y = h1 (a * u + c * v) * (h1 (d * v))⁻¹ := by
      rw [hx, hy, map_add, map_mul, map_mul, map_mul, add_mul]
      have t1 : h1 a * h1 u * (h1 d * h1 v)⁻¹ = h1 a * (h1 b)⁻¹ := by
        rw [hdv1, mul_inv_rev, ← mul_assoc, mul_assoc (h1 a) (h1 u) (h1 u)⁻¹]
        have hu1 : h1 u ≠ 0 := by
          intro hu0
          rw [hu0, mul_zero] at hdv1
          exact mul_ne_zero hd1 hv1 hdv1
        rw [mul_inv_cancel₀ hu1, mul_one]
      have t2 : h1 c * h1 v * (h1 d * h1 v)⁻¹ = h1 c * (h1 d)⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_assoc (h1 c) (h1 v) (h1 v)⁻¹,
            mul_inv_cancel₀ hv1, mul_one]
      rw [t1, t2]
    rw [hφ_eq (x + y) (a * u + c * v) (d * v) hdv_ne hsum1]
    rw [map_add, map_mul, map_mul, map_mul, add_mul]
    have t1 : h2 a * h2 u * (h2 d * h2 v)⁻¹ = h2 a * (h2 b)⁻¹ := by
      rw [hdv2, mul_inv_rev, ← mul_assoc, mul_assoc (h2 a) (h2 u) (h2 u)⁻¹]
      have hu2 : h2 u ≠ 0 := by
        intro hu0
        rw [hu0, mul_zero] at hdv2
        exact mul_ne_zero hd2 hv2 hdv2
      rw [mul_inv_cancel₀ hu2, mul_one]
    have t2 : h2 c * h2 v * (h2 d * h2 v)⁻¹ = h2 c * (h2 d)⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc, mul_assoc (h2 c) (h2 v) (h2 v)⁻¹,
          mul_inv_cancel₀ hv2, mul_one]
    rw [t1, t2]
  have hφ_mul : ∀ x y, φ (x * y) = φ x * φ y := by
    intro x y
    let a := num x
    let b := den x
    let c := num y
    let d := den y
    have hb : b ≠ 0 := hden x
    have hd : d ≠ 0 := hden y
    rcases right_ore_of_isFractionEmbedding hh1 c b hb with ⟨u, v, hv, hcv⟩
    have hdv_ne : d * v ≠ 0 := by
      intro h0
      have hd1 := map_ne_zero_of_inj hh1.1 hd
      have hv1 := map_ne_zero_of_inj hh1.1 hv
      have : h1 d * h1 v = 0 := by simpa only [map_mul, map_zero] using congrArg h1 h0
      exact mul_ne_zero hd1 hv1 this
    have hb1 := map_ne_zero_of_inj hh1.1 hb
    have hv1 := map_ne_zero_of_inj hh1.1 hv
    have hb2 := map_ne_zero_of_inj hh2 hb
    have hv2 := map_ne_zero_of_inj hh2 hv
    have hcv1 : h1 c * h1 v = h1 b * h1 u := by simpa only [map_mul] using congrArg h1 hcv
    have hcv2 : h2 c * h2 v = h2 b * h2 u := by simpa only [map_mul] using congrArg h2 hcv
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

/-! ### Part 1: Weyl differentiation & PBW spanning / injectivity -/

private def ad {R : Type} [Ring R] (a : R) : R → R := fun x => a * x - x * a

private lemma ad_add {R : Type} [Ring R] (a x y : R) :
    ad a (x + y) = ad a x + ad a y := by
  simp only [ad]; noncomm_ring

private lemma ad_zero {R : Type} [Ring R] (a : R) : ad a 0 = 0 := by
  simp only [ad, mul_zero, zero_mul, sub_self]

private lemma ad_mul {R : Type} [Ring R] (a x y : R) :
    ad a (x * y) = ad a x * y + x * ad a y := by
  simp only [ad]; noncomm_ring

private lemma ad_nsmul {R : Type} [Ring R] (a x : R) (n : ℕ) :
    ad a (n • x) = n • ad a x := by
  induction n with
  | zero => simp [ad_zero]
  | succ k ih => rw [succ_nsmul, ad_add, ih, succ_nsmul]

private lemma ad_of_comm {R : Type} [Ring R] {a x : R} (h : a * x = x * a) :
    ad a x = 0 := sub_eq_zero.mpr h

private lemma ad_pow_one {R : Type} [Ring R] {a x : R} (h : a * x = x * a + 1) (n : ℕ) :
    ad a (x ^ n) = n • x ^ (n - 1) := by
  induction n with
  | zero => simp [ad]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one, one_smul, Nat.sub_self, pow_zero, ad]
      rw [h]; abel
    | succ m =>
      rw [pow_succ, ad_mul, ih]
      have h1 : ad a x = 1 := by simp only [ad, h]; abel
      rw [h1, mul_one, Nat.succ_sub_one, Nat.succ_sub_one]
      rw [smul_mul_assoc, ← pow_succ, ← succ_nsmul]

private lemma mul_pow_of_comm_one {R : Type} [Ring R] {a x : R} (h : a * x = x * a + 1) (n : ℕ) :
    a * x ^ n = x ^ n * a + n • x ^ (n - 1) := by
  have h1 := ad_pow_one h n
  simp only [ad] at h1
  exact eq_add_of_sub_eq' h1

private lemma ad_iter_add {R : Type} [Ring R] (a : R) (k : ℕ) (x y : R) :
    (ad a)^[k] (x + y) = (ad a)^[k] x + (ad a)^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, ad_add, ih]

private lemma ad_iter_zero {R : Type} [Ring R] (a : R) (k : ℕ) :
    (ad a)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, ad_zero, ih]

private lemma ad_iter_sum {R ι : Type} [Ring R] (a : R) (k : ℕ) (s : Finset ι) (f : ι → R) :
    (ad a)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (ad a)^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad_iter_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, ad_iter_add, ih, Finset.sum_insert hi]

private lemma ad_iter_nsmul {R : Type} [Ring R] (a : R) (k n : ℕ) (x : R) :
    (ad a)^[k] (n • x) = n • (ad a)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, ad_nsmul, ih]

private lemma ad_iter_mul_right_of_comm {R : Type} [Ring R] {a y : R}
    (h : a * y = y * a) (k : ℕ) (x : R) :
    (ad a)^[k] (x * y) = ((ad a)^[k] x) * y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ad_mul, ad_of_comm h, mul_zero, add_zero, ih]

private lemma ad_iter_mul_left_of_comm {R : Type} [Ring R] {a x : R}
    (h : a * x = x * a) (k : ℕ) (y : R) :
    (ad a)^[k] (x * y) = x * (ad a)^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ad_mul, ad_of_comm h, zero_mul, zero_add, ih]

private lemma descFactorial_succ_left (m k : ℕ) :
    (m + 1) * Nat.descFactorial m k = Nat.descFactorial (m + 1) (k + 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, mul_left_comm, ih, Nat.succ_sub_succ_eq_sub]

private lemma ad_iter_pow_one {R : Type} [Ring R] {a x : R} (h : a * x = x * a + 1) :
    ∀ k n : ℕ, (ad a)^[k] (x ^ n) = (Nat.descFactorial n k) • x ^ (n - k) := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply, ad_pow_one h n, ad_iter_nsmul, ih (n - 1)]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, smul_smul, Nat.succ_sub_succ_eq_sub, descFactorial_succ_left]

private lemma map_ad_iter {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a x : R) (k : ℕ) :
    f ((ad a)^[k] x) = (ad (f a))^[k] (f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, ad, ad, map_sub, map_mul, map_mul]

private abbrev Exp4 := ℕ × ℕ × ℕ × ℕ

private def mon4 {R : Type} [Ring R] (x0 x1 d0 d1 : R) (e : Exp4) : R :=
  x0 ^ e.1 * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2

private def deg4 (e : Exp4) : ℕ := e.1 + e.2.1 + e.2.2.1 + e.2.2.2

private def diff4 {R : Type} [Ring R] (x0 x1 d0 d1 : R) (e : Exp4) (z : R) : R :=
  (ad d0)^[e.1] ((ad d1)^[e.2.1] ((ad (-x0))^[e.2.2.1] ((ad (-x1))^[e.2.2.2] z)))

private lemma diff4_sum {R ι : Type} [Ring R] (x0 x1 d0 d1 : R) (e : Exp4)
    (s : Finset ι) (f : ι → R) :
    diff4 x0 x1 d0 d1 e (∑ i ∈ s, f i) = ∑ i ∈ s, diff4 x0 x1 d0 d1 e (f i) := by
  simp only [diff4, ad_iter_sum]

private lemma map_diff4 {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (x0 x1 d0 d1 : R) (e : Exp4) (z : R) :
    f (diff4 x0 x1 d0 d1 e z) = diff4 (f x0) (f x1) (f d0) (f d1) e (f z) := by
  simp only [diff4, map_ad_iter, map_neg]

private lemma diff4_mon4_mul {R : Type} [Ring R] {x0 x1 d0 d1 c : R}
    (hx01 : x0 * x1 = x1 * x0)
    (hd01 : d0 * d1 = d1 * d0)
    (hd0x0 : d0 * x0 = x0 * d0 + 1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hd0x1 : d0 * x1 = x1 * d0)
    (hd1x0 : d1 * x0 = x0 * d1)
    (hcx0 : x0 * c = c * x0)
    (hcx1 : x1 * c = c * x1)
    (hcd0 : d0 * c = c * d0)
    (hcd1 : d1 * c = c * d1)
    (e f : Exp4) :
    diff4 x0 x1 d0 d1 e (mon4 x0 x1 d0 d1 f * c) =
      (Nat.descFactorial f.1 e.1 * Nat.descFactorial f.2.1 e.2.1 *
        Nat.descFactorial f.2.2.1 e.2.2.1 * Nat.descFactorial f.2.2.2 e.2.2.2) •
        (mon4 x0 x1 d0 d1 (f.1 - e.1, f.2.1 - e.2.1, f.2.2.1 - e.2.2.1, f.2.2.2 - e.2.2.2) * c) := by
  have hnegx1_x0 : (-x1) * x0 = x0 * (-x1) := by rw [neg_mul, mul_neg, hx01]
  have hnegx1_x1 : (-x1) * x1 = x1 * (-x1) := by rw [neg_mul, mul_neg]
  have hnegx1_d0 : (-x1) * d0 = d0 * (-x1) := by rw [neg_mul, mul_neg, hd0x1]
  have hnegx1_c : (-x1) * c = c * (-x1) := by rw [neg_mul, mul_neg, hcx1]
  have hnegx0_x0 : (-x0) * x0 = x0 * (-x0) := by rw [neg_mul, mul_neg]
  have hnegx0_x1 : (-x0) * x1 = x1 * (-x0) := by rw [neg_mul, mul_neg, hx01]
  have hnegx0_d1 : (-x0) * d1 = d1 * (-x0) := by rw [neg_mul, mul_neg, hd1x0]
  have hnegx0_c : (-x0) * c = c * (-x0) := by rw [neg_mul, mul_neg, hcx0]
  have hcomm_pow : ∀ {a b : R}, a * b = b * a → ∀ n : ℕ, a * b ^ n = b ^ n * a := fun h n =>
    Commute.pow_right h n
  have hd1_negx1 : (-x1) * d1 = d1 * (-x1) + 1 := by
    rw [neg_mul, mul_neg, hd1x1]; abel
  have hd0_negx0 : (-x0) * d0 = d0 * (-x0) + 1 := by
    rw [neg_mul, mul_neg, hd0x0]; abel
  have s1 : (ad (-x1))^[e.2.2.2] (mon4 x0 x1 d0 d1 f * c) =
      (Nat.descFactorial f.2.2.2 e.2.2.2) •
        (x0 ^ f.1 * x1 ^ f.2.1 * d0 ^ f.2.2.1 * d1 ^ (f.2.2.2 - e.2.2.2) * c) := by
    simp only [mon4]
    rw [ad_iter_mul_right_of_comm hnegx1_c]
    have hL : (-x1) * (x0 ^ f.1 * x1 ^ f.2.1 * d0 ^ f.2.2.1) =
        (x0 ^ f.1 * x1 ^ f.2.1 * d0 ^ f.2.2.1) * (-x1) :=
      Commute.mul_right (Commute.mul_right (hcomm_pow hnegx1_x0 _) (hcomm_pow hnegx1_x1 _))
        (hcomm_pow hnegx1_d0 _)
    rw [ad_iter_mul_left_of_comm hL, ad_iter_pow_one hd1_negx1,
        mul_smul_comm, smul_mul_assoc]
  have s2 : (ad (-x0))^[e.2.2.1] (x0 ^ f.1 * x1 ^ f.2.1 * d0 ^ f.2.2.1 *
        d1 ^ (f.2.2.2 - e.2.2.2) * c) =
      (Nat.descFactorial f.2.2.1 e.2.2.1) •
        (x0 ^ f.1 * x1 ^ f.2.1 * d0 ^ (f.2.2.1 - e.2.2.1) * d1 ^ (f.2.2.2 - e.2.2.2) * c) := by
    rw [ad_iter_mul_right_of_comm hnegx0_c,
        ad_iter_mul_right_of_comm (hcomm_pow hnegx0_d1 _)]
    have hL : (-x0) * (x0 ^ f.1 * x1 ^ f.2.1) = (x0 ^ f.1 * x1 ^ f.2.1) * (-x0) :=
      Commute.mul_right (hcomm_pow hnegx0_x0 _) (hcomm_pow hnegx0_x1 _)
    rw [ad_iter_mul_left_of_comm hL, ad_iter_pow_one hd0_negx0,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have s3 : (ad d1)^[e.2.1] (x0 ^ f.1 * x1 ^ f.2.1 * d0 ^ (f.2.2.1 - e.2.2.1) *
        d1 ^ (f.2.2.2 - e.2.2.2) * c) =
      (Nat.descFactorial f.2.1 e.2.1) •
        (x0 ^ f.1 * x1 ^ (f.2.1 - e.2.1) * d0 ^ (f.2.2.1 - e.2.2.1) *
          d1 ^ (f.2.2.2 - e.2.2.2) * c) := by
    rw [ad_iter_mul_right_of_comm hcd1,
        ad_iter_mul_right_of_comm (hcomm_pow rfl _),
        ad_iter_mul_right_of_comm (hcomm_pow hd01.symm _),
        ad_iter_mul_left_of_comm (hcomm_pow hd1x0 _),
        ad_iter_pow_one hd1x1,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have s4 : (ad d0)^[e.1] (x0 ^ f.1 * x1 ^ (f.2.1 - e.2.1) * d0 ^ (f.2.2.1 - e.2.2.1) *
        d1 ^ (f.2.2.2 - e.2.2.2) * c) =
      (Nat.descFactorial f.1 e.1) •
        (x0 ^ (f.1 - e.1) * x1 ^ (f.2.1 - e.2.1) * d0 ^ (f.2.2.1 - e.2.2.1) *
          d1 ^ (f.2.2.2 - e.2.2.2) * c) := by
    rw [ad_iter_mul_right_of_comm hcd0,
        ad_iter_mul_right_of_comm (hcomm_pow hd01 _),
        ad_iter_mul_right_of_comm (hcomm_pow rfl _),
        ad_iter_mul_right_of_comm (hcomm_pow hd0x1 _),
        ad_iter_pow_one hd0x0,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  simp only [diff4]
  rw [s1, ad_iter_nsmul, ad_iter_nsmul, ad_iter_nsmul, s2, ad_iter_nsmul, ad_iter_nsmul,
      s3, ad_iter_nsmul, s4]
  simp only [mon4, smul_smul]
  congr 1
  ring

private lemma pbw_sum_zero_of_map_zero {A S : Type} [Ring A] [DivisionRing S] [CharZero S]
    (Φ : A →+* S) (x0 x1 d0 d1 : A)
    (hx01 : x0 * x1 = x1 * x0)
    (hd01 : d0 * d1 = d1 * d0)
    (hd0x0 : d0 * x0 = x0 * d0 + 1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hd0x1 : d0 * x1 = x1 * d0)
    (hd1x0 : d1 * x0 = x0 * d1)
    (s : Finset Exp4) (c : Exp4 → A)
    (hc_comm : ∀ e, x0 * c e = c e * x0 ∧ x1 * c e = c e * x1 ∧
        d0 * c e = c e * d0 ∧ d1 * c e = c e * d1)
    (hc_inj : ∀ e, Φ (c e) = 0 → c e = 0)
    (hΦ : Φ (∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e) = 0) :
    ∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ (t : Finset Exp4), t.card = n →
      (∀ e ∈ t, c e ≠ 0) →
      Φ (∑ e ∈ t, mon4 x0 x1 d0 d1 e * c e) = 0 →
      ∑ e ∈ t, mon4 x0 x1 d0 d1 e * c e = 0 by
    let t := s.filter (fun e => c e ≠ 0)
    have hst : ∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e = ∑ e ∈ t, mon4 x0 x1 d0 d1 e * c e := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ s)
      intro e he hnt
      simp only [t, Finset.mem_filter, not_and, not_not] at hnt
      rw [hnt he, mul_zero]
    rw [hst] at hΦ ⊢
    exact this t.card t rfl (fun e he => (Finset.mem_filter.mp he).2) hΦ
  intro n
  induction n with
  | zero =>
    intro t hcard _ _
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
  | succ m _ =>
    intro t hcard hne hsum0
    have hne_t : t.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_max_image t deg4 hne_t with ⟨e₀, he₀, hmax⟩
    have hdiff_zero : Φ (diff4 x0 x1 d0 d1 e₀ (∑ e ∈ t, mon4 x0 x1 d0 d1 e * c e)) = 0 := by
      rw [map_diff4, hsum0]
      simp only [diff4, ad_iter_zero]
    rw [diff4_sum] at hdiff_zero
    have hterm : ∀ e ∈ t, e ≠ e₀ →
        diff4 x0 x1 d0 d1 e₀ (mon4 x0 x1 d0 d1 e * c e) = 0 := by
      intro e he hne_e
      rcases hc_comm e with ⟨h1, h2, h3, h4⟩
      rw [diff4_mon4_mul hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 h1 h2 h3 h4 e₀ e]
      have hle : deg4 e ≤ deg4 e₀ := hmax e he
      have hlt : e.1 < e₀.1 ∨ e.2.1 < e₀.2.1 ∨ e.2.2.1 < e₀.2.2.1 ∨ e.2.2.2 < e₀.2.2.2 := by
        by_contra hall
        push_neg at hall
        rcases hall with ⟨a1, a2, a3, a4⟩
        simp only [deg4] at hle
        have : e = e₀ := by
          rcases e with ⟨p1, p2, p3, p4⟩
          rcases e₀ with ⟨q1, q2, q3, q4⟩
          simp only at a1 a2 a3 a4 hle
          have : p1 = q1 := by omega
          have : p2 = q2 := by omega
          have : p3 = q3 := by omega
          have : p4 = q4 := by omega
          simp [*]
        exact hne_e this
      rcases hlt with h | h | h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    rw [Finset.sum_eq_single e₀ (fun e he hne' => hterm e he hne') (fun h => absurd he₀ h)] at hdiff_zero
    rcases hc_comm e₀ with ⟨h1, h2, h3, h4⟩
    rw [diff4_mon4_mul hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 h1 h2 h3 h4 e₀ e₀] at hdiff_zero
    simp only [Nat.descFactorial_self, Nat.sub_self, mon4, pow_zero, one_mul] at hdiff_zero
    rw [map_nsmul] at hdiff_zero
    set N : ℕ := Nat.factorial e₀.1 * Nat.factorial e₀.2.1 *
      Nat.factorial e₀.2.2.1 * Nat.factorial e₀.2.2.2
    have hN : N ≠ 0 := by positivity
    have hN_cast : (N : S) * Φ (c e₀) = 0 := by
      simpa only [nsmul_eq_mul] using hdiff_zero
    have hΦc : Φ (c e₀) = 0 :=
      (mul_eq_zero.mp hN_cast).resolve_left (Nat.cast_ne_zero.mpr hN)
    exact absurd (hc_inj e₀ hΦc) (hne e₀ he₀)

/-- PBW normal-form closure: elements of the form `∑ e ∈ s, mon4 e * c e` with `c e ∈ R`
form a subring containing `x0, x1, d0, d1` and `R`. -/
private def IsPBW {A : Type} [Ring A] (x0 x1 d0 d1 : A) (P : A → Prop) (a : A) : Prop :=
  ∃ (s : Finset Exp4) (c : Exp4 → A), (∀ e, P (c e)) ∧ a = ∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e

private lemma isPBW_zero {A : Type} [Ring A] (x0 x1 d0 d1 : A) {P : A → Prop} (hP0 : P 0) :
    IsPBW x0 x1 d0 d1 P 0 :=
  ⟨∅, fun _ => 0, fun _ => hP0, by simp⟩

private lemma isPBW_of_P {A : Type} [Ring A] (x0 x1 d0 d1 : A) {P : A → Prop} (hP0 : P 0)
    {r : A} (hr : P r) : IsPBW x0 x1 d0 d1 P r := by
  classical
  refine ⟨{(0, 0, 0, 0)}, fun e => if e = (0, 0, 0, 0) then r else 0, ?_, ?_⟩
  · intro e; dsimp only; split_ifs <;> assumption
  · simp [mon4]

private lemma isPBW_mon {A : Type} [Ring A] (x0 x1 d0 d1 : A) {P : A → Prop}
    (hP0 : P 0) {r : A} (hr : P r) (e₀ : Exp4) :
    IsPBW x0 x1 d0 d1 P (mon4 x0 x1 d0 d1 e₀ * r) := by
  classical
  refine ⟨{e₀}, fun e => if e = e₀ then r else 0, ?_, ?_⟩
  · intro e; dsimp only; split_ifs <;> assumption
  · simp

private lemma isPBW_add {A : Type} [Ring A] (x0 x1 d0 d1 : A) {P : A → Prop}
    (hP0 : P 0) (hPadd : ∀ a b, P a → P b → P (a + b))
    {a b : A} (ha : IsPBW x0 x1 d0 d1 P a) (hb : IsPBW x0 x1 d0 d1 P b) :
    IsPBW x0 x1 d0 d1 P (a + b) := by
  classical
  rcases ha with ⟨s1, c1, hc1, rfl⟩
  rcases hb with ⟨s2, c2, hc2, rfl⟩
  refine ⟨s1 ∪ s2, fun e => (if e ∈ s1 then c1 e else 0) + (if e ∈ s2 then c2 e else 0), ?_, ?_⟩
  · intro e
    apply hPadd <;> (split_ifs <;> first | exact hP0 | exact hc1 e | exact hc2 e)
  · simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left]
      · apply Finset.sum_congr rfl; intro e he; simp [he]
      · intro e _ he; simp [he]
    · rw [← Finset.sum_subset Finset.subset_union_right]
      · apply Finset.sum_congr rfl; intro e he; simp [he]
      · intro e _ he; simp [he]

private lemma isPBW_sum {A ι : Type} [Ring A] (x0 x1 d0 d1 : A) {P : A → Prop}
    (hP0 : P 0) (hPadd : ∀ a b, P a → P b → P (a + b))
    (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, IsPBW x0 x1 d0 d1 P (f i)) :
    IsPBW x0 x1 d0 d1 P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPBW_zero x0 x1 d0 d1 hP0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isPBW_add x0 x1 d0 d1 hP0 hPadd (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma isPBW_mul_gen_left {A : Type} [Ring A] {x0 x1 d0 d1 : A} {P : A → Prop}
    (hP0 : P 0) (hPadd : ∀ a b, P a → P b → P (a + b))
    (hPmul : ∀ a b, P a → P b → P (a * b))
    (hPnsmul : ∀ (n : ℕ) a, P a → P (n • a))
    (hx01 : x0 * x1 = x1 * x0)
    (hd01 : d0 * d1 = d1 * d0)
    (hd0x0 : d0 * x0 = x0 * d0 + 1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hd0x1 : d0 * x1 = x1 * d0)
    (hd1x0 : d1 * x0 = x0 * d1)
    (hPcomm : ∀ r, P r → x0 * r = r * x0 ∧ x1 * r = r * x1 ∧ d0 * r = r * d0 ∧ d1 * r = r * d1) :
    (∀ r, P r → ∀ a, IsPBW x0 x1 d0 d1 P a → IsPBW x0 x1 d0 d1 P (r * a)) ∧
    (∀ a, IsPBW x0 x1 d0 d1 P a → IsPBW x0 x1 d0 d1 P (x0 * a)) ∧
    (∀ a, IsPBW x0 x1 d0 d1 P a → IsPBW x0 x1 d0 d1 P (x1 * a)) ∧
    (∀ a, IsPBW x0 x1 d0 d1 P a → IsPBW x0 x1 d0 d1 P (d0 * a)) ∧
    (∀ a, IsPBW x0 x1 d0 d1 P a → IsPBW x0 x1 d0 d1 P (d1 * a)) := by
  have hcpow : ∀ {a b : A}, a * b = b * a → ∀ n : ℕ, a * b ^ n = b ^ n * a := fun h n =>
    Commute.pow_right h n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr a ha
    rcases ha with ⟨s, c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply isPBW_sum x0 x1 d0 d1 hP0 hPadd
    intro e _
    rcases hPcomm r hr with ⟨h1, h2, h3, h4⟩
    have hm : r * mon4 x0 x1 d0 d1 e = mon4 x0 x1 d0 d1 e * r := by
      simp only [mon4]
      exact Commute.mul_right (Commute.mul_right (Commute.mul_right
        (hcpow h1.symm _) (hcpow h2.symm _)) (hcpow h3.symm _)) (hcpow h4.symm _)
    rw [← mul_assoc, hm, mul_assoc]
    exact isPBW_mon x0 x1 d0 d1 hP0 (hPmul r (c e) hr (hc e)) e
  · intro a ha
    rcases ha with ⟨s, c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply isPBW_sum x0 x1 d0 d1 hP0 hPadd
    intro e _
    have hm : x0 * (mon4 x0 x1 d0 d1 e * c e) =
        mon4 x0 x1 d0 d1 (e.1 + 1, e.2.1, e.2.2.1, e.2.2.2) * c e := by
      simp only [mon4, pow_succ', mul_assoc]
    rw [hm]
    exact isPBW_mon x0 x1 d0 d1 hP0 (hc e) _
  · intro a ha
    rcases ha with ⟨s, c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply isPBW_sum x0 x1 d0 d1 hP0 hPadd
    intro e _
    have hm : x1 * (mon4 x0 x1 d0 d1 e * c e) =
        mon4 x0 x1 d0 d1 (e.1, e.2.1 + 1, e.2.2.1, e.2.2.2) * c e := by
      simp only [mon4, pow_succ']
      calc
        x1 * (x0 ^ e.1 * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e)
            = (x1 * x0 ^ e.1) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              simp only [mul_assoc]
        _ = (x0 ^ e.1 * x1) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              rw [hcpow hx01.symm]
        _ = x0 ^ e.1 * (x1 * x1 ^ e.2.1) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              simp only [mul_assoc]
    rw [hm]
    exact isPBW_mon x0 x1 d0 d1 hP0 (hc e) _
  · intro a ha
    rcases ha with ⟨s, c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply isPBW_sum x0 x1 d0 d1 hP0 hPadd
    intro e _
    have hstep : d0 * (mon4 x0 x1 d0 d1 e * c e) =
        mon4 x0 x1 d0 d1 (e.1, e.2.1, e.2.2.1 + 1, e.2.2.2) * c e +
        mon4 x0 x1 d0 d1 (e.1 - 1, e.2.1, e.2.2.1, e.2.2.2) * (e.1 • c e) := by
      simp only [mon4, pow_succ']
      calc
        d0 * (x0 ^ e.1 * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e)
            = (d0 * x0 ^ e.1) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              simp only [mul_assoc]
        _ = (x0 ^ e.1 * d0 + e.1 • x0 ^ (e.1 - 1)) * x1 ^ e.2.1 *
              d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              rw [mul_pow_of_comm_one hd0x0]
        _ = x0 ^ e.1 * (d0 * x1 ^ e.2.1) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e +
            (e.1 • x0 ^ (e.1 - 1)) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              simp only [add_mul, mul_assoc]
        _ = x0 ^ e.1 * (x1 ^ e.2.1 * d0) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e +
            x0 ^ (e.1 - 1) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * (e.1 • c e) := by
              rw [hcpow hd0x1]
              simp only [smul_mul_assoc, mul_smul_comm]
        _ = x0 ^ e.1 * x1 ^ e.2.1 * (d0 * d0 ^ e.2.2.1) * d1 ^ e.2.2.2 * c e +
            x0 ^ (e.1 - 1) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * (e.1 • c e) := by
              simp only [mul_assoc]
    rw [hstep]
    exact isPBW_add x0 x1 d0 d1 hP0 hPadd
      (isPBW_mon x0 x1 d0 d1 hP0 (hc e) _)
      (isPBW_mon x0 x1 d0 d1 hP0 (hPnsmul e.1 (c e) (hc e)) _)
  · intro a ha
    rcases ha with ⟨s, c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply isPBW_sum x0 x1 d0 d1 hP0 hPadd
    intro e _
    have hstep : d1 * (mon4 x0 x1 d0 d1 e * c e) =
        mon4 x0 x1 d0 d1 (e.1, e.2.1, e.2.2.1, e.2.2.2 + 1) * c e +
        mon4 x0 x1 d0 d1 (e.1, e.2.1 - 1, e.2.2.1, e.2.2.2) * (e.2.1 • c e) := by
      simp only [mon4, pow_succ']
      calc
        d1 * (x0 ^ e.1 * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e)
            = (d1 * x0 ^ e.1) * x1 ^ e.2.1 * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              simp only [mul_assoc]
        _ = x0 ^ e.1 * (d1 * x1 ^ e.2.1) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              rw [hcpow hd1x0]; simp only [mul_assoc]
        _ = x0 ^ e.1 * (x1 ^ e.2.1 * d1 + e.2.1 • x1 ^ (e.2.1 - 1)) *
              d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              rw [mul_pow_of_comm_one hd1x1]
        _ = x0 ^ e.1 * x1 ^ e.2.1 * (d1 * d0 ^ e.2.2.1) * d1 ^ e.2.2.2 * c e +
            x0 ^ e.1 * (e.2.1 • x1 ^ (e.2.1 - 1)) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * c e := by
              simp only [mul_add, add_mul, mul_assoc]
        _ = x0 ^ e.1 * x1 ^ e.2.1 * (d0 ^ e.2.2.1 * d1) * d1 ^ e.2.2.2 * c e +
            x0 ^ e.1 * x1 ^ (e.2.1 - 1) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * (e.2.1 • c e) := by
              rw [hcpow hd01.symm]
              simp only [smul_mul_assoc, mul_smul_comm]
        _ = x0 ^ e.1 * x1 ^ e.2.1 * d0 ^ e.2.2.1 * (d1 * d1 ^ e.2.2.2) * c e +
            x0 ^ e.1 * x1 ^ (e.2.1 - 1) * d0 ^ e.2.2.1 * d1 ^ e.2.2.2 * (e.2.1 • c e) := by
              simp only [mul_assoc]
    rw [hstep]
    exact isPBW_add x0 x1 d0 d1 hP0 hPadd
      (isPBW_mon x0 x1 d0 d1 hP0 (hc e) _)
      (isPBW_mon x0 x1 d0 d1 hP0 (hPnsmul e.2.1 (c e) (hc e)) _)

private lemma isPBW_mul {A : Type} [Ring A] {x0 x1 d0 d1 : A} {P : A → Prop}
    (hP0 : P 0) (hPadd : ∀ a b, P a → P b → P (a + b))
    (hPmul : ∀ a b, P a → P b → P (a * b))
    (hPnsmul : ∀ (n : ℕ) a, P a → P (n • a))
    (hx01 : x0 * x1 = x1 * x0)
    (hd01 : d0 * d1 = d1 * d0)
    (hd0x0 : d0 * x0 = x0 * d0 + 1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hd0x1 : d0 * x1 = x1 * d0)
    (hd1x0 : d1 * x0 = x0 * d1)
    (hPcomm : ∀ r, P r → x0 * r = r * x0 ∧ x1 * r = r * x1 ∧ d0 * r = r * d0 ∧ d1 * r = r * d1)
    {a b : A} (ha : IsPBW x0 x1 d0 d1 P a) (hb : IsPBW x0 x1 d0 d1 P b) :
    IsPBW x0 x1 d0 d1 P (a * b) := by
  have hgen := isPBW_mul_gen_left hP0 hPadd hPmul hPnsmul
    hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 hPcomm
  rcases hgen with ⟨hr, hx0, hx1, hd0, hd1⟩
  have hpow : ∀ {g : A}, (∀ z, IsPBW x0 x1 d0 d1 P z → IsPBW x0 x1 d0 d1 P (g * z)) →
      ∀ n z, IsPBW x0 x1 d0 d1 P z → IsPBW x0 x1 d0 d1 P (g ^ n * z) := by
    intro g hg n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      rw [pow_succ', mul_assoc]
      exact hg _ (ih z hz)
  rcases ha with ⟨s, c, hc, rfl⟩
  rw [Finset.sum_mul]
  apply isPBW_sum x0 x1 d0 d1 hP0 hPadd
  intro e _
  simp only [mon4, mul_assoc]
  exact hpow hx0 e.1 _ (hpow hx1 e.2.1 _ (hpow hd0 e.2.2.1 _
    (hpow hd1 e.2.2.2 _ (hr (c e) (hc e) b hb))))

private lemma charZero_of_inj_field {F R : Type} [Field F] [CharZero F] [Ring R] [Nontrivial R]
    (h : F →+* R) : CharZero R := by
  have hinj := h.injective
  exact ⟨fun a b hab => by
    apply Nat.cast_injective (R := F)
    apply hinj
    simpa only [map_natCast] using hab⟩

/-! ### Part 2: Main proof of `H3` -/

private lemma ringCon_rel_eq {R : Type} [Ring R] {r : R → R → Prop} {a b : R} (h : r a b) :
    (ringConGen r).mk' a = (ringConGen r).mk' b :=
  Quotient.sound (RingConGen.Rel.of _ _ h)

private lemma mk_weyl_rels (F : Type) [Field F] :
    let q := (ringConGen (WeylRel F 2)).mk'
    let ι := FreeAlgebra.ι F (X := Fin 2 ⊕ Fin 2)
    let x0 : WeylAlgebra F 2 := q (ι (.inl 0))
    let x1 : WeylAlgebra F 2 := q (ι (.inl 1))
    let d0 : WeylAlgebra F 2 := q (ι (.inr 0))
    let d1 : WeylAlgebra F 2 := q (ι (.inr 1))
    x0 * x1 = x1 * x0 ∧ d0 * d1 = d1 * d0 ∧
    d0 * x0 = x0 * d0 + 1 ∧ d1 * x1 = x1 * d1 + 1 ∧
    d0 * x1 = x1 * d0 ∧ d1 * x0 = x0 * d1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_mul] using ringCon_rel_eq (WeylRel.positions (K := F) (r := 2) 0 1)
  · simpa [map_mul] using ringCon_rel_eq (WeylRel.derivatives (K := F) (r := 2) 0 1)
  · simpa [map_mul, map_add, map_one] using ringCon_rel_eq (WeylRel.mixed (K := F) (r := 2) 0 0)
  · simpa [map_mul, map_add, map_one] using ringCon_rel_eq (WeylRel.mixed (K := F) (r := 2) 1 1)
  · simpa [map_mul, map_add] using ringCon_rel_eq (WeylRel.mixed (K := F) (r := 2) 0 1)
  · simpa [map_mul, map_add] using ringCon_rel_eq (WeylRel.mixed (K := F) (r := 2) 1 0)

private lemma weyl2_pbw (F : Type) [Field F] (a : WeylAlgebra F 2) :
    let q := (ringConGen (WeylRel F 2)).mk'
    let ι := FreeAlgebra.ι F (X := Fin 2 ⊕ Fin 2)
    IsPBW (q (ι (.inl 0))) (q (ι (.inl 1))) (q (ι (.inr 0))) (q (ι (.inr 1)))
      (fun r => ∃ c : F, r = algebraMap F (WeylAlgebra F 2) c) a := by
  rcases mk_weyl_rels F with ⟨hx01, hd01, hd0x0, hd1x1, hd0x1, hd1x0⟩
  let q := (ringConGen (WeylRel F 2)).mk'
  let ι := FreeAlgebra.ι F (X := Fin 2 ⊕ Fin 2)
  let x0 := q (ι (.inl 0))
  let x1 := q (ι (.inl 1))
  let d0 := q (ι (.inr 0))
  let d1 := q (ι (.inr 1))
  let P : WeylAlgebra F 2 → Prop := fun r => ∃ c : F, r = algebraMap F (WeylAlgebra F 2) c
  have hP0 : P 0 := ⟨0, by simp⟩
  have hP1 : P 1 := ⟨1, by simp⟩
  have hPadd : ∀ u v, P u → P v → P (u + v) := by
    rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩; exact ⟨c1 + c2, by simp⟩
  have hPmul : ∀ u v, P u → P v → P (u * v) := by
    rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩; exact ⟨c1 * c2, by simp⟩
  have hPnsmul : ∀ (n : ℕ) u, P u → P (n • u) := by
    rintro n _ ⟨c, rfl⟩; exact ⟨n • c, by simp⟩
  have hPcomm : ∀ r, P r → x0 * r = r * x0 ∧ x1 * r = r * x1 ∧ d0 * r = r * d0 ∧ d1 * r = r * d1 := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(Algebra.commutes c x0).symm, (Algebra.commutes c x1).symm,
      (Algebra.commutes c d0).symm, (Algebra.commutes c d1).symm⟩
  induction a using Quotient.inductionOn' with
  | h y =>
    change IsPBW x0 x1 d0 d1 P (q y)
    induction y using FreeAlgebra.induction with
    | grade0 c => exact isPBW_of_P x0 x1 d0 d1 hP0 ⟨c, rfl⟩
    | grade1 g =>
      rcases g with i | i
      · fin_cases i
        · simpa [mon4] using isPBW_mon x0 x1 d0 d1 hP0 hP1 (1, 0, 0, 0)
        · simpa [mon4] using isPBW_mon x0 x1 d0 d1 hP0 hP1 (0, 1, 0, 0)
      · fin_cases i
        · simpa [mon4] using isPBW_mon x0 x1 d0 d1 hP0 hP1 (0, 0, 1, 0)
        · simpa [mon4] using isPBW_mon x0 x1 d0 d1 hP0 hP1 (0, 0, 0, 1)
    | mul u v ihu ihv =>
      rw [map_mul]
      exact isPBW_mul hP0 hPadd hPmul hPnsmul hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 hPcomm ihu ihv
    | add u v ihu ihv =>
      rw [map_add]
      exact isPBW_add x0 x1 d0 d1 hP0 hPadd ihu ihv

private lemma weyl2_algHom_injective {F D : Type} [Field F] [CharZero F]
    [DivisionRing D] [Algebra F D] (h : WeylAlgebra F 2 →ₐ[F] D) :
    Function.Injective h := by
  have _ : CharZero D := charZero_of_inj_field (algebraMap F D)
  rw [injective_iff_map_eq_zero]
  intro a ha
  rcases mk_weyl_rels F with ⟨hx01, hd01, hd0x0, hd1x1, hd0x1, hd1x0⟩
  rcases weyl2_pbw F a with ⟨s, c, hc, rfl⟩
  apply pbw_sum_zero_of_map_zero h.toRingHom _ _ _ _ hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 s c
  · intro e
    rcases hc e with ⟨k, hk⟩
    rw [hk]
    exact ⟨(Algebra.commutes k _).symm, (Algebra.commutes k _).symm,
      (Algebra.commutes k _).symm, (Algebra.commutes k _).symm⟩
  · intro e h0
    rcases hc e with ⟨k, hk⟩
    rw [hk] at h0 ⊢
    change h (algebraMap F _ k) = 0 at h0
    rw [h.commutes] at h0
    have hk0 : k = 0 := (algebraMap F D).injective (by simpa using h0)
    simp [hk0]
  · exact ha

private lemma ringCon_lift_hom {R S : Type} [Ring R] [Ring S] (r : R → R → Prop)
    (f : R →+* S) (hf : ∀ a b, r a b → f a = f b) :
    ∃ g : (ringConGen r).Quotient →+* S, ∀ x, g ((ringConGen r).mk' x) = f x := by
  have hker : ringConGen r ≤ RingCon.ker f :=
    RingCon.ringConGen_le.mpr (fun a b hab => hf a b hab)
  exact ⟨RingCon.lift (ringConGen r) f hker, fun x => rfl⟩

private lemma algHom_lift_ringCon {F X S : Type} [CommSemiring F] [Ring S] [Algebra F S]
    (r : FreeAlgebra F X → FreeAlgebra F X → Prop)
    (v : X → S)
    (hr : ∀ a b, r a b → FreeAlgebra.lift F v a = FreeAlgebra.lift F v b) :
    ∃ g : (ringConGen r).Quotient →ₐ[F] S,
      ∀ x : FreeAlgebra F X, g ((ringConGen r).mk' x) = FreeAlgebra.lift F v x := by
  have hker : ringConGen r ≤ RingCon.ker (FreeAlgebra.lift F v).toRingHom :=
    RingCon.ringConGen_le.mpr (fun a b hab => hr a b hab)
  let gRing : (ringConGen r).Quotient →+* S :=
    RingCon.lift (ringConGen r) (FreeAlgebra.lift F v).toRingHom hker
  refine ⟨{ gRing with
            commutes' := fun k => by
              change gRing ((ringConGen r).mk' (algebraMap F (FreeAlgebra F X) k)) = algebraMap F S k
              exact (FreeAlgebra.lift F v).commutes k }, fun x => rfl⟩

private lemma commute_inv_of_commute {D : Type} [DivisionRing D] {u b : D}
    (h : u * b = b * u) : u * b⁻¹ = b⁻¹ * u := by
  by_cases hb : b = 0
  · simp [hb]
  · calc
      u * b⁻¹ = b⁻¹ * (b * u) * b⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      _ = b⁻¹ * (u * b) * b⁻¹ := by rw [← h]
      _ = b⁻¹ * u * (b * b⁻¹) := by simp only [mul_assoc]
      _ = b⁻¹ * u := by rw [mul_inv_cancel₀ hb, mul_one]

theorem solve_H3 : OMA.R_mo_365710_R1_H3_R1.H3 := by
  intro K _ _ _ rM L M ι jL jR r A W _ _ g hg W2 _ _ g2 hg2 ψ hψ hψK
  have hKtoL_inj : Function.Injective
      ((algebraMap (MvPolynomial (Fin 2) K) L).comp (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)) :=
    (IsFractionRing.injective (MvPolynomial (Fin 2) K) L).comp (MvPolynomial.C_injective (Fin 2) K)
  let KtoL : K →+* L :=
    (algebraMap (MvPolynomial (Fin 2) K) L).comp (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
  have _ : CharZero L := charZero_of_inj_field KtoL
  have _ : CharZero W := charZero_of_inj_field (algebraMap L W)
  have _ : CharZero W2 := charZero_of_inj_field (algebraMap L W2)

  -- Step 1: Embed WeylAlgebra L 2 into WeylAlgebra L 4 on indices 2, 3, then compose with g
  let idxR : Fin 2 → Fin 4 := fun i => ⟨i.val + 2, by omega⟩
  let idxL : Fin 2 → Fin 4 := fun i => ⟨i.val, by omega⟩
  let q4 := (ringConGen (WeylRel L 4)).mk'
  let ι4 := FreeAlgebra.ι L (X := Fin 4 ⊕ Fin 4)
  have h_embR : ∃ embR : WeylAlgebra L 2 →ₐ[L] WeylAlgebra L 4,
      ∀ x, embR ((ringConGen (WeylRel L 2)).mk' x) =
        FreeAlgebra.lift L (fun s : Fin 2 ⊕ Fin 2 =>
          match s with
          | .inl i => q4 (ι4 (.inl (idxR i)))
          | .inr i => q4 (ι4 (.inr (idxR i)))) x := by
    apply algHom_lift_ringCon
    intro a b hab
    cases hab with
    | positions i j =>
      simpa [q4, ι4, map_mul] using ringCon_rel_eq (WeylRel.positions (K := L) (r := 4) (idxR i) (idxR j))
    | derivatives i j =>
      simpa [q4, ι4, map_mul] using ringCon_rel_eq (WeylRel.derivatives (K := L) (r := 4) (idxR i) (idxR j))
    | mixed i j =>
      have hij : (idxR i = idxR j) ↔ (i = j) := by
        simp [idxR, Fin.ext_iff]
      simpa [q4, ι4, map_mul, map_add, map_one, hij] using
        ringCon_rel_eq (WeylRel.mixed (K := L) (r := 4) (idxR i) (idxR j))
  rcases h_embR with ⟨embR, hembR⟩
  let h2 : WeylAlgebra L 2 →ₐ[L] W := g.comp embR
  have hh2_inj : Function.Injective h2.toRingHom := weyl2_algHom_injective h2

  -- Step 2: Extend h2 along g2 : WeylAlgebra L 2 → W2 to get ι2 : W2 →+* W
  rcases exists_ringHom_extend_of_inj hg2 hh2_inj with ⟨ι2, hι2_raw⟩
  have hι2 : ∀ a : WeylAlgebra L 2, ι2 (g2 a) = h2 a := hι2_raw
  have hι2_inj : Function.Injective ι2 := ι2.injective

  -- Step 3: Check that ι2(w2) commutes with generators 0, 1 in W
  let wgen : Fin 2 ⊕ Fin 2 → W := fun s =>
    match s with
    | .inl i => g (q4 (ι4 (.inl (idxL i))))
    | .inr i => g (q4 (ι4 (.inr (idxL i))))
  have hwgen_comm_h2 : ∀ (s : Fin 2 ⊕ Fin 2) (y : WeylAlgebra L 2),
      wgen s * h2 y = h2 y * wgen s := by
    intro s y
    induction y using Quotient.inductionOn' with
    | h z =>
      change wgen s * g (embR ((ringConGen (WeylRel L 2)).mk' z)) =
        g (embR ((ringConGen (WeylRel L 2)).mk' z)) * wgen s
      rw [hembR]
      induction z using FreeAlgebra.induction with
      | grade0 c =>
        simp only [AlgHom.commutes]
        exact (Algebra.commutes c (wgen s)).symm
      | grade1 t =>
        simp only [FreeAlgebra.lift_ι_apply]
        rcases s with i | i <;> rcases t with j | j
        · have hrel := ringCon_rel_eq (WeylRel.positions (K := L) (r := 4) (idxL i) (idxR j))
          have := congrArg g hrel
          simpa [wgen, q4, ι4, map_mul] using this
        · have hne : idxR j ≠ idxL i := by
            intro heq; have := congrArg Fin.val heq; simp [idxR, idxL] at this; omega
          have hrel := ringCon_rel_eq (WeylRel.mixed (K := L) (r := 4) (idxR j) (idxL i))
          have := congrArg g hrel
          simpa [wgen, q4, ι4, map_mul, map_add, hne] using this.symm
        · have hne : idxL i ≠ idxR j := by
            intro heq; have := congrArg Fin.val heq; simp [idxR, idxL] at this; omega
          have hrel := ringCon_rel_eq (WeylRel.mixed (K := L) (r := 4) (idxL i) (idxR j))
          have := congrArg g hrel
          simpa [wgen, q4, ι4, map_mul, map_add, hne] using this
        · have hrel := ringCon_rel_eq (WeylRel.derivatives (K := L) (r := 4) (idxL i) (idxR j))
          have := congrArg g hrel
          simpa [wgen, q4, ι4, map_mul] using this
      | mul u v ihu ihv =>
        simp only [map_mul] at ihu ihv ⊢
        rw [← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
      | add u v ihu ihv =>
        simp only [map_add, mul_add, add_mul, ihu, ihv]
  have hwgen_comm_ι2 : ∀ (s : Fin 2 ⊕ Fin 2) (w2 : W2),
      wgen s * ι2 w2 = ι2 w2 * wgen s := by
    intro s w2
    rcases hg2.2 w2 with ⟨a, b, _, rfl⟩
    rw [map_mul, map_inv₀, hι2_raw, hι2_raw]
    have ha := hwgen_comm_h2 s a
    have hb := commute_inv_of_commute (hwgen_comm_h2 s b)
    change wgen s * (h2 a * (h2 b)⁻¹) = h2 a * (h2 b)⁻¹ * wgen s
    calc
      wgen s * (h2 a * (h2 b)⁻¹) = (wgen s * h2 a) * (h2 b)⁻¹ := by rw [mul_assoc]
      _ = (h2 a * wgen s) * (h2 b)⁻¹ := by rw [ha]
      _ = h2 a * (wgen s * (h2 b)⁻¹) := by rw [mul_assoc]
      _ = h2 a * ((h2 b)⁻¹ * wgen s) := by rw [hb]
      _ = (h2 a * (h2 b)⁻¹) * wgen s := by rw [mul_assoc]

  -- Step 4: Build ΘW : A →+* W using the K-algebra structure on W via KtoL
  let _ : Algebra K W := Algebra.compHom W KtoL
  have hK_W : ∀ k : K, algebraMap K W k = algebraMap L W (KtoL k) := fun _ => rfl
  let qM := (ringConGen rM).mk'
  let ιM := FreeAlgebra.ι K (X := Fin 6)
  let qA := (ringConGen r).mk'
  let ψW : M →+* W := ι2.comp ψ
  have hψW_inj : Function.Injective ψW := hι2_inj.comp hψ.1
  have hψW_K : ∀ k : K, ψW (algebraMap K M k) = algebraMap K W k := by
    intro k
    change ι2 (ψ (algebraMap K M k)) = algebraMap L W (KtoL k)
    rw [hψK k]
    have hL : algebraMap L W2 (KtoL k) = g2 (algebraMap L (WeylAlgebra L 2) (KtoL k)) :=
      (g2.commutes (KtoL k)).symm
    change ι2 (algebraMap L W2 (KtoL k)) = algebraMap L W (KtoL k)
    rw [hL, hι2]
    exact h2.commutes (KtoL k)
  let ψW_alg : M →ₐ[K] W := { ψW with commutes' := hψW_K }
  let valA : (Fin 2 ⊕ Fin 2) ⊕ Fin 6 → W := fun s =>
    match s with
    | .inl t => wgen t
    | .inr y => ψW (qM (ιM y))
  have hlift_jL : ∀ x : FreeAlgebra K (Fin 2 ⊕ Fin 2),
      FreeAlgebra.lift K valA (jL x) = FreeAlgebra.lift K wgen x := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c => simp
    | grade1 t => simp [jL, ι, valA]
    | mul u v ihu ihv => simp [map_mul, ihu, ihv]
    | add u v ihu ihv => simp [map_add, ihu, ihv]
  have hlift_jR : ∀ x : FreeAlgebra K (Fin 6),
      FreeAlgebra.lift K valA (jR x) = ψW (qM x) := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [jR.commutes, (FreeAlgebra.lift K valA).commutes]
      exact (hψW_K c).symm
    | grade1 y => simp [jR, ι, ιM, valA]
    | mul u v ihu ihv => simp [map_mul, ihu, ihv]
    | add u v ihu ihv => simp [map_add, ihu, ihv]
  have hΘW_ex : ∃ ΘW : A →ₐ[K] W, ∀ x, ΘW (qA x) = FreeAlgebra.lift K valA x := by
    apply algHom_lift_ringCon
    intro a b hab
    rcases hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · rw [hlift_jL, hlift_jL]
      cases hxy with
      | positions i j =>
        have hrel := ringCon_rel_eq (WeylRel.positions (K := L) (r := 4) (idxL i) (idxL j))
        simpa [wgen, q4, ι4, map_mul] using congrArg g hrel
      | derivatives i j =>
        have hrel := ringCon_rel_eq (WeylRel.derivatives (K := L) (r := 4) (idxL i) (idxL j))
        simpa [wgen, q4, ι4, map_mul] using congrArg g hrel
      | mixed i j =>
        have hij : (idxL i = idxL j) ↔ (i = j) := by simp [idxL, Fin.ext_iff]
        have hrel := ringCon_rel_eq (WeylRel.mixed (K := L) (r := 4) (idxL i) (idxL j))
        simpa [wgen, q4, ι4, map_mul, map_add, map_one, hij] using congrArg g hrel
    · simp only [map_mul, ι, FreeAlgebra.lift_ι_apply, valA]
      exact hwgen_comm_ι2 x (ψ (qM (ιM y)))
    · rw [hlift_jR, hlift_jR]
      exact congrArg ψW (ringCon_rel_eq hxy)
  rcases hΘW_ex with ⟨ΘW, hΘW⟩

  -- Step 5: Map M →ₐ[K] A (jM) and PBW spanning for A
  have hqA_jR : ∀ x, qA (jR x) = FreeAlgebra.lift K (fun y : Fin 6 => qA (ι (.inr y))) x := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [jR.commutes, (FreeAlgebra.lift K (fun y : Fin 6 => qA (ι (.inr y)))).commutes]
      rfl
    | grade1 y => simp [jR, ι]
    | mul u v ihu ihv => simp [map_mul, ihu, ihv]
    | add u v ihu ihv => simp [map_add, ihu, ihv]
  have hjM_ex : ∃ jM : M →ₐ[K] A, ∀ x, jM (qM x) = qA (jR x) := by
    rcases algHom_lift_ringCon rM (fun y : Fin 6 => qA (ι (.inr y))) (fun a b hab => by
      rw [← hqA_jR, ← hqA_jR]
      exact ringCon_rel_eq (r := r) (Or.inr (Or.inr ⟨a, b, hab, rfl, rfl⟩))) with ⟨jM, hjM⟩
    exact ⟨jM, fun x => by rw [hjM, hqA_jR]⟩
  rcases hjM_ex with ⟨jM, hjM⟩
  have hΘW_jM : ∀ m : M, ΘW (jM m) = ψW m := by
    intro m
    induction m using Quotient.inductionOn' with
    | h x =>
      change ΘW (jM (qM x)) = ψW (qM x)
      rw [hjM, hΘW, hlift_jR]
  let x0 : A := qA (ι (.inl (.inl 0)))
  let x1 : A := qA (ι (.inl (.inl 1)))
  let d0 : A := qA (ι (.inl (.inr 0)))
  let d1 : A := qA (ι (.inl (.inr 1)))
  have hx01 : x0 * x1 = x1 * x0 := by
    simpa [x0, x1, qA, jL, ι, map_mul] using
      ringCon_rel_eq (r := r) (Or.inl ⟨_, _, WeylRel.positions (K := K) (r := 2) 0 1, rfl, rfl⟩)
  have hd01 : d0 * d1 = d1 * d0 := by
    simpa [d0, d1, qA, jL, ι, map_mul] using
      ringCon_rel_eq (r := r) (Or.inl ⟨_, _, WeylRel.derivatives (K := K) (r := 2) 0 1, rfl, rfl⟩)
  have hd0x0 : d0 * x0 = x0 * d0 + 1 := by
    simpa [d0, x0, qA, jL, ι, map_mul, map_add, map_one] using
      ringCon_rel_eq (r := r) (Or.inl ⟨_, _, WeylRel.mixed (K := K) (r := 2) 0 0, rfl, rfl⟩)
  have hd1x1 : d1 * x1 = x1 * d1 + 1 := by
    simpa [d1, x1, qA, jL, ι, map_mul, map_add, map_one] using
      ringCon_rel_eq (r := r) (Or.inl ⟨_, _, WeylRel.mixed (K := K) (r := 2) 1 1, rfl, rfl⟩)
  have hd0x1 : d0 * x1 = x1 * d0 := by
    simpa [d0, x1, qA, jL, ι, map_mul, map_add] using
      ringCon_rel_eq (r := r) (Or.inl ⟨_, _, WeylRel.mixed (K := K) (r := 2) 0 1, rfl, rfl⟩)
  have hd1x0 : d1 * x0 = x0 * d1 := by
    simpa [d1, x0, qA, jL, ι, map_mul, map_add] using
      ringCon_rel_eq (r := r) (Or.inl ⟨_, _, WeylRel.mixed (K := K) (r := 2) 1 0, rfl, rfl⟩)
  have hjM_comm_gen : ∀ (t : Fin 2 ⊕ Fin 2) (m : M),
      qA (ι (.inl t)) * jM m = jM m * qA (ι (.inl t)) := by
    intro t m
    induction m using Quotient.inductionOn' with
    | h z =>
      change qA (ι (.inl t)) * jM (qM z) = jM (qM z) * qA (ι (.inl t))
      rw [hjM]
      induction z using FreeAlgebra.induction with
      | grade0 c =>
        simp only [AlgHom.commutes]
        exact (Algebra.commutes c (qA (ι (.inl t)))).symm
      | grade1 y =>
        simpa [qA, jR, ι, map_mul] using ringCon_rel_eq (r := r) (Or.inr (Or.inl ⟨t, y, rfl, rfl⟩))
      | mul u v ihu ihv =>
        simp only [map_mul] at ihu ihv ⊢
        rw [← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
      | add u v ihu ihv =>
        simp only [map_add, mul_add, add_mul, ihu, ihv]
  let PM : A → Prop := fun a => ∃ m : M, a = jM m
  have hPM0 : PM 0 := ⟨0, by simp⟩
  have hPM1 : PM 1 := ⟨1, by simp⟩
  have hPMadd : ∀ u v, PM u → PM v → PM (u + v) := by
    rintro _ _ ⟨m1, rfl⟩ ⟨m2, rfl⟩; exact ⟨m1 + m2, by simp⟩
  have hPMmul : ∀ u v, PM u → PM v → PM (u * v) := by
    rintro _ _ ⟨m1, rfl⟩ ⟨m2, rfl⟩; exact ⟨m1 * m2, by simp⟩
  have hPMnsmul : ∀ (n : ℕ) u, PM u → PM (n • u) := by
    rintro n _ ⟨m, rfl⟩; exact ⟨n • m, by simp⟩
  have hPMcomm : ∀ a, PM a → x0 * a = a * x0 ∧ x1 * a = a * x1 ∧ d0 * a = a * d0 ∧ d1 * a = a * d1 := by
    rintro _ ⟨m, rfl⟩
    exact ⟨hjM_comm_gen (.inl 0) m, hjM_comm_gen (.inl 1) m,
      hjM_comm_gen (.inr 0) m, hjM_comm_gen (.inr 1) m⟩
  have hA_pbw : ∀ a : A, IsPBW x0 x1 d0 d1 PM a := by
    intro a
    induction a using Quotient.inductionOn' with
    | h y =>
      change IsPBW x0 x1 d0 d1 PM (qA y)
      induction y using FreeAlgebra.induction with
      | grade0 c =>
        exact isPBW_of_P x0 x1 d0 d1 hPM0 ⟨algebraMap K M c, by
          change algebraMap K A c = jM (algebraMap K M c)
          exact (jM.commutes c).symm⟩
      | grade1 s =>
        rcases s with t | y
        · rcases t with i | i
          · fin_cases i
            · simpa [mon4, x0] using isPBW_mon x0 x1 d0 d1 hPM0 hPM1 (1, 0, 0, 0)
            · simpa [mon4, x1] using isPBW_mon x0 x1 d0 d1 hPM0 hPM1 (0, 1, 0, 0)
          · fin_cases i
            · simpa [mon4, d0] using isPBW_mon x0 x1 d0 d1 hPM0 hPM1 (0, 0, 1, 0)
            · simpa [mon4, d1] using isPBW_mon x0 x1 d0 d1 hPM0 hPM1 (0, 0, 0, 1)
        · exact isPBW_of_P x0 x1 d0 d1 hPM0 ⟨qM (ιM y), by rw [hjM]; simp [jR, ιM, ι]⟩
      | mul u v ihu ihv =>
        rw [map_mul]
        exact isPBW_mul hPM0 hPMadd hPMmul hPMnsmul hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 hPMcomm ihu ihv
      | add u v ihu ihv =>
        rw [map_add]
        exact isPBW_add x0 x1 d0 d1 hPM0 hPMadd ihu ihv

  -- Step 6: Injectivity of ΘW
  have hΘW_inj : Function.Injective ΘW.toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rcases hA_pbw a with ⟨s, c, hc, rfl⟩
    apply pbw_sum_zero_of_map_zero ΘW.toRingHom x0 x1 d0 d1
      hx01 hd01 hd0x0 hd1x1 hd0x1 hd1x0 s c
    · intro e; exact hPMcomm (c e) (hc e)
    · intro e h0
      rcases hc e with ⟨m, hm⟩
      rw [hm] at h0 ⊢
      change ΘW (jM m) = 0 at h0
      rw [hΘW_jM] at h0
      have hm0 : m = 0 := hψW_inj (by simpa using h0)
      simp [hm0]
    · exact ha

  -- Step 7: Every element of g(WeylAlgebra L 4) is ΘW(num) * (ΘW(jM d))⁻¹ with d ∈ M, d ≠ 0
  let IsGood : W → Prop := fun w =>
    ∃ (num : A) (d : M), d ≠ 0 ∧ w = ΘW num * (ΘW (jM d))⁻¹
  have hM_one_ne : (1 : M) ≠ 0 := by
    intro h0
    have : (1 : W2) = 0 := by simpa only [map_one, map_zero] using congrArg ψ h0
    exact one_ne_zero this
  have hGood_of_ι2 : ∀ w2 : W2, IsGood (ι2 w2) := by
    intro w2
    rcases hψ.2 w2 with ⟨u, v, hv, rfl⟩
    refine ⟨jM u, v, hv, ?_⟩
    rw [hΘW_jM, hΘW_jM, map_mul, map_inv₀]
    rfl
  have hGood_add : ∀ w1 w2, IsGood w1 → IsGood w2 → IsGood (w1 + w2) := by
    rintro w1 w2 ⟨n1, d1', hd1', rfl⟩ ⟨n2, d2', hd2', rfl⟩
    rcases right_ore_of_isFractionEmbedding hψ d2' d1' hd1' with ⟨u, v, hv, hdv⟩
    have hdv_ne : d2' * v ≠ 0 := by
      intro h0
      have h1 := map_ne_zero_of_inj hψ.1 hd2'
      have h2' := map_ne_zero_of_inj hψ.1 hv
      exact mul_ne_zero h1 h2' (by simpa only [map_mul, map_zero] using congrArg ψ h0)
    have hdvW : ΘW (jM d2') * ΘW (jM v) = ΘW (jM d1') * ΘW (jM u) := by
      simpa only [← map_mul] using congrArg (fun x => ΘW (jM x)) hdv
    have hd1W : ΘW (jM d1') ≠ 0 := by
      rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hd1'
    have hd2W : ΘW (jM d2') ≠ 0 := by
      rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hd2'
    have hvW : ΘW (jM v) ≠ 0 := by
      rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hv
    have huW : ΘW (jM u) ≠ 0 := by
      intro hu0
      rw [hu0, mul_zero] at hdvW
      exact mul_ne_zero hd2W hvW hdvW
    refine ⟨n1 * jM u + n2 * jM v, d2' * v, hdv_ne, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, map_mul, add_mul, mul_inv_rev]
    congr 1
    · rw [← mul_inv_rev, hdvW, mul_inv_rev, ← mul_assoc,
          mul_assoc (ΘW n1) (ΘW (jM u)) (ΘW (jM u))⁻¹, mul_inv_cancel₀ huW, mul_one]
    · rw [← mul_assoc, mul_assoc (ΘW n2) (ΘW (jM v)) (ΘW (jM v))⁻¹,
          mul_inv_cancel₀ hvW, mul_one]
  have hGood_zero : IsGood 0 := ⟨0, 1, hM_one_ne, by simp⟩
  have hGood_sum : ∀ {ι' : Type} (s : Finset ι') (f : ι' → W),
      (∀ i ∈ s, IsGood (f i)) → IsGood (∑ i ∈ s, f i) := by
    classical
    intro ι' s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hGood_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hGood_add _ _ (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  have hGood_mul : ∀ w1 w2, IsGood w1 → IsGood w2 → IsGood (w1 * w2) := by
    rintro w1 w2 ⟨n1, d1', hd1', rfl⟩ ⟨n2, d2', hd2', rfl⟩
    -- Express n2 in PBW form: n2 = ∑ e ∈ s, mon4 e * jM (m e)
    rcases hA_pbw n2 with ⟨s, c, hc, rfl⟩
    -- First show (ΘW (jM d1'))⁻¹ * ΘW (∑ e, mon4 e * c e) is Good
    have hmid : IsGood ((ΘW (jM d1'))⁻¹ * ΘW (∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e)) := by
      rw [map_sum, Finset.mul_sum]
      apply hGood_sum
      intro e _
      rcases hc e with ⟨me, hme⟩
      rw [hme, map_mul]
      have hcomm_mon : mon4 x0 x1 d0 d1 e * jM d1' = jM d1' * mon4 x0 x1 d0 d1 e := by
        rcases hPMcomm (jM d1') ⟨d1', rfl⟩ with ⟨c1, c2, c3, c4⟩
        simp only [mon4]
        exact Commute.mul_left (Commute.mul_left (Commute.mul_left
          (Commute.pow_left c1 _) (Commute.pow_left c2 _)) (Commute.pow_left c3 _))
          (Commute.pow_left c4 _)
      have hcomm_inv : ΘW (mon4 x0 x1 d0 d1 e) * (ΘW (jM d1'))⁻¹ =
          (ΘW (jM d1'))⁻¹ * ΘW (mon4 x0 x1 d0 d1 e) :=
        commute_inv_of_commute (by simpa only [← map_mul] using congrArg ΘW hcomm_mon)
      rcases right_ore_of_isFractionEmbedding hψ me d1' hd1' with ⟨u, v, hv, hmv⟩
      have hd1W : ΘW (jM d1') ≠ 0 := by rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hd1'
      have hvW : ΘW (jM v) ≠ 0 := by rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hv
      have hmvW : ΘW (jM me) * ΘW (jM v) = ΘW (jM d1') * ΘW (jM u) := by
        simpa only [← map_mul] using congrArg (fun x => ΘW (jM x)) hmv
      have hfrac : (ΘW (jM d1'))⁻¹ * ΘW (jM me) = ΘW (jM u) * (ΘW (jM v))⁻¹ := by
        calc
          (ΘW (jM d1'))⁻¹ * ΘW (jM me)
              = (ΘW (jM d1'))⁻¹ * (ΘW (jM me) * ΘW (jM v)) * (ΘW (jM v))⁻¹ := by
                rw [mul_assoc, mul_assoc (ΘW (jM me)), mul_inv_cancel₀ hvW, mul_one]
          _ = (ΘW (jM d1'))⁻¹ * (ΘW (jM d1') * ΘW (jM u)) * (ΘW (jM v))⁻¹ := by rw [hmvW]
          _ = ΘW (jM u) * (ΘW (jM v))⁻¹ := by
                rw [← mul_assoc (ΘW (jM d1'))⁻¹, inv_mul_cancel₀ hd1W, one_mul]
      refine ⟨mon4 x0 x1 d0 d1 e * jM u, v, hv, ?_⟩
      rw [map_mul, ← mul_assoc, ← hcomm_inv, mul_assoc, hfrac, mul_assoc]
    rcases hmid with ⟨nmid, dmid, hdmid, hmid_eq⟩
    have hd_ne : d2' * dmid ≠ 0 := by
      intro h0
      exact mul_ne_zero (map_ne_zero_of_inj hψ.1 hd2') (map_ne_zero_of_inj hψ.1 hdmid)
        (by simpa only [map_mul, map_zero] using congrArg ψ h0)
    refine ⟨n1 * nmid, d2' * dmid, hd_ne, ?_⟩
    rw [map_mul, map_mul, map_mul, mul_inv_rev]
    calc
      ΘW n1 * (ΘW (jM d1'))⁻¹ * (ΘW (∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e) * (ΘW (jM d2'))⁻¹)
          = ΘW n1 * ((ΘW (jM d1'))⁻¹ * ΘW (∑ e ∈ s, mon4 x0 x1 d0 d1 e * c e)) *
              (ΘW (jM d2'))⁻¹ := by simp only [mul_assoc]
      _ = ΘW n1 * (ΘW nmid * (ΘW (jM dmid))⁻¹) * (ΘW (jM d2'))⁻¹ := by rw [hmid_eq]
      _ = ΘW n1 * ΘW nmid * ((ΘW (jM dmid))⁻¹ * (ΘW (jM d2'))⁻¹) := by simp only [mul_assoc]
  have hGood_g : ∀ y : WeylAlgebra L 4, IsGood (g y) := by
    intro y
    induction y using Quotient.inductionOn' with
    | h z =>
      change IsGood (g (q4 z))
      induction z using FreeAlgebra.induction with
      | grade0 c =>
        have hc : g (q4 (algebraMap L _ c)) = ι2 (g2 (algebraMap L (WeylAlgebra L 2) c)) := by
          rw [hι2]
          change g (algebraMap L (WeylAlgebra L 4) c) = h2 (algebraMap L (WeylAlgebra L 2) c)
          rw [g.commutes, h2.commutes]
        rw [hc]
        exact hGood_of_ι2 _
      | grade1 s =>
        rcases s with i | i
        · by_cases hi : i.val < 2
          · refine ⟨qA (ι (.inl (.inl ⟨i.val, hi⟩))), 1, hM_one_ne, ?_⟩
            rw [map_one, map_one, inv_one, mul_one, hΘW]
            simp [ι, valA, wgen, idxL]; rfl
          · have hi2 : i.val - 2 < 2 := by omega
            have hi_eq : idxR ⟨i.val - 2, hi2⟩ = i := by
              ext; simp [idxR]; omega
            have h1 : g (q4 (ι4 (.inl i))) =
                ι2 (g2 ((ringConGen (WeylRel L 2)).mk' (FreeAlgebra.ι L (.inl ⟨i.val - 2, hi2⟩)))) := by
              rw [hι2]
              change g (q4 (ι4 (.inl i))) = g (embR _)
              rw [hembR]
              simp [hi_eq]
            rw [h1]
            exact hGood_of_ι2 _
        · by_cases hi : i.val < 2
          · refine ⟨qA (ι (.inl (.inr ⟨i.val, hi⟩))), 1, hM_one_ne, ?_⟩
            rw [map_one, map_one, inv_one, mul_one, hΘW]
            simp [ι, valA, wgen, idxL]; rfl
          · have hi2 : i.val - 2 < 2 := by omega
            have hi_eq : idxR ⟨i.val - 2, hi2⟩ = i := by
              ext; simp [idxR]; omega
            have h1 : g (q4 (ι4 (.inr i))) =
                ι2 (g2 ((ringConGen (WeylRel L 2)).mk' (FreeAlgebra.ι L (.inr ⟨i.val - 2, hi2⟩)))) := by
              rw [hι2]
              change g (q4 (ι4 (.inr i))) = g (embR _)
              rw [hembR]
              simp [hi_eq]
            rw [h1]
            exact hGood_of_ι2 _
      | mul u v ihu ihv =>
        simp only [map_mul] at ihu ihv ⊢
        exact hGood_mul _ _ ihu ihv
      | add u v ihu ihv =>
        simp only [map_add] at ihu ihv ⊢
        exact hGood_add _ _ ihu ihv

  -- Step 8: Conclude IsFractionEmbedding ΘW.toRingHom and K-compatibility
  refine ⟨ΘW.toRingHom, ⟨hΘW_inj, fun w => ?_⟩, fun k => ΘW.commutes k⟩
  rcases hg.2 w with ⟨a, b, hb, rfl⟩
  rcases hGood_g a with ⟨na, da, hda, ha_eq⟩
  rcases hGood_g b with ⟨nb, db, hdb, hb_eq⟩
  rcases right_ore_of_isFractionEmbedding hψ db da hda with ⟨u, v, hv, hdbv⟩
  have hgb0 : g b ≠ 0 := map_ne_zero_of_inj hg.1 hb
  have hnbW : ΘW nb ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hb_eq
    exact hgb0 hb_eq
  have hvW : ΘW (jM v) ≠ 0 := by rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hv
  have hdaW : ΘW (jM da) ≠ 0 := by rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hda
  have hdbW : ΘW (jM db) ≠ 0 := by rw [hΘW_jM]; exact map_ne_zero_of_inj hψW_inj hdb
  have hdbvW : ΘW (jM db) * ΘW (jM v) = ΘW (jM da) * ΘW (jM u) := by
    simpa only [← map_mul] using congrArg (fun x => ΘW (jM x)) hdbv
  have hden_ne : nb * jM v ≠ 0 := by
    intro h0
    have : ΘW nb * ΘW (jM v) = 0 := by simpa only [map_mul, map_zero] using congrArg ΘW h0
    exact mul_ne_zero hnbW hvW this
  refine ⟨na * jM u, nb * jM v, hden_ne, ?_⟩
  change g a * (g b)⁻¹ = ΘW (na * jM u) * (ΘW (nb * jM v))⁻¹
  rw [ha_eq, hb_eq, mul_inv_rev, inv_inv, map_mul, map_mul, mul_inv_rev]
  have hmid : (ΘW (jM da))⁻¹ * ΘW (jM db) = ΘW (jM u) * (ΘW (jM v))⁻¹ := by
    calc
      (ΘW (jM da))⁻¹ * ΘW (jM db)
          = (ΘW (jM da))⁻¹ * (ΘW (jM db) * ΘW (jM v)) * (ΘW (jM v))⁻¹ := by
            rw [mul_assoc, mul_assoc (ΘW (jM db)), mul_inv_cancel₀ hvW, mul_one]
      _ = (ΘW (jM da))⁻¹ * (ΘW (jM da) * ΘW (jM u)) * (ΘW (jM v))⁻¹ := by rw [hdbvW]
      _ = ΘW (jM u) * (ΘW (jM v))⁻¹ := by
            rw [← mul_assoc (ΘW (jM da))⁻¹, inv_mul_cancel₀ hdaW, one_mul]
  calc
    ΘW na * (ΘW (jM da))⁻¹ * (ΘW (jM db) * (ΘW nb)⁻¹)
        = ΘW na * ((ΘW (jM da))⁻¹ * ΘW (jM db)) * (ΘW nb)⁻¹ := by simp only [mul_assoc]
    _ = ΘW na * (ΘW (jM u) * (ΘW (jM v))⁻¹) * (ΘW nb)⁻¹ := by rw [hmid]
    _ = ΘW na * ΘW (jM u) * ((ΘW (jM v))⁻¹ * (ΘW nb)⁻¹) := by simp only [mul_assoc]

end OMA.P_mo_365710_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1.H3 :=
  OMA.P_mo_365710_R1_H3_R1_H3.solve_H3
