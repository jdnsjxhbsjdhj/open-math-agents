import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H2

noncomputable section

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

/-! Part 1: Simplicity and differential representation of WeylAlgebra L 1 -/

section Weyl1

variable (L : Type) [Field L]

private abbrev W (L : Type) [Field L] := WeylAlgebra L 1

private abbrev mkW (L : Type) [Field L] : Operators L 1 →+* W L :=
  RingCon.mk' (ringConGen (WeylRel L 1))

private def wx : W L := mkW L (FreeAlgebra.ι L (.inl 0))

private def wd : W L := mkW L (FreeAlgebra.ι L (.inr 0))

private lemma weyl_rel {a b : Operators L 1} (h : WeylRel L 1 a b) : mkW L a = mkW L b :=
  Quotient.sound' (RingConGen.Rel.of _ _ h)

private lemma rel_d_x : wd L * wx L = wx L * wd L + 1 := by
  have h := weyl_rel L (WeylRel.mixed (K := L) (r := 1) 0 0)
  simpa only [wd, wx, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma alg_comm (c : L) (w : W L) : algebraMap L (W L) c * w = w * algebraMap L (W L) c :=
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
      have hcomm : b * ((m + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) * b := (Nat.cast_comm (m + 1) b).symm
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

private def wmon (a b : ℕ) : W L := wx L ^ a * wd L ^ b

private lemma wmon_zero : wmon L 0 0 = 1 := by simp [wmon]

private lemma wmon_mul_d (a b : ℕ) : wmon L a b * wd L = wmon L a (b + 1) := by
  simp only [wmon, pow_succ, mul_assoc]

private lemma x_mul_wmon (a b : ℕ) : wx L * wmon L a b = wmon L (a + 1) b := by
  simp only [wmon, pow_succ', mul_assoc]

private lemma wmon_mul_x (a b : ℕ) :
    wmon L a b * wx L =
      wmon L (a + 1) b +
      (if b = 0 then 0 else algebraMap L (W L) (b : L) * wmon L a (b - 1)) := by
  have hdx : wd L ^ b * wx L = wx L * wd L ^ b + (b : W L) * wd L ^ (b - 1) :=
    pow_comm_gen (rel_d_x L) b
  have hmain : wmon L a b * wx L =
      wmon L (a + 1) b + (b : W L) * wmon L a (b - 1) := by
    unfold wmon
    rw [mul_assoc, hdx, mul_add, ← mul_assoc (wx L ^ a), ← pow_succ]
    congr 1
    rw [← mul_assoc (wx L ^ a), ← Nat.cast_comm b (wx L ^ a), mul_assoc]
  rw [hmain]
  split_ifs with hb
  · simp [hb]
  · rw [map_natCast]

private lemma d_mul_wmon (a b : ℕ) :
    wd L * wmon L a b =
      wmon L a (b + 1) +
      (if a = 0 then 0 else algebraMap L (W L) (a : L) * wmon L (a - 1) b) := by
  have hdx : wd L * wx L ^ a = wx L ^ a * wd L + (a : W L) * wx L ^ (a - 1) :=
    comm_pow_gen (rel_d_x L) a
  have hmain : wd L * wmon L a b =
      wmon L a (b + 1) + (a : W L) * wmon L (a - 1) b := by
    unfold wmon
    rw [← mul_assoc, hdx, add_mul, mul_assoc (wx L ^ a), ← pow_succ', mul_assoc]
  rw [hmain]
  split_ifs with ha
  · simp [ha]
  · rw [map_natCast]

private def nfVal (f : (ℕ × ℕ) →₀ L) : W L :=
  f.sum (fun p c => algebraMap L (W L) c * wmon L p.1 p.2)

private lemma nfVal_zero : nfVal L 0 = 0 := by simp [nfVal]

private lemma nfVal_add (f g : (ℕ × ℕ) →₀ L) : nfVal L (f + g) = nfVal L f + nfVal L g := by
  unfold nfVal
  apply Finsupp.sum_add_index'
  · intro p; simp
  · intro p c1 c2; rw [map_add, add_mul]

private lemma nfVal_single (p : ℕ × ℕ) (c : L) :
    nfVal L (Finsupp.single p c) = algebraMap L (W L) c * wmon L p.1 p.2 := by
  unfold nfVal
  rw [Finsupp.sum_single_index]
  simp

private lemma nfVal_smul (a : L) (f : (ℕ × ℕ) →₀ L) :
    nfVal L (a • f) = algebraMap L (W L) a * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [nfVal_zero]
  | add f g hf hg => rw [smul_add, nfVal_add, nfVal_add, mul_add, hf, hg]
  | single p c =>
    rw [Finsupp.smul_single, nfVal_single, nfVal_single, smul_eq_mul, map_mul, mul_assoc]

private lemma nfVal_surjective : Function.Surjective (nfVal L) := by
  have hmul_gen : ∀ (f : (ℕ × ℕ) →₀ L) (g : Fin 1 ⊕ Fin 1),
      ∃ f' : (ℕ × ℕ) →₀ L, nfVal L f' = nfVal L f * mkW L (FreeAlgebra.ι L g) := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [nfVal_zero]⟩
    | add f1 f2 h1 h2 =>
      rcases h1 with ⟨f1', hf1⟩
      rcases h2 with ⟨f2', hf2⟩
      exact ⟨f1' + f2', by rw [nfVal_add, hf1, hf2, nfVal_add, add_mul]⟩
    | single p c =>
      rw [nfVal_single]
      cases g with
      | inl i =>
        fin_cases i
        change ∃ f', nfVal L f' = algebraMap L (W L) c * wmon L p.1 p.2 * wx L
        rw [mul_assoc, wmon_mul_x]
        by_cases hp2 : p.2 = 0
        · refine ⟨Finsupp.single (p.1 + 1, p.2) c, ?_⟩
          simp [hp2, nfVal_single]
        · refine ⟨Finsupp.single (p.1 + 1, p.2) c +
              Finsupp.single (p.1, p.2 - 1) (c * (p.2 : L)), ?_⟩
          rw [nfVal_add, nfVal_single, nfVal_single, if_neg hp2, mul_add, map_mul, mul_assoc]
      | inr i =>
        fin_cases i
        change ∃ f', nfVal L f' = algebraMap L (W L) c * wmon L p.1 p.2 * wd L
        refine ⟨Finsupp.single (p.1, p.2 + 1) c, ?_⟩
        rw [nfVal_single, mul_assoc, wmon_mul_d]
  have hmul_free : ∀ (q : Operators L 1) (f : (ℕ × ℕ) →₀ L),
      ∃ f' : (ℕ × ℕ) →₀ L, nfVal L f' = nfVal L f * mkW L q := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 a =>
      intro f
      refine ⟨a • f, ?_⟩
      have h1 : mkW L (algebraMap L (Operators L 1) a) = algebraMap L (W L) a := rfl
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
  rcases hmul_free q (Finsupp.single (0, 0) (1 : L)) with ⟨f', hf'⟩
  refine ⟨f', ?_⟩
  have h1 : nfVal L (Finsupp.single (0, 0) (1 : L)) = 1 := by
    rw [nfVal_single, map_one, one_mul, wmon_zero]
  rw [hf', h1, one_mul]
  rfl

private def derivX (f : (ℕ × ℕ) →₀ L) : (ℕ × ℕ) →₀ L :=
  f.sum (fun p c => if p.1 = 0 then 0 else Finsupp.single (p.1 - 1, p.2) ((p.1 : L) * c))

private def derivD (f : (ℕ × ℕ) →₀ L) : (ℕ × ℕ) →₀ L :=
  f.sum (fun p c => if p.2 = 0 then 0 else Finsupp.single (p.1, p.2 - 1) ((p.2 : L) * c))

private lemma derivX_zero : derivX L 0 = 0 := by simp [derivX]

private lemma derivD_zero : derivD L 0 = 0 := by simp [derivD]

private lemma derivX_add (f g : (ℕ × ℕ) →₀ L) :
    derivX L (f + g) = derivX L f + derivX L g := by
  unfold derivX
  apply Finsupp.sum_add_index'
  · intro p; split_ifs <;> simp
  · intro p c1 c2
    split_ifs
    · simp
    · rw [mul_add, Finsupp.single_add]

private lemma derivD_add (f g : (ℕ × ℕ) →₀ L) :
    derivD L (f + g) = derivD L f + derivD L g := by
  unfold derivD
  apply Finsupp.sum_add_index'
  · intro p; split_ifs <;> simp
  · intro p c1 c2
    split_ifs
    · simp
    · rw [mul_add, Finsupp.single_add]

private lemma derivX_single (p : ℕ × ℕ) (c : L) :
    derivX L (Finsupp.single p c) =
      if p.1 = 0 then 0 else Finsupp.single (p.1 - 1, p.2) ((p.1 : L) * c) := by
  unfold derivX
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma derivD_single (p : ℕ × ℕ) (c : L) :
    derivD L (Finsupp.single p c) =
      if p.2 = 0 then 0 else Finsupp.single (p.1, p.2 - 1) ((p.2 : L) * c) := by
  unfold derivD
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma nfVal_derivX (f : (ℕ × ℕ) →₀ L) :
    nfVal L (derivX L f) = wd L * nfVal L f - nfVal L f * wd L := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivX_zero, nfVal_zero]
  | add f g hf hg => rw [derivX_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single p c =>
    rw [derivX_single, nfVal_single, ← mul_assoc (wd L), ← alg_comm L c (wd L), mul_assoc,
      d_mul_wmon, mul_assoc, wmon_mul_d, mul_add]
    split_ifs with hp1
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (p.1 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_derivD (f : (ℕ × ℕ) →₀ L) :
    nfVal L (derivD L f) = nfVal L f * wx L - wx L * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivD_zero, nfVal_zero]
  | add f g hf hg => rw [derivD_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single p c =>
    rw [derivD_single, nfVal_single, ← mul_assoc (wx L), ← alg_comm L c (wx L),
      mul_assoc (algebraMap L (W L) c) (wx L), x_mul_wmon,
      mul_assoc (algebraMap L (W L) c), wmon_mul_x, mul_add]
    split_ifs with hp2
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (p.2 : L) c, map_mul, mul_assoc]
      abel

private lemma derivX_apply (f : (ℕ × ℕ) →₀ L) (p : ℕ × ℕ) :
    derivX L f p = ((p.1 + 1 : ℕ) : L) * f (p.1 + 1, p.2) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivX_zero]
  | add f g hf hg => simp only [derivX_add, Finsupp.add_apply, hf, hg, mul_add]
  | single q c =>
    rw [derivX_single]
    by_cases h0 : q.1 = 0
    · rw [if_pos h0, Finsupp.zero_apply]
      have hne : (p.1 + 1, p.2) ≠ q := by
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · rw [if_neg h0]
      by_cases heq : (q.1 - 1, q.2) = p
      · have hq : q = (p.1 + 1, p.2) := by
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; apply Prod.ext <;> omega
        subst hq
        rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : (p.1 + 1, p.2) ≠ q := by
          intro h; apply heq
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp at h1 h2; apply Prod.ext <;> omega
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne, mul_zero]

private lemma derivD_apply (f : (ℕ × ℕ) →₀ L) (p : ℕ × ℕ) :
    derivD L f p = ((p.2 + 1 : ℕ) : L) * f (p.1, p.2 + 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivD_zero]
  | add f g hf hg => simp only [derivD_add, Finsupp.add_apply, hf, hg, mul_add]
  | single q c =>
    rw [derivD_single]
    by_cases h0 : q.2 = 0
    · rw [if_pos h0, Finsupp.zero_apply]
      have hne : (p.1, p.2 + 1) ≠ q := by
        intro h; have := congrArg Prod.snd h; dsimp at this; omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · rw [if_neg h0]
      by_cases heq : (q.1, q.2 - 1) = p
      · have hq : q = (p.1, p.2 + 1) := by
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; apply Prod.ext <;> omega
        subst hq
        rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : (p.1, p.2 + 1) ≠ q := by
          intro h; apply heq
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp at h1 h2; apply Prod.ext <;> omega
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne, mul_zero]

private def pdeg (p : ℕ × ℕ) : ℕ := p.1 + p.2

private def degF {L : Type} [Field L] (f : (ℕ × ℕ) →₀ L) : ℕ :=
  f.support.sup pdeg

private lemma degF_derivX_lt (f : (ℕ × ℕ) →₀ L) (hd : 0 < degF f) :
    degF (derivX L f) < degF f := by
  refine (Finset.sup_lt_iff hd).mpr (fun p hp => ?_)
  rw [Finsupp.mem_support_iff, derivX_apply] at hp
  have hne : f (p.1 + 1, p.2) ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
  have hle : pdeg (p.1 + 1, p.2) ≤ degF f := Finset.le_sup (Finsupp.mem_support_iff.mpr hne)
  unfold pdeg at hle ⊢
  omega

private lemma degF_derivD_lt (f : (ℕ × ℕ) →₀ L) (hd : 0 < degF f) :
    degF (derivD L f) < degF f := by
  refine (Finset.sup_lt_iff hd).mpr (fun p hp => ?_)
  rw [Finsupp.mem_support_iff, derivD_apply] at hp
  have hne : f (p.1, p.2 + 1) ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
  have hle : pdeg (p.1, p.2 + 1) ≤ degF f := Finset.le_sup (Finsupp.mem_support_iff.mpr hne)
  unfold pdeg at hle ⊢
  omega

private lemma ker_nfVal_eq_zero [CharZero L] {D : Type} [DivisionRing D] (Φ : W L →+* D) :
    ∀ n : ℕ, ∀ f : (ℕ × ℕ) →₀ L, degF f ≤ n → Φ (nfVal L f) = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hΦ
    by_contra hne
    have hzero : ∀ p ∈ f.support, p = (0, 0) := by
      intro p hp
      have hle : pdeg p ≤ 0 := le_trans (Finset.le_sup hp) hdeg
      unfold pdeg at hle
      rcases p with ⟨a, b⟩
      apply Prod.ext <;> dsimp at hle ⊢ <;> omega
    have hf0 : f = Finsupp.single (0, 0) (f (0, 0)) := by
      ext p
      by_cases hp : p = (0, 0)
      · subst hp; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hp).symm]
        by_contra hfp
        exact hp (hzero p (Finsupp.mem_support_iff.mpr hfp))
    have hc_ne : f (0, 0) ≠ 0 := by
      intro hc0
      apply hne
      rw [hf0, hc0, Finsupp.single_zero]
    have hval : nfVal L f = algebraMap L (W L) (f (0, 0)) := by
      nth_rw 1 [hf0]
      rw [nfVal_single, wmon_zero, mul_one]
    have h1 : (1 : D) = 0 := by
      have h1w : algebraMap L (W L) (f (0, 0) * (f (0, 0))⁻¹) = 1 := by
        rw [mul_inv_cancel₀ hc_ne, map_one]
      calc (1 : D) = Φ 1 := (map_one Φ).symm
        _ = Φ (algebraMap L (W L) (f (0, 0) * (f (0, 0))⁻¹)) := by rw [h1w]
        _ = Φ (algebraMap L (W L) (f (0, 0))) * Φ (algebraMap L (W L) (f (0, 0))⁻¹) := by
            rw [map_mul, map_mul]
        _ = 0 * Φ (algebraMap L (W L) (f (0, 0))⁻¹) := by rw [← hval, hΦ]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  | succ k ih =>
    intro f hdeg hΦ
    by_cases hd0 : degF f = 0
    · exact ih f (by omega) hΦ
    · have hpos : 0 < degF f := Nat.pos_of_ne_zero hd0
      have hdx0 : derivX L f = 0 := by
        have hlt := degF_derivX_lt L f hpos
        apply ih (derivX L f) (by omega)
        rw [nfVal_derivX, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
      have hdd0 : derivD L f = 0 := by
        have hlt := degF_derivD_lt L f hpos
        apply ih (derivD L f) (by omega)
        rw [nfVal_derivD, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
      by_contra hne
      have hnonempty : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      rcases Finset.exists_mem_eq_sup f.support hnonempty pdeg with ⟨p0, hp0_mem, hp0_deg⟩
      have hp0_pos : 0 < p0.1 + p0.2 := by change 0 < pdeg p0; rw [← hp0_deg]; exact hpos
      have hfp0_ne : f p0 ≠ 0 := Finsupp.mem_support_iff.mp hp0_mem
      by_cases ha : 0 < p0.1
      · have hval := congrArg (fun g : (ℕ × ℕ) →₀ L => g (p0.1 - 1, p0.2)) hdx0
        rw [derivX_apply, Finsupp.zero_apply] at hval
        have hpair : (p0.1 - 1 + 1, p0.2) = p0 := by
          rcases p0 with ⟨a, b⟩; exact Prod.ext (by dsimp at ha; omega) rfl
        rw [hpair] at hval
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hfp0_ne hval
      · have hb : 0 < p0.2 := by omega
        have hval := congrArg (fun g : (ℕ × ℕ) →₀ L => g (p0.1, p0.2 - 1)) hdd0
        rw [derivD_apply, Finsupp.zero_apply] at hval
        have hpair : (p0.1, p0.2 - 1 + 1) = p0 := by
          rcases p0 with ⟨a, b⟩; exact Prod.ext rfl (by dsimp at hb; omega)
        rw [hpair] at hval
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hfp0_ne hval

private theorem weyl1_injective [CharZero L] (D : Type) [DivisionRing D] (Φ : W L →+* D) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases nfVal_surjective L w with ⟨f, rfl⟩
  have hf0 : f = 0 := ker_nfVal_eq_zero L Φ (degF f) f le_rfl hw
  rw [hf0, nfVal_zero]

private def diffRep : W L →ₐ[L] Module.End L (Polynomial L) :=
  RingCon.liftₐ (ringConGen (WeylRel L 1))
    (FreeAlgebra.lift L (Sum.elim
      (fun _ => LinearMap.mulLeft L Polynomial.X)
      (fun _ => Polynomial.derivative))) <| by
    grw [RingCon.ringConGen_le]
    intro a b h
    cases h with
    | positions i j => fin_cases i; fin_cases j; rfl
    | derivatives i j => fin_cases i; fin_cases j; rfl
    | mixed i j =>
      fin_cases i; fin_cases j
      apply LinearMap.ext
      intro f
      simp [Module.End.mul_apply, LinearMap.mulLeft_apply, add_comm]

private lemma diffRep_wx (p : Polynomial L) : diffRep L (wx L) p = Polynomial.X * p := by
  have h : diffRep L (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))) =
      LinearMap.mulLeft L Polynomial.X := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (Polynomial L) => φ p) h

private lemma diffRep_wd (p : Polynomial L) : diffRep L (wd L) p = Polynomial.derivative p := by
  have h : diffRep L (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) =
      Polynomial.derivative := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (Polynomial L) => φ p) h

private lemma diffRep_alg (l : L) (p : Polynomial L) :
    diffRep L (algebraMap L (W L) l) p = l • p := by
  rw [AlgHom.commutes]
  rfl

private lemma diffRep_natCast (n : ℕ) (p : Polynomial L) :
    diffRep L (n : W L) p = (n : L) • p := by
  rw [← map_natCast (algebraMap L (W L)) n, diffRep_alg]

private lemma diffRep_mul (a b : W L) (p : Polynomial L) :
    diffRep L (a * b) p = diffRep L a (diffRep L b p) := by
  rw [map_mul, Module.End.mul_apply]

private lemma diffRep_add (a b : W L) (p : Polynomial L) :
    diffRep L (a + b) p = diffRep L a p + diffRep L b p := by
  rw [map_add, LinearMap.add_apply]

private lemma diffRep_sub (a b : W L) (p : Polynomial L) :
    diffRep L (a - b) p = diffRep L a p - diffRep L b p := by
  rw [map_sub, LinearMap.sub_apply]

private lemma diffRep_neg (a : W L) (p : Polynomial L) :
    diffRep L (-a) p = -(diffRep L a p) := by
  rw [map_neg, LinearMap.neg_apply]

private lemma diffRep_one (p : Polynomial L) : diffRep L 1 p = p := by
  rw [map_one]; rfl

/-! Part 2: Top-coefficient degree tracker for diffRep -/

private def HasTop {L : Type} [Field L] (p : Polynomial L) (d : ℕ) (a : L) : Prop :=
  p.coeff d = a ∧ ∀ m, d < m → p.coeff m = 0

private lemma hasTop_one : HasTop (1 : Polynomial L) 0 1 := by
  refine ⟨by simp, fun m hm => ?_⟩
  rw [Polynomial.coeff_one, if_neg (by omega)]

private lemma hasTop_weaken {p : Polynomial L} {d1 d2 : ℕ} {a : L}
    (h : HasTop p d1 a) (hlt : d1 < d2) : HasTop p d2 0 :=
  ⟨h.2 d2 hlt, fun m hm => h.2 m (lt_trans hlt hm)⟩

private lemma hasTop_add {p q : Polynomial L} {d : ℕ} {a b : L}
    (hp : HasTop p d a) (hq : HasTop q d b) : HasTop (p + q) d (a + b) :=
  ⟨by rw [Polynomial.coeff_add, hp.1, hq.1],
   fun m hm => by rw [Polynomial.coeff_add, hp.2 m hm, hq.2 m hm, add_zero]⟩

private lemma hasTop_sub {p q : Polynomial L} {d : ℕ} {a b : L}
    (hp : HasTop p d a) (hq : HasTop q d b) : HasTop (p - q) d (a - b) :=
  ⟨by rw [Polynomial.coeff_sub, hp.1, hq.1],
   fun m hm => by rw [Polynomial.coeff_sub, hp.2 m hm, hq.2 m hm, sub_zero]⟩

private lemma hasTop_neg {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) : HasTop (-p) d (-a) :=
  ⟨by rw [Polynomial.coeff_neg, hp.1],
   fun m hm => by rw [Polynomial.coeff_neg, hp.2 m hm, neg_zero]⟩

private lemma hasTop_smul {p : Polynomial L} {d : ℕ} {a : L} (c : L)
    (hp : HasTop p d a) : HasTop (c • p) d (c * a) :=
  ⟨by rw [Polynomial.coeff_smul, smul_eq_mul, hp.1],
   fun m hm => by rw [Polynomial.coeff_smul, smul_eq_mul, hp.2 m hm, mul_zero]⟩

private lemma hasTop_wx {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) : HasTop (diffRep L (wx L) p) (d + 1) a := by
  rw [diffRep_wx]
  refine ⟨by rw [Polynomial.coeff_X_mul, hp.1], fun m hm => ?_⟩
  cases m with
  | zero => omega
  | succ k =>
    rw [Polynomial.coeff_X_mul]
    exact hp.2 k (by omega)

private lemma hasTop_sA {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    HasTop (diffRep L (-(2 * wd L * wx L)) p) d (-((2 : L) * (a * ((d + 1 : ℕ) : L)))) := by
  rw [diffRep_neg, diffRep_mul, diffRep_mul, diffRep_wx, diffRep_wd,
      show (2 : W L) = ((2 : ℕ) : W L) by norm_num, diffRep_natCast]
  refine ⟨?_, fun m hm => ?_⟩
  · simp only [Polynomial.coeff_neg, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative, Polynomial.coeff_X_mul, hp.1, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
  · simp only [Polynomial.coeff_neg, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative, Polynomial.coeff_X_mul, hp.2 m hm, zero_mul, mul_zero, neg_zero]

private lemma hasTop_omA {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    HasTop (diffRep L (wx L + sA * sA - 1) p) (d + 1) a := by
  intro sA
  rw [diffRep_sub, diffRep_add, diffRep_mul, diffRep_one]
  have h1 : HasTop (diffRep L (wx L) p) (d + 1) a := hasTop_wx L hp
  have h2 : HasTop (diffRep L sA (diffRep L sA p)) (d + 1) 0 :=
    hasTop_weaken L (hasTop_sA L (hasTop_sA L hp)) (Nat.lt_succ_self d)
  have h3 : HasTop p (d + 1) 0 := hasTop_weaken L hp (Nat.lt_succ_self d)
  simpa only [add_zero, sub_zero] using hasTop_sub L (hasTop_add L h1 h2) h3

private lemma hasTop_omPA {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let omA := wx L + sA * sA - 1
    HasTop (diffRep L (omA + 2 * sA + 1) p) (d + 1) a := by
  intro sA omA
  rw [diffRep_add, diffRep_add, diffRep_mul, diffRep_one,
      show (2 : W L) = ((2 : ℕ) : W L) by norm_num, diffRep_natCast, Nat.cast_ofNat]
  have h1 : HasTop (diffRep L omA p) (d + 1) a := hasTop_omA L hp
  have h2 : HasTop ((2 : L) • diffRep L sA p) (d + 1) 0 :=
    hasTop_weaken L (hasTop_smul L (2 : L) (hasTop_sA L hp)) (Nat.lt_succ_self d)
  have h3 : HasTop p (d + 1) 0 := hasTop_weaken L hp (Nat.lt_succ_self d)
  simpa only [add_zero] using hasTop_add L (hasTop_add L h1 h2) h3

private lemma hasTop_omMA {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let omA := wx L + sA * sA - 1
    HasTop (diffRep L (omA - 2 * sA + 1) p) (d + 1) a := by
  intro sA omA
  rw [diffRep_add, diffRep_sub, diffRep_mul, diffRep_one,
      show (2 : W L) = ((2 : ℕ) : W L) by norm_num, diffRep_natCast, Nat.cast_ofNat]
  have h1 : HasTop (diffRep L omA p) (d + 1) a := hasTop_omA L hp
  have h2 : HasTop ((2 : L) • diffRep L sA p) (d + 1) 0 :=
    hasTop_weaken L (hasTop_smul L (2 : L) (hasTop_sA L hp)) (Nat.lt_succ_self d)
  have h3 : HasTop p (d + 1) 0 := hasTop_weaken L hp (Nat.lt_succ_self d)
  simpa only [sub_zero, add_zero] using hasTop_add L (hasTop_sub L h1 h2) h3

private lemma hasTop_om_sub_c (cL : L) {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let omA := wx L + sA * sA - 1
    let cA := algebraMap L (W L) cL
    HasTop (diffRep L (omA - cA) p) (d + 1) a := by
  intro sA omA cA
  rw [diffRep_sub, diffRep_alg]
  have h1 : HasTop (diffRep L omA p) (d + 1) a := hasTop_omA L hp
  have h2 : HasTop (cL • p) (d + 1) 0 :=
    hasTop_weaken L (hasTop_smul L cL hp) (Nat.lt_succ_self d)
  simpa only [sub_zero] using hasTop_sub L h1 h2

private lemma hasTop_omP_sub_c (cL : L) {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let omA := wx L + sA * sA - 1
    let omPA := omA + 2 * sA + 1
    let cA := algebraMap L (W L) cL
    HasTop (diffRep L (omPA - cA) p) (d + 1) a := by
  intro sA omA omPA cA
  rw [diffRep_sub, diffRep_alg]
  have h1 : HasTop (diffRep L omPA p) (d + 1) a := hasTop_omPA L hp
  have h2 : HasTop (cL • p) (d + 1) 0 :=
    hasTop_weaken L (hasTop_smul L cL hp) (Nat.lt_succ_self d)
  simpa only [sub_zero] using hasTop_sub L h1 h2

private lemma hasTop_qA (cL zL : L) {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let cA := algebraMap L (W L) cL
    let zA := algebraMap L (W L) zL
    let omA := wx L + sA * sA - 1
    let qA := zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA
    HasTop (diffRep L qA p) (d + 2) a := by
  intro sA cA zA omA qA
  have h2cast : (2 : W L) = ((2 : ℕ) : W L) := by norm_num
  have h3cast : (3 : W L) = ((3 : ℕ) : W L) := by norm_num
  have h_z : HasTop (diffRep L zA p) (d + 2) 0 := by
    rw [diffRep_alg]
    exact hasTop_weaken L (hasTop_smul L zL hp) (by omega)
  have h_om2 : HasTop (diffRep L (omA * omA) p) (d + 2) a := by
    rw [diffRep_mul]
    exact hasTop_omA L (hasTop_omA L hp)
  have h_2com : HasTop (diffRep L (2 * cA * omA) p) (d + 2) 0 := by
    rw [diffRep_mul, diffRep_mul, h2cast, diffRep_natCast, diffRep_alg]
    exact hasTop_weaken L (hasTop_smul L (2 : L) (hasTop_smul L cL (hasTop_omA L hp))) (by omega)
  have h_om : HasTop (diffRep L omA p) (d + 2) 0 :=
    hasTop_weaken L (hasTop_omA L hp) (by omega)
  have h_3c : HasTop (diffRep L (3 * cA) p) (d + 2) 0 := by
    rw [diffRep_mul, h3cast, diffRep_natCast, diffRep_alg]
    exact hasTop_weaken L (hasTop_smul L (3 : L) (hasTop_smul L cL hp)) (by omega)
  have h_2oms : HasTop (diffRep L (2 * (omA - cA) * sA) p) (d + 2) 0 := by
    rw [diffRep_mul, diffRep_mul, h2cast, diffRep_natCast]
    exact hasTop_weaken L
      (hasTop_smul L (2 : L) (hasTop_om_sub_c L cL (hasTop_sA L hp))) (by omega)
  dsimp only [qA]
  rw [diffRep_sub, diffRep_sub, diffRep_add, diffRep_sub, diffRep_add]
  have hcomb := hasTop_sub L (hasTop_sub L (hasTop_add L (hasTop_sub L
    (hasTop_add L h_z h_om2) h_2com) h_om) h_3c) h_2oms
  simpa only [zero_add, sub_zero, add_zero] using hcomb

private lemma hasTop_q4A (cL zL : L) {p : Polynomial L} {d : ℕ} {a : L}
    (hp : HasTop p d a) :
    let sA := -(2 * wd L * wx L)
    let cA := algebraMap L (W L) cL
    let zA := algebraMap L (W L) zL
    let omA := wx L + sA * sA - 1
    let qA := zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA
    HasTop (diffRep L (qA + 4 * wx L) p) (d + 2) a := by
  intro sA cA zA omA qA
  have h4cast : (4 : W L) = ((4 : ℕ) : W L) := by norm_num
  rw [diffRep_add, diffRep_mul, h4cast, diffRep_natCast, Nat.cast_ofNat]
  have h1 : HasTop (diffRep L qA p) (d + 2) a := hasTop_qA L cL zL hp
  have h2 : HasTop ((4 : L) • diffRep L (wx L) p) (d + 2) 0 :=
    hasTop_weaken L (hasTop_smul L (4 : L) (hasTop_wx L hp)) (by omega)
  simpa only [add_zero] using hasTop_add L h1 h2

private lemma wx_ne_zero : wx L ≠ 0 := by
  intro h0
  have h1 : HasTop (diffRep L (wx L) 1) 1 1 := hasTop_wx L (hasTop_one L)
  have hcoeff : (diffRep L (wx L) 1).coeff 1 = 1 := h1.1
  rw [h0, map_zero, LinearMap.zero_apply, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

private lemma qA_ne_zero (cL zL : L) :
    let sA := -(2 * wd L * wx L)
    let cA := algebraMap L (W L) cL
    let zA := algebraMap L (W L) zL
    let omA := wx L + sA * sA - 1
    zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA ≠ 0 := by
  intro sA cA zA omA h0
  have h1 : HasTop (diffRep L
      (zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA) 1) 2 1 :=
    hasTop_qA L cL zL (hasTop_one L)
  have hcoeff := h1.1
  rw [h0, map_zero, LinearMap.zero_apply, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

private lemma rhsA_ne_zero (cL zL : L) :
    let sA := -(2 * wd L * wx L)
    let cA := algebraMap L (W L) cL
    let zA := algebraMap L (W L) zL
    let omA := wx L + sA * sA - 1
    let omPA := omA + 2 * sA + 1
    let omMA := omA - 2 * sA + 1
    let qA := zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA
    let q4A := qA + 4 * wx L
    (qA - omMA * (omA - cA) + (omA - cA) * omPA) * q4A + 4 * (omPA - cA) * wx L * (omA - cA) ≠ 0 := by
  intro sA cA zA omA omPA omMA qA q4A h0
  have hp1 : HasTop (diffRep L q4A 1) 2 1 := hasTop_q4A L cL zL (hasTop_one L)
  have ht1 : HasTop (diffRep L qA (diffRep L q4A 1)) 4 1 := hasTop_qA L cL zL hp1
  have ht2 : HasTop (diffRep L (omMA * (omA - cA)) (diffRep L q4A 1)) 4 1 := by
    rw [diffRep_mul]
    exact hasTop_omMA L (hasTop_om_sub_c L cL hp1)
  have ht3 : HasTop (diffRep L ((omA - cA) * omPA) (diffRep L q4A 1)) 4 1 := by
    rw [diffRep_mul]
    exact hasTop_om_sub_c L cL (hasTop_omPA L hp1)
  have hleft : HasTop (diffRep L ((qA - omMA * (omA - cA) + (omA - cA) * omPA) * q4A) 1) 4 1 := by
    rw [diffRep_mul, diffRep_add, diffRep_sub]
    have hc := hasTop_add L (hasTop_sub L ht1 ht2) ht3
    simpa only [sub_self, zero_add] using hc
  have hright : HasTop (diffRep L (4 * (omPA - cA) * wx L * (omA - cA)) 1) 4 0 := by
    have h4cast : (4 : W L) = ((4 : ℕ) : W L) := by norm_num
    rw [diffRep_mul, diffRep_mul, diffRep_mul, h4cast, diffRep_natCast]
    have ha := hasTop_om_sub_c L cL (hasTop_one L)
    have hb := hasTop_wx L ha
    have hc := hasTop_omP_sub_c L cL hb
    exact hasTop_weaken L (hasTop_smul L (4 : L) hc) (by omega)
  have hsum : HasTop (diffRep L
      ((qA - omMA * (omA - cA) + (omA - cA) * omPA) * q4A + 4 * (omPA - cA) * wx L * (omA - cA)) 1)
      4 1 := by
    rw [diffRep_add]
    simpa only [add_zero] using hasTop_add L hleft hright
  have hcoeff := hsum.1
  rw [h0, map_zero, LinearMap.zero_apply, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

end Weyl1

/-! Part 3: Core algebraic identities in W1 for the endomorphism sigma -/

private lemma sigma_identities
    {W1 : Type} [DivisionRing W1] [CharZero W1]
    (x1 d1 cW zW sW omW omP omM qW q4W s1 x1' : W1)
    (hd1x1 : d1 * x1 = x1 * d1 + 1)
    (hc_comm : ∀ y : W1, cW * y = y * cW)
    (hz_comm : ∀ y : W1, zW * y = y * zW)
    (hsW_def : sW = -(2 * d1 * x1))
    (homW_def : omW = x1 + sW * sW - 1)
    (homP_def : omP = omW + 2 * sW + 1)
    (homM_def : omM = omW - 2 * sW + 1)
    (hqW_def : qW = zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW)
    (hq4W_def : q4W = qW + 4 * x1)
    (hs1_def : s1 = sW + 1 - 2 * x1 * qW⁻¹ * (omW - cW))
    (hx1'_def : x1' = omP - s1 * s1 + 1)
    (hx1 : x1 ≠ 0) (hqW : qW ≠ 0) :
    x1' * s1 = s1 * x1' + 2 * x1' ∧
    qW * x1⁻¹ * x1' * q4W =
      (qW - omM * (omW - cW) + (omW - cW) * omP) * q4W + 4 * (omP - cW) * x1 * (omW - cW) := by
  have h2_ne : (2 : W1) ≠ 0 := two_ne_zero
  have hsx1 : sW * x1 = x1 * sW - 2 * x1 := by
    rw [hsW_def]
    calc
      -(2 * d1 * x1) * x1 = -2 * (d1 * x1) * x1 := by noncomm_ring
      _ = -2 * (x1 * d1 + 1) * x1 := by rw [hd1x1]
      _ = x1 * -(2 * d1 * x1) - 2 * x1 := by noncomm_ring
  have hx1s : x1 * sW = sW * x1 + 2 * x1 := by
    rw [hsx1]; abel
  have hom_s : omW * sW - sW * omW = 2 * x1 := by
    calc
      omW * sW - sW * omW = (x1 + sW * sW - 1) * sW - sW * (x1 + sW * sW - 1) := by rw [homW_def]
      _ = x1 * sW - sW * x1 := by noncomm_ring
      _ = 2 * x1 := by rw [hx1s]; abel
  have hx1_om : x1 * omW = (omW + 4 * sW + 4) * x1 := by
    have hx1s2 : x1 * (sW * sW) = (sW * sW + 4 * sW + 4) * x1 := by
      calc
        x1 * (sW * sW) = (x1 * sW) * sW := by rw [← mul_assoc]
        _ = (sW * x1 + 2 * x1) * sW := by rw [hx1s]
        _ = sW * (x1 * sW) + 2 * (x1 * sW) := by noncomm_ring
        _ = sW * (sW * x1 + 2 * x1) + 2 * (sW * x1 + 2 * x1) := by rw [hx1s]
        _ = (sW * sW + 4 * sW + 4) * x1 := by noncomm_ring
    calc
      x1 * omW = x1 * (x1 + sW * sW - 1) := by rw [homW_def]
      _ = x1 * x1 + x1 * (sW * sW) - x1 := by noncomm_ring
      _ = x1 * x1 + (sW * sW + 4 * sW + 4) * x1 - x1 := by rw [hx1s2]
      _ = (x1 + sW * sW - 1 + 4 * sW + 4) * x1 := by noncomm_ring
      _ = (omW + 4 * sW + 4) * x1 := by rw [← homW_def]
  have hx1_om1 : x1 * (omW - 1) = (omW + 4 * sW + 3) * x1 := by
    calc
      x1 * (omW - 1) = x1 * omW - x1 := by noncomm_ring
      _ = (omW + 4 * sW + 4) * x1 - x1 := by rw [hx1_om]
      _ = (omW + 4 * sW + 3) * x1 := by noncomm_ring
  have homP_x1 : omP * x1 = x1 * omM := by
    have hs2x1 : sW * sW * x1 = x1 * (sW * sW - 4 * sW + 4) := by
      calc
        sW * sW * x1 = sW * (sW * x1) := by rw [mul_assoc]
        _ = sW * (x1 * sW - 2 * x1) := by rw [hsx1]
        _ = (sW * x1) * sW - 2 * (sW * x1) := by noncomm_ring
        _ = (x1 * sW - 2 * x1) * sW - 2 * (x1 * sW - 2 * x1) := by rw [hsx1]
        _ = x1 * (sW * sW - 4 * sW + 4) := by noncomm_ring
    calc
      omP * x1 = (x1 + sW * sW - 1 + 2 * sW + 1) * x1 := by rw [homP_def, homW_def]
      _ = x1 * x1 + sW * sW * x1 + 2 * (sW * x1) := by noncomm_ring
      _ = x1 * x1 + x1 * (sW * sW - 4 * sW + 4) + 2 * (x1 * sW - 2 * x1) := by rw [hs2x1, hsx1]
      _ = x1 * (x1 + sW * sW - 1 - 2 * sW + 1) := by noncomm_ring
      _ = x1 * omM := by rw [← homW_def, ← homM_def]
  have hq_om : qW * omW - omW * qW = 4 * (omW - cW) * x1 := by
    have hc_om : cW * omW = omW * cW := hc_comm omW
    have hz_om : zW * omW = omW * zW := hz_comm omW
    calc
      qW * omW - omW * qW
          = (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) * omW -
            omW * (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) := by
        rw [hqW_def]
      _ = (zW * omW - omW * zW) - 2 * (cW * omW - omW * cW) * omW -
            3 * (cW * omW - omW * cW) + 2 * omW * (omW * sW) - 2 * (omW * cW) * sW -
            2 * omW * (sW * omW) + 2 * (cW * sW) * omW := by noncomm_ring
      _ = 2 * omW * (omW * sW) - 2 * (omW * cW) * sW -
            2 * omW * (sW * omW) + 2 * (cW * sW) * omW := by
          rw [hz_om, hc_om, sub_self]; noncomm_ring
      _ = 2 * omW * (omW * sW) - 2 * (cW * omW) * sW -
            2 * omW * (sW * omW) + 2 * (cW * sW) * omW := by rw [hc_om]
      _ = 2 * (omW - cW) * (omW * sW - sW * omW) := by noncomm_ring
      _ = 2 * (omW - cW) * (2 * x1) := by rw [hom_s]
      _ = 4 * (omW - cW) * x1 := by noncomm_ring
  have hq_om1 : qW * (omW - 1) - (omW - 1) * qW = 4 * (omW - cW) * x1 := by
    calc
      qW * (omW - 1) - (omW - 1) * qW = qW * omW - omW * qW := by noncomm_ring
      _ = 4 * (omW - cW) * x1 := hq_om
  have hq_om_c : qW * (omW - cW) = (omW - cW) * q4W := by
    have hc_q : cW * qW = qW * cW := hc_comm qW
    have hdiff : qW * (omW - cW) - (omW - cW) * qW = 4 * (omW - cW) * x1 := by
      calc
        qW * (omW - cW) - (omW - cW) * qW = (qW * omW - omW * qW) + (cW * qW - qW * cW) := by
          noncomm_ring
        _ = 4 * (omW - cW) * x1 := by rw [hq_om, hc_q, sub_self, add_zero]
    calc
      qW * (omW - cW) = (omW - cW) * qW + 4 * (omW - cW) * x1 := by rw [← hdiff]; abel
      _ = (omW - cW) * (qW + 4 * x1) := by noncomm_ring
      _ = (omW - cW) * q4W := by rw [← hq4W_def]
  have hqinv_om_c : qW⁻¹ * (omW - cW) * q4W = omW - cW := by
    calc
      qW⁻¹ * (omW - cW) * q4W = qW⁻¹ * ((omW - cW) * q4W) := by rw [mul_assoc]
      _ = qW⁻¹ * (qW * (omW - cW)) := by rw [← hq_om_c]
      _ = omW - cW := inv_mul_cancel_left₀ hqW (omW - cW)
  have hq_s : qW * sW - sW * qW = (4 * omW - 4 * cW + 4 * sW + 2) * x1 := by
    have hc_s : cW * sW = sW * cW := hc_comm sW
    have hz_s : zW * sW = sW * zW := hz_comm sW
    have hom2_s : omW * omW * sW - sW * (omW * omW) = (4 * omW + 8 * sW + 8) * x1 := by
      calc
        omW * omW * sW - sW * (omW * omW)
            = omW * (omW * sW - sW * omW) + (omW * sW - sW * omW) * omW := by noncomm_ring
        _ = omW * (2 * x1) + (2 * x1) * omW := by rw [hom_s]
        _ = 2 * omW * x1 + 2 * (x1 * omW) := by noncomm_ring
        _ = 2 * omW * x1 + 2 * ((omW + 4 * sW + 4) * x1) := by rw [hx1_om]
        _ = (4 * omW + 8 * sW + 8) * x1 := by noncomm_ring
    have homs_s : -2 * (omW - cW) * sW * sW + sW * (2 * (omW - cW) * sW) = -(4 * (sW + 2) * x1) := by
      calc
        -2 * (omW - cW) * sW * sW + sW * (2 * (omW - cW) * sW)
            = -2 * (omW * sW - sW * omW) * sW + 2 * (cW * sW - sW * cW) * sW := by noncomm_ring
        _ = -2 * (2 * x1) * sW := by rw [hom_s, hc_s, sub_self]; noncomm_ring
        _ = -4 * (x1 * sW) := by noncomm_ring
        _ = -4 * (sW * x1 + 2 * x1) := by rw [hx1s]
        _ = -(4 * (sW + 2) * x1) := by noncomm_ring
    calc
      qW * sW - sW * qW
          = (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) * sW -
            sW * (zW + omW * omW - 2 * cW * omW + omW - 3 * cW - 2 * (omW - cW) * sW) := by
        rw [hqW_def]
      _ = (zW * sW - sW * zW) + (omW * omW * sW - sW * (omW * omW)) -
            2 * cW * (omW * sW - sW * omW) - 2 * (cW * sW - sW * cW) * omW +
            (omW * sW - sW * omW) - 3 * (cW * sW - sW * cW) +
            (-2 * (omW - cW) * sW * sW + sW * (2 * (omW - cW) * sW)) := by noncomm_ring
      _ = (4 * omW + 8 * sW + 8) * x1 - 2 * cW * (2 * x1) + 2 * x1 + -(4 * (sW + 2) * x1) := by
        rw [hz_s, hc_s, sub_self, hom2_s, hom_s, homs_s]; noncomm_ring
      _ = (4 * omW - 4 * cW + 4 * sW + 2) * x1 := by noncomm_ring
  have hq_omM : qW * omM = omM * qW - 4 * (omP - cW) * x1 := by
    have hdiff : qW * omM - omM * qW = -(4 * (omP - cW) * x1) := by
      calc
        qW * omM - omM * qW = qW * (omW - 2 * sW + 1) - (omW - 2 * sW + 1) * qW := by rw [homM_def]
        _ = (qW * omW - omW * qW) - 2 * (qW * sW - sW * qW) := by noncomm_ring
        _ = 4 * (omW - cW) * x1 - 2 * ((4 * omW - 4 * cW + 4 * sW + 2) * x1) := by
          rw [hq_om, hq_s]
        _ = -(4 * (omW + 2 * sW + 1 - cW) * x1) := by noncomm_ring
        _ = -(4 * (omP - cW) * x1) := by rw [← homP_def]
    calc
      qW * omM = omM * qW + (qW * omM - omM * qW) := by abel
      _ = omM * qW + -(4 * (omP - cW) * x1) := by rw [hdiff]
      _ = omM * qW - 4 * (omP - cW) * x1 := by abel
  set R : W1 := 2 * x1 * qW⁻¹ * (omW - cW) with hR_def
  have hR_sq : 2 * R * R = (omW + 4 * sW + 3) * R - R * (omW - 1) := by
    have hqinv : (omW - 1) * qW⁻¹ - qW⁻¹ * (omW - 1) = 4 * qW⁻¹ * (omW - cW) * x1 * qW⁻¹ := by
      have h1 : qW⁻¹ * (qW * (omW - 1) - (omW - 1) * qW) * qW⁻¹ =
          (omW - 1) * qW⁻¹ - qW⁻¹ * (omW - 1) := by
        rw [mul_sub, sub_mul, ← mul_assoc qW⁻¹ qW (omW - 1), inv_mul_cancel₀ hqW, one_mul,
            mul_assoc qW⁻¹ ((omW - 1) * qW) qW⁻¹, mul_assoc (omW - 1) qW qW⁻¹,
            mul_inv_cancel₀ hqW, mul_one]
      rw [← h1, hq_om1]
      noncomm_ring
    have hom1_c : (omW - 1) * (omW - cW) = (omW - cW) * (omW - 1) := by
      have hc_om : cW * omW = omW * cW := hc_comm omW
      calc
        (omW - 1) * (omW - cW) = omW * omW - omW * cW - omW + cW := by noncomm_ring
        _ = omW * omW - cW * omW - omW + cW := by rw [hc_om]
        _ = (omW - cW) * (omW - 1) := by noncomm_ring
    calc
      2 * R * R
          = 2 * x1 * (4 * qW⁻¹ * (omW - cW) * x1 * qW⁻¹) * (omW - cW) := by
        rw [hR_def]; noncomm_ring
      _ = 2 * x1 * ((omW - 1) * qW⁻¹ - qW⁻¹ * (omW - 1)) * (omW - cW) := by rw [← hqinv]
      _ = 2 * (x1 * (omW - 1)) * qW⁻¹ * (omW - cW) -
          2 * x1 * qW⁻¹ * ((omW - 1) * (omW - cW)) := by noncomm_ring
      _ = 2 * ((omW + 4 * sW + 3) * x1) * qW⁻¹ * (omW - cW) -
          2 * x1 * qW⁻¹ * ((omW - cW) * (omW - 1)) := by rw [hx1_om1, hom1_c]
      _ = (omW + 4 * sW + 3) * R - R * (omW - 1) := by rw [hR_def]; noncomm_ring
  have homP_s : omP * sW - sW * omP = 2 * x1 := by
    calc
      omP * sW - sW * omP = (omW + 2 * sW + 1) * sW - sW * (omW + 2 * sW + 1) := by rw [homP_def]
      _ = omW * sW - sW * omW := by noncomm_ring
      _ = 2 * x1 := hom_s
  have h2x1'_eq : omP * s1 - s1 * omP = 2 * x1' := by
    have hs1_R : s1 = sW + 1 - R := hs1_def
    have hbase : omP - (sW + 1) * (sW + 1) + 1 = x1 := by
      rw [homP_def, homW_def]; noncomm_ring
    have hdiff : (omP * s1 - s1 * omP) - 2 * x1' = 0 := by
      calc
        (omP * s1 - s1 * omP) - 2 * x1'
            = (omP * sW - sW * omP) - omP * R + R * omP -
              2 * (omP - (sW + 1 - R) * (sW + 1 - R) + 1) := by
          rw [hx1'_def, hs1_R]; noncomm_ring
        _ = 2 * x1 - omP * R + R * omP - 2 * (omP - (sW + 1) * (sW + 1) + 1) -
            2 * (sW + 1) * R - 2 * R * (sW + 1) + 2 * R * R := by rw [homP_s]; noncomm_ring
        _ = -(omP + 2 * sW + 2) * R + R * (omP - 2 * sW - 2) + 2 * R * R := by
          rw [hbase]; noncomm_ring
        _ = -((omW + 4 * sW + 3) * R - R * (omW - 1)) + 2 * R * R := by
          rw [homP_def]; noncomm_ring
        _ = 0 := by rw [hR_sq]; abel
    exact sub_eq_zero.mp hdiff
  have hx1'_s1 : x1' * s1 = s1 * x1' + 2 * x1' := by
    have h1 : x1' * s1 - s1 * x1' = omP * s1 - s1 * omP := by
      rw [hx1'_def]; noncomm_ring
    calc
      x1' * s1 = s1 * x1' + (x1' * s1 - s1 * x1') := by abel
      _ = s1 * x1' + 2 * x1' := by rw [h1, h2x1'_eq]
  have hclear : qW * x1⁻¹ * x1' * q4W =
      (qW - omM * (omW - cW) + (omW - cW) * omP) * q4W + 4 * (omP - cW) * x1 * (omW - cW) := by
    have h2x1'_lin : 2 * x1' = 2 * (x1 * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP)) := by
      calc
        2 * x1' = omP * s1 - s1 * omP := h2x1'_eq.symm
        _ = (omP * sW - sW * omP) - 2 * (omP * x1) * qW⁻¹ * (omW - cW) +
            2 * x1 * qW⁻¹ * (omW - cW) * omP := by rw [hs1_def, hR_def]; noncomm_ring
        _ = 2 * x1 - 2 * (x1 * omM) * qW⁻¹ * (omW - cW) +
            2 * x1 * qW⁻¹ * (omW - cW) * omP := by rw [homP_s, homP_x1]
        _ = 2 * (x1 * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP)) := by noncomm_ring
    have hx1'_lin : x1' = x1 * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP) :=
      mul_left_cancel₀ h2_ne h2x1'_lin
    have hmid : qW * (omM * qW⁻¹ * (omW - cW)) * q4W =
        omM * (omW - cW) * q4W - 4 * (omP - cW) * x1 * (omW - cW) := by
      calc
        qW * (omM * qW⁻¹ * (omW - cW)) * q4W
            = (qW * omM) * qW⁻¹ * (omW - cW) * q4W := by simp only [mul_assoc]
        _ = (omM * qW - 4 * (omP - cW) * x1) * qW⁻¹ * (omW - cW) * q4W := by rw [hq_omM]
        _ = omM * (qW * qW⁻¹) * (omW - cW) * q4W -
            4 * (omP - cW) * x1 * (qW⁻¹ * (omW - cW) * q4W) := by noncomm_ring
        _ = omM * (omW - cW) * q4W - 4 * (omP - cW) * x1 * (omW - cW) := by
          rw [mul_inv_cancel₀ hqW, mul_one, hqinv_om_c]
    have hthird : qW * (qW⁻¹ * (omW - cW) * omP) * q4W = (omW - cW) * omP * q4W := by
      calc
        qW * (qW⁻¹ * (omW - cW) * omP) * q4W
            = (qW * qW⁻¹) * (omW - cW) * omP * q4W := by simp only [mul_assoc]
        _ = (omW - cW) * omP * q4W := by rw [mul_inv_cancel₀ hqW, one_mul]
    calc
      qW * x1⁻¹ * x1' * q4W
          = qW * (x1⁻¹ * x1) * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP) * q4W := by
        rw [hx1'_lin]; simp only [mul_assoc]
      _ = qW * (1 - omM * qW⁻¹ * (omW - cW) + qW⁻¹ * (omW - cW) * omP) * q4W := by
        rw [inv_mul_cancel₀ hx1, mul_one]
      _ = qW * q4W - qW * (omM * qW⁻¹ * (omW - cW)) * q4W +
          qW * (qW⁻¹ * (omW - cW) * omP) * q4W := by noncomm_ring
      _ = qW * q4W - (omM * (omW - cW) * q4W - 4 * (omP - cW) * x1 * (omW - cW)) +
          (omW - cW) * omP * q4W := by rw [hmid, hthird]
      _ = (qW - omM * (omW - cW) + (omW - cW) * omP) * q4W + 4 * (omP - cW) * x1 * (omW - cW) := by
        noncomm_ring
  exact ⟨hx1'_s1, hclear⟩

theorem h2_proof : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro K _ _ _ L W1 _ _ g1 hg1 qW1 x1 d1 sW cW zW omW qW s1
  have _ : CharZero L := charZero_fractionRing_mvPolynomial K 2
  have _ : CharZero W1 := charZero_of_injective_algebraMap (algebraMap L W1).injective
  have h2_ne : (2 : W1) ≠ 0 := two_ne_zero
  set cL : L := algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 0)
  set zL : L := algebraMap (MvPolynomial (Fin 2) K) L (MvPolynomial.X 1)
  set wxA := wx L
  set wdA := wd L
  set sA := -(2 * wdA * wxA)
  set cA := algebraMap L (WeylAlgebra L 1) cL
  set zA := algebraMap L (WeylAlgebra L 1) zL
  set omA := wxA + sA * sA - 1
  set omPA := omA + 2 * sA + 1
  set omMA := omA - 2 * sA + 1
  set qA := zA + omA * omA - 2 * cA * omA + omA - 3 * cA - 2 * (omA - cA) * sA
  set q4A := qA + 4 * wxA
  set rhsA := (qA - omMA * (omA - cA) + (omA - cA) * omPA) * q4A +
    4 * (omPA - cA) * wxA * (omA - cA)
  have hg1_wx : g1 wxA = x1 := rfl
  have hg1_wd : g1 wdA = d1 := rfl
  have hg1_cA : g1 cA = cW := g1.commutes cL
  have hg1_zA : g1 zA = zW := g1.commutes zL
  have hg1_sA : g1 sA = sW := by
    simp only [sA, sW, map_neg, map_mul, map_ofNat, hg1_wd, hg1_wx]
  have hg1_omA : g1 omA = omW := by
    simp only [omA, omW, map_sub, map_add, map_mul, map_one, hg1_wx, hg1_sA]
  have hg1_qA : g1 qA = qW := by
    simp only [qA, qW, map_add, map_sub, map_mul, map_ofNat, hg1_zA, hg1_omA, hg1_cA, hg1_sA]
  have hx1_ne : x1 ≠ 0 := by
    rw [← hg1_wx]
    exact map_ne_zero_of_inj hg1.1 (wx_ne_zero L)
  have hqW_ne : qW ≠ 0 := by
    rw [← hg1_qA]
    exact map_ne_zero_of_inj hg1.1 (qA_ne_zero L cL zL)
  have hrhs_ne : g1 rhsA ≠ 0 :=
    map_ne_zero_of_inj hg1.1 (rhsA_ne_zero L cL zL)
  have hd1x1 : d1 * x1 = x1 * d1 + 1 := by
    change g1 (wd L) * g1 (wx L) = g1 (wx L) * g1 (wd L) + 1
    have h := congrArg g1 (rel_d_x L)
    simpa only [map_mul, map_add, map_one] using h
  have hc_comm : ∀ y : W1, cW * y = y * cW := fun y => Algebra.commutes cL y
  have hz_comm : ∀ y : W1, zW * y = y * zW := fun y => Algebra.commutes zL y
  set x1' : W1 := (omW + 2 * sW + 1) - s1 * s1 + 1
  rcases sigma_identities x1 d1 cW zW sW omW (omW + 2 * sW + 1) (omW - 2 * sW + 1)
      qW (qW + 4 * x1) s1 x1' hd1x1 hc_comm hz_comm rfl rfl rfl rfl rfl rfl rfl rfl
      hx1_ne hqW_ne with ⟨hx1'_s1, hclear⟩
  have hclear' : qW * x1⁻¹ * x1' * (qW + 4 * x1) = g1 rhsA := by
    rw [hclear]
    simp only [rhsA, q4A, omPA, omMA, map_add, map_sub, map_mul, map_one, map_ofNat,
      hg1_qA, hg1_omA, hg1_cA, hg1_sA, hg1_wx]
  have hx1'_ne : x1' ≠ 0 := by
    intro h0
    apply hrhs_ne
    rw [← hclear', h0, mul_zero, zero_mul]
  set d1' : W1 := -((2 : W1)⁻¹ * s1 * x1'⁻¹)
  have hd1'x1' : d1' * x1' = x1' * d1' + 1 := by
    have h2inv_comm : (2 : W1)⁻¹ * x1' = x1' * (2 : W1)⁻¹ := by
      have h2x : (2 : W1) * x1' = x1' * 2 := by noncomm_ring
      apply mul_left_cancel₀ h2_ne
      rw [← mul_assoc (2 : W1) (2 : W1)⁻¹ x1', mul_inv_cancel₀ h2_ne, one_mul,
          ← mul_assoc (2 : W1) x1' (2 : W1)⁻¹, h2x, mul_assoc x1' (2 : W1) (2 : W1)⁻¹,
          mul_inv_cancel₀ h2_ne, mul_one]
    have hx1's1inv : x1' * s1 * x1'⁻¹ = s1 + 2 := by
      calc
        x1' * s1 * x1'⁻¹ = (s1 * x1' + 2 * x1') * x1'⁻¹ := by rw [hx1'_s1]
        _ = s1 * (x1' * x1'⁻¹) + 2 * (x1' * x1'⁻¹) := by noncomm_ring
        _ = s1 + 2 := by rw [mul_inv_cancel₀ hx1'_ne, mul_one, mul_one]
    calc
      d1' * x1' = -((2 : W1)⁻¹ * s1 * (x1'⁻¹ * x1')) := by
        dsimp only [d1']; rw [neg_mul]; simp only [mul_assoc]
      _ = -((2 : W1)⁻¹ * s1) := by rw [inv_mul_cancel₀ hx1'_ne, mul_one]
      _ = -((2 : W1)⁻¹ * (s1 + 2)) + (2 : W1)⁻¹ * 2 := by noncomm_ring
      _ = -((2 : W1)⁻¹ * (x1' * s1 * x1'⁻¹)) + 1 := by rw [hx1's1inv, inv_mul_cancel₀ h2_ne]
      _ = x1' * d1' + 1 := by
        dsimp only [d1']
        rw [mul_neg, ← mul_assoc (2 : W1)⁻¹, ← mul_assoc (2 : W1)⁻¹, h2inv_comm]
        simp only [mul_assoc]
  let Φ : WeylAlgebra L 1 →ₐ[L] W1 :=
    RingCon.liftₐ (ringConGen (WeylRel L 1))
      (FreeAlgebra.lift L (Sum.elim (fun _ => x1') (fun _ => d1'))) <| by
      grw [RingCon.ringConGen_le]
      intro a b hr
      cases hr with
      | positions i j => fin_cases i; fin_cases j; simp
      | derivatives i j => fin_cases i; fin_cases j; simp
      | mixed i j =>
        fin_cases i; fin_cases j
        change FreeAlgebra.lift L (Sum.elim (fun _ => x1') (fun _ => d1')) _ =
          FreeAlgebra.lift L (Sum.elim (fun _ => x1') (fun _ => d1')) _
        simpa only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply,
          Sum.elim_inl, Sum.elim_inr, ↓reduceIte] using hd1'x1'
  have hΦ_wx : Φ wxA = x1' := by
    change RingCon.liftₐ (ringConGen (WeylRel L 1))
      (FreeAlgebra.lift L (Sum.elim (fun _ => x1') (fun _ => d1'))) _
      (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))) = x1'
    simp
  have hΦ_wd : Φ wdA = d1' := by
    change RingCon.liftₐ (ringConGen (WeylRel L 1))
      (FreeAlgebra.lift L (Sum.elim (fun _ => x1') (fun _ => d1'))) _
      (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) = d1'
    simp
  have hΦ_inj : Function.Injective Φ.toRingHom := weyl1_injective L W1 Φ.toRingHom
  rcases exists_ringHom_of_isFractionEmbedding_inj hg1 hΦ_inj with ⟨σ, hσ⟩
  refine ⟨σ, hx1_ne, hqW_ne, ?_, ?_, ?_⟩
  · intro l
    nth_rw 1 [← g1.commutes l]
    change σ (g1.toRingHom (algebraMap L (WeylAlgebra L 1) l)) = algebraMap L W1 l
    rw [hσ]
    exact Φ.commutes l
  · rw [← hg1_sA]
    change σ (g1.toRingHom sA) = s1
    rw [hσ]
    change Φ (-(2 * wdA * wxA)) = s1
    rw [map_neg, map_mul, map_mul, map_ofNat, hΦ_wd, hΦ_wx]
    dsimp only [d1']
    rw [mul_neg, neg_mul, neg_neg]
    calc
      2 * ((2 : W1)⁻¹ * s1 * x1'⁻¹) * x1'
          = (2 * (2 : W1)⁻¹) * s1 * (x1'⁻¹ * x1') := by simp only [mul_assoc]
      _ = s1 := by rw [mul_inv_cancel₀ h2_ne, one_mul, inv_mul_cancel₀ hx1'_ne, mul_one]
  · rw [← hg1_wx]
    change σ (g1.toRingHom wxA) = x1'
    rw [hσ]
    exact hΦ_wx

end

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H2.h2_proof
