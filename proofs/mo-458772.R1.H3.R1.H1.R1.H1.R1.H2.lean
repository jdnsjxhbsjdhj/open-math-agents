import OMAReductions.R_mo_458772_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1.H2` (Affine rigidity of prime-order
automorphisms stabilizing an Euler rational subfield `ℂ(h)`).

Using the skew polynomial subring `inHx h x = ℂ(h)[x; σ]` inside `D`, we prove:
1. Degree and leading-coefficient uniqueness (`hasDeg_unique`) and multiplicativity
   (`hasDeg_mul`), with shift action `x^k * c * (x^k)⁻¹`.
2. Left Ore condition in `inHx h x` via right Euclidean division on `x`-degree.
3. From `g h * g x = g x * (g h + 1)`, two left-Ore common multiples yield
   `g h = x ^ m * (g h + 1) * (x ^ m)⁻¹` for an integer `m : ℤ`.
4. Translating into `Polynomial ℂ`, the shifted-root argument forces the denominator of `g h`
   to be constant, evaluation at `k * m` forces `g h = (1/m) * h + β`, and `g ^ p = 1` forces
   `m ^ p = 1`, hence either `g h = h` or (`p = 2` and `g h = -h + β`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_458772_R1_H3_R1_H1_R1_H1_R1_H2
open OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1

section EulerHelpers

private lemma h_mul_x_eq {D : Type*} [Ring D] {h x : D} (hhx : h * x - x * h = x) :
    h * x = x * (h + 1) := by
  rw [mul_add, mul_one]
  exact sub_eq_iff_eq_add'.mp hhx

private lemma x_mul_h_eq {D : Type*} [Ring D] {h x : D} (hhx : h * x - x * h = x) :
    x * h = (h - 1) * x := by
  have h1 : h * x = x * h + x := sub_eq_iff_eq_add'.mp hhx
  rw [sub_mul, one_mul, h1, add_sub_cancel_right]

private lemma pow_h_mul_x {D : Type*} [Ring D] {h x : D} (hhx : h * x - x * h = x) :
    ∀ n : ℕ, h ^ n * x = x * (h + 1) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', pow_succ', mul_assoc, pow_h_mul_x hhx n, ← mul_assoc, h_mul_x_eq hhx, mul_assoc]

private lemma x_mul_pow_h {D : Type*} [Ring D] {h x : D} (hhx : h * x - x * h = x) :
    ∀ n : ℕ, x * h ^ n = (h - 1) ^ n * x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', pow_succ', ← mul_assoc, x_mul_h_eq hhx, mul_assoc, x_mul_pow_h hhx n, ← mul_assoc]

private lemma comm_h_pow_x {D : Type*} [Ring D] {h x : D} (hhx : h * x - x * h = x) :
    ∀ k : ℕ, h * x ^ k - x ^ k * h = (k : D) * x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := comm_h_pow_x hhx k
    have hsplit : h * x ^ (k + 1) - x ^ (k + 1) * h =
        (h * x - x * h) * x ^ k + x * (h * x ^ k - x ^ k * h) := by
      simp only [pow_succ', mul_sub, sub_mul, mul_assoc]
      abel
    rw [hsplit, hhx, ih, ← pow_succ']
    have hcomm : x * ((k : D) * x ^ k) = (k : D) * x ^ (k + 1) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
    rw [hcomm]
    push_cast
    rw [add_mul, one_mul, add_comm]

private lemma aeval_mul_x {D : Type*} [Ring D] [Algebra ℂ D] {h x : D}
    (hhx : h * x - x * h = x) (p : Polynomial ℂ) :
    Polynomial.aeval h p * x = x * Polynomial.aeval h (p.comp (Polynomial.X + 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.add_comp, add_mul, mul_add, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [mul_assoc, pow_h_mul_x hhx n, ← mul_assoc, Algebra.commutes, mul_assoc]

private lemma x_mul_aeval {D : Type*} [Ring D] [Algebra ℂ D] {h x : D}
    (hhx : h * x - x * h = x) (p : Polynomial ℂ) :
    x * Polynomial.aeval h p = Polynomial.aeval h (p.comp (Polynomial.X - 1)) * x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.add_comp, add_mul, mul_add, ihp, ihq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, x_mul_pow_h hhx n, ← mul_assoc]

private lemma comp_X_add_one_sub_ne_zero {p : Polynomial ℂ} (hdeg : 0 < p.natDegree) :
    p.comp (Polynomial.X + 1) - p ≠ 0 := by
  intro h0
  have hcomp : p.comp (Polynomial.X + 1) = p := sub_eq_zero.mp h0
  have heval_shift : ∀ n : ℕ, p.eval (n : ℂ) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : p.eval ((n : ℂ) + 1) = (p.comp (Polynomial.X + 1)).eval (n : ℂ) := by
        simp [Polynomial.eval_comp]
      rw [Nat.cast_succ, h1, hcomp, ih]
  let q : Polynomial ℂ := p - Polynomial.C (p.eval 0)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hpC : p = Polynomial.C (p.eval 0) := sub_eq_zero.mp hq0
    rw [hpC, Polynomial.natDegree_C] at hdeg
    omega
  have hroots : ∀ n : ℕ, (n : ℂ) ∈ q.roots := by
    intro n
    rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    simp [q, heval_shift n]
  have hcard : ∀ N : ℕ, N ≤ q.roots.toFinset.card := by
    intro N
    have hsub : (Finset.range N).image (fun n : ℕ => (n : ℂ)) ⊆ q.roots.toFinset := by
      intro z hz
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr (hroots n)
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image (fun n : ℕ => (n : ℂ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
  have hlt := hcard (q.roots.toFinset.card + 1)
  omega

private lemma natDegree_comp_X_add_one_sub_lt {p : Polynomial ℂ} (hdeg : 0 < p.natDegree) :
    (p.comp (Polynomial.X + 1) - p).natDegree < p.natDegree := by
  have hX1_deg : (Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 := by
    simpa [Polynomial.C_1] using Polynomial.natDegree_X_add_C (1 : ℂ)
  have hX1_lc : (Polynomial.X + 1 : Polynomial ℂ).leadingCoeff = 1 := by
    simpa [Polynomial.C_1] using Polynomial.leadingCoeff_X_add_C (1 : ℂ)
  have hdeg_comp : (p.comp (Polynomial.X + 1)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, hX1_deg, mul_one]
  have hlc_comp : (p.comp (Polynomial.X + 1)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hX1_deg]; omega), hX1_lc, one_pow, mul_one]
  have hne : p.comp (Polynomial.X + 1) - p ≠ 0 := comp_X_add_one_sub_ne_zero hdeg
  rw [Polynomial.natDegree_lt_iff_degree_lt hne]
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · have h1 : (p.comp (Polynomial.X + 1)).coeff p.natDegree =
        (p.comp (Polynomial.X + 1)).leadingCoeff := by
      rw [← hdeg_comp]; rfl
    rw [h1, hlc_comp]
    exact sub_self _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (p.comp (Polynomial.X + 1)).natDegree < m),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_self]

private lemma euler_aeval_ne_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) :
    ∀ (k : ℕ) (p : Polynomial ℂ), p.natDegree ≤ k → p ≠ 0 → Polynomial.aeval h p ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro p hdeg hp h0
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp
      rw [hpC, hc, map_zero]
    rw [hpC, Polynomial.aeval_C] at h0
    exact hc0 ((algebraMap ℂ D).injective (by simpa using h0))
  | succ k ih =>
    intro p hdeg hp h0
    by_cases hpos : 0 < p.natDegree
    · have hshift0 : Polynomial.aeval h (p.comp (Polynomial.X + 1)) = 0 := by
        have hmul : x * Polynomial.aeval h (p.comp (Polynomial.X + 1)) = 0 := by
          rw [← aeval_mul_x hhx p, h0, zero_mul]
        exact (mul_eq_zero.mp hmul).resolve_left hx
      have hq0 : Polynomial.aeval h (p.comp (Polynomial.X + 1) - p) = 0 := by
        rw [map_sub, hshift0, h0, sub_self]
      have hq_ne : p.comp (Polynomial.X + 1) - p ≠ 0 := comp_X_add_one_sub_ne_zero hpos
      have hq_deg : (p.comp (Polynomial.X + 1) - p).natDegree ≤ k := by
        have hlt := natDegree_comp_X_add_one_sub_lt hpos
        omega
      exact ih _ hq_deg hq_ne hq0
    · exact ih p (by omega) hp h0

private lemma euler_aeval_injective {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) :
    Function.Injective (Polynomial.aeval h : Polynomial ℂ →ₐ[ℂ] D) := by
  intro p q hpq
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have h0 : Polynomial.aeval h (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  exact euler_aeval_ne_zero hx hhx (p - q).natDegree (p - q) le_rfl hsub h0

private def ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D) : Set D :=
  {z | ∃ p q : Polynomial ℂ, Polynomial.aeval h q ≠ 0 ∧
    z = Polynomial.aeval h p * (Polynomial.aeval h q)⁻¹}

private lemma aeval_comm {D : Type*} [Ring D] [Algebra ℂ D] (h : D) (p q : Polynomial ℂ) :
    Polynomial.aeval h p * Polynomial.aeval h q = Polynomial.aeval h q * Polynomial.aeval h p := by
  rw [← map_mul, mul_comm, map_mul]

private lemma aeval_comm_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D)
    (p q : Polynomial ℂ) :
    Polynomial.aeval h p * (Polynomial.aeval h q)⁻¹ =
      (Polynomial.aeval h q)⁻¹ * Polynomial.aeval h p := by
  by_cases hq : Polynomial.aeval h q = 0
  · simp [hq]
  · have h1 : Polynomial.aeval h q * Polynomial.aeval h p =
        Polynomial.aeval h p * Polynomial.aeval h q := aeval_comm h q p
    calc Polynomial.aeval h p * (Polynomial.aeval h q)⁻¹
        = (Polynomial.aeval h q)⁻¹ * (Polynomial.aeval h q * Polynomial.aeval h p) *
            (Polynomial.aeval h q)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = (Polynomial.aeval h q)⁻¹ * (Polynomial.aeval h p * Polynomial.aeval h q) *
            (Polynomial.aeval h q)⁻¹ := by rw [h1]
      _ = (Polynomial.aeval h q)⁻¹ * Polynomial.aeval h p := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma ratSet_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D) (p : Polynomial ℂ) :
    Polynomial.aeval h p ∈ ratSet h :=
  ⟨p, 1, by simp, by simp⟩

private lemma ratSet_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D) : (0 : D) ∈ ratSet h := by
  simpa using ratSet_aeval h 0

private lemma ratSet_one {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D) : (1 : D) ∈ ratSet h := by
  simpa using ratSet_aeval h 1

private lemma ratSet_algebraMap {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D) (c : ℂ) :
    algebraMap ℂ D c ∈ ratSet h := by
  simpa using ratSet_aeval h (Polynomial.C c)

private lemma ratSet_h {D : Type*} [DivisionRing D] [Algebra ℂ D] (h : D) : h ∈ ratSet h := by
  simpa using ratSet_aeval h Polynomial.X

private lemma ratSet_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {h a b : D}
    (ha : a ∈ ratSet h) (hb : b ∈ ratSet h) : a + b ∈ ratSet h := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, mul_inv_rev, add_mul]
  congr 1
  · rw [← mul_assoc, mul_assoc (Polynomial.aeval h p₁), mul_inv_cancel₀ hq₂, mul_one]
  · calc Polynomial.aeval h p₂ * (Polynomial.aeval h q₂)⁻¹
        = Polynomial.aeval h p₂ * (Polynomial.aeval h q₂)⁻¹ *
            (Polynomial.aeval h q₁ * (Polynomial.aeval h q₁)⁻¹) := by
          rw [mul_inv_cancel₀ hq₁, mul_one]
      _ = Polynomial.aeval h p₂ * Polynomial.aeval h q₁ *
            ((Polynomial.aeval h q₂)⁻¹ * (Polynomial.aeval h q₁)⁻¹) := by
          rw [← mul_assoc, mul_assoc (Polynomial.aeval h p₂),
            ← aeval_comm_inv h q₁ q₂, ← mul_assoc, mul_assoc]

private lemma ratSet_neg {D : Type*} [DivisionRing D] [Algebra ℂ D] {h a : D}
    (ha : a ∈ ratSet h) : -a ∈ ratSet h := by
  obtain ⟨p, q, hq, rfl⟩ := ha
  exact ⟨-p, q, hq, by simp⟩

private lemma ratSet_sub {D : Type*} [DivisionRing D] [Algebra ℂ D] {h a b : D}
    (ha : a ∈ ratSet h) (hb : b ∈ ratSet h) : a - b ∈ ratSet h := by
  rw [sub_eq_add_neg]
  exact ratSet_add ha (ratSet_neg hb)

private lemma ratSet_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {h a b : D}
    (ha : a ∈ ratSet h) (hb : b ∈ ratSet h) : a * b ∈ ratSet h := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_mul, map_mul, mul_inv_rev]
  calc Polynomial.aeval h p₁ * (Polynomial.aeval h q₁)⁻¹ *
          (Polynomial.aeval h p₂ * (Polynomial.aeval h q₂)⁻¹)
      = Polynomial.aeval h p₁ * ((Polynomial.aeval h q₁)⁻¹ * Polynomial.aeval h p₂) *
          (Polynomial.aeval h q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval h p₁ * (Polynomial.aeval h p₂ * (Polynomial.aeval h q₁)⁻¹) *
          (Polynomial.aeval h q₂)⁻¹ := by rw [← aeval_comm_inv h p₂ q₁]
    _ = Polynomial.aeval h p₁ * Polynomial.aeval h p₂ *
          ((Polynomial.aeval h q₂)⁻¹ * (Polynomial.aeval h q₁)⁻¹) := by
          have hinv : (Polynomial.aeval h q₁)⁻¹ * (Polynomial.aeval h q₂)⁻¹ =
              (Polynomial.aeval h q₂)⁻¹ * (Polynomial.aeval h q₁)⁻¹ := by
            rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm h q₂ q₁]
          rw [mul_assoc, mul_assoc, hinv, ← mul_assoc]

private lemma ratSet_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] {h a : D}
    (ha : a ∈ ratSet h) : a⁻¹ ∈ ratSet h := by
  by_cases ha0 : a = 0
  · rw [ha0, inv_zero]; exact ratSet_zero h
  · obtain ⟨p, q, hq, rfl⟩ := ha
    have hp : Polynomial.aeval h p ≠ 0 := by
      intro hp0; exact ha0 (by simp [hp0])
    refine ⟨q, p, hp, ?_⟩
    rw [mul_inv_rev, inv_inv]

private lemma ratSet_comm {D : Type*} [DivisionRing D] [Algebra ℂ D] {h a b : D}
    (ha : a ∈ ratSet h) (hb : b ∈ ratSet h) : a * b = b * a := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  have hinv : (Polynomial.aeval h q₁)⁻¹ * (Polynomial.aeval h q₂)⁻¹ =
      (Polynomial.aeval h q₂)⁻¹ * (Polynomial.aeval h q₁)⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm h q₂ q₁]
  calc Polynomial.aeval h p₁ * (Polynomial.aeval h q₁)⁻¹ *
          (Polynomial.aeval h p₂ * (Polynomial.aeval h q₂)⁻¹)
      = Polynomial.aeval h p₁ * ((Polynomial.aeval h q₁)⁻¹ * Polynomial.aeval h p₂) *
          (Polynomial.aeval h q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval h p₁ * (Polynomial.aeval h p₂ * (Polynomial.aeval h q₁)⁻¹) *
          (Polynomial.aeval h q₂)⁻¹ := by rw [← aeval_comm_inv h p₂ q₁]
    _ = (Polynomial.aeval h p₁ * Polynomial.aeval h p₂) *
          ((Polynomial.aeval h q₁)⁻¹ * (Polynomial.aeval h q₂)⁻¹) := by simp only [mul_assoc]
    _ = (Polynomial.aeval h p₂ * Polynomial.aeval h p₁) *
          ((Polynomial.aeval h q₂)⁻¹ * (Polynomial.aeval h q₁)⁻¹) := by
          rw [aeval_comm h p₁ p₂, hinv]
    _ = Polynomial.aeval h p₂ * (Polynomial.aeval h p₁ * (Polynomial.aeval h q₂)⁻¹) *
          (Polynomial.aeval h q₁)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval h p₂ * ((Polynomial.aeval h q₂)⁻¹ * Polynomial.aeval h p₁) *
          (Polynomial.aeval h q₁)⁻¹ := by rw [aeval_comm_inv h p₁ q₂]
    _ = Polynomial.aeval h p₂ * (Polynomial.aeval h q₂)⁻¹ *
          (Polynomial.aeval h p₁ * (Polynomial.aeval h q₁)⁻¹) := by simp only [mul_assoc]

private lemma ratSet_comm_h {D : Type*} [DivisionRing D] [Algebra ℂ D] {h z : D}
    (hz : z ∈ ratSet h) : z * h = h * z :=
  ratSet_comm hz (ratSet_h h)

private lemma comm_with_ratSet_of_comm_h {D : Type*} [DivisionRing D] [Algebra ℂ D] {h z w : D}
    (hzh : z * h = h * z) (hw : w ∈ ratSet h) : z * w = w * z := by
  have hpoly : ∀ p : Polynomial ℂ, z * Polynomial.aeval h p = Polynomial.aeval h p * z := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add, mul_add, add_mul, ihp, ihq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial]
      have hpow : ∀ k : ℕ, z * h ^ k = h ^ k * z := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ', ← mul_assoc, hzh, mul_assoc, ihk, ← mul_assoc]
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hpow n, ← mul_assoc]
  obtain ⟨p, q, hq, rfl⟩ := hw
  have hqinv : z * (Polynomial.aeval h q)⁻¹ = (Polynomial.aeval h q)⁻¹ * z := by
    calc z * (Polynomial.aeval h q)⁻¹
        = (Polynomial.aeval h q)⁻¹ * (Polynomial.aeval h q * z) * (Polynomial.aeval h q)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = (Polynomial.aeval h q)⁻¹ * (z * Polynomial.aeval h q) * (Polynomial.aeval h q)⁻¹ := by
          rw [← hpoly q]
      _ = (Polynomial.aeval h q)⁻¹ * z := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  rw [← mul_assoc, hpoly p, mul_assoc, hqinv, ← mul_assoc]

private lemma x_mul_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x c : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) (hc : c ∈ ratSet h) :
    ∃ c' ∈ ratSet h, x * c = c' * x := by
  obtain ⟨p, q, hq, rfl⟩ := hc
  let p' : Polynomial ℂ := p.comp (Polynomial.X - 1)
  let q' : Polynomial ℂ := q.comp (Polynomial.X - 1)
  have hq'_ne : Polynomial.aeval h q' ≠ 0 := by
    intro h0
    have hmul : x * Polynomial.aeval h q = 0 := by
      rw [x_mul_aeval hhx q]
      change Polynomial.aeval h q' * x = 0
      rw [h0, zero_mul]
    exact hq ((mul_eq_zero.mp hmul).resolve_left hx)
  refine ⟨Polynomial.aeval h p' * (Polynomial.aeval h q')⁻¹, ⟨p', q', hq'_ne, rfl⟩, ?_⟩
  have hq_shift : x * (Polynomial.aeval h q)⁻¹ = (Polynomial.aeval h q')⁻¹ * x := by
    have h1 : Polynomial.aeval h q' * (x * (Polynomial.aeval h q)⁻¹) = x := by
      rw [← mul_assoc, ← x_mul_aeval hhx q, mul_assoc, mul_inv_cancel₀ hq, mul_one]
    calc x * (Polynomial.aeval h q)⁻¹
        = (Polynomial.aeval h q')⁻¹ * (Polynomial.aeval h q' * (x * (Polynomial.aeval h q)⁻¹)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq'_ne, one_mul]
      _ = (Polynomial.aeval h q')⁻¹ * x := by rw [h1]
  calc x * (Polynomial.aeval h p * (Polynomial.aeval h q)⁻¹)
      = (x * Polynomial.aeval h p) * (Polynomial.aeval h q)⁻¹ := by rw [mul_assoc]
    _ = (Polynomial.aeval h p' * x) * (Polynomial.aeval h q)⁻¹ := by rw [x_mul_aeval hhx p]
    _ = Polynomial.aeval h p' * (x * (Polynomial.aeval h q)⁻¹) := by rw [mul_assoc]
    _ = Polynomial.aeval h p' * ((Polynomial.aeval h q')⁻¹ * x) := by rw [hq_shift]
    _ = Polynomial.aeval h p' * (Polynomial.aeval h q')⁻¹ * x := by rw [mul_assoc]

private def inHx {D : Type*} [DivisionRing D] [Algebra ℂ D] (h x : D) (z : D) : Prop :=
  ∃ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet h) ∧ z = ∑ k ∈ Finset.range n, f k * x ^ k

private lemma inHx_of_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x z : D}
    (hz : z ∈ ratSet h) : inHx h x z :=
  ⟨1, fun _ => z, fun _ _ => hz, by simp⟩

private lemma inHx_x {D : Type*} [DivisionRing D] [Algebra ℂ D] (h x : D) : inHx h x x :=
  ⟨2, fun k => if k = 1 then 1 else 0, fun k _ => by
    dsimp only; split_ifs; exact ratSet_one h; exact ratSet_zero h, by simp⟩

private lemma inHx_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x a b : D}
    (ha : inHx h x a) (hb : inHx h x b) : inHx h x (a + b) := by
  obtain ⟨n₁, f₁, hf₁, rfl⟩ := ha
  obtain ⟨n₂, f₂, hf₂, rfl⟩ := hb
  let n := max n₁ n₂
  let g₁ : ℕ → D := fun k => if k < n₁ then f₁ k else 0
  let g₂ : ℕ → D := fun k => if k < n₂ then f₂ k else 0
  have h1 : ∑ k ∈ Finset.range n₁, f₁ k * x ^ k = ∑ k ∈ Finset.range n, g₁ k * x ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left n₁ n₂))]
    · apply Finset.sum_congr rfl; intro k hk; simp [g₁, Finset.mem_range.mp hk]
    · intro k _ hk; simp [g₁, Finset.mem_range.not.mp hk]
  have h2 : ∑ k ∈ Finset.range n₂, f₂ k * x ^ k = ∑ k ∈ Finset.range n, g₂ k * x ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right n₁ n₂))]
    · apply Finset.sum_congr rfl; intro k hk; simp [g₂, Finset.mem_range.mp hk]
    · intro k _ hk; simp [g₂, Finset.mem_range.not.mp hk]
  refine ⟨n, fun k => g₁ k + g₂ k, fun k _ => ?_, ?_⟩
  · apply ratSet_add
    · dsimp only [g₁]; split_ifs with hk; exact hf₁ k hk; exact ratSet_zero h
    · dsimp only [g₂]; split_ifs with hk; exact hf₂ k hk; exact ratSet_zero h
  · rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [add_mul]

private lemma inHx_rat_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x c z : D}
    (hc : c ∈ ratSet h) (hz : inHx h x z) : inHx h x (c * z) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  refine ⟨n, fun k => c * f k, fun k hk => ratSet_mul hc (hf k hk), ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; rw [mul_assoc]

private lemma inHx_mul_x {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x z : D}
    (hz : inHx h x z) : inHx h x (z * x) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  refine ⟨n + 1, fun k => if k = 0 then 0 else f (k - 1), fun k hk => ?_, ?_⟩
  · dsimp only; split_ifs with h0; exact ratSet_zero h; exact hf (k - 1) (by omega)
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; simp [mul_assoc, ← pow_succ]

private lemma inHx_x_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x z : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) (hz : inHx h x z) : inHx h x (x * z) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  induction n with
  | zero => simp [inHx_of_ratSet (ratSet_zero h)]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    apply inHx_add (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)))
    obtain ⟨c', hc', hxc⟩ := x_mul_ratSet hx hhx (hf n (Nat.lt_succ_self n))
    rw [← mul_assoc, hxc, mul_assoc, ← pow_succ']
    have hpow : ∀ (m : ℕ) (c : D), c ∈ ratSet h → inHx h x (c * x ^ m) := by
      intro m c hc
      induction m with
      | zero => simpa using inHx_of_ratSet hc
      | succ m ihm =>
        rw [pow_succ, ← mul_assoc]
        exact inHx_mul_x ihm
    exact hpow (n + 1) c' hc'

private lemma inHx_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x a b : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) (ha : inHx h x a) (hb : inHx h x b) :
    inHx h x (a * b) := by
  obtain ⟨n, f, hf, rfl⟩ := ha
  induction n with
  | zero => simp [inHx_of_ratSet (ratSet_zero h)]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    apply inHx_add (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)))
    rw [mul_assoc]
    apply inHx_rat_mul (hf n (Nat.lt_succ_self n))
    clear ih hf f
    induction n with
    | zero => simpa using hb
    | succ n ihn =>
      rw [pow_succ', mul_assoc]
      exact inHx_x_mul hx hhx ihn

private lemma adjoin_subset_inHx {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) {z : D}
    (hz : z ∈ Algebra.adjoin ℂ ({h, x} : Set D)) : inHx h x z := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with hy | hy
    · rw [hy]; exact inHx_of_ratSet (ratSet_h h)
    · rw [Set.mem_singleton_iff.mp hy]; exact inHx_x h x
  · intro c; exact inHx_of_ratSet (ratSet_algebraMap h c)
  · intro a b _ _ ha hb; exact inHx_add ha hb
  · intro a b _ _ ha hb; exact inHx_mul hx hhx ha hb

private lemma comm_h_evalX_sub {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hhx : h * x - x * h = x) (n : ℕ) (m : ℕ) (f : ℕ → D) (hf : ∀ k < m, f k ∈ ratSet h) :
    h * (∑ k ∈ Finset.range m, f k * x ^ k) -
      (∑ k ∈ Finset.range m, f k * x ^ k) * h -
      (n : D) * (∑ k ∈ Finset.range m, f k * x ^ k) =
      ∑ k ∈ Finset.range m, (f k * ((k : D) - (n : D))) * x ^ k := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hfk : f k ∈ ratSet h := hf k (Finset.mem_range.mp hk)
  have hcomm_n : (n : D) * f k = f k * (n : D) := Nat.cast_comm n (f k)
  calc h * (f k * x ^ k) - f k * x ^ k * h - (n : D) * (f k * x ^ k)
      = f k * (h * x ^ k - x ^ k * h) - f k * (n : D) * x ^ k := by
          rw [← mul_assoc h, ← ratSet_comm_h hfk, mul_assoc (f k), mul_assoc (f k), ← mul_sub,
            ← mul_assoc (n : D), hcomm_n]
    _ = f k * ((k : D) * x ^ k) - f k * (n : D) * x ^ k := by rw [comm_h_pow_x hhx k]
    _ = (f k * ((k : D) - (n : D))) * x ^ k := by rw [← mul_assoc, mul_sub, sub_mul]

private lemma evalX_eq_zero_imp {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) :
    ∀ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet h) →
      ∑ k ∈ Finset.range n, f k * x ^ k = 0 → ∀ k < n, f k = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro f hf h0
    have hshift0 : ∑ k ∈ Finset.range n, (f k * ((k : D) - (n : D))) * x ^ k = 0 := by
      have h1 := comm_h_evalX_sub hhx n (n + 1) f hf
      rw [h0, mul_zero, zero_mul, sub_self, mul_zero, sub_self] at h1
      rw [Finset.sum_range_succ, sub_self, mul_zero, zero_mul, add_zero] at h1
      exact h1.symm
    have hmem : ∀ k < n, f k * ((k : D) - (n : D)) ∈ ratSet h := by
      intro k hk
      have hcast : ((k : D) - (n : D)) = algebraMap ℂ D ((k : ℂ) - (n : ℂ)) := by simp
      rw [hcast]
      exact ratSet_mul (hf k (Nat.lt_succ_of_lt hk)) (ratSet_algebraMap h _)
    have hlt : ∀ k < n, f k = 0 := by
      intro k hk
      have hmul0 := ih (fun k => f k * ((k : D) - (n : D))) hmem hshift0 k hk
      have hne : ((k : D) - (n : D)) ≠ 0 := by
        have hcast : ((k : D) - (n : D)) = algebraMap ℂ D ((k : ℂ) - (n : ℂ)) := by simp
        rw [hcast]
        have hneC : (k : ℂ) - (n : ℂ) ≠ 0 := by
          intro hc
          have heq : (k : ℂ) = (n : ℂ) := sub_eq_zero.mp hc
          exact absurd (Nat.cast_injective heq) (by omega)
        exact by simpa using (algebraMap ℂ D).injective.ne hneC
      exact (mul_eq_zero.mp hmul0).resolve_right hne
    have hfn : f n = 0 := by
      rw [Finset.sum_range_succ] at h0
      have hsum0 : ∑ k ∈ Finset.range n, f k * x ^ k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hlt k (Finset.mem_range.mp hk), zero_mul]
      rw [hsum0, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero n hx)
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
    · exact hlt k hkn
    · exact hfn

/-- The centralizer of an Euler generator `h` in `D = Frac(ℂ⟨h, x⟩)` is `ℂ(h)`. -/
private lemma centralizer_h_eq_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    {z : D} (hzh : z * h = h * z) : z ∈ ratSet h := by
  classical
  have hex : ∃ n : ℕ, ∃ (a b : D) (f : ℕ → D),
      inHx h x a ∧ (∀ k < n + 1, f k ∈ ratSet h) ∧
      b = ∑ k ∈ Finset.range (n + 1), f k * x ^ k ∧ b ≠ 0 ∧ z = a * b⁻¹ := by
    obtain ⟨a, ha, b, hb, hbne, hzab⟩ := hfrac z
    obtain ⟨m, f, hf, rfl⟩ := adjoin_subset_inHx hx hhx hb
    cases m with
    | zero => simp at hbne
    | succ n => exact ⟨n, a, _, f, adjoin_subset_inHx hx hhx ha, hf, rfl, hbne, hzab⟩
  set n := Nat.find hex with hn_def
  obtain ⟨a, b, f, ha, hf, hb_eq, hbne, hzab⟩ := Nat.find_spec hex
  have hf' : ∀ k < n + 1, f k ∈ ratSet h := by rw [hn_def]; exact hf
  have hb_eq' : b = ∑ k ∈ Finset.range (n + 1), f k * x ^ k := by rw [hn_def]; exact hb_eq
  have hmonomial : ∀ k < n, f k = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀n, hfk₀⟩ := hnot
    obtain ⟨m, hnm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let b' : D := h * b - b * h - (n : D) * b
    let a' : D := h * a - a * h - (n : D) * a
    have hb'_eq : b' = ∑ k ∈ Finset.range (m + 1), (f k * ((k : D) - (n : D))) * x ^ k := by
      dsimp only [b']
      rw [hb_eq', comm_h_evalX_sub hhx n (n + 1) f hf', Finset.sum_range_succ, sub_self,
        mul_zero, zero_mul, add_zero, hnm]
    have hf'_mem : ∀ k < m + 1, f k * ((k : D) - (n : D)) ∈ ratSet h := by
      intro k hk
      have hcast : ((k : D) - (n : D)) = algebraMap ℂ D ((k : ℂ) - (n : ℂ)) := by simp
      rw [hcast]
      exact ratSet_mul (hf' k (by omega)) (ratSet_algebraMap h _)
    have hb'_ne : b' ≠ 0 := by
      intro hb'0
      rw [hb'_eq] at hb'0
      have h0 := evalX_eq_zero_imp hx hhx (m + 1) _ hf'_mem hb'0 k₀ (by omega)
      have hne : ((k₀ : D) - (n : D)) ≠ 0 := by
        have hcast : ((k₀ : D) - (n : D)) = algebraMap ℂ D ((k₀ : ℂ) - (n : ℂ)) := by simp
        rw [hcast]
        have hneC : (k₀ : ℂ) - (n : ℂ) ≠ 0 := by
          intro hc
          exact absurd (Nat.cast_injective (sub_eq_zero.mp hc)) (by omega)
        exact by simpa using (algebraMap ℂ D).injective.ne hneC
      exact hfk₀ ((mul_eq_zero.mp h0).resolve_right hne)
    have ha'_mem : inHx h x a' := by
      dsimp only [a']
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hneg1 : -(a * h) = a * (-h) := by simp
      have hneg2 : -((n : D) * a) = (-(n : D)) * a := by simp
      rw [hneg1, hneg2]
      refine inHx_add (inHx_add (inHx_rat_mul (ratSet_h h) ha)
        (inHx_mul hx hhx ha (inHx_of_ratSet (ratSet_neg (ratSet_h h)))))
        (inHx_rat_mul ?_ ha)
      have hcast : -(n : D) = algebraMap ℂ D (-(n : ℂ)) := by simp
      rw [hcast]
      exact ratSet_algebraMap h _
    have hz_eq' : z = a' * b'⁻¹ := by
      have hzb' : z * b' = a' := by
        dsimp only [b', a']
        have hzb : z * b = a := by rw [hzab, mul_assoc, inv_mul_cancel₀ hbne, mul_one]
        have hzn : z * (n : D) = (n : D) * z := (Nat.cast_comm n z).symm
        calc z * (h * b - b * h - (n : D) * b)
            = (z * h) * b - (z * b) * h - (z * (n : D)) * b := by
              simp only [mul_sub, mul_assoc]
          _ = (h * z) * b - a * h - ((n : D) * z) * b := by rw [hzh, hzb, hzn]
          _ = h * a - a * h - (n : D) * a := by rw [mul_assoc, mul_assoc, hzb]
      calc z = z * b' * b'⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb'_ne, mul_one]
        _ = a' * b'⁻¹ := by rw [hzb']
    have hlt : m < Nat.find hex := by rw [← hn_def, hnm]; exact Nat.lt_succ_self m
    exact Nat.find_min hex hlt ⟨a', b', _, ha'_mem, hf'_mem, hb'_eq, hb'_ne, hz_eq'⟩
  have hb_mon : b = f n * x ^ n := by
    rw [hb_eq', Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range n, f k * x ^ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hmonomial k (Finset.mem_range.mp hk), zero_mul]
    rw [hsum0, zero_add]
  have hfn_ne : f n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hb_mon; exact hbne hb_mon
  have hzxn_inHx : inHx h x (z * x ^ n) := by
    have hcomm : z * f n = f n * z := comm_with_ratSet_of_comm_h hzh (hf' n (Nat.lt_succ_self n))
    have h1 : f n * (z * x ^ n) = a := by
      calc f n * (z * x ^ n) = (f n * z) * x ^ n := by rw [mul_assoc]
        _ = (z * f n) * x ^ n := by rw [hcomm]
        _ = z * (f n * x ^ n) := by rw [mul_assoc]
        _ = z * b := by rw [← hb_mon]
        _ = a := by rw [hzab, mul_assoc, inv_mul_cancel₀ hbne, mul_one]
    have h2 : z * x ^ n = (f n)⁻¹ * a := by
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hfn_ne, one_mul]
    rw [h2]
    exact inHx_rat_mul (ratSet_inv (hf' n (Nat.lt_succ_self n))) ha
  obtain ⟨m, c, hc, hzxn_eq⟩ := hzxn_inHx
  have hcomm0 : ∑ k ∈ Finset.range m, (c k * ((k : D) - (n : D))) * x ^ k = 0 := by
    rw [← comm_h_evalX_sub hhx n m c hc, ← hzxn_eq]
    calc h * (z * x ^ n) - z * x ^ n * h - (n : D) * (z * x ^ n)
        = (h * z) * x ^ n - z * (x ^ n * h) - ((n : D) * z) * x ^ n := by
          simp only [mul_assoc]
      _ = (z * h) * x ^ n - z * (x ^ n * h) - (z * (n : D)) * x ^ n := by
          rw [← hzh, Nat.cast_comm n z]
      _ = z * (h * x ^ n - x ^ n * h - (n : D) * x ^ n) := by
          simp only [mul_sub, mul_assoc]
      _ = 0 := by rw [comm_h_pow_x hhx n, sub_self, mul_zero]
  have hcmem : ∀ k < m, c k * ((k : D) - (n : D)) ∈ ratSet h := by
    intro k hk
    have hcast : ((k : D) - (n : D)) = algebraMap ℂ D ((k : ℂ) - (n : ℂ)) := by simp
    rw [hcast]
    exact ratSet_mul (hc k hk) (ratSet_algebraMap h _)
  have hc_zero : ∀ k < m, k ≠ n → c k = 0 := by
    intro k hk hne
    have hmul0 := evalX_eq_zero_imp hx hhx m _ hcmem hcomm0 k hk
    have hdiff : ((k : D) - (n : D)) ≠ 0 := by
      have hcast : ((k : D) - (n : D)) = algebraMap ℂ D ((k : ℂ) - (n : ℂ)) := by simp
      rw [hcast]
      have hneC : (k : ℂ) - (n : ℂ) ≠ 0 := by
        intro hc0
        exact hne (Nat.cast_injective (sub_eq_zero.mp hc0))
      exact by simpa using (algebraMap ℂ D).injective.ne hneC
    exact (mul_eq_zero.mp hmul0).resolve_right hdiff
  by_cases hnm : n < m
  · have hsum_single : ∑ k ∈ Finset.range m, c k * x ^ k = c n * x ^ n := by
      rw [Finset.sum_eq_single n]
      · intro k hk hne
        rw [hc_zero k (Finset.mem_range.mp hk) hne, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hnm) hnot
    rw [hsum_single] at hzxn_eq
    have hz_eq : z = c n := mul_right_cancel₀ (pow_ne_zero n hx) hzxn_eq
    rw [hz_eq]
    exact hc n hnm
  · have hsum0 : ∑ k ∈ Finset.range m, c k * x ^ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hc_zero k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega), zero_mul]
    rw [hsum0] at hzxn_eq
    have hz0 : z = 0 := (mul_eq_zero.mp hzxn_eq).resolve_right (pow_ne_zero n hx)
    rw [hz0]
    exact ratSet_zero h

end EulerHelpers


private lemma zpow_x_conj_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) :
    ∀ (m : ℤ) (P : Polynomial ℂ),
      x ^ m * Polynomial.aeval h P * (x ^ m)⁻¹ =
        Polynomial.aeval h (P.comp (Polynomial.X - Polynomial.C (m : ℂ))) := by
  have hstep_pos : ∀ (n : ℕ) (P : Polynomial ℂ),
      x ^ n * Polynomial.aeval h P * (x ^ n)⁻¹ =
        Polynomial.aeval h (P.comp (Polynomial.X - Polynomial.C (n : ℂ))) := by
    intro n
    induction n with
    | zero =>
      intro P
      simp
    | succ n ih =>
      intro P
      have hxpow : x ^ n ≠ 0 := pow_ne_zero n hx
      have h1 : x ^ (n + 1) * Polynomial.aeval h P * (x ^ (n + 1))⁻¹ =
          x * (x ^ n * Polynomial.aeval h P * (x ^ n)⁻¹) * x⁻¹ := by
        rw [pow_succ', mul_inv_rev]
        simp only [mul_assoc]
      rw [h1, ih P, x_mul_aeval hhx, mul_assoc, mul_inv_cancel₀ hx, mul_one, Polynomial.comp_assoc]
      congr 2
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_succ, map_add,
        map_one]
      ring
  have hstep_neg : ∀ (n : ℕ) (P : Polynomial ℂ),
      (x ^ n)⁻¹ * Polynomial.aeval h P * x ^ n =
        Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C (n : ℂ))) := by
    intro n P
    have hxpow : x ^ n ≠ 0 := pow_ne_zero n hx
    have hcomp_id : (P.comp (Polynomial.X + Polynomial.C (n : ℂ))).comp
        (Polynomial.X - Polynomial.C (n : ℂ)) = P := by
      rw [Polynomial.comp_assoc]
      have hsub : (Polynomial.X + Polynomial.C (n : ℂ)).comp
          (Polynomial.X - Polynomial.C (n : ℂ)) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel]
      rw [hsub, Polynomial.comp_X]
    have h2 := hstep_pos n (P.comp (Polynomial.X + Polynomial.C (n : ℂ)))
    rw [hcomp_id] at h2
    calc (x ^ n)⁻¹ * Polynomial.aeval h P * x ^ n
        = (x ^ n)⁻¹ * (x ^ n * Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C (n : ℂ))) *
            (x ^ n)⁻¹) * x ^ n := by rw [h2]
      _ = Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C (n : ℂ))) := by
          rw [← mul_assoc (x ^ n)⁻¹, ← mul_assoc (x ^ n)⁻¹, inv_mul_cancel₀ hxpow, one_mul,
            mul_assoc, inv_mul_cancel₀ hxpow, mul_one]
  intro m P
  cases m with
  | ofNat n =>
    simpa [zpow_natCast] using hstep_pos n P
  | negSucc n =>
    have hzn : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hzn, zpow_neg, zpow_natCast, inv_inv]
    simpa [sub_eq_add_neg] using hstep_neg (n + 1) P

private lemma zpow_x_conj_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x c : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) (m : ℤ) (hc : c ∈ ratSet h) :
    x ^ m * c * (x ^ m)⁻¹ ∈ ratSet h := by
  obtain ⟨P, Q, hQ, rfl⟩ := hc
  have hQ_ne : Q ≠ 0 := fun h0 => hQ (by simp [h0])
  have hQshift_ne : Q.comp (Polynomial.X - Polynomial.C (m : ℂ)) ≠ 0 := by
    intro h0
    have h1 : (Q.comp (Polynomial.X - Polynomial.C (m : ℂ))).comp
        (Polynomial.X + Polynomial.C (m : ℂ)) = Q := by
      rw [Polynomial.comp_assoc]
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right,
        Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at h1
    exact hQ_ne h1.symm
  have hQshift_aeval : Polynomial.aeval h (Q.comp (Polynomial.X - Polynomial.C (m : ℂ))) ≠ 0 :=
    euler_aeval_ne_zero hx hhx _ _ le_rfl hQshift_ne
  refine ⟨P.comp (Polynomial.X - Polynomial.C (m : ℂ)),
    Q.comp (Polynomial.X - Polynomial.C (m : ℂ)), hQshift_aeval, ?_⟩
  have hxm : x ^ m ≠ 0 := zpow_ne_zero m hx
  have hPconj := zpow_x_conj_aeval hx hhx m P
  have hQconj := zpow_x_conj_aeval hx hhx m Q
  have hQinv : x ^ m * (Polynomial.aeval h Q)⁻¹ * (x ^ m)⁻¹ =
      (Polynomial.aeval h (Q.comp (Polynomial.X - Polynomial.C (m : ℂ))))⁻¹ := by
    rw [← hQconj, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  calc x ^ m * (Polynomial.aeval h P * (Polynomial.aeval h Q)⁻¹) * (x ^ m)⁻¹
      = (x ^ m * Polynomial.aeval h P * (x ^ m)⁻¹) *
          (x ^ m * (Polynomial.aeval h Q)⁻¹ * (x ^ m)⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left₀ hxm]
    _ = Polynomial.aeval h (P.comp (Polynomial.X - Polynomial.C (m : ℂ))) *
          (Polynomial.aeval h (Q.comp (Polynomial.X - Polynomial.C (m : ℂ))))⁻¹ := by
        rw [hPconj, hQinv]

private lemma pow_x_conj_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x c : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) (n : ℕ) (hc : c ∈ ratSet h) :
    x ^ n * c * (x ^ n)⁻¹ ∈ ratSet h := by
  simpa [zpow_natCast] using zpow_x_conj_ratSet hx hhx (n : ℤ) hc

private def hasDeg {D : Type*} [DivisionRing D] [Algebra ℂ D] (h x : D)
    (P : D) (d : ℕ) (lc : D) : Prop :=
  ∃ f : ℕ → D, (∀ k ≤ d, f k ∈ ratSet h) ∧ f d = lc ∧ lc ≠ 0 ∧
    P = ∑ k ∈ Finset.range (d + 1), f k * x ^ k

private lemma hasDeg_inHx {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x P : D} {d : ℕ} {lc : D}
    (hP : hasDeg h x P d lc) : inHx h x P := by
  obtain ⟨f, hf, _, _, rfl⟩ := hP
  exact ⟨d + 1, f, fun k hk => hf k (Nat.lt_succ_iff.mp hk), rfl⟩

private lemma hasDeg_lc_mem {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x P : D} {d : ℕ} {lc : D}
    (hP : hasDeg h x P d lc) : lc ∈ ratSet h := by
  obtain ⟨f, hf, hfd, _, _⟩ := hP
  exact hfd ▸ hf d le_rfl

private lemma hasDeg_lc_ne {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x P : D} {d : ℕ} {lc : D}
    (hP : hasDeg h x P d lc) : lc ≠ 0 := by
  obtain ⟨_, _, _, hlc, _⟩ := hP
  exact hlc

private lemma hasDeg_of_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x c : D}
    (hc : c ∈ ratSet h) (hcne : c ≠ 0) : hasDeg h x c 0 c :=
  ⟨fun _ => c, fun _ _ => hc, rfl, hcne, by simp⟩

private lemma hasDeg_monomial {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x c : D} (k : ℕ)
    (hc : c ∈ ratSet h) (hcne : c ≠ 0) : hasDeg h x (c * x ^ k) k c := by
  refine ⟨fun j => if j = k then c else 0, ?_, by simp, hcne, ?_⟩
  · intro j _
    dsimp only
    split_ifs
    · exact hc
    · exact ratSet_zero h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

private lemma hasDeg_exists_of_sum {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D} :
    ∀ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet h) →
      ∑ k ∈ Finset.range n, f k * x ^ k ≠ 0 →
      ∃ d < n, ∃ lc : D, hasDeg h x (∑ k ∈ Finset.range n, f k * x ^ k) d lc := by
  intro n
  induction n with
  | zero => intro _ _ hne; simp at hne
  | succ n ih =>
    intro f hf hne
    by_cases hfn : f n = 0
    · have hsum : ∑ k ∈ Finset.range (n + 1), f k * x ^ k = ∑ k ∈ Finset.range n, f k * x ^ k := by
        rw [Finset.sum_range_succ, hfn, zero_mul, add_zero]
      rw [hsum] at hne ⊢
      obtain ⟨d, hdn, lc, hd⟩ := ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk)) hne
      exact ⟨d, Nat.lt_succ_of_lt hdn, lc, hd⟩
    · exact ⟨n, Nat.lt_succ_self n, f n,
        ⟨f, fun k hk => hf k (Nat.lt_succ_iff.mpr hk), rfl, hfn, rfl⟩⟩

private lemma hasDeg_exists {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x P : D}
    (hP : inHx h x P) (hPne : P ≠ 0) : ∃ d lc, hasDeg h x P d lc := by
  obtain ⟨n, f, hf, rfl⟩ := hP
  obtain ⟨d, _, lc, hd⟩ := hasDeg_exists_of_sum n f hf hPne
  exact ⟨d, lc, hd⟩

private lemma hasDeg_unique {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x P : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) {d₁ d₂ : ℕ} {lc₁ lc₂ : D}
    (h₁ : hasDeg h x P d₁ lc₁) (h₂ : hasDeg h x P d₂ lc₂) : d₁ = d₂ ∧ lc₁ = lc₂ := by
  obtain ⟨f₁, hf₁, hfd₁, hlc₁, hP₁⟩ := h₁
  obtain ⟨f₂, hf₂, hfd₂, hlc₂, hP₂⟩ := h₂
  let N := max d₁ d₂ + 1
  let g₁ : ℕ → D := fun k => if k ≤ d₁ then f₁ k else 0
  let g₂ : ℕ → D := fun k => if k ≤ d₂ then f₂ k else 0
  have hsum1 : P = ∑ k ∈ Finset.range N, g₁ k * x ^ k := by
    rw [hP₁]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d₁ + 1 ≤ N))]
    · apply Finset.sum_congr rfl
      intro k hk
      have : k ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [g₁, this]
    · intro k _ hk
      have : ¬ k ≤ d₁ := by
        have := Finset.mem_range.not.mp hk
        omega
      simp [g₁, this]
  have hsum2 : P = ∑ k ∈ Finset.range N, g₂ k * x ^ k := by
    rw [hP₂]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d₂ + 1 ≤ N))]
    · apply Finset.sum_congr rfl
      intro k hk
      have : k ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [g₂, this]
    · intro k _ hk
      have : ¬ k ≤ d₂ := by
        have := Finset.mem_range.not.mp hk
        omega
      simp [g₂, this]
  have hdiff0 : ∑ k ∈ Finset.range N, (g₁ k - g₂ k) * x ^ k = 0 := by
    have hsub : ∑ k ∈ Finset.range N, (g₁ k - g₂ k) * x ^ k =
        (∑ k ∈ Finset.range N, g₁ k * x ^ k) - (∑ k ∈ Finset.range N, g₂ k * x ^ k) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [sub_mul]
    rw [hsub, ← hsum1, ← hsum2, sub_self]
  have hmem : ∀ k < N, g₁ k - g₂ k ∈ ratSet h := by
    intro k _
    apply ratSet_sub
    · dsimp only [g₁]; split_ifs with hk; exact hf₁ k hk; exact ratSet_zero h
    · dsimp only [g₂]; split_ifs with hk; exact hf₂ k hk; exact ratSet_zero h
  have hcoeff := evalX_eq_zero_imp hx hhx N (fun k => g₁ k - g₂ k) hmem hdiff0
  have hd_eq : d₁ = d₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := sub_eq_zero.mp (hcoeff d₂ (by omega))
      have hg1 : g₁ d₂ = 0 := by simp [g₁, show ¬ d₂ ≤ d₁ by omega]
      have hg2 : g₂ d₂ = lc₂ := by simp [g₂, hfd₂]
      exact hlc₂ (hg2 ▸ (hg1 ▸ h0).symm)
    · have h0 := sub_eq_zero.mp (hcoeff d₁ (by omega))
      have hg1 : g₁ d₁ = lc₁ := by simp [g₁, hfd₁]
      have hg2 : g₂ d₁ = 0 := by simp [g₂, show ¬ d₁ ≤ d₂ by omega]
      exact hlc₁ (hg1 ▸ (hg2 ▸ h0))
  refine ⟨hd_eq, ?_⟩
  have h0 := sub_eq_zero.mp (hcoeff d₁ (by omega))
  have hg1 : g₁ d₁ = lc₁ := by simp [g₁, hfd₁]
  have hg2 : g₂ d₁ = lc₂ := by subst hd_eq; simp [g₂, hfd₂]
  rw [hg1, hg2] at h0
  exact h0

private lemma hasDeg_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x P Q : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) {d e : ℕ} {lcP lcQ : D}
    (hP : hasDeg h x P d lcP) (hQ : hasDeg h x Q e lcQ) :
    hasDeg h x (P * Q) (d + e) (lcP * (x ^ d * lcQ * (x ^ d)⁻¹)) := by
  obtain ⟨f, hf, hfd, hlcP, rfl⟩ := hP
  obtain ⟨g, hg, hge, hlcQ, rfl⟩ := hQ
  let coeff : ℕ → D := fun k =>
    ∑ i ∈ Finset.range (d + 1),
      if i ≤ k ∧ k - i ≤ e then f i * (x ^ i * g (k - i) * (x ^ i)⁻¹) else 0
  have hcoeff_mem : ∀ k ≤ d + e, coeff k ∈ ratSet h := by
    intro k _
    dsimp only [coeff]
    have hsum_mem : ∀ (s : Finset ℕ) (t : ℕ → D), (∀ i ∈ s, t i ∈ ratSet h) →
        ∑ i ∈ s, t i ∈ ratSet h := by
      intro s t ht
      classical
      induction s using Finset.induction with
      | empty => simpa using ratSet_zero h
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        exact ratSet_add (ht a (Finset.mem_insert_self a s'))
          (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)))
    apply hsum_mem
    intro i hi
    split_ifs with hle
    · exact ratSet_mul (hf i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (pow_x_conj_ratSet hx hhx i (hg (k - i) hle.2))
    · exact ratSet_zero h
  have hcoeff_top : coeff (d + e) = lcP * (x ^ d * lcQ * (x ^ d)⁻¹) := by
    dsimp only [coeff]
    rw [Finset.sum_eq_single d]
    · simp only [le_add_iff_nonneg_right, zero_le, add_tsub_cancel_left, le_refl, and_self,
        ↓reduceIte, hfd, hge]
    · intro i hi hne
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hgt : ¬ (d + e - i ≤ e) := by omega
      simp [hgt]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have htop_ne : lcP * (x ^ d * lcQ * (x ^ d)⁻¹) ≠ 0 := by
    have hxpow : x ^ d ≠ 0 := pow_ne_zero d hx
    exact mul_ne_zero hlcP (mul_ne_zero (mul_ne_zero hxpow hlcQ) (inv_ne_zero hxpow))
  refine ⟨coeff, hcoeff_mem, hcoeff_top, htop_ne, ?_⟩
  rw [Finset.sum_mul]
  have hprod : ∑ i ∈ Finset.range (d + 1), (f i * x ^ i) * ∑ j ∈ Finset.range (e + 1), g j * x ^ j =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (f i * (x ^ i * g j * (x ^ i)⁻¹)) * x ^ (i + j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hxpow : x ^ i ≠ 0 := pow_ne_zero i hx
    calc (f i * x ^ i) * (g j * x ^ j)
        = f i * ((x ^ i * g j * (x ^ i)⁻¹) * x ^ i) * x ^ j := by
          simp only [mul_assoc, inv_mul_cancel_left₀ hxpow]
      _ = (f i * (x ^ i * g j * (x ^ i)⁻¹)) * x ^ (i + j) := by
          rw [pow_add]; simp only [mul_assoc]
  rw [hprod]
  have hreidx : ∑ k ∈ Finset.range (d + e + 1), coeff k * x ^ k =
      ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + e + 1),
        (if i ≤ k ∧ k - i ≤ e then f i * (x ^ i * g (k - i) * (x ^ i)⁻¹) else 0) * x ^ k := by
    dsimp only [coeff]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hreidx]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfilt : ∑ k ∈ Finset.range (d + e + 1),
      (if i ≤ k ∧ k - i ≤ e then f i * (x ^ i * g (k - i) * (x ^ i)⁻¹) else 0) * x ^ k =
      ∑ k ∈ (Finset.range (d + e + 1)).filter (fun k => i ≤ k ∧ k - i ≤ e),
        f i * (x ^ i * g (k - i) * (x ^ i)⁻¹) * x ^ k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_nbij (fun j => i + j) ?_ ?_ ?_ ?_
  · intro j hj
    have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨Nat.le_add_right i j, by omega⟩⟩
  · intro j₁ _ j₂ _ hEq
    exact Nat.add_left_cancel hEq
  · intro k hk
    have hkm := Finset.mem_filter.mp hk
    refine ⟨k - i, Finset.mem_range.mpr (by omega), ?_⟩
    exact Nat.add_sub_of_le hkm.2.1
  · intro j _
    simp

private lemma left_ore_inHx {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x) :
    ∀ (N : ℕ) (P Q : D) (d e : ℕ) (lcP lcQ : D),
      d + e ≤ N → hasDeg h x P d lcP → hasDeg h x Q e lcQ →
      ∃ C W : D, inHx h x C ∧ inHx h x W ∧ C ≠ 0 ∧ W ≠ 0 ∧ C * P = W * Q := by
  intro N
  induction N with
  | zero =>
    intro P Q d e lcP lcQ hle hP hQ
    have hd0 : d = 0 := by omega
    have he0 : e = 0 := by omega
    subst hd0; subst he0
    obtain ⟨f, hf, hfd, hlcP, hPeq⟩ := hP
    obtain ⟨g, hg, hge, hlcQ, hQeq⟩ := hQ
    have hPval : P = lcP := by simpa [hfd] using hPeq
    have hQval : Q = lcQ := by simpa [hge] using hQeq
    refine ⟨lcQ, lcP, inHx_of_ratSet (hge ▸ hg 0 le_rfl), inHx_of_ratSet (hfd ▸ hf 0 le_rfl),
      hlcQ, hlcP, ?_⟩
    rw [hPval, hQval, ratSet_comm (hge ▸ hg 0 le_rfl) (hfd ▸ hf 0 le_rfl)]
  | succ N ih =>
    intro P Q d e lcP lcQ hle hP hQ
    have hstep : ∀ (P₁ Q₁ : D) (d₁ e₁ : ℕ) (lcP₁ lcQ₁ : D),
        d₁ + e₁ ≤ N + 1 → e₁ ≤ d₁ → hasDeg h x P₁ d₁ lcP₁ → hasDeg h x Q₁ e₁ lcQ₁ →
        ∃ C W : D, inHx h x C ∧ inHx h x W ∧ C ≠ 0 ∧ W ≠ 0 ∧ C * P₁ = W * Q₁ := by
      intro P₁ Q₁ d₁ e₁ lcP₁ lcQ₁ hle₁ hed₁ hP₁ hQ₁
      let k := d₁ - e₁
      have hke : k + e₁ = d₁ := Nat.sub_add_cancel hed₁
      have hlcQ_mem : lcQ₁ ∈ ratSet h := hasDeg_lc_mem hQ₁
      have hlcQ_ne : lcQ₁ ≠ 0 := hasDeg_lc_ne hQ₁
      have hlcP_mem : lcP₁ ∈ ratSet h := hasDeg_lc_mem hP₁
      have hlcP_ne : lcP₁ ≠ 0 := hasDeg_lc_ne hP₁
      have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx
      let s : D := x ^ k * lcQ₁ * (x ^ k)⁻¹
      have hs_mem : s ∈ ratSet h := pow_x_conj_ratSet hx hhx k hlcQ_mem
      have hs_ne : s ≠ 0 := mul_ne_zero (mul_ne_zero hxk_ne hlcQ_ne) (inv_ne_zero hxk_ne)
      let c : D := lcP₁ * s⁻¹
      have hc_mem : c ∈ ratSet h := ratSet_mul hlcP_mem (ratSet_inv hs_mem)
      have hc_ne : c ≠ 0 := mul_ne_zero hlcP_ne (inv_ne_zero hs_ne)
      let M : D := c * x ^ k
      have hM_deg : hasDeg h x M k c := hasDeg_monomial k hc_mem hc_ne
      have hMQ_deg : hasDeg h x (M * Q₁) (k + e₁) (c * s) := hasDeg_mul hx hhx hM_deg hQ₁
      have hcs : c * s = lcP₁ := by
        dsimp only [c]
        rw [mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]
      rw [hke, hcs] at hMQ_deg
      by_cases hR0 : P₁ - M * Q₁ = 0
      · have heq : P₁ = M * Q₁ := sub_eq_zero.mp hR0
        refine ⟨1, M, inHx_of_ratSet (ratSet_one h), hasDeg_inHx hM_deg, one_ne_zero,
          mul_ne_zero hc_ne hxk_ne, ?_⟩
        rw [one_mul, heq]
      · obtain ⟨f₁, hf₁, hfd₁, _, hP₁eq⟩ := hP₁
        obtain ⟨f₂, hf₂, hfd₂, _, hMQeq⟩ := hMQ_deg
        have hReq : P₁ - M * Q₁ = ∑ j ∈ Finset.range d₁, (f₁ j - f₂ j) * x ^ j := by
          rw [hP₁eq, hMQeq, ← Finset.sum_sub_distrib, Finset.sum_range_succ, hfd₁, hfd₂,
            sub_self, add_zero]
          apply Finset.sum_congr rfl; intro j _; rw [sub_mul]
        have hRmem : ∀ j < d₁, f₁ j - f₂ j ∈ ratSet h := fun j hj =>
          ratSet_sub (hf₁ j (le_of_lt hj)) (hf₂ j (le_of_lt hj))
        rw [hReq] at hR0
        obtain ⟨d', hd'lt, lcR, hRdeg⟩ := hasDeg_exists_of_sum d₁ (fun j => f₁ j - f₂ j) hRmem hR0
        rw [← hReq] at hRdeg
        obtain ⟨C, W, hCin, hWin, hCne, hWne, hCW⟩ :=
          ih (P₁ - M * Q₁) Q₁ d' e₁ lcR lcQ₁ (by omega) hRdeg hQ₁
        have hCP : C * P₁ = (C * M + W) * Q₁ := by
          calc C * P₁ = C * (M * Q₁ + (P₁ - M * Q₁)) := by rw [add_sub_cancel]
            _ = C * M * Q₁ + C * (P₁ - M * Q₁) := by rw [mul_add, ← mul_assoc]
            _ = C * M * Q₁ + W * Q₁ := by rw [hCW]
            _ = (C * M + W) * Q₁ := by rw [add_mul]
        have hP₁ne : P₁ ≠ 0 := by
          intro h0
          rw [h0] at hP₁eq
          exact hlcP_ne (hfd₁ ▸ evalX_eq_zero_imp hx hhx (d₁ + 1) f₁
            (fun j hj => hf₁ j (Nat.lt_succ_iff.mp hj)) hP₁eq.symm d₁ (Nat.lt_succ_self d₁))
        have hCMW_ne : C * M + W ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hCP
          exact mul_ne_zero hCne hP₁ne hCP
        exact ⟨C, C * M + W, hCin, inHx_add (inHx_mul hx hhx hCin (hasDeg_inHx hM_deg)) hWin,
          hCne, hCMW_ne, hCP⟩
    by_cases hed : e ≤ d
    · exact hstep P Q d e lcP lcQ hle hed hP hQ
    · obtain ⟨C, W, hCin, hWin, hCne, hWne, hCW⟩ :=
        hstep Q P e d lcQ lcP (by omega) (by omega) hQ hP
      exact ⟨W, C, hWin, hCin, hWne, hCne, hCW.symm⟩

private lemma poly_eq_zero_of_inf_roots {P : Polynomial ℂ} {f : ℕ → ℂ}
    (hf : Function.Injective f) (hroots : ∀ k : ℕ, P.eval (f k) = 0) : P = 0 := by
  by_contra hP
  have hmem : ∀ k : ℕ, f k ∈ P.roots.toFinset := fun k =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hroots k))
  have hcard : ∀ N : ℕ, N ≤ P.roots.toFinset.card := by
    intro N
    have hsub : (Finset.range N).image f ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact hmem k
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image f).card := (Finset.card_image_of_injective _ hf).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hlt := hcard (P.roots.toFinset.card + 1)
  omega

private lemma poly_linear_of_shift_eq {m : ℤ} (hm : m ≠ 0) {P Q : Polynomial ℂ}
    (hQ : Q ≠ 0)
    (heq : P * Q.comp (Polynomial.X - Polynomial.C (m : ℂ)) =
      (P.comp (Polynomial.X - Polynomial.C (m : ℂ)) +
        Q.comp (Polynomial.X - Polynomial.C (m : ℂ))) * Q) :
    ∃ β : ℂ, P = (Polynomial.C ((m : ℂ)⁻¹) * Polynomial.X + Polynomial.C β) * Q := by
  let d : Polynomial ℂ := EuclideanDomain.gcd P Q
  have hd_ne : d ≠ 0 := by
    intro h0
    have hdvd : d ∣ Q := EuclideanDomain.gcd_dvd_right P Q
    rw [h0, zero_dvd_iff] at hdvd
    exact hQ hdvd
  obtain ⟨P', hP'⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨Q', hQ'⟩ := EuclideanDomain.gcd_dvd_right P Q
  have hQ'_ne : Q' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ'; exact hQ hQ'
  have hcop : IsCoprime P' Q' := by
    let ga : Polynomial ℂ := EuclideanDomain.gcdA P Q
    let gb : Polynomial ℂ := EuclideanDomain.gcdB P Q
    refine ⟨ga, gb, ?_⟩
    have hbez : d = P * ga + Q * gb := EuclideanDomain.gcd_eq_gcd_ab P Q
    have hring : ∀ (u a b c e : Polynomial ℂ), u * (a * c + b * e) = u * c * a + u * e * b :=
      fun _ _ _ _ _ => by ring
    have hmul : d * (ga * P' + gb * Q') = d * 1 := by
      calc d * (ga * P' + gb * Q')
          = d * P' * ga + d * Q' * gb := hring d ga gb P' Q'
        _ = P * ga + Q * gb := by rw [← hP', ← hQ']
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd_ne hmul
  set ds : Polynomial ℂ := d.comp (Polynomial.X - Polynomial.C (m : ℂ))
  set Ps : Polynomial ℂ := P'.comp (Polynomial.X - Polynomial.C (m : ℂ))
  set Qs : Polynomial ℂ := Q'.comp (Polynomial.X - Polynomial.C (m : ℂ))
  have hd_shift_ne : ds ≠ 0 := by
    intro h0
    have h1 : ds.comp (Polynomial.X + Polynomial.C (m : ℂ)) = d := by
      dsimp only [ds]
      rw [Polynomial.comp_assoc]
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right,
        Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at h1
    exact hd_ne h1.symm
  have heq' : P' * Qs = (Ps + Qs) * Q' := by
    have hmul : d * ds * (P' * Qs) = d * ds * ((Ps + Qs) * Q') := by
      have hdsPs : ds * Ps = P.comp (Polynomial.X - Polynomial.C (m : ℂ)) := by
        dsimp only [ds, Ps]; rw [← Polynomial.mul_comp, ← hP']
      have hdsQs : ds * Qs = Q.comp (Polynomial.X - Polynomial.C (m : ℂ)) := by
        dsimp only [ds, Qs]; rw [← Polynomial.mul_comp, ← hQ']
      have heq1 : (d * P') * (ds * Qs) = (ds * Ps + ds * Qs) * (d * Q') := by
        rw [← hP', ← hQ', hdsPs, hdsQs]; exact heq
      calc d * ds * (P' * Qs)
          = (d * P') * (ds * Qs) := by ring
        _ = (ds * Ps + ds * Qs) * (d * Q') := heq1
        _ = d * ds * ((Ps + Qs) * Q') := by ring
    exact mul_left_cancel₀ (mul_ne_zero hd_ne hd_shift_ne) hmul
  have hQ'_deg0 : Q'.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < Q'.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q' (ne_of_gt hdeg_pos)
    have hQ'_roots : ∀ k : ℕ, Q'.eval (α - (k : ℂ) * (m : ℂ)) = 0 := by
      intro k
      induction k with
      | zero => simpa using hα
      | succ k ih =>
        have hP_ne : P'.eval (α - (k : ℂ) * (m : ℂ)) ≠ 0 := by
          intro hP0
          obtain ⟨a, b, hab⟩ := hcop
          have h1 := congrArg (Polynomial.eval (α - (k : ℂ) * (m : ℂ))) hab
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hP0, ih,
            mul_zero, add_zero] at h1
          exact zero_ne_one h1
        have hev := congrArg (Polynomial.eval (α - (k : ℂ) * (m : ℂ))) heq'
        simp only [Qs, Ps, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih, mul_zero] at hev
        have hzero : Q'.eval (α - (k : ℂ) * (m : ℂ) - (m : ℂ)) = 0 :=
          (mul_eq_zero.mp hev).resolve_left hP_ne
        have harg : α - ((k + 1 : ℕ) : ℂ) * (m : ℂ) = α - (k : ℂ) * (m : ℂ) - (m : ℂ) := by
          push_cast; ring
        rw [harg]
        exact hzero
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hinj : Function.Injective (fun k : ℕ => α - (k : ℂ) * (m : ℂ)) := by
      intro k₁ k₂ h12
      have h1 : (k₁ : ℂ) * (m : ℂ) = (k₂ : ℂ) * (m : ℂ) := by linear_combination -h12
      exact Nat.cast_injective (mul_right_cancel₀ hmC h1)
    exact hQ'_ne (poly_eq_zero_of_inf_roots hinj hQ'_roots)
  have hQ'_C : Q' = Polynomial.C (Q'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ'_deg0
  have hq0_ne : Q'.coeff 0 ≠ 0 := by
    intro h0; apply hQ'_ne; rw [hQ'_C, h0, map_zero]
  let P₁ : Polynomial ℂ := Polynomial.C (Q'.coeff 0)⁻¹ * P'
  have hP₁_shift : P₁ = P₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) + 1 := by
    have hQ'_comp : Qs = Polynomial.C (Q'.coeff 0) := by
      dsimp only [Qs]
      conv_lhs => rw [hQ'_C]
      rw [Polynomial.C_comp]
    have hmul : Polynomial.C (Q'.coeff 0) * P₁ =
        Polynomial.C (Q'.coeff 0) * (P₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) + 1) := by
      dsimp only [P₁]
      rw [Polynomial.mul_comp, Polynomial.C_comp]
      have hC_inv : Polynomial.C (Q'.coeff 0) * Polynomial.C (Q'.coeff 0)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hq0_ne, map_one]
      have heq'' : P' * Polynomial.C (Q'.coeff 0) =
          (Ps + Polynomial.C (Q'.coeff 0)) * Polynomial.C (Q'.coeff 0) := by
        calc P' * Polynomial.C (Q'.coeff 0) = P' * Qs := by rw [hQ'_comp]
          _ = (Ps + Qs) * Q' := heq'
          _ = (Ps + Polynomial.C (Q'.coeff 0)) * Polynomial.C (Q'.coeff 0) := by
              rw [hQ'_comp, ← hQ'_C]
      have hP'_eq : P' = Ps + Polynomial.C (Q'.coeff 0) :=
        mul_right_cancel₀ (by simpa using hq0_ne) heq''
      calc Polynomial.C (Q'.coeff 0) * (Polynomial.C (Q'.coeff 0)⁻¹ * P')
          = P' := by rw [← mul_assoc, hC_inv, one_mul]
        _ = Ps + Polynomial.C (Q'.coeff 0) := hP'_eq
        _ = Polynomial.C (Q'.coeff 0) * (Polynomial.C (Q'.coeff 0)⁻¹ * Ps + 1) := by
            rw [mul_add, ← mul_assoc, hC_inv, one_mul, mul_one]
    exact mul_left_cancel₀ (by simpa using hq0_ne) hmul
  have heval_km : ∀ k : ℕ, P₁.eval ((k : ℂ) * (m : ℂ)) = P₁.eval 0 + (k : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := congrArg (Polynomial.eval (((k + 1 : ℕ) : ℂ) * (m : ℂ))) hP₁_shift
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at h1
      have harg : ((k + 1 : ℕ) : ℂ) * (m : ℂ) - (m : ℂ) = (k : ℂ) * (m : ℂ) := by
        push_cast; ring
      rw [harg, ih] at h1
      rw [h1]; push_cast; ring
  let β : ℂ := P₁.eval 0
  let L : Polynomial ℂ := Polynomial.C ((m : ℂ)⁻¹) * Polynomial.X + Polynomial.C β
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hdiff_roots : ∀ k : ℕ, (P₁ - L).eval ((k : ℂ) * (m : ℂ)) = 0 := by
    intro k
    simp only [Polynomial.eval_sub, heval_km k, L, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, β]
    have hmul : (m : ℂ)⁻¹ * ((k : ℂ) * (m : ℂ)) = (k : ℂ) := by
      rw [mul_comm (k : ℂ), ← mul_assoc, inv_mul_cancel₀ hmC, one_mul]
    rw [hmul]
    ring
  have hinj : Function.Injective (fun k : ℕ => (k : ℂ) * (m : ℂ)) := by
    intro k₁ k₂ h12
    exact Nat.cast_injective (mul_right_cancel₀ hmC h12)
  have hP₁_eq_L : P₁ = L := sub_eq_zero.mp (poly_eq_zero_of_inf_roots hinj hdiff_roots)
  refine ⟨β, ?_⟩
  have hP'eq : P' = L * Polynomial.C (Q'.coeff 0) := by
    rw [← hP₁_eq_L]
    dsimp only [P₁]
    rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0_ne, map_one, one_mul]
  calc P = d * P' := hP'
    _ = d * (L * Polynomial.C (Q'.coeff 0)) := by rw [hP'eq]
    _ = L * (d * Polynomial.C (Q'.coeff 0)) := by ring
    _ = L * (d * Q') := by rw [← hQ'_C]
    _ = L * Q := by rw [← hQ']

private lemma algEquiv_pow_linear {D : Type*} [Ring D] [Algebra ℂ D]
    (g : D ≃ₐ[ℂ] D) {h : D} {α β : ℂ}
    (hgh : g h = algebraMap ℂ D α * h + algebraMap ℂ D β) :
    ∀ k : ℕ, (g ^ k) h = algebraMap ℂ D (α ^ k) * h +
      algebraMap ℂ D (∑ j ∈ Finset.range k, α ^ j * β) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (g ^ (k + 1)) h = g ((g ^ k) h) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [hstep, ih, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hgh, mul_add,
      ← mul_assoc, ← map_mul, ← map_mul, add_assoc, ← map_add, Finset.sum_range_succ, pow_succ]
    congr 2
    rw [add_comm]

end OMA.P_mo_458772_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1.H2 := by
  open OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1 in
  open OMA.P_mo_458772_R1_H3_R1_H1_R1_H1_R1_H2 in
  intro D _ _ g p hp hpow hne h x hx hhx hfrac ⟨p₁, q₁, hq₁, hgh⟩
  have hgh_rat : g h ∈ ratSet h := ⟨p₁, q₁, hq₁, hgh⟩
  have h_ne0 : h ≠ 0 := by
    intro h0; rw [h0, zero_mul, mul_zero, sub_self] at hhx; exact hx hhx.symm
  have h_ne_neg1 : h + 1 ≠ 0 := by
    intro h0
    have h1 : h = -1 := eq_neg_of_add_eq_zero_left h0
    rw [h1] at hhx
    simp at hhx
    exact hx hhx.symm
  have hgh_ne0 : g h ≠ 0 := by
    intro h0; exact h_ne0 (g.injective (by rw [h0, map_zero]))
  have hgh1_ne0 : g h + 1 ≠ 0 := by
    intro h0
    have h1 : g (h + 1) = 0 := by rw [map_add, map_one, h0]
    exact h_ne_neg1 (g.injective (by rw [h1, map_zero]))
  let y : D := g x
  have hy_ne : y ≠ 0 := by
    intro h0; exact hx (g.injective (by rw [map_zero]; exact h0))
  have hghy : g h * y = y * (g h + 1) := by
    have h1 := congrArg g (h_mul_x_eq hhx)
    simpa [y, map_mul, map_add, map_one] using h1
  -- Write y = C⁻¹ * W with C, W ∈ inHx h x, C ≠ 0, W ≠ 0 via left Ore.
  obtain ⟨a₀, ha₀, b₀, hb₀, hb₀_ne, hyab⟩ := hfrac y
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hyab; exact hy_ne hyab
  obtain ⟨da, lca, ha_deg⟩ := hasDeg_exists (adjoin_subset_inHx hx hhx ha₀) ha₀_ne
  obtain ⟨db, lcb, hb_deg⟩ := hasDeg_exists (adjoin_subset_inHx hx hhx hb₀) hb₀_ne
  obtain ⟨C, W, hCin, hWin, hCne, hWne, hCaW⟩ :=
    left_ore_inHx hx hhx (da + db) a₀ b₀ da db lca lcb le_rfl ha_deg hb_deg
  have hCyW : C * y = W := by
    rw [hyab, ← mul_assoc, hCaW, mul_assoc, mul_inv_cancel₀ hb₀_ne, mul_one]
  -- Apply left Ore to C * g h and C.
  have hCgh_in : inHx h x (C * g h) := inHx_mul hx hhx hCin (inHx_of_ratSet hgh_rat)
  have hCgh_ne : C * g h ≠ 0 := mul_ne_zero hCne hgh_ne0
  obtain ⟨dC, lcC, hC_deg⟩ := hasDeg_exists hCin hCne
  obtain ⟨dW, lcW, hW_deg⟩ := hasDeg_exists hWin hWne
  have hCgh_deg : hasDeg h x (C * g h) (dC + 0) (lcC * (x ^ dC * g h * (x ^ dC)⁻¹)) :=
    hasDeg_mul hx hhx hC_deg (hasDeg_of_ratSet hgh_rat hgh_ne0)
  obtain ⟨U, V, hUin, hVin, hUne, hVne, hUCV⟩ :=
    left_ore_inHx hx hhx (dC + 0 + dC) (C * g h) C (dC + 0) dC _ lcC le_rfl hCgh_deg hC_deg
  have hUWV : U * (W * (g h + 1)) = V * W := by
    calc U * (W * (g h + 1))
        = U * ((C * y) * (g h + 1)) := by rw [← hCyW]
      _ = U * (C * (y * (g h + 1))) := by simp only [mul_assoc]
      _ = U * (C * (g h * y)) := by rw [← hghy]
      _ = (U * (C * g h)) * y := by simp only [mul_assoc]
      _ = (V * C) * y := by rw [hUCV]
      _ = V * W := by rw [mul_assoc, hCyW]
  -- Extract degree & leading coefficient equations.
  obtain ⟨dU, lcU, hU_deg⟩ := hasDeg_exists hUin hUne
  obtain ⟨dV, lcV, hV_deg⟩ := hasDeg_exists hVin hVne
  have hUC_deg := hasDeg_mul hx hhx hU_deg hC_deg
  have hVC_deg := hasDeg_mul hx hhx hV_deg hC_deg
  have hUCgh_deg := hasDeg_mul hx hhx hUC_deg (hasDeg_of_ratSet hgh_rat hgh_ne0)
  rw [← mul_assoc] at hUCV
  have hEq1 := hasDeg_unique hx hhx hUCgh_deg (hUCV ▸ hVC_deg)
  have hdUV : dU = dV := by omega
  have hUW_deg := hasDeg_mul hx hhx hU_deg hW_deg
  have hVW_deg := hasDeg_mul hx hhx hV_deg hW_deg
  have hUWgh1_deg := hasDeg_mul hx hhx hUW_deg
    (hasDeg_of_ratSet (ratSet_add hgh_rat (ratSet_one h)) hgh1_ne0)
  rw [← mul_assoc] at hUWV
  have hEq2 := hasDeg_unique hx hhx hUWgh1_deg (hUWV ▸ hVW_deg)
  -- Cancel lcC and lcW to equate the two shifted forms.
  have hlcU_mem : lcU ∈ ratSet h := hasDeg_lc_mem hU_deg
  have hlcU_ne : lcU ≠ 0 := hasDeg_lc_ne hU_deg
  have hlcC_shift_ne : x ^ dU * lcC * (x ^ dU)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero dU hx) (hasDeg_lc_ne hC_deg))
      (inv_ne_zero (pow_ne_zero dU hx))
  have hlcW_shift_ne : x ^ dU * lcW * (x ^ dU)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero dU hx) (hasDeg_lc_ne hW_deg))
      (inv_ne_zero (pow_ne_zero dU hx))
  have hlc1 : lcU * (x ^ (dU + dC) * g h * (x ^ (dU + dC))⁻¹) = lcV := by
    have h1 := hEq1.2
    rw [← hdUV] at h1
    have hcomm : (lcU * (x ^ dU * lcC * (x ^ dU)⁻¹)) * (x ^ (dU + dC) * g h * (x ^ (dU + dC))⁻¹) =
        (lcU * (x ^ (dU + dC) * g h * (x ^ (dU + dC))⁻¹)) * (x ^ dU * lcC * (x ^ dU)⁻¹) := by
      rw [mul_assoc lcU, mul_assoc lcU, ratSet_comm (pow_x_conj_ratSet hx hhx dU (hasDeg_lc_mem hC_deg))
        (pow_x_conj_ratSet hx hhx (dU + dC) hgh_rat)]
    rw [hcomm] at h1
    exact mul_right_cancel₀ hlcC_shift_ne h1
  have hlc2 : lcU * (x ^ (dU + dW) * (g h + 1) * (x ^ (dU + dW))⁻¹) = lcV := by
    have h2 := hEq2.2
    rw [← hdUV] at h2
    have hcomm : (lcU * (x ^ dU * lcW * (x ^ dU)⁻¹)) *
        (x ^ (dU + dW) * (g h + 1) * (x ^ (dU + dW))⁻¹) =
        (lcU * (x ^ (dU + dW) * (g h + 1) * (x ^ (dU + dW))⁻¹)) *
          (x ^ dU * lcW * (x ^ dU)⁻¹) := by
      rw [mul_assoc lcU, mul_assoc lcU, ratSet_comm (pow_x_conj_ratSet hx hhx dU (hasDeg_lc_mem hW_deg))
        (pow_x_conj_ratSet hx hhx (dU + dW) (ratSet_add hgh_rat (ratSet_one h)))]
    rw [hcomm] at h2
    exact mul_right_cancel₀ hlcW_shift_ne h2
  have hshift_eq : x ^ (dU + dC) * g h * (x ^ (dU + dC))⁻¹ =
      x ^ (dU + dW) * (g h + 1) * (x ^ (dU + dW))⁻¹ :=
    mul_left_cancel₀ hlcU_ne (hlc1.trans hlc2.symm)
  let m : ℤ := (dW : ℤ) - (dC : ℤ)
  have hgh_shift : g h = x ^ m * (g h + 1) * (x ^ m)⁻¹ := by
    have h1 : x ^ ((dU + dC : ℕ) : ℤ) * g h * (x ^ ((dU + dC : ℕ) : ℤ))⁻¹ =
        x ^ ((dU + dW : ℕ) : ℤ) * (g h + 1) * (x ^ ((dU + dW : ℕ) : ℤ))⁻¹ := by
      simpa only [zpow_natCast] using hshift_eq
    have hexp : -((dU + dC : ℕ) : ℤ) + ((dU + dW : ℕ) : ℤ) = m := by
      dsimp only [m]; push_cast; ring
    have hx1 : x ^ ((dU + dC : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hx
    have hconj := congrArg (fun z => (x ^ ((dU + dC : ℕ) : ℤ))⁻¹ * z * x ^ ((dU + dC : ℕ) : ℤ)) h1
    have hlhs : (x ^ ((dU + dC : ℕ) : ℤ))⁻¹ *
        (x ^ ((dU + dC : ℕ) : ℤ) * g h * (x ^ ((dU + dC : ℕ) : ℤ))⁻¹) *
        x ^ ((dU + dC : ℕ) : ℤ) = g h := by
      set X : D := x ^ ((dU + dC : ℕ) : ℤ)
      calc X⁻¹ * (X * g h * X⁻¹) * X
          = (X⁻¹ * X) * g h * (X⁻¹ * X) := by simp only [mul_assoc]
        _ = g h := by rw [inv_mul_cancel₀ hx1, one_mul, mul_one]
    have hpowL : (x ^ ((dU + dC : ℕ) : ℤ))⁻¹ * x ^ ((dU + dW : ℕ) : ℤ) = x ^ m := by
      rw [← zpow_neg, ← zpow_add₀ hx, hexp]
    have hpowR : (x ^ ((dU + dW : ℕ) : ℤ))⁻¹ * x ^ ((dU + dC : ℕ) : ℤ) = (x ^ m)⁻¹ := by
      rw [← zpow_neg, ← zpow_add₀ hx, ← zpow_neg]
      congr 1
      dsimp only [m]; push_cast; ring
    have hrhs : (x ^ ((dU + dC : ℕ) : ℤ))⁻¹ *
        (x ^ ((dU + dW : ℕ) : ℤ) * (g h + 1) * (x ^ ((dU + dW : ℕ) : ℤ))⁻¹) *
        x ^ ((dU + dC : ℕ) : ℤ) = x ^ m * (g h + 1) * (x ^ m)⁻¹ := by
      calc (x ^ ((dU + dC : ℕ) : ℤ))⁻¹ *
              (x ^ ((dU + dW : ℕ) : ℤ) * (g h + 1) * (x ^ ((dU + dW : ℕ) : ℤ))⁻¹) *
              x ^ ((dU + dC : ℕ) : ℤ)
          = ((x ^ ((dU + dC : ℕ) : ℤ))⁻¹ * x ^ ((dU + dW : ℕ) : ℤ)) * (g h + 1) *
              ((x ^ ((dU + dW : ℕ) : ℤ))⁻¹ * x ^ ((dU + dC : ℕ) : ℤ)) := by
            simp only [mul_assoc]
        _ = x ^ m * (g h + 1) * (x ^ m)⁻¹ := by rw [hpowL, hpowR]
    rw [hlhs, hrhs] at hconj
    exact hconj
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, zpow_zero, one_mul, inv_one, mul_one] at hgh_shift
    have : (0 : D) = 1 := by
      calc (0 : D) = g h - g h := (sub_self _).symm
        _ = (g h + 1) - g h := by rw [← hgh_shift]
        _ = 1 := add_sub_cancel_left _ _
    exact zero_ne_one this
  -- Translate hgh_shift to Polynomial ℂ and deduce g h = (1/m)*h + β.
  have hq₁_ne : q₁ ≠ 0 := fun h0 => hq₁ (by simp [h0])
  have hxm_ne : x ^ m ≠ 0 := zpow_ne_zero m hx
  have hq₁_shift_aeval : Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) ≠ 0 := by
    rw [← zpow_x_conj_aeval hx hhx m q₁]
    exact mul_ne_zero (mul_ne_zero hxm_ne hq₁) (inv_ne_zero hxm_ne)
  have hpoly_eq : p₁ * q₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) =
      (p₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) +
        q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) * q₁ := by
    apply euler_aeval_injective hx hhx
    have hrhs_val : x ^ m * (g h + 1) * (x ^ m)⁻¹ =
        Polynomial.aeval h (p₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) +
          q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) *
        (Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))))⁻¹ := by
      have hgh1 : g h + 1 = Polynomial.aeval h (p₁ + q₁) * (Polynomial.aeval h q₁)⁻¹ := by
        rw [hgh, map_add, add_mul, mul_inv_cancel₀ hq₁]
      rw [hgh1]
      have hQinv : x ^ m * (Polynomial.aeval h q₁)⁻¹ * (x ^ m)⁻¹ =
          (Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))))⁻¹ := by
        rw [← zpow_x_conj_aeval hx hhx m q₁, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      calc x ^ m * (Polynomial.aeval h (p₁ + q₁) * (Polynomial.aeval h q₁)⁻¹) * (x ^ m)⁻¹
          = (x ^ m * Polynomial.aeval h (p₁ + q₁) * (x ^ m)⁻¹) *
              (x ^ m * (Polynomial.aeval h q₁)⁻¹ * (x ^ m)⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left₀ hxm_ne]
        _ = Polynomial.aeval h ((p₁ + q₁).comp (Polynomial.X - Polynomial.C (m : ℂ))) *
              (Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))))⁻¹ := by
            rw [zpow_x_conj_aeval hx hhx m (p₁ + q₁), hQinv]
        _ = _ := by rw [Polynomial.add_comp]
    rw [hrhs_val, hgh] at hgh_shift
    have hmul := congrArg (fun z => z * Polynomial.aeval h q₁ *
      Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ)))) hgh_shift
    rw [map_mul, map_mul]
    calc Polynomial.aeval h p₁ * Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ)))
        = Polynomial.aeval h p₁ * (Polynomial.aeval h q₁)⁻¹ * Polynomial.aeval h q₁ *
            Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) := by
          rw [mul_assoc (Polynomial.aeval h p₁), inv_mul_cancel₀ hq₁, mul_one]
      _ = Polynomial.aeval h (p₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) +
              q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) *
            (Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))))⁻¹ *
            Polynomial.aeval h q₁ *
            Polynomial.aeval h (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) := hmul
      _ = Polynomial.aeval h (p₁.comp (Polynomial.X - Polynomial.C (m : ℂ)) +
              q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))) *
            Polynomial.aeval h q₁ := by
          rw [mul_assoc _ _ (Polynomial.aeval h q₁),
            ← aeval_comm_inv h q₁ (q₁.comp (Polynomial.X - Polynomial.C (m : ℂ))),
            ← mul_assoc, mul_assoc _ (Polynomial.aeval h (q₁.comp _))⁻¹,
            inv_mul_cancel₀ hq₁_shift_aeval, mul_one]
  obtain ⟨β, hp₁_eq⟩ := poly_linear_of_shift_eq hm_ne hq₁_ne hpoly_eq
  have hgh_lin : g h = algebraMap ℂ D ((m : ℂ)⁻¹) * h + algebraMap ℂ D β := by
    rw [hgh, hp₁_eq, map_mul, mul_assoc, mul_inv_cancel₀ hq₁, mul_one]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  -- Apply g ^ p = 1 to force m ^ p = 1.
  have hgp := algEquiv_pow_linear g hgh_lin p
  rw [hpow] at hgp
  change h = algebraMap ℂ D (((m : ℂ)⁻¹) ^ p) * h +
    algebraMap ℂ D (∑ j ∈ Finset.range p, ((m : ℂ)⁻¹) ^ j * β) at hgp
  have hpoly_id : Polynomial.X =
      Polynomial.C (((m : ℂ)⁻¹) ^ p) * Polynomial.X +
        Polynomial.C (∑ j ∈ Finset.range p, ((m : ℂ)⁻¹) ^ j * β) := by
    apply euler_aeval_injective hx hhx
    simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using hgp
  have hcoeff1 : ((m : ℂ)⁻¹) ^ p = 1 := by
    have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hpoly_id
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C] at h1
    simpa using h1.symm
  have hcoeff0 : ∑ j ∈ Finset.range p, ((m : ℂ)⁻¹) ^ j * β = 0 := by
    have h0 := congrArg (fun P : Polynomial ℂ => P.coeff 0) hpoly_id
    simp only [Polynomial.coeff_X_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_zero, mul_zero, zero_add] at h0
    exact h0.symm
  have hm_pow_C : ((m : ℂ) ^ p) = 1 := by
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
    have h1 : ((m : ℂ)⁻¹) ^ p * (m : ℂ) ^ p = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hmC, one_pow]
    rw [hcoeff1, one_mul] at h1
    exact h1
  have hm_pow_Z : m ^ p = 1 := by
    have hcast : ((m ^ p : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by simpa using hm_pow_C
    exact Int.cast_injective hcast
  have hnatAbs1 : m.natAbs = 1 := by
    have h1 : m.natAbs ^ p = 1 := by
      have := congrArg Int.natAbs hm_pow_Z
      simpa [Int.natAbs_pow] using this
    by_contra hne1
    have hge2 : 2 ≤ m.natAbs := by
      have hne0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm_ne
      omega
    have hpow_ge : 2 ^ p ≤ m.natAbs ^ p := Nat.pow_le_pow_left hge2 p
    have h2p : 2 ≤ 2 ^ p := by
      have hp1 : 1 ≤ p := hp.one_le
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp1
    omega
  rcases Int.natAbs_eq m with hm1 | hmn1
  · rw [hnatAbs1] at hm1
    have hβ0 : β = 0 := by
      have hmC1 : (m : ℂ) = 1 := by exact_mod_cast hm1
      rw [hmC1] at hcoeff0
      simp only [inv_one, one_pow, one_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hcoeff0
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact (mul_eq_zero.mp hcoeff0).resolve_left hpC
    left
    rw [hgh_lin, hm1, hβ0]
    simp
  · rw [hnatAbs1] at hmn1
    have hp_even : Even p := by
      rw [hmn1] at hm_pow_Z
      have : (-1 : ℤ) ^ p = 1 := by simpa using hm_pow_Z
      exact neg_one_pow_eq_one_iff_even (by decide) |>.mp this
    have hp2 : p = 2 := by
      obtain ⟨k, hk⟩ := hp_even
      have hdvd : 2 ∣ p := ⟨k, by omega⟩
      rcases (Nat.dvd_prime hp).mp hdvd with h21 | h2p
      · omega
      · exact h2p.symm
    right
    refine ⟨hp2, β, ?_⟩
    rw [hgh_lin, hmn1]
    simp
