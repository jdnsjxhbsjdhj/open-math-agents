import OMAReductions.R_mo_458772_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1.H3` (Order-2 linearization for a negated
Euler element `g h = -h + β`).

Steps:
1. Shift `h` to `h₀ = h - (β + 1)/2` so `g h₀ = -h₀ - 1` and `h₀ * x - x * h₀ = x`.
2. Show `f := x * g x ∈ Cent_D(h₀) = ℂ(h₀)` is a nonzero even rational function `f(-T) = f(T)`.
3. Factor any nonzero even rational function over `ℂ` as `P / Q = (A * A(-X)) / (B * B(-X))`
   by strong induction on `natDegree P + natDegree Q`.
4. Rescale `x' := x * B(h₀ + 1) * A(h₀ + 1)⁻¹` so `g x' = x'⁻¹`, and transfer right-fraction
   generation via simultaneous right denominator clearing in `ℂ(h₀)[x'; σ]`.
5. Apply the Möbius change of variables `u = (x' + 1) * (x' - 1)⁻¹`,
   `v = -(1/2) * (x' - 1)^2 * d - (1/2) * (x' - 1)` where `d = x'⁻¹ * h₀`, yielding
   `v * u - u * v = 1`, `g u = -u`, `g v = -v`, and right-fraction generation by `{u, v}`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_458772_R1_H3_R1_H1_R1_H1_R1_H3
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


private lemma algEquiv_aeval {D : Type*} [Ring D] [Algebra ℂ D]
    (g : D ≃ₐ[ℂ] D) (h : D) (P : Polynomial ℂ) :
    g (Polynomial.aeval h P) = Polynomial.aeval (g h) P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]
  | monomial n a => simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.commutes]

private lemma aeval_comp_eq {D : Type*} [Ring D] [Algebra ℂ D] (h : D) (P Q : Polynomial ℂ) :
    Polynomial.aeval (Polynomial.aeval h Q) P = Polynomial.aeval h (P.comp Q) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

private lemma comp_neg_X_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    P.comp (-Polynomial.X) ≠ 0 := by
  intro h0
  have h1 : (P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := by
    rw [Polynomial.comp_assoc]
    simp only [Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  rw [h0, Polynomial.zero_comp] at h1
  exact hP h1.symm

private lemma comp_X_add_C_ne_zero {P : Polynomial ℂ} (c : ℂ) (hP : P ≠ 0) :
    P.comp (Polynomial.X + Polynomial.C c) ≠ 0 := by
  intro h0
  have h1 : (P.comp (Polynomial.X + Polynomial.C c)).comp (Polynomial.X - Polynomial.C c) = P := by
    rw [Polynomial.comp_assoc]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
      Polynomial.comp_X]
  rw [h0, Polynomial.zero_comp] at h1
  exact hP h1.symm

private lemma comp_neg_X_sub_one_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    P.comp (-Polynomial.X - 1) ≠ 0 := by
  intro h0
  have h1 : (P.comp (-Polynomial.X - 1)).comp (-Polynomial.X - 1) = P := by
    rw [Polynomial.comp_assoc]
    have hinv : (-Polynomial.X - 1 : Polynomial ℂ).comp (-Polynomial.X - 1) = Polynomial.X := by
      simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.one_comp]
      ring
    rw [hinv, Polynomial.comp_X]
  rw [h0, Polynomial.zero_comp] at h1
  exact hP h1.symm

private lemma even_poly_factor :
    ∀ (N : ℕ) (P Q : Polynomial ℂ), P.natDegree + Q.natDegree ≤ N →
      P ≠ 0 → Q ≠ 0 → P.comp (-Polynomial.X) * Q = P * Q.comp (-Polynomial.X) →
      ∃ A B : Polynomial ℂ, A ≠ 0 ∧ B ≠ 0 ∧
        P * B * B.comp (-Polynomial.X) = Q * A * A.comp (-Polynomial.X) := by
  intro N
  induction N with
  | zero =>
    intro P Q hle hP hQ _
    have hP0 : P.natDegree = 0 := by omega
    have hQ0 : Q.natDegree = 0 := by omega
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP0
    have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
    have hp0 : P.coeff 0 ≠ 0 := fun h0 => hP (by rw [hPC, h0, map_zero])
    have hq0 : Q.coeff 0 ≠ 0 := fun h0 => hQ (by rw [hQC, h0, map_zero])
    let R : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (P.coeff 0 / Q.coeff 0)
    have hRdeg : R.degree ≠ 0 := by
      have hdeg2 : R.natDegree = 2 := by
        dsimp only [R]
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      intro h0
      have : R.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root R hRdeg
    have hc2 : c ^ 2 = P.coeff 0 / Q.coeff 0 := by
      simp only [R, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc
      exact hc
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hc2
      exact div_ne_zero hp0 hq0 hc2.symm
    refine ⟨Polynomial.C c, 1, by simpa using hc_ne, one_ne_zero, ?_⟩
    rw [hPC, hQC, Polynomial.one_comp, Polynomial.C_comp, mul_one, mul_one, ← map_mul, ← map_mul]
    congr 1
    have hmul : Q.coeff 0 * c * c = Q.coeff 0 * (c ^ 2) := by ring
    rw [hmul, hc2, mul_div_cancel₀ _ hq0]
  | succ N ih =>
    intro P Q hle hP hQ heven
    have hstep : ∀ (P₁ Q₁ : Polynomial ℂ), P₁.natDegree + Q₁.natDegree ≤ N + 1 →
        0 < P₁.natDegree → P₁ ≠ 0 → Q₁ ≠ 0 →
        P₁.comp (-Polynomial.X) * Q₁ = P₁ * Q₁.comp (-Polynomial.X) →
        ∃ A B : Polynomial ℂ, A ≠ 0 ∧ B ≠ 0 ∧
          P₁ * B * B.comp (-Polynomial.X) = Q₁ * A * A.comp (-Polynomial.X) := by
      intro P₁ Q₁ hle₁ hPdeg hP₁ hQ₁ heven₁
      have hPdeg' : P₁.degree ≠ 0 :=
        ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hPdeg)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P₁ hPdeg'
      have hPa : P₁.eval a = 0 := ha
      obtain ⟨P₂, hP₂eq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hP₂ne : P₂ ≠ 0 := fun h0 => hP₁ (by rw [hP₂eq, h0, mul_zero])
      have hXa_ne : (Polynomial.X - Polynomial.C a : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero a
      have hP₂deg : P₂.natDegree + 1 = P₁.natDegree := by
        rw [hP₂eq, Polynomial.natDegree_mul hXa_ne hP₂ne, Polynomial.natDegree_X_sub_C]
        omega
      by_cases hQa : Q₁.eval a = 0
      · -- Common root a: cancel (X - C a) from both P₁ and Q₁.
        obtain ⟨Q₂, hQ₂eq⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
        have hQ₂ne : Q₂ ≠ 0 := fun h0 => hQ₁ (by rw [hQ₂eq, h0, mul_zero])
        have hQ₂deg : Q₂.natDegree + 1 = Q₁.natDegree := by
          rw [hQ₂eq, Polynomial.natDegree_mul hXa_ne hQ₂ne, Polynomial.natDegree_X_sub_C]
          omega
        have heven₂ : P₂.comp (-Polynomial.X) * Q₂ = P₂ * Q₂.comp (-Polynomial.X) := by
          set Xas := (Polynomial.X - Polynomial.C a).comp (-Polynomial.X)
          set P₂s := P₂.comp (-Polynomial.X)
          set Q₂s := Q₂.comp (-Polynomial.X)
          have h1 : Xas * P₂s * ((Polynomial.X - Polynomial.C a) * Q₂) =
              (Polynomial.X - Polynomial.C a) * P₂ * (Xas * Q₂s) := by
            simpa only [Xas, P₂s, Q₂s, ← Polynomial.mul_comp, ← hP₂eq, ← hQ₂eq] using heven₁
          have hfac : Xas * (Polynomial.X - Polynomial.C a) ≠ 0 :=
            mul_ne_zero (comp_neg_X_ne_zero hXa_ne) hXa_ne
          apply mul_left_cancel₀ hfac
          calc Xas * (Polynomial.X - Polynomial.C a) * (P₂s * Q₂)
              = Xas * P₂s * ((Polynomial.X - Polynomial.C a) * Q₂) := by ring
            _ = (Polynomial.X - Polynomial.C a) * P₂ * (Xas * Q₂s) := h1
            _ = Xas * (Polynomial.X - Polynomial.C a) * (P₂ * Q₂s) := by ring
        obtain ⟨A, B, hA, hB, hAB⟩ := ih P₂ Q₂ (by omega) hP₂ne hQ₂ne heven₂
        refine ⟨A, B, hA, hB, ?_⟩
        rw [hP₂eq, hQ₂eq]
        calc (Polynomial.X - Polynomial.C a) * P₂ * B * B.comp (-Polynomial.X)
            = (Polynomial.X - Polynomial.C a) * (P₂ * B * B.comp (-Polynomial.X)) := by ring
          _ = (Polynomial.X - Polynomial.C a) * (Q₂ * A * A.comp (-Polynomial.X)) := by rw [hAB]
          _ = (Polynomial.X - Polynomial.C a) * Q₂ * A * A.comp (-Polynomial.X) := by ring
      · -- Q₁(a) ≠ 0. Split on a = 0 vs a ≠ 0.
        by_cases ha0 : a = 0
        · subst ha0
          simp only [map_zero, sub_zero] at hP₂eq
          have heven_neg : -(P₂.comp (-Polynomial.X) * Q₁) = P₂ * Q₁.comp (-Polynomial.X) := by
            rw [hP₂eq, Polynomial.mul_comp, Polynomial.X_comp] at heven₁
            have hXne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
            apply mul_left_cancel₀ hXne
            calc Polynomial.X * -(P₂.comp (-Polynomial.X) * Q₁)
                = -Polynomial.X * P₂.comp (-Polynomial.X) * Q₁ := by ring
              _ = Polynomial.X * P₂ * Q₁.comp (-Polynomial.X) := heven₁
              _ = Polynomial.X * (P₂ * Q₁.comp (-Polynomial.X)) := by ring
          have hP₂_zero : P₂.eval 0 = 0 := by
            have hev := congrArg (Polynomial.eval 0) heven_neg
            simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_comp,
              Polynomial.eval_X, neg_zero] at hev
            have h2 : (2 : ℂ) * (P₂.eval 0 * Q₁.eval 0) = 0 := by linear_combination -hev
            have hprod0 : P₂.eval 0 * Q₁.eval 0 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
            exact (mul_eq_zero.mp hprod0).resolve_right hQa
          obtain ⟨P₃, hP₃eq⟩ := Polynomial.dvd_iff_isRoot.mpr hP₂_zero
          simp only [map_zero, sub_zero] at hP₃eq
          have hP₃ne : P₃ ≠ 0 := fun h0 => hP₂ne (by rw [hP₃eq, h0, mul_zero])
          have hP₃deg : P₃.natDegree + 1 = P₂.natDegree := by
            rw [hP₃eq, Polynomial.natDegree_mul Polynomial.X_ne_zero hP₃ne, Polynomial.natDegree_X]
            omega
          have heven₃ : P₃.comp (-Polynomial.X) * Q₁ = P₃ * Q₁.comp (-Polynomial.X) := by
            rw [hP₃eq, Polynomial.mul_comp, Polynomial.X_comp] at heven_neg
            apply mul_left_cancel₀ Polynomial.X_ne_zero
            calc Polynomial.X * (P₃.comp (-Polynomial.X) * Q₁)
                = -(-Polynomial.X * P₃.comp (-Polynomial.X) * Q₁) := by ring
              _ = Polynomial.X * P₃ * Q₁.comp (-Polynomial.X) := heven_neg
              _ = Polynomial.X * (P₃ * Q₁.comp (-Polynomial.X)) := by ring
          obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := ih P₃ Q₁ (by omega) hP₃ne hQ₁ heven₃
          let A : Polynomial ℂ := Polynomial.C Complex.I * Polynomial.X * A₁
          have hA_ne : A ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by simp [Complex.I_ne_zero]) Polynomial.X_ne_zero) hA₁
          refine ⟨A, B₁, hA_ne, hB₁, ?_⟩
          have hAA : A * A.comp (-Polynomial.X) =
              Polynomial.X * Polynomial.X * (A₁ * A₁.comp (-Polynomial.X)) := by
            dsimp only [A]
            rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
            have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
              rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
            calc Polynomial.C Complex.I * Polynomial.X * A₁ *
                    (Polynomial.C Complex.I * -Polynomial.X * A₁.comp (-Polynomial.X))
                = (Polynomial.C Complex.I * Polynomial.C Complex.I) *
                    (-(Polynomial.X * Polynomial.X * (A₁ * A₁.comp (-Polynomial.X)))) := by ring
              _ = Polynomial.X * Polynomial.X * (A₁ * A₁.comp (-Polynomial.X)) := by
                    rw [hI2]; ring
          rw [hP₂eq, hP₃eq]
          calc Polynomial.X * (Polynomial.X * P₃) * B₁ * B₁.comp (-Polynomial.X)
              = Polynomial.X * Polynomial.X * (P₃ * B₁ * B₁.comp (-Polynomial.X)) := by ring
            _ = Polynomial.X * Polynomial.X * (Q₁ * A₁ * A₁.comp (-Polynomial.X)) := by rw [hAB₁]
            _ = Q₁ * (Polynomial.X * Polynomial.X * (A₁ * A₁.comp (-Polynomial.X))) := by ring
            _ = Q₁ * (A * A.comp (-Polynomial.X)) := by rw [← hAA]
            _ = Q₁ * A * A.comp (-Polynomial.X) := by ring
        · -- a ≠ 0: deduce P₁(-a) = 0, hence P₂(-a) = 0.
          have hP_nega : P₁.eval (-a) = 0 := by
            have hev := congrArg (Polynomial.eval a) heven₁
            simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg,
              Polynomial.eval_X, hPa, zero_mul] at hev
            exact (mul_eq_zero.mp hev).resolve_right hQa
          have hP₂_nega : P₂.eval (-a) = 0 := by
            rw [hP₂eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hP_nega
            have h2a : -a - a ≠ 0 := by
              intro h0
              have : (2 : ℂ) * a = 0 := by linear_combination -h0
              exact ha0 ((mul_eq_zero.mp this).resolve_left (by norm_num))
            exact (mul_eq_zero.mp hP_nega).resolve_left h2a
          obtain ⟨P₃, hP₃eq⟩ := Polynomial.dvd_iff_isRoot.mpr hP₂_nega
          have hXpa_ne : (Polynomial.X - Polynomial.C (-a) : Polynomial ℂ) ≠ 0 :=
            Polynomial.X_sub_C_ne_zero (-a)
          have hP₃ne : P₃ ≠ 0 := fun h0 => hP₂ne (by rw [hP₃eq, h0, mul_zero])
          have hP₃deg : P₃.natDegree + 1 = P₂.natDegree := by
            rw [hP₃eq, Polynomial.natDegree_mul hXpa_ne hP₃ne, Polynomial.natDegree_X_sub_C]
            omega
          have hquad_even :
              ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a))).comp
                (-Polynomial.X) =
              (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) := by
            simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
              Polynomial.C_comp]
            rw [map_neg]
            ring
          have heven₃ : P₃.comp (-Polynomial.X) * Q₁ = P₃ * Q₁.comp (-Polynomial.X) := by
            have hP₁fac : P₁ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) * P₃ := by
              rw [hP₂eq, hP₃eq]; ring
            rw [hP₁fac, Polynomial.mul_comp, hquad_even] at heven₁
            apply mul_left_cancel₀ (mul_ne_zero hXa_ne hXpa_ne)
            calc (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                    (P₃.comp (-Polynomial.X) * Q₁)
                = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                    P₃.comp (-Polynomial.X) * Q₁ := by ring
              _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) * P₃ *
                    Q₁.comp (-Polynomial.X) := heven₁
              _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                    (P₃ * Q₁.comp (-Polynomial.X)) := by ring
          obtain ⟨A₁, B₁, hA₁, hB₁, hAB₁⟩ := ih P₃ Q₁ (by omega) hP₃ne hQ₁ heven₃
          let A : Polynomial ℂ := Polynomial.C Complex.I * (Polynomial.X - Polynomial.C a) * A₁
          have hA_ne : A ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by simp [Complex.I_ne_zero]) hXa_ne) hA₁
          refine ⟨A, B₁, hA_ne, hB₁, ?_⟩
          have hAA : A * A.comp (-Polynomial.X) =
              (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                (A₁ * A₁.comp (-Polynomial.X)) := by
            dsimp only [A]
            rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.C_comp]
            have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) * Polynomial.C Complex.I = -1 := by
              rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
            simp only [map_neg]
            calc Polynomial.C Complex.I * (Polynomial.X - Polynomial.C a) * A₁ *
                    (Polynomial.C Complex.I * (-Polynomial.X - Polynomial.C a) * A₁.comp (-Polynomial.X))
                = (Polynomial.C Complex.I * Polynomial.C Complex.I) *
                    (-(Polynomial.X - Polynomial.C a) * (Polynomial.X - -Polynomial.C a) *
                      (A₁ * A₁.comp (-Polynomial.X))) := by ring
              _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - -Polynomial.C a) *
                    (A₁ * A₁.comp (-Polynomial.X)) := by rw [hI2]; ring
          rw [hP₂eq, hP₃eq]
          calc (Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C (-a)) * P₃) *
                  B₁ * B₁.comp (-Polynomial.X)
              = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                  (P₃ * B₁ * B₁.comp (-Polynomial.X)) := by ring
            _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                  (Q₁ * A₁ * A₁.comp (-Polynomial.X)) := by rw [hAB₁]
            _ = Q₁ * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (-a)) *
                  (A₁ * A₁.comp (-Polynomial.X))) := by ring
            _ = Q₁ * (A * A.comp (-Polynomial.X)) := by rw [← hAA]
            _ = Q₁ * A * A.comp (-Polynomial.X) := by ring
    by_cases hPpos : 0 < P.natDegree
    · exact hstep P Q hle hPpos hP hQ heven
    · by_cases hQpos : 0 < Q.natDegree
      · have heven_sym : Q.comp (-Polynomial.X) * P = Q * P.comp (-Polynomial.X) := by
          rw [mul_comm (Q.comp (-Polynomial.X)), mul_comm Q]
          exact heven.symm
        obtain ⟨A, B, hA, hB, hAB⟩ := hstep Q P (by omega) hQpos hQ hP heven_sym
        exact ⟨B, A, hB, hA, hAB.symm⟩
      · exact ih P Q (by omega) hP hQ heven

private lemma aeval_comp_X_add_nat_mul {D : Type*} [Ring D] [Algebra ℂ D] {h x : D}
    (hhx : h * x - x * h = x) :
    ∀ (k : ℕ) (P : Polynomial ℂ),
      x ^ k * Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C (k : ℂ))) =
        Polynomial.aeval h P * x ^ k := by
  intro k
  induction k with
  | zero => intro P; simp
  | succ k ih =>
    intro P
    have hcomp : (P.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℂ))).comp (Polynomial.X - 1) =
        P.comp (Polynomial.X + Polynomial.C (k : ℂ)) := by
      rw [Polynomial.comp_assoc]
      have harg : (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℂ)).comp (Polynomial.X - 1) =
          Polynomial.X + Polynomial.C (k : ℂ) := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
          Nat.cast_succ, map_add, map_one]
        abel
      rw [harg]
    calc x ^ (k + 1) * Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℂ)))
        = x ^ k * (x * Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℂ)))) := by
          rw [pow_succ, mul_assoc]
      _ = x ^ k * (Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C (k : ℂ))) * x) := by
          rw [x_mul_aeval hhx, hcomp]
      _ = (x ^ k * Polynomial.aeval h (P.comp (Polynomial.X + Polynomial.C (k : ℂ)))) * x := by
          rw [← mul_assoc]
      _ = (Polynomial.aeval h P * x ^ k) * x := by rw [ih P]
      _ = Polynomial.aeval h P * x ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

private lemma adjoin_aeval_mul_mem {D : Type*} [Ring D] [Algebra ℂ D] {h x : D}
    (P : Polynomial ℂ) : Polynomial.aeval h P ∈ Algebra.adjoin ℂ ({h, x} : Set D) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [map_add]; exact Subalgebra.add_mem _ ihP ihQ
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n)

private lemma inHx_clear_denom_right {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x : D}
    (_hx : x ≠ 0) (hhx : h * x - x * h = x) :
    ∀ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet h) →
      ∃ T : Polynomial ℂ, T ≠ 0 ∧
        (∑ k ∈ Finset.range n, f k * x ^ k) * Polynomial.aeval h T ∈
          Algebra.adjoin ℂ ({h, x} : Set D) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    intro f hf
    obtain ⟨T₁, hT₁ne, hT₁mem⟩ := ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    obtain ⟨P, Q, hQ, hfn⟩ := hf n (Nat.lt_succ_self n)
    have hQne : Q ≠ 0 := fun h0 => hQ (by simp [h0])
    let Qshift : Polynomial ℂ := Q.comp (Polynomial.X + Polynomial.C (n : ℂ))
    have hQshift_ne : Qshift ≠ 0 := comp_X_add_C_ne_zero (n : ℂ) hQne
    refine ⟨T₁ * Qshift, mul_ne_zero hT₁ne hQshift_ne, ?_⟩
    rw [Finset.sum_range_succ, add_mul, map_mul]
    apply Subalgebra.add_mem
    · rw [← mul_assoc]
      exact Subalgebra.mul_mem _ hT₁mem (adjoin_aeval_mul_mem Qshift)
    · have hcomm : Polynomial.aeval h T₁ * Polynomial.aeval h Qshift =
          Polynomial.aeval h Qshift * Polynomial.aeval h T₁ := aeval_comm h T₁ Qshift
      have hterm : f n * x ^ n * (Polynomial.aeval h T₁ * Polynomial.aeval h Qshift) =
          Polynomial.aeval h P * x ^ n * Polynomial.aeval h T₁ := by
        calc f n * x ^ n * (Polynomial.aeval h T₁ * Polynomial.aeval h Qshift)
            = f n * x ^ n * (Polynomial.aeval h Qshift * Polynomial.aeval h T₁) := by rw [hcomm]
          _ = f n * (x ^ n * Polynomial.aeval h Qshift) * Polynomial.aeval h T₁ := by
              simp only [mul_assoc]
          _ = f n * (Polynomial.aeval h Q * x ^ n) * Polynomial.aeval h T₁ := by
              rw [aeval_comp_X_add_nat_mul hhx n Q]
          _ = (Polynomial.aeval h P * ((Polynomial.aeval h Q)⁻¹ * Polynomial.aeval h Q)) *
                x ^ n * Polynomial.aeval h T₁ := by
              rw [hfn]; simp only [mul_assoc]
          _ = Polynomial.aeval h P * x ^ n * Polynomial.aeval h T₁ := by
              rw [inv_mul_cancel₀ hQ, mul_one]
      rw [hterm]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (adjoin_aeval_mul_mem P)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n)) (adjoin_aeval_mul_mem T₁)

private lemma rescaled_frac {D : Type*} [DivisionRing D] [Algebra ℂ D] {h x x' c : D}
    (hx : x ≠ 0) (hx' : x' ≠ 0) (hhx : h * x - x * h = x) (hhx' : h * x' - x' * h = x')
    (hc : c ∈ ratSet h) (hxx' : x = c * x')
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹) :
    ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x'} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h, x'} : Set D), b ≠ 0 ∧ z = a * b⁻¹ := by
  have hpow : ∀ k : ℕ, ∃ ck ∈ ratSet h, x ^ k = ck * x' ^ k := by
    intro k
    induction k with
    | zero => exact ⟨1, ratSet_one h, by simp⟩
    | succ k ih =>
      obtain ⟨ck, hck, hxk⟩ := ih
      obtain ⟨c', hc', hx'c⟩ := x_mul_ratSet hx' hhx' hck
      refine ⟨c * c', ratSet_mul hc hc', ?_⟩
      calc x ^ (k + 1) = x * x ^ k := pow_succ' x k
        _ = (c * x') * (ck * x' ^ k) := by rw [hxk, hxx']
        _ = c * (x' * ck) * x' ^ k := by simp only [mul_assoc]
        _ = c * (c' * x') * x' ^ k := by rw [hx'c]
        _ = (c * c') * x' ^ (k + 1) := by rw [pow_succ']; simp only [mul_assoc]
  have hin : ∀ w : D, inHx h x w → inHx h x' w := by
    intro w hw
    obtain ⟨n, f, hf, hweq⟩ := hw
    choose ck hck hxk using hpow
    refine ⟨n, fun k => f k * ck k, fun k hk => ratSet_mul (hf k hk) (hck k), ?_⟩
    rw [hweq]
    apply Finset.sum_congr rfl
    intro k _
    rw [hxk k, mul_assoc]
  intro z
  obtain ⟨a₀, ha₀, b₀, hb₀, hb₀_ne, rfl⟩ := hfrac z
  obtain ⟨m, fa, hfa, haeq⟩ := hin a₀ (adjoin_subset_inHx hx hhx ha₀)
  obtain ⟨n, fb, hfb, hbeq⟩ := hin b₀ (adjoin_subset_inHx hx hhx hb₀)
  obtain ⟨Ta, hTa_ne, hTa_mem⟩ := inHx_clear_denom_right hx' hhx' m fa hfa
  obtain ⟨Tb, hTb_ne, hTb_mem⟩ := inHx_clear_denom_right hx' hhx' n fb hfb
  rw [← haeq] at hTa_mem
  rw [← hbeq] at hTb_mem
  let T : Polynomial ℂ := Ta * Tb
  have hT_ne : T ≠ 0 := mul_ne_zero hTa_ne hTb_ne
  have hT_aeval_ne : Polynomial.aeval h T ≠ 0 := euler_aeval_ne_zero hx' hhx' _ _ le_rfl hT_ne
  have haT : a₀ * Polynomial.aeval h T ∈ Algebra.adjoin ℂ ({h, x'} : Set D) := by
    dsimp only [T]
    rw [map_mul, ← mul_assoc]
    exact Subalgebra.mul_mem _ hTa_mem (adjoin_aeval_mul_mem Tb)
  have hbT : b₀ * Polynomial.aeval h T ∈ Algebra.adjoin ℂ ({h, x'} : Set D) := by
    dsimp only [T]
    rw [map_mul, aeval_comm h Ta Tb, ← mul_assoc]
    exact Subalgebra.mul_mem _ hTb_mem (adjoin_aeval_mul_mem Ta)
  refine ⟨a₀ * Polynomial.aeval h T, haT, b₀ * Polynomial.aeval h T, hbT,
    mul_ne_zero hb₀_ne hT_aeval_ne, ?_⟩
  rw [mul_inv_rev, mul_assoc, ← mul_assoc (Polynomial.aeval h T), mul_inv_cancel₀ hT_aeval_ne,
    one_mul]

private lemma mobius_step {D : Type*} [DivisionRing D] [Algebra ℂ D]
    {g : D ≃ₐ[ℂ] D} {h x : D}
    (hx : x ≠ 0) (hhx : h * x - x * h = x)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (hgh : g h = -h - 1) (hgx : g x = x⁻¹) :
    ∃ u v : D, v * u - u * v = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      g u ∈ Algebra.adjoin ℂ ({u, v} : Set D) ∧
      g v ∈ Algebra.adjoin ℂ ({u, v} : Set D) := by
  let d : D := x⁻¹ * h
  have hdx : d * x - x * d = 1 := by
    dsimp only [d]
    calc x⁻¹ * h * x - x * (x⁻¹ * h)
        = x⁻¹ * (h * x) - (x * x⁻¹) * h := by simp only [mul_assoc]
      _ = x⁻¹ * (x * (h + 1)) - 1 * h := by rw [h_mul_x_eq hhx, mul_inv_cancel₀ hx]
      _ = (x⁻¹ * x) * (h + 1) - h := by rw [← mul_assoc, one_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hx, one_mul, add_sub_cancel_left]
  have hxd : x * d = h := by
    dsimp only [d]; rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hgd : g d = -(x ^ 2 * d) - x := by
    calc g d = x * (-h - 1) := by
          dsimp only [d]; rw [map_mul, map_inv₀, hgx, inv_inv, hgh]
      _ = -(x * (x * d)) - x := by rw [← hxd, mul_sub, mul_neg, mul_one]
      _ = -(x ^ 2 * d) - x := by rw [sq, mul_assoc]
  have hx1_ne : x - 1 ≠ 0 := by
    intro h0
    have hx1 : x = 1 := sub_eq_zero.mp h0
    rw [hx1, mul_one, one_mul, sub_self] at hhx
    exact one_ne_zero hhx.symm
  let c2 : D := algebraMap ℂ D ((2 : ℂ)⁻¹)
  have h2_eq : (2 : D) = algebraMap ℂ D (2 : ℂ) := (map_ofNat (algebraMap ℂ D) 2).symm
  have h2ne : (2 : D) ≠ 0 := by
    rw [h2_eq]
    intro h0
    have h20 : (2 : ℂ) = 0 := (algebraMap ℂ D).injective (by rw [map_zero]; exact h0)
    norm_num at h20
  have hc2_mul : (2 : D) * c2 = 1 := by
    dsimp only [c2]
    rw [h2_eq, ← map_mul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one]
  have hc2_comm : ∀ z : D, z * c2 = c2 * z := fun z => (Algebra.commutes _ z).symm
  let u : D := (x + 1) * (x - 1)⁻¹
  let v : D := -(c2 * (x - 1) ^ 2 * d) - c2 * (x - 1)
  have hu_alt : u = 1 + 2 * (x - 1)⁻¹ := by
    dsimp only [u]
    have h1 : x + 1 = (x - 1) + 2 := by
      have h2 : (2 : D) = 1 + 1 := by norm_num
      rw [h2]; abel
    rw [h1, add_mul, mul_inv_cancel₀ hx1_ne]
  have hu1 : u - 1 = 2 * (x - 1)⁻¹ := by
    rw [hu_alt, add_sub_cancel_left]
  have hu1_ne : u - 1 ≠ 0 := by
    rw [hu1]
    exact mul_ne_zero h2ne (inv_ne_zero hx1_ne)
  have hd_x1_inv : d * (x - 1)⁻¹ - (x - 1)⁻¹ * d = -((x - 1)⁻¹ * (x - 1)⁻¹) := by
    have hcomm_x1 : d * (x - 1) - (x - 1) * d = 1 := by
      calc d * (x - 1) - (x - 1) * d = (d * x - d) - (x * d - d) := by
            simp only [mul_sub, sub_mul, mul_one, one_mul]
        _ = d * x - x * d := by abel
        _ = 1 := hdx
    have hdx1_eq : d * (x - 1) = (x - 1) * d + 1 := sub_eq_iff_eq_add'.mp hcomm_x1
    have h1 : (d * (x - 1)⁻¹ - (x - 1)⁻¹ * d) * (x - 1) = -(x - 1)⁻¹ := by
      rw [sub_mul, mul_assoc d, inv_mul_cancel₀ hx1_ne, mul_one, mul_assoc (x - 1)⁻¹, hdx1_eq,
        mul_add, ← mul_assoc, inv_mul_cancel₀ hx1_ne, one_mul, mul_one]
      abel
    calc d * (x - 1)⁻¹ - (x - 1)⁻¹ * d
        = (d * (x - 1)⁻¹ - (x - 1)⁻¹ * d) * (x - 1) * (x - 1)⁻¹ := by
          rw [mul_assoc _ (x - 1), mul_inv_cancel₀ hx1_ne, mul_one]
      _ = -(x - 1)⁻¹ * (x - 1)⁻¹ := by rw [h1]
      _ = -((x - 1)⁻¹ * (x - 1)⁻¹) := by rw [neg_mul]
  have hcomm_x1_u : (x - 1) * u = u * (x - 1) := by
    dsimp only [u]
    have hc : (x - 1) * (x + 1) = (x + 1) * (x - 1) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]; abel
    rw [← mul_assoc, hc, mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one, mul_assoc,
      inv_mul_cancel₀ hx1_ne, mul_one]
  have hvu : v * u - u * v = 1 := by
    have hcomm_sq : (x - 1) ^ 2 * u = u * (x - 1) ^ 2 := by
      rw [sq, mul_assoc, hcomm_x1_u, ← mul_assoc, hcomm_x1_u, mul_assoc]
    have hdu : d * u - u * d = -((2 : D) * ((x - 1)⁻¹ * (x - 1)⁻¹)) := by
      rw [hu_alt]
      have hcomm2 : (2 : D) * d = d * (2 : D) := Nat.cast_comm 2 d
      calc d * (1 + 2 * (x - 1)⁻¹) - (1 + 2 * (x - 1)⁻¹) * d
          = 2 * (d * (x - 1)⁻¹ - (x - 1)⁻¹ * d) := by
            rw [mul_add, mul_one, add_mul, one_mul, ← mul_assoc d 2, ← hcomm2, mul_assoc 2 d,
              mul_assoc 2, mul_sub]
            abel
        _ = -((2 : D) * ((x - 1)⁻¹ * (x - 1)⁻¹)) := by rw [hd_x1_inv, mul_neg]
    dsimp only [v]
    have h1 : (-(c2 * (x - 1) ^ 2 * d) - c2 * (x - 1)) * u -
        u * (-(c2 * (x - 1) ^ 2 * d) - c2 * (x - 1)) =
        -(c2 * (x - 1) ^ 2 * (d * u - u * d)) := by
      have hcu : u * c2 = c2 * u := hc2_comm u
      have hl : (-(c2 * (x - 1) ^ 2 * d) - c2 * (x - 1)) * u =
          -(c2 * (x - 1) ^ 2 * (d * u)) - c2 * ((x - 1) * u) := by
        simp only [sub_mul, neg_mul, mul_assoc]
      have hr : u * (-(c2 * (x - 1) ^ 2 * d) - c2 * (x - 1)) =
          -(c2 * (x - 1) ^ 2 * (u * d)) - c2 * ((x - 1) * u) := by
        have ht1 : u * (c2 * (x - 1) ^ 2 * d) = c2 * (x - 1) ^ 2 * (u * d) := by
          calc u * (c2 * (x - 1) ^ 2 * d)
              = (u * c2) * (x - 1) ^ 2 * d := by simp only [mul_assoc]
            _ = c2 * (u * (x - 1) ^ 2) * d := by rw [hcu]; simp only [mul_assoc]
            _ = c2 * ((x - 1) ^ 2 * u) * d := by rw [← hcomm_sq]
            _ = c2 * (x - 1) ^ 2 * (u * d) := by simp only [mul_assoc]
        have ht2 : u * (c2 * (x - 1)) = c2 * ((x - 1) * u) := by
          calc u * (c2 * (x - 1)) = (u * c2) * (x - 1) := by rw [← mul_assoc]
            _ = c2 * (u * (x - 1)) := by rw [hcu, mul_assoc]
            _ = c2 * ((x - 1) * u) := by rw [← hcomm_x1_u]
        rw [mul_sub, mul_neg, ht1, ht2]
      rw [hl, hr]
      simp only [mul_sub]
      abel
    rw [h1, hdu, mul_neg, neg_neg]
    have h2comm : (x - 1) ^ 2 * (2 : D) = (2 : D) * (x - 1) ^ 2 := (Nat.cast_comm 2 _).symm
    have hinv2 : (x - 1) ^ 2 * ((x - 1)⁻¹ * (x - 1)⁻¹) = 1 := by
      rw [sq, mul_assoc, ← mul_assoc (x - 1) (x - 1)⁻¹, mul_inv_cancel₀ hx1_ne, one_mul,
        mul_inv_cancel₀ hx1_ne]
    calc c2 * (x - 1) ^ 2 * ((2 : D) * ((x - 1)⁻¹ * (x - 1)⁻¹))
        = c2 * ((x - 1) ^ 2 * (2 : D)) * ((x - 1)⁻¹ * (x - 1)⁻¹) := by simp only [mul_assoc]
      _ = (c2 * (2 : D)) * ((x - 1) ^ 2 * ((x - 1)⁻¹ * (x - 1)⁻¹)) := by
          rw [h2comm]; simp only [mul_assoc]
      _ = 1 := by rw [← hc2_comm (2 : D), hc2_mul, hinv2, mul_one]
  have hgu : g u = -u := by
    dsimp only [u]
    rw [map_mul, map_inv₀, map_add, map_sub, map_one, hgx]
    have h1 : x⁻¹ + 1 = x⁻¹ * (1 + x) := by rw [mul_add, mul_one, inv_mul_cancel₀ hx]
    have h2 : x⁻¹ - 1 = x⁻¹ * (1 - x) := by rw [mul_sub, mul_one, inv_mul_cancel₀ hx]
    have h1x_ne : 1 - x ≠ 0 := by
      intro h0
      have : x - 1 = -(1 - x) := by abel
      rw [h0, neg_zero] at this
      exact hx1_ne this
    rw [h1, h2, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc x⁻¹,
      show (1 + x) * (1 - x)⁻¹ = (1 - x)⁻¹ * (1 + x) by
        have hcomm : (1 - x) * (1 + x) = (1 + x) * (1 - x) := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]; abel
        calc (1 + x) * (1 - x)⁻¹ = (1 - x)⁻¹ * ((1 - x) * (1 + x)) * (1 - x)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ h1x_ne, one_mul]
          _ = (1 - x)⁻¹ * ((1 + x) * (1 - x)) * (1 - x)⁻¹ := by rw [hcomm]
          _ = (1 - x)⁻¹ * (1 + x) := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h1x_ne, mul_one]]
    have hcommx : (1 + x) * x = x * (1 + x) := by
      simp only [mul_add, add_mul, mul_one, one_mul]
    have hcommx_inv : (1 - x)⁻¹ * x = x * (1 - x)⁻¹ := by
      have hc : (1 - x) * x = x * (1 - x) := by
        simp only [mul_sub, sub_mul, mul_one, one_mul]
      calc (1 - x)⁻¹ * x = (1 - x)⁻¹ * (x * (1 - x)) * (1 - x)⁻¹ := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h1x_ne, mul_one]
        _ = (1 - x)⁻¹ * ((1 - x) * x) * (1 - x)⁻¹ := by rw [hc]
        _ = x * (1 - x)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ h1x_ne, one_mul]
    calc x⁻¹ * ((1 - x)⁻¹ * (1 + x)) * x
        = x⁻¹ * ((1 - x)⁻¹ * ((1 + x) * x)) := by simp only [mul_assoc]
      _ = x⁻¹ * ((1 - x)⁻¹ * (x * (1 + x))) := by rw [hcommx]
      _ = x⁻¹ * (((1 - x)⁻¹ * x) * (1 + x)) := by simp only [mul_assoc]
      _ = x⁻¹ * ((x * (1 - x)⁻¹) * (1 + x)) := by rw [hcommx_inv]
      _ = (x⁻¹ * x) * ((1 - x)⁻¹ * (1 + x)) := by simp only [mul_assoc]
      _ = (1 - x)⁻¹ * (1 + x) := by rw [inv_mul_cancel₀ hx, one_mul]
      _ = -((x + 1) * (x - 1)⁻¹) := by
          have hneg : 1 - x = -(x - 1) := by abel
          rw [hneg, inv_neg, neg_mul, show (x - 1)⁻¹ * (1 + x) = (x + 1) * (x - 1)⁻¹ by
            rw [add_comm 1 x]
            have hc : (x - 1) * (x + 1) = (x + 1) * (x - 1) := by
              simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]; abel
            calc (x - 1)⁻¹ * (x + 1)
                = (x - 1)⁻¹ * ((x + 1) * (x - 1)) * (x - 1)⁻¹ := by
                  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one]
              _ = (x - 1)⁻¹ * ((x - 1) * (x + 1)) * (x - 1)⁻¹ := by rw [hc]
              _ = (x + 1) * (x - 1)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hx1_ne, one_mul]]
  have hgv : g v = -v := by
    have hgv_exp : g v = -(c2 * (x⁻¹ - 1) ^ 2 * (-(x ^ 2 * d) - x)) - c2 * (x⁻¹ - 1) := by
      have hgc2 : g c2 = c2 := AlgEquiv.commutes g _
      have hgx1 : g (x - 1) = x⁻¹ - 1 := by rw [map_sub, map_one, hgx]
      calc g v = -(g c2 * g (x - 1) ^ 2 * g d) - g c2 * g (x - 1) := by
            dsimp only [v]
            simp only [map_sub, map_neg, map_mul, map_pow]
        _ = -(c2 * (x⁻¹ - 1) ^ 2 * (-(x ^ 2 * d) - x)) - c2 * (x⁻¹ - 1) := by
            rw [hgc2, hgx1, hgd]
    rw [hgv_exp]
    have h1 : (x⁻¹ - 1) ^ 2 * x ^ 2 = (x - 1) ^ 2 := by
      have hcomm : (x⁻¹ - 1) * x = 1 - x := by rw [sub_mul, inv_mul_cancel₀ hx, one_mul]
      have hcx : (1 - x) * x = x * (1 - x) := by simp only [mul_sub, sub_mul, mul_one, one_mul]
      calc (x⁻¹ - 1) ^ 2 * x ^ 2
          = (x⁻¹ - 1) * ((x⁻¹ - 1) * x) * x := by rw [sq, sq]; simp only [mul_assoc]
        _ = (x⁻¹ - 1) * (1 - x) * x := by rw [hcomm]
        _ = (x⁻¹ - 1) * (x * (1 - x)) := by rw [mul_assoc, hcx]
        _ = ((x⁻¹ - 1) * x) * (1 - x) := by rw [← mul_assoc]
        _ = (1 - x) * (1 - x) := by rw [hcomm]
        _ = (x - 1) ^ 2 := by
            rw [sq]; simp only [mul_sub, sub_mul, mul_one, one_mul]; abel
    have h2 : (x⁻¹ - 1) ^ 2 * x - (x⁻¹ - 1) = x - 1 := by
      have hcomm : (x⁻¹ - 1) * x = 1 - x := by rw [sub_mul, inv_mul_cancel₀ hx, one_mul]
      calc (x⁻¹ - 1) ^ 2 * x - (x⁻¹ - 1)
          = (x⁻¹ - 1) * ((x⁻¹ - 1) * x) - (x⁻¹ - 1) := by rw [sq, mul_assoc]
        _ = (x⁻¹ - 1) * (1 - x) - (x⁻¹ - 1) := by rw [hcomm]
        _ = (x⁻¹ - 1) * ((1 - x) - 1) := by symm; rw [mul_sub, mul_one]
        _ = (x⁻¹ - 1) * (-x) := by congr 1; abel
        _ = -((x⁻¹ - 1) * x) := by rw [mul_neg]
        _ = -(1 - x) := by rw [hcomm]
        _ = x - 1 := by abel
    calc -(c2 * (x⁻¹ - 1) ^ 2 * (-(x ^ 2 * d) - x)) - c2 * (x⁻¹ - 1)
        = c2 * ((x⁻¹ - 1) ^ 2 * x ^ 2) * d + c2 * ((x⁻¹ - 1) ^ 2 * x - (x⁻¹ - 1)) := by
          simp only [mul_sub, mul_neg, mul_assoc]
          abel
      _ = c2 * (x - 1) ^ 2 * d + c2 * (x - 1) := by rw [h1, h2]
      _ = -v := by dsimp only [v]; abel
  -- Recover x and d in terms of u and v.
  have hx_eq : x = (u + 1) * (u - 1)⁻¹ := by
    have hu_add : u + 1 = 2 * x * (x - 1)⁻¹ := by
      rw [hu_alt]
      have h2sum : (1 : D) + 1 = 2 := by norm_num
      calc 1 + 2 * (x - 1)⁻¹ + 1 = 2 + 2 * (x - 1)⁻¹ := by rw [← h2sum]; abel
        _ = (2 * (x - 1) + 2) * (x - 1)⁻¹ := by
          rw [add_mul, mul_assoc, mul_inv_cancel₀ hx1_ne, mul_one]
        _ = 2 * x * (x - 1)⁻¹ := by
          congr 1; rw [mul_sub, mul_one]; abel
    rw [hu_add, hu1, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, ← mul_assoc (x - 1)⁻¹,
      inv_mul_cancel₀ hx1_ne, one_mul, show x * (2 : D)⁻¹ = (2 : D)⁻¹ * x by
        have hc : (2 : D) * x = x * (2 : D) := Nat.cast_comm 2 x
        calc x * (2 : D)⁻¹ = (2 : D)⁻¹ * ((2 : D) * x) * (2 : D)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
          _ = (2 : D)⁻¹ * (x * (2 : D)) * (2 : D)⁻¹ := by rw [hc]
          _ = (2 : D)⁻¹ * x := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h2ne, mul_one],
      ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  have hd_eq : d = -(c2 * (u - 1) ^ 2 * v) - c2 * (u - 1) := by
    have hu1_sq : (u - 1) ^ 2 * (x - 1) ^ 2 = (4 : D) := by
      have h1 : (u - 1) * (x - 1) = 2 := by
        rw [hu1, mul_assoc, inv_mul_cancel₀ hx1_ne, mul_one]
      have hcomm : (u - 1) * (x - 1) = (x - 1) * (u - 1) := by
        rw [hu1]
        have hc : (x - 1) * (2 : D) = (2 : D) * (x - 1) := (Nat.cast_comm 2 _).symm
        calc (2 : D) * (x - 1)⁻¹ * (x - 1) = 2 := by rw [mul_assoc, inv_mul_cancel₀ hx1_ne, mul_one]
          _ = (2 : D) * ((x - 1) * (x - 1)⁻¹) := by rw [mul_inv_cancel₀ hx1_ne, mul_one]
          _ = (x - 1) * ((2 : D) * (x - 1)⁻¹) := by rw [← mul_assoc, ← hc, mul_assoc]
      calc (u - 1) ^ 2 * (x - 1) ^ 2
          = (u - 1) * ((u - 1) * (x - 1)) * (x - 1) := by rw [sq, sq]; simp only [mul_assoc]
        _ = (u - 1) * ((x - 1) * (u - 1)) * (x - 1) := by rw [hcomm]
        _ = ((u - 1) * (x - 1)) * ((u - 1) * (x - 1)) := by simp only [mul_assoc]
        _ = (2 : D) * (2 : D) := by rw [h1]
        _ = (4 : D) := by norm_num
    have h4c2 : c2 * (4 : D) * c2 = 1 := by
      have h4 : (4 : D) = (2 : D) * (2 : D) := by norm_num
      rw [h4, ← mul_assoc, ← hc2_comm (2 : D), hc2_mul, one_mul, hc2_mul]
    have h1 : (u - 1) * (x - 1) = 2 := by
      rw [hu1, mul_assoc, inv_mul_cancel₀ hx1_ne, mul_one]
    symm
    dsimp only [v]
    have ht1 : c2 * (u - 1) ^ 2 * c2 * (x - 1) ^ 2 = c2 * ((u - 1) ^ 2 * (x - 1) ^ 2) * c2 := by
      calc c2 * (u - 1) ^ 2 * c2 * (x - 1) ^ 2
          = c2 * (u - 1) ^ 2 * (c2 * (x - 1) ^ 2) := by simp only [mul_assoc]
        _ = c2 * (u - 1) ^ 2 * ((x - 1) ^ 2 * c2) := by rw [← hc2_comm ((x - 1) ^ 2)]
        _ = c2 * ((u - 1) ^ 2 * (x - 1) ^ 2) * c2 := by simp only [mul_assoc]
    have ht2 : c2 * (u - 1) ^ 2 * c2 * (x - 1) = c2 * (u - 1) * ((u - 1) * (x - 1)) * c2 := by
      calc c2 * (u - 1) ^ 2 * c2 * (x - 1)
          = c2 * (u - 1) ^ 2 * (c2 * (x - 1)) := by simp only [mul_assoc]
        _ = c2 * (u - 1) ^ 2 * ((x - 1) * c2) := by rw [← hc2_comm (x - 1)]
        _ = c2 * (u - 1) * ((u - 1) * (x - 1)) * c2 := by rw [sq]; simp only [mul_assoc]
    calc -(c2 * (u - 1) ^ 2 * (-(c2 * (x - 1) ^ 2 * d) - c2 * (x - 1))) - c2 * (u - 1)
        = (c2 * (u - 1) ^ 2 * c2 * (x - 1) ^ 2) * d +
            (c2 * (u - 1) ^ 2 * c2 * (x - 1) - c2 * (u - 1)) := by
          simp only [mul_sub, mul_neg, mul_assoc]
          abel
      _ = (c2 * ((u - 1) ^ 2 * (x - 1) ^ 2) * c2) * d +
            (c2 * (u - 1) * ((u - 1) * (x - 1)) * c2 - c2 * (u - 1)) := by rw [ht1, ht2]
      _ = (c2 * (4 : D) * c2) * d + (c2 * (u - 1) * (2 : D) * c2 - c2 * (u - 1)) := by
          rw [hu1_sq, h1]
      _ = 1 * d + (c2 * (u - 1) * ((2 : D) * c2) - c2 * (u - 1)) := by
          rw [h4c2, mul_assoc (c2 * (u - 1))]
      _ = d := by rw [hc2_mul, mul_one, sub_self, add_zero, one_mul]
  -- Show every element of adjoin {h, x} is of the form a * ((u - 1) ^ N)⁻¹ with a ∈ adjoin {u, v}.
  have hu_mem : u ∈ Algebra.adjoin ℂ ({u, v} : Set D) := Algebra.subset_adjoin (by simp)
  have hv_mem : v ∈ Algebra.adjoin ℂ ({u, v} : Set D) := Algebra.subset_adjoin (by simp)
  have hu1_mem : u - 1 ∈ Algebra.adjoin ℂ ({u, v} : Set D) :=
    Subalgebra.sub_mem _ hu_mem (Subalgebra.one_mem _)
  have hu1_pow_cancel : ∀ (a b : ℕ), b ≤ a →
      (u - 1) ^ (a - b) * ((u - 1) ^ a)⁻¹ = ((u - 1) ^ b)⁻¹ := by
    intro a b hba
    have hsplit : (u - 1) ^ a = (u - 1) ^ b * (u - 1) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le hba]
    rw [hsplit, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu1_ne), one_mul]
  have hcomm_v_u1_pow : ∀ k : ℕ, v * (u - 1) ^ k - (u - 1) ^ k * v =
      (k : D) * (u - 1) ^ (k - 1) := by
    have hvu1 : v * (u - 1) - (u - 1) * v = 1 := by
      calc v * (u - 1) - (u - 1) * v = (v * u - v) - (u * v - v) := by
            simp only [mul_sub, sub_mul, mul_one, one_mul]
        _ = v * u - u * v := by abel
        _ = 1 := hvu
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simpa using hvu1
      | succ k =>
        have hsplit : v * (u - 1) ^ (k + 2) - (u - 1) ^ (k + 2) * v =
            (v * (u - 1) - (u - 1) * v) * (u - 1) ^ (k + 1) +
              (u - 1) * (v * (u - 1) ^ (k + 1) - (u - 1) ^ (k + 1) * v) := by
          simp only [pow_succ', mul_sub, sub_mul, mul_assoc]
          abel
        rw [hsplit, hvu1, one_mul, ih]
        simp only [Nat.add_sub_cancel]
        have hcomm : (u - 1) * (((k + 1 : ℕ) : D) * (u - 1) ^ k) =
            ((k + 1 : ℕ) : D) * (u - 1) ^ (k + 1) := by
          rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
        rw [hcomm]
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        abel
  have hpush_all : ∀ a ∈ Algebra.adjoin ℂ ({u, v} : Set D), ∀ k : ℕ,
      ∃ a' ∈ Algebra.adjoin ℂ ({u, v} : Set D), ∃ M : ℕ,
        ((u - 1) ^ k)⁻¹ * a = a' * ((u - 1) ^ M)⁻¹ := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro y hy k
      rcases Set.mem_insert_iff.mp hy with hy | hy
      · rw [hy]
        refine ⟨u, hu_mem, k, ?_⟩
        have hpow_ne : (u - 1) ^ k ≠ 0 := pow_ne_zero k hu1_ne
        have hcomm : (u - 1) ^ k * u = u * (u - 1) ^ k := by
          induction k with
          | zero => simp
          | succ k ihk =>
            have h1 : (u - 1) * u = u * (u - 1) := by
              simp only [mul_sub, sub_mul, mul_one, one_mul]
            calc (u - 1) ^ (k + 1) * u
                = (u - 1) * ((u - 1) ^ k * u) := by rw [pow_succ', mul_assoc]
              _ = (u - 1) * (u * (u - 1) ^ k) := by rw [ihk (pow_ne_zero k hu1_ne)]
              _ = ((u - 1) * u) * (u - 1) ^ k := by rw [← mul_assoc]
              _ = (u * (u - 1)) * (u - 1) ^ k := by rw [h1]
              _ = u * (u - 1) ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
        calc ((u - 1) ^ k)⁻¹ * u
            = ((u - 1) ^ k)⁻¹ * (u * (u - 1) ^ k) * ((u - 1) ^ k)⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
          _ = ((u - 1) ^ k)⁻¹ * ((u - 1) ^ k * u) * ((u - 1) ^ k)⁻¹ := by rw [hcomm]
          _ = u * ((u - 1) ^ k)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
      · rw [Set.mem_singleton_iff.mp hy]
        cases k with
        | zero => exact ⟨v, hv_mem, 0, by simp⟩
        | succ k =>
          have hpow_ne : (u - 1) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hu1_ne
          have hpow2_ne : (u - 1) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hu1_ne
          have hcast_mem : ((k + 1 : ℕ) : D) ∈ Algebra.adjoin ℂ ({u, v} : Set D) := by
            have h1 : ((k + 1 : ℕ) : D) = algebraMap ℂ D ((k + 1 : ℕ) : ℂ) := by simp
            rw [h1]; exact Subalgebra.algebraMap_mem _ _
          refine ⟨v * (u - 1) + ((k + 1 : ℕ) : D),
            Subalgebra.add_mem _ (Subalgebra.mul_mem _ hv_mem hu1_mem) hcast_mem, k + 2, ?_⟩
          have hrel := hcomm_v_u1_pow (k + 1)
          simp only [Nat.add_sub_cancel] at hrel
          have hmul_eq : v * (u - 1) ^ (k + 1) =
              (u - 1) ^ (k + 1) * v + ((k + 1 : ℕ) : D) * (u - 1) ^ k :=
            sub_eq_iff_eq_add'.mp hrel
          have hstep : ((u - 1) ^ (k + 1))⁻¹ * v * (u - 1) ^ (k + 2) =
              v * (u - 1) + ((k + 1 : ℕ) : D) := by
            have hsplit : (u - 1) ^ (k + 2) = (u - 1) ^ (k + 1) * (u - 1) := pow_succ (u - 1) (k + 1)
            have hcomm_cast : ((u - 1) ^ (k + 1))⁻¹ * ((k + 1 : ℕ) : D) =
                ((k + 1 : ℕ) : D) * ((u - 1) ^ (k + 1))⁻¹ := (Nat.cast_comm _ _).symm
            have hinv_cancel : ((u - 1) ^ (k + 1))⁻¹ * ((u - 1) ^ k * (u - 1)) = 1 := by
              rw [← pow_succ, inv_mul_cancel₀ hpow_ne]
            calc ((u - 1) ^ (k + 1))⁻¹ * v * (u - 1) ^ (k + 2)
                = ((u - 1) ^ (k + 1))⁻¹ * (v * (u - 1) ^ (k + 1)) * (u - 1) := by
                  rw [hsplit]; simp only [mul_assoc]
              _ = ((u - 1) ^ (k + 1))⁻¹ * ((u - 1) ^ (k + 1) * v +
                    ((k + 1 : ℕ) : D) * (u - 1) ^ k) * (u - 1) := by rw [hmul_eq]
              _ = (((u - 1) ^ (k + 1))⁻¹ * (u - 1) ^ (k + 1) * v +
                    ((u - 1) ^ (k + 1))⁻¹ * ((k + 1 : ℕ) : D) * (u - 1) ^ k) * (u - 1) := by
                  rw [mul_add]; simp only [mul_assoc]
              _ = (v + ((k + 1 : ℕ) : D) * ((u - 1) ^ (k + 1))⁻¹ * (u - 1) ^ k) * (u - 1) := by
                  rw [inv_mul_cancel₀ hpow_ne, one_mul, hcomm_cast]
              _ = v * (u - 1) + ((k + 1 : ℕ) : D) * (((u - 1) ^ (k + 1))⁻¹ * ((u - 1) ^ k * (u - 1))) := by
                  rw [add_mul]; simp only [mul_assoc]
              _ = v * (u - 1) + ((k + 1 : ℕ) : D) := by rw [hinv_cancel, mul_one]
          calc ((u - 1) ^ (k + 1))⁻¹ * v
              = (((u - 1) ^ (k + 1))⁻¹ * v * (u - 1) ^ (k + 2)) * ((u - 1) ^ (k + 2))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hpow2_ne, mul_one]
            _ = (v * (u - 1) + ((k + 1 : ℕ) : D)) * ((u - 1) ^ (k + 2))⁻¹ := by rw [hstep]
    · intro c k
      exact ⟨algebraMap ℂ D c, Subalgebra.algebraMap_mem _ c, k, (Algebra.commutes c _).symm⟩
    · intro a₁ a₂ _ _ ih₁ ih₂ k
      obtain ⟨b₁, hb₁, M₁, heq₁⟩ := ih₁ k
      obtain ⟨b₂, hb₂, M₂, heq₂⟩ := ih₂ k
      let M := max M₁ M₂
      refine ⟨b₁ * (u - 1) ^ (M - M₁) + b₂ * (u - 1) ^ (M - M₂),
        Subalgebra.add_mem _
          (Subalgebra.mul_mem _ hb₁ (Subalgebra.pow_mem _ hu1_mem _))
          (Subalgebra.mul_mem _ hb₂ (Subalgebra.pow_mem _ hu1_mem _)), M, ?_⟩
      rw [mul_add, heq₁, heq₂, add_mul, mul_assoc b₁, mul_assoc b₂,
        hu1_pow_cancel M M₁ (le_max_left M₁ M₂), hu1_pow_cancel M M₂ (le_max_right M₁ M₂)]
    · intro a₁ a₂ _ _ ih₁ ih₂ k
      obtain ⟨b₁, hb₁, M₁, heq₁⟩ := ih₁ k
      obtain ⟨b₂, hb₂, M₂, heq₂⟩ := ih₂ M₁
      refine ⟨b₁ * b₂, Subalgebra.mul_mem _ hb₁ hb₂, M₂, ?_⟩
      rw [← mul_assoc, heq₁, mul_assoc, heq₂, ← mul_assoc]
  have hd_mem_uv : d ∈ Algebra.adjoin ℂ ({u, v} : Set D) := by
    rw [hd_eq]
    have hc2_mem : c2 ∈ Algebra.adjoin ℂ ({u, v} : Set D) := Subalgebra.algebraMap_mem _ _
    exact Subalgebra.sub_mem _
      (Subalgebra.neg_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ hc2_mem (Subalgebra.pow_mem _ hu1_mem 2)) hv_mem))
      (Subalgebra.mul_mem _ hc2_mem hu1_mem)
  have hS_hx : ∀ w ∈ Algebra.adjoin ℂ ({h, x} : Set D),
      ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D), ∃ N : ℕ, w = a * ((u - 1) ^ N)⁻¹ := by
    intro w hw
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with hy | hy
      · rw [hy, ← hxd, hx_eq]
        obtain ⟨d', hd', M, hpush⟩ := hpush_all d hd_mem_uv 1
        refine ⟨(u + 1) * d',
          Subalgebra.mul_mem _ (Subalgebra.add_mem _ hu_mem (Subalgebra.one_mem _)) hd', M, ?_⟩
        rw [pow_one] at hpush
        rw [mul_assoc, hpush, ← mul_assoc]
      · rw [Set.mem_singleton_iff.mp hy]
        exact ⟨u + 1, Subalgebra.add_mem _ hu_mem (Subalgebra.one_mem _), 1, by rw [pow_one]; exact hx_eq⟩
    · intro c
      exact ⟨algebraMap ℂ D c, Subalgebra.algebraMap_mem _ c, 0, by simp⟩
    · intro a₁ a₂ _ _ ⟨b₁, hb₁, N₁, heq₁⟩ ⟨b₂, hb₂, N₂, heq₂⟩
      let N := max N₁ N₂
      refine ⟨b₁ * (u - 1) ^ (N - N₁) + b₂ * (u - 1) ^ (N - N₂),
        Subalgebra.add_mem _
          (Subalgebra.mul_mem _ hb₁ (Subalgebra.pow_mem _ hu1_mem _))
          (Subalgebra.mul_mem _ hb₂ (Subalgebra.pow_mem _ hu1_mem _)), N, ?_⟩
      rw [heq₁, heq₂, add_mul, mul_assoc b₁, mul_assoc b₂,
        hu1_pow_cancel N N₁ (le_max_left N₁ N₂), hu1_pow_cancel N N₂ (le_max_right N₁ N₂)]
    · intro a₁ a₂ _ _ ⟨b₁, hb₁, N₁, heq₁⟩ ⟨b₂, hb₂, N₂, heq₂⟩
      obtain ⟨b₂', hb₂', M, hpush⟩ := hpush_all b₂ hb₂ N₁
      refine ⟨b₁ * b₂', Subalgebra.mul_mem _ hb₁ hb₂', M + N₂, ?_⟩
      rw [heq₁, heq₂]
      calc (b₁ * ((u - 1) ^ N₁)⁻¹) * (b₂ * ((u - 1) ^ N₂)⁻¹)
          = b₁ * (((u - 1) ^ N₁)⁻¹ * b₂) * ((u - 1) ^ N₂)⁻¹ := by simp only [mul_assoc]
        _ = b₁ * (b₂' * ((u - 1) ^ M)⁻¹) * ((u - 1) ^ N₂)⁻¹ := by rw [hpush]
        _ = (b₁ * b₂') * (((u - 1) ^ M)⁻¹ * ((u - 1) ^ N₂)⁻¹) := by simp only [mul_assoc]
        _ = (b₁ * b₂') * ((u - 1) ^ (M + N₂))⁻¹ := by
            rw [← mul_inv_rev, ← pow_add, add_comm N₂ M]
  refine ⟨u, v, hvu, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨a₀, ha₀, b₀, hb₀, hb₀_ne, rfl⟩ := hfrac z
    obtain ⟨a₁, ha₁, N₁, ha₀_eq⟩ := hS_hx a₀ ha₀
    obtain ⟨b₁, hb₁, N₂, hb₀_eq⟩ := hS_hx b₀ hb₀
    have hb₁_ne : b₁ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hb₀_eq; exact hb₀_ne hb₀_eq
    by_cases hle : N₁ ≤ N₂
    · refine ⟨a₁ * (u - 1) ^ (N₂ - N₁),
        Subalgebra.mul_mem _ ha₁ (Subalgebra.pow_mem _ hu1_mem _), b₁, hb₁, hb₁_ne, ?_⟩
      have hpow_eq : ((u - 1) ^ N₁)⁻¹ * (u - 1) ^ N₂ = (u - 1) ^ (N₂ - N₁) := by
        have hsplit : (u - 1) ^ N₂ = (u - 1) ^ N₁ * (u - 1) ^ (N₂ - N₁) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N₁ hu1_ne), one_mul]
      calc a₀ * b₀⁻¹ = (a₁ * ((u - 1) ^ N₁)⁻¹) * ((u - 1) ^ N₂ * b₁⁻¹) := by
            rw [ha₀_eq, hb₀_eq, mul_inv_rev, inv_inv]
        _ = a₁ * (((u - 1) ^ N₁)⁻¹ * (u - 1) ^ N₂) * b₁⁻¹ := by simp only [mul_assoc]
        _ = a₁ * (u - 1) ^ (N₂ - N₁) * b₁⁻¹ := by rw [hpow_eq]
    · refine ⟨a₁, ha₁, b₁ * (u - 1) ^ (N₁ - N₂),
        Subalgebra.mul_mem _ hb₁ (Subalgebra.pow_mem _ hu1_mem _),
        mul_ne_zero hb₁_ne (pow_ne_zero _ hu1_ne), ?_⟩
      have hpow_eq : ((u - 1) ^ N₁)⁻¹ * (u - 1) ^ N₂ = ((u - 1) ^ (N₁ - N₂))⁻¹ := by
        have hsplit : (u - 1) ^ N₁ = (u - 1) ^ N₂ * (u - 1) ^ (N₁ - N₂) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hsplit, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero N₂ hu1_ne), mul_one]
      calc a₀ * b₀⁻¹ = (a₁ * ((u - 1) ^ N₁)⁻¹) * ((u - 1) ^ N₂ * b₁⁻¹) := by
            rw [ha₀_eq, hb₀_eq, mul_inv_rev, inv_inv]
        _ = a₁ * (((u - 1) ^ N₁)⁻¹ * (u - 1) ^ N₂) * b₁⁻¹ := by simp only [mul_assoc]
        _ = a₁ * (((u - 1) ^ (N₁ - N₂))⁻¹ * b₁⁻¹) := by rw [hpow_eq, mul_assoc]
        _ = a₁ * (b₁ * (u - 1) ^ (N₁ - N₂))⁻¹ := by rw [mul_inv_rev]
  · rw [hgu]; exact Subalgebra.neg_mem _ hu_mem
  · rw [hgv]; exact Subalgebra.neg_mem _ hv_mem

end OMA.P_mo_458772_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1.H3 := by
  open OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1 in
  open OMA.P_mo_458772_R1_H3_R1_H1_R1_H1_R1_H3 in
  intro D _ _ g hpow hne h x hx hhx hfrac ⟨β, hgh⟩
  -- Step 1: Shift h to h₀ so g h₀ = -h₀ - 1.
  let c : ℂ := (β + 1) / 2
  let h₀ : D := h - algebraMap ℂ D c
  have hh₀x : h₀ * x - x * h₀ = x := by
    dsimp only [h₀]
    rw [sub_mul, mul_sub, Algebra.commutes c x]
    have : h * x - x * algebraMap ℂ D c - (x * h - x * algebraMap ℂ D c) = h * x - x * h := by abel
    rw [this, hhx]
  have hgh₀ : g h₀ = -h₀ - 1 := by
    dsimp only [h₀]
    rw [map_sub, AlgEquiv.commutes, hgh]
    have hβc : algebraMap ℂ D β - algebraMap ℂ D c = algebraMap ℂ D c - 1 := by
      rw [← map_sub, ← map_one (algebraMap ℂ D), ← map_sub]
      congr 1
      dsimp only [c]
      ring
    calc -h + algebraMap ℂ D β - algebraMap ℂ D c
        = -h + (algebraMap ℂ D β - algebraMap ℂ D c) := by abel
      _ = -h + (algebraMap ℂ D c - 1) := by rw [hβc]
      _ = -(h - algebraMap ℂ D c) - 1 := by abel
  have hfrac₀ : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h₀, x} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h₀, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹ := by
    have hsub : Algebra.adjoin ℂ ({h, x} : Set D) ≤ Algebra.adjoin ℂ ({h₀, x} : Set D) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with hy | hy
      · rw [hy]
        have hh_eq : h = h₀ + algebraMap ℂ D c := by dsimp only [h₀]; abel
        rw [hh_eq]
        exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ c)
      · rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (by simp)
    intro z
    obtain ⟨a, ha, b, hb, hbne, hzab⟩ := hfrac z
    exact ⟨a, hsub ha, b, hsub hb, hbne, hzab⟩
  -- Step 2: Show f := x * g x ∈ ratSet h₀ and is even.
  let f : D := x * g x
  have hgx_ne : g x ≠ 0 := fun h0 => hx (g.injective (by rw [h0, map_zero]))
  have hf_ne : f ≠ 0 := mul_ne_zero hx hgx_ne
  have hfh₀ : f * h₀ = h₀ * f := by
    have h1 := congrArg g hh₀x
    simp only [map_sub, map_mul, hgh₀] at h1
    have hgx_comm : h₀ * g x + g x = g x * h₀ := by
      have : (-h₀ - 1) * g x - g x * (-h₀ - 1) = -(h₀ * g x) + g x * h₀ := by
        simp only [sub_mul, mul_sub, neg_mul, mul_neg, one_mul, mul_one]
        abel
      rw [this] at h1
      calc h₀ * g x + g x = h₀ * g x + (-(h₀ * g x) + g x * h₀) :=
            congrArg (h₀ * g x + ·) h1.symm
        _ = g x * h₀ := by abel
    calc f * h₀ = x * (g x * h₀) := by rw [mul_assoc]
      _ = x * (h₀ * g x + g x) := by rw [← hgx_comm]
      _ = (x * (h₀ + 1)) * g x := by
          rw [mul_add x h₀ 1, mul_one, add_mul, mul_add, mul_assoc]
      _ = (h₀ * x) * g x := by rw [← h_mul_x_eq hh₀x]
      _ = h₀ * f := by rw [mul_assoc]
  have hf_rat : f ∈ ratSet h₀ := centralizer_h_eq_ratSet hx hh₀x hfrac₀ hfh₀
  obtain ⟨P, Q, hQ, hfeq⟩ := hf_rat
  have hP_ne : P ≠ 0 := fun h0 => hf_ne (by rw [hfeq, h0, map_zero, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 => hQ (by simp [h0])
  have hgx_eq : g x = x⁻¹ * f := by
    dsimp only [f]; rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hgf_shift : ∀ R : Polynomial ℂ,
      x * g (Polynomial.aeval h₀ R) = Polynomial.aeval h₀ (R.comp (-Polynomial.X)) * x := by
    intro R
    have h1 : g (Polynomial.aeval h₀ R) = Polynomial.aeval h₀ (R.comp (-Polynomial.X - 1)) := by
      rw [algEquiv_aeval, hgh₀]
      have harg : -h₀ - 1 = Polynomial.aeval h₀ (-Polynomial.X - 1 : Polynomial ℂ) := by simp
      rw [harg, aeval_comp_eq]
    rw [h1, x_mul_aeval hh₀x, Polynomial.comp_assoc]
    congr 2
    simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hQneg_aeval : Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) ≠ 0 :=
    euler_aeval_ne_zero hx hh₀x _ _ le_rfl (comp_neg_X_ne_zero hQ_ne)
  have hgf_x : x * g f =
      (Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
        (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹) * x := by
    rw [hfeq, map_mul, map_inv₀]
    have hQinv : x * (g (Polynomial.aeval h₀ Q))⁻¹ =
        (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹ * x := by
      have hgQ_ne : g (Polynomial.aeval h₀ Q) ≠ 0 := fun h0 =>
        hQ (g.injective (by rw [h0, map_zero]))
      have h1 : Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) *
          (x * (g (Polynomial.aeval h₀ Q))⁻¹) = x := by
        rw [← mul_assoc, ← hgf_shift Q, mul_assoc, mul_inv_cancel₀ hgQ_ne, mul_one]
      calc x * (g (Polynomial.aeval h₀ Q))⁻¹
          = (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹ *
              (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) *
                (x * (g (Polynomial.aeval h₀ Q))⁻¹)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hQneg_aeval, one_mul]
        _ = (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹ * x := by rw [h1]
    calc x * (g (Polynomial.aeval h₀ P) * (g (Polynomial.aeval h₀ Q))⁻¹)
        = (x * g (Polynomial.aeval h₀ P)) * (g (Polynomial.aeval h₀ Q))⁻¹ := by rw [mul_assoc]
      _ = (Polynomial.aeval h₀ (P.comp (-Polynomial.X)) * x) * (g (Polynomial.aeval h₀ Q))⁻¹ := by
          rw [hgf_shift P]
      _ = Polynomial.aeval h₀ (P.comp (-Polynomial.X)) * (x * (g (Polynomial.aeval h₀ Q))⁻¹) := by
          rw [mul_assoc]
      _ = Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
            ((Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹ * x) := by rw [hQinv]
      _ = _ := by rw [mul_assoc]
  have hf_even : Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
      (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹ = f := by
    have hg2 : g (g x) = x := by
      have h1 : (g ^ 2) x = x := by rw [hpow]; rfl
      simpa [sq, AlgEquiv.mul_apply] using h1
    have h2 : f⁻¹ * (Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
        (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹) * x = x := by
      calc f⁻¹ * (Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
              (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹) * x
          = f⁻¹ * ((Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
              (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹) * x) := by rw [mul_assoc]
        _ = f⁻¹ * (x * g f) := by rw [← hgf_x]
        _ = (f⁻¹ * x) * g f := by rw [← mul_assoc]
        _ = (x⁻¹ * f)⁻¹ * g f := by
            have hfx : f⁻¹ * x = (x⁻¹ * f)⁻¹ := by rw [mul_inv_rev x⁻¹ f, inv_inv]
            rw [hfx]
        _ = (g x)⁻¹ * g f := by rw [← hgx_eq]
        _ = g (x⁻¹ * f) := (by rw [map_mul, map_inv₀] : g (x⁻¹ * f) = (g x)⁻¹ * g f).symm
        _ = g (g x) := by rw [← hgx_eq]
        _ = x := hg2
    have h3 : f⁻¹ * (Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
        (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹) = 1 :=
      mul_right_cancel₀ hx (by simpa using h2)
    calc Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
            (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹
        = f * (f⁻¹ * (Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
            (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hf_ne, one_mul]
      _ = f := by rw [h3, mul_one]
  have heven_poly : P.comp (-Polynomial.X) * Q = P * Q.comp (-Polynomial.X) := by
    apply euler_aeval_injective hx hh₀x
    rw [map_mul, map_mul]
    rw [hfeq] at hf_even
    have hmul := congrArg (fun z => z * Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) *
      Polynomial.aeval h₀ Q) hf_even
    calc Polynomial.aeval h₀ (P.comp (-Polynomial.X)) * Polynomial.aeval h₀ Q
        = Polynomial.aeval h₀ (P.comp (-Polynomial.X)) *
            (Polynomial.aeval h₀ (Q.comp (-Polynomial.X)))⁻¹ *
            Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) * Polynomial.aeval h₀ Q := by
          rw [mul_assoc (Polynomial.aeval h₀ _), inv_mul_cancel₀ hQneg_aeval, mul_one]
      _ = Polynomial.aeval h₀ P * (Polynomial.aeval h₀ Q)⁻¹ *
            Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) * Polynomial.aeval h₀ Q := hmul
      _ = Polynomial.aeval h₀ P * Polynomial.aeval h₀ (Q.comp (-Polynomial.X)) := by
          rw [mul_assoc (Polynomial.aeval h₀ P), ← aeval_comm_inv h₀ (Q.comp (-Polynomial.X)) Q,
            ← mul_assoc, mul_assoc (Polynomial.aeval h₀ P * Polynomial.aeval h₀ _),
            inv_mul_cancel₀ hQ, mul_one]
  -- Step 3: Factor P / Q = (A * A(-X)) / (B * B(-X)).
  obtain ⟨A, B, hAne, hBne, hAB⟩ := even_poly_factor (P.natDegree + Q.natDegree) P Q le_rfl hP_ne hQ_ne heven_poly
  -- Step 4: Rescale x' = x * B(h₀ + 1) * A(h₀ + 1)⁻¹.
  let A' : Polynomial ℂ := A.comp (Polynomial.X + 1)
  let B' : Polynomial ℂ := B.comp (Polynomial.X + 1)
  have hA'_ne : A' ≠ 0 := by simpa [A', Polynomial.C_1] using comp_X_add_C_ne_zero (1 : ℂ) hAne
  have hB'_ne : B' ≠ 0 := by simpa [B', Polynomial.C_1] using comp_X_add_C_ne_zero (1 : ℂ) hBne
  have hA'_aeval : Polynomial.aeval h₀ A' ≠ 0 := euler_aeval_ne_zero hx hh₀x _ _ le_rfl hA'_ne
  have hB'_aeval : Polynomial.aeval h₀ B' ≠ 0 := euler_aeval_ne_zero hx hh₀x _ _ le_rfl hB'_ne
  have hA_aeval : Polynomial.aeval h₀ A ≠ 0 := euler_aeval_ne_zero hx hh₀x _ _ le_rfl hAne
  have hB_aeval : Polynomial.aeval h₀ B ≠ 0 := euler_aeval_ne_zero hx hh₀x _ _ le_rfl hBne
  let r : D := Polynomial.aeval h₀ B' * (Polynomial.aeval h₀ A')⁻¹
  have hr_rat : r ∈ ratSet h₀ := ⟨B', A', hA'_aeval, rfl⟩
  have hr_ne : r ≠ 0 := mul_ne_zero hB'_aeval (inv_ne_zero hA'_aeval)
  let x' : D := x * r
  have hx'_ne : x' ≠ 0 := mul_ne_zero hx hr_ne
  have hh₀x' : h₀ * x' - x' * h₀ = x' := by
    dsimp only [x']
    rw [← mul_assoc h₀ x r, mul_assoc x r h₀, ratSet_comm_h hr_rat, ← mul_assoc x h₀ r,
      ← sub_mul, hh₀x]
  have hgx' : g x' = x'⁻¹ := by
    have hA'shift : x * Polynomial.aeval h₀ A' = Polynomial.aeval h₀ A * x := by
      rw [x_mul_aeval hh₀x A']
      congr 2
      dsimp only [A']
      rw [Polynomial.comp_assoc]
      have : (Polynomial.X + 1 : Polynomial ℂ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]
      rw [this, Polynomial.comp_X]
    have hB'shift : x * Polynomial.aeval h₀ B' = Polynomial.aeval h₀ B * x := by
      rw [x_mul_aeval hh₀x B']
      congr 2
      dsimp only [B']
      rw [Polynomial.comp_assoc]
      have : (Polynomial.X + 1 : Polynomial ℂ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]
      rw [this, Polynomial.comp_X]
    have hr_shift : r⁻¹ * x⁻¹ = x⁻¹ * (Polynomial.aeval h₀ A * (Polynomial.aeval h₀ B)⁻¹) := by
      have h1 : x * r = (Polynomial.aeval h₀ B * (Polynomial.aeval h₀ A)⁻¹) * x := by
        dsimp only [r]
        have hAinv : x * (Polynomial.aeval h₀ A')⁻¹ = (Polynomial.aeval h₀ A)⁻¹ * x := by
          have h2 : Polynomial.aeval h₀ A * (x * (Polynomial.aeval h₀ A')⁻¹) = x := by
            rw [← mul_assoc, ← hA'shift, mul_assoc, mul_inv_cancel₀ hA'_aeval, mul_one]
          calc x * (Polynomial.aeval h₀ A')⁻¹
              = (Polynomial.aeval h₀ A)⁻¹ * (Polynomial.aeval h₀ A * (x * (Polynomial.aeval h₀ A')⁻¹)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hA_aeval, one_mul]
            _ = (Polynomial.aeval h₀ A)⁻¹ * x := by rw [h2]
        calc x * (Polynomial.aeval h₀ B' * (Polynomial.aeval h₀ A')⁻¹)
            = (x * Polynomial.aeval h₀ B') * (Polynomial.aeval h₀ A')⁻¹ := by rw [mul_assoc]
          _ = (Polynomial.aeval h₀ B * x) * (Polynomial.aeval h₀ A')⁻¹ := by rw [hB'shift]
          _ = Polynomial.aeval h₀ B * (x * (Polynomial.aeval h₀ A')⁻¹) := by rw [mul_assoc]
          _ = Polynomial.aeval h₀ B * ((Polynomial.aeval h₀ A)⁻¹ * x) := by rw [hAinv]
          _ = _ := by rw [mul_assoc]
      have hinv := congrArg Inv.inv h1
      simp only [mul_inv_rev, inv_inv] at hinv
      exact hinv
    have hg_comp : ∀ R : Polynomial ℂ,
        g (Polynomial.aeval h₀ (R.comp (Polynomial.X + 1))) =
          Polynomial.aeval h₀ (R.comp (-Polynomial.X)) := by
      intro R
      rw [algEquiv_aeval, hgh₀]
      have harg : -h₀ - 1 = Polynomial.aeval h₀ (-Polynomial.X - 1 : Polynomial ℂ) := by simp
      rw [harg, aeval_comp_eq, Polynomial.comp_assoc]
      congr 2
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
      ring
    have hgr : g r = Polynomial.aeval h₀ (B.comp (-Polynomial.X)) *
        (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹ := by
      dsimp only [r, B', A']
      rw [map_mul, map_inv₀, hg_comp B, hg_comp A]
    have hAneg_aeval : Polynomial.aeval h₀ (A.comp (-Polynomial.X)) ≠ 0 :=
      euler_aeval_ne_zero hx hh₀x _ _ le_rfl (comp_neg_X_ne_zero hAne)
    have hprod_rat : f * g r = Polynomial.aeval h₀ A * (Polynomial.aeval h₀ B)⁻¹ := by
      rw [hfeq, hgr]
      have hAB_aeval := congrArg (Polynomial.aeval h₀) hAB
      simp only [map_mul] at hAB_aeval
      have hmul_rhs : (Polynomial.aeval h₀ P * (Polynomial.aeval h₀ Q)⁻¹ *
          (Polynomial.aeval h₀ (B.comp (-Polynomial.X)) *
            (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹)) *
          (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X)) *
            Polynomial.aeval h₀ B) =
          Polynomial.aeval h₀ A *
            (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X))) := by
        have hcomm1 : Polynomial.aeval h₀ P * (Polynomial.aeval h₀ Q)⁻¹ *
            (Polynomial.aeval h₀ (B.comp (-Polynomial.X)) *
              (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹) =
            (Polynomial.aeval h₀ P * Polynomial.aeval h₀ (B.comp (-Polynomial.X))) *
            ((Polynomial.aeval h₀ Q)⁻¹ * (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹) := by
          rw [mul_assoc, ← mul_assoc (Polynomial.aeval h₀ Q)⁻¹,
            ← aeval_comm_inv h₀ (B.comp (-Polynomial.X)) Q, mul_assoc, mul_assoc, ← mul_assoc]
        rw [hcomm1]
        have hinv_cancel : ((Polynomial.aeval h₀ Q)⁻¹ *
            (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹) *
            (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X))) = 1 := by
          rw [mul_assoc, ← mul_assoc (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹,
            ← aeval_comm_inv h₀ Q (A.comp (-Polynomial.X)), mul_assoc,
            inv_mul_cancel₀ hAneg_aeval, mul_one, inv_mul_cancel₀ hQ]
        calc (Polynomial.aeval h₀ P * Polynomial.aeval h₀ (B.comp (-Polynomial.X))) *
                ((Polynomial.aeval h₀ Q)⁻¹ * (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹) *
                (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X)) *
                  Polynomial.aeval h₀ B)
            = (Polynomial.aeval h₀ P * Polynomial.aeval h₀ (B.comp (-Polynomial.X))) *
                (((Polynomial.aeval h₀ Q)⁻¹ * (Polynomial.aeval h₀ (A.comp (-Polynomial.X)))⁻¹) *
                  (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X)))) *
                Polynomial.aeval h₀ B := by simp only [mul_assoc]
          _ = Polynomial.aeval h₀ P * Polynomial.aeval h₀ (B.comp (-Polynomial.X)) *
                Polynomial.aeval h₀ B := by rw [hinv_cancel, mul_one]
          _ = Polynomial.aeval h₀ P * Polynomial.aeval h₀ B *
                Polynomial.aeval h₀ (B.comp (-Polynomial.X)) := by
                rw [mul_assoc, aeval_comm h₀ (B.comp (-Polynomial.X)) B, ← mul_assoc]
          _ = Polynomial.aeval h₀ Q * Polynomial.aeval h₀ A *
                Polynomial.aeval h₀ (A.comp (-Polynomial.X)) := hAB_aeval
          _ = Polynomial.aeval h₀ A *
                (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X))) := by
                rw [aeval_comm h₀ Q A, mul_assoc]
      have hdenom_ne : Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X)) *
          Polynomial.aeval h₀ B ≠ 0 :=
        mul_ne_zero (mul_ne_zero hQ hAneg_aeval) hB_aeval
      apply mul_right_cancel₀ hdenom_ne
      rw [hmul_rhs]
      have hcommB : Polynomial.aeval h₀ B *
          (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X))) =
          (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X))) *
            Polynomial.aeval h₀ B := by
        rw [← map_mul (Polynomial.aeval h₀) Q, aeval_comm h₀ B (Q * A.comp (-Polynomial.X))]
      symm
      calc Polynomial.aeval h₀ A * (Polynomial.aeval h₀ B)⁻¹ *
              (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X)) *
                Polynomial.aeval h₀ B)
          = Polynomial.aeval h₀ A * (Polynomial.aeval h₀ B)⁻¹ *
              (Polynomial.aeval h₀ B *
                (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X)))) := by
            rw [hcommB]
        _ = Polynomial.aeval h₀ A *
              (Polynomial.aeval h₀ Q * Polynomial.aeval h₀ (A.comp (-Polynomial.X))) := by
            rw [← mul_assoc, mul_assoc (Polynomial.aeval h₀ A), inv_mul_cancel₀ hB_aeval, mul_one]
    dsimp only [x']
    rw [map_mul, hgx_eq, mul_assoc, hprod_rat, mul_inv_rev, ← hr_shift]
  -- Transfer right-fraction generation to {h₀, x'}.
  have hxx' : x = (Polynomial.aeval h₀ A * (Polynomial.aeval h₀ B)⁻¹) * x' := by
    have hA'shift : x * Polynomial.aeval h₀ A' = Polynomial.aeval h₀ A * x := by
      rw [x_mul_aeval hh₀x A']
      congr 2; dsimp only [A']; rw [Polynomial.comp_assoc]
      have : (Polynomial.X + 1 : Polynomial ℂ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]
      rw [this, Polynomial.comp_X]
    have hB'shift : x * Polynomial.aeval h₀ B' = Polynomial.aeval h₀ B * x := by
      rw [x_mul_aeval hh₀x B']
      congr 2; dsimp only [B']; rw [Polynomial.comp_assoc]
      have : (Polynomial.X + 1 : Polynomial ℂ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]
      rw [this, Polynomial.comp_X]
    have hAinv : x * (Polynomial.aeval h₀ A')⁻¹ = (Polynomial.aeval h₀ A)⁻¹ * x := by
      have h2 : Polynomial.aeval h₀ A * (x * (Polynomial.aeval h₀ A')⁻¹) = x := by
        rw [← mul_assoc, ← hA'shift, mul_assoc, mul_inv_cancel₀ hA'_aeval, mul_one]
      calc x * (Polynomial.aeval h₀ A')⁻¹
          = (Polynomial.aeval h₀ A)⁻¹ * (Polynomial.aeval h₀ A * (x * (Polynomial.aeval h₀ A')⁻¹)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hA_aeval, one_mul]
        _ = (Polynomial.aeval h₀ A)⁻¹ * x := by rw [h2]
    have hx'eq : x' = (Polynomial.aeval h₀ B * (Polynomial.aeval h₀ A)⁻¹) * x := by
      dsimp only [x', r]
      calc x * (Polynomial.aeval h₀ B' * (Polynomial.aeval h₀ A')⁻¹)
          = (x * Polynomial.aeval h₀ B') * (Polynomial.aeval h₀ A')⁻¹ := by rw [mul_assoc]
        _ = (Polynomial.aeval h₀ B * x) * (Polynomial.aeval h₀ A')⁻¹ := by rw [hB'shift]
        _ = Polynomial.aeval h₀ B * (x * (Polynomial.aeval h₀ A')⁻¹) := by rw [mul_assoc]
        _ = Polynomial.aeval h₀ B * ((Polynomial.aeval h₀ A)⁻¹ * x) := by rw [hAinv]
        _ = _ := by rw [mul_assoc]
    rw [hx'eq]
    calc x = (Polynomial.aeval h₀ A * ((Polynomial.aeval h₀ B)⁻¹ * Polynomial.aeval h₀ B) *
            (Polynomial.aeval h₀ A)⁻¹) * x := by
          rw [inv_mul_cancel₀ hB_aeval, mul_one, mul_inv_cancel₀ hA_aeval, one_mul]
      _ = Polynomial.aeval h₀ A * (Polynomial.aeval h₀ B)⁻¹ *
            (Polynomial.aeval h₀ B * (Polynomial.aeval h₀ A)⁻¹ * x) := by
          simp only [mul_assoc]
  have hfrac' := rescaled_frac hx hx'_ne hh₀x hh₀x' ⟨A, B, hB_aeval, rfl⟩ hxx' hfrac₀
  -- Step 5: Apply the Möbius change of variables.
  exact mobius_step hx'_ne hh₀x' hfrac' hgh₀ hgx'

