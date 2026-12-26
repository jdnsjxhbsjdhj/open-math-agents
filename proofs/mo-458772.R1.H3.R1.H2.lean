import OMAReductions.R_mo_458772_R1_H3_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof of `OMA.R_mo_458772_R1_H3_R1.H2` (Rational Differential Subfield Descent).

Given a division `ℂ`-algebra `D` generated as right fractions by a Weyl pair `(t, s)`
with `s * t - t * s = 1` and a finite group `G ≤ Aut_ℂ(D)` stabilizing the rational
subfield `K = ℂ(t)`, we prove:
1. `K ≃ₐ[ℂ] RatFunc ℂ`, and `G` acts on `RatFunc ℂ` by `ℂ`-algebra automorphisms with
   `[RatFunc ℂ : (RatFunc ℂ)^G] ≤ |G|`.
2. By Lüroth's theorem (`RatFunc.Luroth.eq_adjoin_generator`), `(RatFunc ℂ)^G = ℂ(u_rf)`
   for a nonconstant generator `u_rf`, transporting to a `G`-invariant `u ∈ K \ ℂ`.
3. Since `u ∉ ℂ`, `du := s * u - u * s ∈ K` is nonzero; averaging `v₀ := du⁻¹ * s`
   over `G` yields a `G`-invariant `v ∈ D^G` with `v * u - u * v = 1` and `v - v₀ ∈ K`.
4. The first Weyl algebra `ℂ[u, v]` satisfies the right Ore condition (proved by
   quadratic growth of the filtered subspaces `W n = span {u^i * v^j | i + j ≤ n}`),
   so its right fractions form a division subalgebra `E ⊆ D^G`.
5. Finally, a finite `ℂ(u)`-spanning set `ws ⊆ K` of size `≤ |G|` right-spans all of `D`
   over `E`, proved via left-multiplication invariance of `∑ w ∈ ws, w * E` and right
   Gaussian elimination on powers `1, b, ..., b^m` of any nonzero denominator `b ∈ ℂ[t, s]`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_458772_R1_H3_R1_H2

section WeylBasics

private lemma comm_d_pow_x {D : Type*} [Ring D] {x d : D} (hdx : d * x - x * d = 1) :
    ∀ n : ℕ, d * x ^ (n + 1) - x ^ (n + 1) * d = ((n + 1 : ℕ) : D) * x ^ n
  | 0 => by simpa using hdx
  | n + 1 => by
    have ih := comm_d_pow_x hdx n
    have hsplit : d * x ^ (n + 2) - x ^ (n + 2) * d =
        (d * x - x * d) * x ^ (n + 1) + x * (d * x ^ (n + 1) - x ^ (n + 1) * d) := by
      simp only [pow_succ', mul_sub, sub_mul, mul_assoc]
      abel
    rw [hsplit, hdx, one_mul, ih]
    have hcomm : x * (((n + 1 : ℕ) : D) * x ^ n) = ((n + 1 : ℕ) : D) * x ^ (n + 1) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
    rw [hcomm]
    push_cast
    simp only [add_mul, one_mul]
    abel

private lemma comm_pow_d_x {D : Type*} [Ring D] {x d : D} (hdx : d * x - x * d = 1) :
    ∀ n : ℕ, d ^ (n + 1) * x - x * d ^ (n + 1) = ((n + 1 : ℕ) : D) * d ^ n
  | 0 => by simpa using hdx
  | n + 1 => by
    have ih := comm_pow_d_x hdx n
    have hsplit : d ^ (n + 2) * x - x * d ^ (n + 2) =
        d * (d ^ (n + 1) * x - x * d ^ (n + 1)) + (d * x - x * d) * d ^ (n + 1) := by
      simp only [pow_succ', mul_sub, sub_mul, mul_assoc]
      abel
    rw [hsplit, hdx, one_mul, ih]
    have hcomm : d * (((n + 1 : ℕ) : D) * d ^ n) = ((n + 1 : ℕ) : D) * d ^ (n + 1) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
    rw [hcomm]
    push_cast
    simp only [add_mul, one_mul]

private lemma comm_d_aeval {D : Type*} [Ring D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) (p : Polynomial ℂ) :
    d * Polynomial.aeval x p - Polynomial.aeval x p * d = Polynomial.aeval x p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul]
    rw [← ihp, ← ihq]
    abel
  | monomial n a =>
    cases n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C, Polynomial.derivative_C,
        map_zero]
      rw [Algebra.commutes, sub_self]
    | succ n =>
      rw [Polynomial.derivative_monomial]
      simp only [Polynomial.aeval_monomial, Nat.add_sub_cancel]
      have hcomm : d * algebraMap ℂ D a = algebraMap ℂ D a * d := (Algebra.commutes a d).symm
      calc d * (algebraMap ℂ D a * x ^ (n + 1)) - algebraMap ℂ D a * x ^ (n + 1) * d
          = algebraMap ℂ D a * (d * x ^ (n + 1) - x ^ (n + 1) * d) := by
              rw [mul_sub, ← mul_assoc, hcomm, mul_assoc, mul_assoc]
        _ = algebraMap ℂ D a * (((n + 1 : ℕ) : D) * x ^ n) := by
              rw [comm_d_pow_x hdx n]
        _ = algebraMap ℂ D (a * ((n + 1 : ℕ) : ℂ)) * x ^ n := by
              rw [map_mul, map_natCast, mul_assoc]

private lemma derivative_ne_zero_of_natDegree_pos {p : Polynomial ℂ} (hdeg : 0 < p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hdeg] at hcoeff
  have hsub : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hdeg
  rw [hsub] at hcoeff
  have hne_lead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hp0; rw [hp0, Polynomial.natDegree_zero] at hdeg; omega)
  have hne_nat : ((p.natDegree : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hne_lead hne_nat hcoeff

private lemma aeval_ne_zero_of_ne_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) :
    ∀ (k : ℕ) (p : Polynomial ℂ), p.natDegree ≤ k → p ≠ 0 → Polynomial.aeval x p ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro p hdeg hp h0
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc; apply hp; rw [hpC, hc, map_zero]
    rw [hpC, Polynomial.aeval_C] at h0
    exact hc0 ((algebraMap ℂ D).injective (by simpa using h0))
  | succ k ih =>
    intro p hdeg hp h0
    by_cases hpos : 0 < p.natDegree
    · have hderiv_ne : p.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos hpos
      have hderiv_deg : p.derivative.natDegree ≤ k := by
        have hlt := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
        omega
      have hderiv_zero : Polynomial.aeval x p.derivative = 0 := by
        rw [← comm_d_aeval hdx p, h0, mul_zero, zero_mul, sub_self]
      exact ih p.derivative hderiv_deg hderiv_ne hderiv_zero
    · exact ih p (by omega) hp h0

private def ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) : Set D :=
  {z | ∃ p q : Polynomial ℂ, Polynomial.aeval x q ≠ 0 ∧
    z = Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹}

private lemma aeval_comm {D : Type*} [Ring D] [Algebra ℂ D] (x : D) (p q : Polynomial ℂ) :
    Polynomial.aeval x p * Polynomial.aeval x q = Polynomial.aeval x q * Polynomial.aeval x p := by
  rw [← map_mul, mul_comm, map_mul]

private lemma aeval_comm_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D)
    (p q : Polynomial ℂ) :
    Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ =
      (Polynomial.aeval x q)⁻¹ * Polynomial.aeval x p := by
  by_cases hq : Polynomial.aeval x q = 0
  · simp [hq]
  · have h1 := aeval_comm x q p
    calc Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹
        = (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q * Polynomial.aeval x p) *
            (Polynomial.aeval x q)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x p * Polynomial.aeval x q) *
            (Polynomial.aeval x q)⁻¹ := by rw [h1]
      _ = (Polynomial.aeval x q)⁻¹ * Polynomial.aeval x p := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma ratSet_comm {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a * b = b * a := by
  obtain ⟨p₁, q₁, _, rfl⟩ := ha
  obtain ⟨p₂, q₂, _, rfl⟩ := hb
  have hinv : (Polynomial.aeval x q₁)⁻¹ * (Polynomial.aeval x q₂)⁻¹ =
      (Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm x q₂ q₁]
  calc Polynomial.aeval x p₁ * (Polynomial.aeval x q₁)⁻¹ *
          (Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹)
      = Polynomial.aeval x p₁ * ((Polynomial.aeval x q₁)⁻¹ * Polynomial.aeval x p₂) *
          (Polynomial.aeval x q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval x p₁ * (Polynomial.aeval x p₂ * (Polynomial.aeval x q₁)⁻¹) *
          (Polynomial.aeval x q₂)⁻¹ := by rw [← aeval_comm_inv x p₂ q₁]
    _ = (Polynomial.aeval x p₁ * Polynomial.aeval x p₂) *
          ((Polynomial.aeval x q₁)⁻¹ * (Polynomial.aeval x q₂)⁻¹) := by simp only [mul_assoc]
    _ = (Polynomial.aeval x p₂ * Polynomial.aeval x p₁) *
          ((Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹) := by
          rw [aeval_comm x p₁ p₂, hinv]
    _ = Polynomial.aeval x p₂ * (Polynomial.aeval x p₁ * (Polynomial.aeval x q₂)⁻¹) *
          (Polynomial.aeval x q₁)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval x p₂ * ((Polynomial.aeval x q₂)⁻¹ * Polynomial.aeval x p₁) *
          (Polynomial.aeval x q₁)⁻¹ := by rw [aeval_comm_inv x p₁ q₂]
    _ = Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹ *
          (Polynomial.aeval x p₁ * (Polynomial.aeval x q₁)⁻¹) := by simp only [mul_assoc]

private lemma ratSet_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) (p : Polynomial ℂ) :
    Polynomial.aeval x p ∈ ratSet x := ⟨p, 1, by simp, by simp⟩

private lemma ratSet_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    (0 : D) ∈ ratSet x := by simpa using ratSet_aeval x 0

private lemma ratSet_one {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    (1 : D) ∈ ratSet x := by simpa using ratSet_aeval x 1

private lemma ratSet_algebraMap {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) (c : ℂ) :
    algebraMap ℂ D c ∈ ratSet x := by simpa using ratSet_aeval x (Polynomial.C c)

private lemma ratSet_x {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    x ∈ ratSet x := by simpa using ratSet_aeval x Polynomial.X

private lemma ratSet_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a + b ∈ ratSet x := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, mul_inv_rev, add_mul]
  congr 1
  · rw [← mul_assoc, mul_assoc (Polynomial.aeval x p₁), mul_inv_cancel₀ hq₂, mul_one]
  · calc Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹
        = Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹ *
            (Polynomial.aeval x q₁ * (Polynomial.aeval x q₁)⁻¹) := by
          rw [mul_inv_cancel₀ hq₁, mul_one]
      _ = Polynomial.aeval x p₂ * Polynomial.aeval x q₁ *
            ((Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹) := by
          rw [← mul_assoc, mul_assoc (Polynomial.aeval x p₂),
            ← aeval_comm_inv x q₁ q₂, ← mul_assoc, mul_assoc]

private lemma ratSet_neg {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a : D}
    (ha : a ∈ ratSet x) : -a ∈ ratSet x := by
  obtain ⟨p, q, hq, rfl⟩ := ha
  exact ⟨-p, q, hq, by simp⟩

private lemma ratSet_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a * b ∈ ratSet x := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_mul, map_mul, mul_inv_rev]
  calc Polynomial.aeval x p₁ * (Polynomial.aeval x q₁)⁻¹ *
          (Polynomial.aeval x p₂ * (Polynomial.aeval x q₂)⁻¹)
      = Polynomial.aeval x p₁ * ((Polynomial.aeval x q₁)⁻¹ * Polynomial.aeval x p₂) *
          (Polynomial.aeval x q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval x p₁ * (Polynomial.aeval x p₂ * (Polynomial.aeval x q₁)⁻¹) *
          (Polynomial.aeval x q₂)⁻¹ := by rw [← aeval_comm_inv x p₂ q₁]
    _ = Polynomial.aeval x p₁ * Polynomial.aeval x p₂ *
          ((Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹) := by
          have hinv : (Polynomial.aeval x q₁)⁻¹ * (Polynomial.aeval x q₂)⁻¹ =
              (Polynomial.aeval x q₂)⁻¹ * (Polynomial.aeval x q₁)⁻¹ := by
            rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm x q₂ q₁]
          rw [mul_assoc, mul_assoc, hinv, ← mul_assoc]

private lemma ratSet_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a : D}
    (ha : a ∈ ratSet x) : a⁻¹ ∈ ratSet x := by
  by_cases ha0 : a = 0
  · rw [ha0, inv_zero]; exact ratSet_zero x
  · obtain ⟨p, q, hq, rfl⟩ := ha
    have hp : Polynomial.aeval x p ≠ 0 := by intro hp0; exact ha0 (by simp [hp0])
    refine ⟨q, p, hp, ?_⟩
    rw [mul_inv_rev, inv_inv]

private lemma ratSet_sub {D : Type*} [DivisionRing D] [Algebra ℂ D] {x a b : D}
    (ha : a ∈ ratSet x) (hb : b ∈ ratSet x) : a - b ∈ ratSet x := by
  rw [sub_eq_add_neg]; exact ratSet_add ha (ratSet_neg hb)

private lemma ratSet_deriv {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d f : D}
    (hdx : d * x - x * d = 1) (hf : f ∈ ratSet x) : d * f - f * d ∈ ratSet x := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  have hQinv : d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d =
      -(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative * (Polynomial.aeval x q)⁻¹ := by
    have h1 : (d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d) *
        Polynomial.aeval x q = -(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative := by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one, ← comm_d_aeval hdx q,
        neg_mul, mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hq, one_mul, neg_sub]
    calc d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d
        = (d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d) *
            Polynomial.aeval x q * (Polynomial.aeval x q)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
      _ = -(Polynomial.aeval x q)⁻¹ * Polynomial.aeval x q.derivative *
            (Polynomial.aeval x q)⁻¹ := by rw [h1]
  have hsplit : d * (Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹) -
      Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ * d =
      (d * Polynomial.aeval x p - Polynomial.aeval x p * d) * (Polynomial.aeval x q)⁻¹ +
      Polynomial.aeval x p * (d * (Polynomial.aeval x q)⁻¹ - (Polynomial.aeval x q)⁻¹ * d) := by
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [hsplit, comm_d_aeval hdx p, hQinv]
  exact ratSet_add
    (ratSet_mul (ratSet_aeval x p.derivative) (ratSet_inv (ratSet_aeval x q)))
    (ratSet_mul (ratSet_aeval x p)
      (ratSet_mul (ratSet_mul (ratSet_neg (ratSet_inv (ratSet_aeval x q)))
        (ratSet_aeval x q.derivative)) (ratSet_inv (ratSet_aeval x q))))

private lemma ratSet_comm_x {D : Type*} [DivisionRing D] [Algebra ℂ D] {x z : D}
    (hz : z ∈ ratSet x) : z * x = x * z := ratSet_comm hz (ratSet_x x)

private lemma comm_evalD_x {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) (n : ℕ) (f : ℕ → D) (hf : ∀ k < n + 1, f k ∈ ratSet x) :
    (∑ k ∈ Finset.range (n + 1), f k * d ^ k) * x -
      x * (∑ k ∈ Finset.range (n + 1), f k * d ^ k) =
      ∑ j ∈ Finset.range n, (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : f 0 * d ^ 0 * x - x * (f 0 * d ^ 0) = 0 := by
    simp only [pow_zero, mul_one, ratSet_comm_x (hf 0 (Nat.zero_lt_succ n)), sub_self]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hfj : f (j + 1) ∈ ratSet x := hf (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
  calc f (j + 1) * d ^ (j + 1) * x - x * (f (j + 1) * d ^ (j + 1))
      = f (j + 1) * (d ^ (j + 1) * x - x * d ^ (j + 1)) := by
          rw [mul_sub, mul_assoc, ← mul_assoc x, ← ratSet_comm_x hfj, mul_assoc]
    _ = f (j + 1) * (((j + 1 : ℕ) : D) * d ^ j) := by rw [comm_pow_d_x hdx j]
    _ = (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j := by rw [mul_assoc]

private lemma evalD_eq_zero_imp {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) :
    ∀ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet x) →
      ∑ k ∈ Finset.range n, f k * d ^ k = 0 → ∀ k < n, f k = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro f hf h0
    have hcomm0 : ∑ j ∈ Finset.range n, (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j = 0 := by
      rw [← comm_evalD_x hdx n f hf, h0, zero_mul, mul_zero, sub_self]
    have hmem : ∀ j < n, f (j + 1) * ((j + 1 : ℕ) : D) ∈ ratSet x := by
      intro j hj
      have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
      rw [hcast]
      exact ratSet_mul (hf (j + 1) (Nat.succ_lt_succ hj)) (ratSet_algebraMap x _)
    have hsucc : ∀ j < n, f (j + 1) = 0 := by
      intro j hj
      have hmul0 := ih (fun j => f (j + 1) * ((j + 1 : ℕ) : D)) hmem hcomm0 j hj
      have hne : ((j + 1 : ℕ) : D) ≠ 0 := by
        have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
        rw [hcast]
        exact by simpa using (algebraMap ℂ D).injective.ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      exact (mul_eq_zero.mp hmul0).resolve_right hne
    have hf0 : f 0 = 0 := by
      rw [Finset.sum_range_succ'] at h0
      have hsum0 : ∑ j ∈ Finset.range n, f (j + 1) * d ^ (j + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hsucc j (Finset.mem_range.mp hj), zero_mul]
      rw [hsum0, zero_add, pow_zero, mul_one] at h0
      exact h0
    intro k hk
    cases k with
    | zero => exact hf0
    | succ j => exact hsucc j (Nat.lt_of_succ_lt_succ hk)

private lemma ratSet_eq_C_of_comm_d {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) {z : D} (hzrat : z ∈ ratSet x) (hzd : d * z = z * d) :
    ∃ c : ℂ, z = algebraMap ℂ D c := by
  classical
  have hex : ∃ n : ℕ, ∃ p q : Polynomial ℂ, q.natDegree ≤ n ∧
      Polynomial.aeval x q ≠ 0 ∧ z = Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ := by
    obtain ⟨p, q, hq, hzp⟩ := hzrat
    exact ⟨q.natDegree, p, q, le_rfl, hq, hzp⟩
  let n := Nat.find hex
  obtain ⟨p, q, hqdeg, hqne, hzp⟩ := Nat.find_spec hex
  have hn0 : n = 0 := by
    by_contra hn_pos
    have hq_pos : 0 < q.natDegree := by
      by_contra h0
      have hle : q.natDegree ≤ n - 1 := by omega
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn_pos) Nat.one_pos)
        ⟨p, q, hle, hqne, hzp⟩
    have hqd_ne : q.derivative ≠ 0 := derivative_ne_zero_of_natDegree_pos hq_pos
    have hqd_aeval : Polynomial.aeval x q.derivative ≠ 0 :=
      aeval_ne_zero_of_ne_zero hdx q.derivative.natDegree q.derivative le_rfl hqd_ne
    have hqd_deg : q.derivative.natDegree ≤ n - 1 := by
      have hlt := Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
      omega
    have hzQ : z * Polynomial.aeval x q = Polynomial.aeval x p := by
      rw [hzp, mul_assoc, inv_mul_cancel₀ hqne, mul_one]
    have hzQd : z * Polynomial.aeval x q.derivative = Polynomial.aeval x p.derivative := by
      rw [← comm_d_aeval hdx q, ← comm_d_aeval hdx p]
      calc z * (d * Polynomial.aeval x q - Polynomial.aeval x q * d)
          = (z * d) * Polynomial.aeval x q - (z * Polynomial.aeval x q) * d := by
              rw [mul_sub, mul_assoc, mul_assoc]
        _ = (d * z) * Polynomial.aeval x q - Polynomial.aeval x p * d := by
              rw [← hzd, hzQ]
        _ = d * Polynomial.aeval x p - Polynomial.aeval x p * d := by
              rw [mul_assoc, hzQ]
    have hz' : z = Polynomial.aeval x p.derivative * (Polynomial.aeval x q.derivative)⁻¹ := by
      calc z = z * Polynomial.aeval x q.derivative * (Polynomial.aeval x q.derivative)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hqd_aeval, mul_one]
        _ = Polynomial.aeval x p.derivative * (Polynomial.aeval x q.derivative)⁻¹ := by
            rw [hzQd]
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn_pos) Nat.one_pos)
      ⟨p.derivative, q.derivative, hqd_deg, hqd_aeval, hz'⟩
  have hq0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero (hn0 ▸ hqdeg)
  have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
  let r : Polynomial ℂ := Polynomial.C (q.coeff 0)⁻¹ * p
  have hzr : z = Polynomial.aeval x r := by
    rw [hzp, hqC, Polynomial.aeval_C]
    simp only [r, map_mul, Polynomial.aeval_C]
    rw [← map_inv₀, Algebra.commutes]
  have hrd : r.derivative = 0 := by
    by_contra hrd_ne
    have hne := aeval_ne_zero_of_ne_zero hdx r.derivative.natDegree r.derivative le_rfl hrd_ne
    have h0 : Polynomial.aeval x r.derivative = 0 := by
      rw [← comm_d_aeval hdx r, ← hzr, hzd, sub_self]
    exact hne h0
  have hr0 : r.natDegree = 0 := by
    by_contra hr_pos
    exact derivative_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hr_pos) hrd
  have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr0
  refine ⟨r.coeff 0, ?_⟩
  conv_lhs => rw [hzr, hrC]
  simp

private def inKd {D : Type*} [DivisionRing D] [Algebra ℂ D] (x d : D) (z : D) : Prop :=
  ∃ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet x) ∧ z = ∑ k ∈ Finset.range n, f k * d ^ k

private lemma inKd_of_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d z : D}
    (hz : z ∈ ratSet x) : inKd x d z := ⟨1, fun _ => z, fun _ _ => hz, by simp⟩

private lemma inKd_d {D : Type*} [DivisionRing D] [Algebra ℂ D] (x d : D) : inKd x d d :=
  ⟨2, fun k => if k = 1 then 1 else 0, fun k _ => by
    dsimp only; split_ifs; exact ratSet_one x; exact ratSet_zero x, by simp⟩

private lemma inKd_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d a b : D}
    (ha : inKd x d a) (hb : inKd x d b) : inKd x d (a + b) := by
  obtain ⟨n₁, f₁, hf₁, rfl⟩ := ha
  obtain ⟨n₂, f₂, hf₂, rfl⟩ := hb
  let n := max n₁ n₂
  let g₁ : ℕ → D := fun k => if k < n₁ then f₁ k else 0
  let g₂ : ℕ → D := fun k => if k < n₂ then f₂ k else 0
  have h1 : ∑ k ∈ Finset.range n₁, f₁ k * d ^ k = ∑ k ∈ Finset.range n, g₁ k * d ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left n₁ n₂))]
    · exact Finset.sum_congr rfl (fun k hk => by simp [g₁, Finset.mem_range.mp hk])
    · intro k _ hk; simp [g₁, Finset.mem_range.not.mp hk]
  have h2 : ∑ k ∈ Finset.range n₂, f₂ k * d ^ k = ∑ k ∈ Finset.range n, g₂ k * d ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right n₁ n₂))]
    · exact Finset.sum_congr rfl (fun k hk => by simp [g₂, Finset.mem_range.mp hk])
    · intro k _ hk; simp [g₂, Finset.mem_range.not.mp hk]
  refine ⟨n, fun k => g₁ k + g₂ k, fun k _ => ?_, ?_⟩
  · apply ratSet_add
    · dsimp only [g₁]; split_ifs with h; exact hf₁ k h; exact ratSet_zero x
    · dsimp only [g₂]; split_ifs with h; exact hf₂ k h; exact ratSet_zero x
  · rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => (add_mul _ _ _).symm)

private lemma inKd_rat_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d c z : D}
    (hc : c ∈ ratSet x) (hz : inKd x d z) : inKd x d (c * z) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  refine ⟨n, fun k => c * f k, fun k hk => ratSet_mul hc (hf k hk), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)

private lemma inKd_mul_d {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d z : D}
    (hz : inKd x d z) : inKd x d (z * d) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  refine ⟨n + 1, fun k => if k = 0 then 0 else f (k - 1), fun k hk => ?_, ?_⟩
  · dsimp only; split_ifs with h0; exact ratSet_zero x; exact hf (k - 1) (by omega)
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by simp [mul_assoc, ← pow_succ])

private lemma inKd_d_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d z : D}
    (hdx : d * x - x * d = 1) (hz : inKd x d z) : inKd x d (d * z) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  induction n with
  | zero => simp [inKd_of_ratSet (ratSet_zero x)]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    apply inKd_add (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)))
    have hstep : d * (f n * d ^ n) = f n * d ^ (n + 1) + (d * f n - f n * d) * d ^ n := by
      have h1 : d * f n = f n * d + (d * f n - f n * d) := by abel
      calc d * (f n * d ^ n) = (d * f n) * d ^ n := by rw [← mul_assoc]
        _ = (f n * d + (d * f n - f n * d)) * d ^ n := congrArg (· * d ^ n) h1
        _ = f n * d ^ (n + 1) + (d * f n - f n * d) * d ^ n := by
            rw [add_mul, mul_assoc, ← pow_succ']
    rw [hstep]
    have hpow : ∀ (m : ℕ) (c : D), c ∈ ratSet x → inKd x d (c * d ^ m) := by
      intro m c hc
      induction m with
      | zero => simpa using inKd_of_ratSet hc
      | succ m ihm => rw [pow_succ, ← mul_assoc]; exact inKd_mul_d ihm
    exact inKd_add (hpow (n + 1) (f n) (hf n (Nat.lt_succ_self n)))
      (hpow n (d * f n - f n * d) (ratSet_deriv hdx (hf n (Nat.lt_succ_self n))))

private lemma inKd_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d a b : D}
    (hdx : d * x - x * d = 1) (ha : inKd x d a) (hb : inKd x d b) : inKd x d (a * b) := by
  obtain ⟨n, f, hf, rfl⟩ := ha
  induction n with
  | zero => simp [inKd_of_ratSet (ratSet_zero x)]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    apply inKd_add (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)))
    rw [mul_assoc]
    apply inKd_rat_mul (hf n (Nat.lt_succ_self n))
    clear ih hf f
    induction n with
    | zero => simpa using hb
    | succ n ihn => rw [pow_succ', mul_assoc]; exact inKd_d_mul hdx ihn

private lemma adjoin_subset_inKd {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) {z : D} (hz : z ∈ Algebra.adjoin ℂ ({x, d} : Set D)) :
    inKd x d z := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · rw [h]; exact inKd_of_ratSet (ratSet_x x)
    · rw [Set.mem_singleton_iff.mp h]; exact inKd_d x d
  · intro c; exact inKd_of_ratSet (ratSet_algebraMap x c)
  · intro a b _ _ ha hb; exact inKd_add ha hb
  · intro a b _ _ ha hb; exact inKd_mul hdx ha hb

private lemma centralizer_x_eq_ratSet_local {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    {z : D} (hzx : z * x = x * z) : z ∈ ratSet x := by
  classical
  have hex : ∃ n : ℕ, ∃ (a b : D) (f : ℕ → D),
      inKd x d a ∧ (∀ k < n + 1, f k ∈ ratSet x) ∧
      b = ∑ k ∈ Finset.range (n + 1), f k * d ^ k ∧ b ≠ 0 ∧ z = a * b⁻¹ := by
    obtain ⟨a, ha, b, hb, hbne, hzab⟩ := hfrac z
    obtain ⟨m, f, hf, rfl⟩ := adjoin_subset_inKd hdx hb
    cases m with
    | zero => simp at hbne
    | succ n => exact ⟨n, a, _, f, adjoin_subset_inKd hdx ha, hf, rfl, hbne, hzab⟩
  set n := Nat.find hex with hn_def
  obtain ⟨a, b, f, ha, hf, hb_eq, hbne, hzab⟩ := Nat.find_spec hex
  have hf' : ∀ k < n + 1, f k ∈ ratSet x := by rw [hn_def]; exact hf
  have hb_eq' : b = ∑ k ∈ Finset.range (n + 1), f k * d ^ k := by rw [hn_def]; exact hb_eq
  have hn0 : n = 0 := by
    by_contra hn_pos
    obtain ⟨m, hnm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos
    have hfm : f (m + 1) ≠ 0 := by
      intro hfm0
      have hlt : m < Nat.find hex := by rw [← hn_def, hnm]; exact Nat.lt_succ_self m
      refine Nat.find_min hex hlt ⟨a, b, f, ha, fun k hk => hf' k (by omega), ?_, hbne, hzab⟩
      rw [hb_eq', hnm, Finset.sum_range_succ, hfm0, zero_mul, add_zero]
    let b' : D := b * x - x * b
    let a' : D := a * x - x * a
    have hb'_eq : b' = ∑ j ∈ Finset.range (m + 1), (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j := by
      dsimp only [b']; rw [hb_eq', hnm]
      exact comm_evalD_x hdx (m + 1) f (by simpa [hnm] using hf')
    have hf'_mem : ∀ j < m + 1, f (j + 1) * ((j + 1 : ℕ) : D) ∈ ratSet x := by
      intro j hj
      have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
      rw [hcast]
      exact ratSet_mul (hf' (j + 1) (by omega)) (ratSet_algebraMap x _)
    have hb'_ne : b' ≠ 0 := by
      intro hb'0
      rw [hb'_eq] at hb'0
      have h0 := evalD_eq_zero_imp hdx (m + 1) _ hf'_mem hb'0 m (Nat.lt_succ_self m)
      have hne : ((m + 1 : ℕ) : D) ≠ 0 := by
        have hcast : ((m + 1 : ℕ) : D) = algebraMap ℂ D ((m + 1 : ℕ) : ℂ) := by simp
        rw [hcast]
        exact by simpa using (algebraMap ℂ D).injective.ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      exact hfm ((mul_eq_zero.mp h0).resolve_right hne)
    have ha'_mem : inKd x d a' := by
      dsimp only [a']; rw [sub_eq_add_neg]
      refine inKd_add (inKd_mul hdx ha (inKd_of_ratSet (ratSet_x x))) ?_
      have hneg : -(x * a) = (-x) * a := by simp
      rw [hneg]
      exact inKd_rat_mul (ratSet_neg (ratSet_x x)) ha
    have hz_eq' : z = a' * b'⁻¹ := by
      have hzb' : z * b' = a' := by
        dsimp only [b', a']
        have hzb : z * b = a := by rw [hzab, mul_assoc, inv_mul_cancel₀ hbne, mul_one]
        calc z * (b * x - x * b) = z * b * x - (z * x) * b := by
              rw [mul_sub, mul_assoc, mul_assoc]
          _ = a * x - (x * z) * b := by rw [hzb, hzx]
          _ = a * x - x * a := by rw [mul_assoc, hzb]
      calc z = z * b' * b'⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb'_ne, mul_one]
        _ = a' * b'⁻¹ := by rw [hzb']
    have hlt : m < Nat.find hex := by rw [← hn_def, hnm]; exact Nat.lt_succ_self m
    exact Nat.find_min hex hlt ⟨a', b', _, ha'_mem, hf'_mem, hb'_eq, hb'_ne, hz_eq'⟩
  have hb_rat : b ∈ ratSet x := by
    rw [hb_eq', hn0]; simpa using hf' 0 (by omega)
  have hz_Kd : inKd x d z := by
    rw [hzab]; exact inKd_mul hdx ha (inKd_of_ratSet (ratSet_inv hb_rat))
  obtain ⟨m, g, hg, hzg⟩ := hz_Kd
  cases m with
  | zero => rw [hzg]; simp [ratSet_zero x]
  | succ m =>
    have hcomm0 : ∑ j ∈ Finset.range m, (g (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j = 0 := by
      rw [← comm_evalD_x hdx m g hg, ← hzg, hzx, sub_self]
    have hg'_mem : ∀ j < m, g (j + 1) * ((j + 1 : ℕ) : D) ∈ ratSet x := by
      intro j hj
      have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
      rw [hcast]
      exact ratSet_mul (hg (j + 1) (Nat.succ_lt_succ hj)) (ratSet_algebraMap x _)
    have htail : ∀ j < m, g (j + 1) = 0 := by
      intro j hj
      have h0 := evalD_eq_zero_imp hdx m _ hg'_mem hcomm0 j hj
      have hne : ((j + 1 : ℕ) : D) ≠ 0 := by
        have hcast : ((j + 1 : ℕ) : D) = algebraMap ℂ D ((j + 1 : ℕ) : ℂ) := by simp
        rw [hcast]
        exact by simpa using (algebraMap ℂ D).injective.ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      exact (mul_eq_zero.mp h0).resolve_right hne
    rw [hzg, Finset.sum_range_succ']
    have hsum0 : ∑ j ∈ Finset.range m, g (j + 1) * d ^ (j + 1) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; rw [htail j (Finset.mem_range.mp hj), zero_mul]
    rw [hsum0, zero_add, pow_zero, mul_one]
    exact hg 0 (Nat.zero_lt_succ m)

end WeylBasics

section RightOreWeyl

private def triIdx (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)

private lemma two_mul_card_triIdx : ∀ n : ℕ, 2 * (triIdx n).card = (n + 1) * (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := two_mul_card_triIdx n
    let diag : Finset (ℕ × ℕ) := (Finset.range (n + 2)).image (fun i => (i, n + 1 - i))
    have hdisj : Disjoint (triIdx n) diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p.1 + p.2 ≤ n := (Finset.mem_filter.mp hp1).2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
      have hi' : i < n + 2 := Finset.mem_range.mp hi
      omega
    have hunion : triIdx (n + 1) = triIdx n ∪ diag := by
      ext ⟨a, b⟩
      simp only [triIdx, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hle : a + b ≤ n
        · exact Or.inl ⟨⟨by omega, by omega⟩, hle⟩
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdiag_card : diag.card = n + 2 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (n + 2)
      · intro i j hij
        exact congrArg Prod.fst hij
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card]
    nlinarith

private noncomputable def weylSub {D : Type*} [DivisionRing D] [Algebra ℂ D] (u v : D) (n : ℕ) :
    Submodule ℂ D :=
  Submodule.span ℂ ((fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) '' (triIdx n : Set (ℕ × ℕ)))

private lemma weylSub_mono {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D} {m n : ℕ}
    (hmn : m ≤ n) : weylSub u v m ≤ weylSub u v n := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro p hp
  simp only [Finset.mem_coe, triIdx, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma monomial_mem_weylSub {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    {i j n : ℕ} (h : i + j ≤ n) : u ^ i * v ^ j ∈ weylSub u v n := by
  apply Submodule.subset_span
  refine ⟨(i, j), ?_, rfl⟩
  simp only [Finset.mem_coe, triIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, h⟩

private lemma v_mul_monomial_mem_weylSub {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) (a b : ℕ) :
    v * (u ^ a * v ^ b) ∈ weylSub u v (a + b + 1) := by
  cases a with
  | zero =>
    simp only [pow_zero, one_mul, zero_add]
    have h : v * v ^ b = u ^ 0 * v ^ (b + 1) := by rw [pow_zero, one_mul, pow_succ']
    rw [h]
    exact monomial_mem_weylSub (by omega)
  | succ a =>
    have hcomm := comm_d_pow_x hvu a
    have h1 : v * u ^ (a + 1) = u ^ (a + 1) * v + ((a + 1 : ℕ) : D) * u ^ a := by
      rw [← hcomm]; abel
    have h2 : v * (u ^ (a + 1) * v ^ b) =
        u ^ (a + 1) * v ^ (b + 1) + ((a + 1 : ℕ) : ℂ) • (u ^ a * v ^ b) := by
      rw [← mul_assoc, h1, add_mul, mul_assoc, ← pow_succ', Algebra.smul_def, map_natCast,
        mul_assoc]
    rw [h2]
    exact Submodule.add_mem _ (monomial_mem_weylSub (by omega))
      (Submodule.smul_mem _ _ (monomial_mem_weylSub (by omega)))

private lemma weylSub_mul_mem {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {m n : ℕ} {x y : D}
    (hx : x ∈ weylSub u v m) (hy : y ∈ weylSub u v n) : x * y ∈ weylSub u v (m + n) := by
  have hmon : ∀ (j m n i a b : ℕ), i + j ≤ m → a + b ≤ n →
      (u ^ i * v ^ j) * (u ^ a * v ^ b) ∈ weylSub u v (m + n) := by
    intro j
    induction j with
    | zero =>
      intro m n i a b hi hab
      simp only [pow_zero, mul_one, ← mul_assoc, ← pow_add]
      exact monomial_mem_weylSub (by omega)
    | succ j ih =>
      intro m n i a b hij hab
      have hstep : (u ^ i * v ^ (j + 1)) * (u ^ a * v ^ b) =
          (u ^ i * v ^ j) * (v * (u ^ a * v ^ b)) := by
        rw [pow_succ, mul_assoc, mul_assoc, ← mul_assoc (u ^ i)]
      rw [hstep]
      have hvm := v_mul_monomial_mem_weylSub hvu a b
      have hle : weylSub u v (a + b + 1) ≤ weylSub u v (n + 1) := weylSub_mono (by omega)
      have hvm' : v * (u ^ a * v ^ b) ∈ weylSub u v (n + 1) := hle hvm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hvm'
      · rintro _ ⟨⟨a', b'⟩, hp, rfl⟩
        simp only [Finset.mem_coe, triIdx, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        have hrec := ih (m - 1) (n + 1) i a' b' (by omega) (by omega)
        exact weylSub_mono (by omega) hrec
      · simp
      · intro z₁ z₂ _ _ hz₁ hz₂
        rw [mul_add]; exact Submodule.add_mem _ hz₁ hz₂
      · intro c z _ hz
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    simp only [Finset.mem_coe, triIdx, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hij
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      simp only [Finset.mem_coe, triIdx, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hab
      exact hmon j m n i a b hij.2 hab.2
    · simp
    · intro z₁ z₂ _ _ hz₁ hz₂; rw [mul_add]; exact Submodule.add_mem _ hz₁ hz₂
    · intro c z _ hz; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
  · simp
  · intro z₁ z₂ _ _ hz₁ hz₂; rw [add_mul]; exact Submodule.add_mem _ hz₁ hz₂
  · intro c z _ hz; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hz

private lemma adjoin_subset_weylSub {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {z : D} (hz : z ∈ Algebra.adjoin ℂ ({u, v} : Set D)) :
    ∃ n : ℕ, z ∈ weylSub u v n := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · refine ⟨1, ?_⟩
      rw [h]
      simpa using monomial_mem_weylSub (u := u) (v := v) (i := 1) (j := 0) (n := 1) (by omega)
    · refine ⟨1, ?_⟩
      rw [Set.mem_singleton_iff.mp h]
      simpa using monomial_mem_weylSub (u := u) (v := v) (i := 0) (j := 1) (n := 1) (by omega)
  · intro c
    refine ⟨0, ?_⟩
    have hc : algebraMap ℂ D c = c • (u ^ 0 * v ^ 0) := by simp [Algebra.smul_def]
    rw [hc]
    exact Submodule.smul_mem _ c (monomial_mem_weylSub le_rfl)
  · intro a b _ _ ⟨n₁, ha⟩ ⟨n₂, hb⟩
    exact ⟨max n₁ n₂, Submodule.add_mem _
      (weylSub_mono (le_max_left n₁ n₂) ha) (weylSub_mono (le_max_right n₁ n₂) hb)⟩
  · intro a b _ _ ⟨n₁, ha⟩ ⟨n₂, hb⟩
    exact ⟨n₁ + n₂, weylSub_mul_mem hvu ha hb⟩

private lemma weylSub_subset_adjoin {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D} {n : ℕ}
    {z : D} (hz : z ∈ weylSub u v n) : z ∈ Algebra.adjoin ℂ ({u, v} : Set D) := by
  have hu : u ∈ Algebra.adjoin ℂ ({u, v} : Set D) := Algebra.subset_adjoin (by simp)
  have hv : v ∈ Algebra.adjoin ℂ ({u, v} : Set D) := Algebra.subset_adjoin (by simp)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨⟨i, j⟩, _, rfl⟩
    exact mul_mem (pow_mem hu i) (pow_mem hv j)
  · exact zero_mem _
  · intro a b _ _ ha hb; exact add_mem ha hb
  · intro c a _ ha; exact Subalgebra.smul_mem _ ha c

private lemma weylSub_linearIndependent {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) (n : ℕ) :
    LinearIndependent ℂ (fun p : triIdx n => (⟨u ^ p.1.1 * v ^ p.1.2,
      monomial_mem_weylSub (Finset.mem_filter.mp p.2).2⟩ : weylSub u v n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hval : ∑ p : triIdx n, g p • (u ^ p.1.1 * v ^ p.1.2) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum] using this
  let c : ℕ → ℕ → ℂ := fun i j =>
    if h : (i, j) ∈ triIdx n then g ⟨(i, j), h⟩ else 0
  let f : ℕ → D := fun j => ∑ i ∈ Finset.range (n + 1), algebraMap ℂ D (c i j) * u ^ i
  have hf_rat : ∀ j < n + 1, f j ∈ ratSet u := by
    intro j _
    let poly : Polynomial ℂ := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (c i j)
    have hpoly : Polynomial.aeval u poly = f j := by
      simp [poly, f, map_sum, Polynomial.aeval_monomial]
    rw [← hpoly]
    exact ratSet_aeval u poly
  have hsum : ∑ j ∈ Finset.range (n + 1), f j * v ^ j = 0 := by
    have h1 : ∑ j ∈ Finset.range (n + 1), f j * v ^ j =
        ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
          algebraMap ℂ D (c p.1 p.2) * (u ^ p.1 * v ^ p.2) := by
      rw [Finset.sum_product_right]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
    rw [h1]
    have h2 : ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        algebraMap ℂ D (c p.1 p.2) * (u ^ p.1 * v ^ p.2) =
        ∑ p ∈ triIdx n, algebraMap ℂ D (c p.1 p.2) * (u ^ p.1 * v ^ p.2) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      have hp' : (p.1, p.2) ∉ triIdx n := hp
      simp [c, hp']
    rw [h2]
    rw [← Finset.sum_attach (triIdx n)]
    calc ∑ p ∈ (triIdx n).attach, algebraMap ℂ D (c p.1.1 p.1.2) * (u ^ p.1.1 * v ^ p.1.2)
        = ∑ p : triIdx n, g p • (u ^ p.1.1 * v ^ p.1.2) := by
            rw [← Finset.univ_eq_attach]
            apply Finset.sum_congr rfl
            intro p _
            simp [c, p.2, Algebra.smul_def]
      _ = 0 := hval
  have hf0 := evalD_eq_zero_imp hvu (n + 1) f hf_rat hsum
  intro p
  have hp_mem := Finset.mem_filter.mp p.2
  have hj_lt : p.1.2 < n + 1 := (Finset.mem_range.mp (Finset.mem_product.mp hp_mem.1).2)
  have hi_lt : p.1.1 < n + 1 := (Finset.mem_range.mp (Finset.mem_product.mp hp_mem.1).1)
  let poly : Polynomial ℂ := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (c i p.1.2)
  have hpoly0 : Polynomial.aeval u poly = 0 := by
    have : Polynomial.aeval u poly = f p.1.2 := by
      simp [poly, f, map_sum, Polynomial.aeval_monomial]
    rw [this, hf0 p.1.2 hj_lt]
  have hpoly_eq0 : poly = 0 := by
    by_contra hne
    exact aeval_ne_zero_of_ne_zero hvu poly.natDegree poly le_rfl hne hpoly0
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff p.1.1) hpoly_eq0
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
    Finset.sum_ite_eq', Finset.mem_range, hi_lt, ↓reduceIte] at hcoeff
  simpa [c, p.2] using hcoeff

private lemma finrank_weylSub {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) (n : ℕ) :
    Module.finrank ℂ (weylSub u v n) = (triIdx n).card := by
  classical
  let L : (triIdx n → ℂ) →ₗ[ℂ] weylSub u v n :=
    { toFun := fun c => ⟨∑ p : triIdx n, c p • (u ^ p.1.1 * v ^ p.1.2),
        Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _
          (monomial_mem_weylSub (Finset.mem_filter.mp p.2).2))⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib])
      map_smul' := fun a c => Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          Finset.smul_sum, smul_smul]) }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hli := Fintype.linearIndependent_iff.mp (weylSub_linearIndependent hvu n)
    funext p
    apply hli c
    apply Subtype.ext
    have hval := congrArg Subtype.val hc
    simpa [L, Submodule.coe_sum] using hval
  have hLsurj : Function.Surjective L := by
    rintro ⟨x, hx⟩
    have hmem : x ∈ (LinearMap.range L).map (weylSub u v n).subtype := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨p, hp, rfl⟩
        let e_p : triIdx n → ℂ := fun q => if q = ⟨p, hp⟩ then 1 else 0
        refine ⟨L e_p, ⟨e_p, rfl⟩, ?_⟩
        change ∑ q : triIdx n, e_p q • (u ^ q.1.1 * v ^ q.1.2) = u ^ p.1 * v ^ p.2
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · simp [e_p]
        · intro q _ hq; simp [e_p, hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact zero_mem _
      · intro a b _ _ ha hb; exact add_mem ha hb
      · intro c a _ ha; exact Submodule.smul_mem _ c ha
    obtain ⟨y, ⟨c, rfl⟩, hy⟩ := hmem
    exact ⟨c, Subtype.ext hy⟩
  let e : (triIdx n → ℂ) ≃ₗ[ℂ] weylSub u v n := LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma right_ore_weyl {D : Type*} [DivisionRing D] [Algebra ℂ D] {u v : D}
    (hvu : v * u - u * v = 1) {a b : D}
    (ha : a ∈ Algebra.adjoin ℂ ({u, v} : Set D))
    (hb : b ∈ Algebra.adjoin ℂ ({u, v} : Set D)) (hbne : b ≠ 0) :
    ∃ x ∈ Algebra.adjoin ℂ ({u, v} : Set D),
      ∃ y ∈ Algebra.adjoin ℂ ({u, v} : Set D), y ≠ 0 ∧ a * y = b * x := by
  by_cases ha0 : a = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ha0]⟩
  · obtain ⟨d₁, ha₁⟩ := adjoin_subset_weylSub hvu ha
    obtain ⟨d₂, hb₂⟩ := adjoin_subset_weylSub hvu hb
    let d := max d₁ d₂
    have ha_d : a ∈ weylSub u v d := weylSub_mono (le_max_left d₁ d₂) ha₁
    have hb_d : b ∈ weylSub u v d := weylSub_mono (le_max_right d₁ d₂) hb₂
    let n := 4 * d + 4
    have hfd_n : FiniteDimensional ℂ (weylSub u v n) :=
      FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet (triIdx n)).image _)
    have hfd_dn : FiniteDimensional ℂ (weylSub u v (d + n)) :=
      FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet (triIdx (d + n))).image _)
    let T : weylSub u v n × weylSub u v n →ₗ[ℂ] weylSub u v (d + n) :=
      { toFun := fun p => ⟨b * p.1.1 - a * p.2.1,
          Submodule.sub_mem _ (weylSub_mul_mem hvu hb_d p.1.2)
            (weylSub_mul_mem hvu ha_d p.2.2)⟩
        map_add' := fun p q => Subtype.ext (by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add]; abel)
        map_smul' := fun c p => Subtype.ext (by
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
            mul_smul_comm, smul_sub]) }
    have hlt : Module.finrank ℂ (weylSub u v (d + n)) <
        Module.finrank ℂ (weylSub u v n × weylSub u v n) := by
      rw [Module.finrank_prod, finrank_weylSub hvu (d + n), finrank_weylSub hvu n]
      have h1 := two_mul_card_triIdx n
      have h2 := two_mul_card_triIdx (d + n)
      have hn_eq : n = 4 * d + 4 := rfl
      nlinarith
    have hnot_inj : ¬ Function.Injective T := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨⟨x, y⟩, hT0, hne0⟩ := hnot_inj
    have heq : b * x.1 = a * y.1 := sub_eq_zero.mp (congrArg Subtype.val hT0)
    have hyne : y.1 ≠ 0 := by
      intro hy0
      rw [hy0, mul_zero] at heq
      have hx0 : x.1 = 0 := (mul_eq_zero.mp heq).resolve_left hbne
      exact hne0 (Prod.ext (Subtype.ext hx0) (Subtype.ext hy0))
    exact ⟨x.1, weylSub_subset_adjoin x.2, y.1, weylSub_subset_adjoin y.2, hyne, heq.symm⟩

private noncomputable def weylFracSubalgebra {D : Type*} [DivisionRing D] [Algebra ℂ D]
    {u v : D} (hvu : v * u - u * v = 1) : Subalgebra ℂ D where
  carrier := {z | ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
    ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹}
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁ne, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂ne, rfl⟩
    obtain ⟨x, hx, y, hy, hyne, hxy⟩ := right_ore_weyl hvu ha₂ hb₁ hb₁ne
    refine ⟨a₁ * x, mul_mem ha₁ hx, b₂ * y, mul_mem hb₂ hy, mul_ne_zero hb₂ne hyne, ?_⟩
    have hcomm : b₁⁻¹ * a₂ = x * y⁻¹ := by
      calc b₁⁻¹ * a₂ = b₁⁻¹ * (a₂ * y) * y⁻¹ := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hyne, mul_one]
        _ = b₁⁻¹ * (b₁ * x) * y⁻¹ := by rw [hxy]
        _ = x * y⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hb₁ne, one_mul]
    calc a₁ * b₁⁻¹ * (a₂ * b₂⁻¹)
        = a₁ * (b₁⁻¹ * a₂) * b₂⁻¹ := by simp only [mul_assoc]
      _ = a₁ * (x * y⁻¹) * b₂⁻¹ := by rw [hcomm]
      _ = (a₁ * x) * (b₂ * y)⁻¹ := by rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc a₁]
  one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁ne, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂ne, rfl⟩
    obtain ⟨x, hx, y, hy, hyne, hxy⟩ := right_ore_weyl hvu hb₁ hb₂ hb₂ne
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0, mul_zero] at hxy
      exact (mul_ne_zero hb₁ne hyne) hxy
    refine ⟨a₁ * y + a₂ * x, add_mem (mul_mem ha₁ hy) (mul_mem ha₂ hx),
      b₁ * y, mul_mem hb₁ hy, mul_ne_zero hb₁ne hyne, ?_⟩
    rw [add_mul, mul_inv_rev]
    congr 1
    · rw [← mul_assoc, mul_assoc a₁, mul_inv_cancel₀ hyne, mul_one]
    · rw [← mul_inv_rev, hxy, mul_inv_rev, ← mul_assoc, mul_assoc a₂, mul_inv_cancel₀ hxne, mul_one]
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  algebraMap_mem' := fun c =>
    ⟨algebraMap ℂ D c, algebraMap_mem _ c, 1, one_mem _, one_ne_zero, by simp⟩

private lemma weylFracSubalgebra_inv {D : Type*} [DivisionRing D] [Algebra ℂ D]
    {u v : D} (hvu : v * u - u * v = 1) {z : D} (hz : z ∈ weylFracSubalgebra hvu) :
    z⁻¹ ∈ weylFracSubalgebra hvu := by
  by_cases hz0 : z = 0
  · rw [hz0, inv_zero]; exact zero_mem _
  · obtain ⟨a, ha, b, hb, hbne, rfl⟩ := hz
    have hane : a ≠ 0 := by intro ha0; exact hz0 (by simp [ha0])
    exact ⟨b, hb, a, ha, hane, by rw [mul_inv_rev, inv_inv]⟩

end RightOreWeyl

section RightElimination

private lemma exists_nonzero_right_solution {E : Type*} [DivisionRing E] {ι : Type*}
    [DecidableEq ι] {κ : Type*} [DecidableEq κ] (s : Finset κ) (t : Finset ι)
    (f : ι → κ → E) (hcard : s.card < t.card) :
    ∃ a : ι → E, (∃ i ∈ t, a i ≠ 0) ∧ ∀ k ∈ s, ∑ i ∈ t, f i k * a i = 0 := by
  classical
  revert t f hcard
  induction s using Finset.induction with
  | empty =>
    intro t f ht
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp ht
    exact ⟨fun i => if i = i₀ then 1 else 0, ⟨i₀, hi₀, by simp⟩, fun k hk => by simp at hk⟩
  | @insert k₀ s' hk₀ ih =>
    intro t f ht
    rw [Finset.card_insert_of_notMem hk₀] at ht
    by_cases hall : ∀ i ∈ t, f i k₀ = 0
    · obtain ⟨a, hnz, hsol⟩ := ih t f (Nat.lt_of_succ_lt ht)
      refine ⟨a, hnz, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · apply Finset.sum_eq_zero; intro i hi; simp [hall i hi]
      · exact hsol k hk'
    · push Not at hall
      obtain ⟨i₀, hi₀, hfi₀⟩ := hall
      let t' := t.erase i₀
      have ht'card : s'.card < t'.card := by
        have h1 : t'.card + 1 = t.card := Finset.card_erase_add_one hi₀
        omega
      let f' : ι → κ → E := fun i k => f i k - f i₀ k * (f i₀ k₀)⁻¹ * f i k₀
      obtain ⟨b, ⟨i₁, hi₁, hbi₁⟩, hb_sol⟩ := ih t' f' ht'card
      let a₀ : E := -(f i₀ k₀)⁻¹ * (∑ i ∈ t', f i k₀ * b i)
      let a : ι → E := fun i => if i = i₀ then a₀ else b i
      have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
      have hi₁_mem : i₁ ∈ t := (Finset.mem_erase.mp hi₁).2
      refine ⟨a, ⟨i₁, hi₁_mem, by simp [a, hi₁_ne, hbi₁]⟩, ?_⟩
      intro k hk
      have hsplit : ∑ i ∈ t, f i k * a i = f i₀ k * a i₀ + ∑ i ∈ t', f i k * a i := by
        rw [← Finset.add_sum_erase t (fun i => f i k * a i) hi₀]
      have hsum_t' : ∑ i ∈ t', f i k * a i = ∑ i ∈ t', f i k * b i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [a, (Finset.mem_erase.mp hi).1]
      rw [hsplit, hsum_t']
      have ha₀_val : a i₀ = a₀ := by simp [a]
      rw [ha₀_val]
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · dsimp only [a₀]
        rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hfi₀, one_mul, neg_add_cancel]
      · have hbk := hb_sol k hk'
        dsimp only [f'] at hbk
        have hexp : ∑ i ∈ t', (f i k - f i₀ k * (f i₀ k₀)⁻¹ * f i k₀) * b i =
            (∑ i ∈ t', f i k * b i) -
            f i₀ k * (f i₀ k₀)⁻¹ * (∑ i ∈ t', f i k₀ * b i) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hexp, sub_eq_zero] at hbk
        dsimp only [a₀]
        rw [hbk, neg_mul, mul_neg, ← mul_assoc, neg_add_cancel]

private noncomputable abbrev subalgebraDivisionRing {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (E : Subalgebra ℂ D) (hinv : ∀ z ∈ E, z⁻¹ ∈ E) : DivisionRing E :=
  { (inferInstance : Ring E) with
    inv := fun x => ⟨x.1⁻¹, hinv x.1 x.2⟩
    mul_inv_cancel := fun x hx => Subtype.ext (mul_inv_cancel₀ (fun h => hx (Subtype.ext h)))
    inv_zero := Subtype.ext inv_zero
    nnqsmul := _
    qsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul_def := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩ }

private noncomputable abbrev ratSubfieldField {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (t : D) : Subalgebra ℂ D where
  carrier := ratSet t
  mul_mem' := ratSet_mul
  one_mem' := ratSet_one t
  add_mem' := ratSet_add
  zero_mem' := ratSet_zero t
  algebraMap_mem' := ratSet_algebraMap t

private noncomputable abbrev ratSubfieldAsField {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (t : D) : Field (ratSubfieldField t) :=
  { subalgebraDivisionRing (ratSubfieldField t) (fun _ hz => ratSet_inv hz) with
    mul_comm := fun a b => Subtype.ext (ratSet_comm a.2 b.2) }

private lemma weyl_right_span_all {D : Type} [DivisionRing D] [Algebra ℂ D]
    {t s u v du : D} {ws : Finset D} {E : Subalgebra ℂ D}
    (hst : s * t - t * s = 1)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({t, s} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({t, s} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (hdu_K : du ∈ ratSet t) (hdu_ne : du ≠ 0)
    (hv_sub_K : v - du⁻¹ * s ∈ ratSet t)
    (hEinv : ∀ z ∈ E, z⁻¹ ∈ E) (hv_E : v ∈ E)
    (hratU_E : ∀ z ∈ ratSet u, z ∈ E)
    (hws_K : ∀ w ∈ ws, w ∈ ratSet t)
    (hws_span : ∀ k ∈ ratSet t, ∃ c : D → D, (∀ w ∈ ws, c w ∈ ratSet u) ∧ k = ∑ w ∈ ws, w * c w) :
    ∀ z : D, ∃ c : D → D, (∀ w ∈ ws, c w ∈ E) ∧ z = ∑ w ∈ ws, w * c w := by
  classical
  let v₀ : D := du⁻¹ * s
  let inV : D → Prop := fun z => ∃ c : D → D, (∀ w ∈ ws, c w ∈ E) ∧ z = ∑ w ∈ ws, w * c w
  have hV_zero : inV 0 := ⟨fun _ => 0, fun _ _ => zero_mem E, by simp⟩
  have hV_add : ∀ {a b : D}, inV a → inV b → inV (a + b) := by
    rintro a b ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨fun w => c₁ w + c₂ w, fun w hw => add_mem (hc₁ w hw) (hc₂ w hw), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => (mul_add w _ _).symm)
  have hV_neg : ∀ {a : D}, inV a → inV (-a) := by
    rintro a ⟨c, hc, rfl⟩
    refine ⟨fun w => -c w, fun w hw => neg_mem (hc w hw), ?_⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun w _ => (mul_neg w _).symm)
  have hV_mul_E : ∀ {a e : D}, inV a → e ∈ E → inV (a * e) := by
    rintro a e ⟨c, hc, rfl⟩ he
    refine ⟨fun w => c w * e, fun w hw => mul_mem (hc w hw) he, ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun w _ => mul_assoc w _ e)
  have hV_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → D), (∀ i ∈ S, inV (f i)) →
      inV (∑ i ∈ S, f i) := by
    intro ι S f hf
    induction S using Finset.induction with
    | empty => simpa using hV_zero
    | insert a S' ha ih =>
      rw [Finset.sum_insert ha]
      exact hV_add (hf a (Finset.mem_insert_self a S'))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have hK_inV : ∀ k ∈ ratSet t, inV k := by
    intro k hk
    obtain ⟨c, hc, hsum⟩ := hws_span k hk
    exact ⟨c, fun w hw => hratU_E _ (hc w hw), hsum⟩
  have hK_mul_V : ∀ {k z : D}, k ∈ ratSet t → inV z → inV (k * z) := by
    rintro k z hk ⟨c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply hV_sum
    intro w hw
    rw [← mul_assoc]
    exact hV_mul_E (hK_inV (k * w) (ratSet_mul hk (hws_K w hw))) (hc w hw)
  have hv_mul_V : ∀ {z : D}, inV z → inV (v * z) := by
    rintro z ⟨c, hc, rfl⟩
    rw [Finset.mul_sum]
    apply hV_sum
    intro w hw
    have hwK : w ∈ ratSet t := hws_K w hw
    have hvw_comm : v * w - w * v ∈ ratSet t := by
      have hr : v - v₀ ∈ ratSet t := hv_sub_K
      have hrw : (v - v₀) * w = w * (v - v₀) := ratSet_comm hr hwK
      have hv0w : v₀ * w - w * v₀ = du⁻¹ * (s * w - w * s) := by
        have hcomm_w : w * du⁻¹ = du⁻¹ * w := ratSet_comm hwK (ratSet_inv hdu_K)
        dsimp only [v₀]
        rw [mul_sub, mul_assoc, ← mul_assoc w, hcomm_w, mul_assoc]
      have hvw_eq : v * w - w * v = v₀ * w - w * v₀ := by
        have hdiff : (v - v₀) * w - w * (v - v₀) = 0 := sub_eq_zero.mpr hrw
        calc v * w - w * v = (v₀ * w - w * v₀) + ((v - v₀) * w - w * (v - v₀)) := by
              simp only [sub_mul, mul_sub]; abel
          _ = v₀ * w - w * v₀ := by rw [hdiff, add_zero]
      rw [hvw_eq, hv0w]
      exact ratSet_mul (ratSet_inv hdu_K) (ratSet_deriv hst hwK)
    have hvw_V : inV (v * w) := by
      have heq : v * w = w * v + (v * w - w * v) := by abel
      rw [heq]
      exact hV_add (hV_mul_E (hK_inV w hwK) hv_E) (hK_inV _ hvw_comm)
    rw [← mul_assoc]
    exact hV_mul_E hvw_V (hc w hw)
  have hs_mul_V : ∀ {z : D}, inV z → inV (s * z) := by
    intro z hz
    let r : D := v - v₀
    have hs_eq : s = du * (v - r) := by
      dsimp only [r, v₀]
      rw [sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hdu_ne, one_mul]
    rw [hs_eq, mul_assoc, sub_mul]
    apply hK_mul_V hdu_K
    rw [sub_eq_add_neg]
    exact hV_add (hv_mul_V hz) (hV_neg (hK_mul_V hv_sub_K hz))
  have hAts_mul_V : ∀ a ∈ Algebra.adjoin ℂ ({t, s} : Set D), ∀ (z : D), inV z → inV (a * z) := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro y hy z hz
      rcases Set.mem_insert_iff.mp hy with h | h
      · rw [h]; exact hK_mul_V (ratSet_x t) hz
      · rw [Set.mem_singleton_iff.mp h]; exact hs_mul_V hz
    · intro c z hz
      exact hK_mul_V (ratSet_algebraMap t c) hz
    · intro a₁ a₂ _ _ ih₁ ih₂ z hz
      rw [add_mul]; exact hV_add (ih₁ z hz) (ih₂ z hz)
    · intro a₁ a₂ _ _ ih₁ ih₂ z hz
      rw [mul_assoc]; exact ih₁ (a₂ * z) (ih₂ z hz)
  have h1_inV : inV 1 := hK_inV 1 (ratSet_one t)
  intro z
  obtain ⟨a, ha, b, hb, hbne, rfl⟩ := hfrac z
  apply hAts_mul_V a ha
  let _ : DivisionRing E := subalgebraDivisionRing E hEinv
  have hpow_V : ∀ j : ℕ, inV (b ^ j) := by
    intro j
    induction j with
    | zero => simpa using h1_inV
    | succ j ih => rw [pow_succ']; exact hAts_mul_V b hb (b ^ j) ih
  choose c hc hbpow using hpow_V
  let m := ws.card
  have hlt : ws.card < (Finset.range (m + 1)).card := by simp [m]
  let fmat : ℕ → D → E := fun j w => if hw : w ∈ ws then ⟨c j w, hc j w hw⟩ else 0
  obtain ⟨aE, ⟨j₁, hj₁, haj₁⟩, hsol⟩ :=
    exists_nonzero_right_solution ws (Finset.range (m + 1)) fmat hlt
  have hlin0 : ∑ j ∈ Finset.range (m + 1), b ^ j * (aE j).1 = 0 := by
    calc ∑ j ∈ Finset.range (m + 1), b ^ j * (aE j).1
        = ∑ j ∈ Finset.range (m + 1), (∑ w ∈ ws, w * c j w) * (aE j).1 := by
            apply Finset.sum_congr rfl; intro j _; rw [← hbpow j]
      _ = ∑ j ∈ Finset.range (m + 1), ∑ w ∈ ws, w * (c j w * (aE j).1) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun w _ => mul_assoc w _ _)
      _ = ∑ w ∈ ws, w * (∑ j ∈ Finset.range (m + 1), c j w * (aE j).1) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun w _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ w ∈ ws, w * 0 := by
            apply Finset.sum_congr rfl
            intro w hw
            have hsw := congrArg E.val (hsol w hw)
            rw [map_sum] at hsw
            simp only [map_mul, map_zero, Subalgebra.coe_val, fmat, hw, ↓reduceDIte] at hsw
            rw [hsw]
      _ = 0 := by simp
  have hex_nz : ∃ j : ℕ, j < m + 1 ∧ aE j ≠ 0 := ⟨j₁, Finset.mem_range.mp hj₁, haj₁⟩
  let j₀ := Nat.find hex_nz
  have hj₀_spec : j₀ < m + 1 ∧ aE j₀ ≠ 0 := Nat.find_spec hex_nz
  have hj₀_min : ∀ j < j₀, aE j = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex_nz hj ⟨by omega, hne⟩
  have hj₀_val_ne : (aE j₀).1 ≠ 0 := fun h0 => hj₀_spec.2 (Subtype.ext h0)
  let tail : D := ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j₀ < j),
    b ^ (j - j₀ - 1) * (aE j).1
  have hfactor : b ^ j₀ * ((aE j₀).1 + b * tail) = 0 := by
    rw [← hlin0]
    have hsplit : ∑ j ∈ Finset.range (m + 1), b ^ j * (aE j).1 =
        b ^ j₀ * (aE j₀).1 + ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j₀ < j),
          b ^ j * (aE j).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun j => j₀ < j)]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single j₀]
      · intro j hj hjne
        have hjle : j ≤ j₀ := by
          have := (Finset.mem_filter.mp hj).2; omega
        have hjlt : j < j₀ := by omega
        rw [hj₀_min j hjlt]; simp
      · intro hnot
        exfalso
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀_spec.1, by omega⟩
    rw [hsplit, mul_add]
    congr 1
    dsimp only [tail]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjgt : j₀ < j := (Finset.mem_filter.mp hj).2
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    omega
  have hcancel : (aE j₀).1 + b * tail = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero j₀ hbne)
  have hbinv_eq : b⁻¹ = -(tail * ((aE j₀).1)⁻¹) := by
    have h1 : b * (-(tail * ((aE j₀).1)⁻¹)) = 1 := by
      have hbt : b * tail = -(aE j₀).1 := eq_neg_of_add_eq_zero_right hcancel
      rw [mul_neg, ← mul_assoc, hbt, neg_mul, neg_neg, mul_inv_cancel₀ hj₀_val_ne]
    calc b⁻¹ = b⁻¹ * (b * (-(tail * ((aE j₀).1)⁻¹))) := by rw [h1, mul_one]
      _ = -(tail * ((aE j₀).1)⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hbne, one_mul]
  rw [hbinv_eq]
  refine hV_neg (hV_mul_E ?_ (hEinv _ (aE j₀).2))
  dsimp only [tail]
  apply hV_sum
  intro j _
  exact hV_mul_E ⟨c (j - j₀ - 1), hc (j - j₀ - 1), hbpow (j - j₀ - 1)⟩ (aE j).2

end RightElimination

end OMA.P_mo_458772_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_458772_R1_H3_R1.H2 := by
  intro D _ _ G _ ⟨t, s, hst, hfrac, hstab⟩
  classical
  let _ : Fintype G := Fintype.ofFinite G
  -- Step 1: Build the commutative field K = ℂ(t) ⊂ D and isomorphism φ : RatFunc ℂ ≃ₐ[ℂ] K.
  let Ksub := OMA.P_mo_458772_R1_H3_R1_H2.ratSubfieldField t
  let _ : Field Ksub := OMA.P_mo_458772_R1_H3_R1_H2.ratSubfieldAsField t
  let polyToK : Polynomial ℂ →+* Ksub :=
    { toFun := fun p => ⟨Polynomial.aeval t p, OMA.P_mo_458772_R1_H3_R1_H2.ratSet_aeval t p⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun p q => Subtype.ext (map_mul _ p q)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun p q => Subtype.ext (map_add _ p q) }
  have hpoly_nzd : nonZeroDivisors (Polynomial ℂ) ≤ (nonZeroDivisors Ksub).comap polyToK := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
    exact OMA.P_mo_458772_R1_H3_R1_H2.aeval_ne_zero_of_ne_zero hst p.natDegree p le_rfl hpne
      (congrArg Subtype.val h0)
  let φ_ring : RatFunc ℂ →+* Ksub := RatFunc.liftRingHom polyToK hpoly_nzd
  have hφ_alg : ∀ c : ℂ, φ_ring (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ Ksub c := by
    intro c
    change RatFunc.liftRingHom polyToK hpoly_nzd (RatFunc.C c) = algebraMap ℂ Ksub c
    rw [RatFunc.liftRingHom_C]
    exact Subtype.ext (Polynomial.aeval_C t c)
  let φ_hom : RatFunc ℂ →ₐ[ℂ] Ksub := { φ_ring with commutes' := hφ_alg }
  have hφ_surj : Function.Surjective φ_hom := by
    rintro ⟨z, hz⟩
    obtain ⟨p, q, hqne, rfl⟩ := hz
    refine ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q, ?_⟩
    apply Subtype.ext
    change (φ_ring (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) q)).1 = _
    rw [map_div₀]
    change (RatFunc.liftRingHom polyToK hpoly_nzd (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)).1 *
      ((RatFunc.liftRingHom polyToK hpoly_nzd (algebraMap (Polynomial ℂ) (RatFunc ℂ) q)).1)⁻¹ = _
    rw [RatFunc.liftRingHom_algebraMap, RatFunc.liftRingHom_algebraMap]
    rfl
  let φ : RatFunc ℂ ≃ₐ[ℂ] Ksub := AlgEquiv.ofBijective φ_hom ⟨φ_ring.injective, hφ_surj⟩
  -- Step 2: Restrict G to Ksub and transport to a MulSemiringAction on RatFunc ℂ.
  have hK_stab : ∀ (g : G) (z : D), z ∈ Ksub → (g : D ≃ₐ[ℂ] D) z ∈ Ksub := by
    intro g z hz
    obtain ⟨p, q, _, rfl⟩ := hz
    have hgt : (g : D ≃ₐ[ℂ] D) t ∈ Ksub := hstab g
    have h_aeval : ∀ r : Polynomial ℂ, (g : D ≃ₐ[ℂ] D) (Polynomial.aeval t r) ∈ Ksub := by
      intro r
      rw [← Polynomial.aeval_algHom_apply]
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (algebraMap_mem Ksub a) (pow_mem hgt n)
    rw [map_mul, map_inv₀]
    exact mul_mem (h_aeval p) (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_inv (h_aeval q))
  let restrictK : G → (Ksub ≃ₐ[ℂ] Ksub) := fun g =>
    { toFun := fun z => ⟨(g : D ≃ₐ[ℂ] D) z.1, hK_stab g z.1 z.2⟩
      invFun := fun z => ⟨(g⁻¹ : G).1 z.1, hK_stab g⁻¹ z.1 z.2⟩
      left_inv := fun z => Subtype.ext (by
        change (g : D ≃ₐ[ℂ] D).symm ((g : D ≃ₐ[ℂ] D) z.1) = z.1
        exact AlgEquiv.symm_apply_apply _ _)
      right_inv := fun z => Subtype.ext (by
        change (g : D ≃ₐ[ℂ] D) ((g : D ≃ₐ[ℂ] D).symm z.1) = z.1
        exact AlgEquiv.apply_symm_apply _ _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (AlgEquiv.commutes _ c) }
  let actRF : G →* (RatFunc ℂ ≃+* RatFunc ℂ) :=
    { toFun := fun g => (φ.trans ((restrictK g).trans φ.symm)).toRingEquiv
      map_one' := by
        ext r
        change φ.symm (restrictK 1 (φ r)) = r
        have h1 : restrictK 1 (φ r) = φ r := Subtype.ext rfl
        rw [h1, φ.symm_apply_apply]
      map_mul' := fun g₁ g₂ => by
        ext r
        change φ.symm (restrictK (g₁ * g₂) (φ r)) =
          φ.symm (restrictK g₁ (φ (φ.symm (restrictK g₂ (φ r)))))
        rw [φ.apply_symm_apply]
        congr 1 }
  let _ : MulSemiringAction G (RatFunc ℂ) := MulSemiringAction.compHom (RatFunc ℂ) actRF
  -- Step 3: Apply Lüroth's theorem to the fixed subfield F_sub = (RatFunc ℂ)^G.
  let F_sub : Subfield (RatFunc ℂ) := FixedPoints.subfield G (RatFunc ℂ)
  have hC_le_F : ∀ c : ℂ, algebraMap ℂ (RatFunc ℂ) c ∈ F_sub := by
    intro c g
    change φ.symm (restrictK g (φ (algebraMap ℂ (RatFunc ℂ) c))) = algebraMap ℂ (RatFunc ℂ) c
    rw [φ.commutes, (restrictK g).commutes, φ.symm.commutes]
  let F_int : IntermediateField ℂ (RatFunc ℂ) :=
    { F_sub with algebraMap_mem' := hC_le_F }
  have hF_ne_bot : F_int ≠ ⊥ := by
    intro hbot
    have hfd : FiniteDimensional F_sub (RatFunc ℂ) := inferInstance
    have hfin_X : IsIntegral F_sub (RatFunc.X : RatFunc ℂ) := Algebra.IsIntegral.isIntegral _
    obtain ⟨P, hPmonic, hPeval⟩ := hfin_X
    have hP_to_C : ∃ Q : Polynomial ℂ, Q.Monic ∧ Polynomial.aeval (RatFunc.X : RatFunc ℂ) Q = 0 := by
      have hcoeff_mem : ∀ k : ℕ, ∃ c : ℂ, (P.coeff k : RatFunc ℂ) = algebraMap ℂ (RatFunc ℂ) c := by
        intro k
        have hk : (P.coeff k : RatFunc ℂ) ∈ F_int := (P.coeff k).2
        rw [hbot] at hk
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hk
        exact ⟨c, hc.symm⟩
      choose c hc using hcoeff_mem
      let Q : Polynomial ℂ := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (c k)
      have hP_eq : P.map F_sub.subtype = Q.map (algebraMap ℂ (RatFunc ℂ)) := by
        ext k
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        by_cases hk : k ≤ P.natDegree
        · simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
            Finset.sum_ite_eq', Finset.mem_range, show k < P.natDegree + 1 by omega, ↓reduceIte]
          exact hc k
        · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [h0, map_zero, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
            Finset.sum_ite_eq', Finset.mem_range, show ¬ k < P.natDegree + 1 by omega, ↓reduceIte]
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        have hP0 : P.map F_sub.subtype = (0 : Polynomial F_sub).map F_sub.subtype := by
          rw [hP_eq, hQ0, Polynomial.map_zero, Polynomial.map_zero]
        exact hPmonic.ne_zero (Polynomial.map_injective F_sub.subtype F_sub.subtype_injective hP0)
      have hQ_eval : Polynomial.aeval (RatFunc.X : RatFunc ℂ) Q = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hP_eq,
          ← Polynomial.eval₂_eq_eval_map]
        exact hPeval
      exact ⟨Q, by
        rw [Polynomial.Monic]
        have hlead : (Q.map (algebraMap ℂ (RatFunc ℂ))).leadingCoeff = 1 := by
          rw [← hP_eq, Polynomial.leadingCoeff_map_of_injective F_sub.subtype_injective,
            hPmonic.leadingCoeff, map_one]
        rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℂ (RatFunc ℂ)).injective] at hlead
        exact (algebraMap ℂ (RatFunc ℂ)).injective (by simpa using hlead), hQ_eval⟩
    obtain ⟨Q, hQmonic, hQeval⟩ := hP_to_C
    rw [RatFunc.aeval_X_left_eq_algebraMap] at hQeval
    exact hQmonic.ne_zero (RatFunc.algebraMap_injective ℂ (by simpa using hQeval))
  let u_rf : RatFunc ℂ := RatFunc.Luroth.generator F_int
  have hu_mem : u_rf ∈ F_int := RatFunc.Luroth.generator_mem
  have hu_trans : Transcendental ℂ u_rf := RatFunc.Luroth.transcendental_generator hF_ne_bot
  have hu_eq : F_int = IntermediateField.adjoin ℂ {u_rf} :=
    RatFunc.Luroth.eq_adjoin_generator
  have hu_ne_C : ¬ ∃ c : ℂ, u_rf = RatFunc.C c := RatFunc.Luroth.generator_ne_C hF_ne_bot
  -- Step 4: Transport u and a finite F_sub-basis of RatFunc ℂ into Ksub ⊂ D.
  let u : D := (φ u_rf).1
  have hu_K : u ∈ Ksub := (φ u_rf).2
  have hu_fix : ∀ g : G, (g : D ≃ₐ[ℂ] D) u = u := by
    intro g
    have h1 : actRF g u_rf = u_rf := hu_mem g
    have h2 : φ (actRF g u_rf) = φ u_rf := congrArg φ h1
    have h3 : restrictK g (φ u_rf) = φ u_rf := by
      simpa [actRF] using h2
    exact congrArg Subtype.val h3
  have hu_not_C : ¬ ∃ c : ℂ, u = algebraMap ℂ D c := by
    rintro ⟨c, hc⟩
    apply hu_ne_C
    refine ⟨c, ?_⟩
    apply φ.injective
    apply Subtype.ext
    change u = (φ (algebraMap ℂ (RatFunc ℂ) c)).1
    rw [φ.commutes c]
    exact hc
  -- Every element of F_sub maps into ratSet u!
  have hF_in_ratU : ∀ y : F_sub, (φ y.1).1 ∈ OMA.P_mo_458772_R1_H3_R1_H2.ratSet u := by
    intro y
    have hy_adj : y.1 ∈ IntermediateField.adjoin ℂ {u_rf} := hu_eq ▸ y.2
    let e_u : RatFunc ℂ ≃ₐ[ℂ] IntermediateField.adjoin ℂ {u_rf} :=
      RatFunc.algEquivOfTranscendental u_rf hu_trans
    let r : RatFunc ℂ := e_u.symm ⟨y.1, hy_adj⟩
    have hy_eq : y.1 = Polynomial.aeval u_rf r.num / Polynomial.aeval u_rf r.denom := by
      have h1 : (e_u r).1 = y.1 := congrArg Subtype.val (e_u.apply_symm_apply ⟨y.1, hy_adj⟩)
      rw [← h1]
      exact RatFunc.algEquivOfTranscendental_apply u_rf hu_trans r
    have hden_ne : Polynomial.aeval u_rf r.denom ≠ 0 := by
      intro h0
      have hrden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
      exact hu_trans ⟨r.denom, hrden, h0⟩
    have hnum_eq : (φ (Polynomial.aeval u_rf r.num)).1 = Polynomial.aeval u r.num :=
      (Polynomial.aeval_algHom_apply (Ksub.val.comp φ.toAlgHom) u_rf r.num).symm
    have hden_eq : (φ (Polynomial.aeval u_rf r.denom)).1 = Polynomial.aeval u r.denom :=
      (Polynomial.aeval_algHom_apply (Ksub.val.comp φ.toAlgHom) u_rf r.denom).symm
    have hden_u_ne : Polynomial.aeval u r.denom ≠ 0 := by
      intro h0
      rw [← hden_eq] at h0
      exact hden_ne (φ.injective (Subtype.ext (by simpa using h0)))
    refine ⟨r.num, r.denom, hden_u_ne, ?_⟩
    have hphi : (φ y.1).1 = (φ (Polynomial.aeval u_rf r.num)).1 *
        ((φ (Polynomial.aeval u_rf r.denom)).1)⁻¹ := by
      conv_lhs => rw [hy_eq]
      rw [map_div₀]
      rfl
    rw [hphi, hnum_eq, hden_eq]
  -- Extract a finite spanning set ws ⊆ Ksub of size ≤ |G| over ratSet u.
  let bRF := Module.finBasis F_sub (RatFunc ℂ)
  let ws : Finset D := Finset.univ.image (fun i => (φ (bRF i)).1)
  have hws_card : ws.card ≤ Nat.card G := by
    calc ws.card ≤ (Finset.univ : Finset (Fin (Module.finrank F_sub (RatFunc ℂ)))).card :=
          Finset.card_image_le
      _ = Module.finrank F_sub (RatFunc ℂ) := by simp
      _ ≤ Fintype.card G := FixedPoints.finrank_le_card G (RatFunc ℂ)
      _ = Nat.card G := (Nat.card_eq_fintype_card).symm
  have hws_K : ∀ w ∈ ws, w ∈ Ksub := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact (φ (bRF i)).2
  have hws_span : ∀ k ∈ Ksub, ∃ c : D → D,
      (∀ w ∈ ws, c w ∈ OMA.P_mo_458772_R1_H3_R1_H2.ratSet u) ∧ k = ∑ w ∈ ws, w * c w := by
    intro k hk
    let r : RatFunc ℂ := φ.symm ⟨k, hk⟩
    have hr_sum : r = ∑ i, bRF i * ((bRF.repr r i : F_sub) : RatFunc ℂ) := by
      conv_lhs => rw [← bRF.sum_repr r]
      apply Finset.sum_congr rfl
      intro i _
      change (bRF.repr r i : RatFunc ℂ) * bRF i = bRF i * (bRF.repr r i : RatFunc ℂ)
      exact mul_comm _ _
    have hk_sum : k = ∑ i, (φ (bRF i)).1 * (φ ((bRF.repr r i : F_sub) : RatFunc ℂ)).1 := by
      have h1 : (φ r).1 = k := congrArg Subtype.val (φ.apply_symm_apply ⟨k, hk⟩)
      conv_lhs => rw [← h1, hr_sum, map_sum]
      change Ksub.val (∑ i, φ (bRF i * ((bRF.repr r i : F_sub) : RatFunc ℂ))) = _
      rw [map_sum]
      simp only [map_mul, Subalgebra.coe_val]
    let fidx : Fin (Module.finrank F_sub (RatFunc ℂ)) → D := fun i => (φ (bRF i)).1
    refine ⟨fun w => ∑ i ∈ Finset.univ.filter (fun i => fidx i = w),
        (φ ((bRF.repr r i : F_sub) : RatFunc ℂ)).1, ?_, ?_⟩
    · intro w _
      have hsum_mem : ∀ (t : Finset (Fin (Module.finrank F_sub (RatFunc ℂ)))),
          (∑ i ∈ t, (φ ((bRF.repr r i : F_sub) : RatFunc ℂ)).1) ∈
            OMA.P_mo_458772_R1_H3_R1_H2.ratSet u := by
        intro t
        induction t using Finset.induction with
        | empty => simp [OMA.P_mo_458772_R1_H3_R1_H2.ratSet_zero u]
        | insert a t' ha ih =>
          rw [Finset.sum_insert ha]
          exact OMA.P_mo_458772_R1_H3_R1_H2.ratSet_add (hF_in_ratU (bRF.repr r a)) ih
      exact hsum_mem _
    · rw [hk_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fidx) (t := ws)
        (fun i hi => Finset.mem_image_of_mem fidx hi)]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show (φ (bRF i)).1 = w from (Finset.mem_filter.mp hi).2]
  -- Step 5: Construct v₀ = du⁻¹ * s and average over G to obtain v ∈ D^G with [v, u] = 1 and v - v₀ ∈ Ksub.
  let du : D := s * u - u * s
  have hdu_K : du ∈ Ksub := OMA.P_mo_458772_R1_H3_R1_H2.ratSet_deriv hst hu_K
  have hdu_ne : du ≠ 0 := by
    intro hdu0
    have hsu : s * u = u * s := sub_eq_zero.mp hdu0
    exact hu_not_C (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_eq_C_of_comm_d hst hu_K hsu)
  let v₀ : D := du⁻¹ * s
  have hv₀_comm : v₀ * u - u * v₀ = 1 := by
    have hcomm_u : u * du⁻¹ = du⁻¹ * u :=
      OMA.P_mo_458772_R1_H3_R1_H2.ratSet_comm hu_K (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_inv hdu_K)
    calc v₀ * u - u * v₀ = du⁻¹ * (s * u - u * s) := by
          dsimp only [v₀]
          rw [mul_sub, mul_assoc, ← mul_assoc u, hcomm_u, mul_assoc]
      _ = du⁻¹ * du := rfl
      _ = 1 := inv_mul_cancel₀ hdu_ne
  -- Show g v₀ - v₀ ∈ Ksub for every g : G!
  have hgv₀_sub : ∀ g : G, (g : D ≃ₐ[ℂ] D) v₀ - v₀ ∈ Ksub := by
    intro g
    let gt : D := (g : D ≃ₐ[ℂ] D) t
    have hgt_K : gt ∈ Ksub := hstab g
    have hgt_not_C : ¬ ∃ c : ℂ, gt = algebraMap ℂ D c := by
      rintro ⟨c, hc⟩
      have htC : t = algebraMap ℂ D c := by
        apply (g : D ≃ₐ[ℂ] D).injective
        rw [AlgEquiv.commutes]
        exact hc
      have hcomm0 : s * t - t * s = 0 := by rw [htC, Algebra.commutes, sub_self]
      rw [hst] at hcomm0
      exact one_ne_zero hcomm0
    let dgt : D := s * gt - gt * s
    have hdgt_K : dgt ∈ Ksub := OMA.P_mo_458772_R1_H3_R1_H2.ratSet_deriv hst hgt_K
    have hdgt_ne : dgt ≠ 0 := by
      intro h0
      exact hgt_not_C (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_eq_C_of_comm_d hst hgt_K (sub_eq_zero.mp h0))
    let sg : D := dgt⁻¹ * s
    have hsg_comm : sg * gt - gt * sg = 1 := by
      have hcomm_gt : gt * dgt⁻¹ = dgt⁻¹ * gt :=
        OMA.P_mo_458772_R1_H3_R1_H2.ratSet_comm hgt_K (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_inv hdgt_K)
      calc sg * gt - gt * sg = dgt⁻¹ * (s * gt - gt * s) := by
            dsimp only [sg]
            rw [mul_sub, mul_assoc, ← mul_assoc gt, hcomm_gt, mul_assoc]
        _ = dgt⁻¹ * dgt := rfl
        _ = 1 := inv_mul_cancel₀ hdgt_ne
    have hgs_comm : (g : D ≃ₐ[ℂ] D) s * gt - gt * (g : D ≃ₐ[ℂ] D) s = 1 := by
      dsimp only [gt]
      rw [← map_mul, ← map_mul, ← map_sub, hst, map_one]
    let rg : D := (g : D ≃ₐ[ℂ] D) s - sg
    have hrg_comm_gt : rg * gt = gt * rg := by
      apply sub_eq_zero.mp
      calc rg * gt - gt * rg = ((g : D ≃ₐ[ℂ] D) s * gt - gt * (g : D ≃ₐ[ℂ] D) s) -
              (sg * gt - gt * sg) := by
            dsimp only [rg]; simp only [sub_mul, mul_sub]; abel
        _ = 1 - 1 := by rw [hgs_comm, hsg_comm]
        _ = 0 := sub_self 1
    have hrg_K : rg ∈ Ksub := by
      have hginv_comm : (g : D ≃ₐ[ℂ] D).symm rg * t = t * (g : D ≃ₐ[ℂ] D).symm rg := by
        have h1 := congrArg (g : D ≃ₐ[ℂ] D).symm hrg_comm_gt
        simpa [gt, map_mul] using h1
      have hginv_K : (g : D ≃ₐ[ℂ] D).symm rg ∈ Ksub :=
        OMA.P_mo_458772_R1_H3_R1_H2.centralizer_x_eq_ratSet_local hst hfrac hginv_comm
      have hback : (g : D ≃ₐ[ℂ] D) ((g : D ≃ₐ[ℂ] D).symm rg) ∈ Ksub := hK_stab g _ hginv_K
      simpa using hback
    have hgs_eq : (g : D ≃ₐ[ℂ] D) s = dgt⁻¹ * s + rg := by dsimp only [rg, sg]; abel
    have hgdu : (g : D ≃ₐ[ℂ] D) du = dgt⁻¹ * du := by
      have hcomm_u1 : u * dgt⁻¹ = dgt⁻¹ * u :=
        OMA.P_mo_458772_R1_H3_R1_H2.ratSet_comm hu_K (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_inv hdgt_K)
      have hcomm_u2 : rg * u = u * rg := OMA.P_mo_458772_R1_H3_R1_H2.ratSet_comm hrg_K hu_K
      calc (g : D ≃ₐ[ℂ] D) du = (g : D ≃ₐ[ℂ] D) s * u - u * (g : D ≃ₐ[ℂ] D) s := by
            dsimp only [du]; rw [map_sub, map_mul, map_mul, hu_fix g]
        _ = (dgt⁻¹ * s + rg) * u - u * (dgt⁻¹ * s + rg) := by rw [hgs_eq]
        _ = dgt⁻¹ * (s * u - u * s) + (rg * u - u * rg) := by
            simp only [add_mul, mul_add, mul_sub, mul_assoc]
            rw [← mul_assoc u dgt⁻¹, hcomm_u1, mul_assoc]
            abel
        _ = dgt⁻¹ * du := by rw [hcomm_u2, sub_self, add_zero]
    have hgv₀_eq : (g : D ≃ₐ[ℂ] D) v₀ = v₀ + du⁻¹ * dgt * rg := by
      dsimp only [v₀]
      rw [map_mul, map_inv₀, hgdu, hgs_eq, mul_inv_rev, inv_inv, mul_add, ← mul_assoc,
        mul_assoc du⁻¹ dgt dgt⁻¹, mul_inv_cancel₀ hdgt_ne, mul_one]
    rw [hgv₀_eq, add_sub_cancel_left]
    exact mul_mem (mul_mem (OMA.P_mo_458772_R1_H3_R1_H2.ratSet_inv hdu_K) hdgt_K) hrg_K
  let cG : ℂ := ((Fintype.card G : ℕ) : ℂ)⁻¹
  have hcG_mul : (Fintype.card G : ℂ) * cG = 1 := by
    have hpos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_inv_cancel₀ hpos
  let v : D := cG • ∑ g : G, (g : D ≃ₐ[ℂ] D) v₀
  have hv_fix : ∀ h : G, (h : D ≃ₐ[ℂ] D) v = v := by
    intro h
    dsimp only [v]
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    rfl
  have hv_comm : v * u - u * v = 1 := by
    have hsum : (∑ g : G, (g : D ≃ₐ[ℂ] D) v₀) * u - u * (∑ g : G, (g : D ≃ₐ[ℂ] D) v₀) =
        ((Fintype.card G : ℕ) : D) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ g : G, (g : D ≃ₐ[ℂ] D) v₀ * u - u * (g : D ≃ₐ[ℂ] D) v₀ = 1 := by
        intro g
        conv_lhs => rw [← hu_fix g]
        rw [← map_mul, ← map_mul, ← map_sub, hv₀_comm, map_one]
      simp [hterm]
    dsimp only [v]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hsum, Algebra.smul_def]
    have hcast : ((Fintype.card G : ℕ) : D) = algebraMap ℂ D ((Fintype.card G : ℕ) : ℂ) := by simp
    rw [hcast, ← map_mul, mul_comm cG, hcG_mul, map_one]
  have hv_sub_K : v - v₀ ∈ Ksub := by
    have h1 : v - v₀ = cG • ∑ g : G, ((g : D ≃ₐ[ℂ] D) v₀ - v₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_sub]
      dsimp only [v]
      congr 1
      rw [Algebra.smul_def, ← mul_assoc]
      have hcast : ((Fintype.card G : ℕ) : D) = algebraMap ℂ D ((Fintype.card G : ℕ) : ℂ) := by simp
      rw [hcast, ← map_mul, mul_comm cG, hcG_mul, map_one, one_mul]
    rw [h1]
    exact Subalgebra.smul_mem Ksub (Subalgebra.sum_mem Ksub (fun g _ => hgv₀_sub g)) cG
  -- Step 6: Build E = Frac_right(ℂ[u, v]) ⊆ D^G and prove D = ∑ w ∈ ws, w * E.
  let E : Subalgebra ℂ D := OMA.P_mo_458772_R1_H3_R1_H2.weylFracSubalgebra hv_comm
  have hEinv : ∀ z ∈ E, z⁻¹ ∈ E :=
    fun _ hz => OMA.P_mo_458772_R1_H3_R1_H2.weylFracSubalgebra_inv hv_comm hz
  have hAuv_fix : ∀ z ∈ Algebra.adjoin ℂ ({u, v} : Set D), ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z := by
    intro z hz g
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with h | h
      · rw [h]; exact hu_fix g
      · rw [Set.mem_singleton_iff.mp h]; exact hv_fix g
    · intro c; exact AlgEquiv.commutes _ c
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, ha, hb]
  have hEfix : ∀ z ∈ E, ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z := by
    rintro z ⟨a, ha, b, hb, _, rfl⟩ g
    rw [map_mul, map_inv₀, hAuv_fix a ha g, hAuv_fix b hb g]
  have hu_E : u ∈ E := ⟨u, Algebra.subset_adjoin (by simp), 1, one_mem _, one_ne_zero, by simp⟩
  have hv_E : v ∈ E := ⟨v, Algebra.subset_adjoin (by simp), 1, one_mem _, one_ne_zero, by simp⟩
  have hratU_E : ∀ z ∈ OMA.P_mo_458772_R1_H3_R1_H2.ratSet u, z ∈ E := by
    rintro z ⟨p, q, hqne, rfl⟩
    have haeval_mem : ∀ r : Polynomial ℂ, Polynomial.aeval u r ∈ Algebra.adjoin ℂ ({u, v} : Set D) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (algebraMap_mem _ a) (pow_mem (Algebra.subset_adjoin (by simp)) n)
    exact ⟨Polynomial.aeval u p, haeval_mem p, Polynomial.aeval u q, haeval_mem q, hqne, rfl⟩
  -- Prove V = D using the standalone helper lemma!
  have hV_all : ∀ z : D, ∃ c : D → D, (∀ w ∈ ws, c w ∈ E) ∧ z = ∑ w ∈ ws, w * c w :=
    OMA.P_mo_458772_R1_H3_R1_H2.weyl_right_span_all hst hfrac hdu_K hdu_ne hv_sub_K hEinv hv_E
      hratU_E hws_K hws_span
  exact ⟨E, hEinv, hEfix, ⟨u, v, hu_E, hv_E, hv_comm, fun z hz => hz⟩, ⟨ws, hws_card, hV_all⟩⟩
