import OMAReductions.R_mo_458772_R1
import Mathlib

/-!
Sub-reduction of `mo-458772.R1.H3` (existence of an invariant Weyl division subalgebra
of right index at most `|G|`) via normal-subgroup composition-series descent.

We reduce `OMA.R_mo_458772_R1.H3` to two hypotheses:
- `H1`: every finite simple subgroup `G` of `D ≃ₐ[ℂ] D` stabilizes a Weyl rational subfield `ℂ(t)`.
- `H2`: any finite subgroup `G` of `D ≃ₐ[ℂ] D` stabilizing a Weyl rational subfield `ℂ(t)`
  fixes a Weyl division subalgebra `E ⊆ D^G` of right index at most `|G|`.

Inside `main`, we prove unconditionally that in any first Weyl division algebra `D` over `ℂ`,
the centralizer of `x` is `ℂ(x)`, the center of `D` is `ℂ`, and every finite-order inner
`ℂ`-automorphism of `D` is trivial. Combining this with Dedekind-Jacobson linear independence
and strong induction on `|G|` along proper nontrivial normal subgroups `N ◁ G` closes `main`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_458772_R1_H3_R1
open OMA.S_mo_458772

/-- Every finite simple group of `ℂ`-automorphisms of a first Weyl division algebra stabilizes
a Weyl rational subfield `ℂ(t)`. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G], IsSimpleGroup G →
    ∃ t s : D, s * t - t * s = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({t, s} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({t, s} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      ∀ g : G, ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
        (g : D ≃ₐ[ℂ] D) t = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹

/-- Every finite group of `ℂ`-automorphisms of a division `ℂ`-algebra stabilizing a Weyl
rational subfield `ℂ(t)` fixes a Weyl division subalgebra `E ⊆ D^G` over which `D` is
right-spanned by at most `|G|` elements. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D],
  ∀ (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G],
    (∃ t s : D, s * t - t * s = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({t, s} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({t, s} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      ∀ g : G, ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
        (g : D ≃ₐ[ℂ] D) t = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹) →
    ∃ (E : Subalgebra ℂ D),
      (∀ z ∈ E, z⁻¹ ∈ E) ∧
      (∀ z ∈ E, ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z) ∧
      (∃ u v : D, u ∈ E ∧ v ∈ E ∧ v * u - u * v = 1 ∧
        ∀ z ∈ E, ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
          ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      (∃ s : Finset D, s.card ≤ Nat.card G ∧
        ∀ z : D, ∃ c : D → D, (∀ x ∈ s, c x ∈ E) ∧ z = ∑ x ∈ s, x * c x)

section WeylCenterHelpers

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
      intro hc
      apply hp
      rw [hpC, hc, map_zero]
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
    · have hdeg0 : p.natDegree ≤ k := by omega
      exact ih p hdeg0 hp h0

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
  · have h1 : Polynomial.aeval x q * Polynomial.aeval x p =
        Polynomial.aeval x p * Polynomial.aeval x q := aeval_comm x q p
    calc Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹
        = (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x q * Polynomial.aeval x p) *
            (Polynomial.aeval x q)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = (Polynomial.aeval x q)⁻¹ * (Polynomial.aeval x p * Polynomial.aeval x q) *
            (Polynomial.aeval x q)⁻¹ := by rw [h1]
      _ = (Polynomial.aeval x q)⁻¹ * Polynomial.aeval x p := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma ratSet_comm_x {D : Type*} [DivisionRing D] [Algebra ℂ D] {x z : D}
    (hz : z ∈ ratSet x) : z * x = x * z := by
  obtain ⟨p, q, _, rfl⟩ := hz
  calc Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ * x
      = Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹ *
          Polynomial.aeval x (Polynomial.X : Polynomial ℂ) := by simp
    _ = Polynomial.aeval x p * (Polynomial.aeval x (Polynomial.X : Polynomial ℂ) *
          (Polynomial.aeval x q)⁻¹) := by
          rw [mul_assoc, ← aeval_comm_inv x Polynomial.X q]
    _ = Polynomial.aeval x (Polynomial.X : Polynomial ℂ) *
          (Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹) := by
          rw [← mul_assoc, aeval_comm x p Polynomial.X, mul_assoc]
    _ = x * (Polynomial.aeval x p * (Polynomial.aeval x q)⁻¹) := by simp

private lemma ratSet_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) (p : Polynomial ℂ) :
    Polynomial.aeval x p ∈ ratSet x :=
  ⟨p, 1, by simp, by simp⟩

private lemma ratSet_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    (0 : D) ∈ ratSet x := by
  simpa using ratSet_aeval x 0

private lemma ratSet_one {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    (1 : D) ∈ ratSet x := by
  simpa using ratSet_aeval x 1

private lemma ratSet_algebraMap {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) (c : ℂ) :
    algebraMap ℂ D c ∈ ratSet x := by
  simpa using ratSet_aeval x (Polynomial.C c)

private lemma ratSet_x {D : Type*} [DivisionRing D] [Algebra ℂ D] (x : D) :
    x ∈ ratSet x := by
  simpa using ratSet_aeval x Polynomial.X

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
    have hp : Polynomial.aeval x p ≠ 0 := by
      intro hp0; exact ha0 (by simp [hp0])
    refine ⟨q, p, hp, ?_⟩
    rw [mul_inv_rev, inv_inv]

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
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [hsplit, comm_d_aeval hdx p, hQinv]
  have hmem1 : Polynomial.aeval x p.derivative * (Polynomial.aeval x q)⁻¹ ∈ ratSet x :=
    ratSet_mul (ratSet_aeval x p.derivative) (ratSet_inv (ratSet_aeval x q))
  have hmem2 : Polynomial.aeval x p * (-(Polynomial.aeval x q)⁻¹ *
      Polynomial.aeval x q.derivative * (Polynomial.aeval x q)⁻¹) ∈ ratSet x := by
    refine ratSet_mul (ratSet_aeval x p) (ratSet_mul (ratSet_mul ?_ ?_) ?_)
    · exact ratSet_neg (ratSet_inv (ratSet_aeval x q))
    · exact ratSet_aeval x q.derivative
    · exact ratSet_inv (ratSet_aeval x q)
  exact ratSet_add hmem1 hmem2

private def inKd {D : Type*} [DivisionRing D] [Algebra ℂ D] (x d : D) (z : D) : Prop :=
  ∃ (n : ℕ) (f : ℕ → D), (∀ k < n, f k ∈ ratSet x) ∧ z = ∑ k ∈ Finset.range n, f k * d ^ k

private lemma inKd_of_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d z : D}
    (hz : z ∈ ratSet x) : inKd x d z :=
  ⟨1, fun _ => z, fun _ _ => hz, by simp⟩

private lemma inKd_d {D : Type*} [DivisionRing D] [Algebra ℂ D] (x d : D) : inKd x d d :=
  ⟨2, fun k => if k = 1 then 1 else 0, fun k _ => by
    dsimp only
    split_ifs
    · exact ratSet_one x
    · exact ratSet_zero x, by simp⟩

private lemma inKd_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d a b : D}
    (ha : inKd x d a) (hb : inKd x d b) : inKd x d (a + b) := by
  obtain ⟨n₁, f₁, hf₁, rfl⟩ := ha
  obtain ⟨n₂, f₂, hf₂, rfl⟩ := hb
  let n := max n₁ n₂
  let g₁ : ℕ → D := fun k => if k < n₁ then f₁ k else 0
  let g₂ : ℕ → D := fun k => if k < n₂ then f₂ k else 0
  have h1 : ∑ k ∈ Finset.range n₁, f₁ k * d ^ k = ∑ k ∈ Finset.range n, g₁ k * d ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left n₁ n₂))]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [g₁, Finset.mem_range.mp hk]
    · intro k _ hk
      simp [g₁, Finset.mem_range.not.mp hk]
  have h2 : ∑ k ∈ Finset.range n₂, f₂ k * d ^ k = ∑ k ∈ Finset.range n, g₂ k * d ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right n₁ n₂))]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [g₂, Finset.mem_range.mp hk]
    · intro k _ hk
      simp [g₂, Finset.mem_range.not.mp hk]
  refine ⟨n, fun k => g₁ k + g₂ k, fun k _ => ?_, ?_⟩
  · apply ratSet_add
    · dsimp only [g₁]; split_ifs with h; exact hf₁ k h; exact ratSet_zero x
    · dsimp only [g₂]; split_ifs with h; exact hf₂ k h; exact ratSet_zero x
  · rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_mul]

private lemma inKd_rat_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d c z : D}
    (hc : c ∈ ratSet x) (hz : inKd x d z) : inKd x d (c * z) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  refine ⟨n, fun k => c * f k, fun k hk => ratSet_mul hc (hf k hk), ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]

private lemma inKd_mul_d {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d z : D}
    (hz : inKd x d z) : inKd x d (z * d) := by
  obtain ⟨n, f, hf, rfl⟩ := hz
  refine ⟨n + 1, fun k => if k = 0 then 0 else f (k - 1), fun k hk => ?_, ?_⟩
  · dsimp only
    split_ifs with h0
    · exact ratSet_zero x
    · exact hf (k - 1) (by omega)
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_assoc, ← pow_succ]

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
      | succ m ihm =>
        rw [pow_succ, ← mul_assoc]
        exact inKd_mul_d ihm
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
    | succ n ihn =>
      rw [pow_succ', mul_assoc]
      exact inKd_d_mul hdx ihn

private lemma adjoin_subset_inKd {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1) {z : D} (hz : z ∈ Algebra.adjoin ℂ ({x, d} : Set D)) :
    inKd x d z := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · rw [h]; exact inKd_of_ratSet (ratSet_x x)
    · rw [Set.mem_singleton_iff.mp h]; exact inKd_d x d
  · intro c
    exact inKd_of_ratSet (ratSet_algebraMap x c)
  · intro a b _ _ ha hb
    exact inKd_add ha hb
  · intro a b _ _ ha hb
    exact inKd_mul hdx ha hb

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

/-- The centralizer of `x` in a first Weyl division algebra `D` is the rational subfield `ℂ(x)`. -/
lemma centralizer_x_eq_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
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
      refine Nat.find_min hex hlt ⟨a, b, f, ha, fun k hk => hf' k (by omega), ?_,
        hbne, hzab⟩
      rw [hb_eq', hnm, Finset.sum_range_succ, hfm0, zero_mul, add_zero]
    let b' : D := b * x - x * b
    let a' : D := a * x - x * a
    have hb'_eq : b' = ∑ j ∈ Finset.range (m + 1), (f (j + 1) * ((j + 1 : ℕ) : D)) * d ^ j := by
      dsimp only [b']
      rw [hb_eq', hnm]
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
      dsimp only [a']
      rw [sub_eq_add_neg]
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
    rw [hb_eq', hn0]
    simpa using hf' 0 (by omega)
  have hz_Kd : inKd x d z := by
    rw [hzab]
    exact inKd_mul hdx ha (inKd_of_ratSet (ratSet_inv hb_rat))
  obtain ⟨m, g, hg, hzg⟩ := hz_Kd
  cases m with
  | zero =>
    rw [hzg]; simp [ratSet_zero x]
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
      apply Finset.sum_eq_zero
      intro j hj
      rw [htail j (Finset.mem_range.mp hj), zero_mul]
    rw [hsum0, zero_add, pow_zero, mul_one]
    exact hg 0 (Nat.zero_lt_succ m)

private lemma center_eq_C {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    {z : D} (hz : ∀ w : D, z * w = w * z) : ∃ c : ℂ, z = algebraMap ℂ D c := by
  classical
  have hzrat : z ∈ ratSet x := centralizer_x_eq_ratSet hdx hfrac (hz x)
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
              rw [hz d, hzQ]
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
  have hqc : q.coeff 0 ≠ 0 := by
    intro hc; apply hqne; rw [hqC, hc, map_zero, map_zero]
  let r : Polynomial ℂ := Polynomial.C (q.coeff 0)⁻¹ * p
  have hzr : z = Polynomial.aeval x r := by
    rw [hzp, hqC, Polynomial.aeval_C]
    simp only [r, map_mul, Polynomial.aeval_C]
    rw [← map_inv₀, Algebra.commutes]
  have hrd : r.derivative = 0 := by
    by_contra hrd_ne
    have hne := aeval_ne_zero_of_ne_zero hdx r.derivative.natDegree r.derivative le_rfl hrd_ne
    have h0 : Polynomial.aeval x r.derivative = 0 := by
      rw [← comm_d_aeval hdx r, ← hzr, ← hz d, sub_self]
    exact hne h0
  have hr0 : r.natDegree = 0 := by
    by_contra hr_pos
    exact derivative_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hr_pos) hrd
  have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr0
  refine ⟨r.coeff 0, ?_⟩
  conv_lhs => rw [hzr, hrC]
  simp

private lemma exists_eq_algebraMap_of_aeval_eq_zero {D : Type*} [DivisionRing D] [Algebra ℂ D]
    {c : D} :
    ∀ (k : ℕ) (p : Polynomial ℂ), p.natDegree ≤ k → p ≠ 0 → Polynomial.aeval c p = 0 →
      ∃ r : ℂ, c = algebraMap ℂ D r := by
  intro k
  induction k with
  | zero =>
    intro p hdeg hp h0
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc; apply hp; rw [hpC, hc, map_zero]
    rw [hpC, Polynomial.aeval_C] at h0
    exact absurd ((algebraMap ℂ D).injective (by simpa using h0)) hc0
  | succ k ih =>
    intro p hdeg hp h0
    by_cases hdeg0 : p.natDegree = 0
    · exact ih p (by omega) hp h0
    · have hdeg_ne : p.degree ≠ 0 := by
        intro hd
        exact hdeg0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_ne
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hqne : q ≠ 0 := by
        intro hq0; apply hp; rw [hq, hq0, mul_zero]
      have hqdeg : q.natDegree ≤ k := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hqne
        rw [← hq, Polynomial.natDegree_X_sub_C] at hmul
        omega
      rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      rcases mul_eq_zero.mp h0 with hcr | hq0
      · exact ⟨r, sub_eq_zero.mp hcr⟩
      · exact ih q hqdeg hqne hq0

private lemma finite_order_inner_eq_one {D : Type*} [DivisionRing D] [Algebra ℂ D] {x d : D}
    (hdx : d * x - x * d = 1)
    (hfrac : ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹)
    (g : D ≃ₐ[ℂ] D) (n : ℕ) (hn : 0 < n) (hpow : g ^ n = 1)
    (hinner : ∃ c : D, c ≠ 0 ∧ ∀ z : D, g z = c * z * c⁻¹) : g = 1 := by
  obtain ⟨c, hc, hconj⟩ := hinner
  have hpow_conj : ∀ (k : ℕ) (z : D), (g ^ k) z = c ^ k * z * (c ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', AlgEquiv.mul_apply, hconj, ih, pow_succ', mul_inv_rev]
      simp only [mul_assoc]
  have hcent : ∀ z : D, c ^ n * z = z * c ^ n := by
    intro z
    have h1 : z = c ^ n * z * (c ^ n)⁻¹ := by
      have := hpow_conj n z
      rw [hpow, AlgEquiv.one_apply] at this
      exact this
    have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
    calc c ^ n * z = c ^ n * z * (c ^ n)⁻¹ * c ^ n := by
          rw [mul_assoc, inv_mul_cancel₀ hcn, mul_one]
      _ = z * c ^ n := by rw [← h1]
  obtain ⟨lam, hlam⟩ := center_eq_C hdx hfrac hcent
  let p : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C lam
  have hp_deg : p.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hp_ne : p ≠ 0 := by
    intro hp0; rw [hp0, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_eval : Polynomial.aeval c p = 0 := by
    simp [p, hlam]
  obtain ⟨r, rfl⟩ := exists_eq_algebraMap_of_aeval_eq_zero n p (le_of_eq hp_deg) hp_ne hp_eval
  ext z
  rw [hconj z, AlgEquiv.one_apply, Algebra.commutes, mul_assoc, mul_inv_cancel₀ hc, mul_one]

end WeylCenterHelpers

section DescentHelpers

private lemma exists_nonzero_solution {D : Type*} [DivisionRing D] {ι : Type*} [DecidableEq ι]
    (s : Finset D) :
    ∀ (t : Finset ι) (f : ι → D → D), s.card < t.card →
      ∃ a : ι → D, (∀ i, i ∉ t → a i = 0) ∧ (∃ i ∈ t, a i ≠ 0) ∧
        ∀ x ∈ s, ∑ i ∈ t, a i * f i x = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro t f ht
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp ht
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ⟨i₀, hi₀, by simp⟩, ?_⟩
    · intro i hi
      simp [show i ≠ i₀ from fun h => hi (h ▸ hi₀)]
    · intro x hx
      simp at hx
  | @insert x₀ s' hx₀ ih =>
    intro t f ht
    rw [Finset.card_insert_of_notMem hx₀] at ht
    by_cases hall : ∀ i ∈ t, f i x₀ = 0
    · obtain ⟨a, hsupp, hnz, hsol⟩ := ih t f (Nat.lt_of_succ_lt ht)
      refine ⟨a, hsupp, hnz, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · apply Finset.sum_eq_zero
        intro i hi
        simp [hall i hi]
      · exact hsol x hx'
    · push Not at hall
      obtain ⟨i₀, hi₀, hfi₀⟩ := hall
      let t' := t.erase i₀
      have ht'card : s'.card < t'.card := by
        have h1 : t'.card + 1 = t.card := Finset.card_erase_add_one hi₀
        omega
      let f' : ι → D → D := fun i x => f i x - f i x₀ * (f i₀ x₀)⁻¹ * f i₀ x
      obtain ⟨b, hb_supp, ⟨i₁, hi₁, hbi₁⟩, hb_sol⟩ := ih t' f' ht'card
      let a₀ : D := -(∑ i ∈ t', b i * f i x₀) * (f i₀ x₀)⁻¹
      let a : ι → D := fun i => if i = i₀ then a₀ else b i
      have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
      have hi₁_mem : i₁ ∈ t := (Finset.mem_erase.mp hi₁).2
      refine ⟨a, ?_, ⟨i₁, hi₁_mem, by simp [a, hi₁_ne, hbi₁]⟩, ?_⟩
      · intro i hi
        have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀)
        have hnt' : i ∉ t' := fun h => hi (Finset.mem_erase.mp h).2
        simp [a, hne, hb_supp i hnt']
      · intro x hx
        have hsplit : ∑ i ∈ t, a i * f i x = a i₀ * f i₀ x + ∑ i ∈ t', a i * f i x := by
          rw [← Finset.add_sum_erase t (fun i => a i * f i x) hi₀]
        have hsum_t' : ∑ i ∈ t', a i * f i x = ∑ i ∈ t', b i * f i x := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [a, hne]
        rw [hsplit, hsum_t']
        have ha₀_val : a i₀ = a₀ := by simp [a]
        rw [ha₀_val]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · dsimp only [a₀]
          rw [mul_assoc, inv_mul_cancel₀ hfi₀, mul_one, neg_add_cancel]
        · have hbx := hb_sol x hx'
          dsimp only [f'] at hbx
          have hexp : ∑ i ∈ t', b i * (f i x - f i x₀ * (f i₀ x₀)⁻¹ * f i₀ x) =
              (∑ i ∈ t', b i * f i x) -
              (∑ i ∈ t', b i * f i x₀) * (f i₀ x₀)⁻¹ * f i₀ x := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
          rw [hexp, sub_eq_zero] at hbx
          dsimp only [a₀]
          rw [hbx, neg_mul, neg_mul, neg_add_cancel]

private lemma dedekind_jacobson {D : Type*} [DivisionRing D] [DecidableEq D]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → (D ≃+* D))
    (houter : ∀ i j, (∃ c : D, c ≠ 0 ∧ ∀ z : D, g i z = c * g j z * c⁻¹) → i = j) :
    ∀ (k : ℕ) (a : ι → D),
      (Finset.univ.filter (fun i => a i ≠ 0)).card = k →
      (∀ z : D, ∑ i : ι, a i * g i z = 0) →
      ∀ i : ι, a i = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk hzero
    by_cases hk0 : k = 0
    · intro i
      by_contra hai
      have hpos : 0 < (Finset.univ.filter (fun j => a j ≠ 0)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩
      omega
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j => a j ≠ 0)).card)
      have hai₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      let b : ι → D := fun i => (a i₀)⁻¹ * a i
      have hbi₀ : b i₀ = 1 := inv_mul_cancel₀ hai₀
      have hb_zero : ∀ z : D, ∑ i : ι, b i * g i z = 0 := by
        intro z
        have h1 : ∑ i : ι, b i * g i z = (a i₀)⁻¹ * ∑ i : ι, a i * g i z := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [b, mul_assoc]
        rw [h1, hzero z, mul_zero]
      have hb_supp : Finset.univ.filter (fun i => b i ≠ 0) =
          Finset.univ.filter (fun i => a i ≠ 0) := by
        ext i
        simp [b, inv_ne_zero hai₀]
      have hcomm : ∀ (w : D) (i : ι), b i * g i w = g i₀ w * b i := by
        intro w
        let c : ι → D := fun i => b i * g i w - g i₀ w * b i
        have hci₀ : c i₀ = 0 := by simp [c, hbi₀]
        have hc_sub : Finset.univ.filter (fun i => c i ≠ 0) ⊂
            Finset.univ.filter (fun i => b i ≠ 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ i, ?_⟩
            intro hbi
            exact hi.2 (by simp [c, hbi])
          · intro heq
            have : i₀ ∈ Finset.univ.filter (fun i => c i ≠ 0) := by
              rw [heq, Finset.mem_filter]
              exact ⟨Finset.mem_univ i₀, by simp [hbi₀]⟩
            exact (Finset.mem_filter.mp this).2 hci₀
        have hc_card : (Finset.univ.filter (fun i => c i ≠ 0)).card < k := by
          rw [← hk, ← hb_supp]
          exact Finset.card_lt_card hc_sub
        have hc_zero : ∀ z : D, ∑ i : ι, c i * g i z = 0 := by
          intro z
          calc ∑ i : ι, c i * g i z
              = ∑ i : ι, (b i * g i (w * z) - g i₀ w * (b i * g i z)) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  simp only [c, sub_mul, map_mul, mul_assoc]
            _ = (∑ i : ι, b i * g i (w * z)) - g i₀ w * (∑ i : ι, b i * g i z) := by
                  rw [Finset.sum_sub_distrib, Finset.mul_sum]
            _ = 0 - g i₀ w * 0 := by rw [hb_zero (w * z), hb_zero z]
            _ = 0 := by simp
        intro i
        exact sub_eq_zero.mp (ih _ hc_card c rfl hc_zero i)
      have hb_only : ∀ i : ι, i ≠ i₀ → b i = 0 := by
        intro i hne_i
        by_contra hbi
        have hconj : ∃ c : D, c ≠ 0 ∧ ∀ z : D, g i z = c * g i₀ z * c⁻¹ := by
          refine ⟨(b i)⁻¹, inv_ne_zero hbi, ?_⟩
          intro z
          have h1 := hcomm z i
          calc g i z = (b i)⁻¹ * (b i * g i z) := by rw [← mul_assoc, inv_mul_cancel₀ hbi, one_mul]
            _ = (b i)⁻¹ * (g i₀ z * b i) := by rw [h1]
            _ = (b i)⁻¹ * g i₀ z * (b i)⁻¹⁻¹ := by rw [inv_inv, mul_assoc]
        exact hne_i (houter i i₀ hconj)
      have h1 : (1 : D) = 0 := by
        have hz := hb_zero 1
        have hsum : ∑ i : ι, b i * g i 1 = b i₀ * g i₀ 1 := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hne_i
            simp [hb_only i hne_i]
          · intro h
            exact absurd (Finset.mem_univ i₀) h
        rw [hsum, hbi₀, map_one, mul_one] at hz
        exact hz
      exact absurd h1 one_ne_zero

private lemma mem_subalg_of_fixed_of_right_span_le {D : Type} [DivisionRing D] [Algebra ℂ D]
    (hD : IsFirstWeylDivisionAlgebra D) (N : Subgroup (D ≃ₐ[ℂ] D)) [Finite N]
    (E : Subalgebra ℂ D) (hEfix : ∀ z ∈ E, ∀ g : N, (g : D ≃ₐ[ℂ] D) z = z)
    (s : Finset D) (hscard : s.card ≤ Nat.card N)
    (hspan : ∀ z : D, ∃ c : D → D, (∀ x ∈ s, c x ∈ E) ∧ z = ∑ x ∈ s, x * c x) :
    ∀ y : D, (∀ g : N, (g : D ≃ₐ[ℂ] D) y = y) → y ∈ E := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  obtain ⟨xW, dW, hdx, hfrac⟩ := hD
  intro y hy
  by_contra hyE
  have hsne : s.Nonempty := by
    by_contra hsempty
    rw [Finset.not_nonempty_iff_eq_empty] at hsempty
    obtain ⟨c, _, h1⟩ := hspan 1
    rw [hsempty, Finset.sum_empty] at h1
    exact one_ne_zero h1
  obtain ⟨x₀, hx₀⟩ := hsne
  obtain ⟨c₀, hc₀E, hx₀y⟩ := hspan (x₀ * y)
  let w : D := y - c₀ x₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have : y = c₀ x₀ := sub_eq_zero.mp hw0
    exact hyE (this ▸ hc₀E x₀ hx₀)
  have hw_fix : ∀ g : N, (g : D ≃ₐ[ℂ] D) w = w := by
    intro g
    simp only [w, map_sub, hy g, hEfix (c₀ x₀) (hc₀E x₀ hx₀) g]
  have hwinv_fix : ∀ g : N, (g : D ≃ₐ[ℂ] D) w⁻¹ = w⁻¹ := by
    intro g
    rw [map_inv₀, hw_fix g]
  let s' : Finset D := s.erase x₀
  have hx₀_eq : x₀ = ∑ x ∈ s', x * (c₀ x * w⁻¹) := by
    have hsplit : ∑ x ∈ s, x * c₀ x = x₀ * c₀ x₀ + ∑ x ∈ s', x * c₀ x := by
      rw [← Finset.add_sum_erase s (fun x => x * c₀ x) hx₀]
    have hmul : x₀ * w = ∑ x ∈ s', x * c₀ x := by
      dsimp only [w]
      rw [mul_sub, hx₀y, hsplit, add_sub_cancel_left]
    calc x₀ = (x₀ * w) * w⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
      _ = (∑ x ∈ s', x * c₀ x) * w⁻¹ := by rw [hmul]
      _ = ∑ x ∈ s', x * (c₀ x * w⁻¹) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            rw [mul_assoc]
  have hspan' : ∀ z : D, ∃ d : D → D,
      (∀ x ∈ s', ∀ g : N, (g : D ≃ₐ[ℂ] D) (d x) = d x) ∧ z = ∑ x ∈ s', x * d x := by
    intro z
    obtain ⟨c, hcE, hz⟩ := hspan z
    refine ⟨fun x => c x + c₀ x * w⁻¹ * c x₀, ?_, ?_⟩
    · intro x hx g
      have hx_s : x ∈ s := (Finset.mem_erase.mp hx).2
      simp only [map_add, map_mul, hEfix (c x) (hcE x hx_s) g,
        hEfix (c₀ x) (hc₀E x hx_s) g, hwinv_fix g, hEfix (c x₀) (hcE x₀ hx₀) g]
    · have hsplit : ∑ x ∈ s, x * c x = x₀ * c₀ x₀ + ∑ x ∈ s', x * c x - x₀ * c₀ x₀ + x₀ * c x₀ := by
        rw [← Finset.add_sum_erase s (fun x => x * c x) hx₀]
        abel
      have hsplit' : ∑ x ∈ s, x * c x = x₀ * c x₀ + ∑ x ∈ s', x * c x := by
        rw [← Finset.add_sum_erase s (fun x => x * c x) hx₀]
      rw [hz, hsplit', hx₀_eq, Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_add, mul_assoc]
  have hs'card : s'.card < (Finset.univ : Finset N).card := by
    have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one hx₀
    have h2 : Nat.card N = (Finset.univ : Finset N).card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    omega
  obtain ⟨a, _, ⟨g₁, _, hag₁⟩, hsol⟩ :=
    exists_nonzero_solution s' (Finset.univ : Finset N) (fun g x => (g : D ≃ₐ[ℂ] D) x) hs'card
  have hall_zero : ∀ z : D, ∑ g : N, a g * (g : D ≃ₐ[ℂ] D) z = 0 := by
    intro z
    obtain ⟨d, hdfix, hz⟩ := hspan' z
    rw [hz]
    calc ∑ g : N, a g * (g : D ≃ₐ[ℂ] D) (∑ x ∈ s', x * d x)
        = ∑ g : N, ∑ x ∈ s', a g * (g : D ≃ₐ[ℂ] D) x * d x := by
            apply Finset.sum_congr rfl
            intro g _
            rw [map_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            rw [map_mul, hdfix x hx g, mul_assoc]
      _ = ∑ x ∈ s', (∑ g : N, a g * (g : D ≃ₐ[ℂ] D) x) * d x := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul]
      _ = ∑ x ∈ s', 0 * d x := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hsol x hx]
      _ = 0 := by simp
  have houter : ∀ g₁ g₂ : N,
      (∃ c : D, c ≠ 0 ∧ ∀ z : D, (g₁ : D ≃ₐ[ℂ] D) z = c * (g₂ : D ≃ₐ[ℂ] D) z * c⁻¹) →
      g₁ = g₂ := by
    intro i j ⟨c, hc, hconj⟩
    let q : N := i * j⁻¹
    have hord : 0 < orderOf q := orderOf_pos q
    have hpow : (q : D ≃ₐ[ℂ] D) ^ orderOf q = 1 := by
      have h1 : q ^ orderOf q = 1 := pow_orderOf_eq_one q
      exact_mod_cast congrArg Subtype.val h1
    have hinner : ∀ z : D, (q : D ≃ₐ[ℂ] D) z = c * z * c⁻¹ := by
      intro z
      have hqval : (q : D ≃ₐ[ℂ] D) z = (i : D ≃ₐ[ℂ] D) ((j : D ≃ₐ[ℂ] D).symm z) := rfl
      rw [hqval, hconj ((j : D ≃ₐ[ℂ] D).symm z), AlgEquiv.apply_symm_apply]
    have hq1 : (q : D ≃ₐ[ℂ] D) = 1 :=
      finite_order_inner_eq_one hdx hfrac (q : D ≃ₐ[ℂ] D) (orderOf q) hord hpow ⟨c, hc, hinner⟩
    exact mul_inv_eq_one.mp (Subtype.ext hq1)
  have ha0 := dedekind_jacobson (fun g : N => (g : D ≃ₐ[ℂ] D).toRingEquiv) houter
    (Finset.univ.filter (fun g : N => a g ≠ 0)).card a rfl hall_zero g₁
  exact hag₁ ha0

private noncomputable abbrev subalgebraDivisionRing {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (E : Subalgebra ℂ D) (hinv : ∀ z ∈ E, z⁻¹ ∈ E) : DivisionRing E :=
  { (inferInstance : Ring E) with
    inv := fun x => ⟨x.1⁻¹, hinv x.1 x.2⟩
    mul_inv_cancel := fun x hx => by
      apply Subtype.ext
      exact mul_inv_cancel₀ (fun h => hx (Subtype.ext h))
    inv_zero := by
      apply Subtype.ext
      exact inv_zero
    nnqsmul := _
    qsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul_def := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩ }

private lemma exists_proper_nontrivial_normal {G : Type*} [Group G] [Nontrivial G]
    (hns : ¬ IsSimpleGroup G) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  by_contra h
  push Not at h
  apply hns
  exact ⟨fun N hN => by
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · exact Or.inr (h N hN hbot)⟩

end DescentHelpers

theorem main : H1 → H2 → OMA.R_mo_458772_R1.H3 := by
  intro hH1 hH2
  suffices hmain : ∀ (m : ℕ) (D : Type) [DivisionRing D] [Algebra ℂ D],
      IsFirstWeylDivisionAlgebra D →
      ∀ (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G], Nat.card G = m →
        ∃ (E : Subalgebra ℂ D),
          (∀ z ∈ E, z⁻¹ ∈ E) ∧
          (∀ z ∈ E, ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z) ∧
          (∃ u v : D, u ∈ E ∧ v ∈ E ∧ v * u - u * v = 1 ∧
            ∀ z ∈ E, ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
              ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
          (∃ s : Finset D, s.card ≤ Nat.card G ∧
            ∀ z : D, ∃ c : D → D, (∀ x ∈ s, c x ∈ E) ∧ z = ∑ x ∈ s, x * c x) by
    intro D _ _ hD G _
    exact hmain (Nat.card G) D hD G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D _ _ hD G _ hm
    classical
    let _ : Fintype G := Fintype.ofFinite G
    by_cases hm1 : m ≤ 1
    · obtain ⟨x, d, hdx, hfrac⟩ := hD
      have hcard_pos : 0 < Nat.card G := Nat.card_pos
      have hcard1 : Fintype.card G = 1 := by
        rw [← Nat.card_eq_fintype_card]; omega
      have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨⊤, fun _ _ => trivial, ?_, ⟨x, d, trivial, trivial, hdx, fun z _ => hfrac z⟩,
        ⟨{1}, ?_, ?_⟩⟩
      · intro z _ g
        have hg1 : g = 1 := Subsingleton.elim g 1
        rw [hg1]
        rfl
      · simp [hcard1]
      · intro z
        refine ⟨fun _ => z, fun _ _ => trivial, by simp⟩
    · by_cases hSimp : IsSimpleGroup G
      · exact hH2 D G (hH1 D hD G hSimp)
      · have hnt : Nontrivial G := by
          rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
          omega
        obtain ⟨N, hNnorm, hNbot, hNtop⟩ := exists_proper_nontrivial_normal hSimp
        let N' : Subgroup (D ≃ₐ[ℂ] D) := N.map G.subtype
        let eN' : N ≃ N' := Equiv.ofBijective
          (fun x : N => (⟨(x.1 : D ≃ₐ[ℂ] D), ⟨x.1, x.2, rfl⟩⟩ : N'))
          ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : N' => z.1) h)),
           fun ⟨_, ⟨g, hg, rfl⟩⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
        let _ : Finite N' := Finite.of_equiv N eN'
        have hN'card : Nat.card N' = Nat.card N := Nat.card_congr eN'.symm
        have hN_gt1 : 1 < Nat.card N := by
          have hntN : Nontrivial N := by
            rw [Subgroup.nontrivial_iff_ne_bot]
            exact hNbot
          exact Finite.one_lt_card
        have hN_lt : Nat.card N < m := by
          rw [← hm]
          have hlag : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index N
          have hidx_gt1 : 1 < N.index := by
            by_contra hle
            have hidx_pos : 0 < N.index := by
              by_contra h0
              have h0' : N.index = 0 := by omega
              rw [h0', mul_zero] at hlag
              have hGpos : 0 < Nat.card G := Nat.card_pos
              omega
            have hidx1 : N.index = 1 := by omega
            exact hNtop (Subgroup.index_eq_one.mp hidx1)
          nlinarith
        have hN'lt : Nat.card N' < m := by rw [hN'card]; exact hN_lt
        obtain ⟨E₁, hE₁inv, hE₁fix, ⟨u₁, v₁, hu₁, hv₁, huv₁, hfrac₁⟩, ⟨s₁, hs₁card, hs₁span⟩⟩ :=
          ih (Nat.card N') hN'lt D hD N' rfl
        have hE₁eq : ∀ y : D, (∀ n : N', (n : D ≃ₐ[ℂ] D) y = y) → y ∈ E₁ :=
          mem_subalg_of_fixed_of_right_span_le hD N' E₁ hE₁fix s₁ hs₁card hs₁span
        have hG_stab : ∀ (g : G) (y : D), y ∈ E₁ → (g : D ≃ₐ[ℂ] D) y ∈ E₁ := by
          intro g y hy
          apply hE₁eq
          intro n'
          obtain ⟨n, hn, hn_eq⟩ := n'.2
          have hconj_mem : g⁻¹ * n * g ∈ N := hNnorm.conj_mem' n hn g
          have hconj_N' : ((g⁻¹ * n * g : G) : D ≃ₐ[ℂ] D) ∈ N' := ⟨g⁻¹ * n * g, hconj_mem, rfl⟩
          have hfix := hE₁fix y hy ⟨_, hconj_N'⟩
          have hval : ((g⁻¹ * n * g : G) : D ≃ₐ[ℂ] D) y =
              (g : D ≃ₐ[ℂ] D).symm ((n : D ≃ₐ[ℂ] D) ((g : D ≃ₐ[ℂ] D) y)) := rfl
          rw [hval] at hfix
          have happly := congrArg (g : D ≃ₐ[ℂ] D) hfix
          rw [AlgEquiv.apply_symm_apply] at happly
          rw [← hn_eq]
          exact happly
        let _ : DivisionRing E₁ := subalgebraDivisionRing E₁ hE₁inv
        have hE₁weyl : IsFirstWeylDivisionAlgebra E₁ := by
          refine ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, Subtype.ext huv₁, ?_⟩
          intro z
          obtain ⟨a, ha, b, hb, hbne, hz⟩ := hfrac₁ z.1 z.2
          have hsub : Algebra.adjoin ℂ ({u₁, v₁} : Set D) =
              (Algebra.adjoin ℂ ({⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩} : Set E₁)).map E₁.val := by
            rw [AlgHom.map_adjoin]
            congr 1
            ext w
            simp [eq_comm]
          rw [hsub] at ha hb
          obtain ⟨a', ha', rfl⟩ := ha
          obtain ⟨b', hb', rfl⟩ := hb
          exact ⟨a', ha', b', hb', fun h0 => hbne (congrArg Subtype.val h0), Subtype.ext hz⟩
        let restrictAlgEquiv : G → (E₁ ≃ₐ[ℂ] E₁) := fun g =>
          { toFun := fun y => ⟨(g : D ≃ₐ[ℂ] D) y.1, hG_stab g y.1 y.2⟩
            invFun := fun y => ⟨(g⁻¹ : G).1 y.1, hG_stab g⁻¹ y.1 y.2⟩
            left_inv := fun y => Subtype.ext (by
              change (g : D ≃ₐ[ℂ] D).symm ((g : D ≃ₐ[ℂ] D) y.1) = y.1
              exact AlgEquiv.symm_apply_apply _ _)
            right_inv := fun y => Subtype.ext (by
              change (g : D ≃ₐ[ℂ] D) ((g : D ≃ₐ[ℂ] D).symm y.1) = y.1
              exact AlgEquiv.apply_symm_apply _ _)
            map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
            map_add' := fun a b => Subtype.ext (map_add _ _ _)
            commutes' := fun c => Subtype.ext (AlgEquiv.commutes _ c) }
        let Φ : G →* (E₁ ≃ₐ[ℂ] E₁) :=
          { toFun := restrictAlgEquiv
            map_one' := by ext y; rfl
            map_mul' := fun a b => by ext y; rfl }
        let Gbar : Subgroup (E₁ ≃ₐ[ℂ] E₁) := Φ.range
        let _ : Finite Gbar := Finite.of_surjective (fun g : G => (⟨Φ g, ⟨g, rfl⟩⟩ : Gbar))
          (fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩)
        have hN_le_ker : N ≤ Φ.ker := by
          intro n hn
          rw [MonoidHom.mem_ker]
          ext y
          exact hE₁fix y.1 y.2 ⟨(n : D ≃ₐ[ℂ] D), ⟨n, hn, rfl⟩⟩
        have hcard_prod : Nat.card N * Nat.card Gbar ≤ Nat.card G := by
          have hker_card : Nat.card N ≤ Nat.card Φ.ker := by
            let _ : Fintype N := Fintype.ofFinite N
            let _ : Fintype Φ.ker := Fintype.ofFinite Φ.ker
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_le_of_injective (fun x : N => (⟨x.1, hN_le_ker x.2⟩ : Φ.ker))
              (fun a b h => Subtype.ext (congrArg (fun z : Φ.ker => z.1) h))
          have hiso : Nat.card Gbar = Φ.ker.index := by
            have heq := QuotientGroup.quotientKerEquivRange Φ
            rw [← Nat.card_congr heq.toEquiv]
            rfl
          have hlag : Nat.card Φ.ker * Φ.ker.index = Nat.card G := Subgroup.card_mul_index Φ.ker
          rw [hiso]
          nlinarith
        have hGbar_lt : Nat.card Gbar < m := by
          rw [← hm]
          have hpos : 0 < Nat.card Gbar := Nat.card_pos
          nlinarith
        obtain ⟨E₂, hE₂inv, hE₂fix, ⟨u₂, v₂, hu₂, hv₂, huv₂, hfrac₂⟩, ⟨s₂, hs₂card, hs₂span⟩⟩ :=
          ih (Nat.card Gbar) hGbar_lt E₁ hE₁weyl Gbar rfl
        let E : Subalgebra ℂ D := E₂.map E₁.val
        refine ⟨E, ?_, ?_, ?_, ?_⟩
        · rintro z ⟨y, hy, rfl⟩
          exact ⟨y⁻¹, hE₂inv y hy, rfl⟩
        · rintro z ⟨y, hy, rfl⟩ g
          have hfix := hE₂fix y hy ⟨Φ g, ⟨g, rfl⟩⟩
          exact congrArg Subtype.val hfix
        · refine ⟨u₂.1, v₂.1, ⟨u₂, hu₂, rfl⟩, ⟨v₂, hv₂, rfl⟩, congrArg Subtype.val huv₂, ?_⟩
          rintro z ⟨y, hy, rfl⟩
          obtain ⟨a, ha, b, hb, hbne, hyab⟩ := hfrac₂ y hy
          have hsub : (Algebra.adjoin ℂ ({u₂, v₂} : Set E₁)).map E₁.val =
              Algebra.adjoin ℂ ({u₂.1, v₂.1} : Set D) := by
            rw [AlgHom.map_adjoin]
            congr 1
            ext w
            simp [eq_comm]
          refine ⟨a.1, hsub ▸ ⟨a, ha, rfl⟩, b.1, hsub ▸ ⟨b, hb, rfl⟩,
            fun h0 => hbne (Subtype.ext h0), congrArg Subtype.val hyab⟩
        · let fprod : D × E₁ → D := fun p => p.1 * p.2.1
          let s : Finset D := (s₁ ×ˢ s₂).image fprod
          refine ⟨s, ?_, ?_⟩
          · calc s.card ≤ (s₁ ×ˢ s₂).card := Finset.card_image_le
              _ = s₁.card * s₂.card := Finset.card_product s₁ s₂
              _ ≤ Nat.card N' * Nat.card Gbar := Nat.mul_le_mul hs₁card hs₂card
              _ = Nat.card N * Nat.card Gbar := by rw [hN'card]
              _ ≤ Nat.card G := hcard_prod
          · intro z
            obtain ⟨c₁, hc₁, hz₁⟩ := hs₁span z
            choose c₂ hc₂ hz₂ using fun x (hx : x ∈ s₁) => hs₂span ⟨c₁ x, hc₁ x hx⟩
            let d : D × E₁ → D := fun p =>
              if hp : p.1 ∈ s₁ then (c₂ p.1 hp p.2).1 else 0
            refine ⟨fun w => ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => fprod p = w), d p, ?_, ?_⟩
            · intro w _
              apply Subalgebra.sum_mem
              intro p hp
              have hp1 : p.1 ∈ s₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
              have hp2 : p.2 ∈ s₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
              simp only [d, hp1, ↓reduceDIte]
              exact ⟨c₂ p.1 hp1 p.2, hc₂ p.1 hp1 p.2 hp2, rfl⟩
            · have hsum_prod : z = ∑ p ∈ s₁ ×ˢ s₂, fprod p * d p := by
                rw [hz₁, Finset.sum_product]
                apply Finset.sum_congr rfl
                intro x hx
                have hcx := congrArg E₁.val (hz₂ x hx)
                rw [map_sum] at hcx
                simp only [map_mul, Subalgebra.coe_val] at hcx
                rw [hcx, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro y _
                simp only [fprod, d, hx, ↓reduceDIte, mul_assoc]
              rw [hsum_prod]
              rw [← Finset.sum_fiberwise_of_maps_to (g := fprod) (t := s)
                (fun p hp => Finset.mem_image_of_mem fprod hp)]
              apply Finset.sum_congr rfl
              intro w _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro p hp
              rw [(Finset.mem_filter.mp hp).2]

end OMA.R_mo_458772_R1_H3_R1
