import OMAReductions.R_mo_458772_R1_H3_R1_H1_R1
import Mathlib

/-!
Sub-reduction of `mo-458772.R1.H3.R1.H1.R1.H1` (every prime-order `ℂ`-automorphism of a first Weyl
division algebra `D` preserves a generating first Weyl subalgebra `ℂ⟨x, d⟩`) via Euler/shift
rational subfields `ℂ(h)` where `h * x - x * h = x`:

- `H1`: every prime-order `ℂ`-automorphism `g` of `D` stabilizes an Euler rational subfield
  `ℂ(h)` (i.e., `∃ h x : D, x ≠ 0 ∧ h * x - x * h = x`, generating `D` as right fractions,
  with `g h ∈ ℂ(h)`).
- `H2`: affine rigidity of prime-order automorphisms stabilizing an Euler rational subfield `ℂ(h)`:
  either `g h = h`, or `p = 2` and `g h = -h + β` for some `β : ℂ`.
- `H3`: order-2 linearization for a negated Euler element `g h = -h + β` (via even rational
  coboundary factorization and Möbius change of variable).

Inside `main`, we establish unconditionally the shift calculus for `h * x - x * h = x`,
transcendence of `h`, linear independence of `{x ^ k}` over `ℂ(h)`, the centralizer theorem
`Cent_D(h) = ℂ(h)`, and complete linearization of the fixed-Euler case `g h = h`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1
open OMA.S_mo_458772

/-- Every prime-order `ℂ`-automorphism of a first Weyl division algebra stabilizes an Euler
rational subfield `ℂ(h)` where `h * x - x * h = x` generates `D` as right fractions. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (g : D ≃ₐ[ℂ] D) (p : ℕ), Nat.Prime p → g ^ p = 1 → g ≠ 1 →
    ∃ h x : D, x ≠ 0 ∧ h * x - x * h = x ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({h, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      ∃ p₁ q₁ : Polynomial ℂ, Polynomial.aeval h q₁ ≠ 0 ∧
        g h = Polynomial.aeval h p₁ * (Polynomial.aeval h q₁)⁻¹

/-- Affine rigidity: any prime-order `ℂ`-automorphism stabilizing an Euler rational subfield
`ℂ(h)` either fixes `h` or has order `2` and negates `h` up to an additive complex scalar. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D],
  ∀ (g : D ≃ₐ[ℂ] D) (p : ℕ), Nat.Prime p → g ^ p = 1 → g ≠ 1 →
  ∀ (h x : D), x ≠ 0 → h * x - x * h = x →
    (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹) →
    (∃ p₁ q₁ : Polynomial ℂ, Polynomial.aeval h q₁ ≠ 0 ∧
      g h = Polynomial.aeval h p₁ * (Polynomial.aeval h q₁)⁻¹) →
    g h = h ∨ (p = 2 ∧ ∃ β : ℂ, g h = -h + algebraMap ℂ D β)

/-- Order-2 linearization: any involution negating an Euler generator `h` up to a complex scalar
preserves a generating first Weyl subalgebra `ℂ⟨u, v⟩`. -/
def H3 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D],
  ∀ (g : D ≃ₐ[ℂ] D), g ^ 2 = 1 → g ≠ 1 →
  ∀ (h x : D), x ≠ 0 → h * x - x * h = x →
    (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({h, x} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({h, x} : Set D), b ≠ 0 ∧ z = a * b⁻¹) →
    (∃ β : ℂ, g h = -h + algebraMap ℂ D β) →
    ∃ u v : D, v * u - u * v = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      g u ∈ Algebra.adjoin ℂ ({u, v} : Set D) ∧
      g v ∈ Algebra.adjoin ℂ ({u, v} : Set D)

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

private lemma poly_pow_eq_pow_imp_C_mul {p : ℕ} (hp : 0 < p) {P Q : Polynomial ℂ}
    (hQ : Q ≠ 0) (hpow : P ^ p = Q ^ p) : ∃ ζ : ℂ, P = Polynomial.C ζ * Q := by
  let r : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) P /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
  have hQ' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 := by
    intro h0
    exact hQ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h0))
  have hrp : r ^ p = 1 := by
    dsimp only [r]
    rw [div_pow, ← map_pow, ← map_pow, hpow,
      div_self (by rw [map_pow]; exact pow_ne_zero p hQ')]
  let F : Polynomial ℂ := Polynomial.X ^ p - 1
  have hF_monic : F.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hF_splits : F.Splits := IsAlgClosed.splits F
  have hF_prod : F = (F.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    hF_splits.eq_prod_roots_of_monic hF_monic
  have hFr : Polynomial.aeval r F = 0 := by
    simp [F, hrp]
  rw [hF_prod, map_multiset_prod, Multiset.map_map] at hFr
  have hmem : (0 : RatFunc ℂ) ∈
      F.roots.map (fun ζ : ℂ => Polynomial.aeval r (Polynomial.X - Polynomial.C ζ)) :=
    Multiset.prod_eq_zero_iff.mp hFr
  obtain ⟨ζ₀, _, hζ₀⟩ := Multiset.mem_map.mp hmem
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hζ₀
  refine ⟨ζ₀, ?_⟩
  have hdiv : algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
      algebraMap ℂ (RatFunc ℂ) ζ₀ * algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by
    have h1 : r * algebraMap (Polynomial ℂ) (RatFunc ℂ) Q =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P := div_mul_cancel₀ _ hQ'
    rw [← h1, hζ₀]
  have hC : algebraMap ℂ (RatFunc ℂ) ζ₀ =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C ζ₀) := by
    rfl
  rw [hC, ← map_mul] at hdiv
  exact IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) hdiv

private lemma algEquiv_fix_ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (g : D ≃ₐ[ℂ] D) {h z : D} (hgh : g h = h) (hz : z ∈ ratSet h) : g z = z := by
  have hpoly : ∀ p : Polynomial ℂ, g (Polynomial.aeval h p) = Polynomial.aeval h p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | monomial n a => simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.commutes, hgh]
  obtain ⟨p, q, _, rfl⟩ := hz
  simp only [map_mul, map_inv₀, hpoly]

end EulerHelpers

theorem main : H1 → H2 → H3 → OMA.R_mo_458772_R1_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 D _ _ hD g p hp hpow hne
  obtain ⟨h, x, hx, hhx, hfrac, p₁, q₁, hq₁, hgh_rat⟩ := hH1 D hD g p hp hpow hne
  rcases hH2 D g p hp hpow hne h x hx hhx hfrac ⟨p₁, q₁, hq₁, hgh_rat⟩ with
    hfix | ⟨rfl, β, hneg⟩
  · -- Case 1: g h = h. Deduce g x = ζ * x for a complex root of unity ζ, and take u = x, v = x⁻¹ * h.
    let c : D := g x * x⁻¹
    have hch : c * h = h * c := by
      have hgx_comm : h * g x - g x * h = g x := by
        have h1 := congrArg g hhx
        simp only [map_sub, map_mul, hfix] at h1
        exact h1
      have hgx_eq : h * g x = g x * (h + 1) := h_mul_x_eq hgx_comm
      have hxinv : (h + 1) * x⁻¹ = x⁻¹ * h := by
        calc (h + 1) * x⁻¹ = x⁻¹ * (x * (h + 1)) * x⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
          _ = x⁻¹ * (h * x) * x⁻¹ := by rw [← h_mul_x_eq hhx]
          _ = x⁻¹ * h := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx, mul_one]
      calc c * h = g x * (x⁻¹ * h) := by rw [mul_assoc]
        _ = g x * ((h + 1) * x⁻¹) := by rw [← hxinv]
        _ = (g x * (h + 1)) * x⁻¹ := by rw [← mul_assoc]
        _ = (h * g x) * x⁻¹ := by rw [← hgx_eq]
        _ = h * c := by rw [mul_assoc]
    have hc_rat : c ∈ ratSet h := centralizer_h_eq_ratSet hx hhx hfrac hch
    have hgc : g c = c := algEquiv_fix_ratSet g hfix hc_rat
    have hgx : g x = c * x := by
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
    have hgpow : ∀ k : ℕ, (g ^ k) x = c ^ k * x := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hstep : (g ^ (k + 1)) x = g ((g ^ k) x) := by
          rw [pow_succ', AlgEquiv.mul_apply]
        rw [hstep, ihk, map_mul, map_pow, hgc, hgx, ← mul_assoc, ← pow_succ]
    have hcp : c ^ p = 1 := by
      have hxpow : c ^ p * x = x := by
        rw [← hgpow p, hpow]
        rfl
      have hxpow' : c ^ p * x = 1 * x := by simpa using hxpow
      exact mul_right_cancel₀ hx hxpow'
    obtain ⟨P, Q, hQ, hc_eq⟩ := hc_rat
    have hQ_ne : Q ≠ 0 := by
      intro h0; exact hQ (by simp [h0])
    have hPpow : P ^ p = Q ^ p := by
      apply euler_aeval_injective hx hhx
      have h1 : (Polynomial.aeval h P) ^ p * ((Polynomial.aeval h Q)⁻¹) ^ p = 1 := by
        have hcomm : Commute (Polynomial.aeval h P) (Polynomial.aeval h Q)⁻¹ :=
          aeval_comm_inv h P Q
        rw [← hcomm.mul_pow, ← hc_eq, hcp]
      rw [map_pow, map_pow]
      have hq_inv_pow : (Polynomial.aeval h Q)⁻¹ ^ p * Polynomial.aeval h Q ^ p = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero p hQ)]
      calc Polynomial.aeval h P ^ p
          = Polynomial.aeval h P ^ p * ((Polynomial.aeval h Q)⁻¹ ^ p * Polynomial.aeval h Q ^ p) := by
            rw [hq_inv_pow, mul_one]
        _ = (Polynomial.aeval h P ^ p * (Polynomial.aeval h Q)⁻¹ ^ p) * Polynomial.aeval h Q ^ p := by
            rw [← mul_assoc]
        _ = Polynomial.aeval h Q ^ p := by rw [h1, one_mul]
    obtain ⟨ζ, hPζ⟩ := poly_pow_eq_pow_imp_C_mul hp.pos hQ_ne hPpow
    have hcζ : c = algebraMap ℂ D ζ := by
      rw [hc_eq, hPζ, map_mul, Polynomial.aeval_C, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
    have hζ_ne : ζ ≠ 0 := by
      intro h0
      have hc0 : c = 0 := by rw [hcζ, h0, map_zero]
      have hgx0 : g x = 0 := by rw [hgx, hc0, zero_mul]
      exact hx (g.injective (by rw [hgx0, map_zero]))
    let u : D := x
    let v : D := x⁻¹ * h
    have hvu : v * u - u * v = 1 := by
      dsimp only [u, v]
      calc x⁻¹ * h * x - x * (x⁻¹ * h)
          = x⁻¹ * (h * x) - (x * x⁻¹) * h := by simp only [mul_assoc]
        _ = x⁻¹ * (x * (h + 1)) - 1 * h := by rw [h_mul_x_eq hhx, mul_inv_cancel₀ hx]
        _ = (x⁻¹ * x) * (h + 1) - h := by rw [← mul_assoc, one_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hx, one_mul, add_sub_cancel_left]
    have hsub : Algebra.adjoin ℂ ({h, x} : Set D) ≤ Algebra.adjoin ℂ ({u, v} : Set D) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with hy | hy
      · rw [hy]
        have huv_eq : u * v = h := by
          dsimp only [u, v]
          rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
        rw [← huv_eq]
        exact Subalgebra.mul_mem _
          (Algebra.subset_adjoin (by simp))
          (Algebra.subset_adjoin (by simp))
      · rw [Set.mem_singleton_iff.mp hy]
        exact Algebra.subset_adjoin (by simp [u])
    refine ⟨u, v, hvu, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨a, ha, b, hb, hbne, hzab⟩ := hfrac z
      exact ⟨a, hsub ha, b, hsub hb, hbne, hzab⟩
    · have hgu : g u = algebraMap ℂ D ζ * u := by
        dsimp only [u]; rw [hgx, hcζ]
      rw [hgu]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ζ)
        (Algebra.subset_adjoin (by simp))
    · have hgv : g v = algebraMap ℂ D ζ⁻¹ * v := by
        dsimp only [v]
        rw [map_mul, map_inv₀, hgx, hcζ, hfix, mul_inv_rev, ← map_inv₀, ← mul_assoc]
        have hcomm : x⁻¹ * algebraMap ℂ D ζ⁻¹ = algebraMap ℂ D ζ⁻¹ * x⁻¹ :=
          (Algebra.commutes ζ⁻¹ x⁻¹).symm
        rw [hcomm, mul_assoc]
      rw [hgv]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ζ⁻¹)
        (Algebra.subset_adjoin (by simp))
  · -- Case 2: p = 2 and g h = -h + β. Apply H3.
    exact hH3 D g hpow hne h x hx hhx hfrac ⟨β, hneg⟩

end OMA.R_mo_458772_R1_H3_R1_H1_R1_H1_R1
