import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Step-drop, embedding, linearization, and symmetry-integration reduction of
Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.

This reduction decomposes large-N fixed-vertical-character derivative lifting from step s
to step s + 1 into four self-contained components (and proves the s = 1, xi = 0 Parseval
base case directly in main):
- H1: Zero-vertical-frequency step drop from G_{s, b} to G_{s - 1, 2b} for s >= 2.
- H2: Step and block-size embedding from G_{t, b1} into G_{t', b2} for 1 <= t <= t', b1 <= b2.
- H3: Nonzero-vertical-frequency quasipolynomial linearization into a 2-variable (x, a)
  polynomial nilsequence on G_{s + 1, b1} of total degree <= j - i and x-degree <= s.
- H4: Quasipolynomial symmetry and integration from a 2-variable (x, a) nilsequence
  correlating with h(x) * h(x + a) to a 1-variable step-(s + 1) nilsequence correlating with h.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

open Finset Real
open scoped Classical

/-- Zero-vertical-frequency step drop from G_{s, b} to G_{s - 1, 2b} for s >= 2. -/
def H1 : Prop := ∀ s : ℕ, 2 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
  let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
  ∀ (Fc : Mat s b → ℂ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
  (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
  let U (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let Z (t k : ℕ) (γ : Mat t k) := U t k γ ∧ ∀ u v, ∃ z : ℤ, γ u v = z
  let P (t k : ℕ) (g : ℕ → Mat t k) := (∀ n, U t k (g n)) ∧
    (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
      ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))
  let Fp (t k : ℕ) (L : ℝ) (f : Mat t k → ℂ) :=
    (∀ X, U t k X → ‖f X‖ ≤ 1) ∧ (∀ X γ, U t k X → Z t k γ → f (X * γ) = f X) ∧
    (∀ X E', U t k X → U t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      ‖f (E' * X) - f X‖ ≤ L * d)
  let CM (t k : ℕ) (v : Fin k → Fin k → ℝ) : Mat t k :=
    fun a c => (if a = c then 1 else 0) + (if a.1.val = 0 ∧ c.1.val = t then v a.2 c.2 else 0)
  Fp s b M Fc → (∀ X, U s b X → ∀ v, Fc (CM s b v * X) = Fc X) →
  (∀ a ∈ H, ∃ g, P s b g ∧ η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
  let K := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
  let E := C * K ^ D
  ∃ (Fc' : Mat (s - 1) (2 * b) → ℂ) (ξ' : Fin (2 * b) → Fin (2 * b) → ℤ) (H' : Finset ℕ),
    Fp (s - 1) (2 * b) (exp E) Fc' ∧ (∀ p q, |(ξ' p q : ℝ)| ≤ exp E) ∧
    (∀ X, U (s - 1) (2 * b) X → ∀ v, Fc' (CM (s - 1) (2 * b) v * X) =
      Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ' p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc' X) ∧
    H' ⊆ H ∧ exp (-E) * N ≤ H'.card ∧
    ∀ a ∈ H', ∃ g, P (s - 1) (2 * b) g ∧
      exp (-E) * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc' (g x)‖

/-- Step and block-size embedding: any step-t block-unitriangular nilsequence on G_{t, b1}
embeds into G_{t', b2} for t <= t' and b1 <= b2 with polynomial Lipschitz overhead. -/
def H2 : Prop :=
  ∀ (t t' b1 b2 : ℕ) (M1 M2 : ℝ),
    1 ≤ t → t ≤ t' → 1 ≤ b1 → b1 ≤ b2 → 1 ≤ M1 →
    max (4 * M1) (8 * (((t' + 1) * b2 : ℝ) ^ (t' + 2))) ≤ M2 →
    let Mat (s k : ℕ) := Matrix (Fin (s + 1) × Fin k) (Fin (s + 1) × Fin k) ℝ
    let IsU (s k : ℕ) (A : Mat s k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
      (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
    let IsZ (s k : ℕ) (γ : Mat s k) := IsU s k γ ∧ ∀ u v, ∃ z : ℤ, γ u v = z
    let IsP (s k : ℕ) (g : ℕ → Mat s k) := (∀ n, IsU s k (g n)) ∧
      (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
        ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))
    ∀ (g : ℕ → Mat t b1) (F : Mat t b1 → ℝ),
      IsP t b1 g → (∀ X, IsU t b1 X → |F X| ≤ 1) →
      (∀ X γ, IsU t b1 X → IsZ t b1 γ → F (X * γ) = F X) →
      (∀ X E', IsU t b1 X → IsU t b1 E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
        |F (E' * X) - F X| ≤ M1 * d) →
      ∃ (g' : ℕ → Mat t' b2) (F' : Mat t' b2 → ℝ),
        IsP t' b2 g' ∧ (∀ X, IsU t' b2 X → |F' X| ≤ 1) ∧
        (∀ X γ, IsU t' b2 X → IsZ t' b2 γ → F' (X * γ) = F' X) ∧
        (∀ X E', IsU t' b2 X → IsU t' b2 E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
          |F' (E' * X) - F' X| ≤ M2 * d) ∧
        ∀ n : ℕ, F' (g' n) = F (g n)

/-- Nonzero-frequency quasipolynomial linearization into a 2-variable (x, a) nilsequence. -/
def H3 : Prop := ∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
  let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
  ∀ (Fc : Mat s b → ℂ) (ξ : Fin b → Fin b → ℤ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → (∀ x, |h x| ≤ 1) →
  (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
  let U (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let Fp (t k : ℕ) (L : ℝ) (f : Mat t k → ℂ) := (∀ X, U t k X → ‖f X‖ ≤ 1) ∧
    (∀ X γ, U t k X → U t k γ → (∀ u v, ∃ z : ℤ, γ u v = z) → f (X * γ) = f X) ∧
    (∀ X E', U t k X → U t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) → ‖f (E' * X) - f X‖ ≤ L * d)
  let CM (v : Fin b → Fin b → ℝ) : Mat s b :=
    fun a c => (if a = c then 1 else 0) + (if a.1.val = 0 ∧ c.1.val = s then v a.2 c.2 else 0)
  Fp s b M Fc → (∀ p q, |(ξ p q : ℝ)| ≤ M) → (∃ p q, ξ p q ≠ 0) →
  (∀ X, U s b X → ∀ v, Fc (CM v * X) =
    Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc X) →
  (∀ a ∈ H, ∃ g : ℕ → Mat s b, (∀ n, U s b (g n)) ∧
    (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
      ∀ n, g n (i, p) (j, q) = Q.eval (n : ℝ)) ∧
    η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
  let E := C * ((b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1) ^ D
  exp E < N → let b1 := ⌊E⌋₊ + 1
  ∃ (G : ℕ → ℕ → Mat (s + 1) b1) (F1 : Mat (s + 1) b1 → ℂ) (Ha : Finset ℕ),
  (∀ x a, U (s + 1) b1 (G x a)) ∧ (∀ i j : Fin (s + 2), i < j → ∀ p q : Fin b1,
    ∃ Q : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
    (∀ u v, j.val - i.val < u.val + v.val ∨ s < u.val → Q u v = 0) ∧
    ∀ x a, G x a (i, p) (j, q) = ∑ u, ∑ v, Q u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) ∧
  Fp (s + 1) b1 (exp E) F1 ∧ Ha ⊆ H ∧ exp (-E) * N ≤ Ha.card ∧
  ∀ a ∈ Ha, exp (-E) * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 (G x a)‖

/-- Quasipolynomial symmetry and integration: converts derivative correlation with a
2-variable (x, a)-polynomial nilsequence on G_{s + 1, b} (total degree <= j - i, x-degree <= s)
into correlation of h itself with a 1-variable step-(s + 1) real nilsequence. -/
def H4 : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
  let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
  ∀ (G : ℕ → ℕ → Mat (s + 1) b) (F1 : Mat (s + 1) b → ℂ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
  (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
  let IsU (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let IsZ (t k : ℕ) (γ : Mat t k) := IsU t k γ ∧ ∀ u v, ∃ z : ℤ, γ u v = z
  let IsP (t k : ℕ) (g : ℕ → Mat t k) := (∀ n, IsU t k (g n)) ∧
    (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
      ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))
  (∀ x a, IsU (s + 1) b (G x a)) →
  (∀ i j : Fin (s + 2), i < j → ∀ p q : Fin b,
    ∃ P : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
      (∀ u v, j.val - i.val < u.val + v.val ∨ s < u.val → P u v = 0) ∧
      ∀ x a : ℕ, G x a (i, p) (j, q) =
        ∑ u, ∑ v, P u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) →
  (∀ X, IsU (s + 1) b X → ‖F1 X‖ ≤ 1) →
  (∀ X γ, IsU (s + 1) b X → IsZ (s + 1) b γ → F1 (X * γ) = F1 X) →
  (∀ X E', IsU (s + 1) b X → IsU (s + 1) b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
    ‖F1 (E' * X) - F1 X‖ ≤ M * d) →
  (∀ a ∈ H, η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 (G x a)‖) →
  let K := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
  let E := C * K ^ D
  exp E < N →
  let b2 := ⌊E⌋₊ + 1
  ∃ (g : ℕ → Mat (s + 1) b2) (F : Mat (s + 1) b2 → ℝ),
    IsP (s + 1) b2 g ∧ (∀ X, IsU (s + 1) b2 X → |F X| ≤ 1) ∧
    (∀ X γ, IsU (s + 1) b2 X → IsZ (s + 1) b2 γ → F (X * γ) = F X) ∧
    (∀ X E', IsU (s + 1) b2 X → IsU (s + 1) b2 E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ exp E * d) ∧
    exp (-E) * N ≤ |∑ x ∈ Icc 1 N, h x * F (g x)|

section

private abbrev MatP (t k : ℕ) :=
  Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ

private def IsUP (t k : ℕ) (A : MatP t k) : Prop :=
  (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)

private def IsZP (t k : ℕ) (γ : MatP t k) : Prop :=
  IsUP t k γ ∧ ∀ u v, ∃ z : ℤ, γ u v = z

private def IsPP (t k : ℕ) (g : ℕ → MatP t k) : Prop :=
  (∀ n, IsUP t k (g n)) ∧
  (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
    ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))

private def CMatP (s b : ℕ) (t : Fin b → Fin b → ℝ) : MatP s b :=
  fun u v => (if u = v then 1 else 0) + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0)

private def TargetAt (s : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ)
    (Fc : MatP s b → ℂ) (ξ : Fin b → Fin b → ℤ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
  (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
  (∀ X, IsUP s b X → ‖Fc X‖ ≤ 1) → (∀ X γ, IsUP s b X → IsZP s b γ → Fc (X * γ) = Fc X) →
  (∀ X E', IsUP s b X → IsUP s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
    ‖Fc (E' * X) - Fc X‖ ≤ M * d) →
  (∀ p q, |(ξ p q : ℝ)| ≤ M) →
  (∀ X, IsUP s b X → ∀ t, Fc (CMatP s b t * X) =
    Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * t p q : ℝ) : ℂ) * Complex.I) * Fc X) →
  (∀ a ∈ H, ∃ g, IsPP s b g ∧
    η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
  let K := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
  let E := C * K ^ D
  exp E < N →
  ∀ bo : ℕ, ⌊E⌋₊ + 1 ≤ bo →
  ∃ (g : ℕ → MatP (s + 1) bo) (F : MatP (s + 1) bo → ℝ),
    IsPP (s + 1) bo g ∧ (∀ X, IsUP (s + 1) bo X → |F X| ≤ 1) ∧
    (∀ X γ, IsUP (s + 1) bo X → IsZP (s + 1) bo γ → F (X * γ) = F X) ∧
    (∀ X E', IsUP (s + 1) bo X → IsUP (s + 1) bo E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ max (exp E) (8 * (((s + 2) * bo : ℝ) ^ (s + 3))) * d) ∧
    exp (-E) * N ≤ |∑ x ∈ Icc 1 N, h x * F (g x)|

private noncomputable def eC (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem eC_zero : eC 0 = 1 := by
  simp [eC]

private theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  dsimp [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by
  dsimp [eC]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem eC_nat_mul (n : ℕ) (x : ℝ) : eC ((n : ℝ) * x) = (eC x) ^ n := by
  dsimp [eC]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem eC_int (z : ℤ) : eC (z : ℝ) = 1 := by
  dsimp [eC]
  rw [Complex.exp_eq_one_iff]
  refine ⟨z, ?_⟩
  push_cast
  ring

private theorem eC_eq_one_iff (x : ℝ) : eC x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  dsimp [eC]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h2piI : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi) Complex.I_ne_zero
    have heq : ((x : ℂ) - (z : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 0 := by
      have hz' : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I =
          (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hz
      have hsub : ((x : ℂ) - (z : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I - (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hsub, hz', sub_self]
    have hxz : (x : ℂ) = (z : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right h2piI)
    exact Complex.ofReal_injective (by simpa using hxz)
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

private theorem sum_eC_range_eq (L : ℕ) (hL : 0 < L) (m : ℤ) :
    ∑ k ∈ range L, eC ((k : ℝ) * (m : ℝ) / (L : ℝ)) =
      if (L : ℤ) ∣ m then (L : ℂ) else 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let ω : ℂ := eC ((m : ℝ) / (L : ℝ))
  have hpow : ∀ k : ℕ, eC ((k : ℝ) * (m : ℝ) / (L : ℝ)) = ω ^ k := by
    intro k
    have h1 : (k : ℝ) * (m : ℝ) / (L : ℝ) = (k : ℝ) * ((m : ℝ) / (L : ℝ)) := by ring
    rw [h1, eC_nat_mul]
  have hsum : ∑ k ∈ range L, eC ((k : ℝ) * (m : ℝ) / (L : ℝ)) = ∑ k ∈ range L, ω ^ k :=
    Finset.sum_congr rfl fun k _ => hpow k
  rw [hsum]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hω : ω = 1 := by
      dsimp [ω]
      have hdiv : (((L : ℤ) * q : ℤ) : ℝ) / (L : ℝ) = (q : ℝ) := by
        push_cast
        field_simp [hLne]
      rw [hdiv, eC_int]
    simp [hω]
  · have hωne : ω ≠ 1 := by
      intro h1
      rw [eC_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hmul : (m : ℝ) = ((L : ℤ) * q : ℤ) := by
        have hq' : (m : ℝ) = (q : ℝ) * (L : ℝ) := (div_eq_iff hLne).mp hq
        push_cast
        linarith
      have hmz : m = (L : ℤ) * q := by exact_mod_cast hmul
      exact hdvd ⟨q, hmz⟩
    have hωL : ω ^ L = 1 := by
      dsimp [ω]
      rw [← eC_nat_mul]
      have hdiv : (L : ℝ) * ((m : ℝ) / (L : ℝ)) = (m : ℝ) := by field_simp [hLne]
      rw [hdiv, eC_int]
    have hgeom : (∑ k ∈ range L, ω ^ k) * (ω - 1) = ω ^ L - 1 := geom_sum_mul ω L
    rw [hωL, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)

private theorem norm_sq_ofReal_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem u2_parseval_cos {N : ℕ} {η δ : ℝ} {h : ℕ → ℝ} {H : Finset ℕ}
    (hN : 3 ≤ N) (hη0 : 0 < η) (hδ0 : 0 < δ)
    (hhbd : ∀ x, |h x| ≤ 1) (hhsupp : ∀ x ∉ Icc 1 N, h x = 0)
    (hHsub : H ⊆ Icc 1 (N - 1)) (hHcard : δ * (N : ℝ) ≤ (H.card : ℝ))
    (hcorr : ∀ a ∈ H, η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a)|) :
    ∃ α β : ℝ,
      Real.sqrt δ * η * (N : ℝ) ≤
        |∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))| := by
  let L : ℕ := 2 * N + 1
  have hLpos_nat : 0 < L := by dsimp [L]; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let hhat (k : ℕ) : ℂ :=
    ∑ x ∈ Icc 1 N, ((h x : ℝ) : ℂ) * eC (-((k : ℝ) * (x : ℝ) / (L : ℝ)))
  have hauto : ∀ a ∈ Icc 1 (N - 1),
      ∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ)) =
        (L : ℂ) * ((∑ y ∈ Icc 1 N, h y * h (y + a) : ℝ) : ℂ) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have haN : a ≤ N - 1 := (mem_Icc.mp ha).2
    have hterm : ∀ k ∈ range L,
        ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ)) =
          ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) *
              eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
      intro k _
      rw [norm_sq_ofReal_eq_mul_star]
      dsimp [hhat]
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, ← eC_neg, neg_neg, Complex.conj_ofReal]
      have hexp : eC (-((k : ℝ) * (x : ℝ) / (L : ℝ))) * eC ((k : ℝ) * (y : ℝ) / (L : ℝ)) *
            eC ((k : ℝ) * (a : ℝ) / (L : ℝ)) =
          eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
        rw [← eC_add, ← eC_add]
        congr 1
        push_cast
        ring
      calc ((h x : ℝ) : ℂ) * eC (-((k : ℝ) * (x : ℝ) / (L : ℝ))) *
              (((h y : ℝ) : ℂ) * eC ((k : ℝ) * (y : ℝ) / (L : ℝ))) *
              eC ((k : ℝ) * (a : ℝ) / (L : ℝ))
          = ((h x * h y : ℝ) : ℂ) *
              (eC (-((k : ℝ) * (x : ℝ) / (L : ℝ))) * eC ((k : ℝ) * (y : ℝ) / (L : ℝ)) *
                eC ((k : ℝ) * (a : ℝ) / (L : ℝ))) := by push_cast; ring
        _ = _ := by rw [hexp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hswap :
        ∑ x ∈ Icc 1 N, ∑ k ∈ range L, ∑ y ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) *
              eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ)) =
        ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) *
              (∑ k ∈ range L, eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ))) := by
      calc _ = ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ k ∈ range L,
                ((h x * h y : ℝ) : ℂ) *
                  eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ∑ k ∈ range L,
                ((h x * h y : ℝ) : ℂ) *
                  eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ)) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ y ∈ Icc 1 N,
        ∑ x ∈ Icc 1 N, ((h x * h y : ℝ) : ℂ) *
            (∑ k ∈ range L, eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ))) =
          (L : ℂ) * ((h y * h (y + a) : ℝ) : ℂ) := by
      intro y hy
      have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
      have hyN : y ≤ N := (mem_Icc.mp hy).2
      have hterm2 : ∀ x ∈ Icc 1 N,
          ((h x * h y : ℝ) : ℂ) *
              (∑ k ∈ range L, eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (L : ℝ))) =
            if x = y + a then (L : ℂ) * ((h x * h y : ℝ) : ℂ) else 0 := by
        intro x hx
        have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
        have hxN : x ≤ N := (mem_Icc.mp hx).2
        rw [sum_eC_range_eq L hLpos_nat]
        have hdvd_iff : (L : ℤ) ∣ ((y : ℤ) - (x : ℤ) + (a : ℤ)) ↔ x = y + a := by
          constructor
          · rintro ⟨q, hq⟩
            have hlo : -((L : ℤ)) < (y : ℤ) - (x : ℤ) + (a : ℤ) := by dsimp [L]; omega
            have hhi : (y : ℤ) - (x : ℤ) + (a : ℤ) < (L : ℤ) := by dsimp [L]; omega
            have hq0 : q = 0 := by
              by_contra hqne
              rcases lt_or_gt_of_ne hqne with hqlt | hqgt
              · have : (L : ℤ) * q ≤ -(L : ℤ) := by nlinarith
                omega
              · have : (L : ℤ) ≤ (L : ℤ) * q := by nlinarith
                omega
            subst hq0
            omega
          · intro hxy
            refine ⟨0, ?_⟩
            omega
        by_cases hxy : x = y + a
        · rw [if_pos (hdvd_iff.mpr hxy), if_pos hxy, mul_comm]
        · rw [if_neg (mt hdvd_iff.mp hxy), if_neg hxy, mul_zero]
      rw [Finset.sum_congr rfl hterm2]
      by_cases hya : y + a ∈ Icc 1 N
      · rw [Finset.sum_ite_eq' (Icc 1 N) (y + a), if_pos hya]
        push_cast; ring
      · rw [Finset.sum_ite_eq' (Icc 1 N) (y + a), if_neg hya, hhsupp (y + a) hya]
        simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    push_cast
    rfl
  have hparseval_a :
      ∑ a ∈ range L, ‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 =
        (L : ℝ) * ∑ k ∈ range L, ‖hhat k‖ ^ 4 := by
    apply Complex.ofReal_injective
    push_cast
    have hstep1 :
        ∑ a ∈ range L, (((‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) *
            eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 : ℝ) : ℂ)) =
        ∑ k1 ∈ range L, ∑ k2 ∈ range L,
            ((‖hhat k1‖ ^ 2 * ‖hhat k2‖ ^ 2 : ℝ) : ℂ) *
              (∑ a ∈ range L, eC ((a : ℝ) * ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) / (L : ℝ))) := by
      have hexp : ∀ a ∈ range L,
          (((‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) *
              eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 : ℝ) : ℂ)) =
          ∑ k1 ∈ range L, ∑ k2 ∈ range L,
              ((‖hhat k1‖ ^ 2 * ‖hhat k2‖ ^ 2 : ℝ) : ℂ) *
                eC ((a : ℝ) * ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
        intro a _
        rw [norm_sq_ofReal_eq_mul_star, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
        rw [map_mul, ← eC_neg, Complex.conj_ofReal]
        have he : eC ((k1 : ℝ) * (a : ℝ) / (L : ℝ)) * eC (-((k2 : ℝ) * (a : ℝ) / (L : ℝ))) =
            eC ((a : ℝ) * ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
          rw [← eC_add]; congr 1; push_cast; ring
        calc ((‖hhat k1‖ ^ 2 : ℝ) : ℂ) * eC ((k1 : ℝ) * (a : ℝ) / (L : ℝ)) *
                (((‖hhat k2‖ ^ 2 : ℝ) : ℂ) * eC (-((k2 : ℝ) * (a : ℝ) / (L : ℝ))))
            = ((‖hhat k1‖ ^ 2 * ‖hhat k2‖ ^ 2 : ℝ) : ℂ) *
                (eC ((k1 : ℝ) * (a : ℝ) / (L : ℝ)) * eC (-((k2 : ℝ) * (a : ℝ) / (L : ℝ)))) := by
                push_cast; ring
          _ = _ := by rw [he]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [← Complex.ofReal_pow]
    rw [hstep1]
    have hdiag : ∀ k1 ∈ range L,
        ∑ k2 ∈ range L,
            ((‖hhat k1‖ ^ 2 * ‖hhat k2‖ ^ 2 : ℝ) : ℂ) *
              (∑ a ∈ range L, eC ((a : ℝ) * ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) / (L : ℝ))) =
          (L : ℂ) * ((‖hhat k1‖ ^ 4 : ℝ) : ℂ) := by
      intro k1 hk1
      have hk1lt : k1 < L := mem_range.mp hk1
      have hterm2 : ∀ k2 ∈ range L,
          ((‖hhat k1‖ ^ 2 * ‖hhat k2‖ ^ 2 : ℝ) : ℂ) *
              (∑ a ∈ range L, eC ((a : ℝ) * ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ)) / (L : ℝ))) =
            if k2 = k1 then (L : ℂ) * ((‖hhat k1‖ ^ 4 : ℝ) : ℂ) else 0 := by
        intro k2 hk2
        have hk2lt : k2 < L := mem_range.mp hk2
        rw [sum_eC_range_eq L hLpos_nat]
        have hdvd_iff : (L : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) ↔ k2 = k1 := by
          constructor
          · rintro ⟨q, hq⟩
            have hq0 : q = 0 := by
              by_contra hqne
              rcases lt_or_gt_of_ne hqne with hqlt | hqgt
              · have : (L : ℤ) * q ≤ -(L : ℤ) := by nlinarith
                omega
              · have : (L : ℤ) ≤ (L : ℤ) * q := by nlinarith
                omega
            subst hq0; omega
          · intro heq; subst heq; exact ⟨0, by omega⟩
        by_cases heq : k2 = k1
        · rw [if_pos (hdvd_iff.mpr heq), if_pos heq, heq]
          push_cast; ring
        · rw [if_neg (mt hdvd_iff.mp heq), if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq' (range L) k1, if_pos hk1]
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
  have hparseval_h :
      ∑ k ∈ range L, ‖hhat k‖ ^ 2 = (L : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have hstep1 :
        ∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) *
              (∑ k ∈ range L, eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ)) / (L : ℝ))) := by
      have hexp : ∀ k ∈ range L,
          ((‖hhat k‖ ^ 2 : ℝ) : ℂ) =
          ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
              ((h x * h y : ℝ) : ℂ) *
                eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
        intro k _
        rw [norm_sq_ofReal_eq_mul_star]
        dsimp [hhat]
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, ← eC_neg, neg_neg, Complex.conj_ofReal]
        have he : eC (-((k : ℝ) * (x : ℝ) / (L : ℝ))) * eC ((k : ℝ) * (y : ℝ) / (L : ℝ)) =
            eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ)) / (L : ℝ)) := by
          rw [← eC_add]; congr 1; push_cast; ring
        calc ((h x : ℝ) : ℂ) * eC (-((k : ℝ) * (x : ℝ) / (L : ℝ))) *
                (((h y : ℝ) : ℂ) * eC ((k : ℝ) * (y : ℝ) / (L : ℝ)))
            = ((h x * h y : ℝ) : ℂ) *
                (eC (-((k : ℝ) * (x : ℝ) / (L : ℝ))) * eC ((k : ℝ) * (y : ℝ) / (L : ℝ))) := by
                push_cast; ring
          _ = _ := by rw [he]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [← Complex.ofReal_pow]
    rw [hstep1]
    have hdiag : ∀ x ∈ Icc 1 N,
        ∑ y ∈ Icc 1 N,
            ((h x * h y : ℝ) : ℂ) *
              (∑ k ∈ range L, eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ)) / (L : ℝ))) =
          (L : ℂ) * (((h x) ^ 2 : ℝ) : ℂ) := by
      intro x hx
      have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
      have hxN : x ≤ N := (mem_Icc.mp hx).2
      have hterm2 : ∀ y ∈ Icc 1 N,
          ((h x * h y : ℝ) : ℂ) *
              (∑ k ∈ range L, eC ((k : ℝ) * ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ)) / (L : ℝ))) =
            if y = x then (L : ℂ) * (((h x) ^ 2 : ℝ) : ℂ) else 0 := by
        intro y hy
        have hy1 : 1 ≤ y := (mem_Icc.mp hy).1
        have hyN : y ≤ N := (mem_Icc.mp hy).2
        rw [sum_eC_range_eq L hLpos_nat]
        have hdvd_iff : (L : ℤ) ∣ ((y : ℤ) - (x : ℤ)) ↔ y = x := by
          constructor
          · rintro ⟨q, hq⟩
            have hq0 : q = 0 := by
              by_contra hqne
              rcases lt_or_gt_of_ne hqne with hqlt | hqgt
              · have : (L : ℤ) * q ≤ -(L : ℤ) := by dsimp [L]; nlinarith
                dsimp [L] at *; omega
              · have : (L : ℤ) ≤ (L : ℤ) * q := by dsimp [L]; nlinarith
                dsimp [L] at *; omega
            subst hq0; omega
          · intro heq; subst heq; exact ⟨0, by omega⟩
        by_cases heq : y = x
        · rw [if_pos (hdvd_iff.mpr heq), if_pos heq, heq]
          push_cast; ring
        · rw [if_neg (mt hdvd_iff.mp heq), if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq' (Icc 1 N) x, if_pos hx]
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
  have hrange_ne : (range L).Nonempty := ⟨0, mem_range.mpr hLpos_nat⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image (range L) (fun k => ‖hhat k‖) hrange_ne
  have hL2_lower :
      (L : ℝ) ^ 2 * δ * η ^ 2 * (N : ℝ) ^ 3 ≤
        (L : ℝ) ^ 2 * ‖hhat k0‖ ^ 2 * (N : ℝ) := by
    have hH_sub_range : H ⊆ range L := by
      intro a ha
      have haN : a ≤ N - 1 := (mem_Icc.mp (hHsub ha)).2
      exact mem_range.mpr (by dsimp [L]; omega)
    have hsum_H :
        (L : ℝ) ^ 2 * δ * η ^ 2 * (N : ℝ) ^ 3 ≤
          ∑ a ∈ H, ‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 := by
      have hterm_ge : ∀ a ∈ H,
          (L : ℝ) ^ 2 * (η * (N : ℝ)) ^ 2 ≤
            ‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 := by
        intro a ha
        rw [hauto a (hHsub ha), norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          mul_pow (L : ℝ)]
        have hsq : (η * (N : ℝ)) ^ 2 ≤ |∑ y ∈ Icc 1 N, h y * h (y + a)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hcorr a ha) 2
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      calc (L : ℝ) ^ 2 * δ * η ^ 2 * (N : ℝ) ^ 3
          = (δ * (N : ℝ)) * ((L : ℝ) ^ 2 * (η * (N : ℝ)) ^ 2) := by ring
        _ ≤ (H.card : ℝ) * ((L : ℝ) ^ 2 * (η * (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hHcard (by positivity)
        _ = ∑ _a ∈ H, ((L : ℝ) ^ 2 * (η * (N : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ H, ‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hsum_le :
        ∑ a ∈ H, ‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 ≤
          ∑ a ∈ range L, ‖∑ k ∈ range L, ((‖hhat k‖ ^ 2 : ℝ) : ℂ) * eC ((k : ℝ) * (a : ℝ) / (L : ℝ))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hH_sub_range (fun _ _ _ => sq_nonneg _)
    have h4_le :
        (L : ℝ) * ∑ k ∈ range L, ‖hhat k‖ ^ 4 ≤
          (L : ℝ) * (‖hhat k0‖ ^ 2 * ∑ k ∈ range L, ‖hhat k‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hLpos.le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkle : ‖hhat k‖ ^ 2 ≤ ‖hhat k0‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hk0_max k hk) 2
      calc ‖hhat k‖ ^ 4 = ‖hhat k‖ ^ 2 * ‖hhat k‖ ^ 2 := by ring
        _ ≤ ‖hhat k0‖ ^ 2 * ‖hhat k‖ ^ 2 := mul_le_mul_of_nonneg_right hkle (sq_nonneg _)
    have hh2_le : ∑ x ∈ Icc 1 N, (h x) ^ 2 ≤ (N : ℝ) := by
      calc ∑ x ∈ Icc 1 N, (h x) ^ 2
          ≤ ∑ _x ∈ Icc 1 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hx := hhbd x
              rw [← sq_abs]
              nlinarith [abs_nonneg (h x)]
        _ = (N : ℝ) := by simp
    have hfinal_ub :
        (L : ℝ) * (‖hhat k0‖ ^ 2 * ∑ k ∈ range L, ‖hhat k‖ ^ 2) ≤
          (L : ℝ) ^ 2 * ‖hhat k0‖ ^ 2 * (N : ℝ) := by
      rw [hparseval_h]
      have h1 : ‖hhat k0‖ ^ 2 * ((L : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2) ≤
          ‖hhat k0‖ ^ 2 * ((L : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh2_le hLpos.le) (sq_nonneg _)
      calc (L : ℝ) * (‖hhat k0‖ ^ 2 * ((L : ℝ) * ∑ x ∈ Icc 1 N, (h x) ^ 2))
          ≤ (L : ℝ) * (‖hhat k0‖ ^ 2 * ((L : ℝ) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hLpos.le
        _ = (L : ℝ) ^ 2 * ‖hhat k0‖ ^ 2 * (N : ℝ) := by ring
    exact hsum_H.trans (hsum_le.trans (hparseval_a.le.trans (h4_le.trans hfinal_ub)))
  have hsq_bound : (Real.sqrt δ * η * (N : ℝ)) ^ 2 ≤ ‖hhat k0‖ ^ 2 := by
    have hfac_pos : (0 : ℝ) < (L : ℝ) ^ 2 * (N : ℝ) := by positivity
    have hmul : (L : ℝ) ^ 2 * (N : ℝ) * (Real.sqrt δ * η * (N : ℝ)) ^ 2 ≤
        (L : ℝ) ^ 2 * (N : ℝ) * ‖hhat k0‖ ^ 2 := by
      have hsqd : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
      calc (L : ℝ) ^ 2 * (N : ℝ) * (Real.sqrt δ * η * (N : ℝ)) ^ 2
          = (L : ℝ) ^ 2 * (Real.sqrt δ) ^ 2 * η ^ 2 * (N : ℝ) ^ 3 := by ring
        _ = (L : ℝ) ^ 2 * δ * η ^ 2 * (N : ℝ) ^ 3 := by rw [hsqd]
        _ ≤ (L : ℝ) ^ 2 * ‖hhat k0‖ ^ 2 * (N : ℝ) := hL2_lower
        _ = (L : ℝ) ^ 2 * (N : ℝ) * ‖hhat k0‖ ^ 2 := by ring
    exact le_of_mul_le_mul_left hmul hfac_pos
  have hnorm_ge : Real.sqrt δ * η * (N : ℝ) ≤ ‖hhat k0‖ := by
    have hlhs : 0 ≤ Real.sqrt δ * η * (N : ℝ) := by positivity
    nlinarith [norm_nonneg (hhat k0)]
  have hpos_k0 : 0 < ‖hhat k0‖ := lt_of_lt_of_le (by positivity) hnorm_ge
  let u : ℂ := (starRingEnd ℂ) (hhat k0) / ((‖hhat k0‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_k0,
      div_self (ne_of_gt hpos_k0)]
  let θ : ℝ := Complex.arg u
  have hu_exp : u = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  let α : ℝ := -((k0 : ℝ) / (L : ℝ))
  let β : ℝ := θ / (2 * Real.pi)
  refine ⟨α, β, ?_⟩
  have hre : (u * hhat k0).re = ‖hhat k0‖ := by
    have hmul : u * hhat k0 = ((‖hhat k0‖ : ℝ) : ℂ) := by
      dsimp [u]
      have hne : ((‖hhat k0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_k0)
      rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (hhat k0)), ← norm_sq_ofReal_eq_mul_star]
      have hsq : ((‖hhat k0‖ ^ 2 : ℝ) : ℂ) = ((‖hhat k0‖ : ℝ) : ℂ) * ((‖hhat k0‖ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq, mul_div_cancel_right₀ _ hne]
    rw [hmul, Complex.ofReal_re]
  have hsum_re :
      (u * hhat k0).re = ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β)) := by
    dsimp [hhat]
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hexp_eq : u * eC (-((k0 : ℝ) * (x : ℝ) / (L : ℝ))) =
        Complex.exp (((2 * Real.pi * (α * (x : ℝ) + β) : ℝ) : ℂ) * Complex.I) := by
      rw [hu_exp]
      dsimp [eC]
      rw [← Complex.exp_add]
      congr 1
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hreal : θ + 2 * Real.pi * (-((k0 : ℝ) * (x : ℝ) / (L : ℝ))) =
          2 * Real.pi * (α * (x : ℝ) + β) := by
        dsimp [α, β]
        field_simp [h2pi, ne_of_gt hLpos]
        ring
      calc (θ : ℂ) * Complex.I + ((2 * Real.pi * -((k0 : ℝ) * (x : ℝ) / (L : ℝ)) : ℝ) : ℂ) * Complex.I
          = (((θ + 2 * Real.pi * -((k0 : ℝ) * (x : ℝ) / (L : ℝ)) : ℝ) : ℂ)) * Complex.I := by
              push_cast; ring
        _ = ((2 * Real.pi * (α * (x : ℝ) + β) : ℝ) : ℂ) * Complex.I := by rw [hreal]
    have hprod : u * (((h x : ℝ) : ℂ) * eC (-((k0 : ℝ) * (x : ℝ) / (L : ℝ)))) =
        ((h x : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (α * (x : ℝ) + β) : ℝ) : ℂ) * Complex.I) := by
      rw [← hexp_eq]; ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  calc Real.sqrt δ * η * (N : ℝ) ≤ ‖hhat k0‖ := hnorm_ge
    _ = (u * hhat k0).re := hre.symm
    _ = ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β)) := hsum_re
    _ ≤ |∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))| := le_abs_self _

private theorem unitri_mul_entry_zero_one {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    {A B : MatP t k} (hA : IsUP t k A) (hB : IsUP t k B) :
    let i0 : Fin (t + 1) := ⟨0, by omega⟩
    let i1 : Fin (t + 1) := ⟨1, by omega⟩
    let p0 : Fin k := ⟨0, by omega⟩
    (A * B) (i0, p0) (i1, p0) = A (i0, p0) (i1, p0) + B (i0, p0) (i1, p0) := by
  intro i0 i1 p0
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum_m : ∀ m : Fin (t + 1), m ≠ i0 → m ≠ i1 →
      ∑ q : Fin k, A (i0, p0) (m, q) * B (m, q) (i1, p0) = 0 := by
    intro m hm0 hm1
    apply Finset.sum_eq_zero
    intro q _
    have hgt : i1 < m := by
      have h0 : m.val ≠ 0 := fun h => hm0 (Fin.ext h)
      have h1 : m.val ≠ 1 := fun h => hm1 (Fin.ext h)
      change 1 < m.val
      omega
    rw [hB.1 m i1 q p0 hgt, mul_zero]
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  rw [Finset.sum_eq_add i0 i1 hne (fun m _ hm => hsum_m m hm.1 hm.2) (by simp) (by simp)]
  have h0 : ∑ q : Fin k, A (i0, p0) (i0, q) * B (i0, q) (i1, p0) = B (i0, p0) (i1, p0) := by
    calc ∑ q : Fin k, A (i0, p0) (i0, q) * B (i0, q) (i1, p0)
        = ∑ q : Fin k, (if p0 = q then (1 : ℝ) else 0) * B (i0, q) (i1, p0) := by
            refine Finset.sum_congr rfl fun q _ => by rw [hA.2 i0 p0 q]
      _ = ∑ q : Fin k, (if q = p0 then B (i0, q) (i1, p0) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q = p0
            · subst hq; simp
            · have hq' : p0 ≠ q := Ne.symm hq
              simp [hq, hq']
      _ = B (i0, p0) (i1, p0) := by simp
  have h1 : ∑ q : Fin k, A (i0, p0) (i1, q) * B (i1, q) (i1, p0) = A (i0, p0) (i1, p0) := by
    calc ∑ q : Fin k, A (i0, p0) (i1, q) * B (i1, q) (i1, p0)
        = ∑ q : Fin k, A (i0, p0) (i1, q) * (if q = p0 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun q _ => by rw [hB.2 i1 q p0]
      _ = ∑ q : Fin k, (if q = p0 then A (i0, p0) (i1, q) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q = p0
            · subst hq; simp
            · simp [hq]
      _ = A (i0, p0) (i1, p0) := by simp
  rw [h0, h1, add_comm]

private theorem cos_linear_nil {t k : ℕ} {L : ℝ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hL : 2 * Real.pi ≤ L) (α β : ℝ) :
    ∃ (g : ℕ → MatP t k) (F : MatP t k → ℝ),
      IsPP t k g ∧ (∀ X, IsUP t k X → |F X| ≤ 1) ∧
      (∀ X γ, IsUP t k X → IsZP t k γ → F (X * γ) = F X) ∧
      (∀ X E', IsUP t k X → IsUP t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
        |F (E' * X) - F X| ≤ L * d) ∧
      ∀ n : ℕ, F (g n) = Real.cos (2 * Real.pi * (α * (n : ℝ) + β)) := by
  let i0 : Fin (t + 1) := ⟨0, by omega⟩
  let i1 : Fin (t + 1) := ⟨1, by omega⟩
  let p0 : Fin k := ⟨0, by omega⟩
  let g : ℕ → MatP t k :=
    fun n u v =>
      if u.1 = v.1 then (if u.2 = v.2 then 1 else 0)
      else if u = (i0, p0) ∧ v = (i1, p0) then α * (n : ℝ) + β
      else 0
  let F : MatP t k → ℝ :=
    fun X => Real.cos (2 * Real.pi * X (i0, p0) (i1, p0))
  refine ⟨g, F, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro i j p q hji
      have hne : i ≠ j := ne_of_gt hji
      have hne01 : ¬((i, p) = (i0, p0) ∧ (j, q) = (i1, p0)) := by
        rintro ⟨h1, h2⟩
        have hi : i = i0 := congrArg Prod.fst h1
        have hj : j = i1 := congrArg Prod.fst h2
        subst hi; subst hj
        exact not_lt_of_ge (show (0 : ℕ) ≤ 1 by omega) hji
      dsimp only [g]
      rw [if_neg hne, if_neg hne01]
    · intro i p q
      simp [g]
  · intro i j hij p q
    by_cases hmatch : (i, p) = (i0, p0) ∧ (j, q) = (i1, p0)
    · refine ⟨Polynomial.C β + Polynomial.C α * Polynomial.X, ?_, ?_⟩
      · have hdeg1 : (Polynomial.C β + Polynomial.C α * Polynomial.X).natDegree ≤ 1 := by
          calc (Polynomial.C β + Polynomial.C α * Polynomial.X).natDegree
              ≤ max (Polynomial.C β).natDegree (Polynomial.C α * Polynomial.X).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ max 0 1 := by
                apply max_le_max (by simp)
                calc (Polynomial.C α * Polynomial.X).natDegree
                    ≤ (Polynomial.C α).natDegree + Polynomial.X.natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 0 + 1 := by simp
                  _ = 1 := by norm_num
            _ = 1 := by norm_num
        have hji_val : 1 ≤ j.val - i.val := by
          have : i.val < j.val := hij
          omega
        exact hdeg1.trans hji_val
      · intro n
        have hne : i ≠ j := ne_of_lt hij
        dsimp only [g]
        rw [if_neg hne, if_pos hmatch]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
    · refine ⟨0, by simp, fun n => ?_⟩
      have hne : i ≠ j := ne_of_lt hij
      dsimp only [g]
      rw [if_neg hne, if_neg hmatch]
      simp
  · intro X _
    exact Real.abs_cos_le_one _
  · intro X γ hX hγ
    dsimp [F]
    rw [unitri_mul_entry_zero_one ht hk hX hγ.1]
    obtain ⟨z, hz⟩ := hγ.2 (i0, p0) (i1, p0)
    rw [hz, mul_add]
    have hper : 2 * Real.pi * X (i0, p0) (i1, p0) + 2 * Real.pi * (z : ℝ) =
        2 * Real.pi * X (i0, p0) (i1, p0) + (z : ℝ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  · intro X E hX hE d hd hEbd
    dsimp [F]
    rw [unitri_mul_entry_zero_one ht hk hE hX]
    have hne : (i0, p0) ≠ (i1, p0) := by
      intro h
      have := congrArg (fun x => x.1.val) h
      simp [i0, i1] at this
    have hEentry : E (i0, p0) (i1, p0) = (E - 1) (i0, p0) (i1, p0) := by
      simp [Matrix.sub_apply, hne]
    have hdiff : |2 * Real.pi * (E (i0, p0) (i1, p0) + X (i0, p0) (i1, p0)) -
        2 * Real.pi * X (i0, p0) (i1, p0)| =
        2 * Real.pi * |(E - 1) (i0, p0) (i1, p0)| := by
      have : 2 * Real.pi * (E (i0, p0) (i1, p0) + X (i0, p0) (i1, p0)) -
          2 * Real.pi * X (i0, p0) (i1, p0) =
          (2 * Real.pi) * (E - 1) (i0, p0) (i1, p0) := by
        rw [← hEentry]; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
    calc |Real.cos (2 * Real.pi * (E (i0, p0) (i1, p0) + X (i0, p0) (i1, p0))) -
            Real.cos (2 * Real.pi * X (i0, p0) (i1, p0))|
        ≤ |2 * Real.pi * (E (i0, p0) (i1, p0) + X (i0, p0) (i1, p0)) -
            2 * Real.pi * X (i0, p0) (i1, p0)| := Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |(E - 1) (i0, p0) (i1, p0)| := hdiff
      _ ≤ 2 * Real.pi * d := mul_le_mul_of_nonneg_left (hEbd _ _) (by positivity)
      _ ≤ L * d := mul_le_mul_of_nonneg_right hL hd
  · intro n
    have hne : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    simp [F, g, hne]

private theorem two_pi_le_exp_three : 2 * Real.pi ≤ Real.exp 3 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

private theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  exact h2

private theorem log_inv_exp_neg (x : ℝ) : Real.log (1 / Real.exp (-x)) = x := by
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

private theorem poly_le_exp_of_large {m : ℕ} {E : ℝ}
    (hE1 : 1 ≤ E)
    (hEbig : 8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * ((m + 3).factorial : ℝ) ≤ E) :
    8 * (((m + 1 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 2) ≤ Real.exp E := by
  have hE0 : 0 ≤ E := by linarith
  have hfloor : ((⌊E⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * E := by
    push_cast
    have hf : (⌊E⌋₊ : ℝ) ≤ E := Nat.floor_le hE0
    linarith
  have hbase : ((m + 1 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ) ≤
      (2 * ((m + 1 : ℕ) : ℝ)) * E := by
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hpow : (((m + 1 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 2) ≤
      ((2 * ((m + 1 : ℕ) : ℝ)) * E) ^ (m + 2) :=
    pow_le_pow_left₀ (by positivity) hbase (m + 2)
  have hfact_pos : (0 : ℝ) < ((m + 3).factorial : ℝ) := by positivity
  have htaylor : E ^ (m + 3) / ((m + 3).factorial : ℝ) ≤ Real.exp E :=
    Real.pow_div_factorial_le_exp E hE0 (m + 3)
  have hstep : 8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * E ^ (m + 2) ≤
      E ^ (m + 3) / ((m + 3).factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    calc 8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * E ^ (m + 2) * ((m + 3).factorial : ℝ)
        = (8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * ((m + 3).factorial : ℝ)) * E ^ (m + 2) := by
          ring
      _ ≤ E * E ^ (m + 2) := mul_le_mul_of_nonneg_right hEbig (by positivity)
      _ = E ^ (m + 3) := by ring
  calc 8 * (((m + 1 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 2)
      ≤ 8 * ((2 * ((m + 1 : ℕ) : ℝ)) * E) ^ (m + 2) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * E ^ (m + 2) := by rw [mul_pow]; ring
    _ ≤ E ^ (m + 3) / ((m + 3).factorial : ℝ) := hstep
    _ ≤ Real.exp E := htaylor

private theorem isU_one_P (s b : ℕ) : IsUP s b 1 := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
    simp [hne]
  · intro i p q
    simp [Matrix.one_apply]

private theorem s1_eq_cmat_mul_one {b : ℕ} {X : MatP 1 b} (hX : IsUP 1 b X) :
    X = CMatP 1 b (fun p q => X (⟨0, by omega⟩, p) (⟨1, by omega⟩, q)) * 1 := by
  rw [mul_one]
  ext ⟨i, p⟩ ⟨j, q⟩
  fin_cases i <;> fin_cases j
  · simp [CMatP, hX.2]
  · simp [CMatP]
  · simp [CMatP]
    exact hX.1 1 0 p q (by decide)
  · simp [CMatP, hX.2]

private theorem nonzero_branch (h2 : H2) (h3 : H3) (h4 : H4) (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 1 ≤ D ∧ 8 ≤ C ∧
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ)
      (Fc : MatP s b → ℂ) (ξ : Fin b → Fin b → ℤ),
    3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
    (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
    (∀ X, IsUP s b X → ‖Fc X‖ ≤ 1) → (∀ X γ, IsUP s b X → IsZP s b γ → Fc (X * γ) = Fc X) →
    (∀ X E', IsUP s b X → IsUP s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      ‖Fc (E' * X) - Fc X‖ ≤ M * d) →
    (∀ p q, |(ξ p q : ℝ)| ≤ M) →
    (∃ p q, ξ p q ≠ 0) →
    (∀ X, IsUP s b X → ∀ t, Fc (CMatP s b t * X) =
      Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * t p q : ℝ) : ℂ) * Complex.I) * Fc X) →
    (∀ a ∈ H, ∃ g, IsPP s b g ∧
      η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
    let K := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
    let E := C * K ^ D
    exp E < N →
    ∀ bo : ℕ, ⌊E⌋₊ + 1 ≤ bo →
    ∃ (g : ℕ → MatP (s + 1) bo) (F : MatP (s + 1) bo → ℝ),
      IsPP (s + 1) bo g ∧ (∀ X, IsUP (s + 1) bo X → |F X| ≤ 1) ∧
      (∀ X γ, IsUP (s + 1) bo X → IsZP (s + 1) bo γ → F (X * γ) = F X) ∧
      (∀ X E', IsUP (s + 1) bo X → IsUP (s + 1) bo E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
        |F (E' * X) - F X| ≤ max (exp E) (8 * (((s + 2) * bo : ℝ) ^ (s + 3))) * d) ∧
      exp (-E) * N ≤ |∑ x ∈ Icc 1 N, h x * F (g x)| := by
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  obtain ⟨C3, hC3, D3, hspec3⟩ := h3 s hs
  obtain ⟨C4, hC4, D4, hspec4⟩ := h4 s hs
  let P1 : ℕ := max D3 1
  let A1 : ℝ := 4 * C3 + 2
  let D : ℕ := max (max D3 (P1 * D4)) 1
  let C : ℝ := max C3 (C4 * A1 ^ D4 + 2) + 8
  have hA1pos : 0 < A1 := by dsimp [A1]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hDge1 : 1 ≤ D := le_max_right _ _
  have hCge8 : 8 ≤ C := by
    have hnn : 0 ≤ max C3 (C4 * A1 ^ D4 + 2) := le_max_of_le_left hC3.le
    dsimp [C]; linarith
  refine ⟨C, hCpos, D, hDge1, hCge8, ?_⟩
  intro N b M η δ h H Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
    hFbd hFgam hFlip hξbd hξne hFcent hcorr K E hNbig bo hbo
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK1 : 1 ≤ K := by
    have h1 : 0 ≤ log M := Real.log_nonneg hM
    have h2 : 0 ≤ log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
    have h3 : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
    dsimp [K]; linarith
  let E3 : ℝ := C3 * K ^ D3
  have hE3_nn : 0 ≤ E3 := by dsimp [E3]; positivity
  have hE3_le_E : E3 ≤ E := by
    have hC3_le : C3 ≤ C := by
      have h1 : C3 ≤ max C3 (C4 * A1 ^ D4 + 2) := le_max_left _ _
      dsimp [C]; linarith
    have hKD3 : K ^ D3 ≤ K ^ D := pow_le_pow_right₀ hK1 ((le_max_left _ _).trans (le_max_left _ _))
    exact mul_le_mul hC3_le hKD3 (pow_nonneg (by linarith) _) hCpos.le
  have hNbig3 : exp E3 < (N : ℝ) := (Real.exp_le_exp.mpr hE3_le_E).trans_lt hNbig
  have hcorr3 : ∀ a ∈ H, ∃ g : ℕ → MatP s b, (∀ n, IsUP s b (g n)) ∧
      (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
        ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ)) ∧
      η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖ := by
    intro a ha
    obtain ⟨g, ⟨hg1, hg2⟩, hgc⟩ := hcorr a ha
    exact ⟨g, hg1, hg2, hgc⟩
  obtain ⟨G, F1, H1s, hGU, hGpoly, ⟨hF1bd, hF1gam, hF1lip⟩, hH1sub, hH1card, hH1corr⟩ :=
    hspec3 N b M η δ h H Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
      ⟨hFbd, fun X γ hX hγ hγz => hFgam X γ hX ⟨hγ, hγz⟩, hFlip⟩ hξbd hξne hFcent hcorr3 hNbig3
  let b1 : ℕ := ⌊E3⌋₊ + 1
  let M1 : ℝ := exp E3
  let η1 : ℝ := exp (-E3)
  let δ1 : ℝ := exp (-E3)
  have hb1 : 1 ≤ b1 := by dsimp [b1]; omega
  have hM1 : 1 ≤ M1 := Real.one_le_exp hE3_nn
  have hη1_pos : 0 < η1 := Real.exp_pos _
  have hη1_le1 : η1 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ1_pos : 0 < δ1 := Real.exp_pos _
  have hδ1_le1 : δ1 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let K1 : ℝ := (b1 : ℝ) + log M1 + log (1 / η1) + log (1 / δ1) + 1
  have hK1_le : K1 ≤ A1 * K ^ P1 := by
    have hb1_le : (b1 : ℝ) ≤ E3 + 1 := by
      dsimp [b1]; push_cast; linarith [Nat.floor_le hE3_nn]
    have hlogM1 : log M1 = E3 := Real.log_exp _
    have hlogη1 : log (1 / η1) = E3 := log_inv_exp_neg _
    have hlogδ1 : log (1 / δ1) = E3 := log_inv_exp_neg _
    have hKP1 : K ^ D3 ≤ K ^ P1 := pow_le_pow_right₀ hK1 (le_max_left _ _)
    have h1P1 : (1 : ℝ) ≤ K ^ P1 := one_le_pow₀ hK1
    have hE3_P1 : E3 ≤ C3 * K ^ P1 := mul_le_mul_of_nonneg_left hKP1 hC3.le
    have hK1_eq : K1 = (b1 : ℝ) + E3 + E3 + E3 + 1 := by
      dsimp [K1]; linarith [hlogM1, hlogη1, hlogδ1]
    rw [hK1_eq]
    dsimp [A1]
    nlinarith
  have hK1_nn : 0 ≤ K1 := by
    have h1 : 0 ≤ log M1 := Real.log_nonneg hM1
    have h2 : 0 ≤ log (1 / η1) := Real.log_nonneg ((one_le_div hη1_pos).mpr hη1_le1)
    have h3 : 0 ≤ log (1 / δ1) := Real.log_nonneg ((one_le_div hδ1_pos).mpr hδ1_le1)
    have hb10 : (0 : ℝ) ≤ (b1 : ℝ) := by positivity
    dsimp [K1]; linarith
  let E4 : ℝ := C4 * K1 ^ D4
  have hE4_nn : 0 ≤ E4 := mul_nonneg hC4.le (pow_nonneg hK1_nn D4)
  have hE4_add2_le : E4 + 2 ≤ E := by
    have hpow1 : K1 ^ D4 ≤ (A1 * K ^ P1) ^ D4 := pow_le_pow_left₀ hK1_nn hK1_le D4
    have hpow2 : K ^ (P1 * D4) ≤ K ^ D :=
      pow_le_pow_right₀ hK1 ((le_max_right _ _).trans (le_max_left _ _))
    have h1D : (1 : ℝ) ≤ K ^ D := one_le_pow₀ hK1
    have hC_ge : C4 * A1 ^ D4 + 2 ≤ C := by
      have h1 : C4 * A1 ^ D4 + 2 ≤ max C3 (C4 * A1 ^ D4 + 2) := le_max_right _ _
      dsimp [C]; linarith
    calc E4 + 2 ≤ C4 * (A1 * K ^ P1) ^ D4 + 2 := by
            linarith [mul_le_mul_of_nonneg_left hpow1 hC4.le]
      _ = C4 * A1 ^ D4 * K ^ (P1 * D4) + 2 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C4 * A1 ^ D4 * K ^ D + 2 * K ^ D := by
            nlinarith [mul_le_mul_of_nonneg_left hpow2 (show (0 : ℝ) ≤ C4 * A1 ^ D4 by positivity)]
      _ = (C4 * A1 ^ D4 + 2) * K ^ D := by ring
      _ ≤ C * K ^ D := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  have hNbig4 : exp E4 < (N : ℝ) := (Real.exp_le_exp.mpr (by linarith)).trans_lt hNbig
  obtain ⟨g4, F4, hg4, hF4bd, hF4gam, hF4lip, hF4corr⟩ :=
    hspec4 N b1 M1 η1 δ1 h H1s G F1 hN hb1 hM1 hη1_pos hη1_le1 hδ1_pos hδ1_le1
      hhbd hhsupp (hH1sub.trans hHsub) hH1card hGU hGpoly hF1bd
      (fun X γ hX hγ => hF1gam X γ hX hγ.1 hγ.2) hF1lip hH1corr hNbig4
  let b2 : ℕ := ⌊E4⌋₊ + 1
  have hb2_le_bo : b2 ≤ bo := by
    have hfl : ⌊E4⌋₊ ≤ ⌊E⌋₊ := Nat.floor_mono (by linarith)
    dsimp [b2]; omega
  have h4M2 : 4 * exp E4 ≤ exp E := by
    calc 4 * exp E4 ≤ exp 2 * exp E4 := mul_le_mul_of_nonneg_right four_le_exp_two (Real.exp_pos _).le
      _ = exp (E4 + 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ exp E := Real.exp_le_exp.mpr hE4_add2_le
  have hM2_le :
      max (4 * exp E4) (8 * ((((s + 1 : ℕ) : ℝ) + 1) * (bo : ℝ)) ^ (s + 1 + 2)) ≤
        max (exp E) (8 * ((((s : ℝ) + 2) * (bo : ℝ)) ^ (s + 3))) := by
    apply max_le (h4M2.trans (le_max_left _ _))
    have heq : (8 : ℝ) * ((((s + 1 : ℕ) : ℝ) + 1) * (bo : ℝ)) ^ (s + 1 + 2) =
        8 * ((((s : ℝ) + 2) * (bo : ℝ)) ^ (s + 3)) := by push_cast; ring
    rw [heq]
    exact le_max_right _ _
  obtain ⟨g', F', hg', hF'bd, hF'gam, hF'lip, hF'eq⟩ :=
    h2 (s + 1) (s + 1) b2 bo (exp E4) (max (exp E) (8 * ((((s : ℝ) + 2) * (bo : ℝ)) ^ (s + 3))))
      (by omega) le_rfl (by dsimp [b2]; omega) hb2_le_bo (Real.one_le_exp hE4_nn) hM2_le
      g4 F4 hg4 hF4bd hF4gam hF4lip
  refine ⟨g', F', hg', hF'bd, hF'gam, ?_, ?_⟩
  · intro X E' hX hE' d hd hEbd
    exact hF'lip X E' hX hE' d hd hEbd
  have hsum_eq : ∑ x ∈ Icc 1 N, h x * F' (g' x) = ∑ x ∈ Icc 1 N, h x * F4 (g4 x) :=
    Finset.sum_congr rfl fun x _ => by rw [hF'eq x]
  rw [hsum_eq]
  have hexp_le : exp (-E) ≤ exp (-E4) := Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right hexp_le hNpos.le).trans hF4corr

private theorem targetAt_one (h2 : H2) (h3 : H3) (h4 : H4) : TargetAt 1 := by
  obtain ⟨Cnz, hCnz, Dnz, hDnz1, hCnz8, hnz⟩ := nonzero_branch h2 h3 h4 1 le_rfl
  refine ⟨Cnz, hCnz, Dnz, ?_⟩
  intro N b M η δ h H Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
    hFbd hFgam hFlip hξbd hFcent hcorr K E hNbig bo hbo
  by_cases hξ : ∃ p q, ξ p q ≠ 0
  · exact hnz N b M η δ h H Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
      hFbd hFgam hFlip hξbd hξ hFcent hcorr hNbig bo hbo
  · push Not at hξ
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hK1 : 1 ≤ K := by
      have h1 : 0 ≤ log M := Real.log_nonneg hM
      have h2' : 0 ≤ log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
      have h3' : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      dsimp [K]; linarith
    have hEge8 : 8 ≤ E := by
      have hKD : (1 : ℝ) ≤ K ^ Dnz := one_le_pow₀ hK1
      calc (8 : ℝ) ≤ Cnz := hCnz8
        _ = Cnz * 1 := (mul_one Cnz).symm
        _ ≤ Cnz * K ^ Dnz := mul_le_mul_of_nonneg_left hKD hCnz.le
    have hFc_const : ∀ X, IsUP 1 b X → Fc X = Fc 1 := by
      intro X hX
      rw [s1_eq_cmat_mul_one hX, hFcent 1 (isU_one_P 1 b)]
      simp [hξ]
    have hcorr_real : ∀ a ∈ H, η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a)| := by
      intro a ha
      obtain ⟨ga, hga, hga_corr⟩ := hcorr a ha
      have hrew : ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (ga x) =
          ((∑ x ∈ Icc 1 N, h x * h (x + a) : ℝ) : ℂ) * Fc 1 := by
        have h1 : ∀ x ∈ Icc 1 N,
            ((h x * h (x + a) : ℝ) : ℂ) * Fc (ga x) =
              ((h x * h (x + a) : ℝ) : ℂ) * Fc 1 := fun x _ => by rw [hFc_const (ga x) (hga.1 x)]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        push_cast; rfl
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hga_corr
      have hFc1 : ‖Fc 1‖ ≤ 1 := hFbd 1 (isU_one_P 1 b)
      have hle : |∑ x ∈ Icc 1 N, h x * h (x + a)| * ‖Fc 1‖ ≤
          |∑ x ∈ Icc 1 N, h x * h (x + a)| := by
        simpa using mul_le_mul_of_nonneg_left hFc1 (abs_nonneg _)
      exact hga_corr.trans hle
    obtain ⟨α, β, hcos⟩ :=
      u2_parseval_cos hN hη0 hδ0 hhbd hhsupp hHsub hHcard hcorr_real
    have h2pi_le : 2 * Real.pi ≤ max (exp E) (8 * ((((1 : ℕ) + 2) * bo : ℝ) ^ (1 + 3))) := by
      exact (two_pi_le_exp_three.trans (Real.exp_le_exp.mpr (by linarith))).trans (le_max_left _ _)
    obtain ⟨g, F, hg, hFbd', hFgam', hFlip', hFeq⟩ :=
      cos_linear_nil (t := 2) (k := bo) (by omega) (by omega) h2pi_le α β
    refine ⟨g, F, hg, hFbd', hFgam', ?_, ?_⟩
    · intro X E' hX hE' d hd hEbd
      simpa only [Nat.cast_one] using hFlip' X E' hX hE' d hd hEbd
    have hsum_eq : ∑ x ∈ Icc 1 N, h x * F (g x) =
        ∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β)) :=
      Finset.sum_congr rfl fun x _ => by rw [hFeq x]
    rw [hsum_eq]
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      have h1 : δ * δ ≤ δ := by
        simpa using mul_le_mul_of_nonneg_left hδ1 hδ0.le
      calc δ = Real.sqrt (δ * δ) := (Real.sqrt_mul_self hδ0.le).symm
        _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1
    have hlog_sum : log (1 / η) + log (1 / δ) ≤ E := by
      have hK_le_E : K ≤ E := by
        have hK_pow : K ≤ K ^ Dnz := by
          calc K = K ^ 1 := (pow_one K).symm
            _ ≤ K ^ Dnz := pow_le_pow_right₀ hK1 hDnz1
        have h1C : (1 : ℝ) ≤ Cnz := by linarith
        calc K ≤ 1 * K ^ Dnz := by linarith
          _ ≤ Cnz * K ^ Dnz := mul_le_mul_of_nonneg_right h1C (by positivity)
      have h1 : 0 ≤ log M := Real.log_nonneg hM
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      dsimp [K] at hK_le_E
      linarith
    have hexp_le : exp (-E) ≤ Real.sqrt δ * η := by
      have hδη : exp (-(log (1 / η) + log (1 / δ))) = δ * η := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (one_div_pos.mpr hη0), Real.exp_log (one_div_pos.mpr hδ0)]
        field_simp [ne_of_gt hη0, ne_of_gt hδ0]
      calc exp (-E) ≤ exp (-(log (1 / η) + log (1 / δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = δ * η := hδη
        _ ≤ Real.sqrt δ * η := mul_le_mul_of_nonneg_right hδ_le_sqrt hη0.le
    exact (mul_le_mul_of_nonneg_right hexp_le hNpos.le).trans hcos

private theorem targetAt_succ (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (s : ℕ) (hs : 1 ≤ s) (ih : TargetAt s) : TargetAt (s + 1) := by
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨Cnz, hCnz, Dnz, hDnz1, hCnz8, hnz⟩ := nonzero_branch h2 h3 h4 (s + 1) (by omega)
  obtain ⟨C1, hC1, D1, hspec1⟩ := h1 (s + 1) (by omega)
  obtain ⟨Cih, hCih, Dih, hspecih⟩ := ih
  let P1 : ℕ := max D1 1
  let A1 : ℝ := 3 * C1 + 3
  let Cpoly : ℝ := 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) + 1
  let D : ℕ := max Dnz (max (P1 * Dih) 1)
  let C : ℝ := max Cnz (Cih * A1 ^ Dih + Cpoly + 2) + 8
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hCpoly_ge1 : 1 ≤ Cpoly := by
    have hnn : 0 ≤ 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) := by positivity
    dsimp [Cpoly]; linarith
  refine ⟨C, hCpos, D, ?_⟩
  intro N b M η δ h H Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
    hFbd hFgam hFlip hξbd hFcent hcorr K E hNbig bo hbo
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK1 : 1 ≤ K := by
    have h1' : 0 ≤ log M := Real.log_nonneg hM
    have h2' : 0 ≤ log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
    have h3' : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
    dsimp [K]; linarith
  by_cases hξ : ∃ p q, ξ p q ≠ 0
  · let Enz : ℝ := Cnz * K ^ Dnz
    have hEnz_le : Enz ≤ E := by
      have hC_ge : Cnz ≤ C := by
        have h1' : Cnz ≤ max Cnz (Cih * A1 ^ Dih + Cpoly + 2) := le_max_left _ _
        dsimp [C]; linarith
      have hKD : K ^ Dnz ≤ K ^ D := pow_le_pow_right₀ hK1 (le_max_left _ _)
      exact mul_le_mul hC_ge hKD (pow_nonneg (by linarith) _) hCpos.le
    have hNbig_nz : exp Enz < (N : ℝ) := (Real.exp_le_exp.mpr hEnz_le).trans_lt hNbig
    have hbo_nz : ⌊Enz⌋₊ + 1 ≤ bo := by
      have hfl : ⌊Enz⌋₊ ≤ ⌊E⌋₊ := Nat.floor_mono hEnz_le
      omega
    obtain ⟨g, F, hg, hFbd', hFgam', hFlip', hFcorr⟩ :=
      hnz N b M η δ h H Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
        hFbd hFgam hFlip hξbd hξ hFcent hcorr hNbig_nz bo hbo_nz
    refine ⟨g, F, hg, hFbd', hFgam', ?_, ?_⟩
    · intro X E' hX hE' d hd hEbd
      have hmax : max (exp Enz) (8 * ((((s + 1 : ℕ) : ℝ) + 2) * (bo : ℝ)) ^ (s + 1 + 3)) ≤
          max (exp E) (8 * ((((s + 1 : ℕ) : ℝ) + 2) * (bo : ℝ)) ^ (s + 1 + 3)) :=
        max_le_max_right _ (Real.exp_le_exp.mpr hEnz_le)
      exact (hFlip' X E' hX hE' d hd hEbd).trans (mul_le_mul_of_nonneg_right hmax hd)
    · have hexp_le : exp (-E) ≤ exp (-Enz) := Real.exp_le_exp.mpr (by linarith)
      exact (mul_le_mul_of_nonneg_right hexp_le hNpos.le).trans hFcorr
  · push Not at hξ
    have hF_inv : ∀ X, IsUP (s + 1) b X → ∀ t, Fc (CMatP (s + 1) b t * X) = Fc X := by
      intro X hX t
      rw [hFcent X hX t]
      simp [hξ]
    obtain ⟨Fc', ξ', H', ⟨hFc'bd, hFc'gam, hFc'lip⟩, hξ'bd, hFc'cent, hH'sub, hH'card, hH'corr⟩ :=
      hspec1 N b M η δ h H Fc hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
        ⟨hFbd, hFgam, hFlip⟩ hF_inv hcorr
    let E1 : ℝ := C1 * K ^ D1
    have hE1_nn : 0 ≤ E1 := by dsimp [E1]; positivity
    let b' : ℕ := 2 * b
    let M' : ℝ := exp E1
    let η' : ℝ := exp (-E1)
    let δ' : ℝ := exp (-E1)
    have hb' : 1 ≤ b' := by dsimp [b']; omega
    have hM' : 1 ≤ M' := Real.one_le_exp hE1_nn
    have hη'pos : 0 < η' := Real.exp_pos _
    have hη'le1 : η' ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hδ'pos : 0 < δ' := Real.exp_pos _
    have hδ'le1 : δ' ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    let K' : ℝ := (b' : ℝ) + log M' + log (1 / η') + log (1 / δ') + 1
    have hb_le_K : (b : ℝ) ≤ K := by
      have h1' : 0 ≤ log M := Real.log_nonneg hM
      have h2' : 0 ≤ log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
      have h3' : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
      dsimp [K]; linarith
    have hK'_le : K' ≤ A1 * K ^ P1 := by
      have hlogM' : log M' = E1 := Real.log_exp _
      have hlogη' : log (1 / η') = E1 := log_inv_exp_neg _
      have hlogδ' : log (1 / δ') = E1 := log_inv_exp_neg _
      have hKP1 : K ^ D1 ≤ K ^ P1 := pow_le_pow_right₀ hK1 (le_max_left _ _)
      have hK_P1 : K ≤ K ^ P1 := by
        calc K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ P1 := pow_le_pow_right₀ hK1 (le_max_right _ _)
      have h1P1 : (1 : ℝ) ≤ K ^ P1 := one_le_pow₀ hK1
      have hE1_P1 : E1 ≤ C1 * K ^ P1 := mul_le_mul_of_nonneg_left hKP1 hC1.le
      have hK'_eq : K' = 2 * (b : ℝ) + E1 + E1 + E1 + 1 := by
        have hb'r : (b' : ℝ) = 2 * (b : ℝ) := by dsimp [b']; push_cast; ring
        dsimp [K']
        linarith [hb'r, hlogM', hlogη', hlogδ']
      rw [hK'_eq]
      dsimp [A1]
      nlinarith
    have hK'_nn : 0 ≤ K' := by
      have h1' : 0 ≤ log M' := Real.log_nonneg hM'
      have h2' : 0 ≤ log (1 / η') := Real.log_nonneg ((one_le_div hη'pos).mpr hη'le1)
      have h3' : 0 ≤ log (1 / δ') := Real.log_nonneg ((one_le_div hδ'pos).mpr hδ'le1)
      have hb'0 : (0 : ℝ) ≤ (b' : ℝ) := by positivity
      dsimp [K']; linarith
    let Eih : ℝ := Cih * K' ^ Dih
    have hEih_nn : 0 ≤ Eih := mul_nonneg hCih.le (pow_nonneg hK'_nn Dih)
    have hEih_pad_le : Eih + Cpoly + 2 ≤ E := by
      have hpow1 : K' ^ Dih ≤ (A1 * K ^ P1) ^ Dih := pow_le_pow_left₀ hK'_nn hK'_le Dih
      have hpow2 : K ^ (P1 * Dih) ≤ K ^ D :=
        pow_le_pow_right₀ hK1 ((le_max_left _ _).trans (le_max_right _ _))
      have h1D : (1 : ℝ) ≤ K ^ D := one_le_pow₀ hK1
      have hC_ge : Cih * A1 ^ Dih + Cpoly + 2 ≤ C := by
        have h1' : Cih * A1 ^ Dih + Cpoly + 2 ≤ max Cnz (Cih * A1 ^ Dih + Cpoly + 2) :=
          le_max_right _ _
        dsimp [C]; linarith
      calc Eih + Cpoly + 2 ≤ Cih * (A1 * K ^ P1) ^ Dih + Cpoly + 2 := by
              linarith [mul_le_mul_of_nonneg_left hpow1 hCih.le]
        _ = Cih * A1 ^ Dih * K ^ (P1 * Dih) + Cpoly + 2 := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ Cih * A1 ^ Dih * K ^ D + Cpoly * K ^ D + 2 * K ^ D := by
              have hCihA : (0 : ℝ) ≤ Cih * A1 ^ Dih := by dsimp [A1]; positivity
              have hCp0 : (0 : ℝ) ≤ Cpoly := by linarith
              nlinarith [mul_le_mul_of_nonneg_left hpow2 hCihA]
        _ = (Cih * A1 ^ Dih + Cpoly + 2) * K ^ D := by ring
        _ ≤ C * K ^ D := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    have hEih_le : Eih ≤ E := by linarith
    have hNbig_ih : exp Eih < (N : ℝ) := (Real.exp_le_exp.mpr hEih_le).trans_lt hNbig
    let bih : ℕ := ⌊Eih⌋₊ + 1
    obtain ⟨gih, Fih, hgih, hFihbd, hFihgam, hFihlip, hFihcorr⟩ :=
      hspecih N b' M' η' δ' h H' Fc' ξ' hN hb' hM' hη'pos hη'le1 hδ'pos hδ'le1
        hhbd hhsupp (hH'sub.trans hHsub) hH'card hFc'bd hFc'gam hFc'lip hξ'bd hFc'cent hH'corr
        hNbig_ih bih le_rfl
    let Mih : ℝ := max (exp Eih) (8 * (((s + 2) * bih : ℝ) ^ (s + 3)))
    have hMih1 : 1 ≤ Mih := (Real.one_le_exp hEih_nn).trans (le_max_left _ _)
    let Epad : ℝ := max Eih Cpoly
    have hEpad1 : 1 ≤ Epad := hCpoly_ge1.trans (le_max_right _ _)
    have hEpad_big : 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) ≤ Epad := by
      have hle : 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) ≤ Cpoly := by
        dsimp [Cpoly]; linarith
      exact hle.trans (le_max_right _ _)
    have hbih_le_bo : bih ≤ bo := by
      have hfl : ⌊Eih⌋₊ ≤ ⌊E⌋₊ := Nat.floor_mono hEih_le
      dsimp [bih]; omega
    have h4Mih : 4 * Mih ≤ exp E := by
      have hpoly : 8 * (((s + 2) * bih : ℝ) ^ (s + 3)) ≤ exp Epad := by
        have hfl_le : (bih : ℝ) ≤ ((⌊Epad⌋₊ + 1 : ℕ) : ℝ) := by
          dsimp [bih]
          exact_mod_cast Nat.add_le_add_right (Nat.floor_mono (le_max_left Eih Cpoly)) 1
        have hpow_le : (((s + 2) * bih : ℝ) ^ (s + 3)) ≤
            (((s + 2 : ℕ) : ℝ) * ((⌊Epad⌋₊ + 1 : ℕ) : ℝ)) ^ (s + 3) := by
          apply pow_le_pow_left₀ (by positivity)
          have hs2 : (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by positivity
          have : ((s + 2) * bih : ℝ) = ((s + 2 : ℕ) : ℝ) * (bih : ℝ) := by push_cast; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hfl_le hs2
        have hpe := poly_le_exp_of_large (m := s + 1) hEpad1 hEpad_big
        exact (mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans hpe
      have hMih_le : Mih ≤ exp Epad := max_le (Real.exp_le_exp.mpr (le_max_left _ _)) hpoly
      have hEpad2 : Epad + 2 ≤ E := by
        have : Epad ≤ Eih + Cpoly := max_le (by linarith) (by linarith)
        linarith
      calc 4 * Mih ≤ exp 2 * exp Epad :=
            mul_le_mul four_le_exp_two hMih_le (by linarith) (Real.exp_pos _).le
        _ = exp (Epad + 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ exp E := Real.exp_le_exp.mpr hEpad2
    have hM2_le :
        max (4 * Mih) (8 * ((((s + 2 : ℕ) : ℝ) + 1) * (bo : ℝ)) ^ (s + 2 + 2)) ≤
          max (exp E) (8 * ((((s + 1 : ℕ) : ℝ) + 2) * (bo : ℝ)) ^ (s + 1 + 3)) := by
      apply max_le (h4Mih.trans (le_max_left _ _))
      have heq : (8 : ℝ) * ((((s + 2 : ℕ) : ℝ) + 1) * (bo : ℝ)) ^ (s + 2 + 2) =
          8 * ((((s + 1 : ℕ) : ℝ) + 2) * (bo : ℝ)) ^ (s + 1 + 3) := by push_cast; ring
      rw [heq]
      exact le_max_right _ _
    obtain ⟨g', F', hg', hF'bd, hF'gam, hF'lip, hF'eq⟩ :=
      h2 (s + 1) (s + 2) bih bo Mih
        (max (exp E) (8 * ((((s + 1 : ℕ) : ℝ) + 2) * (bo : ℝ)) ^ (s + 1 + 3)))
        (by omega) (by omega) (by dsimp [bih]; omega) hbih_le_bo hMih1 hM2_le
        gih Fih hgih hFihbd hFihgam hFihlip
    refine ⟨g', F', hg', hF'bd, hF'gam, ?_, ?_⟩
    · intro X E' hX hE' d hd hEbd
      exact hF'lip X E' hX hE' d hd hEbd
    have hsum_eq : ∑ x ∈ Icc 1 N, h x * F' (g' x) = ∑ x ∈ Icc 1 N, h x * Fih (gih x) :=
      Finset.sum_congr rfl fun x _ => by rw [hF'eq x]
    rw [hsum_eq]
    have hexp_le : exp (-E) ≤ exp (-Eih) := Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hexp_le hNpos.le).trans hFihcorr

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      exact targetAt_one h2 h3 h4
    · exact targetAt_succ h1 h2 h3 h4 s (by omega) (ih (by omega))

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
