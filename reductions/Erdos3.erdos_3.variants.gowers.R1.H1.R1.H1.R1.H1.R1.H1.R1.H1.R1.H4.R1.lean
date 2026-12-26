import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Uniformization and vertical-character reduction of
Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.

This reduction decomposes quasipolynomial derivative-correlation lifting from step s to step s + 1
into four self-contained components:
- H1: Small-N Parseval linear-cosine extraction from a single derivative correlation.
- H2: Fixed-function uniformization on G_{s, b} / Gamma_{s, b} (eliminating a-dependence of F_a).
- H3: Vertical-character Fourier decomposition on G_{s, b} / Gamma_{s, b} along the central block.
- H4: Large-N fixed-vertical-character derivative lifting from step s to step s + 1.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

open Finset Real
open scoped Classical

/-- Small-N Parseval linear-cosine extraction: any single derivative correlation of size eta * N
forces correlation at least sqrt(eta * N) / 2 with a real linear cosine phase. -/
def H1 : Prop :=
  ∀ (N : ℕ) (η : ℝ) (h φ : ℕ → ℝ) (a : ℕ),
    3 ≤ N → 0 < η → η ≤ 1 →
    (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
    (∀ x, |φ x| ≤ 1) →
    a ∈ Icc 1 (N - 1) →
    η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * φ x| →
    ∃ α β : ℝ,
      Real.sqrt (η * (N : ℝ)) / 2 ≤
        |∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))|

/-- Fixed-function uniformization on G_{s, b} / Gamma_{s, b}: passes from a-dependent Lipschitz
functions F_a to a single fixed Lipschitz function F on a dense subset H' of H. -/
def H2 : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
      3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      H ⊆ Icc 1 (N - 1) → δ * (N : ℝ) ≤ (H.card : ℝ) →
      let Mat := Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ
      let IsU (A : Mat) : Prop :=
        (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
        (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
      let IsP (g : ℕ → Mat) : Prop :=
        (∀ n, IsU (g n)) ∧
        (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
          ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))
      let IsF (L : ℝ) (F : Mat → ℝ) : Prop :=
        (∀ X, IsU X → |F X| ≤ 1) ∧
        (∀ X γ, IsU X → IsU γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) → F (X * γ) = F X) ∧
        (∀ X E, IsU X → IsU E →
          ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ L * d)
      (∀ a ∈ H, ∃ g F, IsP g ∧ IsF M F ∧
        η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x)|) →
      let K := (b : ℝ) + Real.log M + Real.log (1 / η) + Real.log (1 / δ) + 1
      ∃ (F : Mat → ℝ) (H' : Finset ℕ),
        IsF (Real.exp (C * K ^ D)) F ∧
        H' ⊆ H ∧ Real.exp (-(C * K ^ D)) * (N : ℝ) ≤ (H'.card : ℝ) ∧
        ∀ a ∈ H', ∃ g, IsP g ∧
          Real.exp (-(C * K ^ D)) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x)|

/-- Vertical-character Fourier decomposition on G_{s, b} / Gamma_{s, b}: decomposes a fixed
Lipschitz function along the top-right central block into a single complex vertical character. -/
def H3 : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
      let Mat := Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ
      ∀ F : Mat → ℝ,
      3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
      let IsU (A : Mat) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
        (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
      let IsP (g : ℕ → Mat) := (∀ n, IsU (g n)) ∧
        (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
          ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))
      let CMat (t : Fin b → Fin b → ℝ) : Mat :=
        fun u v => (if u = v then 1 else 0) + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0)
      (∀ X, IsU X → |F X| ≤ 1) →
      (∀ X γ, IsU X → IsU γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X) →
      (∀ X E', IsU X → IsU E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) → |F (E' * X) - F X| ≤ M * d) →
      (∀ a ∈ H, ∃ g, IsP g ∧ η * N ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x)|) →
      let K := (b : ℝ) + Real.log M + Real.log (1 / η) + Real.log (1 / δ) + 1
      let E := C * K ^ D
      ∃ (Fc : Mat → ℂ) (ξ : Fin b → Fin b → ℤ) (H' : Finset ℕ),
        (∀ X, IsU X → ‖Fc X‖ ≤ 1) ∧
        (∀ X γ, IsU X → IsU γ → (∀ u v, ∃ z : ℤ, γ u v = z) → Fc (X * γ) = Fc X) ∧
        (∀ X E', IsU X → IsU E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
          ‖Fc (E' * X) - Fc X‖ ≤ Real.exp E * d) ∧
        (∀ p q, |(ξ p q : ℝ)| ≤ Real.exp E) ∧
        (∀ X, IsU X → ∀ t, Fc (CMat t * X) =
          Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * t p q : ℝ) : ℂ) * Complex.I) * Fc X) ∧
        H' ⊆ H ∧ Real.exp (-E) * N ≤ H'.card ∧
        ∀ a ∈ H', ∃ g, IsP g ∧
          Real.exp (-E) * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖

/-- Large-N fixed-vertical-character derivative lifting from step s to step s + 1. -/
def H4 : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
  ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
  let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
  ∀ (Fc : Mat s b → ℂ) (ξ : Fin b → Fin b → ℤ),
  3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
  (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
  let IsU (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let IsZ (t k : ℕ) (γ : Mat t k) := IsU t k γ ∧ ∀ u v, ∃ z : ℤ, γ u v = z
  let IsP (t k : ℕ) (g : ℕ → Mat t k) := (∀ n, IsU t k (g n)) ∧
    (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
      ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))
  let CMat (t : Fin b → Fin b → ℝ) : Mat s b :=
    fun u v => (if u = v then 1 else 0) + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0)
  (∀ X, IsU s b X → ‖Fc X‖ ≤ 1) → (∀ X γ, IsU s b X → IsZ s b γ → Fc (X * γ) = Fc X) →
  (∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
    ‖Fc (E' * X) - Fc X‖ ≤ M * d) →
  (∀ p q, |(ξ p q : ℝ)| ≤ M) →
  (∀ X, IsU s b X → ∀ t, Fc (CMat t * X) =
    Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * t p q : ℝ) : ℂ) * Complex.I) * Fc X) →
  (∀ a ∈ H, ∃ g, IsP s b g ∧
    η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
  let K := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
  let E := C * K ^ D
  exp E < N →
  ∀ bo : ℕ, ⌊E⌋₊ + 1 ≤ bo →
  ∃ (g : ℕ → Mat (s + 1) bo) (F : Mat (s + 1) bo → ℝ),
    IsP (s + 1) bo g ∧ (∀ X, IsU (s + 1) bo X → |F X| ≤ 1) ∧
    (∀ X γ, IsU (s + 1) bo X → IsZ (s + 1) bo γ → F (X * γ) = F X) ∧
    (∀ X E', IsU (s + 1) bo X → IsU (s + 1) bo E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ max (exp E) (8 * (((s + 2) * bo : ℝ) ^ (s + 3))) * d) ∧
    exp (-E) * N ≤ |∑ x ∈ Icc 1 N, h x * F (g x)|

section

private def IsUnitriP (t k : ℕ)
    (A : Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ) : Prop :=
  (∀ i j : Fin (t + 1), ∀ p q : Fin k, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i : Fin (t + 1), ∀ p q : Fin k, A (i, p) (i, q) = if p = q then 1 else 0)

private def IsNilP (t k : ℕ) (L : ℝ) (φ : ℕ → ℝ) : Prop :=
  ∃ (g : ℕ → Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ)
    (F : Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ → ℝ),
    (∀ n, IsUnitriP t k (g n)) ∧
    (∀ i j : Fin (t + 1), i < j → ∀ p q : Fin k,
      ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
        ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
    (∀ X, IsUnitriP t k X → |F X| ≤ 1) ∧
    (∀ X γ, IsUnitriP t k X → IsUnitriP t k γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
      F (X * γ) = F X) ∧
    (∀ X E, IsUnitriP t k X → IsUnitriP t k E →
      ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ L * d) ∧
    ∀ n : ℕ, φ n = F (g n)

private theorem unitri_mul_entry_zero_one {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    {A B : Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ}
    (hA : IsUnitriP t k A) (hB : IsUnitriP t k B) :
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
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hA.2 i0 p0 q]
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
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hB.2 i1 q p0]
      _ = ∑ q : Fin k, (if q = p0 then A (i0, p0) (i1, q) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q = p0
            · subst hq; simp
            · simp [hq]
      _ = A (i0, p0) (i1, p0) := by simp
  rw [h0, h1, add_comm]

private theorem cos_linear_isNilP {t k : ℕ} {L : ℝ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hL : 2 * Real.pi ≤ L) (α β : ℝ) :
    IsNilP t k L (fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β))) := by
  let i0 : Fin (t + 1) := ⟨0, by omega⟩
  let i1 : Fin (t + 1) := ⟨1, by omega⟩
  let p0 : Fin k := ⟨0, by omega⟩
  let g : ℕ → Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ :=
    fun n u v =>
      if u.1 = v.1 then (if u.2 = v.2 then 1 else 0)
      else if u = (i0, p0) ∧ v = (i1, p0) then α * (n : ℝ) + β
      else 0
  let F : Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ → ℝ :=
    fun X => Real.cos (2 * Real.pi * X (i0, p0) (i1, p0))
  refine ⟨g, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro X γ hX hγ hγint
    dsimp [F]
    rw [unitri_mul_entry_zero_one ht hk hX hγ]
    obtain ⟨z, hz⟩ := hγint (i0, p0) (i1, p0)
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

private theorem poly_le_exp_of_large {m : ℕ} {E : ℝ}
    (hE1 : 1 ≤ E)
    (hEbig : 8 * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 3) * ((m + 4).factorial : ℝ) ≤ E) :
    8 * (((m + 2 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 3) ≤ Real.exp E := by
  have hE0 : 0 ≤ E := by linarith
  have hfloor : ((⌊E⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * E := by
    push_cast
    have hf : (⌊E⌋₊ : ℝ) ≤ E := Nat.floor_le hE0
    linarith
  have hbase : ((m + 2 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ) ≤
      (2 * ((m + 2 : ℕ) : ℝ)) * E := by
    have hm : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  have hpow : (((m + 2 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 3) ≤
      ((2 * ((m + 2 : ℕ) : ℝ)) * E) ^ (m + 3) :=
    pow_le_pow_left₀ (by positivity) hbase (m + 3)
  have hfact_pos : (0 : ℝ) < ((m + 4).factorial : ℝ) := by positivity
  have htaylor : E ^ (m + 4) / ((m + 4).factorial : ℝ) ≤ Real.exp E :=
    Real.pow_div_factorial_le_exp E hE0 (m + 4)
  have hstep : 8 * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 3) * E ^ (m + 3) ≤
      E ^ (m + 4) / ((m + 4).factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    calc 8 * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 3) * E ^ (m + 3) * ((m + 4).factorial : ℝ)
        = (8 * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 3) * ((m + 4).factorial : ℝ)) * E ^ (m + 3) := by
          ring
      _ ≤ E * E ^ (m + 3) := mul_le_mul_of_nonneg_right hEbig (by positivity)
      _ = E ^ (m + 4) := by ring
  calc 8 * (((m + 2 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 3)
      ≤ 8 * ((2 * ((m + 2 : ℕ) : ℝ)) * E) ^ (m + 3) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 8 * (2 * ((m + 2 : ℕ) : ℝ)) ^ (m + 3) * E ^ (m + 3) := by rw [mul_pow]; ring
    _ ≤ E ^ (m + 4) / ((m + 4).factorial : ℝ) := hstep
    _ ≤ Real.exp E := htaylor

private theorem K_poly_bound {b_r K E C A : ℝ} {D P : ℕ}
    (hK1 : 1 ≤ K) (hbK : b_r ≤ K)
    (hE : E ≤ C * A ^ D * K ^ P) (hP1 : 1 ≤ P) :
    b_r + E + E + E + 1 ≤ (3 * C * A ^ D + 2) * K ^ P := by
  have hK_le : K ≤ K ^ P := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ P := pow_le_pow_right₀ hK1 hP1
  have h1_le : 1 ≤ K ^ P := one_le_pow₀ hK1
  have hrew : (3 * C * A ^ D + 2) * K ^ P = 3 * (C * A ^ D * K ^ P) + K ^ P + K ^ P := by ring
  rw [hrew]
  linarith only [hbK, hK_le, h1_le, hE]

private theorem pow_chain_bound {K Kprev C A : ℝ} {Pprev D P : ℕ}
    (hK1 : 1 ≤ K) (hKprev0 : 0 ≤ Kprev) (hC : 0 < C)
    (hKprev : Kprev ≤ A * K ^ Pprev) (hP : Pprev * D ≤ P) :
    C * Kprev ^ D ≤ C * A ^ D * K ^ P := by
  have h1 : Kprev ^ D ≤ (A * K ^ Pprev) ^ D := pow_le_pow_left₀ hKprev0 hKprev D
  have h2 : K ^ (Pprev * D) ≤ K ^ P := pow_le_pow_right₀ hK1 hP
  have hA0 : 0 ≤ A := by
    have hpos : 0 < K ^ Pprev := pow_pos (lt_of_lt_of_le zero_lt_one hK1) Pprev
    nlinarith
  calc C * Kprev ^ D
      ≤ C * (A * K ^ Pprev) ^ D := mul_le_mul_of_nonneg_left h1 hC.le
    _ = C * A ^ D * K ^ (Pprev * D) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ C * A ^ D * K ^ P := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le (pow_nonneg hA0 D))

private theorem log_inv_exp_neg (E : ℝ) : Real.log (1 / Real.exp (-E)) = E := by
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

private theorem two_pi_le_exp_of_ge_three {E : ℝ} (hE : 3 ≤ E) :
    2 * Real.pi ≤ Real.exp E := by
  have hpi : 2 * Real.pi < 8 := by linarith only [Real.pi_lt_four]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    exact h3
  exact hpi.le.trans (h8.trans (Real.exp_le_exp.mpr hE))

private theorem small_N_exp_bound {N η K E4 Efinal A4 Cfinal : ℝ} {Dfinal : ℕ}
    (hNpos : 0 < N) (hNle : N ≤ Real.exp E4)
    (hηpos : 0 < η) (hlogη : Real.log (1 / η) ≤ K)
    (hK1 : 1 ≤ K) (hD1 : 1 ≤ Dfinal) (hCge : A4 + 4 ≤ Cfinal)
    (hE4 : E4 ≤ A4 * K ^ Dfinal) (hEfinal : Efinal = Cfinal * K ^ Dfinal)
    (hEfinal1 : 1 ≤ Efinal) :
    Real.exp (-Efinal) * N ≤ Real.sqrt (η * N) / 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  have hη_ge : Real.exp (-K) ≤ η := by
    have h1 : Real.exp (-Real.log (1 / η)) = η := by
      rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hηpos), one_div, inv_inv]
    rw [← h1]
    exact Real.exp_le_exp.mpr (by linarith only [hlogη])
  have hKD_ge1 : 1 ≤ K ^ Dfinal := one_le_pow₀ hK1
  have hK_le_KD : K ≤ K ^ Dfinal := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ Dfinal := pow_le_pow_right₀ hK1 hD1
  have hexp_ineq : 2 - 2 * Efinal + E4 ≤ -K := by
    have hEfinal_ge_sum : (A4 + 4) * K ^ Dfinal ≤ Efinal := by
      rw [hEfinal]
      exact mul_le_mul_of_nonneg_right hCge (by positivity)
    have hrew : (A4 + 4) * K ^ Dfinal = A4 * K ^ Dfinal + 4 * K ^ Dfinal := by ring
    rw [hrew] at hEfinal_ge_sum
    linarith only [hEfinal_ge_sum, hE4, hK_le_KD, hKD_ge1, hEfinal1]
  have hsq : (2 * (Real.exp (-Efinal) * N)) ^ 2 ≤ η * N := by
    have hcalc : (2 * (Real.exp (-Efinal) * N)) ^ 2 =
        (4 * Real.exp (-2 * Efinal) * N) * N := by
      have hexp2 : Real.exp (-Efinal) ^ 2 = Real.exp (-2 * Efinal) := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [mul_pow, mul_pow, hexp2]; ring
    rw [hcalc]
    apply mul_le_mul_of_nonneg_right _ hNpos.le
    calc 4 * Real.exp (-2 * Efinal) * N
        ≤ Real.exp 2 * Real.exp (-2 * Efinal) * Real.exp E4 := by
          have h1 : 4 * Real.exp (-2 * Efinal) ≤ Real.exp 2 * Real.exp (-2 * Efinal) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
          exact mul_le_mul h1 hNle hNpos.le (by positivity)
      _ = Real.exp (2 - 2 * Efinal + E4) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-K) := Real.exp_le_exp.mpr hexp_ineq
      _ ≤ η := hη_ge
  have hsqrt : 2 * (Real.exp (-Efinal) * N) ≤ Real.sqrt (η * N) :=
    Real.le_sqrt_of_sq_le hsq
  linarith only [hsqrt]

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 s hs
  obtain ⟨C2, hC2, D2, hspec2⟩ := h2 s hs
  obtain ⟨C3, hC3, D3, hspec3⟩ := h3 s hs
  obtain ⟨C4, hC4, D4, hspec4⟩ := h4 s hs
  let P2 : ℕ := max D2 1
  let A2 : ℝ := 3 * C2 + 2
  let P3 : ℕ := max (P2 * D3) 1
  let A3 : ℝ := 3 * C3 * A2 ^ D3 + 2
  let Dfinal : ℕ := max (P3 * D4) 1
  let A4 : ℝ := C4 * A3 ^ D4
  let Cpad : ℝ := 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ)
  let Cfinal : ℝ := max (A4 + 4) (max 8 Cpad)
  have hA2_pos : 0 < A2 := by dsimp [A2]; positivity
  have hA3_pos : 0 < A3 := by dsimp [A3]; positivity
  have hA4_pos : 0 < A4 := by dsimp [A4]; positivity
  have hCfinal_pos : 0 < Cfinal := lt_of_lt_of_le (by positivity : (0 : ℝ) < A4 + 4) (le_max_left _ _)
  have hCfinal_ge_A4 : A4 + 4 ≤ Cfinal := le_max_left _ _
  have hCfinal_ge_8 : (8 : ℝ) ≤ Cfinal := (le_max_left _ _).trans (le_max_right _ _)
  have hCfinal_ge_pad : Cpad ≤ Cfinal := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cfinal, hCfinal_pos, Dfinal, ?_⟩
  intro N b M η δ h H hN hb hM hηpos hηle1 hδpos hδle1 hhbd hhsupp hHsub hHcard IsU IsN hcorr K
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hηpos).mpr hηle1)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδpos).mpr hδle1)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith
  have hb_le_K : (b : ℝ) ≤ K := by dsimp [K]; linarith
  have hlogη_le_K : Real.log (1 / η) ≤ K := by dsimp [K]; linarith
  let Efinal : ℝ := Cfinal * K ^ Dfinal
  have hKD_ge1 : 1 ≤ K ^ Dfinal := one_le_pow₀ hK_ge1
  have hEfinal_ge_C : Cfinal ≤ Efinal := by
    simpa [Efinal] using mul_le_mul_of_nonneg_left hKD_ge1 hCfinal_pos.le
  have hEfinal_ge1 : 1 ≤ Efinal := by linarith only [hCfinal_ge_8, hEfinal_ge_C]
  let b_out : ℕ := ⌊Efinal⌋₊ + 1
  have hcorr2 : ∀ a ∈ H,
      ∃ (g : ℕ → Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ)
        (F : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ → ℝ),
      ((∀ n, IsUnitriP s b (g n)) ∧
       (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
         ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))) ∧
      ((∀ X, IsUnitriP s b X → |F X| ≤ 1) ∧
       (∀ X γ, IsUnitriP s b X → IsUnitriP s b γ →
         (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) → F (X * γ) = F X) ∧
       (∀ X E, IsUnitriP s b X → IsUnitriP s b E →
         ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ M * d)) ∧
      η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x)| := by
    intro a ha
    obtain ⟨φ, hφ_nil, hφcorr⟩ := hcorr a ha
    dsimp only [IsN] at hφ_nil
    obtain ⟨g, F, hg, hpoly, hFbd, hFgam, hFlip, hφeq⟩ := hφ_nil
    refine ⟨g, F, ⟨hg, hpoly⟩, ⟨hFbd, hFgam, hFlip⟩, ?_⟩
    simpa [hφeq] using hφcorr
  obtain ⟨F2, H2s, hF2, hH2_sub, hH2_card, hH2_corr⟩ :=
    hspec2 N b M η δ h H hN hb hM hηpos hηle1 hδpos hδle1 hhbd hhsupp hHsub hHcard hcorr2
  clear hcorr2 hspec2
  dsimp only at hF2 hH2_corr
  obtain ⟨hF2_bd, hF2_gam, hF2_lip⟩ := hF2
  let E2 : ℝ := C2 * K ^ D2
  have hE2_nonneg : 0 ≤ E2 := mul_nonneg hC2.le (pow_nonneg (by linarith only [hK_ge1]) D2)
  let M2 : ℝ := Real.exp E2
  let η2 : ℝ := Real.exp (-E2)
  let δ2 : ℝ := Real.exp (-E2)
  have hM2_ge1 : 1 ≤ M2 := Real.one_le_exp hE2_nonneg
  have hη2_pos : 0 < η2 := Real.exp_pos _
  have hη2_le1 : η2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hE2_nonneg])
  have hδ2_pos : 0 < δ2 := Real.exp_pos _
  have hδ2_le1 : δ2 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hE2_nonneg])
  have hH2_subIcc : H2s ⊆ Icc 1 (N - 1) := hH2_sub.trans hHsub
  let K2 : ℝ := (b : ℝ) + Real.log M2 + Real.log (1 / η2) + Real.log (1 / δ2) + 1
  have hE2_le : E2 ≤ C2 * (1 : ℝ) ^ D2 * K ^ P2 := by
    have hKP2 : K ^ D2 ≤ K ^ P2 := pow_le_pow_right₀ hK_ge1 (le_max_left _ _)
    simpa [E2] using mul_le_mul_of_nonneg_left hKP2 hC2.le
  have hK2_le : K2 ≤ A2 * K ^ P2 := by
    have hrew : K2 = (b : ℝ) + E2 + E2 + E2 + 1 := by
      dsimp [K2, M2, η2, δ2]
      rw [Real.log_exp, log_inv_exp_neg]
    rw [hrew]
    simpa [A2] using K_poly_bound hK_ge1 hb_le_K hE2_le (le_max_right _ _)
  have hK2_nonneg : 0 ≤ K2 := by
    have h1 : 0 ≤ Real.log M2 := Real.log_nonneg hM2_ge1
    have h2 : 0 ≤ Real.log (1 / η2) := Real.log_nonneg ((one_le_div hη2_pos).mpr hη2_le1)
    have h3 : 0 ≤ Real.log (1 / δ2) := Real.log_nonneg ((one_le_div hδ2_pos).mpr hδ2_le1)
    dsimp [K2]; linarith only [hb_ge1, h1, h2, h3]
  obtain ⟨Fc, ξ, H3s, hFc_bd, hFc_gam, hFc_lip, hξ_bd, hFc_cent, hH3_sub, hH3_card, hH3_corr⟩ :=
    hspec3 N b M2 η2 δ2 h H2s F2 hN hb hM2_ge1 hη2_pos hη2_le1 hδ2_pos hδ2_le1 hhbd hhsupp
      hH2_subIcc hH2_card hF2_bd hF2_gam hF2_lip hH2_corr
  clear hF2_bd hF2_gam hF2_lip hH2_corr hH2_card hH2_sub hspec3
  let E3 : ℝ := C3 * K2 ^ D3
  have hE3_nonneg : 0 ≤ E3 := mul_nonneg hC3.le (pow_nonneg hK2_nonneg D3)
  let M3 : ℝ := Real.exp E3
  let η3 : ℝ := Real.exp (-E3)
  let δ3 : ℝ := Real.exp (-E3)
  have hM3_ge1 : 1 ≤ M3 := Real.one_le_exp hE3_nonneg
  have hη3_pos : 0 < η3 := Real.exp_pos _
  have hη3_le1 : η3 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hE3_nonneg])
  have hδ3_pos : 0 < δ3 := Real.exp_pos _
  have hδ3_le1 : δ3 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hE3_nonneg])
  have hH3_subIcc : H3s ⊆ Icc 1 (N - 1) := hH3_sub.trans hH2_subIcc
  let K3 : ℝ := (b : ℝ) + Real.log M3 + Real.log (1 / η3) + Real.log (1 / δ3) + 1
  have hE3_le : E3 ≤ C3 * A2 ^ D3 * K ^ P3 :=
    pow_chain_bound hK_ge1 hK2_nonneg hC3 hK2_le (le_max_left _ _)
  have hK3_le : K3 ≤ A3 * K ^ P3 := by
    have hrew : K3 = (b : ℝ) + E3 + E3 + E3 + 1 := by
      dsimp [K3, M3, η3, δ3]
      rw [Real.log_exp, log_inv_exp_neg]
    rw [hrew]
    exact K_poly_bound hK_ge1 hb_le_K hE3_le (le_max_right _ _)
  have hK3_nonneg : 0 ≤ K3 := by
    have h1 : 0 ≤ Real.log M3 := Real.log_nonneg hM3_ge1
    have h2 : 0 ≤ Real.log (1 / η3) := Real.log_nonneg ((one_le_div hη3_pos).mpr hη3_le1)
    have h3 : 0 ≤ Real.log (1 / δ3) := Real.log_nonneg ((one_le_div hδ3_pos).mpr hδ3_le1)
    dsimp [K3]; linarith only [hb_ge1, h1, h2, h3]
  let E4 : ℝ := C4 * K3 ^ D4
  have hE4_le_A4 : E4 ≤ A4 * K ^ Dfinal :=
    pow_chain_bound hK_ge1 hK3_nonneg hC4 hK3_le (le_max_left _ _)
  have hE4_le_final : E4 ≤ Efinal := by
    have h1 : A4 * K ^ Dfinal ≤ Cfinal * K ^ Dfinal :=
      mul_le_mul_of_nonneg_right (by linarith only [hCfinal_ge_A4]) (by positivity)
    exact hE4_le_A4.trans h1
  by_cases hbig : Real.exp E4 < (N : ℝ)
  · have hbout_ge : ⌊E4⌋₊ + 1 ≤ b_out := by
      dsimp [b_out]
      have := Nat.floor_mono hE4_le_final
      omega
    obtain ⟨g4, F4, hg4p, hF4_bd, hF4_gam, hF4_lip, hF4_corr⟩ :=
      hspec4 N b M3 η3 δ3 h H3s Fc ξ hN hb hM3_ge1 hη3_pos hη3_le1 hδ3_pos hδ3_le1
        hhbd hhsupp hH3_subIcc hH3_card hFc_bd (fun X γ hX hγ => hFc_gam X γ hX hγ.1 hγ.2)
        hFc_lip hξ_bd hFc_cent hH3_corr hbig b_out hbout_ge
    dsimp only at hg4p
    obtain ⟨hg4, hpoly4⟩ := hg4p
    have hmax_le : max (Real.exp E4) (8 * (((s + 2) * b_out : ℝ) ^ (s + 3))) ≤ Real.exp Efinal := by
      apply max_le (Real.exp_le_exp.mpr hE4_le_final)
      have hpoly := poly_le_exp_of_large (m := s) hEfinal_ge1 (hCfinal_ge_pad.trans hEfinal_ge_C)
      simpa [b_out, Nat.cast_add, Nat.cast_one] using hpoly
    refine ⟨fun n => F4 (g4 n), ?_, ?_⟩
    · refine ⟨g4, F4, hg4, hpoly4, hF4_bd, fun X γ hX hγ hγz => hF4_gam X γ hX ⟨hγ, hγz⟩, ?_, fun _ => rfl⟩
      intro X E' hX hE' d hd hEbd
      exact (hF4_lip X E' hX hE' d hd hEbd).trans (mul_le_mul_of_nonneg_right hmax_le hd)
    · have hη_le : Real.exp (-Efinal) ≤ Real.exp (-E4) :=
        Real.exp_le_exp.mpr (by linarith only [hE4_le_final])
      exact (mul_le_mul_of_nonneg_right hη_le hNpos.le).trans hF4_corr
  · clear hFc_bd hFc_gam hFc_lip hξ_bd hFc_cent hH3_corr hH3_card hH3_sub hH3_subIcc hspec4
    have hN_le : (N : ℝ) ≤ Real.exp E4 := not_lt.mp hbig
    have hH_ne : H.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hHcard
      have hpos : (0 : ℝ) < δ * (N : ℝ) := mul_pos hδpos hNpos
      linarith only [hHcard, hpos]
    obtain ⟨a, ha⟩ := hH_ne
    obtain ⟨φa, hφa_nil, hφa_corr⟩ := hcorr a ha
    have hφa_bd : ∀ x, |φa x| ≤ 1 := by
      dsimp only [IsN] at hφa_nil
      obtain ⟨g, F, hg, _, hFbd, _, _, heq⟩ := hφa_nil
      intro x
      rw [heq x]
      exact hFbd (g x) (hg x)
    obtain ⟨α, β, hcos_corr⟩ :=
      h1 N η h φa a hN hηpos hηle1 hhbd hhsupp hφa_bd (hHsub ha) hφa_corr
    have h2pi_le : 2 * Real.pi ≤ Real.exp Efinal :=
      two_pi_le_exp_of_ge_three (by linarith only [hCfinal_ge_8, hEfinal_ge_C])
    have hcos_nil : IsNilP (s + 1) b_out (Real.exp Efinal)
        (fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β))) :=
      cos_linear_isNilP (by omega) (by dsimp [b_out]; omega) h2pi_le α β
    refine ⟨fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β)), hcos_nil, ?_⟩
    have hbound : Real.exp (-Efinal) * (N : ℝ) ≤ Real.sqrt (η * (N : ℝ)) / 2 :=
      small_N_exp_bound hNpos hN_le hηpos hlogη_le_K hK_ge1 (le_max_right _ _)
        hCfinal_ge_A4 hE4_le_A4 rfl hEfinal_ge1
    exact hbound.trans hcos_corr

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
