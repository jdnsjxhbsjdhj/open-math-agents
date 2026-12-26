import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Inductive derivative-lifting reduction for the quasipolynomial Gowers U^r inverse theorem

This reduction decomposes Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
(quasipolynomial inverse theorem for Gowers U^r(ZMod L) into step-(r - 1)
block-unitriangular nilsequences for all r >= 4) via induction on r >= 2 into four
self-contained components:

- H1: Base case r = 2 (U^2 inverse theorem into step-1 block-unitriangular nilsequences).
- H2: Multiplicative-derivative extraction from U^(r+1)(ZMod L_{r+1}) to U^r(ZMod L_r),
  with a small-N cosine phase fallback.
- H3: Block-size and Lipschitz monotonicity (padding G_{s, b1} into G_{s, b2} for b1 <= b2).
- H4: Quasipolynomial derivative-correlation lifting from step s to step s + 1.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Base case r = 2: quasipolynomial inverse theorem for Gowers U^2(ZMod L) into step-1
block-unitriangular nilsequences on G_{1, b} / Gamma_{1, b}. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (ε : ℝ) (h : ℕ → ℝ), 3 ≤ N → 0 < ε → ε ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      let L := 2 ^ 3 * N + 1
      let u := 1 + Real.log (1 / ε)
      let b := ⌊C * u ^ D⌋₊ + 1
      let M := Real.exp (C * u ^ D)
      let η := Real.exp (-(C * u ^ D))
      let IsUnitri (A : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ) : Prop :=
        (∀ i j : Fin 2, ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
        (∀ i : Fin 2, ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)
      let IsNil (φ : ℕ → ℝ) : Prop :=
        ∃ (g : ℕ → Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ)
          (F : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ → ℝ),
          (∀ n, IsUnitri (g n)) ∧
          (∀ i j : Fin 2, i < j → ∀ p q : Fin b,
            ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
              ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
          (∀ X, IsUnitri X → |F X| ≤ 1) ∧
          (∀ X γ, IsUnitri X → IsUnitri γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
            F (X * γ) = F X) ∧
          (∀ X E, IsUnitri X → IsUnitri E →
            ∀ δ : ℝ, 0 ≤ δ → (∀ u v, |(E - 1) u v| ≤ δ) → |F (E * X) - F X| ≤ M * δ) ∧
          ∀ n : ℕ, φ n = F (g n)
      ε ^ (2 ^ 2) <
        (∑ x : ZMod L, ∑ t : Fin 2 → ZMod L, ∏ ω : Fin 2 → Bool,
          h (x + ∑ i : Fin 2, if ω i then t i else 0).val) / ((L : ℝ) ^ 3) →
      ∃ φ : ℕ → ℝ, IsNil φ ∧ η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * φ x|

/-- Multiplicative-derivative extraction from Gowers U^(r+1)(ZMod L_{r+1}) to U^r(ZMod L_r):
either h correlates with a real linear cosine phase, or a dense set of nonzero shifts
a in [1, N-1] has large U^r(ZMod L_r) norm on x -> h x * h (x + a). -/
def H2 : Prop := ∀ r : ℕ, 2 ≤ r →
  ∀ (N : ℕ) (ε : ℝ) (h : ℕ → ℝ), 3 ≤ N → 0 < ε → ε ≤ 1 →
    (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
    let Lbig := 2 ^ (r + 2) * N + 1
    let Lsmall := 2 ^ (r + 1) * N + 1
    ε ^ (2 ^ (r + 1)) <
      (∑ x : ZMod Lbig, ∑ t : Fin (r + 1) → ZMod Lbig, ∏ ω : Fin (r + 1) → Bool,
        h (x + ∑ i : Fin (r + 1), if ω i then t i else 0).val) / ((Lbig : ℝ) ^ (r + 2)) →
    (∃ α β : ℝ, (ε ^ (3 * 2 ^ r) / 2) * (N : ℝ) ≤
        |∑ x ∈ Icc 1 N, h x * Real.cos (2 * Real.pi * (α * (x : ℝ) + β))|) ∨
    (∃ H : Finset ℕ, H ⊆ Icc 1 (N - 1) ∧
      (ε ^ (2 ^ (r + 1)) / 8) * (N : ℝ) ≤ (H.card : ℝ) ∧
      ∀ a ∈ H,
        let ha (x : ℕ) : ℝ := h x * h (x + a)
        (ε ^ 2 / 2) ^ (2 ^ r) <
          (∑ x : ZMod Lsmall, ∑ t : Fin r → ZMod Lsmall, ∏ ω : Fin r → Bool,
            ha (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((Lsmall : ℝ) ^ (r + 1)))

/-- Block-size and Lipschitz monotonicity for step-s block-unitriangular nilsequences:
embedding G_{s, b1} into G_{s, b2} (b1 <= b2) preserves nilsequences with polynomial
Lipschitz overhead. -/
def H3 : Prop := ∀ (s b1 b2 : ℕ) (M1 M2 : ℝ) (φ : ℕ → ℝ),
  1 ≤ s → 1 ≤ b1 → b1 ≤ b2 → 1 ≤ M1 →
  max (4 * M1) (8 * (((s + 1) * b2 : ℝ) ^ (s + 2))) ≤ M2 →
  let IsU (k : ℕ) (A : Matrix (Fin (s + 1) × Fin k) (Fin (s + 1) × Fin k) ℝ) : Prop :=
    (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let IsN (k : ℕ) (L : ℝ) : Prop :=
    ∃ (g : ℕ → Matrix (Fin (s + 1) × Fin k) (Fin (s + 1) × Fin k) ℝ)
      (F : Matrix (Fin (s + 1) × Fin k) (Fin (s + 1) × Fin k) ℝ → ℝ),
      (∀ n, IsU k (g n)) ∧
      (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
        ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
      (∀ X, IsU k X → |F X| ≤ 1) ∧
      (∀ X γ, IsU k X → IsU k γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) → F (X * γ) = F X) ∧
      (∀ X E, IsU k X → IsU k E →
        ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ L * d) ∧
      ∀ n : ℕ, φ n = F (g n)
  IsN b1 M1 → IsN b2 M2

/-- Quasipolynomial derivative-correlation lifting from step s to step s + 1:
if a dense set of nonzero shifts a in [1, N-1] has x -> h x * h (x + a) correlating with
step-s block-unitriangular nilsequences, then h correlates with a step-(s+1)
block-unitriangular nilsequence with quasipolynomial parameter growth. -/
def H4 : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
      3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      H ⊆ Icc 1 (N - 1) → δ * (N : ℝ) ≤ (H.card : ℝ) →
      let IsU (t k : ℕ) (A : Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ) : Prop :=
        (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
        (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
      let IsN (t k : ℕ) (L : ℝ) (φ : ℕ → ℝ) : Prop :=
        ∃ (g : ℕ → Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ)
          (F : Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ → ℝ),
          (∀ n, IsU t k (g n)) ∧
          (∀ i j, i < j → ∀ p q, ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
            ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
          (∀ X, IsU t k X → |F X| ≤ 1) ∧
          (∀ X γ, IsU t k X → IsU t k γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
            F (X * γ) = F X) ∧
          (∀ X E, IsU t k X → IsU t k E →
            ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ L * d) ∧
          ∀ n : ℕ, φ n = F (g n)
      (∀ a ∈ H, ∃ φ : ℕ → ℝ, IsN s b M φ ∧
        η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * φ x|) →
      let K := (b : ℝ) + Real.log M + Real.log (1 / η) + Real.log (1 / δ) + 1
      ∃ φ : ℕ → ℝ, IsN (s + 1) (⌊C * K ^ D⌋₊ + 1) (Real.exp (C * K ^ D)) φ ∧
        Real.exp (-(C * K ^ D)) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * φ x|

section

private def IsUnitriP (s b : ℕ)
    (A : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ) : Prop :=
  (∀ i j : Fin (s + 1), ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i : Fin (s + 1), ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)

private def IsNilP (s b : ℕ) (M : ℝ) (φ : ℕ → ℝ) : Prop :=
  ∃ (g : ℕ → Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ)
    (F : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ → ℝ),
    (∀ n, IsUnitriP s b (g n)) ∧
    (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
      ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
        ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ)) ∧
    (∀ X, IsUnitriP s b X → |F X| ≤ 1) ∧
    (∀ X γ, IsUnitriP s b X → IsUnitriP s b γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) →
      F (X * γ) = F X) ∧
    (∀ X E, IsUnitriP s b X → IsUnitriP s b E →
      ∀ δ : ℝ, 0 ≤ δ → (∀ u v, |(E - 1) u v| ≤ δ) → |F (E * X) - F X| ≤ M * δ) ∧
    ∀ n : ℕ, φ n = F (g n)

private theorem isNilP_cast {s1 s2 b : ℕ} (hs : s1 = s2) {M : ℝ} {φ : ℕ → ℝ} :
    IsNilP s1 b M φ → IsNilP s2 b M φ := by
  subst hs
  exact id

private def InvProp (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (ε : ℝ) (h : ℕ → ℝ), 3 ≤ N → 0 < ε → ε ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      let L := 2 ^ (r + 1) * N + 1
      let u := 1 + Real.log (1 / ε)
      let s := r - 1
      let b := ⌊C * u ^ D⌋₊ + 1
      let M := Real.exp (C * u ^ D)
      let η := Real.exp (-(C * u ^ D))
      ε ^ (2 ^ r) <
        (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,
          h (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ) ^ (r + 1)) →
      ∃ φ : ℕ → ℝ, IsNilP s b M φ ∧ η * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * φ x|

private theorem unitri_mul_entry_zero_one {s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b)
    {A B : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ}
    (hA : IsUnitriP s b A) (hB : IsUnitriP s b B) :
    let i0 : Fin (s + 1) := ⟨0, by omega⟩
    let i1 : Fin (s + 1) := ⟨1, by omega⟩
    let p0 : Fin b := ⟨0, by omega⟩
    (A * B) (i0, p0) (i1, p0) = A (i0, p0) (i1, p0) + B (i0, p0) (i1, p0) := by
  intro i0 i1 p0
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum_k : ∀ k : Fin (s + 1), k ≠ i0 → k ≠ i1 →
      ∑ q : Fin b, A (i0, p0) (k, q) * B (k, q) (i1, p0) = 0 := by
    intro k hk0 hk1
    apply Finset.sum_eq_zero
    intro q _
    have hgt : i1 < k := by
      have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have h1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      change 1 < k.val
      omega
    rw [hB.1 k i1 q p0 hgt, mul_zero]
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  rw [Finset.sum_eq_add i0 i1 hne (fun k _ hk => hsum_k k hk.1 hk.2) (by simp) (by simp)]
  have h0 : ∑ q : Fin b, A (i0, p0) (i0, q) * B (i0, q) (i1, p0) = B (i0, p0) (i1, p0) := by
    calc ∑ q : Fin b, A (i0, p0) (i0, q) * B (i0, q) (i1, p0)
        = ∑ q : Fin b, (if p0 = q then (1 : ℝ) else 0) * B (i0, q) (i1, p0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hA.2 i0 p0 q]
      _ = ∑ q : Fin b, (if q = p0 then B (i0, q) (i1, p0) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q = p0
            · subst hq; simp
            · have hq' : p0 ≠ q := Ne.symm hq
              simp [hq, hq']
      _ = B (i0, p0) (i1, p0) := by simp
  have h1 : ∑ q : Fin b, A (i0, p0) (i1, q) * B (i1, q) (i1, p0) = A (i0, p0) (i1, p0) := by
    calc ∑ q : Fin b, A (i0, p0) (i1, q) * B (i1, q) (i1, p0)
        = ∑ q : Fin b, A (i0, p0) (i1, q) * (if q = p0 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [hB.2 i1 q p0]
      _ = ∑ q : Fin b, (if q = p0 then A (i0, p0) (i1, q) else 0) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q = p0
            · subst hq; simp
            · simp [hq]
      _ = A (i0, p0) (i1, p0) := by simp
  rw [h0, h1, add_comm]

private theorem cos_linear_isNilP {s b : ℕ} {M : ℝ} (hs : 1 ≤ s) (hb : 1 ≤ b)
    (hM : 2 * Real.pi ≤ M) (α β : ℝ) :
    IsNilP s b M (fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β))) := by
  let i0 : Fin (s + 1) := ⟨0, by omega⟩
  let i1 : Fin (s + 1) := ⟨1, by omega⟩
  let p0 : Fin b := ⟨0, by omega⟩
  let g : ℕ → Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ :=
    fun n u v =>
      if u.1 = v.1 then (if u.2 = v.2 then 1 else 0)
      else if u = (i0, p0) ∧ v = (i1, p0) then α * (n : ℝ) + β
      else 0
  let F : Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ → ℝ :=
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
    rw [unitri_mul_entry_zero_one hs hb hX hγ]
    obtain ⟨z, hz⟩ := hγint (i0, p0) (i1, p0)
    rw [hz, mul_add]
    have hper : 2 * Real.pi * X (i0, p0) (i1, p0) + 2 * Real.pi * (z : ℝ) =
        2 * Real.pi * X (i0, p0) (i1, p0) + (z : ℝ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  · intro X E hX hE δ hδ hEbd
    dsimp [F]
    rw [unitri_mul_entry_zero_one hs hb hE hX]
    have hne : (i0, p0) ≠ (i1, p0) := by
      intro h
      have := congrArg (fun x => x.1.val) h
      simp [i0, i1] at this
    have hEentry : E (i0, p0) (i1, p0) = (E - 1) (i0, p0) (i1, p0) := by
      simp [Matrix.sub_apply, Matrix.one_apply, hne]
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
      _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left (hEbd _ _) (by positivity)
      _ ≤ M * δ := mul_le_mul_of_nonneg_right hM hδ
  · intro n
    have hne : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    simp [F, g, hne]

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
        = (8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * ((m + 3).factorial : ℝ)) * E ^ (m + 2) := by ring
      _ ≤ E * E ^ (m + 2) := mul_le_mul_of_nonneg_right hEbig (by positivity)
      _ = E ^ (m + 3) := by ring
  calc 8 * (((m + 1 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ)) ^ (m + 2)
      ≤ 8 * ((2 * ((m + 1 : ℕ) : ℝ)) * E) ^ (m + 2) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 8 * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 2) * E ^ (m + 2) := by rw [mul_pow]; ring
    _ ≤ E ^ (m + 3) / ((m + 3).factorial : ℝ) := hstep
    _ ≤ Real.exp E := htaylor

private theorem step_inv (h2 : H2) (h3 : H3) (h4 : H4) {r : ℕ} (hr : 2 ≤ r)
    (ih : InvProp r) : InvProp (r + 1) := by
  obtain ⟨Cr, hCr, Dr, hspec_r⟩ := ih
  obtain ⟨Cl, hCl, Dl, hlift⟩ := h4 (r - 1) (by omega)
  let P : ℕ := max Dr 1
  let A : ℝ := 3 * Cr * (2 : ℝ) ^ Dr + ((2 ^ (r + 1) : ℕ) : ℝ) + 5
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let Dnext : ℕ := max (P * Dl) 1
  let Cpad : ℝ := 8 * (2 * ((r + 1 : ℕ) : ℝ)) ^ (r + 2) * ((r + 3).factorial : ℝ)
  let Cnext : ℝ := max (Cl * A ^ Dl + 2) (max (3 * ((2 ^ r : ℕ) : ℝ) + 8) Cpad)
  have hCnext_pos : 0 < Cnext := by
    have h1 : (0 : ℝ) < Cl * A ^ Dl + 2 := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hCnext_ge_main : Cl * A ^ Dl + 2 ≤ Cnext := le_max_left _ _
  have hCnext_ge_cos : 3 * ((2 ^ r : ℕ) : ℝ) + 8 ≤ Cnext :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCnext_ge_pad : Cpad ≤ Cnext :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCnext_ge1 : 1 ≤ Cnext := by linarith [show (0 : ℝ) < Cl * A ^ Dl by positivity]
  refine ⟨Cnext, hCnext_pos, Dnext, ?_⟩
  intro N ε h hN hεpos hεle1 hhbd hhsupp L u s b M η hgt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hεpos).mpr hεle1)
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have hEnext_ge_C : Cnext ≤ Cnext * u ^ Dnext := by
    have : (1 : ℝ) ≤ u ^ Dnext := one_le_pow₀ hu1
    nlinarith
  have hEnext_ge1 : 1 ≤ Cnext * u ^ Dnext := hCnext_ge1.trans hEnext_ge_C
  have hs_eq : s = r := rfl
  rcases h2 r hr N ε h hN hεpos hεle1 hhbd hhsupp hgt with ⟨α, β, hcos⟩ | ⟨H, hHsub, hHcard, hHgt⟩
  · have hM_ge_2pi : 2 * Real.pi ≤ M := by
      have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        rw [← Real.exp_nat_mul] at h3
        norm_num at h3
        exact h3
      have h3le : (3 : ℝ) ≤ Cnext * u ^ Dnext := by
        have h8le : (8 : ℝ) ≤ Cnext := by
          have : (0 : ℝ) ≤ 3 * ((2 ^ r : ℕ) : ℝ) := by positivity
          linarith
        linarith
      exact hpi.le.trans (h8.trans (Real.exp_le_exp.mpr h3le))
    have hnil : IsNilP s b M (fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β))) :=
      cos_linear_isNilP (by omega) (by dsimp [b]; omega) hM_ge_2pi α β
    refine ⟨fun n => Real.cos (2 * Real.pi * (α * (n : ℝ) + β)), hnil, ?_⟩
    have hη_le : η ≤ ε ^ (3 * 2 ^ r) / 2 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have hexp_eq : ε ^ (3 * 2 ^ r) / 2 =
          Real.exp (-(Real.log 2 + ((3 * 2 ^ r : ℕ) : ℝ) * Real.log (1 / ε))) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_nat_mul, Real.exp_log (div_pos zero_lt_one hεpos), one_div, inv_pow,
          mul_inv, inv_inv]
        ring
      rw [hexp_eq]
      apply Real.exp_le_exp.mpr
      have huD : u ≤ u ^ Dnext := by
        have hD1 : 1 ≤ Dnext := le_max_right _ _
        calc u = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ Dnext := pow_le_pow_right₀ hu1 hD1
      have hcoef : Real.log 2 + ((3 * 2 ^ r : ℕ) : ℝ) * Real.log (1 / ε) ≤
          (3 * ((2 ^ r : ℕ) : ℝ) + 8) * u := by
        have hcast : ((3 * 2 ^ r : ℕ) : ℝ) = 3 * ((2 ^ r : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast]
        have h1 : 3 * ((2 ^ r : ℕ) : ℝ) * Real.log (1 / ε) ≤ 3 * ((2 ^ r : ℕ) : ℝ) * u :=
          mul_le_mul_of_nonneg_left (by dsimp [u]; linarith) (by positivity)
        have h2 : (1 : ℝ) ≤ 8 * u := by linarith only [hu1]
        linarith only [hlog2, h1, h2]
      have hstep1 : (3 * ((2 ^ r : ℕ) : ℝ) + 8) * u ≤ Cnext * u ^ Dnext := by
        calc (3 * ((2 ^ r : ℕ) : ℝ) + 8) * u
            ≤ Cnext * u := mul_le_mul_of_nonneg_right hCnext_ge_cos (by linarith)
          _ ≤ Cnext * u ^ Dnext := mul_le_mul_of_nonneg_left huD hCnext_pos.le
      linarith
    exact (mul_le_mul_of_nonneg_right hη_le hNpos.le).trans hcos
  · let ε1 : ℝ := ε ^ 2 / 2
    have hε1pos : 0 < ε1 := by dsimp [ε1]; positivity
    have hε1le1 : ε1 ≤ 1 := by
      have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hεpos.le hεle1
      dsimp [ε1]; linarith
    let u1 : ℝ := 1 + Real.log (1 / ε1)
    let br : ℕ := ⌊Cr * u1 ^ Dr⌋₊ + 1
    let Mr : ℝ := Real.exp (Cr * u1 ^ Dr)
    let ηr : ℝ := Real.exp (-(Cr * u1 ^ Dr))
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hu1_ge1 : 1 ≤ u1 := by
      have : 0 ≤ Real.log (1 / ε1) := Real.log_nonneg ((one_le_div hε1pos).mpr hε1le1)
      dsimp [u1]; linarith
    have hu1_le : u1 ≤ 2 * u := by
      have hdiv : 1 / ε1 = 2 * (1 / ε) ^ 2 := by dsimp [ε1]; field_simp
      dsimp [u1, u]
      rw [hdiv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith
    have hEr_nonneg : 0 ≤ Cr * u1 ^ Dr := by positivity
    have hMr_ge1 : 1 ≤ Mr := Real.one_le_exp hEr_nonneg
    have hηr_pos : 0 < ηr := Real.exp_pos _
    have hηr_le1 : ηr ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    let δ : ℝ := ε ^ (2 ^ (r + 1)) / 8
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδle1 : δ ≤ 1 := by
      have : ε ^ (2 ^ (r + 1)) ≤ 1 := pow_le_one₀ hεpos.le hεle1
      dsimp [δ]; linarith
    have hcorr_all : ∀ a ∈ H, ∃ φ : ℕ → ℝ, IsNilP (r - 1) br Mr φ ∧
        ηr * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * φ x| := by
      intro a ha
      let ha_fn (x : ℕ) : ℝ := h x * h (x + a)
      have hha_bd : ∀ x, |ha_fn x| ≤ 1 := by
        intro x
        dsimp [ha_fn]
        rw [abs_mul]
        calc |h x| * |h (x + a)| ≤ 1 * 1 := mul_le_mul (hhbd x) (hhbd (x + a)) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hha_supp : ∀ x ∉ Icc 1 N, ha_fn x = 0 := by
        intro x hx
        dsimp [ha_fn]
        rw [hhsupp x hx, zero_mul]
      exact hspec_r N ε1 ha_fn hN hε1pos hε1le1 hha_bd hha_supp (hHgt a ha)
    obtain ⟨φ, hφ_nil, hφ_corr⟩ :=
      hlift N br Mr ηr δ h H hN (by dsimp [br]; omega) hMr_ge1 hηr_pos hηr_le1 hδpos hδle1
        hhbd hhsupp hHsub hHcard hcorr_all
    let K : ℝ := (br : ℝ) + Real.log Mr + Real.log (1 / ηr) + Real.log (1 / δ) + 1
    let b2 : ℕ := ⌊Cl * K ^ Dl⌋₊ + 1
    let M2 : ℝ := Real.exp (Cl * K ^ Dl)
    let η2 : ℝ := Real.exp (-(Cl * K ^ Dl))
    have hK_le : K ≤ A * u ^ P := by
      have hbr_le : (br : ℝ) ≤ Cr * u1 ^ Dr + 1 := by
        dsimp [br]
        push_cast
        linarith [Nat.floor_le hEr_nonneg]
      have hlogMr : Real.log Mr = Cr * u1 ^ Dr := Real.log_exp _
      have hlogηr : Real.log (1 / ηr) = Cr * u1 ^ Dr := by
        dsimp [ηr]
        rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have hlog8 : Real.log 8 ≤ 3 := by
        have h8e : (8 : ℝ) ≤ Real.exp 3 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
          rw [← Real.exp_nat_mul] at h3
          norm_num at h3
          exact h3
        calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h8e
          _ = 3 := Real.log_exp 3
      have hlogδ : Real.log (1 / δ) ≤ (((2 ^ (r + 1) : ℕ) : ℝ) + 3) * u := by
        have hdiv : 1 / δ = 8 * (1 / ε) ^ (2 ^ (r + 1)) := by
          dsimp [δ]
          rw [one_div, inv_div, div_eq_mul_inv, ← inv_pow, ← one_div]
        rw [hdiv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hmul1 : ((2 ^ (r + 1) : ℕ) : ℝ) * Real.log (1 / ε) ≤
            ((2 ^ (r + 1) : ℕ) : ℝ) * u :=
          mul_le_mul_of_nonneg_left (by dsimp [u]; linarith) (by positivity)
        have hmul2 : (3 : ℝ) ≤ 3 * u := by linarith only [hu1]
        linarith only [hlog8, hmul1, hmul2]
      have hEr_le : Cr * u1 ^ Dr ≤ Cr * (2 : ℝ) ^ Dr * u ^ P := by
        have h1 : u1 ^ Dr ≤ (2 * u) ^ Dr := pow_le_pow_left₀ (by linarith only [hu1_ge1]) hu1_le Dr
        have h2 : u ^ Dr ≤ u ^ P := pow_le_pow_right₀ hu1 (le_max_left _ _)
        calc Cr * u1 ^ Dr ≤ Cr * (2 * u) ^ Dr := mul_le_mul_of_nonneg_left h1 hCr.le
          _ = Cr * (2 : ℝ) ^ Dr * u ^ Dr := by rw [mul_pow]; ring
          _ ≤ Cr * (2 : ℝ) ^ Dr * u ^ P := mul_le_mul_of_nonneg_left h2 (by positivity)
      have huP : u ≤ u ^ P := by
        calc u = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ P := pow_le_pow_right₀ hu1 (le_max_right _ _)
      have h1P : (1 : ℝ) ≤ u ^ P := one_le_pow₀ hu1
      have hlogδP : (((2 ^ (r + 1) : ℕ) : ℝ) + 3) * u ≤ (((2 ^ (r + 1) : ℕ) : ℝ) + 3) * u ^ P :=
        mul_le_mul_of_nonneg_left huP (by positivity)
      have hK_eq : K = (br : ℝ) + Cr * u1 ^ Dr + Cr * u1 ^ Dr + Real.log (1 / δ) + 1 := by
        dsimp [K]; rw [hlogMr, hlogηr]
      have hA_eq : A * u ^ P =
          3 * (Cr * (2 : ℝ) ^ Dr * u ^ P) + (((2 ^ (r + 1) : ℕ) : ℝ) + 3) * u ^ P + 2 * u ^ P := by
        dsimp [A]; ring
      rw [hK_eq, hA_eq]
      linarith only [hbr_le, hEr_le, hlogδ, hlogδP, h1P]
    have hK_nonneg : 0 ≤ K := by
      have h1 : 0 ≤ Real.log Mr := Real.log_nonneg hMr_ge1
      have h2 : 0 ≤ Real.log (1 / ηr) := Real.log_nonneg ((one_le_div hηr_pos).mpr hηr_le1)
      have h3 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδpos).mpr hδle1)
      have hbr0 : (0 : ℝ) ≤ (br : ℝ) := by positivity
      dsimp [K]
      linarith only [hbr0, h1, h2, h3]
    have hE2_le : Cl * K ^ Dl + 2 ≤ Cnext * u ^ Dnext := by
      have hKD : K ^ Dl ≤ (A * u ^ P) ^ Dl := pow_le_pow_left₀ hK_nonneg hK_le Dl
      have hpow_le : u ^ (P * Dl) ≤ u ^ Dnext := pow_le_pow_right₀ hu1 (le_max_left _ _)
      have h1D : (1 : ℝ) ≤ u ^ Dnext := one_le_pow₀ hu1
      have hstep1 : Cl * K ^ Dl ≤ Cl * (A * u ^ P) ^ Dl := mul_le_mul_of_nonneg_left hKD hCl.le
      have hstep2 : Cl * A ^ Dl * u ^ (P * Dl) ≤ Cl * A ^ Dl * u ^ Dnext :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      calc Cl * K ^ Dl + 2
          ≤ Cl * (A * u ^ P) ^ Dl + 2 := by linarith only [hstep1]
        _ = Cl * A ^ Dl * u ^ (P * Dl) + 2 := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ Cl * A ^ Dl * u ^ Dnext + 2 * u ^ Dnext :=
            add_le_add hstep2 (by linarith only [h1D])
        _ = (Cl * A ^ Dl + 2) * u ^ Dnext := by ring
        _ ≤ Cnext * u ^ Dnext := mul_le_mul_of_nonneg_right hCnext_ge_main (by positivity)
    have hb2_le : b2 ≤ b := by
      dsimp [b2, b]
      have hfl : ⌊Cl * K ^ Dl⌋₊ ≤ ⌊Cnext * u ^ Dnext⌋₊ :=
        Nat.floor_mono (by linarith only [hE2_le])
      omega
    have hM2_ge1 : 1 ≤ M2 := Real.one_le_exp (by positivity)
    have h4M2_le : 4 * M2 ≤ M := by
      have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        exact hsq
      calc 4 * M2 ≤ Real.exp 2 * Real.exp (Cl * K ^ Dl) :=
            mul_le_mul_of_nonneg_right h4e2 (Real.exp_pos _).le
        _ = Real.exp (Cl * K ^ Dl + 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (Cnext * u ^ Dnext) := Real.exp_le_exp.mpr hE2_le
    have hpoly_le : 8 * (((s + 1 : ℕ) : ℝ) * (b : ℝ)) ^ (s + 2) ≤ M := by
      rw [hs_eq]
      dsimp [b, M]
      exact poly_le_exp_of_large hEnext_ge1 (hCnext_ge_pad.trans hEnext_ge_C)
    have hmax_le : max (4 * M2) (8 * (((s + 1) * b : ℝ) ^ (s + 2))) ≤ M := by
      apply max_le h4M2_le
      simpa [Nat.cast_add, Nat.cast_one] using hpoly_le
    have hφ_nil_s : IsNilP s b2 M2 φ :=
      isNilP_cast (show r - 1 + 1 = s by omega) hφ_nil
    have hφ_pad : IsNilP s b M φ :=
      h3 s b2 b M2 M φ (by omega) (by dsimp [b2]; omega) hb2_le hM2_ge1 hmax_le hφ_nil_s
    have hη_le : η ≤ η2 := by
      dsimp [η, η2]
      apply Real.exp_le_exp.mpr
      linarith only [hE2_le]
    exact ⟨φ, hφ_pad, (mul_le_mul_of_nonneg_right hη_le hNpos.le).trans hφ_corr⟩

private theorem inv_all (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ r : ℕ, 2 ≤ r → InvProp r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h2eq : r + 1 = 2
    · rw [h2eq]
      exact h1
    · exact step_inv h2 h3 h4 (by omega) (ih (by omega))

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 r hr
  exact inv_all h1 h2 h3 h4 r (by omega)

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
