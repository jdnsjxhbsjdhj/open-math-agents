import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
Reduction of the free-product corner estimate `mo-478297.R1.H2.R1.H4.R1.H4.R1.H1` to four lemmas.
The mathematical route is that of Sections 3 to 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates` (OpenAI, 23 September 2026).

- `H1`: symmetrization and word structure (Lemmas 3.3 to 3.5 there).
- `H2`: full columns from a small corner (Lemma 4.1 there).
- `H3`: propagation along repeated letters (Lemma 4.2 there).
- `H4`: free compression and Fourier coefficients (Lemmas 5.1 and 5.2 and formula (32) there).

`main` compares `K` with its values on the words `e (s d)^k`, `k < N`, and tests the commutator with
the corner element `h` of `H4` against the constant vector; the Hankel part has a uniform lower bound.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

/-- Symmetrization and word structure: `G` may be replaced by an operator `K` that also commutes with
the conjugation action of the unitary groups of the matrix algebras. By invariant theory `K` and `K*`
preserve the word levels and act only on the `A` letters of a word with one repeated `D` letter. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (ε : ℝ) (G e s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → 0 ≤ ε → (∀ x ∈ D, G * x = x * G) → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖) → s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∃ K : E →L[ℂ] E, (∀ x ∈ D, K * x = x * K) ∧
      (∀ x ∈ L, e * x = x → x * e = x → ‖K * x - x * K‖ ≤ ε * ‖x‖) ∧
      (∀ a ∈ A, ∀ b ∈ A, ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ = ⟪(G * s - s * G) (a Ω), b Ω⟫_ℂ) ∧
      ∀ T : E →L[ℂ] E, (T = K ∨ T = star K) →
        (∀ a ∈ A, T (a Ω) ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω}) ∧
        (∀ (k : ℕ), ∀ a ∈ A, ∀ u ∈ D, ∀ v ∈ D, ∀ x ∈ D, ∀ y ∈ D,
          ‖x Ω‖ = 1 → ‖y Ω‖ = 1 → ⟪x Ω, Ω⟫_ℂ = 0 → ⟪y Ω, Ω⟫_ℂ = 0 →
          ‖(T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)‖ * ‖v Ω‖ =
            ‖(T * (v * (s * y) ^ k) - v * (s * y) ^ k * T) (a Ω)‖ * ‖u Ω‖) ∧
        ∀ (j k : ℕ), j ≠ k → ∀ a ∈ A, ∀ u ∈ D, ∀ x ∈ D, ‖x Ω‖ = 1 → ⟪x Ω, Ω⟫_ℂ = 0 →
          ⟪(T * (u * (s * x) ^ j) - u * (s * x) ^ j * T) (a Ω),
            (T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)⟫_ℂ = 0

/-- Full columns: an operator that commutes with `D` and has small commutators with one corner of `L`
is close to a right multiplication on each column `L r` with `r` of small trace. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (ε : ℝ) (G e : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → 0 ≤ ε → (∀ x ∈ D, G * x = x * G) → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    (∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖) →
    ∀ r ∈ L, IsStarProjection r → (⟪r Ω, Ω⟫_ℂ).re ≤ 1 / (N : ℝ) →
      ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖G ((x * r) Ω) - (x * b) Ω‖ ≤ c * ε * ‖(x * r) Ω‖

/-- Propagation: the column estimate controls the commutator with the words `u (s x)^k` for suitable
unit letters `u, x ∈ D`, with an error that does not depend on `k`. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (t δ : ℝ) (T s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 → 0 < t → 0 ≤ δ → (∀ x ∈ D, T * x = x * T) →
    (∀ a ∈ A, T (a Ω) ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω}) →
    (∀ r ∈ L, IsStarProjection r → (⟪r Ω, Ω⟫_ℂ).re ≤ t →
      ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖T ((x * r) Ω) - (x * b) Ω‖ ≤ δ * ‖(x * r) Ω‖) →
    ∀ (k : ℕ), ∀ a ∈ A, ∀ η : ℝ, 0 < η → ∃ u ∈ D, ∃ x ∈ D,
      ‖u Ω‖ = 1 ∧ ‖x Ω‖ = 1 ∧ ⟪x Ω, Ω⟫_ℂ = 0 ∧
      ‖(T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)‖ ≤ 2 * δ * ‖a Ω‖ + η

/-- Free compression and Hankel form: the corner `e L e` contains an element of norm at most `6 / N`
whose compression to the words `e (s d)^k` is an explicit Toeplitz plus Hankel form. -/
def H4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e ∧
      (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∃ h ∈ L, e * h = h ∧ h * e = h ∧ ‖h‖ ≤ 6 / (N : ℝ) ∧
        ∀ (j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
          ⟪(h * (e * (s * d) ^ k)) (a Ω), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
            ((2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k))) : ℝ) : ℂ)
              * ⟪a Ω, b Ω⟫_ℂ +
            ((2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) + k + 1) / (2 * N)) /
              (Real.pi * ((j : ℝ) + k + 1))) : ℝ) : ℂ) * ⟪(s * a) Ω, b Ω⟫_ℂ

section Helpers

private lemma norm_sum_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : ℕ → E) (N : ℕ) (C : ℝ) (hC : 0 ≤ C) (hR : ∀ k, ‖R k‖ ^ 2 ≤ C ^ 2 / N) (hN : 0 < N)
    (ho : ∀ j k, j ≠ k → ⟪R j, R k⟫_ℂ = 0) : ‖∑ k ∈ Finset.range N, R k‖ ≤ C := by
  have h1 : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, R k‖ ^ 2 ≤ n * (C ^ 2 / N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : ⟪∑ k ∈ Finset.range n, R k, R n⟫_ℂ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k hk => ho k n (by have := Finset.mem_range.mp hk; omega)
      have h2 := norm_add_sq (𝕜 := ℂ) (∑ k ∈ Finset.range n, R k) (R n)
      rw [h0] at h2
      simp only [map_zero, mul_zero, add_zero] at h2
      rw [h2]
      push_cast
      nlinarith [hR n]
  have h2 := h1 N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hN'.ne'] at h2
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp h2

private lemma hankel_lower (N : ℕ) (hN : 2 ≤ N) (j k : ℕ) (hj : j < N) (hk : k < N) :
    1 / (Real.pi ^ 2 * N) ≤ Real.sin (((j : ℝ) + k + 1) / (2 * N)) / (Real.pi * ((j : ℝ) + k + 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) < (j : ℝ) + k + 1 := by positivity
  have hjk : (j : ℝ) + k + 1 ≤ 2 * N := by exact_mod_cast (by omega : j + k + 1 ≤ 2 * N)
  have hx1 : ((j : ℝ) + k + 1) / (2 * N) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hjk
  have hs := Real.mul_le_sin (x := ((j : ℝ) + k + 1) / (2 * N)) (by positivity)
    (by linarith [Real.pi_gt_three])
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hs
  field_simp

private lemma word_bound {E : Type*} [NormedAddCommGroup E] {R Q : E} {p q δ α : ℝ}
    (hq : q = 1) (hp : 0 ≤ p) (h : ‖R‖ * q = ‖Q‖ * p) (hQ : ‖Q‖ ≤ α + δ) :
    ‖R‖ ≤ (α + δ) * p := by
  rw [hq, mul_one] at h
  rw [h]
  exact mul_le_mul_of_nonneg_right hQ hp

private lemma final_arith {n X x y ε c σ : ℝ} (hn : 0 < n) (hσ : 2 / (Real.pi ^ 2 * n) ≤ σ)
    (hX : 0 ≤ X)
    (h : σ * X ≤ 6 / n * (ε + 4 * (c * ε)) * x * y) :
    X ≤ 3 * Real.pi ^ 2 * (1 + 4 * c) * ε * x * y := by
  have hpi := Real.pi_pos
  have h1 : 2 / (Real.pi ^ 2 * n) * X ≤ 6 / n * (ε + 4 * (c * ε)) * x * y :=
    (mul_le_mul_of_nonneg_right hσ hX).trans h
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi ^ 2 * n / 2)
  have e1 : Real.pi ^ 2 * n / 2 * (2 / (Real.pi ^ 2 * n) * X) = X := by field_simp
  have e2 : Real.pi ^ 2 * n / 2 * (6 / n * (ε + 4 * (c * ε)) * x * y) =
      3 * Real.pi ^ 2 * (1 + 4 * c) * ε * x * y := by field_simp; ring
  rwa [e1, e2] at h2

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨c, hc, h2⟩ := h2
  refine ⟨3 * Real.pi ^ 2 * (1 + 4 * c), by positivity, ?_⟩
  intro E _ _ _ L D A F Ω N ε G e s hΩ htr hcyc hL hF hFm hD hA hfree hN hε hG heD hep heτ hcor
    hsA hss hs2 hs0 a ha b hb
  obtain ⟨K, hKD, hKcor, hKeq, hKT⟩ := h1 E L D A F Ω N ε G e s hΩ htr hcyc hL hF hFm hD hA hfree
    hN hε hG heD hep heτ hcor hsA hss hs2 hs0
  obtain ⟨d, hdD, hds, hd2, hd0, hde, hWn, h, hhL, heh, hhe, hhn, hform⟩ :=
    h4 E L D A F Ω N e s hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ hsA hss hs2 hs0
  rw [← hKeq a ha b hb]
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hδ : 0 ≤ c * ε := by positivity
  -- the letters `e` and `d`
  have hadj : ∀ (x : E →L[ℂ] E) (ξ η : E), ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
    intro x ξ η
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hdn : ‖d Ω‖ = 1 := by
    have h5 : ⟪d Ω, d Ω⟫_ℂ = 1 := by
      rw [hadj, hds, ← mul_apply_eq_comp, hd2, one_apply_eq_self,
        inner_self_eq_norm_sq_to_K, hΩ]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at h5
    have h6 : ((‖d Ω‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h5
    have h7 : ‖d Ω‖ ^ 2 = 1 := Complex.ofReal_injective h6
    nlinarith [norm_nonneg (d Ω)]
  have hen : ‖e Ω‖ ^ 2 = 1 / N := by
    have h5 : ⟪e Ω, e Ω⟫_ℂ = 1 / (N : ℂ) := by
      rw [hadj, hep.isSelfAdjoint.star_eq]
      rw [← heτ, hadj e Ω Ω, hep.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
        hep.isIdempotentElem.eq]
    rw [inner_self_eq_norm_sq_to_K] at h5
    have h6 : ((‖e Ω‖ ^ 2 : ℝ) : ℂ) = ((1 / N : ℝ) : ℂ) := by push_cast; exact h5
    exact_mod_cast h6
  set W : E →L[ℂ] E := ∑ k ∈ Finset.range N, e * (s * d) ^ k with hW
  -- error of the two operators on the word sum
  have herr : ∀ T : E →L[ℂ] E, (T = K ∨ T = star K) → (∀ x ∈ D, T * x = x * T) →
      (∀ x ∈ L, e * x = x → x * e = x → ‖T * x - x * T‖ ≤ ε * ‖x‖) →
      ∀ v ∈ A, ‖(T * W - W * T) (v Ω)‖ ≤ 2 * (c * ε) * ‖v Ω‖ := by
    intro T hT hTD hTcor v hv
    obtain ⟨t1, t2, t3⟩ := hKT T hT
    have hcol := h2 E L D A F Ω N ε T e hΩ htr hcyc hL hF hFm hD hA hfree hN hε hTD heD hep heτ hTcor
    have hprop := h3 E L D A F Ω (1 / (N : ℝ)) (c * ε) T s hΩ htr hcyc hL hF hFm hD hA hfree
      hsA hss hs2 hs0 (by positivity) hδ hTD t1 hcol
    have hk : ∀ k : ℕ, ‖(T * (e * (s * d) ^ k) - e * (s * d) ^ k * T) (v Ω)‖ ≤
        2 * (c * ε) * ‖v Ω‖ * ‖e Ω‖ := by
      intro k
      have h7 : ∀ η : ℝ, 0 < η → ‖(T * (e * (s * d) ^ k) - e * (s * d) ^ k * T) (v Ω)‖ ≤
          (2 * (c * ε) * ‖v Ω‖ + η) * ‖e Ω‖ := by
        intro η hη
        obtain ⟨u, huD, x, hxD, hu, hx, hx0, hb⟩ := hprop k v hv η hη
        exact word_bound hu (norm_nonneg _)
          (t2 k v hv e heD u huD d hdD x hxD hdn hx hd0 hx0) hb
      apply le_of_forall_pos_le_add
      intro η hη
      have hp : 0 < ‖e Ω‖ + 1 := by positivity
      refine (h7 (η / (‖e Ω‖ + 1)) (by positivity)).trans ?_
      have h8 : η / (‖e Ω‖ + 1) * ‖e Ω‖ ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hp]
        nlinarith [norm_nonneg (e Ω)]
      linarith [add_mul (2 * (c * ε) * ‖v Ω‖) (η / (‖e Ω‖ + 1)) ‖e Ω‖]
    have hsum : (T * W - W * T) (v Ω) =
        ∑ k ∈ Finset.range N, (T * (e * (s * d) ^ k) - e * (s * d) ^ k * T) (v Ω) := by
      rw [hW, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ContinuousLinearMap.sum_apply]
    rw [hsum]
    refine norm_sum_orth _ N _ (by positivity) (fun k => ?_) hN0
      (fun j k hjk => t3 j k hjk v hv e heD d hdD hdn hd0)
    have h9 := pow_le_pow_left₀ (norm_nonneg _) (hk k) 2
    refine h9.trans (le_of_eq ?_)
    rw [mul_pow, hen]; ring
  have hsD : ∀ x ∈ D, star K * x = x * star K := by
    intro x hx
    have h5 := congrArg star (hKD (star x) (star_mem hx))
    rw [star_mul, star_mul, star_star] at h5
    exact h5.symm
  have hscor : ∀ x ∈ L, e * x = x → x * e = x → ‖star K * x - x * star K‖ ≤ ε * ‖x‖ := by
    intro x hx hx1 hx2
    have h5 := hKcor (star x) (star_mem hx)
      (by have := congrArg star hx2; rwa [star_mul, hep.isSelfAdjoint.star_eq] at this)
      (by have := congrArg star hx1; rwa [star_mul, hep.isSelfAdjoint.star_eq] at this)
    rw [norm_star] at h5
    have h6 : star K * x - x * star K = -star (K * star x - star x * K) := by
      rw [star_sub, star_mul, star_mul, star_star]; abel
    rw [h6, norm_neg, norm_star]
    exact h5
  have hR := herr K (Or.inl rfl) hKD hKcor a ha
  have hR' := herr (star K) (Or.inr rfl) hsD hscor b hb
  -- the sesquilinear form of the corner element on word sums
  obtain ⟨σ₀, σ, hσ, hB⟩ : ∃ σ₀ σ : ℝ, 2 / (Real.pi ^ 2 * N) ≤ σ ∧ ∀ v ∈ A, ∀ z ∈ A,
      ⟪(h * W) (v Ω), W (z Ω)⟫_ℂ = (σ₀ : ℂ) * ⟪v Ω, z Ω⟫_ℂ + (σ : ℂ) * ⟪s (v Ω), z Ω⟫_ℂ := by
    refine ⟨∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k))),
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        2 / (N : ℝ) ^ 2 * (Real.sin (((j : ℝ) + k + 1) / (2 * N)) /
              (Real.pi * ((j : ℝ) + k + 1))), ?_, ?_⟩
    · have h5 : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          2 / (N : ℝ) ^ 2 * (1 / (Real.pi ^ 2 * N)) = 2 / (Real.pi ^ 2 * N) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [← h5]
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left
        (hankel_lower N hN j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)) (by positivity)
    · intro v hv z hz
      have e1 : (h * W) (v Ω) = ∑ k ∈ Finset.range N, (h * (e * (s * d) ^ k)) (v Ω) := by
        rw [hW, Finset.mul_sum, ContinuousLinearMap.sum_apply]
      have e2 : W (z Ω) = ∑ j ∈ Finset.range N, (e * (s * d) ^ j) (z Ω) := by
        rw [hW, ContinuousLinearMap.sum_apply]
      rw [e1, e2, sum_inner]
      simp_rw [inner_sum]
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hform j k v hv z hz
  have hcl1 : ∀ z ∈ A, ∀ ξ ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω},
      ⟪(h * W) ξ, W (z Ω)⟫_ℂ = (σ₀ : ℂ) * ⟪ξ, z Ω⟫_ℂ + (σ : ℂ) * ⟪s ξ, z Ω⟫_ℂ := by
    intro z hz ξ hξ
    refine closure_minimal (t := {ξ : E | ⟪(h * W) ξ, W (z Ω)⟫_ℂ =
      (σ₀ : ℂ) * ⟪ξ, z Ω⟫_ℂ + (σ : ℂ) * ⟪s ξ, z Ω⟫_ℂ}) ?_ ?_ hξ
    · rintro _ ⟨v, hv, rfl⟩; exact hB v hv z hz
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have hcl2 : ∀ v ∈ A, ∀ ξ ∈ closure {ξ : E | ∃ b ∈ A, ξ = b Ω},
      ⟪(h * W) (v Ω), W ξ⟫_ℂ = (σ₀ : ℂ) * ⟪v Ω, ξ⟫_ℂ + (σ : ℂ) * ⟪s (v Ω), ξ⟫_ℂ := by
    intro v hv ξ hξ
    refine closure_minimal (t := {ξ : E | ⟪(h * W) (v Ω), W ξ⟫_ℂ =
      (σ₀ : ℂ) * ⟪v Ω, ξ⟫_ℂ + (σ : ℂ) * ⟪s (v Ω), ξ⟫_ℂ}) ?_ ?_ hξ
    · rintro _ ⟨z, hz, rfl⟩; exact hB v hv z hz
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have k1 := hcl1 b hb _ ((hKT K (Or.inl rfl)).1 a ha)
  have k2 := hcl2 a ha _ ((hKT (star K) (Or.inr rfl)).1 b hb)
  -- the identity
  have key : (σ : ℂ) * ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ =
      ⟪(K * h - h * K) (W (a Ω)), W (b Ω)⟫_ℂ + ⟪h ((K * W - W * K) (a Ω)), W (b Ω)⟫_ℂ
        - ⟪h (W (a Ω)), (star K * W - W * star K) (b Ω)⟫_ℂ := by
    simp only [ContinuousLinearMap.sub_apply, mul_apply_eq_comp, map_sub, inner_sub_left,
      inner_sub_right] at k1 k2 ⊢
    rw [k1, k2, hadj K (h (W (a Ω))) (W (b Ω)), hadj K (s (a Ω)) (b Ω), hadj K (a Ω) (b Ω)]
    ring
  have hWa := hWn a ha
  have hWb := hWn b hb
  have hhc : ‖K * h - h * K‖ ≤ ε * (6 / N) :=
    (hKcor h hhL heh hhe).trans (mul_le_mul_of_nonneg_left hhn hε)
  have b1 : ‖⟪(K * h - h * K) (W (a Ω)), W (b Ω)⟫_ℂ‖ ≤ ε * (6 / N) * ‖a Ω‖ * ‖b Ω‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul (((K * h - h * K).le_opNorm _).trans ?_) hWb (norm_nonneg _) (by positivity)
    exact mul_le_mul hhc hWa (norm_nonneg _) (by positivity)
  have b2 : ‖⟪h ((K * W - W * K) (a Ω)), W (b Ω)⟫_ℂ‖ ≤
      6 / N * (2 * (c * ε) * ‖a Ω‖) * ‖b Ω‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul ((h.le_opNorm _).trans ?_) hWb (norm_nonneg _) (by positivity)
    exact mul_le_mul hhn hR (norm_nonneg _) (by positivity)
  have b3 : ‖⟪h (W (a Ω)), (star K * W - W * star K) (b Ω)⟫_ℂ‖ ≤
      6 / N * ‖a Ω‖ * (2 * (c * ε) * ‖b Ω‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul ((h.le_opNorm _).trans ?_) hR' (norm_nonneg _) (by positivity)
    exact mul_le_mul hhn hWa (norm_nonneg _) (by positivity)
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ
  refine final_arith hN' hσ (norm_nonneg _) ?_
  have h10 : σ * ‖⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ‖ =
      ‖(σ : ℂ) * ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0]
  rw [h10, key]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  ring

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1
