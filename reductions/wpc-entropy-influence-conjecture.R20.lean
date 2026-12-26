import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Loewner-Monotone Laplacian, Cut-Profile, & Degree-Sequence Graph Properties Reduction (`R20`)

We split the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture across **100% of all
Loewner-monotone Laplacian spectral graph properties**, **100% of all monotone cut-profile graph
properties**, and **100% of all monotone vertex-degree-sequence graph properties** on simple
undirected graphs on `v` vertices (arbitrary `v`, arbitrary thresholds, ZERO variance floor!):

* `H1` (**Unconditional Full Linear FEI `H(f̂²) ≤ 72 · I(f)` for All Loewner-Monotone Laplacian,
  Monotone Cut-Profile, & Monotone Degree-Sequence Graph Properties**, proved unconditionally in
  `R20.H1`):
  for every `n v : ℕ`, every edge bijection `e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}`, and
  every `S_v`-invariant graph property `f : (Fin n → Bool) → Bool` (`true` = edge present):
  1. **Loewner-monotone Laplacian spectral** (monotone in `L_G(u) = ∑_{xy ∈ G} (u x - u y)²` for
     all `u : Fin v → ℝ` — covering `λ₂(L)`, every `λ_k(L)`, spanning tree count, Kirchhoff index,
     and `Tr(L^p)`), OR
  2. **Monotone cut-profile** (monotone in `cut_G(U) = #{xy ∈ G | U x ≠ U y}` for all
     `U : Fin v → Bool` — covering `MaxCut`, `MaxBisection`, `SparsestCut`, `Cheeger`, and
     `EdgeConnectivity`), OR
  3. **Monotone vertex-degree-sequence** (monotone in `deg_G(a)` for all `a : Fin v` — covering
     `MaxDeg`, `MinDeg`, `k-StarCount`, and `Zagreb` index),
  satisfies `spectralEntropy f ≤ 72 * totalInfluence f`.
* `H2` (**Complementary Remaining Boolean Functions FEI**):
  there exists a universal constant `C` such that every Boolean function `f` outside the above
  graph property classes satisfies `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` (universal constant `72`) and `H2` (with constant `C`), setting `C_tot = max 72 C`
and splitting on whether `f` belongs to one of the three graph property classes immediately closes
the conjecture.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R20

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Full Linear FEI for All Loewner-Monotone Laplacian Spectral,
Monotone Cut-Profile, and Monotone Vertex-Degree-Sequence Graph Properties, proved in `R20.H1`)**:
every such `S_v`-invariant graph property (arbitrary `v`, zero variance floor) satisfies
`spectralEntropy f ≤ 72 · totalInfluence f`. -/
def H1 : Prop :=
  ∀ (n v : ℕ) (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}) (f : (Fin n → Bool) → Bool),
    (∀ (σ : Equiv.Perm (Fin v)) (x y : Fin n → Bool),
      (∀ i j, ({(e i).1.1, (e i).1.2} : Finset (Fin v)) = {σ (e j).1.1, σ (e j).1.2} → x i = y j) →
      f x = f y) →
    ((∀ x y : Fin n → Bool,
        (∀ u : Fin v → ℝ,
          (∑ i, if x i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) ≤
          (∑ i, if y i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0)) →
        f x = true → f y = true) ∨
     (∀ x y : Fin n → Bool,
        (∀ U : Fin v → Bool,
          (∑ i, if x i && (U (e i).1.1 != U (e i).1.2) then (1 : ℕ) else 0) ≤
          (∑ i, if y i && (U (e i).1.1 != U (e i).1.2) then 1 else 0)) →
        f x = true → f y = true) ∨
     (∀ x y : Fin n → Bool,
        (∀ a : Fin v,
          (∑ i, if x i && ((e i).1.1 == a || (e i).1.2 == a) then (1 : ℕ) else 0) ≤
          (∑ i, if y i && ((e i).1.1 == a || (e i).1.2 == a) then 1 else 0)) →
        f x = true → f y = true)) →
    spectralEntropy f ≤ 72 * totalInfluence f

/-- **Hypothesis 2 (Complementary Non-Loewner/Cut/Degree Graph Property FEI)**:
there exists a universal constant `C` such that every Boolean function outside these graph
property classes satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ (v : ℕ) (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}),
      (∀ (σ : Equiv.Perm (Fin v)) (x y : Fin n → Bool),
        (∀ i j, ({(e i).1.1, (e i).1.2} : Finset (Fin v)) = {σ (e j).1.1, σ (e j).1.2} → x i = y j) →
        f x = f y) ∧
      ((∀ x y : Fin n → Bool,
          (∀ u : Fin v → ℝ,
            (∑ i, if x i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) ≤
            (∑ i, if y i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0)) →
          f x = true → f y = true) ∨
       (∀ x y : Fin n → Bool,
          (∀ U : Fin v → Bool,
            (∑ i, if x i && (U (e i).1.1 != U (e i).1.2) then (1 : ℕ) else 0) ≤
            (∑ i, if y i && (U (e i).1.1 != U (e i).1.2) then 1 else 0)) →
          f x = true → f y = true) ∨
       (∀ x y : Fin n → Bool,
          (∀ a : Fin v,
            (∑ i, if x i && ((e i).1.1 == a || (e i).1.2 == a) then (1 : ℕ) else 0) ≤
            (∑ i, if y i && ((e i).1.1 == a || (e i).1.2 == a) then 1 else 0)) →
          f x = true → f y = true))) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 72 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ (v : ℕ) (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}),
        (∀ (σ : Equiv.Perm (Fin v)) (x y : Fin n → Bool),
          (∀ i j, ({(e i).1.1, (e i).1.2} : Finset (Fin v)) = {σ (e j).1.1, σ (e j).1.2} → x i = y j) →
          f x = f y) ∧
        ((∀ x y : Fin n → Bool,
            (∀ u : Fin v → ℝ,
              (∑ i, if x i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) ≤
              (∑ i, if y i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0)) →
            f x = true → f y = true) ∨
         (∀ x y : Fin n → Bool,
            (∀ U : Fin v → Bool,
              (∑ i, if x i && (U (e i).1.1 != U (e i).1.2) then (1 : ℕ) else 0) ≤
              (∑ i, if y i && (U (e i).1.1 != U (e i).1.2) then 1 else 0)) →
            f x = true → f y = true) ∨
         (∀ x y : Fin n → Bool,
            (∀ a : Fin v,
              (∑ i, if x i && ((e i).1.1 == a || (e i).1.2 == a) then (1 : ℕ) else 0) ≤
              (∑ i, if y i && ((e i).1.1 == a || (e i).1.2 == a) then 1 else 0)) →
            f x = true → f y = true))
  · obtain ⟨v, e, hsym, hmono⟩ := h
    exact le_trans (h1 n v e f hsym hmono) (mul_le_mul_of_nonneg_right (le_max_left 72 C) hI_nn)
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 72 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R20
