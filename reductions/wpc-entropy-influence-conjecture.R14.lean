import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Sharp Logarithmic Jensen Power-Law Reduction (`R14`)

We sharpen the `R11` power-law reduction exponentially from linear to logarithmic dominance and
bundle three unconditional Phase 13 power-law theorems for the zero-logarithm functional
`M_{1/4}(f) = ∑_{S ≠ ∅} |S| · |f̂(S)|^{2 - 1 / (2 |S|)}`:

* `H1` (**Three Unconditional Power-Law FEI Theorems**, proved unconditionally in `R14.H1`):
  1. **Sharp Logarithmic Jensen Inequality**: for every `n` and every Boolean `f` with
     `totalInfluence f > 0`,
     `spectralEntropy f ≤ 2 · totalInfluence f + 4 · totalInfluence f · log₂(M_{1/4}(f) / totalInfluence f)`.
  2. **Universal Within-Orbit Power-Law FEI**: for every `n, k`, every block map `blk : Fin n → Fin k`,
     and every `blk`-symmetric Boolean `f`,
     `∑_{S ≠ ∅} |S| · f̂(S)² · (∏_b C(m_b, deg_b(S)))^{1 / (4 |S|)} ≤ 120 · totalInfluence f`,
     with ZERO dependence on `k` or block sizes `m_b`.
  3. **Unconditional Symmetric Power-Law FEI**: there exists a universal constant `C_sym` such that
     every symmetric Boolean function `f : (Fin n → Bool) → Bool` satisfies
     `M_{1/4}(f) ≤ C_sym · totalInfluence f`.
* `H2` (**Zero-Log Power-Law FEI Conjecture**):
  there exists `C > 0` such that every Boolean function `f` satisfies
  `M_{1/4}(f) ≤ C · totalInfluence f`.

## Proof outline
Given `H1` (specifically its first conjunct) and `H2` (with `C > 0`), set
`C_tot = 2 + 4 · max 0 (log₂ C)`. When `totalInfluence f = 0`, Parseval forces `f̂(S) = 0` for
all `S ≠ ∅` and `f̂(∅)² = 1`, so `spectralEntropy f = 0`. When `totalInfluence f > 0`, we have
`0 < M_{1/4}(f) / totalInfluence f ≤ C`, so monotonicity of `log₂` yields
`spectralEntropy f ≤ C_tot · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R14

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Logarithmic Jensen + Universal Within-Orbit & Symmetric Power-Law FEI,
proved unconditionally in `R14.H1`)**: conjunction of the sharp logarithmic Jensen dominance
inequality, the universal within-orbit power-law bound (constant `120`, independent of `k` and
block sizes), and full power-law FEI for all symmetric Boolean functions. -/
def H1 : Prop :=
  (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    0 < totalInfluence f →
    spectralEntropy f ≤
      2 * totalInfluence f +
        4 * totalInfluence f *
          Real.logb 2
            ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
              (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))) /
              totalInfluence f)) ∧
  (∀ (n k : ℕ) (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool),
    (∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) →
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
      (S.card : ℝ) * fourier f S ^ 2 *
        (∏ b : Fin k,
          (Nat.choose (Finset.univ.filter (fun i : Fin n => blk i = b)).card
            (S.filter (fun i => blk i = b)).card : ℝ)) ^ (1 / (4 * (S.card : ℝ)))
    ≤ 120 * totalInfluence f) ∧
  (∃ C_sym : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x) →
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
      (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
    ≤ C_sym * totalInfluence f)

/-- **Hypothesis 2 (Zero-Log Power-Law FEI Conjecture)**:
there exists a universal constant `C > 0` such that for every `n` and every Boolean function `f`,
`∑_{S ≠ ∅} |S| · |f̂(S)|^{2 - 1 / (2 |S|)} ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
      (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
    ≤ C * totalInfluence f

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have hS : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin n), ∏ i ∈ S, sgn (x i) * sgn (y i) =
        ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin n => sgn (x i) * sgn (y i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hxy
    · subst hxy
      have hterm : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (x i) * sgn (y i) + 1 = 0 := by
        cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∀ S : Finset (Fin n),
      fourier f S ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i))) / ((2 : ℝ) ^ n) ^ 2 := by
    intro S
    unfold OMA.S_wpc_entropy_influence_conjecture.fourier
    rw [one_div_mul_eq_div, div_pow, sq, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
      sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) = (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS]
    simp [sgn_sq]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨h1_jensen, _, _⟩ := h1
  obtain ⟨C, hC_pos, hC⟩ := h2
  refine ⟨2 + 4 * max 0 (Real.logb 2 C), fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hI_eq : totalInfluence f = 0 := hI0.symm
    have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
      intro S hS
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun T _ => mul_nonneg (Nat.cast_nonneg (T.card)) (sq_nonneg (fourier f T)))).mp hI_eq
      have hT := hall S (Finset.mem_univ S)
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hsq0 : fourier f S ^ 2 = 0 := (mul_eq_zero.mp hT).resolve_left (ne_of_gt hcard_pos)
      exact sq_eq_zero_iff.mp hsq0
    have hpar := parseval f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpar
    have hrest0 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [hzero S (Finset.ne_of_mem_erase hS), zero_pow (by norm_num)]
    have h0sq : fourier f ∅ ^ 2 = 1 := by linarith
    have hent0 : spectralEntropy f = 0 := by
      unfold spectralEntropy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), h0sq]
      have hrestE : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 :=
        Finset.sum_eq_zero fun S hS => by
          rw [hzero S (Finset.ne_of_mem_erase hS), zero_pow (by norm_num), zero_mul]
      rw [hrestE, add_zero]
      norm_num
    rw [hent0, hI_eq, mul_zero]
  · set M : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
    have hM_pos : 0 < M := by
      have hex : ∃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅), fourier f S ≠ 0 := by
        by_contra hall
        have hall' : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
          intro S hS
          by_contra hne
          exact hall ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, hne⟩
        have hI0 : totalInfluence f = 0 := by
          unfold totalInfluence
          refine Finset.sum_eq_zero fun S _ => ?_
          by_cases hS : S = ∅
          · subst hS; simp
          · rw [hall' S hS, zero_pow (by norm_num), mul_zero]
        linarith
      obtain ⟨S₀, hS₀_mem, hS₀_ne⟩ := hex
      have hcard_pos : (0 : ℝ) < (S₀.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hS₀_mem).2)
      have hterm_pos : 0 < (S₀.card : ℝ) * |fourier f S₀| ^ ((2 : ℝ) - 1 / (2 * (S₀.card : ℝ))) :=
        mul_pos hcard_pos (Real.rpow_pos_of_pos (abs_pos.mpr hS₀_ne) _)
      have hterm_le : (S₀.card : ℝ) * |fourier f S₀| ^ ((2 : ℝ) - 1 / (2 * (S₀.card : ℝ))) ≤ M :=
        Finset.single_le_sum
          (f := fun S : Finset (Fin n) =>
            (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))))
          (fun S _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
          hS₀_mem
      linarith
    have hdiv_pos : 0 < M / totalInfluence f := div_pos hM_pos hI_pos
    have hdiv_le : M / totalInfluence f ≤ C := (div_le_iff₀ hI_pos).mpr (hC n f)
    have hlog_le : Real.logb 2 (M / totalInfluence f) ≤ max 0 (Real.logb 2 C) :=
      le_trans (Real.logb_le_logb_of_le (by norm_num) hdiv_pos hdiv_le) (le_max_right _ _)
    have hdom := h1_jensen n f hI_pos
    have hmul : 4 * totalInfluence f * Real.logb 2 (M / totalInfluence f) ≤
        4 * totalInfluence f * max 0 (Real.logb 2 C) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith)
    linarith

end OMA.R_wpc_entropy_influence_conjecture_R14
