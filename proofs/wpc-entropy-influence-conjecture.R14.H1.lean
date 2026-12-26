import OMAReductions.R_wpc_entropy_influence_conjecture_R14

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R14.H1`
(Logarithmic Jensen + Universal Within-Orbit & Symmetric Power-Law FEI)

We prove all three conjuncts of `OMA.R_wpc_entropy_influence_conjecture_R14.H1` unconditionally:

1. **Sharp Logarithmic Jensen Inequality**: for every `n` and Boolean `f` with `totalInfluence f > 0`,
   `spectralEntropy f ≤ 2 · totalInfluence f + 4 · totalInfluence f · log₂(M_{1/4}(f) / totalInfluence f)`.
2. **Universal Within-Orbit Power-Law FEI**: for every `n, k`, every `blk : Fin n → Fin k`, and
   every `blk`-symmetric Boolean `f`,
   `∑_{S ≠ ∅} |S| · f̂(S)² · (∏_b C(m_b, deg_b(S)))^{1 / (4 |S|)} ≤ 120 · totalInfluence f`
   (we prove the sharper universal bound `≤ 40 · totalInfluence f ≤ 120 · totalInfluence f`).
3. **Unconditional Symmetric Power-Law FEI**: every symmetric Boolean function `f` satisfies
   `M_{1/4}(f) ≤ 1282 · totalInfluence f`.

## Proof outline
* **Part 1**: Cube Fourier analysis (`avg`, `chi`, `fhat`, `noise`, `discDeriv`), finite-sum Hölder,
  Cauchy–Schwarz, Parseval, and block-scoped influence integration by parts.
* **Part 2**: Conjunct 1 via the empty-set entropy bound `f̂(∅)² log₂(1/f̂(∅)²) ≤ 2 · I(f)` and
  Gibbs' inequality `ln(u) ≤ u - 1` applied to `u = I(f) · |f̂(S)|^{-1/(2|S|)} / M_{1/4}(f)`.
* **Part 3**: Nonlinear clipped-Hodge `L²`-contraction, Bonami `(4, 2)` and `(6, 2)`
  hypercontractivity, dual Bonami `(6/5, 2)` on discrete derivatives `D_j f ∈ {-1, 0, 1}`,
  Hoeffding tail bound, and Pascal middle-weight union repair.
* **Part 4**: Conjunct 2 via weighted AM–GM across blocks and per-block dyadic shell decay
  `I_{b, r}(f) ≤ 9 · 2^{-r/2} · I_{B_b}(f)` for `r ≥ 7` (trivial sum for `r ≤ 6`), giving `40 · I(f)`.
* **Part 5**: Conjunct 3 by splitting each degree `k ∈ {1, ..., n}` into good (`W_k ≥ 2^{-20 k}`,
  closed immediately by Conjunct 2 with factor `32`) and tiny (`W_k < 2^{-20 k}`, closed by
  combining `W_k < 2^{-20 k}` with Dual Bonami `(6/5, 2)` via a 5th-power geometric mean that
  cancels `I / n^{1/4}` completely without any threshold `k_0`!).
-/

-- Credit: @asystemoffields

namespace OMA.FEIR14H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R14

/-! ### Part 1: Cube Fourier Analysis, Hölder, Cauchy–Schwarz, and Discrete Derivatives -/

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

private noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

private noncomputable def chi {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi S x)

private noncomputable def noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ)
    (x : Fin m → Bool) : ℝ :=
  ∑ S : Finset (Fin m), ρ ^ S.card * fhat g S * chi S x

private noncomputable def discDeriv {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (g (Function.update x j false) - g (Function.update x j true)) / 2

private lemma avg_add {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

private lemma avg_const_mul {m : ℕ} (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin m → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

private lemma avg_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

private lemma avg_mono {m : ℕ} {g₁ g₂ : (Fin m → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma abs_avg_le {m : ℕ} (g : (Fin m → Bool) → ℝ) : |avg g| ≤ avg (fun x => |g x|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma avg_const {m : ℕ} (c : ℝ) : avg (m := m) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (by positivity)

private lemma sum_rpow_mul_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hv : ∀ x ∈ s, 0 ≤ v x)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    ∑ x ∈ s, (u x) ^ α * (v x) ^ β ≤ (∑ x ∈ s, u x) ^ α * (∑ x ∈ s, v x) ^ β := by
  set U := ∑ x ∈ s, u x
  set V := ∑ x ∈ s, v x
  have hU_nn : 0 ≤ U := Finset.sum_nonneg hu
  have hV_nn : 0 ≤ V := Finset.sum_nonneg hv
  by_cases hU0 : U = 0
  · have hall : ∀ x ∈ s, u x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0
    have hzero : ∑ x ∈ s, (u x) ^ α * (v x) ^ β = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hall x hx, Real.zero_rpow (ne_of_gt hα), zero_mul]
    rw [hzero, hU0, Real.zero_rpow (ne_of_gt hα), zero_mul]
  · by_cases hV0 : V = 0
    · have hall : ∀ x ∈ s, v x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hv).mp hV0
      have hzero : ∑ x ∈ s, (u x) ^ α * (v x) ^ β = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hall x hx, Real.zero_rpow (ne_of_gt hβ), mul_zero]
      rw [hzero, hV0, Real.zero_rpow (ne_of_gt hβ), mul_zero]
    · have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU0)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have hUV_pos : 0 < U ^ α * V ^ β :=
        mul_pos (Real.rpow_pos_of_pos hU_pos α) (Real.rpow_pos_of_pos hV_pos β)
      have hstep : ∀ x ∈ s, (u x / U) ^ α * (v x / V) ^ β ≤ α * (u x / U) + β * (v x / V) := by
        intro x hx
        exact Real.geom_mean_le_arith_mean2_weighted (le_of_lt hα) (le_of_lt hβ)
          (div_nonneg (hu x hx) hU_nn) (div_nonneg (hv x hx) hV_nn) hαβ
      have hsum : ∑ x ∈ s, (u x / U) ^ α * (v x / V) ^ β ≤ 1 := by
        calc ∑ x ∈ s, (u x / U) ^ α * (v x / V) ^ β
            ≤ ∑ x ∈ s, (α * (u x / U) + β * (v x / V)) := Finset.sum_le_sum hstep
          _ = α * (∑ x ∈ s, u x / U) + β * (∑ x ∈ s, v x / V) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = α * (U / U) + β * (V / V) := by
            rw [← Finset.sum_div, ← Finset.sum_div]
          _ = 1 := by
            rw [div_self (ne_of_gt hU_pos), div_self (ne_of_gt hV_pos), mul_one, mul_one, hαβ]
      have hlhs : ∑ x ∈ s, (u x / U) ^ α * (v x / V) ^ β =
          (∑ x ∈ s, (u x) ^ α * (v x) ^ β) / (U ^ α * V ^ β) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Real.div_rpow (hu x hx) hU_nn, Real.div_rpow (hv x hx) hV_nn, div_mul_div_comm]
      rw [hlhs, div_le_one hUV_pos] at hsum
      exact hsum

private lemma avg_rpow_mul_le {m : ℕ} (u v : (Fin m → Bool) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    avg (fun x => (u x) ^ α * (v x) ^ β) ≤ (avg u) ^ α * (avg v) ^ β := by
  unfold avg
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsum := sum_rpow_mul_le Finset.univ u v (fun x _ => hu x) (fun x _ => hv x) hα hβ hαβ
  rw [Real.div_rpow (Finset.sum_nonneg fun x _ => hu x) h2m.le,
    Real.div_rpow (Finset.sum_nonneg fun x _ => hv x) h2m.le, div_mul_div_comm,
    ← Real.rpow_add h2m, hαβ, Real.rpow_one]
  exact div_le_div_of_nonneg_right hsum h2m.le

private lemma avg_mul_sq_le {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => u x * v x) ^ 2 ≤ avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v) (by positivity)

private lemma avg_mul_le_sqrt {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => u x * v x) ≤
      Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2)) := by
  have hcs := avg_mul_sq_le u v
  have h1 : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_mul h1]
  calc avg (fun x => u x * v x)
      ≤ |avg (fun x => u x * v x)| := le_abs_self _
    _ = Real.sqrt (avg (fun x => u x * v x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2)) := Real.sqrt_le_sqrt hcs

private lemma chi_mul_eq_symmDiff {m : ℕ} (S T : Finset (Fin m)) (x : Fin m → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have hd1 : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (T ∩ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [← Finset.prod_union hd1, Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union hd2, Finset.sdiff_union_inter]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgn_sq (x i)
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [h1, h2, Finset.symmDiff_def S T, Finset.prod_union hdisj]
  calc (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) *
        ((∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
        ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) := by rw [hsq, mul_one]

private lemma avg_chi {m : ℕ} (S : Finset (Fin m)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  unfold avg chi
  have h1 : ∀ x : Fin m → Bool, ∏ i ∈ S, sgn (x i) =
      ∏ i : Fin m, (if i ∈ S then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  have h2 : ∀ i : Fin m, ∑ b : Bool, (if i ∈ S then sgn b else 1) =
      if i ∈ S then 0 else 2 := fun i => by
    split_ifs <;> simp [sgn]
  simp_rw [h2]
  split_ifs with hS
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact div_self (by positivity)
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hzero : (if i ∈ S then (0 : ℝ) else 2) = 0 := if_pos hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_div]

private lemma avg_chi_mul {m : ℕ} (S T : Finset (Fin m)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_eq_symmDiff]
  rw [avg_chi]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    constructor
    · intro h; ext i
      have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hi
      tauto
    · rintro rfl; simp
  by_cases hST : S = T
  · rw [if_pos (hiff.mpr hST), if_pos hST]
  · rw [if_neg (fun h => hST (hiff.mp h)), if_neg hST]

private lemma fhat_linear_comb {m : ℕ} (c : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    fhat (fun x => ∑ T : Finset (Fin m), c T * chi T x) S = c S := by
  unfold fhat
  have h1 : (fun x => (∑ T : Finset (Fin m), c T * chi T x) * chi S x) =
      fun x => ∑ T : Finset (Fin m), c T * (chi T x * chi S x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1, avg_sum]
  simp_rw [avg_const_mul, avg_chi_mul]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma fhat_noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) :
    fhat (noise ρ g) S = ρ ^ S.card * fhat g S := by
  unfold noise
  exact fhat_linear_comb (fun T => ρ ^ T.card * fhat g T) S

private lemma noise_comp {m : ℕ} (ρ₁ ρ₂ : ℝ) (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    noise ρ₁ (noise ρ₂ g) x = noise (ρ₁ * ρ₂) g x := by
  change ∑ T : Finset (Fin m), ρ₁ ^ T.card * fhat (noise ρ₂ g) T * chi T x =
    ∑ T : Finset (Fin m), (ρ₁ * ρ₂) ^ T.card * fhat g T * chi T x
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_noise, mul_pow]
  ring

private lemma avg_linear_comb_mul {m : ℕ} (c : Finset (Fin m) → ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      ∑ T : Finset (Fin m), c T * fhat g T := by
  have h1 : (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      fun x => ∑ T : Finset (Fin m), c T * (g x * chi T x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1, avg_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [avg_const_mul]
  rfl

private lemma avg_linear_comb_sq {m : ℕ} (c : Finset (Fin m) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 2) =
      ∑ T : Finset (Fin m), c T ^ 2 := by
  have hsq : (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 2) =
      fun x => (∑ T : Finset (Fin m), c T * chi T x) *
        (∑ S : Finset (Fin m), c S * chi S x) := by
    funext x; ring
  rw [hsq, avg_linear_comb_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_linear_comb, sq]

private lemma fourier_eq_fhat_sgn {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = fhat (fun x => sgn (f x)) S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier fhat avg chi
  rw [one_div_mul_eq_div]

private lemma fourier_expansion {m : ℕ} (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    ∑ S : Finset (Fin m), fhat g S * chi S x = g x := by
  have hS : ∀ y : Fin m → Bool,
      ∑ S : Finset (Fin m), chi S y * chi S x = if y = x then (2 : ℝ) ^ m else 0 := by
    intro y
    unfold chi
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin m), ∏ i ∈ S, sgn (y i) * sgn (x i) =
        ∏ i : Fin m, (sgn (y i) * sgn (x i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin m => sgn (y i) * sgn (x i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hyx
    · subst hyx
      have hterm : ∀ i : Fin m, sgn (y i) * sgn (y i) + 1 = 2 := fun i => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin m, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (y i) * sgn (x i) + 1 = 0 := by
        cases hy : y i <;> cases hx : x i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∑ S : Finset (Fin m), fhat g S * chi S x =
      (∑ S : Finset (Fin m), ∑ y : Fin m → Bool, g y * (chi S y * chi S x)) / (2 : ℝ) ^ m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold fhat avg
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, Finset.sum_comm]
  have h2 : ∀ y : Fin m → Bool,
      ∑ S : Finset (Fin m), g y * (chi S y * chi S x) =
      if y = x then g y * (2 : ℝ) ^ m else 0 := by
    intro y
    rw [← Finset.mul_sum, hS y]
    split_ifs <;> ring
  simp_rw [h2]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
  exact mul_div_cancel_right₀ (g x) (by positivity)

private lemma parseval_real {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∑ S : Finset (Fin m), fhat g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h := avg_linear_comb_sq (fhat g)
  simp_rw [fourier_expansion] at h
  exact h.symm

private lemma avg_update_avg {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ) :
    avg h = avg (fun x => (h (Function.update x j false) + h (Function.update x j true)) / 2) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x j (!(x j))
      invFun := fun x => Function.update x j (!(x j))
      left_inv := fun x => by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi]
      right_inv := fun x => by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi] }
  have hpair : ∀ x : Fin n → Bool,
      h (Function.update x j false) + h (Function.update x j true) = h x + h (e x) := by
    intro x
    cases hx : x j
    · have h1 : Function.update x j false = x := by
        funext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi]
      have h2 : Function.update x j true = e x := by simp [e, hx]
      rw [h1, h2]
    · have h1 : Function.update x j true = x := by
        funext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi]
      have h2 : Function.update x j false = e x := by simp [e, hx]
      rw [h1, h2, add_comm]
  simp_rw [hpair]
  have he : avg (fun x => h (e x)) = avg h := by
    unfold avg
    rw [Equiv.sum_comp e h]
  have hdiv : (fun x => (h x + h (e x)) / 2) = fun x => (1 / 2 : ℝ) * (h x + h (e x)) := by
    funext x; ring
  rw [hdiv, avg_const_mul, avg_add, he]
  ring

private lemma discDeriv_indep {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    discDeriv j g (Function.update x j b) = discDeriv j g x := by
  unfold discDeriv
  simp

private lemma discDeriv_comm_indep {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {g : (Fin n → Bool) → ℝ} (hg : ∀ x b, g (Function.update x j b) = g x)
    (x : Fin n → Bool) (b : Bool) :
    discDeriv i g (Function.update x j b) = discDeriv i g x := by
  unfold discDeriv
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm, hg, hg]

private lemma chi_erase_indep {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → Bool) (b : Bool) :
    chi (S.erase j) (Function.update x j b) = chi (S.erase j) x := by
  unfold chi
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma discDeriv_chi {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    discDeriv j (chi S) x = if j ∈ S then chi (S.erase j) x else 0 := by
  unfold discDeriv
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    unfold chi
    rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj]
    have hf : ∏ i ∈ S.erase j, sgn (Function.update x j false i) = ∏ i ∈ S.erase j, sgn (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have ht : ∏ i ∈ S.erase j, sgn (Function.update x j true i) = ∏ i ∈ S.erase j, sgn (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, Function.update_self, hf, ht]
    simp only [sgn, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [if_neg hj]
    have hf : chi S (Function.update x j false) = chi S x := by
      unfold chi
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hne]
    have ht : chi S (Function.update x j true) = chi S x := by
      unfold chi
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hne]
    rw [hf, ht]
    ring

private lemma discDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin n)
    (g : ι → (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discDeriv j (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, discDeriv j (g i) x := by
  unfold discDeriv
  rw [← Finset.sum_sub_distrib, Finset.sum_div]

private lemma discDeriv_const_mul {n : ℕ} (j : Fin n) (c : ℝ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discDeriv j (fun y => c * g y) x = c * discDeriv j g x := by
  unfold discDeriv
  ring

private lemma avg_sgn_mul_indep {n : ℕ} (j : Fin n)
    (F g : (Fin n → Bool) → ℝ) (hg : ∀ x b, g (Function.update x j b) = g x) :
    avg (fun x => F x * (sgn (x j) * g x)) = avg (fun x => discDeriv j F x * g x) := by
  rw [avg_update_avg j]
  refine congrArg avg (funext fun x => ?_)
  simp only [Function.update_self, hg, sgn, Bool.false_eq_true, ↓reduceIte, discDeriv]
  ring

private lemma fhat_discDeriv_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n)
    (T : Finset (Fin n)) :
    fhat (discDeriv j (fun x => sgn (f x))) T =
      if j ∈ T then 0 else fourier f (insert j T) := by
  unfold fhat
  by_cases hj : j ∈ T
  · rw [if_pos hj, avg_update_avg j]
    have hzero : ∀ x : Fin n → Bool,
        (discDeriv j (fun y => sgn (f y)) (Function.update x j false) *
          chi T (Function.update x j false) +
         discDeriv j (fun y => sgn (f y)) (Function.update x j true) *
          chi T (Function.update x j true)) / 2 = 0 := by
      intro x
      rw [discDeriv_indep, discDeriv_indep]
      unfold chi
      rw [← Finset.mul_prod_erase T _ hj, ← Finset.mul_prod_erase T _ hj]
      have hf : ∏ i ∈ T.erase j, sgn (Function.update x j false i) = ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have ht : ∏ i ∈ T.erase j, sgn (Function.update x j true i) = ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [Function.update_self, Function.update_self, hf, ht]
      simp only [sgn, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hzero]
    exact avg_const 0
  · rw [if_neg hj, fourier_eq_fhat_sgn]
    unfold fhat
    have hchi_indep : ∀ x b, chi T (Function.update x j b) = chi T x := by
      intro x b
      unfold chi
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hne]
    have hchi_ins : ∀ x, chi (insert j T) x = sgn (x j) * chi T x := fun x => by
      unfold chi
      rw [Finset.prod_insert hj]
    simp_rw [hchi_ins]
    exact (avg_sgn_mul_indep j (fun x => sgn (f x)) (chi T) hchi_indep).symm

private lemma avg_discDeriv_sq_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun x => discDeriv j (fun y => sgn (f y)) x ^ 2) =
      ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
  rw [← parseval_real]
  simp_rw [fhat_discDeriv_bool]
  have h1 : ∑ T : Finset (Fin n), (if j ∈ T then (0 : ℝ) else fourier f (insert j T)) ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => j ∉ T), fourier f (insert j T) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> norm_num
  have h2 : ∑ S : Finset (Fin n), (if j ∈ S then fourier f S ^ 2 else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2 := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij (fun T _ => insert j T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have hj₁ := (Finset.mem_filter.mp hT₁).2
    have hj₂ := (Finset.mem_filter.mp hT₂).2
    ext i
    have hi := Finset.ext_iff.mp heq i
    by_cases hij : i = j
    · subst hij; simp [hj₁, hj₂]
    · simpa [Finset.mem_insert, hij] using hi
  · intro S hS
    have hjS := (Finset.mem_filter.mp hS).2
    refine ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S⟩,
      Finset.insert_erase hjS⟩
  · intro T _; rfl

private lemma avg_abs_discDeriv_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun x => |discDeriv j (fun y => sgn (f y)) x|) =
      ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
  have habs_sq : ∀ x : Fin n → Bool,
      |discDeriv j (fun y => sgn (f y)) x| = discDeriv j (fun y => sgn (f y)) x ^ 2 := by
    intro x
    unfold discDeriv
    cases h0 : f (Function.update x j false)
    · cases h1 : f (Function.update x j true)
      · simp [h0, h1, sgn]
      · simp [h0, h1, sgn]
    · cases h1 : f (Function.update x j true)
      · simp [h0, h1, sgn]; norm_num
      · simp [h0, h1, sgn]
  simp_rw [habs_sq]
  exact avg_discDeriv_sq_bool f j

private lemma sum_block_avg_sgn_mul_indep_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (B : Finset (Fin n)) (A : Fin n → (Fin n → Bool) → ℝ) (T : ℝ)
    (hindep : ∀ j ∈ B, ∀ x b, A j (Function.update x j b) = A j x)
    (hbound : ∀ j ∈ B, ∀ x, |A j x| ≤ T) :
    ∑ j ∈ B, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤
      T * ∑ S : Finset (Fin n), ((S ∩ B).card : ℝ) * fourier f S ^ 2 := by
  have hterm : ∀ j ∈ B,
      avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤
        T * ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
    intro j hj
    rw [avg_sgn_mul_indep j (fun x => sgn (f x)) (A j) (hindep j hj), ← avg_abs_discDeriv_bool f j,
      ← avg_const_mul]
    refine avg_mono fun x => ?_
    calc discDeriv j (fun y => sgn (f y)) x * A j x
        ≤ |discDeriv j (fun y => sgn (f y)) x * A j x| := le_abs_self _
      _ = |discDeriv j (fun y => sgn (f y)) x| * |A j x| := abs_mul _ _
      _ ≤ |discDeriv j (fun y => sgn (f y)) x| * T :=
          mul_le_mul_of_nonneg_left (hbound j hj x) (abs_nonneg _)
      _ = T * |discDeriv j (fun y => sgn (f y)) x| := mul_comm _ _
  calc ∑ j ∈ B, avg (fun x => sgn (f x) * (sgn (x j) * A j x))
      ≤ ∑ j ∈ B, T * ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 :=
        Finset.sum_le_sum hterm
    _ = T * ∑ j ∈ B, ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
        rw [← Finset.mul_sum]
    _ = T * ∑ S : Finset (Fin n), ((S ∩ B).card : ℝ) * fourier f S ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (show (B.filter (fun j => j ∈ S)).card = (S ∩ B).card by
          congr 1; ext i; simp [and_comm])

/-! ### Part 2: Sharp Logarithmic Jensen Inequality (Conjunct 1) -/

private lemma empty_entropy_le_two_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) ≤ 2 * totalInfluence f := by
  set p := fourier f ∅ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hpar := parseval f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpar
  have hvar_eq : 1 - p = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 := by
    linarith
  have hvar_nn : 0 ≤ 1 - p := by
    rw [hvar_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar_le : 1 - p ≤ totalInfluence f := by
    rw [hvar_eq]
    unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : 1 ≤ S.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    have hcard_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    nlinarith [sq_nonneg (fourier f S)]
  have hent_le : p * Real.logb 2 (1 / p) ≤ 2 * (1 - p) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hlog : Real.log (1 / p) ≤ 1 / p - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hp_pos)
      have hmul : p * Real.log (1 / p) ≤ 1 - p := by
        have h1 := mul_le_mul_of_nonneg_left hlog hp0
        have h2 : p * (1 / p - 1) = 1 - p := by field_simp [ne_of_gt hp_pos]
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      nlinarith
  linarith

private lemma r14_part1_pt_ineq {I M k c : ℝ} (hI : 0 < I) (hM : 0 < M) (hk : 0 < k) (hc : c ≠ 0) :
    c ^ 2 * Real.log (1 / c ^ 2) - 4 * (k * c ^ 2) * Real.log (M / I) ≤
      (4 * I / M) * (k * |c| ^ ((2 : ℝ) - 1 / (2 * k))) - 4 * (k * c ^ 2) := by
  set t := |c|
  have ht_pos : 0 < t := abs_pos.mpr hc
  set x : ℝ := t ^ (-(1 / (2 * k)))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos ht_pos _
  have hu_pos : 0 < I * x / M := div_pos (mul_pos hI hx_pos) hM
  have hgibbs : Real.log (I * x / M) ≤ I * x / M - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_u : Real.log (I * x / M) = Real.log x - Real.log (M / I) := by
    have hrew : I * x / M = x / (M / I) := by field_simp [ne_of_gt hI, ne_of_gt hM]
    rw [hrew, Real.log_div (ne_of_gt hx_pos) (ne_of_gt (div_pos hM hI))]
  have hfsq : c ^ 2 = t ^ 2 := by rw [sq_abs]
  have hlog_x : Real.log x = (1 / (4 * k)) * Real.log (1 / c ^ 2) := by
    have h1 : Real.log (1 / t ^ 2) = -2 * Real.log t := by
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast; ring
    rw [hfsq, h1]
    dsimp only [x]
    rw [Real.log_rpow ht_pos]
    field_simp [ne_of_gt hk]
    ring
  have hpow_mul : t ^ 2 * x = t ^ ((2 : ℝ) - 1 / (2 * k)) := by
    dsimp only [x]
    have h2 : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [h2, ← Real.rpow_add ht_pos, sub_eq_add_neg]
  have hfac_nn : 0 ≤ 4 * (k * c ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hk) (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left (by linarith [hgibbs, hlog_u] :
    Real.log x - Real.log (M / I) ≤ I * x / M - 1) hfac_nn
  have hlhs : 4 * (k * c ^ 2) * (Real.log x - Real.log (M / I)) =
      c ^ 2 * Real.log (1 / c ^ 2) - 4 * (k * c ^ 2) * Real.log (M / I) := by
    rw [hlog_x]
    field_simp [ne_of_gt hk]
  have hrhs : 4 * (k * c ^ 2) * (I * x / M - 1) =
      (4 * I / M) * (k * t ^ ((2 : ℝ) - 1 / (2 * k))) - 4 * (k * c ^ 2) := by
    calc 4 * (k * c ^ 2) * (I * x / M - 1)
        = (4 * I / M) * (k * (t ^ 2 * x)) - 4 * (k * c ^ 2) := by rw [hfsq]; ring
      _ = (4 * I / M) * (k * t ^ ((2 : ℝ) - 1 / (2 * k))) - 4 * (k * c ^ 2) := by rw [hpow_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma r14_h1_part1 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      0 < totalInfluence f →
      spectralEntropy f ≤
        2 * totalInfluence f +
          4 * totalInfluence f *
            Real.logb 2
              ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
                (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))) /
                totalInfluence f) := by
  intro n f hI_pos
  set I := totalInfluence f
  set M : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
      (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
  set A := Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ fourier f S ≠ 0)
  have hA_I : ∑ S ∈ A, (S.card : ℝ) * fourier f S ^ 2 = I := by
    symm
    unfold I totalInfluence
    refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
    intro S _ hnot
    by_cases hS : S = ∅
    · subst hS; simp
    · have hf0 : fourier f S = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hne⟩)
      simp [hf0]
  have hA_M : ∑ S ∈ A, (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))) = M := by
    symm
    refine (Finset.sum_subset ?_ ?_).symm
    · intro S hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩
    · intro S hS hnot
      have hSne := (Finset.mem_filter.mp hS).2
      have hf0 : fourier f S = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hne⟩)
      have hcard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hexp_pos : (0 : ℝ) < (2 : ℝ) - 1 / (2 * (S.card : ℝ)) := by
        have h1 : 1 / (2 * (S.card : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      rw [hf0, abs_zero, Real.zero_rpow (ne_of_gt hexp_pos), mul_zero]
  have hM_pos : 0 < M := by
    have hA_ne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hA_I
      linarith
    obtain ⟨S₀, hS₀⟩ := hA_ne
    have hSm := (Finset.mem_filter.mp hS₀).2
    have hcard_pos : (0 : ℝ) < (S₀.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSm.1)
    have hterm_pos : 0 < (S₀.card : ℝ) * |fourier f S₀| ^ ((2 : ℝ) - 1 / (2 * (S₀.card : ℝ))) :=
      mul_pos hcard_pos (Real.rpow_pos_of_pos (abs_pos.mpr hSm.2) _)
    rw [← hA_M]
    have hle := Finset.single_le_sum
      (f := fun S : Finset (Fin n) =>
        (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))))
      (fun S _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) hS₀
    linarith
  have hlog_sum :
      ∑ S ∈ A, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) ≤
        4 * I * Real.log (M / I) := by
    have hpt : ∀ S ∈ A,
        fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) -
          4 * ((S.card : ℝ) * fourier f S ^ 2) * Real.log (M / I) ≤
        (4 * I / M) * ((S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))) -
          4 * ((S.card : ℝ) * fourier f S ^ 2) := by
      intro S hS
      have hSm := (Finset.mem_filter.mp hS).2
      have hk_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSm.1)
      exact r14_part1_pt_ineq hI_pos hM_pos hk_pos hSm.2
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    have hsum1 : ∑ S ∈ A, 4 * ((S.card : ℝ) * fourier f S ^ 2) * Real.log (M / I) =
        4 * I * Real.log (M / I) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hA_I]
    have hsum2 : ∑ S ∈ A, (4 * I / M) *
        ((S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))) = 4 * I := by
      rw [← Finset.mul_sum, hA_M]
      field_simp [ne_of_gt hM_pos]
    have hsum3 : ∑ S ∈ A, 4 * ((S.card : ℝ) * fourier f S ^ 2) = 4 * I := by
      rw [← Finset.mul_sum, hA_I]
    rw [hsum1, hsum2, hsum3] at hsum
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrest :
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) ≤
      4 * I * Real.logb 2 (M / I) := by
    have heqA :
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
        (∑ S ∈ A, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)) / Real.log 2 := by
      have h1 :
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
          ∑ S ∈ A, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro S hS
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
        · intro S hS hnot
          have hSne := Finset.ne_of_mem_erase hS
          have hf0 : fourier f S = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hne⟩)
          simp [hf0]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Real.logb, mul_div_assoc]
    rw [heqA, Real.logb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog_sum (le_of_lt hlog2_pos)
  have hsplit : spectralEntropy f =
      fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) +
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
    unfold spectralEntropy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have h0 := empty_entropy_le_two_totalInfluence f
  linarith

/-! ### Part 3: Clipped-Hodge `L²`-Contraction, Bonami `(4, 2)` & `(6, 2)`, and Hoeffding -/

private noncomputable def clip (T u : ℝ) : ℝ := max (-T) (min T u)

private noncomputable def phiClip (T u : ℝ) : ℝ := u - clip T u

private lemma abs_clip_le {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : |clip T u| ≤ T := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left (-T) (min T u)
  · exact max_le (by linarith) (min_le_left T u)

private lemma abs_phiClip_le_abs {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : |phiClip T u| ≤ |u| := by
  unfold phiClip clip
  rcases le_total u (-T) with h1 | h1
  · have hmin : min T u = u := min_eq_right (by linarith)
    have hmax : max (-T) u = -T := max_eq_left h1
    rw [hmin, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total u T with h2 | h2
    · have hmin : min T u = u := min_eq_right h2
      have hmax : max (-T) u = u := max_eq_right h1
      rw [hmin, hmax, sub_self, abs_zero]
      exact abs_nonneg u
    · have hmin : min T u = T := min_eq_left h2
      have hmax : max (-T) T = T := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma phiClip_lipschitz {T : ℝ} (_hT : 0 ≤ T) (u v : ℝ) :
    |phiClip T u - phiClip T v| ≤ |u - v| := by
  have hmono : ∀ a b : ℝ, a ≤ b →
      0 ≤ phiClip T b - phiClip T a ∧ phiClip T b - phiClip T a ≤ b - a := by
    intro a b hab
    have hclip_le : clip T a ≤ clip T b := max_le_max_left (-T) (min_le_min_left T hab)
    have hclip_diff : clip T b - clip T a ≤ b - a := by
      unfold clip
      have h1 : min T b ≤ min T a + (b - a) := by
        rcases le_total T a with hTa | hTa
        · rw [min_eq_left hTa, min_eq_left (le_trans hTa hab)]; linarith
        · rw [min_eq_right hTa]; exact le_trans (min_le_right T b) (by linarith)
      have h2 : max (-T) (min T b) ≤ max (-T) (min T a) + (b - a) :=
        max_le (by linarith [le_max_left (-T) (min T a)])
          (by linarith [le_max_right (-T) (min T a)])
      linarith
    unfold phiClip
    constructor <;> linarith
  rcases le_total u v with huv | hvu
  · obtain ⟨h0, h1⟩ := hmono u v huv
    rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    exact h1
  · obtain ⟨h0, h1⟩ := hmono v u hvu
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    exact h1

private lemma abs_phiClip_le_sq_div {T : ℝ} (hT : 0 < T) (u : ℝ) :
    |phiClip T u| ≤ u ^ 2 / (4 * T) := by
  unfold phiClip clip
  rcases le_total u (-T) with h1 | h1
  · have hmin : min T u = u := min_eq_right (by linarith)
    have hmax : max (-T) u = -T := max_eq_left h1
    rw [hmin, hmax, abs_of_nonpos (by linarith), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (u + 2 * T)]
  · rcases le_total u T with h2 | h2
    · have hmin : min T u = u := min_eq_right h2
      have hmax : max (-T) u = u := max_eq_right h1
      rw [hmin, hmax, sub_self, abs_zero]
      positivity
    · have hmin : min T u = T := min_eq_left h2
      have hmax : max (-T) T = T := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (by linarith), le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (u - 2 * T)]

private lemma lt_abs_of_phiClip_ne_zero {T : ℝ} (_hT : 0 ≤ T) {u : ℝ} (h : phiClip T u ≠ 0) :
    T < |u| := by
  by_contra hle
  push Not at hle
  have h1 : -T ≤ u := (abs_le.mp hle).1
  have h2 : u ≤ T := (abs_le.mp hle).2
  apply h
  unfold phiClip clip
  rw [min_eq_right h2, max_eq_right h1, sub_self]

private lemma avg_sgn_mul_sgn_mul_indep {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (b₁ b₂ : (Fin n → Bool) → ℝ)
    (hb₁ : ∀ x c, b₁ (Function.update x i c) = b₁ x)
    (hb₂ : ∀ x c, b₂ (Function.update x j c) = b₂ x) :
    avg (fun x => sgn (x i) * sgn (x j) * b₁ x * b₂ x) =
      avg (fun x => discDeriv j b₁ x * discDeriv i b₂ x) := by
  rw [avg_update_avg i]
  have hstep1 :
      (fun x => ((sgn (Function.update x i false i) * sgn (Function.update x i false j) *
            b₁ (Function.update x i false) * b₂ (Function.update x i false) +
          sgn (Function.update x i true i) * sgn (Function.update x i true j) *
            b₁ (Function.update x i true) * b₂ (Function.update x i true)) / 2)) =
      fun x => sgn (x j) * b₁ x * discDeriv i b₂ x := by
    funext x
    simp only [Function.update_self, Function.update_of_ne hij.symm, hb₁, sgn,
      Bool.false_eq_true, ↓reduceIte, discDeriv]
    ring
  rw [hstep1, avg_update_avg j]
  refine congrArg avg (funext fun x => ?_)
  have hdb₂ : ∀ c, discDeriv i b₂ (Function.update x j c) = discDeriv i b₂ x :=
    discDeriv_comm_indep hij hb₂ x
  rw [Function.update_self, Function.update_self, hdb₂, hdb₂]
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, discDeriv]
  ring

private lemma nonlinear_hodge_l2_contraction {n : ℕ} (B : Finset (Fin n))
    (a : Fin n → (Fin n → Bool) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hindep : ∀ i ∈ B, ∀ x c, a i (Function.update x i c) = a i x)
    (hcurl : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x, discDeriv j (a i) x = discDeriv i (a j) x) :
    avg (fun x => (∑ i ∈ B, sgn (x i) * phiClip T (a i x)) ^ 2) ≤
      avg (fun x => (∑ i ∈ B, sgn (x i) * a i x) ^ 2) := by
  have hexp : ∀ b : Fin n → (Fin n → Bool) → ℝ,
      avg (fun x => (∑ i ∈ B, sgn (x i) * b i x) ^ 2) =
        ∑ i ∈ B, ∑ j ∈ B, avg (fun x => sgn (x i) * sgn (x j) * b i x * b j x) := by
    intro b
    have h1 : (fun x => (∑ i ∈ B, sgn (x i) * b i x) ^ 2) =
        fun x => ∑ i ∈ B, ∑ j ∈ B, sgn (x i) * sgn (x j) * b i x * b j x := by
      funext x
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, avg_sum]
    exact Finset.sum_congr rfl fun i _ => avg_sum B _
  rw [hexp (fun i x => phiClip T (a i x)), hexp a]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases hij : i = j
  · subst hij
    refine avg_mono fun x => ?_
    have hsq : sgn (x i) * sgn (x i) = 1 := sgn_sq (x i)
    have h1 : sgn (x i) * sgn (x i) * phiClip T (a i x) * phiClip T (a i x) =
        phiClip T (a i x) ^ 2 := by rw [hsq]; ring
    have h2 : sgn (x i) * sgn (x i) * a i x * a i x = a i x ^ 2 := by rw [hsq]; ring
    rw [h1, h2]
    exact sq_le_sq.mpr (abs_phiClip_le_abs hT (a i x))
  · have hb_indep : ∀ l ∈ B, ∀ x c, phiClip T (a l (Function.update x l c)) = phiClip T (a l x) := by
      intro l hl x c; rw [hindep l hl x c]
    rw [avg_sgn_mul_sgn_mul_indep hij _ _ (hb_indep i hi) (hb_indep j hj),
      avg_sgn_mul_sgn_mul_indep hij _ _ (hindep i hi) (hindep j hj)]
    refine avg_mono fun x => ?_
    have hlip1 : |discDeriv j (fun y => phiClip T (a i y)) x| ≤ |discDeriv j (a i) x| := by
      unfold discDeriv
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
    have hlip2 : |discDeriv i (fun y => phiClip T (a j y)) x| ≤ |discDeriv i (a j) x| := by
      unfold discDeriv
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
    have hsym := hcurl i hi j hj hij x
    calc discDeriv j (fun y => phiClip T (a i y)) x *
          discDeriv i (fun y => phiClip T (a j y)) x
        ≤ |discDeriv j (fun y => phiClip T (a i y)) x *
            discDeriv i (fun y => phiClip T (a j y)) x| := le_abs_self _
      _ = |discDeriv j (fun y => phiClip T (a i y)) x| *
          |discDeriv i (fun y => phiClip T (a j y)) x| := abs_mul _ _
      _ ≤ |discDeriv j (a i) x| * |discDeriv i (a j) x| :=
          mul_le_mul hlip1 hlip2 (abs_nonneg _) (abs_nonneg _)
      _ = discDeriv j (a i) x * discDeriv i (a j) x := by
          rw [hsym, ← abs_mul, abs_mul_self]

private lemma sum_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
      ∑ y : Fin m → Bool, (F (Fin.insertNth 0 false y) + F (Fin.insertNth 0 true y)) := by
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth 0 p.1 p.2
      invFun := fun x => (x 0, Fin.removeNth 0 x)
      left_inv := fun ⟨b, y⟩ => by ext <;> simp
      right_inv := fun x => Fin.insertNth_self_removeNth 0 x }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ b : Bool, F (Fin.insertNth 0 b y)) = _
  simp [add_comm]

private lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
      avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth0, Finset.sum_add_distrib, pow_succ, div_mul_eq_div_div, add_div]

private lemma not_mem_map_succAbove0 {m : ℕ} (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ T.map (Fin.succAboveEmb 0) := by
  intro h
  rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
  exact Fin.succAbove_ne 0 i hi

private lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.succAboveEmb_apply]

private lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi
  rw [Finset.prod_insert (not_mem_map_succAbove0 T), Fin.insertNth_apply_same]
  exact congrArg (sgn b * ·) (chi_map0 T b y)

private lemma sum_finset_split0 {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ T : Finset (Fin m), F (T.map (Fin.succAboveEmb 0)) +
      ∑ T : Finset (Fin m), F (insert 0 (T.map (Fin.succAboveEmb 0))) := by
  have hsz : ∀ k : Fin m, (0 : Fin (m + 1)).succAbove k = k.succ := fun k =>
    congrFun Fin.succAbove_zero k
  let e : (Bool × Finset (Fin m)) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.1 then insert 0 (p.2.map (Fin.succAboveEmb 0)) else p.2.map (Fin.succAboveEmb 0)
      invFun := fun S =>
        (decide ((0 : Fin (m + 1)) ∈ S),
          S.preimage (Fin.succAboveEmb 0) (Fin.succAboveEmb 0).injective.injOn)
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not,
            not_mem_map_succAbove0, not_false_eq_true, true_and]
          ext i; simp
        · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq, Finset.mem_insert_self,
            true_and]
          ext i
          simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
          constructor
          · rintro (h0 | ⟨j, hj, hji⟩)
            · exact absurd h0 (Fin.succAbove_ne 0 i)
            · exact (Fin.succAbove_right_injective hji) ▸ hj
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      right_inv := fun S => by
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · simp only [decide_eq_true h0, ↓reduceIte]
          ext x
          refine Fin.cases (by simp [h0]) (fun i => ?_) x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          constructor
          · rintro (h | ⟨j, hj, hji⟩)
            · exact absurd h (Fin.succ_ne_zero i)
            · rw [hsz j] at hji
              exact (Fin.succ_injective _ hji) ▸ (by simpa [hsz j] using hj)
          · intro hx
            exact Or.inr ⟨i, by simpa [hsz i] using hx, hsz i⟩
        · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
          ext x
          refine Fin.cases (by simp [h0]) (fun i => ?_) x
          simp only [Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, hji⟩
            rw [hsz j] at hji
            exact (Fin.succ_injective _ hji) ▸ (by simpa [hsz j] using hj)
          · intro hx
            exact ⟨i, by simpa [hsz i] using hx, hsz i⟩ }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  simp [e, add_comm]

private lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      fhat (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_map0]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun y _ => by ring)

private lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      fhat (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_insert_map0]
  have hf : sgn false = 1 := rfl
  have ht : sgn true = -1 := rfl
  simp_rw [hf, ht]
  rw [← avg_add]
  unfold avg
  rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun y _ => by ring)

private lemma noise_insertNth0 {m : ℕ} (ρ : ℝ) (g : (Fin (m + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin m → Bool) :
    noise ρ g (Fin.insertNth 0 b y) =
      noise ρ (fun z => (g (Fin.insertNth 0 false z) + g (Fin.insertNth 0 true z)) / 2) y +
      ρ * sgn b *
        noise ρ (fun z => (g (Fin.insertNth 0 false z) - g (Fin.insertNth 0 true z)) / 2) y := by
  unfold noise
  rw [sum_finset_split0]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_map, fhat_map0, chi_map0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_insert_of_notMem (not_mem_map_succAbove0 T), Finset.card_map, pow_succ,
      fhat_insert_map0, chi_insert_map0]
    ring

private lemma avg_add_sq_le {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => (u x + v x) ^ 2) ≤
      (Real.sqrt (avg (fun x => u x ^ 2)) + Real.sqrt (avg (fun x => v x ^ 2))) ^ 2 := by
  have hu : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ avg (fun x => v x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs := avg_mul_le_sqrt u v
  have hexp : avg (fun x => (u x + v x) ^ 2) =
      avg (fun x => u x ^ 2) + 2 * avg (fun x => u x * v x) + avg (fun x => v x ^ 2) := by
    have hpt : (fun x => (u x + v x) ^ 2) = fun x => u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := by
      funext x; ring
    rw [hpt, avg_add, avg_add, avg_const_mul]
  have hrhs : (Real.sqrt (avg (fun x => u x ^ 2)) + Real.sqrt (avg (fun x => v x ^ 2))) ^ 2 =
      avg (fun x => u x ^ 2) +
        2 * (Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2))) +
      avg (fun x => v x ^ 2) := by
    calc _ = Real.sqrt (avg (fun x => u x ^ 2)) ^ 2 +
            2 * (Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2))) +
            Real.sqrt (avg (fun x => v x ^ 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hexp, hrhs]
  linarith

private lemma bonami_4_2 : ∀ (m : ℕ) (ρ : ℝ) (_ : ρ ^ 2 = 1 / 3) (g : (Fin m → Bool) → ℝ),
    avg (fun x => noise ρ g x ^ 4) ≤ avg (fun x => g x ^ 2) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have hval : noise ρ g Fin.elim0 = g Fin.elim0 := by
      unfold noise fhat avg chi
      rw [huniv, Finset.sum_singleton, hfun, Finset.sum_singleton]
      simp
    unfold avg
    rw [hfun, Finset.sum_singleton, Finset.sum_singleton, hval]
    simp only [pow_zero, div_one]
    ring_nf
    exact le_rfl
  | succ m ih =>
    intro ρ hρ g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    let A : (Fin m → Bool) → ℝ := noise ρ u
    let B : (Fin m → Bool) → ℝ := noise ρ v
    have hL : avg (fun x => noise ρ g x ^ 4) =
        avg (fun y => ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2) := by
      rw [avg_insertNth0]
      have h0 : ∀ y, noise ρ g (Fin.insertNth 0 false y) = A y + ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * 1 * B y = A y + ρ * B y; ring
      have h1 : ∀ y, noise ρ g (Fin.insertNth 0 true y) = A y - ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * (-1) * B y = A y - ρ * B y; ring
      simp_rw [h0, h1]
      rw [← avg_add]
      unfold avg
      rw [div_right_comm, Finset.sum_div]
    have hpt : ∀ y, ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2 ≤
        (A y ^ 2 + B y ^ 2) ^ 2 := by
      intro y
      have hρ4 : ρ ^ 4 = 1 / 9 := by nlinarith [hρ]
      have hexp : ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2 =
          A y ^ 4 + 6 * ρ ^ 2 * A y ^ 2 * B y ^ 2 + ρ ^ 4 * B y ^ 4 := by ring
      rw [hexp, hρ, hρ4]
      nlinarith [sq_nonneg (B y ^ 2)]
    have hstep1 : avg (fun x => noise ρ g x ^ 4) ≤ avg (fun y => (A y ^ 2 + B y ^ 2) ^ 2) := by
      rw [hL]; exact avg_mono hpt
    have hmink := avg_add_sq_le (fun y => A y ^ 2) (fun y => B y ^ 2)
    have hA4 : (fun y => (A y ^ 2) ^ 2) = fun y => A y ^ 4 := by funext y; ring
    have hB4 : (fun y => (B y ^ 2) ^ 2) = fun y => B y ^ 4 := by funext y; ring
    rw [hA4, hB4] at hmink
    have ihA : Real.sqrt (avg (fun y => A y ^ 4)) ≤ avg (fun y => u y ^ 2) := by
      calc Real.sqrt (avg (fun y => A y ^ 4))
          ≤ Real.sqrt (avg (fun y => u y ^ 2) ^ 2) := Real.sqrt_le_sqrt (ih ρ hρ u)
        _ = avg (fun y => u y ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    have ihB : Real.sqrt (avg (fun y => B y ^ 4)) ≤ avg (fun y => v y ^ 2) := by
      calc Real.sqrt (avg (fun y => B y ^ 4))
          ≤ Real.sqrt (avg (fun y => v y ^ 2) ^ 2) := Real.sqrt_le_sqrt (ih ρ hρ v)
        _ = avg (fun y => v y ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    have hsum2 : avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) = avg (fun x => g x ^ 2) := by
      rw [avg_insertNth0, ← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by dsimp only [u, v]; ring
    have hbase_nn : 0 ≤ Real.sqrt (avg (fun y => A y ^ 4)) + Real.sqrt (avg (fun y => B y ^ 4)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc avg (fun x => noise ρ g x ^ 4)
        ≤ (Real.sqrt (avg (fun y => A y ^ 4)) + Real.sqrt (avg (fun y => B y ^ 4))) ^ 2 :=
          le_trans hstep1 hmink
      _ ≤ (avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hbase_nn (by linarith) 2
      _ = avg (fun x => g x ^ 2) ^ 2 := by rw [hsum2]

private lemma bonami_4_2_deg_le {m D : ℕ} (g : (Fin m → Bool) → ℝ)
    (hdeg : ∀ S : Finset (Fin m), D < S.card → fhat g S = 0) :
    Real.sqrt (avg (fun x => g x ^ 4)) ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := by
  let ρ : ℝ := 1 / Real.sqrt 3
  have hρsq : ρ ^ 2 = 1 / 3 := by
    dsimp only [ρ]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let h : (Fin m → Bool) → ℝ := fun x =>
    ∑ S : Finset (Fin m), (Real.sqrt 3 ^ S.card * fhat g S) * chi S x
  have hnoise : noise ρ h = g := by
    funext x
    unfold noise
    have hterm : ∀ S : Finset (Fin m),
        ρ ^ S.card * fhat h S * chi S x = fhat g S * chi S x := by
      intro S
      rw [fhat_linear_comb]
      have hcancel : ρ ^ S.card * Real.sqrt 3 ^ S.card = 1 := by
        rw [← mul_pow]
        have h1 : ρ * Real.sqrt 3 = 1 := by
          dsimp only [ρ]
          exact one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        rw [h1, one_pow]
      calc ρ ^ S.card * (Real.sqrt 3 ^ S.card * fhat g S) * chi S x
          = (ρ ^ S.card * Real.sqrt 3 ^ S.card) * fhat g S * chi S x := by ring
        _ = fhat g S * chi S x := by rw [hcancel, one_mul]
    simp_rw [hterm]
    exact fourier_expansion g x
  have h4 : avg (fun x => g x ^ 4) ≤ avg (fun x => h x ^ 2) ^ 2 := by
    rw [← hnoise]
    exact bonami_4_2 m ρ hρsq h
  have hh2 : avg (fun x => h x ^ 2) ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := by
    rw [avg_linear_comb_sq, ← parseval_real, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsq : (Real.sqrt 3 ^ S.card * fhat g S) ^ 2 = (3 : ℝ) ^ S.card * fhat g S ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    by_cases hle : S.card ≤ D
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (sq_nonneg _)
    · push Not at hle
      rw [hdeg S hle, zero_pow (by norm_num), mul_zero, mul_zero]
  calc Real.sqrt (avg (fun x => g x ^ 4))
      ≤ Real.sqrt (avg (fun x => h x ^ 2) ^ 2) := Real.sqrt_le_sqrt h4
    _ = avg (fun x => h x ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    _ ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := hh2

private lemma avg_add_cube_le {m : ℕ} (u v : (Fin m → Bool) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    avg (fun x => (u x + v x) ^ 3) ≤
      ((avg (fun x => u x ^ 3)) ^ (1 / 3 : ℝ) + (avg (fun x => v x ^ 3)) ^ (1 / 3 : ℝ)) ^ 3 := by
  set A := avg (fun x => u x ^ 3)
  set B := avg (fun x => v x ^ 3)
  have hA_nn : 0 ≤ A := avg_nonneg fun x => pow_nonneg (hu x) 3
  have hB_nn : 0 ≤ B := avg_nonneg fun x => pow_nonneg (hv x) 3
  have h1 : avg (fun x => u x ^ 2 * v x) ≤ A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by
    have hrew : (fun x => u x ^ 2 * v x) =
        fun x => (u x ^ 3) ^ (2 / 3 : ℝ) * (v x ^ 3) ^ (1 / 3 : ℝ) := by
      funext x
      have hu3 : (u x ^ 3) ^ (2 / 3 : ℝ) = u x ^ 2 := by
        rw [← Real.rpow_natCast (u x) 3, ← Real.rpow_mul (hu x)]; norm_num
      have hv3 : (v x ^ 3) ^ (1 / 3 : ℝ) = v x := by
        rw [← Real.rpow_natCast (v x) 3, ← Real.rpow_mul (hv x)]; norm_num
      rw [hu3, hv3]
    rw [hrew]
    exact avg_rpow_mul_le _ _ (fun x => pow_nonneg (hu x) 3) (fun x => pow_nonneg (hv x) 3)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : avg (fun x => u x * v x ^ 2) ≤ A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) := by
    have hrew : (fun x => u x * v x ^ 2) =
        fun x => (u x ^ 3) ^ (1 / 3 : ℝ) * (v x ^ 3) ^ (2 / 3 : ℝ) := by
      funext x
      have hu3 : (u x ^ 3) ^ (1 / 3 : ℝ) = u x := by
        rw [← Real.rpow_natCast (u x) 3, ← Real.rpow_mul (hu x)]; norm_num
      have hv3 : (v x ^ 3) ^ (2 / 3 : ℝ) = v x ^ 2 := by
        rw [← Real.rpow_natCast (v x) 3, ← Real.rpow_mul (hv x)]; norm_num
      rw [hu3, hv3]
    rw [hrew]
    exact avg_rpow_mul_le _ _ (fun x => pow_nonneg (hu x) 3) (fun x => pow_nonneg (hv x) 3)
      (by norm_num) (by norm_num) (by norm_num)
  have hexp : avg (fun x => (u x + v x) ^ 3) =
      A + 3 * avg (fun x => u x ^ 2 * v x) + 3 * avg (fun x => u x * v x ^ 2) + B := by
    have hpt : (fun x => (u x + v x) ^ 3) =
        fun x => u x ^ 3 + 3 * (u x ^ 2 * v x) + 3 * (u x * v x ^ 2) + v x ^ 3 := by
      funext x; ring
    rw [hpt, avg_add, avg_add, avg_add, avg_const_mul, avg_const_mul]
  have hA3 : (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num
  have hB3 : (B ^ (1 / 3 : ℝ)) ^ 3 = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num
  have hA2 : (A ^ (1 / 3 : ℝ)) ^ 2 = A ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]; norm_num
  have hB2 : (B ^ (1 / 3 : ℝ)) ^ 2 = B ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]; norm_num
  have hrhs : (A ^ (1 / 3 : ℝ) + B ^ (1 / 3 : ℝ)) ^ 3 =
      A + 3 * (A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ)) + 3 * (A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)) + B := by
    have : (A ^ (1 / 3 : ℝ) + B ^ (1 / 3 : ℝ)) ^ 3 =
        (A ^ (1 / 3 : ℝ)) ^ 3 + 3 * ((A ^ (1 / 3 : ℝ)) ^ 2 * B ^ (1 / 3 : ℝ)) +
        3 * (A ^ (1 / 3 : ℝ) * (B ^ (1 / 3 : ℝ)) ^ 2) + (B ^ (1 / 3 : ℝ)) ^ 3 := by ring
    rw [this, hA3, hB3, hA2, hB2]
  rw [hexp, hrhs]
  linarith

private lemma bonami_6_2 : ∀ (m : ℕ) (ρ : ℝ) (_ : ρ ^ 2 = 1 / 5) (g : (Fin m → Bool) → ℝ),
    avg (fun x => noise ρ g x ^ 6) ≤ avg (fun x => g x ^ 2) ^ 3 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have hval : noise ρ g Fin.elim0 = g Fin.elim0 := by
      unfold noise fhat avg chi
      rw [huniv, Finset.sum_singleton, hfun, Finset.sum_singleton]
      simp
    unfold avg
    rw [hfun, Finset.sum_singleton, Finset.sum_singleton, hval]
    simp
    ring_nf
    exact le_rfl
  | succ m ih =>
    intro ρ hρ g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    let A : (Fin m → Bool) → ℝ := noise ρ u
    let B : (Fin m → Bool) → ℝ := noise ρ v
    have hL : avg (fun x => noise ρ g x ^ 6) =
        avg (fun y => ((A y + ρ * B y) ^ 6 + (A y - ρ * B y) ^ 6) / 2) := by
      rw [avg_insertNth0]
      have h0 : ∀ y, noise ρ g (Fin.insertNth 0 false y) = A y + ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * 1 * B y = A y + ρ * B y; ring
      have h1 : ∀ y, noise ρ g (Fin.insertNth 0 true y) = A y - ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * (-1) * B y = A y - ρ * B y; ring
      simp_rw [h0, h1]
      rw [← avg_add]
      unfold avg
      rw [div_right_comm, Finset.sum_div]
    have hpt : ∀ y, ((A y + ρ * B y) ^ 6 + (A y - ρ * B y) ^ 6) / 2 ≤
        (A y ^ 2 + B y ^ 2) ^ 3 := by
      intro y
      have hρ4 : ρ ^ 4 = 1 / 25 := by nlinarith [hρ]
      have hρ6 : ρ ^ 6 = 1 / 125 := by
        have : ρ ^ 6 = ρ ^ 4 * ρ ^ 2 := by ring
        rw [this, hρ4, hρ]; norm_num
      have hexp : ((A y + ρ * B y) ^ 6 + (A y - ρ * B y) ^ 6) / 2 =
          A y ^ 6 + 15 * ρ ^ 2 * A y ^ 4 * B y ^ 2 +
          15 * ρ ^ 4 * A y ^ 2 * B y ^ 4 + ρ ^ 6 * B y ^ 6 := by ring
      rw [hexp, hρ, hρ4, hρ6]
      have hdiff : (A y ^ 2 + B y ^ 2) ^ 3 -
          (A y ^ 6 + 15 * (1 / 5) * A y ^ 4 * B y ^ 2 +
           15 * (1 / 25) * A y ^ 2 * B y ^ 4 + (1 / 125) * B y ^ 6) =
          (12 / 5) * (A y * B y ^ 2) ^ 2 + (124 / 125) * (B y ^ 3) ^ 2 := by ring
      nlinarith [sq_nonneg (A y * B y ^ 2), sq_nonneg (B y ^ 3)]
    have hstep1 : avg (fun x => noise ρ g x ^ 6) ≤ avg (fun y => (A y ^ 2 + B y ^ 2) ^ 3) := by
      rw [hL]; exact avg_mono hpt
    have hmink := avg_add_cube_le (fun y => A y ^ 2) (fun y => B y ^ 2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    have hA6 : (fun y => (A y ^ 2) ^ 3) = fun y => A y ^ 6 := by funext y; ring
    have hB6 : (fun y => (B y ^ 2) ^ 3) = fun y => B y ^ 6 := by funext y; ring
    rw [hA6, hB6] at hmink
    have ihA : avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ) ≤ avg (fun y => u y ^ 2) := by
      have hu2 : 0 ≤ avg (fun y => u y ^ 2) := avg_nonneg fun _ => sq_nonneg _
      calc avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ)
          ≤ (avg (fun y => u y ^ 2) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (avg_nonneg fun _ => by positivity) (ih ρ hρ u) (by norm_num)
        _ = avg (fun y => u y ^ 2) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hu2]; norm_num
    have ihB : avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ) ≤ avg (fun y => v y ^ 2) := by
      have hv2 : 0 ≤ avg (fun y => v y ^ 2) := avg_nonneg fun _ => sq_nonneg _
      calc avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ)
          ≤ (avg (fun y => v y ^ 2) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (avg_nonneg fun _ => by positivity) (ih ρ hρ v) (by norm_num)
        _ = avg (fun y => v y ^ 2) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hv2]; norm_num
    have hsum2 : avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) = avg (fun x => g x ^ 2) := by
      rw [avg_insertNth0, ← avg_add, ← avg_add]
      unfold avg
      rw [div_right_comm]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by dsimp only [u, v]; ring
    have hbase_nn : 0 ≤ avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ) + avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) _)
        (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) _)
    calc avg (fun x => noise ρ g x ^ 6)
        ≤ (avg (fun y => A y ^ 6) ^ (1 / 3 : ℝ) + avg (fun y => B y ^ 6) ^ (1 / 3 : ℝ)) ^ 3 :=
          le_trans hstep1 hmink
      _ ≤ (avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2)) ^ 3 :=
          pow_le_pow_left₀ hbase_nn (by linarith) 3
      _ = avg (fun x => g x ^ 2) ^ 3 := by rw [hsum2]

private lemma dual_bonami_6_2_deriv {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    ∑ S : Finset (Fin n), (if j ∈ S then (1 / 5 : ℝ) ^ S.card * fourier f S ^ 2 else 0) ≤
      (∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0) ^ (5 / 3 : ℝ) := by
  let h : (Fin n → Bool) → ℝ := discDeriv j (fun x => sgn (f x))
  set A : ℝ := ∑ T : Finset (Fin n), (1 / 5 : ℝ) ^ T.card * fhat h T ^ 2
  set Ij : ℝ := ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0
  have hIj_nn : 0 ≤ Ij := Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
  have hLHS_le_A :
      ∑ S : Finset (Fin n), (if j ∈ S then (1 / 5 : ℝ) ^ S.card * fourier f S ^ 2 else 0) ≤ A := by
    have hA_eq : A = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
        (1 / 5 : ℝ) ^ (S.card - 1) * fourier f S ^ 2 := by
      dsimp only [A, h]
      simp_rw [fhat_discDeriv_bool]
      have h1 : ∑ T : Finset (Fin n),
          (1 / 5 : ℝ) ^ T.card * (if j ∈ T then (0 : ℝ) else fourier f (insert j T)) ^ 2 =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => j ∉ T),
            (1 / 5 : ℝ) ^ T.card * fourier f (insert j T) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs <;> norm_num
      rw [h1]
      refine Finset.sum_bij (fun T _ => insert j T) ?_ ?_ ?_ ?_
      · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have hj₁ := (Finset.mem_filter.mp hT₁).2
        have hj₂ := (Finset.mem_filter.mp hT₂).2
        ext i
        have hi := Finset.ext_iff.mp heq i
        by_cases hij : i = j
        · subst hij; simp [hj₁, hj₂]
        · simpa [Finset.mem_insert, hij] using hi
      · intro S hS
        have hjS := (Finset.mem_filter.mp hS).2
        refine ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S⟩,
          Finset.insert_erase hjS⟩
      · intro T hT
        have hjT := (Finset.mem_filter.mp hT).2
        rw [Finset.card_insert_of_notMem hjT]
        simp
    rw [← Finset.sum_filter, hA_eq]
    refine Finset.sum_le_sum fun S hS => ?_
    have hjS := (Finset.mem_filter.mp hS).2
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hjS⟩
    have hpow : (1 / 5 : ℝ) ^ S.card ≤ (1 / 5 : ℝ) ^ (S.card - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hA_le : A ≤ Ij ^ (5 / 3 : ℝ) := by
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
    by_cases hA0 : A = 0
    · rw [hA0]; exact Real.rpow_nonneg hIj_nn _
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    let ρ : ℝ := 1 / Real.sqrt 5
    have hρsq : ρ ^ 2 = 1 / 5 := by
      dsimp only [ρ]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    let g : (Fin n → Bool) → ℝ := noise ρ h
    have hcomp : ∀ x : Fin n → Bool, noise ρ g x = noise (1 / 5) h x := by
      intro x
      dsimp only [g]
      rw [noise_comp, show ρ * ρ = 1 / 5 by rw [← sq, hρsq]]
    have hg2 : avg (fun x => g x ^ 2) = A := by
      rw [← parseval_real]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [g]
      rw [fhat_noise, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hρsq]
    have hinner : avg (fun x => noise (1 / 5) h x * h x) = A := by
      unfold noise
      rw [avg_linear_comb_mul]
      refine Finset.sum_congr rfl fun S _ => by ring
    have hbon : avg (fun x => noise (1 / 5) h x ^ 6) ≤ A ^ 3 := by
      have hb := bonami_6_2 n ρ hρsq g
      simp_rw [hcomp] at hb
      rwa [hg2] at hb
    have habs_h : ∀ x : Fin n → Bool, |h x| = (h x ^ 2) ^ (5 / 6 : ℝ) := by
      intro x
      have hval : h x = 0 ∨ h x = 1 ∨ h x = -1 := by
        dsimp only [h, discDeriv]
        cases f (Function.update x j false) <;> cases f (Function.update x j true) <;>
          (simp [sgn]; try norm_num)
      rcases hval with h0 | h1 | hm1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hHolder : A ≤ (avg (fun x => noise (1 / 5) h x ^ 6)) ^ (1 / 6 : ℝ) *
        (avg (fun x => h x ^ 2)) ^ (5 / 6 : ℝ) := by
      have hrew : (fun x => |noise (1 / 5) h x| * |h x|) =
          fun x => (noise (1 / 5) h x ^ 6) ^ (1 / 6 : ℝ) * (h x ^ 2) ^ (5 / 6 : ℝ) := by
        funext x
        have h6 : (noise (1 / 5) h x ^ 6) ^ (1 / 6 : ℝ) = |noise (1 / 5) h x| := by
          have : noise (1 / 5) h x ^ 6 = |noise (1 / 5) h x| ^ 6 := by
            rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
          rw [this, ← Real.rpow_natCast |noise (1 / 5) h x| 6, ← Real.rpow_mul (abs_nonneg _)]
          norm_num
        rw [h6, habs_h x]
      calc A = avg (fun x => noise (1 / 5) h x * h x) := hinner.symm
        _ ≤ |avg (fun x => noise (1 / 5) h x * h x)| := le_abs_self _
        _ ≤ avg (fun x => |noise (1 / 5) h x * h x|) := abs_avg_le _
        _ = avg (fun x => |noise (1 / 5) h x| * |h x|) := by congr 1; funext x; exact abs_mul _ _
        _ ≤ (avg (fun x => noise (1 / 5) h x ^ 6)) ^ (1 / 6 : ℝ) *
            (avg (fun x => h x ^ 2)) ^ (5 / 6 : ℝ) := by
          rw [hrew]
          exact avg_rpow_mul_le _ _ (fun _ => by positivity) (fun _ => sq_nonneg _)
            (by norm_num) (by norm_num) (by norm_num)
    have hbound : A ≤ A ^ (1 / 2 : ℝ) * Ij ^ (5 / 6 : ℝ) := by
      have h1 : (avg (fun x => noise (1 / 5) h x ^ 6)) ^ (1 / 6 : ℝ) ≤ A ^ (1 / 2 : ℝ) := by
        calc (avg (fun x => noise (1 / 5) h x ^ 6)) ^ (1 / 6 : ℝ)
            ≤ (A ^ 3) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow (avg_nonneg fun _ => by positivity) hbon (by norm_num)
          _ = A ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast A 3, ← Real.rpow_mul hA_nn]; norm_num
      have h2 : avg (fun x => h x ^ 2) = Ij := avg_discDeriv_sq_bool f j
      rw [h2] at hHolder
      exact le_trans hHolder (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hIj_nn _))
    have hsq := pow_le_pow_left₀ hA_nn hbound 2
    have hA2 : (A ^ (1 / 2 : ℝ)) ^ 2 = A := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA_nn]; norm_num
    have hI53 : (Ij ^ (5 / 6 : ℝ)) ^ 2 = Ij ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hIj_nn]; norm_num
    rw [mul_pow, hA2, hI53] at hsq
    have hmul : A * A ≤ A * Ij ^ (5 / 3 : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hA_pos
  exact le_trans hLHS_le_A hA_le

private def wt {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => y i = true)).card

private def isMid (m w : ℕ) : Prop := m ≤ 4 * w ∧ 4 * w ≤ 3 * m

private def isTail (m w : ℕ) : Prop := 4 * w < m ∨ 3 * m < 4 * w

private instance (m w : ℕ) : Decidable (isMid m w) := by
  unfold isMid; infer_instance

private instance (m w : ℕ) : Decidable (isTail m w) := by
  unfold isTail; infer_instance

private lemma not_isMid_iff_isTail (m w : ℕ) : ¬ isMid m w ↔ isTail m w := by
  unfold isMid isTail
  omega

private lemma sum_sgn_eq_sub_two_wt {m : ℕ} (y : Fin m → Bool) :
    ∑ i : Fin m, sgn (y i) = (m : ℝ) - 2 * (wt y : ℝ) := by
  have h1 : ∀ i : Fin m, sgn (y i) = 1 - 2 * (if y i = true then (1 : ℝ) else 0) := fun i => by
    cases y i
    · simp [sgn]
    · simp [sgn]; norm_num
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [wt]

private lemma cosh_half_le_exp_eighth :
    (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 ≤ Real.exp (1 / 8 : ℝ) := by
  have he_lt : Real.exp 1 < 2.7225 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.6896 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hhalf_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by nlinarith [hhalf_sq, he_lt, hhalf_pos]
  have hhalf_gt : (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) := by nlinarith [hhalf_sq, he_gt, hhalf_pos]
  have hneg_lt : Real.exp (-(1 / 2 : ℝ)) < 0.61 := by
    rw [Real.exp_neg, inv_lt_comm₀ hhalf_pos (by norm_num)]
    linarith
  have hsum_lt : (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 < 1.13 := by linarith
  have he8_pow : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h113_pow : (1.13 : ℝ) ^ 8 < Real.exp (1 / 8 : ℝ) ^ 8 := by
    rw [he8_pow]; norm_num at *; linarith
  have h113_lt : (1.13 : ℝ) < Real.exp (1 / 8 : ℝ) := by
    by_contra hle
    push Not at hle
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 8
    linarith
  linarith

private lemma avg_exp_sum_sgn {m : ℕ} (t : ℝ) :
    avg (fun y : Fin m → Bool => Real.exp (t * ∑ i : Fin m, sgn (y i))) =
      ((Real.exp t + Real.exp (-t)) / 2) ^ m := by
  unfold avg
  have hprod : ∀ y : Fin m → Bool,
      Real.exp (t * ∑ i : Fin m, sgn (y i)) = ∏ i : Fin m, Real.exp (t * sgn (y i)) := fun y => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => Real.exp (t * sgn b))]
  have hinner : ∑ b : Bool, Real.exp (t * sgn b) = Real.exp t + Real.exp (-t) := by
    simp [sgn, add_comm]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]

private lemma hoeffding_tail_prob_le (m : ℕ) :
    avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(m : ℝ) / 8) := by
  have hpt : ∀ y : Fin m → Bool,
      Real.exp ((m : ℝ) / 4) * (if isTail m (wt y) then (1 : ℝ) else 0) ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, sgn (y i)) +
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, sgn (y i)) := by
    intro y
    split_ifs with ht
    · rw [mul_one, sum_sgn_eq_sub_two_wt]
      rcases ht with hlow | hhigh
      · have hlow_r : (4 : ℝ) * (wt y : ℝ) < (m : ℝ) := by exact_mod_cast hlow
        have h1 : Real.exp ((m : ℝ) / 4) ≤ Real.exp ((1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ)))]
      · have hhigh_r : (3 : ℝ) * (m : ℝ) < (4 : ℝ) * (wt y : ℝ) := by exact_mod_cast hhigh
        have h1 : Real.exp ((m : ℝ) / 4) ≤
            Real.exp (-(1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos ((1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ)))]
    · rw [mul_zero]; positivity
  have havg := avg_mono hpt
  rw [avg_const_mul, avg_add, avg_exp_sum_sgn (1 / 2 : ℝ), avg_exp_sum_sgn (-(1 / 2 : ℝ))] at havg
  have hsym : (Real.exp (-(1 / 2 : ℝ)) + Real.exp (-(-(1 / 2 : ℝ)))) / 2 =
      (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 := by
    rw [neg_neg, add_comm]
  rw [hsym] at havg
  have hpow : ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2) ^ m ≤
      Real.exp ((m : ℝ) / 8) := by
    calc ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2) ^ m
        ≤ Real.exp (1 / 8 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) cosh_half_le_exp_eighth m
      _ = Real.exp ((m : ℝ) * (1 / 8 : ℝ)) := (Real.exp_nat_mul (1 / 8 : ℝ) m).symm
      _ = Real.exp ((m : ℝ) / 8) := by ring_nf
  have hle : Real.exp ((m : ℝ) / 4) *
      avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0) ≤
      2 * Real.exp ((m : ℝ) / 8) := by linarith
  have hpos : 0 < Real.exp ((m : ℝ) / 4) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hle
  calc avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)
      ≤ 2 * Real.exp ((m : ℝ) / 8) / Real.exp ((m : ℝ) / 4) := hle
    _ = 2 * (Real.exp ((m : ℝ) / 8) / Real.exp ((m : ℝ) / 4)) := by ring
    _ = 2 * Real.exp (-(m : ℝ) / 8) := by rw [← Real.exp_sub]; congr 2; ring

/-! ### Part 4: Middle-Weight Union Repair & Universal Within-Orbit Power-Law FEI (Conjunct 2) -/

private lemma card_wt_eq (m w : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Bool => wt y = w)).card = Nat.choose m w := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun y => Finset.univ.filter (fun i : Fin m => y i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun y => by funext i; cases hy : y i <;> simp [hy]
      right_inv := fun S => by ext i; simp }
  have h1 : (Finset.univ.filter (fun y : Fin m → Bool => wt y = w)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard w).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      change (e (e.symm S)).card = w
      rw [e.apply_symm_apply]
      exact hS.2
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_wt_except_eq {m : ℕ} (p₀ : Fin m) (u : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Bool =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u)).card =
      2 * Nat.choose (m - 1) u := by
  let e : (Fin m → Bool) ≃ (Bool × Finset {q : Fin m // q ≠ p₀}) :=
    { toFun := fun y => (y p₀, Finset.univ.filter (fun q : {q : Fin m // q ≠ p₀} => y q.1 = true))
      invFun := fun ⟨b, S⟩ q => if hq : q = p₀ then b else decide (⟨q, hq⟩ ∈ S)
      left_inv := fun y => by
        funext q
        by_cases hq : q = p₀
        · subst hq; simp
        · simp only [hq, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          cases y q <;> rfl
      right_inv := fun ⟨b, S⟩ => by
        ext
        · simp
        · rename_i q; simp [q.2] }
  have hcard_eq : ∀ y : Fin m → Bool,
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = (e y).2.card := by
    intro y
    refine Finset.card_bij (fun q hq => ⟨q, Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1⟩)
      ?_ ?_ ?_
    · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val h
    · intro q hq
      exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩
  have hbij : (Finset.univ.filter (fun y : Fin m → Bool =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u)).card =
      ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.univ : Finset {q : Fin m // q ≠ p₀}).powersetCard u)).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨Finset.mem_univ _, Finset.subset_univ _,
        (hcard_eq y).symm.trans (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powersetCard] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [hcard_eq, e.apply_symm_apply]
      exact hp.2.2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
    Finset.card_univ]
  have hc : Fintype.card {q : Fin m // q ≠ p₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

private lemma add_one_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.choose]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      nlinarith

private lemma choose_mul_sub_eq (m u : ℕ) (hu : u < m) :
    (m - u) * Nat.choose m u = m * Nat.choose (m - 1) u := by
  cases m with
  | zero => omega
  | succ m' =>
    have hu' : u ≤ m' := Nat.lt_succ_iff.mp hu
    have h1 := add_one_mul_choose_succ m' (m' - u)
    have h3 : Nat.choose m' (m' - u) = Nat.choose m' u := Nat.choose_symm hu'
    have h4 : m' - u + 1 = m' + 1 - u := by omega
    have h5 : Nat.choose (m' + 1) (m' - u + 1) = Nat.choose (m' + 1) u := by
      rw [h4]; exact Nat.choose_symm (by omega)
    rw [h3, h5, h4] at h1
    simpa using h1

private lemma choose_mid_le_four_left {m u : ℕ} (hu : u < m) (hmid : isMid m u) :
    Nat.choose m u ≤ 4 * Nat.choose (m - 1) u := by
  have hmul := choose_mul_sub_eq m u hu
  have h1 : m ≤ 4 * (m - u) := by unfold isMid at hmid; omega
  have h2 : (m - u) * Nat.choose m u ≤ (m - u) * (4 * Nat.choose (m - 1) u) := by
    calc (m - u) * Nat.choose m u
        = m * Nat.choose (m - 1) u := hmul
      _ ≤ (4 * (m - u)) * Nat.choose (m - 1) u := Nat.mul_le_mul_right _ h1
      _ = (m - u) * (4 * Nat.choose (m - 1) u) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private lemma choose_mid_le_four_right {m u : ℕ} (hu : u < m) (hmid : isMid m (u + 1)) :
    Nat.choose m (u + 1) ≤ 4 * Nat.choose (m - 1) u := by
  cases m with
  | zero => omega
  | succ m' =>
    have hmul : (u + 1) * Nat.choose (m' + 1) (u + 1) = (m' + 1) * Nat.choose m' u :=
      add_one_mul_choose_succ m' u
    have h1 : m' + 1 ≤ 4 * (u + 1) := by unfold isMid at hmid; omega
    have h2 : (u + 1) * Nat.choose (m' + 1) (u + 1) ≤ (u + 1) * (4 * Nat.choose m' u) := by
      calc (u + 1) * Nat.choose (m' + 1) (u + 1)
          = (m' + 1) * Nat.choose m' u := hmul
        _ ≤ (4 * (u + 1)) * Nat.choose m' u := Nat.mul_le_mul_right _ h1
        _ = (u + 1) * (4 * Nat.choose m' u) := by ring
    simpa using Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos u)

private lemma exists_perm_of_wt_except {m : ℕ} (p p₀ : Fin m) (y y' : Fin m → Bool)
    (heq : ((Finset.univ.erase p).filter (fun q => y q = true)).card =
      ((Finset.univ.erase p₀).filter (fun q => y' q = true)).card) :
    ∃ τ : Equiv.Perm (Fin m), τ p = p₀ ∧ ∀ q : Fin m, q ≠ p → y' (τ q) = y q := by
  let T₁ := (Finset.univ.erase p).filter (fun q => y q = true)
  let T₂ := (Finset.univ.erase p₀).filter (fun q => y' q = true)
  let F₁ := (Finset.univ.erase p).filter (fun q => y q = false)
  let F₂ := (Finset.univ.erase p₀).filter (fun q => y' q = false)
  have hF : F₁.card = F₂.card := by
    have h1 : T₁.card + F₁.card = (Finset.univ.erase p).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; cases h : y q <;> simp [T₁, F₁, h]
      · rw [Finset.disjoint_left]; intro q h1 h2; simp [T₁, F₁] at h1 h2; rw [h1.2] at h2; cases h2.2
    have h2 : T₂.card + F₂.card = (Finset.univ.erase p₀).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; cases h : y' q <;> simp [T₂, F₂, h]
      · rw [Finset.disjoint_left]; intro q h1 h2; simp [T₂, F₂] at h1 h2; rw [h1.2] at h2; cases h2.2
    have he1 : (Finset.univ.erase p).card = (Finset.univ.erase p₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_erase_of_mem (Finset.mem_univ p₀)]
    have hT : T₁.card = T₂.card := heq
    omega
  let cls₁ : Fin m → Fin 3 := fun q => if q = p then 0 else if y q = true then 1 else 2
  let cls₂ : Fin m → Fin 3 := fun q => if q = p₀ then 0 else if y' q = true then 1 else 2
  have hcard : ∀ c : Fin 3,
      Fintype.card {q : Fin m // cls₁ q = c} = Fintype.card {q : Fin m // cls₂ q = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases c
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 0)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 0)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 0) = {p} := by
        ext q; by_cases h : q = p <;> simp [cls₁, h]; split_ifs <;> decide
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 0) = {p₀} := by
        ext q; by_cases h : q = p₀ <;> simp [cls₂, h]; split_ifs <;> decide
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 1)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 1)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 1) = T₁ := by
        ext q; by_cases h : q = p
        · simp [cls₁, T₁, h]
        · cases hy : y q <;> simp [cls₁, T₁, h, hy]
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 1) = T₂ := by
        ext q; by_cases h : q = p₀
        · simp [cls₂, T₂, h]
        · cases hy : y' q <;> simp [cls₂, T₂, h, hy]
      rw [h1, h2, heq]
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 2)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 2)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 2) = F₁ := by
        ext q; by_cases h : q = p
        · simp [cls₁, F₁, h]
        · cases hy : y q <;> simp [cls₁, F₁, h, hy]
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 2) = F₂ := by
        ext q; by_cases h : q = p₀
        · simp [cls₂, F₂, h]
        · cases hy : y' q <;> simp [cls₂, F₂, h, hy]
      rw [h1, h2, hF]
  let e := Equiv.sigmaCongrRight fun c : Fin 3 => Fintype.equivOfCardEq (hcard c)
  let τ : Equiv.Perm (Fin m) :=
    ((Equiv.sigmaFiberEquiv cls₁).symm.trans e).trans (Equiv.sigmaFiberEquiv cls₂)
  have hcls : ∀ q : Fin m, cls₂ (τ q) = cls₁ q := by
    intro q
    have hmem : cls₂ (τ q) = (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).1 :=
      (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).2.2
    have hfst : (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).1 = cls₁ q := by
      simp [e, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  refine ⟨τ, ?_, ?_⟩
  · have hp := hcls p
    simp only [cls₁, ↓reduceIte] at hp
    by_contra hne
    simp only [cls₂, hne, ↓reduceIte] at hp
    split_ifs at hp <;> exact absurd hp (by decide)
  · intro q hq
    have hq' := hcls q
    have hτne : τ q ≠ p₀ := by
      intro h0
      rw [h0] at hq'
      simp only [cls₂, ↓reduceIte, cls₁, hq] at hq'
      split_ifs at hq' <;> exact absurd hq' (by decide)
    simp only [cls₁, cls₂, hq, hτne, ↓reduceIte] at hq'
    cases hy : y q <;> cases hy' : y' (τ q) <;> simp_all

private lemma exists_vec_wt_except {m : ℕ} (p₀ : Fin m) {u : ℕ} (hu : u < m) :
    ∃ y : Fin m → Bool, ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u := by
  have hle : u ≤ (Finset.univ.erase p₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨fun q => decide (q ∈ S), ?_⟩
  have hfilt : (Finset.univ.erase p₀).filter (fun q => decide (q ∈ S) = true) = S := by
    ext q
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  rw [hfilt, hScard]

private lemma middle_union_prob_le_four_cube {m : ℕ} (hm : 0 < m)
    (v : Fin m → (Fin m → Bool) → ℝ) (T : ℝ)
    (hsym : ∀ (p q : Fin m) (y y' : Fin m → Bool),
      ((Finset.univ.erase p).filter (fun r => y r = true)).card =
      ((Finset.univ.erase q).filter (fun r => y' r = true)).card →
      v p y = v q y') :
    let p₀ : Fin m := ⟨0, hm⟩
    avg (fun y : Fin m → Bool =>
        if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      4 * avg (fun y : Fin m → Bool => if T < |v p₀ y| then (1 : ℝ) else 0) := by
  intro p₀
  have hA : ∀ u : ℕ, ∃ val : ℝ, u < m →
      ∀ (p : Fin m) (y : Fin m → Bool),
        ((Finset.univ.erase p).filter (fun q => y q = true)).card = u → v p y = val := by
    intro u
    by_cases hu : u < m
    · obtain ⟨y₀, hy₀⟩ := exists_vec_wt_except p₀ hu
      exact ⟨v p₀ y₀, fun _ p y hy => hsym p p₀ y y₀ (hy.trans hy₀.symm)⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose A hA using hA
  have hval_false : ∀ (y : Fin m → Bool) (p : Fin m), y p = false →
      wt y < m ∧ v p y = A (wt y) := by
    intro y p hp
    have hnot : p ∉ Finset.univ.filter (fun q : Fin m => y q = true) := by simp [hp]
    have hlt : wt y < m := by
      have hss : Finset.univ.filter (fun q : Fin m => y q = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ p)⟩
      simpa [wt] using Finset.card_lt_card hss
    have heq : (Finset.univ.erase p).filter (fun q => y q = true) =
        Finset.univ.filter (fun q => y q = true) := by
      ext q; by_cases hqp : q = p
      · subst hqp; simp [hp]
      · simp [hqp]
    exact ⟨hlt, hA (wt y) hlt p y (by rw [heq]; rfl)⟩
  have hval_true : ∀ (y : Fin m → Bool) (p : Fin m), y p = true →
      0 < wt y ∧ wt y - 1 < m ∧ v p y = A (wt y - 1) := by
    intro y p hp
    have hmem : p ∈ Finset.univ.filter (fun q : Fin m => y q = true) := by simp [hp]
    have hpos : 0 < wt y := Finset.card_pos.mpr ⟨p, hmem⟩
    have hle : wt y ≤ m := by
      calc wt y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    have hlt : wt y - 1 < m := by omega
    have heq : ((Finset.univ.erase p).filter (fun q => y q = true)).card = wt y - 1 := by
      have hfilt : (Finset.univ.erase p).filter (fun q => y q = true) =
          (Finset.univ.filter (fun q => y q = true)).erase p := by
        ext q; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem hmem]; rfl
    exact ⟨hpos, hlt, hA (wt y - 1) hlt p y heq⟩
  unfold avg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpt : ∀ y : Fin m → Bool,
      (if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      (if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) +
      (if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) := by
    intro y
    by_cases h1 : isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y|
    · rw [if_pos h1]
      by_cases h2 : isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)|
      · rw [if_pos h2]
        have h3 : (0 : ℝ) ≤ if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · rw [if_neg h2, zero_add]
        by_cases h3 : isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)|
        · rw [if_pos h3]
        · exfalso
          rcases h1 with ⟨hmid, p, hp⟩
          cases hyp : y p
          · obtain ⟨hlt, hvp⟩ := hval_false y p hyp
            rw [hvp] at hp; exact h2 ⟨hmid, hlt, hp⟩
          · obtain ⟨hpos, _, hvp⟩ := hval_true y p hyp
            rw [hvp] at hp; exact h3 ⟨hmid, hpos, hp⟩
    · rw [if_neg h1]
      have h2 : (0 : ℝ) ≤ if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then 1 else 0 := by
        split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  have hsum_le :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) +
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => hpt y
  have hwt_mem : ∀ y : Fin m → Bool, wt y ∈ Finset.range (m + 1) := by
    intro y; rw [Finset.mem_range]
    have hle : wt y ≤ m := by
      calc wt y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    omega
  have hsum1 :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m, if isMid m u ∧ T < |A u| then (Nat.choose m u : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := wt)
      (fun y _ => hwt_mem y), Finset.sum_range_succ]
    have hlast : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = m),
          if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := Finset.mem_range.mp hu
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u),
          if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u),
          if isMid m u ∧ T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]; simp [hum]
    rw [hcongr, Finset.sum_const, card_wt_eq, nsmul_eq_mul]
    split_ifs <;> ring
  have hsum2 :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m, if isMid m (u + 1) ∧ T < |A u| then (Nat.choose m (u + 1) : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := wt)
      (fun y _ => hwt_mem y), Finset.sum_range_succ']
    have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = 0),
          if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u + 1),
          if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u + 1),
          if isMid m (u + 1) ∧ T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]; simp
    rw [hcongr, Finset.sum_const, card_wt_eq, nsmul_eq_mul]
    split_ifs <;> ring
  have hrhs_eq :
      4 * (∑ y : Fin m → Bool, if T < |v p₀ y| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m, if T < |A u| then (8 : ℝ) * (Nat.choose (m - 1) u : ℝ) else 0 := by
    let wtEx : (Fin m → Bool) → ℕ := fun y =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card
    have hmem : ∀ y : Fin m → Bool, wtEx y ∈ Finset.range m := by
      intro y; rw [Finset.mem_range]
      have hle : wtEx y ≤ (Finset.univ.erase p₀).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range m) (g := wtEx) (fun y _ => hmem y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := Finset.mem_range.mp hu
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wtEx y = u),
          if T < |v p₀ y| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wtEx y = u),
          if T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by rw [hA u hum p₀ y (Finset.mem_filter.mp hy).2]
    rw [hcongr, Finset.sum_const, card_wt_except_eq p₀ u, nsmul_eq_mul]
    push_cast
    split_ifs <;> ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib] at hsum_le
  rw [hrhs_eq]
  refine le_trans hsum_le (Finset.sum_le_sum fun u hu => ?_)
  have hum : u < m := Finset.mem_range.mp hu
  by_cases hAu : T < |A u|
  · rw [if_pos hAu]
    have h1 : (if isMid m u ∧ T < |A u| then (Nat.choose m u : ℝ) else 0) ≤
        4 * (Nat.choose (m - 1) u : ℝ) := by
      split_ifs with h
      · exact_mod_cast choose_mid_le_four_left hum h.1
      · positivity
    have h2 : (if isMid m (u + 1) ∧ T < |A u| then (Nat.choose m (u + 1) : ℝ) else 0) ≤
        4 * (Nat.choose (m - 1) u : ℝ) := by
      split_ifs with h
      · exact_mod_cast choose_mid_le_four_right hum h.1
      · positivity
    linarith
  · simp [hAu]

private lemma choose_le_exp_mul_div_pow (m d : ℕ) (hd : 1 ≤ d) :
    (Nat.choose m d : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
  have hdesc_eq : (m.descFactorial d : ℝ) = (d.factorial : ℝ) * (Nat.choose m d : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m d
  have hdesc_le : (m.descFactorial d : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow m d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hch_le : (Nat.choose m d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]; linarith
  have hexp_ge : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
    have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), (d : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (d : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    exact le_trans hterm hsum
  have hrew : (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d =
      Real.exp (d : ℝ) * ((m : ℝ) ^ d / (d : ℝ) ^ d) := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc]
  rw [hrew]
  calc (Nat.choose m d : ℝ)
      ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := hch_le
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * ((m : ℝ) ^ d / (d : ℝ) ^ d) := by
        have hdp : (d : ℝ) ^ d ≠ 0 := by positivity
        field_simp [hdp, ne_of_gt hfac_pos]
    _ ≤ Real.exp (d : ℝ) * ((m : ℝ) ^ d / (d : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hexp_ge (by positivity)

private lemma tail_decay_factor_le {m r : ℕ} (hr : 7 ≤ r) (hm : 2 ^ r ≤ m) :
    (3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) ≤
      (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r := by
  have hlog3 : Real.log 3 ≤ 6 / 5 := by
    have he6 : (3 : ℝ) ^ 5 < Real.exp 6 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow
      norm_num at hpow ⊢; linarith
    have hlog := Real.log_lt_log (by positivity) he6
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  have h2r_ge : (128 : ℝ) ≤ (2 : ℝ) ^ r := by
    have hnat : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have : (128 : ℕ) ≤ 2 ^ r := by simpa using hnat
    exact_mod_cast this
  have h3_le : (3 : ℝ) ^ (m / 2 ^ r) ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) := by
    have hdiv : ((m / 2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self m (2 ^ r)
    calc (3 : ℝ) ^ (m / 2 ^ r)
        = Real.exp (Real.log ((3 : ℝ) ^ (m / 2 ^ r))) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (((m / 2 ^ r : ℕ) : ℝ) * Real.log 3) := by rw [Real.log_pow]
      _ ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by norm_num)))
  have hexp_comb :
      Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * Real.exp (-(m : ℝ) / 16) ≤
        Real.exp (-((2 : ℝ) ^ r / 20)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcoef : (Real.log 3) / (2 : ℝ) ^ r ≤ (6 / 5 : ℝ) / 128 := by
      calc Real.log 3 / (2 : ℝ) ^ r
          ≤ (6 / 5 : ℝ) / (2 : ℝ) ^ r := div_le_div_of_nonneg_right hlog3 (by positivity)
        _ ≤ (6 / 5 : ℝ) / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2r_ge
    have hm_r : (2 : ℝ) ^ r ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : ((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3 = (m : ℝ) * (Real.log 3 / (2 : ℝ) ^ r) := by
      ring
    rw [hstep]; nlinarith
  have hlin : ∀ k : ℕ, 7 ≤ k → (64 / 10 : ℝ) + ((k - 7 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 20 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h1 : (2 : ℝ) ^ (7 + (j + 1)) / 20 = 2 * ((2 : ℝ) ^ (7 + j) / 20) := by
        rw [← add_assoc, pow_succ]; ring
      have h2 : (7 + (j + 1) - 7 : ℕ) = (7 + j - 7 : ℕ) + 1 := by omega
      rw [h1, h2]; push_cast; linarith [ih (by omega)]
  have hbase : Real.sqrt 2 * Real.exp (-(64 / 10 : ℝ)) ≤
      (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ 7 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he6 : (387 : ℝ) < Real.exp 6 := by
      have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow; norm_num at hpow ⊢; linarith
    have he04 : (14 / 10 : ℝ) ≤ Real.exp (4 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (4 / 10 : ℝ)]
    have he64 : (400 : ℝ) ≤ Real.exp (64 / 10 : ℝ) := by
      have hsplit : Real.exp (64 / 10 : ℝ) = Real.exp 6 * Real.exp (4 / 10 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]; nlinarith
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpow7 : Real.sqrt 2 * Real.sqrt 2 ^ 7 = 16 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.sqrt 2 ^ 7 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
        _ = 2 ^ 4 := by rw [h2]
        _ = 16 := by norm_num
    rw [Real.exp_neg, div_pow, one_pow, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc Real.sqrt 2
        = (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * (25 * (Real.sqrt 2 * Real.sqrt 2 ^ 7)) := by
          field_simp [ne_of_gt hsq2_pos]
      _ = (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * 400 := by rw [hpow7]; ring
      _ ≤ (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * Real.exp (64 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left he64 (by positivity)
  have hstep_exp : Real.exp (-((r - 7 : ℕ) : ℝ)) ≤ (1 / Real.sqrt 2) ^ (r - 7) := by
    have he_ge : Real.sqrt 2 ≤ Real.exp 1 := by
      have hsq2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) he_ge
    calc Real.exp (-((r - 7 : ℕ) : ℝ))
        = Real.exp (-1 : ℝ) ^ (r - 7) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / Real.sqrt 2) ^ (r - 7) := pow_le_pow_left₀ (by positivity) hinv (r - 7)
  have hsplit_r : (1 / Real.sqrt 2) ^ r = (1 / Real.sqrt 2) ^ 7 * (1 / Real.sqrt 2) ^ (r - 7) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  calc (3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))
      ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_right h3_le (by positivity)
    _ = Real.sqrt 2 * (Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * Real.exp (-(m : ℝ) / 16)) := by
        ring
    _ ≤ Real.sqrt 2 * Real.exp (-((2 : ℝ) ^ r / 20)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ ≤ Real.sqrt 2 * Real.exp (-((64 / 10 : ℝ) + ((r - 7 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hlin r hr))) (by positivity)
    _ = (Real.sqrt 2 * Real.exp (-(64 / 10 : ℝ))) * Real.exp (-((r - 7 : ℕ) : ℝ)) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ ((1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ 7) * (1 / Real.sqrt 2) ^ (r - 7) :=
        mul_le_mul hbase hstep_exp (by positivity) (by positivity)
    _ = (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r := by rw [hsplit_r]; ring

private lemma fourier_eq_of_perm_gen {n : ℕ} {f : (Fin n → Bool) → Bool}
    {σ : Equiv.Perm (Fin n)} (hinv : ∀ x, f (x ∘ σ.symm) = f x)
    {S₁ S₂ : Finset (Fin n)} (hS : ∀ i, σ i ∈ S₂ ↔ i ∈ S₁) :
    fourier f S₂ = fourier f S₁ := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun x => x ∘ σ
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hf : f (e x) = f x := hinv x
  have hprod : ∏ j ∈ S₂, sgn (e x j) = ∏ i ∈ S₁, sgn (x i) := by
    symm
    refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi; exact (hS i).mpr hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, (hS (σ.symm j)).mp (by simpa using hj), by simp⟩
    · intro i _; simp [e]
  rw [hf, hprod]

private def degB {n k : ℕ} (blk : Fin n → Fin k) (b : Fin k) (S : Finset (Fin n)) : ℕ :=
  (S.filter (fun i => blk i = b)).card

private def blockSet {n k : ℕ} (blk : Fin n → Fin k) (b : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => blk i = b)

private def inShellPow (m r d : ℕ) : Prop :=
  1 ≤ d ∧ 2 ^ r * d ≤ m ∧ m < 2 ^ (r + 1) * d

private instance (m r d : ℕ) : Decidable (inShellPow m r d) := by
  unfold inShellPow; infer_instance

private lemma exists_unique_shellPow {n m d : ℕ} (hm : m ≤ n) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    ∃ r ∈ Finset.range (n + 1), inShellPow m r d ∧
      ∀ r' ∈ Finset.range (n + 1), inShellPow m r' d → r' = r := by
  let r := Nat.log 2 (m / d)
  have hq_pos : 0 < m / d := Nat.div_pos hdm (by omega)
  have h2r_le_q : 2 ^ r ≤ m / d := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hq_lt : m / d < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m / d)
  have hlo : 2 ^ r * d ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h2r_le_q
  have hhi : m < 2 ^ (r + 1) * d := by
    have h1 := Nat.div_add_mod m d
    have h2 : m % d < d := Nat.mod_lt m (by omega)
    have h3 : m / d + 1 ≤ 2 ^ (r + 1) := hq_lt
    have h4 : (m / d + 1) * d ≤ 2 ^ (r + 1) * d := Nat.mul_le_mul_right d h3
    nlinarith
  have hr_lt : r < n + 1 := by
    have hpow_gt : r < 2 ^ r := Nat.lt_two_pow_self
    have h2r_le_m : 2 ^ r ≤ m := le_trans (by nlinarith : 2 ^ r ≤ 2 ^ r * d) hlo
    omega
  refine ⟨r, Finset.mem_range.mpr hr_lt, ⟨hd1, hlo, hhi⟩, ?_⟩
  intro r' _ hr'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : 2 ^ (r' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hlt
    have hmul : 2 ^ (r' + 1) * d ≤ 2 ^ r * d := Nat.mul_le_mul_right d hp
    linarith [hr'.2.2]
  · have hp : 2 ^ (r + 1) ≤ 2 ^ r' := Nat.pow_le_pow_right (by norm_num) hgt
    have hmul : 2 ^ (r + 1) * d ≤ 2 ^ r' * d := Nat.mul_le_mul_right d hp
    linarith [hr'.2.1]

private lemma choose_rpow_le_shellPow {m r d : ℕ} (hs : inShellPow m r d) :
    (Nat.choose m d : ℝ) ^ (1 / (4 * (d : ℝ))) ≤
      (2 * Real.exp 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r := by
  obtain ⟨hd1, _, hhi⟩ := hs
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hm_div : (m : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    rw [div_le_iff₀ hd_pos]
    exact_mod_cast le_of_lt hhi
  have hch_le : (Nat.choose m d : ℝ) ≤ (2 * Real.exp 1 * (2 : ℝ) ^ r) ^ d := by
    calc (Nat.choose m d : ℝ)
        ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow m d hd1
      _ = (Real.exp 1 * ((m : ℝ) / (d : ℝ))) ^ d := by ring_nf
      _ ≤ (Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm_div (by positivity)) d
      _ = (2 * Real.exp 1 * (2 : ℝ) ^ r) ^ d := by rw [pow_succ]; ring_nf
  have hbase_nn : 0 ≤ 2 * Real.exp 1 * (2 : ℝ) ^ r := by positivity
  have hexp_nn : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hrhs_eq : ((2 * Real.exp 1 * (2 : ℝ) ^ r) ^ d) ^ (1 / (4 * (d : ℝ))) =
      (2 * Real.exp 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r := by
    rw [← Real.rpow_natCast (2 * Real.exp 1 * (2 : ℝ) ^ r) d, ← Real.rpow_mul hbase_nn]
    have hmul : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by field_simp [ne_of_gt hd_pos]
    rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
      mul_comm (r : ℝ) (1 / 4 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [← hrhs_eq]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hch_le hexp_nn

private lemma shell_a_l2_sum {n k : ℕ} (blk : Fin n → Fin k)
    (f : (Fin n → Bool) → Bool) (b : Fin k) (shellSets : Finset (Finset (Fin n))) :
    ∑ j ∈ blockSet blk b,
        avg (fun x => (∑ S ∈ shellSets.filter (fun S => j ∈ S), fourier f S * chi (S.erase j) x) ^ 2) =
      ∑ S ∈ shellSets, (degB blk b S : ℝ) * fourier f S ^ 2 := by
  set B := blockSet blk b
  let a : Fin n → (Fin n → Bool) → ℝ := fun j x =>
    ∑ S ∈ shellSets.filter (fun S => j ∈ S), fourier f S * chi (S.erase j) x
  have ha_l2 : ∀ j ∈ B, avg (fun x => a j x ^ 2) =
      ∑ S ∈ shellSets.filter (fun S => j ∈ S), fourier f S ^ 2 := by
    intro j _
    let c_j : Finset (Fin n) → ℝ := fun U =>
      if j ∉ U ∧ insert j U ∈ shellSets then fourier f (insert j U) else 0
    have ha_eq : ∀ x, a j x = ∑ U : Finset (Fin n), c_j U * chi U x := by
      intro x
      dsimp only [a, c_j]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun U _ => insert j U) ?_ ?_ ?_ ?_
      · intro U hU
        have h := (Finset.mem_filter.mp hU).2
        exact Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 := (Finset.mem_filter.mp hU₁).2.1
        have h2 := (Finset.mem_filter.mp hU₂).2.1
        ext i; have hi := Finset.ext_iff.mp heq i
        by_cases hij : i = j
        · subst hij; simp [h1, h2]
        · simpa [Finset.mem_insert, hij] using hi
      · intro S hS
        have h := Finset.mem_filter.mp hS
        refine ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩,
          Finset.insert_erase h.2⟩
      · intro U hU; rw [Finset.erase_insert (Finset.mem_filter.mp hU).2.1]
    simp_rw [ha_eq]
    rw [avg_linear_comb_sq]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
      (fun U : Finset (Fin n) => j ∉ U ∧ insert j U ∈ shellSets)))]
    · refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
      · intro S hS
        have h := Finset.mem_filter.mp hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S,
          by rw [Finset.insert_erase h.2]; exact h.1⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
      · intro U hU
        have h := (Finset.mem_filter.mp hU).2
        exact ⟨insert j U, Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩,
          Finset.erase_insert h.1⟩
      · intro S hS
        have h := Finset.mem_filter.mp hS
        have hcond : j ∉ S.erase j ∧ insert j (S.erase j) ∈ shellSets :=
          ⟨Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩
        dsimp only [c_j]; rw [if_pos hcond, Finset.insert_erase h.2]
    · intro U _ hnot
      have : ¬ (j ∉ U ∧ insert j U ∈ shellSets) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      dsimp only [c_j]; rw [if_neg this, zero_pow (by norm_num)]
  calc ∑ j ∈ B, avg (fun x => a j x ^ 2)
      = ∑ j ∈ B, ∑ S ∈ shellSets, if j ∈ S then fourier f S ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j hj => by rw [ha_l2 j hj, Finset.sum_filter]
    _ = ∑ S ∈ shellSets, ∑ j ∈ B, if j ∈ S then fourier f S ^ 2 else 0 := Finset.sum_comm
    _ = ∑ S ∈ shellSets, (degB blk b S : ℝ) * fourier f S ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (B.filter (fun j => j ∈ S)).card = degB blk b S := by
          unfold degB; congr 1; ext i; simp [B, blockSet, and_comm]
        rw [hcard]

private lemma shell_a_perm_eq {n k : ℕ} (blk : Fin n → Fin k)
    (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x)
    (b : Fin k) (r : ℕ) (σ : Equiv.Perm (Fin n)) (j j' : Fin n) (x x' : Fin n → Bool)
    (hblk : ∀ i, blk (σ i) = blk i) (hσj : σ j = j') (hxx' : ∀ i, i ≠ j → x' (σ i) = x i) :
    let shellSets := Finset.univ.filter (fun S : Finset (Fin n) =>
      inShellPow (blockSet blk b).card r (degB blk b S))
    (∑ S ∈ shellSets.filter (fun S => j ∈ S), fourier f S * chi (S.erase j) x) =
      ∑ S ∈ shellSets.filter (fun S => j' ∈ S), fourier f S * chi (S.erase j') x' := by
  intro shellSets
  have hdeg_map : ∀ S : Finset (Fin n), degB blk b (S.map σ.toEmbedding) = degB blk b S := by
    intro S; dsimp only [degB]; symm
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hiS, rfl⟩, (hblk i).trans hib⟩
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro i hi
      obtain ⟨hiM, hib⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_map.mp hiM with ⟨i₀, hi₀S, rfl⟩
      exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, (hblk i₀).symm.trans hib⟩, rfl⟩
  refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hsh, hjS⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hdeg_map]; exact (Finset.mem_filter.mp hsh).2
    · exact Finset.mem_map.mpr ⟨j, hjS, hσj⟩
  · intro S₁ _ S₂ _ heq
    ext i; have hi := Finset.ext_iff.mp heq (σ i)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi
    constructor
    · intro h; rcases hi.mp ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
    · intro h; rcases hi.mpr ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
  · intro S' hS'
    obtain ⟨hsh', hj'S'⟩ := Finset.mem_filter.mp hS'
    let S := S'.map σ.symm.toEmbedding
    have hSmap : S.map σ.toEmbedding = S' := by ext i; simp [S]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, hSmap⟩
    · rw [← hdeg_map S, hSmap]; exact (Finset.mem_filter.mp hsh').2
    · refine Finset.mem_map.mpr ⟨j', hj'S', ?_⟩; simp [← hσj]
  · intro S _
    have hblk_symm : ∀ i, blk (σ.symm i) = blk i := fun i => by
      have h := hblk (σ.symm i); simpa using h.symm
    have hf_eq : fourier f (S.map σ.toEmbedding) = fourier f S :=
      fourier_eq_of_perm_gen (hsym σ.symm hblk_symm) fun i => by simp
    have hchi_eq : chi (S.erase j) x = chi ((S.map σ.toEmbedding).erase j') x' := by
      unfold chi
      refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
        refine Finset.mem_erase.mpr ⟨fun h => hne (σ.injective (h.trans hσj.symm)),
          Finset.mem_map.mpr ⟨i, hiS, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro i' hi'
        obtain ⟨hne', hi'M⟩ := Finset.mem_erase.mp hi'
        rcases Finset.mem_map.mp hi'M with ⟨i, hiS, rfl⟩
        exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hne' (h ▸ hσj), hiS⟩, rfl⟩
      · intro i hi; rw [hxx' i (Finset.ne_of_mem_erase hi)]
    rw [hf_eq, hchi_eq]

private lemma shell_tail_bonami_step {n k : ℕ} (blk : Fin n → Fin k)
    (f : (Fin n → Bool) → Bool) (b : Fin k) (r : ℕ) (j₀ : Fin n) :
    let B := blockSet blk b
    let m := B.card
    let shellSets := Finset.univ.filter (fun S : Finset (Fin n) => inShellPow m r (degB blk b S))
    let a₀ : (Fin n → Bool) → ℝ := fun x =>
      ∑ S ∈ shellSets.filter (fun S => j₀ ∈ S), fourier f S * chi (S.erase j₀) x
    let wtB : (Fin n → Bool) → ℕ := fun x => (B.filter (fun i => x i = true)).card
    avg (fun x => a₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
      ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
        avg (fun x => a₀ x ^ 2) := by
  intro B m shellSets a₀ wtB
  let Bc := Finset.univ \ B
  let m' := Bc.card
  let eB : Fin m ≃ {i : Fin n // i ∈ B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eBc : Fin m' ≃ {i : Fin n // i ∈ Bc} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eSplit : Fin m ⊕ Fin m' ≃ Fin n :=
    { toFun := Sum.elim (fun p => (eB p : Fin n)) (fun q => (eBc q : Fin n))
      invFun := fun i =>
        if hi : i ∈ B then Sum.inl (eB.symm ⟨i, hi⟩)
        else Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl p => simp [(eB p).2]
        | inr q =>
          have hnot : (eBc q : Fin n) ∉ B := (Finset.mem_sdiff.mp (eBc q).2).2
          simp [hnot]
      right_inv := fun i => by by_cases hi : i ∈ B <;> simp [hi] }
  let eCube : ((Fin m → Bool) × (Fin m' → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun p i => Sum.elim p.1 p.2 (eSplit.symm i)
      invFun := fun x => (fun p => x (eSplit (Sum.inl p)), fun q => x (eSplit (Sum.inr q)))
      left_inv := fun ⟨y, z⟩ => by ext p <;> simp
      right_inv := fun x => by
        funext i; dsimp only
        cases hs : eSplit.symm i with
        | inl p => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply]
        | inr q => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply] }
  have hmm' : m + m' = n := by
    have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := B) (t := Finset.univ))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have havg_split : ∀ F : (Fin n → Bool) → ℝ,
      avg F = avg (fun z : Fin m' → Bool => avg (fun y : Fin m → Bool => F (eCube (y, z)))) := by
    intro F; unfold avg
    rw [← Equiv.sum_comp eCube F, Fintype.sum_prod_type_right, ← Finset.sum_div, div_div,
      ← pow_add, hmm']
  have hwtB_cube : ∀ y z, wtB (eCube (y, z)) = wt y := by
    intro y z; dsimp only [wtB, wt]; symm
    refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
    · intro p hp
      have heq : eCube (y, z) (eB p : Fin n) = y p := by
        change Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))) = y p; simp
      exact Finset.mem_filter.mpr ⟨(eB p).2, heq.trans (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
    · intro i hi
      obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
      refine ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have heq : eCube (y, z) i = y (eB.symm ⟨i, hiB⟩) := by
        change Sum.elim y z (eSplit.symm i) = y (eB.symm ⟨i, hiB⟩); simp [eSplit, hiB]
      exact heq.symm.trans hit
  have hslice_deg : ∀ (z : Fin m' → Bool) (U : Finset (Fin m)),
      m / 2 ^ r < U.card → fhat (fun y : Fin m → Bool => a₀ (eCube (y, z))) U = 0 := by
    intro z U hU
    have hchi_split : ∀ (S : Finset (Fin n)) (y : Fin m → Bool),
        chi S (eCube (y, z)) =
          chi (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)) y *
          chi (Finset.univ.filter (fun q : Fin m' => (eBc q : Fin n) ∈ S)) z := by
      intro S y
      have hdisj : Disjoint (S ∩ B) (S ∩ Bc) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
      have hun : (S ∩ B) ∪ (S ∩ Bc) = S := by ext i; by_cases hi : i ∈ B <;> simp [Bc, hi]
      unfold chi
      conv_lhs => rw [← hun]
      rw [Finset.prod_union hdisj]
      congr 1
      · symm
        refine Finset.prod_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eB p).2⟩
        · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hiB⟩ := Finset.mem_inter.mp hi
          exact ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        · intro p _
          change sgn (y p) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))))
          simp
      · symm
        refine Finset.prod_bij (fun q _ => (eBc q : Fin n)) ?_ ?_ ?_ ?_
        · intro q hq; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hq).2, (eBc q).2⟩
        · intro q₁ _ q₂ _ h; exact eBc.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hiBc⟩ := Finset.mem_inter.mp hi
          exact ⟨eBc.symm ⟨i, hiBc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        · intro q _
          change sgn (z q) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inr q))))
          simp
    unfold fhat
    have hexp : (fun y : Fin m → Bool => a₀ (eCube (y, z)) * chi U y) =
        fun y : Fin m → Bool =>
          ∑ S ∈ shellSets.filter (fun S => j₀ ∈ S),
            (fourier f S *
              chi (Finset.univ.filter (fun q : Fin m' => (eBc q : Fin n) ∈ S.erase j₀)) z) *
            (chi (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)) y *
              chi U y) := by
      funext y; dsimp only [a₀]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by rw [hchi_split (S.erase j₀) y]; ring
    rw [hexp, avg_sum]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [avg_const_mul, avg_chi_mul]
    have hsh := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have hcard_le : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)).card ≤
        degB blk b S := by
      have h1 : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)).card ≤
          (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)).card :=
        Finset.card_le_card fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).2⟩
      have h2 : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)).card = degB blk b S := by
        dsimp only [degB]
        refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
            (Finset.mem_filter.mp (eB p).2).2⟩
        · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
        · intro i hi
          obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
          have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib⟩
          exact ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
      omega
    have hd_le_div : degB blk b S ≤ m / 2 ^ r :=
      Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith [hsh.2.1])
    have hne : Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀) ≠ U := by
      intro heq; rw [heq] at hcard_le; omega
    rw [if_neg hne, mul_zero]
  rw [havg_split, havg_split (fun x => a₀ x ^ 2), ← avg_const_mul]
  refine avg_mono fun z => ?_
  have hrew : (fun y : Fin m → Bool =>
      a₀ (eCube (y, z)) ^ 2 * (if isTail m (wtB (eCube (y, z))) then (1 : ℝ) else 0)) =
      fun y : Fin m → Bool =>
        a₀ (eCube (y, z)) ^ 2 * (if isTail m (wt y) then (1 : ℝ) else 0) := by
    funext y; rw [hwtB_cube y z]
  rw [hrew]
  have hcs := avg_mul_le_sqrt (fun y : Fin m → Bool => a₀ (eCube (y, z)) ^ 2)
    (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)
  have hpow4 : (fun y : Fin m → Bool => (a₀ (eCube (y, z)) ^ 2) ^ 2) =
      fun y : Fin m → Bool => a₀ (eCube (y, z)) ^ 4 := by funext y; ring
  have hind_sq : (fun y : Fin m → Bool => (if isTail m (wt y) then (1 : ℝ) else 0) ^ 2) =
      fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0 := by
    funext y; split_ifs <;> norm_num
  rw [hpow4, hind_sq] at hcs
  have hbon := bonami_4_2_deg_le (fun y : Fin m → Bool => a₀ (eCube (y, z))) (hslice_deg z)
  have hhoef : Real.sqrt (avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)) ≤
      Real.sqrt 2 * Real.exp (-(m : ℝ) / 16) := by
    have h1 := Real.sqrt_le_sqrt (hoeffding_tail_prob_le m)
    have hexp_sq : Real.exp (-(m : ℝ) / 8) = Real.exp (-(m : ℝ) / 16) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at h1
    exact h1
  calc avg (fun y : Fin m → Bool =>
        a₀ (eCube (y, z)) ^ 2 * (if isTail m (wt y) then (1 : ℝ) else 0))
      ≤ Real.sqrt (avg (fun y : Fin m → Bool => a₀ (eCube (y, z)) ^ 4)) *
        Real.sqrt (avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)) := hcs
    _ ≤ ((3 : ℝ) ^ (m / 2 ^ r) * avg (fun y : Fin m → Bool => a₀ (eCube (y, z)) ^ 2)) *
        (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) :=
        mul_le_mul hbon hhoef (Real.sqrt_nonneg _)
          (mul_nonneg (by positivity) (avg_nonneg fun _ => sq_nonneg _))
    _ = ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
        avg (fun y : Fin m → Bool => a₀ (eCube (y, z)) ^ 2) := by ring

private lemma block_shell_influence_decay {n k : ℕ} (blk : Fin n → Fin k)
    (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x)
    (b : Fin k) (r : ℕ) (hr7 : 7 ≤ r) :
    let B := blockSet blk b
    let m := B.card
    let shellSets := Finset.univ.filter (fun S : Finset (Fin n) => inShellPow m r (degB blk b S))
    ∑ S ∈ shellSets, (degB blk b S : ℝ) * fourier f S ^ 2 ≤
      9 * (1 / Real.sqrt 2) ^ r *
        ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 := by
  intro B m shellSets
  set E : ℝ := ∑ S ∈ shellSets, (degB blk b S : ℝ) * fourier f S ^ 2
  set IB : ℝ := ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hIB_nn : 0 ≤ IB := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases hm2r : 2 ^ r ≤ m
  · have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hm2r
    set T : ℝ := (9 / 2 : ℝ) * (1 / Real.sqrt 2) ^ r
    have hT : 0 < T := by positivity
    let coeff : Finset (Fin n) → ℝ := fun S =>
      if S ∈ shellSets then fourier f S * (degB blk b S : ℝ) else 0
    let a : Fin n → (Fin n → Bool) → ℝ := fun j x =>
      ∑ S ∈ shellSets.filter (fun S => j ∈ S), fourier f S * chi (S.erase j) x
    let g : (Fin n → Bool) → ℝ := fun x => ∑ j ∈ B, sgn (x j) * phiClip T (a j x)
    let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), coeff S * chi S x
    have hψ_eq : ∀ x, ∑ j ∈ B, sgn (x j) * a j x = ψ x := by
      intro x
      dsimp only [a, ψ]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ j ∈ B,
          ∑ S ∈ shellSets.filter (fun S => j ∈ S), sgn (x j) * (fourier f S * chi (S.erase j) x) =
          ∑ S ∈ shellSets, if j ∈ S then fourier f S * chi S x else 0 := by
        intro j _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hjS := (Finset.mem_filter.mp hS).2
        have hchi : sgn (x j) * chi (S.erase j) x = chi S x := by
          unfold chi; exact Finset.mul_prod_erase S (fun i => sgn (x i)) hjS
        calc sgn (x j) * (fourier f S * chi (S.erase j) x)
            = fourier f S * (sgn (x j) * chi (S.erase j) x) := by ring
          _ = fourier f S * chi S x := by rw [hchi]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ S ∈ shellSets, ∑ j ∈ B, (if j ∈ S then fourier f S * chi S x else 0) =
          ∑ S ∈ shellSets, coeff S * chi S x := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (B.filter (fun j => j ∈ S)).card = degB blk b S := by
          unfold degB; congr 1; ext i; simp [B, blockSet, and_comm]
        rw [hcard]; dsimp only [coeff]; rw [if_pos hS]; ring
      rw [h2]
      exact Finset.sum_subset (Finset.subset_univ shellSets) fun S _ hnot => by
        dsimp only [coeff]; rw [if_neg hnot, zero_mul]
    have hE_decomp : E = avg (fun x => sgn (f x) * g x) +
        ∑ j ∈ B, avg (fun x => sgn (f x) * (sgn (x j) * clip T (a j x))) := by
      have hE_ip : E = avg (fun x => sgn (f x) * ψ x) := by
        have hcomm : (fun x => sgn (f x) * ψ x) = fun x => ψ x * sgn (f x) := by funext x; ring
        rw [hcomm, avg_linear_comb_mul]
        dsimp only [E]
        rw [← Finset.sum_subset (Finset.subset_univ shellSets)]
        · refine Finset.sum_congr rfl fun S hS => ?_
          dsimp only [coeff]; rw [if_pos hS, ← fourier_eq_fhat_sgn]; ring
        · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_mul]
      have hψ_split : ∀ x, ψ x = g x + ∑ j ∈ B, sgn (x j) * clip T (a j x) := by
        intro x
        rw [← hψ_eq x]
        dsimp only [g]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by unfold phiClip; ring
      rw [hE_ip]
      have hmul : (fun x => sgn (f x) * ψ x) =
          fun x => sgn (f x) * g x + ∑ j ∈ B, sgn (f x) * (sgn (x j) * clip T (a j x)) := by
        funext x; rw [hψ_split x, mul_add]; congr 1; exact Finset.mul_sum _ _ _
      rw [hmul, avg_add, avg_sum]
    have hclip_le : ∑ j ∈ B, avg (fun x => sgn (f x) * (sgn (x j) * clip T (a j x))) ≤ T * IB := by
      have h1 := sum_block_avg_sgn_mul_indep_le f B (fun j x => clip T (a j x)) T
        (fun j _ x c => by
          congr 1; dsimp only [a]
          exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep])
        (fun j _ x => abs_clip_le (le_of_lt hT) _)
      have hIB_eq : ∑ S : Finset (Fin n), ((S ∩ B).card : ℝ) * fourier f S ^ 2 = IB := by
        refine Finset.sum_congr rfl fun S _ => ?_
        have hcard : (S ∩ B).card = degB blk b S := by
          unfold degB; congr 1; ext i; simp [B, blockSet]
        rw [hcard]
      rwa [hIB_eq] at h1
    have hsum_a_sq : ∑ j ∈ B, avg (fun x => a j x ^ 2) = E :=
      shell_a_l2_sum blk f b shellSets
    let Bc := Finset.univ \ B
    let m' := Bc.card
    let eB : Fin m ≃ {i : Fin n // i ∈ B} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    let eBc : Fin m' ≃ {i : Fin n // i ∈ Bc} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    let eSplit : Fin m ⊕ Fin m' ≃ Fin n :=
      { toFun := Sum.elim (fun p => (eB p : Fin n)) (fun q => (eBc q : Fin n))
        invFun := fun i =>
          if hi : i ∈ B then Sum.inl (eB.symm ⟨i, hi⟩)
          else Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        left_inv := fun s => by
          cases s with
          | inl p => simp [(eB p).2]
          | inr q =>
            have hnot : (eBc q : Fin n) ∉ B := (Finset.mem_sdiff.mp (eBc q).2).2
            simp [hnot]
        right_inv := fun i => by by_cases hi : i ∈ B <;> simp [hi] }
    let eCube : ((Fin m → Bool) × (Fin m' → Bool)) ≃ (Fin n → Bool) :=
      { toFun := fun p i => Sum.elim p.1 p.2 (eSplit.symm i)
        invFun := fun x => (fun p => x (eSplit (Sum.inl p)), fun q => x (eSplit (Sum.inr q)))
        left_inv := fun ⟨y, z⟩ => by ext p <;> simp
        right_inv := fun x => by
          funext i; dsimp only
          cases hs : eSplit.symm i with
          | inl p => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply]
          | inr q => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply] }
    have hmm' : m + m' = n := by
      have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := B) (t := Finset.univ))
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    have havg_split : ∀ F : (Fin n → Bool) → ℝ,
        avg F = avg (fun z : Fin m' → Bool => avg (fun y : Fin m → Bool => F (eCube (y, z)))) := by
      intro F; unfold avg
      rw [← Equiv.sum_comp eCube F, Fintype.sum_prod_type_right, ← Finset.sum_div, div_div,
        ← pow_add, hmm']
    let wtB : (Fin n → Bool) → ℕ := fun x => (B.filter (fun i => x i = true)).card
    have hwtB_cube : ∀ y z, wtB (eCube (y, z)) = wt y := by
      intro y z; dsimp only [wtB, wt]; symm
      refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
      · intro p hp
        have heq : eCube (y, z) (eB p : Fin n) = y p := by
          change Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))) = y p; simp
        exact Finset.mem_filter.mpr ⟨(eB p).2, heq.trans (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
      · intro i hi
        obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
        refine ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have heq : eCube (y, z) i = y (eB.symm ⟨i, hiB⟩) := by
          change Sum.elim y z (eSplit.symm i) = y (eB.symm ⟨i, hiB⟩); simp [eSplit, hiB]
        exact heq.symm.trans hit
    have ha_indep : ∀ j ∈ B, ∀ x c, a j (Function.update x j c) = a j x := by
      intro j _ x c; dsimp only [a]
      exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep]
    have ha_curl : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x, discDeriv j (a i) x = discDeriv i (a j) x := by
      intro i _ j _ hij x; dsimp only [a]
      rw [discDeriv_sum, discDeriv_sum]
      have h1 : ∀ S ∈ shellSets.filter (fun S => i ∈ S),
          discDeriv j (fun y => fourier f S * chi (S.erase i) y) x =
          if j ∈ S then fourier f S * chi ((S.erase i).erase j) x else 0 := by
        intro S _
        rw [discDeriv_const_mul, discDeriv_chi]
        have hmem : j ∈ S.erase i ↔ j ∈ S := Finset.mem_erase.trans (and_iff_right hij.symm)
        by_cases hj : j ∈ S
        · rw [if_pos (hmem.mpr hj), if_pos hj]
        · rw [if_neg (fun h => hj (hmem.mp h)), if_neg hj, mul_zero]
      have h2 : ∀ S ∈ shellSets.filter (fun S => j ∈ S),
          discDeriv i (fun y => fourier f S * chi (S.erase j) y) x =
          if i ∈ S then fourier f S * chi ((S.erase j).erase i) x else 0 := by
        intro S _
        rw [discDeriv_const_mul, discDeriv_chi]
        have hmem : i ∈ S.erase j ↔ i ∈ S := Finset.mem_erase.trans (and_iff_right hij)
        by_cases hi : i ∈ S
        · rw [if_pos (hmem.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hmem.mp h)), if_neg hi, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun S _ => by rw [Finset.erase_right_comm]
      ext S; dsimp only [shellSets]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hg_l2 : avg (fun x => g x ^ 2) ≤ ((m : ℝ) / (2 : ℝ) ^ r) * E := by
      have hcontr : avg (fun x => g x ^ 2) ≤ avg (fun x => ψ x ^ 2) := by
        have h := nonlinear_hodge_l2_contraction B a T (le_of_lt hT) ha_indep ha_curl
        simp_rw [hψ_eq] at h
        exact h
      have hψ_l2 : avg (fun x => ψ x ^ 2) ≤ ((m : ℝ) / (2 : ℝ) ^ r) * E := by
        rw [avg_linear_comb_sq, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ shellSets)]
        · refine Finset.sum_le_sum fun S hS => ?_
          have hs := (Finset.mem_filter.mp hS).2
          have hd_le : (degB blk b S : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
            rw [le_div_iff₀ (by positivity)]
            have : degB blk b S * 2 ^ r ≤ m := by linarith [hs.2.1]
            exact_mod_cast this
          dsimp only [coeff]; rw [if_pos hS]
          have hsq_eq : (fourier f S * (degB blk b S : ℝ)) ^ 2 =
              ((degB blk b S : ℝ) * fourier f S ^ 2) * (degB blk b S : ℝ) := by ring
          rw [hsq_eq]
          calc ((degB blk b S : ℝ) * fourier f S ^ 2) * (degB blk b S : ℝ)
              ≤ ((degB blk b S : ℝ) * fourier f S ^ 2) * ((m : ℝ) / (2 : ℝ) ^ r) :=
                mul_le_mul_of_nonneg_left hd_le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            _ = (m : ℝ) / (2 : ℝ) ^ r * ((degB blk b S : ℝ) * fourier f S ^ 2) := by ring
        · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_pow (by norm_num)]
      exact le_trans hcontr hψ_l2
    let p₀ : Fin m := ⟨0, hm_pos⟩
    let j₀ : Fin n := (eB p₀ : Fin n)
    have hj₀B : j₀ ∈ B := (eB p₀).2
    have hsym_avg : ∀ j ∈ B, avg (fun x => a j x ^ 2) = avg (fun x => a j₀ x ^ 2) ∧
        avg (fun x => a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) =
        avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
      intro j hj
      let σ := Equiv.swap j j₀
      have hblkσ : ∀ i, blk (σ i) = blk i := by
        intro i
        have hjb : blk j = b := (Finset.mem_filter.mp hj).2
        have hj₀b : blk j₀ = b := (Finset.mem_filter.mp hj₀B).2
        by_cases h1 : i = j
        · subst h1; simp [σ, hjb, hj₀b]
        · by_cases h2 : i = j₀
          · subst h2; simp [σ, hjb, hj₀b]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hwtσ : ∀ x, wtB (x ∘ σ) = wtB x := by
        intro x; dsimp only [wtB]
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi
          obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hblkσ i).trans (Finset.mem_filter.mp hiB).2⟩, hit⟩
        · intro i₁ _ i₂ _ h; exact σ.injective h
        · intro i hi
          obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
          refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hblkσ i).trans (Finset.mem_filter.mp hiB).2⟩, ?_⟩, by simp [σ]⟩
          simpa [σ] using hit
      let eSwap : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x => x ∘ σ
          invFun := fun x => x ∘ σ
          left_inv := fun x => by funext i; simp [σ]
          right_inv := fun x => by funext i; simp [σ] }
      have ha_eq : ∀ x, a j (x ∘ σ) = a j₀ x := fun x =>
        shell_a_perm_eq blk f hsym b r σ j j₀ (x ∘ σ) x hblkσ (Equiv.swap_apply_left j j₀) fun _ _ => rfl
      constructor
      · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
        exact Finset.sum_congr rfl fun x _ => by
          change a j (x ∘ σ) ^ 2 = a j₀ x ^ 2; rw [ha_eq x]
      · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
        exact Finset.sum_congr rfl fun x _ => by
          change a j (x ∘ σ) ^ 2 * (if isTail m (wtB (x ∘ σ)) then (1 : ℝ) else 0) =
            a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)
          rw [ha_eq x, hwtσ x]
    have hm_a0_sq : (m : ℝ) * avg (fun x => a j₀ x ^ 2) = E := by
      calc (m : ℝ) * avg (fun x => a j₀ x ^ 2)
          = ∑ _j ∈ B, avg (fun x => a j₀ x ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ B, avg (fun x => a j x ^ 2) :=
            Finset.sum_congr rfl fun j hj => (hsym_avg j hj).1.symm
        _ = E := hsum_a_sq
    have hmid_prob :
        avg (fun x => if isMid m (wtB x) ∧ ∃ j ∈ B, T < |a j x| then (1 : ℝ) else 0) ≤
          4 * avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) := by
      rw [havg_split, havg_split, ← avg_const_mul]
      refine avg_mono fun z => ?_
      have hrew : (fun y : Fin m → Bool =>
          if isMid m (wtB (eCube (y, z))) ∧ ∃ j ∈ B, T < |a j (eCube (y, z))| then (1 : ℝ) else 0) =
          fun y : Fin m → Bool =>
            if isMid m (wt y) ∧ ∃ p : Fin m, T < |a (eB p : Fin n) (eCube (y, z))| then (1 : ℝ) else 0 := by
        funext y; rw [hwtB_cube y z]
        have hex : (∃ j ∈ B, T < |a j (eCube (y, z))|) ↔
            ∃ p : Fin m, T < |a (eB p : Fin n) (eCube (y, z))| := by
          constructor
          · rintro ⟨j, hjB, hj⟩; exact ⟨eB.symm ⟨j, hjB⟩, by simpa using hj⟩
          · rintro ⟨p, hp⟩; exact ⟨(eB p : Fin n), (eB p).2, hp⟩
        simp [hex]
      rw [hrew]
      refine middle_union_prob_le_four_cube hm_pos (fun p y => a (eB p : Fin n) (eCube (y, z))) T ?_
      intro p q y y' hwt_eq
      obtain ⟨τ, hτpq, hτy⟩ := exists_perm_of_wt_except p q y y' hwt_eq
      let σ : Equiv.Perm (Fin n) :=
        (eSplit.symm.trans (Equiv.sumCongr τ (Equiv.refl (Fin m')))).trans eSplit
      have hblkσ : ∀ i, blk (σ i) = blk i := by
        intro i
        by_cases hi : i ∈ B
        · have h1 : σ i = (eB (τ (eB.symm ⟨i, hi⟩)) : Fin n) := by simp [σ, eSplit, hi]
          rw [h1]
          exact ((Finset.mem_filter.mp (eB _).2).2).trans ((Finset.mem_filter.mp hi).2).symm
        · have h1 : σ i = i := by simp [σ, eSplit, hi]
          rw [h1]
      have hσj : σ (eB p : Fin n) = (eB q : Fin n) := by
        have hp : (eB p : Fin n) ∈ B := (eB p).2
        simp [σ, eSplit, hp, hτpq]
      have hxx' : ∀ i, i ≠ (eB p : Fin n) → eCube (y', z) (σ i) = eCube (y, z) i := by
        intro i hi
        by_cases hiB : i ∈ B
        · let p' := eB.symm ⟨i, hiB⟩
          have hp'ne : p' ≠ p := fun h => hi (by
            have := congrArg (fun u => (eB u : Fin n)) h; simpa [p'] using this)
          have h1 : eSplit.symm (σ i) = Sum.inl (τ p') := by simp [σ, eSplit, hiB, p']
          have h2 : eSplit.symm i = Sum.inl p' := by simp [eSplit, hiB, p']
          change Sum.elim y' z (eSplit.symm (σ i)) = Sum.elim y z (eSplit.symm i)
          rw [h1, h2]; exact hτy p' hp'ne
        · have h1 : σ i = i := by simp [σ, eSplit, hiB]
          have h2 : eSplit.symm i = Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩⟩) := by
            simp [eSplit, hiB]
          change Sum.elim y' z (eSplit.symm (σ i)) = Sum.elim y z (eSplit.symm i)
          rw [h1, h2]; rfl
      exact shell_a_perm_eq blk f hsym b r σ (eB p : Fin n) (eB q : Fin n) (eCube (y, z)) (eCube (y', z))
        hblkσ hσj hxx'
    have hmid_bound :
        avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) ≤
          (2 * (1 / Real.sqrt 2) ^ r / T) * E := by
      let ev : (Fin n → Bool) → ℝ := fun x =>
        if isMid m (wtB x) ∧ ∃ j ∈ B, T < |a j x| then (1 : ℝ) else 0
      have hpt : ∀ x, |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0) = |g x| * ev x := by
        intro x
        by_cases hm_x : isMid m (wtB x)
        · by_cases hex : ∃ j ∈ B, T < |a j x|
          · simp [ev, hm_x, hex]
          · push Not at hex
            have hg0 : g x = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hphi0 : phiClip T (a j x) = 0 := by
                by_contra hne
                exact not_lt.mpr (hex j hj) (lt_abs_of_phiClip_ne_zero (le_of_lt hT) hne)
              rw [hphi0, mul_zero]
            simp [ev, hm_x, hg0]
        · simp [ev, hm_x]
      simp_rw [hpt]
      have hcs := avg_mul_le_sqrt (fun x => |g x|) ev
      have hev_sq : (fun x => ev x ^ 2) = ev := by
        funext x; dsimp only [ev]; split_ifs <;> norm_num
      have hg_abs_sq : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := by funext x; exact sq_abs (g x)
      rw [hg_abs_sq, hev_sq] at hcs
      have hmarkov : avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) ≤
          avg (fun x => a j₀ x ^ 2) / T ^ 2 := by
        have h1 : avg (fun x => (1 / T ^ 2) * a j₀ x ^ 2) = avg (fun x => a j₀ x ^ 2) / T ^ 2 := by
          rw [avg_const_mul, one_div_mul_eq_div]
        rw [← h1]
        refine avg_mono fun x => ?_
        split_ifs with hlt
        · rw [one_div_mul_eq_div, one_le_div (by positivity)]
          exact sq_le_sq.mpr (by rw [abs_of_pos hT]; exact le_of_lt hlt)
        · positivity
      have hev_le : avg ev ≤ 4 * E / ((m : ℝ) * T ^ 2) := by
        have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have ha0_eq : avg (fun x => a j₀ x ^ 2) = E / (m : ℝ) := by
          rw [eq_div_iff (ne_of_gt hm_r_pos)]; linarith [hm_a0_sq]
        calc avg ev
            ≤ 4 * avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) := hmid_prob
          _ ≤ 4 * (avg (fun x => a j₀ x ^ 2) / T ^ 2) :=
              mul_le_mul_of_nonneg_left hmarkov (by norm_num)
          _ = 4 * ((E / (m : ℝ)) / T ^ 2) := by rw [ha0_eq]
          _ = 4 * E / ((m : ℝ) * T ^ 2) := by ring
      have hprod_eq :
          (((m : ℝ) / (2 : ℝ) ^ r) * E) * (4 * E / ((m : ℝ) * T ^ 2)) =
          (2 * (1 / Real.sqrt 2) ^ r / T * E) ^ 2 := by
        have hm_r_ne : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
        have hsq2_pow : ((1 / Real.sqrt 2) ^ r) ^ 2 = 1 / (2 : ℝ) ^ r := by
          rw [← pow_mul, mul_comm r 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num),
            one_div_pow]
        calc (((m : ℝ) / (2 : ℝ) ^ r) * E) * (4 * E / ((m : ℝ) * T ^ 2))
            = 4 * E ^ 2 * (1 / (2 : ℝ) ^ r) / T ^ 2 := by field_simp [hm_r_ne, ne_of_gt hT]
          _ = 4 * E ^ 2 * ((1 / Real.sqrt 2) ^ r) ^ 2 / T ^ 2 := by rw [hsq2_pow]
          _ = (2 * (1 / Real.sqrt 2) ^ r / T * E) ^ 2 := by ring
      calc avg (fun x => |g x| * ev x)
          ≤ Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg ev) := hcs
        _ ≤ Real.sqrt (((m : ℝ) / (2 : ℝ) ^ r) * E) * Real.sqrt (4 * E / ((m : ℝ) * T ^ 2)) :=
            mul_le_mul (Real.sqrt_le_sqrt hg_l2) (Real.sqrt_le_sqrt hev_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((((m : ℝ) / (2 : ℝ) ^ r) * E) * (4 * E / ((m : ℝ) * T ^ 2))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((2 * (1 / Real.sqrt 2) ^ r / T * E) ^ 2) := by rw [hprod_eq]
        _ = (2 * (1 / Real.sqrt 2) ^ r / T) * E := Real.sqrt_sq (by positivity)
    have htail_bound :
        avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
          ((1 / 100 : ℝ) * (1 / Real.sqrt 2) ^ r / T) * E := by
      have hstep1 :
          avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
          ((m : ℝ) / (4 * T)) *
            avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
        have hpt : ∀ x,
            |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0) ≤
            ∑ j ∈ B, (1 / (4 * T)) * (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
          intro x
          have hind_nn : (0 : ℝ) ≤ if isTail m (wtB x) then 1 else 0 := by split_ifs <;> norm_num
          have hg_le : |g x| ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
            calc |g x|
                ≤ ∑ j ∈ B, |sgn (x j) * phiClip T (a j x)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j ∈ B, |phiClip T (a j x)| :=
                  Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_sgn, one_mul]
              _ ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
                  Finset.sum_le_sum fun j _ => abs_phiClip_le_sq_div hT (a j x)
          calc |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)
              ≤ (∑ j ∈ B, a j x ^ 2 / (4 * T)) * (if isTail m (wtB x) then (1 : ℝ) else 0) :=
                mul_le_mul_of_nonneg_right hg_le hind_nn
            _ = ∑ j ∈ B, (1 / (4 * T)) *
                  (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
        calc avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
            ≤ avg (fun x => ∑ j ∈ B, (1 / (4 * T)) *
                (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0))) := avg_mono hpt
          _ = (1 / (4 * T)) * ∑ j ∈ B,
                avg (fun x => a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
              rw [avg_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => avg_const_mul _ _
          _ = (1 / (4 * T)) * ∑ _j ∈ B,
                avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
              congr 1; exact Finset.sum_congr rfl fun j hj => (hsym_avg j hj).2
          _ = ((m : ℝ) / (4 * T)) *
                avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hstep2 := shell_tail_bonami_step blk f b r j₀
      have hdec := tail_decay_factor_le hr7 hm2r
      have h4T_nn : (0 : ℝ) ≤ 4 * T := by linarith
      have hm4T_nn : (0 : ℝ) ≤ (m : ℝ) / (4 * T) := div_nonneg (Nat.cast_nonneg _) h4T_nn
      calc avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
          ≤ ((m : ℝ) / (4 * T)) *
              (((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
                avg (fun x => a j₀ x ^ 2)) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 hm4T_nn)
        _ = ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) / (4 * T) *
              ((m : ℝ) * avg (fun x => a j₀ x ^ 2)) := by ring
        _ = ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) / (4 * T) * E := by
            rw [hm_a0_sq]
        _ ≤ ((1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r) / (4 * T) * E :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdec h4T_nn) hE_nn
        _ = ((1 / 100 : ℝ) * (1 / Real.sqrt 2) ^ r / T) * E := by ring
    have hg_l1 : avg (fun x => |g x|) ≤ (1 / 2 : ℝ) * E := by
      have hsplit_g : avg (fun x => |g x|) =
          avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) +
          avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
        rw [← avg_add]
        refine congrArg avg (funext fun x => ?_)
        by_cases hm_x : isMid m (wtB x)
        · have ht_x : ¬ isTail m (wtB x) := fun h => (not_isMid_iff_isTail m (wtB x)).mpr h hm_x
          simp [hm_x, ht_x]
        · have ht_x : isTail m (wtB x) := (not_isMid_iff_isTail m (wtB x)).mp hm_x
          simp [hm_x, ht_x]
      have hratio : (201 / 100 : ℝ) * (1 / Real.sqrt 2) ^ r / T = 201 / 450 := by
        dsimp only [T]
        have hp_ne : (1 / Real.sqrt 2) ^ r ≠ 0 := by positivity
        field_simp [hp_ne]
        ring
      calc avg (fun x => |g x|)
          ≤ (2 * (1 / Real.sqrt 2) ^ r / T) * E +
            ((1 / 100 : ℝ) * (1 / Real.sqrt 2) ^ r / T) * E := by
              rw [hsplit_g]; exact add_le_add hmid_bound htail_bound
        _ = ((201 / 100 : ℝ) * (1 / Real.sqrt 2) ^ r / T) * E := by ring
        _ = (201 / 450 : ℝ) * E := by rw [hratio]
        _ ≤ (1 / 2 : ℝ) * E := by nlinarith
    have hip_le : avg (fun x => sgn (f x) * g x) ≤ avg (fun x => |g x|) := by
      refine avg_mono fun x => ?_
      calc sgn (f x) * g x ≤ |sgn (f x) * g x| := le_abs_self _
        _ = |sgn (f x)| * |g x| := abs_mul _ _
        _ = |g x| := by rw [abs_sgn, one_mul]
    have hE_le : E ≤ (1 / 2 : ℝ) * E + T * IB := by linarith
    have h2T : 2 * T = 9 * (1 / Real.sqrt 2) ^ r := by dsimp only [T]; ring
    rw [← h2T]
    linarith
  · have hempty : shellSets = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have hs := (Finset.mem_filter.mp hS).2
      have h1 : 2 ^ r * 1 ≤ 2 ^ r * degB blk b S := Nat.mul_le_mul_left _ hs.1
      have h2 : 2 ^ r ≤ m := le_trans (by simpa using h1) hs.2.1
      exact hm2r h2
    have hE0 : E = 0 := by dsimp only [E]; rw [hempty]; simp
    rw [hE0]; positivity

private lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, q ^ j ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hexact : ∀ m : ℕ, ∑ j ∈ Finset.range m, q ^ j = (1 - q ^ m) / (1 - q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [ne_of_gt h1q]
      ring
  rw [hexact K]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 K]) (le_of_lt h1q)

private lemma block_powerLaw_le {n k : ℕ} (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x)
    (b : Fin k) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ degB blk b S),
      (degB blk b S : ℝ) * fourier f S ^ 2 *
        (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
    ≤ 40 * ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 := by
  set B := blockSet blk b
  set m := B.card
  set IB : ℝ := ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2
  have hIB_nn : 0 ≤ IB := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let sh : ℕ → Finset (Finset (Fin n)) := fun r =>
    Finset.univ.filter (fun S : Finset (Fin n) => inShellPow m r (degB blk b S))
  have hm_le : m ≤ n := by
    calc m ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) sh := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hs1 := (Finset.mem_filter.mp h1).2
    have hs2 := (Finset.mem_filter.mp h2).2
    have hdm : degB blk b S ≤ m :=
      Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    obtain ⟨_, _, _, huniq⟩ := exists_unique_shellPow hm_le hs1.1 hdm
    exact hne ((huniq r₁ hr₁ hs1).trans (huniq r₂ hr₂ hs2).symm)
  have hbiUnion_eq : (Finset.range (n + 1)).biUnion sh =
      Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ degB blk b S) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, sh]
    constructor
    · rintro ⟨_, _, hs⟩; exact hs.1
    · intro hd1
      have hdm : degB blk b S ≤ m :=
        Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨r, hr, hs, _⟩ := exists_unique_shellPow hm_le hd1 hdm
      exact ⟨r, hr, hs⟩
  rw [← hbiUnion_eq, Finset.sum_biUnion hdisj]
  have h2e_lt : (2 * Real.exp 1) ^ (1 / 4 : ℝ) ≤ 16 / 10 := by
    have h4 : (2 * Real.exp 1) ≤ (16 / 10 : ℝ) ^ 4 := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      norm_num at *; linarith
    calc (2 * Real.exp 1) ^ (1 / 4 : ℝ)
        ≤ ((16 / 10 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = 16 / 10 := by rw [← Real.rpow_natCast (16 / 10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2_q4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
  set q : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
  have hq_nn : 0 ≤ q := by positivity
  have hq4 : q ^ 4 = 1 / 2 := by
    dsimp only [q]
    rw [div_pow, h2_q4]
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 4 := by norm_num
    rw [hs4]; norm_num
  have hq_lt : q ≤ 85 / 100 := by
    by_contra hgt
    push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
    rw [hq4] at hpow
    norm_num at hpow
  have hhead_le :
      ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 7),
        ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 *
          (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) ≤
      5 * IB := by
    have h2_6 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 6 ≤ 3 := by
      have hsq : (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 6) ^ 2 = 8 := by
        calc (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 6) ^ 2
            = (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ^ 3 := by ring
          _ = 2 ^ 3 := by rw [h2_q4]
          _ = 8 := by norm_num
      nlinarith [pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 4 : ℝ)) 6]
    have hfac : ∀ r, r < 7 →
        (2 * Real.exp 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r ≤ 5 := by
      intro r hr
      have h1ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 6 :=
        pow_le_pow_right₀ h1ge (by omega)
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1) (1 / 4 : ℝ)]
    have hstep1 :
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 7),
          ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 *
            (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) ≤
        5 * ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 7),
          ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have hch := choose_rpow_le_shellPow (Finset.mem_filter.mp hS).2
      have h5 := le_trans hch (hfac r (Finset.mem_filter.mp hr).2)
      have hd_nn : 0 ≤ (degB blk b S : ℝ) * fourier f S ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      calc (degB blk b S : ℝ) * fourier f S ^ 2 *
            (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
          ≤ (degB blk b S : ℝ) * fourier f S ^ 2 * 5 := mul_le_mul_of_nonneg_left h5 hd_nn
        _ = 5 * ((degB blk b S : ℝ) * fourier f S ^ 2) := by ring
    have hsub_disj : Set.PairwiseDisjoint
        (↑((Finset.range (n + 1)).filter (fun r => r < 7)) : Set ℕ) sh :=
      hdisj.subset (by intro r hr; exact (Finset.mem_filter.mp hr).1)
    have hsum_le_IB :
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 7),
          ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 ≤ IB := by
      rw [← Finset.sum_biUnion hsub_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    linarith
  have htail_le :
      ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < 7),
        ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 *
          (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) ≤
      35 * IB := by
    have hterm_le : ∀ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < 7),
        ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 *
          (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) ≤
        (9 * (16 / 10 : ℝ) * q ^ r) * IB := by
      intro r hr
      have hr7 : 7 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
      have hdec := block_shell_influence_decay blk f hsym b r hr7
      have h1 :
          ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 *
            (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) ≤
          ((16 / 10 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r) *
            ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S hS => ?_
        have hch := choose_rpow_le_shellPow (Finset.mem_filter.mp hS).2
        have hch' : (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) ≤
            (16 / 10 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r :=
          le_trans hch (mul_le_mul_of_nonneg_right h2e_lt (by positivity))
        have hd_nn : 0 ≤ (degB blk b S : ℝ) * fourier f S ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        calc (degB blk b S : ℝ) * fourier f S ^ 2 *
              (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
            ≤ (degB blk b S : ℝ) * fourier f S ^ 2 * ((16 / 10 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r) :=
              mul_le_mul_of_nonneg_left hch' hd_nn
          _ = ((16 / 10 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r) *
              ((degB blk b S : ℝ) * fourier f S ^ 2) := by ring
      have hq_pow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r * (1 / Real.sqrt 2) ^ r = q ^ r := by
        rw [← mul_pow]; dsimp only [q]; rw [mul_one_div]
      calc _ ≤ ((16 / 10 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r) *
              (9 * (1 / Real.sqrt 2) ^ r * IB) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hdec (by positivity))
        _ = (9 * (16 / 10 : ℝ) * (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ r * (1 / Real.sqrt 2) ^ r)) * IB := by
            ring
        _ = (9 * (16 / 10 : ℝ) * q ^ r) * IB := by rw [hq_pow]
    have hsum1 := Finset.sum_le_sum hterm_le
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum1
    have hq_sum : ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < 7), q ^ r ≤
        q ^ 7 / (1 - q) := by
      have hsub : (Finset.range (n + 1)).filter (fun r => ¬ r < 7) ⊆
          (Finset.range (n + 1)).image (7 + ·) := by
        intro r hr
        obtain ⟨hrn, hr7⟩ := Finset.mem_filter.mp hr
        rw [Finset.mem_range] at hrn
        exact Finset.mem_image.mpr ⟨r - 7, Finset.mem_range.mpr (by omega), by omega⟩
      calc ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < 7), q ^ r
          ≤ ∑ r ∈ (Finset.range (n + 1)).image (7 + ·), q ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq_nn _)
        _ = ∑ j ∈ Finset.range (n + 1), q ^ (7 + j) :=
            Finset.sum_image (fun _ _ _ _ h => by omega)
        _ = q ^ 7 * ∑ j ∈ Finset.range (n + 1), q ^ j := by
            simp_rw [pow_add, ← Finset.mul_sum]
        _ ≤ q ^ 7 * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv hq_nn (by linarith) (n + 1)) (pow_nonneg hq_nn 7)
        _ = q ^ 7 / (1 - q) := by ring
    have hq7_le : q ^ 7 ≤ (1 / 2 : ℝ) * (85 / 100 : ℝ) ^ 3 := by
      have hpow : q ^ 7 = q ^ 4 * q ^ 3 := by ring
      rw [hpow, hq4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_lt 3) (by norm_num)
    have hfrac_le : q ^ 7 / (1 - q) ≤ ((1 / 2 : ℝ) * (85 / 100 : ℝ) ^ 3) / (15 / 100 : ℝ) := by
      calc q ^ 7 / (1 - q)
          ≤ ((1 / 2 : ℝ) * (85 / 100 : ℝ) ^ 3) / (1 - q) :=
            div_le_div_of_nonneg_right hq7_le (by linarith)
        _ ≤ ((1 / 2 : ℝ) * (85 / 100 : ℝ) ^ 3) / (15 / 100 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hconst : 9 * (16 / 10 : ℝ) *
        (((1 / 2 : ℝ) * (85 / 100 : ℝ) ^ 3) / (15 / 100 : ℝ)) ≤ 35 := by norm_num
    have hcoeff_le : 9 * (16 / 10 : ℝ) *
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < 7), q ^ r ≤ 35 := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hq_sum hfrac_le) (by norm_num : (0 : ℝ) ≤ 9 * (16 / 10))
      linarith
    exact le_trans hsum1 (mul_le_mul_of_nonneg_right hcoeff_le hIB_nn)
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun r => r < 7)
    (fun r => ∑ S ∈ sh r, (degB blk b S : ℝ) * fourier f S ^ 2 *
      (Nat.choose m (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))))).symm
  rw [hpart]
  linarith

private lemma weighted_am_gm_pos {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 < z i) :
    ∏ i ∈ s, (z i) ^ (w i) ≤ ∑ i ∈ s, w i * z i := by
  set A := ∑ i ∈ s, w i * z i
  have hA_pos : 0 < A := by
    have hex : ∃ i ∈ s, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ s, w i = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw i hi)
      linarith
    obtain ⟨i₀, hi₀, hw₀⟩ := hex
    have hterm : 0 < w i₀ * z i₀ := mul_pos hw₀ (hz i₀ hi₀)
    have hle := Finset.single_le_sum (f := fun i => w i * z i)
      (fun i hi => mul_nonneg (hw i hi) (le_of_lt (hz i hi))) hi₀
    linarith
  have hlog_sum : ∑ i ∈ s, w i * Real.log (z i) ≤ Real.log A := by
    have hpt : ∀ i ∈ s, w i * Real.log (z i) - w i * Real.log A ≤ w i * (z i / A) - w i := by
      intro i hi
      have hgibbs := Real.log_le_sub_one_of_pos (div_pos (hz i hi) hA_pos)
      rw [Real.log_div (ne_of_gt (hz i hi)) (ne_of_gt hA_pos)] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs (hw i hi)
      linarith
    have hle := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at hle
    have hdiv : ∑ i ∈ s, w i * (z i / A) = 1 := by
      have hrew : ∀ i ∈ s, w i * (z i / A) = (w i * z i) / A := fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
      exact div_self (ne_of_gt hA_pos)
    rw [hdiv] at hle
    linarith
  have hprod_eq : ∏ i ∈ s, (z i) ^ (w i) = Real.exp (∑ i ∈ s, w i * Real.log (z i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Real.rpow_def_of_pos (hz i hi), mul_comm]
  rw [hprod_eq, ← Real.exp_log hA_pos]
  exact Real.exp_le_exp.mpr hlog_sum

private lemma r14_h1_part2_tight :
    ∀ (n k : ℕ) (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool),
      (∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) →
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        (S.card : ℝ) * fourier f S ^ 2 *
          (∏ b : Fin k,
            (Nat.choose (Finset.univ.filter (fun i : Fin n => blk i = b)).card
              (S.filter (fun i => blk i = b)).card : ℝ)) ^ (1 / (4 * (S.card : ℝ)))
      ≤ 40 * totalInfluence f := by
  intro n k blk f hsym
  have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
      (S.card : ℝ) * fourier f S ^ 2 *
        (∏ b : Fin k, (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) ^
          (1 / (4 * (S.card : ℝ))) ≤
      ∑ b : Fin k,
        if 1 ≤ degB blk b S then
          (degB blk b S : ℝ) * fourier f S ^ 2 *
            (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
        else 0 := by
    intro S hS
    have hSne : S ≠ ∅ := (Finset.mem_filter.mp hS).2
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    have hsum_deg : ∑ b : Fin k, degB blk b S = S.card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin k)))
        (f := blk) (fun _ _ => Finset.mem_univ _)
      exact h1.symm
    let w : Fin k → ℝ := fun b => (degB blk b S : ℝ) / (S.card : ℝ)
    let z : Fin k → ℝ := fun b =>
      if 1 ≤ degB blk b S then
        (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
      else 1
    have hw_nn : ∀ b ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w b := fun _ _ => by dsimp only [w]; positivity
    have hw_sum : ∑ b : Fin k, w b = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div]
      have hc : ∑ b : Fin k, (degB blk b S : ℝ) = (S.card : ℝ) := by exact_mod_cast hsum_deg
      rw [hc, div_self (ne_of_gt hcard_pos)]
    have hch_pos : ∀ b : Fin k, (0 : ℝ) < (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) := by
      intro b
      have hle : degB blk b S ≤ (blockSet blk b).card :=
        Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact_mod_cast Nat.choose_pos hle
    have hz_pos : ∀ b ∈ (Finset.univ : Finset (Fin k)), 0 < z b := by
      intro b _
      dsimp only [z]
      split_ifs
      · exact Real.rpow_pos_of_pos (hch_pos b) _
      · norm_num
    have ham := weighted_am_gm_pos Finset.univ w z hw_nn hw_sum hz_pos
    have hprod_eq : (∏ b : Fin k, (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) ^
        (1 / (4 * (S.card : ℝ))) = ∏ b : Fin k, (z b) ^ (w b) := by
      rw [← Real.finsetProd_rpow Finset.univ _ (fun b _ => le_of_lt (hch_pos b))]
      refine Finset.prod_congr rfl fun b _ => ?_
      dsimp only [w, z]
      by_cases hd : 1 ≤ degB blk b S
      · rw [if_pos hd, ← Real.rpow_mul (le_of_lt (hch_pos b))]
        congr 1
        have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by exact_mod_cast hd
        field_simp [ne_of_gt hd_pos, ne_of_gt hcard_pos]
      · have hd0 : degB blk b S = 0 := by omega
        rw [if_neg hd, hd0]
        simp
    have hrhs_eq : (S.card : ℝ) * fourier f S ^ 2 * ∑ b : Fin k, w b * z b =
        ∑ b : Fin k,
          if 1 ≤ degB blk b S then
            (degB blk b S : ℝ) * fourier f S ^ 2 *
              (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [w, z]
      by_cases hd : 1 ≤ degB blk b S
      · rw [if_pos hd, if_pos hd]
        field_simp [ne_of_gt hcard_pos]
      · have hd0 : degB blk b S = 0 := by omega
        rw [if_neg hd, if_neg hd, hd0]; simp
    rw [hprod_eq, ← hrhs_eq]
    exact mul_le_mul_of_nonneg_left ham (mul_nonneg (le_of_lt hcard_pos) (sq_nonneg _))
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_comm] at hsum_le
  have hswap :
      (∑ b : Fin k, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        if 1 ≤ degB blk b S then
          (degB blk b S : ℝ) * fourier f S ^ 2 *
            (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ)))
        else 0) =
      ∑ b : Fin k, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ degB blk b S),
        (degB blk b S : ℝ) * fourier f S ^ 2 *
          (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^ (1 / (4 * (degB blk b S : ℝ))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hd1
      refine ⟨?_, hd1⟩
      intro h0; subst h0; simp [degB] at hd1
  have hIB_sum : ∑ b : Fin k, ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 =
      totalInfluence f := by
    rw [Finset.sum_comm]
    unfold totalInfluence
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin k)))
      (f := blk) (fun _ _ => Finset.mem_univ _)
    exact_mod_cast h1.symm
  calc _ ≤ ∑ b : Fin k, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ degB blk b S),
            (degB blk b S : ℝ) * fourier f S ^ 2 *
              (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ^
                (1 / (4 * (degB blk b S : ℝ))) := by rwa [hswap] at hsum_le
    _ ≤ ∑ b : Fin k, 40 * ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 :=
        Finset.sum_le_sum fun b _ => block_powerLaw_le blk f hsym b
    _ = 40 * totalInfluence f := by rw [← Finset.mul_sum, hIB_sum]

private lemma r14_h1_part2 :
    ∀ (n k : ℕ) (blk : Fin n → Fin k) (f : (Fin n → Bool) → Bool),
      (∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) →
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        (S.card : ℝ) * fourier f S ^ 2 *
          (∏ b : Fin k,
            (Nat.choose (Finset.univ.filter (fun i : Fin n => blk i = b)).card
              (S.filter (fun i => blk i = b)).card : ℝ)) ^ (1 / (4 * (S.card : ℝ)))
      ≤ 120 * totalInfluence f := by
  intro n k blk f hsym
  have h40 := r14_h1_part2_tight n k blk f hsym
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-! ### Part 5: Unconditional Symmetric Power-Law FEI (Conjunct 3) -/

private lemma exists_perm_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hcard : S₁.card = S₂.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, σ i ∈ S₂ ↔ i ∈ S₁ := by
  let idx₁ : Fin n → Bool := fun i => decide (i ∈ S₁)
  let idx₂ : Fin n → Bool := fun i => decide (i ∈ S₂)
  have hc : ∀ b : Bool,
      Fintype.card {i : Fin n // idx₁ i = b} = Fintype.card {i : Fin n // idx₂ i = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases b with
    | true =>
      have h1 : Finset.univ.filter (fun i : Fin n => idx₁ i = true) = S₁ := by ext i; simp [idx₁]
      have h2 : Finset.univ.filter (fun i : Fin n => idx₂ i = true) = S₂ := by ext i; simp [idx₂]
      rw [h1, h2, hcard]
    | false =>
      have h1 : (Finset.univ.filter (fun i : Fin n => idx₁ i = false)).card + S₁.card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : Finset.univ.filter (fun i : Fin n => idx₁ i = false) ∪ S₁ = Finset.univ := by
            ext i; by_cases hi : i ∈ S₁ <;> simp [idx₁, hi]
          rw [hun, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro i h1 h2; simp [idx₁] at h1; exact h1 h2
      have h2 : (Finset.univ.filter (fun i : Fin n => idx₂ i = false)).card + S₂.card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : Finset.univ.filter (fun i : Fin n => idx₂ i = false) ∪ S₂ = Finset.univ := by
            ext i; by_cases hi : i ∈ S₂ <;> simp [idx₂, hi]
          rw [hun, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro i h1 h2; simp [idx₂] at h1; exact h1 h2
      omega
  let e := Equiv.sigmaCongrRight fun b : Bool => Fintype.equivOfCardEq (hc b)
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.sigmaFiberEquiv idx₁).symm.trans e).trans (Equiv.sigmaFiberEquiv idx₂)
  have hidx : ∀ i : Fin n, idx₂ (σ i) = idx₁ i := by
    intro i
    have hmem : idx₂ (σ i) = (e ((Equiv.sigmaFiberEquiv idx₁).symm i)).1 :=
      (e ((Equiv.sigmaFiberEquiv idx₁).symm i)).2.2
    have hfst : (e ((Equiv.sigmaFiberEquiv idx₁).symm i)).1 = idx₁ i := by
      simp [e, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  refine ⟨σ, fun i => ?_⟩
  simpa [idx₁, idx₂] using hidx i

private lemma sum_k_half_pow_le_two (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hexact : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (1 / 2 : ℝ) ^ k =
        2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      ring
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (1 / 2 : ℝ) ^ k
      ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := hexact n
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n by positivity]

private lemma choose_le_pow (n k : ℕ) : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k := by
  have h1 : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hch_nn : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma r14_h1_part3 :
    ∃ C_sym : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      (∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x) →
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
      ≤ C_sym * totalInfluence f := by
  refine ⟨1282, fun n f hsym => ?_⟩
  set I := totalInfluence f
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hI_eq : I = 0 := hI0.symm
    have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
      intro S hS
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun T _ => mul_nonneg (Nat.cast_nonneg (T.card)) (sq_nonneg (fourier f T)))).mp hI_eq
      have hT := hall S (Finset.mem_univ S)
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hT).resolve_left (ne_of_gt hcard_pos))
    have hM0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSne := (Finset.mem_filter.mp hS).2
      have hcard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hexp_pos : (0 : ℝ) < (2 : ℝ) - 1 / (2 * (S.card : ℝ)) := by
        have h1 : 1 / (2 * (S.card : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      rw [hzero S hSne, abs_zero, Real.zero_rpow (ne_of_gt hexp_pos), mul_zero]
    rw [hM0]; linarith
  · have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hI0 : totalInfluence f = 0 := by
        unfold totalInfluence
        refine Finset.sum_eq_zero fun S _ => ?_
        have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst hS; simp
      linarith
    have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    let lvl : ℕ → Finset (Finset (Fin n)) := fun k =>
      Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)
    let W : ℕ → ℝ := fun k => ∑ S ∈ lvl k, fourier f S ^ 2
    let T : ℕ → ℝ := fun k => ∑ S ∈ lvl k,
      (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ)))
    have hM_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
        (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))) =
        ∑ k ∈ Finset.Icc 1 n, T k := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n) (g := Finset.card)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        dsimp only [T, lvl]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        constructor
        · exact fun h => h.2
        · intro hck
          refine ⟨fun h0 => ?_, hck⟩
          subst h0; simp at hck; omega
      · intro S hS
        have hSne := (Finset.mem_filter.mp hS).2
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
        have h2 : S.card ≤ n := by
          calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hlvl_card : ∀ k ∈ Finset.Icc 1 n, (lvl k).card = Nat.choose n k := by
      intro k _
      have heq : lvl k = (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext S; simp [lvl, Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hT_eq : ∀ k ∈ Finset.Icc 1 n,
        T k = (k : ℝ) * W k ^ ((1 : ℝ) - 1 / (4 * (k : ℝ))) *
          (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) := by
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
      have hne : (lvl k).Nonempty := Finset.card_pos.mp (by rw [hlvl_card k hk]; exact Nat.choose_pos hkn)
      obtain ⟨S₀, hS₀⟩ := hne
      have hconst : ∀ S ∈ lvl k, fourier f S = fourier f S₀ := by
        intro S hS
        have hc : S₀.card = S.card :=
          (Finset.mem_filter.mp hS₀).2.trans (Finset.mem_filter.mp hS).2.symm
        obtain ⟨σ, hσ⟩ := exists_perm_of_card_eq hc
        exact fourier_eq_of_perm_gen (hsym σ.symm) hσ
      set t := |fourier f S₀|
      have hW_eq : W k = (Nat.choose n k : ℝ) * t ^ 2 := by
        dsimp only [W]
        have h1 : ∑ S ∈ lvl k, fourier f S ^ 2 = ∑ _S ∈ lvl k, t ^ 2 :=
          Finset.sum_congr rfl fun S hS => by rw [hconst S hS, sq_abs]
        rw [h1, Finset.sum_const, hlvl_card k hk, nsmul_eq_mul]
      have hT_val : T k = (Nat.choose n k : ℝ) * ((k : ℝ) * t ^ ((2 : ℝ) - 1 / (2 * (k : ℝ)))) := by
        dsimp only [T]
        have h1 : ∑ S ∈ lvl k, (S.card : ℝ) * |fourier f S| ^ ((2 : ℝ) - 1 / (2 * (S.card : ℝ))) =
            ∑ _S ∈ lvl k, (k : ℝ) * t ^ ((2 : ℝ) - 1 / (2 * (k : ℝ))) :=
          Finset.sum_congr rfl fun S hS => by
            rw [(Finset.mem_filter.mp hS).2, hconst S hS]
        rw [h1, Finset.sum_const, hlvl_card k hk, nsmul_eq_mul]
      rw [hT_val, hW_eq]
      by_cases ht0 : t = 0
      · have hexp1 : (2 : ℝ) - 1 / (2 * (k : ℝ)) ≠ 0 := by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hexp2 : (1 : ℝ) - 1 / (4 * (k : ℝ)) ≠ 0 := by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        rw [ht0, zero_pow (by norm_num), mul_zero, Real.zero_rpow hexp1, Real.zero_rpow hexp2]
        ring
      · have ht_pos : 0 < t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht0)
        set e : ℝ := (1 : ℝ) - 1 / (4 * (k : ℝ))
        rw [Real.mul_rpow (le_of_lt hch_pos) (sq_nonneg t)]
        have ht_rpow : (t ^ 2) ^ e = t ^ ((2 : ℝ) - 1 / (2 * (k : ℝ))) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (le_of_lt ht_pos)]
          congr 1; dsimp only [e]; push_cast; field_simp [ne_of_gt hk_pos]; ring
        have hch_rpow : (Nat.choose n k : ℝ) ^ e * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) =
            (Nat.choose n k : ℝ) := by
          rw [← Real.rpow_add hch_pos]
          dsimp only [e]
          have : (1 : ℝ) - 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) = 1 := by ring
          rw [this, Real.rpow_one]
        rw [ht_rpow]
        calc (Nat.choose n k : ℝ) * ((k : ℝ) * t ^ ((2 : ℝ) - 1 / (2 * (k : ℝ))))
            = ((Nat.choose n k : ℝ) ^ e * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))) *
                ((k : ℝ) * t ^ ((2 : ℝ) - 1 / (2 * (k : ℝ)))) := by rw [hch_rpow]
          _ = (k : ℝ) * ((Nat.choose n k : ℝ) ^ e * t ^ ((2 : ℝ) - 1 / (2 * (k : ℝ)))) *
                (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) := by ring
    -- Good k: (1 / 2) ^ (20 * k) ≤ W k
    have hgood_sum :
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (1 / 2 : ℝ) ^ (20 * k) ≤ W k), T k ≤
        1280 * I := by
      have hterm : ∀ k ∈ (Finset.Icc 1 n).filter (fun k => (1 / 2 : ℝ) ^ (20 * k) ≤ W k),
          T k ≤ 32 * ((k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))) := by
        intro k hk
        obtain ⟨hkI, hWge⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkI
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hW_pos : 0 < W k := lt_of_lt_of_le (by positivity) hWge
        rw [hT_eq k hkI]
        have hW_split : W k ^ ((1 : ℝ) - 1 / (4 * (k : ℝ))) =
            W k * W k ^ (-(1 / (4 * (k : ℝ)))) := by
          rw [sub_eq_add_neg, Real.rpow_add hW_pos, Real.rpow_one]
        have hW_inv : W k ^ (-(1 / (4 * (k : ℝ)))) ≤ 32 := by
          have h1 : W k ^ (-(1 / (4 * (k : ℝ)))) ≤
              ((1 / 2 : ℝ) ^ (20 * k)) ^ (-(1 / (4 * (k : ℝ)))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hWge (by linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < 4 * (k : ℝ))])
          have h2 : ((1 / 2 : ℝ) ^ (20 * k)) ^ (-(1 / (4 * (k : ℝ)))) = 32 := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) (20 * k), ← Real.rpow_mul (by norm_num)]
            have hexp : ((20 * k : ℕ) : ℝ) * (-(1 / (4 * (k : ℝ)))) = -5 := by
              push_cast; field_simp [ne_of_gt hk_pos]; ring
            rw [hexp, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            norm_num
          linarith
        rw [hW_split]
        have hch_nn : 0 ≤ (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc (k : ℝ) * (W k * W k ^ (-(1 / (4 * (k : ℝ))))) *
              (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))
            ≤ (k : ℝ) * (W k * 32) * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) := by
              gcongr
          _ = 32 * ((k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))) := by ring
      have hwithin :
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) ≤
          40 * I := by
        have hblk := r14_h1_part2_tight n 1 (fun _ => 0) f (fun σ _ x => hsym σ x)
        have hlhs_eq :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
              (S.card : ℝ) * fourier f S ^ 2 *
                (∏ b : Fin 1,
                  (Nat.choose (Finset.univ.filter (fun i : Fin n => (0 : Fin 1) = b)).card
                    (S.filter (fun i => (0 : Fin 1) = b)).card : ℝ)) ^ (1 / (4 * (S.card : ℝ))) =
            ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n) (g := Finset.card)]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hfilt : (Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅)).filter
                (fun S => S.card = k) = lvl k := by
              ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lvl]
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              constructor
              · exact fun h => h.2
              · intro hck; refine ⟨fun h0 => ?_, hck⟩; subst h0; simp at hck; omega
            rw [hfilt]
            dsimp only [W]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hck : S.card = k := (Finset.mem_filter.mp hS).2
            rw [hck, Fin.prod_univ_one]
            simp [Finset.filter_true_of_mem, hck]
          · intro S hS
            have hSne := (Finset.mem_filter.mp hS).2
            have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
            have h2 : S.card ≤ n := by
              calc S.card ≤ (Finset.univ : Finset (Fin n)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = n := by simp
            exact Finset.mem_Icc.mpr ⟨h1, h2⟩
        rw [← hlhs_eq]
        exact hblk
      calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (1 / 2 : ℝ) ^ (20 * k) ≤ W k), T k
          ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (1 / 2 : ℝ) ^ (20 * k) ≤ W k),
              32 * ((k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.Icc 1 n,
              32 * ((k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => mul_nonneg (by norm_num) (mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        _ = 32 * ∑ k ∈ Finset.Icc 1 n,
              (k : ℝ) * W k * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) := by rw [← Finset.mul_sum]
        _ ≤ 32 * (40 * I) := mul_le_mul_of_nonneg_left hwithin (by norm_num)
        _ = 1280 * I := by ring
    -- Tiny k: W k < (1 / 2) ^ (20 * k)
    have htiny_term : ∀ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (1 / 2 : ℝ) ^ (20 * k) ≤ W k),
        T k ≤ I * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      intro k hk
      obtain ⟨hkI, hWlt'⟩ := Finset.mem_filter.mp hk
      have hWlt : W k < (1 / 2 : ℝ) ^ (20 * k) := not_le.mp hWlt'
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkI
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hW_nn : 0 ≤ W k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hT_nn : 0 ≤ T k := Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
      by_cases hW0 : W k = 0
      · rw [hT_eq k hkI, hW0]
        have hexp : (1 : ℝ) - 1 / (4 * (k : ℝ)) ≠ 0 := by
          have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        rw [Real.zero_rpow hexp, mul_zero, zero_mul]
        positivity
      · have hW_pos : 0 < W k := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        set θ : ℝ := (1 : ℝ) - 1 / (4 * (k : ℝ))
        have hθ_ge : (3 / 4 : ℝ) ≤ θ := by
          dsimp only [θ]
          have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hθ_le : θ ≤ 1 := by dsimp only [θ]; linarith [div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < 4 * (k : ℝ))]
        have hch_rpow : (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ))) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          calc (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))
              ≤ ((n : ℝ) ^ k) ^ (1 / (4 * (k : ℝ))) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (choose_le_pow n k) (by positivity)
            _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul (le_of_lt hn_r_pos)]
                congr 1; field_simp [ne_of_gt hk_pos]
        have hW_lt1 : W k ≤ 1 := le_trans (le_of_lt hWlt)
          (pow_le_one₀ (by norm_num) (by norm_num))
        have hB1 : T k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [hT_eq k hkI]
          have hW_rpow : W k ^ θ ≤ (1 / 2 : ℝ) ^ (15 * k) := by
            calc W k ^ θ
                ≤ W k ^ (3 / 4 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hW_pos hW_lt1 hθ_ge
              _ ≤ ((1 / 2 : ℝ) ^ (20 * k)) ^ (3 / 4 : ℝ) :=
                  Real.rpow_le_rpow (le_of_lt hW_pos) (le_of_lt hWlt) (by norm_num)
              _ = (1 / 2 : ℝ) ^ (15 * k) := by
                  rw [← Real.rpow_natCast (1 / 2 : ℝ) (20 * k), ← Real.rpow_mul (by norm_num),
                    ← Real.rpow_natCast (1 / 2 : ℝ) (15 * k)]
                  congr 1; push_cast; ring
          have h1 : (k : ℝ) * W k ^ θ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) :=
            mul_le_mul_of_nonneg_left hW_rpow (le_of_lt hk_pos)
          exact mul_le_mul h1 hch_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        by_cases hIge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ I
        · have hpow : (1 / 2 : ℝ) ^ (15 * k) ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          calc T k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * (n : ℝ) ^ (1 / 4 : ℝ) := hB1
            _ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ k * I :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow (le_of_lt hk_pos)) hIge (by positivity) (by positivity)
            _ = I * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
        · push Not at hIge
          set u : ℝ := I / (n : ℝ) ^ (1 / 4 : ℝ)
          have hu_pos : 0 < u := div_pos hI_pos (Real.rpow_pos_of_pos hn_r_pos _)
          have hu_lt1 : u < 1 := (div_lt_one (Real.rpow_pos_of_pos hn_r_pos _)).mpr hIge
          -- Dual Bonami (6/5, 2) on coordinate 0
          let j₀ : Fin n := ⟨0, hn_pos⟩
          have hinf_sym : ∀ j : Fin n,
              (∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0) =
              (∑ S : Finset (Fin n), if j₀ ∈ S then fourier f S ^ 2 else 0) := by
            intro j
            let σ := Equiv.swap j j₀
            refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro S₁ _ S₂ _ heq
              ext i; have hi := Finset.ext_iff.mp heq (σ i)
              simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi
              constructor
              · intro h; rcases hi.mp ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
              · intro h; rcases hi.mpr ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
            · intro S' _
              refine ⟨S'.map σ.symm.toEmbedding, Finset.mem_univ _, by ext i; simp⟩
            · intro S _
              have hf_eq : fourier f (S.map σ.toEmbedding) = fourier f S :=
                fourier_eq_of_perm_gen (hsym σ.symm) fun i => by simp
              have hmem : j₀ ∈ S.map σ.toEmbedding ↔ j ∈ S := by
                simp only [Finset.mem_map, Equiv.coe_toEmbedding]
                constructor
                · rintro ⟨i, hiS, hi0⟩
                  have : i = j := by
                    have h := congrArg σ hi0
                    simpa [σ] using h
                  rwa [← this]
                · intro hjS; exact ⟨j, hjS, Equiv.swap_apply_left j j₀⟩
              by_cases hjS : j ∈ S
              · rw [if_pos hjS, if_pos (hmem.mpr hjS), hf_eq]
              · rw [if_neg hjS, if_neg (fun h => hjS (hmem.mp h))]
          have hIj0 : (∑ S : Finset (Fin n), if j₀ ∈ S then fourier f S ^ 2 else 0) = I / (n : ℝ) := by
            have hsum_inf : ∑ j : Fin n, ∑ S : Finset (Fin n), (if j ∈ S then fourier f S ^ 2 else 0) = I := by
              rw [Finset.sum_comm]
              unfold I totalInfluence
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            have hconst_sum :
                ∑ j : Fin n, ∑ S : Finset (Fin n), (if j ∈ S then fourier f S ^ 2 else 0) =
                (n : ℝ) * ∑ S : Finset (Fin n), (if j₀ ∈ S then fourier f S ^ 2 else 0) := by
              calc _ = ∑ _j : Fin n, ∑ S : Finset (Fin n), (if j₀ ∈ S then fourier f S ^ 2 else 0) :=
                    Finset.sum_congr rfl fun j _ => hinf_sym j
                _ = (n : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [eq_div_iff (ne_of_gt hn_r_pos)]; linarith
          have hlvl_sym : ∀ j : Fin n,
              (∑ S ∈ lvl k, if j ∈ S then fourier f S ^ 2 else 0) =
              (∑ S ∈ lvl k, if j₀ ∈ S then fourier f S ^ 2 else 0) := by
            intro j
            let σ := Equiv.swap j j₀
            refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
            · intro S hS
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact (Finset.mem_filter.mp hS).2⟩
            · intro S₁ _ S₂ _ heq
              ext i; have hi := Finset.ext_iff.mp heq (σ i)
              simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi
              constructor
              · intro h; rcases hi.mp ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
              · intro h; rcases hi.mpr ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
            · intro S' hS'
              refine ⟨S'.map σ.symm.toEmbedding,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact (Finset.mem_filter.mp hS').2⟩,
                by ext i; simp⟩
            · intro S _
              have hf_eq : fourier f (S.map σ.toEmbedding) = fourier f S :=
                fourier_eq_of_perm_gen (hsym σ.symm) fun i => by simp
              have hmem : j₀ ∈ S.map σ.toEmbedding ↔ j ∈ S := by
                simp only [Finset.mem_map, Equiv.coe_toEmbedding]
                constructor
                · rintro ⟨i, hiS, hi0⟩
                  have : i = j := by have h := congrArg σ hi0; simpa [σ] using h
                  rwa [← this]
                · intro hjS; exact ⟨j, hjS, Equiv.swap_apply_left j j₀⟩
              by_cases hjS : j ∈ S
              · rw [if_pos hjS, if_pos (hmem.mpr hjS), hf_eq]
              · rw [if_neg hjS, if_neg (fun h => hjS (hmem.mp h))]
          have hWk_j0 : (∑ S ∈ lvl k, if j₀ ∈ S then fourier f S ^ 2 else 0) = ((k : ℝ) / (n : ℝ)) * W k := by
            have hsum_k : ∑ j : Fin n, ∑ S ∈ lvl k, (if j ∈ S then fourier f S ^ 2 else 0) = (k : ℝ) * W k := by
              rw [Finset.sum_comm]
              dsimp only [W]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                (Finset.mem_filter.mp hS).2]
            have hconst_sum :
                ∑ j : Fin n, ∑ S ∈ lvl k, (if j ∈ S then fourier f S ^ 2 else 0) =
                (n : ℝ) * ∑ S ∈ lvl k, (if j₀ ∈ S then fourier f S ^ 2 else 0) := by
              calc _ = ∑ _j : Fin n, ∑ S ∈ lvl k, (if j₀ ∈ S then fourier f S ^ 2 else 0) :=
                    Finset.sum_congr rfl fun j _ => hlvl_sym j
                _ = (n : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hn_r_pos]
            linarith
          have hdual := dual_bonami_6_2_deriv f j₀
          rw [hIj0] at hdual
          have hWk_bon : W k ≤ (5 : ℝ) ^ k * I ^ (5 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
            have hsub : (1 / 5 : ℝ) ^ k * (((k : ℝ) / (n : ℝ)) * W k) ≤ (I / (n : ℝ)) ^ (5 / 3 : ℝ) := by
              rw [← hWk_j0, Finset.mul_sum]
              have hrew : ∑ S ∈ lvl k, (1 / 5 : ℝ) ^ k * (if j₀ ∈ S then fourier f S ^ 2 else 0) =
                  ∑ S ∈ lvl k, if j₀ ∈ S then (1 / 5 : ℝ) ^ S.card * fourier f S ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun S hS => ?_
                rw [(Finset.mem_filter.mp hS).2]; split_ifs <;> ring
              rw [hrew]
              exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (lvl k))
                (fun _ _ _ => by split_ifs <;> positivity)) hdual
            have h1 : W k ≤ (5 : ℝ) ^ k * ((n : ℝ) * (I / (n : ℝ)) ^ (5 / 3 : ℝ)) := by
              have hcancel : (5 : ℝ) ^ k * (1 / 5 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
              have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ k * (n : ℝ))
              have hlhs_simp : (5 : ℝ) ^ k * (n : ℝ) * ((1 / 5 : ℝ) ^ k * ((k : ℝ) / (n : ℝ) * W k)) =
                  (k : ℝ) * W k := by
                have h5 : (5 : ℝ) ^ k * (1 / 5 : ℝ) ^ k = 1 := hcancel
                calc (5 : ℝ) ^ k * (n : ℝ) * ((1 / 5 : ℝ) ^ k * ((k : ℝ) / (n : ℝ) * W k))
                    = ((5 : ℝ) ^ k * (1 / 5 : ℝ) ^ k) * ((n : ℝ) * ((k : ℝ) / (n : ℝ))) * W k := by ring
                  _ = 1 * (k : ℝ) * W k := by rw [h5, mul_div_cancel₀ _ (ne_of_gt hn_r_pos)]
                  _ = (k : ℝ) * W k := by ring
              have hkw : W k ≤ (k : ℝ) * W k := by nlinarith
              calc W k ≤ (k : ℝ) * W k := hkw
                _ ≤ (5 : ℝ) ^ k * (n : ℝ) * (I / (n : ℝ)) ^ (5 / 3 : ℝ) := by rwa [hlhs_simp] at hmul
                _ = (5 : ℝ) ^ k * ((n : ℝ) * (I / (n : ℝ)) ^ (5 / 3 : ℝ)) := by ring
            have hpow_simp : (n : ℝ) * (I / (n : ℝ)) ^ (5 / 3 : ℝ) =
                I ^ (5 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
              rw [Real.div_rpow (le_of_lt hI_pos) (le_of_lt hn_r_pos), div_eq_mul_inv,
                ← Real.rpow_neg (le_of_lt hn_r_pos)]
              calc (n : ℝ) * (I ^ (5 / 3 : ℝ) * (n : ℝ) ^ (-(5 / 3 : ℝ)))
                  = I ^ (5 / 3 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(5 / 3 : ℝ))) := by
                    rw [Real.rpow_one]; ring
                _ = I ^ (5 / 3 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
                    rw [← Real.rpow_add hn_r_pos]; congr 2; norm_num
            rwa [hpow_simp, ← mul_assoc] at h1
          have hB2 : T k ≤ I * (k : ℝ) * (5 : ℝ) ^ k * u ^ (1 / 4 : ℝ) := by
            rw [hT_eq k hkI]
            have hWθ : W k ^ θ ≤ (5 : ℝ) ^ k * (I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ)) := by
              have h1 := Real.rpow_le_rpow (le_of_lt hW_pos) hWk_bon (by linarith : 0 ≤ θ)
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hn_r_pos) _),
                Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hI_pos) _),
                ← Real.rpow_mul (le_of_lt hI_pos), ← Real.rpow_mul (le_of_lt hn_r_pos)] at h1
              have h5le : ((5 : ℝ) ^ k) ^ θ ≤ (5 : ℝ) ^ k := by
                have h5ge1 : (1 : ℝ) ≤ (5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
                calc ((5 : ℝ) ^ k) ^ θ ≤ ((5 : ℝ) ^ k) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le h5ge1 hθ_le
                  _ = (5 : ℝ) ^ k := Real.rpow_one _
              calc W k ^ θ
                  ≤ ((5 : ℝ) ^ k) ^ θ * I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) := h1
                _ ≤ (5 : ℝ) ^ k * I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h5le (Real.rpow_nonneg (le_of_lt hI_pos) _))
                      (Real.rpow_nonneg (le_of_lt hn_r_pos) _)
                _ = (5 : ℝ) ^ k * (I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ)) := by ring
            have hIn_eq : I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) * (n : ℝ) ^ (1 / 4 : ℝ) =
                I * u ^ ((5 / 3 : ℝ) * θ - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ) * θ) := by
              dsimp only [u]
              rw [Real.div_rpow (le_of_lt hI_pos) (Real.rpow_nonneg (le_of_lt hn_r_pos) _),
                ← Real.rpow_mul (le_of_lt hn_r_pos),
                div_eq_mul_inv (I ^ ((5 / 3 : ℝ) * θ - 1)), ← Real.rpow_neg (le_of_lt hn_r_pos)]
              have hI_comb : I * I ^ ((5 / 3 : ℝ) * θ - 1) = I ^ ((5 / 3 : ℝ) * θ) := by
                calc I * I ^ ((5 / 3 : ℝ) * θ - 1)
                    = I ^ (1 : ℝ) * I ^ ((5 / 3 : ℝ) * θ - 1) := by rw [Real.rpow_one]
                  _ = I ^ ((5 / 3 : ℝ) * θ) := by rw [← Real.rpow_add hI_pos]; congr 1; ring
              have hn_comb : (n : ℝ) ^ (-(1 / 4 * ((5 / 3 : ℝ) * θ - 1))) * (n : ℝ) ^ (-(1 / 4 : ℝ) * θ) =
                  (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_add hn_r_pos, ← Real.rpow_add hn_r_pos]; congr 1; ring
              calc I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) * (n : ℝ) ^ (1 / 4 : ℝ)
                  = I ^ ((5 / 3 : ℝ) * θ) * ((n : ℝ) ^ (-(2 / 3 : ℝ) * θ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
                _ = (I * I ^ ((5 / 3 : ℝ) * θ - 1)) *
                    ((n : ℝ) ^ (-(1 / 4 * ((5 / 3 : ℝ) * θ - 1))) * (n : ℝ) ^ (-(1 / 4 : ℝ) * θ)) := by
                    rw [hI_comb, hn_comb]
                _ = I * (I ^ ((5 / 3 : ℝ) * θ - 1) * (n : ℝ) ^ (-(1 / 4 * ((5 / 3 : ℝ) * θ - 1)))) *
                    (n : ℝ) ^ (-(1 / 4 : ℝ) * θ) := by ring
            have hu_le : u ^ ((5 / 3 : ℝ) * θ - 1) ≤ u ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hu_pos (le_of_lt hu_lt1) (by linarith)
            have hn_le1 : (n : ℝ) ^ (-(1 / 4 : ℝ) * θ) ≤ 1 := by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              calc (n : ℝ) ^ (-(1 / 4 : ℝ) * θ) ≤ (n : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
                _ = 1 := Real.rpow_zero _
            have hIn_le : I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
                I * u ^ (1 / 4 : ℝ) := by
              rw [hIn_eq]
              calc I * u ^ ((5 / 3 : ℝ) * θ - 1) * (n : ℝ) ^ (-(1 / 4 : ℝ) * θ)
                  ≤ I * u ^ (1 / 4 : ℝ) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hu_le (le_of_lt hI_pos)) hn_le1
                      (Real.rpow_nonneg (le_of_lt hn_r_pos) _) (by positivity)
                _ = I * u ^ (1 / 4 : ℝ) := mul_one _
            calc (k : ℝ) * W k ^ θ * (Nat.choose n k : ℝ) ^ (1 / (4 * (k : ℝ)))
                ≤ (k : ℝ) * ((5 : ℝ) ^ k * (I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ))) *
                    (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hWθ (le_of_lt hk_pos)) hch_rpow
                    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
              _ = (k : ℝ) * (5 : ℝ) ^ k *
                    (I ^ ((5 / 3 : ℝ) * θ) * (n : ℝ) ^ (-(2 / 3 : ℝ) * θ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
              _ ≤ (k : ℝ) * (5 : ℝ) ^ k * (I * u ^ (1 / 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hIn_le (by positivity)
              _ = I * (k : ℝ) * (5 : ℝ) ^ k * u ^ (1 / 4 : ℝ) := by ring
          -- 5th-power geometric mean cancels u completely!
          have hB1' : T k ≤ I * (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * u⁻¹ := by
            have hn_eq : (n : ℝ) ^ (1 / 4 : ℝ) = I * u⁻¹ := by
              dsimp only [u]
              field_simp [ne_of_gt hI_pos, ne_of_gt (Real.rpow_pos_of_pos hn_r_pos (1 / 4 : ℝ))]
            calc T k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * (n : ℝ) ^ (1 / 4 : ℝ) := hB1
              _ = (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * (I * u⁻¹) := by rw [hn_eq]
              _ = I * (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * u⁻¹ := by ring
          have h5 : T k ^ 5 ≤ (I * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) ^ 5 := by
            have hT4 : T k ^ 4 ≤ (I * (k : ℝ) * (5 : ℝ) ^ k * u ^ (1 / 4 : ℝ)) ^ 4 :=
              pow_le_pow_left₀ hT_nn hB2 4
            have hu_cancel : u⁻¹ * (u ^ (1 / 4 : ℝ)) ^ 4 = 1 := by
              have h4 : (u ^ (1 / 4 : ℝ)) ^ 4 = u := by
                rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hu_pos)]; norm_num
              rw [h4, inv_mul_cancel₀ (ne_of_gt hu_pos)]
            have hbase_le : ((1 / 2 : ℝ) ^ 15 * (5 : ℝ) ^ 4) ^ k ≤ ((1 / 2 : ℝ) ^ 5) ^ k :=
              pow_le_pow_left₀ (by positivity) (by norm_num) k
            have hp5 : ((5 : ℝ) ^ k) ^ 4 = ((5 : ℝ) ^ 4) ^ k := by
              rw [← pow_mul, mul_comm k 4, pow_mul]
            have hp2 : (1 / 2 : ℝ) ^ (15 * k) = ((1 / 2 : ℝ) ^ 15) ^ k := by
              rw [pow_mul]
            calc T k ^ 5 = T k * T k ^ 4 := by ring
              _ ≤ (I * (k : ℝ) * (1 / 2 : ℝ) ^ (15 * k) * u⁻¹) *
                    (I * (k : ℝ) * (5 : ℝ) ^ k * u ^ (1 / 4 : ℝ)) ^ 4 :=
                  mul_le_mul hB1' hT4 (pow_nonneg hT_nn 4) (by positivity)
              _ = I ^ 5 * (k : ℝ) ^ 5 * (((1 / 2 : ℝ) ^ 15 * (5 : ℝ) ^ 4) ^ k) *
                    (u⁻¹ * (u ^ (1 / 4 : ℝ)) ^ 4) := by
                  rw [mul_pow, mul_pow, mul_pow, hp5, hp2, mul_pow]
                  ring
              _ = I ^ 5 * (k : ℝ) ^ 5 * (((1 / 2 : ℝ) ^ 15 * (5 : ℝ) ^ 4) ^ k) := by
                  rw [hu_cancel, mul_one]
              _ ≤ I ^ 5 * (k : ℝ) ^ 5 * (((1 / 2 : ℝ) ^ 5) ^ k) :=
                  mul_le_mul_of_nonneg_left hbase_le (by positivity)
              _ = (I * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) ^ 5 := by
                  rw [← pow_mul, mul_comm 5 k, pow_mul]; ring
          by_contra hgt
          push Not at hgt
          have h5lt := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
          linarith
    have htiny_sum :
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (1 / 2 : ℝ) ^ (20 * k) ≤ W k), T k ≤ 2 * I := by
      calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (1 / 2 : ℝ) ^ (20 * k) ≤ W k), T k
          ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (1 / 2 : ℝ) ^ (20 * k) ≤ W k),
              I * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := Finset.sum_le_sum htiny_term
        _ ≤ ∑ k ∈ Finset.Icc 1 n, I * ((k : ℝ) * (1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = I * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
        _ ≤ I * 2 := mul_le_mul_of_nonneg_left (sum_k_half_pow_le_two n) (le_of_lt hI_pos)
        _ = 2 * I := by ring
    rw [hM_eq]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
      (fun k => (1 / 2 : ℝ) ^ (20 * k) ≤ W k) T).symm
    rw [hsplit]
    linarith

theorem r14_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R14.H1 :=
  ⟨r14_h1_part1, r14_h1_part2, r14_h1_part3⟩

end OMA.FEIR14H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R14.H1 :=
  OMA.FEIR14H1.r14_h1_proof
