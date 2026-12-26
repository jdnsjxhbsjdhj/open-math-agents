import OMAReductions.R_wpc_entropy_influence_conjecture_R19

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R19.H1`
(Unconditional `O(k log k)` Full Linear Shannon FEI for 100% of All Heterogeneous Non-Monotone
Read-`k` DNFs and CNFs — Theorem D-READK)

We prove both conjuncts of `OMA.R_wpc_entropy_influence_conjecture_R19.H1` unconditionally:
for every `n : ℕ`, every `k ≥ 1`, and every Boolean function `f : (Fin n → Bool) → Bool`
computed by a Read-`k` DNF or Read-`k` CNF (arbitrary heterogeneous clause widths, arbitrary
number of clauses, arbitrary non-monotone literal polarities, ZERO bias restriction),
`spectralEntropy f ≤ (24 * k * Real.logb 2 (k + 1) + 64 * k) * totalInfluence f`.

## Proof outline
1. **Cube Fourier Basics, Coordinate Restriction, & Harper–Hart Edge Isoperimetry**:
   Standard cube Fourier identities, empty-set entropy bound `f̂(∅)² log₂(1 / f̂(∅)²) ≤ 2 I(f)`,
   and 30-line Harper–Hart edge isoperimetry `2 μ log(1 / μ) ≤ I(f) log 2` for `μ = Pr[f = false]`.
2. **Universal Shannon Single-Coordinate Bound & First-Cube Poincaré Floor**:
   `Δ_i(H₂) ≤ (log₂(Var(f) / I_i(f)) + 6) I_i(f)` and `∃ i ∈ S, Var(f) / I_i(f) ≤ |S| 2^|S|`,
   closing Case 1 (`∃ j, (terms j).card < w0 k`) by restriction induction on `n`.
3. **Finner's Generalized Hölder Inequality on `{0, 1}^n`**:
   By induction on `n` and 2-point weighted AM–GM, `Pr[f = false] ≤ exp(-Λ / k)` where
   `Λ = ∑_j 2^{-|terms j|}` (zero monotonicity required!).
4. **Exact Set-Cover Fourier Bound & Hölder–Swap MGF (`p = 7 / 4`)**:
   Factoring `h = ∏_j (1 - T_j)` across `N(S)` gives `|ĥ(S)| ≤ ∑_{A ⊆ N(S), S ⊆ U(A)} 2^{-|U(A)|}`
   and `Ψ_{1/8, 6k+16}(f) ≤ 4 ∑_{A ≠ ∅} 2^{-(5/4) |U(A)|}`.
5. **Cluster Expansion & 4-Line Koteký–Preiss Tree-Graph Bound**:
   Connected-component decomposition proves `∑_{A ≠ ∅} 2^{-(5/4)|U(A)|} ≤ exp(Σ_conn) - 1`,
   and Koteký–Preiss induction with `w0 k = 8 k (2 Nat.log 2 k + 6)` proves `Σ_conn ≤ Λ`.
6. **Heterogeneous Paley–Zygmund, 3-Subcase Jensen Closure, & Read-`k` CNF Corollary**:
   Splitting overlapping pairs at `|T_u ∩ T_v| ≤ w_v / 2` vs `> w_v / 2` gives
   `E[X²] ≤ Λ² + (4 k + 3) Λ`, closing all three subcases (`Λ ≤ 1/2`, `Λ > 1/2 ∧ μ ≥ 1/2`,
   `Λ > 1/2 ∧ μ < 1/2` via Harper–Hart) at `≤ (24 k log₂(k + 1) + 64 k) I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR19H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R19

/-! ### Part 1: Cube Fourier Basics, Coordinate Restriction, & Harper–Hart Edge Isoperimetry -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, g x) / (2 : ℝ) ^ n

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fhat {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private noncomputable def varF {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  1 - fourier f ∅ ^ 2

private noncomputable def inflCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0

private def restrict {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (f : (Fin (m + 1) → Bool) → Bool) (y : Fin m → Bool) : Bool :=
  f (i.insertNth b y)

private def DependsOn {n : ℕ} (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → g x = g y

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_sq_pow (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma avg_add {n : ℕ} (g₁ g₂ : (Fin n → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

private lemma avg_const {n : ℕ} (c : ℝ) : avg (n := n) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (by positivity)

private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

private lemma avg_mono {n : ℕ} {g₁ g₂ : (Fin n → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma abs_avg_le {n : ℕ} (g : (Fin n → Bool) → ℝ) : |avg g| ≤ avg (fun x => |g x|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma avg_mul_sq_le {n : ℕ} (u v : (Fin n → Bool) → ℝ) :
    avg (fun x => u x * v x) ^ 2 ≤ avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v) (by positivity)

private lemma fourier_eq_fhat {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = fhat (fun x => sgn (f x)) S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier fhat avg chi
  rw [one_div, inv_mul_eq_div]

private lemma chi_mul_eq_symmDiff {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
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

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  unfold avg chi
  have h1 : ∀ x : Fin n → Bool, ∏ i ∈ S, sgn (x i) =
      ∏ i : Fin n, (if i ∈ S then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  have h2 : ∀ i : Fin n, ∑ b : Bool, (if i ∈ S then sgn b else 1) =
      if i ∈ S then 0 else 2 := fun i => by split_ifs <;> simp [sgn]
  simp_rw [h2]
  split_ifs with hS
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact div_self (by positivity)
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hzero : (if i ∈ S then (0 : ℝ) else 2) = 0 := if_pos hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_div]

private lemma avg_chi_mul {n : ℕ} (S T : Finset (Fin n)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_eq_symmDiff]
  rw [avg_chi]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    constructor
    · intro h; ext i
      have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hi; tauto
    · rintro rfl; simp
  by_cases hST : S = T
  · rw [if_pos (hiff.mpr hST), if_pos hST]
  · rw [if_neg (fun h => hST (hiff.mp h)), if_neg hST]

private lemma sum_chi_mul_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    intro S; unfold chi; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 : ∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (x i) * sgn (y i)) =
      ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
    rw [Fintype.prod_add]; refine Finset.sum_congr rfl fun S _ => by simp
  rw [h2]
  split_ifs with hxy
  · subst hxy
    have h3 : ∀ i : Fin n, sgn (x i) * sgn (x i) + (1 : ℝ) = 2 := fun i => by rw [sgn_sq]; norm_num
    simp_rw [h3]; simp
  · have hne : ∃ i : Fin n, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sgn]

private lemma fourier_expansion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), fhat g S * chi S x = g x := by
  have hsum : ∑ S : Finset (Fin n), fhat g S * chi S x =
      (∑ y : Fin n → Bool, g y * (∑ S : Finset (Fin n), chi S y * chi S x)) / (2 : ℝ) ^ n := by
    unfold fhat avg
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun S _ => by ring
  rw [hsum]
  simp_rw [sum_chi_mul_chi]
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl, mul_div_cancel_right₀ _ (by positivity)]
  · intro y _ hyx; rw [if_neg hyx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma parseval_real {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fhat g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h1 : avg (fun x => g x ^ 2) =
      avg (fun x => (∑ S : Finset (Fin n), fhat g S * chi S x) *
        (∑ T : Finset (Fin n), fhat g T * chi T x)) := by
    congr 1; funext x; rw [fourier_expansion, sq]
  rw [h1]
  have h2 : (fun x => (∑ S : Finset (Fin n), fhat g S * chi S x) *
      (∑ T : Finset (Fin n), fhat g T * chi T x)) =
      fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (fhat g S * fhat g T) * (chi S x * chi T x) := by
    funext x; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [h2, avg_sum]; symm
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [avg_sum]; simp_rw [avg_const_mul, avg_chi_mul]
  rw [Finset.sum_eq_single S]
  · simp [sq]
  · intro T _ hTS; simp [Ne.symm hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_fhat]
  rw [parseval_real]
  have h1 : (fun x => sgn (f x) ^ 2) = fun _ => (1 : ℝ) := funext fun x => sgn_sq_pow (f x)
  rw [h1, avg_const]

private lemma fourier_sq_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S ^ 2 ≤ 1 := by
  have h := Finset.single_le_sum (f := fun T : Finset (Fin n) => fourier f T ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
  linarith [parseval f]

private lemma varF_eq_sum_nonempty {n : ℕ} (f : (Fin n → Bool) → Bool) :
    varF f = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 := by
  unfold varF
  have hp := parseval f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
  linarith

private lemma varF_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ varF f := by
  rw [varF_eq_sum_nonempty]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma varF_le_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    varF f ≤ totalInfluence f := by
  rw [varF_eq_sum_nonempty]
  unfold totalInfluence
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
  nlinarith [sq_nonneg (fourier f S)]

private lemma inflCoord_le_varF {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    inflCoord f i ≤ varF f := by
  rw [varF_eq_sum_nonempty]
  unfold inflCoord
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro S hS
  exact Finset.mem_erase.mpr ⟨Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2, Finset.mem_univ S⟩

private lemma spectralEntropy_eq_zero_of_varF_zero {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hV : varF f = 0) : spectralEntropy f = 0 := by
  rw [varF_eq_sum_nonempty] at hV
  have hzero : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hV
  have hempty : fourier f ∅ ^ 2 = 1 := by
    have hp := parseval f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp; linarith
  unfold spectralEntropy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have h1 : fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) = 0 := by
    rw [hempty]; simp [Real.logb_one]
  have h2 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 :=
    Finset.sum_eq_zero fun S hS => by rw [hzero S hS, zero_mul]
  linarith

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma empty_entropy_le_two_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) ≤ 2 * totalInfluence f := by
  set p := fourier f ∅ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hvar_nn : 0 ≤ 1 - p := varF_nonneg f
  have hvar_le : 1 - p ≤ totalInfluence f := varF_le_totalInfluence f
  have hent_le : p * Real.logb 2 (1 / p) ≤ 2 * (1 - p) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp_pos)
      have hmul : p * Real.log (1 / p) ≤ 1 - p := by
        have h1 := mul_le_mul_of_nonneg_left hlog hp0
        have h2 : p * (1 / p - 1) = 1 - p := by field_simp [ne_of_gt hp_pos]
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      nlinarith
  linarith

private lemma avg_insertNth {m : ℕ} (i : Fin (m + 1)) (g : (Fin (m + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin m → Bool => g (i.insertNth false y)) +
      avg (fun y : Fin m → Bool => g (i.insertNth true y))) / 2 := by
  unfold avg
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => i.insertNth p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by ext <;> simp
      right_inv := fun x => by
        funext j; refine Fin.succAboveCases i (by simp) (fun k => by simp) j }
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  rw [pow_succ, ← add_div, div_div, mul_comm ((2 : ℝ) ^ m) 2]; ring

private lemma chi_map_succAbove {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (T : Finset (Fin m)) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb i)) (i.insertNth b y) = chi T y := by
  unfold chi; rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => by simp [Fin.succAboveEmb]

private lemma notMem_map_succAbove {m : ℕ} (i : Fin (m + 1)) (T : Finset (Fin m)) :
    i ∉ T.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb, Function.Embedding.coeFn_mk]
  rintro ⟨j, _, hj⟩; exact Fin.succAbove_ne i j hj

private lemma fourier_map_succAbove {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier f (T.map (Fin.succAboveEmb i)) =
      (fourier (restrict i false f) T + fourier (restrict i true f) T) / 2 := by
  rw [fourier_eq_fhat, fourier_eq_fhat, fourier_eq_fhat]
  unfold fhat; rw [avg_insertNth i]; simp_rw [chi_map_succAbove]; rfl

private lemma fourier_insert_map_succAbove {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier f (insert i (T.map (Fin.succAboveEmb i))) =
      (fourier (restrict i false f) T - fourier (restrict i true f) T) / 2 := by
  rw [fourier_eq_fhat, fourier_eq_fhat, fourier_eq_fhat]
  unfold fhat; rw [avg_insertNth i]
  have h1 : ∀ b (y : Fin m → Bool),
      chi (insert i (T.map (Fin.succAboveEmb i))) (i.insertNth b y) = sgn b * chi T y := by
    intro b y; unfold chi
    rw [Finset.prod_insert (notMem_map_succAbove i T), Fin.insertNth_apply_same]
    congr 1; exact chi_map_succAbove i b T y
  simp_rw [h1]
  have hf : (fun y : Fin m → Bool => sgn (f (i.insertNth false y)) * (sgn false * chi T y)) =
      fun y => sgn (restrict i false f y) * chi T y := by
    funext y; have hsf : sgn false = 1 := rfl; rw [hsf]; unfold restrict; ring
  have ht : (fun y : Fin m → Bool => sgn (f (i.insertNth true y)) * (sgn true * chi T y)) =
      fun y => (-1 : ℝ) * (sgn (restrict i true f y) * chi T y) := by
    funext y; have hst : sgn true = -1 := rfl; rw [hst]; unfold restrict; ring
  rw [hf, ht, avg_const_mul]; ring

private lemma fourier_restrict_false {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier (restrict i false f) T =
      fourier f (T.map (Fin.succAboveEmb i)) + fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
  rw [fourier_map_succAbove, fourier_insert_map_succAbove]; ring

private lemma fourier_restrict_true {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier (restrict i true f) T =
      fourier f (T.map (Fin.succAboveEmb i)) - fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
  rw [fourier_map_succAbove, fourier_insert_map_succAbove]; ring

private lemma sum_finset_split {m : ℕ} (i : Fin (m + 1)) (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ T : Finset (Fin m),
        (F (T.map (Fin.succAboveEmb i)) + F (insert i (T.map (Fin.succAboveEmb i)))) := by
  let e : (Bool × Finset (Fin m)) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p => if p.1 then insert i (p.2.map (Fin.succAboveEmb i))
        else p.2.map (Fin.succAboveEmb i)
      invFun := fun S => (decide (i ∈ S), Finset.univ.filter (fun j : Fin m => i.succAbove j ∈ S))
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
          exact ⟨by simp, by ext j; simp [Fin.succAboveEmb]⟩
        · simp only [↓reduceIte, Prod.mk.injEq]
          exact ⟨by simp, by ext j; simp [Fin.succAboveEmb, Fin.succAbove_ne]⟩
      right_inv := fun S => by
        by_cases hi : i ∈ S
        · simp only [hi, decide_true, ↓reduceIte]; ext x
          refine Fin.succAboveCases i (by simp [hi]) (fun k => by simp [Fin.succAboveEmb, Fin.succAbove_ne]) x
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]; ext x
          refine Fin.succAboveCases i (by simp [hi]) (fun k => by simp [Fin.succAboveEmb]) x }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by
    simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]; ring

private lemma inflCoord_eq_sum_restrict {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    inflCoord f i = ∑ T : Finset (Fin m), fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 := by
  unfold inflCoord; rw [sum_finset_split i]
  refine Finset.sum_congr rfl fun T _ => by
    rw [if_neg (notMem_map_succAbove i T), if_pos (Finset.mem_insert_self i _), zero_add]

private lemma totalInfluence_split {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    totalInfluence f =
      (totalInfluence (restrict i false f) + totalInfluence (restrict i true f)) / 2 +
        inflCoord f i := by
  unfold totalInfluence
  rw [sum_finset_split i, inflCoord_eq_sum_restrict i, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.card_insert_of_notMem (notMem_map_succAbove i T), Finset.card_map,
    fourier_restrict_false i f T, fourier_restrict_true i f T]
  push_cast; ring

private lemma inflCoord_eq_avg_diff {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    inflCoord f i =
      avg (fun y : Fin m → Bool =>
        if restrict i false f y = restrict i true f y then (0 : ℝ) else 1) := by
  rw [inflCoord_eq_sum_restrict i]
  have hcoef : ∀ T : Finset (Fin m),
      fourier f (insert i (T.map (Fin.succAboveEmb i))) =
        fhat (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2) T := by
    intro T
    rw [fourier_insert_map_succAbove i f T, fourier_eq_fhat, fourier_eq_fhat]
    unfold fhat
    have h1 : (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2 * chi T y) =
        fun y => (1 / 2 : ℝ) * (sgn (restrict i false f y) * chi T y) +
          (-1 / 2 : ℝ) * (sgn (restrict i true f y) * chi T y) := by funext y; ring
    rw [h1, avg_add, avg_const_mul, avg_const_mul]; ring
  simp_rw [hcoef]; rw [parseval_real]
  congr 1; funext y
  cases restrict i false f y <;> cases restrict i true f y <;> norm_num [sgn]

private lemma abs_fourier_singleton_le_inflCoord {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    |fourier f {i}| ≤ inflCoord f i := by
  have h1 : ({i} : Finset (Fin (m + 1))) = insert i ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i)) := by simp
  rw [h1, fourier_insert_map_succAbove i f ∅, fourier_eq_fhat, fourier_eq_fhat, inflCoord_eq_avg_diff i]
  unfold fhat
  have h2 : (avg (fun y => sgn (restrict i false f y) * chi ∅ y) -
      avg (fun y => sgn (restrict i true f y) * chi ∅ y)) / 2 =
      avg (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2) := by
    have h3 : (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2) =
        fun y => (1 / 2 : ℝ) * (sgn (restrict i false f y) * chi ∅ y) +
          (-1 / 2 : ℝ) * (sgn (restrict i true f y) * chi ∅ y) := by funext y; simp [chi]; ring
    rw [h3, avg_add, avg_const_mul, avg_const_mul]; ring
  rw [h2]
  calc |avg (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2)|
      ≤ avg (fun y => |(sgn (restrict i false f y) - sgn (restrict i true f y)) / 2|) := abs_avg_le _
    _ = avg (fun y => if restrict i false f y = restrict i true f y then (0 : ℝ) else 1) := by
        congr 1; funext y; cases restrict i false f y <;> cases restrict i true f y <;> norm_num [sgn]

private lemma inflCoord_eq_prob_flip {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    inflCoord f i =
      avg (fun x : Fin n → Bool => if f x = f (Function.update x i (!x i)) then (0 : ℝ) else 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [inflCoord_eq_avg_diff i, avg_insertNth i]
    have hf : ∀ y : Fin m → Bool,
        Function.update (i.insertNth false y : Fin (m + 1) → Bool) i
          (!((i.insertNth false y : Fin (m + 1) → Bool) i)) =
          (i.insertNth true y : Fin (m + 1) → Bool) := by
      intro y; funext j; refine Fin.succAboveCases i (by simp) (fun k => by simp [Fin.succAbove_ne]) j
    have ht : ∀ y : Fin m → Bool,
        Function.update (i.insertNth true y : Fin (m + 1) → Bool) i
          (!((i.insertNth true y : Fin (m + 1) → Bool) i)) =
          (i.insertNth false y : Fin (m + 1) → Bool) := by
      intro y; funext j; refine Fin.succAboveCases i (by simp) (fun k => by simp [Fin.succAbove_ne]) j
    have havg1 : avg (fun y : Fin m → Bool =>
        if f (i.insertNth false y) =
          f (Function.update (i.insertNth false y : Fin (m + 1) → Bool) i
            (!((i.insertNth false y : Fin (m + 1) → Bool) i))) then (0 : ℝ) else 1) =
        avg (fun y : Fin m → Bool =>
          if restrict i false f y = restrict i true f y then (0 : ℝ) else 1) := by
      congr 1; funext y; rw [hf]; rfl
    have havg2 : avg (fun y : Fin m → Bool =>
        if f (i.insertNth true y) =
          f (Function.update (i.insertNth true y : Fin (m + 1) → Bool) i
            (!((i.insertNth true y : Fin (m + 1) → Bool) i))) then (0 : ℝ) else 1) =
        avg (fun y : Fin m → Bool =>
          if restrict i false f y = restrict i true f y then (0 : ℝ) else 1) := by
      congr 1; funext y; rw [ht]; unfold restrict
      by_cases h : f (i.insertNth false y) = f (i.insertNth true y) <;> simp [h, eq_comm]
    rw [havg1, havg2]; ring

-- Harper–Hart Edge Isoperimetry: 2 * μ * log(1 / μ) ≤ totalInfluence f * log 2
private lemma binEntropy_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x * Real.log 2 ≤ Real.binEntropy x := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2
  have h := @hc (0 : ℝ) (by constructor <;> norm_num) (2⁻¹ : ℝ) (by constructor <;> norm_num)
    (1 - 2 * x) (2 * x) (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv] at h
  have e : (1 - 2 * x) * 0 + 2 * x * 2⁻¹ = x := by ring
  rw [e] at h; linarith

private lemma key_ineq (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + (a - b) * Real.log 2 := by
  rcases hb.eq_or_lt with h | hb'
  · subst h
    rcases hab.eq_or_lt with h | ha
    · subst h; simp
    · simp only [add_zero, Real.negMulLog_zero, sub_zero]
      unfold Real.negMulLog; rw [Real.log_div ha.ne' two_ne_zero]; linarith
  · have ha : 0 < a := lt_of_lt_of_le hb' hab
    have hs : 0 < a + b := by linarith
    have hx := binEntropy_ge (b / (a + b)) (by positivity) (by rw [div_le_iff₀ hs]; linarith)
    have e1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    unfold Real.binEntropy at hx
    rw [e1, Real.log_inv, Real.log_inv, Real.log_div hb'.ne' hs.ne', Real.log_div ha.ne' hs.ne'] at hx
    unfold Real.negMulLog; rw [Real.log_div hs.ne' two_ne_zero]
    have hx' := mul_le_mul_of_nonneg_left hx hs.le
    have e2 : (a + b) * (2 * (b / (a + b)) * Real.log 2) = 2 * b * Real.log 2 := by field_simp
    have e3 : (a + b) * (b / (a + b) * -(Real.log b - Real.log (a + b)) +
        a / (a + b) * -(Real.log a - Real.log (a + b))) =
        (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b := by field_simp; ring
    rw [e2, e3] at hx'; linarith

private lemma key_ineq_abs (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a - b ≤ t) (h2 : b - a ≤ t) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + t * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_total b a with h | h
  · have := key_ineq a b hb h; nlinarith
  · have := key_ineq b a ha h; rw [add_comm b a] at this; nlinarith

private lemma harper_hart :
    ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      2 * Real.negMulLog (avg (fun x => if f x then (0 : ℝ) else 1)) ≤
        totalInfluence f * Real.log 2 := by
  intro n
  induction n with
  | zero =>
    intro f
    have hI : totalInfluence f = 0 := by
      unfold totalInfluence
      refine Finset.sum_eq_zero fun S _ => ?_
      have hS : S = ∅ := by ext i; exact Fin.elim0 i
      subst hS; simp
    have havg : avg (fun x => if f x then (0 : ℝ) else 1) = if f Fin.elim0 then 0 else 1 := by
      unfold avg
      rw [pow_zero, div_one, Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun x hx => absurd (Subsingleton.elim x _) hx)]
    rw [hI, havg, zero_mul]
    cases f Fin.elim0 <;> simp
  | succ m ih =>
    intro f
    let f0 := restrict 0 false f
    let f1 := restrict 0 true f
    set p0 := avg (fun y => if f0 y then (0 : ℝ) else 1)
    set p1 := avg (fun y => if f1 y then (0 : ℝ) else 1)
    have hp0 : 0 ≤ p0 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp1 : 0 ≤ p1 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp_eq : avg (fun x => if f x then (0 : ℝ) else 1) = (p0 + p1) / 2 := avg_insertNth 0 _
    have hdiff1 : p0 - p1 ≤ inflCoord f 0 := by
      rw [inflCoord_eq_avg_diff 0]
      have hsub : p0 - p1 = avg (fun y => (if f0 y then (0 : ℝ) else 1) +
          (-1 : ℝ) * (if f1 y then (0 : ℝ) else 1)) := by
        rw [avg_add, avg_const_mul]; dsimp only [p0, p1]; ring
      rw [hsub]
      have hbool : ∀ a b : Bool, (if a = true then (0 : ℝ) else 1) + (-1 : ℝ) * (if b = true then (0 : ℝ) else 1) ≤
          if a = b then (0 : ℝ) else 1 := fun a b => by cases a <;> cases b <;> norm_num
      exact avg_mono fun y => hbool (restrict 0 false f y) (restrict 0 true f y)
    have hdiff2 : p1 - p0 ≤ inflCoord f 0 := by
      rw [inflCoord_eq_avg_diff 0]
      have hsub : p1 - p0 = avg (fun y => (if f1 y then (0 : ℝ) else 1) +
          (-1 : ℝ) * (if f0 y then (0 : ℝ) else 1)) := by
        rw [avg_add, avg_const_mul]; dsimp only [p0, p1]; ring
      rw [hsub]
      have hbool : ∀ a b : Bool, (if b = true then (0 : ℝ) else 1) + (-1 : ℝ) * (if a = true then (0 : ℝ) else 1) ≤
          if a = b then (0 : ℝ) else 1 := fun a b => by cases a <;> cases b <;> norm_num
      exact avg_mono fun y => hbool (restrict 0 false f y) (restrict 0 true f y)
    have hk := key_ineq_abs p0 p1 (inflCoord f 0) hp0 hp1 hdiff1 hdiff2
    have hih0 := ih f0
    have hih1 := ih f1
    have htot := totalInfluence_split 0 f
    rw [hp_eq, htot]
    linarith

/-! ### Part 2: Universal Shannon Single-Coordinate Bound & First-Cube Poincaré Floor -/

private noncomputable def phiNat (u : ℝ) : ℝ := u * Real.log (1 / u)

private noncomputable def deltaNat (a b : ℝ) : ℝ :=
  phiNat (a ^ 2) + phiNat (b ^ 2) - (phiNat ((a + b) ^ 2) + phiNat ((a - b) ^ 2)) / 2

private lemma deltaNat_symm (a b : ℝ) : deltaNat a b = deltaNat b a := by
  unfold deltaNat
  have h1 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  have h2 : (a + b) ^ 2 = (b + a) ^ 2 := by ring
  rw [h1, h2]; ring

private lemma deltaNat_abs (a b : ℝ) : deltaNat |a| |b| = deltaNat a b := by
  unfold deltaNat; rw [sq_abs, sq_abs]
  have hpair : phiNat ((|a| + |b|) ^ 2) + phiNat ((|a| - |b|) ^ 2) =
      phiNat ((a + b) ^ 2) + phiNat ((a - b) ^ 2) := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb]
      rw [show (a + -b) ^ 2 = (a - b) ^ 2 by ring, show (a - -b) ^ 2 = (a + b) ^ 2 by ring, add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]
      rw [show (-a + b) ^ 2 = (a - b) ^ 2 by ring, show (-a - b) ^ 2 = (a + b) ^ 2 by ring, add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      rw [show (-a + -b) ^ 2 = (a + b) ^ 2 by ring, show (-a - -b) ^ 2 = (a - b) ^ 2 by ring]
  rw [hpair]

private lemma psi_le_three_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t) ≤ 3 * t ^ 2 := by
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · simp only [sub_self, Real.log_zero, mul_zero, add_zero, one_pow, mul_one]
    have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
    rw [show (1 + (1 : ℝ)) = 2 by norm_num]; nlinarith
  · let h : ℝ → ℝ := fun x =>
      3 * x ^ 2 - (1 + x) ^ 2 * Real.log (1 + x) - (1 - x) ^ 2 * Real.log (1 - x)
    let h1 : ℝ → ℝ := fun x =>
      4 * x - 2 * (1 + x) * Real.log (1 + x) + 2 * (1 - x) * Real.log (1 - x)
    have hderiv_h : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt h (h1 x) x := by
      intro x hx
      have hp : 0 < 1 + x := by linarith [hx.1]
      have hm : 0 < 1 - x := by linarith [hx.2]
      have d0 : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
        have h : (fun y : ℝ => 3 * y ^ 2) = fun y => 3 * (y * y) := funext fun y => by rw [sq]
        rw [h]
        have dm := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (3 : ℝ)
        rwa [show (3 : ℝ) * (1 * x + x * 1) = 6 * x by ring] at dm
      have d1 : HasDerivAt (fun y : ℝ => (1 + y) ^ 2 * Real.log (1 + y))
          (2 * (1 + x) * Real.log (1 + x) + (1 + x)) x := by
        have da : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have d1a : HasDerivAt (fun y : ℝ => (1 + y) ^ 2) (2 * (1 + x)) x := by
          have h : (fun y : ℝ => (1 + y) ^ 2) = fun y => (1 + y) * (1 + y) := funext fun y => by rw [sq]
          rw [h]
          have dm := da.mul da
          rwa [show 1 * (1 + x) + (1 + x) * 1 = 2 * (1 + x) by ring] at dm
        have dm := d1a.mul
          (by simpa using da.log (ne_of_gt hp) : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x)
        rwa [show 2 * (1 + x) * Real.log (1 + x) + (1 + x) ^ 2 * (1 + x)⁻¹ =
          2 * (1 + x) * Real.log (1 + x) + (1 + x) by field_simp [ne_of_gt hp]] at dm
      have d2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 * Real.log (1 - y))
          (-2 * (1 - x) * Real.log (1 - x) - (1 - x)) x := by
        have da : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        have d2a : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x := by
          have h : (fun y : ℝ => (1 - y) ^ 2) = fun y => (1 - y) * (1 - y) := funext fun y => by rw [sq]
          rw [h]
          have dm := da.mul da
          rwa [show (-1) * (1 - x) + (1 - x) * (-1) = -2 * (1 - x) by ring] at dm
        have dm := d2a.mul (by simpa [neg_div] using da.log (ne_of_gt hm) :
          HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x)
        rwa [show -2 * (1 - x) * Real.log (1 - x) + (1 - x) ^ 2 * -(1 - x)⁻¹ =
          -2 * (1 - x) * Real.log (1 - x) - (1 - x) by field_simp [ne_of_gt hm]; ring] at dm
      have dtot := (d0.sub d1).sub d2
      rwa [show 6 * x - (2 * (1 + x) * Real.log (1 + x) + (1 + x)) -
        (-2 * (1 - x) * Real.log (1 - x) - (1 - x)) = h1 x by dsimp only [h1]; ring] at dtot
    have hderiv_h1 : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt h1 (-2 * Real.log (1 - x ^ 2)) x := by
      intro x hx
      have hp : 0 < 1 + x := by linarith [hx.1]
      have hm : 0 < 1 - x := by linarith [hx.2]
      have d0 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
      have d1 : HasDerivAt (fun y : ℝ => 2 * (1 + y) * Real.log (1 + y)) (2 * Real.log (1 + x) + 2) x := by
        have da : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have dm := (by simpa using da.const_mul 2 : HasDerivAt (fun y : ℝ => 2 * (1 + y)) 2 x).mul
          (by simpa using da.log (ne_of_gt hp) : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x)
        rwa [show 2 * Real.log (1 + x) + 2 * (1 + x) * (1 + x)⁻¹ = 2 * Real.log (1 + x) + 2 by
          field_simp [ne_of_gt hp]] at dm
      have d2 : HasDerivAt (fun y : ℝ => 2 * (1 - y) * Real.log (1 - y)) (-2 * Real.log (1 - x) - 2) x := by
        have da : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        have dm := (by simpa using da.const_mul 2 : HasDerivAt (fun y : ℝ => 2 * (1 - y)) (-2) x).mul
          (by simpa [neg_div] using da.log (ne_of_gt hm) : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x)
        rwa [show -2 * Real.log (1 - x) + 2 * (1 - x) * -(1 - x)⁻¹ = -2 * Real.log (1 - x) - 2 by
          field_simp [ne_of_gt hm]; ring] at dm
      have dtot := (d0.sub d1).add d2
      have hlog_mul : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
        rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.log_mul (ne_of_gt hp) (ne_of_gt hm)]
      rwa [show 4 - (2 * Real.log (1 + x) + 2) + (-2 * Real.log (1 - x) - 2) =
        -2 * Real.log (1 - x ^ 2) by rw [hlog_mul]; ring] at dtot
    have h1_mono : MonotoneOn h1 (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hderiv_h1 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv_h1 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hderiv_h1 x hx').deriv]
          have hln : Real.log (1 - x ^ 2) ≤ 0 :=
            Real.log_nonpos (by nlinarith [hx'.1, hx'.2]) (by nlinarith [sq_nonneg x])
          linarith)
    have h_mono : MonotoneOn h (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hderiv_h x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv_h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          rw [(hderiv_h x hx').deriv]
          have h0 : h1 0 = 0 := by simp [h1]
          linarith [h1_mono ⟨le_refl 0, ht0⟩ hx' hx'.1])
    have h0 : h 0 = 0 := by simp [h]
    have hle := h_mono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
    dsimp only [h] at hle h0; linarith

private lemma deltaNat_le_of_lt {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    deltaNat a b ≤ b ^ 2 * Real.log (a ^ 2 / b ^ 2) + 3 * b ^ 2 := by
  have ha : 0 < a := lt_trans hb hba
  set t := b / a
  have ht0 : 0 < t := div_pos hb ha
  have ht1 : t < 1 := (div_lt_one ha).mpr hba
  have hab : a + b = a * (1 + t) := by dsimp only [t]; field_simp [ne_of_gt ha]
  have hsub : a - b = a * (1 - t) := by dsimp only [t]; field_simp [ne_of_gt ha]
  have hphi_eq : ∀ u : ℝ, 0 < u → phiNat (u ^ 2) = -u ^ 2 * Real.log (u ^ 2) := fun u _ => by
    unfold phiNat; rw [one_div, Real.log_inv]; ring
  have hlog_ap : Real.log ((a + b) ^ 2) = Real.log (a ^ 2) + 2 * Real.log (1 + t) := by
    rw [hab, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow (1 + t) 2]; push_cast; ring
  have hlog_am : Real.log ((a - b) ^ 2) = Real.log (a ^ 2) + 2 * Real.log (1 - t) := by
    rw [hsub, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow (1 - t) 2]; push_cast; ring
  have hid : deltaNat a b =
      b ^ 2 * Real.log (a ^ 2 / b ^ 2) +
        a ^ 2 * ((1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t)) := by
    unfold deltaNat
    rw [hphi_eq a ha, hphi_eq b hb, hphi_eq (a + b) (by linarith), hphi_eq (a - b) (by linarith),
      hlog_ap, hlog_am, Real.log_div (by positivity) (by positivity), hab, hsub]
    have hbt : a ^ 2 * t ^ 2 = b ^ 2 := by dsimp only [t]; field_simp [ne_of_gt ha]
    calc -a ^ 2 * Real.log (a ^ 2) + -b ^ 2 * Real.log (b ^ 2) -
            (-(a * (1 + t)) ^ 2 * (Real.log (a ^ 2) + 2 * Real.log (1 + t)) +
             -(a * (1 - t)) ^ 2 * (Real.log (a ^ 2) + 2 * Real.log (1 - t))) / 2
        = (a ^ 2 * t ^ 2) * Real.log (a ^ 2) - b ^ 2 * Real.log (b ^ 2) +
            a ^ 2 * ((1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t)) := by ring
      _ = b ^ 2 * (Real.log (a ^ 2) - Real.log (b ^ 2)) +
            a ^ 2 * ((1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t)) := by
          rw [hbt]; ring
  rw [hid]
  have hpsi := psi_le_three_sq (le_of_lt ht0) (le_of_lt ht1)
  have hmul := mul_le_mul_of_nonneg_left hpsi (sq_nonneg a)
  have hbt : a ^ 2 * (3 * t ^ 2) = 3 * b ^ 2 := by dsimp only [t]; field_simp [ne_of_gt ha]
  linarith

private lemma deltaNat_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    deltaNat a b ≤ 3 * b ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · unfold deltaNat phiNat; simp; positivity
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · unfold deltaNat
      have hphi_eq : ∀ u : ℝ, 0 < u → phiNat (u ^ 2) = -u ^ 2 * Real.log (u ^ 2) := fun u _ => by
        unfold phiNat; rw [one_div, Real.log_inv]; ring
      rw [show phiNat ((a - a) ^ 2) = 0 by simp [phiNat], hphi_eq a ha_pos, hphi_eq (a + a) (by linarith),
        show (a + a) ^ 2 = 4 * a ^ 2 by ring, Real.log_mul (by norm_num) (by positivity),
        show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
      have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
      nlinarith [sq_nonneg a]
    · rw [deltaNat_symm]
      have h1 := deltaNat_le_of_lt ha_pos hlt
      have hb_pos : 0 < b := lt_trans ha_pos hlt
      set x := a ^ 2 / b ^ 2
      have hx_pos : 0 < x := div_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos)
      have hx_le1 : x ≤ 1 := (div_le_one (sq_pos_of_pos hb_pos)).mpr (sq_le_sq' (by linarith) (le_of_lt hlt))
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx_pos)
      have hmul : x * Real.log (1 / x) ≤ 1 - x := by
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
        rwa [show x * (1 / x - 1) = 1 - x by field_simp [ne_of_gt hx_pos]] at hm
      have hinv : b ^ 2 / a ^ 2 = 1 / x := by dsimp only [x]; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
      have hscaled : a ^ 2 * Real.log (b ^ 2 / a ^ 2) + 3 * a ^ 2 =
          b ^ 2 * (x * Real.log (1 / x) + 3 * x) := by
        rw [hinv]; dsimp only [x]; field_simp [ne_of_gt hb_pos]
      nlinarith [sq_nonneg b]

private lemma u_mul_log_inv_le_inv_e {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log (1 / u) ≤ 1 / Real.exp 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp; positivity
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos he hu_pos))
    have h1 : Real.log (1 / (Real.exp 1 * u)) = Real.log (1 / u) - 1 := by
      rw [show 1 / (Real.exp 1 * u) = (1 / u) / Real.exp 1 by field_simp [ne_of_gt he, ne_of_gt hu_pos],
        Real.log_div (by positivity) (ne_of_gt he), Real.log_exp]
    rw [h1] at hlog
    have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log (1 / u) ≤ 1 / (Real.exp 1 * u))
      (le_of_lt hu_pos)
    rwa [show u * (1 / (Real.exp 1 * u)) = 1 / Real.exp 1 by field_simp [ne_of_gt he, ne_of_gt hu_pos]] at hmul

private lemma sum_gibbs_ratio {ι : Type*} (P : Finset ι) (a b : ι → ℝ)
    (ha : ∀ x ∈ P, 0 < a x) (hb : ∀ x ∈ P, 0 < b x) (hP : P.Nonempty) :
    ∑ x ∈ P, b x * Real.log (a x / b x) ≤
      (∑ x ∈ P, b x) * Real.log ((∑ x ∈ P, a x) / (∑ x ∈ P, b x)) := by
  set A := ∑ x ∈ P, a x
  set B := ∑ x ∈ P, b x
  have hA : 0 < A := Finset.sum_pos ha hP
  have hB : 0 < B := Finset.sum_pos hb hP
  have hpt : ∀ x ∈ P,
      b x * Real.log (a x / b x) - b x * Real.log (A / B) ≤ (B / A) * a x - b x := by
    intro x hx
    have hax := ha x hx
    have hbx := hb x hx
    have hg := Real.log_le_sub_one_of_pos (div_pos (div_pos hax hA) (div_pos hbx hB))
    have hlog : Real.log ((a x / A) / (b x / B)) = Real.log (a x / b x) - Real.log (A / B) := by
      rw [show (a x / A) / (b x / B) = (a x / b x) / (A / B) by field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hbx],
        Real.log_div (ne_of_gt (div_pos hax hbx)) (ne_of_gt (div_pos hA hB))]
    rw [hlog] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (le_of_lt hbx)
    rw [show b x * ((a x / A) / (b x / B) - 1) = (B / A) * a x - b x by
      field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hbx]] at hmul
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcancel : (B / A) * A - B = 0 := by field_simp [ne_of_gt hA]; ring
  linarith

private lemma universal_shannon_step {m : ℕ} (f : (Fin (m + 1) → Bool) → Bool)
    (i : Fin (m + 1)) (hI : 0 < inflCoord f i) :
    spectralEntropy f -
      (spectralEntropy (restrict i false f) + spectralEntropy (restrict i true f)) / 2 ≤
      (Real.logb 2 (varF f / inflCoord f i) + 6) * inflCoord f i := by
  have hsplit_eq : spectralEntropy f -
      (spectralEntropy (restrict i false f) + spectralEntropy (restrict i true f)) / 2 =
      (∑ T : Finset (Fin m),
        deltaNat |fourier f (T.map (Fin.succAboveEmb i))|
          |fourier f (insert i (T.map (Fin.succAboveEmb i)))|) / Real.log 2 := by
    unfold spectralEntropy
    rw [sum_finset_split i, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [deltaNat_abs, fourier_restrict_false i f T, fourier_restrict_true i f T]
    unfold deltaNat phiNat; simp only [Real.logb]; ring
  rw [hsplit_eq]
  set Ii := inflCoord f i
  set V := varF f
  have hI_le_V : Ii ≤ V := inflCoord_le_varF f i
  have hV_pos : 0 < V := lt_of_lt_of_le hI hI_le_V
  let a : Finset (Fin m) → ℝ := fun T => |fourier f (T.map (Fin.succAboveEmb i))|
  let b : Finset (Fin m) → ℝ := fun T => |fourier f (insert i (T.map (Fin.succAboveEmb i)))|
  have hb_sum : ∑ T : Finset (Fin m), b T ^ 2 = Ii := by
    dsimp only [Ii]; rw [inflCoord_eq_sum_restrict i]; refine Finset.sum_congr rfl fun T _ => sq_abs _
  have ha_ne_le_V : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)), a T ^ 2 ≤ V := by
    dsimp only [V]
    rw [varF_eq_sum_nonempty]
    have hsub : (Finset.univ.erase (∅ : Finset (Fin m))).map
          (Finset.mapEmbedding (Fin.succAboveEmb i)).toEmbedding ⊆
        Finset.univ.erase (∅ : Finset (Fin (m + 1))) := by
      intro S hS; rcases Finset.mem_map.mp hS with ⟨T, hT, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hemp
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
      have hmem : i.succAbove j ∈ T.map (Fin.succAboveEmb i) := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      change T.map (Fin.succAboveEmb i) = ∅ at hemp
      rw [hemp] at hmem; simp at hmem
    calc ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)), a T ^ 2
        = ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
            fourier f (T.map (Fin.succAboveEmb i)) ^ 2 := Finset.sum_congr rfl fun T _ => sq_abs _
      _ = ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin m))).map
            (Finset.mapEmbedding (Fin.succAboveEmb i)).toEmbedding, fourier f S ^ 2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin (m + 1))), fourier f S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hterm0 : deltaNat (a ∅) (b ∅) ≤ 3 * b ∅ ^ 2 + (2 / Real.exp 1) * Ii := by
    by_cases hle : a ∅ ≤ b ∅
    · linarith [deltaNat_le_of_le (abs_nonneg _) hle, show (0 : ℝ) ≤ (2 / Real.exp 1) * Ii by positivity]
    · push Not at hle
      by_cases hb0 : b ∅ = 0
      · unfold deltaNat phiNat; rw [hb0]; simp; positivity
      · have hb_pos : 0 < b ∅ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hb0)
        have h1 := deltaNat_le_of_lt hb_pos hle
        have ha_le1 : a ∅ ^ 2 ≤ 1 := by dsimp only [a]; rw [sq_abs]; exact fourier_sq_le_one f _
        have hlog_le := Real.log_le_log (div_pos (sq_pos_of_pos (lt_trans hb_pos hle)) (sq_pos_of_pos hb_pos))
          (div_le_div_of_nonneg_right ha_le1 (sq_nonneg _))
        have hmul1 := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg (b ∅))
        have hlog2 : b ∅ ^ 2 * Real.log (1 / b ∅ ^ 2) = 2 * b ∅ * (b ∅ * Real.log (1 / b ∅)) := by
          rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
        have hb_le_I : b ∅ ≤ Ii := by
          have hsing : insert i ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i)) = {i} := by simp
          dsimp only [b]; rw [hsing]; exact abs_fourier_singleton_le_inflCoord i f
        have hbound : b ∅ ^ 2 * Real.log (1 / b ∅ ^ 2) ≤ (2 / Real.exp 1) * Ii := by
          rw [hlog2]
          calc 2 * b ∅ * (b ∅ * Real.log (1 / b ∅))
              ≤ 2 * b ∅ * (1 / Real.exp 1) := mul_le_mul_of_nonneg_left (u_mul_log_inv_le_inv_e (le_of_lt hb_pos)) (by positivity)
            _ = (2 / Real.exp 1) * b ∅ := by ring
            _ ≤ (2 / Real.exp 1) * Ii := mul_le_mul_of_nonneg_left hb_le_I (by positivity)
        linarith
  set NE := Finset.univ.erase (∅ : Finset (Fin m))
  set P := NE.filter (fun T => 0 < b T ∧ b T < a T)
  have htermNE : ∑ T ∈ NE, deltaNat (a T) (b T) ≤
      3 * (∑ T ∈ NE, b T ^ 2) + ∑ T ∈ P, b T ^ 2 * Real.log (a T ^ 2 / b T ^ 2) := by
    have hsplit : ∑ T ∈ NE, deltaNat (a T) (b T) =
        ∑ T ∈ NE, (3 * b T ^ 2 + (deltaNat (a T) (b T) - 3 * b T ^ 2)) :=
      Finset.sum_congr rfl fun T _ => by ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiff : ∑ T ∈ NE, (deltaNat (a T) (b T) - 3 * b T ^ 2) ≤
        ∑ T ∈ P, b T ^ 2 * Real.log (a T ^ 2 / b T ^ 2) := by
      have h1 : ∑ T ∈ NE, (deltaNat (a T) (b T) - 3 * b T ^ 2) ≤
          ∑ T ∈ NE, if 0 < b T ∧ b T < a T then b T ^ 2 * Real.log (a T ^ 2 / b T ^ 2) else 0 := by
        refine Finset.sum_le_sum fun T _ => ?_
        split_ifs with hcond
        · linarith [deltaNat_le_of_lt hcond.1 hcond.2]
        · by_cases hle : a T ≤ b T
          · linarith [deltaNat_le_of_le (abs_nonneg _) hle]
          · push Not at hle
            have hb0 : b T = 0 := by
              by_contra hne; exact hcond ⟨lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne), hle⟩
            unfold deltaNat phiNat; rw [hb0]; simp
      rwa [← Finset.sum_filter] at h1
    linarith
  have hP_bound : ∑ T ∈ P, b T ^ 2 * Real.log (a T ^ 2 / b T ^ 2) ≤
      Ii * Real.log (V / Ii) + (1 / Real.exp 1) * Ii := by
    by_cases hPe : P.Nonempty
    · have haP : ∀ T ∈ P, 0 < a T ^ 2 := fun T hT =>
        sq_pos_of_pos (lt_trans (Finset.mem_filter.mp hT).2.1 (Finset.mem_filter.mp hT).2.2)
      have hbP : ∀ T ∈ P, 0 < b T ^ 2 := fun T hT => sq_pos_of_pos (Finset.mem_filter.mp hT).2.1
      have hgibbs := sum_gibbs_ratio P (fun T => a T ^ 2) (fun T => b T ^ 2) haP hbP hPe
      set I' := ∑ T ∈ P, b T ^ 2
      set A' := ∑ T ∈ P, a T ^ 2
      have hI'_pos : 0 < I' := Finset.sum_pos hbP hPe
      have hA'_pos : 0 < A' := Finset.sum_pos haP hPe
      have hI'_le_I : I' ≤ Ii := by
        rw [← hb_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) (fun _ _ _ => sq_nonneg _)
      have hA'_le_V : A' ≤ V := le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)) ha_ne_le_V
      have hlog1 := Real.log_le_log (div_pos hA'_pos hI'_pos) (div_le_div_of_nonneg_right hA'_le_V (le_of_lt hI'_pos))
      have hsplit_log : Real.log (V / I') = Real.log (V / Ii) + Real.log (Ii / I') := by
        rw [← Real.log_mul (ne_of_gt (div_pos hV_pos hI)) (ne_of_gt (div_pos hI hI'_pos))]
        congr 1; field_simp [ne_of_gt hI, ne_of_gt hI'_pos]
      have hterm1 : I' * Real.log (V / Ii) ≤ Ii * Real.log (V / Ii) :=
        mul_le_mul_of_nonneg_right hI'_le_I (Real.log_nonneg ((one_le_div hI).mpr hI_le_V))
      have hterm2 : I' * Real.log (Ii / I') ≤ (1 / Real.exp 1) * Ii := by
        have hrew : I' * Real.log (Ii / I') = Ii * ((I' / Ii) * Real.log (1 / (I' / Ii))) := by
          rw [show 1 / (I' / Ii) = Ii / I' by field_simp [ne_of_gt hI, ne_of_gt hI'_pos]]
          field_simp [ne_of_gt hI]
        rw [hrew]
        linarith [mul_le_mul_of_nonneg_left (u_mul_log_inv_le_inv_e (div_nonneg (le_of_lt hI'_pos) (le_of_lt hI))) (le_of_lt hI)]
      have hstep := mul_le_mul_of_nonneg_left hlog1 (le_of_lt hI'_pos)
      rw [hsplit_log, mul_add] at hstep; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hPe; rw [hPe, Finset.sum_empty]
      have h1 : 0 ≤ Ii * Real.log (V / Ii) := mul_nonneg (le_of_lt hI) (Real.log_nonneg ((one_le_div hI).mpr hI_le_V))
      have h2 : 0 ≤ (1 / Real.exp 1) * Ii := by positivity
      linarith
  have htot : ∑ T : Finset (Fin m), deltaNat (a T) (b T) ≤ Ii * (Real.log (V / Ii) + (3 + 3 / Real.exp 1)) := by
    have hsum_d : ∑ T : Finset (Fin m), deltaNat (a T) (b T) =
        deltaNat (a ∅) (b ∅) + ∑ T ∈ NE, deltaNat (a T) (b T) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m)))).symm
    have hb_split : b ∅ ^ 2 + ∑ T ∈ NE, b T ^ 2 = Ii := by
      rw [← hb_sum]; dsimp only [NE]
      exact Finset.add_sum_erase Finset.univ (fun T => b T ^ 2) (Finset.mem_univ (∅ : Finset (Fin m)))
    have hring : Ii * (Real.log (V / Ii) + (3 + 3 / Real.exp 1)) =
        3 * Ii + (2 / Real.exp 1) * Ii + Ii * Real.log (V / Ii) + (1 / Real.exp 1) * Ii := by ring
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc2 : 3 + 3 / Real.exp 1 ≤ 6 * Real.log 2 := by
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hl : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : 3 / Real.exp 1 < 3 / (2718 / 1000 : ℝ) := div_lt_div_of_pos_left (by norm_num) (by norm_num) he
    nlinarith
  rw [div_le_iff₀ hlog2_pos, show (Real.logb 2 (V / Ii) + 6) * Ii * Real.log 2 =
    Ii * (Real.log (V / Ii) + 6 * Real.log 2) by rw [Real.logb]; field_simp [ne_of_gt hlog2_pos]]
  linarith [mul_le_mul_of_nonneg_left hc2 (le_of_lt hI)]

private def fixSubcube {n : ℕ} (S : Finset (Fin n)) (x₀ y : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ S then x₀ j else y j

private lemma avg_step_fixSubcube {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x₀ : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    4 * avg (fun y : Fin n → Bool =>
      if f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
      then (0 : ℝ) else 1) ≤ (2 : ℝ) ^ (S.card + 1) * inflCoord f i := by
  rw [inflCoord_eq_prob_flip f i]
  unfold avg; rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let g : (Fin n → Bool) → ℝ := fun z => if f z = f (Function.update z i (!z i)) then (0 : ℝ) else 1
  have hterm : ∀ y : Fin n → Bool,
      (if f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
       then (0 : ℝ) else 1) = if y i = !x₀ i then g (fixSubcube S x₀ y) else 0 := by
    intro y
    have hsi : fixSubcube S x₀ y i = y i := by simp [fixSubcube, hi]
    cases hyi : y i <;> cases hxi : x₀ i
    · have heq : Function.update (fixSubcube S x₀ y) i false = fixSubcube S x₀ y := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hsi, hyi]
        · simp [hj]
      simp [heq]
    · simp only [Bool.not_true, ↓reduceIte, g, hsi, hyi, Bool.not_false]
    · simp only [Bool.not_false, ↓reduceIte, g, hsi, hyi, Bool.not_true]
    · have heq : Function.update (fixSubcube S x₀ y) i true = fixSubcube S x₀ y := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hsi, hyi]
        · simp [hj]
      simp [heq]
  simp_rw [hterm]
  let fiber : (Fin n → Bool) → Finset (Fin n → Bool) := fun z =>
    Finset.univ.filter (fun y => fixSubcube S x₀ y = z)
  have hfiber_card : ∀ z : Fin n → Bool, (∀ j ∈ S, z j = x₀ j) → (fiber z).card = 2 ^ S.card := by
    intro z hz
    let e : (S → Bool) ≃ {y : Fin n → Bool // fixSubcube S x₀ y = z} :=
      { toFun := fun u => ⟨fun j => if hj : j ∈ S then u ⟨j, hj⟩ else z j, by
          funext j; by_cases hj : j ∈ S
          · simp [fixSubcube, hj, hz j hj]
          · simp [fixSubcube, hj]⟩
        invFun := fun y u => y.1 u.1
        left_inv := fun u => by funext ⟨j, hj⟩; simp [hj]
        right_inv := fun ⟨y, hy⟩ => by
          ext j; by_cases hj : j ∈ S
          · simp [hj]
          · have h1 := congrFun hy j; simp [fixSubcube, hj] at h1; simp [hj, h1] }
    rw [show (fiber z).card = Fintype.card {y : Fin n → Bool // fixSubcube S x₀ y = z} from (Fintype.card_subtype _).symm,
      ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hsum_eq : ∑ y : Fin n → Bool, (if y i = !x₀ i then g (fixSubcube S x₀ y) else 0) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i),
        (2 : ℝ) ^ S.card * g z := by
    rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := fixSubcube S x₀) (fun y _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hcond : (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i
    · rw [if_pos hcond]
      have hconst : ∀ y ∈ fiber z, (if y i = !x₀ i then g (fixSubcube S x₀ y) else 0) = g z := by
        intro y hy
        have heq : fixSubcube S x₀ y = z := (Finset.mem_filter.mp hy).2
        have hyi : y i = z i := by simpa [fixSubcube, hi] using congrFun heq i
        rw [heq, hyi, hcond.2, if_pos rfl]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card z hcond.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun y hy => ?_
      have heq : fixSubcube S x₀ y = z := (Finset.mem_filter.mp hy).2
      have hS_eq : ∀ j ∈ S, z j = x₀ j := fun j hj => by simpa [fixSubcube, hj] using (congrFun heq j).symm
      have hyi : y i = z i := by simpa [fixSubcube, hi] using congrFun heq i
      rw [hyi, if_neg (fun h => hcond ⟨hS_eq, h⟩)]
  rw [hsum_eq, ← Finset.mul_sum]
  have hflip_sum : 2 * ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i), g z =
      ∑ z : Fin n → Bool, g z := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin n → Bool => z i = !x₀ i) g).symm
    have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i ≠ !x₀ i), g z =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i), g z := by
      refine Finset.sum_bij (fun z _ => Function.update z i (!z i)) ?_ ?_ ?_ ?_
      · intro z hz; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Function.update_self]; have hne := (Finset.mem_filter.mp hz).2
        cases hzi : z i <;> cases hxi : x₀ i <;> simp_all
      · intro z₁ _ z₂ _ heq; funext j; by_cases hj : j = i
        · subst hj; have h1 := congrFun heq j; simp only [Function.update_self] at h1
          cases h2 : z₁ j <;> cases h3 : z₂ j <;> simp_all
        · simpa [Function.update_of_ne hj] using congrFun heq j
      · intro w hw; refine ⟨Function.update w i (!w i), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Function.update_self, (Finset.mem_filter.mp hw).2]; simp
        · funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
      · intro z _; dsimp only [g]
        have hinv : Function.update (Function.update z i (!z i)) i (!(Function.update z i (!z i) i)) = z := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hinv]; by_cases h : f z = f (Function.update z i (!z i)) <;> simp [h, eq_comm]
    linarith
  have hsub : Finset.univ.filter (fun z : Fin n → Bool => (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i) ⊆
      Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i) :=
    fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩
  have hle : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i), g z ≤
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i), g z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by dsimp only [g]; split_ifs <;> norm_num)
  have hsum_g : ∑ z : Fin n → Bool, g z =
      ∑ x : Fin n → Bool, if f x = f (Function.update x i (!x i)) then (0 : ℝ) else 1 := rfl
  rw [hsum_g] at hflip_sum
  rw [show (2 : ℝ) ^ (S.card + 1) = 2 * (2 : ℝ) ^ S.card by rw [pow_succ]; ring]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ S.card by positivity]

private lemma first_cube_poincare {n w : ℕ} (hw : 1 ≤ w) (f : (Fin n → Bool) → Bool)
    (hV : 0 < varF f) (S : Finset (Fin n)) (hSw : S.card ≤ w)
    (x₀ : Fin n → Bool) (v : Bool)
    (hconst : ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x₀ i) → f y = v) :
    ∃ i ∈ S, 0 < inflCoord f i ∧ varF f / inflCoord f i ≤ (w : ℝ) * (2 : ℝ) ^ w := by
  have hfour : 4 * avg (fun y : Fin n → Bool => if f y = f (fixSubcube S x₀ y) then (0 : ℝ) else 1) ≤
      (2 : ℝ) ^ S.card * ∑ i ∈ S, inflCoord f i := by
    classical
    clear hSw hconst
    induction S using Finset.induction_on with
    | empty =>
      have hfix : ∀ y, fixSubcube ∅ x₀ y = y := fun y => by funext j; simp [fixSubcube]
      simp [hfix, avg_const]
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
      have hins : ∀ y, fixSubcube (insert i S) x₀ y = Function.update (fixSubcube S x₀ y) i (x₀ i) := by
        intro y; funext j; by_cases h : j = i
        · subst h; simp [fixSubcube]
        · simp [fixSubcube, h]
      have havg : avg (fun y : Fin n → Bool => if f y = f (fixSubcube (insert i S) x₀ y) then (0 : ℝ) else 1) ≤
          avg (fun y : Fin n → Bool =>
            (if f y = f (fixSubcube S x₀ y) then (0 : ℝ) else 1) +
            (if f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i)) then (0 : ℝ) else 1)) :=
        avg_mono fun y => by
          rw [hins y]
          by_cases h1 : f y = f (fixSubcube S x₀ y) <;>
            by_cases h2 : f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
          · rw [h1, h2]; simp
          · simp [h1, h2]
          · split_ifs <;> norm_num
          · split_ifs <;> norm_num
      rw [avg_add] at havg
      have hstep := avg_step_fixSubcube f x₀ S i hi
      have hpow : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (S.card + 1) := by
        rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ S.card by positivity]
      have hsum_nn : 0 ≤ ∑ j ∈ S, inflCoord f j :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      nlinarith [mul_le_mul_of_nonneg_right hpow hsum_nn]
  have hvar4 : varF f ≤ 4 * avg (fun y : Fin n → Bool => if f y = v then (0 : ℝ) else 1) := by
    set q := avg (fun y : Fin n → Bool => if f y = v then (0 : ℝ) else 1)
    have hf0 : fourier f ∅ = sgn v * (1 - 2 * q) := by
      rw [fourier_eq_fhat]; unfold fhat
      have h1 : ∀ y : Fin n → Bool,
          sgn (f y) * chi ∅ y = sgn v * (1 + (-2 : ℝ) * (if f y = v then (0 : ℝ) else 1)) := fun y => by
        simp only [chi, Finset.prod_empty, mul_one]
        cases f y <;> cases v <;> norm_num [sgn]
      simp_rw [h1]; rw [avg_const_mul, avg_add, avg_const, avg_const_mul]; dsimp only [q]; ring
    unfold varF; rw [hf0, mul_pow, sgn_sq_pow, one_mul]; nlinarith [sq_nonneg q]
  have hfix : ∀ y : Fin n → Bool, f (fixSubcube S x₀ y) = v := fun y =>
    hconst (fixSubcube S x₀ y) (fun i hi => by simp [fixSubcube, hi])
  simp_rw [hfix] at hfour
  have hle1 : varF f ≤ (2 : ℝ) ^ S.card * ∑ i ∈ S, inflCoord f i := by linarith
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hle1; linarith
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (inflCoord f) hSne
  have hsum_le : ∑ j ∈ S, inflCoord f j ≤ (S.card : ℝ) * inflCoord f i := by
    calc ∑ j ∈ S, inflCoord f j ≤ ∑ _j ∈ S, inflCoord f i := Finset.sum_le_sum fun j hj => himax j hj
      _ = (S.card : ℝ) * inflCoord f i := by rw [Finset.sum_const, nsmul_eq_mul]
  have hi_nn : 0 ≤ inflCoord f i := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hvar_le : varF f ≤ ((w : ℝ) * (2 : ℝ) ^ w) * inflCoord f i := by
    calc varF f ≤ (2 : ℝ) ^ S.card * ∑ j ∈ S, inflCoord f j := hle1
      _ ≤ (2 : ℝ) ^ S.card * ((S.card : ℝ) * inflCoord f i) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((S.card : ℝ) * (2 : ℝ) ^ S.card) * inflCoord f i := by ring
      _ ≤ ((w : ℝ) * (2 : ℝ) ^ w) * inflCoord f i :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hSw) (pow_le_pow_right₀ (by norm_num) hSw)
            (by positivity) (by positivity)) hi_nn
  have hi_pos : 0 < inflCoord f i := by
    by_contra hle0; push Not at hle0; rw [le_antisymm hle0 hi_nn, mul_zero] at hvar_le; linarith
  exact ⟨i, hiS, hi_pos, (div_le_iff₀ hi_pos).mpr (by linarith)⟩

/-! ### Part 3: Finner's Generalized Hölder Inequality on `{0, 1}^n` -/

private lemma two_point_multifactor_holder {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (A : Finset ι) (hAk : A.card ≤ k) (a b : ι → ℝ)
    (ha : ∀ j ∈ A, 0 ≤ a j) (hb : ∀ j ∈ A, 0 ≤ b j) :
    ((∏ j ∈ A, a j) + (∏ j ∈ A, b j)) / 2 ≤
      ∏ j ∈ A, ((a j ^ k + b j ^ k) / 2) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hzero : ∃ j ∈ A, a j = 0 ∧ b j = 0
  · obtain ⟨j₀, hj₀, ha0, hb0⟩ := hzero
    rw [Finset.prod_eq_zero hj₀ ha0, Finset.prod_eq_zero hj₀ hb0]
    simp only [add_zero, zero_div]
    exact Finset.prod_nonneg fun j hj => Real.rpow_nonneg
      (div_nonneg (add_nonneg (pow_nonneg (ha j hj) k) (pow_nonneg (hb j hj) k)) (by norm_num)) _
  · push Not at hzero
    let M : ι → ℝ := fun j => ((a j ^ k + b j ^ k) / 2) ^ ((1 : ℝ) / (k : ℝ))
    have hM_pos : ∀ j ∈ A, 0 < M j := fun j hj => by
      dsimp only [M]
      refine Real.rpow_pos_of_pos (div_pos ?_ (by norm_num)) _
      rcases eq_or_lt_of_le (ha j hj) with ha0 | hap
      · have hbp : 0 < b j := lt_of_le_of_ne (hb j hj) (Ne.symm (hzero j hj ha0.symm))
        linarith [pow_pos hbp k, pow_nonneg (ha j hj) k]
      · linarith [pow_pos hap k, pow_nonneg (hb j hj) k]
    have hMk : ∀ j ∈ A, M j ^ k = (a j ^ k + b j ^ k) / 2 := fun j hj => by
      dsimp only [M]
      have hnn : 0 ≤ (a j ^ k + b j ^ k) / 2 :=
        div_nonneg (add_nonneg (pow_nonneg (ha j hj) k) (pow_nonneg (hb j hj) k)) (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one]
    have hamgm_one : ∀ u : ι → ℝ, (∀ j ∈ A, 0 ≤ u j) →
        ∏ j ∈ A, (u j / M j) ≤ (1 / (k : ℝ)) * ∑ j ∈ A, (u j / M j) ^ k + (1 - (A.card : ℝ) / (k : ℝ)) := by
      intro u hu
      let s : Finset (Option ι) := insert none (A.map ⟨Option.some, Option.some_injective ι⟩)
      let w : Option ι → ℝ := fun o => match o with
        | none => 1 - (A.card : ℝ) / (k : ℝ)
        | some _ => 1 / (k : ℝ)
      let z : Option ι → ℝ := fun o => match o with
        | none => 1
        | some j => (u j / M j) ^ k
      have hnone : (none : Option ι) ∉ A.map ⟨Option.some, Option.some_injective ι⟩ := by simp
      have hw_nn : ∀ o ∈ s, 0 ≤ w o := fun o _ => by
        cases o with
        | none =>
          dsimp only [w]
          have h1 : (A.card : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hAk)
          linarith
        | some _ => dsimp only [w]; positivity
      have hw_sum : ∑ o ∈ s, w o = 1 := by
        dsimp only [s]
        rw [Finset.sum_insert hnone, Finset.sum_map]
        simp only [w, Function.Embedding.coeFn_mk, Finset.sum_const, nsmul_eq_mul]
        ring
      have hz_nn : ∀ o ∈ s, 0 ≤ z o := fun o ho => by
        cases o with
        | none => norm_num [z]
        | some j =>
          dsimp only [z]
          have hjA : j ∈ A := by
            rcases Finset.mem_insert.mp ho with h | h
            · cases h
            · rcases Finset.mem_map.mp h with ⟨j', hj', heq⟩
              exact Option.some.inj heq ▸ hj'
          exact pow_nonneg (div_nonneg (hu j hjA) (le_of_lt (hM_pos j hjA))) k
      have hgm := Real.geom_mean_le_arith_mean_weighted s w z hw_nn hw_sum hz_nn
      have hlhs : ∏ o ∈ s, z o ^ w o = ∏ j ∈ A, (u j / M j) := by
        dsimp only [s]
        rw [Finset.prod_insert hnone, Finset.prod_map]
        simp only [z, w, Function.Embedding.coeFn_mk, Real.one_rpow, one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hnn : 0 ≤ u j / M j := div_nonneg (hu j hj) (le_of_lt (hM_pos j hj))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one]
      have hrhs : ∑ o ∈ s, w o * z o =
          (1 / (k : ℝ)) * ∑ j ∈ A, (u j / M j) ^ k + (1 - (A.card : ℝ) / (k : ℝ)) := by
        dsimp only [s]
        rw [Finset.sum_insert hnone, Finset.sum_map]
        simp only [w, z, Function.Embedding.coeFn_mk, mul_one, ← Finset.mul_sum]
        ring
      rw [hlhs, hrhs] at hgm
      exact hgm
    have h1 := hamgm_one a ha
    have h2 := hamgm_one b hb
    have hsum_eq : (∑ j ∈ A, (a j / M j) ^ k + ∑ j ∈ A, (b j / M j) ^ k) / 2 = (A.card : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      have hterm : ∀ j ∈ A, ((a j / M j) ^ k + (b j / M j) ^ k) / 2 = 1 := fun j hj => by
        rw [div_pow, div_pow, ← add_div, div_div, mul_comm (M j ^ k) 2, ← div_div, ← hMk j hj,
          div_self (ne_of_gt (pow_pos (hM_pos j hj) k))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have havg_le : ((∏ j ∈ A, (a j / M j)) + (∏ j ∈ A, (b j / M j))) / 2 ≤ 1 := by
      have hcomb : ((∏ j ∈ A, (a j / M j)) + (∏ j ∈ A, (b j / M j))) / 2 ≤
          (1 / (k : ℝ)) * ((∑ j ∈ A, (a j / M j) ^ k + ∑ j ∈ A, (b j / M j) ^ k) / 2) +
          (1 - (A.card : ℝ) / (k : ℝ)) := by linarith
      rw [hsum_eq] at hcomb
      have he : (1 / (k : ℝ)) * (A.card : ℝ) + (1 - (A.card : ℝ) / (k : ℝ)) = 1 := by ring
      linarith
    have hMprod_pos : 0 < ∏ j ∈ A, M j := Finset.prod_pos hM_pos
    have hmul := mul_le_mul_of_nonneg_right havg_le (le_of_lt hMprod_pos)
    have hpa : (∏ j ∈ A, (a j / M j)) * (∏ j ∈ A, M j) = ∏ j ∈ A, a j := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj => div_mul_cancel₀ (a j) (ne_of_gt (hM_pos j hj))
    have hpb : (∏ j ∈ A, (b j / M j)) * (∏ j ∈ A, M j) = ∏ j ∈ A, b j := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj => div_mul_cancel₀ (b j) (ne_of_gt (hM_pos j hj))
    have hlhs : ((∏ j ∈ A, (a j / M j)) + (∏ j ∈ A, (b j / M j))) / 2 * (∏ j ∈ A, M j) =
        ((∏ j ∈ A, a j) + (∏ j ∈ A, b j)) / 2 := by
      rw [div_mul_eq_mul_div, add_mul, hpa, hpb]
    rw [hlhs, one_mul] at hmul
    exact hmul

private lemma finner_cube :
    ∀ {n m k : ℕ}, 1 ≤ k → ∀ (terms : Fin m → Finset (Fin n))
      (g : Fin m → (Fin n → Bool) → ℝ),
      (∀ j x, 0 ≤ g j x) →
      (∀ j, DependsOn (terms j) (g j)) →
      (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k) →
      avg (fun x => ∏ j : Fin m, g j x) ≤
        ∏ j : Fin m, (avg (fun x => g j x ^ k)) ^ ((1 : ℝ) / (k : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro m k hk terms g hnn _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have havg0 : ∀ h : (Fin 0 → Bool) → ℝ, avg h = h Fin.elim0 := fun h => by
      unfold avg
      rw [pow_zero, div_one, Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun x hx => absurd (Subsingleton.elim x _) hx)]
    rw [havg0]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    rw [havg0, ← Real.rpow_natCast, ← Real.rpow_mul (hnn j Fin.elim0),
      mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one]
  | succ n' ih =>
    intro m k hk terms g hnn hdep hread
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    let A : Finset (Fin m) := Finset.univ.filter (fun j => (0 : Fin (n' + 1)) ∈ terms j)
    let B : Finset (Fin m) := Finset.univ.filter (fun j => (0 : Fin (n' + 1)) ∉ terms j)
    let terms' : Fin m → Finset (Fin n') := fun j =>
      Finset.univ.filter (fun i : Fin n' => (0 : Fin (n' + 1)).succAbove i ∈ terms j)
    let G : Fin m → (Fin n' → Bool) → ℝ := fun j y =>
      ((g j ((0 : Fin (n' + 1)).insertNth false y) ^ k +
        g j ((0 : Fin (n' + 1)).insertNth true y) ^ k) / 2) ^ ((1 : ℝ) / (k : ℝ))
    have hG_nn : ∀ j y, 0 ≤ G j y := fun j y =>
      Real.rpow_nonneg (div_nonneg (add_nonneg (pow_nonneg (hnn j _) k) (pow_nonneg (hnn j _) k)) (by norm_num)) _
    have hG_dep : ∀ j, DependsOn (terms' j) (G j) := fun j y₁ y₂ hy => by
      dsimp only [G]
      have hfalse : g j ((0 : Fin (n' + 1)).insertNth false y₁) = g j ((0 : Fin (n' + 1)).insertNth false y₂) :=
        hdep j _ _ fun i hi => by
          revert hi
          refine Fin.succAboveCases (0 : Fin (n' + 1)) (fun _ => by
            rw [Fin.insertNth_apply_same (α := fun _ => Bool), Fin.insertNth_apply_same (α := fun _ => Bool)])
            (fun r hr => by
              rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
                Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
              exact hy r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)) i
      have htrue : g j ((0 : Fin (n' + 1)).insertNth true y₁) = g j ((0 : Fin (n' + 1)).insertNth true y₂) :=
        hdep j _ _ fun i hi => by
          revert hi
          refine Fin.succAboveCases (0 : Fin (n' + 1)) (fun _ => by
            rw [Fin.insertNth_apply_same (α := fun _ => Bool), Fin.insertNth_apply_same (α := fun _ => Bool)])
            (fun r hr => by
              rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
                Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
              exact hy r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)) i
      rw [hfalse, htrue]
    have hread' : ∀ i : Fin n', (Finset.univ.filter (fun j : Fin m => i ∈ terms' j)).card ≤ k := fun i => by
      have heq : Finset.univ.filter (fun j : Fin m => i ∈ terms' j) =
          Finset.univ.filter (fun j : Fin m => (0 : Fin (n' + 1)).succAbove i ∈ terms j) := by
        ext j; simp only [terms', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]; exact hread ((0 : Fin (n' + 1)).succAbove i)
    have hstep : avg (fun x => ∏ j : Fin m, g j x) ≤ avg (fun y => ∏ j : Fin m, G j y) := by
      rw [avg_insertNth 0]
      have hrew : (avg (fun y : Fin n' → Bool => ∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth false y)) +
          avg (fun y : Fin n' → Bool => ∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth true y))) / 2 =
          avg (fun y : Fin n' → Bool =>
            ((∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth false y)) +
             (∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth true y))) / 2) := by
        have e : (fun y : Fin n' → Bool =>
            ((∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth false y)) +
             (∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth true y))) / 2) =
            fun y => (1 / 2 : ℝ) * (∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth false y)) +
              (1 / 2 : ℝ) * (∏ j : Fin m, g j ((0 : Fin (n' + 1)).insertNth true y)) := by funext y; ring
        rw [e, avg_add, avg_const_mul, avg_const_mul]; ring
      rw [hrew]
      refine avg_mono fun y => ?_
      have hpart : ∀ h : Fin m → ℝ, ∏ j : Fin m, h j = (∏ j ∈ A, h j) * (∏ j ∈ B, h j) := fun h => by
        exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => (0 : Fin (n' + 1)) ∈ terms j) h).symm
      have hB_eq : ∀ j ∈ B, g j ((0 : Fin (n' + 1)).insertNth true y) =
          g j ((0 : Fin (n' + 1)).insertNth false y) := fun j hj => by
        have h0 : (0 : Fin (n' + 1)) ∉ terms j := (Finset.mem_filter.mp hj).2
        refine hdep j _ _ fun i hi => ?_
        revert hi
        refine Fin.succAboveCases (0 : Fin (n' + 1)) (fun h => absurd h h0)
          (fun r _ => by
            rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
              Fin.insertNth_apply_succAbove (α := fun _ => Bool)]) i
      have hG_B : ∀ j ∈ B, G j y = g j ((0 : Fin (n' + 1)).insertNth false y) := fun j hj => by
        dsimp only [G]; rw [hB_eq j hj]
        have h2 : (g j ((0 : Fin (n' + 1)).insertNth false y) ^ k +
            g j ((0 : Fin (n' + 1)).insertNth false y) ^ k) / 2 =
            g j ((0 : Fin (n' + 1)).insertNth false y) ^ k := by ring
        rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (hnn j _),
          mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one]
      rw [hpart (fun j => g j ((0 : Fin (n' + 1)).insertNth false y)),
        hpart (fun j => g j ((0 : Fin (n' + 1)).insertNth true y)), hpart (fun j => G j y),
        Finset.prod_congr rfl (fun j hj => hB_eq j hj), Finset.prod_congr rfl hG_B]
      have hB_nn : 0 ≤ ∏ j ∈ B, g j ((0 : Fin (n' + 1)).insertNth false y) :=
        Finset.prod_nonneg fun j _ => hnn j _
      have hhol := two_point_multifactor_holder hk A (hread 0)
        (fun j => g j ((0 : Fin (n' + 1)).insertNth false y))
        (fun j => g j ((0 : Fin (n' + 1)).insertNth true y))
        (fun j _ => hnn j _) (fun j _ => hnn j _)
      have hmul := mul_le_mul_of_nonneg_right hhol hB_nn
      calc ((∏ j ∈ A, g j ((0 : Fin (n' + 1)).insertNth false y)) *
              (∏ j ∈ B, g j ((0 : Fin (n' + 1)).insertNth false y)) +
            (∏ j ∈ A, g j ((0 : Fin (n' + 1)).insertNth true y)) *
              (∏ j ∈ B, g j ((0 : Fin (n' + 1)).insertNth false y))) / 2
          = ((∏ j ∈ A, g j ((0 : Fin (n' + 1)).insertNth false y)) +
             (∏ j ∈ A, g j ((0 : Fin (n' + 1)).insertNth true y))) / 2 *
              (∏ j ∈ B, g j ((0 : Fin (n' + 1)).insertNth false y)) := by ring
        _ ≤ (∏ j ∈ A, G j y) * (∏ j ∈ B, g j ((0 : Fin (n' + 1)).insertNth false y)) := hmul
    have hih := ih hk terms' G hG_nn hG_dep hread'
    have hGk : ∀ j : Fin m, avg (fun y => G j y ^ k) = avg (fun x => g j x ^ k) := fun j => by
      rw [avg_insertNth 0]
      have hpt : ∀ y : Fin n' → Bool, G j y ^ k =
          (g j ((0 : Fin (n' + 1)).insertNth false y) ^ k +
           g j ((0 : Fin (n' + 1)).insertNth true y) ^ k) / 2 := fun y => by
        dsimp only [G]
        have hnn_y : 0 ≤ (g j ((0 : Fin (n' + 1)).insertNth false y) ^ k +
            g j ((0 : Fin (n' + 1)).insertNth true y) ^ k) / 2 :=
          div_nonneg (add_nonneg (pow_nonneg (hnn j _) k) (pow_nonneg (hnn j _) k)) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_y, one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one]
      simp_rw [hpt]
      have e : (fun y : Fin n' → Bool =>
          (g j ((0 : Fin (n' + 1)).insertNth false y) ^ k +
           g j ((0 : Fin (n' + 1)).insertNth true y) ^ k) / 2) =
          fun y => (1 / 2 : ℝ) * (g j ((0 : Fin (n' + 1)).insertNth false y) ^ k) +
            (1 / 2 : ℝ) * (g j ((0 : Fin (n' + 1)).insertNth true y) ^ k) := by funext y; ring
      rw [e, avg_add, avg_const_mul, avg_const_mul]; ring
    simp_rw [hGk] at hih
    exact le_trans hstep hih

/-! ### Part 4: Exact Set-Cover Fourier Bound & Hölder–Swap MGF (`p = 7 / 4`) -/

private noncomputable def termInd {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Bool)
    (x : Fin n → Bool) : ℝ :=
  if ∀ i ∈ S, x i = p i then 1 else 0

private lemma avg_termInd {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Bool) :
    avg (termInd S p) = (1 / 2 : ℝ) ^ S.card := by
  have hprod : ∀ x : Fin n → Bool,
      termInd S p x = ∏ i : Fin n, (if i ∈ S then (if x i = p i then (1 : ℝ) else 0) else 1) := by
    intro x
    unfold termInd
    by_cases h : ∀ i ∈ S, x i = p i
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos (h i hi)]
      · rw [if_neg hi]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hiS, hne⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_pos hiS, if_neg hne]
  unfold avg
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then (if b = p i then (1 : ℝ) else 0) else 1)]
  have hsum_b : ∀ i : Fin n,
      ∑ b : Bool, (if i ∈ S then (if b = p i then (1 : ℝ) else 0) else 1) =
      if i ∈ S then (1 : ℝ) else 2 := fun i => by
    split_ifs <;> cases p i <;> norm_num
  simp_rw [hsum_b]
  have hnum : ∏ i : Fin n, (if i ∈ S then (1 : ℝ) else 2) = (2 : ℝ) ^ (n - S.card) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have heq : Finset.univ.filter (fun i : Fin n => i ∉ S) = Finset.univ \ S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hnum, one_div, inv_pow, ← one_div ((2 : ℝ) ^ S.card)]
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpow : (2 : ℝ) ^ (n - S.card) * (2 : ℝ) ^ S.card = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, hpow]

private lemma finner_dnf_mu {n m k : ℕ} (hk : 1 ≤ k) (terms : Fin m → Finset (Fin n))
    (pol : Fin m → Fin n → Bool) (f : (Fin n → Bool) → Bool)
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (hf : ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i) :
    avg (fun x => if f x then (0 : ℝ) else 1) ≤
      Real.exp (-(∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let g : Fin m → (Fin n → Bool) → ℝ := fun j x => 1 - termInd (terms j) (pol j) x
  have hprod_eq : ∀ x : Fin n → Bool,
      (if f x then (0 : ℝ) else 1) = ∏ j : Fin m, g j x := fun x => by
    by_cases hfx : f x = true
    · rw [if_pos hfx]
      obtain ⟨j, hj⟩ := (hf x).mp hfx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      dsimp only [g, termInd]; rw [if_pos hj]; norm_num
    · have hff : f x = false := by cases h : f x <;> simp_all
      rw [if_neg hfx]
      symm
      refine Finset.prod_eq_one fun j _ => ?_
      have hnot : ¬ ∀ i ∈ terms j, x i = pol j i := fun hall => hfx ((hf x).mpr ⟨j, hall⟩)
      dsimp only [g, termInd]; rw [if_neg hnot]; norm_num
  simp_rw [hprod_eq]
  have hg_nn : ∀ j x, 0 ≤ g j x := fun j x => by dsimp only [g, termInd]; split_ifs <;> norm_num
  have hg_dep : ∀ j, DependsOn (terms j) (g j) := fun j x y hxy => by
    dsimp only [g, termInd]
    have hiff : (∀ i ∈ terms j, x i = pol j i) ↔ (∀ i ∈ terms j, y i = pol j i) :=
      ⟨fun h i hi => hxy i hi ▸ h i hi, fun h i hi => (hxy i hi).symm ▸ h i hi⟩
    by_cases h : ∀ i ∈ terms j, x i = pol j i
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun hy => h (hiff.mpr hy))]
  have hfin := finner_cube hk terms g hg_nn hg_dep hread
  have hgk : ∀ j x, g j x ^ k = g j x := fun j x => by
    dsimp only [g, termInd]; split_ifs
    · simp [zero_pow (Nat.ne_of_gt hk)]
    · simp
  simp_rw [hgk] at hfin
  have havg_g : ∀ j : Fin m, avg (g j) = 1 - (1 / 2 : ℝ) ^ (terms j).card := fun j => by
    dsimp only [g]
    have e : (fun x => 1 - termInd (terms j) (pol j) x) =
        fun x => (1 : ℝ) + (-1 : ℝ) * termInd (terms j) (pol j) x := by funext x; ring
    rw [e, avg_add, avg_const, avg_const_mul, avg_termInd]; ring
  simp_rw [havg_g] at hfin
  have hexp_le : ∀ j : Fin m,
      (1 - (1 / 2 : ℝ) ^ (terms j).card) ^ ((1 : ℝ) / (k : ℝ)) ≤
        Real.exp (-((1 / 2 : ℝ) ^ (terms j).card) / (k : ℝ)) := fun j => by
    have h1 : 1 - (1 / 2 : ℝ) ^ (terms j).card ≤ Real.exp (-((1 / 2 : ℝ) ^ (terms j).card)) := by
      linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ (terms j).card))]
    have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (terms j).card := by
      have hpow : (1 / 2 : ℝ) ^ (terms j).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc (1 - (1 / 2 : ℝ) ^ (terms j).card) ^ ((1 : ℝ) / (k : ℝ))
        ≤ (Real.exp (-((1 / 2 : ℝ) ^ (terms j).card))) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow hnn h1 (by positivity)
      _ = Real.exp (-((1 / 2 : ℝ) ^ (terms j).card) * ((1 : ℝ) / (k : ℝ))) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (-((1 / 2 : ℝ) ^ (terms j).card) / (k : ℝ)) := by congr 1; ring
  calc avg (fun x => ∏ j : Fin m, g j x)
      ≤ ∏ j : Fin m, (1 - (1 / 2 : ℝ) ^ (terms j).card) ^ ((1 : ℝ) / (k : ℝ)) := hfin
    _ ≤ ∏ j : Fin m, Real.exp (-((1 / 2 : ℝ) ^ (terms j).card) / (k : ℝ)) :=
        Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (by
          have : (1 / 2 : ℝ) ^ (terms j).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith) _)
          (fun j _ => hexp_le j)
    _ = Real.exp (∑ j : Fin m, -((1 / 2 : ℝ) ^ (terms j).card) / (k : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card) / (k : ℝ)) := by
        congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib]

private lemma avg_prod_termInd_le {n m : ℕ} (terms : Fin m → Finset (Fin n))
    (pol : Fin m → Fin n → Bool) (A : Finset (Fin m)) :
    avg (fun x => ∏ j ∈ A, termInd (terms j) (pol j) x) ≤ (1 / 2 : ℝ) ^ (A.biUnion terms).card := by
  classical
  let v : Fin n → Bool := fun i =>
    if h : ∃ j ∈ A, i ∈ terms j then pol (Classical.choose h) i else false
  have hle : ∀ x : Fin n → Bool,
      ∏ j ∈ A, termInd (terms j) (pol j) x ≤ termInd (A.biUnion terms) v x := fun x => by
    by_cases hsat : ∀ j ∈ A, ∀ i ∈ terms j, x i = pol j i
    · have hv : ∀ i ∈ A.biUnion terms, x i = v i := by
        intro i hi
        have hex : ∃ j ∈ A, i ∈ terms j := Finset.mem_biUnion.mp hi
        dsimp only [v]
        rw [dif_pos hex]
        exact hsat (Classical.choose hex) (Classical.choose_spec hex).1 i (Classical.choose_spec hex).2
      have hl : ∏ j ∈ A, termInd (terms j) (pol j) x = 1 :=
        Finset.prod_eq_one fun j hj => by unfold termInd; rw [if_pos (hsat j hj)]
      rw [hl]; unfold termInd; rw [if_pos hv]
    · push Not at hsat
      obtain ⟨j, hjA, i, hi, hne⟩ := hsat
      have hl : ∏ j' ∈ A, termInd (terms j') (pol j') x = 0 :=
        Finset.prod_eq_zero hjA (by unfold termInd; rw [if_neg (fun h => hne (h i hi))])
      rw [hl]; unfold termInd; split_ifs <;> norm_num
  calc avg (fun x => ∏ j ∈ A, termInd (terms j) (pol j) x)
      ≤ avg (termInd (A.biUnion terms) v) := avg_mono hle
    _ = (1 / 2 : ℝ) ^ (A.biUnion terms).card := avg_termInd _ _

private lemma abs_fhat_h_le_setcover {n m : ℕ} (terms : Fin m → Finset (Fin n))
    (pol : Fin m → Fin n → Bool) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i)
    (S : Finset (Fin n)) :
    |fhat (fun x => if f x then (0 : ℝ) else 1) S| ≤
      ∑ A ∈ (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).powerset.filter
        (fun A => S ⊆ A.biUnion terms), (1 / 2 : ℝ) ^ (A.biUnion terms).card := by
  let NS : Finset (Fin m) := Finset.univ.filter (fun j => ¬ Disjoint (terms j) S)
  let NSc : Finset (Fin m) := Finset.univ.filter (fun j => Disjoint (terms j) S)
  let hS : (Fin n → Bool) → ℝ := fun x => ∏ j ∈ NS, (1 - termInd (terms j) (pol j) x)
  let hSc : (Fin n → Bool) → ℝ := fun x => ∏ j ∈ NSc, (1 - termInd (terms j) (pol j) x)
  have hfactor : ∀ x : Fin n → Bool, (if f x then (0 : ℝ) else 1) = hS x * hSc x := fun x => by
    have hprod : (if f x then (0 : ℝ) else 1) = ∏ j : Fin m, (1 - termInd (terms j) (pol j) x) := by
      by_cases hfx : f x = true
      · rw [if_pos hfx]; obtain ⟨j, hj⟩ := (hf x).mp hfx
        symm; exact Finset.prod_eq_zero (Finset.mem_univ j) (by unfold termInd; rw [if_pos hj]; norm_num)
      · rw [if_neg hfx]; symm; refine Finset.prod_eq_one fun j _ => ?_
        unfold termInd; rw [if_neg (fun hall => hfx ((hf x).mpr ⟨j, hall⟩))]; norm_num
    rw [hprod]
    dsimp only [hS, hSc, NS, NSc]
    have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin m => ¬ Disjoint (terms j) S) (fun j => 1 - termInd (terms j) (pol j) x)).symm
    simpa only [not_not] using hpart
  have hexpand : ∀ x : Fin n → Bool,
      hS x = ∑ A ∈ NS.powerset, (-1 : ℝ) ^ A.card * ∏ j ∈ A, termInd (terms j) (pol j) x := fun x => by
    dsimp only [hS]
    have h1 : ∏ j ∈ NS, (1 - termInd (terms j) (pol j) x) =
        ∏ j ∈ NS, ((-termInd (terms j) (pol j) x) + 1) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
  have hfhat_eq : fhat (fun x => if f x then (0 : ℝ) else 1) S =
      ∑ A ∈ NS.powerset, (-1 : ℝ) ^ A.card *
        avg (fun x => (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x) := by
    unfold fhat
    have hrew : (fun x => (if f x then (0 : ℝ) else 1) * chi S x) =
        fun x => ∑ A ∈ NS.powerset, (-1 : ℝ) ^ A.card *
          ((∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x) := by
      funext x; rw [hfactor x, hexpand x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => by ring
    rw [hrew, avg_sum]
    refine Finset.sum_congr rfl fun A _ => avg_const_mul _ _
  have hzero_uncov : ∀ A ∈ NS.powerset, ¬ S ⊆ A.biUnion terms →
      avg (fun x => (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x) = 0 := by
    intro A _ hnot
    have hex : ∃ i ∈ S, i ∉ A.biUnion terms := by by_contra h; push Not at h; exact hnot h
    obtain ⟨i, hiS, hiU⟩ := hex
    have hinv : ∑ x : Fin n → Bool, (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x =
        -(∑ x : Fin n → Bool, (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x) := by
      let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x => Function.update x i (!x i)
          invFun := fun x => Function.update x i (!x i)
          left_inv := fun x => by funext r; by_cases hr : r = i
                                  · subst hr; simp
                                  · simp [hr]
          right_inv := fun x => by funext r; by_cases hr : r = i
                                   · subst hr; simp
                                   · simp [hr] }
      conv_lhs => rw [← Equiv.sum_comp e (fun x => (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hTA : ∏ j ∈ A, termInd (terms j) (pol j) (e x) = ∏ j ∈ A, termInd (terms j) (pol j) x := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hi_not : i ∉ terms j := fun h => hiU (Finset.mem_biUnion.mpr ⟨j, hj, h⟩)
        unfold termInd
        have hiff : (∀ r ∈ terms j, e x r = pol j r) ↔ (∀ r ∈ terms j, x r = pol j r) := by
          refine ⟨fun h r hr => ?_, fun h r hr => ?_⟩
          · have hne : r ≠ i := fun heq => hi_not (heq ▸ hr)
            simpa [e, hne] using h r hr
          · have hne : r ≠ i := fun heq => hi_not (heq ▸ hr)
            simpa [e, hne] using h r hr
        by_cases h : ∀ r ∈ terms j, x r = pol j r
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun he => h (hiff.mp he)), if_neg h]
      have hSc_eq : hSc (e x) = hSc x := by
        dsimp only [hSc]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hd := (Finset.mem_filter.mp hj).2
        have hi_not : i ∉ terms j := Finset.disjoint_right.mp hd hiS
        unfold termInd
        have hiff : (∀ r ∈ terms j, e x r = pol j r) ↔ (∀ r ∈ terms j, x r = pol j r) := by
          refine ⟨fun h r hr => ?_, fun h r hr => ?_⟩
          · have hne : r ≠ i := fun heq => hi_not (heq ▸ hr)
            simpa [e, hne] using h r hr
          · have hne : r ≠ i := fun heq => hi_not (heq ▸ hr)
            simpa [e, hne] using h r hr
        by_cases h : ∀ r ∈ terms j, x r = pol j r
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun he => h (hiff.mp he)), if_neg h]
      have hchi : chi S (e x) = -chi S x := by
        unfold chi
        rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase S _ hiS]
        have hrest : ∏ r ∈ S.erase i, sgn (e x r) = ∏ r ∈ S.erase i, sgn (x r) :=
          Finset.prod_congr rfl fun r hr => by simp [e, Finset.ne_of_mem_erase hr]
        rw [hrest, show sgn (e x i) = -sgn (x i) by simp [e, sgn_not]]; ring
      rw [hTA, hSc_eq, hchi]; ring
    unfold avg; rw [show ∑ x : Fin n → Bool, (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x = 0 by linarith, zero_div]
  have hcov_eq : fhat (fun x => if f x then (0 : ℝ) else 1) S =
      ∑ A ∈ NS.powerset.filter (fun A => S ⊆ A.biUnion terms),
        (-1 : ℝ) ^ A.card * avg (fun x => (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x) := by
    rw [hfhat_eq]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun A hA hnot => ?_
    have hnc : ¬ S ⊆ A.biUnion terms := fun h => hnot (Finset.mem_filter.mpr ⟨hA, h⟩)
    rw [hzero_uncov A hA hnc, mul_zero]
  rw [hcov_eq]
  calc |∑ A ∈ NS.powerset.filter (fun A => S ⊆ A.biUnion terms),
        (-1 : ℝ) ^ A.card * avg (fun x => (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x)|
      ≤ ∑ A ∈ NS.powerset.filter (fun A => S ⊆ A.biUnion terms),
          |(-1 : ℝ) ^ A.card * avg (fun x => (∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ NS.powerset.filter (fun A => S ⊆ A.biUnion terms), (1 / 2 : ℝ) ^ (A.biUnion terms).card := by
        refine Finset.sum_le_sum fun A _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hpt : ∀ x : Fin n → Bool,
            |(∏ j ∈ A, termInd (terms j) (pol j) x) * hSc x * chi S x| ≤
              ∏ j ∈ A, termInd (terms j) (pol j) x := fun x => by
          have hT_nn : 0 ≤ ∏ j ∈ A, termInd (terms j) (pol j) x :=
            Finset.prod_nonneg fun j _ => by unfold termInd; split_ifs <;> norm_num
          have hSc_le : |hSc x| ≤ 1 := by
            dsimp only [hSc]
            rw [Finset.abs_prod]
            refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => ?_
            unfold termInd; split_ifs <;> norm_num
          have hchi_eq : |chi S x| = 1 := by
            unfold chi; rw [Finset.abs_prod]
            exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [sgn]
          rw [abs_mul, abs_mul, abs_of_nonneg hT_nn, hchi_eq, mul_one]
          exact mul_le_of_le_one_right hT_nn hSc_le
        exact le_trans (abs_avg_le _) (le_trans (avg_mono hpt) (avg_prod_termInd_le terms pol A))

private lemma sum_rpow_seven_quarters {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    (∑ x ∈ s, a x) ^ ((7 : ℝ) / 4) ≤
      (s.card : ℝ) ^ ((3 : ℝ) / 4) * ∑ x ∈ s, a x ^ ((7 : ℝ) / 4) := by
  by_cases hs : s.Nonempty
  · set S := ∑ x ∈ s, a x ^ ((7 : ℝ) / 4)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x hx => Real.rpow_nonneg (ha x hx) _
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hall : ∀ x ∈ s, a x = 0 := fun x hx => by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => Real.rpow_nonneg (ha y hy) _).mp hS0.symm x hx
        by_contra hne
        exact absurd h1 (ne_of_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha x hx) (Ne.symm hne)) _))
      rw [Finset.sum_eq_zero hall, ← hS0, mul_zero, Real.zero_rpow (by norm_num)]
    · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
      have hpt : ∀ x ∈ s,
          (a x ^ ((7 : ℝ) / 4) / S) ^ ((4 : ℝ) / 7) * (1 / (s.card : ℝ)) ^ ((3 : ℝ) / 7) ≤
            (4 / 7 : ℝ) * (a x ^ ((7 : ℝ) / 4) / S) + (3 / 7 : ℝ) * (1 / (s.card : ℝ)) := fun x hx =>
        Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
          (div_nonneg (Real.rpow_nonneg (ha x hx) _) (le_of_lt hS_pos)) (by positivity) (by norm_num)
      have hsum := Finset.sum_le_sum hpt
      have hrhs : ∑ x ∈ s, ((4 / 7 : ℝ) * (a x ^ ((7 : ℝ) / 4) / S) + (3 / 7 : ℝ) * (1 / (s.card : ℝ))) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt hS_pos),
          Finset.sum_const, nsmul_eq_mul]
        field_simp [ne_of_gt hcard_pos]; ring
      rw [hrhs] at hsum
      have hlhs : ∑ x ∈ s, (a x ^ ((7 : ℝ) / 4) / S) ^ ((4 : ℝ) / 7) * (1 / (s.card : ℝ)) ^ ((3 : ℝ) / 7) =
          (∑ x ∈ s, a x) / (S ^ ((4 : ℝ) / 7) * (s.card : ℝ) ^ ((3 : ℝ) / 7)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Real.div_rpow (Real.rpow_nonneg (ha x hx) _) (le_of_lt hS_pos),
          ← Real.rpow_mul (ha x hx), show ((7 : ℝ) / 4) * ((4 : ℝ) / 7) = 1 by norm_num, Real.rpow_one,
          Real.div_rpow (by norm_num) (le_of_lt hcard_pos), Real.one_rpow, div_mul_div_comm, mul_one]
      rw [hlhs, div_le_one (mul_pos (Real.rpow_pos_of_pos hS_pos _) (Real.rpow_pos_of_pos hcard_pos _))] at hsum
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg ha) hsum (by norm_num : (0 : ℝ) ≤ 7 / 4)
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hS_pos) _) (Real.rpow_nonneg (le_of_lt hcard_pos) _),
        ← Real.rpow_mul (le_of_lt hS_pos), ← Real.rpow_mul (le_of_lt hcard_pos),
        show ((4 : ℝ) / 7) * ((7 : ℝ) / 4) = 1 by norm_num,
        show ((3 : ℝ) / 7) * ((7 : ℝ) / 4) = 3 / 4 by norm_num, Real.rpow_one, mul_comm] at hpow
      exact hpow
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp

private lemma mgf_holder_swap {n m k : ℕ} (terms : Fin m → Finset (Fin n))
    (pol : Fin m → Fin n → Bool) (f : (Fin n → Bool) → Bool)
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (hf : ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i) :
    ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      4 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
        (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)) := by
  -- For S ≠ ∅, fourier f S = 2 * fhat h S, so |fourier f S|^{7/4} ≤ 4 * |fhat h S|^{7/4}
  have hf_eq_2h : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      fourier f S = 2 * fhat (fun x => if f x then (0 : ℝ) else 1) S := fun S hS => by
    rw [fourier_eq_fhat]; unfold fhat
    have hs : ∀ x : Fin n → Bool, sgn (f x) * chi S x =
        (2 : ℝ) * ((if f x then (0 : ℝ) else 1) * chi S x) + (-1 : ℝ) * chi S x := fun x => by
      cases f x
      · simp [sgn]; ring
      · simp [sgn]
    simp_rw [hs]; rw [avg_add, avg_const_mul, avg_const_mul, avg_chi, if_neg (Finset.ne_of_mem_erase hS)]
    ring
  have h2_74 : (2 : ℝ) ^ ((7 : ℝ) / 4) ≤ 4 := by
    calc (2 : ℝ) ^ ((7 : ℝ) / 4) ≤ (2 : ℝ) ^ ((2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  -- Double counting |N(S)| ≤ k * |S|:
  have hNS_card : ∀ S : Finset (Fin n),
      (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).card ≤ k * S.card := fun S => by
    have h1 : (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).card ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S), (terms j ∩ S).card := by
      have hge : ∀ j ∈ Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S),
          1 ≤ (terms j ∩ S).card := fun j hj => by
        have hnd := (Finset.mem_filter.mp hj).2
        have hne : (terms j ∩ S).Nonempty := Finset.not_disjoint_iff.mp hnd |> fun ⟨i, hi1, hi2⟩ =>
          ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
        exact Finset.card_pos.mpr hne
      calc (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).card
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hge
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S), (terms j ∩ S).card ≤
        ∑ j : Fin m, ∑ i ∈ S, if i ∈ terms j then 1 else 0 := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S), (terms j ∩ S).card
          ≤ ∑ j : Fin m, (terms j ∩ S).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ∑ j : Fin m, ∑ i ∈ S, if i ∈ terms j then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext i; simp [and_comm]
    rw [Finset.sum_comm] at h2
    have h3 : ∑ i ∈ S, ∑ j : Fin m, (if i ∈ terms j then 1 else 0) ≤ k * S.card := by
      have hle : ∀ i ∈ S, ∑ j : Fin m, (if i ∈ terms j then 1 else 0) ≤ k := fun i _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact hread i
      calc ∑ i ∈ S, ∑ j : Fin m, (if i ∈ terms j then 1 else 0)
          ≤ ∑ _i ∈ S, k := Finset.sum_le_sum hle
        _ = k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Pointwise bound on each S ≠ ∅:
  have hS_pt : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      4 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
        if S ⊆ A.biUnion terms then
          (1 / 4 : ℝ) ^ S.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))
        else 0 := by
    intro S hS
    have hSne := Finset.ne_of_mem_erase hS
    rw [hf_eq_2h S hS, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.mul_rpow (by norm_num) (abs_nonneg _)]
    have hcov := abs_fhat_h_le_setcover terms pol f hf S
    set CS := (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).powerset.filter
      (fun A => S ⊆ A.biUnion terms)
    have hhol := sum_rpow_seven_quarters CS (fun A => (1 / 2 : ℝ) ^ (A.biUnion terms).card)
      (fun _ _ => by positivity)
    have hpow_cov : |fhat (fun x => if f x then (0 : ℝ) else 1) S| ^ ((7 : ℝ) / 4) ≤
        (CS.card : ℝ) ^ ((3 : ℝ) / 4) *
          ∑ A ∈ CS, ((1 / 2 : ℝ) ^ (A.biUnion terms).card) ^ ((7 : ℝ) / 4) :=
      le_trans (Real.rpow_le_rpow (abs_nonneg _) hcov (by norm_num)) hhol
    have hCS_card : (CS.card : ℝ) ≤ (2 : ℝ) ^ (k * S.card) := by
      have hc1 : CS.card ≤ (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).powerset.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_powerset] at hc1
      have hc2 : 2 ^ (Finset.univ.filter (fun j : Fin m => ¬ Disjoint (terms j) S)).card ≤ 2 ^ (k * S.card) :=
        Nat.pow_le_pow_right (by norm_num) (hNS_card S)
      exact_mod_cast le_trans hc1 hc2
    have hCS_rpow : (CS.card : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (((3 : ℝ) / 4) * ((k : ℝ) * (S.card : ℝ))) := by
      calc (CS.card : ℝ) ^ ((3 : ℝ) / 4)
          ≤ ((2 : ℝ) ^ (k * S.card)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (Nat.cast_nonneg _) hCS_card (by norm_num)
        _ = (2 : ℝ) ^ (((3 : ℝ) / 4) * ((k : ℝ) * (S.card : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; congr 1; ring
    have hq_cancel : (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) *
        (2 : ℝ) ^ (((3 : ℝ) / 4) * ((k : ℝ) * (S.card : ℝ))) = (1 / 4 : ℝ) ^ S.card := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : -(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ) + ((3 : ℝ) / 4) * ((k : ℝ) * (S.card : ℝ)) =
          (-2 : ℝ) * (S.card : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      congr 1; norm_num
    have hterm_pow : ∀ A : Finset (Fin m),
        ((1 / 2 : ℝ) ^ (A.biUnion terms).card) ^ ((7 : ℝ) / 4) =
          (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)) := fun A => by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hCS_sub : CS ⊆ (Finset.univ : Finset (Fin m)).powerset.erase ∅ := by
      intro A hA
      have hAcov := (Finset.mem_filter.mp hA).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ A)⟩
      intro hAe; subst hAe; simp at hAcov; exact hSne hAcov
    have hsum_CS : ∑ A ∈ CS, (1 / 4 : ℝ) ^ S.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)) ≤
        ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
          if S ⊆ A.biUnion terms then
            (1 / 4 : ℝ) ^ S.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro A hA
      exact Finset.mem_filter.mpr ⟨hCS_sub hA, (Finset.mem_filter.mp hA).2⟩
    have hstep1 : (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) *
        ((2 : ℝ) ^ ((7 : ℝ) / 4) * |fhat (fun x => if f x then (0 : ℝ) else 1) S| ^ ((7 : ℝ) / 4)) ≤
        4 * ((1 / 4 : ℝ) ^ S.card * ∑ A ∈ CS, (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))) := by
      calc (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) *
            ((2 : ℝ) ^ ((7 : ℝ) / 4) * |fhat (fun x => if f x then (0 : ℝ) else 1) S| ^ ((7 : ℝ) / 4))
          ≤ (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) *
              (4 * ((2 : ℝ) ^ (((3 : ℝ) / 4) * ((k : ℝ) * (S.card : ℝ))) *
                ∑ A ∈ CS, (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul h2_74 ?_ (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
            simp_rw [hterm_pow] at hpow_cov
            exact le_trans hpow_cov (mul_le_mul_of_nonneg_right hCS_rpow
              (Finset.sum_nonneg fun _ _ => by positivity))
        _ = 4 * (((2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) *
              (2 : ℝ) ^ (((3 : ℝ) / 4) * ((k : ℝ) * (S.card : ℝ)))) *
              ∑ A ∈ CS, (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))) := by ring
        _ = 4 * ((1 / 4 : ℝ) ^ S.card * ∑ A ∈ CS, (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))) := by
            rw [hq_cancel]
    rw [Finset.mul_sum] at hstep1
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsum_CS (by norm_num))
  -- Sum over S ≠ ∅ and swap sums:
  calc ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4)
      ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          4 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
            if S ⊆ A.biUnion terms then
              (1 / 4 : ℝ) ^ S.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))
            else 0 := Finset.sum_le_sum hS_pt
    _ = 4 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
          (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            if S ⊆ A.biUnion terms then (1 / 4 : ℝ) ^ S.card else 0) *
          (2 : ℝ) ^ (-(7 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ ≤ 4 * ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
          (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by norm_num)
        set U := A.biUnion terms
        have hbin : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            (if S ⊆ U then (1 / 4 : ℝ) ^ S.card else 0) ≤ (5 / 4 : ℝ) ^ U.card := by
          have h1 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
              (if S ⊆ U then (1 / 4 : ℝ) ^ S.card else 0) ≤ ∑ S ∈ U.powerset, (1 / 4 : ℝ) ^ S.card := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro S hS; exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hS).2
          have h2 : ∑ S ∈ U.powerset, (1 / 4 : ℝ) ^ S.card = (1 + (1 / 4 : ℝ)) ^ U.card := by
            have e : (1 + (1 / 4 : ℝ)) ^ U.card = ∏ _i ∈ U, ((1 / 4 : ℝ) + 1) := by
              rw [Finset.prod_const]; ring
            rw [e, Finset.prod_add]
            refine Finset.sum_congr rfl fun S _ => by simp
          rw [h2, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at h1
          exact h1
        have h54 : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          calc (5 / 4 : ℝ) = Real.sqrt ((5 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
        have h54_pow : (5 / 4 : ℝ) ^ U.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * (U.card : ℝ)) ≤
            (2 : ℝ) ^ (-(5 : ℝ) / 4 * (U.card : ℝ)) := by
          calc (5 / 4 : ℝ) ^ U.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * (U.card : ℝ))
              ≤ ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ U.card * (2 : ℝ) ^ (-(7 : ℝ) / 4 * (U.card : ℝ)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h54 U.card) (by positivity)
            _ = (2 : ℝ) ^ (-(5 : ℝ) / 4 * (U.card : ℝ)) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) U.card,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1; ring
        exact le_trans (mul_le_mul_of_nonneg_right hbin (by positivity)) h54_pow

/-! ### Part 5: Cluster Expansion & 4-Line Koteký–Preiss Tree-Graph Bound -/

private def isConn {n m : ℕ} (terms : Fin m → Finset (Fin n)) (C : Finset (Fin m)) : Prop :=
  C.Nonempty ∧ ∀ C₁ C₂ : Finset (Fin m),
    C₁.Nonempty → C₂.Nonempty → Disjoint C₁ C₂ → C₁ ∪ C₂ = C →
    ¬ Disjoint (C₁.biUnion terms) (C₂.biUnion terms)

private lemma exists_conn_comp {n m : ℕ} (terms : Fin m → Finset (Fin n))
    (A : Finset (Fin m)) {v : Fin m} (hv : v ∈ A) :
    ∃ C ⊆ A, v ∈ C ∧ isConn terms C ∧ Disjoint (C.biUnion terms) ((A \ C).biUnion terms) := by
  classical
  let F : Finset (Finset (Fin m)) :=
    A.powerset.filter (fun C => v ∈ C ∧ Disjoint (C.biUnion terms) ((A \ C).biUnion terms))
  have hAF : A ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), hv, ?_⟩
    simp
  obtain ⟨C, hCF, hmin⟩ := Finset.exists_min_image F Finset.card ⟨A, hAF⟩
  have hCmem := Finset.mem_filter.mp hCF
  have hCsub : C ⊆ A := Finset.mem_powerset.mp hCmem.1
  have hvC : v ∈ C := hCmem.2.1
  have hdisjAC : Disjoint (C.biUnion terms) ((A \ C).biUnion terms) := hCmem.2.2
  refine ⟨C, hCsub, hvC, ⟨⟨v, hvC⟩, ?_⟩, hdisjAC⟩
  intro C₁ C₂ hC₁ne hC₂ne hC₁₂disj hC₁₂union hUdisj
  have hcase : ∀ D₁ D₂ : Finset (Fin m), D₁.Nonempty → D₂.Nonempty → Disjoint D₁ D₂ →
      D₁ ∪ D₂ = C → v ∈ D₁ → Disjoint (D₁.biUnion terms) (D₂.biUnion terms) → False := by
    intro D₁ D₂ _ hD₂ne hDdisj hDunion hvD₁ hDUdisj
    have hD₁subC : D₁ ⊆ C := hDunion ▸ Finset.subset_union_left
    have hD₁subA : D₁ ⊆ A := Finset.Subset.trans hD₁subC hCsub
    have hdisjD₁ : Disjoint (D₁.biUnion terms) ((A \ D₁).biUnion terms) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      rcases Finset.mem_biUnion.mp hi2 with ⟨j, hj, hij⟩
      have hjA := (Finset.mem_sdiff.mp hj).1
      have hjnotD₁ := (Finset.mem_sdiff.mp hj).2
      by_cases hjC : j ∈ C
      · have hjD₂ : j ∈ D₂ := by
          rcases Finset.mem_union.mp (hDunion.symm ▸ hjC) with h | h
          · exact absurd h hjnotD₁
          · exact h
        exact Finset.disjoint_left.mp hDUdisj hi1 (Finset.mem_biUnion.mpr ⟨j, hjD₂, hij⟩)
      · have hiC : i ∈ C.biUnion terms := by
          rcases Finset.mem_biUnion.mp hi1 with ⟨u, hu, hiu⟩
          exact Finset.mem_biUnion.mpr ⟨u, hD₁subC hu, hiu⟩
        exact Finset.disjoint_left.mp hdisjAC hiC
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjA, hjC⟩, hij⟩)
    have hD₁F : D₁ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD₁subA, hvD₁, hdisjD₁⟩
    have hle := hmin D₁ hD₁F
    have hcard : C.card = D₁.card + D₂.card := by
      rw [← hDunion, Finset.card_union_of_disjoint hDdisj]
    have hpos : 0 < D₂.card := Finset.card_pos.mpr hD₂ne
    omega
  rcases Finset.mem_union.mp (hC₁₂union.symm ▸ hvC) with hv1 | hv2
  · exact hcase C₁ C₂ hC₁ne hC₂ne hC₁₂disj hC₁₂union hv1 hUdisj
  · exact hcase C₂ C₁ hC₂ne hC₁ne hC₁₂disj.symm (by rw [Finset.union_comm, hC₁₂union]) hv2 hUdisj.symm

open Classical in
private lemma cluster_expansion {n m : ℕ} (terms : Fin m → Finset (Fin n)) :
    ∀ (V : Finset (Fin m)),
      ∑ A ∈ V.powerset, (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((A.biUnion terms).card : ℝ)) ≤
        Real.exp (∑ C ∈ V.powerset.filter (isConn terms),
          (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ))) := by
  classical
  let w : Finset (Fin m) → ℝ := fun A => (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((A.biUnion terms).card : ℝ))
  have hw_nn : ∀ A, 0 ≤ w A := fun _ => by dsimp only [w]; positivity
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | _ s ih =>
    rcases Finset.eq_empty_or_nonempty V with rfl | ⟨v, hvV⟩
    · simp; exact Finset.sum_nonneg fun _ _ => by positivity
    · set V' := V.erase v
      have hV'lt : V'.card < s := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvV
      have hih := ih V'.card hV'lt V' rfl
      let P0 := V.powerset.filter (fun A => v ∉ A)
      let P1 := V.powerset.filter (fun A => v ∈ A)
      have hP0_eq : P0 = V'.powerset := by
        ext A; simp only [P0, V', Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hA, hvA⟩ j hj; exact Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hj), hA hj⟩
        · intro hA; exact ⟨Finset.Subset.trans hA (Finset.erase_subset v V),
            fun hvA => (Finset.notMem_erase v V) (hA hvA)⟩
      have hsplit : ∑ A ∈ V.powerset, w A = (∑ A ∈ V'.powerset, w A) + ∑ A ∈ P1, w A := by
        rw [← hP0_eq, add_comm]
        exact (Finset.sum_filter_add_sum_filter_not V.powerset (fun A => v ∈ A) w).symm
      -- Map each A ∈ P1 injectively to (comp A, A \ comp A) ∈ C_v × V'.powerset:
      let Cv := V.powerset.filter (fun C => v ∈ C ∧ isConn terms C)
      have hP1_le : ∑ A ∈ P1, w A ≤ (∑ C ∈ Cv, w C) * ∑ B ∈ V'.powerset, w B := by
        let f : Finset (Fin m) → Finset (Fin m) × Finset (Fin m) := fun A =>
          if h : v ∈ A then
            let C := Classical.choose (exists_conn_comp terms A h)
            (C, A \ C)
          else (∅, ∅)
        have hmem : ∀ A ∈ P1, f A ∈ Cv ×ˢ V'.powerset := fun A hA => by
          have hA' := Finset.mem_filter.mp hA
          have hAV := Finset.mem_powerset.mp hA'.1
          have hvA := hA'.2
          dsimp only [f]; rw [dif_pos hvA]
          set C := Classical.choose (exists_conn_comp terms A hvA)
          have hC := Classical.choose_spec (exists_conn_comp terms A hvA)
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hC.1 hAV), hC.2.1, hC.2.2.1⟩
          · refine Finset.mem_powerset.mpr fun j hj => Finset.mem_erase.mpr ⟨?_, hAV (Finset.mem_sdiff.mp hj).1⟩
            intro hjeq; subst hjeq; exact (Finset.mem_sdiff.mp hj).2 hC.2.1
        have hinj : ∀ A₁ ∈ P1, ∀ A₂ ∈ P1, f A₁ = f A₂ → A₁ = A₂ := fun A₁ hA₁ A₂ hA₂ heq => by
          have hv1 := (Finset.mem_filter.mp hA₁).2
          have hv2 := (Finset.mem_filter.mp hA₂).2
          dsimp only [f] at heq; rw [dif_pos hv1, dif_pos hv2] at heq
          have hC1 := (Classical.choose_spec (exists_conn_comp terms A₁ hv1)).1
          have hC2 := (Classical.choose_spec (exists_conn_comp terms A₂ hv2)).1
          have h1 : Classical.choose (exists_conn_comp terms A₁ hv1) =
              Classical.choose (exists_conn_comp terms A₂ hv2) := congrArg Prod.fst heq
          have h2 : A₁ \ Classical.choose (exists_conn_comp terms A₁ hv1) =
              A₂ \ Classical.choose (exists_conn_comp terms A₂ hv2) := congrArg Prod.snd heq
          rw [← Finset.union_sdiff_of_subset hC1, ← Finset.union_sdiff_of_subset hC2, h2, h1]
        have hw_eq : ∀ A ∈ P1, w A = w (f A).1 * w (f A).2 := fun A hA => by
          have hvA := (Finset.mem_filter.mp hA).2
          dsimp only [f]; rw [dif_pos hvA]
          set C := Classical.choose (exists_conn_comp terms A hvA)
          have hC := Classical.choose_spec (exists_conn_comp terms A hvA)
          have hCsub : C ⊆ A := hC.1
          have hCdisj : Disjoint (C.biUnion terms) ((A \ C).biUnion terms) := hC.2.2.2
          have hu : A.biUnion terms = C.biUnion terms ∪ (A \ C).biUnion terms := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨j, hj, hij⟩
              by_cases hjC : j ∈ C
              · exact Or.inl ⟨j, hjC, hij⟩
              · exact Or.inr ⟨j, ⟨hj, hjC⟩, hij⟩
            · rintro (⟨j, hj, hij⟩ | ⟨j, ⟨hj, _⟩, hij⟩)
              · exact ⟨j, hCsub hj, hij⟩
              · exact ⟨j, hj, hij⟩
          dsimp only [w]
          rw [hu, Finset.card_union_of_disjoint hCdisj, Nat.cast_add, mul_add,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        calc ∑ A ∈ P1, w A
            = ∑ A ∈ P1, w (f A).1 * w (f A).2 := Finset.sum_congr rfl hw_eq
          _ = ∑ p ∈ P1.image f, w p.1 * w p.2 :=
              (Finset.sum_image (f := fun p : Finset (Fin m) × Finset (Fin m) => w p.1 * w p.2) hinj).symm
          _ ≤ ∑ p ∈ Cv ×ˢ V'.powerset, w p.1 * w p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr hmem) (fun p _ _ => mul_nonneg (hw_nn p.1) (hw_nn p.2))
          _ = (∑ C ∈ Cv, w C) * ∑ B ∈ V'.powerset, w B := by
              rw [Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun C _ => by dsimp only; rw [← Finset.mul_sum]
      have hC_split : ∑ C ∈ V.powerset.filter (isConn terms), w C =
          (∑ C ∈ Cv, w C) + ∑ C ∈ V'.powerset.filter (isConn terms), w C := by
        have hpart := (Finset.sum_filter_add_sum_filter_not (V.powerset.filter (isConn terms)) (fun C => v ∈ C) w).symm
        have h1 : (V.powerset.filter (isConn terms)).filter (fun C => v ∈ C) = Cv := by
          ext C; simp only [Cv, Finset.mem_filter, Finset.mem_powerset]; tauto
        have h2 : (V.powerset.filter (isConn terms)).filter (fun C => v ∉ C) = V'.powerset.filter (isConn terms) := by
          ext C; simp only [Finset.mem_filter, Finset.mem_powerset, V']
          constructor
          · rintro ⟨⟨hC, hconn⟩, hvC⟩
            exact ⟨fun j hj => Finset.mem_erase.mpr ⟨fun h => hvC (h ▸ hj), hC hj⟩, hconn⟩
          · rintro ⟨hC, hconn⟩
            exact ⟨⟨Finset.Subset.trans hC (Finset.erase_subset v V), hconn⟩,
              fun hvC => (Finset.notMem_erase v V) (hC hvC)⟩
        rw [h1, h2] at hpart; exact hpart
      have hB_nn : 0 ≤ ∑ B ∈ V'.powerset, w B := Finset.sum_nonneg fun B _ => hw_nn B
      have h1plus : 1 + ∑ C ∈ Cv, w C ≤ Real.exp (∑ C ∈ Cv, w C) := by
        linarith [Real.add_one_le_exp (∑ C ∈ Cv, w C)]
      calc ∑ A ∈ V.powerset, w A
          = (∑ B ∈ V'.powerset, w B) + ∑ A ∈ P1, w A := hsplit
        _ ≤ (1 + ∑ C ∈ Cv, w C) * ∑ B ∈ V'.powerset, w B := by linarith
        _ ≤ Real.exp (∑ C ∈ Cv, w C) * Real.exp (∑ C ∈ V'.powerset.filter (isConn terms), w C) :=
            mul_le_mul h1plus hih hB_nn (le_of_lt (Real.exp_pos _))
        _ = Real.exp (∑ C ∈ V.powerset.filter (isConn terms), w C) := by
            rw [← Real.exp_add, hC_split]

private lemma exists_conn_decomp {n m : ℕ} (terms : Fin m → Finset (Fin n)) :
    ∀ (A : Finset (Fin m)), ∃ K : Finset (Finset (Fin m)),
      (∀ C ∈ K, isConn terms C ∧ C ⊆ A) ∧
      K.biUnion id = A ∧
      (∀ C₁ ∈ K, ∀ C₂ ∈ K, C₁ ≠ C₂ → Disjoint C₁ C₂ ∧ Disjoint (C₁.biUnion terms) (C₂.biUnion terms)) := by
  classical
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ s ih =>
    rcases Finset.eq_empty_or_nonempty A with rfl | ⟨v, hvA⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · obtain ⟨C, hCA, hvC, hCconn, hCdisj⟩ := exists_conn_comp terms A hvA
      have hlt : (A \ C).card < s := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨v, hvC⟩)
      obtain ⟨K', hK'mem, hK'u, hK'disj⟩ := ih (A \ C).card hlt (A \ C) rfl
      refine ⟨insert C K', ?_, ?_, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact ⟨hCconn, hCA⟩
        · exact ⟨(hK'mem D hD').1, Finset.Subset.trans (hK'mem D hD').2 Finset.sdiff_subset⟩
      · rw [Finset.biUnion_insert, id_eq, hK'u, Finset.union_sdiff_of_subset hCA]
      · intro D₁ hD₁ D₂ hD₂ hne
        have hdisj_one : ∀ D ∈ K', Disjoint C D ∧ Disjoint (C.biUnion terms) (D.biUnion terms) := fun D hD => by
          have hDsub := (hK'mem D hD).2
          refine ⟨Finset.disjoint_of_subset_right hDsub Finset.disjoint_sdiff, ?_⟩
          refine Finset.disjoint_of_subset_right ?_ hCdisj
          exact Finset.biUnion_subset_biUnion_of_subset_left terms hDsub
        rcases Finset.mem_insert.mp hD₁ with rfl | h1' <;>
          rcases Finset.mem_insert.mp hD₂ with rfl | h2'
        · exact absurd rfl hne
        · exact hdisj_one D₂ h2'
        · exact ⟨(hdisj_one D₁ h1').1.symm, (hdisj_one D₁ h1').2.symm⟩
        · exact hK'disj D₁ h1' D₂ h2' hne

private def w0 (k : ℕ) : ℕ := 8 * k * (2 * Nat.log 2 k + 6)

private lemma kp_cond_bound {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (2 : ℝ) ^ (-((w0 k : ℝ) / (8 * (k : ℝ)))) ≤ Real.log 2 / (8 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp_eq : (w0 k : ℝ) / (8 * (k : ℝ)) = ((2 * Nat.log 2 k + 6 : ℕ) : ℝ) := by
    unfold w0; push_cast; field_simp [ne_of_gt hk_pos]
  rw [hexp_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hk_sq : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (Nat.log 2 k + 1)) ^ 2 := by
    have h1 : k ^ 2 ≤ (2 ^ (Nat.log 2 k + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hk_lt) 2
    exact_mod_cast h1
  have hpow_ge : 16 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.log 2 k + 6) := by
    have hpow_eq : (2 : ℝ) ^ (2 * Nat.log 2 k + 6) = 16 * ((2 : ℝ) ^ (Nat.log 2 k + 1)) ^ 2 := by
      rw [← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
      congr 1; omega
    rw [hpow_eq]; linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * Nat.log 2 k + 6) := by positivity
  rw [mul_inv_le_iff₀ hpow_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ))]
  nlinarith

private lemma kp_Nr_card {n m k : ℕ} (terms : Fin m → Finset (Fin n))
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (V' : Finset (Fin m)) (r : Fin m) :
    (V'.filter (fun u => ¬ Disjoint (terms u) (terms r))).card ≤ k * (terms r).card := by
  have h1 : (V'.filter (fun u => ¬ Disjoint (terms u) (terms r))).card ≤
      (Finset.univ.filter (fun u : Fin m => ¬ Disjoint (terms u) (terms r))).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ V'))
  have h2 : (Finset.univ.filter (fun u : Fin m => ¬ Disjoint (terms u) (terms r))).card ≤
      ∑ u : Fin m, ∑ i ∈ terms r, if i ∈ terms u then 1 else 0 := by
    calc (Finset.univ.filter (fun u : Fin m => ¬ Disjoint (terms u) (terms r))).card
        = ∑ _u ∈ Finset.univ.filter (fun u : Fin m => ¬ Disjoint (terms u) (terms r)), 1 := by simp
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin m => ¬ Disjoint (terms u) (terms r)), (terms u ∩ terms r).card := by
          refine Finset.sum_le_sum fun u hu => Finset.card_pos.mpr ?_
          obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hu).2
          exact ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
      _ ≤ ∑ u : Fin m, (terms u ∩ terms r).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ u : Fin m, ∑ i ∈ terms r, if i ∈ terms u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext i; rw [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [Finset.sum_comm] at h2
  have h3 : ∑ i ∈ terms r, ∑ u : Fin m, (if i ∈ terms u then 1 else 0) ≤ k * (terms r).card := by
    calc ∑ i ∈ terms r, ∑ u : Fin m, (if i ∈ terms u then 1 else 0)
        ≤ ∑ _i ∈ terms r, k := Finset.sum_le_sum fun i _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact hread i
      _ = k * (terms r).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

open Classical in
private lemma koteky_preiss_branch {n m : ℕ} (terms : Fin m → Finset (Fin n))
    (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (V : Finset (Fin m)) (r : Fin m) :
    ∑ C ∈ V.powerset.filter (fun C => r ∈ C ∧ isConn terms C), (∏ j ∈ C, α j) ≤
      α r * ∏ u ∈ (V.erase r).filter (fun u => ¬ Disjoint (terms u) (terms r)),
        (1 + ∑ D ∈ (V.erase r).powerset.filter (fun D => u ∈ D ∧ isConn terms D), ∏ j ∈ D, α j) := by
  set V' := V.erase r
  set Nr := V'.filter (fun u => ¬ Disjoint (terms u) (terms r))
  let Comp : Fin m → Finset (Finset (Fin m)) := fun u =>
    V'.powerset.filter (fun D => u ∈ D ∧ isConn terms D)
  let Opt : Fin m → Finset (Finset (Fin m)) := fun u => insert ∅ (Comp u)
  let g : Fin m → Finset (Fin m) → ℝ := fun u D =>
    if D ∈ Opt u then ∏ j ∈ D, α j else 0
  have hg_nn : ∀ u D, 0 ≤ g u D := fun u D => by
    dsimp only [g]; split_ifs
    · exact Finset.prod_nonneg fun j _ => le_of_lt (hα_pos j)
    · exact le_refl 0
  have h1add : ∀ u : Fin m, 1 + ∑ D ∈ Comp u, (∏ j ∈ D, α j) = ∑ D : Finset (Fin m), g u D := fun u => by
    have hnot : (∅ : Finset (Fin m)) ∉ Comp u := fun h => by
      have := (Finset.mem_filter.mp h).2.1; simp at this
    have h1 : 1 + ∑ D ∈ Comp u, (∏ j ∈ D, α j) = ∑ D ∈ Opt u, ∏ j ∈ D, α j := by
      dsimp only [Opt]; rw [Finset.sum_insert hnot, Finset.prod_empty]
    rw [h1]
    dsimp only [g]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext D; simp
  have hrhs_eq : α r * ∏ u ∈ Nr, (1 + ∑ D ∈ Comp u, ∏ j ∈ D, α j) =
      ∑ f : Nr → Finset (Fin m), α r * ∏ u : Nr, g u.1 (f u) := by
    rw [Finset.prod_congr rfl (fun u _ => h1add u), ← Finset.prod_attach Nr]
    have h2 : (∏ u ∈ Nr.attach, ∑ D : Finset (Fin m), g u.1 D) =
        ∏ u : Nr, ∑ D : Finset (Fin m), g u.1 D := rfl
    rw [h2, Fintype.prod_sum, Finset.mul_sum]
  rw [hrhs_eq]
  set Src := V.powerset.filter (fun C => r ∈ C ∧ isConn terms C)
  have hmap_ex : ∀ C ∈ Src, ∃ f : Nr → Finset (Fin m),
      (∏ j ∈ C, α j) = α r * ∏ u : Nr, g u.1 (f u) ∧
      C = insert r (Finset.univ.biUnion f) := by
    intro C hC
    have hC' := Finset.mem_filter.mp hC
    have hCV : C ⊆ V := Finset.mem_powerset.mp hC'.1
    have hrC : r ∈ C := hC'.2.1
    have hCconn : isConn terms C := hC'.2.2
    obtain ⟨K, hKmem, hKu, hKdisj⟩ := exists_conn_decomp terms (C.erase r)
    have hD_nr : ∀ D ∈ K, (D ∩ Nr).Nonempty := fun D hD => by
      have hDconn := (hKmem D hD).1
      have hDsubCr := (hKmem D hD).2
      have hDsubC : D ⊆ C := Finset.Subset.trans hDsubCr (Finset.erase_subset r C)
      have hrnotD : r ∉ D := fun hrD => (Finset.notMem_erase r C) (hDsubCr hrD)
      have hCD_ne : (C \ D).Nonempty := ⟨r, Finset.mem_sdiff.mpr ⟨hrC, hrnotD⟩⟩
      have hnot_disj : ¬ Disjoint (D.biUnion terms) ((C \ D).biUnion terms) :=
        hCconn.2 D (C \ D) hDconn.1 hCD_ne Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hDsubC)
      obtain ⟨i, hiD, hiCD⟩ := Finset.not_disjoint_iff.mp hnot_disj
      rcases Finset.mem_biUnion.mp hiCD with ⟨x, hxCD, hix⟩
      have hxC := (Finset.mem_sdiff.mp hxCD).1
      have hxnotD := (Finset.mem_sdiff.mp hxCD).2
      by_cases hxr : x = r
      · subst hxr
        rcases Finset.mem_biUnion.mp hiD with ⟨u, huD, hiu⟩
        have huV' : u ∈ V' := Finset.mem_erase.mpr ⟨fun h => hrnotD (h ▸ huD), hCV (hDsubC huD)⟩
        have huNr : u ∈ Nr := Finset.mem_filter.mpr ⟨huV', Finset.not_disjoint_iff.mpr ⟨i, hiu, hix⟩⟩
        exact ⟨u, Finset.mem_inter.mpr ⟨huD, huNr⟩⟩
      · exfalso
        have hxCr : x ∈ C.erase r := Finset.mem_erase.mpr ⟨hxr, hxC⟩
        rcases Finset.mem_biUnion.mp (hKu.symm ▸ hxCr) with ⟨D', hD'K, hxD'⟩
        have hD'ne : D ≠ D' := fun heq => hxnotD (heq ▸ hxD')
        exact Finset.disjoint_left.mp (hKdisj D hD D' hD'K hD'ne).2 hiD
          (Finset.mem_biUnion.mpr ⟨x, hxD', hix⟩)
    let rep : Finset (Fin m) → Fin m := fun D =>
      if h : (D ∩ Nr).Nonempty then (D ∩ Nr).min' h else r
    have hrep_mem : ∀ D ∈ K, rep D ∈ D ∧ rep D ∈ Nr := fun D hD => by
      dsimp only [rep]; rw [dif_pos (hD_nr D hD)]
      exact Finset.mem_inter.mp (Finset.min'_mem (D ∩ Nr) (hD_nr D hD))
    have hrep_inj : Set.InjOn rep K := fun D₁ hD₁ D₂ hD₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (hKdisj D₁ hD₁ D₂ hD₂ hne).1
        (hrep_mem D₁ hD₁).1 (heq ▸ (hrep_mem D₂ hD₂).1)
    let f : Nr → Finset (Fin m) := fun u =>
      if h : ∃ D ∈ K, rep D = u.1 then Classical.choose h else ∅
    have hf_pos : ∀ (u : Nr) (h : ∃ D ∈ K, rep D = u.1), f u ∈ K ∧ rep (f u) = u.1 := fun u h => by
      dsimp only [f]; rw [dif_pos h]; exact Classical.choose_spec h
    have hf_neg : ∀ (u : Nr), ¬ (∃ D ∈ K, rep D = u.1) → f u = ∅ := fun u h => by
      dsimp only [f]; rw [dif_neg h]
    have hf_opt : ∀ u : Nr, f u ∈ Opt u.1 := fun u => by
      by_cases h : ∃ D ∈ K, rep D = u.1
      · refine Finset.mem_insert_of_mem ?_
        have hsp := hf_pos u h
        have hK' := hKmem (f u) hsp.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, hK'.1⟩
        · intro j hj
          have hjCr := hK'.2 hj
          exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hjCr, hCV (Finset.mem_of_mem_erase hjCr)⟩
        · rw [← hsp.2]; exact (hrep_mem (f u) hsp.1).1
      · rw [hf_neg u h]; exact Finset.mem_insert_self _ _
    have hC_eq : C = insert r (Finset.univ.biUnion f) := by
      have hu_eq : Finset.univ.biUnion f = C.erase r := by
        rw [← hKu]; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
        constructor
        · rintro ⟨u, hju⟩
          by_cases h : ∃ D ∈ K, rep D = u.1
          · exact ⟨f u, (hf_pos u h).1, hju⟩
          · rw [hf_neg u h] at hju; simp at hju
        · rintro ⟨D, hDK, hjD⟩
          let u : Nr := ⟨rep D, (hrep_mem D hDK).2⟩
          have hex : ∃ D' ∈ K, rep D' = u.1 := ⟨D, hDK, rfl⟩
          have heq : f u = D := hrep_inj (hf_pos u hex).1 hDK (hf_pos u hex).2
          exact ⟨u, heq.symm ▸ hjD⟩
      rw [hu_eq, Finset.insert_erase hrC]
    have hprod_eq : (∏ j ∈ C, α j) = α r * ∏ u : Nr, g u.1 (f u) := by
      have hr_not : r ∉ Finset.univ.biUnion f := by
        intro hrU; rcases Finset.mem_biUnion.mp hrU with ⟨u, _, hru⟩
        by_cases h : ∃ D ∈ K, rep D = u.1
        · exact (Finset.notMem_erase r C) ((hKmem (f u) (hf_pos u h).1).2 hru)
        · rw [hf_neg u h] at hru; simp at hru
      have hpw : ((Finset.univ : Finset Nr) : Set Nr).PairwiseDisjoint f := by
        intro u₁ _ u₂ _ hne
        show Disjoint (f u₁) (f u₂)
        by_cases h1 : ∃ D ∈ K, rep D = u₁.1
        · by_cases h2 : ∃ D ∈ K, rep D = u₂.1
          · have hdne : f u₁ ≠ f u₂ := fun heq => hne (Subtype.ext (by
              rw [← (hf_pos u₁ h1).2, ← (hf_pos u₂ h2).2, heq]))
            exact (hKdisj (f u₁) (hf_pos u₁ h1).1 (f u₂) (hf_pos u₂ h2).1 hdne).1
          · rw [hf_neg u₂ h2]; exact Finset.disjoint_empty_right _
        · rw [hf_neg u₁ h1]; exact Finset.disjoint_empty_left _
      have hg_eq : ∏ u : Nr, g u.1 (f u) = ∏ u : Nr, ∏ j ∈ f u, α j :=
        Finset.prod_congr rfl fun u _ => by dsimp only [g]; rw [if_pos (hf_opt u)]
      rw [hg_eq]
      conv_lhs => rw [hC_eq]
      rw [Finset.prod_insert hr_not, Finset.prod_biUnion hpw]
    exact ⟨f, hprod_eq, hC_eq⟩
  let φ : Finset (Fin m) → (Nr → Finset (Fin m)) := fun C =>
    if h : C ∈ Src then Classical.choose (hmap_ex C h) else fun _ => ∅
  have hφ_inj : Set.InjOn φ Src := fun C₁ h1 C₂ h2 heq => by
    have h1' : C₁ ∈ Src := Finset.mem_coe.mp h1
    have h2' : C₂ ∈ Src := Finset.mem_coe.mp h2
    dsimp only [φ] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    rw [(Classical.choose_spec (hmap_ex C₁ h1')).2,
      (Classical.choose_spec (hmap_ex C₂ h2')).2, heq]
  have hφ_val : ∀ C ∈ Src, (∏ j ∈ C, α j) = α r * ∏ u : Nr, g u.1 (φ C u) := fun C hC => by
    dsimp only [φ]; rw [dif_pos hC]; exact (Classical.choose_spec (hmap_ex C hC)).1
  calc ∑ C ∈ Src, ∏ j ∈ C, α j
      = ∑ C ∈ Src, (α r * ∏ u : Nr, g u.1 (φ C u)) := Finset.sum_congr rfl hφ_val
    _ = ∑ f ∈ Src.image φ, (α r * ∏ u : Nr, g u.1 (f u)) :=
        (Finset.sum_image (f := fun f : Nr → Finset (Fin m) => α r * ∏ u : Nr, g u.1 (f u)) hφ_inj).symm
    _ ≤ ∑ f : Nr → Finset (Fin m), (α r * ∏ u : Nr, g u.1 (f u)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => mul_nonneg (le_of_lt (hα_pos r))
            (Finset.prod_nonneg fun u _ => hg_nn u.1 (f u)))

open Classical in
private lemma koteky_preiss_Z {n m k : ℕ} (hk : 1 ≤ k) (terms : Fin m → Finset (Fin n))
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (hw : ∀ j : Fin m, w0 k ≤ (terms j).card) :
    ∀ (V : Finset (Fin m)) (r : Fin m), r ∈ V →
      ∑ C ∈ V.powerset.filter (fun C => r ∈ C ∧ isConn terms C),
        (∏ j ∈ C, (2 : ℝ) ^ (-((terms j).card : ℝ) / (4 * (k : ℝ)))) ≤
        (2 : ℝ) ^ (-((terms r).card : ℝ) / (8 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let α : Fin m → ℝ := fun j => (2 : ℝ) ^ (-((terms j).card : ℝ) / (4 * (k : ℝ)))
  let β : Fin m → ℝ := fun j => (2 : ℝ) ^ (-((terms j).card : ℝ) / (8 * (k : ℝ)))
  have hα_pos : ∀ j, 0 < α j := fun _ => by dsimp only [α]; positivity
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | _ s ih =>
    intro r hrV
    set V' := V.erase r
    have hV'lt : V'.card < s := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hrV
    set Nr := V'.filter (fun u => ¬ Disjoint (terms u) (terms r))
    have hbranch := koteky_preiss_branch terms α hα_pos V r
    have hprod_le : ∏ u ∈ Nr,
        (1 + ∑ D ∈ V'.powerset.filter (fun D => u ∈ D ∧ isConn terms D), ∏ j ∈ D, α j) ≤
        Real.exp (∑ u ∈ Nr, β u) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun u _ => by
        have hZnn : 0 ≤ ∑ D ∈ V'.powerset.filter (fun D => u ∈ D ∧ isConn terms D), ∏ j ∈ D, α j :=
          Finset.sum_nonneg fun C _ => Finset.prod_nonneg fun j _ => le_of_lt (hα_pos j)
        linarith) fun u hu => ?_
      have huV' : u ∈ V' := (Finset.mem_filter.mp hu).1
      have hZu := ih V'.card hV'lt V' rfl u huV'
      linarith [Real.add_one_le_exp (β u)]
    have hsum_beta : ∑ u ∈ Nr, β u ≤ ((terms r).card : ℝ) * Real.log 2 / (8 * (k : ℝ)) := by
      have hbeta_le : ∀ u ∈ Nr, β u ≤ (2 : ℝ) ^ (-((w0 k : ℝ) / (8 * (k : ℝ)))) := fun u _ => by
        dsimp only [β]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hwu : (w0 k : ℝ) ≤ ((terms u).card : ℝ) := by exact_mod_cast hw u
        rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hwu (by positivity)
      calc ∑ u ∈ Nr, β u
          ≤ ∑ _u ∈ Nr, (2 : ℝ) ^ (-((w0 k : ℝ) / (8 * (k : ℝ)))) := Finset.sum_le_sum hbeta_le
        _ = (Nr.card : ℝ) * (2 : ℝ) ^ (-((w0 k : ℝ) / (8 * (k : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℝ) * ((terms r).card : ℝ)) * (2 : ℝ) ^ (-((w0 k : ℝ) / (8 * (k : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast kp_Nr_card terms hread V' r
        _ = ((terms r).card : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (-((w0 k : ℝ) / (8 * (k : ℝ))))) := by ring
        _ ≤ ((terms r).card : ℝ) * (Real.log 2 / (8 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (kp_cond_bound hk) (Nat.cast_nonneg _)
        _ = ((terms r).card : ℝ) * Real.log 2 / (8 * (k : ℝ)) := by ring
    have hα_exp : α r * Real.exp (((terms r).card : ℝ) * Real.log 2 / (8 * (k : ℝ))) = β r := by
      dsimp only [α, β]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      congr 1; ring
    calc ∑ C ∈ V.powerset.filter (fun C => r ∈ C ∧ isConn terms C), ∏ j ∈ C, α j
        ≤ α r * ∏ u ∈ Nr, (1 + ∑ D ∈ V'.powerset.filter (fun D => u ∈ D ∧ isConn terms D), ∏ j ∈ D, α j) := hbranch
      _ ≤ α r * Real.exp (∑ u ∈ Nr, β u) := mul_le_mul_of_nonneg_left hprod_le (le_of_lt (hα_pos r))
      _ ≤ α r * Real.exp (((terms r).card : ℝ) * Real.log 2 / (8 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_beta) (le_of_lt (hα_pos r))
      _ = β r := hα_exp

open Classical in
private lemma sigma_conn_le_Lambda {n m k : ℕ} (hk : 1 ≤ k) (terms : Fin m → Finset (Fin n))
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (hw : ∀ j : Fin m, w0 k ≤ (terms j).card) :
    ∑ C ∈ (Finset.univ : Finset (Fin m)).powerset.filter (isConn terms),
      (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ)) ≤
      ∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let α : Fin m → ℝ := fun j => (2 : ℝ) ^ (-((terms j).card : ℝ) / (4 * (k : ℝ)))
  -- For any C and r ∈ C: (5/4) |U(C)| ≥ w_r + (1/(4k)) ∑_{j ∈ C} w_j
  have hU_ge_sum : ∀ C : Finset (Fin m), ∑ j ∈ C, (terms j).card ≤ k * (C.biUnion terms).card := fun C => by
    have h1 : ∑ j ∈ C, (terms j).card = ∑ j ∈ C, ∑ i ∈ C.biUnion terms, if i ∈ terms j then 1 else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext i; simp only [Finset.mem_filter]
      exact ⟨fun hi => ⟨Finset.mem_biUnion.mpr ⟨j, hj, hi⟩, hi⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm]
    calc ∑ i ∈ C.biUnion terms, ∑ j ∈ C, (if i ∈ terms j then 1 else 0)
        ≤ ∑ i ∈ C.biUnion terms, ∑ j : Fin m, (if i ∈ terms j then 1 else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_univ C)
      _ ≤ ∑ _i ∈ C.biUnion terms, k := Finset.sum_le_sum fun i _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact hread i
      _ = k * (C.biUnion terms).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hweight_le : ∀ C : Finset (Fin m), ∀ r ∈ C,
      (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ)) ≤
        (1 / 2 : ℝ) ^ (terms r).card * ∏ j ∈ C, α j := fun C r hrC => by
    have hwr_le : ((terms r).card : ℝ) ≤ ((C.biUnion terms).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_biUnion_of_mem terms hrC)
    have hsum_le : (∑ j ∈ C, ((terms j).card : ℝ)) / (4 * (k : ℝ)) ≤
        (1 / 4 : ℝ) * ((C.biUnion terms).card : ℝ) := by
      have hcast : ∑ j ∈ C, ((terms j).card : ℝ) ≤ (k : ℝ) * ((C.biUnion terms).card : ℝ) := by
        exact_mod_cast hU_ge_sum C
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))]; linarith
    have hrhs : (1 / 2 : ℝ) ^ (terms r).card * ∏ j ∈ C, α j =
        (2 : ℝ) ^ (-(((terms r).card : ℝ) + (∑ j ∈ C, ((terms j).card : ℝ)) / (4 * (k : ℝ)))) := by
      have hprod : ∏ j ∈ C, α j = (2 : ℝ) ^ (∑ j ∈ C, -((terms j).card : ℝ) / (4 * (k : ℝ))) := by
        dsimp only [α]
        clear hrC hwr_le hsum_le
        induction C using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [hprod, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib]; ring
    rw [hrhs]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith
  -- Group connected clusters by their minimum element r = C.min':
  set AllConn := (Finset.univ : Finset (Fin m)).powerset.filter (isConn terms)
  have hgroup : ∑ C ∈ AllConn, (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ)) ≤
      ∑ r : Fin m, (1 / 2 : ℝ) ^ (terms r).card *
        ∑ C ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun C => r ∈ C ∧ isConn terms C),
          ∏ j ∈ C, α j := by
    have hpt : ∀ C ∈ AllConn,
        (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ)) ≤
          ∑ r : Fin m, if r ∈ C then (1 / 2 : ℝ) ^ (terms r).card * ∏ j ∈ C, α j else 0 := fun C hC => by
      have hCne : C.Nonempty := (Finset.mem_filter.mp hC).2.1
      obtain ⟨r₀, hr₀⟩ := hCne
      have hsingle := Finset.single_le_sum
        (f := fun r : Fin m => if r ∈ C then (1 / 2 : ℝ) ^ (terms r).card * ∏ j ∈ C, α j else 0)
        (fun r _ => by split_ifs <;> positivity) (Finset.mem_univ r₀)
      rw [if_pos hr₀] at hsingle
      exact le_trans (hweight_le C r₀ hr₀) hsingle
    calc ∑ C ∈ AllConn, (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ))
        ≤ ∑ C ∈ AllConn, ∑ r : Fin m,
            if r ∈ C then (1 / 2 : ℝ) ^ (terms r).card * ∏ j ∈ C, α j else 0 := Finset.sum_le_sum hpt
      _ = ∑ r : Fin m, ∑ C ∈ AllConn,
            if r ∈ C then (1 / 2 : ℝ) ^ (terms r).card * ∏ j ∈ C, α j else 0 := Finset.sum_comm
      _ = ∑ r : Fin m, (1 / 2 : ℝ) ^ (terms r).card *
            ∑ C ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun C => r ∈ C ∧ isConn terms C),
              ∏ j ∈ C, α j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 2
          ext C; simp [AllConn, and_comm]
  calc ∑ C ∈ AllConn, (2 : ℝ) ^ (-(5 : ℝ) / 4 * ((C.biUnion terms).card : ℝ))
      ≤ ∑ r : Fin m, (1 / 2 : ℝ) ^ (terms r).card *
          ∑ C ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun C => r ∈ C ∧ isConn terms C),
            ∏ j ∈ C, α j := hgroup
    _ ≤ ∑ r : Fin m, (1 / 2 : ℝ) ^ (terms r).card *
          (2 : ℝ) ^ (-((terms r).card : ℝ) / (8 * (k : ℝ))) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (koteky_preiss_Z hk terms hread hw Finset.univ r (Finset.mem_univ r)) (by positivity)
    _ ≤ ∑ r : Fin m, (1 / 2 : ℝ) ^ (terms r).card * 1 := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (2 : ℝ) ^ (-((terms r).card : ℝ) / (8 * (k : ℝ)))
            ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
          _ = 1 := Real.rpow_zero 2
    _ = ∑ r : Fin m, (1 / 2 : ℝ) ^ (terms r).card := by simp

/-! ### Part 6: Heterogeneous Paley–Zygmund, 3-Subcase Closure, Induction, & Read-`k` CNF -/

private lemma paley_zygmund_second_moment {n m k : ℕ} (hk : 1 ≤ k)
    (terms : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool)
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (hw : ∀ j : Fin m, w0 k ≤ (terms j).card) :
    avg (fun x => (∑ j : Fin m, termInd (terms j) (pol j) x) ^ 2) ≤
      (∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card) ^ 2 +
        (4 * (k : ℝ) + 3) * (∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card) := by
  classical
  set Λ := ∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card
  -- Helper: k * w * (1/2)^{w/2} ≤ 1 for all w ≥ w0 k (since w ≥ 48 k ≥ 48):
  have hkw_small : ∀ w : ℕ, w0 k ≤ w → ((k : ℝ) * (w : ℝ)) * (1 / 2 : ℝ) ^ (w / 2) ≤ 1 := fun w hge => by
    have h48k : 48 * k ≤ w := by
      have h1 : 48 * k ≤ w0 k := by
        unfold w0
        calc 48 * k = 8 * k * 6 := by ring
          _ ≤ 8 * k * (2 * Nat.log 2 k + 6) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h48 : 48 ≤ w := by omega
    have hpow_ge : ∀ t : ℕ, 10 ≤ t → (2 * t + 1) ^ 2 ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h10 : 10 ≤ t
        · have hprev := ih h10
          have hstep : (2 * (t + 1) + 1) ^ 2 ≤ 2 * (2 * t + 1) ^ 2 := by nlinarith
          have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
          omega
        · have ht10 : t + 1 = 10 := by omega
          rw [ht10]; norm_num
    have hkw_nat : k * w ≤ 2 ^ (w / 2) := by
      have h1 : w ≤ 2 * (w / 2) + 1 := by omega
      have h2 : 10 ≤ w / 2 := by omega
      have h3 : (2 * (w / 2) + 1) ^ 2 ≤ 2 ^ (w / 2) := hpow_ge (w / 2) h2
      have h4 : k * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
      have h5 : w * w ≤ (2 * (w / 2) + 1) ^ 2 := by nlinarith
      omega
    have hcast : (k : ℝ) * (w : ℝ) ≤ (2 : ℝ) ^ (w / 2) := by exact_mod_cast hkw_nat
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hcast
  -- Expand E[(∑_j T_j)^2] = ∑_u ∑_v E[T_u T_v]:
  have hexpand : avg (fun x => (∑ j : Fin m, termInd (terms j) (pol j) x) ^ 2) =
      ∑ u : Fin m, ∑ v : Fin m, avg (fun x => termInd (terms u) (pol u) x * termInd (terms v) (pol v) x) := by
    have h1 : (fun x => (∑ j : Fin m, termInd (terms j) (pol j) x) ^ 2) =
        fun x => ∑ u : Fin m, ∑ v : Fin m, termInd (terms u) (pol u) x * termInd (terms v) (pol v) x := by
      funext x; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum ..
    rw [h1, avg_sum]
    exact Finset.sum_congr rfl fun u _ => avg_sum _ _
  -- Pointwise pair bound E[T_u T_v] ≤ (1/2)^{|terms u ∪ terms v|}:
  have hpair : ∀ u v : Fin m,
      avg (fun x => termInd (terms u) (pol u) x * termInd (terms v) (pol v) x) ≤
        (1 / 2 : ℝ) ^ (terms u ∪ terms v).card := fun u v => by
    by_cases huv : u = v
    · subst huv
      have hsq : (fun x => termInd (terms u) (pol u) x * termInd (terms u) (pol u) x) =
          termInd (terms u) (pol u) := funext fun x => by unfold termInd; split_ifs <;> norm_num
      rw [hsq, Finset.union_idempotent, avg_termInd]
    · have hprod : (fun x => termInd (terms u) (pol u) x * termInd (terms v) (pol v) x) =
          fun x => ∏ j ∈ ({u, v} : Finset (Fin m)), termInd (terms j) (pol j) x := by
        funext x; rw [Finset.prod_pair huv]
      have hbi : ({u, v} : Finset (Fin m)).biUnion terms = terms u ∪ terms v := by simp
      rw [hprod, ← hbi]; exact avg_prod_termInd_le terms pol {u, v}
  -- Bound ∑_{u, v} (1/2)^{|terms u ∪ terms v|} by splitting disjoint, diagonal, and overlapping:
  have hdisj_sum : ∑ u : Fin m, ∑ v : Fin m,
      (if Disjoint (terms u) (terms v) then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) ≤ Λ ^ 2 := by
    have hle : ∀ u v : Fin m,
        (if Disjoint (terms u) (terms v) then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) ≤
        (1 / 2 : ℝ) ^ (terms u).card * (1 / 2 : ℝ) ^ (terms v).card := fun u v => by
      split_ifs with hd
      · rw [Finset.card_union_of_disjoint hd, pow_add]
      · positivity
    calc ∑ u : Fin m, ∑ v : Fin m,
          (if Disjoint (terms u) (terms v) then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0)
        ≤ ∑ u : Fin m, ∑ v : Fin m, (1 / 2 : ℝ) ^ (terms u).card * (1 / 2 : ℝ) ^ (terms v).card :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hle u v
      _ = Λ ^ 2 := by
          rw [sq]; dsimp only [Λ]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum ..).symm
  -- Overlapping distinct pairs anchored at the smaller term (w_u ≤ w_v):
  have hov_one : ∀ u : Fin m,
      ∑ v ∈ Finset.univ.filter (fun v : Fin m =>
        u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card),
        (1 / 2 : ℝ) ^ (terms u ∪ terms v).card ≤
      (2 * (k : ℝ) + 1) * (1 / 2 : ℝ) ^ (terms u).card := by
    intro u
    set Ov := Finset.univ.filter (fun v : Fin m =>
      u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card)
    set OvLight := Ov.filter (fun v => 2 * (terms u ∩ terms v).card ≤ (terms v).card)
    set OvHeavy := Ov.filter (fun v => ¬ 2 * (terms u ∩ terms v).card ≤ (terms v).card)
    have hsplit : ∑ v ∈ Ov, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card =
        (∑ v ∈ OvLight, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card) +
        (∑ v ∈ OvHeavy, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card) :=
      (Finset.sum_filter_add_sum_filter_not Ov (fun v => 2 * (terms u ∩ terms v).card ≤ (terms v).card) _).symm
    -- Light overlap: |terms u ∪ terms v| ≥ w_u + w_u / 2, and |OvLight| ≤ |N(u)| ≤ k * w_u
    have hlight_card : OvLight.card ≤ k * (terms u).card := by
      have hsub : OvLight ⊆ Finset.univ.filter (fun v : Fin m => ¬ Disjoint (terms v) (terms u)) := by
        intro v hv
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h1 h.symm⟩
      have hcard1 := Finset.card_le_card hsub
      have hcard2 : (Finset.univ.filter (fun v : Fin m => ¬ Disjoint (terms v) (terms u))).card ≤
          k * (terms u).card := by
        calc (Finset.univ.filter (fun v : Fin m => ¬ Disjoint (terms v) (terms u))).card
            = ∑ _v ∈ Finset.univ.filter (fun v : Fin m => ¬ Disjoint (terms v) (terms u)), 1 := by simp
          _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin m => ¬ Disjoint (terms v) (terms u)), (terms v ∩ terms u).card := by
              refine Finset.sum_le_sum fun v hv => Finset.card_pos.mpr ?_
              obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hv).2
              exact ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
          _ ≤ ∑ v : Fin m, (terms v ∩ terms u).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = ∑ v : Fin m, ∑ i ∈ terms u, if i ∈ terms v then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext i; rw [Finset.mem_inter, Finset.mem_filter, and_comm]
          _ = ∑ i ∈ terms u, ∑ v : Fin m, if i ∈ terms v then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ _i ∈ terms u, k := Finset.sum_le_sum fun i _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact hread i
          _ = k * (terms u).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hlight : ∑ v ∈ OvLight, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card ≤ (1 / 2 : ℝ) ^ (terms u).card := by
      have hterm : ∀ v ∈ OvLight,
          (1 / 2 : ℝ) ^ (terms u ∪ terms v).card ≤ (1 / 2 : ℝ) ^ ((terms u).card / 2) * (1 / 2 : ℝ) ^ (terms u).card := by
        intro v hv
        have hvOv := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
        have hle_uv : (terms u).card ≤ (terms v).card := hvOv.2.2.2
        have hli : 2 * (terms u ∩ terms v).card ≤ (terms v).card := (Finset.mem_filter.mp hv).2
        have hu_eq := Finset.card_union_add_card_inter (terms u) (terms v)
        have hge : (terms u).card + (terms u).card / 2 ≤ (terms u ∪ terms v).card := by omega
        rw [← pow_add, add_comm ((terms u).card / 2)]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      calc ∑ v ∈ OvLight, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card
          ≤ ∑ _v ∈ OvLight, ((1 / 2 : ℝ) ^ ((terms u).card / 2) * (1 / 2 : ℝ) ^ (terms u).card) :=
            Finset.sum_le_sum hterm
        _ = ((OvLight.card : ℝ) * (1 / 2 : ℝ) ^ ((terms u).card / 2)) * (1 / 2 : ℝ) ^ (terms u).card := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (((k : ℝ) * ((terms u).card : ℝ)) * (1 / 2 : ℝ) ^ ((terms u).card / 2)) * (1 / 2 : ℝ) ^ (terms u).card := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact_mod_cast hlight_card
        _ ≤ 1 * (1 / 2 : ℝ) ^ (terms u).card :=
            mul_le_mul_of_nonneg_right (hkw_small (terms u).card (hw u)) (by positivity)
        _ = (1 / 2 : ℝ) ^ (terms u).card := one_mul _
    -- Heavy overlap: 2 * |terms u ∩ terms v| > w_v ≥ w_u, so OvHeavy.card ≤ 2 * k
    have hheavy_card : OvHeavy.card ≤ 2 * k := by
      have hsum_inter : OvHeavy.card * (terms u).card ≤ 2 * ∑ v ∈ OvHeavy, (terms u ∩ terms v).card := by
        calc OvHeavy.card * (terms u).card
            = ∑ _v ∈ OvHeavy, (terms u).card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ OvHeavy, 2 * (terms u ∩ terms v).card := by
              refine Finset.sum_le_sum fun v hv => ?_
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2
              have h2 := (Finset.mem_filter.mp hv).2
              omega
          _ = 2 * ∑ v ∈ OvHeavy, (terms u ∩ terms v).card := (Finset.mul_sum ..).symm
      have hsum_read : ∑ v ∈ OvHeavy, (terms u ∩ terms v).card ≤ k * (terms u).card := by
        calc ∑ v ∈ OvHeavy, (terms u ∩ terms v).card
            ≤ ∑ v : Fin m, (terms u ∩ terms v).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = ∑ v : Fin m, ∑ i ∈ terms u, if i ∈ terms v then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              rfl
          _ = ∑ i ∈ terms u, ∑ v : Fin m, if i ∈ terms v then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ _i ∈ terms u, k := Finset.sum_le_sum fun i _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact hread i
          _ = k * (terms u).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hwu_pos : 0 < (terms u).card := by
        have h1 : 48 * k ≤ (terms u).card := by
          have h2 : 48 * k ≤ w0 k := by
            unfold w0
            calc 48 * k = 8 * k * 6 := by ring
              _ ≤ 8 * k * (2 * Nat.log 2 k + 6) := Nat.mul_le_mul_left _ (by omega)
          exact le_trans h2 (hw u)
        omega
      have hmul : OvHeavy.card * (terms u).card ≤ (2 * k) * (terms u).card := by
        calc OvHeavy.card * (terms u).card ≤ 2 * (k * (terms u).card) := by omega
          _ = (2 * k) * (terms u).card := by ring
      exact Nat.le_of_mul_le_mul_right hmul hwu_pos
    have hheavy : ∑ v ∈ OvHeavy, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card ≤
        (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ (terms u).card := by
      calc ∑ v ∈ OvHeavy, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card
          ≤ ∑ _v ∈ OvHeavy, (1 / 2 : ℝ) ^ (terms u).card :=
            Finset.sum_le_sum fun v _ => pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Finset.card_le_card Finset.subset_union_left)
        _ = (OvHeavy.card : ℝ) * (1 / 2 : ℝ) ^ (terms u).card := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ (terms u).card := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hheavy_card
    linarith
  -- Combine all pairs (u, v):
  have htot_pairs : ∑ u : Fin m, ∑ v : Fin m, (1 / 2 : ℝ) ^ (terms u ∪ terms v).card ≤
      Λ ^ 2 + (4 * (k : ℝ) + 3) * Λ := by
    have hpt : ∀ u v : Fin m,
        (1 / 2 : ℝ) ^ (terms u ∪ terms v).card ≤
          (if Disjoint (terms u) (terms v) then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) +
          (if u = v then (1 / 2 : ℝ) ^ (terms u).card else 0) +
          (if u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card
           then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) +
          (if v ≠ u ∧ ¬ Disjoint (terms v) (terms u) ∧ (terms v).card ≤ (terms u).card
           then (1 / 2 : ℝ) ^ (terms v ∪ terms u).card else 0) := fun u v => by
      have hnn : ∀ (P : Prop) [Decidable P] (t : ℝ), 0 ≤ t → 0 ≤ if P then t else 0 :=
        fun _ _ _ ht => by split_ifs <;> linarith
      have h1_nn : 0 ≤ if Disjoint (terms u) (terms v) then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0 :=
        hnn _ _ (by positivity)
      have h2_nn : 0 ≤ if u = v then (1 / 2 : ℝ) ^ (terms u).card else 0 := hnn _ _ (by positivity)
      have h3_nn : 0 ≤ if u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card
        then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0 := hnn _ _ (by positivity)
      have h4_nn : 0 ≤ if v ≠ u ∧ ¬ Disjoint (terms v) (terms u) ∧ (terms v).card ≤ (terms u).card
        then (1 / 2 : ℝ) ^ (terms v ∪ terms u).card else 0 := hnn _ _ (by positivity)
      by_cases hd : Disjoint (terms u) (terms v)
      · have h1 : (if Disjoint (terms u) (terms v) then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) =
            (1 / 2 : ℝ) ^ (terms u ∪ terms v).card := if_pos hd
        linarith
      · by_cases heq : u = v
        · subst heq
          have h2 : (if u = u then (1 / 2 : ℝ) ^ (terms u).card else 0) =
              (1 / 2 : ℝ) ^ (terms u ∪ terms u).card := by rw [if_pos rfl, Finset.union_idempotent]
          linarith
        · rcases le_total (terms u).card (terms v).card with hle | hle
          · have h3 : (if u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card
                then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) =
                (1 / 2 : ℝ) ^ (terms u ∪ terms v).card := if_pos ⟨heq, hd, hle⟩
            linarith
          · have hnd' : ¬ Disjoint (terms v) (terms u) := fun h => hd h.symm
            have h4 : (if v ≠ u ∧ ¬ Disjoint (terms v) (terms u) ∧ (terms v).card ≤ (terms u).card
                then (1 / 2 : ℝ) ^ (terms v ∪ terms u).card else 0) =
                (1 / 2 : ℝ) ^ (terms u ∪ terms v).card := by
              rw [if_pos ⟨Ne.symm heq, hnd', hle⟩, Finset.union_comm]
            linarith
    have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun u _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun v _ => hpt u v
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have hdiag : ∑ u : Fin m, ∑ v : Fin m, (if u = v then (1 / 2 : ℝ) ^ (terms u).card else 0) = Λ := by
      refine Finset.sum_congr rfl fun u _ => by simp
    have hov1 : ∑ u : Fin m, ∑ v : Fin m,
        (if u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card
         then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) ≤ (2 * (k : ℝ) + 1) * Λ := by
      have h1 : ∀ u : Fin m, ∑ v : Fin m,
          (if u ≠ v ∧ ¬ Disjoint (terms u) (terms v) ∧ (terms u).card ≤ (terms v).card
           then (1 / 2 : ℝ) ^ (terms u ∪ terms v).card else 0) ≤
          (2 * (k : ℝ) + 1) * (1 / 2 : ℝ) ^ (terms u).card := fun u => by
        rw [← Finset.sum_filter]; exact hov_one u
      calc _ ≤ ∑ u : Fin m, (2 * (k : ℝ) + 1) * (1 / 2 : ℝ) ^ (terms u).card := Finset.sum_le_sum fun u _ => h1 u
        _ = (2 * (k : ℝ) + 1) * Λ := (Finset.mul_sum ..).symm
    have hov2 : ∑ u : Fin m, ∑ v : Fin m,
        (if v ≠ u ∧ ¬ Disjoint (terms v) (terms u) ∧ (terms v).card ≤ (terms u).card
         then (1 / 2 : ℝ) ^ (terms v ∪ terms u).card else 0) ≤ (2 * (k : ℝ) + 1) * Λ := by
      rw [Finset.sum_comm]; exact hov1
    linarith
  rw [hexpand]
  exact le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v) htot_pairs

private lemma jensen_psi_bound {n k : ℕ} (f : (Fin n → Bool) → Bool) (B : ℝ) (hB : 0 < B)
    (hV : 0 < varF f)
    (hPsi : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      B * varF f) :
    spectralEntropy f ≤
      (((6 * k + 18 : ℕ) : ℝ)) * totalInfluence f + 8 * Real.logb 2 B * varF f := by
  set V := varF f
  set C := ((6 * k + 16 : ℕ) : ℝ)
  set A := Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ fourier f S ≠ 0)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpt : ∀ S ∈ A,
      fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) -
        (C * Real.log 2) * ((S.card : ℝ) * fourier f S ^ 2) -
        (8 * Real.log B) * fourier f S ^ 2 ≤
      (8 / B) * ((2 : ℝ) ^ (-(C / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4)) -
        8 * fourier f S ^ 2 := by
    intro S hS
    have hfne : fourier f S ≠ 0 := (Finset.mem_filter.mp hS).2.2
    set t := |fourier f S|
    have ht_pos : 0 < t := abs_pos.mpr hfne
    set q := (2 : ℝ) ^ (-(C / 8) * (S.card : ℝ))
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    set u := q * t ^ (-(1 : ℝ) / 4) / B
    have hu_pos : 0 < u := div_pos (mul_pos hq_pos (Real.rpow_pos_of_pos ht_pos _)) hB
    have hg := Real.log_le_sub_one_of_pos hu_pos
    have hlog_u : Real.log u = (1 / 8 : ℝ) * Real.log (1 / fourier f S ^ 2) -
        (C / 8) * Real.log 2 * (S.card : ℝ) - Real.log B := by
      dsimp only [u, q]
      rw [Real.log_div (ne_of_gt (mul_pos hq_pos (Real.rpow_pos_of_pos ht_pos _))) (ne_of_gt hB),
        Real.log_mul (ne_of_gt hq_pos) (ne_of_gt (Real.rpow_pos_of_pos ht_pos _)),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow ht_pos,
        show fourier f S ^ 2 = t ^ 2 from (sq_abs _).symm, one_div (t ^ 2), Real.log_inv, Real.log_pow]
      push_cast; ring
    rw [hlog_u] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 8 * fourier f S ^ 2)
    have hpow : t ^ 2 * t ^ (-(1 : ℝ) / 4) = t ^ ((7 : ℝ) / 4) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; norm_num
    have hrhs : 8 * fourier f S ^ 2 * (u - 1) =
        (8 / B) * (q * t ^ ((7 : ℝ) / 4)) - 8 * fourier f S ^ 2 := by
      dsimp only [u]
      rw [show fourier f S ^ 2 = t ^ 2 from (sq_abs _).symm]
      calc 8 * t ^ 2 * (q * t ^ (-(1 : ℝ) / 4) / B - 1)
          = (8 / B) * (q * (t ^ 2 * t ^ (-(1 : ℝ) / 4))) - 8 * t ^ 2 := by ring
        _ = (8 / B) * (q * t ^ ((7 : ℝ) / 4)) - 8 * t ^ 2 := by rw [hpow]
    have hlhs : 8 * fourier f S ^ 2 * ((1 / 8 : ℝ) * Real.log (1 / fourier f S ^ 2) -
        (C / 8) * Real.log 2 * (S.card : ℝ) - Real.log B) =
        fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) -
          (C * Real.log 2) * ((S.card : ℝ) * fourier f S ^ 2) -
          (8 * Real.log B) * fourier f S ^ 2 := by ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hA_I : ∑ S ∈ A, (S.card : ℝ) * fourier f S ^ 2 = totalInfluence f := by
    symm; unfold totalInfluence
    refine (Finset.sum_subset (Finset.subset_univ A) fun S _ hnot => ?_).symm
    by_cases hS : S = ∅
    · subst hS; simp
    · have hf0 : fourier f S = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hne⟩)
      simp [hf0]
  have hA_V : ∑ S ∈ A, fourier f S ^ 2 = V := by
    symm; dsimp only [V]; rw [varF_eq_sum_nonempty]
    refine (Finset.sum_subset (fun S hS => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩)
      fun S hS hnot => ?_).symm
    have hSne := Finset.ne_of_mem_erase hS
    have hf0 : fourier f S = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hne⟩)
    simp [hf0]
  have hA_Psi : ∑ S ∈ A, (2 : ℝ) ^ (-(C / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤ B * V := by
    have hsub : A ⊆ Finset.univ.erase (∅ : Finset (Fin n)) :=
      fun S hS => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hPsi
  rw [hA_I, hA_V] at hsum
  have hrhs_le0 : (8 / B) * (∑ S ∈ A, (2 : ℝ) ^ (-(C / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4)) -
      8 * V ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hA_Psi (by positivity : (0 : ℝ) ≤ 8 / B)
    have h2 : (8 / B) * (B * V) = 8 * V := by field_simp [ne_of_gt hB]
    linarith
  have hnat : ∑ S ∈ A, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) ≤
      (C * Real.log 2) * totalInfluence f + (8 * Real.log B) * V := by linarith
  have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) ≤
      C * totalInfluence f + 8 * Real.logb 2 B * V := by
    have heqA : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
        (∑ S ∈ A, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)) / Real.log 2 := by
      have h1 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
          ∑ S ∈ A, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
        symm
        refine Finset.sum_subset (fun S hS => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩)
          fun S hS hnot => ?_
        have hSne := Finset.ne_of_mem_erase hS
        have hf0 : fourier f S = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hne⟩)
        simp [hf0]
      rw [h1, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by rw [Real.logb, mul_div_assoc]
    rw [heqA, div_le_iff₀ hlog2_pos]
    have hrew : (C * totalInfluence f + 8 * Real.logb 2 B * V) * Real.log 2 =
        (C * Real.log 2) * totalInfluence f + (8 * Real.log B) * V := by
      rw [Real.logb]; field_simp [ne_of_gt hlog2_pos]
    rw [hrew]; exact hnat
  have hsplit : spectralEntropy f =
      fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) +
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
    unfold spectralEntropy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have h0 := empty_entropy_le_two_totalInfluence f
  have hC18 : ((6 * k + 18 : ℕ) : ℝ) = C + 2 := by dsimp only [C]; push_cast; ring
  rw [hC18]; linarith

private lemma readk_case2A {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool)
    {Λ μ : ℝ} (hV : 0 < varF f) (hΛ_pos : 0 < Λ) (hΛ_small : Λ ≤ 1 / 2)
    (hV_eq : varF f = 4 * μ * (1 - μ))
    (hPsi_le : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      4 * (Real.exp Λ - 1))
    (hmarkov : 1 - μ ≤ Λ) (hpz : Λ / (Λ + (4 * (k : ℝ) + 3)) ≤ 1 - μ) :
    spectralEntropy f ≤
      (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk1_ge1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hV_le_I := varF_le_totalInfluence f
  have hI_nn := totalInfluence_nonneg f
  have hμ_ge : 1 / 2 ≤ μ := by linarith
  have h1mu_ge : Λ / (4 * (k : ℝ) + 4) ≤ 1 - μ := by
    have hden : Λ + (4 * (k : ℝ) + 3) ≤ 4 * (k : ℝ) + 4 := by linarith
    exact le_trans (div_le_div_of_nonneg_left (le_of_lt hΛ_pos) (by positivity) hden) hpz
  have hV_ge : Λ / (2 * (k : ℝ) + 2) ≤ varF f := by
    rw [hV_eq]
    have h1 : 2 * (1 - μ) ≤ 4 * μ * (1 - μ) := by nlinarith
    have h2 : 2 * (Λ / (4 * (k : ℝ) + 4)) = Λ / (2 * (k : ℝ) + 2) := by
      field_simp [show (4 * (k : ℝ) + 4) ≠ 0 by positivity, show (2 * (k : ℝ) + 2) ≠ 0 by positivity]
      ring
    linarith
  have hexp_sub : Real.exp Λ - 1 ≤ 2 * Λ := by
    have h1mt : 0 < 1 - Λ := by linarith
    have hle := Real.add_one_le_exp (-Λ)
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos Λ))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hexp_le_inv : Real.exp Λ ≤ 1 / (1 - Λ) := by
      rw [le_div_iff₀ h1mt]; linarith
    have hinv_le : 1 / (1 - Λ) - 1 ≤ 2 * Λ := by
      rw [div_sub_one (ne_of_gt h1mt), div_le_iff₀ h1mt]
      nlinarith
    linarith
  set B := 16 * ((k : ℝ) + 1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hPsi_B : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      B * varF f := by
    have hmul : 8 * Λ ≤ B * varF f := by
      dsimp only [B]
      have h1 := mul_le_mul_of_nonneg_left hV_ge (by positivity : (0 : ℝ) ≤ 16 * ((k : ℝ) + 1))
      have h2 : 16 * ((k : ℝ) + 1) * (Λ / (2 * (k : ℝ) + 2)) = 8 * Λ := by
        field_simp [show (2 * (k : ℝ) + 2) ≠ 0 by positivity]; ring
      linarith
    linarith
  have hJ := jensen_psi_bound f B hB_pos hV hPsi_B
  have hlogB : Real.logb 2 B = 4 + Real.logb 2 ((k : ℝ) + 1) := by
    dsimp only [B]
    rw [Real.logb_mul (by norm_num) (ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1)),
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  rw [hlogB] at hJ
  have hcoeff : (((6 * k + 18 : ℕ) : ℝ)) + 8 * (4 + Real.logb 2 ((k : ℝ) + 1)) ≤
      24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ) := by
    push_cast; nlinarith
  have hlogB_nn : 0 ≤ 8 * (4 + Real.logb 2 ((k : ℝ) + 1)) := by linarith
  have hstep1 : (((6 * k + 18 : ℕ) : ℝ)) * totalInfluence f + 8 * (4 + Real.logb 2 ((k : ℝ) + 1)) * varF f ≤
      ((((6 * k + 18 : ℕ) : ℝ)) + 8 * (4 + Real.logb 2 ((k : ℝ) + 1))) * totalInfluence f := by
    nlinarith
  exact le_trans hJ (le_trans hstep1 (mul_le_mul_of_nonneg_right hcoeff hI_nn))

private lemma readk_case2B {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool)
    {Λ μ : ℝ} (hV : 0 < varF f) (hΛ_gt : 1 / 2 < Λ) (hμ_half : 1 / 2 ≤ μ)
    (hV_eq : varF f = 4 * μ * (1 - μ))
    (hPsi_le : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      4 * (Real.exp Λ - 1))
    (hfin : μ ≤ Real.exp (-Λ / (k : ℝ))) (hpz : Λ / (Λ + (4 * (k : ℝ) + 3)) ≤ 1 - μ) :
    spectralEntropy f ≤
      (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk1_ge1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hV_le_I := varF_le_totalInfluence f
  have hI_nn := totalInfluence_nonneg f
  have h1mu_ge : 1 / (8 * (k : ℝ) + 7) ≤ 1 - μ := by
    have hinc : 1 / (8 * (k : ℝ) + 7) ≤ Λ / (Λ + (4 * (k : ℝ) + 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hinc hpz
  have hV_ge : 2 / (8 * (k : ℝ) + 7) ≤ varF f := by
    rw [hV_eq]
    have h1mu_nn : 0 ≤ 1 - μ := le_trans (by positivity) h1mu_ge
    have h1 : 2 * (1 - μ) ≤ 4 * μ * (1 - μ) := by nlinarith
    have h2 : 2 / (8 * (k : ℝ) + 7) = 2 * (1 / (8 * (k : ℝ) + 7)) := by ring
    linarith
  have hexpΛ : Real.exp Λ ≤ (2 : ℝ) ^ k := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-Λ / (k : ℝ)) := le_trans hμ_half hfin
    have h2 := Real.log_le_log (by norm_num) h1
    rw [Real.log_exp, one_div, Real.log_inv] at h2
    have h3 : Λ ≤ (k : ℝ) * Real.log 2 := by
      have := (le_div_iff₀ hk_pos).mp h2; linarith
    calc Real.exp Λ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h3
      _ = (2 : ℝ) ^ k := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  set B := 16 * ((k : ℝ) + 1) * (2 : ℝ) ^ k
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hPsi_B : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      B * varF f := by
    have h4 : 4 * (2 : ℝ) ^ k ≤ B * varF f := by
      dsimp only [B]
      have h1 : 4 ≤ 16 * ((k : ℝ) + 1) * (2 / (8 * (k : ℝ) + 7)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      have h2 : 16 * ((k : ℝ) + 1) * (2 / (8 * (k : ℝ) + 7)) ≤ 16 * ((k : ℝ) + 1) * varF f :=
        mul_le_mul_of_nonneg_left hV_ge (by positivity)
      have h3 : 4 * (2 : ℝ) ^ k ≤ (16 * ((k : ℝ) + 1) * varF f) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
      linarith
    linarith
  have hJ := jensen_psi_bound f B hB_pos hV hPsi_B
  have hlogB : Real.logb 2 B = 4 + Real.logb 2 ((k : ℝ) + 1) + (k : ℝ) := by
    dsimp only [B]
    have h16k1 : Real.logb 2 (16 * ((k : ℝ) + 1)) = 4 + Real.logb 2 ((k : ℝ) + 1) := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1)),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [Real.logb_mul (ne_of_gt (by positivity : (0 : ℝ) < 16 * ((k : ℝ) + 1)))
        (ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)),
      h16k1, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hlogB] at hJ
  have hcoeff : (((6 * k + 18 : ℕ) : ℝ)) + 8 * (4 + Real.logb 2 ((k : ℝ) + 1) + (k : ℝ)) ≤
      24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ) := by
    push_cast; nlinarith
  have hlogB_nn : 0 ≤ 8 * (4 + Real.logb 2 ((k : ℝ) + 1) + (k : ℝ)) := by linarith
  have hstep1 : (((6 * k + 18 : ℕ) : ℝ)) * totalInfluence f +
      8 * (4 + Real.logb 2 ((k : ℝ) + 1) + (k : ℝ)) * varF f ≤
      ((((6 * k + 18 : ℕ) : ℝ)) + 8 * (4 + Real.logb 2 ((k : ℝ) + 1) + (k : ℝ))) * totalInfluence f := by
    nlinarith
  exact le_trans hJ (le_trans hstep1 (mul_le_mul_of_nonneg_right hcoeff hI_nn))

private lemma readk_case2C {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool)
    {Λ : ℝ} (hV : 0 < varF f)
    (hμ_pos : 0 < avg (fun x => if f x then (0 : ℝ) else 1))
    (hμ_half : avg (fun x => if f x then (0 : ℝ) else 1) < 1 / 2)
    (hV_eq : varF f = 4 * avg (fun x => if f x then (0 : ℝ) else 1) *
      (1 - avg (fun x => if f x then (0 : ℝ) else 1)))
    (hPsi_le : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      4 * (Real.exp Λ - 1))
    (hfin : avg (fun x => if f x then (0 : ℝ) else 1) ≤ Real.exp (-Λ / (k : ℝ))) :
    spectralEntropy f ≤
      (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f := by
  set μ := avg (fun x => if f x then (0 : ℝ) else 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk1_ge1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hI_nn := totalInfluence_nonneg f
  have hV_ge : 2 * μ ≤ varF f := by rw [hV_eq]; nlinarith
  have hV_le : varF f ≤ 4 * μ := by rw [hV_eq]; nlinarith
  have hexpΛ : Real.exp Λ ≤ μ⁻¹ ^ k := by
    have h1 := Real.log_le_log hμ_pos hfin
    rw [Real.log_exp] at h1
    have h2 : Λ ≤ (k : ℝ) * (-Real.log μ) := by
      have := (le_div_iff₀ hk_pos).mp h1; linarith
    calc Real.exp Λ ≤ Real.exp ((k : ℝ) * (-Real.log μ)) := Real.exp_le_exp.mpr h2
      _ = Real.exp (Real.log (μ⁻¹ ^ k)) := by
          rw [Real.log_pow, Real.log_inv]
      _ = μ⁻¹ ^ k := Real.exp_log (pow_pos (inv_pos.mpr hμ_pos) k)
  set B := 2 * μ⁻¹ ^ (k + 1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hPsi_B : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      B * varF f := by
    have h1 : 4 * μ⁻¹ ^ k ≤ B * varF f := by
      have h2 : B * (2 * μ) = 4 * μ⁻¹ ^ k := by
        dsimp only [B]; rw [pow_succ]; field_simp [ne_of_gt hμ_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_left hV_ge (le_of_lt hB_pos)
      linarith
    linarith
  have hJ := jensen_psi_bound f B hB_pos hV hPsi_B
  have hlogB : Real.logb 2 B = 1 + ((k : ℝ) + 1) * Real.logb 2 (1 / μ) := by
    dsimp only [B]
    rw [Real.logb_mul (by norm_num) (ne_of_gt (pow_pos (inv_pos.mpr hμ_pos) (k + 1))),
      Real.logb_self_eq_one one_lt_two, Real.logb_pow, one_div]; push_cast; ring
  have hhh : 2 * μ * Real.logb 2 (1 / μ) ≤ totalInfluence f := by
    have h1 := harper_hart f
    have hneg : Real.negMulLog μ = μ * Real.log (1 / μ) := by
      unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
    rw [hneg] at h1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
    linarith
  have hlog1mu_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / μ) := by
    have h2le : (2 : ℝ) ≤ 1 / μ := by rw [le_div_iff₀ hμ_pos]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (1 / μ) := Real.logb_le_logb_of_le one_lt_two (by norm_num) h2le
  have h2mu_le_I : 2 * μ ≤ totalInfluence f := by nlinarith
  have hBV : 8 * Real.logb 2 B * varF f ≤ (16 * (k : ℝ) + 32) * totalInfluence f := by
    rw [hlogB]
    have h1 : 8 * (1 + ((k : ℝ) + 1) * Real.logb 2 (1 / μ)) * varF f ≤
        8 * (1 + ((k : ℝ) + 1) * Real.logb 2 (1 / μ)) * (4 * μ) :=
      mul_le_mul_of_nonneg_left hV_le (by positivity)
    have h2 : 8 * (1 + ((k : ℝ) + 1) * Real.logb 2 (1 / μ)) * (4 * μ) =
        16 * (2 * μ) + 16 * ((k : ℝ) + 1) * (2 * μ * Real.logb 2 (1 / μ)) := by ring
    have h3 : 16 * ((k : ℝ) + 1) * (2 * μ * Real.logb 2 (1 / μ)) ≤
        16 * ((k : ℝ) + 1) * totalInfluence f :=
      mul_le_mul_of_nonneg_left hhh (by positivity)
    linarith
  have hcoeff : (((6 * k + 18 : ℕ) : ℝ)) + (16 * (k : ℝ) + 32) ≤
      24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ) := by
    push_cast; nlinarith
  have htot : (((6 * k + 18 : ℕ) : ℝ)) * totalInfluence f + 8 * Real.logb 2 B * varF f ≤
      ((((6 * k + 18 : ℕ) : ℝ)) + (16 * (k : ℝ) + 32)) * totalInfluence f := by linarith
  exact le_trans hJ (le_trans htot (mul_le_mul_of_nonneg_right hcoeff hI_nn))

private lemma readk_case2 {n m k : ℕ} (hk : 1 ≤ k) (terms : Fin m → Finset (Fin n))
    (pol : Fin m → Fin n → Bool) (f : (Fin n → Bool) → Bool) (hV : 0 < varF f)
    (hread : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k)
    (hf : ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i)
    (hw : ∀ j : Fin m, w0 k ≤ (terms j).card) :
    spectralEntropy f ≤
      (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f := by
  set Λ := ∑ j : Fin m, (1 / 2 : ℝ) ^ (terms j).card
  set μ := avg (fun x => if f x then (0 : ℝ) else 1)
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => by positivity
  have hμ_nn : 0 ≤ μ := avg_nonneg fun x => by split_ifs <;> norm_num
  have hμ_le1 : μ ≤ 1 := by
    have h := avg_mono (g₁ := fun x => if f x then (0 : ℝ) else 1)
      (g₂ := fun _ : Fin n → Bool => (1 : ℝ)) (fun x => by split_ifs <;> norm_num)
    rwa [avg_const] at h
  have hf0_eq : fourier f ∅ = 2 * μ - 1 := by
    rw [fourier_eq_fhat]; unfold fhat
    have h1 : ∀ x : Fin n → Bool, sgn (f x) * chi ∅ x =
        (2 : ℝ) * (if f x then (0 : ℝ) else 1) + (-1 : ℝ) := fun x => by
      simp only [chi, Finset.prod_empty, mul_one]; cases f x <;> norm_num [sgn]
    simp_rw [h1]; rw [avg_add, avg_const_mul, avg_const]; dsimp only [μ]; ring
  have hV_eq : varF f = 4 * μ * (1 - μ) := by unfold varF; rw [hf0_eq]; ring
  have hμ_pos : 0 < μ := by
    by_contra hle; push Not at hle; rw [le_antisymm hle hμ_nn] at hV_eq; linarith
  have hΛ_pos : 0 < Λ := by
    by_contra hle; push Not at hle
    have hΛ0 : Λ = 0 := le_antisymm hle hΛ_nn
    have hm0 : m = 0 := by
      by_contra hne
      have hpos := Finset.single_le_sum (f := fun j : Fin m => (1 / 2 : ℝ) ^ (terms j).card)
        (fun _ _ => by positivity) (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin m))
      have hgt : (0 : ℝ) < (1 / 2 : ℝ) ^ (terms ⟨0, Nat.pos_of_ne_zero hne⟩).card := by positivity
      linarith
    have hff : ∀ x : Fin n → Bool, f x = false := fun x => by
      cases h : f x
      · rfl
      · obtain ⟨j, _⟩ := (hf x).mp h; exact Fin.elim0 (hm0 ▸ j)
    have hμ1 : μ = 1 := by dsimp only [μ]; simp_rw [hff]; simp [avg_const]
    rw [hμ1] at hV_eq; linarith
  have hPsi_le : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (2 : ℝ) ^ (-(((6 * k + 16 : ℕ) : ℝ) / 8) * (S.card : ℝ)) * |fourier f S| ^ ((7 : ℝ) / 4) ≤
      4 * (Real.exp Λ - 1) := by
    have h1 := mgf_holder_swap terms pol f hread hf
    have h2 := cluster_expansion terms Finset.univ
    have h3 := sigma_conn_le_Lambda hk terms hread hw
    have hempty : (2 : ℝ) ^ (-(5 : ℝ) / 4 * (((∅ : Finset (Fin m)).biUnion terms).card : ℝ)) = 1 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Fin m))), hempty] at h2
    have hexp_mono := Real.exp_le_exp.mpr h3
    linarith
  have hfin : μ ≤ Real.exp (-Λ / (k : ℝ)) := finner_dnf_mu hk terms pol f hread hf
  let X : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin m, termInd (terms j) (pol j) x
  have hEX : avg X = Λ := by
    dsimp only [X, Λ]; rw [avg_sum]; exact Finset.sum_congr rfl fun j _ => avg_termInd _ _
  have hX_eq : ∀ x : Fin n → Bool, X x = X x * (if f x then (1 : ℝ) else 0) := fun x => by
    by_cases hfx : f x = true
    · simp [hfx]
    · rw [if_neg hfx, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold termInd; rw [if_neg (fun hall => hfx ((hf x).mpr ⟨j, hall⟩))]
  have hprob1 : avg (fun x => if f x then (1 : ℝ) else 0) = 1 - μ := by
    have h1 : (fun x : Fin n → Bool => if f x then (1 : ℝ) else 0) =
        fun x => (1 : ℝ) + (-1 : ℝ) * (if f x then (0 : ℝ) else 1) := funext fun x => by cases f x <;> norm_num
    rw [h1, avg_add, avg_const, avg_const_mul]; dsimp only [μ]; ring
  have hmarkov : 1 - μ ≤ Λ := by
    rw [← hprob1, ← hEX]
    refine avg_mono fun x => ?_
    by_cases hfx : f x = true
    · rw [if_pos hfx]
      obtain ⟨j, hj⟩ := (hf x).mp hfx
      have h1 := Finset.single_le_sum (f := fun j : Fin m => termInd (terms j) (pol j) x)
        (fun j _ => by unfold termInd; split_ifs <;> norm_num) (Finset.mem_univ j)
      unfold termInd at h1; rw [if_pos hj] at h1; exact h1
    · rw [if_neg hfx]; exact Finset.sum_nonneg fun j _ => by unfold termInd; split_ifs <;> norm_num
  have hpz : Λ / (Λ + (4 * (k : ℝ) + 3)) ≤ 1 - μ := by
    have hcs := avg_mul_sq_le X (fun x => if f x then (1 : ℝ) else 0)
    have hX_rew : avg (fun x => X x * (if f x then (1 : ℝ) else 0)) = Λ := by
      rw [← hEX]; congr 1; funext x; exact (hX_eq x).symm
    have hsq1 : avg (fun x => (if f x then (1 : ℝ) else 0) ^ 2) = 1 - μ := by
      rw [← hprob1]; congr 1; funext x; split_ifs <;> norm_num
    rw [hX_rew, hsq1] at hcs
    have hEX2 := paley_zygmund_second_moment hk terms pol hread hw
    have h1mu_nn : 0 ≤ 1 - μ := by linarith
    have hprod : Λ ^ 2 ≤ (Λ ^ 2 + (4 * (k : ℝ) + 3) * Λ) * (1 - μ) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hEX2 h1mu_nn)
    have hden_pos : 0 < Λ + (4 * (k : ℝ) + 3) := by linarith [hΛ_pos, Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  by_cases hΛ_small : Λ ≤ 1 / 2
  · exact readk_case2A hk f hV hΛ_pos hΛ_small hV_eq hPsi_le hmarkov hpz
  · push Not at hΛ_small
    by_cases hμ_half : 1 / 2 ≤ μ
    · exact readk_case2B hk f hV hΛ_small hμ_half hV_eq hPsi_le hfin hpz
    · push Not at hμ_half
      exact readk_case2C hk f hV hμ_pos hμ_half hV_eq hPsi_le hfin

private lemma readk_restrict {m n k : ℕ} (i : Fin (n + 1)) (b : Bool)
    (terms : Fin m → Finset (Fin (n + 1))) (pol : Fin m → Fin (n + 1) → Bool)
    (f : (Fin (n + 1) → Bool) → Bool)
    (hread : ∀ u : Fin (n + 1), (Finset.univ.filter (fun j : Fin m => u ∈ terms j)).card ≤ k)
    (hf : ∀ x : Fin (n + 1) → Bool, f x = true ↔ ∃ j : Fin m, ∀ u ∈ terms j, x u = pol j u) :
    ∃ (m' : ℕ) (terms' : Fin m' → Finset (Fin n)) (pol' : Fin m' → Fin n → Bool),
      (∀ u : Fin n, (Finset.univ.filter (fun j : Fin m' => u ∈ terms' j)).card ≤ k) ∧
      ∀ y : Fin n → Bool, restrict i b f y = true ↔ ∃ j : Fin m', ∀ u ∈ terms' j, y u = pol' j u := by
  classical
  let alive : Finset (Fin m) := Finset.univ.filter (fun j => i ∈ terms j → pol j i = b)
  let e : Fin alive.card ≃ {j : Fin m // j ∈ alive} := (Fintype.equivFinOfCardEq (Fintype.card_coe alive)).symm
  refine ⟨alive.card,
    fun r => Finset.univ.filter (fun u : Fin n => i.succAbove u ∈ terms (e r).1),
    fun r u => pol (e r).1 (i.succAbove u), ?_, ?_⟩
  · intro u
    have hinj : Function.Injective (fun r : Fin alive.card => (e r).1) :=
      fun r₁ r₂ h => e.injective (Subtype.ext h)
    calc (Finset.univ.filter (fun r : Fin alive.card =>
            u ∈ Finset.univ.filter (fun u' : Fin n => i.succAbove u' ∈ terms (e r).1))).card
        = ((Finset.univ.filter (fun r : Fin alive.card =>
            i.succAbove u ∈ terms (e r).1)).image (fun r => (e r).1)).card := by
          rw [Finset.card_image_of_injective _ hinj]
          congr 1; ext r; simp
      _ ≤ (Finset.univ.filter (fun j : Fin m => i.succAbove u ∈ terms j)).card := by
          refine Finset.card_le_card fun j hj => ?_
          rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      _ ≤ k := hread (i.succAbove u)
  · intro y
    unfold restrict
    rw [hf (i.insertNth (α := fun _ => Bool) b y)]
    constructor
    · rintro ⟨j, hj⟩
      have hjalive : j ∈ alive := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi => ?_⟩
        have h1 := hj i hi
        rw [Fin.insertNth_apply_same (α := fun _ => Bool)] at h1
        exact h1.symm
      refine ⟨e.symm ⟨j, hjalive⟩, fun u hu => ?_⟩
      have h1 : i.succAbove u ∈ terms j := by
        have h2 := (Finset.mem_filter.mp hu).2
        simpa [e.apply_symm_apply] using h2
      have h3 := hj (i.succAbove u) h1
      simpa [Fin.insertNth_apply_succAbove (α := fun _ => Bool), e.apply_symm_apply] using h3
    · rintro ⟨r, hr⟩
      refine ⟨(e r).1, fun u hu => ?_⟩
      revert hu
      refine Fin.succAboveCases i (fun hi => ?_) (fun u' hu' => ?_) u
      · have h1 := (Finset.mem_filter.mp (e r).2).2 hi
        rw [Fin.insertNth_apply_same (α := fun _ => Bool), h1]
      · have h1 := hr u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
        simpa [Fin.insertNth_apply_succAbove (α := fun _ => Bool)] using h1

private lemma case1_const_le {k : ℕ} (hk : 1 ≤ k) :
    ((w0 k : ℝ) + Real.logb 2 (w0 k : ℝ) + 6) ≤
      24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_nat_le : (Nat.log 2 k : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) + 1 := by
      have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    calc (Nat.log 2 k : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 k)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
  have hlogk1_ge1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 ((k : ℝ) + 1) := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hw0_eq : (w0 k : ℝ) = 8 * (k : ℝ) * (2 * (Nat.log 2 k : ℝ) + 6) := by
    unfold w0; push_cast; ring
  have hw0_le : (w0 k : ℝ) ≤ 16 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 48 * (k : ℝ) := by
    rw [hw0_eq]; nlinarith
  have hlog_w0 : Real.logb 2 (w0 k : ℝ) ≤ 3 * Real.logb 2 ((k : ℝ) + 1) + 9 := by
    have h1 : Real.logb 2 (w0 k : ℝ) =
        Real.logb 2 (8 * (k : ℝ)) + Real.logb 2 (2 * (Nat.log 2 k : ℝ) + 6) := by
      rw [hw0_eq, Real.logb_mul (ne_of_gt (by positivity : (0 : ℝ) < 8 * (k : ℝ)))
        (ne_of_gt (by positivity : (0 : ℝ) < 2 * (Nat.log 2 k : ℝ) + 6))]
    have h2 : Real.logb 2 (8 * (k : ℝ)) ≤ 3 + Real.logb 2 ((k : ℝ) + 1) := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ))),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      have hle := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (k : ℝ)) (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
      push_cast; linarith
    have h3 : Real.logb 2 (2 * (Nat.log 2 k : ℝ) + 6) ≤ 2 * (Nat.log 2 k : ℝ) + 6 := by
      have hm_le : ∀ t : ℕ, (t : ℝ) ≤ (2 : ℝ) ^ t := fun t => by exact_mod_cast Nat.lt_two_pow_self.le
      have hpow := hm_le (2 * Nat.log 2 k + 6)
      calc Real.logb 2 (2 * (Nat.log 2 k : ℝ) + 6)
          = Real.logb 2 (((2 * Nat.log 2 k + 6 : ℕ) : ℝ)) := by push_cast; rfl
        _ ≤ Real.logb 2 ((2 : ℝ) ^ (2 * Nat.log 2 k + 6)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
        _ = 2 * (Nat.log 2 k : ℝ) + 6 := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; push_cast; ring
    linarith
  nlinarith

private lemma fei_readk_dnf :
    ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
      (∃ (m : ℕ) (terms : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool),
        (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ terms j)).card ≤ k) ∧
        ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ i ∈ terms j, x i = pol j i) →
      spectralEntropy f ≤
        (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f := by
  intro n
  induction n with
  | zero =>
    intro k f hk _
    have hV : varF f = 0 := by
      rw [varF_eq_sum_nonempty]
      refine Finset.sum_eq_zero fun S hS => ?_
      exfalso; obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS); exact Fin.elim0 i
    rw [spectralEntropy_eq_zero_of_varF_zero f hV]
    have hlog_nn : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
      Real.logb_nonneg one_lt_two (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    exact mul_nonneg (by positivity) (totalInfluence_nonneg f)
  | succ n' ih =>
    intro k f hk ⟨m, terms, pol, hread, hf⟩
    set Ck := 24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)
    have hlog_nn : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
      Real.logb_nonneg one_lt_two (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    have hCk_nn : 0 ≤ Ck := by dsimp only [Ck]; positivity
    rcases eq_or_lt_of_le (varF_nonneg f) with hV0 | hVpos
    · rw [spectralEntropy_eq_zero_of_varF_zero f hV0.symm]
      exact mul_nonneg hCk_nn (totalInfluence_nonneg f)
    · by_cases hshort : ∃ j : Fin m, (terms j).card < w0 k
      · -- Case 1: peel via First-Cube Poincaré + Universal Shannon Step + IH
        obtain ⟨j₀, hj₀⟩ := hshort
        have hw0_pos : 1 ≤ w0 k := by
          unfold w0
          calc 1 ≤ 8 * 1 * 6 := by norm_num
            _ ≤ 8 * k * (2 * Nat.log 2 k + 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk) (by omega)
        have hconst : ∀ y : Fin (n' + 1) → Bool, (∀ u ∈ terms j₀, y u = pol j₀ u) → f y = true :=
          fun y hy => (hf y).mpr ⟨j₀, hy⟩
        obtain ⟨i, _, hi_pos, hpoinc⟩ :=
          first_cube_poincare hw0_pos f hVpos (terms j₀) (le_of_lt hj₀) (pol j₀) true hconst
        have hstep := universal_shannon_step f i hi_pos
        have hlog_step : Real.logb 2 (varF f / inflCoord f i) + 6 ≤ Ck := by
          have hw0_rpos : (0 : ℝ) < (w0 k : ℝ) := by exact_mod_cast hw0_pos
          have h1 : Real.logb 2 (varF f / inflCoord f i) ≤ Real.logb 2 ((w0 k : ℝ) * (2 : ℝ) ^ (w0 k)) :=
            Real.logb_le_logb_of_le one_lt_two (div_pos hVpos hi_pos) hpoinc
          have h2 : Real.logb 2 ((w0 k : ℝ) * (2 : ℝ) ^ (w0 k)) = (w0 k : ℝ) + Real.logb 2 (w0 k : ℝ) := by
            rw [Real.logb_mul (ne_of_gt hw0_rpos) (by positivity), Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, mul_one, add_comm]
          have h3 := case1_const_le hk
          dsimp only [Ck]; linarith
        have hih0 := ih k (restrict i false f) hk (readk_restrict i false terms pol f hread hf)
        have hih1 := ih k (restrict i true f) hk (readk_restrict i true terms pol f hread hf)
        have htot := totalInfluence_split i f
        have hmul_step : (Real.logb 2 (varF f / inflCoord f i) + 6) * inflCoord f i ≤ Ck * inflCoord f i :=
          mul_le_mul_of_nonneg_right hlog_step (le_of_lt hi_pos)
        have hlin : Ck * totalInfluence f =
            (Ck * totalInfluence (restrict i false f) + Ck * totalInfluence (restrict i true f)) / 2 +
            Ck * inflCoord f i := by rw [htot]; ring
        linarith
      · -- Case 2: all terms have width ≥ w0 k (zero induction!)
        push Not at hshort
        exact readk_case2 hk terms pol f hVpos hread hf hshort

private lemma fei_readk_cnf :
    ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
      (∃ (m : ℕ) (clauses : Fin m → Finset (Fin n)) (pol : Fin m → Fin n → Bool),
        (∀ i : Fin n, (Finset.univ.filter (fun j : Fin m => i ∈ clauses j)).card ≤ k) ∧
        ∀ x : Fin n → Bool, f x = true ↔ ∀ j : Fin m, ∃ i ∈ clauses j, x i = pol j i) →
      spectralEntropy f ≤
        (24 * (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) + 64 * (k : ℝ)) * totalInfluence f := by
  intro n k f hk ⟨m, clauses, pol, hread, hf⟩
  have hdnf : ∀ x : Fin n → Bool, (!f x) = true ↔ ∃ j : Fin m, ∀ i ∈ clauses j, x i = !pol j i := by
    intro x
    constructor
    · intro h
      have hff : f x = false := by cases hx : f x <;> simp_all
      have hnot : ¬ ∀ j : Fin m, ∃ i ∈ clauses j, x i = pol j i := fun hall => by
        have := (hf x).mpr hall; rw [hff] at this; exact Bool.false_ne_true this
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      refine ⟨j, fun i hi => ?_⟩
      have hne := hj i hi
      cases h1 : x i <;> cases h2 : pol j i <;> simp_all
    · rintro ⟨j, hj⟩
      by_contra hne
      have hft : f x = true := by cases hx : f x <;> simp_all
      obtain ⟨i, hi, heq⟩ := (hf x).mp hft j
      have h1 := hj i hi
      rw [heq] at h1
      cases hp : pol j i <;> simp [hp] at h1
  have hbound := fei_readk_dnf n k (fun x => !f x) hk ⟨m, clauses, fun j i => !pol j i, hread, hdnf⟩
  have hf_not : ∀ S : Finset (Fin n), fourier (fun x => !f x) S = -fourier f S := fun S => by
    rw [fourier_eq_fhat, fourier_eq_fhat]; unfold fhat
    have h1 : (fun x => sgn (!f x) * chi S x) = fun x => (-1 : ℝ) * (sgn (f x) * chi S x) :=
      funext fun x => by rw [sgn_not]; ring
    rw [h1, avg_const_mul]; ring
  have hH : spectralEntropy (fun x => !f x) = spectralEntropy f := by
    unfold spectralEntropy; refine Finset.sum_congr rfl fun S _ => by rw [hf_not, neg_sq]
  have hI : totalInfluence (fun x => !f x) = totalInfluence f := by
    unfold totalInfluence; refine Finset.sum_congr rfl fun S _ => by rw [hf_not, neg_sq]
  rwa [hH, hI] at hbound

end OMA.FEIR19H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R19.H1 :=
  ⟨OMA.FEIR19H1.fei_readk_dnf, OMA.FEIR19H1.fei_readk_cnf⟩
