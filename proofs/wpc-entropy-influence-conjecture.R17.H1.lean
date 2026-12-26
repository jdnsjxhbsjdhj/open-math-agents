import OMAReductions.R_wpc_entropy_influence_conjecture_R17

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R17.H1`
(5-Line Universal First-Cube Poincaré FEI for 100% of All `k`-DNFs, `k`-CNFs, and `k`-Decision Lists)

We prove all three conjuncts of `OMA.R_wpc_entropy_influence_conjecture_R17.H1` unconditionally:
for every `n : ℕ`, every `k ≥ 1`, and every Boolean function `f : (Fin n → Bool) → Bool`
computed by a `k`-DNF, a `k`-CNF, or a `k`-Decision List,
`spectralEntropy f ≤ (k + Real.logb 2 k + 6) * totalInfluence f`.

## Proof outline
1. **Cube Fourier Analysis & Coordinate Restriction**:
   For `i : Fin (m + 1)` and restrictions `f₀, f₁`, `f̂(T') = (f̂₀(T) + f̂₁(T)) / 2`,
   `f̂(insert i T') = (f̂₀(T) - f̂₁(T)) / 2`, `I(f) = (I(f₀) + I(f₁)) / 2 + I_i(f)`, and
   `H(f̂²) - (H(f̂₀²) + H(f̂₁²)) / 2 = (∑_T deltaNat |a_T| |b_T|) / log 2`.
2. **Exact Elementary Inequality & Universal Shannon Single-Coordinate Bound**:
   For `t ∈ [0, 1]`, `(1 + t)² log(1 + t) + (1 - t)² log(1 - t) ≤ 3 t²` (proved via two
   applications of `Convex.monotoneOn_of_deriv_nonneg` since the second derivative of the gap
   is `-2 log(1 - t²) ≥ 0`). Combined with Gibbs' inequality and `u log(1 / u) ≤ 1 / e`,
   this yields `Δ_i(H₂) ≤ (log₂(Var(f) / I_i(f)) + 6) * I_i(f)` for every Boolean `f` and
   every `i` with `I_i(f) > 0`.
3. **2-Line First-Cube Poincaré Floor**:
   By `Finset.induction_on S`, `4 * Pr[f(y) ≠ f(fixSubcube S x₀ y)] ≤ 2^|S| * ∑_{i ∈ S} I_i(f)`.
   Combined with `Var(f) ≤ 4 * Pr[f(y) ≠ v]`, whenever `f` is non-constant and constant on a
   subcube fixing `≤ k` coordinates `S`, there exists `i ∈ S` with `0 < I_i(f)` and
   `Var(f) / I_i(f) ≤ k * 2^k`.
4. **Closure under Restriction & Strong Induction on `n`**:
   `k`-Decision Lists are closed under coordinate restriction and pruning of unsatisfiable rules.
   Induction on `n` proves `spectralEntropy f ≤ (k + log₂ k + 6) * totalInfluence f` for all
   `k`-Decision Lists, and embedding `k`-DNFs and `k`-CNFs into `k`-Decision Lists closes all
   three conjuncts.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR17H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R17

/-! ### Part 1: Cube Fourier Basics & Coordinate Restriction -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, g x) / (2 : ℝ) ^ n

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def varF {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  1 - fourier f ∅ ^ 2

private noncomputable def inflCoord {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0

private def restrict {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (f : (Fin (m + 1) → Bool) → Bool) (y : Fin m → Bool) : Bool :=
  f (i.insertNth b y)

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

private lemma avg_mono {n : ℕ} {g₁ g₂ : (Fin n → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma abs_avg_le {n : ℕ} (g : (Fin n → Bool) → ℝ) : |avg g| ≤ avg (fun x => |g x|) := by
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private lemma fourier_eq_avg {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = avg (fun x => sgn (f x) * chi S x) := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier avg chi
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

private lemma avg_chi_mul {n : ℕ} (S T : Finset (Fin n)) :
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

private lemma sum_chi_mul_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    intro S; unfold chi; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 : ∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (x i) * sgn (y i)) =
      ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp
  rw [h2]
  split_ifs with hxy
  · subst hxy
    have h3 : ∀ i : Fin n, sgn (x i) * sgn (x i) + (1 : ℝ) = 2 := fun i => by
      rw [sgn_sq]; norm_num
    simp_rw [h3]
    simp
  · have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sgn]

private lemma fourier_expansion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), avg (fun y => g y * chi S y) * chi S x = g x := by
  have hsum : ∑ S : Finset (Fin n), avg (fun y => g y * chi S y) * chi S x =
      (∑ y : Fin n → Bool, g y * (∑ S : Finset (Fin n), chi S y * chi S x)) / (2 : ℝ) ^ n := by
    unfold avg
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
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
    ∑ S : Finset (Fin n), avg (fun x => g x * chi S x) ^ 2 = avg (fun x => g x ^ 2) := by
  have h1 : avg (fun x => g x ^ 2) =
      avg (fun x => (∑ S : Finset (Fin n), avg (fun y => g y * chi S y) * chi S x) *
        (∑ T : Finset (Fin n), avg (fun y => g y * chi T y) * chi T x)) := by
    congr 1; funext x; rw [fourier_expansion, sq]
  rw [h1]
  have h2 : (fun x => (∑ S : Finset (Fin n), avg (fun y => g y * chi S y) * chi S x) *
      (∑ T : Finset (Fin n), avg (fun y => g y * chi T y) * chi T x)) =
      fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (avg (fun y => g y * chi S y) * avg (fun y => g y * chi T y)) * (chi S x * chi T x) := by
    funext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [h2, avg_sum]
  symm
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [avg_sum]
  simp_rw [avg_const_mul, avg_chi_mul]
  rw [Finset.sum_eq_single S]
  · simp [sq]
  · intro T _ hTS; simp [Ne.symm hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_avg]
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

private lemma inflCoord_le_varF {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    inflCoord f i ≤ varF f := by
  rw [varF_eq_sum_nonempty]
  unfold inflCoord
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro S hS
  have hi : i ∈ S := (Finset.mem_filter.mp hS).2
  exact Finset.mem_erase.mpr ⟨Finset.ne_empty_of_mem hi, Finset.mem_univ S⟩

private lemma spectralEntropy_eq_zero_of_varF_zero {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hV : varF f = 0) : spectralEntropy f = 0 := by
  rw [varF_eq_sum_nonempty] at hV
  have hzero : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hV
  have hempty : fourier f ∅ ^ 2 = 1 := by
    have hp := parseval f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
    linarith
  unfold spectralEntropy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have h1 : fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) = 0 := by
    rw [hempty]; simp [Real.logb_one]
  have h2 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 :=
    Finset.sum_eq_zero fun S hS => by rw [hzero S hS, zero_mul]
  linarith

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma avg_insertNth {m : ℕ} (i : Fin (m + 1)) (g : (Fin (m + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin m → Bool => g (i.insertNth false y)) +
      avg (fun y : Fin m → Bool => g (i.insertNth true y))) / 2 := by
  unfold avg
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => i.insertNth p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp
      right_inv := fun x => by
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp
        · intro k; simp }
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  rw [pow_succ, ← add_div, div_div, mul_comm ((2 : ℝ) ^ m) 2]
  ring

private lemma chi_map_succAbove {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (T : Finset (Fin m)) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb i)) (i.insertNth b y) = chi T y := by
  unfold chi
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.succAboveEmb]

private lemma notMem_map_succAbove {m : ℕ} (i : Fin (m + 1)) (T : Finset (Fin m)) :
    i ∉ T.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb, Function.Embedding.coeFn_mk]
  rintro ⟨j, _, hj⟩
  exact Fin.succAbove_ne i j hj

private lemma fourier_map_succAbove {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier f (T.map (Fin.succAboveEmb i)) =
      (fourier (restrict i false f) T + fourier (restrict i true f) T) / 2 := by
  rw [fourier_eq_avg, avg_insertNth i, fourier_eq_avg, fourier_eq_avg]
  simp_rw [chi_map_succAbove]
  rfl

private lemma fourier_insert_map_succAbove {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier f (insert i (T.map (Fin.succAboveEmb i))) =
      (fourier (restrict i false f) T - fourier (restrict i true f) T) / 2 := by
  rw [fourier_eq_avg, avg_insertNth i, fourier_eq_avg, fourier_eq_avg]
  have h1 : ∀ b (y : Fin m → Bool),
      chi (insert i (T.map (Fin.succAboveEmb i))) (i.insertNth b y) = sgn b * chi T y := by
    intro b y
    unfold chi
    rw [Finset.prod_insert (notMem_map_succAbove i T), Fin.insertNth_apply_same]
    congr 1
    exact chi_map_succAbove i b T y
  simp_rw [h1]
  have hf : (fun y : Fin m → Bool => sgn (f (i.insertNth false y)) * (sgn false * chi T y)) =
      fun y => sgn (restrict i false f y) * chi T y := by
    funext y
    have hsf : sgn false = 1 := rfl
    rw [hsf]; unfold restrict; ring
  have ht : (fun y : Fin m → Bool => sgn (f (i.insertNth true y)) * (sgn true * chi T y)) =
      fun y => (-1 : ℝ) * (sgn (restrict i true f y) * chi T y) := by
    funext y
    have hst : sgn true = -1 := rfl
    rw [hst]; unfold restrict; ring
  rw [hf, ht, avg_const_mul]
  ring

private lemma fourier_restrict_false {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier (restrict i false f) T =
      fourier f (T.map (Fin.succAboveEmb i)) +
        fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
  rw [fourier_map_succAbove, fourier_insert_map_succAbove]
  ring

private lemma fourier_restrict_true {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier (restrict i true f) T =
      fourier f (T.map (Fin.succAboveEmb i)) -
        fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
  rw [fourier_map_succAbove, fourier_insert_map_succAbove]
  ring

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
          constructor
          · simp
          · ext j
            simp [Fin.succAboveEmb]
        · simp only [↓reduceIte, Prod.mk.injEq]
          constructor
          · simp
          · ext j
            simp [Fin.succAboveEmb, Fin.succAbove_ne]
      right_inv := fun S => by
        by_cases hi : i ∈ S
        · simp only [hi, decide_true, ↓reduceIte]
          ext x
          refine Fin.succAboveCases i ?_ ?_ x
          · simp [hi]
          · intro k
            simp [Fin.succAboveEmb, Fin.succAbove_ne]
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
          ext x
          refine Fin.succAboveCases i ?_ ?_ x
          · simp [hi]
          · intro k
            simp [Fin.succAboveEmb] }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by
    simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    ring

private lemma inflCoord_eq_sum_restrict {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    inflCoord f i =
      ∑ T : Finset (Fin m), fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 := by
  unfold inflCoord
  rw [sum_finset_split i]
  refine Finset.sum_congr rfl fun T _ => ?_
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
  push_cast
  ring

private lemma inflCoord_eq_avg_diff {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    inflCoord f i =
      avg (fun y : Fin m → Bool =>
        if restrict i false f y = restrict i true f y then (0 : ℝ) else 1) := by
  rw [inflCoord_eq_sum_restrict i]
  have hcoef : ∀ T : Finset (Fin m),
      fourier f (insert i (T.map (Fin.succAboveEmb i))) =
        avg (fun y => ((sgn (restrict i false f y) - sgn (restrict i true f y)) / 2) * chi T y) := by
    intro T
    rw [fourier_insert_map_succAbove i f T, fourier_eq_avg, fourier_eq_avg]
    have h1 : (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2 * chi T y) =
        fun y => (1 / 2 : ℝ) * (sgn (restrict i false f y) * chi T y) +
          (-1 / 2 : ℝ) * (sgn (restrict i true f y) * chi T y) := by
      funext y; ring
    rw [h1, avg_add, avg_const_mul, avg_const_mul]
    ring
  simp_rw [hcoef]
  rw [parseval_real]
  congr 1; funext y
  cases restrict i false f y <;> cases restrict i true f y <;> norm_num [sgn]

private lemma abs_fourier_singleton_le_inflCoord {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    |fourier f {i}| ≤ inflCoord f i := by
  have h1 : ({i} : Finset (Fin (m + 1))) = insert i ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i)) := by
    simp
  rw [h1, fourier_insert_map_succAbove i f ∅, fourier_eq_avg, fourier_eq_avg, inflCoord_eq_avg_diff i]
  have h2 : (avg (fun y => sgn (restrict i false f y) * chi ∅ y) -
      avg (fun y => sgn (restrict i true f y) * chi ∅ y)) / 2 =
      avg (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2) := by
    have h3 : (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2) =
        fun y => (1 / 2 : ℝ) * (sgn (restrict i false f y) * chi ∅ y) +
          (-1 / 2 : ℝ) * (sgn (restrict i true f y) * chi ∅ y) := by
      funext y; simp [chi]; ring
    rw [h3, avg_add, avg_const_mul, avg_const_mul]; ring
  rw [h2]
  calc |avg (fun y => (sgn (restrict i false f y) - sgn (restrict i true f y)) / 2)|
      ≤ avg (fun y => |(sgn (restrict i false f y) - sgn (restrict i true f y)) / 2|) :=
        abs_avg_le _
    _ = avg (fun y => if restrict i false f y = restrict i true f y then (0 : ℝ) else 1) := by
        congr 1; funext y
        cases restrict i false f y <;> cases restrict i true f y <;> norm_num [sgn]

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
      intro y
      funext j
      refine Fin.succAboveCases i ?_ ?_ j
      · simp
      · intro k; simp [Fin.succAbove_ne]
    have ht : ∀ y : Fin m → Bool,
        Function.update (i.insertNth true y : Fin (m + 1) → Bool) i
          (!((i.insertNth true y : Fin (m + 1) → Bool) i)) =
          (i.insertNth false y : Fin (m + 1) → Bool) := by
      intro y
      funext j
      refine Fin.succAboveCases i ?_ ?_ j
      · simp
      · intro k; simp [Fin.succAbove_ne]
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
      congr 1; funext y; rw [ht]; unfold restrict; by_cases h : f (i.insertNth false y) = f (i.insertNth true y) <;> simp [h, eq_comm]
    rw [havg1, havg2]; ring

/-! ### Part 2: Exact Elementary Inequality & Universal Shannon Single-Coordinate Bound -/

private noncomputable def phiNat (u : ℝ) : ℝ := u * Real.log (1 / u)

private noncomputable def deltaNat (a b : ℝ) : ℝ :=
  phiNat (a ^ 2) + phiNat (b ^ 2) - (phiNat ((a + b) ^ 2) + phiNat ((a - b) ^ 2)) / 2

private lemma deltaNat_symm (a b : ℝ) : deltaNat a b = deltaNat b a := by
  unfold deltaNat
  have h1 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  have h2 : (a + b) ^ 2 = (b + a) ^ 2 := by ring
  rw [h1, h2]; ring

private lemma deltaNat_abs (a b : ℝ) : deltaNat |a| |b| = deltaNat a b := by
  unfold deltaNat
  rw [sq_abs, sq_abs]
  have hpair : phiNat ((|a| + |b|) ^ 2) + phiNat ((|a| - |b|) ^ 2) =
      phiNat ((a + b) ^ 2) + phiNat ((a - b) ^ 2) := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb]
      have e1 : (a + -b) ^ 2 = (a - b) ^ 2 := by ring
      have e2 : (a - -b) ^ 2 = (a + b) ^ 2 := by ring
      rw [e1, e2, add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]
      have e1 : (-a + b) ^ 2 = (a - b) ^ 2 := by ring
      have e2 : (-a - b) ^ 2 = (a + b) ^ 2 := by ring
      rw [e1, e2, add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      have e1 : (-a + -b) ^ 2 = (a + b) ^ 2 := by ring
      have e2 : (-a - -b) ^ 2 = (a - b) ^ 2 := by ring
      rw [e1, e2]
  rw [hpair]

private lemma psi_le_three_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ 2 * Real.log (1 + t) + (1 - t) ^ 2 * Real.log (1 - t) ≤ 3 * t ^ 2 := by
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · simp only [sub_self, Real.log_zero, mul_zero, add_zero, one_pow, mul_one]
    have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h2]; nlinarith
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
      have d1a : HasDerivAt (fun y : ℝ => (1 + y) ^ 2) (2 * (1 + x)) x := by
        have h : (fun y : ℝ => (1 + y) ^ 2) = fun y => (1 + y) * (1 + y) := funext fun y => by rw [sq]
        rw [h]
        have da : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have dm := da.mul da
        rwa [show 1 * (1 + x) + (1 + x) * 1 = 2 * (1 + x) by ring] at dm
      have d1b : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
        have da : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        simpa using da.log (ne_of_gt hp)
      have d1 : HasDerivAt (fun y : ℝ => (1 + y) ^ 2 * Real.log (1 + y))
          (2 * (1 + x) * Real.log (1 + x) + (1 + x)) x := by
        have dm := d1a.mul d1b
        have hsimp : 2 * (1 + x) * Real.log (1 + x) + (1 + x) ^ 2 * (1 + x)⁻¹ =
            2 * (1 + x) * Real.log (1 + x) + (1 + x) := by
          field_simp [ne_of_gt hp]
        rwa [hsimp] at dm
      have d2a : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x := by
        have h : (fun y : ℝ => (1 - y) ^ 2) = fun y => (1 - y) * (1 - y) := funext fun y => by rw [sq]
        rw [h]
        have da : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        have dm := da.mul da
        rwa [show (-1) * (1 - x) + (1 - x) * (-1) = -2 * (1 - x) by ring] at dm
      have d2b : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
        have da : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        simpa [neg_div] using da.log (ne_of_gt hm)
      have d2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 * Real.log (1 - y))
          (-2 * (1 - x) * Real.log (1 - x) - (1 - x)) x := by
        have dm := d2a.mul d2b
        have hsimp : -2 * (1 - x) * Real.log (1 - x) + (1 - x) ^ 2 * -(1 - x)⁻¹ =
            -2 * (1 - x) * Real.log (1 - x) - (1 - x) := by
          field_simp [ne_of_gt hm]; ring
        rwa [hsimp] at dm
      have dtot := (d0.sub d1).sub d2
      have hsimp : 6 * x - (2 * (1 + x) * Real.log (1 + x) + (1 + x)) -
          (-2 * (1 - x) * Real.log (1 - x) - (1 - x)) = h1 x := by
        dsimp only [h1]; ring
      rwa [hsimp] at dtot
    have hderiv_h1 : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt h1 (-2 * Real.log (1 - x ^ 2)) x := by
      intro x hx
      have hp : 0 < 1 + x := by linarith [hx.1]
      have hm : 0 < 1 - x := by linarith [hx.2]
      have d0 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
        simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
      have d1a : HasDerivAt (fun y : ℝ => 2 * (1 + y)) 2 x := by
        have da : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        simpa using da.const_mul 2
      have d1b : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
        have da : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        simpa using da.log (ne_of_gt hp)
      have d1 : HasDerivAt (fun y : ℝ => 2 * (1 + y) * Real.log (1 + y))
          (2 * Real.log (1 + x) + 2) x := by
        have dm := d1a.mul d1b
        have hsimp : 2 * Real.log (1 + x) + 2 * (1 + x) * (1 + x)⁻¹ = 2 * Real.log (1 + x) + 2 := by
          field_simp [ne_of_gt hp]
        rwa [hsimp] at dm
      have d2a : HasDerivAt (fun y : ℝ => 2 * (1 - y)) (-2) x := by
        have da : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        simpa using da.const_mul 2
      have d2b : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
        have da : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        simpa [neg_div] using da.log (ne_of_gt hm)
      have d2 : HasDerivAt (fun y : ℝ => 2 * (1 - y) * Real.log (1 - y))
          (-2 * Real.log (1 - x) - 2) x := by
        have dm := d2a.mul d2b
        have hsimp : -2 * Real.log (1 - x) + 2 * (1 - x) * -(1 - x)⁻¹ = -2 * Real.log (1 - x) - 2 := by
          field_simp [ne_of_gt hm]; ring
        rwa [hsimp] at dm
      have dtot := (d0.sub d1).add d2
      have hlog_mul : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
        have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
        rw [hfac, Real.log_mul (ne_of_gt hp) (ne_of_gt hm)]
      have hsimp : 4 - (2 * Real.log (1 + x) + 2) + (-2 * Real.log (1 - x) - 2) =
          -2 * Real.log (1 - x ^ 2) := by
        rw [hlog_mul]; ring
      rwa [hsimp] at dtot
    have h1_mono : MonotoneOn h1 (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx => (hderiv_h1 x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_h1 x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hderiv_h1 x hx').deriv]
        have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
        have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hln : Real.log (1 - x ^ 2) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
        linarith
    have h1_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ h1 x := by
      intro x hx
      have h0 : h1 0 = 0 := by simp [h1]
      have hle := h1_mono ⟨le_refl 0, ht0⟩ hx hx.1
      linarith
    have h_mono : MonotoneOn h (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx => (hderiv_h x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_h x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hderiv_h x hx').deriv]
        exact h1_nonneg x hx'
    have h0 : h 0 = 0 := by simp [h]
    have hle := h_mono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
    dsimp only [h] at hle h0
    linarith

private lemma deltaNat_le_of_lt {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    deltaNat a b ≤ b ^ 2 * Real.log (a ^ 2 / b ^ 2) + 3 * b ^ 2 := by
  have ha : 0 < a := lt_trans hb hba
  set t := b / a
  have ht0 : 0 < t := div_pos hb ha
  have ht1 : t < 1 := (div_lt_one ha).mpr hba
  have hab : a + b = a * (1 + t) := by dsimp only [t]; field_simp [ne_of_gt ha]
  have hsub : a - b = a * (1 - t) := by dsimp only [t]; field_simp [ne_of_gt ha]
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hphi_eq : ∀ u : ℝ, 0 < u → phiNat (u ^ 2) = -u ^ 2 * Real.log (u ^ 2) := by
    intro u hu
    unfold phiNat
    rw [one_div, Real.log_inv]; ring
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
  · unfold deltaNat phiNat
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp [h0]; positivity
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · unfold deltaNat
      have hphi_eq : ∀ u : ℝ, 0 < u → phiNat (u ^ 2) = -u ^ 2 * Real.log (u ^ 2) := by
        intro u hu; unfold phiNat; rw [one_div, Real.log_inv]; ring
      have h0 : phiNat ((a - a) ^ 2) = 0 := by simp [phiNat]
      rw [h0, hphi_eq a ha_pos, hphi_eq (a + a) (by linarith)]
      have h4 : (a + a) ^ 2 = 4 * a ^ 2 := by ring
      rw [h4, Real.log_mul (by norm_num) (by positivity)]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have e : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [e, Real.log_pow]; push_cast; ring
      have hlog2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
      rw [hlog4]
      nlinarith [sq_nonneg a]
    · rw [deltaNat_symm]
      have h1 := deltaNat_le_of_lt ha_pos hlt
      have hb_pos : 0 < b := lt_trans ha_pos hlt
      set x := a ^ 2 / b ^ 2
      have hx_pos : 0 < x := div_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos)
      have hx_le1 : x ≤ 1 := (div_le_one (sq_pos_of_pos hb_pos)).mpr (sq_le_sq' (by linarith) (le_of_lt hlt))
      have hlog : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx_pos)
      have hmul : x * Real.log (1 / x) ≤ 1 - x := by
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
        have he : x * (1 / x - 1) = 1 - x := by field_simp [ne_of_gt hx_pos]
        linarith
      have hx3 : x * Real.log (1 / x) + 3 * x ≤ 3 := by linarith
      have hinv : b ^ 2 / a ^ 2 = 1 / x := by dsimp only [x]; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
      have hscaled : a ^ 2 * Real.log (b ^ 2 / a ^ 2) + 3 * a ^ 2 =
          b ^ 2 * (x * Real.log (1 / x) + 3 * x) := by
        rw [hinv]; dsimp only [x]; field_simp [ne_of_gt hb_pos]
      have h2 : b ^ 2 * (x * Real.log (1 / x) + 3 * x) ≤ 3 * b ^ 2 := by
        nlinarith [sq_nonneg b]
      linarith

private lemma u_mul_log_inv_le_inv_e {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log (1 / u) ≤ 1 / Real.exp 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp; positivity
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos he hu_pos))
    have h1 : Real.log (1 / (Real.exp 1 * u)) = Real.log (1 / u) - 1 := by
      have e : 1 / (Real.exp 1 * u) = (1 / u) / Real.exp 1 := by
        field_simp [ne_of_gt he, ne_of_gt hu_pos]
      rw [e, Real.log_div (by positivity) (ne_of_gt he), Real.log_exp]
    rw [h1] at hlog
    have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log (1 / u) ≤ 1 / (Real.exp 1 * u))
      (le_of_lt hu_pos)
    have h2 : u * (1 / (Real.exp 1 * u)) = 1 / Real.exp 1 := by
      field_simp [ne_of_gt he, ne_of_gt hu_pos]
    linarith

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
    have hu : 0 < (a x / A) / (b x / B) := div_pos (div_pos hax hA) (div_pos hbx hB)
    have hg := Real.log_le_sub_one_of_pos hu
    have hlog : Real.log ((a x / A) / (b x / B)) = Real.log (a x / b x) - Real.log (A / B) := by
      have e : (a x / A) / (b x / B) = (a x / b x) / (A / B) := by
        field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hbx]
      rw [e, Real.log_div (ne_of_gt (div_pos hax hbx)) (ne_of_gt (div_pos hA hB))]
    rw [hlog] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (le_of_lt hbx)
    have hrhs : b x * ((a x / A) / (b x / B) - 1) = (B / A) * a x - b x := by
      field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hbx]
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcancel : (B / A) * A - B = 0 := by field_simp [ne_of_gt hA]; ring
  linarith

private lemma spectralEntropy_split_eq {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    spectralEntropy f -
      (spectralEntropy (restrict i false f) + spectralEntropy (restrict i true f)) / 2 =
      (∑ T : Finset (Fin m),
        deltaNat |fourier f (T.map (Fin.succAboveEmb i))|
          |fourier f (insert i (T.map (Fin.succAboveEmb i)))|) / Real.log 2 := by
  unfold spectralEntropy
  rw [sum_finset_split i, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [deltaNat_abs, fourier_restrict_false i f T, fourier_restrict_true i f T]
  unfold deltaNat phiNat
  simp only [Real.logb]
  ring

private lemma universal_shannon_step {m : ℕ} (f : (Fin (m + 1) → Bool) → Bool)
    (i : Fin (m + 1)) (hI : 0 < inflCoord f i) :
    spectralEntropy f -
      (spectralEntropy (restrict i false f) + spectralEntropy (restrict i true f)) / 2 ≤
      (Real.logb 2 (varF f / inflCoord f i) + 6) * inflCoord f i := by
  rw [spectralEntropy_split_eq i f]
  set Ii := inflCoord f i
  set V := varF f
  have hI_le_V : Ii ≤ V := inflCoord_le_varF f i
  have hV_pos : 0 < V := lt_of_lt_of_le hI hI_le_V
  let a : Finset (Fin m) → ℝ := fun T => |fourier f (T.map (Fin.succAboveEmb i))|
  let b : Finset (Fin m) → ℝ := fun T => |fourier f (insert i (T.map (Fin.succAboveEmb i)))|
  have hb_sum : ∑ T : Finset (Fin m), b T ^ 2 = Ii := by
    dsimp only [Ii]
    rw [inflCoord_eq_sum_restrict i]
    refine Finset.sum_congr rfl fun T _ => sq_abs _
  have ha_ne_le_V : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)), a T ^ 2 ≤ V := by
    dsimp only [V]
    rw [varF_eq_sum_nonempty]
    have hsub : (Finset.univ.erase (∅ : Finset (Fin m))).map
          (Finset.mapEmbedding (Fin.succAboveEmb i)).toEmbedding ⊆
        Finset.univ.erase (∅ : Finset (Fin (m + 1))) := by
      intro S hS
      rcases Finset.mem_map.mp hS with ⟨T, hT, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hemp
      have hTne := Finset.ne_of_mem_erase hT
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
      have hmem : i.succAbove j ∈ T.map (Fin.succAboveEmb i) :=
        Finset.mem_map.mpr ⟨j, hj, rfl⟩
      change T.map (Fin.succAboveEmb i) = ∅ at hemp
      rw [hemp] at hmem
      simp at hmem
    calc ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)), a T ^ 2
        = ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
            fourier f (T.map (Fin.succAboveEmb i)) ^ 2 :=
          Finset.sum_congr rfl fun T _ => sq_abs _
      _ = ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin m))).map
            (Finset.mapEmbedding (Fin.succAboveEmb i)).toEmbedding, fourier f S ^ 2 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin (m + 1))), fourier f S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  -- Bound the T = ∅ term:
  have hterm0 : deltaNat (a ∅) (b ∅) ≤ 3 * b ∅ ^ 2 + (2 / Real.exp 1) * Ii := by
    by_cases hle : a ∅ ≤ b ∅
    · have h1 := deltaNat_le_of_le (abs_nonneg _) hle
      have h2 : 0 ≤ (2 / Real.exp 1) * Ii := by positivity
      linarith
    · push Not at hle
      by_cases hb0 : b ∅ = 0
      · unfold deltaNat phiNat
        rw [hb0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
          sub_zero]
        have h2 : 0 ≤ (2 / Real.exp 1) * Ii := by positivity
        linarith
      · have hb_pos : 0 < b ∅ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hb0)
        have h1 := deltaNat_le_of_lt hb_pos hle
        have ha_le1 : a ∅ ^ 2 ≤ 1 := by
          dsimp only [a]; rw [sq_abs]; exact fourier_sq_le_one f _
        have hlog_le : Real.log (a ∅ ^ 2 / b ∅ ^ 2) ≤ Real.log (1 / b ∅ ^ 2) :=
          Real.log_le_log (div_pos (sq_pos_of_pos (lt_trans hb_pos hle)) (sq_pos_of_pos hb_pos))
            (div_le_div_of_nonneg_right ha_le1 (sq_nonneg _))
        have hmul1 : b ∅ ^ 2 * Real.log (a ∅ ^ 2 / b ∅ ^ 2) ≤ b ∅ ^ 2 * Real.log (1 / b ∅ ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
        have hlog2 : b ∅ ^ 2 * Real.log (1 / b ∅ ^ 2) = 2 * b ∅ * (b ∅ * Real.log (1 / b ∅)) := by
          have e1 : Real.log (1 / b ∅ ^ 2) = 2 * Real.log (1 / b ∅) := by
            rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
          rw [e1]; ring
        have hu := u_mul_log_inv_le_inv_e (le_of_lt hb_pos)
        have hb_le_I : b ∅ ≤ Ii := by
          have hsing : insert i ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i)) = {i} := by simp
          dsimp only [b]; rw [hsing]; exact abs_fourier_singleton_le_inflCoord i f
        have hbound : b ∅ ^ 2 * Real.log (1 / b ∅ ^ 2) ≤ (2 / Real.exp 1) * Ii := by
          rw [hlog2]
          calc 2 * b ∅ * (b ∅ * Real.log (1 / b ∅))
              ≤ 2 * b ∅ * (1 / Real.exp 1) :=
                mul_le_mul_of_nonneg_left hu (by positivity)
            _ = (2 / Real.exp 1) * b ∅ := by ring
            _ ≤ (2 / Real.exp 1) * Ii :=
                mul_le_mul_of_nonneg_left hb_le_I (by positivity)
        linarith
  -- Bound the T ≠ ∅ terms:
  set NE := Finset.univ.erase (∅ : Finset (Fin m))
  set P := NE.filter (fun T => 0 < b T ∧ b T < a T)
  have htermNE : ∑ T ∈ NE, deltaNat (a T) (b T) ≤
      3 * (∑ T ∈ NE, b T ^ 2) + ∑ T ∈ P, b T ^ 2 * Real.log (a T ^ 2 / b T ^ 2) := by
    have hsplit : ∑ T ∈ NE, deltaNat (a T) (b T) =
        ∑ T ∈ NE, (3 * b T ^ 2 + (deltaNat (a T) (b T) - 3 * b T ^ 2)) := by
      refine Finset.sum_congr rfl fun T _ => by ring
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
              by_contra hne
              exact hcond ⟨lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne), hle⟩
            unfold deltaNat phiNat
            rw [hb0]
            simp
      rw [← Finset.sum_filter] at h1
      exact h1
    linarith
  have hP_bound : ∑ T ∈ P, b T ^ 2 * Real.log (a T ^ 2 / b T ^ 2) ≤
      Ii * Real.log (V / Ii) + (1 / Real.exp 1) * Ii := by
    by_cases hPe : P.Nonempty
    · have haP : ∀ T ∈ P, 0 < a T ^ 2 := fun T hT => by
        have h := (Finset.mem_filter.mp hT).2
        exact sq_pos_of_pos (lt_trans h.1 h.2)
      have hbP : ∀ T ∈ P, 0 < b T ^ 2 := fun T hT => by
        have h := (Finset.mem_filter.mp hT).2
        exact sq_pos_of_pos h.1
      have hgibbs := sum_gibbs_ratio P (fun T => a T ^ 2) (fun T => b T ^ 2) haP hbP hPe
      set I' := ∑ T ∈ P, b T ^ 2
      set A' := ∑ T ∈ P, a T ^ 2
      have hI'_pos : 0 < I' := Finset.sum_pos hbP hPe
      have hA'_pos : 0 < A' := Finset.sum_pos haP hPe
      have hI'_le_I : I' ≤ Ii := by
        rw [← hb_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) (fun _ _ _ => sq_nonneg _)
      have hA'_le_V : A' ≤ V := by
        have hsub : P ⊆ NE := Finset.filter_subset _ _
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
          ha_ne_le_V
      have hlog1 : Real.log (A' / I') ≤ Real.log (V / I') :=
        Real.log_le_log (div_pos hA'_pos hI'_pos) (div_le_div_of_nonneg_right hA'_le_V (le_of_lt hI'_pos))
      have hsplit_log : Real.log (V / I') = Real.log (V / Ii) + Real.log (Ii / I') := by
        rw [← Real.log_mul (ne_of_gt (div_pos hV_pos hI)) (ne_of_gt (div_pos hI hI'_pos))]
        congr 1; field_simp [ne_of_gt hI, ne_of_gt hI'_pos]
      have hlogVI_nn : 0 ≤ Real.log (V / Ii) :=
        Real.log_nonneg ((one_le_div hI).mpr hI_le_V)
      have hterm1 : I' * Real.log (V / Ii) ≤ Ii * Real.log (V / Ii) :=
        mul_le_mul_of_nonneg_right hI'_le_I hlogVI_nn
      have hterm2 : I' * Real.log (Ii / I') ≤ (1 / Real.exp 1) * Ii := by
        have hrew : I' * Real.log (Ii / I') = Ii * ((I' / Ii) * Real.log (1 / (I' / Ii))) := by
          have e : 1 / (I' / Ii) = Ii / I' := by field_simp [ne_of_gt hI, ne_of_gt hI'_pos]
          rw [e]; field_simp [ne_of_gt hI]
        rw [hrew]
        have hu := u_mul_log_inv_le_inv_e (div_nonneg (le_of_lt hI'_pos) (le_of_lt hI))
        have hm := mul_le_mul_of_nonneg_left hu (le_of_lt hI)
        linarith
      have hstep : I' * Real.log (A' / I') ≤ I' * Real.log (V / I') :=
        mul_le_mul_of_nonneg_left hlog1 (le_of_lt hI'_pos)
      rw [hsplit_log, mul_add] at hstep
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hPe
      rw [hPe, Finset.sum_empty]
      have hlogVI_nn : 0 ≤ Real.log (V / Ii) :=
        Real.log_nonneg ((one_le_div hI).mpr hI_le_V)
      have h1 : 0 ≤ Ii * Real.log (V / Ii) := mul_nonneg (le_of_lt hI) hlogVI_nn
      have h2 : 0 ≤ (1 / Real.exp 1) * Ii := by positivity
      linarith
  have htot : ∑ T : Finset (Fin m), deltaNat (a T) (b T) ≤
      Ii * (Real.log (V / Ii) + (3 + 3 / Real.exp 1)) := by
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
  have hconst : (3 + 3 / Real.exp 1) / Real.log 2 ≤ 6 := by
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hl : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : 3 / Real.exp 1 < 3 / (2718 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  rw [div_le_iff₀ hlog2_pos]
  have hrew : (Real.logb 2 (V / Ii) + 6) * Ii * Real.log 2 =
      Ii * (Real.log (V / Ii) + 6 * Real.log 2) := by
    rw [Real.logb]; field_simp [ne_of_gt hlog2_pos]
  rw [hrew]
  have hc2 : 3 + 3 / Real.exp 1 ≤ 6 * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hconst
  have hm := mul_le_mul_of_nonneg_left hc2 (le_of_lt hI)
  linarith

/-! ### Part 3: 2-Line First-Cube Poincaré Floor -/

private def fixSubcube {n : ℕ} (S : Finset (Fin n)) (x₀ y : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ S then x₀ j else y j

private lemma fixSubcube_empty {n : ℕ} (x₀ y : Fin n → Bool) :
    fixSubcube ∅ x₀ y = y := by
  funext j; simp [fixSubcube]

private lemma fixSubcube_insert {n : ℕ} (i : Fin n) (S : Finset (Fin n))
    (x₀ y : Fin n → Bool) :
    fixSubcube (insert i S) x₀ y = Function.update (fixSubcube S x₀ y) i (x₀ i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [fixSubcube]
  · simp [fixSubcube, h]

private lemma avg_step_fixSubcube {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x₀ : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    4 * avg (fun y : Fin n → Bool =>
      if f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
      then (0 : ℝ) else 1) ≤ (2 : ℝ) ^ (S.card + 1) * inflCoord f i := by
  rw [inflCoord_eq_prob_flip f i]
  unfold avg
  rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  -- Group the LHS sum by z = fixSubcube S x₀ y:
  let g : (Fin n → Bool) → ℝ := fun z =>
    if f z = f (Function.update z i (!z i)) then (0 : ℝ) else 1
  have hterm : ∀ y : Fin n → Bool,
      (if f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
       then (0 : ℝ) else 1) =
      if y i = !x₀ i then g (fixSubcube S x₀ y) else 0 := by
    intro y
    have hsi : fixSubcube S x₀ y i = y i := by simp [fixSubcube, hi]
    cases hyi : y i <;> cases hxi : x₀ i
    · have heq : Function.update (fixSubcube S x₀ y) i false = fixSubcube S x₀ y := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hsi, hyi]
        · simp [hj]
      simp [heq]
    · simp only [Bool.not_true, ↓reduceIte, g, hsi, hyi, Bool.not_false]
    · simp only [Bool.not_false, ↓reduceIte, g, hsi, hyi, Bool.not_true]
    · have heq : Function.update (fixSubcube S x₀ y) i true = fixSubcube S x₀ y := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hsi, hyi]
        · simp [hj]
      simp [heq]
  simp_rw [hterm]
  -- Each z with z|_S = x₀|_S and z i = !x₀ i has exactly 2^S.card preimages y:
  let fiber : (Fin n → Bool) → Finset (Fin n → Bool) := fun z =>
    Finset.univ.filter (fun y => fixSubcube S x₀ y = z)
  have hfiber_card : ∀ z : Fin n → Bool, (∀ j ∈ S, z j = x₀ j) →
      (fiber z).card = 2 ^ S.card := by
    intro z hz
    let e : (S → Bool) ≃ {y : Fin n → Bool // fixSubcube S x₀ y = z} :=
      { toFun := fun u => ⟨fun j => if hj : j ∈ S then u ⟨j, hj⟩ else z j, by
          funext j
          by_cases hj : j ∈ S
          · simp [fixSubcube, hj, hz j hj]
          · simp [fixSubcube, hj]⟩
        invFun := fun y u => y.1 u.1
        left_inv := fun u => by
          funext ⟨j, hj⟩; simp [hj]
        right_inv := fun ⟨y, hy⟩ => by
          ext j
          by_cases hj : j ∈ S
          · simp [hj]
          · have h1 := congrFun hy j
            simp [fixSubcube, hj] at h1
            simp [hj, h1] }
    have hc1 : (fiber z).card = Fintype.card {y : Fin n → Bool // fixSubcube S x₀ y = z} := by
      rw [Fintype.card_subtype]
    rw [hc1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hsum_eq : ∑ y : Fin n → Bool, (if y i = !x₀ i then g (fixSubcube S x₀ y) else 0) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i),
        (2 : ℝ) ^ S.card * g z := by
    rw [Finset.sum_filter]
    have hpart : ∑ y : Fin n → Bool, (if y i = !x₀ i then g (fixSubcube S x₀ y) else 0) =
        ∑ z : Fin n → Bool, ∑ y ∈ fiber z,
          (if y i = !x₀ i then g (fixSubcube S x₀ y) else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fixSubcube S x₀)
        (fun y _ => Finset.mem_univ (fixSubcube S x₀ y))]
    rw [hpart]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hcond : (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i
    · rw [if_pos hcond]
      have hconst : ∀ y ∈ fiber z, (if y i = !x₀ i then g (fixSubcube S x₀ y) else 0) = g z := by
        intro y hy
        have heq : fixSubcube S x₀ y = z := (Finset.mem_filter.mp hy).2
        have hyi : y i = z i := by
          have h1 := congrFun heq i
          simpa [fixSubcube, hi] using h1
        rw [heq, hyi, hcond.2, if_pos rfl]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card z hcond.1, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun y hy => ?_
      have heq : fixSubcube S x₀ y = z := (Finset.mem_filter.mp hy).2
      have hS_eq : ∀ j ∈ S, z j = x₀ j := by
        intro j hj
        have h1 := congrFun heq j
        simpa [fixSubcube, hj] using h1.symm
      have hzi_ne : z i ≠ !x₀ i := fun h => hcond ⟨hS_eq, h⟩
      have hyi : y i = z i := by
        have h1 := congrFun heq i
        simpa [fixSubcube, hi] using h1
      rw [hyi, if_neg hzi_ne]
  rw [hsum_eq, ← Finset.mul_sum]
  -- Also ∑_{z : z i = !x₀ i} g z = (1/2) * ∑_z g z (by flip involution on coordinate i):
  have hflip_sum : 2 * ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i), g z =
      ∑ z : Fin n → Bool, g z := by
    have hsplit : ∑ z : Fin n → Bool, g z =
        (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i), g z) +
        (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i ≠ !x₀ i), g z) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ g).symm
    have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i ≠ !x₀ i), g z =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i), g z := by
      refine Finset.sum_bij (fun z _ => Function.update z i (!z i)) ?_ ?_ ?_ ?_
      · intro z hz
        have hne := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Function.update_self]
        cases hzi : z i <;> cases hxi : x₀ i <;> simp_all
      · intro z₁ _ z₂ _ heq
        funext j
        by_cases hj : j = i
        · subst hj
          have h1 := congrFun heq j
          simp only [Function.update_self] at h1
          cases h2 : z₁ j <;> cases h3 : z₂ j <;> simp_all
        · have h1 := congrFun heq j
          simpa [Function.update_of_ne hj] using h1
      · intro w hw
        have hweq := (Finset.mem_filter.mp hw).2
        refine ⟨Function.update w i (!w i), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Function.update_self, hweq]; simp
        · funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
      · intro z _
        dsimp only [g]
        have hinv : Function.update (Function.update z i (!z i)) i
            (!(Function.update z i (!z i) i)) = z := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hinv]
        by_cases h : f z = f (Function.update z i (!z i)) <;> simp [h, eq_comm]
    linarith
  have hsub : Finset.univ.filter (fun z : Fin n → Bool => (∀ j ∈ S, z j = x₀ j) ∧ z i = !x₀ i) ⊆
      Finset.univ.filter (fun z : Fin n → Bool => z i = !x₀ i) := by
    intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩
  have hg_nn : ∀ z, 0 ≤ g z := fun z => by dsimp only [g]; split_ifs <;> norm_num
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hg_nn z)
  have hpow : (2 : ℝ) ^ (S.card + 1) = 2 * (2 : ℝ) ^ S.card := by rw [pow_succ]; ring
  rw [hpow]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ S.card by positivity]

private lemma four_prob_ne_fixSubcube_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x₀ : Fin n → Bool) (S : Finset (Fin n)) :
    4 * avg (fun y : Fin n → Bool => if f y = f (fixSubcube S x₀ y) then (0 : ℝ) else 1) ≤
      (2 : ℝ) ^ S.card * ∑ i ∈ S, inflCoord f i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [fixSubcube_empty, avg_const]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
    have htri : ∀ y : Fin n → Bool,
        (if f y = f (fixSubcube (insert i S) x₀ y) then (0 : ℝ) else 1) ≤
        (if f y = f (fixSubcube S x₀ y) then (0 : ℝ) else 1) +
        (if f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
         then (0 : ℝ) else 1) := by
      intro y
      rw [fixSubcube_insert]
      by_cases h1 : f y = f (fixSubcube S x₀ y) <;>
        by_cases h2 : f (fixSubcube S x₀ y) = f (Function.update (fixSubcube S x₀ y) i (x₀ i))
      · rw [h1, h2]; simp
      · simp [h1, h2]
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    have havg := avg_mono htri
    rw [avg_add] at havg
    have hstep := avg_step_fixSubcube f x₀ S i hi
    have hpow : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (S.card + 1) := by
      rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ S.card by positivity]
    have hsum_nn : 0 ≤ ∑ j ∈ S, inflCoord f j :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    nlinarith [mul_le_mul_of_nonneg_right hpow hsum_nn]

private lemma varF_le_four_prob_ne {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Bool) :
    varF f ≤ 4 * avg (fun y : Fin n → Bool => if f y = v then (0 : ℝ) else 1) := by
  set q := avg (fun y : Fin n → Bool => if f y = v then (0 : ℝ) else 1)
  have hf0 : fourier f ∅ = sgn v * (1 - 2 * q) := by
    rw [fourier_eq_avg]
    have h1 : ∀ y : Fin n → Bool,
        sgn (f y) * chi ∅ y = sgn v * (1 + (-2 : ℝ) * (if f y = v then (0 : ℝ) else 1)) := by
      intro y
      simp only [chi, Finset.prod_empty, mul_one]
      cases hfy : f y <;> cases v <;> norm_num [sgn]
    simp_rw [h1]
    rw [avg_const_mul, avg_add, avg_const, avg_const_mul]
    dsimp only [q]; ring
  unfold varF
  rw [hf0, mul_pow, sgn_sq_pow, one_mul]
  nlinarith [sq_nonneg q]

private lemma first_cube_poincare {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool)
    (hV : 0 < varF f) (S : Finset (Fin n)) (hSk : S.card ≤ k)
    (x₀ : Fin n → Bool) (v : Bool)
    (hconst : ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x₀ i) → f y = v) :
    ∃ i ∈ S, 0 < inflCoord f i ∧ varF f / inflCoord f i ≤ (k : ℝ) * (2 : ℝ) ^ k := by
  have hfix : ∀ y : Fin n → Bool, f (fixSubcube S x₀ y) = v := fun y =>
    hconst (fixSubcube S x₀ y) (fun i hi => by simp [fixSubcube, hi])
  have hle1 : varF f ≤ (2 : ℝ) ^ S.card * ∑ i ∈ S, inflCoord f i := by
    have hv := varF_le_four_prob_ne f v
    have hp := four_prob_ne_fixSubcube_le f x₀ S
    simp_rw [hfix] at hp
    linarith
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hle1
    linarith
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (inflCoord f) hSne
  have hsum_le : ∑ j ∈ S, inflCoord f j ≤ (S.card : ℝ) * inflCoord f i := by
    calc ∑ j ∈ S, inflCoord f j
        ≤ ∑ _j ∈ S, inflCoord f i := Finset.sum_le_sum fun j hj => himax j hj
      _ = (S.card : ℝ) * inflCoord f i := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow_le : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hSk
  have hcard_le : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  have hi_nn : 0 ≤ inflCoord f i :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hvar_le : varF f ≤ ((k : ℝ) * (2 : ℝ) ^ k) * inflCoord f i := by
    calc varF f
        ≤ (2 : ℝ) ^ S.card * ∑ j ∈ S, inflCoord f j := hle1
      _ ≤ (2 : ℝ) ^ S.card * ((S.card : ℝ) * inflCoord f i) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((S.card : ℝ) * (2 : ℝ) ^ S.card) * inflCoord f i := by ring
      _ ≤ ((k : ℝ) * (2 : ℝ) ^ k) * inflCoord f i := by
          refine mul_le_mul_of_nonneg_right ?_ hi_nn
          exact mul_le_mul hcard_le hpow_le (by positivity) (by positivity)
  have hi_pos : 0 < inflCoord f i := by
    by_contra hle0
    push Not at hle0
    have h0 : inflCoord f i = 0 := le_antisymm hle0 hi_nn
    rw [h0, mul_zero] at hvar_le
    linarith
  refine ⟨i, hiS, hi_pos, ?_⟩
  rw [div_le_iff₀ hi_pos]
  linarith

/-! ### Part 4: Closure of `k`-Decision Lists under Restriction, Induction, and Corollaries -/

private def evalDL {n : ℕ} (rules : List (List (Fin n × Bool) × Bool)) (d : Bool)
    (x : Fin n → Bool) : Bool :=
  rules.foldr (fun r acc => if r.1.all (fun p => x p.1 == p.2) then r.2 else acc) d

private def predSkip {m : ℕ} (i j : Fin (m + 1)) (h : j ≠ i) : Fin m :=
  if hlt : j.1 < i.1 then ⟨j.1, by omega⟩
  else ⟨j.1 - 1, by
    have hne : j.1 ≠ i.1 := fun heq => h (Fin.ext heq)
    omega⟩

private lemma succAbove_predSkip {m : ℕ} (i j : Fin (m + 1)) (h : j ≠ i) :
    i.succAbove (predSkip i j h) = j := by
  ext
  have hne : j.1 ≠ i.1 := fun heq => h (Fin.ext heq)
  dsimp only [predSkip]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt]
    · simp
    · exact Fin.lt_def.mpr hlt
  · rw [Fin.succAbove_of_le_castSucc]
    · dsimp [Fin.succ]; omega
    · exact Fin.le_def.mpr (by dsimp [Fin.castSucc]; omega)

private def restrictTerm {m : ℕ} (i : Fin (m + 1)) :
    List (Fin (m + 1) × Bool) → List (Fin m × Bool)
  | [] => []
  | (j, c) :: rest =>
    if h : j = i then restrictTerm i rest
    else (predSkip i j h, c) :: restrictTerm i rest

private lemma restrictTerm_length_le {m : ℕ} (i : Fin (m + 1)) (L : List (Fin (m + 1) × Bool)) :
    (restrictTerm i L).length ≤ L.length := by
  induction L with
  | nil => simp [restrictTerm]
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    dsimp only [restrictTerm]
    split_ifs
    · exact le_trans ih (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

private lemma restrictTerm_all_eq {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (L : List (Fin (m + 1) × Bool))
    (hno : ∀ p ∈ L, p.1 = i → p.2 = b) (y : Fin m → Bool) :
    (restrictTerm i L).all (fun p => y p.1 == p.2) =
      L.all (fun p => (i.insertNth b y : Fin (m + 1) → Bool) p.1 == p.2) := by
  induction L with
  | nil => simp [restrictTerm]
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    have hno' : ∀ q ∈ rest, q.1 = i → q.2 = b := fun q hq => hno q (List.mem_cons_of_mem _ hq)
    dsimp only [restrictTerm]
    split_ifs with hj
    · subst hj
      have hc : c = b := hno (j, c) (List.mem_cons_self ..) rfl
      subst hc
      simp only [List.all_cons, Fin.insertNth_apply_same, beq_self_eq_true, Bool.true_and]
      exact ih hno'
    · simp only [List.all_cons]
      have hval : (i.insertNth b y : Fin (m + 1) → Bool) j = y (predSkip i j hj) := by
        conv_lhs => rw [← succAbove_predSkip i j hj]
        exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b y (predSkip i j hj)
      rw [hval, ih hno']

private def restrictDL {m : ℕ} (i : Fin (m + 1)) (b : Bool) :
    List (List (Fin (m + 1) × Bool) × Bool) → List (List (Fin m × Bool) × Bool)
  | [] => []
  | r :: rest =>
    if r.1.all (fun p => !(p.1 == i) || (p.2 == b)) then
      (restrictTerm i r.1, r.2) :: restrictDL i b rest
    else
      restrictDL i b rest

private lemma restrictDL_len {m k : ℕ} (i : Fin (m + 1)) (b : Bool)
    (rules : List (List (Fin (m + 1) × Bool) × Bool))
    (hlen : ∀ r ∈ rules, r.1.length ≤ k) :
    ∀ r ∈ restrictDL i b rules, r.1.length ≤ k := by
  induction rules with
  | nil => simp [restrictDL]
  | cons r rest ih =>
    have hrest := ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
    dsimp only [restrictDL]
    split_ifs
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact le_trans (restrictTerm_length_le i r.1) (hlen r (List.mem_cons_self ..))
      · exact hrest q hq'
    · exact hrest

private lemma evalDL_restrictDL {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (rules : List (List (Fin (m + 1) × Bool) × Bool)) (d : Bool) (y : Fin m → Bool) :
    evalDL (restrictDL i b rules) d y = evalDL rules d (i.insertNth b y) := by
  induction rules with
  | nil => simp [restrictDL, evalDL]
  | cons r rest ih =>
    dsimp only [restrictDL]
    split_ifs with hok
    · simp only [evalDL, List.foldr_cons]
      have hno : ∀ p ∈ r.1, p.1 = i → p.2 = b := by
        intro p hp hpi
        have h1 := List.all_eq_true.mp hok p hp
        simp [hpi] at h1
        exact h1
      rw [restrictTerm_all_eq i b r.1 hno y]
      have ih' : (restrictDL i b rest).foldr
          (fun r acc => if r.1.all (fun p => y p.1 == p.2) then r.2 else acc) d =
          rest.foldr
            (fun r acc => if r.1.all (fun p => (i.insertNth b y : Fin (m + 1) → Bool) p.1 == p.2)
              then r.2 else acc) d :=
        ih
      rw [ih']
    · have hfail : r.1.all (fun p => (i.insertNth b y : Fin (m + 1) → Bool) p.1 == p.2) = false := by
        by_contra hne
        have hall : r.1.all (fun p => (i.insertNth b y : Fin (m + 1) → Bool) p.1 == p.2) = true := by
          cases h : r.1.all (fun p => (i.insertNth b y : Fin (m + 1) → Bool) p.1 == p.2) <;> simp_all
        apply hok
        rw [List.all_eq_true]
        intro p hp
        have hp' := List.all_eq_true.mp hall p hp
        by_cases hpi : p.1 = i
        · subst hpi
          simp only [Fin.insertNth_apply_same, beq_iff_eq] at hp'
          simp [hp']
        · simp [hpi]
      simp only [evalDL, List.foldr_cons, hfail, Bool.false_eq_true, ↓reduceIte]
      exact ih

private lemma prune_unsat_evalDL {n : ℕ} (rules : List (List (Fin n × Bool) × Bool)) (d : Bool) :
    ∃ rules' : List (List (Fin n × Bool) × Bool),
      (∀ r ∈ rules', r ∈ rules) ∧
      (∀ r ∈ rules', ∃ x : Fin n → Bool, r.1.all (fun p => x p.1 == p.2) = true) ∧
      ∀ x : Fin n → Bool, evalDL rules' d x = evalDL rules d x := by
  induction rules with
  | nil =>
    exact ⟨[], by simp, by simp, fun _ => rfl⟩
  | cons r rest ih =>
    obtain ⟨rest', hsub, hsat, heval⟩ := ih
    by_cases h : ∃ x : Fin n → Bool, r.1.all (fun p => x p.1 == p.2) = true
    · refine ⟨r :: rest', ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub q hq')
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact h
        · exact hsat q hq'
      · intro x
        simp only [evalDL, List.foldr_cons]
        have he := heval x
        simp only [evalDL] at he
        rw [he]
    · refine ⟨rest', fun q hq => List.mem_cons_of_mem _ (hsub q hq), hsat, ?_⟩
      intro x
      have hfail : r.1.all (fun p => x p.1 == p.2) = false := by
        cases hval : r.1.all (fun p => x p.1 == p.2)
        · rfl
        · exact absurd ⟨x, hval⟩ h
      simp only [evalDL, List.foldr_cons, hfail, Bool.false_eq_true, ↓reduceIte]
      exact heval x

private lemma fei_k_decision_list :
    ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
      (∃ (rules : List (List (Fin n × Bool) × Bool)) (d : Bool),
        (∀ r ∈ rules, r.1.length ≤ k) ∧
        ∀ x : Fin n → Bool, f x = evalDL rules d x) →
      spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f := by
  intro n
  induction n with
  | zero =>
    intro k f hk _
    have hV : varF f = 0 := by
      rw [varF_eq_sum_nonempty]
      refine Finset.sum_eq_zero fun S hS => ?_
      exfalso
      have hSne := Finset.ne_of_mem_erase hS
      obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      exact Fin.elim0 i
    rw [spectralEntropy_eq_zero_of_varF_zero f hV]
    have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hk)
    exact mul_nonneg (by positivity) (totalInfluence_nonneg f)
  | succ m ih =>
    intro k f hk ⟨rules, d, hlen, hf⟩
    have hlog_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hk)
    have hC_nn : 0 ≤ (k : ℝ) + Real.logb 2 (k : ℝ) + 6 := by positivity
    rcases eq_or_lt_of_le (varF_nonneg f) with hV0 | hVpos
    · rw [spectralEntropy_eq_zero_of_varF_zero f hV0.symm]
      exact mul_nonneg hC_nn (totalInfluence_nonneg f)
    · obtain ⟨rules', hsub, hsat, heval⟩ := prune_unsat_evalDL rules d
      cases rules' with
      | nil =>
        exfalso
        have hconst : ∀ x : Fin (m + 1) → Bool, f x = d := fun x => by
          rw [hf x, ← heval x]; simp [evalDL]
        have hle := varF_le_four_prob_ne f d
        have hzero : avg (fun y : Fin (m + 1) → Bool => if f y = d then (0 : ℝ) else 1) = 0 := by
          simp_rw [hconst]; simp [avg_const]
        linarith
      | cons r₁ rest =>
        obtain ⟨x₀, hx₀⟩ := hsat r₁ (List.mem_cons_self ..)
        set S₁ : Finset (Fin (m + 1)) := (r₁.1.map Prod.fst).toFinset
        have hS₁_card : S₁.card ≤ k := by
          calc S₁.card ≤ (r₁.1.map Prod.fst).length := List.toFinset_card_le _
            _ = r₁.1.length := List.length_map _
            _ ≤ k := hlen r₁ (hsub r₁ (List.mem_cons_self ..))
        have hconst : ∀ y : Fin (m + 1) → Bool, (∀ j ∈ S₁, y j = x₀ j) → f y = r₁.2 := by
          intro y hy
          rw [hf y, ← heval y]
          simp only [evalDL, List.foldr_cons]
          have hall : r₁.1.all (fun p => y p.1 == p.2) = true := by
            rw [List.all_eq_true]
            intro p hp
            have hx_p := List.all_eq_true.mp hx₀ p hp
            have hmem : p.1 ∈ S₁ := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
            rw [hy p.1 hmem]
            exact hx_p
          rw [hall, if_pos rfl]
        obtain ⟨i, _, hi_pos, hpoinc⟩ := first_cube_poincare hk f hVpos S₁ hS₁_card x₀ r₁.2 hconst
        have hstep := universal_shannon_step f i hi_pos
        have hlog_step : Real.logb 2 (varF f / inflCoord f i) ≤ (k : ℝ) + Real.logb 2 (k : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have h1 : Real.logb 2 (varF f / inflCoord f i) ≤
              Real.logb 2 ((k : ℝ) * (2 : ℝ) ^ k) :=
            Real.logb_le_logb_of_le one_lt_two (div_pos hVpos hi_pos) hpoinc
          have h2 : Real.logb 2 ((k : ℝ) * (2 : ℝ) ^ k) = (k : ℝ) + Real.logb 2 (k : ℝ) := by
            rw [Real.logb_mul (ne_of_gt hk_pos) (by positivity), Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, mul_one, add_comm]
          linarith
        have hih0 : spectralEntropy (restrict i false f) ≤
            ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence (restrict i false f) := by
          refine ih k (restrict i false f) hk ⟨restrictDL i false rules, d,
            restrictDL_len i false rules hlen, fun y => ?_⟩
          rw [evalDL_restrictDL, ← hf]; rfl
        have hih1 : spectralEntropy (restrict i true f) ≤
            ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence (restrict i true f) := by
          refine ih k (restrict i true f) hk ⟨restrictDL i true rules, d,
            restrictDL_len i true rules hlen, fun y => ?_⟩
          rw [evalDL_restrictDL, ← hf]; rfl
        have htot := totalInfluence_split i f
        have hmul_step : (Real.logb 2 (varF f / inflCoord f i) + 6) * inflCoord f i ≤
            ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * inflCoord f i :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hi_pos)
        have hlin : ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f =
            (((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence (restrict i false f) +
             ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence (restrict i true f)) / 2 +
            ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * inflCoord f i := by
          rw [htot]; ring
        linarith

private lemma evalDL_dnf_aux {n : ℕ} (L : List (List (Fin n × Bool))) (x : Fin n → Bool) :
    evalDL (L.map (fun t => (t, true))) false x = true ↔
      ∃ t ∈ L, ∀ p ∈ t, x p.1 = p.2 := by
  induction L with
  | nil => simp [evalDL]
  | cons t rest ih =>
    simp only [List.map_cons, evalDL, List.foldr_cons]
    by_cases ht : t.all (fun p => x p.1 == p.2) = true
    · rw [ht, if_pos rfl]
      refine ⟨fun _ => ⟨t, List.mem_cons_self .., fun p hp => ?_⟩, fun _ => rfl⟩
      simpa [beq_iff_eq] using List.all_eq_true.mp ht p hp
    · have htf : t.all (fun p => x p.1 == p.2) = false := by
        cases h : t.all (fun p => x p.1 == p.2) <;> simp_all
      rw [htf, if_neg Bool.false_ne_true]
      have ih' : (rest.map (fun t => (t, true))).foldr
          (fun r acc => if r.1.all (fun p => x p.1 == p.2) then r.2 else acc) false = true ↔
          ∃ t ∈ rest, ∀ p ∈ t, x p.1 = p.2 := ih
      rw [ih']
      constructor
      · rintro ⟨t', ht', hall⟩
        exact ⟨t', List.mem_cons_of_mem _ ht', hall⟩
      · rintro ⟨t', ht', hall⟩
        rcases List.mem_cons.mp ht' with rfl | ht''
        · exfalso
          apply ht
          rw [List.all_eq_true]
          intro p hp
          simp [hall p hp]
        · exact ⟨t', ht'', hall⟩

private lemma evalDL_cnf_aux {n : ℕ} (L : List (List (Fin n × Bool))) (x : Fin n → Bool) :
    evalDL (L.map (fun c => (c.map (fun p => (p.1, !p.2)), false))) true x = true ↔
      ∀ c ∈ L, ∃ p ∈ c, x p.1 = p.2 := by
  induction L with
  | nil => simp [evalDL]
  | cons c rest ih =>
    simp only [List.map_cons, evalDL, List.foldr_cons]
    by_cases hc : (c.map (fun p => (p.1, !p.2))).all (fun p => x p.1 == p.2) = true
    · rw [hc, if_pos rfl]
      constructor
      · intro h; exact absurd h Bool.false_ne_true
      · intro hall
        obtain ⟨p, hp, hxp⟩ := hall c (List.mem_cons_self ..)
        have h1 := List.all_eq_true.mp hc (p.1, !p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [beq_iff_eq] at h1
        rw [hxp] at h1
        cases hp2 : p.2 <;> simp [hp2] at h1
    · have hcf : (c.map (fun p => (p.1, !p.2))).all (fun p => x p.1 == p.2) = false := by
        cases h : (c.map (fun p => (p.1, !p.2))).all (fun p => x p.1 == p.2) <;> simp_all
      rw [hcf, if_neg Bool.false_ne_true]
      have ih' : (rest.map (fun c => (c.map (fun p => (p.1, !p.2)), false))).foldr
          (fun r acc => if r.1.all (fun p => x p.1 == p.2) then r.2 else acc) true = true ↔
          ∀ c ∈ rest, ∃ p ∈ c, x p.1 = p.2 := ih
      rw [ih']
      have hex_c : ∃ p ∈ c, x p.1 = p.2 := by
        by_contra hno
        push Not at hno
        apply hc
        rw [List.all_eq_true]
        intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hne := hno p hp
        simp only [beq_iff_eq]
        cases h1 : x p.1 <;> cases h2 : p.2 <;> simp_all
      constructor
      · intro hrest c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact hex_c
        · exact hrest c' hc''
      · intro hall c' hc'
        exact hall c' (List.mem_cons_of_mem _ hc')

private lemma fei_k_dnf :
    ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
      (∃ (m : ℕ) (terms : Fin m → List (Fin n × Bool)),
        (∀ j, (terms j).length ≤ k) ∧
        ∀ x : Fin n → Bool, f x = true ↔ ∃ j : Fin m, ∀ p ∈ terms j, x p.1 = p.2) →
      spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f := by
  intro n k f hk ⟨m, terms, hlen, hf⟩
  let L : List (List (Fin n × Bool)) := (List.finRange m).map terms
  refine fei_k_decision_list n k f hk ⟨L.map (fun t => (t, true)), false, ?_, ?_⟩
  · intro r hr
    rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    exact hlen j
  · intro x
    have hiff : f x = true ↔ evalDL (L.map (fun t => (t, true))) false x = true := by
      rw [hf x, evalDL_dnf_aux]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨terms j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hj⟩
      · rintro ⟨t, ht, hall⟩
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        exact ⟨j, hall⟩
    cases h1 : f x <;> cases h2 : evalDL (L.map (fun t => (t, true))) false x <;> simp_all

private lemma fei_k_cnf :
    ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ k →
      (∃ (m : ℕ) (clauses : Fin m → List (Fin n × Bool)),
        (∀ j, (clauses j).length ≤ k) ∧
        ∀ x : Fin n → Bool, f x = true ↔ ∀ j : Fin m, ∃ p ∈ clauses j, x p.1 = p.2) →
      spectralEntropy f ≤ ((k : ℝ) + Real.logb 2 (k : ℝ) + 6) * totalInfluence f := by
  intro n k f hk ⟨m, clauses, hlen, hf⟩
  let L : List (List (Fin n × Bool)) := (List.finRange m).map clauses
  refine fei_k_decision_list n k f hk
    ⟨L.map (fun c => (c.map (fun p => (p.1, !p.2)), false)), true, ?_, ?_⟩
  · intro r hr
    rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
    rw [List.length_map]
    exact hlen j
  · intro x
    have hiff : f x = true ↔
        evalDL (L.map (fun c => (c.map (fun p => (p.1, !p.2)), false))) true x = true := by
      rw [hf x, evalDL_cnf_aux]
      constructor
      · intro hall c hc
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        exact hall j
      · intro hall j
        exact hall (clauses j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    cases h1 : f x <;> cases h2 :
        evalDL (L.map (fun c => (c.map (fun p => (p.1, !p.2)), false))) true x <;> simp_all

end OMA.FEIR17H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R17.H1 :=
  ⟨OMA.FEIR17H1.fei_k_dnf, OMA.FEIR17H1.fei_k_cnf, OMA.FEIR17H1.fei_k_decision_list⟩
