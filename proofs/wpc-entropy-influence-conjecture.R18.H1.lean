import OMAReductions.R_wpc_entropy_influence_conjecture_R18

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R18.H1`
(Unconditional Full Linear FEI `H(f̂²) ≤ 20 · I(f)` for 100% of All Arbitrary-Depth,
Unbounded-Fan-In Read-Once Formulas over the Full `B₂` Basis `{AND, OR, NOT, XOR}`)

We prove `OMA.R_wpc_entropy_influence_conjecture_R18.H1` unconditionally: for every `n : ℕ`
and every Boolean function `f : (Fin n → Bool) → Bool` computed by a read-once formula over
`{const, var, NOT, AND, OR, XOR}` on pairwise disjoint variable supports (subsuming all
arbitrary-depth, unbounded-fan-in `AND_r`, `OR_r`, `XOR_r` read-once formulas),
`spectralEntropy f ≤ 20 * totalInfluence f` (in fact `≤ 18 * totalInfluence f`, with
`M_{1/4}(f) ≤ 16 * totalInfluence f`).

## Proof outline
1. **Cube Fourier Analysis, Coordinate Restriction, & Disjoint-Support Factorization**:
   For disjoint variable supports `A, B` and functions `g₁, g₂` depending on `A, B` respectively,
   `avg (g₁ * g₂) = avg g₁ * avg g₂`, giving exact disjoint-product Fourier identities for
   `XOR` (`g₁ * g₂`) and `AND` (`1 - 2 u₁ u₂`).
2. **Exact Degree-Free Bilinear Lyapunov Potential (`W(f) ≤ 2 √2 · I(f)`)**:
   Define `Bge1 f = ∑_i ∑_{T ∌ i, T ≠ ∅} |f̂(T)|^{1/2} |f̂(T ∪ {i})|^{3/2}`,
   `S14 f = ∑_i |f̂({i})|^{3/2}`, and `Wpot f = Bge1 f + 2 √2 · S14 f`.
   Structural induction on `ReadOnceB2` proves `Wpot f ≤ 2 √2 · totalInfluence f` with ZERO
   depth loss and ZERO fan-in loss (using `1 - x² ≤ 2 (1 - x^{3/2})` for `XOR`,
   `(1 - q) / 2 + √q ≤ 1` for `AND`, and De Morgan's law for `OR`).
3. **Pointwise Uphill & Critical Hölder-Downhill Bounds for `Δ_i(M_{1/4})`**:
   For `p_k = 2 - 1 / (2 k)` and `Q_k(x, y) = (k+1) y^{p_{k+1}} - k (((x+y)^{p_k} + |x-y|^{p_k})/2 - x^{p_k})`:
   - Uphill (`0 ≤ x ≤ y ≤ 1`): `Q_k(x, y) ≤ 4 y²` via monotonicity of `((1+t)^p + (1-t)^p)/2 - t^p`,
     Bernoulli's inequality `c_k^k ≥ 1 - log 2 ≥ 1/4`, and weighted AM–GM.
   - Downhill (`0 ≤ y < x ≤ 1`): `Q_k(x, y) ≤ 4 x^{1/2} y^{3/2}` via 2nd-derivative convexity
     `((1+t)^p + (1-t)^p)/2 - 1 ≥ (p(p-1)/2) t²`, Bernoulli `d_k^k ≥ 1/4`, and critical weighted AM–GM.
4. **Pigeonhole Induction on `n` + Sharp Log-Jensen Closure**:
   Summing over `i` gives `∑_i Δ_i(M_{1/4}(f)) ≤ (4 + 8 √2) I(f) ≤ 16 I(f)`. Since `ReadOnceB2`
   is closed under coordinate restriction, pigeonhole + induction on `n` yields
   `M_{1/4}(f) ≤ 16 · totalInfluence f`, and 2-line Log-Jensen closes
   `spectralEntropy f ≤ 2 I(f) + 4 I(f) log₂(16) = 18 I(f) ≤ 20 I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR18H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R18

/-! ### Part 1: Cube Fourier Basics, Restriction, & Disjoint-Support Factorization -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, g x) / (2 : ℝ) ^ n

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fhat {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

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

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

private lemma sgn_and (a b : Bool) :
    sgn (a && b) = 1 - 2 * (((1 - sgn a) / 2) * ((1 - sgn b) / 2)) := by
  cases a <;> cases b <;> norm_num [sgn]

private lemma avg_add {n : ℕ} (g₁ g₂ : (Fin n → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

private lemma avg_sub {n : ℕ} (g₁ g₂ : (Fin n → Bool) → ℝ) :
    avg (fun x => g₁ x - g₂ x) = avg g₁ - avg g₂ := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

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
    refine Finset.sum_congr rfl fun S _ => by simp
  rw [h2]
  split_ifs with hxy
  · subst hxy
    have h3 : ∀ i : Fin n, sgn (x i) * sgn (x i) + (1 : ℝ) = 2 := fun i => by
      rw [sgn_sq]; norm_num
    simp_rw [h3]; simp
  · have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sgn]

private lemma fourier_expansion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), fhat g S * chi S x = g x := by
  have hsum : ∑ S : Finset (Fin n), fhat g S * chi S x =
      (∑ y : Fin n → Bool, g y * (∑ S : Finset (Fin n), chi S y * chi S x)) / (2 : ℝ) ^ n := by
    unfold fhat avg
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
  simp_rw [fourier_eq_fhat]
  rw [parseval_real]
  have h1 : (fun x => sgn (f x) ^ 2) = fun _ => (1 : ℝ) := funext fun x => sgn_sq_pow (f x)
  rw [h1, avg_const]

private lemma abs_fourier_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    |fourier f S| ≤ 1 := by
  have hsq : fourier f S ^ 2 ≤ 1 := by
    have h := Finset.single_le_sum (f := fun T : Finset (Fin n) => fourier f T ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
    linarith [parseval f]
  have habs_sq : |fourier f S| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp habs_sq

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma totalInfluence_eq_sum_inflCoord {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence f = ∑ i : Fin n, inflCoord f i := by
  unfold totalInfluence inflCoord
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast (show S.card = (Finset.univ.filter (fun i : Fin n => i ∈ S)).card by
    congr 1; ext i; simp)

private lemma avg_insertNth {m : ℕ} (i : Fin (m + 1)) (g : (Fin (m + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin m → Bool => g (i.insertNth false y)) +
      avg (fun y : Fin m → Bool => g (i.insertNth true y))) / 2 := by
  unfold avg
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => i.insertNth p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by ext <;> simp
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
  refine Finset.prod_congr rfl fun j _ => by simp [Fin.succAboveEmb]

private lemma notMem_map_succAbove {m : ℕ} (i : Fin (m + 1)) (T : Finset (Fin m)) :
    i ∉ T.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb, Function.Embedding.coeFn_mk]
  rintro ⟨j, _, hj⟩
  exact Fin.succAbove_ne i j hj

private lemma fourier_map_succAbove {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier f (T.map (Fin.succAboveEmb i)) =
      (fourier (restrict i false f) T + fourier (restrict i true f) T) / 2 := by
  rw [fourier_eq_fhat, fourier_eq_fhat, fourier_eq_fhat]
  unfold fhat
  rw [avg_insertNth i]
  simp_rw [chi_map_succAbove]
  rfl

private lemma fourier_insert_map_succAbove {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier f (insert i (T.map (Fin.succAboveEmb i))) =
      (fourier (restrict i false f) T - fourier (restrict i true f) T) / 2 := by
  rw [fourier_eq_fhat, fourier_eq_fhat, fourier_eq_fhat]
  unfold fhat
  rw [avg_insertNth i]
  have h1 : ∀ b (y : Fin m → Bool),
      chi (insert i (T.map (Fin.succAboveEmb i))) (i.insertNth b y) = sgn b * chi T y := by
    intro b y
    unfold chi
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
      fourier f (T.map (Fin.succAboveEmb i)) +
        fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
  rw [fourier_map_succAbove, fourier_insert_map_succAbove]; ring

private lemma fourier_restrict_true {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) (T : Finset (Fin m)) :
    fourier (restrict i true f) T =
      fourier f (T.map (Fin.succAboveEmb i)) -
        fourier f (insert i (T.map (Fin.succAboveEmb i))) := by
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
        · simp only [hi, decide_true, ↓reduceIte]
          ext x
          refine Fin.succAboveCases i (by simp [hi]) (fun k => by simp [Fin.succAboveEmb, Fin.succAbove_ne]) x
        · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
          ext x
          refine Fin.succAboveCases i (by simp [hi]) (fun k => by simp [Fin.succAboveEmb]) x }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by
    simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]; ring

private lemma inflCoord_eq_sum_restrict {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → Bool) → Bool) :
    inflCoord f i =
      ∑ T : Finset (Fin m), fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 := by
  unfold inflCoord
  rw [sum_finset_split i]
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

private lemma fhat_eq_zero_of_not_subset {n : ℕ} {S T : Finset (Fin n)} {g : (Fin n → Bool) → ℝ}
    (hdep : DependsOn S g) (hsub : ¬ T ⊆ S) : fhat g T = 0 := by
  have hex : ∃ i ∈ T, i ∉ S := by
    by_contra h
    push Not at h
    exact hsub h
  obtain ⟨i, hiT, hiS⟩ := hex
  unfold fhat avg
  have hinv : ∑ x : Fin n → Bool, g x * chi T x = -(∑ x : Fin n → Bool, g x * chi T x) := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i (!x i)
        invFun := fun x => Function.update x i (!x i)
        left_inv := fun x => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    conv_lhs => rw [← Equiv.sum_comp e (fun x => g x * chi T x)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hg : g (e x) = g x := hdep (e x) x fun j hj => by
      have hne : j ≠ i := fun h => hiS (h ▸ hj)
      simp [e, hne]
    have hchi : chi T (e x) = -chi T x := by
      unfold chi
      rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT]
      have hrest : ∏ j ∈ T.erase i, sgn (e x j) = ∏ j ∈ T.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [e, Finset.ne_of_mem_erase hj]
      rw [hrest]
      have hself : sgn (e x i) = -sgn (x i) := by simp [e, sgn_not]
      rw [hself]; ring
    rw [hg, hchi]; ring
  have hzero : ∑ x : Fin n → Bool, g x * chi T x = 0 := by linarith
  rw [hzero, zero_div]

private lemma fourier_eq_zero_of_not_subset {n : ℕ} {S T : Finset (Fin n)}
    {f : (Fin n → Bool) → Bool} (hdep : DependsOn S (fun x => sgn (f x))) (hsub : ¬ T ⊆ S) :
    fourier f T = 0 := by
  rw [fourier_eq_fhat]
  exact fhat_eq_zero_of_not_subset hdep hsub

private lemma avg_mul_disjoint :
    ∀ {n : ℕ} {A B : Finset (Fin n)} {g₁ g₂ : (Fin n → Bool) → ℝ},
      Disjoint A B → DependsOn A g₁ → DependsOn B g₂ →
      avg (fun x => g₁ x * g₂ x) = avg g₁ * avg g₂ := by
  intro n
  induction n with
  | zero =>
    intro A B g₁ g₂ _ _ _
    unfold avg
    have h1 : ∀ g : (Fin 0 → Bool) → ℝ, (∑ x : Fin 0 → Bool, g x) / (2 : ℝ) ^ 0 = g Fin.elim0 := fun g => by
      rw [pow_zero, div_one, Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun x hx => absurd (Subsingleton.elim x _) hx)]
    rw [h1, h1, h1]
  | succ m ih =>
    intro A B g₁ g₂ hdisj h1 h2
    let A' : Finset (Fin m) := Finset.univ.filter (fun j => (0 : Fin (m + 1)).succAbove j ∈ A)
    let B' : Finset (Fin m) := Finset.univ.filter (fun j => (0 : Fin (m + 1)).succAbove j ∈ B)
    have hdisj' : Disjoint A' B' := by
      refine Finset.disjoint_left.mpr fun j hjA hjB => ?_
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hjA).2 (Finset.mem_filter.mp hjB).2
    have hdep1 : ∀ b : Bool, DependsOn A' (fun y => g₁ ((0 : Fin (m + 1)).insertNth b y)) := by
      intro b y₁ y₂ hy
      refine h1 _ _ fun i hi => ?_
      revert hi
      refine Fin.succAboveCases (0 : Fin (m + 1)) (fun _ => by
        rw [Fin.insertNth_apply_same (α := fun _ => Bool), Fin.insertNth_apply_same (α := fun _ => Bool)])
        (fun k hk => by
          rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
            Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
          exact hy k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)) i
    have hdep2 : ∀ b : Bool, DependsOn B' (fun y => g₂ ((0 : Fin (m + 1)).insertNth b y)) := by
      intro b y₁ y₂ hy
      refine h2 _ _ fun i hi => ?_
      revert hi
      refine Fin.succAboveCases (0 : Fin (m + 1)) (fun _ => by
        rw [Fin.insertNth_apply_same (α := fun _ => Bool), Fin.insertNth_apply_same (α := fun _ => Bool)])
        (fun k hk => by
          rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
            Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
          exact hy k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)) i
    rw [avg_insertNth 0, avg_insertNth 0 g₁, avg_insertNth 0 g₂]
    by_cases h0A : (0 : Fin (m + 1)) ∈ A
    · have h0B : (0 : Fin (m + 1)) ∉ B := Finset.disjoint_left.mp hdisj h0A
      have h2eq : ∀ y : Fin m → Bool,
          g₂ ((0 : Fin (m + 1)).insertNth true y) = g₂ ((0 : Fin (m + 1)).insertNth false y) := by
        intro y
        refine h2 _ _ fun i hi => ?_
        revert hi
        refine Fin.succAboveCases (0 : Fin (m + 1)) (fun h => absurd h h0B)
          (fun k _ => by
            rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
              Fin.insertNth_apply_succAbove (α := fun _ => Bool)]) i
      simp_rw [h2eq]
      rw [ih hdisj' (hdep1 false) (hdep2 false), ih hdisj' (hdep1 true) (hdep2 false)]
      ring
    · have h1eq : ∀ y : Fin m → Bool,
          g₁ ((0 : Fin (m + 1)).insertNth true y) = g₁ ((0 : Fin (m + 1)).insertNth false y) := by
        intro y
        refine h1 _ _ fun i hi => ?_
        revert hi
        refine Fin.succAboveCases (0 : Fin (m + 1)) (fun h => absurd h h0A)
          (fun k _ => by
            rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool),
              Fin.insertNth_apply_succAbove (α := fun _ => Bool)]) i
      simp_rw [h1eq]
      rw [ih hdisj' (hdep1 false) (hdep2 false), ih hdisj' (hdep1 false) (hdep2 true)]
      ring

private lemma fhat_mul_disjoint {n : ℕ} {A B T₁ T₂ : Finset (Fin n)} {g₁ g₂ : (Fin n → Bool) → ℝ}
    (hdisj : Disjoint A B) (h1 : DependsOn A g₁) (h2 : DependsOn B g₂)
    (hT₁ : T₁ ⊆ A) (hT₂ : T₂ ⊆ B) :
    fhat (fun x => g₁ x * g₂ x) (T₁ ∪ T₂) = fhat g₁ T₁ * fhat g₂ T₂ := by
  have hTd : Disjoint T₁ T₂ := Disjoint.mono hT₁ hT₂ hdisj
  have hchi : ∀ x : Fin n → Bool, chi (T₁ ∪ T₂) x = chi T₁ x * chi T₂ x := fun x => by
    unfold chi; exact Finset.prod_union hTd
  have hdep1 : DependsOn A (fun x => g₁ x * chi T₁ x) := fun x y hxy => by
    dsimp only; rw [h1 x y hxy]
    congr 1; unfold chi
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hT₁ hi)]
  have hdep2 : DependsOn B (fun x => g₂ x * chi T₂ x) := fun x y hxy => by
    dsimp only; rw [h2 x y hxy]
    congr 1; unfold chi
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hT₂ hi)]
  unfold fhat
  have hrew : (fun x => g₁ x * g₂ x * chi (T₁ ∪ T₂) x) =
      fun x => (g₁ x * chi T₁ x) * (g₂ x * chi T₂ x) := by
    funext x; rw [hchi]; ring
  rw [hrew]
  exact avg_mul_disjoint hdisj hdep1 hdep2

/-! ### Part 2: Read-Once `B₂` Structural Induction for `Wpot f ≤ 2 √2 · totalInfluence f` -/

private inductive ReadOnceB2 {n : ℕ} : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop
  | const (b : Bool) : ReadOnceB2 (fun _ => b) ∅
  | var (i : Fin n) : ReadOnceB2 (fun x => x i) {i}
  | not {g A} : ReadOnceB2 g A → ReadOnceB2 (fun x => !g x) A
  | and {g₁ g₂ A B} : Disjoint A B → ReadOnceB2 g₁ A → ReadOnceB2 g₂ B →
      ReadOnceB2 (fun x => g₁ x && g₂ x) (A ∪ B)
  | or {g₁ g₂ A B} : Disjoint A B → ReadOnceB2 g₁ A → ReadOnceB2 g₂ B →
      ReadOnceB2 (fun x => g₁ x || g₂ x) (A ∪ B)
  | xor {g₁ g₂ A B} : Disjoint A B → ReadOnceB2 g₁ A → ReadOnceB2 g₂ B →
      ReadOnceB2 (fun x => xor (g₁ x) (g₂ x)) (A ∪ B)

private lemma dependsOn_not {n : ℕ} {A : Finset (Fin n)} {g : (Fin n → Bool) → Bool}
    (h : DependsOn A (fun x => sgn (g x))) : DependsOn A (fun x => sgn (!g x)) := fun x y hxy => by
  have hx : sgn (g x) = sgn (g y) := h x y hxy
  simp only [sgn_not, hx]

private lemma dependsOn_xor {n : ℕ} {A B : Finset (Fin n)} {g₁ g₂ : (Fin n → Bool) → Bool}
    (h1 : DependsOn A (fun x => sgn (g₁ x))) (h2 : DependsOn B (fun x => sgn (g₂ x))) :
    DependsOn (A ∪ B) (fun x => sgn (xor (g₁ x) (g₂ x))) := fun x y hxy => by
  have hx1 : sgn (g₁ x) = sgn (g₁ y) := h1 x y fun j hj => hxy j (Finset.mem_union_left _ hj)
  have hx2 : sgn (g₂ x) = sgn (g₂ y) := h2 x y fun j hj => hxy j (Finset.mem_union_right _ hj)
  simp only [sgn_xor, hx1, hx2]

private lemma dependsOn_and {n : ℕ} {A B : Finset (Fin n)} {g₁ g₂ : (Fin n → Bool) → Bool}
    (h1 : DependsOn A (fun x => sgn (g₁ x))) (h2 : DependsOn B (fun x => sgn (g₂ x))) :
    DependsOn (A ∪ B) (fun x => sgn (g₁ x && g₂ x)) := fun x y hxy => by
  have hx1 : sgn (g₁ x) = sgn (g₁ y) := h1 x y fun j hj => hxy j (Finset.mem_union_left _ hj)
  have hx2 : sgn (g₂ x) = sgn (g₂ y) := h2 x y fun j hj => hxy j (Finset.mem_union_right _ hj)
  simp only [sgn_and, hx1, hx2]

private lemma readOnceB2_dependsOn {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hf : ReadOnceB2 f S) : DependsOn S (fun x => sgn (f x)) := by
  induction hf with
  | const b => intro x y _; rfl
  | var i =>
    intro x y hxy
    dsimp only; rw [hxy i (Finset.mem_singleton_self i)]
  | not _ ih => exact dependsOn_not ih
  | and _ _ _ ih1 ih2 => exact dependsOn_and ih1 ih2
  | @or g₁ g₂ _ _ _ _ _ ih1 ih2 =>
    have hdem : (fun x : Fin n → Bool => sgn (g₁ x || g₂ x)) =
        fun x => sgn (!((!g₁ x) && (!g₂ x))) := funext fun x => by cases g₁ x <;> cases g₂ x <;> rfl
    rw [hdem]
    exact dependsOn_not (dependsOn_and (dependsOn_not ih1) (dependsOn_not ih2))
  | xor _ _ _ ih1 ih2 => exact dependsOn_xor ih1 ih2

private noncomputable def Bge1Coord {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T ∧ T ≠ ∅),
    |fourier f T| ^ ((1 : ℝ) / 2) * |fourier f (insert i T)| ^ ((3 : ℝ) / 2)

private noncomputable def Bge1 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, Bge1Coord f i

private noncomputable def S14 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, |fourier f {i}| ^ ((3 : ℝ) / 2)

private noncomputable def Wpot {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  Bge1 f + 2 * Real.sqrt 2 * S14 f

private lemma fourier_not {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier (fun x => !f x) S = -fourier f S := by
  rw [fourier_eq_fhat, fourier_eq_fhat]
  unfold fhat
  have h1 : (fun x => sgn (!f x) * chi S x) = fun x => (-1 : ℝ) * (sgn (f x) * chi S x) := by
    funext x; rw [sgn_not]; ring
  rw [h1, avg_const_mul]; ring

private lemma Wpot_not {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Wpot (fun x => !f x) = Wpot f := by
  unfold Wpot Bge1 Bge1Coord S14
  simp_rw [fourier_not, abs_neg]

private lemma totalInfluence_not {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence (fun x => !f x) = totalInfluence f := by
  unfold totalInfluence
  simp_rw [fourier_not, neg_sq]

private lemma sum_powerset_union {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ (A ∪ B).powerset, F S =
      ∑ T₁ ∈ A.powerset, ∑ T₂ ∈ B.powerset, F (T₁ ∪ T₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hp'.1) (Finset.mem_powerset.mp hp'.2))
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_product.mp hp₁
    have h2 := Finset.mem_product.mp hp₂
    have h1A := Finset.mem_powerset.mp h1.1
    have h1B := Finset.mem_powerset.mp h1.2
    have h2A := Finset.mem_powerset.mp h2.1
    have h2B := Finset.mem_powerset.mp h2.2
    ext x
    · constructor
      · intro hx
        have hxu : x ∈ p₂.1 ∪ p₂.2 := heq ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp hxu with hx2 | hx2
        · exact hx2
        · exact absurd (h2B hx2) (Finset.disjoint_left.mp hdisj (h1A hx))
      · intro hx
        have hxu : x ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp hxu with hx1 | hx1
        · exact hx1
        · exact absurd (h1B hx1) (Finset.disjoint_left.mp hdisj (h2A hx))
    · constructor
      · intro hx
        have hxu : x ∈ p₂.1 ∪ p₂.2 := heq ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hxu with hx2 | hx2
        · exact absurd (h1B hx) (Finset.disjoint_left.mp hdisj (h2A hx2))
        · exact hx2
      · intro hx
        have hxu : x ∈ p₁.1 ∪ p₁.2 := heq.symm ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hxu with hx1 | hx1
        · exact absurd (h2B hx) (Finset.disjoint_left.mp hdisj (h1A hx1))
        · exact hx1
  · intro S hS
    have hSAB := Finset.mem_powerset.mp hS
    refine ⟨(S ∩ A, S ∩ B), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hSAB]
  · intro p _; rfl

private lemma parseval_subset {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) :
    ∑ T ∈ S.powerset, fourier f T ^ 2 = 1 := by
  rw [← parseval f]
  refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
  have hsub : ¬ T ⊆ S := fun h => hT (Finset.mem_powerset.mpr h)
  rw [fourier_eq_zero_of_not_subset hdep hsub]; norm_num

private lemma Bge1Coord_eq_zero_of_notMem {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) {i : Fin n} (hi : i ∉ S) :
    Bge1Coord f i = 0 := by
  unfold Bge1Coord
  refine Finset.sum_eq_zero fun T _ => ?_
  have hsub : ¬ insert i T ⊆ S := fun h => hi (h (Finset.mem_insert_self i T))
  rw [fourier_eq_zero_of_not_subset hdep hsub, abs_zero, Real.zero_rpow (by norm_num), mul_zero]

private lemma Bge1Coord_eq_powerset {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) {i : Fin n} (_ : i ∈ S) :
    Bge1Coord f i =
      ∑ T ∈ (S.erase i).powerset.erase ∅,
        |fourier f T| ^ ((1 : ℝ) / 2) * |fourier f (insert i T)| ^ ((3 : ℝ) / 2) := by
  unfold Bge1Coord
  symm
  refine Finset.sum_subset ?_ ?_
  · intro T hT
    have hTne := Finset.ne_of_mem_erase hT
    have hTsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hiT => ?_, hTne⟩
    exact (Finset.notMem_erase i S) (hTsub hiT)
  · intro T hT hnot
    have hcond := (Finset.mem_filter.mp hT).2
    have hnot_sub : ¬ T ⊆ S := by
      intro hsub
      apply hnot
      refine Finset.mem_erase.mpr ⟨hcond.2, Finset.mem_powerset.mpr ?_⟩
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun hji => hcond.1 (hji ▸ hj), hsub hj⟩
    rw [fourier_eq_zero_of_not_subset hdep hnot_sub, abs_zero, Real.zero_rpow (by norm_num), zero_mul]

private lemma inflCoord_eq_zero_of_notMem {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) {i : Fin n} (hi : i ∉ S) :
    inflCoord f i = 0 := by
  unfold inflCoord
  refine Finset.sum_eq_zero fun T _ => ?_
  split_ifs with hiT
  · have hsub : ¬ T ⊆ S := fun h => hi (h hiT)
    rw [fourier_eq_zero_of_not_subset hdep hsub]; norm_num
  · rfl

private lemma inflCoord_eq_powerset {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) {i : Fin n} (hi : i ∈ S) :
    inflCoord f i = ∑ T ∈ (S.erase i).powerset, fourier f (insert i T) ^ 2 := by
  unfold inflCoord
  rw [← Finset.sum_filter]
  have hsub_eq : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => i ∈ U), fourier f U ^ 2 =
      ∑ U ∈ S.powerset.filter (fun U : Finset (Fin n) => i ∈ U), fourier f U ^ 2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro U hU
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2⟩
    · intro U hU hnot
      have hiU := (Finset.mem_filter.mp hU).2
      have hnsub : ¬ U ⊆ S := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hiU⟩)
      rw [fourier_eq_zero_of_not_subset hdep hnsub]; norm_num
  rw [hsub_eq]
  symm
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self i T⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hi
    · exact Finset.mem_of_mem_erase (hTsub hj')
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : i ∉ T₁ := fun h => (Finset.notMem_erase i S) ((Finset.mem_powerset.mp hT₁) h)
    have h2 : i ∉ T₂ := fun h => (Finset.notMem_erase i S) ((Finset.mem_powerset.mp hT₂) h)
    ext j
    have hj := Finset.ext_iff.mp heq j
    by_cases hji : j = i
    · subst hji; simp [h1, h2]
    · simpa [Finset.mem_insert, hji] using hj
  · intro U hU
    have hU' := Finset.mem_filter.mp hU
    have hUsub := Finset.mem_powerset.mp hU'.1
    refine ⟨U.erase i, Finset.mem_powerset.mpr ?_, Finset.insert_erase hU'.2⟩
    intro j hj
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, hUsub (Finset.mem_of_mem_erase hj)⟩
  · intro T _; rfl

private lemma S14_eq_sum_support {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) :
    S14 f = ∑ i ∈ S, |fourier f {i}| ^ ((3 : ℝ) / 2) := by
  unfold S14
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
  have hnsub : ¬ ({i} : Finset (Fin n)) ⊆ S := fun h => hi (h (Finset.mem_singleton_self i))
  rw [fourier_eq_zero_of_not_subset hdep hnsub, abs_zero, Real.zero_rpow (by norm_num)]

private lemma Bge1_eq_sum_support {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) :
    Bge1 f = ∑ i ∈ S, Bge1Coord f i := by
  unfold Bge1
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
    Bge1Coord_eq_zero_of_notMem hdep hi

private lemma totalInfluence_eq_sum_support {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn S (fun x => sgn (f x))) :
    totalInfluence f = ∑ i ∈ S, inflCoord f i := by
  rw [totalInfluence_eq_sum_inflCoord]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
    inflCoord_eq_zero_of_notMem hdep hi

private lemma xor_scalar_ineq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x ^ 2) + 2 * Real.sqrt 2 * x ^ ((3 : ℝ) / 2) ≤ 2 * Real.sqrt 2 := by
  set u := Real.sqrt x
  have hu0 : 0 ≤ u := Real.sqrt_nonneg x
  have hu1 : u ≤ 1 := by
    calc u = Real.sqrt x := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  have hx_eq : x = u ^ 2 := (Real.sq_sqrt hx0).symm
  have hx32 : x ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [hx_eq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]
    have e : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  have h1 : 1 - u ^ 4 ≤ 2 * (1 - u ^ 3) := by
    have hfac : 2 * (1 - u ^ 3) - (1 - u ^ 4) =
        (1 - u) * (1 + u + u ^ 2 * (1 - u)) := by ring
    have hnn : 0 ≤ (1 - u) * (1 + u + u ^ 2 * (1 - u)) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg u])
    linarith
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hu3 : 0 ≤ 1 - u ^ 3 := by nlinarith [sq_nonneg u]
  rw [hx32, hx_eq]
  nlinarith

private lemma and_scalar_ineq {q : ℝ} (hq0 : 0 ≤ q) (_ : q ≤ 1) :
    Real.sqrt 2 * q * (1 - q) + 2 * Real.sqrt 2 * q ^ ((3 : ℝ) / 2) ≤ 2 * Real.sqrt 2 * q := by
  set u := Real.sqrt q
  have hu0 : 0 ≤ u := Real.sqrt_nonneg q
  have hq_eq : q = u ^ 2 := (Real.sq_sqrt hq0).symm
  have hq32 : q ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [hq_eq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]
    have e : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  have hsq : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [hq32, hq_eq]
  have hid : 2 * Real.sqrt 2 * u ^ 2 -
      (Real.sqrt 2 * u ^ 2 * (1 - u ^ 2) + 2 * Real.sqrt 2 * u ^ 3) =
      Real.sqrt 2 * u ^ 2 * (1 - u) ^ 2 := by ring
  have hnn : 0 ≤ Real.sqrt 2 * u ^ 2 * (1 - u) ^ 2 := by positivity
  linarith

private lemma fourier_xor_disjoint {n : ℕ} {g₁ g₂ : (Fin n → Bool) → Bool} {A B T₁ T₂ : Finset (Fin n)}
    (hdisj : Disjoint A B) (h1 : DependsOn A (fun x => sgn (g₁ x)))
    (h2 : DependsOn B (fun x => sgn (g₂ x))) (hT₁ : T₁ ⊆ A) (hT₂ : T₂ ⊆ B) :
    fourier (fun x => xor (g₁ x) (g₂ x)) (T₁ ∪ T₂) = fourier g₁ T₁ * fourier g₂ T₂ := by
  rw [fourier_eq_fhat, fourier_eq_fhat, fourier_eq_fhat]
  have hsgn : (fun x => sgn (xor (g₁ x) (g₂ x))) = fun x => sgn (g₁ x) * sgn (g₂ x) :=
    funext fun x => sgn_xor (g₁ x) (g₂ x)
  rw [hsgn]
  exact fhat_mul_disjoint hdisj h1 h2 hT₁ hT₂

private lemma rpow_abs_mul_half_threehalves (a b c d : ℝ) :
    |a * b| ^ ((1 : ℝ) / 2) * |c * d| ^ ((3 : ℝ) / 2) =
      (|a| ^ ((1 : ℝ) / 2) * |c| ^ ((3 : ℝ) / 2)) * (|b| ^ ((1 : ℝ) / 2) * |d| ^ ((3 : ℝ) / 2)) := by
  rw [abs_mul, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg b),
    Real.mul_rpow (abs_nonneg c) (abs_nonneg d)]
  ring

private lemma rpow_half_mul_threehalves (x : ℝ) :
    |x| ^ ((1 : ℝ) / 2) * |x| ^ ((3 : ℝ) / 2) = x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hp : 0 < |x| := abs_pos.mpr hx
    rw [← Real.rpow_add hp]
    norm_num

private lemma xor_coord_bound {n : ℕ} {g₁ g₂ : (Fin n → Bool) → Bool} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (h1 : DependsOn A (fun x => sgn (g₁ x)))
    (h2 : DependsOn B (fun x => sgn (g₂ x))) {i : Fin n} (hiA : i ∈ A) :
    Bge1Coord (fun x => xor (g₁ x) (g₂ x)) i +
        2 * Real.sqrt 2 * |fourier (fun x => xor (g₁ x) (g₂ x)) {i}| ^ ((3 : ℝ) / 2) ≤
      Bge1Coord g₁ i + 2 * Real.sqrt 2 * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by
  let g := fun x : Fin n → Bool => xor (g₁ x) (g₂ x)
  have hdep : DependsOn (A ∪ B) (fun x => sgn (g x)) := dependsOn_xor h1 h2
  have hiAB : i ∈ A ∪ B := Finset.mem_union_left B hiA
  have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
  have herase : (A ∪ B).erase i = A.erase i ∪ B := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hiB]
    · simp [hji]
  have hdisj' : Disjoint (A.erase i) B :=
    Finset.disjoint_of_subset_left (Finset.erase_subset i A) hdisj
  -- Rewrite Bge1Coord g i over powerset(A.erase i ∪ B) \ {∅}:
  have hBge : Bge1Coord g i =
      Bge1Coord g₁ i +
        |fourier g₁ ∅| ^ ((1 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) *
          (1 - fourier g₂ ∅ ^ 2) := by
    rw [Bge1Coord_eq_powerset hdep hiAB, herase]
    have hsplit : ∑ T ∈ (A.erase i ∪ B).powerset.erase ∅,
        |fourier g T| ^ ((1 : ℝ) / 2) * |fourier g (insert i T)| ^ ((3 : ℝ) / 2) =
        (∑ T ∈ (A.erase i ∪ B).powerset,
          |fourier g T| ^ ((1 : ℝ) / 2) * |fourier g (insert i T)| ^ ((3 : ℝ) / 2)) -
        |fourier g ∅| ^ ((1 : ℝ) / 2) * |fourier g {i}| ^ ((3 : ℝ) / 2) := by
      have hem := Finset.empty_mem_powerset (A.erase i ∪ B)
      rw [← Finset.add_sum_erase _ _ hem]
      simp
    rw [hsplit, sum_powerset_union hdisj']
    have hterm : ∀ T₁ ∈ (A.erase i).powerset, ∀ T₂ ∈ B.powerset,
        |fourier g (T₁ ∪ T₂)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (T₁ ∪ T₂))| ^ ((3 : ℝ) / 2) =
        (|fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2)) *
          fourier g₂ T₂ ^ 2 := by
      intro T₁ hT₁ T₂ hT₂
      have h1sub : T₁ ⊆ A := Finset.Subset.trans (Finset.mem_powerset.mp hT₁) (Finset.erase_subset i A)
      have h1isub : insert i T₁ ⊆ A := Finset.insert_subset hiA h1sub
      have h2sub : T₂ ⊆ B := Finset.mem_powerset.mp hT₂
      have hins : insert i (T₁ ∪ T₂) = insert i T₁ ∪ T₂ := by rw [← Finset.insert_union]
      dsimp only [g]
      rw [hins, fourier_xor_disjoint hdisj h1 h2 h1sub h2sub,
        fourier_xor_disjoint hdisj h1 h2 h1isub h2sub, rpow_abs_mul_half_threehalves,
        rpow_half_mul_threehalves]
    have hsum2 : ∑ T₁ ∈ (A.erase i).powerset, ∑ T₂ ∈ B.powerset,
        |fourier g (T₁ ∪ T₂)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (T₁ ∪ T₂))| ^ ((3 : ℝ) / 2) =
        ∑ T₁ ∈ (A.erase i).powerset,
          |fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2) := by
      refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
      rw [Finset.sum_congr rfl (fun T₂ hT₂ => hterm T₁ hT₁ T₂ hT₂), ← Finset.mul_sum,
        parseval_subset h2, mul_one]
    rw [hsum2, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (A.erase i)),
      ← Bge1Coord_eq_powerset h1 hiA]
    have hf0 : fourier g ∅ = fourier g₁ ∅ * fourier g₂ ∅ := by
      have e : (∅ : Finset (Fin n)) = ∅ ∪ ∅ := by simp
      conv_lhs => rw [e]
      exact fourier_xor_disjoint hdisj h1 h2 (Finset.empty_subset A) (Finset.empty_subset B)
    have hfi : fourier g {i} = fourier g₁ {i} * fourier g₂ ∅ := by
      have e : ({i} : Finset (Fin n)) = {i} ∪ ∅ := by simp
      conv_lhs => rw [e]
      exact fourier_xor_disjoint hdisj h1 h2 (Finset.singleton_subset_iff.mpr hiA) (Finset.empty_subset B)
    rw [hf0, hfi, rpow_abs_mul_half_threehalves, rpow_half_mul_threehalves,
      show insert i (∅ : Finset (Fin n)) = {i} from rfl]
    ring
  have hfi : fourier g {i} = fourier g₁ {i} * fourier g₂ ∅ := by
    have e : ({i} : Finset (Fin n)) = {i} ∪ ∅ := by simp
    conv_lhs => rw [e]
    exact fourier_xor_disjoint hdisj h1 h2 (Finset.singleton_subset_iff.mpr hiA) (Finset.empty_subset B)
  have hg1_le1 : |fourier g₁ ∅| ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (abs_fourier_le_one g₁ ∅) (by norm_num)
  have hvar2_nn : 0 ≤ 1 - fourier g₂ ∅ ^ 2 := by
    have h := abs_fourier_le_one g₂ ∅
    have hsq : fourier g₂ ∅ ^ 2 ≤ 1 := by
      have := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) |>.mpr h
      simpa using this
    linarith
  have hg1i_nn : 0 ≤ |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hBge_le : Bge1Coord g i ≤ Bge1Coord g₁ i + |fourier g₁ {i}| ^ ((3 : ℝ) / 2) * (1 - fourier g₂ ∅ ^ 2) := by
    rw [hBge]
    have h1' : |fourier g₁ ∅| ^ ((1 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) ≤
        1 * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hg1_le1 hg1i_nn
    have h2' := mul_le_mul_of_nonneg_right h1' hvar2_nn
    linarith
  have hS14 : |fourier g {i}| ^ ((3 : ℝ) / 2) =
      |fourier g₁ {i}| ^ ((3 : ℝ) / 2) * |fourier g₂ ∅| ^ ((3 : ℝ) / 2) := by
    rw [hfi, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hsc := xor_scalar_ineq (abs_nonneg (fourier g₂ ∅)) (abs_fourier_le_one g₂ ∅)
  rw [sq_abs] at hsc
  have hmul := mul_le_mul_of_nonneg_right hsc hg1i_nn
  rw [hS14]
  linarith

private lemma infl_xor_disjoint {n : ℕ} {g₁ g₂ : (Fin n → Bool) → Bool} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (h1 : DependsOn A (fun x => sgn (g₁ x)))
    (h2 : DependsOn B (fun x => sgn (g₂ x))) :
    totalInfluence (fun x => xor (g₁ x) (g₂ x)) = totalInfluence g₁ + totalInfluence g₂ := by
  let g := fun x : Fin n → Bool => xor (g₁ x) (g₂ x)
  have hdep : DependsOn (A ∪ B) (fun x => sgn (g x)) := dependsOn_xor h1 h2
  rw [totalInfluence_eq_sum_support hdep, Finset.sum_union hdisj,
    totalInfluence_eq_sum_support h1, totalInfluence_eq_sum_support h2]
  have hA : ∀ i ∈ A, inflCoord g i = inflCoord g₁ i := by
    intro i hiA
    have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
    have herase : (A ∪ B).erase i = A.erase i ∪ B := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hiB]
      · simp [hji]
    have hdisj' : Disjoint (A.erase i) B :=
      Finset.disjoint_of_subset_left (Finset.erase_subset i A) hdisj
    rw [inflCoord_eq_powerset hdep (Finset.mem_union_left B hiA), herase,
      sum_powerset_union hdisj', inflCoord_eq_powerset h1 hiA]
    refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
    have h1sub : insert i T₁ ⊆ A :=
      Finset.insert_subset hiA (Finset.Subset.trans (Finset.mem_powerset.mp hT₁) (Finset.erase_subset i A))
    have hrew : ∀ T₂ ∈ B.powerset,
        fourier g (insert i (T₁ ∪ T₂)) ^ 2 = fourier g₁ (insert i T₁) ^ 2 * fourier g₂ T₂ ^ 2 := by
      intro T₂ hT₂
      dsimp only [g]
      rw [← Finset.insert_union, fourier_xor_disjoint hdisj h1 h2 h1sub (Finset.mem_powerset.mp hT₂), mul_pow]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, parseval_subset h2, mul_one]
  have hB : ∀ i ∈ B, inflCoord g i = inflCoord g₂ i := by
    intro i hiB
    have hswap : g = fun x => xor (g₂ x) (g₁ x) := funext fun x => Bool.xor_comm _ _
    have hA' : ∀ j ∈ B, inflCoord (fun x => xor (g₂ x) (g₁ x)) j = inflCoord g₂ j := by
      intro j hjB
      have hjA : j ∉ A := Finset.disjoint_right.mp hdisj hjB
      have hdep' : DependsOn (B ∪ A) (fun x => sgn (xor (g₂ x) (g₁ x))) := dependsOn_xor h2 h1
      have herase : (B ∪ A).erase j = B.erase j ∪ A := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [hjA]
        · simp [hkj]
      have hdisj' : Disjoint (B.erase j) A :=
        Finset.disjoint_of_subset_left (Finset.erase_subset j B) hdisj.symm
      rw [inflCoord_eq_powerset hdep' (Finset.mem_union_left A hjB), herase,
        sum_powerset_union hdisj', inflCoord_eq_powerset h2 hjB]
      refine Finset.sum_congr rfl fun T₂ hT₂ => ?_
      have h2sub : insert j T₂ ⊆ B :=
        Finset.insert_subset hjB (Finset.Subset.trans (Finset.mem_powerset.mp hT₂) (Finset.erase_subset j B))
      have hrew : ∀ T₁ ∈ A.powerset,
          fourier (fun x => xor (g₂ x) (g₁ x)) (insert j (T₂ ∪ T₁)) ^ 2 =
          fourier g₂ (insert j T₂) ^ 2 * fourier g₁ T₁ ^ 2 := by
        intro T₁ hT₁
        rw [← Finset.insert_union, fourier_xor_disjoint hdisj.symm h2 h1 h2sub (Finset.mem_powerset.mp hT₁), mul_pow]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, parseval_subset h1, mul_one]
    rw [hswap]
    exact hA' i hiB
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]

private lemma fourier_and_disjoint {n : ℕ} {g₁ g₂ : (Fin n → Bool) → Bool} {A B T₁ T₂ : Finset (Fin n)}
    (hdisj : Disjoint A B) (h1 : DependsOn A (fun x => sgn (g₁ x)))
    (h2 : DependsOn B (fun x => sgn (g₂ x))) (hT₁ : T₁ ⊆ A) (hT₂ : T₂ ⊆ B) :
    fourier (fun x => g₁ x && g₂ x) (T₁ ∪ T₂) =
      (if T₁ = ∅ ∧ T₂ = ∅ then 1 - 2 * ((1 - fourier g₁ ∅) / 2) * ((1 - fourier g₂ ∅) / 2)
       else if T₁ ≠ ∅ ∧ T₂ = ∅ then ((1 - fourier g₂ ∅) / 2) * fourier g₁ T₁
       else if T₁ = ∅ ∧ T₂ ≠ ∅ then ((1 - fourier g₁ ∅) / 2) * fourier g₂ T₂
       else -(1 / 2 : ℝ) * fourier g₁ T₁ * fourier g₂ T₂) := by
  let u₁ : (Fin n → Bool) → ℝ := fun x => (1 - sgn (g₁ x)) / 2
  let u₂ : (Fin n → Bool) → ℝ := fun x => (1 - sgn (g₂ x)) / 2
  have hu1_dep : DependsOn A u₁ := fun x y hxy => by
    have hx : sgn (g₁ x) = sgn (g₁ y) := h1 x y hxy; dsimp only [u₁]; rw [hx]
  have hu2_dep : DependsOn B u₂ := fun x y hxy => by
    have hx : sgn (g₂ x) = sgn (g₂ y) := h2 x y hxy; dsimp only [u₂]; rw [hx]
  have hf_u1 : ∀ T : Finset (Fin n), fhat u₁ T =
      if T = ∅ then (1 - fourier g₁ ∅) / 2 else -(1 / 2 : ℝ) * fourier g₁ T := by
    intro T
    rw [fourier_eq_fhat, fourier_eq_fhat]
    unfold fhat u₁
    have hrew : (fun x => (1 - sgn (g₁ x)) / 2 * chi T x) =
        fun x => (1 / 2 : ℝ) * chi T x + (-1 / 2 : ℝ) * (sgn (g₁ x) * chi T x) := by
      funext x; ring
    rw [hrew, avg_add, avg_const_mul, avg_const_mul, avg_chi]
    split_ifs with hT
    · subst hT; ring
    · ring
  have hf_u2 : ∀ T : Finset (Fin n), fhat u₂ T =
      if T = ∅ then (1 - fourier g₂ ∅) / 2 else -(1 / 2 : ℝ) * fourier g₂ T := by
    intro T
    rw [fourier_eq_fhat, fourier_eq_fhat]
    unfold fhat u₂
    have hrew : (fun x => (1 - sgn (g₂ x)) / 2 * chi T x) =
        fun x => (1 / 2 : ℝ) * chi T x + (-1 / 2 : ℝ) * (sgn (g₂ x) * chi T x) := by
      funext x; ring
    rw [hrew, avg_add, avg_const_mul, avg_const_mul, avg_chi]
    split_ifs with hT
    · subst hT; ring
    · ring
  rw [fourier_eq_fhat]
  have h1_eq : fhat (fun x => sgn (g₁ x && g₂ x)) (T₁ ∪ T₂) =
      (if T₁ ∪ T₂ = ∅ then 1 else 0) - 2 * (fhat u₁ T₁ * fhat u₂ T₂) := by
    rw [← fhat_mul_disjoint hdisj hu1_dep hu2_dep hT₁ hT₂]
    unfold fhat
    have hrew : (fun x => sgn (g₁ x && g₂ x) * chi (T₁ ∪ T₂) x) =
        fun x => chi (T₁ ∪ T₂) x - (2 : ℝ) * (u₁ x * u₂ x * chi (T₁ ∪ T₂) x) := by
      funext x; rw [sgn_and]; dsimp only [u₁, u₂]; ring
    rw [hrew, avg_sub, avg_const_mul, avg_chi]
  rw [h1_eq, hf_u1 T₁, hf_u2 T₂]
  by_cases hT₁e : T₁ = ∅ <;> by_cases hT₂e : T₂ = ∅
  · subst hT₁e; subst hT₂e; simp; ring
  · subst hT₁e; simp [hT₂e]; ring
  · subst hT₂e; simp [hT₁e]; ring
  · have hne : T₁ ∪ T₂ ≠ ∅ := by
      intro h; exact hT₁e (Finset.union_eq_empty.mp h).1
    simp [hT₁e, hT₂e, hne]; ring

private lemma and_coord_bound {n : ℕ} {g₁ g₂ : (Fin n → Bool) → Bool} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (h1 : DependsOn A (fun x => sgn (g₁ x)))
    (h2 : DependsOn B (fun x => sgn (g₂ x))) {i : Fin n} (hiA : i ∈ A) :
    Bge1Coord (fun x => g₁ x && g₂ x) i +
        2 * Real.sqrt 2 * |fourier (fun x => g₁ x && g₂ x) {i}| ^ ((3 : ℝ) / 2) ≤
      ((1 - fourier g₂ ∅) / 2) *
        (Bge1Coord g₁ i + 2 * Real.sqrt 2 * |fourier g₁ {i}| ^ ((3 : ℝ) / 2)) := by
  let g := fun x : Fin n → Bool => g₁ x && g₂ x
  set q₁ := (1 - fourier g₁ ∅) / 2
  set q₂ := (1 - fourier g₂ ∅) / 2
  have hq1_0 : 0 ≤ q₁ := by
    have h := abs_fourier_le_one g₁ ∅; rw [abs_le] at h; dsimp only [q₁]; linarith
  have hq1_1 : q₁ ≤ 1 := by
    have h := abs_fourier_le_one g₁ ∅; rw [abs_le] at h; dsimp only [q₁]; linarith
  have hq2_0 : 0 ≤ q₂ := by
    have h := abs_fourier_le_one g₂ ∅; rw [abs_le] at h; dsimp only [q₂]; linarith
  have hq2_1 : q₂ ≤ 1 := by
    have h := abs_fourier_le_one g₂ ∅; rw [abs_le] at h; dsimp only [q₂]; linarith
  have hvar2 : ∑ T₂ ∈ B.powerset.erase ∅, fourier g₂ T₂ ^ 2 = 4 * q₂ * (1 - q₂) := by
    have hp := parseval_subset h2
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B)] at hp
    have hq : 1 - fourier g₂ ∅ ^ 2 = 4 * q₂ * (1 - q₂) := by dsimp only [q₂]; ring
    linarith
  have hdep : DependsOn (A ∪ B) (fun x => sgn (g x)) := dependsOn_and h1 h2
  have hiAB : i ∈ A ∪ B := Finset.mem_union_left B hiA
  have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
  have herase : (A ∪ B).erase i = A.erase i ∪ B := by
    ext j; by_cases hji : j = i
    · subst hji; simp [hiB]
    · simp [hji]
  have hdisj' : Disjoint (A.erase i) B :=
    Finset.disjoint_of_subset_left (Finset.erase_subset i A) hdisj
  -- Decompose Bge1Coord g i into T₁ ≠ ∅ (with T₂ = ∅ and T₂ ≠ ∅) and (T₁ = ∅, T₂ ≠ ∅):
  have hBge : Bge1Coord g i =
      q₂ * Bge1Coord g₁ i +
        Real.sqrt 2 * q₁ ^ ((1 : ℝ) / 2) * q₂ * (1 - q₂) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by
    rw [Bge1Coord_eq_powerset hdep hiAB, herase]
    have hsplit : ∑ T ∈ (A.erase i ∪ B).powerset.erase ∅,
        |fourier g T| ^ ((1 : ℝ) / 2) * |fourier g (insert i T)| ^ ((3 : ℝ) / 2) =
        (∑ T ∈ (A.erase i ∪ B).powerset,
          |fourier g T| ^ ((1 : ℝ) / 2) * |fourier g (insert i T)| ^ ((3 : ℝ) / 2)) -
        |fourier g ∅| ^ ((1 : ℝ) / 2) * |fourier g {i}| ^ ((3 : ℝ) / 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (A.erase i ∪ B))]; simp
    rw [hsplit, sum_powerset_union hdisj',
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (A.erase i))]
    -- First handle the T₁ = ∅ inner sum over T₂ ∈ B.powerset (subtracting T₂ = ∅):
    have hT1_empty : (∑ T₂ ∈ B.powerset,
        |fourier g (∅ ∪ T₂)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (∅ ∪ T₂))| ^ ((3 : ℝ) / 2)) -
        |fourier g ∅| ^ ((1 : ℝ) / 2) * |fourier g {i}| ^ ((3 : ℝ) / 2) =
        Real.sqrt 2 * q₁ ^ ((1 : ℝ) / 2) * q₂ * (1 - q₂) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B)]
      simp only [Finset.empty_union, show insert i (∅ : Finset (Fin n)) = {i} from rfl,
        add_sub_cancel_left]
      have hterm0 : ∀ T₂ ∈ B.powerset.erase ∅,
          |fourier g T₂| ^ ((1 : ℝ) / 2) * |fourier g (insert i T₂)| ^ ((3 : ℝ) / 2) =
          (q₁ ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2)) *
            fourier g₂ T₂ ^ 2 := by
        intro T₂ hT₂
        have hT₂ne := Finset.ne_of_mem_erase hT₂
        have hT₂sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT₂)
        have hf1 : fourier g T₂ = q₁ * fourier g₂ T₂ := by
          have e : T₂ = ∅ ∪ T₂ := by simp
          dsimp only [g]; conv_lhs => rw [e]
          rw [fourier_and_disjoint hdisj h1 h2 (Finset.empty_subset A) hT₂sub]
          simp [hT₂ne, q₁]
        have hf2 : fourier g (insert i T₂) = -(1 / 2 : ℝ) * fourier g₁ {i} * fourier g₂ T₂ := by
          have e : insert i T₂ = {i} ∪ T₂ := by simp
          dsimp only [g]; conv_lhs => rw [e]
          rw [fourier_and_disjoint hdisj h1 h2 (Finset.singleton_subset_iff.mpr hiA) hT₂sub]
          simp [hT₂ne]
        rw [hf1, hf2, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq1_0,
          abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0), neg_neg,
          Real.mul_rpow hq1_0 (abs_nonneg _),
          Real.mul_rpow (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _),
          Real.mul_rpow (by norm_num) (abs_nonneg _)]
        have hcomb := rpow_half_mul_threehalves (fourier g₂ T₂)
        calc q₁ ^ ((1 : ℝ) / 2) * |fourier g₂ T₂| ^ ((1 : ℝ) / 2) *
              ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) *
                |fourier g₂ T₂| ^ ((3 : ℝ) / 2))
            = (q₁ ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2)) *
                (|fourier g₂ T₂| ^ ((1 : ℝ) / 2) * |fourier g₂ T₂| ^ ((3 : ℝ) / 2)) := by ring
          _ = _ := by rw [hcomb]
      rw [Finset.sum_congr rfl hterm0, ← Finset.mul_sum, hvar2]
      have hhalf32 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * 4 = Real.sqrt 2 := by
        have hpos : (0 : ℝ) < 2 := by norm_num
        have h1' : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
          rw [one_div, Real.inv_rpow (le_of_lt hpos), ← Real.rpow_neg (le_of_lt hpos)]; ring_nf
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h1', h4, ← Real.rpow_add hpos, Real.sqrt_eq_rpow]
        norm_num
      calc q₁ ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) *
            (4 * q₂ * (1 - q₂))
          = ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * 4) * q₁ ^ ((1 : ℝ) / 2) * q₂ * (1 - q₂) *
              |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by ring
        _ = Real.sqrt 2 * q₁ ^ ((1 : ℝ) / 2) * q₂ * (1 - q₂) *
              |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by rw [hhalf32]
    -- Second handle each T₁ ∈ (A.erase i).powerset.erase ∅:
    have hT1_ne : ∑ T₁ ∈ (A.erase i).powerset.erase ∅, ∑ T₂ ∈ B.powerset,
        |fourier g (T₁ ∪ T₂)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (T₁ ∪ T₂))| ^ ((3 : ℝ) / 2) =
        q₂ * Bge1Coord g₁ i := by
      rw [Bge1Coord_eq_powerset h1 hiA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
      have hT₁ne := Finset.ne_of_mem_erase hT₁
      have hT₁sub : T₁ ⊆ A :=
        Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT₁)) (Finset.erase_subset i A)
      have hT₁isub : insert i T₁ ⊆ A := Finset.insert_subset hiA hT₁sub
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B)]
      -- T₂ = ∅ term:
      have h0 : |fourier g (T₁ ∪ ∅)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (T₁ ∪ ∅))| ^ ((3 : ℝ) / 2) =
          q₂ ^ 2 * (|fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2)) := by
        dsimp only [g]
        rw [← Finset.insert_union, fourier_and_disjoint hdisj h1 h2 hT₁sub (Finset.empty_subset B),
          fourier_and_disjoint hdisj h1 h2 hT₁isub (Finset.empty_subset B)]
        rw [if_neg (fun h => hT₁ne h.1), if_pos ⟨hT₁ne, rfl⟩,
          if_neg (fun h => Finset.insert_ne_empty i T₁ h.1),
          if_pos ⟨Finset.insert_ne_empty i T₁, rfl⟩]
        rw [rpow_abs_mul_half_threehalves]
        have hq2_sq : |q₂| ^ ((1 : ℝ) / 2) * |q₂| ^ ((3 : ℝ) / 2) = q₂ ^ 2 :=
          rpow_half_mul_threehalves q₂
        change (|q₂| ^ ((1 : ℝ) / 2) * |q₂| ^ ((3 : ℝ) / 2)) *
            (|fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2)) = _
        rw [hq2_sq]
      -- T₂ ≠ ∅ terms:
      have hrest : ∑ T₂ ∈ B.powerset.erase ∅,
          |fourier g (T₁ ∪ T₂)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (T₁ ∪ T₂))| ^ ((3 : ℝ) / 2) =
          q₂ * (1 - q₂) *
            (|fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2)) := by
        have hterm : ∀ T₂ ∈ B.powerset.erase ∅,
            |fourier g (T₁ ∪ T₂)| ^ ((1 : ℝ) / 2) * |fourier g (insert i (T₁ ∪ T₂))| ^ ((3 : ℝ) / 2) =
            ((1 / 4 : ℝ) * (|fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2))) *
              fourier g₂ T₂ ^ 2 := by
          intro T₂ hT₂
          have hT₂ne := Finset.ne_of_mem_erase hT₂
          have hT₂sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT₂)
          dsimp only [g]
          rw [← Finset.insert_union, fourier_and_disjoint hdisj h1 h2 hT₁sub hT₂sub,
            fourier_and_disjoint hdisj h1 h2 hT₁isub hT₂sub]
          rw [if_neg (fun h => hT₁ne h.1), if_neg (fun h => hT₂ne h.2), if_neg (fun h => hT₁ne h.1),
            if_neg (fun h => Finset.insert_ne_empty i T₁ h.1),
            if_neg (fun h => hT₂ne h.2),
            if_neg (fun h => Finset.insert_ne_empty i T₁ h.1)]
          have hmul_half : |-(1 / 2 : ℝ) * fourier g₁ T₁ * fourier g₂ T₂| ^ ((1 : ℝ) / 2) *
              |-(1 / 2 : ℝ) * fourier g₁ (insert i T₁) * fourier g₂ T₂| ^ ((3 : ℝ) / 2) =
              ((1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) *
              (|fourier g₁ T₁| ^ ((1 : ℝ) / 2) * |fourier g₁ (insert i T₁)| ^ ((3 : ℝ) / 2)) *
              (|fourier g₂ T₂| ^ ((1 : ℝ) / 2) * |fourier g₂ T₂| ^ ((3 : ℝ) / 2)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0), neg_neg,
              Real.mul_rpow (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _),
              Real.mul_rpow (by norm_num) (abs_nonneg _),
              Real.mul_rpow (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _),
              Real.mul_rpow (by norm_num) (abs_nonneg _)]
            ring
          rw [hmul_half, rpow_half_mul_threehalves]
          have hquarter : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = 1 / 4 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
          rw [hquarter]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hvar2]; ring
      rw [h0, hrest]; ring
    linarith
  have hfi : fourier g {i} = q₂ * fourier g₁ {i} := by
    have e : ({i} : Finset (Fin n)) = {i} ∪ ∅ := by simp
    dsimp only [g]; conv_lhs => rw [e]
    rw [fourier_and_disjoint hdisj h1 h2 (Finset.singleton_subset_iff.mpr hiA) (Finset.empty_subset B)]
    simp [q₂]
  have hS14 : |fourier g {i}| ^ ((3 : ℝ) / 2) =
      q₂ ^ ((3 : ℝ) / 2) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by
    rw [hfi, abs_mul, abs_of_nonneg hq2_0, Real.mul_rpow hq2_0 (abs_nonneg _)]
  have hq1_le1 : q₁ ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hq1_0 hq1_1 (by norm_num)
  have hg1i_nn : 0 ≤ |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hBge_le : Bge1Coord g i ≤
      q₂ * Bge1Coord g₁ i + Real.sqrt 2 * q₂ * (1 - q₂) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by
    rw [hBge]
    have hcoeff : 0 ≤ Real.sqrt 2 * q₂ * (1 - q₂) * |fourier g₁ {i}| ^ ((3 : ℝ) / 2) := by
      have : 0 ≤ 1 - q₂ := by linarith
      positivity
    have hm := mul_le_mul_of_nonneg_right hq1_le1 hcoeff
    linarith
  have hsc := and_scalar_ineq hq2_0 hq2_1
  have hmul := mul_le_mul_of_nonneg_right hsc hg1i_nn
  rw [hS14]
  linarith

private lemma infl_and_disjoint {n : ℕ} {g₁ g₂ : (Fin n → Bool) → Bool} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (h1 : DependsOn A (fun x => sgn (g₁ x)))
    (h2 : DependsOn B (fun x => sgn (g₂ x))) :
    totalInfluence (fun x => g₁ x && g₂ x) =
      ((1 - fourier g₂ ∅) / 2) * totalInfluence g₁ +
        ((1 - fourier g₁ ∅) / 2) * totalInfluence g₂ := by
  let g := fun x : Fin n → Bool => g₁ x && g₂ x
  have hdep : DependsOn (A ∪ B) (fun x => sgn (g x)) := dependsOn_and h1 h2
  have hcoord : ∀ {X Y : Finset (Fin n)} {f₁ f₂ : (Fin n → Bool) → Bool},
      Disjoint X Y → DependsOn X (fun x => sgn (f₁ x)) → DependsOn Y (fun x => sgn (f₂ x)) →
      ∀ i ∈ X, inflCoord (fun x => f₁ x && f₂ x) i = ((1 - fourier f₂ ∅) / 2) * inflCoord f₁ i := by
    intro X Y f₁ f₂ hXY hX hY i hiX
    set q₂ := (1 - fourier f₂ ∅) / 2
    have hvar2 : ∑ T₂ ∈ Y.powerset.erase ∅, fourier f₂ T₂ ^ 2 = 4 * q₂ * (1 - q₂) := by
      have hp := parseval_subset hY
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Y)] at hp
      have hq : 1 - fourier f₂ ∅ ^ 2 = 4 * q₂ * (1 - q₂) := by dsimp only [q₂]; ring
      linarith
    have hdepXY : DependsOn (X ∪ Y) (fun x => sgn (f₁ x && f₂ x)) := dependsOn_and hX hY
    have hiY : i ∉ Y := Finset.disjoint_left.mp hXY hiX
    have herase : (X ∪ Y).erase i = X.erase i ∪ Y := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hiY]
      · simp [hji]
    have hXY' : Disjoint (X.erase i) Y :=
      Finset.disjoint_of_subset_left (Finset.erase_subset i X) hXY
    rw [inflCoord_eq_powerset hdepXY (Finset.mem_union_left Y hiX), herase,
      sum_powerset_union hXY', inflCoord_eq_powerset hX hiX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
    have h1sub : insert i T₁ ⊆ X :=
      Finset.insert_subset hiX (Finset.Subset.trans (Finset.mem_powerset.mp hT₁) (Finset.erase_subset i X))
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Y)]
    have h0 : fourier (fun x => f₁ x && f₂ x) (insert i (T₁ ∪ ∅)) ^ 2 =
        q₂ ^ 2 * fourier f₁ (insert i T₁) ^ 2 := by
      rw [← Finset.insert_union, fourier_and_disjoint hXY hX hY h1sub (Finset.empty_subset Y)]
      simp [q₂]; ring
    have hrest : ∑ T₂ ∈ Y.powerset.erase ∅, fourier (fun x => f₁ x && f₂ x) (insert i (T₁ ∪ T₂)) ^ 2 =
        q₂ * (1 - q₂) * fourier f₁ (insert i T₁) ^ 2 := by
      have hterm : ∀ T₂ ∈ Y.powerset.erase ∅,
          fourier (fun x => f₁ x && f₂ x) (insert i (T₁ ∪ T₂)) ^ 2 =
          ((1 / 4 : ℝ) * fourier f₁ (insert i T₁) ^ 2) * fourier f₂ T₂ ^ 2 := by
        intro T₂ hT₂
        have hT₂ne := Finset.ne_of_mem_erase hT₂
        have hT₂sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT₂)
        rw [← Finset.insert_union, fourier_and_disjoint hXY hX hY h1sub hT₂sub]
        simp [Finset.insert_ne_empty, hT₂ne]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hvar2]; ring
    rw [h0, hrest]; ring
  rw [totalInfluence_eq_sum_support hdep, Finset.sum_union hdisj,
    totalInfluence_eq_sum_support h1, totalInfluence_eq_sum_support h2,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => hcoord hdisj h1 h2 i hi
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hswap : (fun x : Fin n → Bool => g₁ x && g₂ x) = fun x => g₂ x && g₁ x :=
      funext fun x => Bool.and_comm _ _
    dsimp only [g]; rw [hswap]
    exact hcoord hdisj.symm h2 h1 i hi

private lemma Wpot_le_readOnceB2 {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hf : ReadOnceB2 f S) : Wpot f ≤ 2 * Real.sqrt 2 * totalInfluence f := by
  induction hf with
  | const b =>
    have hdep : DependsOn ∅ (fun x : Fin n → Bool => sgn b) := fun _ _ _ => rfl
    unfold Wpot
    rw [Bge1_eq_sum_support hdep, S14_eq_sum_support hdep, totalInfluence_eq_sum_support hdep]
    simp
  | var i =>
    have hdep : DependsOn {i} (fun x : Fin n → Bool => sgn (x i)) := fun x y hxy => by
      dsimp only; rw [hxy i (Finset.mem_singleton_self i)]
    have hf_sing : fourier (fun x : Fin n → Bool => x i) {i} = 1 := by
      rw [fourier_eq_fhat]
      unfold fhat chi
      simp only [Finset.prod_singleton]
      have h1 : (fun x : Fin n → Bool => sgn (x i) * sgn (x i)) = fun _ => (1 : ℝ) :=
        funext fun x => sgn_sq (x i)
      rw [h1, avg_const]
    have hB : Bge1Coord (fun x : Fin n → Bool => x i) i = 0 := by
      rw [Bge1Coord_eq_powerset hdep (Finset.mem_singleton_self i)]
      simp
    have hI : inflCoord (fun x : Fin n → Bool => x i) i = 1 := by
      rw [inflCoord_eq_powerset hdep (Finset.mem_singleton_self i)]
      simp [hf_sing]
    unfold Wpot
    rw [Bge1_eq_sum_support hdep, S14_eq_sum_support hdep, totalInfluence_eq_sum_support hdep]
    simp [hB, hI, hf_sing]
  | not _ ih =>
    rw [Wpot_not, totalInfluence_not]
    exact ih
  | @xor g₁ g₂ A B hdisj h₁ h₂ ih1 ih2 =>
    have hd1 := readOnceB2_dependsOn h₁
    have hd2 := readOnceB2_dependsOn h₂
    have hdep : DependsOn (A ∪ B) (fun x => sgn (xor (g₁ x) (g₂ x))) := dependsOn_xor hd1 hd2
    have hW_split : ∀ {X : Finset (Fin n)} {h : (Fin n → Bool) → Bool},
        DependsOn X (fun x => sgn (h x)) →
        Wpot h = ∑ i ∈ X, (Bge1Coord h i + 2 * Real.sqrt 2 * |fourier h {i}| ^ ((3 : ℝ) / 2)) := by
      intro X h hX
      unfold Wpot
      rw [Bge1_eq_sum_support hX, S14_eq_sum_support hX, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hW_split hdep, Finset.sum_union hdisj, infl_xor_disjoint hdisj hd1 hd2]
    have hA : ∑ i ∈ A, (Bge1Coord (fun x => xor (g₁ x) (g₂ x)) i +
        2 * Real.sqrt 2 * |fourier (fun x => xor (g₁ x) (g₂ x)) {i}| ^ ((3 : ℝ) / 2)) ≤ Wpot g₁ := by
      rw [hW_split hd1]
      exact Finset.sum_le_sum fun i hi => xor_coord_bound hdisj hd1 hd2 hi
    have hB : ∑ i ∈ B, (Bge1Coord (fun x => xor (g₁ x) (g₂ x)) i +
        2 * Real.sqrt 2 * |fourier (fun x => xor (g₁ x) (g₂ x)) {i}| ^ ((3 : ℝ) / 2)) ≤ Wpot g₂ := by
      have hswap : (fun x : Fin n → Bool => xor (g₁ x) (g₂ x)) = fun x => xor (g₂ x) (g₁ x) :=
        funext fun x => Bool.xor_comm _ _
      rw [hswap, hW_split hd2]
      exact Finset.sum_le_sum fun i hi => xor_coord_bound hdisj.symm hd2 hd1 hi
    linarith
  | @and g₁ g₂ A B hdisj h₁ h₂ ih1 ih2 =>
    have hd1 := readOnceB2_dependsOn h₁
    have hd2 := readOnceB2_dependsOn h₂
    have hdep : DependsOn (A ∪ B) (fun x => sgn (g₁ x && g₂ x)) := dependsOn_and hd1 hd2
    have hW_split : ∀ {X : Finset (Fin n)} {h : (Fin n → Bool) → Bool},
        DependsOn X (fun x => sgn (h x)) →
        Wpot h = ∑ i ∈ X, (Bge1Coord h i + 2 * Real.sqrt 2 * |fourier h {i}| ^ ((3 : ℝ) / 2)) := by
      intro X h hX
      unfold Wpot
      rw [Bge1_eq_sum_support hX, S14_eq_sum_support hX, Finset.mul_sum, ← Finset.sum_add_distrib]
    set q₁ := (1 - fourier g₁ ∅) / 2
    set q₂ := (1 - fourier g₂ ∅) / 2
    have hq1_0 : 0 ≤ q₁ := by
      have h := abs_fourier_le_one g₁ ∅; rw [abs_le] at h; dsimp only [q₁]; linarith
    have hq2_0 : 0 ≤ q₂ := by
      have h := abs_fourier_le_one g₂ ∅; rw [abs_le] at h; dsimp only [q₂]; linarith
    rw [hW_split hdep, Finset.sum_union hdisj, infl_and_disjoint hdisj hd1 hd2]
    have hA : ∑ i ∈ A, (Bge1Coord (fun x => g₁ x && g₂ x) i +
        2 * Real.sqrt 2 * |fourier (fun x => g₁ x && g₂ x) {i}| ^ ((3 : ℝ) / 2)) ≤ q₂ * Wpot g₁ := by
      rw [hW_split hd1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => and_coord_bound hdisj hd1 hd2 hi
    have hB : ∑ i ∈ B, (Bge1Coord (fun x => g₁ x && g₂ x) i +
        2 * Real.sqrt 2 * |fourier (fun x => g₁ x && g₂ x) {i}| ^ ((3 : ℝ) / 2)) ≤ q₁ * Wpot g₂ := by
      have hswap : (fun x : Fin n → Bool => g₁ x && g₂ x) = fun x => g₂ x && g₁ x :=
        funext fun x => Bool.and_comm _ _
      rw [hswap, hW_split hd2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => and_coord_bound hdisj.symm hd2 hd1 hi
    have hm1 := mul_le_mul_of_nonneg_left ih1 hq2_0
    have hm2 := mul_le_mul_of_nonneg_left ih2 hq1_0
    change _ ≤ 2 * Real.sqrt 2 * (q₂ * totalInfluence g₁ + q₁ * totalInfluence g₂)
    linarith
  | @or g₁ g₂ A B hdisj h₁ h₂ ih1 ih2 =>
    have hdem : (fun x : Fin n → Bool => g₁ x || g₂ x) =
        fun x => !((!g₁ x) && (!g₂ x)) := funext fun x => by cases g₁ x <;> cases g₂ x <;> rfl
    rw [hdem, Wpot_not, totalInfluence_not]
    have hd1 : DependsOn A (fun x => sgn (!g₁ x)) := dependsOn_not (readOnceB2_dependsOn h₁)
    have hd2 : DependsOn B (fun x => sgn (!g₂ x)) := dependsOn_not (readOnceB2_dependsOn h₂)
    have hdep : DependsOn (A ∪ B) (fun x => sgn ((!g₁ x) && (!g₂ x))) := dependsOn_and hd1 hd2
    have hW_split : ∀ {X : Finset (Fin n)} {h : (Fin n → Bool) → Bool},
        DependsOn X (fun x => sgn (h x)) →
        Wpot h = ∑ i ∈ X, (Bge1Coord h i + 2 * Real.sqrt 2 * |fourier h {i}| ^ ((3 : ℝ) / 2)) := by
      intro X h hX
      unfold Wpot
      rw [Bge1_eq_sum_support hX, S14_eq_sum_support hX, Finset.mul_sum, ← Finset.sum_add_distrib]
    set q₁ := (1 - fourier (fun x => !g₁ x) ∅) / 2
    set q₂ := (1 - fourier (fun x => !g₂ x) ∅) / 2
    have hq1_0 : 0 ≤ q₁ := by
      have h := abs_fourier_le_one (fun x => !g₁ x) ∅; rw [abs_le] at h; dsimp only [q₁]; linarith
    have hq2_0 : 0 ≤ q₂ := by
      have h := abs_fourier_le_one (fun x => !g₂ x) ∅; rw [abs_le] at h; dsimp only [q₂]; linarith
    rw [hW_split hdep, Finset.sum_union hdisj, infl_and_disjoint hdisj hd1 hd2]
    have hA : ∑ i ∈ A, (Bge1Coord (fun x => (!g₁ x) && (!g₂ x)) i +
        2 * Real.sqrt 2 * |fourier (fun x => (!g₁ x) && (!g₂ x)) {i}| ^ ((3 : ℝ) / 2)) ≤
        q₂ * Wpot (fun x => !g₁ x) := by
      rw [hW_split hd1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => and_coord_bound hdisj hd1 hd2 hi
    have hB : ∑ i ∈ B, (Bge1Coord (fun x => (!g₁ x) && (!g₂ x)) i +
        2 * Real.sqrt 2 * |fourier (fun x => (!g₁ x) && (!g₂ x)) {i}| ^ ((3 : ℝ) / 2)) ≤
        q₁ * Wpot (fun x => !g₂ x) := by
      have hswap : (fun x : Fin n → Bool => (!g₁ x) && (!g₂ x)) = fun x => (!g₂ x) && (!g₁ x) :=
        funext fun x => Bool.and_comm _ _
      rw [hswap, hW_split hd2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => and_coord_bound hdisj.symm hd2 hd1 hi
    rw [Wpot_not] at hA hB
    rw [totalInfluence_not g₁, totalInfluence_not g₂]
    have hm1 := mul_le_mul_of_nonneg_left ih1 hq2_0
    have hm2 := mul_le_mul_of_nonneg_left ih2 hq1_0
    change _ ≤ 2 * Real.sqrt 2 * (q₂ * totalInfluence g₁ + q₁ * totalInfluence g₂)
    linarith

/-! ### Part 3: Pointwise Uphill & Critical Hölder-Downhill Bounds for `Δ_i(M_{1/4})` -/

private noncomputable def pExp (k : ℕ) : ℝ := (2 : ℝ) - 1 / (2 * (k : ℝ))

private noncomputable def M14 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
    (S.card : ℝ) * |fourier f S| ^ (pExp S.card)

private noncomputable def Qk (k : ℕ) (x y : ℝ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * y ^ (pExp (k + 1)) -
    (k : ℝ) * (((x + y) ^ (pExp k) + |x - y| ^ (pExp k)) / 2 - x ^ (pExp k))

private lemma rpow_subadd_of_le_one {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (ne_of_gt hα0)]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow (ne_of_gt hα0)]
    · have hab : 0 < a + b := add_pos ha_pos hb_pos
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
        have hle1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
        have hpos : 0 < a / (a + b) := div_pos ha_pos hab
        calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a / (a + b)) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
        have hle1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
        have hpos : 0 < b / (a + b) := div_pos hb_pos hab
        calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (b / (a + b)) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα1
      have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
        have e : a / (a + b) + b / (a + b) = 1 := by field_simp [ne_of_gt hab]
        linarith
      rw [Real.div_rpow (le_of_lt ha_pos) (le_of_lt hab),
        Real.div_rpow (le_of_lt hb_pos) (le_of_lt hab), ← add_div,
        one_le_div (Real.rpow_pos_of_pos hab α)] at hsum
      exact hsum

private lemma uphill_phi_ge {p t : ℝ} (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ (p - 1) - 1 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 - t ^ p := by
  let φ : ℝ → ℝ := fun u => ((1 + u) ^ p + (1 - u) ^ p) / 2 - u ^ p
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by
    have hp0 : 0 ≤ p := by linarith
    have c1 : ContinuousOn (fun u : ℝ => (1 + u) ^ p) (Set.Icc 0 1) :=
      ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
        (fun _ _ => Or.inr hp0)
    have c2 : ContinuousOn (fun u : ℝ => (1 - u) ^ p) (Set.Icc 0 1) :=
      ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
        (fun _ _ => Or.inr hp0)
    have c3 : ContinuousOn (fun u : ℝ => u ^ p) (Set.Icc 0 1) :=
      ContinuousOn.rpow_const continuous_id.continuousOn (fun _ _ => Or.inr hp0)
    exact ((c1.add c2).div_const 2).sub c3
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ ((p / 2) * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1) - 2 * u ^ (p - 1))) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have d1 : HasDerivAt (fun x : ℝ => (1 + x) ^ p) (p * (1 + u) ^ (p - 1)) u := by
      have da : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      simpa using da.rpow_const (Or.inl (ne_of_gt (by linarith : 0 < 1 + u)))
    have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ p) (-p * (1 - u) ^ (p - 1)) u := by
      have da : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      have dp := da.rpow_const (p := p) (Or.inl (ne_of_gt (by linarith : 0 < 1 - u)))
      have e : -1 * p * (1 - u) ^ (p - 1) = -p * (1 - u) ^ (p - 1) := by ring
      rwa [e] at dp
    have d3 : HasDerivAt (fun x : ℝ => x ^ p) (p * u ^ (p - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl (ne_of_gt hu0))
    have dtot := ((d1.add d2).div_const 2).sub d3
    have e : (p * (1 + u) ^ (p - 1) + -p * (1 - u) ^ (p - 1)) / 2 - p * u ^ (p - 1) =
        p / 2 * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1) - 2 * u ^ (p - 1)) := by ring
    rwa [e] at dtot
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u hu).deriv]
      have hα0 : 0 < p - 1 := by linarith
      have hα1 : p - 1 ≤ 1 := by linarith
      have hsub := rpow_subadd_of_le_one (by linarith [hu.2] : 0 ≤ 1 - u)
        (by linarith [hu.1] : 0 ≤ 2 * u) hα0 hα1
      have heq : (1 - u) + 2 * u = 1 + u := by ring
      rw [heq] at hsub
      have h2pow : (2 * u) ^ (p - 1) ≤ 2 * u ^ (p - 1) := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt hu.1)]
        have h2le : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        rw [Real.rpow_one] at h2le
        exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (le_of_lt hu.1) _)
      have hnonpos : (1 + u) ^ (p - 1) - (1 - u) ^ (p - 1) - 2 * u ^ (p - 1) ≤ 0 := by linarith
      have hp0 : 0 ≤ p / 2 := by linarith
      nlinarith
  have hle := hanti ⟨ht0, ht1⟩ ⟨by norm_num, le_refl 1⟩ ht1
  have hφ1 : φ 1 = (2 : ℝ) ^ (p - 1) - 1 := by
    dsimp only [φ]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    have hsub1 : (1 : ℝ) - 1 = 0 := by norm_num
    rw [h11, hsub1, Real.zero_rpow (by linarith), add_zero, Real.one_rpow]
    have hdiv : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hdiv]
  rw [hφ1] at hle
  exact hle

private lemma bernoulli_ck {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (pExp k - 1) - 1) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp : (2 : ℝ) ^ (pExp k - 1) = 2 * Real.exp (-(Real.log 2 / (2 * (k : ℝ)))) := by
    unfold pExp
    have e : (2 : ℝ) - 1 / (2 * (k : ℝ)) - 1 = 1 + (-(1 / (2 * (k : ℝ)))) := by ring
    rw [e, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2; ring
  have hadd := Real.add_one_le_exp (-(Real.log 2 / (2 * (k : ℝ))))
  have hck_ge : 1 - Real.log 2 / (k : ℝ) ≤ (2 : ℝ) ^ (pExp k - 1) - 1 := by
    rw [hexp]
    have e : 2 * (-(Real.log 2 / (2 * (k : ℝ))) + 1) - 1 = 1 - Real.log 2 / (k : ℝ) := by ring
    linarith
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hlog2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos one_lt_two)
  have hbase_nn : 0 ≤ 1 - Real.log 2 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : Real.log 2 / (k : ℝ) ≤ Real.log 2 := div_le_self hlog2_nn hk1
    linarith
  have hbern : 1 - (k : ℝ) * (Real.log 2 / (k : ℝ)) ≤ (1 - Real.log 2 / (k : ℝ)) ^ k := by
    have h := one_add_mul_le_pow (a := -(Real.log 2 / (k : ℝ))) (by linarith) k
    have h1 : 1 + (k : ℝ) * -(Real.log 2 / (k : ℝ)) = 1 - (k : ℝ) * (Real.log 2 / (k : ℝ)) := by ring
    have h2 : 1 + -(Real.log 2 / (k : ℝ)) = 1 - Real.log 2 / (k : ℝ) := by ring
    rwa [h1, h2] at h
  have hcancel : (k : ℝ) * (Real.log 2 / (k : ℝ)) = Real.log 2 := mul_div_cancel₀ _ (ne_of_gt hk_pos)
  rw [hcancel] at hbern
  have hpow : (1 - Real.log 2 / (k : ℝ)) ^ k ≤ ((2 : ℝ) ^ (pExp k - 1) - 1) ^ k :=
    pow_le_pow_left₀ hbase_nn hck_ge k
  linarith

private lemma Qk_uphill_le {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    Qk k x y ≤ 4 * y ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp1 : (3 / 2 : ℝ) ≤ pExp k := by
    unfold pExp
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hp2 : pExp k ≤ 2 := by
    unfold pExp
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    linarith
  rcases eq_or_lt_of_le (le_trans hx0 hxy) with hy0 | hy_pos
  · have hx_eq : x = 0 := le_antisymm (by linarith) hx0
    have hy_eq : y = 0 := hy0.symm
    subst hx_eq; subst hy_eq
    unfold Qk
    have hp_pos1 : 0 < pExp (k + 1) := by
      unfold pExp
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have h : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hp_pos : 0 < pExp k := by linarith
    simp [Real.zero_rpow (ne_of_gt hp_pos1), Real.zero_rpow (ne_of_gt hp_pos)]
  · set t := x / y
    have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hy_pos)
    have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr hxy
    have hphi := uphill_phi_ge hp1 hp2 ht0 ht1
    set ck := (2 : ℝ) ^ (pExp k - 1) - 1
    have hck_pos : 0 < ck := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (pExp k - 1) :=
        Real.one_lt_rpow one_lt_two (by linarith)
      linarith
    have hck_pow := bernoulli_ck hk
    have hscale : ck * y ^ (pExp k) ≤ ((x + y) ^ (pExp k) + |x - y| ^ (pExp k)) / 2 - x ^ (pExp k) := by
      have hm := mul_le_mul_of_nonneg_right hphi (Real.rpow_nonneg (le_of_lt hy_pos) (pExp k))
      have h1 : (1 + t) ^ (pExp k) * y ^ (pExp k) = (x + y) ^ (pExp k) := by
        rw [← Real.mul_rpow (by linarith) (le_of_lt hy_pos)]
        congr 1; dsimp only [t]; field_simp [ne_of_gt hy_pos]; ring
      have h2 : (1 - t) ^ (pExp k) * y ^ (pExp k) = |x - y| ^ (pExp k) := by
        rw [← Real.mul_rpow (by linarith) (le_of_lt hy_pos), abs_of_nonpos (by linarith : x - y ≤ 0)]
        congr 1; dsimp only [t]; field_simp [ne_of_gt hy_pos]; ring
      have h3 : t ^ (pExp k) * y ^ (pExp k) = x ^ (pExp k) := by
        rw [← Real.mul_rpow ht0 (le_of_lt hy_pos)]
        congr 1; dsimp only [t]; field_simp [ne_of_gt hy_pos]
      have hlhs : (((1 + t) ^ pExp k + (1 - t) ^ pExp k) / 2 - t ^ pExp k) * y ^ pExp k =
          ((x + y) ^ pExp k + |x - y| ^ pExp k) / 2 - x ^ pExp k := by
        calc (((1 + t) ^ pExp k + (1 - t) ^ pExp k) / 2 - t ^ pExp k) * y ^ pExp k
            = ((1 + t) ^ pExp k * y ^ pExp k + (1 - t) ^ pExp k * y ^ pExp k) / 2 -
                t ^ pExp k * y ^ pExp k := by ring
          _ = ((x + y) ^ pExp k + |x - y| ^ pExp k) / 2 - x ^ pExp k := by rw [h1, h2, h3]
      linarith
    -- Weighted AM-GM: (k/(k+1)) (ck y^{p_k}) + (1/(k+1)) (ck^{-k} y^2) ≥ y^{p_{k+1}}
    set α := (k : ℝ) / ((k + 1 : ℕ) : ℝ)
    set β := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hαβ : α + β = 1 := by
      dsimp only [α, β]; push_cast; field_simp [ne_of_gt hk1_pos]
    have hU_nn : 0 ≤ ck * y ^ pExp k := mul_nonneg (le_of_lt hck_pos) (Real.rpow_nonneg (le_of_lt hy_pos) _)
    have hV_nn : 0 ≤ (ck ^ k)⁻¹ * y ^ 2 := mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hck_pos) k)) (sq_nonneg y)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (le_of_lt hk_pos) (le_of_lt hk1_pos))
      (div_nonneg (by norm_num) (le_of_lt hk1_pos)) hU_nn hV_nn hαβ
    have hgeom : (ck * y ^ pExp k) ^ α * ((ck ^ k)⁻¹ * y ^ 2) ^ β = y ^ pExp (k + 1) := by
      rw [Real.mul_rpow (le_of_lt hck_pos) (Real.rpow_nonneg (le_of_lt hy_pos) _),
        Real.mul_rpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hck_pos) k)) (sq_nonneg y),
        ← Real.rpow_mul (le_of_lt hy_pos)]
      have hy2 : (y ^ 2) ^ β = y ^ (2 * β) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul (le_of_lt hy_pos)]; norm_num
      have hck_cancel : ck ^ α * ((ck ^ k)⁻¹) ^ β = 1 := by
        rw [← Real.rpow_natCast ck k, ← Real.rpow_neg (le_of_lt hck_pos),
          ← Real.rpow_mul (le_of_lt hck_pos), ← Real.rpow_add hck_pos]
        have he : α + -(k : ℝ) * β = 0 := by dsimp only [α, β]; ring
        rw [he, Real.rpow_zero]
      have hy_exp : pExp k * α + 2 * β = pExp (k + 1) := by
        unfold pExp; dsimp only [α, β]; push_cast; field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]; ring
      rw [hy2]
      calc ck ^ α * y ^ (pExp k * α) * (((ck ^ k)⁻¹) ^ β * y ^ (2 * β))
          = (ck ^ α * ((ck ^ k)⁻¹) ^ β) * (y ^ (pExp k * α) * y ^ (2 * β)) := by ring
        _ = 1 * y ^ (pExp k * α + 2 * β) := by rw [hck_cancel, ← Real.rpow_add hy_pos]
        _ = y ^ pExp (k + 1) := by rw [one_mul, hy_exp]
    rw [hgeom] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (le_of_lt hk1_pos)
    have hrhs : ((k + 1 : ℕ) : ℝ) * (α * (ck * y ^ pExp k) + β * ((ck ^ k)⁻¹ * y ^ 2)) =
        (k : ℝ) * (ck * y ^ pExp k) + (ck ^ k)⁻¹ * y ^ 2 := by
      dsimp only [α, β]; field_simp [ne_of_gt hk1_pos]
    rw [hrhs] at hmul
    have hinv_le : (ck ^ k)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (pow_pos hck_pos k) (by norm_num)]
      linarith
    have hck_term : (ck ^ k)⁻¹ * y ^ 2 ≤ 4 * y ^ 2 :=
      mul_le_mul_of_nonneg_right hinv_le (sq_nonneg y)
    have hk_scale : (k : ℝ) * (ck * y ^ pExp k) ≤
        (k : ℝ) * (((x + y) ^ pExp k + |x - y| ^ pExp k) / 2 - x ^ pExp k) :=
      mul_le_mul_of_nonneg_left hscale (le_of_lt hk_pos)
    unfold Qk
    linarith

private lemma downhill_psi_ge {p t : ℝ} (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (p * (p - 1) / 2) * t ^ 2 ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 - 1 := by
  let g : ℝ → ℝ := fun u => ((1 + u) ^ p + (1 - u) ^ p) / 2 - 1 - (p * (p - 1) / 2) * u ^ 2
  let g1 : ℝ → ℝ := fun u => (p / 2) * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) - p * (p - 1) * u
  have hdg : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g1 u) u := by
    intro u hu
    have hp_u : 0 < 1 + u := by linarith [hu.1]
    have hm_u : 0 < 1 - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun x : ℝ => (1 + x) ^ p) (p * (1 + u) ^ (p - 1)) u := by
      have da : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      simpa using da.rpow_const (Or.inl (ne_of_gt hp_u))
    have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ p) (-p * (1 - u) ^ (p - 1)) u := by
      have da : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      have dp := da.rpow_const (p := p) (Or.inl (ne_of_gt hm_u))
      have e : -1 * p * (1 - u) ^ (p - 1) = -p * (1 - u) ^ (p - 1) := by ring
      rwa [e] at dp
    have d3 : HasDerivAt (fun x : ℝ => (p * (p - 1) / 2) * x ^ 2) (p * (p - 1) * u) u := by
      have h : (fun x : ℝ => (p * (p - 1) / 2) * x ^ 2) = fun x => (p * (p - 1) / 2) * (x * x) :=
        funext fun x => by rw [sq]
      rw [h]
      have dm := ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).const_mul (p * (p - 1) / 2)
      rwa [show (p * (p - 1) / 2) * (1 * u + u * 1) = p * (p - 1) * u by ring] at dm
    have dtot := (((d1.add d2).div_const 2).sub_const 1).sub d3
    have e : (p * (1 + u) ^ (p - 1) + -p * (1 - u) ^ (p - 1)) / 2 - p * (p - 1) * u = g1 u := by
      dsimp only [g1]; ring
    rwa [e] at dtot
  have hdg1 : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g1 ((p * (p - 1) / 2) * ((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) - 2)) u := by
    intro u hu
    have hp_u : 0 < 1 + u := by linarith [hu.1]
    have hm_u : 0 < 1 - u := by linarith [hu.2]
    have d1 : HasDerivAt (fun x : ℝ => (1 + x) ^ (p - 1)) ((p - 1) * (1 + u) ^ (p - 2)) u := by
      have da : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have dp := da.rpow_const (p := p - 1) (Or.inl (ne_of_gt hp_u))
      have e : p - 1 - 1 = p - 2 := by ring
      simpa [e] using dp
    have d2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (p - 1)) (-(p - 1) * (1 - u) ^ (p - 2)) u := by
      have da : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      have dp := da.rpow_const (p := p - 1) (Or.inl (ne_of_gt hm_u))
      have e : -1 * (p - 1) * (1 - u) ^ (p - 1 - 1) = -(p - 1) * (1 - u) ^ (p - 2) := by
        have e2 : p - 1 - 1 = p - 2 := by ring
        rw [e2]; ring
      rwa [e] at dp
    have d3 : HasDerivAt (fun x : ℝ => p * (p - 1) * x) (p * (p - 1)) u := by
      simpa using (hasDerivAt_id u).const_mul (p * (p - 1))
    have dtot := ((d1.sub d2).const_mul (p / 2)).sub d3
    have e : p / 2 * ((p - 1) * (1 + u) ^ (p - 2) - -(p - 1) * (1 - u) ^ (p - 2)) - p * (p - 1) =
        p * (p - 1) / 2 * ((1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) - 2) := by ring
    rwa [e] at dtot
  have hg1_mono : MonotoneOn g1 (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun u hu => (hdg1 u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hdg1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hdg1 u hu').deriv]
      have hp_u : 0 < 1 + u := by linarith [hu'.1]
      have hm_u : 0 < 1 - u := by linarith [hu'.2]
      have hamgm : 2 * ((1 + u) ^ (p - 2) * (1 - u) ^ (p - 2)) ^ ((1 : ℝ) / 2) ≤
          (1 + u) ^ (p - 2) + (1 - u) ^ (p - 2) := by
        have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg (le_of_lt hp_u) (p - 2))
          (Real.rpow_nonneg (le_of_lt hm_u) (p - 2)) (by norm_num)
        rw [← Real.mul_rpow (Real.rpow_nonneg (le_of_lt hp_u) (p - 2))
          (Real.rpow_nonneg (le_of_lt hm_u) (p - 2))] at h
        linarith
      have hprod : ((1 + u) ^ (p - 2) * (1 - u) ^ (p - 2)) ^ ((1 : ℝ) / 2) =
          (1 - u ^ 2) ^ ((p - 2) / 2) := by
        rw [← Real.mul_rpow (le_of_lt hp_u) (le_of_lt hm_u),
          ← Real.rpow_mul (mul_nonneg (le_of_lt hp_u) (le_of_lt hm_u))]
        have h1 : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
        have h2 : (p - 2) * ((1 : ℝ) / 2) = (p - 2) / 2 := by ring
        rw [h1, h2]
      have hge1 : 1 ≤ (1 - u ^ 2) ^ ((p - 2) / 2) := by
        have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have hle1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
        calc (1 : ℝ) = (1 - u ^ 2) ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ ≤ (1 - u ^ 2) ^ ((p - 2) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
      have hfac_nn : 0 ≤ p * (p - 1) / 2 := by nlinarith
      rw [hprod] at hamgm
      nlinarith
  have hg1_nn : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ g1 u := by
    intro u hu
    have h0 : g1 0 = 0 := by simp [g1]
    have hle := hg1_mono ⟨le_refl 0, ht0⟩ hu hu.1
    linarith
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun u hu => (hdg u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hdg u hu').deriv]
      exact hg1_nn u hu'
  have h0 : g 0 = 0 := by simp [g]
  have hle := hg_mono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  dsimp only [g] at hle h0
  linarith

private lemma bernoulli_dk {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) ≤ (pExp k * (pExp k - 1) / 2) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdk_ge : 1 - 3 / (4 * (k : ℝ)) ≤ pExp k * (pExp k - 1) / 2 := by
    unfold pExp
    have hsq : 0 ≤ 1 / (8 * (k : ℝ) ^ 2) := by positivity
    have e : ((2 : ℝ) - 1 / (2 * (k : ℝ))) * ((2 : ℝ) - 1 / (2 * (k : ℝ)) - 1) / 2 =
        1 - 3 / (4 * (k : ℝ)) + 1 / (8 * (k : ℝ) ^ 2) := by
      field_simp [ne_of_gt hk_pos]; ring
    linarith
  have hbase_nn : 0 ≤ 1 - 3 / (4 * (k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : 3 / (4 * (k : ℝ)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hbern : 1 - (k : ℝ) * (3 / (4 * (k : ℝ))) ≤ (1 - 3 / (4 * (k : ℝ))) ^ k := by
    have h := one_add_mul_le_pow (a := -(3 / (4 * (k : ℝ)))) (by linarith) k
    have h1 : 1 + (k : ℝ) * -(3 / (4 * (k : ℝ))) = 1 - (k : ℝ) * (3 / (4 * (k : ℝ))) := by ring
    have h2 : 1 + -(3 / (4 * (k : ℝ))) = 1 - 3 / (4 * (k : ℝ)) := by ring
    rwa [h1, h2] at h
  have hcancel : (k : ℝ) * (3 / (4 * (k : ℝ))) = 3 / 4 := by
    field_simp [ne_of_gt hk_pos]
  rw [hcancel] at hbern
  have hpow := pow_le_pow_left₀ hbase_nn hdk_ge k
  linarith

private lemma Qk_downhill_le {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hy0 : 0 ≤ y) (hyx : y < x) :
    Qk k x y ≤ 4 * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx_pos : 0 < x := lt_of_le_of_lt hy0 hyx
  have hp1 : (3 / 2 : ℝ) ≤ pExp k := by
    unfold pExp
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hp2 : pExp k ≤ 2 := by
    unfold pExp
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    linarith
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · unfold Qk
    have hp_pos1 : 0 < pExp (k + 1) := by
      unfold pExp
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have h : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    simp [Real.zero_rpow (ne_of_gt hp_pos1), abs_of_pos hx_pos]
  · set t := y / x
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hy_pos) (le_of_lt hx_pos)
    have ht1 : t < 1 := (div_lt_one hx_pos).mpr hyx
    have hpsi := downhill_psi_ge hp1 hp2 ht0 ht1
    set dk := pExp k * (pExp k - 1) / 2
    have hdk_pos : 0 < dk := by dsimp only [dk]; nlinarith
    have hdk_pow := bernoulli_dk hk
    have hscale : dk * x ^ (-(1 / (2 * (k : ℝ)))) * y ^ 2 ≤
        ((x + y) ^ (pExp k) + |x - y| ^ (pExp k)) / 2 - x ^ (pExp k) := by
      have hm := mul_le_mul_of_nonneg_right hpsi (Real.rpow_nonneg (le_of_lt hx_pos) (pExp k))
      have h1 : (1 + t) ^ (pExp k) * x ^ (pExp k) = (x + y) ^ (pExp k) := by
        rw [← Real.mul_rpow (by linarith) (le_of_lt hx_pos)]
        congr 1; dsimp only [t]; field_simp [ne_of_gt hx_pos]
      have h2 : (1 - t) ^ (pExp k) * x ^ (pExp k) = |x - y| ^ (pExp k) := by
        rw [← Real.mul_rpow (by linarith) (le_of_lt hx_pos), abs_of_pos (by linarith : 0 < x - y)]
        congr 1; dsimp only [t]; field_simp [ne_of_gt hx_pos]
      have hlhs : dk * t ^ 2 * x ^ (pExp k) = dk * x ^ (-(1 / (2 * (k : ℝ)))) * y ^ 2 := by
        have hxpow : x ^ (pExp k) = x ^ 2 * x ^ (-(1 / (2 * (k : ℝ)))) := by
          unfold pExp
          rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_two]
        rw [hxpow]
        dsimp only [t]; field_simp [ne_of_gt hx_pos]
      have hrhs : (((1 + t) ^ pExp k + (1 - t) ^ pExp k) / 2 - 1) * x ^ pExp k =
          ((x + y) ^ pExp k + |x - y| ^ pExp k) / 2 - x ^ pExp k := by
        calc (((1 + t) ^ pExp k + (1 - t) ^ pExp k) / 2 - 1) * x ^ pExp k
            = ((1 + t) ^ pExp k * x ^ pExp k + (1 - t) ^ pExp k * x ^ pExp k) / 2 - x ^ pExp k := by ring
          _ = ((x + y) ^ pExp k + |x - y| ^ pExp k) / 2 - x ^ pExp k := by rw [h1, h2]
      linarith
    -- Critical weighted AM-GM: (k/(k+1)) (dk x^{-1/(2k)} y^2) + (1/(k+1)) (dk^{-k} x^{1/2} y^{3/2}) ≥ y^{p_{k+1}}
    set α := (k : ℝ) / ((k + 1 : ℕ) : ℝ)
    set β := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hαβ : α + β = 1 := by
      dsimp only [α, β]; push_cast; field_simp [ne_of_gt hk1_pos]
    set U := dk * x ^ (-(1 / (2 * (k : ℝ)))) * y ^ 2
    set V := (dk ^ k)⁻¹ * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2)
    have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
    have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (le_of_lt hk_pos) (le_of_lt hk1_pos))
      (div_nonneg (by norm_num) (le_of_lt hk1_pos)) hU_nn hV_nn hαβ
    have hgeom : U ^ α * V ^ β = y ^ pExp (k + 1) := by
      dsimp only [U, V]
      rw [Real.mul_rpow (mul_nonneg (le_of_lt hdk_pos) (Real.rpow_nonneg (le_of_lt hx_pos) _)) (sq_nonneg y),
        Real.mul_rpow (le_of_lt hdk_pos) (Real.rpow_nonneg (le_of_lt hx_pos) _),
        Real.mul_rpow (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hdk_pos) k)) (Real.rpow_nonneg (le_of_lt hx_pos) _))
          (Real.rpow_nonneg (le_of_lt hy_pos) _),
        Real.mul_rpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hdk_pos) k)) (Real.rpow_nonneg (le_of_lt hx_pos) _),
        ← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_mul (le_of_lt hx_pos),
        ← Real.rpow_mul (le_of_lt hy_pos)]
      have hy2 : (y ^ 2) ^ α = y ^ (2 * α) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul (le_of_lt hy_pos)]; norm_num
      have hdk_cancel : dk ^ α * ((dk ^ k)⁻¹) ^ β = 1 := by
        rw [← Real.rpow_natCast dk k, ← Real.rpow_neg (le_of_lt hdk_pos),
          ← Real.rpow_mul (le_of_lt hdk_pos), ← Real.rpow_add hdk_pos]
        have he : α + -(k : ℝ) * β = 0 := by dsimp only [α, β]; ring
        rw [he, Real.rpow_zero]
      have hx_cancel : x ^ (-(1 / (2 * (k : ℝ))) * α) * x ^ (((1 : ℝ) / 2) * β) = 1 := by
        rw [← Real.rpow_add hx_pos]
        have he : -(1 / (2 * (k : ℝ))) * α + ((1 : ℝ) / 2) * β = 0 := by
          dsimp only [α, β]; field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]; ring
        rw [he, Real.rpow_zero]
      have hy_exp : 2 * α + ((3 : ℝ) / 2) * β = pExp (k + 1) := by
        unfold pExp; dsimp only [α, β]; push_cast; field_simp [ne_of_gt hk1_pos]; ring
      rw [hy2]
      calc dk ^ α * x ^ (-(1 / (2 * (k : ℝ))) * α) * y ^ (2 * α) *
            (((dk ^ k)⁻¹) ^ β * x ^ (((1 : ℝ) / 2) * β) * y ^ (((3 : ℝ) / 2) * β))
          = (dk ^ α * ((dk ^ k)⁻¹) ^ β) *
            (x ^ (-(1 / (2 * (k : ℝ))) * α) * x ^ (((1 : ℝ) / 2) * β)) *
            (y ^ (2 * α) * y ^ (((3 : ℝ) / 2) * β)) := by ring
        _ = 1 * 1 * y ^ (2 * α + ((3 : ℝ) / 2) * β) := by
            rw [hdk_cancel, hx_cancel, ← Real.rpow_add hy_pos]
        _ = y ^ pExp (k + 1) := by rw [one_mul, one_mul, hy_exp]
    rw [hgeom] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (le_of_lt hk1_pos)
    have hrhs : ((k + 1 : ℕ) : ℝ) * (α * U + β * V) = (k : ℝ) * U + V := by
      dsimp only [α, β]; field_simp [ne_of_gt hk1_pos]
    rw [hrhs] at hmul
    have hinv_le : (dk ^ k)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (pow_pos hdk_pos k) (by norm_num)]
      linarith
    have hV_le : V ≤ 4 * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) := by
      dsimp only [V]
      have hxy_nn : 0 ≤ x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) := by positivity
      calc (dk ^ k)⁻¹ * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2)
          = (dk ^ k)⁻¹ * (x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ 4 * (x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hinv_le hxy_nn
        _ = 4 * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) := by ring
    have hk_scale : (k : ℝ) * U ≤
        (k : ℝ) * (((x + y) ^ pExp k + |x - y| ^ pExp k) / 2 - x ^ pExp k) :=
      mul_le_mul_of_nonneg_left hscale (le_of_lt hk_pos)
    unfold Qk
    linarith

private lemma Qk_le_combined {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    Qk k x y ≤ 4 * y ^ 2 + 4 * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) := by
  rcases le_or_gt x y with hxy | hyx
  · have h1 := Qk_uphill_le hk hx0 hxy
    have h2 : 0 ≤ 4 * x ^ ((1 : ℝ) / 2) * y ^ ((3 : ℝ) / 2) := by positivity
    linarith
  · have h1 := Qk_downhill_le hk hy0 hyx
    have h2 : 0 ≤ 4 * y ^ 2 := by positivity
    linarith

/-! ### Part 4: Coordinate-Drop Pigeonhole, Induction on `n`, & Log-Jensen Closure -/

private lemma abs_pair_rpow_eq (a b p : ℝ) :
    |a + b| ^ p + |a - b| ^ p = (|a| + |b|) ^ p + abs (|a| - |b|) ^ p := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith : 0 ≤ a + b)]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    have h1 : |a + b| = |a - -b| := by congr 1; ring
    have h2 : |a - b| = a + -b := by rw [abs_of_nonneg (by linarith)]; ring
    rw [h1, h2, add_comm]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    have h1 : |a + b| = |-a - b| := by
      rw [← abs_neg (a + b)]; congr 1; ring
    have h2 : |a - b| = -a + b := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, add_comm]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    have h1 : |a + b| = -a + -b := by
      rw [abs_of_nonpos (by linarith)]; ring
    have h2 : |a - b| = |-a - -b| := by
      rw [← abs_neg (a - b)]; congr 1; ring
    rw [h1, h2]

private lemma Qk_algebra (k : ℕ) (a b : ℝ) :
    (k : ℝ) * |a| ^ pExp k + ((k + 1 : ℕ) : ℝ) * |b| ^ pExp (k + 1) -
      ((k : ℝ) * |a + b| ^ pExp k + (k : ℝ) * |a - b| ^ pExp k) / 2 =
    Qk k |a| |b| := by
  unfold Qk
  have h1 : (k : ℝ) * |a + b| ^ pExp k + (k : ℝ) * |a - b| ^ pExp k =
      (k : ℝ) * ((|a| + |b|) ^ pExp k + abs (|a| - |b|) ^ pExp k) := by
    rw [← mul_add, abs_pair_rpow_eq]
  rw [h1]; ring

private lemma M14_split_le {m : ℕ} (i : Fin (m + 1)) (f : (Fin (m + 1) → Bool) → Bool) :
    M14 f - (M14 (restrict i false f) + M14 (restrict i true f)) / 2 ≤
      |fourier f {i}| ^ ((3 : ℝ) / 2) + 4 * inflCoord f i + 4 * Bge1Coord f i := by
  let term : ∀ {r : ℕ}, ((Fin r → Bool) → Bool) → Finset (Fin r) → ℝ :=
    fun g S => if S = ∅ then (0 : ℝ) else (S.card : ℝ) * |fourier g S| ^ pExp S.card
  have hM_all : ∀ {r : ℕ} (g : (Fin r → Bool) → Bool),
      M14 g = ∑ S : Finset (Fin r), term g S := by
    intro r g
    unfold M14
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin r)))]
    have h0 : term g ∅ = 0 := if_pos rfl
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun S hS => (if_neg (Finset.ne_of_mem_erase hS)).symm
  rw [hM_all f, hM_all (restrict i false f), hM_all (restrict i true f),
    sum_finset_split i, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
  have h0 : term f ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i)) +
      term f (insert i ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i))) -
      (term (restrict i false f) ∅ + term (restrict i true f) ∅) / 2 =
      |fourier f {i}| ^ ((3 : ℝ) / 2) := by
    dsimp only [term]
    rw [Finset.map_empty, show insert i (∅ : Finset (Fin (m + 1))) = {i} from rfl]
    simp only [↓reduceIte, Finset.singleton_ne_empty, Finset.card_singleton, Nat.cast_one,
      one_mul, zero_add, add_zero, zero_div, sub_zero]
    unfold pExp; norm_num
  rw [h0]
  have hNE_term : ∀ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      (term f (T.map (Fin.succAboveEmb i)) + term f (insert i (T.map (Fin.succAboveEmb i))) -
        (term (restrict i false f) T + term (restrict i true f) T) / 2) =
      Qk T.card |fourier f (T.map (Fin.succAboveEmb i))|
        |fourier f (insert i (T.map (Fin.succAboveEmb i)))| := by
    intro T hT
    have hTne := Finset.ne_of_mem_erase hT
    have hmap_ne : T.map (Fin.succAboveEmb i) ≠ ∅ := by
      intro h
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
      have : i.succAbove j ∈ T.map (Fin.succAboveEmb i) := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      simp [h] at this
    dsimp only [term]
    rw [if_neg hmap_ne, if_neg (Finset.insert_ne_empty i _), if_neg hTne, if_neg hTne,
      Finset.card_insert_of_notMem (notMem_map_succAbove i T), Finset.card_map,
      fourier_restrict_false i f T, fourier_restrict_true i f T]
    exact Qk_algebra T.card (fourier f (T.map (Fin.succAboveEmb i)))
      (fourier f (insert i (T.map (Fin.succAboveEmb i))))
  have hsum_eq : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      (term f (T.map (Fin.succAboveEmb i)) + term f (insert i (T.map (Fin.succAboveEmb i))) -
        (term (restrict i false f) T + term (restrict i true f) T) / 2) =
      ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        Qk T.card |fourier f (T.map (Fin.succAboveEmb i))|
          |fourier f (insert i (T.map (Fin.succAboveEmb i)))| :=
    Finset.sum_congr rfl hNE_term
  rw [hsum_eq]
  have hsum_le : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      Qk T.card |fourier f (T.map (Fin.succAboveEmb i))|
        |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ≤
      ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        (4 * |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ 2 +
         4 * |fourier f (T.map (Fin.succAboveEmb i))| ^ ((1 : ℝ) / 2) *
           |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ ((3 : ℝ) / 2)) := by
    refine Finset.sum_le_sum fun T hT => ?_
    have hk : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT))
    exact Qk_le_combined hk (abs_nonneg _) (abs_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hI_le : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ 2 ≤ inflCoord f i := by
    rw [inflCoord_eq_sum_restrict i]
    have h1 : ∀ T : Finset (Fin m), |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ 2 =
        fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 := fun _ => sq_abs _
    simp_rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hB_eq : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      4 * |fourier f (T.map (Fin.succAboveEmb i))| ^ ((1 : ℝ) / 2) *
        |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ ((3 : ℝ) / 2) =
      4 * Bge1Coord f i := by
    unfold Bge1Coord
    rw [Finset.mul_sum]
    have hrew : ∀ T : Finset (Fin m),
        4 * |fourier f (T.map (Fin.succAboveEmb i))| ^ ((1 : ℝ) / 2) *
          |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ ((3 : ℝ) / 2) =
        4 * (|fourier f (T.map (Fin.succAboveEmb i))| ^ ((1 : ℝ) / 2) *
          |fourier f (insert i (T.map (Fin.succAboveEmb i)))| ^ ((3 : ℝ) / 2)) := fun _ => by ring
    simp_rw [hrew]
    refine Finset.sum_bij (fun T _ => T.map (Fin.succAboveEmb i)) ?_ ?_ ?_ ?_
    · intro T hT
      have hTne := Finset.ne_of_mem_erase hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, notMem_map_succAbove i T, ?_⟩
      intro hemp
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
      have : i.succAbove j ∈ T.map (Fin.succAboveEmb i) := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      simp [hemp] at this
    · intro T₁ _ T₂ _ heq
      exact (Finset.map_injective (Fin.succAboveEmb i)) heq
    · intro U hU
      have hcond := (Finset.mem_filter.mp hU).2
      let T : Finset (Fin m) := Finset.univ.filter (fun j => i.succAbove j ∈ U)
      refine ⟨T, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro hTe
        obtain ⟨x, hxU⟩ := Finset.nonempty_iff_ne_empty.mpr hcond.2
        revert hxU
        refine Fin.succAboveCases i (fun hiU => hcond.1 hiU) (fun k hkU => ?_) x
        have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkU⟩
        simp [hTe] at hkT
      · ext x
        refine Fin.succAboveCases i (by simp only [notMem_map_succAbove, hcond.1]) (fun k => by
          simp [T, Fin.succAboveEmb]) x
    · intro T _; rfl
  linarith

private lemma readOnceB2_restrict {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    {f : (Fin (m + 1) → Bool) → Bool} {S : Finset (Fin (m + 1))} (hf : ReadOnceB2 f S) :
    ∃ S' : Finset (Fin m),
      S' ⊆ Finset.univ.filter (fun j => i.succAbove j ∈ S) ∧
      ReadOnceB2 (restrict i b f) S' := by
  induction hf with
  | const c =>
    exact ⟨∅, Finset.empty_subset _, ReadOnceB2.const c⟩
  | var j =>
    refine Fin.succAboveCases i ?_ ?_ j
    · refine ⟨∅, Finset.empty_subset _, ?_⟩
      have heq : restrict i b (fun x : Fin (m + 1) → Bool => x i) = fun _ => b := by
        funext y; unfold restrict; exact Fin.insertNth_apply_same (α := fun _ => Bool) i b y
      rw [heq]; exact ReadOnceB2.const b
    · intro k
      refine ⟨{k}, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_singleton.mp hu]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩
      · have heq : restrict i b (fun x : Fin (m + 1) → Bool => x (i.succAbove k)) = fun y => y k := by
          funext y; unfold restrict; exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b y k
        rw [heq]; exact ReadOnceB2.var k
  | not _ ih =>
    obtain ⟨S', hsub, hr⟩ := ih
    exact ⟨S', hsub, ReadOnceB2.not hr⟩
  | @and g₁ g₂ A B hdisj _ _ ih1 ih2 =>
    obtain ⟨A', hA', hr1⟩ := ih1
    obtain ⟨B', hB', hr2⟩ := ih2
    have hdisj' : Disjoint A' B' := by
      refine Finset.disjoint_left.mpr fun j hjA hjB => ?_
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp (hA' hjA)).2 (Finset.mem_filter.mp (hB' hjB)).2
    refine ⟨A' ∪ B', ?_, ReadOnceB2.and hdisj' hr1 hr2⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left B (Finset.mem_filter.mp (hA' hjA)).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_right A (Finset.mem_filter.mp (hB' hjB)).2⟩
  | @or g₁ g₂ A B hdisj _ _ ih1 ih2 =>
    obtain ⟨A', hA', hr1⟩ := ih1
    obtain ⟨B', hB', hr2⟩ := ih2
    have hdisj' : Disjoint A' B' := by
      refine Finset.disjoint_left.mpr fun j hjA hjB => ?_
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp (hA' hjA)).2 (Finset.mem_filter.mp (hB' hjB)).2
    refine ⟨A' ∪ B', ?_, ReadOnceB2.or hdisj' hr1 hr2⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left B (Finset.mem_filter.mp (hA' hjA)).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_right A (Finset.mem_filter.mp (hB' hjB)).2⟩
  | @xor g₁ g₂ A B hdisj _ _ ih1 ih2 =>
    obtain ⟨A', hA', hr1⟩ := ih1
    obtain ⟨B', hB', hr2⟩ := ih2
    have hdisj' : Disjoint A' B' := by
      refine Finset.disjoint_left.mpr fun j hjA hjB => ?_
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp (hA' hjA)).2 (Finset.mem_filter.mp (hB' hjB)).2
    refine ⟨A' ∪ B', ?_, ReadOnceB2.xor hdisj' hr1 hr2⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left B (Finset.mem_filter.mp (hA' hjA)).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_right A (Finset.mem_filter.mp (hB' hjB)).2⟩

private lemma M14_le_readOnceB2 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)),
      ReadOnceB2 f S → M14 f ≤ 16 * totalInfluence f := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    have hM : M14 f = 0 := by
      unfold M14
      refine Finset.sum_eq_zero fun T hT => ?_
      exfalso
      obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
      exact Fin.elim0 i
    rw [hM]
    exact mul_nonneg (by norm_num) (totalInfluence_nonneg f)
  | succ m ih =>
    intro f S hf
    have hW := Wpot_le_readOnceB2 hf
    have hsum : ∑ i : Fin (m + 1),
        (M14 f - (M14 (restrict i false f) + M14 (restrict i true f)) / 2) ≤
        ∑ i : Fin (m + 1), 16 * inflCoord f i := by
      have h1 : ∑ i : Fin (m + 1),
          (M14 f - (M14 (restrict i false f) + M14 (restrict i true f)) / 2) ≤
          S14 f + 4 * totalInfluence f + 4 * Bge1 f := by
        calc ∑ i : Fin (m + 1),
              (M14 f - (M14 (restrict i false f) + M14 (restrict i true f)) / 2)
            ≤ ∑ i : Fin (m + 1),
                (|fourier f {i}| ^ ((3 : ℝ) / 2) + 4 * inflCoord f i + 4 * Bge1Coord f i) :=
              Finset.sum_le_sum fun i _ => M14_split_le i f
          _ = S14 f + 4 * totalInfluence f + 4 * Bge1 f := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, ← totalInfluence_eq_sum_inflCoord]
              rfl
      have hS14_nn : 0 ≤ S14 f := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      have hsqrt2_gt : (1 : ℝ) ≤ Real.sqrt 2 := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      have hsqrt2_lt : Real.sqrt 2 ≤ 3 / 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt (by norm_num)
          _ = 3 / 2 := by
            rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : S14 f + 4 * Bge1 f ≤ 4 * Wpot f := by
        unfold Wpot; nlinarith
      have h3 : 4 * totalInfluence f + 4 * Wpot f ≤ 16 * totalInfluence f := by
        have hI_nn := totalInfluence_nonneg f
        nlinarith
      rw [← Finset.mul_sum, ← totalInfluence_eq_sum_inflCoord]
      linarith
    have hex : ∃ i : Fin (m + 1),
        M14 f - (M14 (restrict i false f) + M14 (restrict i true f)) / 2 ≤ 16 * inflCoord f i := by
      by_contra hno
      push Not at hno
      have hstrict : ∑ i : Fin (m + 1), 16 * inflCoord f i <
          ∑ i : Fin (m + 1),
            (M14 f - (M14 (restrict i false f) + M14 (restrict i true f)) / 2) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hno i
      linarith
    obtain ⟨i, hi⟩ := hex
    obtain ⟨S0, _, hf0⟩ := readOnceB2_restrict i false hf
    obtain ⟨S1, _, hf1⟩ := readOnceB2_restrict i true hf
    have hih0 := ih (restrict i false f) S0 hf0
    have hih1 := ih (restrict i true f) S1 hf1
    have htot := totalInfluence_split i f
    linarith

private lemma empty_entropy_le_two_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) ≤ 2 * totalInfluence f := by
  set p := fourier f ∅ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hpar := parseval f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpar
  have hvar_eq : 1 - p = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 := by linarith
  have hvar_le : 1 - p ≤ totalInfluence f := by
    rw [hvar_eq]
    unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    nlinarith [sq_nonneg (fourier f S)]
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
      have hvar_nn : 0 ≤ 1 - p := by rw [hvar_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      nlinarith
  linarith

private lemma log_jensen_pt {I M k c : ℝ} (hI : 0 < I) (hM : 0 < M) (hk : 0 < k) (hc : c ≠ 0) :
    c ^ 2 * Real.log (1 / c ^ 2) - 4 * (k * c ^ 2) * Real.log (M / I) ≤
      (4 * I / M) * (k * |c| ^ ((2 : ℝ) - 1 / (2 * k))) - 4 * (k * c ^ 2) := by
  set t := |c|
  have ht_pos : 0 < t := abs_pos.mpr hc
  set x : ℝ := t ^ (-(1 / (2 * k)))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos ht_pos _
  have hu_pos : 0 < I * x / M := div_pos (mul_pos hI hx_pos) hM
  have hgibbs := Real.log_le_sub_one_of_pos hu_pos
  have hlog_u : Real.log (I * x / M) = Real.log x - Real.log (M / I) := by
    have hrew : I * x / M = x / (M / I) := by field_simp [ne_of_gt hI, ne_of_gt hM]
    rw [hrew, Real.log_div (ne_of_gt hx_pos) (ne_of_gt (div_pos hM hI))]
  have hfsq : c ^ 2 = t ^ 2 := by rw [sq_abs]
  have hlog_x : Real.log x = (1 / (4 * k)) * Real.log (1 / c ^ 2) := by
    have h1 : Real.log (1 / t ^ 2) = -2 * Real.log t := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [hfsq, h1]; dsimp only [x]; rw [Real.log_rpow ht_pos]; field_simp [ne_of_gt hk]; ring
  have hpow_mul : t ^ 2 * x = t ^ ((2 : ℝ) - 1 / (2 * k)) := by
    dsimp only [x]
    have h2 : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
    rw [h2, ← Real.rpow_add ht_pos, sub_eq_add_neg]
  have hfac_nn : 0 ≤ 4 * (k * c ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hk) (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left (by linarith [hgibbs, hlog_u] :
    Real.log x - Real.log (M / I) ≤ I * x / M - 1) hfac_nn
  have hlhs : 4 * (k * c ^ 2) * (Real.log x - Real.log (M / I)) =
      c ^ 2 * Real.log (1 / c ^ 2) - 4 * (k * c ^ 2) * Real.log (M / I) := by
    rw [hlog_x]; field_simp [ne_of_gt hk]
  have hrhs : 4 * (k * c ^ 2) * (I * x / M - 1) =
      (4 * I / M) * (k * t ^ ((2 : ℝ) - 1 / (2 * k))) - 4 * (k * c ^ 2) := by
    calc 4 * (k * c ^ 2) * (I * x / M - 1)
        = (4 * I / M) * (k * (t ^ 2 * x)) - 4 * (k * c ^ 2) := by rw [hfsq]; ring
      _ = (4 * I / M) * (k * t ^ ((2 : ℝ) - 1 / (2 * k))) - 4 * (k * c ^ 2) := by rw [hpow_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma spectralEntropy_le_of_M14_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hM : M14 f ≤ 16 * totalInfluence f) :
    spectralEntropy f ≤ 20 * totalInfluence f := by
  set I := totalInfluence f
  rcases eq_or_lt_of_le (totalInfluence_nonneg f) with hI0 | hI_pos
  · have hzero : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 = 0 := by
      intro S hS
      have hsum0 : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), (T.card : ℝ) * fourier f T ^ 2 = 0 := by
        have hIeq : I = ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), (T.card : ℝ) * fourier f T ^ 2 := by
          dsimp only [I]; unfold totalInfluence
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
          simp
        linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun T _ =>
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp hsum0 S hS
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
      rcases mul_eq_zero.mp hterm0 with h | h
      · linarith
      · exact h
    have hempty : fourier f ∅ ^ 2 = 1 := by
      have hp := parseval f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
      have hs0 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 = 0 :=
        Finset.sum_eq_zero hzero
      linarith
    have hH0 : spectralEntropy f = 0 := by
      unfold spectralEntropy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      have h1 : fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) = 0 := by
        rw [hempty]; simp [Real.logb_one]
      have h2 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 :=
        Finset.sum_eq_zero fun S hS => by rw [hzero S hS, zero_mul]
      linarith
    dsimp only [I]; rw [hH0, ← hI0]; norm_num
  · set M := M14 f
    set A := Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ fourier f S ≠ 0)
    have hA_I : ∑ S ∈ A, (S.card : ℝ) * fourier f S ^ 2 = I := by
      symm
      dsimp only [I]; unfold totalInfluence
      refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
      intro S _ hnot
      by_cases hS : S = ∅
      · subst hS; simp
      · have hf0 : fourier f S = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hne⟩)
        simp [hf0]
    have hA_M : ∑ S ∈ A, (S.card : ℝ) * |fourier f S| ^ (pExp S.card) = M := by
      symm
      dsimp only [M]; unfold M14
      refine (Finset.sum_subset ?_ ?_).symm
      · intro S hS; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
      · intro S hS hnot
        have hSne := Finset.ne_of_mem_erase hS
        have hf0 : fourier f S = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hne⟩)
        have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
        have hp_pos : 0 < pExp S.card := by
          unfold pExp
          have h1 : 1 / (2 * (S.card : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        rw [hf0, abs_zero, Real.zero_rpow (ne_of_gt hp_pos), mul_zero]
    have hM_pos : 0 < M := by
      have hA_ne : A.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hA_I
        linarith
      obtain ⟨S₀, hS₀⟩ := hA_ne
      have hSm := (Finset.mem_filter.mp hS₀).2
      have hcard_pos : (0 : ℝ) < (S₀.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSm.1)
      have hterm_pos : 0 < (S₀.card : ℝ) * |fourier f S₀| ^ pExp S₀.card :=
        mul_pos hcard_pos (Real.rpow_pos_of_pos (abs_pos.mpr hSm.2) _)
      rw [← hA_M]
      have hle := Finset.single_le_sum
        (f := fun S : Finset (Fin n) => (S.card : ℝ) * |fourier f S| ^ pExp S.card)
        (fun S _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) hS₀
      linarith
    have hlog_sum : ∑ S ∈ A, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) ≤
        4 * I * Real.log (M / I) := by
      have hpt : ∀ S ∈ A,
          fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) -
            4 * ((S.card : ℝ) * fourier f S ^ 2) * Real.log (M / I) ≤
          (4 * I / M) * ((S.card : ℝ) * |fourier f S| ^ pExp S.card) -
            4 * ((S.card : ℝ) * fourier f S ^ 2) := by
        intro S hS
        have hSm := (Finset.mem_filter.mp hS).2
        have hk_pos : (0 : ℝ) < (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSm.1)
        exact log_jensen_pt hI_pos hM_pos hk_pos hSm.2
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
      have h1 : ∑ S ∈ A, 4 * ((S.card : ℝ) * fourier f S ^ 2) * Real.log (M / I) =
          4 * I * Real.log (M / I) := by rw [← Finset.sum_mul, ← Finset.mul_sum, hA_I]
      have h2 : ∑ S ∈ A, (4 * I / M) * ((S.card : ℝ) * |fourier f S| ^ pExp S.card) = 4 * I := by
        rw [← Finset.mul_sum, hA_M]; field_simp [ne_of_gt hM_pos]
      have h3 : ∑ S ∈ A, 4 * ((S.card : ℝ) * fourier f S ^ 2) = 4 * I := by
        rw [← Finset.mul_sum, hA_I]
      rw [h1, h2, h3] at hsum
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) ≤
        4 * I * Real.logb 2 (M / I) := by
      have heqA : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
          (∑ S ∈ A, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)) / Real.log 2 := by
        have h1 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
            ∑ S ∈ A, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro S hS; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hS).2.1, Finset.mem_univ _⟩
          · intro S hS hnot
            have hSne := Finset.ne_of_mem_erase hS
            have hf0 : fourier f S = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hne⟩)
            simp [hf0]
        rw [h1, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => by rw [Real.logb, mul_div_assoc]
      rw [heqA, Real.logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog_sum (le_of_lt hlog2_pos)
    have hlog16 : Real.logb 2 (M / I) ≤ 4 := by
      have hdiv : M / I ≤ 16 := (div_le_iff₀ hI_pos).mpr hM
      calc Real.logb 2 (M / I) ≤ Real.logb 2 16 :=
            Real.logb_le_logb_of_le one_lt_two (div_pos hM_pos hI_pos) hdiv
        _ = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by norm_num
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    have hsplit : spectralEntropy f =
        fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) +
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) := by
      unfold spectralEntropy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have h0 := empty_entropy_le_two_totalInfluence f
    nlinarith

private lemma r18_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R18.H1 := by
  intro n f ⟨S, hP⟩
  have hf : ReadOnceB2 f S :=
    hP ReadOnceB2 ReadOnceB2.const ReadOnceB2.var (fun _ _ h => ReadOnceB2.not h)
      (fun _ _ _ _ hd h1 h2 => ReadOnceB2.and hd h1 h2)
      (fun _ _ _ _ hd h1 h2 => ReadOnceB2.or hd h1 h2)
      (fun _ _ _ _ hd h1 h2 => ReadOnceB2.xor hd h1 h2)
  exact spectralEntropy_le_of_M14_le f (M14_le_readOnceB2 n f S hf)

end OMA.FEIR18H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R18.H1 :=
  OMA.FEIR18H1.r18_h1_proof
