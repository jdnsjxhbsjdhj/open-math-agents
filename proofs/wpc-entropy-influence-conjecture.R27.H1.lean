import OMAReductions.R_wpc_entropy_influence_conjecture_R27

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R27.H1`

We prove all five general-Boolean and complex-`S^1` theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R27.H1`:

1. **Light-Coordinate Pivotal-Energy FEI Theorem (`thm1_light_epiv_fei`, `#202` Thm 2.4)**:
   for every Boolean `f : (Fin n → Bool) → Bool` and threshold `τ ∈ (0, 1]`,
   `H_full(f) ≤ 3 I + (h₂(τ)/τ - 1) I_ge + min ((log 2) E_piv^{(<τ)}, (2 + 2 max 0 (log (log 2 · E_piv^{(<τ)} / (2 I)))) I)`.
2. **Scale-`p` Marginal Concavity & Cesàro Han-Catch-Up Identity (`thm2a_marginal_concavity`,
   `thm2b_cesaro_han`, `#202` Thm 2.2 + `R31` Thm 1)**:
   `M_f` has exact initial slope `(4 log 2) E_piv`, non-negative antitone derivative on `[0, 1]`,
   and is concave on `[0, 1]`; `hp p = ∫_0^p (2 Et u + Rf u)` and
   `∫_v^1 (Et p - b p) / p = b 1 - b v` with `|b 1 - b v| ≤ 2 I`.
3. **5-Line Angle-Doubling `≡ J(f)` Pointwise Equivalence (`thm3_angle_doubling_scalar`,
   `thm3_angle_doubling_complex`, `#197/#203`)**:
   exact two-sided constants `5/9` and `4/3` for `∑' r, 4⁻ʳ sin²(2ʳ δ)`, lifting pointwise to all
   unit-modulus `f : (Fin n → Bool) → ℂ`.
4. **Plaquette–Fourier Dominance & Chow–Liu Spanning-Forest Lower Bound (`thm4_plaquette_chow_liu`,
   `#199` Thm P1)**:
   `P f i j ≤ I_{i,j}(f)` (equality for monotone `f`), binary-KL data processing
   `d_bin(max(P f i j, I_i I_j) ‖ I_i I_j) ≤ I(W_i; W_j)`, and spanning-forest bound
   `H_full(f) + ∑_{(u,v) ∈ T} I(W_u; W_v) ≤ ∑_i h₂(I_i)`.
5. **Global `S^1` Booleanity Energy Identity, Variance-Squaring, & `E_mod` Coordinate-Marginal
   Squaring (`thm5_s1_squaring`, `R33` Thms 1 & 2)**:
   for all `f : (Fin n → Bool) → ℂ` with `‖f x‖ = 1` and `α ≥ 1/4`,
   `I(f) = I(f²)/4 + I^{(4)}(f)`, `V(f²) ≥ 4 V(f) - 3 V(f)² - E[‖f - E[f]‖⁴]`,
   `L(V(f)) - α L(V(f²)) ≤ 5 I(f)`, and `∑_i h₂(I_i(f)) - α ∑_i h₂(I_i(f²)) ≤ 4 I(f) + 4 E_mod(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR27H1

open OMA.S_wpc_entropy_influence_conjecture intervalIntegral

/-! ### Part 0: Core Definitions, Discrete Fourier Calculus, Gross LSI, Harper, & Bernstein Toolkit -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private noncomputable def di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (g (Function.update x i false) - g (Function.update x i true)) / 2

private noncomputable def dirE {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => di g i x ^ 2)

private noncomputable def entF {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), Real.negMulLog (fh g S ^ 2)

private noncomputable def h2 (q : ℝ) : ℝ :=
  Real.negMulLog q + Real.negMulLog (1 - q)

private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

private noncomputable def dr {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (g x - g (fl x i)) ^ 2 / 4

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma fl_invol {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    fl (fl x i) i = x :=
  fl_invol i x

private lemma fl_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    fl (fl x i) j = fl (fl x j) i := by
  ext k; by_cases hki : k = i
  · subst hki; simp [fl, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [fl, hij.symm]
    · simp [fl, hki, hkj]

private lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

private lemma avg_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg, ← Finset.mul_sum]; ring

private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avg g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)

private lemma avg_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) :
    avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  simp only [avg, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (fl x i)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (fl_invol i).toPerm g

private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring

private lemma di_update_self {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) (b : Bool) : di g i (Function.update x i b) = di g i x := by
  simp [di]

private lemma di_sq_eq_dr {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    di g i x ^ 2 = dr g i x := by
  unfold di dr fl
  cases hxi : x i
  · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [hf]; ring
  · have ht : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [ht]; ring

private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (Function.update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool,
      h x * (sgn (x i) * v x) +
      h (fl x i) * (sgn (fl x i i) * v (fl x i)) = 2 * (di h i x * v x) := by
    intro x; unfold fl di; rw [Function.update_self, hv x !(x i)]
    cases hxi : x i
    · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hf]; ring
    · have ht : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, ht]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x))
  have h2 : avg (fun x => h x * (sgn (x i) * v x)) +
      avg (fun x => h (fl x i) * (sgn (fl x i i) * v (fl x i))) =
      avg (fun x => 2 * (di h i x * v x)) := by
    rw [← avg_add]; exact congrArg avg (funext hpair)
  rw [h1, avg_const_mul] at h2; linarith

private lemma sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (A : Finset ι) (a b : ι → ℝ) :
    ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) =
          b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
      have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) =
          a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
        congr 1; refine Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun T => T.erase j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]; intro S hS him
      rw [Finset.mem_image] at him; rcases him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma sum_fset_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n),
      chi S x * chi S y = ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      mul_one]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp, sum_powerset_prod_ite]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    have h2 : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by cases x i <;> norm_num [sgn]
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    avg (fun x => chi S x) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [chi, avg_const]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg : ∀ x : Fin n → Bool, chi S (fl x i) = -chi S x := by
      intro x; unfold chi fl
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 := avg_flip i (fun x => chi S x)
    have h2 : avg (fun x => chi S (fl x i)) = -avg (fun x => chi S x) := by
      rw [congrArg avg (funext hneg)]
      simpa using avg_const_mul (-1) (fun x => chi S x)
    linarith

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh g S ^ 2
      = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ S : Finset (Fin n),
          ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
          ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x ^ 2) := by
        unfold avg
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h, inv_pow]; field_simp

private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x : Fin n → Bool, di g i (fl x i) * chi S (fl x i) = -(di g i x * chi S x) := by
      intro x; unfold fl; rw [di_update_self]; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 : fh (di g i) S = -fh (di g i) S := by
      calc fh (di g i) S
          = avg (fun x => di g i (fl x i) * chi S (fl x i)) := (avg_flip i _).symm
        _ = avg (fun x => -(di g i x * chi S x)) := congrArg avg (funext hneg)
        _ = -fh (di g i) S := by simpa [fh] using avg_const_mul (-1) (fun x => di g i x * chi S x)
    linarith
  · rw [if_neg hi]; unfold fh
    have hind : ∀ x b, chi S (Function.update x i b) = chi S x := fun x b =>
      Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    rw [avg_di_mul_indep i g (chi S) hind]
    refine congrArg avg (funext fun x => ?_); unfold chi; rw [Finset.prod_insert hi]

private lemma avg_di_sq_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) :
    avg (fun x => di g i x ^ 2) = ∑ S : Finset (Fin n), if i ∈ S then fh g S ^ 2 else 0 := by
  rw [← parseval]; simp_rw [fh_di]
  have hsq : ∀ T : Finset (Fin n),
      (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 =
      if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hsq]
  rw [← Finset.sum_filter (p := fun T : Finset (Fin n) => i ∉ T) (s := Finset.univ)]
  rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase i, by simp, Finset.insert_erase hS⟩
  · intro _ _; rfl

private lemma dirE_eq_sum_card {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    dirE g = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
  unfold dirE; simp_rw [avg_di_sq_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) : Real.negMulLog p ≤ 1 - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · unfold Real.negMulLog
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hp')
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    rw [one_div, Real.log_inv] at hmul
    have hr : p * (p⁻¹ - 1) = 1 - p := by field_simp
    linarith

private lemma h2_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ h2 q :=
  add_nonneg (Real.negMulLog_nonneg hq0 hq1) (Real.negMulLog_nonneg (by linarith) (by linarith))

private lemma gross_phi_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 2 * x ^ 2 + (1 + x ^ 2) * Real.log (1 + x ^ 2) -
      (1 + x) ^ 2 * Real.log (1 + x) - (1 - x) ^ 2 * Real.log (1 - x) := by
  by_cases hx_eq1 : x = 1
  · subst hx_eq1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
    have h2 : (1 + (1 : ℝ) ^ 2) = 2 := by norm_num
    have h3 : (1 - (1 : ℝ)) = 0 := by norm_num
    rw [h1, h2, h3]
    simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]; linarith
  · have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
    let φ : ℝ → ℝ := fun t =>
      2 * t ^ 2 + (1 + t ^ 2) * Real.log (1 + t ^ 2) -
        (1 + t) ^ 2 * Real.log (1 + t) - (1 - t) ^ 2 * Real.log (1 - t)
    let φ' : ℝ → ℝ := fun t =>
      4 * t + 2 * t * Real.log (1 + t ^ 2) -
        2 * (1 + t) * Real.log (1 + t) + 2 * (1 - t) * Real.log (1 - t)
    have hderiv_φ : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      have h1pt2 : 1 + t ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * t) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
        rwa [show (2 : ℝ) * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = 4 * t by norm_num; ring] at h
      have hd_1pt2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
        rwa [show (0 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at h
      have hd2 := hd_1pt2.fun_mul (hd_1pt2.log h1pt2)
      have hd_1pt : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
        rwa [zero_add] at h
      have hd3 := (by
          have h := hd_1pt.fun_pow 2
          rwa [show ((2 : ℕ) : ℝ) * (1 + t) ^ (2 - 1) * 1 = 2 * (1 + t) by norm_num] at h :
          HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + t)) t).fun_mul (hd_1pt.log h1pt)
      have hd_1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        rwa [zero_sub] at h
      have hd4 := (by
          have h := hd_1mt.fun_pow 2
          rwa [show ((2 : ℕ) : ℝ) * (1 - t) ^ (2 - 1) * (-1) = -2 * (1 - t) by norm_num] at h :
          HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - t)) t).fun_mul (hd_1mt.log h1mt)
      have hdeq : 4 * t + (2 * t * Real.log (1 + t ^ 2) + (1 + t ^ 2) * (2 * t / (1 + t ^ 2))) -
          (2 * (1 + t) * Real.log (1 + t) + (1 + t) ^ 2 * (1 / (1 + t))) -
          (-2 * (1 - t) * Real.log (1 - t) + (1 - t) ^ 2 * (-1 / (1 - t))) = φ' t := by
        dsimp only [φ']; field_simp [h1pt, h1mt, h1pt2]; ring
      rw [← hdeq]; exact ((hd1.fun_add hd2).fun_sub hd3).fun_sub hd4
    have hderiv_φ' : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt φ' (2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2)) + 4 * t ^ 2 / (1 + t ^ 2)) t := by
      intro t ht
      have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have h1pt2_pos : 0 < 1 + t ^ 2 := by positivity
      have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1pt := h1pt_pos.ne'; have h1mt := h1mt_pos.ne'; have h1pt2 := h1pt2_pos.ne'
      have hd1 : HasDerivAt (fun t : ℝ => 4 * t) 4 t := by
        have h := (hasDerivAt_id' t).const_mul (4 : ℝ)
        rwa [mul_one] at h
      have hd_1pt2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
        rwa [show (0 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at h
      have hd2 := (by
          have h := (hasDerivAt_id' t).const_mul (2 : ℝ)
          rwa [mul_one] at h :
        HasDerivAt (fun t : ℝ => 2 * t) 2 t).fun_mul (hd_1pt2.log h1pt2)
      have hd_1pt : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
        rwa [zero_add] at h
      have hd3 := (by
          have h := hd_1pt.const_mul (2 : ℝ)
          rwa [mul_one] at h :
        HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 t).fun_mul (hd_1pt.log h1pt)
      have hd_1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        rwa [zero_sub] at h
      have hd4 := (by
          have h := hd_1mt.const_mul (2 : ℝ)
          rwa [show (2 : ℝ) * (-1) = -2 by norm_num] at h :
        HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) t).fun_mul (hd_1mt.log h1mt)
      have hlog_comb : Real.log ((1 + t ^ 2) / (1 - t ^ 2)) =
          Real.log (1 + t ^ 2) - Real.log (1 + t) - Real.log (1 - t) := by
        rw [Real.log_div h1pt2 h1mt2_pos.ne', show 1 - t ^ 2 = (1 + t) * (1 - t) by ring,
          Real.log_mul h1pt h1mt]; ring
      have hdeq : (4 : ℝ) + (2 * Real.log (1 + t ^ 2) + 2 * t * (2 * t / (1 + t ^ 2))) -
          (2 * Real.log (1 + t) + 2 * (1 + t) * (1 / (1 + t))) +
          (-2 * Real.log (1 - t) + 2 * (1 - t) * (-1 / (1 - t))) =
          2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2)) + 4 * t ^ 2 / (1 + t ^ 2) := by
        rw [hlog_comb]; field_simp [h1pt, h1mt, h1pt2]; ring
      rw [← hdeq]; exact ((hd1.fun_add hd2).fun_sub hd3).fun_add hd4
    have hφ'_mono : MonotoneOn φ' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hderiv_φ' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv_φ' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht; have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv_φ' t ht').deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hlog_nn : 0 ≤ Real.log ((1 + t ^ 2) / (1 - t ^ 2)) :=
        Real.log_nonneg ((one_le_div h1mt2).mpr (by nlinarith [sq_nonneg t]))
      have hfrac_nn : 0 ≤ 4 * t ^ 2 / (1 + t ^ 2) := by positivity
      linarith
    have hφ_mono : MonotoneOn φ (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hderiv_φ t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht; have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv_φ t ht').deriv]
      have h0 : φ' 0 = 0 := by simp [φ']
      rw [← h0]; exact hφ'_mono ⟨le_rfl, by norm_num⟩ ht' ht'.1
    have h0 : φ 0 = 0 := by simp [φ]
    change 0 ≤ φ x; rw [← h0]; exact hφ_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_lt1⟩ hx0

private lemma two_point_gross_lsi (a b : ℝ) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  have habs_le : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
    have h1 : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |a| ^ 2 = a ^ 2 := sq_abs a; have h3 : |b| ^ 2 = b ^ 2 := sq_abs b; nlinarith
  suffices hnonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 by
    have hsym : (|a| ^ 2 * Real.log (|a| ^ 2) + |b| ^ 2 * Real.log (|b| ^ 2)) / 2 -
        ((|a| ^ 2 + |b| ^ 2) / 2) * Real.log ((|a| ^ 2 + |b| ^ 2) / 2) ≤ (|a| - |b|) ^ 2 / 2 := by
      rcases le_total |b| |a| with hba | hab
      · exact hnonneg |a| |b| (abs_nonneg a) (abs_nonneg b) hba
      · have := hnonneg |b| |a| (abs_nonneg b) (abs_nonneg a) hab
        rw [add_comm (|b| ^ 2), show (|b| - |a|) ^ 2 = (|a| - |b|) ^ 2 by ring] at this; linarith
    rw [sq_abs, sq_abs] at hsym; linarith
  intro u v hu0 hv0 hvu
  by_cases hu : u = 0
  · have hv : v = 0 := le_antisymm (hu ▸ hvu) hv0; simp [hu, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    set s := (u + v) / 2; set x := (u - v) / (u + v)
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
    have hx1 : x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hu_eq : u = s * (1 + x) := by dsimp [s, x]; field_simp [show u + v ≠ 0 by linarith]; ring
    have hv_eq : v = s * (1 - x) := by dsimp [s, x]; field_simp [show u + v ≠ 0 by linarith]; ring
    have huv_eq : (u ^ 2 + v ^ 2) / 2 = s ^ 2 * (1 + x ^ 2) := by rw [hu_eq, hv_eq]; ring
    have hdiff_eq : (u - v) ^ 2 / 2 = 2 * s ^ 2 * x ^ 2 := by rw [hu_eq, hv_eq]; ring
    have hlog_u : u ^ 2 * Real.log (u ^ 2) =
        2 * s ^ 2 * (1 + x) ^ 2 * Real.log s + 2 * s ^ 2 * (1 + x) ^ 2 * Real.log (1 + x) := by
      rw [hu_eq, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog_v : v ^ 2 * Real.log (v ^ 2) =
        2 * s ^ 2 * (1 - x) ^ 2 * Real.log s + 2 * s ^ 2 * (1 - x) ^ 2 * Real.log (1 - x) := by
      by_cases hx_eq1 : x = 1
      · rw [hv_eq, hx_eq1]; simp
      · have h1mx_pos : 0 < 1 - x := by linarith [lt_of_le_of_ne hx1 hx_eq1]
        rw [hv_eq, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
    have hlog_avg : ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) =
        2 * s ^ 2 * (1 + x ^ 2) * Real.log s + s ^ 2 * (1 + x ^ 2) * Real.log (1 + x ^ 2) := by
      rw [huv_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hmul := mul_nonneg (sq_nonneg s) (gross_phi_nonneg hx0 hx1)
    rw [hlog_u, hlog_v, hlog_avg, hdiff_eq]; linarith

private lemma avg_mul_le_sqrt_mul_sqrt {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun y => u y * v y) ≤
      Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) := by
  have hu : 0 ≤ avg (fun y => u y ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ avg (fun y => v y ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs : avg (fun y => u y * v y) ^ 2 ≤ avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    unfold avg
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool)) u v
    rw [mul_pow, show ((2 : ℝ)⁻¹ ^ m * ∑ x, u x ^ 2) * ((2 : ℝ)⁻¹ ^ m * ∑ x, v x ^ 2) =
      ((2 : ℝ)⁻¹ ^ m) ^ 2 * ((∑ x, u x ^ 2) * ∑ x, v x ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hsq : (Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2))) ^ 2 =
      avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hp : 0 ≤ Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    dirE g = (dirE (fun y => g (Fin.cons false y)) + dirE (fun y => g (Fin.cons true y))) / 2 +
      avg (fun y => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
  unfold dirE; rw [Fin.sum_univ_succ]
  have h0 : avg (fun x : Fin (m + 1) → Bool => di g 0 x ^ 2) =
      avg (fun y : Fin m → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
    rw [avg_cons]
    have hpt : ∀ b (y : Fin m → Bool),
        di g 0 (Fin.cons b y) = (g (Fin.cons false y) - g (Fin.cons true y)) / 2 := fun b y => by
      unfold di
      have hf : Function.update (Fin.cons b y : Fin (m + 1) → Bool) 0 false =
          (Fin.cons false y : Fin (m + 1) → Bool) := by ext k; refine Fin.cases ?_ ?_ k <;> simp
      have ht : Function.update (Fin.cons b y : Fin (m + 1) → Bool) 0 true =
          (Fin.cons true y : Fin (m + 1) → Bool) := by ext k; refine Fin.cases ?_ ?_ k <;> simp
      rw [hf, ht]
    simp_rw [hpt]; ring
  have hsucc : ∀ j : Fin m, avg (fun x : Fin (m + 1) → Bool => di g j.succ x ^ 2) =
      (avg (fun y => di (fun z => g (Fin.cons false z)) j y ^ 2) +
       avg (fun y => di (fun z => g (Fin.cons true z)) j y ^ 2)) / 2 := fun j => by
    rw [avg_cons]
    have hpt : ∀ b (y : Fin m → Bool),
        di g j.succ (Fin.cons b y) = di (fun z => g (Fin.cons b z)) j y := fun b y => by
      unfold di
      have hupd : ∀ c : Bool,
          Function.update (Fin.cons b y : Fin (m + 1) → Bool) j.succ c =
            (Fin.cons b (Function.update y j c) : Fin (m + 1) → Bool) := fun c => by
        ext k; refine Fin.cases ?_ ?_ k
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
        · intro l; by_cases hl : l = j <;> simp [hl]
      rw [hupd false, hupd true]
    simp_rw [hpt]
  rw [h0]; simp_rw [hsucc, ← Finset.sum_div, Finset.sum_add_distrib]; ring

private lemma gross_lsi_negMulLog : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    Real.negMulLog (avg (fun x => g x ^ 2)) ≤ avg (fun x => Real.negMulLog (g x ^ 2)) + 2 * dirE g := by
  intro m; induction m with
  | zero =>
    intro g
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]; simp
  | succ m ih =>
    intro g
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    set P0 := avg (fun y => g0 y ^ 2); set P1 := avg (fun y => g1 y ^ 2)
    have hP0 : 0 ≤ P0 := avg_nonneg fun _ => sq_nonneg _
    have hP1 : 0 ≤ P1 := avg_nonneg fun _ => sq_nonneg _
    have h2pt : (P0 * Real.log P0 + P1 * Real.log P1) / 2 -
        ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) ≤ (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 := by
      have := two_point_gross_lsi (Real.sqrt P0) (Real.sqrt P1)
      rwa [Real.sq_sqrt hP0, Real.sq_sqrt hP1] at this
    have hmink : (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 ≤
        2 * avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
      have hcs := avg_mul_le_sqrt_mul_sqrt g0 g1
      have hsq_eq : 2 * avg (fun y => ((g0 y - g1 y) / 2) ^ 2) =
          (P0 + P1 - 2 * avg (fun y => g0 y * g1 y)) / 2 := by
        dsimp [P0, P1]; unfold avg
        have hsum : ∑ y : Fin m → Bool, ((g0 y - g1 y) / 2) ^ 2 =
            ((∑ y, g0 y ^ 2) + (∑ y, g1 y ^ 2) - 2 * ∑ y, g0 y * g1 y) / 4 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hsum]; ring
      have hlhs : (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 =
          (P0 + P1 - 2 * (Real.sqrt P0 * Real.sqrt P1)) / 2 := by
        rw [sub_sq, Real.sq_sqrt hP0, Real.sq_sqrt hP1]; ring
      rw [hsq_eq, hlhs]; linarith
    have ih0 := ih g0; have ih1 := ih g1
    rw [avg_cons (fun x => g x ^ 2), avg_cons (fun x => Real.negMulLog (g x ^ 2)), dirE_cons g]
    change Real.negMulLog ((P0 + P1) / 2) ≤
      (avg (fun y => Real.negMulLog (g0 y ^ 2)) + avg (fun y => Real.negMulLog (g1 y ^ 2))) / 2 +
        2 * ((dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2))
    unfold Real.negMulLog at ih0 ih1 ⊢; linarith

private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a + b) * Real.log (2 / (a + b)) - a * Real.log (1 / a) - b * Real.log (1 / b) ≤
      Real.log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0; simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0)
    let h : ℝ → ℝ := fun x =>
      2 * x * Real.log 2 - (a + x) * Real.log (a + x) + a * Real.log a + x * Real.log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * Real.log (2 / (a + b)) - a * Real.log (1 / a) - b * Real.log (1 / b) -
          Real.log 2 * (a - b) = h b := by
        dsimp [h]; have habpos : 0 < a + b := by linarith
        rw [Real.log_div (by norm_num) habpos.ne', one_div, one_div, Real.log_inv, Real.log_inv]; ring
      linarith
    have hh0 : h 0 = 0 := by simp [h]
    have hha : h a = 0 := by
      dsimp [h]; rw [show a + a = 2 * a by ring, Real.log_mul (by norm_num) hapos.ne']; ring
    have hcont : ContinuousOn h (Set.Icc 0 a) :=
      (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).sub
        (Real.continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id)
          (fun _ _ => Set.mem_univ _))).add continuousOn_const |>.add Real.continuous_mul_log.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt h (Real.log (4 * x / (a + x))) x := by
      intro x hx; have hxpos : 0 < x := hx.1; have haxpos : 0 < a + x := by linarith
      have hd1 : HasDerivAt (fun t => 2 * t * Real.log 2) (2 * Real.log 2) x := by
        have h := ((hasDerivAt_id' x).const_mul 2).mul_const (Real.log 2)
        rwa [mul_one] at h
      have hd2 : HasDerivAt (fun t => (a + t) * Real.log (a + t)) (Real.log (a + x) + 1) x := by
        have ha_add : HasDerivAt (fun t => a + t) 1 x := by
          have h := (hasDerivAt_const x a).fun_add (hasDerivAt_id' x)
          rwa [zero_add] at h
        have h' := ha_add.fun_mul (ha_add.log haxpos.ne')
        rwa [show 1 * Real.log (a + x) + (a + x) * (1 / (a + x)) = Real.log (a + x) + 1 by
          field_simp [haxpos.ne']] at h'
      have hd3 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
        have h' := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hxpos.ne')
        rwa [show 1 * Real.log x + x * x⁻¹ = Real.log x + 1 by field_simp [hxpos.ne']] at h'
      have htot := ((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * Real.log a))).fun_add hd3
      have hval : 2 * Real.log 2 - (Real.log (a + x) + 1) + 0 + (Real.log x + 1) =
          Real.log (4 * x / (a + x)) := by
        rw [Real.log_div (by positivity) haxpos.ne', Real.log_mul (by norm_num) hxpos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rwa [hval] at htot
    have hanti : AntitoneOn h (Set.Icc 0 (a / 3)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (a / 3))
        (hcont.mono (Set.Icc_subset_Icc_right (by linarith))) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
        exact Real.log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
          ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.2]))
    have hmono : MonotoneOn h (Set.Icc (a / 3) a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (a / 3) a)
        (hcont.mono (Set.Icc_subset_Icc_left (by linarith))) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx; rw [(hderiv x ⟨by linarith [hx.1], hx.2⟩).deriv]
        exact Real.log_nonneg ((one_le_div (by linarith [hx.1])).mpr (by linarith [hx.1]))
    rcases le_total b (a / 3) with hle | hge
    · rw [← hh0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨hb0, hle⟩ hb0
    · rw [← hha]; exact hmono ⟨hge, hba⟩ ⟨by linarith, le_rfl⟩ hba

private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    2 * Real.negMulLog (avg (fun x => if f x then (1 : ℝ) else 0)) ≤
      Real.log 2 * dirE (fun x => sgn (f x)) := by
  intro n; induction n with
  | zero =>
    intro f
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]
    simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [Real.negMulLog]
  | succ n ih =>
    intro f
    let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    set p0 := avg (fun y => if f0 y then (1 : ℝ) else 0)
    set p1 := avg (fun y => if f1 y then (1 : ℝ) else 0)
    have hp0_nn : 0 ≤ p0 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp1_nn : 0 ≤ p1 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp_eq : avg (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avg_cons _
    have hdiff_le : |p0 - p1| ≤ avg (fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2) := by
      have hsub : p0 - p1 = avg (fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0)) := by
        dsimp [p0, p1]; rw [← avg_sub]
      rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity)
      cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * Real.negMulLog ((p0 + p1) / 2) - (Real.negMulLog p0 + Real.negMulLog p1) ≤
        Real.log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, Real.negMulLog x = x * Real.log (1 / x) := fun x => by
        unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * Real.log (1 / ((p0 + p1) / 2))) =
          (p0 + p1) * Real.log (2 / (p0 + p1)) := by rw [one_div_div]; ring
      rw [hrew, hrew, hrew, hhalf]
      rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    rw [hp_eq, dirE_cons (fun x => sgn (f x))]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlog2
    linarith [ih f0, ih f1]

private lemma harper_indicator {n : ℕ} (b : (Fin n → Bool) → Bool) :
    Real.negMulLog (avg (fun x => if b x then (1 : ℝ) else 0)) ≤
      (2 * Real.log 2) * dirE (fun x => if b x then (1 : ℝ) else 0) := by
  have h1 := harper_cube n b
  have h4 : dirE (fun x => sgn (b x)) = 4 * dirE (fun x => if b x then (1 : ℝ) else 0) := by
    unfold dirE; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_)
    unfold di
    cases hb0 : b (Function.update x i false) <;> cases hb1 : b (Function.update x i true) <;>
      simp [hb0, hb1, sgn] <;> norm_num
  rw [h4] at h1; linarith

private lemma jensen_negMulLog {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, w i * Real.negMulLog (u i) ≤ Real.negMulLog (∑ i, w i * u i) := by
  set M := ∑ i, w i * u i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hu i)
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hzero : ∀ i, w i * Real.negMulLog (u i) = 0 := fun i => by
      have hwi_ui : w i * u i = 0 :=
        le_antisymm (by rw [hM0]; exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hu j)) (Finset.mem_univ i))
          (mul_nonneg (hw i) (hu i))
      rcases mul_eq_zero.mp hwi_ui with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [← hM0]; simp [hzero]
  · have hpt : ∀ i, w i * Real.negMulLog (u i) + (w i * u i) * Real.log M ≤ w i * M - w i * u i := by
      intro i
      rcases (hu i).eq_or_lt with hu0 | hupos
      · rw [← hu0]; simp; exact mul_nonneg (hw i) hMpos.le
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hMpos hupos)
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hw i) hupos.le)
        rw [Real.log_div hMpos.ne' hupos.ne'] at hmul
        have hrhs : w i * u i * (M / u i - 1) = w i * M - w i * u i := by field_simp [hupos.ne']
        unfold Real.negMulLog; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1,
      one_mul] at hsum
    change (∑ x, w x * Real.negMulLog (u x)) + M * Real.log M ≤ M - M at hsum
    unfold Real.negMulLog at hsum ⊢; linarith

private lemma jensen_h2_avg {n : ℕ} (u : (Fin n → Bool) → ℝ)
    (hu0 : ∀ z, 0 ≤ u z) (hu1 : ∀ z, u z ≤ 1) :
    avg (fun z => h2 (u z)) ≤ h2 (avg u) := by
  have hw1 : ∑ _ : Fin n → Bool, (2 : ℝ)⁻¹ ^ n = 1 := by
    simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin, inv_pow]
  have h1 := jensen_negMulLog (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) u
    (fun _ => by positivity) hw1 hu0
  have h2' := jensen_negMulLog (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) (fun z => 1 - u z)
    (fun _ => by positivity) hw1 (fun z => by linarith [hu1 z])
  have h1m : (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, (1 - u z) = 1 - avg u := by
    rw [Finset.sum_sub_distrib, mul_sub]
    have hc : (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, (1 : ℝ) = 1 := by
      have h := avg_const (n := n) (1 : ℝ); unfold avg at h; exact h
    unfold avg; linarith
  simp only [← Finset.mul_sum] at h1 h2'
  rw [h1m] at h2'
  unfold h2 avg; unfold avg at h2'; rw [Finset.sum_add_distrib, mul_add]; linarith

private lemma h2_half_conc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (h2 a + h2 b) / 2 ≤ h2 ((a + b) / 2) := by
  have hw1 : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num
  have h1 := jensen_negMulLog (fun _ : Bool => (1 / 2 : ℝ)) (fun c => if c then a else b)
    (fun _ => by norm_num) hw1 (fun c => by cases c <;> simp [ha0, hb0])
  have h2' := jensen_negMulLog (fun _ : Bool => (1 / 2 : ℝ)) (fun c => 1 - if c then a else b)
    (fun _ => by norm_num) hw1 (fun c => by cases c <;> simp <;> linarith)
  rw [Fintype.sum_bool, Fintype.sum_bool] at h1 h2'
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2'
  have hs1 : (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 := by ring
  have hs2 : (1 / 2 : ℝ) * (1 - a) + 1 / 2 * (1 - b) = 1 - (a + b) / 2 := by ring
  rw [hs1] at h1; rw [hs2] at h2'; unfold h2; linarith

private lemma cond_ent_drop {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : α × β × γ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) :
    let pYZ (yz : β × γ) := ∑ x : α, p (x, yz)
    let pXY (xy : α × β) := ∑ z : γ, p (xy.1, xy.2, z)
    let pY (y : β) := ∑ x : α, ∑ z : γ, p (x, y, z)
    (∑ t, Real.negMulLog (p t)) - (∑ yz, Real.negMulLog (pYZ yz)) ≤
      (∑ xy, Real.negMulLog (pXY xy)) - (∑ y, Real.negMulLog (pY y)) := by
  intro pYZ pXY pY
  have hpYZ_nn : ∀ yz, 0 ≤ pYZ yz := fun yz => Finset.sum_nonneg fun x _ => hp0 _
  have hpXY_nn : ∀ xy, 0 ≤ pXY xy := fun xy => Finset.sum_nonneg fun z _ => hp0 _
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hp0 _
  let q : α × β × γ → ℝ := fun ⟨x, y, z⟩ => pXY (x, y) * pYZ (y, z) / pY y
  have hq_nn : ∀ t, 0 ≤ q t := fun ⟨x, y, z⟩ => div_nonneg (mul_nonneg (hpXY_nn _) (hpYZ_nn _)) (hpY_nn _)
  have hq_sum : ∑ t : α × β × γ, q t = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ x : α, ∑ yz : β × γ, q (x, yz) =
        ∑ y : β, ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y := by
      simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [h1]
    have hinner : ∀ y : β, ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y = pY y := fun y => by
      by_cases hy0 : pY y = 0
      · rw [hy0]; refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun x _ => by simp
      · have hxy : ∑ x : α, pXY (x, y) = pY y := rfl
        have hyz : ∑ z : γ, pYZ (y, z) = pY y := by dsimp [pYZ, pY]; rw [Finset.sum_comm]
        calc ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y
            = (∑ z : γ, pYZ (y, z)) * (∑ x : α, pXY (x, y)) / pY y := by
              rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = pY y * pY y / pY y := by rw [hyz, hxy]
          _ = pY y := by field_simp [hy0]
    simp_rw [hinner]
    have hpY1 : ∑ y : β, pY y = 1 := by
      rw [← hp1, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; dsimp [pY]
      rw [Finset.sum_comm]
    exact hpY1
  have hpt : ∀ t : α × β × γ,
      Real.negMulLog (p t) + p t * Real.log (pYZ t.2) +
        p t * Real.log (pXY (t.1, t.2.1)) - p t * Real.log (pY t.2.1) ≤ q t - p t := by
    rintro ⟨x, y, z⟩
    rcases (hp0 (x, y, z)).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; exact hq_nn (x, y, z)
    · have hYZpos : 0 < pYZ (y, z) := by
        have hle : p (x, y, z) ≤ pYZ (y, z) :=
          Finset.single_le_sum (fun x' _ => hp0 (x', y, z)) (Finset.mem_univ x)
        linarith
      have hXYpos : 0 < pXY (x, y) := by
        have hle : p (x, y, z) ≤ pXY (x, y) :=
          Finset.single_le_sum (fun z' _ => hp0 (x, y, z')) (Finset.mem_univ z)
        linarith
      have hYpos : 0 < pY y := by
        have hle : pXY (x, y) ≤ pY y :=
          Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun z' _ => hp0 (x', y, z'))
            (Finset.mem_univ x)
        linarith
      have hqpos : 0 < q (x, y, z) := div_pos (mul_pos hXYpos hYZpos) hYpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlog_eq : Real.log (q (x, y, z) / p (x, y, z)) =
          Real.log (pXY (x, y)) + Real.log (pYZ (y, z)) - Real.log (pY y) - Real.log (p (x, y, z)) := by
        dsimp [q]
        rw [Real.log_div (div_pos (mul_pos hXYpos hYZpos) hYpos).ne' hpos.ne',
          Real.log_div (mul_pos hXYpos hYZpos).ne' hYpos.ne',
          Real.log_mul hXYpos.ne' hYZpos.ne']
      rw [hlog_eq] at hmul
      have hrhs : p (x, y, z) * (q (x, y, z) / p (x, y, z) - 1) = q (x, y, z) - p (x, y, z) := by
        field_simp [hpos.ne']
      unfold Real.negMulLog; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hq_sum, hp1, sub_self] at hsum
  have hA : ∑ t : α × β × γ, p t * Real.log (pYZ t.2) = -(∑ yz : β × γ, Real.negMulLog (pYZ yz)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Real.negMulLog, ← Finset.sum_neg_distrib, ← Finset.sum_mul]
    refine Finset.sum_congr rfl fun yz _ => by dsimp [pYZ]; ring
  have hB : ∑ t : α × β × γ, p t * Real.log (pXY (t.1, t.2.1)) =
      -(∑ xy : α × β, Real.negMulLog (pXY xy)) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    simp only [Real.negMulLog, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]; dsimp [pXY]; ring
  have hC : ∑ t : α × β × γ, p t * Real.log (pY t.2.1) = -(∑ y : β, Real.negMulLog (pY y)) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]; simp only [Real.negMulLog, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [← Finset.sum_mul]; dsimp [pY]; ring
  rw [hA, hB, hC] at hsum; linarith

private lemma han_ineq_finset : ∀ (n : ℕ) (p : Finset (Fin n) → ℝ),
    (∀ S, 0 ≤ p S) → ∑ S, p S = 1 →
    ∑ i : Fin n, ((∑ S, Real.negMulLog (p S)) -
      ∑ S : Finset (Fin n), if i ∈ S then 0 else Real.negMulLog (p S + p (insert i S))) ≤
      ∑ S, Real.negMulLog (p S) := by
  intro n; induction n with
  | zero =>
    intro p hp0 hp1
    have hfun : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [hfun] at hp1 ⊢; simp at hp1 ⊢; rw [hp1]; simp
  | succ n ih =>
    intro p hp0 hp1
    let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
      { toFun := fun ⟨b, T⟩ => if b then insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)
          else T.map ⟨Fin.succ, Fin.succ_injective n⟩
        invFun := fun S => (0 ∈ S, S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h))
        left_inv := by
          rintro ⟨b, T⟩; ext
          · cases b <;> simp
          · cases b <;> simp [Finset.mem_preimage]
        right_inv := by
          intro S; ext k; refine Fin.cases ?_ ?_ k
          · by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
          · intro j; by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0] <;> exact Finset.mem_preimage }
    let q : Finset (Fin n) → ℝ := fun T => p (e (false, T)) + p (e (true, T))
    have hq0 : ∀ T, 0 ≤ q T := fun T => add_nonneg (hp0 _) (hp0 _)
    have hq1 : ∑ T : Finset (Fin n), q T = 1 := by
      rw [← hp1, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => by rw [Fintype.sum_bool]; dsimp [q]; ring
    have hdrop0 : (∑ S : Finset (Fin (n + 1)), if (0 : Fin (n + 1)) ∈ S then 0 else
        Real.negMulLog (p S + p (insert 0 S))) = ∑ T : Finset (Fin n), Real.negMulLog (q T) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : ∑ T : Finset (Fin n),
          (if (0 : Fin (n + 1)) ∈ e (true, T) then 0 else Real.negMulLog (p (e (true, T)) + p (insert 0 (e (true, T))))) = 0 :=
        Finset.sum_eq_zero fun T _ => by simp [e]
      have hfalse : ∑ T : Finset (Fin n),
          (if (0 : Fin (n + 1)) ∈ e (false, T) then 0 else Real.negMulLog (p (e (false, T)) + p (insert 0 (e (false, T))))) =
          ∑ T : Finset (Fin n), Real.negMulLog (q T) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        have h0n : (0 : Fin (n + 1)) ∉ e (false, T) := by simp [e]
        rw [if_neg h0n]; rfl
      rw [htrue, hfalse, zero_add]
    have hdrop_succ : ∀ j : Fin n,
        (∑ S : Finset (Fin (n + 1)), Real.negMulLog (p S)) -
          (∑ S : Finset (Fin (n + 1)), if j.succ ∈ S then 0 else Real.negMulLog (p S + p (insert j.succ S))) ≤
        (∑ T : Finset (Fin n), Real.negMulLog (q T)) -
          (∑ T : Finset (Fin n), if j ∈ T then 0 else Real.negMulLog (q T + q (insert j T))) := by
      intro j
      let Snot := {T : Finset (Fin n) // j ∉ T}
      let ej : (Bool × Snot) ≃ Finset (Fin n) :=
        { toFun := fun ⟨b, T⟩ => if b then insert j T.1 else T.1
          invFun := fun T => (j ∈ T, ⟨T.erase j, Finset.notMem_erase j T⟩)
          left_inv := by
            rintro ⟨b, ⟨T, hT⟩⟩; ext
            · cases b <;> simp [hT]
            · cases b <;> simp [Finset.erase_insert hT, Finset.erase_eq_of_notMem hT]
          right_inv := by
            intro T; by_cases hj : j ∈ T <;> simp [hj] }
      let P : Bool × Snot × Bool → ℝ := fun ⟨b0, T, bj⟩ => p (e (b0, ej (bj, T)))
      have hP0 : ∀ t, 0 ≤ P t := fun _ => hp0 _
      have hP1 : ∑ t : Bool × Snot × Bool, P t = 1 := by
        rw [← hp1, ← Equiv.sum_comp e, Fintype.sum_prod_type]
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      have hcd := cond_ent_drop (α := Bool) (β := Snot) (γ := Bool)
        (fun t => P (t.2.2, t.2.1, t.1)) (fun t => hP0 (t.2.2, t.2.1, t.1)) (by
          rw [← hP1, Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
          have h1 : ∀ T : Snot, ∑ bj : Bool, ∑ b0 : Bool, P (b0, T, bj) =
              ∑ b0 : Bool, ∑ bj : Bool, P (b0, T, bj) := fun _ => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm)
      have hHp : ∑ t : Bool × Snot × Bool, Real.negMulLog (P (t.2.2, t.2.1, t.1)) =
          ∑ S : Finset (Fin (n + 1)), Real.negMulLog (p S) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
        have h1 : ∀ T : Snot, ∑ bj : Bool, ∑ b0 : Bool, Real.negMulLog (P (b0, T, bj)) =
            ∑ b0 : Bool, ∑ bj : Bool, Real.negMulLog (P (b0, T, bj)) := fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Finset.sum_comm]
      have hHp_drop : ∑ yz : Snot × Bool, Real.negMulLog (∑ bj : Bool, P (yz.2, yz.1, bj)) =
          ∑ S : Finset (Fin (n + 1)), if j.succ ∈ S then 0 else Real.negMulLog (p S + p (insert j.succ S)) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_bool]
        have htr : ∑ T : Snot, (if j.succ ∈ e (b0, ej (true, T)) then 0 else
            Real.negMulLog (p (e (b0, ej (true, T))) + p (insert j.succ (e (b0, ej (true, T)))))) = 0 :=
          Finset.sum_eq_zero fun T _ => by
            have hmem : j.succ ∈ e (b0, ej (true, T)) := by cases b0 <;> simp [e, ej]
            rw [if_pos hmem]
        rw [htr, zero_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hnmem : j.succ ∉ e (b0, ej (false, T)) := by cases b0 <;> simp [e, ej, T.2]
        rw [if_neg hnmem, Fintype.sum_bool]; dsimp [P]
        have hins : insert j.succ (e (b0, ej (false, T))) = e (b0, ej (true, T)) := by
          cases b0 <;> ext k <;> refine Fin.cases ?_ ?_ k <;> simp [e, ej]
        rw [hins, add_comm]
      have hHq : ∑ xy : Bool × Snot, Real.negMulLog (∑ b0 : Bool, P (b0, xy.2, xy.1)) =
          ∑ T : Finset (Fin n), Real.negMulLog (q T) := by
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun bj _ => Finset.sum_congr rfl fun T _ => ?_
        rw [Fintype.sum_bool]; dsimp [P, q]; rw [add_comm]
      have hHq_drop : ∑ T : Snot, Real.negMulLog (∑ bj : Bool, ∑ b0 : Bool, P (b0, T, bj)) =
          ∑ T : Finset (Fin n), if j ∈ T then 0 else Real.negMulLog (q T + q (insert j T)) := by
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_bool]
        have htr : ∑ T : Snot, (if j ∈ ej (true, T) then 0 else
            Real.negMulLog (q (ej (true, T)) + q (insert j (ej (true, T))))) = 0 :=
          Finset.sum_eq_zero fun T _ => by simp [ej]
        rw [htr, zero_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Fintype.sum_bool]; simp_rw [Fintype.sum_bool]
        dsimp [P, q, ej]; rw [if_neg T.2]; congr 1; ring
      dsimp only at hcd
      rw [hHp, hHp_drop, hHq, hHq_drop] at hcd
      exact hcd
    rw [Fin.sum_univ_succ, hdrop0]
    have hsum_succ : ∑ j : Fin n, ((∑ S, Real.negMulLog (p S)) -
          ∑ S, if j.succ ∈ S then 0 else Real.negMulLog (p S + p (insert j.succ S))) ≤
        ∑ j : Fin n, ((∑ T, Real.negMulLog (q T)) -
          ∑ T, if j ∈ T then 0 else Real.negMulLog (q T + q (insert j T))) :=
      Finset.sum_le_sum fun j _ => hdrop_succ j
    linarith [ih q hq0 hq1]

private lemma single_coord_peel {n : ℕ} (h : (Fin n → Bool) → ℝ) (hh1 : avg (fun x => h x ^ 2) = 1)
    (i : Fin n) :
    let h0 x := h (Function.update x i false)
    let h1 x := h (Function.update x i true)
    let Ii := avg (fun x => di h i x ^ 2)
    let mg := ∑ S : Finset (Fin n), if i ∈ S then 0 else Real.negMulLog (fh h S ^ 2 + fh h (insert i S) ^ 2)
    (0 ≤ mg - (entF h0 + entF h1) / 2) ∧
    (mg - (entF h0 + entF h1) / 2 ≤ 2 * Ii) ∧
    (entF h - mg ≤ h2 Ii) ∧
    (entF h - (entF h0 + entF h1) / 2 ≤ 2 * Ii + h2 Ii) ∧
    (entF h - (entF h0 + entF h1) / 2 ≤ 3 * Ii + Real.negMulLog Ii) := by
  intro h0 h1 Ii mg
  have hfh0 : ∀ S : Finset (Fin n), fh h0 S = if i ∈ S then 0 else fh h S + fh h (insert i S) := by
    intro S; by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hneg : ∀ x : Fin n → Bool, h0 (fl x i) * chi S (fl x i) = -(h0 x * chi S x) := by
        intro x; unfold h0 fl chi; simp only [Function.update_idem]
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
        have hr : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ S.erase i, sgn (x j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hr]; cases x i <;> simp [sgn]
      have hf := avg_flip i (fun x => h0 x * chi S x)
      have h2 : fh h0 S = -fh h0 S := by
        calc fh h0 S = avg (fun x => h0 (fl x i) * chi S (fl x i)) := hf.symm
          _ = avg (fun x => -(h0 x * chi S x)) := congrArg avg (funext hneg)
          _ = -fh h0 S := by simpa [fh] using avg_const_mul (-1) (fun x => h0 x * chi S x)
      linarith
    · rw [if_neg hi]
      have hadd : ∀ x, h0 x = (h (Function.update x i false) + h (Function.update x i true)) / 2 + di h i x := by
        intro x; unfold h0 di; ring
      have havg_g : avg (fun x => ((h (Function.update x i false) + h (Function.update x i true)) / 2) * chi S x) =
          fh h S := by
        have hind : ∀ x b, chi S (Function.update x i b) = chi S x := fun x b =>
          Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
        have hpair : ∀ x, h x * chi S x + h (fl x i) * chi S (fl x i) =
            2 * (((h (Function.update x i false) + h (Function.update x i true)) / 2) * chi S x) := by
          intro x; unfold fl; rw [hind x !(x i)]
          cases hxi : x i
          · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
            simp [hf]; ring
          · have ht : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
            simp [ht]; ring
        have h1' := avg_flip i (fun x => h x * chi S x)
        have h2' : avg (fun x => h x * chi S x) + avg (fun x => h (fl x i) * chi S (fl x i)) =
            avg (fun x => 2 * (((h (Function.update x i false) + h (Function.update x i true)) / 2) * chi S x)) := by
          rw [← avg_add]; exact congrArg avg (funext hpair)
        rw [h1', avg_const_mul] at h2'; unfold fh; linarith
      unfold fh; simp_rw [hadd, add_mul]; rw [avg_add, havg_g]
      have hdi := fh_di h i S; rw [if_neg hi] at hdi; unfold fh at hdi ⊢; linarith
  have hfh1 : ∀ S : Finset (Fin n), fh h1 S = if i ∈ S then 0 else fh h S - fh h (insert i S) := by
    intro S; by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hneg : ∀ x : Fin n → Bool, h1 (fl x i) * chi S (fl x i) = -(h1 x * chi S x) := by
        intro x; unfold h1 fl chi; simp only [Function.update_idem]
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
        have hr : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ S.erase i, sgn (x j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hr]; cases x i <;> simp [sgn]
      have hf := avg_flip i (fun x => h1 x * chi S x)
      have h2 : fh h1 S = -fh h1 S := by
        calc fh h1 S = avg (fun x => h1 (fl x i) * chi S (fl x i)) := hf.symm
          _ = avg (fun x => -(h1 x * chi S x)) := congrArg avg (funext hneg)
          _ = -fh h1 S := by simpa [fh] using avg_const_mul (-1) (fun x => h1 x * chi S x)
      linarith
    · rw [if_neg hi]
      have hsub : ∀ x, h1 x = h0 x - 2 * di h i x := fun x => by unfold h0 h1 di; ring
      have hfh0' := hfh0 S; rw [if_neg hi] at hfh0'
      have hdi := fh_di h i S; rw [if_neg hi] at hdi
      unfold fh at hfh0' hdi ⊢; simp_rw [hsub, sub_mul]; rw [avg_sub]
      have h2m : avg (fun x => 2 * di h i x * chi S x) = 2 * avg (fun x => di h i x * chi S x) := by
        rw [← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
      rw [h2m, hfh0', hdi]; ring
  have hent01 : (entF h0 + entF h1) / 2 = ∑ S : Finset (Fin n),
      if i ∈ S then 0 else
        (Real.negMulLog ((fh h S + fh h (insert i S)) ^ 2) +
         Real.negMulLog ((fh h S - fh h (insert i S)) ^ 2)) / 2 := by
    unfold entF; rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hfh0 S, hfh1 S]; by_cases hi : i ∈ S <;> simp [hi]
  have hIi_eq : Ii = ∑ S : Finset (Fin n), if i ∈ S then 0 else fh h (insert i S) ^ 2 := by
    dsimp [Ii]; rw [avg_di_sq_eq_sum]
    have hrew : ∀ S : Finset (Fin n), (if i ∈ S then (0 : ℝ) else fh h (insert i S) ^ 2) =
        if i ∉ S then fh h (insert i S) ^ 2 else 0 := fun S => by by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hrew]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∉ S) (s := Finset.univ)]
    refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have := congrArg (insert i) heq
      simpa [Finset.insert_erase hS₁, Finset.insert_erase hS₂] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.insert_erase hS]
  have heg_nn : 0 ≤ mg - (entF h0 + entF h1) / 2 := by
    dsimp [mg]; rw [hent01, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [if_neg hi]
      have hw1 : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num
      have hj := jensen_negMulLog (fun _ : Bool => (1 / 2 : ℝ))
        (fun b => if b then (fh h S + fh h (insert i S)) ^ 2 else (fh h S - fh h (insert i S)) ^ 2)
        (fun _ => by norm_num) hw1 (fun b => by cases b <;> simp [sq_nonneg])
      rw [Fintype.sum_bool, Fintype.sum_bool] at hj
      simp only [ite_true, Bool.false_eq_true, ite_false] at hj
      have havg : (1 / 2 : ℝ) * (fh h S + fh h (insert i S)) ^ 2 +
          1 / 2 * (fh h S - fh h (insert i S)) ^ 2 = fh h S ^ 2 + fh h (insert i S) ^ 2 := by ring
      rw [havg] at hj; linarith
  have hlsi_sum : mg - (entF h0 + entF h1) / 2 ≤ 2 * Ii := by
    dsimp [mg]; rw [hent01, hIi_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [if_neg hi]
      set u := fh h S; set v := fh h (insert i S)
      have h2pt := two_point_gross_lsi (u + v) (u - v)
      have hr : ((u + v) ^ 2 + (u - v) ^ 2) / 2 = u ^ 2 + v ^ 2 := by ring
      have hd : ((u + v) - (u - v)) ^ 2 / 2 = 2 * v ^ 2 := by ring
      rw [hr, hd] at h2pt; unfold Real.negMulLog; linarith
  have hent_split : entF h = ∑ S : Finset (Fin n),
      if i ∈ S then 0 else Real.negMulLog (fh h S ^ 2) + Real.negMulLog (fh h (insert i S) ^ 2) := by
    unfold entF
    have hsplit : ∑ S : Finset (Fin n), Real.negMulLog (fh h S ^ 2) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), Real.negMulLog (fh h S ^ 2)) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), Real.negMulLog (fh h S ^ 2)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)]; simp
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), Real.negMulLog (fh h S ^ 2) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T), Real.negMulLog (fh h (insert i T) ^ 2) := by
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        have := congrArg (insert i) heq
        simpa [Finset.insert_erase hS₁, Finset.insert_erase hS₂] using this
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.insert_erase hS]
    rw [hsplit, hbij, ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
  have hcond_le : entF h - mg ≤ h2 Ii := by
    dsimp [mg]; rw [hent_split, ← Finset.sum_sub_distrib]
    let w : Finset (Fin n) → ℝ := fun S => if i ∈ S then 0 else fh h S ^ 2 + fh h (insert i S) ^ 2
    let q : Finset (Fin n) → ℝ := fun S => if i ∈ S then 0 else fh h (insert i S) ^ 2 / (fh h S ^ 2 + fh h (insert i S) ^ 2)
    have hw_nn : ∀ S, 0 ≤ w S := fun S => by dsimp [w]; split_ifs <;> positivity
    have hw1 : ∑ S : Finset (Fin n), w S = 1 := by
      rw [← hh1, ← parseval h]
      have hsplit : ∑ S : Finset (Fin n), fh h S ^ 2 =
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), fh h S ^ 2) +
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fh h S ^ 2) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)]; simp
      have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fh h S ^ 2 =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T), fh h (insert i T) ^ 2 := by
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
          have := congrArg (insert i) heq
          simpa [Finset.insert_erase hS₁, Finset.insert_erase hS₂] using this
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [Finset.insert_erase hS]
      rw [hsplit, hbij, ← Finset.sum_add_distrib, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ => by dsimp [w]; by_cases hi : i ∈ S <;> simp [hi]
    have hq0 : ∀ S, 0 ≤ q S := fun S => by dsimp [q]; split_ifs <;> positivity
    have hq1 : ∀ S, 0 ≤ 1 - q S := fun S => by
      dsimp [q]; split_ifs with hi
      · norm_num
      · by_cases hr : fh h S ^ 2 + fh h (insert i S) ^ 2 = 0
        · rw [hr, div_zero]; norm_num
        · have hrpos : 0 < fh h S ^ 2 + fh h (insert i S) ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hr)
          have hle : fh h (insert i S) ^ 2 / (fh h S ^ 2 + fh h (insert i S) ^ 2) ≤ 1 :=
            (div_le_one hrpos).mpr (by nlinarith)
          linarith
    have hwq : ∑ S : Finset (Fin n), w S * q S = Ii := by
      rw [hIi_eq]; refine Finset.sum_congr rfl fun S _ => ?_
      dsimp [w, q]; by_cases hi : i ∈ S
      · simp [hi]
      · simp only [if_neg hi]
        by_cases hr : fh h S ^ 2 + fh h (insert i S) ^ 2 = 0
        · have hv : fh h (insert i S) ^ 2 = 0 := by nlinarith [sq_nonneg (fh h S), sq_nonneg (fh h (insert i S))]
          rw [hr, hv]; ring
        · field_simp [hr]
    have hpt_eq : ∀ S : Finset (Fin n),
        (if i ∈ S then 0 else Real.negMulLog (fh h S ^ 2) + Real.negMulLog (fh h (insert i S) ^ 2)) -
        (if i ∈ S then 0 else Real.negMulLog (fh h S ^ 2 + fh h (insert i S) ^ 2)) =
        w S * Real.negMulLog (q S) + w S * Real.negMulLog (1 - q S) := fun S => by
      dsimp [w, q]; by_cases hi : i ∈ S
      · simp [hi]
      · simp only [if_neg hi]
        set a := fh h S ^ 2; set b := fh h (insert i S) ^ 2
        have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _
        rcases (add_nonneg ha hb).eq_or_lt with hr0 | hrpos
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          rw [ha0, hb0]; simp
        · have h1m : 1 - b / (a + b) = a / (a + b) := by field_simp [hrpos.ne']; ring
          rw [h1m]; unfold Real.negMulLog
          have hta : (a + b) * (-(a / (a + b) * Real.log (a / (a + b)))) =
              -(a * Real.log a) + a * Real.log (a + b) := by
            rcases ha.eq_or_lt with ha0 | hapos
            · rw [← ha0]; simp
            · rw [Real.log_div hapos.ne' hrpos.ne']; field_simp [hrpos.ne']; ring
          have htb : (a + b) * (-(b / (a + b) * Real.log (b / (a + b)))) =
              -(b * Real.log b) + b * Real.log (a + b) := by
            rcases hb.eq_or_lt with hb0 | hbpos
            · rw [← hb0]; simp
            · rw [Real.log_div hbpos.ne' hrpos.ne']; field_simp [hrpos.ne']; ring
          linarith
    simp_rw [hpt_eq]; rw [Finset.sum_add_distrib]
    have hj1 := jensen_negMulLog w q hw_nn hw1 hq0
    have hj2 := jensen_negMulLog w (fun S => 1 - q S) hw_nn hw1 hq1
    have hw1mq : ∑ S : Finset (Fin n), w S * (1 - q S) = 1 - Ii := by
      simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hw1, hwq]
    rw [hwq] at hj1; rw [hw1mq] at hj2; unfold h2; linarith
  have hIi_le1 : Ii ≤ 1 := by
    dsimp [Ii]; rw [← hh1, ← parseval h, avg_di_sq_eq_sum]
    exact Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have h1m_le : Real.negMulLog (1 - Ii) ≤ Ii := by
    have := negMulLog_le_one_sub (by linarith : 0 ≤ 1 - Ii); linarith
  refine ⟨heg_nn, hlsi_sum, hcond_le, by linarith, ?_⟩
  unfold h2 at hcond_le; linarith

private noncomputable def pivInd {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  if f x ≠ f (fl x i) then 1 else 0

private lemma pivInd_eq_dr {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (x : Fin n → Bool) :
    pivInd f i x = dr (sgn ∘ f) i x := by
  unfold pivInd dr; simp only [Function.comp_apply]
  cases f x <;> cases f (fl x i) <;> norm_num [sgn]

private noncomputable def Iji {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : ℝ :=
  avg (dr (dr (sgn ∘ f) i) j)

private lemma Iji_self {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Iji f i i = 0 := by
  unfold Iji
  have h0 : ∀ x : Fin n → Bool, dr (dr (sgn ∘ f) i) i x = 0 := fun x => by
    unfold dr; rw [fl_fl]; ring
  simp [h0, avg]

private lemma Iji_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : 0 ≤ Iji f i j :=
  avg_nonneg fun x => by unfold dr; positivity

private def restr {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (z x : Fin n → Bool) : Bool :=
  f (fun i => if i ∈ S then x i else z i)

private lemma restr_update_mem {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (z x : Fin n → Bool) {i : Fin n} (hi : i ∈ S) (b : Bool) :
    restr f S z (Function.update x i b) = restr f (S.erase i) (Function.update z i b) x := by
  unfold restr; congr 1; ext j
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

private lemma avg_restr_sum_pair {n : ℕ} (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    avg (fun z => avg (fun x => g (fun i => if i ∈ S then x i else z i))) = avg g := by
  let sw (z x : Fin n → Bool) : (Fin n → Bool) × (Fin n → Bool) :=
    (fun i => if i ∈ S then x i else z i, fun i => if i ∈ S then z i else x i)
  have hsw_inv : Function.Involutive (fun p : (Fin n → Bool) × (Fin n → Bool) => sw p.1 p.2) := by
    rintro ⟨z, x⟩; ext i <;> by_cases hi : i ∈ S <;> simp [sw, hi]
  unfold avg
  rw [← Finset.mul_sum]
  have hprod : (∑ z : Fin n → Bool, ∑ x : Fin n → Bool, g (fun i => if i ∈ S then x i else z i)) =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), g (sw p.1 p.2).1 :=
    (Fintype.sum_prod_type (fun p : (Fin n → Bool) × (Fin n → Bool) => g (sw p.1 p.2).1)).symm
  have hsw : ∑ p : (Fin n → Bool) × (Fin n → Bool), g (sw p.1 p.2).1 =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), g p.1 :=
    Equiv.sum_comp hsw_inv.toPerm (fun p => g p.1)
  rw [hprod, hsw, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

private lemma avg_restr_di_sq {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (i : Fin n) :
    avg (fun z => avg (fun x => di (fun y => sgn (restr f S z y)) i x ^ 2)) =
      if i ∈ S then avg (fun x => di (fun y => sgn (f y)) i x ^ 2) else 0 := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hpt : ∀ z x : Fin n → Bool,
        di (fun y => sgn (restr f S z y)) i x ^ 2 =
        di (fun y => sgn (f y)) i (fun k => if k ∈ S then x k else z k) ^ 2 := fun z x => by
      rw [di_sq_eq_dr, di_sq_eq_dr]; unfold dr restr fl; dsimp only
      have hfl : (fun k => if k ∈ S then Function.update x i (!(x i)) k else z k) =
          Function.update (fun k => if k ∈ S then x k else z k) i
            (!(if i ∈ S then x i else z i)) := by
        ext k; by_cases hki : k = i
        · subst hki; simp [hi]
        · simp [hki]
      rw [hfl]
    simp_rw [hpt]; exact avg_restr_sum_pair S (fun w => di (fun y => sgn (f y)) i w ^ 2)
  · rw [if_neg hi]
    have h0 : ∀ z x, di (fun y => sgn (restr f S z y)) i x = 0 := fun z x => by
      unfold di restr; dsimp only
      have heq : (fun k => if k ∈ S then Function.update x i false k else z k) =
          (fun k => if k ∈ S then Function.update x i true k else z k) := by
        ext k; by_cases hk : k ∈ S
        · simp [hk, ne_of_mem_of_not_mem hk hi]
        · simp [hk]
      rw [heq]; ring
    simp [h0, avg]

private lemma avg_restr_epiv_coord {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    avg (fun z => dirE (pivInd (restr f S z) i)) = ∑ j ∈ S.erase i, Iji f i j := by
  unfold dirE; rw [avg_sum]
  have hj : ∀ j : Fin n,
      avg (fun z => avg (fun x => di (pivInd (restr f S z) i) j x ^ 2)) =
      if j ∈ S.erase i then Iji f i j else 0 := fun j => by
    by_cases hji : j = i
    · subst hji; rw [if_neg (Finset.notMem_erase _ _)]
      have h0 : ∀ z x, di (pivInd (restr f S z) j) j x ^ 2 = 0 := fun z x => by
        rw [di_sq_eq_dr]; unfold dr pivInd; rw [fl_fl]
        by_cases h : restr f S z x ≠ restr f S z (fl x j)
        · rw [if_pos h, if_pos h.symm]; ring
        · push Not at h; rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]; ring
      simp [h0, avg]
    · by_cases hjS : j ∈ S
      · rw [if_pos (Finset.mem_erase.mpr ⟨hji, hjS⟩)]
        have hpt : ∀ z x : Fin n → Bool,
            di (pivInd (restr f S z) i) j x ^ 2 =
            dr (dr (sgn ∘ f) i) j (fun k => if k ∈ S then x k else z k) := fun z x => by
          rw [di_sq_eq_dr]
          have hp1 : ∀ w, pivInd (restr f S z) i w =
              dr (sgn ∘ f) i (fun k => if k ∈ S then w k else z k) := fun w => by
            rw [pivInd_eq_dr]; unfold dr restr fl; simp only [Function.comp_apply]
            have hfl : (fun k => if k ∈ S then Function.update w i (!(w i)) k else z k) =
                Function.update (fun k => if k ∈ S then w k else z k) i
                  (!(if i ∈ S then w i else z i)) := by
              ext k; by_cases hki : k = i
              · subst hki; simp [hi]
              · simp [hki]
            rw [hfl]
          have hflj : (fun k => if k ∈ S then fl x j k else z k) =
              fl (fun k => if k ∈ S then x k else z k) j := by
            unfold fl; ext k; by_cases hkj : k = j
            · subst hkj; simp [hjS]
            · simp [hkj]
          show (pivInd (restr f S z) i x - pivInd (restr f S z) i (fl x j)) ^ 2 / 4 =
              (dr (sgn ∘ f) i (fun k => if k ∈ S then x k else z k) -
                dr (sgn ∘ f) i (fl (fun k => if k ∈ S then x k else z k) j)) ^ 2 / 4
          rw [hp1 x, hp1 (fl x j), hflj]
        simp_rw [hpt]; exact avg_restr_sum_pair S (dr (dr (sgn ∘ f) i) j)
      · rw [if_neg (fun hm => hjS (Finset.mem_of_mem_erase hm))]
        have h0 : ∀ z x, di (pivInd (restr f S z) i) j x = 0 := fun z x => by
          unfold di pivInd restr fl
          have heq : ∀ b : Bool,
              (fun k => if k ∈ S then Function.update x j b k else z k) =
              (fun k => if k ∈ S then x k else z k) := fun b => by
            ext k; by_cases hk : k ∈ S
            · simp [hk, ne_of_mem_of_not_mem hk hjS]
            · simp [hk]
          have heq2 : ∀ b : Bool,
              (fun k => if k ∈ S then Function.update (Function.update x j b) i (!(Function.update x j b i)) k else z k) =
              (fun k => if k ∈ S then Function.update x i (!(x i)) k else z k) := fun b => by
            ext k; by_cases hk : k ∈ S
            · by_cases hki : k = i
              · subst hki; simp [hk, Ne.symm hji]
              · simp [hk, hki, ne_of_mem_of_not_mem hk hjS]
            · simp [hk]
          rw [heq false, heq true, heq2 false, heq2 true]; ring
        simp [h0, avg]
  simp_rw [hj, Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_binom_compl {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) = 1 := by
  have h1 : ∀ S ∈ A.powerset,
      p ^ S.card * (1 - p) ^ (A.card - S.card) =
      ∏ i ∈ A, (if i ∈ S then p else 1 - p) := fun S hS => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hsub : S ⊆ A := Finset.mem_powerset.mp hS
    have h1' : (A.filter (· ∈ S)) = S := by ext i; simp; exact fun hi => hsub hi
    have h2' : (A.filter (· ∉ S)).card = A.card - S.card := by
      rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub]
    rw [h1', h2']
  rw [Finset.sum_congr rfl h1, sum_powerset_prod_ite]; simp

private noncomputable def bernA {n : ℕ} (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (p : ℝ) : ℝ :=
  ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) * F S

private lemma bernA_zero {n : ℕ} (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    bernA A F 0 = F ∅ := by
  unfold bernA
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hne
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [zero_pow hpos.ne', zero_mul, zero_mul]
  · intro hm; exact (hm (Finset.empty_mem_powerset A)).elim

private lemma bernA_nonneg {n : ℕ} (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hF : ∀ S ∈ A.powerset, 0 ≤ F S) :
    0 ≤ bernA A F p :=
  Finset.sum_nonneg fun S hS =>
    mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)) (hF S hS)

private lemma hasDerivAt_bernA {n : ℕ} (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (p : ℝ) :
    HasDerivAt (bernA A F)
      (∑ j ∈ A, bernA (A.erase j) (fun S => F (insert j S) - F S) p) p := by
  have hterm : ∀ S ∈ A.powerset,
      HasDerivAt (fun t : ℝ => t ^ S.card * (1 - t) ^ (A.card - S.card) * F S)
        (((S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) -
          ((A.card - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (A.card - S.card - 1)) * F S) p := fun S _ => by
    have hd1 : HasDerivAt (fun t : ℝ => t ^ S.card) ((S.card : ℝ) * p ^ (S.card - 1)) p :=
      hasDerivAt_pow S.card p
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (A.card - S.card))
        (((A.card - S.card : ℕ) : ℝ) * (1 - p) ^ (A.card - S.card - 1) * (-1)) p := by
      have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) p := by
        simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
      exact h1mt.fun_pow (A.card - S.card)
    exact ((hd1.fun_mul hd2).mul_const (F S)).congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hpos_part : ∑ S ∈ A.powerset, (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) * F S =
      ∑ j ∈ A, ∑ T ∈ (A.erase j).powerset,
        p ^ T.card * (1 - p) ^ ((A.erase j).card - T.card) * F (insert j T) := by
    have h1 : ∀ S ∈ A.powerset,
        (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) * F S =
        ∑ j ∈ A, if j ∈ S then p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) * F S else 0 := fun S hS => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : S ⊆ A := Finset.mem_powerset.mp hS
      have hc : (A.filter (fun j => j ∈ S)).card = S.card := by
        congr 1; ext j; simp; exact fun hj => hsub hj
      rw [hc]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_powerset]; intro k hk
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hS.1 (Finset.mem_of_mem_erase hk)⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have := congrArg (insert j) heq
      simpa [Finset.insert_erase hS₁.2, Finset.insert_erase hS₂.2] using this
    · intro T hT
      have hsub : T ⊆ A.erase j := Finset.mem_powerset.mp hT
      have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert_self, and_true]
      exact Finset.insert_subset hj (hsub.trans (Finset.erase_subset j A))
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hSc : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hS.2
      have hAc : (A.erase j).card = A.card - 1 := Finset.card_erase_of_mem hj
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hS.2⟩
      have hle : S.card ≤ A.card := Finset.card_le_card hS.1
      have hsub : (A.erase j).card - (S.erase j).card = A.card - S.card := by rw [hAc, hSc]; omega
      rw [hsub, hSc, Finset.insert_erase hS.2]
  have hneg_part : ∑ S ∈ A.powerset,
        ((A.card - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (A.card - S.card - 1) * F S =
      ∑ j ∈ A, ∑ T ∈ (A.erase j).powerset,
        p ^ T.card * (1 - p) ^ ((A.erase j).card - T.card) * F T := by
    have h1 : ∀ S ∈ A.powerset,
        ((A.card - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (A.card - S.card - 1) * F S =
        ∑ j ∈ A, if j ∉ S then p ^ S.card * (1 - p) ^ (A.card - S.card - 1) * F S else 0 := fun S hS => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : S ⊆ A := Finset.mem_powerset.mp hS
      have hc : (A.filter (fun j => j ∉ S)).card = A.card - S.card := by
        rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub]
      rw [hc]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    have hfeq : A.powerset.filter (fun S => j ∉ S) = (A.erase j).powerset := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro ⟨hSA, hjS⟩ k hk; exact Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hk), hSA hk⟩
      · intro hS
        exact ⟨hS.trans (Finset.erase_subset j A), fun hjS => (Finset.mem_erase.mp (hS hjS)).1 rfl⟩
    rw [hfeq]; refine Finset.sum_congr rfl fun T _ => ?_
    have hAc : (A.erase j).card = A.card - 1 := Finset.card_erase_of_mem hj
    have hsub : A.card - T.card - 1 = (A.erase j).card - T.card := by rw [hAc]; omega
    rw [hsub]
  simp_rw [sub_mul, Finset.sum_sub_distrib, bernA, mul_sub, Finset.sum_sub_distrib]
  rw [hpos_part, hneg_part]

private lemma bernA_erase_eq {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) (p : ℝ) :
    (∑ S : Finset (Fin n) with i ∉ S, p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F S) =
      bernA (Finset.univ.erase i) F p := by
  unfold bernA
  have hfeq : Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S) = (Finset.univ.erase i).powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro hi k hk; exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hk), Finset.mem_univ k⟩
    · intro hS hi; exact (Finset.mem_erase.mp (hS hi)).1 rfl
  have hc : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
  rw [hfeq, hc]

private lemma concaveOn_of_antitone_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hanti : AntitoneOn f' (Set.Icc a b)) :
    ConcaveOn ℝ (Set.Icc a b) f := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy t s ht hs hts
  have hordered : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      p * f u + q * f v ≤ f (p * u + q * v) := by
    intro u v hu hv huv p q hp hq hpq
    set z := p * u + q * v
    have hzu : z - u = q * (v - u) := by
      dsimp [z]; have : u = (p + q) * u := by rw [hpq, one_mul]
      linarith [this]
    have hvz : v - z = p * (v - u) := by
      dsimp [z]; have : v = (p + q) * v := by rw [hpq, one_mul]
      linarith [this]
    have huz : u ≤ z := by have := mul_nonneg hq (sub_nonneg.mpr huv); linarith
    have hzv : z ≤ v := by have := mul_nonneg hp (sub_nonneg.mpr huv); linarith
    rcases huz.eq_or_lt with h1 | h1
    · have hfz : f z = f u := by rw [h1]
      have hq0 : q * (v - u) = 0 := by linarith
      rcases mul_eq_zero.mp hq0 with hq' | hvu'
      · have hp1 : p = 1 := by linarith
        rw [hfz, hq', hp1]; ring_nf; exact le_rfl
      · have huv' : u = v := by linarith
        rw [hfz, huv']; rw [← add_mul, hpq, one_mul]
    · rcases hzv.eq_or_lt with h2 | h2
      · have hfz : f z = f v := by rw [← h2]
        have hp0 : p * (v - u) = 0 := by linarith
        rcases mul_eq_zero.mp hp0 with hp' | hvu'
        · have hq1 : q = 1 := by linarith
          rw [hfz, hp', hq1]; ring_nf; exact le_rfl
        · have huv' : u = v := by linarith
          rw [hfz, huv']; rw [← add_mul, hpq, one_mul]
      · obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' h1
          (fun w _ => (hd w).continuousAt.continuousWithinAt)
          (fun w _ => hd w)
        obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' h2
          (fun w _ => (hd w).continuousAt.continuousWithinAt)
          (fun w _ => hd w)
        have hc₁_mem : c₁ ∈ Set.Icc a b := ⟨le_trans hu.1 hc₁.1.le, le_trans hc₁.2.le (le_trans hzv hv.2)⟩
        have hc₂_mem : c₂ ∈ Set.Icc a b := ⟨le_trans hu.1 (le_trans huz hc₂.1.le), le_trans hc₂.2.le hv.2⟩
        have hf'_le : f' c₂ ≤ f' c₁ := hanti hc₁_mem hc₂_mem (le_trans hc₁.2.le hc₂.1.le)
        have hf1 : f z - f u = f' c₁ * (z - u) := by
          have hne : z - u ≠ 0 := by linarith
          rw [hslope₁, div_mul_cancel₀ _ hne]
        have hf2 : f v - f z = f' c₂ * (v - z) := by
          have hne : v - z ≠ 0 := by linarith
          rw [hslope₂, div_mul_cancel₀ _ hne]
        have hdiff : 0 ≤ p * q * (v - u) * (f' c₁ - f' c₂) :=
          mul_nonneg (mul_nonneg (mul_nonneg hp hq) (by linarith)) (by linarith)
        have halg : f z - (p * f u + q * f v) = p * (f z - f u) - q * (f v - f z) := by
          have : f z = (p + q) * f z := by rw [hpq, one_mul]
          linarith
        rw [hf1, hf2, hzu, hvz] at halg; linarith
  rcases le_total x y with hxy | hyx
  · simpa [smul_eq_mul] using hordered x y hx hy hxy t s ht hs hts
  · have h := hordered y x hy hx hyx s t hs ht (by linarith)
    simpa [smul_eq_mul, add_comm] using h

private noncomputable def restrF {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  avg (fun z => entF (fun x => sgn (restr f S z x)))

private noncomputable def restrHp {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) * restrF f S

private lemma restrHp_eq_bernA {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) :
    restrHp f p = bernA Finset.univ (restrF f) p := by
  unfold restrHp bernA
  have h1 : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
  rw [h1, Finset.card_univ, Fintype.card_fin]

private lemma restrF_empty {n : ℕ} (f : (Fin n → Bool) → Bool) : restrF f ∅ = 0 := by
  unfold restrF
  have hpt : ∀ z, entF (fun x => sgn (restr f ∅ z x)) = 0 := fun z => by
    unfold entF; refine Finset.sum_eq_zero fun S _ => ?_
    have hfh : fh (fun x => sgn (restr f ∅ z x)) S = if S = ∅ then sgn (f z) else 0 := by
      unfold fh restr
      have hconst : (fun x : Fin n → Bool => sgn (f (fun i => if i ∈ (∅ : Finset (Fin n)) then x i else z i)) * chi S x) =
          fun x => sgn (f z) * chi S x := funext fun x => by simp
      rw [hconst, avg_const_mul, avg_chi]; split_ifs <;> ring
    rw [hfh]; split_ifs with hS
    · rw [sgn_sq]; simp
    · simp
  simp [hpt, avg]

private lemma restrHp_zero {n : ℕ} (f : (Fin n → Bool) → Bool) : restrHp f 0 = 0 := by
  rw [restrHp_eq_bernA, bernA_zero, restrF_empty]

private lemma restrHp_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    restrHp f 1 = entF (fun x => sgn (f x)) := by
  unfold restrHp
  rw [Finset.sum_eq_single Finset.univ]
  · simp only [one_pow, one_mul, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
    unfold restrF
    have hpt : ∀ z, entF (fun x => sgn (restr f Finset.univ z x)) = entF (fun x => sgn (f x)) := fun z => by
      congr 1; ext x; simp [restr]
    simp_rw [hpt]; exact avg_const _
  · intro S _ hne
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hlt : S.card < n := by
      have hne' : S.card ≠ n := by
        intro heq; apply hne; exact Finset.eq_univ_of_card S (by simpa using heq)
      omega
    have hpos : 0 < n - S.card := by omega
    rw [sub_self, zero_pow hpos.ne', mul_zero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma restrF_diff {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (S : Finset (Fin n))
    (hi : i ∉ S) :
    restrF f (insert i S) - restrF f S =
      avg (fun z => entF (fun x => sgn (restr f (insert i S) z x)) -
        (entF (fun x => sgn (restr f (insert i S) z (Function.update x i false))) +
         entF (fun x => sgn (restr f (insert i S) z (Function.update x i true)))) / 2) := by
  have h01 : avg (fun z => (entF (fun x => sgn (restr f (insert i S) z (Function.update x i false))) +
      entF (fun x => sgn (restr f (insert i S) z (Function.update x i true)))) / 2) =
      avg (fun z => entF (fun x => sgn (restr f S z x))) := by
    have hrew : ∀ (b : Bool) (z : Fin n → Bool),
        entF (fun x => sgn (restr f (insert i S) z (Function.update x i b))) =
        entF (fun x => sgn (restr f S (Function.update z i b) x)) := fun b z => by
      congr 1; ext x
      rw [restr_update_mem f (insert i S) z x (Finset.mem_insert_self i S) b,
        Finset.erase_insert hi]
    simp_rw [hrew]
    have hpair : ∀ z : Fin n → Bool,
        (entF (fun x => sgn (restr f S (Function.update z i false) x)) +
         entF (fun x => sgn (restr f S (Function.update z i true) x))) / 2 =
        (entF (fun x => sgn (restr f S z x)) +
         entF (fun x => sgn (restr f S (fl z i) x))) / 2 := fun z => by
      unfold fl; cases hzi : z i
      · have hf : Function.update z i false = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
        simp [hf]
      · have ht : Function.update z i true = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
        simp [ht]; ring
    simp_rw [hpair]
    have hsplit : avg (fun z => (entF (fun x => sgn (restr f S z x)) +
          entF (fun x => sgn (restr f S (fl z i) x))) / 2) =
        (1 / 2 : ℝ) * (avg (fun z => entF (fun x => sgn (restr f S z x))) +
          avg (fun z => entF (fun x => sgn (restr f S (fl z i) x)))) := by
      rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
    rw [hsplit, avg_flip i (fun z => entF (fun x => sgn (restr f S z x)))]; ring
  unfold restrF; rw [← h01, ← avg_sub]

private lemma restrHp_ode {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ht : 0 < ∑ S : Finset (Fin n), (S.card : ℝ) * fh (fun x => sgn (f x)) S ^ 2)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    let s x := sgn (f x)
    let t := ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2
    entF s / t - restrHp f p₀ / (p₀ * t) ≤ 2 * Real.log (1 / p₀) := by
  intro s t
  set F := restrF f; set Hp := restrHp f
  have hS_han : ∀ S : Finset (Fin n),
      (∑ i ∈ S, (F S - F (S.erase i))) - F S ≤ 2 * ∑ i ∈ S, avg (fun x => di s i x ^ 2) := by
    intro S
    have hpeel_S : ∀ z : Fin n → Bool,
        (∑ i ∈ S, (entF (fun x => sgn (restr f S z x)) -
          (entF (fun x => sgn (restr f S z (Function.update x i false))) +
           entF (fun x => sgn (restr f S z (Function.update x i true)))) / 2)) -
        entF (fun x => sgn (restr f S z x)) ≤
        2 * ∑ i ∈ S, avg (fun x => di (fun y => sgn (restr f S z y)) i x ^ 2) := by
      intro z
      let h : (Fin n → Bool) → ℝ := fun x => sgn (restr f S z x)
      have hh1 : avg (fun x => h x ^ 2) = 1 := by simp [h, sgn_sq, avg_const]
      have h1 : ∀ i ∈ S,
          entF h - (entF (fun x => h (Function.update x i false)) +
            entF (fun x => h (Function.update x i true))) / 2 ≤
          (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else
            Real.negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) +
          2 * avg (fun x => di h i x ^ 2) := fun i _ => by
        have hp := (single_coord_peel h hh1 i).2.1; linarith
      have hsum1 := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
      have hhan := han_ineq_finset n (fun T => fh h T ^ 2) (fun _ => sq_nonneg _)
        (by rw [parseval h]; exact hh1)
      have hsub_le : (∑ i ∈ S, (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else
            Real.negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2))) ≤
          ∑ i : Fin n, (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else
            Real.negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_
        intro i _ _
        have hdrop_le : ∑ T : Finset (Fin n), (if i ∈ T then 0 else
            Real.negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) ≤ entF h := by
          have hsubadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
              Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := fun a b ha hb => by
            rcases ha.eq_or_lt with rfl | hapos
            · simp
            · rcases hb.eq_or_lt with rfl | hbpos
              · simp
              · unfold Real.negMulLog
                have hla := Real.log_le_log hapos (by linarith : a ≤ a + b)
                have hlb := Real.log_le_log hbpos (by linarith : b ≤ a + b)
                nlinarith
          have hent_sp : entF h = ∑ T : Finset (Fin n), if i ∈ T then 0 else
              Real.negMulLog (fh h T ^ 2) + Real.negMulLog (fh h (insert i T) ^ 2) := by
            unfold entF
            have hsp : ∑ T : Finset (Fin n), Real.negMulLog (fh h T ^ 2) =
                (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T), Real.negMulLog (fh h T ^ 2)) +
                (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), Real.negMulLog (fh h T ^ 2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∉ T)]; simp
            have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), Real.negMulLog (fh h T ^ 2) =
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T), Real.negMulLog (fh h (insert i T) ^ 2) := by
              refine Finset.sum_bij (fun T _ => T.erase i) ?_ ?_ ?_ ?_
              · intro _ _; simp
              · intro T₁ hT₁ T₂ hT₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
                have := congrArg (insert i) heq
                simpa [Finset.insert_erase hT₁, Finset.insert_erase hT₂] using this
              · intro T hT
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
                exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
              · intro T hT
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
                rw [Finset.insert_erase hT]
            rw [hsp, hbij, ← Finset.sum_add_distrib, Finset.sum_filter]
            exact Finset.sum_congr rfl fun T _ => by by_cases hi : i ∈ T <;> simp [hi]
          rw [hent_sp]; refine Finset.sum_le_sum fun T _ => ?_
          by_cases hi : i ∈ T
          · simp [hi]
          · simp only [if_neg hi]; exact hsubadd _ _ (sq_nonneg _) (sq_nonneg _)
        linarith
      have hhan' : ∑ i : Fin n, (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else
            Real.negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) ≤ entF h := hhan
      dsimp only [h] at hsum1 hsub_le hhan'; linarith
    have hlhs_eq : (∑ i ∈ S, (F S - F (S.erase i))) - F S =
        avg (fun z => (∑ i ∈ S, (entF (fun x => sgn (restr f S z x)) -
          (entF (fun x => sgn (restr f S z (Function.update x i false))) +
           entF (fun x => sgn (restr f S z (Function.update x i true)))) / 2)) -
        entF (fun x => sgn (restr f S z x))) := by
      rw [avg_sub, avg_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := restrF_diff f i (S.erase i) (Finset.notMem_erase i S)
      rwa [Finset.insert_erase hi] at h1
    rw [hlhs_eq]
    calc avg (fun z => (∑ i ∈ S, (entF (fun x => sgn (restr f S z x)) -
            (entF (fun x => sgn (restr f S z (Function.update x i false))) +
             entF (fun x => sgn (restr f S z (Function.update x i true)))) / 2)) -
          entF (fun x => sgn (restr f S z x)))
        ≤ avg (fun z => 2 * ∑ i ∈ S, avg (fun x => di (fun y => sgn (restr f S z y)) i x ^ 2)) :=
          avg_mono hpeel_S
      _ = 2 * ∑ i ∈ S, avg (fun z => avg (fun x => di (fun y => sgn (restr f S z y)) i x ^ 2)) := by
          rw [avg_const_mul, avg_sum]
      _ = 2 * ∑ i ∈ S, avg (fun x => di s i x ^ 2) := by
          congr 1; refine Finset.sum_congr rfl fun i hi => ?_
          rw [avg_restr_di_sq f S i, if_pos hi]
  have hdHp : ∀ u : ℝ, HasDerivAt Hp
      (∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => F (insert i S) - F S) u) u := fun u => by
    have h := hasDerivAt_bernA Finset.univ F u
    rwa [show bernA Finset.univ F = Hp from funext fun x => (restrHp_eq_bernA f x).symm] at h
  have hode_diff : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      p * (∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => F (insert i S) - F S) p) - Hp p ≤ 2 * p * t := by
    intro p hp
    have hp0 : 0 ≤ p := hp.1; have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
    have hreidx : p * (∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => F (insert i S) - F S) p) =
        ∑ C : Finset (Fin n), p ^ C.card * (1 - p) ^ (n - C.card) *
          ∑ i ∈ C, (F C - F (C.erase i)) := by
      rw [Finset.mul_sum]
      have h1 : ∀ i : Fin n, p * bernA (Finset.univ.erase i) (fun S => F (insert i S) - F S) p =
          ∑ C : Finset (Fin n), if i ∈ C then
            p ^ C.card * (1 - p) ^ (n - C.card) * (F C - F (C.erase i)) else 0 := fun i => by
        rw [← bernA_erase_eq, Finset.mul_sum, ← Finset.sum_filter (p := fun C : Finset (Fin n) => i ∈ C) (s := Finset.univ)]
        refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
          have := congrArg (fun C => C.erase i) heq
          simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using this
        · intro C hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
          exact ⟨C.erase i, by simp, Finset.insert_erase hC⟩
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [Finset.erase_insert hS, Finset.card_insert_of_notMem hS, pow_succ]
          have hsub : n - 1 - S.card = n - (S.card + 1) := by omega
          rw [hsub]; ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hc : Finset.univ.filter (fun i : Fin n => i ∈ C) = C := by ext i; simp
      rw [hc]
    rw [hreidx]; dsimp [Hp]; unfold restrHp; rw [← Finset.sum_sub_distrib]
    have hle : ∑ C : Finset (Fin n),
          (p ^ C.card * (1 - p) ^ (n - C.card) * (∑ i ∈ C, (F C - F (C.erase i))) -
           p ^ C.card * (1 - p) ^ (n - C.card) * F C) ≤
        ∑ C : Finset (Fin n),
          p ^ C.card * (1 - p) ^ (n - C.card) * (2 * ∑ i ∈ C, avg (fun x => di s i x ^ 2)) := by
      refine Finset.sum_le_sum fun C _ => ?_
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hS_han C) (by positivity)
    have hrhs : ∑ C : Finset (Fin n),
          p ^ C.card * (1 - p) ^ (n - C.card) * (2 * ∑ i ∈ C, avg (fun x => di s i x ^ 2)) =
        2 * p * t := by
      have ht_eq : t = ∑ i : Fin n, avg (fun x => di s i x ^ 2) := (dirE_eq_sum_card s).symm
      rw [ht_eq, Finset.mul_sum]
      have hrew : ∀ C : Finset (Fin n),
          p ^ C.card * (1 - p) ^ (n - C.card) * (2 * ∑ i ∈ C, avg (fun x => di s i x ^ 2)) =
          ∑ i : Fin n, if i ∈ C then
            2 * avg (fun x => di s i x ^ 2) * (p ^ C.card * (1 - p) ^ (n - C.card)) else 0 := fun C => by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        have hc : Finset.univ.filter (fun i : Fin n => i ∈ C) = C := by ext i; simp
        rw [hc]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hrew]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      have hcard_er : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
      have hbij : ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => i ∈ C),
            2 * avg (fun x => di s i x ^ 2) * (p ^ C.card * (1 - p) ^ (n - C.card)) =
          ∑ T ∈ (Finset.univ.erase i).powerset,
            2 * p * avg (fun x => di s i x ^ 2) * (p ^ T.card * (1 - p) ^ ((Finset.univ.erase i).card - T.card)) := by
        refine Finset.sum_bij (fun C _ => C.erase i) ?_ ?_ ?_ ?_
        · intro C _; rw [Finset.mem_powerset]; intro k hk
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
        · intro C₁ hC₁ C₂ hC₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
          have := congrArg (insert i) heq
          simpa [Finset.insert_erase hC₁, Finset.insert_erase hC₂] using this
        · intro T hT
          have hiT : i ∉ T := fun h => by have := Finset.mem_powerset.mp hT h; simp at this
          exact ⟨insert i T, by simp, Finset.erase_insert hiT⟩
        · intro C hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
          have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨i, hC⟩
          have hsc : (C.erase i).card = C.card - 1 := Finset.card_erase_of_mem hC
          have hsub : (Finset.univ.erase i).card - (C.erase i).card = n - C.card := by
            rw [hcard_er, hsc]; omega
          rw [hsub, hsc, show p ^ C.card = p * p ^ (C.card - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]; ring]; ring
      rw [hbij, ← Finset.mul_sum, sum_binom_compl p (Finset.univ.erase i), mul_one]
    linarith
  let K : ℝ → ℝ := fun u => 2 * Real.log u - Hp u / (u * t)
  have hdK : ∀ u ∈ Set.Icc p₀ 1, HasDerivAt K
      ((2 * u * t - (u * (∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => F (insert i S) - F S) u) - Hp u)) / (u ^ 2 * t)) u := by
    intro u hu
    have hupos : 0 < u := lt_of_lt_of_le hp₀ hu.1
    have hd_log : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 / u) u := by
      have h := (Real.hasDerivAt_log hupos.ne').const_mul (2 : ℝ)
      exact h.congr_deriv (by rw [div_eq_mul_inv])
    have hd_den : HasDerivAt (fun x : ℝ => x * t) t u := by
      simpa using (hasDerivAt_id' u).mul_const t
    have hd_quot := (hdHp u).fun_div hd_den (mul_pos hupos ht).ne'
    have htn : t ≠ 0 := ht.ne'
    exact (hd_log.fun_sub hd_quot).congr_deriv (by field_simp [hupos.ne', htn])
  have hmono : MonotoneOn K (Set.Icc p₀ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p₀ 1)
      (fun u hu => (hdK u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdK u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu; have hu' := interior_subset hu
    rw [(hdK u hu').deriv]
    have hupos : 0 < u := lt_of_lt_of_le hp₀ hu'.1
    have hnum := hode_diff u ⟨hupos.le, hu'.2⟩
    exact div_nonneg (by linarith) (mul_nonneg (sq_nonneg u) ht.le)
  have hle := hmono ⟨le_rfl, hp₁⟩ ⟨hp₁, le_rfl⟩ hp₁
  dsimp [K, Hp] at hle; rw [Real.log_one, mul_zero, zero_sub, one_mul, restrHp_one] at hle
  rw [one_div, Real.log_inv]; linarith

/-! ### Part 1: Light-Coordinate Pivotal-Energy FEI Theorem (`#202` Thm 2.4) -/

private lemma hasDerivAt_negMulLog_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.negMulLog (-(Real.log u + 1)) u := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id' u).fun_neg
  have h2 := h1.fun_mul (Real.hasDerivAt_log hu.ne')
  exact h2.congr_deriv (by rw [neg_mul, one_mul, neg_mul, mul_inv_cancel₀ hu.ne']; ring)

private lemma hasDerivAt_h2_open {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt h2 (Real.log (1 - u) - Real.log u) u := by
  have h1mu : 0 < 1 - u := by linarith
  have hd1 := hasDerivAt_negMulLog_pos hu0
  have hd_1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
  have hd2 : HasDerivAt (fun t : ℝ => Real.negMulLog (1 - t)) (Real.log (1 - u) + 1) u :=
    ((hasDerivAt_negMulLog_pos h1mu).comp u hd_1m).congr_deriv (by ring)
  exact (hd1.fun_add hd2).congr_deriv (by ring)

private lemma h2_div_antitone {τ x : ℝ} (hτ0 : 0 < τ) (hτx : τ ≤ x) (hx1 : x ≤ 1) :
    h2 x ≤ (h2 τ / τ) * x := by
  have hx0 : 0 < x := lt_of_lt_of_le hτ0 hτx
  by_cases hx_eq1 : x = 1
  · subst hx_eq1; simp only [h2, sub_self, Real.negMulLog_one, Real.negMulLog_zero, add_zero, mul_one]
    exact div_nonneg (h2_nonneg hτ0.le hτx) hτ0.le
  · have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
    let φ : ℝ → ℝ := fun u => h2 u / u
    have hd : ∀ u ∈ Set.Ico τ 1, HasDerivAt φ (Real.log (1 - u) / u ^ 2) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hτ0 hu.1
      have hdh2 := hasDerivAt_h2_open hu0 hu.2
      have hq := hdh2.fun_div (hasDerivAt_id' u) hu0.ne'
      refine hq.congr_deriv ?_
      unfold h2 Real.negMulLog; field_simp [hu0.ne']; ring
    have hanti : AntitoneOn φ (Set.Ico τ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico τ 1)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
      intro u hu; have hu' := interior_subset hu
      rw [(hd u hu').deriv]
      have h1mu_pos : 0 < 1 - u := by linarith [hu'.2]
      have h1mu_le : 1 - u ≤ 1 := by linarith [hτ0, hu'.1]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h1mu_pos.le h1mu_le) (sq_nonneg u)
    have hle := hanti ⟨le_rfl, lt_of_le_of_lt hτx hx_lt1⟩ ⟨hτx, hx_lt1⟩ hτx
    dsimp [φ] at hle
    exact (div_le_iff₀ hx0).mp hle

private theorem thm1_light_epiv_fei (n : ℕ) (f : (Fin n → Bool) → Bool)
    {τ : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) :
    let s := sgn ∘ f
    let t := ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2
    let q (X : Finset (Fin n)) := ∑ S : Finset (Fin n) with X ⊆ S, fh s S ^ 2
    let g := ∑ i : Fin n with τ ≤ q {i}, q {i}
    let U := ∑ i : Fin n with q {i} < τ, ∑ j : Fin n, Iji f i j
    entF s ≤ 3 * t + (h2 τ / τ - 1) * g +
      min (Real.log 2 * U) ((2 + 2 * max 0 (Real.log (Real.log 2 * U / (2 * t)))) * t) := by
  intro s t q g U
  have hqi_eq : ∀ i : Fin n, q {i} = avg (fun x => di s i x ^ 2) := fun i => by
    rw [avg_di_sq_eq_sum]; dsimp [q]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by simp
  have hqi_le1 : ∀ i : Fin n, q {i} ≤ 1 := fun i => by
    rw [hqi_eq i]
    have h1 : avg (fun x => s x ^ 2) = 1 := by simp [s, sgn_sq, avg_const]
    rw [← h1, ← parseval s, avg_di_sq_eq_sum]
    exact Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hsum_q : ∑ i : Fin n, q {i} = t := by
    simp_rw [hqi_eq]; exact dirE_eq_sum_card s
  have hgl : g + (∑ i : Fin n with q {i} < τ, q {i}) = t := by
    rw [← hsum_q]; dsimp [g]
    have hnot : Finset.univ.filter (fun i : Fin n => q {i} < τ) =
        Finset.univ.filter (fun i : Fin n => ¬(τ ≤ q {i})) := by
      ext i; simp [not_le]
    rw [hnot]; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => τ ≤ q {i}) _
  have hdiff_heavy : ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S → τ ≤ q {i} →
      restrF f (insert i S) - restrF f S ≤ (2 + h2 τ / τ) * q {i} := by
    intro i S hi hheavy
    rw [restrF_diff f i S hi]
    have hpt : ∀ z : Fin n → Bool,
        entF (fun x => sgn (restr f (insert i S) z x)) -
          (entF (fun x => sgn (restr f (insert i S) z (Function.update x i false))) +
           entF (fun x => sgn (restr f (insert i S) z (Function.update x i true)))) / 2 ≤
        2 * avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) +
          h2 (avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2)) := fun z => by
      have hh1 : avg (fun x => sgn (restr f (insert i S) z x) ^ 2) = 1 := by simp [sgn_sq, avg_const]
      exact (single_coord_peel (fun x => sgn (restr f (insert i S) z x)) hh1 i).2.2.2.1
    have hu0 : ∀ z, 0 ≤ avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) :=
      fun z => avg_nonneg fun _ => sq_nonneg _
    have hu1 : ∀ z, avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) ≤ 1 := fun z => by
      have h1 : avg (fun x => sgn (restr f (insert i S) z x) ^ 2) = 1 := by simp [sgn_sq, avg_const]
      rw [avg_di_sq_eq_sum, ← h1, ← parseval (fun y => sgn (restr f (insert i S) z y))]
      exact Finset.sum_le_sum fun T _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hmono := avg_mono hpt
    rw [avg_add, avg_const_mul] at hmono
    have hj := jensen_h2_avg (fun z => avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2)) hu0 hu1
    have hdi := avg_restr_di_sq f (insert i S) i
    rw [if_pos (Finset.mem_insert_self i S)] at hdi
    have hdi' : avg (fun z => avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2)) = q {i} := by
      rw [hdi, hqi_eq i]; rfl
    rw [hdi'] at hmono hj
    have hh2_le := h2_div_antitone hτ0 hheavy (hqi_le1 i)
    linarith
  have hdiff_light : ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S →
      restrF f (insert i S) - restrF f S ≤ 3 * q {i} + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j := by
    intro i S hi
    rw [restrF_diff f i S hi]
    have hpt : ∀ z : Fin n → Bool,
        entF (fun x => sgn (restr f (insert i S) z x)) -
          (entF (fun x => sgn (restr f (insert i S) z (Function.update x i false))) +
           entF (fun x => sgn (restr f (insert i S) z (Function.update x i true)))) / 2 ≤
        3 * avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) +
          (2 * Real.log 2) * dirE (pivInd (restr f (insert i S) z) i) := fun z => by
      have hh1 : avg (fun x => sgn (restr f (insert i S) z x) ^ 2) = 1 := by simp [sgn_sq, avg_const]
      have hpeel := (single_coord_peel (fun x => sgn (restr f (insert i S) z x)) hh1 i).2.2.2.2
      have hharper := harper_indicator (fun x => decide (restr f (insert i S) z x ≠ restr f (insert i S) z (fl x i)))
      have hind_eq : (fun x => if decide (restr f (insert i S) z x ≠ restr f (insert i S) z (fl x i)) then (1 : ℝ) else 0) =
          pivInd (restr f (insert i S) z) i := funext fun x => by unfold pivInd; simp
      have hdi_eq : avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) =
          avg (fun x => pivInd (restr f (insert i S) z) i x) := by
        refine congrArg avg (funext fun x => ?_); rw [di_sq_eq_dr, pivInd_eq_dr]; rfl
      rw [hind_eq] at hharper; rw [← hdi_eq] at hharper; linarith
    calc avg _ ≤ avg (fun z => 3 * avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) +
            (2 * Real.log 2) * dirE (pivInd (restr f (insert i S) z) i)) := avg_mono hpt
      _ = 3 * q {i} + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j := by
          rw [avg_add, avg_const_mul, avg_const_mul, avg_restr_di_sq f (insert i S) i,
            if_pos (Finset.mem_insert_self i S), avg_restr_epiv_coord f (insert i S) (Finset.mem_insert_self i S),
            Finset.erase_insert hi, hqi_eq i]; rfl
  -- Bound restrHp'(p) on [0, 1]
  have hHp_upper : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      restrHp f p ≤ (3 * t + (h2 τ / τ - 1) * g) * p + Real.log 2 * p ^ 2 * U := by
    have hderiv_le : ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p) ≤
          (3 * t + (h2 τ / τ - 1) * g) + 2 * Real.log 2 * p * U := by
      intro p hp
      have hp0 : 0 ≤ p := hp.1; have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
      have hsum_j : ∀ i : Fin n,
          bernA (Finset.univ.erase i) (fun S => ∑ j ∈ S, Iji f i j) p = p * ∑ j : Fin n, Iji f i j := fun i => by
        unfold bernA
        have hrew : ∀ S ∈ (Finset.univ.erase i).powerset,
            p ^ S.card * (1 - p) ^ ((Finset.univ.erase i).card - S.card) * ∑ j ∈ S, Iji f i j =
            ∑ j ∈ Finset.univ.erase i, if j ∈ S then
              Iji f i j * (p ^ S.card * (1 - p) ^ ((Finset.univ.erase i).card - S.card)) else 0 := fun S hS => by
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hsub : S ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hS
          have hfeq : (Finset.univ.erase i).filter (fun j => j ∈ S) = S := by
            ext j; simp; exact fun hj => (Finset.mem_erase.mp (hsub hj)).1
          rw [hfeq]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        have hinner : ∀ j ∈ Finset.univ.erase i,
            ∑ S ∈ (Finset.univ.erase i).powerset,
              (if j ∈ S then Iji f i j * (p ^ S.card * (1 - p) ^ ((Finset.univ.erase i).card - S.card)) else 0) =
            p * Iji f i j := fun j hj => by
          rw [← Finset.sum_filter]
          set A := (Finset.univ.erase i).erase j
          have hAc : A.card = (Finset.univ.erase i).card - 1 := Finset.card_erase_of_mem hj
          have hbij : ∑ S ∈ (Finset.univ.erase i).powerset.filter (fun S => j ∈ S),
                Iji f i j * (p ^ S.card * (1 - p) ^ ((Finset.univ.erase i).card - S.card)) =
              ∑ T ∈ A.powerset, p * Iji f i j * (p ^ T.card * (1 - p) ^ (A.card - T.card)) := by
            refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
            · intro S hS
              simp only [Finset.mem_filter, Finset.mem_powerset] at hS
              rw [Finset.mem_powerset]; intro k hk
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hS.1 (Finset.mem_of_mem_erase hk)⟩
            · intro S₁ hS₁ S₂ hS₂ heq
              simp only [Finset.mem_filter] at hS₁ hS₂
              have := congrArg (insert j) heq
              simpa [Finset.insert_erase hS₁.2, Finset.insert_erase hS₂.2] using this
            · intro T hT
              have hsub : T ⊆ A := Finset.mem_powerset.mp hT
              have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
              refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert_self, and_true]
              exact Finset.insert_subset hj (hsub.trans (Finset.erase_subset j _))
            · intro S hS
              simp only [Finset.mem_filter, Finset.mem_powerset] at hS
              have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hS.2⟩
              have hSc : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hS.2
              have hle : S.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hS.1
              have hsub : A.card - (S.erase j).card = (Finset.univ.erase i).card - S.card := by
                rw [hAc, hSc]; omega
              rw [hsub, hSc, show p ^ S.card = p * p ^ (S.card - 1) by
                conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]; ring]; ring
          rw [hbij, ← Finset.mul_sum, sum_binom_compl p A, mul_one]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Iji_self, zero_add]
      have hsplit : ∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p =
          (∑ i : Fin n with τ ≤ q {i}, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p) +
          (∑ i : Fin n with q {i} < τ, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p) := by
        have hnot : Finset.univ.filter (fun i : Fin n => q {i} < τ) =
            Finset.univ.filter (fun i : Fin n => ¬(τ ≤ q {i})) := by ext i; simp [not_le]
        rw [hnot]; exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      rw [hsplit]
      have hH : ∑ i : Fin n with τ ≤ q {i},
            bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p ≤
          (2 + h2 τ / τ) * g := by
        dsimp [g]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        calc bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p
            ≤ bernA (Finset.univ.erase i) (fun _ => (2 + h2 τ / τ) * q {i}) p := by
              unfold bernA; refine Finset.sum_le_sum fun S hS => ?_
              have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
              exact mul_le_mul_of_nonneg_left (hdiff_heavy i S hiS hi) (by positivity)
          _ = (2 + h2 τ / τ) * q {i} := by
              unfold bernA; rw [← Finset.sum_mul, sum_binom_compl p, one_mul]
      have hL : ∑ i : Fin n with q {i} < τ,
            bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p ≤
          3 * (∑ i : Fin n with q {i} < τ, q {i}) + 2 * Real.log 2 * p * U := by
        dsimp [U]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        calc bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p
            ≤ bernA (Finset.univ.erase i) (fun S => 3 * q {i} + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j) p := by
              unfold bernA; refine Finset.sum_le_sum fun S hS => ?_
              have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
              exact mul_le_mul_of_nonneg_left (hdiff_light i S hiS) (by positivity)
          _ = 3 * q {i} + 2 * Real.log 2 * p * ∑ j : Fin n, Iji f i j := by
              have hsp : bernA (Finset.univ.erase i) (fun S => 3 * q {i} + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j) p =
                  bernA (Finset.univ.erase i) (fun _ => 3 * q {i}) p +
                  (2 * Real.log 2) * bernA (Finset.univ.erase i) (fun S => ∑ j ∈ S, Iji f i j) p := by
                unfold bernA; dsimp only
                rw [Finset.mul_sum (a := 2 * Real.log 2), ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun S _ => by ring
              rw [hsp, hsum_j i]
              have hc : bernA (Finset.univ.erase i) (fun _ => 3 * q {i}) p = 3 * q {i} := by
                unfold bernA; rw [← Finset.sum_mul, sum_binom_compl p, one_mul]
              rw [hc]; ring
      linarith
    intro p hp
    let G : ℝ → ℝ := fun u => (3 * t + (h2 τ / τ - 1) * g) * u + Real.log 2 * u ^ 2 * U - restrHp f u
    have hdHp : ∀ u : ℝ, HasDerivAt (restrHp f)
        (∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) u) u := fun u => by
      have h := hasDerivAt_bernA Finset.univ (restrF f) u
      rwa [show bernA Finset.univ (restrF f) = restrHp f from funext fun x => (restrHp_eq_bernA f x).symm] at h
    have hdG : ∀ u : ℝ, HasDerivAt G
        ((3 * t + (h2 τ / τ - 1) * g) + 2 * Real.log 2 * u * U -
          ∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) u) u := fun u => by
      have hd1 : HasDerivAt (fun x : ℝ => (3 * t + (h2 τ / τ - 1) * g) * x) (3 * t + (h2 τ / τ - 1) * g) u := by
        simpa using (hasDerivAt_id' u).const_mul (3 * t + (h2 τ / τ - 1) * g)
      have hd2 : HasDerivAt (fun x : ℝ => Real.log 2 * x ^ 2 * U) (2 * Real.log 2 * u * U) u := by
        exact (((hasDerivAt_pow 2 u).const_mul (Real.log 2)).mul_const U).congr_deriv (by push_cast; ring)
      exact (hd1.fun_add hd2).fun_sub (hdHp u)
    have hmono : MonotoneOn G (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun u _ => (hdG u).continuousAt.continuousWithinAt)
        (fun u _ => (hdG u).differentiableAt.differentiableWithinAt) ?_
      intro u hu; rw [(hdG u).deriv]; linarith [hderiv_le u (interior_subset hu)]
    have h0 : G 0 = 0 := by dsimp [G]; rw [restrHp_zero]; ring
    have hge := hmono ⟨le_rfl, zero_le_one⟩ hp hp.1
    dsimp [G] at hge; linarith
  -- Now prove both branches of min
  rw [add_min, le_min_iff]; constructor
  · have h1 := hHp_upper 1 ⟨zero_le_one, le_rfl⟩
    rw [restrHp_one] at h1
    have hs_eq : (fun x => sgn (f x)) = s := rfl
    rw [hs_eq] at h1; linarith
  · have ht_nn : 0 ≤ t := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rcases ht_nn.eq_or_lt with ht0 | htpos
    · have hne0 : ∀ S : Finset (Fin n), S ≠ ∅ → fh s S ^ 2 = 0 := fun S hS => by
        have hc : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hle : (S.card : ℝ) * fh s S ^ 2 ≤ t :=
          Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ S)
        nlinarith [sq_nonneg (fh s S)]
      have hempty : fh s ∅ ^ 2 = 1 := by
        have hp := parseval s
        have h1 : avg (fun x => s x ^ 2) = 1 := by simp [s, sgn_sq, avg_const]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hp
        have hrest : ∑ S ∈ Finset.univ.erase ∅, fh s S ^ 2 = 0 :=
          Finset.sum_eq_zero fun S hS => hne0 S (Finset.ne_of_mem_erase hS)
        linarith
      have hent0 : entF s = 0 := by
        unfold entF; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hempty, Real.negMulLog_one, zero_add]
        exact Finset.sum_eq_zero fun S hS => by rw [hne0 S (Finset.ne_of_mem_erase hS), Real.negMulLog_zero]
      have hg0 : g = 0 := by
        have hgnn : 0 ≤ g := Finset.sum_nonneg fun i _ => by rw [hqi_eq i]; exact avg_nonneg fun _ => sq_nonneg _
        have hgle : g ≤ t := by
          have hl : 0 ≤ ∑ i : Fin n with q {i} < τ, q {i} :=
            Finset.sum_nonneg fun i _ => by rw [hqi_eq i]; exact avg_nonneg fun _ => sq_nonneg _
          linarith
        linarith
      rw [hent0, ← ht0, hg0]; ring_nf; exact le_rfl
    · set α := Real.log 2 * U / (2 * t)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      by_cases hα : α ≤ 1
      · have h1 := hHp_upper 1 ⟨zero_le_one, le_rfl⟩
        rw [restrHp_one] at h1
        have hU_le : Real.log 2 * U ≤ 2 * t := by
          dsimp [α] at hα; exact (div_le_one (mul_pos two_pos htpos)).mp hα
        have hmax : 0 ≤ max 0 (Real.log α) := le_max_left _ _
        have hs_eq : (fun x => sgn (f x)) = s := rfl
        rw [hs_eq] at h1; nlinarith
      · push Not at hα
        have hp₀_pos : 0 < 1 / α := div_pos one_pos (by linarith)
        have hp₀_le1 : 1 / α ≤ 1 := (div_le_one (by linarith)).mpr hα.le
        have hode := restrHp_ode f htpos hp₀_pos hp₀_le1
        have hcap := hHp_upper (1 / α) ⟨hp₀_pos.le, hp₀_le1⟩
        have hU_ne : U ≠ 0 := by
          intro hU0; dsimp [α] at hα; rw [hU0, mul_zero, zero_div] at hα; linarith
        have hdiv : restrHp f (1 / α) / (1 / α * t) ≤
            (3 * t + (h2 τ / τ - 1) * g) / t + 2 := by
          rw [div_le_iff₀ (mul_pos hp₀_pos htpos)]
          have halg : Real.log 2 * (1 / α) ^ 2 * U = 2 * (1 / α * t) := by
            dsimp [α]; field_simp [hlog2.ne', htpos.ne', hU_ne]
          have halg2 : ((3 * t + (h2 τ / τ - 1) * g) / t + 2) * (1 / α * t) =
              (3 * t + (h2 τ / τ - 1) * g) * (1 / α) + 2 * (1 / α * t) := by
            field_simp [htpos.ne']
          linarith
        have hlog_nn : 0 ≤ Real.log α := Real.log_nonneg hα.le
        rw [one_div_one_div] at hode
        have hs_eq : (fun x => sgn (f x)) = s := rfl
        have hfin : entF s / t ≤ (3 * t + (h2 τ / τ - 1) * g) / t + (2 + 2 * max 0 (Real.log α)) := by
          rw [max_eq_right hlog_nn]; dsimp only at hode; rw [hs_eq] at hode; linarith
        have hmul := (div_le_iff₀ htpos).mp hfin
        have hrhs : ((3 * t + (h2 τ / τ - 1) * g) / t + (2 + 2 * max 0 (Real.log α))) * t =
            3 * t + (h2 τ / τ - 1) * g + (2 + 2 * max 0 (Real.log α)) * t := by
          field_simp [htpos.ne']
        linarith

/-! ### Part 2A: Scale-`p` Marginal Concavity (`#202` Thm 2.2) -/

private lemma negMulLog_mul_const {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) :
    Real.negMulLog (c * q) = c * Real.negMulLog q - c * q * Real.log c := by
  rcases hq.eq_or_lt with rfl | hqpos
  · simp
  · unfold Real.negMulLog; rw [Real.log_mul hc.ne' hqpos.ne']; ring

private lemma h2_quad_ineq {a00 a01 a10 a11 : ℝ}
    (h00 : 0 ≤ a00 ∧ a00 ≤ 1) (h01 : 0 ≤ a01 ∧ a01 ≤ 1)
    (h10 : 0 ≤ a10 ∧ a10 ≤ 1) (h11 : 0 ≤ a11 ∧ a11 ≤ 1) :
    h2 ((a00 + a01 + a10 + a11) / 4) - (h2 ((a00 + a01) / 2) + h2 ((a10 + a11) / 2)) / 2 ≤
      (h2 ((a00 + a10) / 2) + h2 ((a01 + a11) / 2)) / 2 - (h2 a00 + h2 a01 + h2 a10 + h2 a11) / 4 := by
  let val : Bool → Bool → ℝ := fun bj bk =>
    match bj, bk with
    | false, false => a00
    | false, true => a01
    | true, false => a10
    | true, true => a11
  have hval : ∀ bj bk, 0 ≤ val bj bk ∧ val bj bk ≤ 1 := fun bj bk => by
    cases bj <;> cases bk <;> simp [val, h00, h01, h10, h11]
  let P : Bool × Bool × Bool → ℝ := fun ⟨bj, by_, bk⟩ =>
    (1 / 4 : ℝ) * (if by_ then val bj bk else 1 - val bj bk)
  have hP0 : ∀ t, 0 ≤ P t := fun ⟨bj, by_, bk⟩ => by
    dsimp [P]; split_ifs
    · exact mul_nonneg (by norm_num) (hval bj bk).1
    · exact mul_nonneg (by norm_num) (by linarith [(hval bj bk).2])
  have hP1 : ∑ t : Bool × Bool × Bool, P t = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp [P, val]; norm_num; ring
  have hcd := cond_ent_drop P hP0 hP1
  have hH_all : ∑ t : Bool × Bool × Bool, Real.negMulLog (P t) =
      (h2 a00 + h2 a01 + h2 a10 + h2 a11) / 4 - Real.log (1 / 4) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp [P, val]
    rw [negMulLog_mul_const (c := 1 / 4) (q := a00) (by norm_num) h00.1,
      negMulLog_mul_const (c := 1 / 4) (q := 1 - a00) (by norm_num) (by linarith [h00.2]),
      negMulLog_mul_const (c := 1 / 4) (q := a01) (by norm_num) h01.1,
      negMulLog_mul_const (c := 1 / 4) (q := 1 - a01) (by norm_num) (by linarith [h01.2]),
      negMulLog_mul_const (c := 1 / 4) (q := a10) (by norm_num) h10.1,
      negMulLog_mul_const (c := 1 / 4) (q := 1 - a10) (by norm_num) (by linarith [h10.2]),
      negMulLog_mul_const (c := 1 / 4) (q := a11) (by norm_num) h11.1,
      negMulLog_mul_const (c := 1 / 4) (q := 1 - a11) (by norm_num) (by linarith [h11.2])]
    unfold h2; ring
  have hH_YZ : ∑ yz : Bool × Bool, Real.negMulLog (∑ bj : Bool, P (bj, yz)) =
      (h2 ((a00 + a10) / 2) + h2 ((a01 + a11) / 2)) / 2 - Real.log (1 / 2) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    dsimp [P, val]
    rw [show (1 / 4 : ℝ) * a10 + 1 / 4 * a00 = (1 / 2) * ((a00 + a10) / 2) by ring,
      show (1 / 4 : ℝ) * a11 + 1 / 4 * a01 = (1 / 2) * ((a01 + a11) / 2) by ring,
      show (1 / 4 : ℝ) * (1 - a10) + 1 / 4 * (1 - a00) = (1 / 2) * (1 - (a00 + a10) / 2) by ring,
      show (1 / 4 : ℝ) * (1 - a11) + 1 / 4 * (1 - a01) = (1 / 2) * (1 - (a01 + a11) / 2) by ring,
      negMulLog_mul_const (by norm_num) (by linarith [h00.1, h10.1]),
      negMulLog_mul_const (by norm_num) (by linarith [h01.1, h11.1]),
      negMulLog_mul_const (by norm_num) (by linarith [h00.2, h10.2]),
      negMulLog_mul_const (by norm_num) (by linarith [h01.2, h11.2])]
    unfold h2; ring
  have hH_XY : ∑ xy : Bool × Bool, Real.negMulLog (∑ bk : Bool, P (xy.1, xy.2, bk)) =
      (h2 ((a00 + a01) / 2) + h2 ((a10 + a11) / 2)) / 2 - Real.log (1 / 2) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    dsimp [P, val]
    rw [show (1 / 4 : ℝ) * a11 + 1 / 4 * a10 = (1 / 2) * ((a10 + a11) / 2) by ring,
      show (1 / 4 : ℝ) * a01 + 1 / 4 * a00 = (1 / 2) * ((a00 + a01) / 2) by ring,
      show (1 / 4 : ℝ) * (1 - a11) + 1 / 4 * (1 - a10) = (1 / 2) * (1 - (a10 + a11) / 2) by ring,
      show (1 / 4 : ℝ) * (1 - a01) + 1 / 4 * (1 - a00) = (1 / 2) * (1 - (a00 + a01) / 2) by ring,
      negMulLog_mul_const (by norm_num) (by linarith [h10.1, h11.1]),
      negMulLog_mul_const (by norm_num) (by linarith [h00.1, h01.1]),
      negMulLog_mul_const (by norm_num) (by linarith [h10.2, h11.2]),
      negMulLog_mul_const (by norm_num) (by linarith [h00.2, h01.2])]
    unfold h2; ring
  have hH_Y : ∑ by_ : Bool, Real.negMulLog (∑ bj : Bool, ∑ bk : Bool, P (bj, by_, bk)) =
      h2 ((a00 + a01 + a10 + a11) / 4) := by
    rw [Fintype.sum_bool]; simp_rw [Fintype.sum_bool]
    dsimp [P, val]
    rw [show (1 / 4 : ℝ) * a11 + 1 / 4 * a10 + (1 / 4 * a01 + 1 / 4 * a00) =
        (a00 + a01 + a10 + a11) / 4 by ring,
      show (1 / 4 : ℝ) * (1 - a11) + 1 / 4 * (1 - a10) + (1 / 4 * (1 - a01) + 1 / 4 * (1 - a00)) =
        1 - (a00 + a01 + a10 + a11) / 4 by ring]
    rfl
  have hlog4 : Real.log (1 / 4 : ℝ) = 2 * Real.log (1 / 2 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  dsimp only at hcd
  rw [hH_all, hH_YZ, hH_XY, hH_Y, hlog4] at hcd; linarith

private lemma restr_coord_inf_split {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n)
    (T : Finset (Fin n)) (hj : j ∉ T) (hij : i ≠ j) (z : Fin n → Bool) :
    let infS (A : Finset (Fin n)) (w : Fin n → Bool) :=
      avg (dr (fun x => sgn (restr f A w x)) i)
    infS (insert j (insert i T)) z =
      (infS (insert i T) (Function.update z j false) +
       infS (insert i T) (Function.update z j true)) / 2 := by
  intro infS
  have hpair : ∀ x : Fin n → Bool,
      dr (fun y => sgn (restr f (insert j (insert i T)) z y)) i x +
      dr (fun y => sgn (restr f (insert j (insert i T)) z y)) i (fl x j) =
      dr (fun y => sgn (restr f (insert i T) (Function.update z j false) y)) i x +
      dr (fun y => sgn (restr f (insert i T) (Function.update z j true) y)) i x := by
    intro x
    have hpt : ∀ (b : Bool) (u : Fin n → Bool),
        u j = b →
        dr (fun y => sgn (restr f (insert j (insert i T)) z y)) i u =
        dr (fun y => sgn (restr f (insert i T) (Function.update z j b) y)) i u := fun b u hub => by
      unfold dr restr fl; dsimp only
      have h1 : (fun k => if k ∈ insert j (insert i T) then u k else z k) =
          (fun k => if k ∈ insert i T then u k else Function.update z j b k) := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [hj, hij.symm, hub]
        · simp [hkj]
      have h2 : (fun k => if k ∈ insert j (insert i T) then Function.update u i (!(u i)) k else z k) =
          (fun k => if k ∈ insert i T then Function.update u i (!(u i)) k else Function.update z j b k) := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [hj, hij.symm, hub]
        · simp [hkj]
      rw [h1, h2]
    have hfl_indep : ∀ (b : Bool),
        dr (fun y => sgn (restr f (insert i T) (Function.update z j b) y)) i (fl x j) =
        dr (fun y => sgn (restr f (insert i T) (Function.update z j b) y)) i x := fun b => by
      unfold dr restr fl; dsimp only
      have h1 : (fun k => if k ∈ insert i T then Function.update x j (!(x j)) k else Function.update z j b k) =
          (fun k => if k ∈ insert i T then x k else Function.update z j b k) := by
        ext k; by_cases hk : k ∈ insert i T
        · have hkj : k ≠ j := fun h => by subst h; simp [hij.symm, hj] at hk
          simp [hk, hkj]
        · simp [hk]
      have h2 : (fun k => if k ∈ insert i T then Function.update (Function.update x j (!(x j))) i (!(Function.update x j (!(x j)) i)) k else Function.update z j b k) =
          (fun k => if k ∈ insert i T then Function.update x i (!(x i)) k else Function.update z j b k) := by
        ext k; by_cases hk : k ∈ insert i T
        · have hkj : k ≠ j := fun h => by subst h; simp [hij.symm, hj] at hk
          by_cases hki : k = i
          · subst hki; simp [hk, hij]
          · simp [hk, hki, hkj]
        · simp [hk]
      rw [h1, h2]
    cases hxj : x j
    · rw [hpt false x hxj, hpt true (fl x j) (by simp [fl, hxj]), hfl_indep true]
    · rw [hpt true x hxj, hpt false (fl x j) (by simp [fl, hxj]), hfl_indep false]; ring
  have h1 := avg_flip j (dr (fun y => sgn (restr f (insert j (insert i T)) z y)) i)
  have h2 : avg (dr (fun y => sgn (restr f (insert j (insert i T)) z y)) i) +
      avg (fun x => dr (fun y => sgn (restr f (insert j (insert i T)) z y)) i (fl x j)) =
      infS (insert i T) (Function.update z j false) +
      infS (insert i T) (Function.update z j true) := by
    rw [← avg_add, ← avg_add]; exact congrArg avg (funext hpair)
  dsimp [infS] at h2 ⊢; linarith

private lemma avg_update_pair {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ) :
    avg g = avg (fun z => (g (Function.update z j false) + g (Function.update z j true)) / 2) := by
  have hpair : ∀ z : Fin n → Bool,
      (g (Function.update z j false) + g (Function.update z j true)) / 2 =
      (g z + g (fl z j)) / 2 := fun z => by
    unfold fl; cases hzj : z j
    · have hf : Function.update z j false = z := by ext k; by_cases hk : k = j <;> simp [hk, hzj]
      simp [hf]
    · have ht : Function.update z j true = z := by ext k; by_cases hk : k = j <;> simp [hk, hzj]
      simp [ht]; ring
  simp_rw [hpair]
  have hsp : avg (fun z => (g z + g (fl z j)) / 2) = (avg g + avg (fun z => g (fl z j))) / 2 := by
    have h := avg_const_mul (1 / 2 : ℝ) (fun z => g z + g (fl z j))
    rw [avg_add] at h
    have heq : (fun z => (g z + g (fl z j)) / 2) = fun z => (1 / 2 : ℝ) * (g z + g (fl z j)) :=
      funext fun z => by ring
    rw [heq, h]; ring
  rw [hsp, avg_flip j g]; ring

private theorem thm2a_marginal_concavity (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let s := sgn ∘ f
    let rs (S : Finset (Fin n)) (z x : Fin n → Bool) := s fun i => if i ∈ S then x i else z i
    let M p := ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∉ S,
      p ^ S.card * (1 - p) ^ (n - 1 - S.card) * avg (fun z => h2 (avg (dr (rs (insert i S) z) i)))
    deriv M 0 = 4 * Real.log 2 * ∑ i : Fin n, ∑ j : Fin n, Iji f i j ∧
    0 ≤ deriv M 1 ∧
    AntitoneOn (deriv M) (Set.Icc 0 1) ∧
    ConcaveOn ℝ (Set.Icc 0 1) M := by
  intro s rs M
  let gi (i : Fin n) (S : Finset (Fin n)) : ℝ := avg (fun z => h2 (avg (dr (rs (insert i S) z) i)))
  have hM_eq : M = fun p => ∑ i : Fin n, bernA (Finset.univ.erase i) (gi i) p := by
    ext p; dsimp [M, gi]; exact Finset.sum_congr rfl fun i _ => bernA_erase_eq i (gi i) p
  let M' : ℝ → ℝ := fun p => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    bernA ((Finset.univ.erase i).erase j) (fun T => gi i (insert j T) - gi i T) p
  let M'' : ℝ → ℝ := fun p => ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ (Finset.univ.erase i).erase j,
      bernA (((Finset.univ.erase i).erase j).erase k)
        (fun U => (gi i (insert j (insert k U)) - gi i (insert k U)) - (gi i (insert j U) - gi i U)) p
  have hd1 : ∀ p : ℝ, HasDerivAt M (M' p) p := fun p => by
    rw [hM_eq]; exact HasDerivAt.fun_sum fun i _ => hasDerivAt_bernA (Finset.univ.erase i) (gi i) p
  have hd2 : ∀ p : ℝ, HasDerivAt M' (M'' p) p := fun p => by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact hasDerivAt_bernA ((Finset.univ.erase i).erase j) (fun T => gi i (insert j T) - gi i T) p
  have hderiv_eq : deriv M = M' := funext fun p => (hd1 p).deriv
  have hinf_bounds : ∀ (i : Fin n) (A : Finset (Fin n)) (w : Fin n → Bool),
      0 ≤ avg (dr (rs A w) i) ∧ avg (dr (rs A w) i) ≤ 1 := fun i A w => by
    constructor
    · exact avg_nonneg fun x => by unfold dr; positivity
    · have hpt : ∀ x, dr (rs A w) i x ≤ 1 := fun x => by
        unfold dr rs s; simp only [Function.comp_apply]
        cases f (fun k => if k ∈ A then x k else w k) <;>
          cases f (fun k => if k ∈ A then fl x i k else w k) <;> norm_num [sgn]
      calc avg (dr (rs A w) i) ≤ avg (fun _ => (1 : ℝ)) := avg_mono hpt
        _ = 1 := avg_const 1
  -- First difference nonneg: gi i (insert j T) - gi i T ≥ 0
  have hdiff1_nn : ∀ (i : Fin n) (j : Fin n), j ≠ i → ∀ T ∈ ((Finset.univ.erase i).erase j).powerset,
      0 ≤ gi i (insert j T) - gi i T := by
    intro i j hji T hT
    have hsub : T ⊆ (Finset.univ.erase i).erase j := Finset.mem_powerset.mp hT
    have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    have hins : insert i (insert j T) = insert j (insert i T) := Finset.insert_comm i j T
    dsimp [gi]; rw [hins]
    have h1 : avg (fun z => h2 (avg (dr (rs (insert j (insert i T)) z) i))) =
        avg (fun z => h2 ((avg (dr (rs (insert i T) (Function.update z j false)) i) +
          avg (dr (rs (insert i T) (Function.update z j true)) i)) / 2)) := by
      refine congrArg avg (funext fun z => congrArg h2 ?_)
      exact restr_coord_inf_split f i j T hjT hji.symm z
    have h2' := avg_update_pair j (fun z => h2 (avg (dr (rs (insert i T) z) i)))
    rw [h1, h2', ← avg_sub]
    refine avg_nonneg fun z => ?_
    have hb0 := hinf_bounds i (insert i T) (Function.update z j false)
    have hb1 := hinf_bounds i (insert i T) (Function.update z j true)
    linarith [h2_half_conc hb0.1 hb0.2 hb1.1 hb1.2]
  -- Initial slope at p = 0
  have hslope0 : M' 0 = 4 * Real.log 2 * ∑ i : Fin n, ∑ j : Fin n, Iji f i j := by
    dsimp [M']; simp_rw [bernA_zero]
    have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        gi i (insert j ∅) - gi i ∅ = 4 * Real.log 2 * Iji f i j := by
      intro i j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsingle : ∀ w : Fin n → Bool, avg (dr (rs {i} w) i) = dr s i w := fun w => by
        have hconst : ∀ x : Fin n → Bool, dr (rs {i} w) i x = dr s i w := fun x => by
          unfold dr rs s fl; simp only [Function.comp_apply]
          have h1 : (fun k => if k ∈ ({i} : Finset (Fin n)) then x k else w k) = Function.update w i (x i) := by
            ext k; by_cases hki : k = i <;> simp [hki]
          have h2' : (fun k => if k ∈ ({i} : Finset (Fin n)) then Function.update x i (!(x i)) k else w k) =
              Function.update w i (!(x i)) := by
            ext k; by_cases hki : k = i <;> simp [hki]
          rw [h1, h2']
          cases hxi : x i <;> cases hwi : w i
          · have hf : Function.update w i false = w := by ext k; by_cases hk : k = i <;> simp [hk, hwi]
            simp [hf]
          · have ht : Function.update w i true = w := by ext k; by_cases hk : k = i <;> simp [hk, hwi]
            simp [ht]; ring
          · have hf : Function.update w i false = w := by ext k; by_cases hk : k = i <;> simp [hk, hwi]
            simp [hf]; ring
          · have ht : Function.update w i true = w := by ext k; by_cases hk : k = i <;> simp [hk, hwi]
            simp [ht]
        have hfn : dr (rs {i} w) i = fun _ => dr s i w := funext hconst
        rw [hfn]; exact avg_const _
      have hins : insert i ({j} : Finset (Fin n)) = insert j {i} := Finset.insert_comm i j ∅
      change avg (fun z => h2 (avg (dr (rs (insert i {j}) z) i))) - avg (fun z => h2 (avg (dr (rs {i} z) i))) = _
      rw [hins]
      have h1 : avg (fun z => h2 (avg (dr (rs (insert j {i}) z) i))) =
          avg (fun z => h2 ((dr s i (Function.update z j false) + dr s i (Function.update z j true)) / 2)) := by
        refine congrArg avg (funext fun z => congrArg h2 ?_)
        have hsp := restr_coord_inf_split f i j ∅ (Finset.notMem_empty j) hji.symm z
        dsimp only at hsp
        change avg (dr (rs (insert j {i}) z) i) =
          (avg (dr (rs {i} (Function.update z j false)) i) + avg (dr (rs {i} (Function.update z j true)) i)) / 2 at hsp
        rw [hsp, hsingle, hsingle]
      have h2' : avg (fun z => h2 (avg (dr (rs {i} z) i))) = 0 := by
        have h0 : ∀ z, h2 (avg (dr (rs {i} z) i)) = 0 := fun z => by
          rw [hsingle z]; unfold dr s; simp only [Function.comp_apply]
          cases f z <;> cases f (fl z i) <;> norm_num [sgn, h2]
        have hfn : (fun z => h2 (avg (dr (rs {i} z) i))) = fun _ => 0 := funext h0
        rw [hfn]; exact avg_const 0
      rw [h1, h2', sub_zero]
      unfold Iji; rw [← avg_const_mul]
      refine congrArg avg (funext fun z => ?_)
      have hpair : (dr s i (Function.update z j false) + dr s i (Function.update z j true)) / 2 =
          (dr s i z + dr s i (fl z j)) / 2 := by
        unfold fl; cases hzj : z j
        · have hf : Function.update z j false = z := by ext k; by_cases hk : k = j <;> simp [hk, hzj]
          simp [hf]
        · have ht : Function.update z j true = z := by ext k; by_cases hk : k = j <;> simp [hk, hzj]
          simp [ht]; ring
      have hlog12 : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
      rw [hpair]; unfold dr s; simp only [Function.comp_apply]
      cases f z <;> cases f (fl z i) <;> cases f (fl z j) <;> cases f (fl (fl z j) i) <;>
        norm_num [sgn, h2, Real.negMulLog] <;> linarith [hlog12]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (hterm i), ← Finset.mul_sum]
    congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Iji_self, zero_add]
  -- Second difference nonpos: M'' p ≤ 0 on [0, 1]
  have hdiff2_np : ∀ p ∈ Set.Icc (0 : ℝ) 1, M'' p ≤ 0 := by
    intro p hp
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun k hk => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    unfold bernA; refine Finset.sum_nonpos fun U hU => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (by linarith [hp.2]) _)) ?_
    have hsub : U ⊆ ((Finset.univ.erase i).erase j).erase k := Finset.mem_powerset.mp hU
    have hkU : k ∉ U := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    have hjU : j ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub h))).1 rfl
    have hj_kU : j ∉ insert k U := by simp [hkj.symm, hjU]
    let infU (w : Fin n → Bool) := avg (dr (rs (insert i U) w) i)
    have hA : gi i (insert j (insert k U)) =
        avg (fun z => h2 ((infU (Function.update (Function.update z j false) k false) +
          infU (Function.update (Function.update z j false) k true) +
          infU (Function.update (Function.update z j true) k false) +
          infU (Function.update (Function.update z j true) k true)) / 4)) := by
      dsimp [gi]; rw [Finset.insert_comm i j (insert k U), Finset.insert_comm i k U]
      refine congrArg avg (funext fun z => congrArg h2 ?_)
      have h1 := restr_coord_inf_split f i j (insert k U) hj_kU hji.symm z
      dsimp only at h1; rw [← Finset.insert_comm k i U] at h1
      have h2f := restr_coord_inf_split f i k U hkU hki.symm (Function.update z j false)
      have h2t := restr_coord_inf_split f i k U hkU hki.symm (Function.update z j true)
      dsimp only at h2f h2t
      change avg (dr (rs (insert j (insert k (insert i U))) z) i) =
        (avg (dr (rs (insert k (insert i U)) (Function.update z j false)) i) +
         avg (dr (rs (insert k (insert i U)) (Function.update z j true)) i)) / 2 at h1
      change avg (dr (rs (insert k (insert i U)) (Function.update z j false)) i) =
        (infU (Function.update (Function.update z j false) k false) +
         infU (Function.update (Function.update z j false) k true)) / 2 at h2f
      change avg (dr (rs (insert k (insert i U)) (Function.update z j true)) i) =
        (infU (Function.update (Function.update z j true) k false) +
         infU (Function.update (Function.update z j true) k true)) / 2 at h2t
      rw [h1, h2f, h2t]; ring
    have hB : gi i (insert k U) =
        avg (fun z => (h2 ((infU (Function.update (Function.update z j false) k false) +
            infU (Function.update (Function.update z j false) k true)) / 2) +
          h2 ((infU (Function.update (Function.update z j true) k false) +
            infU (Function.update (Function.update z j true) k true)) / 2)) / 2) := by
      dsimp [gi]; rw [Finset.insert_comm i k U]
      have h1 := avg_update_pair j (fun z => h2 (avg (dr (rs (insert k (insert i U)) z) i)))
      rw [h1]; refine congrArg avg (funext fun z => ?_)
      have h2f := restr_coord_inf_split f i k U hkU hki.symm (Function.update z j false)
      have h2t := restr_coord_inf_split f i k U hkU hki.symm (Function.update z j true)
      dsimp only at h2f h2t
      change avg (dr (rs (insert k (insert i U)) (Function.update z j false)) i) =
        (infU (Function.update (Function.update z j false) k false) +
         infU (Function.update (Function.update z j false) k true)) / 2 at h2f
      change avg (dr (rs (insert k (insert i U)) (Function.update z j true)) i) =
        (infU (Function.update (Function.update z j true) k false) +
         infU (Function.update (Function.update z j true) k true)) / 2 at h2t
      rw [h2f, h2t]
    have hC : gi i (insert j U) =
        avg (fun z => (h2 ((infU (Function.update (Function.update z j false) k false) +
            infU (Function.update (Function.update z j true) k false)) / 2) +
          h2 ((infU (Function.update (Function.update z j false) k true) +
            infU (Function.update (Function.update z j true) k true)) / 2)) / 2) := by
      dsimp [gi]; rw [Finset.insert_comm i j U]
      have h1 := avg_update_pair k (fun z => h2 (avg (dr (rs (insert j (insert i U)) z) i)))
      rw [h1]; refine congrArg avg (funext fun z => ?_)
      have h2f := restr_coord_inf_split f i j U hjU hji.symm (Function.update z k false)
      have h2t := restr_coord_inf_split f i j U hjU hji.symm (Function.update z k true)
      dsimp only at h2f h2t
      change avg (dr (rs (insert j (insert i U)) (Function.update z k false)) i) =
        (infU (Function.update (Function.update z k false) j false) +
         infU (Function.update (Function.update z k false) j true)) / 2 at h2f
      change avg (dr (rs (insert j (insert i U)) (Function.update z k true)) i) =
        (infU (Function.update (Function.update z k true) j false) +
         infU (Function.update (Function.update z k true) j true)) / 2 at h2t
      rw [h2f, h2t]
      have hcomm : ∀ (b1 b2 : Bool),
          Function.update (Function.update z k b2) j b1 = Function.update (Function.update z j b1) k b2 :=
        fun b1 b2 => Function.update_comm hkj b2 b1 z
      rw [hcomm false false, hcomm true false, hcomm false true, hcomm true true]
    have hD : gi i U =
        avg (fun z => (h2 (infU (Function.update (Function.update z j false) k false)) +
          h2 (infU (Function.update (Function.update z j false) k true)) +
          h2 (infU (Function.update (Function.update z j true) k false)) +
          h2 (infU (Function.update (Function.update z j true) k true))) / 4) := by
      dsimp [gi]
      have h1 := avg_update_pair j (fun z => h2 (infU z))
      have h2' := avg_update_pair k (fun z => (h2 (infU (Function.update z j false)) +
        h2 (infU (Function.update z j true))) / 2)
      rw [h1, h2']; refine congrArg avg (funext fun z => ?_)
      have hcomm : ∀ (b1 b2 : Bool),
          Function.update (Function.update z k b2) j b1 = Function.update (Function.update z j b1) k b2 :=
        fun b1 b2 => Function.update_comm hkj b2 b1 z
      rw [hcomm false false, hcomm true false, hcomm false true, hcomm true true]; ring
    dsimp only; rw [hA, hB, hC, hD, ← avg_sub, ← avg_sub, ← avg_sub]
    refine avg_mono (h := fun _ => (0 : ℝ)) ?_ |>.trans (le_of_eq (avg_const 0))
    intro z
    have h00 := hinf_bounds i (insert i U) (Function.update (Function.update z j false) k false)
    have h01 := hinf_bounds i (insert i U) (Function.update (Function.update z j false) k true)
    have h10 := hinf_bounds i (insert i U) (Function.update (Function.update z j true) k false)
    have h11 := hinf_bounds i (insert i U) (Function.update (Function.update z j true) k true)
    linarith [h2_quad_ineq h00 h01 h10 h11]
  have hanti : AntitoneOn M' (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun p _ => (hd2 p).continuousAt.continuousWithinAt)
      (fun p _ => (hd2 p).differentiableAt.differentiableWithinAt) ?_
    intro p hp; rw [(hd2 p).deriv]; exact hdiff2_np p (interior_subset hp)
  have hM'1 : 0 ≤ M' 1 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    exact bernA_nonneg _ _ zero_le_one le_rfl fun T hT => hdiff1_nn i j (Finset.mem_erase.mp hj).1 T hT
  rw [hderiv_eq]
  exact ⟨hslope0, hM'1, hanti, concaveOn_of_antitone_deriv hd1 hanti⟩

/-! ### Part 2B: Exact Cesàro Han-Catch-Up Identity (`R31` Thm 1) -/

private theorem thm2b_cesaro_han (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let s := sgn ∘ f
    let t := ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2
    let rs (S : Finset (Fin n)) (z x : Fin n → Bool) := s fun i => if i ∈ S then x i else z i
    let hp p := ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) * avg (fun z => entF (rs S z))
    let mg i (g : (Fin n → Bool) → ℝ) := ∑ T : Finset (Fin n) with i ∉ T,
      Real.negMulLog (fh g T ^ 2 + fh g (insert i T) ^ 2)
    let eg i (g : (Fin n → Bool) → ℝ) := mg i g - ∑ b : Bool, entF (g ∘ (Function.update · i b)) / 2
    let Et p := ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∉ S,
      p ^ S.card * (1 - p) ^ (n - 1 - S.card) * avg (fun z => eg i (rs (insert i S) z))
    let Rf p := ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∉ S,
      p ^ S.card * (1 - p) ^ (n - 1 - S.card) * avg (fun z => entF (rs (insert i S) z) - mg i (rs (insert i S) z) - eg i (rs (insert i S) z))
    (∀ p : ℝ, hp p = ∫ u in (0 : ℝ)..p, 2 * Et u + Rf u) ∧
    (∀ v : ℝ, 0 < v → v ≤ 1 → let b p := (∫ u in (0 : ℝ)..p, Et u) / p
      (∫ p in v..1, (Et p - b p) / p) = b 1 - b v ∧ |b 1 - b v| ≤ 2 * t) := by
  intro s t rs hp mg eg Et Rf
  have hhp_eq : hp = restrHp f := funext fun p => rfl
  have hd_hp : ∀ p : ℝ, HasDerivAt hp (2 * Et p + Rf p) p := fun p => by
    have h1 := hasDerivAt_bernA Finset.univ (restrF f) p
    have hhp_bern : bernA Finset.univ (restrF f) = hp := funext fun x => (restrHp_eq_bernA f x).symm
    rw [hhp_bern] at h1
    refine h1.congr_deriv ?_
    have hsum_eq : ∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => restrF f (insert i S) - restrF f S) p =
        2 * Et p + Rf p := by
      dsimp [Et, Rf]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← bernA_erase_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hdiff := restrF_diff f i S hS
      have hpt : ∀ z : Fin n → Bool,
          entF (rs (insert i S) z) -
            (entF (fun x => rs (insert i S) z (Function.update x i false)) +
             entF (fun x => rs (insert i S) z (Function.update x i true))) / 2 =
          2 * eg i (rs (insert i S) z) +
            (entF (rs (insert i S) z) - mg i (rs (insert i S) z) - eg i (rs (insert i S) z)) := fun z => by
        dsimp [eg]; rw [Finset.sum_pair (by decide)]; simp only [Function.comp_def]; ring
      have havg : restrF f (insert i S) - restrF f S =
          2 * avg (fun z => eg i (rs (insert i S) z)) +
          avg (fun z => entF (rs (insert i S) z) - mg i (rs (insert i S) z) - eg i (rs (insert i S) z)) := by
        rw [hdiff, ← avg_const_mul, ← avg_add]; exact congrArg avg (funext hpt)
      rw [havg]; ring
    exact hsum_eq
  have hcont_Et : Continuous Et := by
    dsimp [Et]; refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun S _ => ?_
    exact ((continuous_pow S.card).mul ((continuous_const.sub continuous_id).pow (n - 1 - S.card))).mul continuous_const
  have hcont_Rf : Continuous Rf := by
    dsimp [Rf]; refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun S _ => ?_
    exact ((continuous_pow S.card).mul ((continuous_const.sub continuous_id).pow (n - 1 - S.card))).mul continuous_const
  have hpart1 : ∀ p : ℝ, hp p = ∫ u in (0 : ℝ)..p, 2 * Et u + Rf u := by
    intro p
    have hint := integral_eq_sub_of_hasDerivAt (fun u _ => hd_hp u)
      (((continuous_const.mul hcont_Et).add hcont_Rf).intervalIntegrable 0 p)
    have h0 : hp 0 = 0 := by rw [hhp_eq]; exact restrHp_zero f
    linarith
  refine ⟨hpart1, ?_⟩
  intro v hv0 hv1 b
  have hEt_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Et u ∧ Et u ≤ 2 * t := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1; have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have heg_b : ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S →
        0 ≤ avg (fun z => eg i (rs (insert i S) z)) ∧
        avg (fun z => eg i (rs (insert i S) z)) ≤ 2 * avg (fun x => di s i x ^ 2) := by
      intro i S _
      have hpt : ∀ z : Fin n → Bool,
          0 ≤ eg i (rs (insert i S) z) ∧
          eg i (rs (insert i S) z) ≤ 2 * avg (fun x => di (rs (insert i S) z) i x ^ 2) := fun z => by
        have hh1 : avg (fun x => rs (insert i S) z x ^ 2) = 1 := by simp [rs, s, sgn_sq, avg_const]
        have hpeel := single_coord_peel (rs (insert i S) z) hh1 i
        have hmg_eq : mg i (rs (insert i S) z) =
            ∑ T : Finset (Fin n), if i ∈ T then 0 else
              Real.negMulLog (fh (rs (insert i S) z) T ^ 2 + fh (rs (insert i S) z) (insert i T) ^ 2) := by
          dsimp [mg]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun T _ => by by_cases hi : i ∈ T <;> simp [hi]
        have hsum_b : (∑ b : Bool, entF (rs (insert i S) z ∘ (Function.update · i b)) / 2) =
            (entF (fun x => rs (insert i S) z (Function.update x i false)) +
             entF (fun x => rs (insert i S) z (Function.update x i true))) / 2 := by
          rw [Fintype.sum_bool]; simp only [Function.comp_def]; ring
        have heg_eq : eg i (rs (insert i S) z) =
            (∑ T : Finset (Fin n), if i ∈ T then 0 else
              Real.negMulLog (fh (rs (insert i S) z) T ^ 2 + fh (rs (insert i S) z) (insert i T) ^ 2)) -
            (entF (fun x => rs (insert i S) z (Function.update x i false)) +
             entF (fun x => rs (insert i S) z (Function.update x i true))) / 2 := by
          change mg i (rs (insert i S) z) - (∑ b : Bool, entF (rs (insert i S) z ∘ (Function.update · i b)) / 2) = _
          rw [hmg_eq, hsum_b]
        rw [heg_eq]; exact ⟨hpeel.1, hpeel.2.1⟩
      constructor
      · exact avg_nonneg fun z => (hpt z).1
      · calc avg (fun z => eg i (rs (insert i S) z))
            ≤ avg (fun z => 2 * avg (fun x => di (rs (insert i S) z) i x ^ 2)) :=
              avg_mono fun z => (hpt z).2
          _ = 2 * avg (fun z => avg (fun x => di (rs (insert i S) z) i x ^ 2)) := avg_const_mul _ _
          _ = 2 * avg (fun x => di s i x ^ 2) := by
              have hdi := avg_restr_di_sq f (insert i S) i
              rw [if_pos (Finset.mem_insert_self i S)] at hdi
              exact congrArg (2 * ·) hdi
    have hEt_bern : Et u = ∑ i : Fin n, bernA (Finset.univ.erase i) (fun S => avg (fun z => eg i (rs (insert i S) z))) u := by
      dsimp [Et]; exact Finset.sum_congr rfl fun i _ => bernA_erase_eq i _ u
    rw [hEt_bern]
    constructor
    · refine Finset.sum_nonneg fun i _ => bernA_nonneg _ _ hu.1 hu.2 fun S hS => ?_
      have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      exact (heg_b i S hiS).1
    · have ht_eq : t = ∑ i : Fin n, avg (fun x => di s i x ^ 2) := (dirE_eq_sum_card s).symm
      rw [ht_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      calc bernA (Finset.univ.erase i) (fun S => avg (fun z => eg i (rs (insert i S) z))) u
          ≤ bernA (Finset.univ.erase i) (fun _ => 2 * avg (fun x => di s i x ^ 2)) u := by
            unfold bernA; refine Finset.sum_le_sum fun S hS => ?_
            have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
            exact mul_le_mul_of_nonneg_left (heg_b i S hiS).2 (by positivity)
        _ = 2 * avg (fun x => di s i x ^ 2) := by
            unfold bernA; rw [← Finset.sum_mul, sum_binom_compl u, one_mul]
  have hd_b : ∀ p ∈ Set.uIcc v 1, HasDerivAt b ((Et p - b p) / p) p := by
    intro p hp
    rw [Set.uIcc_of_le hv1] at hp
    have hppos : 0 < p := lt_of_lt_of_le hv0 hp.1
    have hd_int : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, Et u) (Et p) p :=
      integral_hasDerivAt_right (hcont_Et.intervalIntegrable 0 p)
        (hcont_Et.stronglyMeasurableAtFilter _ _) hcont_Et.continuousAt
    have hq := hd_int.fun_div (hasDerivAt_id' p) hppos.ne'
    refine hq.congr_deriv ?_
    dsimp [b]; field_simp [hppos.ne']
  have hcont_b : ContinuousOn b (Set.uIcc v 1) := by
    rw [Set.uIcc_of_le hv1]
    intro p hp
    exact (hd_b p (by rw [Set.uIcc_of_le hv1]; exact hp)).continuousAt.continuousWithinAt
  have hint_b : IntervalIntegrable (fun p : ℝ => (Et p - b p) / p) MeasureTheory.volume v 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont_Et.continuousOn.sub hcont_b).div continuousOn_id fun p hp => ?_
    rw [Set.uIcc_of_le hv1] at hp; exact (lt_of_lt_of_le hv0 hp.1).ne'
  have hFTC : (∫ p in v..1, (Et p - b p) / p) = b 1 - b v :=
    integral_eq_sub_of_hasDerivAt hd_b hint_b
  have hb_bounds : ∀ p : ℝ, 0 < p → p ≤ 1 → 0 ≤ b p ∧ b p ≤ 2 * t := by
    intro p hp0 hp1
    have hlo : (0 : ℝ) ≤ ∫ u in (0 : ℝ)..p, Et u := by
      have h := integral_mono_on hp0.le (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hcont_Et.intervalIntegrable 0 p) (fun u hu => (hEt_bounds u ⟨hu.1, le_trans hu.2 hp1⟩).1)
      simpa using h
    have hhi : (∫ u in (0 : ℝ)..p, Et u) ≤ 2 * t * p := by
      have h := integral_mono_on hp0.le (hcont_Et.intervalIntegrable 0 p)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (fun u hu => (hEt_bounds u ⟨hu.1, le_trans hu.2 hp1⟩).2)
      simp only [integral_const, sub_zero, smul_eq_mul] at h; linarith
    dsimp [b]
    exact ⟨div_nonneg hlo hp0.le, (div_le_iff₀ hp0).mpr hhi⟩
  have hb1 := hb_bounds 1 zero_lt_one le_rfl
  have hbv := hb_bounds v hv0 hv1
  exact ⟨hFTC, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### Part 3: 5-Line Angle-Doubling `≡ J(f)` Pointwise Equivalence (`#197/#203`) -/

private lemma sin_pow_two_sq_rec (δ : ℝ) (r : ℕ) :
    Real.sin ((2 : ℝ) ^ (r + 1) * δ) ^ 2 =
      4 * Real.sin ((2 : ℝ) ^ r * δ) ^ 2 * (1 - Real.sin ((2 : ℝ) ^ r * δ) ^ 2) := by
  have h2 : (2 : ℝ) ^ (r + 1) * δ = 2 * ((2 : ℝ) ^ r * δ) := by rw [pow_succ]; ring
  rw [h2, Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq ((2 : ℝ) ^ r * δ)
  nlinarith

private lemma ad_upper_aux {t : ℝ} (ht0 : 1 / 4 ≤ t) (ht1 : t ≤ 1) :
    1 + 1 / (3 * t) + Real.log t / (2 * Real.log 2) ≤ 4 / 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c := 2 / 3 * Real.log 2
  have hc_ge : 1 / 4 ≤ c := by dsimp [c]; linarith [Real.log_two_gt_d9]
  have hc_le : c ≤ 1 := by dsimp [c]; linarith [Real.log_two_lt_d9]
  let g : ℝ → ℝ := fun x => 1 + 1 / (3 * x) + Real.log x / (2 * Real.log 2)
  have hdg : ∀ x ∈ Set.Icc (1 / 4 : ℝ) 1,
      HasDerivAt g ((3 * x - 2 * Real.log 2) / (6 * x ^ 2 * Real.log 2)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hd1 : HasDerivAt (fun y : ℝ => 1 / (3 * y)) (-1 / (3 * x ^ 2)) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).const_mul (3 : ℝ)) (by positivity : 3 * x ≠ 0)
      exact h.congr_deriv (by field_simp [hxpos.ne']; ring)
    have hd2 : HasDerivAt (fun y : ℝ => Real.log y / (2 * Real.log 2))
        (1 / (2 * Real.log 2 * x)) x := by
      exact ((Real.hasDerivAt_log hxpos.ne').div_const (2 * Real.log 2)).congr_deriv
        (by field_simp [hxpos.ne', hlog2.ne'])
    have htot := ((hasDerivAt_const x (1 : ℝ)).fun_add hd1).fun_add hd2
    exact htot.congr_deriv (by field_simp [hxpos.ne', hlog2.ne']; ring)
  have hanti : AntitoneOn g (Set.Icc (1 / 4) c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 4) c)
      (fun x hx => (hdg x ⟨hx.1, le_trans hx.2 hc_le⟩).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hc_le⟩).differentiableAt.differentiableWithinAt) ?_
    intro x hx; have hx' := interior_subset hx
    rw [(hdg x ⟨hx'.1, le_trans hx'.2 hc_le⟩).deriv]
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx'.1
    exact div_nonpos_of_nonpos_of_nonneg (by dsimp [c] at hx'; linarith [hx'.2]) (by positivity)
  have hmono : MonotoneOn g (Set.Icc c 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c 1)
      (fun x hx => (hdg x ⟨le_trans hc_ge hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x ⟨le_trans hc_ge (interior_subset hx).1, (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt) ?_
    intro x hx; have hx' := interior_subset hx
    rw [(hdg x ⟨le_trans hc_ge hx'.1, hx'.2⟩).deriv]
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (le_trans hc_ge hx'.1)
    exact div_nonneg (by dsimp [c] at hx'; linarith [hx'.1]) (by positivity)
  have hg_14 : g (1 / 4) = 4 / 3 := by
    dsimp [g]; rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast; field_simp [hlog2.ne']; ring
  have hg_1 : g 1 = 4 / 3 := by dsimp [g]; simp; norm_num
  rcases le_total t c with hle | hge
  · rw [← hg_14]; exact hanti ⟨le_rfl, hc_ge⟩ ⟨ht0, hle⟩ ht0
  · rw [← hg_1]; exact hmono ⟨hge, ht1⟩ ⟨hc_le, le_rfl⟩ ht1

private lemma ad_lower_aux {t : ℝ} (ht0 : 1 / 4 ≤ t) (ht1 : t ≤ 1) :
    5 / 9 ≤ 2 - 16 / 9 * t + 1 / 3 * t ^ 2 + Real.log t / (2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let h : ℝ → ℝ := fun x => 2 - 16 / 9 * x + 1 / 3 * x ^ 2 + Real.log x / (2 * Real.log 2)
  let h' : ℝ → ℝ := fun x => -16 / 9 + 2 / 3 * x + 1 / (2 * Real.log 2 * x)
  have hdh : ∀ x ∈ Set.Icc (1 / 4 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hd1 : HasDerivAt (fun y : ℝ => 2 - 16 / 9 * y + 1 / 3 * y ^ 2) (-16 / 9 + 2 / 3 * x) x := by
      have ha := (hasDerivAt_const x (2 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (16 / 9 : ℝ))
      have hb := (hasDerivAt_pow 2 x).const_mul (1 / 3 : ℝ)
      exact (ha.fun_add hb).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => Real.log y / (2 * Real.log 2)) (1 / (2 * Real.log 2 * x)) x :=
      ((Real.hasDerivAt_log hxpos.ne').div_const (2 * Real.log 2)).congr_deriv
        (by field_simp [hxpos.ne', hlog2.ne'])
    exact hd1.fun_add hd2
  have hdh' : ∀ x ∈ Set.Icc (1 / 4 : ℝ) 1,
      HasDerivAt h' (2 / 3 - 1 / (2 * Real.log 2 * x ^ 2)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hd1 : HasDerivAt (fun y : ℝ => -16 / 9 + 2 / 3 * y) (2 / 3) x := by
      exact ((hasDerivAt_const x (-16 / 9 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => 1 / (2 * Real.log 2 * y)) (-1 / (2 * Real.log 2 * x ^ 2)) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).const_mul (2 * Real.log 2))
        (by positivity : 2 * Real.log 2 * x ≠ 0)
      exact h.congr_deriv (by field_simp [hxpos.ne', hlog2.ne']; ring)
    exact (hd1.fun_add hd2).congr_deriv (by ring)
  have hanti' : AntitoneOn h' (Set.Icc (1 / 4) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 4) 1)
      (fun x hx => (hdh' x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdh' x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx; have hx' := interior_subset hx
    rw [(hdh' x hx').deriv]
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx'.1
    have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
    have hden : 2 * Real.log 2 * x ^ 2 ≤ 3 / 2 := by nlinarith [hx'.2]
    have hge : 2 / 3 ≤ 1 / (2 * Real.log 2 * x ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  -- Use endpoints via MVT (concave on [1/4, 1])
  have hh_14 : 5 / 9 ≤ h (1 / 4) := by
    dsimp [h]; rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast; field_simp [hlog2.ne']; norm_num
  have hh_1 : h 1 = 5 / 9 := by dsimp [h]; simp; norm_num
  rcases ht0.eq_or_lt with rfl | ht0'
  · exact hh_14
  · rcases ht1.eq_or_lt with rfl | ht1'
    · exact le_of_eq hh_1.symm
    · obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope h h' ht0'
        (fun x hx => (hdh x ⟨hx.1, le_trans hx.2 ht1⟩).continuousAt.continuousWithinAt)
        (fun x hx => hdh x ⟨hx.1.le, le_trans hx.2.le ht1⟩)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope h h' ht1'
        (fun x hx => (hdh x ⟨le_trans ht0 hx.1, hx.2⟩).continuousAt.continuousWithinAt)
        (fun x hx => hdh x ⟨le_trans ht0 hx.1.le, hx.2.le⟩)
      have hc_le : h' c₂ ≤ h' c₁ :=
        hanti' ⟨hc₁.1.le, le_trans hc₁.2.le ht1⟩ ⟨le_trans ht0 hc₂.1.le, hc₂.2.le⟩ (le_trans hc₁.2.le hc₂.1.le)
      have h1 : h t - h (1 / 4) = h' c₁ * (t - 1 / 4) := by
        have hne : t - 1 / 4 ≠ 0 := by linarith
        rw [hs₁, div_mul_cancel₀ _ hne]
      have h2 : h 1 - h t = h' c₂ * (1 - t) := by
        have hne : 1 - t ≠ 0 := by linarith
        rw [hs₂, div_mul_cancel₀ _ hne]
      have hcomb : (1 - t) * (h t - h (1 / 4)) - (t - 1 / 4) * (h 1 - h t) =
          (1 - t) * (t - 1 / 4) * (h' c₁ - h' c₂) := by rw [h1, h2]; ring
      have hnn : 0 ≤ (1 - t) * (t - 1 / 4) * (h' c₁ - h' c₂) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hge1 : 0 ≤ (1 - t) * (h (1 / 4) - 5 / 9) := mul_nonneg (by linarith) (by linarith)
      have hlin : (3 / 4 : ℝ) * (h t - 5 / 9) =
          (1 - t) * (h t - h (1 / 4)) - (t - 1 / 4) * (h 1 - h t) + (1 - t) * (h (1 / 4) - 5 / 9) := by
        rw [hh_1]; ring
      change 5 / 9 ≤ h t
      linarith [hlin, hcomb, hnn, hge1]

private lemma ad_summable (δ : ℝ) :
    Summable (fun r : ℕ => (4 : ℝ)⁻¹ ^ r * Real.sin ((2 : ℝ) ^ r * δ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1))
  have hle : Real.sin ((2 : ℝ) ^ r * δ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc (4 : ℝ)⁻¹ ^ r * Real.sin ((2 : ℝ) ^ r * δ) ^ 2
      ≤ (4 : ℝ)⁻¹ ^ r * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (4 : ℝ)⁻¹ ^ r := mul_one _

private theorem thm3_angle_doubling_scalar (δ : ℝ) :
    let u := Real.sin δ ^ 2
    let S := ∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * Real.sin ((2 : ℝ) ^ r * δ) ^ 2
    5 / 9 * u + Real.negMulLog u / (2 * Real.log 2) ≤ S ∧
    S ≤ 4 / 3 * u + Real.negMulLog u / (2 * Real.log 2) := by
  intro u S
  set a : ℕ → ℝ := fun r => (4 : ℝ)⁻¹ ^ r * Real.sin ((2 : ℝ) ^ r * δ) ^ 2
  have ha0 : a 0 = u := by dsimp [a, u]; simp
  have ha_nn : ∀ r, 0 ≤ a r := fun r => by dsimp [a]; positivity
  have ha_rec : ∀ r, a (r + 1) = a r * (1 - Real.sin ((2 : ℝ) ^ r * δ) ^ 2) := fun r => by
    dsimp [a]; rw [sin_pow_two_sq_rec δ r, pow_succ]; ring
  have ha_le : ∀ r, a r ≤ u := by
    intro r; induction r with
    | zero => rw [ha0]
    | succ r ih =>
      rw [ha_rec r]
      have h1 : 1 - Real.sin ((2 : ℝ) ^ r * δ) ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.sin ((2 : ℝ) ^ r * δ))]
      exact (mul_le_of_le_one_right (ha_nn r) h1).trans ih
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hu_le1 : u ≤ 1 := Real.sin_sq_le_one δ
  rcases hu_nn.eq_or_lt with hu0 | hupos
  · have hzero : ∀ r, a r = 0 := fun r => le_antisymm (ha_le r |>.trans (by linarith)) (ha_nn r)
    have hS0 : S = 0 := by dsimp [S]; change ∑' r, a r = 0; simp [hzero]
    rw [hS0, ← hu0]; simp
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    -- Choose R : ℕ with 4⁻¹ ^ (R + 1) < u ≤ 4⁻¹ ^ R
    have hexR : ∃ R : ℕ, (4 : ℝ)⁻¹ ^ (R + 1) < u ∧ u ≤ (4 : ℝ)⁻¹ ^ R := by
      have hex_lt : ∃ k : ℕ, (4 : ℝ)⁻¹ ^ k < u := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hupos (by norm_num : (4 : ℝ)⁻¹ < 1)
        exact ⟨k, hk⟩
      classical
      let k := Nat.find hex_lt
      have hk_lt : (4 : ℝ)⁻¹ ^ k < u := Nat.find_spec hex_lt
      have hk_pos : 0 < k := by
        by_contra hk0; push Not at hk0
        have hk0' : k = 0 := Nat.eq_zero_of_le_zero hk0
        rw [hk0', pow_zero] at hk_lt; linarith
      refine ⟨k - 1, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hk_pos]
      · have hnot := Nat.find_min hex_lt (Nat.sub_lt hk_pos Nat.one_pos)
        push Not at hnot; exact hnot
    obtain ⟨R, hR_lt, hR_le⟩ := hexR
    set t := (4 : ℝ) ^ R * u
    have h4R_pos : (0 : ℝ) < (4 : ℝ) ^ R := by positivity
    have ht_gt : 1 / 4 < t := by
      dsimp [t]; rw [pow_succ, inv_pow] at hR_lt
      have := mul_lt_mul_of_pos_left hR_lt h4R_pos
      have h1 : (4 : ℝ) ^ R * (((4 : ℝ) ^ R)⁻¹ * 4⁻¹) = 1 / 4 := by field_simp [h4R_pos.ne']
      linarith
    have ht_le1 : t ≤ 1 := by
      dsimp [t]; rw [inv_pow] at hR_le
      have := mul_le_mul_of_nonneg_left hR_le h4R_pos.le
      rwa [mul_inv_cancel₀ h4R_pos.ne'] at this
    have hu_eq : u = (4 : ℝ)⁻¹ ^ R * t := by dsimp [t]; rw [inv_pow]; field_simp [h4R_pos.ne']
    have hL_eq : Real.negMulLog u / (2 * Real.log 2) = u * ((R : ℝ) - Real.log t / (2 * Real.log 2)) := by
      unfold Real.negMulLog
      have hlog_u : Real.log u = -(R : ℝ) * (2 * Real.log 2) + Real.log t := by
        conv_lhs => rw [hu_eq]
        rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_inv,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      rw [hlog_u]; field_simp [hlog2.ne']; ring
    have hs := ad_summable δ
    constructor
    · -- Lower bound: S ≥ ∑_{k < R+2} a k ≥ ...
      have ha_diff : ∀ k : ℕ, a 0 - a k ≤ u ^ 2 * ((4 : ℝ) ^ k - 1) / 3 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hstep : a k - a (k + 1) ≤ (4 : ℝ) ^ k * u ^ 2 := by
            rw [ha_rec k]
            have hu_k : Real.sin ((2 : ℝ) ^ k * δ) ^ 2 = (4 : ℝ) ^ k * a k := by
              dsimp [a]; rw [inv_pow]; field_simp
            have h1 : a k - a k * (1 - Real.sin ((2 : ℝ) ^ k * δ) ^ 2) = (4 : ℝ) ^ k * a k ^ 2 := by
              rw [hu_k]; ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [ha_nn k, ha_le k]) (ha_le k)) (by positivity)
          have halg : u ^ 2 * ((4 : ℝ) ^ k - 1) / 3 + (4 : ℝ) ^ k * u ^ 2 =
              u ^ 2 * ((4 : ℝ) ^ (k + 1) - 1) / 3 := by rw [pow_succ]; ring
          linarith
      have hsum_R : (R : ℝ) * u - 1 / 9 * t * u ≤ ∑ k ∈ Finset.range R, a k := by
        have h1 : ∑ k ∈ Finset.range R, (u - u ^ 2 * ((4 : ℝ) ^ k - 1) / 3) ≤ ∑ k ∈ Finset.range R, a k := by
          refine Finset.sum_le_sum fun k _ => ?_; linarith [ha_diff k, ha0]
        have hgeom : ∑ k ∈ Finset.range R, (4 : ℝ) ^ k = ((4 : ℝ) ^ R - 1) / 3 := by
          have := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) R
          linarith
        have h2 : ∑ k ∈ Finset.range R, (u - u ^ 2 * ((4 : ℝ) ^ k - 1) / 3) =
            (R : ℝ) * u - u ^ 2 / 3 * (((4 : ℝ) ^ R - 1) / 3 - (R : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h3 : ∑ k ∈ Finset.range R, u ^ 2 * ((4 : ℝ) ^ k - 1) / 3 =
              u ^ 2 / 3 * ∑ k ∈ Finset.range R, ((4 : ℝ) ^ k - 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          rw [h3, Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have h3 : u ^ 2 / 3 * (((4 : ℝ) ^ R - 1) / 3 - (R : ℝ)) ≤ 1 / 9 * t * u := by
          dsimp [t]
          have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          nlinarith [sq_nonneg u]
        linarith
      have haR_ge : u * (1 - t / 3) ≤ a R := by
        have h := ha_diff R; rw [ha0] at h
        have : u ^ 2 * ((4 : ℝ) ^ R - 1) / 3 ≤ u * (t / 3) := by dsimp [t]; nlinarith [sq_nonneg u]
        linarith
      have haR1_ge : u * (1 - t / 3) * (1 - t) ≤ a (R + 1) := by
        rw [ha_rec R]
        have huR_le : Real.sin ((2 : ℝ) ^ R * δ) ^ 2 ≤ t := by
          have huR_eq : Real.sin ((2 : ℝ) ^ R * δ) ^ 2 = (4 : ℝ) ^ R * a R := by
            dsimp [a]; rw [inv_pow]; field_simp
          rw [huR_eq]; exact mul_le_mul_of_nonneg_left (ha_le R) h4R_pos.le
        have h1mt_nn : 0 ≤ 1 - t := by linarith
        have h1mt3_nn : 0 ≤ u * (1 - t / 3) := by nlinarith
        calc u * (1 - t / 3) * (1 - t)
            ≤ a R * (1 - t) := mul_le_mul_of_nonneg_right haR_ge h1mt_nn
          _ ≤ a R * (1 - Real.sin ((2 : ℝ) ^ R * δ) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (ha_nn R)
      have hpart_le_S : ∑ k ∈ Finset.range (R + 2), a k ≤ S :=
        Summable.sum_le_tsum (Finset.range (R + 2)) (fun k _ => ha_nn k) hs
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hpart_le_S
      have haux := ad_lower_aux ht_gt.le ht_le1
      have hmul := mul_le_mul_of_nonneg_left haux hu_nn
      rw [hL_eq]; linarith
    · -- Upper bound: S = ∑_{k < R+1} a k + ∑'_{k} a (k + R + 1)
      have hsplit := hs.sum_add_tsum_nat_add (R + 1)
      have hhead : ∑ k ∈ Finset.range (R + 1), a k ≤ ((R : ℝ) + 1) * u := by
        calc ∑ k ∈ Finset.range (R + 1), a k
            ≤ ∑ _ ∈ Finset.range (R + 1), u := Finset.sum_le_sum fun k _ => ha_le k
          _ = ((R : ℝ) + 1) * u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have htail : ∑' k : ℕ, a (k + (R + 1)) ≤ 1 / 3 * (4 : ℝ)⁻¹ ^ R := by
        have hgeom : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ (R + 1) * (4 : ℝ)⁻¹ ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_left _
        have hle : ∑' k : ℕ, a (k + (R + 1)) ≤ ∑' k : ℕ, (4 : ℝ)⁻¹ ^ (R + 1) * (4 : ℝ)⁻¹ ^ k := by
          refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff (R + 1)).mpr hs) hgeom
          dsimp [a]; rw [pow_add, mul_comm ((4 : ℝ)⁻¹ ^ k), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one ((2 : ℝ) ^ (k + (R + 1)) * δ)))
            (by positivity)
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)] at hle
        have halg : (4 : ℝ)⁻¹ ^ (R + 1) * (1 - (4 : ℝ)⁻¹)⁻¹ = 1 / 3 * (4 : ℝ)⁻¹ ^ R := by
          rw [pow_succ]; norm_num; ring
        linarith
      have h13 : 1 / 3 * (4 : ℝ)⁻¹ ^ R = u * (1 / (3 * t)) := by
        rw [hu_eq]; field_simp [show t ≠ 0 by linarith]
      have haux := ad_upper_aux ht_gt.le ht_le1
      have hmul := mul_le_mul_of_nonneg_left haux hu_nn
      change ∑ k ∈ Finset.range (R + 1), a k + ∑' k : ℕ, a (k + (R + 1)) = S at hsplit
      change S ≤ _
      rw [hL_eq]; linarith

private lemma complex_unit_edge_angle (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ δ : ℝ, ∀ m : ℕ, ‖(z ^ m - w ^ m) / 2‖ ^ 2 = Real.sin ((m : ℝ) * δ) ^ 2 := by
  let c : ℂ := w * starRingEnd ℂ z
  have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [norm_mul, Complex.norm_conj, hw, hz, mul_one]
  refine ⟨Complex.arg c / 2, fun m => ?_⟩
  have hc_eq : c = Complex.exp (Complex.arg c * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul] at h; exact h.symm
  have hw_eq : w = z * Complex.exp (Complex.arg c * Complex.I) := by
    have hz_mul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    calc w = w * (z * starRingEnd ℂ z) := by rw [hz_mul, mul_one]
      _ = z * c := by dsimp [c]; ring
      _ = z * Complex.exp (Complex.arg c * Complex.I) := congrArg (z * ·) hc_eq
  have hpow : w ^ m = z ^ m * Complex.exp ((m : ℝ) * Complex.arg c * Complex.I) := by
    rw [hw_eq, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [hpow]
  have hfac : (z ^ m - z ^ m * Complex.exp ((m : ℝ) * Complex.arg c * Complex.I)) / 2 =
      z ^ m * ((1 - Complex.exp ((m : ℝ) * Complex.arg c * Complex.I)) / 2) := by ring
  rw [hfac, norm_mul, norm_pow, hz, one_pow, one_mul, norm_div, Complex.norm_ofNat, div_pow]
  set x : ℝ := (m : ℝ) * (Complex.arg c / 2)
  have h2x : ((m : ℝ) * Complex.arg c : ℂ) = ((2 * x : ℝ) : ℂ) := by dsimp [x]; push_cast; ring
  rw [h2x, Complex.exp_mul_I]
  have hnormsq : ‖(1 : ℂ) - (Complex.cos ((2 * x : ℝ) : ℂ) + Complex.sin ((2 * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin x ^ 2 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq]
    have hre : ((1 : ℂ) - (↑(Real.cos (2 * x)) + ↑(Real.sin (2 * x)) * Complex.I)).re =
        1 - Real.cos (2 * x) := by
      rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have him : ((1 : ℂ) - (↑(Real.cos (2 * x)) + ↑(Real.sin (2 * x)) * Complex.I)).im =
        -Real.sin (2 * x) := by
      rw [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [Complex.normSq_apply, hre, him]
    have hcs := Real.sin_sq_add_cos_sq (2 * x)
    have hcos := Real.cos_two_mul x
    have hcs1 := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [hnormsq]; norm_num

private lemma summable_finset_sum_nat {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ k ∈ s, Summable (g k)) : Summable (fun r => ∑ k ∈ s, g k r) := by
  classical
  induction s using Finset.induction with
  | empty => simp [summable_zero]
  | @insert a s ha ih =>
    have hfn : (fun r => ∑ k ∈ insert a s, g k r) = fun r => g a r + ∑ k ∈ s, g k r :=
      funext fun r => Finset.sum_insert ha
    rw [hfn]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

private lemma thm3_pointwise_edge {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (i : Fin n) (x : Fin n → Bool) :
    let u := ‖(f x - f (fl x i)) / 2‖ ^ 2
    Summable (fun r : ℕ => (4 : ℝ)⁻¹ ^ r * ‖(f x ^ (2 ^ r) - f (fl x i) ^ (2 ^ r)) / 2‖ ^ 2) ∧
    5 / 9 * u + Real.negMulLog u / (2 * Real.log 2) ≤
      (∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * ‖(f x ^ (2 ^ r) - f (fl x i) ^ (2 ^ r)) / 2‖ ^ 2) ∧
    (∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * ‖(f x ^ (2 ^ r) - f (fl x i) ^ (2 ^ r)) / 2‖ ^ 2) ≤
      4 / 3 * u + Real.negMulLog u / (2 * Real.log 2) := by
  intro u
  obtain ⟨δ, hδ⟩ := complex_unit_edge_angle (f x) (f (fl x i)) (hf x) (hf (fl x i))
  have heq : ∀ r : ℕ, ‖(f x ^ (2 ^ r) - f (fl x i) ^ (2 ^ r)) / 2‖ ^ 2 = Real.sin ((2 : ℝ) ^ r * δ) ^ 2 := fun r => by
    rw [hδ (2 ^ r)]; push_cast; rfl
  have heq0 : u = Real.sin δ ^ 2 := by
    have h := heq 0; simp only [pow_zero, pow_one, one_mul] at h; exact h
  simp_rw [heq, heq0]
  exact ⟨ad_summable δ, (thm3_angle_doubling_scalar δ).1, (thm3_angle_doubling_scalar δ).2⟩

private theorem thm3_angle_doubling_complex (n : ℕ) (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    let d (g : (Fin n → Bool) → ℂ) i x := ‖(g x - g (fl x i)) / 2‖
    let ic g := ∑ i : Fin n, avg (fun x => d g i x ^ 2)
    let Jf := ∑ i : Fin n, avg (fun x => Real.negMulLog (d f i x ^ 2))
    let T := ∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * ic (f ^ (2 ^ r))
    5 / 9 * ic f + Jf / (2 * Real.log 2) ≤ T ∧
    T ≤ 4 / 3 * ic f + Jf / (2 * Real.log 2) := by
  intro d ic Jf T
  have hterm : ∀ (i : Fin n) (x : Fin n → Bool),
      Summable (fun r : ℕ => (4 : ℝ)⁻¹ ^ r * d (f ^ (2 ^ r)) i x ^ 2) ∧
      5 / 9 * d f i x ^ 2 + Real.negMulLog (d f i x ^ 2) / (2 * Real.log 2) ≤
        (∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * d (f ^ (2 ^ r)) i x ^ 2) ∧
      (∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * d (f ^ (2 ^ r)) i x ^ 2) ≤
        4 / 3 * d f i x ^ 2 + Real.negMulLog (d f i x ^ 2) / (2 * Real.log 2) :=
    fun i x => thm3_pointwise_edge f hf i x
  have hT_swap : T = ∑ i : Fin n, avg (fun x => ∑' r : ℕ, (4 : ℝ)⁻¹ ^ r * d (f ^ (2 ^ r)) i x ^ 2) := by
    dsimp only [T, ic]; unfold avg
    have hrew : (fun r : ℕ => (4 : ℝ)⁻¹ ^ r * ∑ i : Fin n, (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, d (f ^ (2 ^ r)) i x ^ 2) =
        fun r => ∑ i : Fin n, (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (4 : ℝ)⁻¹ ^ r * d (f ^ (2 ^ r)) i x ^ 2 := by
      ext r; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm ((4 : ℝ)⁻¹ ^ r), mul_assoc, Finset.mul_sum]
    rw [hrew, Summable.tsum_finsetSum (fun i _ => (summable_finset_sum_nat Finset.univ _ fun x _ => (hterm i x).1).mul_left _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun x _ => (hterm i x).1)]
  rw [hT_swap]
  constructor
  · show 5 / 9 * (∑ i : Fin n, avg (fun x => d f i x ^ 2)) +
        (∑ i : Fin n, avg (fun x => Real.negMulLog (d f i x ^ 2))) / (2 * Real.log 2) ≤ _
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← avg_const_mul, show avg (fun x => Real.negMulLog (d f i x ^ 2)) / (2 * Real.log 2) =
      (1 / (2 * Real.log 2)) * avg (fun x => Real.negMulLog (d f i x ^ 2)) by ring,
      ← avg_const_mul, ← avg_add]
    refine avg_mono fun x => ?_
    have h1 := (hterm i x).2.1
    rwa [show 1 / (2 * Real.log 2) * Real.negMulLog (d f i x ^ 2) =
      Real.negMulLog (d f i x ^ 2) / (2 * Real.log 2) by ring]
  · show _ ≤ 4 / 3 * (∑ i : Fin n, avg (fun x => d f i x ^ 2)) +
        (∑ i : Fin n, avg (fun x => Real.negMulLog (d f i x ^ 2))) / (2 * Real.log 2)
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← avg_const_mul, show avg (fun x => Real.negMulLog (d f i x ^ 2)) / (2 * Real.log 2) =
      (1 / (2 * Real.log 2)) * avg (fun x => Real.negMulLog (d f i x ^ 2)) by ring,
      ← avg_const_mul, ← avg_add]
    refine avg_mono fun x => ?_
    have h1 := (hterm i x).2.2
    rwa [show 1 / (2 * Real.log 2) * Real.negMulLog (d f i x ^ 2) =
      Real.negMulLog (d f i x ^ 2) / (2 * Real.log 2) by ring]

/-! ### Part 4: Plaquette–Fourier Dominance & Chow–Liu Spanning-Forest Lower Bound (`#199` Thm P1) -/

private lemma q_pair_eq_avg_didi {n : ℕ} (g : (Fin n → Bool) → ℝ) {i j : Fin n} (hij : i ≠ j) :
    (∑ S : Finset (Fin n) with ({i, j} : Finset (Fin n)) ⊆ S, fh g S ^ 2) =
      avg (fun x => di (di g i) j x ^ 2) := by
  rw [← parseval (di (di g i) j)]
  have hfh2 : ∀ T : Finset (Fin n), fh (di (di g i) j) T =
      if i ∈ T ∨ j ∈ T then 0 else fh g (insert i (insert j T)) := fun T => by
    rw [fh_di, fh_di]
    by_cases hj : j ∈ T
    · rw [if_pos hj, if_pos (Or.inr hj)]
    · rw [if_neg hj]
      by_cases hi : i ∈ T
      · rw [if_pos (Finset.mem_insert_of_mem hi), if_pos (Or.inl hi)]
      · have hi' : i ∉ insert j T := by simp [hij, hi]
        rw [if_neg hi', if_neg (by push Not; exact ⟨hi, hj⟩)]
  simp_rw [hfh2]
  have hsq : ∀ T : Finset (Fin n),
      (if i ∈ T ∨ j ∈ T then (0 : ℝ) else fh g (insert i (insert j T))) ^ 2 =
      if i ∉ T ∧ j ∉ T then fh g (insert i (insert j T)) ^ 2 else 0 := fun T => by
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
  simp_rw [hsq, ← Finset.sum_filter (p := fun T : Finset (Fin n) => i ∉ T ∧ j ∉ T) (s := Finset.univ)]
  symm
  refine Finset.sum_bij (fun T _ => insert i (insert j T)) ?_ ?_ ?_ ?_
  · intro T _; simp [Finset.insert_subset_iff]
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have h1 := congrArg (fun S => (S.erase i).erase j) heq
    have hi1 : i ∉ insert j T₁ := by simp [hij, hT₁.1]
    have hi2 : i ∉ insert j T₂ := by simp [hij, hT₂.1]
    simpa [Finset.erase_insert hi1, Finset.erase_insert hi2,
      Finset.erase_insert hT₁.2, Finset.erase_insert hT₂.2] using h1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] at hS
    refine ⟨(S.erase j).erase i, ?_, ?_⟩
    · simp [Finset.mem_erase, hij.symm]
    · rw [Finset.insert_comm i j, Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, hS.1⟩)]
      exact Finset.insert_erase hS.2
  · intro _ _; rfl

private lemma plaquette_dominance {n : ℕ} (f : (Fin n → Bool) → Bool) {i j : Fin n} (hij : i ≠ j) :
    let s := sgn ∘ f
    Iji f i j ≤ (∑ S : Finset (Fin n) with ({i, j} : Finset (Fin n)) ⊆ S, fh s S ^ 2) ∧
    (Monotone f → Iji f i j = ∑ S : Finset (Fin n) with ({i, j} : Finset (Fin n)) ⊆ S, fh s S ^ 2) := by
  intro s
  rw [q_pair_eq_avg_didi s hij]; unfold Iji
  have hpt : ∀ x : Fin n → Bool,
      dr (dr s i) j x ≤ di (di s i) j x ^ 2 ∧
      (Monotone f → dr (dr s i) j x = di (di s i) j x ^ 2) := by
    intro x
    let x00 := Function.update (Function.update x i false) j false
    let x01 := Function.update (Function.update x i false) j true
    let x10 := Function.update (Function.update x i true) j false
    let x11 := Function.update (Function.update x i true) j true
    have hcomm : ∀ a b : Bool,
        Function.update (Function.update x j b) i a = Function.update (Function.update x i a) j b :=
      fun a b => Function.update_comm hij.symm b a x
    have hdidi : di (di s i) j x = (s x00 - s x10 - s x01 + s x11) / 4 := by
      unfold di; rw [hcomm false false, hcomm true false, hcomm false true, hcomm true true]; ring
    have hdr_eq : dr (dr s i) j x = ((dr s i x00 - dr s i x01) ^ 2) / 4 := by
      have hdep : ∀ b : Bool, dr s i (Function.update x j b) = dr s i (Function.update (Function.update x i false) j b) := fun b => by
        unfold dr fl
        have h1 : ∀ a : Bool, Function.update (Function.update x j b) i a = Function.update (Function.update x i a) j b :=
          fun a => hcomm a b
        have hfl_u : Function.update (Function.update (Function.update x i false) j b) i
            (!(Function.update (Function.update x i false) j b i)) = Function.update (Function.update x i true) j b := by
          rw [Function.update_of_ne hij, Function.update_self, Bool.not_false, ← hcomm false b, Function.update_idem, hcomm true b]
        rw [hfl_u]
        cases hxi : x i
        · have hx_eq : Function.update x i false = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
          rw [hx_eq]
          have hfl2 : Function.update (Function.update x j b) i (!(Function.update x j b i)) =
              Function.update (Function.update x i true) j b := by
            rw [Function.update_of_ne hij, hxi, Bool.not_false, hcomm true b]
          rw [hfl2]
        · have hx_eq : Function.update x i true = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
          have hx_eq2 : Function.update x j b = Function.update (Function.update x i true) j b := by rw [hx_eq]
          have hfl2 : Function.update (Function.update x j b) i (!(Function.update x j b i)) =
              Function.update (Function.update x i false) j b := by
            rw [Function.update_of_ne hij, hxi, Bool.not_true, hcomm false b]
          rw [hfl2, hx_eq2]; ring
      have hpair : dr (dr s i) j x = ((dr s i (Function.update x j false) - dr s i (Function.update x j true)) ^ 2) / 4 := by
        rw [← di_sq_eq_dr]; unfold di; ring
      rw [hpair, hdep false, hdep true]
    have hdr00 : dr s i x00 = (s x00 - s x10) ^ 2 / 4 := by
      unfold dr fl; dsimp [x00, x10]
      have h1 : Function.update (Function.update (Function.update x i false) j false) i
          (!(Function.update (Function.update x i false) j false i)) =
          Function.update (Function.update x i true) j false := by
        rw [Function.update_of_ne hij, Function.update_self, Bool.not_false, ← hcomm false false,
          Function.update_idem, hcomm true false]
      rw [h1]
    have hdr01 : dr s i x01 = (s x01 - s x11) ^ 2 / 4 := by
      unfold dr fl; dsimp [x01, x11]
      have h1 : Function.update (Function.update (Function.update x i false) j true) i
          (!(Function.update (Function.update x i false) j true i)) =
          Function.update (Function.update x i true) j true := by
        rw [Function.update_of_ne hij, Function.update_self, Bool.not_false, ← hcomm false true,
          Function.update_idem, hcomm true true]
      rw [h1]
    rw [hdidi, hdr_eq, hdr00, hdr01]; dsimp [s]
    constructor
    · cases f x00 <;> cases f x01 <;> cases f x10 <;> cases f x11 <;> norm_num [sgn]
    · intro hmon
      have hle1 : x00 ≤ x01 := fun k => by
        dsimp [x00, x01]; by_cases hkj : k = j <;> simp [hkj]
      have hle2 : x00 ≤ x10 := fun k => by
        dsimp [x00, x10]; by_cases hkj : k = j
        · subst hkj; simp
        · by_cases hki : k = i
          · subst hki; rw [Function.update_of_ne hkj, Function.update_of_ne hkj,
              Function.update_self, Function.update_self]; exact Bool.false_le true
          · simp [hkj, hki]
      have hle3 : x01 ≤ x11 := fun k => by
        dsimp [x01, x11]; by_cases hkj : k = j
        · subst hkj; simp
        · by_cases hki : k = i
          · subst hki; rw [Function.update_of_ne hkj, Function.update_of_ne hkj,
              Function.update_self, Function.update_self]; exact Bool.false_le true
          · simp [hkj, hki]
      have hle4 : x10 ≤ x11 := fun k => by
        dsimp [x10, x11]; by_cases hkj : k = j <;> simp [hkj]
      have hm1 := hmon hle1; have hm2 := hmon hle2; have hm3 := hmon hle3; have hm4 := hmon hle4
      have htf : ¬((true : Bool) ≤ false) := fun h => by
        have h1 : (true : Bool) = false := le_antisymm h (Bool.false_le true)
        exact Bool.noConfusion h1
      cases h00 : f x00 <;> cases h01 : f x01 <;> cases h10 : f x10 <;> cases h11 : f x11 <;>
        simp_all [sgn] <;> norm_num
  exact ⟨avg_mono fun x => (hpt x).1, fun hmon => congrArg avg (funext fun x => (hpt x).2 hmon)⟩

private lemma bin_kl_mono_right {b a₁ a₂ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hba : b ≤ a₁) (ha12 : a₁ ≤ a₂) (ha2 : a₂ ≤ 1) :
    -h2 a₁ - a₁ * Real.log b - (1 - a₁) * Real.log (1 - b) ≤
      -h2 a₂ - a₂ * Real.log b - (1 - a₂) * Real.log (1 - b) := by
  let φ : ℝ → ℝ := fun u => -h2 u - u * Real.log b - (1 - u) * Real.log (1 - b)
  have hcont : ContinuousOn φ (Set.Icc b 1) := by
    have h1 : Continuous h2 := Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
    exact (((h1.neg).sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  have hd : ∀ u ∈ Set.Ioo b 1,
      HasDerivAt φ (Real.log (u / b) - Real.log ((1 - u) / (1 - b))) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hb0 hu.1
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have h1mb : 0 < 1 - b := by linarith
    have hd_1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hdh2 : HasDerivAt (fun t => -h2 t) (Real.log u - Real.log (1 - u)) u :=
      (hasDerivAt_h2_open hu0 hu.2).fun_neg.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t : ℝ => t * Real.log b) (Real.log b) u := by
      simpa using (hasDerivAt_id' u).mul_const (Real.log b)
    have hd4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - b)) (-Real.log (1 - b)) u := by
      simpa using hd_1m.mul_const (Real.log (1 - b))
    refine ((hdh2.fun_sub hd3).fun_sub hd4).congr_deriv ?_
    rw [Real.log_div hu0.ne' hb0.ne', Real.log_div h1mu.ne' h1mb.ne']; ring
  have hmono : MonotoneOn φ (Set.Icc b 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b 1) hcont
      (fun u hu => (hd u (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu; rw [interior_Icc] at hu; rw [(hd u hu).deriv]
    have h1mb : 0 < 1 - b := by linarith
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have h1 : 0 ≤ Real.log (u / b) := Real.log_nonneg ((one_le_div hb0).mpr hu.1.le)
    have h2 : Real.log ((1 - u) / (1 - b)) ≤ 0 :=
      Real.log_nonpos (div_nonneg h1mu.le h1mb.le) ((div_le_one h1mb).mpr (by linarith [hu.1]))
    linarith
  exact hmono ⟨hba, le_trans ha12 ha2⟩ ⟨le_trans hba ha12, ha2⟩ ha12

private lemma bin_kl_le_mi {x y c : ℝ}
    (hc0 : 0 ≤ c) (hcx : c ≤ x) (hcy : c ≤ y) (h1 : x + y - c ≤ 1) :
    let b := x * y
    let mi := h2 x + h2 y - Real.negMulLog c - Real.negMulLog (x - c) -
      Real.negMulLog (y - c) - Real.negMulLog (1 - x - y + c)
    0 ≤ mi ∧ -h2 c - c * Real.log b - (1 - c) * Real.log (1 - b) ≤ mi := by
  intro b mi
  have hx0 : 0 ≤ x := le_trans hc0 hcx
  have hy0 : 0 ≤ y := le_trans hc0 hcy
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  -- Prove data-processing inequality directly by Gibbs on 3 outcomes (10, 01, 00) and 4 outcomes
  let p : Fin 4 → ℝ := ![c, x - c, y - c, 1 - x - y + c]
  let q : Fin 4 → ℝ := ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)]
  have hp0 : ∀ k, 0 ≤ p k := fun k => by fin_cases k <;> simp [p] <;> linarith
  have hq0 : ∀ k, 0 ≤ q k := fun k => by fin_cases k <;> simp [q] <;> nlinarith
  have hp1 : ∑ k : Fin 4, p k = 1 := by simp [Fin.sum_univ_four, p]; ring
  have hq1 : ∑ k : Fin 4, q k = 1 := by simp [Fin.sum_univ_four, q]; ring
  have hmi_eq : mi = ∑ k : Fin 4, p k * Real.log (p k / q k) := by
    have hpt : ∀ k : Fin 4, p k * Real.log (p k / q k) =
        -Real.negMulLog (p k) - p k * Real.log (q k) := fun k => by
      rcases (hp0 k).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hqpos : 0 < q k := by
          fin_cases k <;> simp [p, q] at hpos ⊢
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
        rw [Real.log_div hpos.ne' hqpos.ne']; unfold Real.negMulLog; ring
    simp_rw [hpt]; rw [Fin.sum_univ_four]; dsimp [p, q, mi, h2]
    -- Expand log(x*y), log(x*(1-y)), etc. handling 0 terms
    have hlog_mul_zero : ∀ u v w : ℝ, (u = 0 → w = 0) → (v = 0 → w = 0) →
        0 ≤ u → 0 ≤ v → w * Real.log (u * v) = w * Real.log u + w * Real.log v := by
      intro u v w hu hv hu0 hv0
      by_cases h1' : u = 0
      · rw [hu h1']; simp
      · by_cases h2' : v = 0
        · rw [hv h2']; simp
        · rw [Real.log_mul h1' h2']; ring
    have h0' := hlog_mul_zero x y c (fun h => by linarith) (fun h => by linarith) hx0 hy0
    have h1' := hlog_mul_zero x (1 - y) (x - c) (fun h => by linarith) (fun h => by linarith) hx0 (by linarith)
    have h2' := hlog_mul_zero (1 - x) y (y - c) (fun h => by linarith) (fun h => by linarith) (by linarith) hy0
    have h3' := hlog_mul_zero (1 - x) (1 - y) (1 - x - y + c)
      (fun h => by linarith) (fun h => by linarith) (by linarith) (by linarith)
    unfold Real.negMulLog; linarith
  have hmi_nn : 0 ≤ mi := by
    rw [hmi_eq]
    have hpt : ∀ k : Fin 4, p k - q k ≤ p k * Real.log (p k / q k) := fun k => by
      rcases (hp0 k).eq_or_lt with h0 | hpos
      · rw [← h0]; simp [hq0 k]
      · have hqpos : 0 < q k := by
          fin_cases k <;> simp [p, q] at hpos ⊢ <;> exact mul_pos (by linarith) (by linarith)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        rw [Real.log_div hqpos.ne' hpos.ne'] at hmul
        rw [Real.log_div hpos.ne' hqpos.ne']
        have hrhs : p k * (q k / p k - 1) = q k - p k := by field_simp [hpos.ne']
        linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum; exact hsum
  refine ⟨hmi_nn, ?_⟩
  -- Prove d_bin(c || b) ≤ mi by Gibbs on k = 1, 2, 3
  rcases (show 0 ≤ 1 - c by linarith).eq_or_lt with h1c0 | h1cpos
  · have hc1 : c = 1 := by linarith
    have hx1' : x = 1 := by linarith
    have hy1' : y = 1 := by linarith
    have hb1' : b = 1 := by dsimp [b]; rw [hx1', hy1']; norm_num
    rw [hc1, hb1']; simp [h2]; exact hmi_nn
  · have h1bpos : 0 < 1 - b := by dsimp [b]; nlinarith
    have hgibbs : ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), p k * Real.log (p k / q k) ≥
        (1 - c) * Real.log ((1 - c) / (1 - b)) := by
      have hsp : ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), p k = 1 - c := by simp [p]
      have hsq : ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), q k = 1 - b := by simp [q, b]; ring
      have hpt : ∀ k ∈ ({1, 2, 3} : Finset (Fin 4)),
          p k - (1 - c) / (1 - b) * q k ≤
          p k * Real.log (p k / q k) - p k * Real.log ((1 - c) / (1 - b)) := by
        intro k hk
        rcases (hp0 k).eq_or_lt with h0 | hpos
        · rw [← h0]; simp; exact mul_nonneg (div_nonneg h1cpos.le h1bpos.le) (hq0 k)
        · have hqpos : 0 < q k := by
            fin_cases k <;> simp at hk <;> simp [p, q] at hpos ⊢ <;> exact mul_pos (by linarith) (by linarith)
          set r := (1 - c) / (1 - b) * q k
          have hrpos : 0 < r := mul_pos (div_pos h1cpos h1bpos) hqpos
          have hlog := Real.log_le_sub_one_of_pos (div_pos hrpos hpos)
          have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
          have hleq : Real.log (r / p k) = Real.log ((1 - c) / (1 - b)) - Real.log (p k / q k) := by
            dsimp [r]; rw [Real.log_div hrpos.ne' hpos.ne', Real.log_mul (div_pos h1cpos h1bpos).ne' hqpos.ne',
              Real.log_div hpos.ne' hqpos.ne']; ring
          rw [hleq] at hmul
          have hrhs : p k * (r / p k - 1) = r - p k := by field_simp [hpos.ne']
          linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp, hsq] at hsum
      have hcan : (1 - c) / (1 - b) * (1 - b) = 1 - c := div_mul_cancel₀ _ h1bpos.ne'
      rw [hcan, sub_self] at hsum; linarith
    have hsum4 : ∑ k : Fin 4, p k * Real.log (p k / q k) =
        c * Real.log (c / b) + ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), p k * Real.log (p k / q k) := by
      rw [Fin.sum_univ_four]; simp [p, q, b]; ring
    have hrew : -h2 c - c * Real.log b - (1 - c) * Real.log (1 - b) =
        c * Real.log (c / b) + (1 - c) * Real.log ((1 - c) / (1 - b)) := by
      unfold h2 Real.negMulLog
      rw [Real.log_div h1cpos.ne' h1bpos.ne']
      rcases hc0.eq_or_lt with rfl | hcpos
      · simp
      · have hbpos : 0 < b := mul_pos (by linarith) (by linarith)
        rw [Real.log_div hcpos.ne' hbpos.ne']; ring
    rw [hmi_eq, hsum4, hrew]; linarith

private noncomputable def marg {n : ℕ} (w : Finset (Fin n) → ℝ) (A T : Finset (Fin n)) : ℝ :=
  ∑ S : Finset (Fin n), if S ∩ A = T then w S else 0

private noncomputable def entA {n : ℕ} (w : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ T ∈ A.powerset, Real.negMulLog (marg w A T)

private lemma powerset_singleton_eq {n : ℕ} (v : Fin n) :
    ({v} : Finset (Fin n)).powerset = {∅, {v}} := by
  ext T; simp [Finset.subset_singleton_iff]

private lemma powerset_pair_eq {n : ℕ} (u v : Fin n) :
    ({u, v} : Finset (Fin n)).powerset = {∅, {u}, {v}, {u, v}} := by
  ext T; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsub
    by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T
    · right; right; right; ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hk => by simpa using hsub hk, fun hk => by rcases hk with rfl | rfl <;> assumption⟩
    · right; left; ext k; simp only [Finset.mem_singleton]
      exact ⟨fun hk => by rcases Finset.mem_insert.mp (hsub hk) with rfl | hk'; rfl; exact (h2 (Finset.mem_singleton.mp hk' ▸ hk)).elim,
        fun hk => hk ▸ h1⟩
    · right; right; left; ext k; simp only [Finset.mem_singleton]
      exact ⟨fun hk => by rcases Finset.mem_insert.mp (hsub hk) with rfl | hk'; exact (h1 hk).elim; exact Finset.mem_singleton.mp hk',
        fun hk => hk ▸ h2⟩
    · left; ext k; simp only [Finset.notMem_empty, iff_false]; intro hk
      rcases Finset.mem_insert.mp (hsub hk) with rfl | hk'
      · exact h1 hk
      · exact h2 (Finset.mem_singleton.mp hk' ▸ hk)
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma sum_powerset_eq_subtype {n : ℕ} (A : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ T ∈ A.powerset, f T = ∑ T : {T : Finset (Fin n) // T ⊆ A}, f T.1 := by
  rw [← Finset.sum_coe_sort A.powerset]
  let e : {T : Finset (Fin n) // T ∈ A.powerset} ≃ {T : Finset (Fin n) // T ⊆ A} :=
    Equiv.subtypeEquivRight fun T => Finset.mem_powerset
  exact Equiv.sum_comp e (fun T : {T : Finset (Fin n) // T ⊆ A} => f T.1)

private lemma entA_step_indep {n : ℕ} (w : Finset (Fin n) → ℝ) (hw0 : ∀ S, 0 ≤ w S)
    (hw1 : ∑ S, w S = 1) (A : Finset (Fin n)) {v : Fin n} (hv : v ∈ A) :
    entA w A - entA w (A.erase v) ≤ entA w {v} := by
  let A' := A.erase v
  let TA' := {T : Finset (Fin n) // T ⊆ A'}
  let P : Bool × Unit × TA' → ℝ := fun ⟨b, _, T⟩ =>
    marg w A (if b then insert v T.1 else T.1)
  have hP0 : ∀ t, 0 ≤ P t := fun ⟨b, _, T⟩ =>
    Finset.sum_nonneg fun S _ => by
      by_cases h : S ∩ A = (if b then insert v T.1 else T.1)
      · rw [if_pos h]; exact hw0 S
      · rw [if_neg h]
  have hbijA : ∀ (f : Finset (Fin n) → ℝ),
      ∑ T ∈ A.powerset, f T = ∑ b : Bool, ∑ T : TA', f (if b then insert v T.1 else T.1) := by
    intro f
    let e : (Bool × TA') ≃ {T : Finset (Fin n) // T ⊆ A} :=
      { toFun := fun ⟨b, T⟩ => ⟨if b then insert v T.1 else T.1, by
          cases b
          · exact T.2.trans (Finset.erase_subset v A)
          · exact Finset.insert_subset hv (T.2.trans (Finset.erase_subset v A))⟩
        invFun := fun T => (v ∈ T.1, ⟨T.1.erase v, fun k hk =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, T.2 (Finset.mem_of_mem_erase hk)⟩⟩)
        left_inv := by
          rintro ⟨b, ⟨T, hT⟩⟩; have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
          refine Prod.ext ?_ (Subtype.ext ?_)
          · cases b <;> simp [hvT]
          · cases b <;> simp [Finset.erase_insert hvT, Finset.erase_eq_of_notMem hvT]
        right_inv := by
          rintro ⟨T, hT⟩; ext k; by_cases h : v ∈ T <;> simp [h] }
    rw [sum_powerset_eq_subtype, ← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
  have hsum_marg : ∀ (B : Finset (Fin n)), ∑ T ∈ B.powerset, marg w B T = 1 := fun B => by
    unfold marg; rw [Finset.sum_comm]
    have h1 : ∀ S : Finset (Fin n), (∑ T ∈ B.powerset, if S ∩ B = T then w S else 0) = w S := fun S => by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
    simp_rw [h1]; exact hw1
  have hP1 : ∑ t : Bool × Unit × TA', P t = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_unique]
    rw [← hbijA (marg w A)]; exact hsum_marg A
  have hcd := cond_ent_drop P hP0 hP1
  have hHA : ∑ t : Bool × Unit × TA', Real.negMulLog (P t) = entA w A := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_unique]
    exact (hbijA (fun T => Real.negMulLog (marg w A T))).symm
  have hmarg_drop : ∀ T : TA', ∑ b : Bool, P (b, (), T) = marg w A' T.1 := fun T => by
    rw [Fintype.sum_bool]; dsimp [P]; unfold marg; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hvT : v ∉ T.1 := fun h => (Finset.mem_erase.mp (T.2 h)).1 rfl
    have hiff_t : S ∩ A = insert v T.1 ↔ S ∩ A' = T.1 ∧ v ∈ S := by
      constructor
      · intro h; constructor
        · ext k; simp only [Finset.mem_inter, A', Finset.mem_erase]
          constructor
          · intro ⟨hkS, hkv, hkA⟩
            have := h ▸ Finset.mem_inter.mpr ⟨hkS, hkA⟩
            exact (Finset.mem_insert.mp this).resolve_left hkv
          · intro hkT
            have h1 := h.symm ▸ Finset.mem_insert_of_mem hkT
            exact ⟨(Finset.mem_inter.mp h1).1, fun hkv => hvT (hkv ▸ hkT), (Finset.mem_inter.mp h1).2⟩
        · exact (Finset.mem_inter.mp (h.symm ▸ Finset.mem_insert_self v T.1)).1
      · intro ⟨h1, hvS⟩; ext k; simp only [Finset.mem_inter, Finset.mem_insert]
        by_cases hkv : k = v
        · subst hkv; simp [hvS, hv]
        · have := Finset.ext_iff.mp h1 k; simp [A', hkv] at this; simp [hkv, this]
    have hiff_f : S ∩ A = T.1 ↔ S ∩ A' = T.1 ∧ v ∉ S := by
      constructor
      · intro h; constructor
        · ext k; simp only [Finset.mem_inter, A', Finset.mem_erase]
          constructor
          · intro ⟨hkS, _, hkA⟩; exact h ▸ Finset.mem_inter.mpr ⟨hkS, hkA⟩
          · intro hkT; have h1 := h.symm ▸ hkT
            exact ⟨(Finset.mem_inter.mp h1).1, fun hkv => hvT (hkv ▸ hkT), (Finset.mem_inter.mp h1).2⟩
        · intro hvS; exact hvT (h ▸ Finset.mem_inter.mpr ⟨hvS, hv⟩)
      · intro ⟨h1, hvS⟩; ext k; simp only [Finset.mem_inter]
        by_cases hkv : k = v
        · subst hkv; simp [hvS, hvT]
        · have := Finset.ext_iff.mp h1 k; simp [A', hkv] at this; exact this
    by_cases hA' : S ∩ A' = T.1 <;> by_cases hvS : v ∈ S <;>
      simp [hiff_t, hiff_f, hA', hvS]
  have hHA' : ∑ yz : Unit × TA', Real.negMulLog (∑ b : Bool, P (b, yz)) = entA w A' := by
    rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp_rw [hmarg_drop]
    unfold entA; exact (sum_powerset_eq_subtype A' (fun T => Real.negMulLog (marg w A' T))).symm
  have hHv : ∑ xy : Bool × Unit, Real.negMulLog (∑ T : TA', P (xy.1, xy.2, T)) = entA w {v} := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_unique]
    have hsum_b : ∀ b : Bool, ∑ T : TA', P (b, (), T) = marg w {v} (if b then {v} else ∅) := fun b => by
      dsimp [P]; unfold marg; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h1 : (∑ T : TA', if S ∩ A = (if b then insert v T.1 else T.1) then w S else 0) =
          if (v ∈ S) = b then w S else 0 := by
        by_cases hvb : (v ∈ S) = b
        · rw [if_pos hvb]
          let T0 : TA' := ⟨S ∩ A', Finset.inter_subset_right⟩
          rw [Finset.sum_eq_single T0]
          · have heq : S ∩ A = if b then insert v T0.1 else T0.1 := by
              ext k; by_cases hkv : k = v
              · subst hkv; cases b <;> simp_all [T0, A']
              · cases b <;> simp [T0, A', hkv]
            rw [if_pos heq]
          · intro T _ hne
            have hne' : S ∩ A ≠ if b then insert v T.1 else T.1 := by
              intro heq; apply hne; ext k
              have hvT : v ∉ T.1 := fun h => (Finset.mem_erase.mp (T.2 h)).1 rfl
              by_cases hkv : k = v
              · subst hkv; simp [T0, A', hvT]
              · have := Finset.ext_iff.mp heq k; cases b <;> simp [T0, A', hkv] at this ⊢ <;> exact this.symm
            rw [if_neg hne']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [if_neg hvb]; refine Finset.sum_eq_zero fun T _ => ?_
          have hvT : v ∉ T.1 := fun h => (Finset.mem_erase.mp (T.2 h)).1 rfl
          have hne : S ∩ A ≠ if b then insert v T.1 else T.1 := by
            intro heq; have := Finset.ext_iff.mp heq v
            cases b <;> simp [hv, hvT] at this hvb <;> tauto
          rw [if_neg hne]
      rw [h1]; cases b
      · by_cases hvS : v ∈ S <;> simp [hvS]
      · by_cases hvS : v ∈ S <;> simp [hvS]
    simp_rw [hsum_b, Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
    unfold entA; rw [powerset_singleton_eq, Finset.sum_pair (Finset.empty_ne_singleton v)]; ring
  have hHU : ∑ _ : Unit, Real.negMulLog (∑ b : Bool, ∑ T : TA', P (b, (), T)) = 0 := by
    rw [Fintype.sum_unique]
    have h1 : ∑ b : Bool, ∑ T : TA', P (b, (), T) = 1 := by
      rw [← hP1, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_unique]
    rw [h1, Real.negMulLog_one]
  dsimp only at hcd; rw [hHA, hHA', hHv, hHU] at hcd; linarith

private def ins2 {n : ℕ} (u v : Fin n) (bv bu : Bool) (T : Finset (Fin n)) : Finset (Fin n) :=
  (if bv then insert v else id) ((if bu then insert u else id) T)

private lemma mem_ins2_iff {n : ℕ} {u v k : Fin n} (huv : u ≠ v) (bv bu : Bool)
    {T : Finset (Fin n)} (huT : u ∉ T) (hvT : v ∉ T) :
    (v ∈ ins2 u v bv bu T ↔ bv = true) ∧
    (u ∈ ins2 u v bv bu T ↔ bu = true) ∧
    (k ≠ v → k ≠ u → (k ∈ ins2 u v bv bu T ↔ k ∈ T)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases bv <;> cases bu <;> simp [ins2, hvT, huv.symm]
  · cases bv <;> cases bu <;> simp [ins2, huT, huv]
  · intro hkv hku; cases bv <;> cases bu <;> simp [ins2, hkv, hku]

private lemma marg_ins2_sum {n : ℕ} (w : Finset (Fin n) → ℝ) (A : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (bv bu : Bool) :
    ∑ T : {T : Finset (Fin n) // T ⊆ (A.erase v).erase u}, marg w A (ins2 u v bv bu T.1) =
      marg w {u, v} (ins2 u v bv bu ∅) := by
  let A'' := (A.erase v).erase u
  unfold marg; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : (∑ T : {T : Finset (Fin n) // T ⊆ A''}, if S ∩ A = ins2 u v bv bu T.1 then w S else 0) =
      if (v ∈ S) = bv ∧ (u ∈ S) = bu then w S else 0 := by
    by_cases hvb : (v ∈ S) = bv ∧ (u ∈ S) = bu
    · rw [if_pos hvb]
      let T0 : {T : Finset (Fin n) // T ⊆ A''} := ⟨S ∩ A'', Finset.inter_subset_right⟩
      have huT0 : u ∉ T0.1 := fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl
      have hvT0 : v ∉ T0.1 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).2)).1 rfl
      rw [Finset.sum_eq_single T0]
      · have heq : S ∩ A = ins2 u v bv bu T0.1 := by
          ext k
          have hm := mem_ins2_iff (k := k) huv bv bu huT0 hvT0
          by_cases hkv : k = v
          · subst hkv; rw [Finset.mem_inter, hm.1]; simp [hv, hvb.1]
          · by_cases hku : k = u
            · subst hku; rw [Finset.mem_inter, hm.2.1]; simp [hu, hvb.2]
            · rw [hm.2.2 hkv hku]; simp [T0, A'', hkv, hku]
        rw [if_pos heq]
      · intro T _ hne
        have hne' : S ∩ A ≠ ins2 u v bv bu T.1 := by
          intro heq; apply hne; apply Subtype.ext; ext k
          have huT : u ∉ T.1 := fun h => (Finset.mem_erase.mp (T.2 h)).1 rfl
          have hvT : v ∉ T.1 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (T.2 h))).1 rfl
          have hm := mem_ins2_iff (k := k) huv bv bu huT hvT
          by_cases hkv : k = v
          · subst hkv; simp [hvT, hvT0]
          · by_cases hku : k = u
            · subst hku; simp [huT, huT0]
            · have hk := Finset.ext_iff.mp heq k
              rw [hm.2.2 hkv hku] at hk
              simp only [Finset.mem_inter] at hk
              simp only [T0, A'', Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun h => ⟨(hk.mpr h).1, hku, hkv, (hk.mpr h).2⟩, fun ⟨h1, _, _, h2⟩ => hk.mp ⟨h1, h2⟩⟩
        rw [if_neg hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg hvb]; refine Finset.sum_eq_zero fun T _ => ?_
      have huT : u ∉ T.1 := fun h => (Finset.mem_erase.mp (T.2 h)).1 rfl
      have hvT : v ∉ T.1 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (T.2 h))).1 rfl
      have hne : S ∩ A ≠ ins2 u v bv bu T.1 := by
        intro heq
        have hm := mem_ins2_iff (k := v) huv bv bu huT hvT
        have h1 := Finset.ext_iff.mp heq v
        have h2 := Finset.ext_iff.mp heq u
        rw [Finset.mem_inter, hm.1] at h1
        rw [Finset.mem_inter, hm.2.1] at h2
        apply hvb; constructor
        · cases bv <;> simp [hv] at h1 ⊢ <;> exact h1
        · cases bu <;> simp [hu] at h2 ⊢ <;> exact h2
      rw [if_neg hne]
  rw [h1]
  have hiff : S ∩ {u, v} = ins2 u v bv bu ∅ ↔ (v ∈ S) = bv ∧ (u ∈ S) = bu := by
    have hm := mem_ins2_iff (k := v) huv bv bu (Finset.notMem_empty u) (Finset.notMem_empty v)
    constructor
    · intro heq
      have h1 := Finset.ext_iff.mp heq v; have h2 := Finset.ext_iff.mp heq u
      rw [Finset.mem_inter, hm.1] at h1; rw [Finset.mem_inter, hm.2.1] at h2
      constructor
      · cases bv <;> simp at h1 ⊢ <;> exact h1
      · cases bu <;> simp at h2 ⊢ <;> exact h2
    · intro ⟨h1, h2⟩; ext k
      have hmk := mem_ins2_iff (k := k) huv bv bu (Finset.notMem_empty u) (Finset.notMem_empty v)
      by_cases hkv : k = v
      · subst hkv; rw [Finset.mem_inter, hmk.1]; simp [h1]
      · by_cases hku : k = u
        · subst hku; rw [Finset.mem_inter, hmk.2.1]; simp [h2]
        · rw [hmk.2.2 hkv hku]; simp [hkv, hku]
  by_cases h : (v ∈ S) = bv ∧ (u ∈ S) = bu <;> simp [hiff, h]

private lemma entA_step_cond {n : ℕ} (w : Finset (Fin n) → ℝ) (hw0 : ∀ S, 0 ≤ w S)
    (hw1 : ∑ S, w S = 1) (A : Finset (Fin n)) {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    entA w A - entA w (A.erase v) ≤ entA w {u, v} - entA w {u} := by
  let A' := A.erase v
  let A'' := A'.erase u
  let TA'' := {T : Finset (Fin n) // T ⊆ A''}
  have huA' : u ∈ A' := Finset.mem_erase.mpr ⟨huv, hu⟩
  let P : Bool × Bool × TA'' → ℝ := fun ⟨bv, bu, T⟩ => marg w A (ins2 u v bv bu T.1)
  have hP0 : ∀ t, 0 ≤ P t := fun ⟨bv, bu, T⟩ =>
    Finset.sum_nonneg fun S _ => by
      by_cases h : S ∩ A = ins2 u v bv bu T.1
      · rw [if_pos h]; exact hw0 S
      · rw [if_neg h]
  have hbijA : ∀ (f : Finset (Fin n) → ℝ),
      ∑ T ∈ A.powerset, f T = ∑ bv : Bool, ∑ bu : Bool, ∑ T : TA'', f (ins2 u v bv bu T.1) := by
    intro f
    let e : (Bool × Bool × TA'') ≃ {T : Finset (Fin n) // T ⊆ A} :=
      { toFun := fun ⟨bv, bu, T⟩ => ⟨ins2 u v bv bu T.1, by
          have hsub : T.1 ⊆ A := T.2.trans ((Finset.erase_subset u A').trans (Finset.erase_subset v A))
          cases bv <;> cases bu <;> simp [ins2]
          · exact hsub
          · exact Finset.insert_subset hu hsub
          · exact Finset.insert_subset hv hsub
          · exact Finset.insert_subset hv (Finset.insert_subset hu hsub)⟩
        invFun := fun T => (v ∈ T.1, u ∈ T.1, ⟨(T.1.erase v).erase u, fun k hk =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1,
              T.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))⟩⟩⟩)
        left_inv := by
          rintro ⟨bv, bu, ⟨T, hT⟩⟩
          have huT : u ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
          have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT h))).1 rfl
          refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
          · cases bv <;> cases bu <;> simp [ins2, hvT, huv.symm]
          · cases bv <;> cases bu <;> simp [ins2, huT, huv]
          · ext k; by_cases hku : k = u <;> by_cases hkv : k = v
            · subst hku; exact (huv hkv).elim
            · subst hku; cases bv <;> cases bu <;> simp [ins2, huT, huv]
            · subst hkv; cases bv <;> cases bu <;> simp [ins2, hvT, huv.symm]
            · cases bv <;> cases bu <;> simp [ins2, hku, hkv]
        right_inv := by
          rintro ⟨T, hT⟩; ext k; by_cases h1 : v ∈ T <;> by_cases h2 : u ∈ T <;>
            simp [ins2, h1, h2, huv] }
    rw [sum_powerset_eq_subtype, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bv _ => Fintype.sum_prod_type _
  have hsum_marg : ∀ (B : Finset (Fin n)), ∑ T ∈ B.powerset, marg w B T = 1 := fun B => by
    unfold marg; rw [Finset.sum_comm]
    have h1 : ∀ S : Finset (Fin n), (∑ T ∈ B.powerset, if S ∩ B = T then w S else 0) = w S := fun S => by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
    simp_rw [h1]; exact hw1
  have hP1 : ∑ t : Bool × Bool × TA'', P t = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [← hbijA (marg w A)]; exact hsum_marg A
  have hcd := cond_ent_drop P hP0 hP1
  have hHA : ∑ t : Bool × Bool × TA'', Real.negMulLog (P t) = entA w A := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    exact (hbijA (fun T => Real.negMulLog (marg w A T))).symm
  have hHA' : ∑ yz : Bool × TA'', Real.negMulLog (∑ bv : Bool, P (bv, yz)) = entA w A' := by
    have hdrop : ∀ (bu : Bool) (T : TA''),
        ∑ bv : Bool, P (bv, bu, T) = marg w A' (if bu then insert u T.1 else T.1) := fun bu T => by
      rw [Fintype.sum_bool]; dsimp [P]; unfold marg; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hvT : v ∉ T.1 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (T.2 h))).1 rfl
      set B0 := if bu then insert u T.1 else T.1
      have hvB0 : v ∉ B0 := by cases bu <;> simp [B0, hvT, huv.symm]
      have hiff_t : S ∩ A = insert v B0 ↔ S ∩ A' = B0 ∧ v ∈ S := by
        constructor
        · intro h; constructor
          · ext k; simp only [Finset.mem_inter, A', Finset.mem_erase]
            constructor
            · intro ⟨hkS, hkv, hkA⟩; exact (Finset.mem_insert.mp (h ▸ Finset.mem_inter.mpr ⟨hkS, hkA⟩)).resolve_left hkv
            · intro hkB; have h1 := h.symm ▸ Finset.mem_insert_of_mem hkB
              exact ⟨(Finset.mem_inter.mp h1).1, fun hkv => hvB0 (hkv ▸ hkB), (Finset.mem_inter.mp h1).2⟩
          · exact (Finset.mem_inter.mp (h.symm ▸ Finset.mem_insert_self v B0)).1
        · intro ⟨h1, hvS⟩; ext k; simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hkv : k = v
          · subst hkv; simp [hvS, hv]
          · have := Finset.ext_iff.mp h1 k; simp [A', hkv] at this; simp [hkv, this]
      have hiff_f : S ∩ A = B0 ↔ S ∩ A' = B0 ∧ v ∉ S := by
        constructor
        · intro h; constructor
          · ext k; simp only [Finset.mem_inter, A', Finset.mem_erase]
            constructor
            · intro ⟨hkS, _, hkA⟩; exact h ▸ Finset.mem_inter.mpr ⟨hkS, hkA⟩
            · intro hkB; have h1 := h.symm ▸ hkB
              exact ⟨(Finset.mem_inter.mp h1).1, fun hkv => hvB0 (hkv ▸ hkB), (Finset.mem_inter.mp h1).2⟩
          · intro hvS; exact hvB0 (h ▸ Finset.mem_inter.mpr ⟨hvS, hv⟩)
        · intro ⟨h1, hvS⟩; ext k; simp only [Finset.mem_inter]
          by_cases hkv : k = v
          · subst hkv; simp [hvS, hvB0]
          · have := Finset.ext_iff.mp h1 k; simp [A', hkv] at this; exact this
      have htrue : ins2 u v true bu T.1 = insert v B0 := by cases bu <;> rfl
      have hfalse : ins2 u v false bu T.1 = B0 := by cases bu <;> rfl
      rw [htrue, hfalse]
      by_cases hA' : S ∩ A' = B0 <;> by_cases hvS : v ∈ S <;> simp [hiff_t, hiff_f, hA', hvS]
    rw [Fintype.sum_prod_type]; simp_rw [hdrop]
    let e' : (Bool × TA'') ≃ {T : Finset (Fin n) // T ⊆ A'} :=
      { toFun := fun ⟨bu, T⟩ => ⟨if bu then insert u T.1 else T.1, by
          cases bu
          · exact T.2.trans (Finset.erase_subset u A')
          · exact Finset.insert_subset huA' (T.2.trans (Finset.erase_subset u A'))⟩
        invFun := fun T => (u ∈ T.1, ⟨T.1.erase u, fun k hk =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, T.2 (Finset.mem_of_mem_erase hk)⟩⟩)
        left_inv := by
          rintro ⟨bu, ⟨T, hT⟩⟩; have huT : u ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
          refine Prod.ext ?_ (Subtype.ext ?_)
          · cases bu <;> simp [huT]
          · cases bu <;> simp [Finset.erase_insert huT, Finset.erase_eq_of_notMem huT]
        right_inv := by rintro ⟨T, hT⟩; ext k; by_cases h : u ∈ T <;> simp [h] }
    unfold entA
    rw [sum_powerset_eq_subtype, ← Equiv.sum_comp e', Fintype.sum_prod_type]; rfl
  have hHuv : ∑ xy : Bool × Bool, Real.negMulLog (∑ T : TA'', P (xy.1, xy.2, T)) = entA w {u, v} := by
    have hsum_uv : ∀ bv bu : Bool,
        ∑ T : TA'', P (bv, bu, T) = marg w {u, v} (ins2 u v bv bu ∅) :=
      fun bv bu => marg_ins2_sum w A hu hv huv bv bu
    rw [Fintype.sum_prod_type]; simp_rw [hsum_uv, Fintype.sum_bool]
    unfold entA; rw [powerset_pair_eq]
    have hne1 : (∅ : Finset (Fin n)) ∉ ({({u} : Finset (Fin n)), {v}, {u, v}} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty u).symm, (Finset.singleton_ne_empty v).symm,
        (Finset.insert_ne_empty u {v}).symm⟩
    have hne2 : ({u} : Finset (Fin n)) ∉ ({({v} : Finset (Fin n)), {u, v}} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => huv (Finset.singleton_injective h), fun h => huv ?_⟩
      have hv1 : v ∈ ({u} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      exact (Finset.mem_singleton.mp hv1).symm
    have hne3 : ({v} : Finset (Fin n)) ≠ ({u, v} : Finset (Fin n)) := fun h => huv (by
      have hu1 : u ∈ ({v} : Finset (Fin n)) := h ▸ Finset.mem_insert_self u {v}
      exact Finset.mem_singleton.mp hu1)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
    have hvu : insert v ({u} : Finset (Fin n)) = {u, v} := Finset.pair_comm v u
    have h11 : ins2 u v true true ∅ = {u, v} := by simp [ins2, hvu]
    have h10 : ins2 u v true false ∅ = {v} := by simp [ins2]
    have h01 : ins2 u v false true ∅ = {u} := by simp [ins2]
    have h00 : ins2 u v false false ∅ = ∅ := by simp [ins2]
    rw [h11, h10, h01, h00]; ring
  have hHu : ∑ bu : Bool, Real.negMulLog (∑ bv : Bool, ∑ T : TA'', P (bv, bu, T)) = entA w {u} := by
    have hsum_u : ∀ bu : Bool, ∑ bv : Bool, ∑ T : TA'', P (bv, bu, T) = marg w {u} (if bu then {u} else ∅) := fun bu => by
      have h1 : ∀ bv : Bool, ∑ T : TA'', P (bv, bu, T) = marg w {u, v} (ins2 u v bv bu ∅) :=
        fun bv => marg_ins2_sum w A hu hv huv bv bu
      simp_rw [h1, Fintype.sum_bool]; unfold marg; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hSu_iff : S ∩ {u} = (if bu then {u} else ∅) ↔ (u ∈ S) = bu := by
        constructor
        · intro heq; have hb := Finset.ext_iff.mp heq u
          cases bu <;> simp at hb ⊢ <;> exact hb
        · intro hb; ext k; by_cases hku : k = u
          · subst hku; cases bu <;> simp at hb ⊢ <;> exact hb
          · cases bu <;> simp [hku]
      have hS_uv : ∀ bv : Bool, S ∩ {u, v} = ins2 u v bv bu ∅ ↔ (v ∈ S) = bv ∧ (u ∈ S) = bu := fun bv => by
        have hm := mem_ins2_iff (k := v) huv bv bu (Finset.notMem_empty u) (Finset.notMem_empty v)
        constructor
        · intro heq
          have ha := Finset.ext_iff.mp heq v; have hb := Finset.ext_iff.mp heq u
          rw [Finset.mem_inter, hm.1] at ha; rw [Finset.mem_inter, hm.2.1] at hb
          constructor
          · cases bv <;> simp at ha ⊢ <;> exact ha
          · cases bu <;> simp at hb ⊢ <;> exact hb
        · intro ⟨ha, hb⟩; ext k
          have hmk := mem_ins2_iff (k := k) huv bv bu (Finset.notMem_empty u) (Finset.notMem_empty v)
          by_cases hkv : k = v
          · subst hkv; rw [Finset.mem_inter, hmk.1]; simp [ha]
          · by_cases hku : k = u
            · subst hku; rw [Finset.mem_inter, hmk.2.1]; simp [hb]
            · rw [hmk.2.2 hkv hku]; simp [hkv, hku]
      by_cases huS : (u ∈ S) = bu <;> by_cases hvS : v ∈ S <;>
        simp [hS_uv, hSu_iff, huS, hvS]
    simp_rw [hsum_u, Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
    unfold entA; rw [powerset_singleton_eq, Finset.sum_pair (Finset.empty_ne_singleton u)]; ring
  dsimp only at hcd; rw [hHA, hHA', hHuv, hHu] at hcd; exact hcd

private lemma entA_singleton_eq {n : ℕ} (w : Finset (Fin n) → ℝ) (hw1 : ∑ S, w S = 1) (i : Fin n) :
    entA w {i} = h2 (∑ S : Finset (Fin n) with ({i} : Finset (Fin n)) ⊆ S, w S) := by
  unfold entA; rw [powerset_singleton_eq, Finset.sum_pair (Finset.empty_ne_singleton i)]
  have ht : marg w {i} {i} = ∑ S : Finset (Fin n) with ({i} : Finset (Fin n)) ⊆ S, w S := by
    unfold marg; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hiff : S ∩ {i} = {i} ↔ ({i} : Finset (Fin n)) ⊆ S := Finset.inter_eq_right
    by_cases h : ({i} : Finset (Fin n)) ⊆ S <;> simp [hiff, h]
  have hf : marg w {i} ∅ = 1 - ∑ S : Finset (Fin n) with ({i} : Finset (Fin n)) ⊆ S, w S := by
    have hsum : marg w {i} ∅ + marg w {i} {i} = 1 := by
      rw [← hw1]; unfold marg; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · have h1 : S ∩ {i} = {i} := by ext k; simp [hi]
        simp [h1]
      · have h1 : S ∩ {i} = ∅ := by ext k; simp; intro hk heq; subst heq; exact hi hk
        simp [h1]
    linarith
  rw [ht, hf]; unfold h2; ring

private lemma entA_pair_eq {n : ℕ} (w : Finset (Fin n) → ℝ) (hw1 : ∑ S, w S = 1)
    {i j : Fin n} (hij : i ≠ j) :
    let q (X : Finset (Fin n)) := ∑ S : Finset (Fin n) with X ⊆ S, w S
    entA w {i, j} = Real.negMulLog (q {i, j}) + Real.negMulLog (q {i} - q {i, j}) +
      Real.negMulLog (q {j} - q {i, j}) + Real.negMulLog (1 - q {i} - q {j} + q {i, j}) := by
  intro q
  unfold entA; rw [powerset_pair_eq]
  have hne1 : (∅ : Finset (Fin n)) ∉ ({({i} : Finset (Fin n)), {j}, {i, j}} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm,
      (Finset.insert_ne_empty i {j}).symm⟩
  have hne2 : ({i} : Finset (Fin n)) ∉ ({({j} : Finset (Fin n)), {i, j}} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hij (Finset.singleton_injective h), fun h => hij ?_⟩
    have hj1 : j ∈ ({i} : Finset (Fin n)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    exact (Finset.mem_singleton.mp hj1).symm
  have hne3 : ({j} : Finset (Fin n)) ≠ ({i, j} : Finset (Fin n)) := fun h => hij (by
    have hi1 : i ∈ ({j} : Finset (Fin n)) := h ▸ Finset.mem_insert_self i {j}
    exact Finset.mem_singleton.mp hi1)
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
  have hiff11 : ∀ S : Finset (Fin n), S ∩ {i, j} = {i, j} ↔ i ∈ S ∧ j ∈ S := fun S => by
    rw [Finset.inter_eq_right, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hiff10 : ∀ S : Finset (Fin n), S ∩ {i, j} = {i} ↔ i ∈ S ∧ j ∉ S := fun S => by
    constructor
    · intro h
      refine ⟨(Finset.mem_inter.mp (h.symm ▸ Finset.mem_singleton_self i)).1, fun hj => hij ?_⟩
      have hj1 : j ∈ ({i} : Finset (Fin n)) :=
        h ▸ Finset.mem_inter.mpr ⟨hj, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      exact (Finset.mem_singleton.mp hj1).symm
    · intro ⟨hi, hj⟩; ext k; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hkS, rfl | rfl⟩
        · rfl
        · exact (hj hkS).elim
      · rintro rfl; exact ⟨hi, Or.inl rfl⟩
  have hiff01 : ∀ S : Finset (Fin n), S ∩ {i, j} = {j} ↔ i ∉ S ∧ j ∈ S := fun S => by
    constructor
    · intro h
      refine ⟨fun hi => hij ?_, (Finset.mem_inter.mp (h.symm ▸ Finset.mem_singleton_self j)).1⟩
      have hi1 : i ∈ ({j} : Finset (Fin n)) :=
        h ▸ Finset.mem_inter.mpr ⟨hi, Finset.mem_insert_self i {j}⟩
      exact Finset.mem_singleton.mp hi1
    · intro ⟨hi, hj⟩; ext k; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hkS, rfl | rfl⟩
        · exact (hi hkS).elim
        · rfl
      · rintro rfl; exact ⟨hj, Or.inr rfl⟩
  have hm11 : marg w {i, j} {i, j} = q {i, j} := by
    unfold marg; dsimp [q]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : ({i, j} : Finset (Fin n)) ⊆ S
    · rw [if_pos h, if_pos (Finset.inter_eq_right.mpr h)]
    · rw [if_neg h, if_neg (fun heq => h (Finset.inter_eq_right.mp heq))]
  have hm10 : marg w {i, j} {i} = q {i} - q {i, j} := by
    have hsum : marg w {i, j} {i} + marg w {i, j} {i, j} = q {i} := by
      unfold marg; dsimp [q]; rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · rw [if_neg (fun h => ((hiff10 S).mp h).2 hj), if_pos ((hiff11 S).mpr ⟨hi, hj⟩),
          if_pos (Finset.singleton_subset_iff.mpr hi), zero_add]
      · rw [if_pos ((hiff10 S).mpr ⟨hi, hj⟩), if_neg (fun h => hj ((hiff11 S).mp h).2),
          if_pos (Finset.singleton_subset_iff.mpr hi), add_zero]
      · rw [if_neg (fun h => hi ((hiff10 S).mp h).1), if_neg (fun h => hi ((hiff11 S).mp h).1),
          if_neg (fun h => hi (Finset.singleton_subset_iff.mp h)), add_zero]
      · rw [if_neg (fun h => hi ((hiff10 S).mp h).1), if_neg (fun h => hi ((hiff11 S).mp h).1),
          if_neg (fun h => hi (Finset.singleton_subset_iff.mp h)), add_zero]
    linarith
  have hm01 : marg w {i, j} {j} = q {j} - q {i, j} := by
    have hsum : marg w {i, j} {j} + marg w {i, j} {i, j} = q {j} := by
      unfold marg; dsimp [q]; rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · rw [if_neg (fun h => ((hiff01 S).mp h).1 hi), if_pos ((hiff11 S).mpr ⟨hi, hj⟩),
          if_pos (Finset.singleton_subset_iff.mpr hj), zero_add]
      · rw [if_neg (fun h => hj ((hiff01 S).mp h).2), if_neg (fun h => hj ((hiff11 S).mp h).2),
          if_neg (fun h => hj (Finset.singleton_subset_iff.mp h)), add_zero]
      · rw [if_pos ((hiff01 S).mpr ⟨hi, hj⟩), if_neg (fun h => hi ((hiff11 S).mp h).1),
          if_pos (Finset.singleton_subset_iff.mpr hj), add_zero]
      · rw [if_neg (fun h => hj ((hiff01 S).mp h).2), if_neg (fun h => hj ((hiff11 S).mp h).2),
          if_neg (fun h => hj (Finset.singleton_subset_iff.mp h)), add_zero]
    linarith
  have hm00 : marg w {i, j} ∅ = 1 - q {i} - q {j} + q {i, j} := by
    have htot : ∑ T ∈ ({i, j} : Finset (Fin n)).powerset, marg w {i, j} T = 1 := by
      unfold marg; rw [Finset.sum_comm]
      have h1 : ∀ S : Finset (Fin n),
          (∑ T ∈ ({i, j} : Finset (Fin n)).powerset, if S ∩ {i, j} = T then w S else 0) = w S := fun S => by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
      simp_rw [h1]; exact hw1
    rw [powerset_pair_eq, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3] at htot
    linarith
  rw [hm11, hm10, hm01, hm00]; ring

private lemma sum_filter_subset_le {n : ℕ} (w : Finset (Fin n) → ℝ) (hw0 : ∀ S, 0 ≤ w S)
    {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    (∑ S : Finset (Fin n) with Y ⊆ S, w S) ≤ ∑ S : Finset (Fin n) with X ⊆ S, w S := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hY : Y ⊆ S
  · rw [if_pos hY, if_pos (hXY.trans hY)]
  · rw [if_neg hY]; split_ifs
    · exact hw0 S
    · exact le_rfl

private lemma thm4_part1 (n : ℕ) (f : (Fin n → Bool) → Bool) (i j : Fin n) (hij : i ≠ j) :
    let s := sgn ∘ f
    let q (X : Finset (Fin n)) := ∑ S : Finset (Fin n) with X ⊆ S, fh s S ^ 2
    let mi := let x := q {i}; let y := q {j}; let c := q {i, j}
      h2 x + h2 y - Real.negMulLog c - Real.negMulLog (x - c) -
        Real.negMulLog (y - c) - Real.negMulLog (1 - x - y + c)
    let b := q {i} * q {j}
    let u := max (Iji f i j) b
    Iji f i j ≤ q {i, j} ∧ (Monotone f → Iji f i j = q {i, j}) ∧
    -h2 u - u * Real.log b - (1 - u) * Real.log (1 - b) ≤ mi := by
  intro s q mi b u
  let w : Finset (Fin n) → ℝ := fun S => fh s S ^ 2
  have hw0 : ∀ S, 0 ≤ w S := fun S => sq_nonneg _
  have hw1 : ∑ S : Finset (Fin n), w S = 1 := by
    rw [show ∑ S, w S = ∑ S, fh s S ^ 2 from rfl, parseval s]; simp [s, sgn_sq, avg_const]
  have hdom := plaquette_dominance f hij
  have hc0 : 0 ≤ q {i, j} := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcx : q {i, j} ≤ q {i} :=
    sum_filter_subset_le w hw0 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j}))
  have hcy : q {i, j} ≤ q {j} :=
    sum_filter_subset_le w hw0 (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have h1 : q {i} + q {j} - q {i, j} ≤ 1 := by
    rw [← hw1]; dsimp [q, w]; rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj, Finset.insert_subset_iff]
    · simp [hi, hj, Finset.insert_subset_iff]
    · simp [hi, hj, Finset.insert_subset_iff]
    · simp [hi, hj, Finset.insert_subset_iff]; exact sq_nonneg _
  have hkl := bin_kl_le_mi hc0 hcx hcy h1
  refine ⟨hdom.1, hdom.2, ?_⟩
  by_cases hPb : Iji f i j ≤ b
  · have hu_eq : u = b := max_eq_right hPb
    rw [hu_eq]
    have hz : -h2 b - b * Real.log b - (1 - b) * Real.log (1 - b) = 0 := by
      unfold h2 Real.negMulLog; ring
    rw [hz]; exact hkl.1
  · push Not at hPb
    have hu_eq : u = Iji f i j := max_eq_left hPb.le
    rw [hu_eq]
    have hx0 : 0 ≤ q {i} := le_trans hc0 hcx
    have hy0 : 0 ≤ q {j} := le_trans hc0 hcy
    have hx1 : q {i} ≤ 1 := by linarith
    have hy1 : q {j} ≤ 1 := by linarith
    have hb0 : 0 ≤ b := mul_nonneg hx0 hy0
    have hb1 : b < 1 := by
      have hle : Iji f i j ≤ 1 := le_trans hdom.1 (le_trans hcx hx1)
      linarith
    rcases hb0.eq_or_lt with hb_eq0 | hbpos
    · have h0 : q {i} = 0 ∨ q {j} = 0 := mul_eq_zero.mp hb_eq0.symm
      rcases h0 with hi0 | hj0
      · have hc0' : q {i, j} = 0 := le_antisymm (hi0 ▸ hcx) hc0
        linarith [hdom.1, Iji_nonneg f i j]
      · have hc0' : q {i, j} = 0 := le_antisymm (hj0 ▸ hcy) hc0
        linarith [hdom.1, Iji_nonneg f i j]
    · have hmono := bin_kl_mono_right hbpos hb1 hPb.le hdom.1 (le_trans hcx hx1)
      exact le_trans hmono hkl.2

private theorem thm4_plaquette_chow_liu (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let s := sgn ∘ f
    let q (X : Finset (Fin n)) := ∑ S : Finset (Fin n) with X ⊆ S, fh s S ^ 2
    let mi i j := let x := q {i}; let y := q {j}; let c := q {i, j}
      h2 x + h2 y - Real.negMulLog c - Real.negMulLog (x - c) -
        Real.negMulLog (y - c) - Real.negMulLog (1 - x - y + c)
    (∀ i j : Fin n, i ≠ j → let b := q {i} * q {j}; let u := max (Iji f i j) b
      Iji f i j ≤ q {i, j} ∧ (Monotone f → Iji f i j = q {i, j}) ∧
      -h2 u - u * Real.log b - (1 - u) * Real.log (1 - b) ≤ mi i j) ∧
    (∀ (p : Fin n → Fin n) (o : Fin n → ℕ), (∀ v, p v ≠ v → o (p v) < o v) →
      entF s + ∑ v : Fin n with p v ≠ v, mi (p v) v ≤ ∑ i : Fin n, h2 (q {i})) := by
  intro s q mi
  refine ⟨fun i j hij => thm4_part1 n f i j hij, ?_⟩
  let w : Finset (Fin n) → ℝ := fun S => fh s S ^ 2
  have hw0 : ∀ S, 0 ≤ w S := fun S => sq_nonneg _
  have hw1 : ∑ S : Finset (Fin n), w S = 1 := by
    rw [show ∑ S, w S = ∑ S, fh s S ^ 2 from rfl, parseval s]; simp [s, sgn_sq, avg_const]
  have hmarg_single : ∀ i : Fin n, entA w {i} = h2 (q {i}) := fun i => entA_singleton_eq w hw1 i
  have hmarg_pair : ∀ {i j : Fin n}, i ≠ j →
      entA w {i, j} = Real.negMulLog (q {i, j}) + Real.negMulLog (q {i} - q {i, j}) +
        Real.negMulLog (q {j} - q {i, j}) + Real.negMulLog (1 - q {i} - q {j} + q {i, j}) :=
    fun hij => entA_pair_eq w hw1 hij
  · intro p o ho
    -- Strong induction on A.card for downward-closed A : Finset (Fin n)
    have hind : ∀ (m : ℕ) (A : Finset (Fin n)), A.card = m → (∀ v ∈ A, p v ∈ A) →
        entA w A + ∑ v ∈ A with p v ≠ v, mi (p v) v ≤ ∑ i ∈ A, h2 (q {i}) := by
      intro m; induction m with
      | zero =>
        intro A hA _
        have hAe : A = ∅ := Finset.card_eq_zero.mp hA
        subst hAe; unfold entA
        have hm : marg w ∅ ∅ = 1 := by unfold marg; simp [hw1]
        simp [hm]
      | succ m ih =>
        intro A hA hclosed
        have hne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A o hne
        let A' := A.erase v
        have hA'card : A'.card = m := by rw [Finset.card_erase_of_mem hvA, hA]; omega
        have hA'closed : ∀ u ∈ A', p u ∈ A' := by
          intro u hu
          have huA : u ∈ A := Finset.mem_of_mem_erase hu
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          refine Finset.mem_erase.mpr ⟨?_, hclosed u huA⟩
          by_cases hpu : p u = u
          · rw [hpu]; exact huv
          · have hlt : o (p u) < o u := ho u hpu
            have hle : o u ≤ o v := hvmax u huA
            intro heq; rw [heq] at hlt; omega
        have hih := ih A' hA'card hA'closed
        have hsum_h2 : ∑ i ∈ A, h2 (q {i}) = h2 (q {v}) + ∑ i ∈ A', h2 (q {i}) :=
          (Finset.add_sum_erase A (fun i => h2 (q {i})) hvA).symm
        rw [hsum_h2]
        by_cases hpv : p v = v
        · have hstep := entA_step_indep w hw0 hw1 A hvA
          rw [hmarg_single v] at hstep
          have hsum_mi : (∑ u ∈ A with p u ≠ u, mi (p u) u) = ∑ u ∈ A' with p u ≠ u, mi (p u) u := by
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase _ _ hvA, if_neg (not_not.mpr hpv), zero_add]
          rw [hsum_mi]; linarith
        · have hpvA : p v ∈ A := hclosed v hvA
          have hstep := entA_step_cond w hw0 hw1 A hpvA hvA hpv
          rw [hmarg_single (p v), hmarg_pair hpv] at hstep
          have hmi_eq : entA w {p v, v} - h2 (q {p v}) = h2 (q {v}) - mi (p v) v := by
            rw [hmarg_pair hpv]; dsimp [mi]; ring
          have hsum_mi : (∑ u ∈ A with p u ≠ u, mi (p u) u) =
              mi (p v) v + ∑ u ∈ A' with p u ≠ u, mi (p u) u := by
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase _ _ hvA, if_pos hpv]
          rw [hsum_mi]
          have hstep' : entA w A - entA w A' ≤ h2 (q {v}) - mi (p v) v := by
            have := entA_step_cond w hw0 hw1 A hpvA hvA hpv
            rw [hmarg_single (p v), hmi_eq] at this; exact this
          linarith
    have huniv := hind n Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
    have hent_univ : entA w Finset.univ = entF s := by
      unfold entA entF
      have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
      rw [hpow]; refine Finset.sum_congr rfl fun T _ => congrArg Real.negMulLog ?_
      unfold marg; simp [w]
    rw [hent_univ] at huniv; exact huniv

/-! ### Part 5: Global `S^1` Booleanity Energy Identity, Variance-Squaring, & `E_mod` Squaring (`R33` Thms 1 & 2) -/

private noncomputable def avc {n : ℕ} (g : (Fin n → Bool) → ℂ) : ℂ :=
  ((2 : ℝ)⁻¹ ^ n) • ∑ x, g x

private lemma avc_re {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    (avc g).re = avg (fun x => (g x).re) := by
  unfold avc avg
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum]
  ring

private lemma avc_im {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    (avc g).im = avg (fun x => (g x).im) := by
  unfold avc avg
  rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum]
  ring

private lemma avc_add {n : ℕ} (g h : (Fin n → Bool) → ℂ) :
    avc (fun x => g x + h x) = avc g + avc h := by
  unfold avc; rw [Finset.sum_add_distrib, smul_add]

private lemma avc_const {n : ℕ} (c : ℂ) : avc (fun _ : Fin n → Bool => c) = c := by
  apply Complex.ext
  · rw [avc_re, avg_const]
  · rw [avc_im, avg_const]

private lemma avc_const_mul {n : ℕ} (c : ℂ) (g : (Fin n → Bool) → ℂ) :
    avc (fun x => c * g x) = c * avc g := by
  unfold avc; rw [← Finset.mul_sum, Complex.real_smul, Complex.real_smul]; ring

private lemma norm_avc_le {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    ‖avc g‖ ≤ avg (fun x => ‖g x‖) := by
  unfold avc avg
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ g) (by positivity)

private lemma poincare_real {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g x ^ 2) - avg g ^ 2 ≤ dirE g := by
  rw [← parseval g, dirE_eq_sum_card g]
  have hf0 : fh g ∅ = avg g := by unfold fh chi; simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hf0, add_sub_cancel_left]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
  nlinarith [sq_nonneg (fh g S)]

private lemma negMulLog_le_inv_exp {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ Real.exp (-1) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp; positivity
  · have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hxpos)
    have hmul := mul_le_mul_of_nonneg_left h hxpos.le
    rw [Real.log_div (Real.exp_pos _).ne' hxpos.ne', Real.log_exp] at hmul
    have hrhs : x * (Real.exp (-1) / x - 1) = Real.exp (-1) - x := by field_simp [hxpos.ne']
    unfold Real.negMulLog; linarith

private lemma y_log_div_add_inv_e_nn {y V : ℝ} (hy : 0 ≤ y) (hV : 0 < V) :
    0 ≤ y * Real.log (y / V) + Real.exp (-1) * V := by
  have h := negMulLog_le_inv_exp (div_nonneg hy hV.le)
  have hmul := mul_le_mul_of_nonneg_left h hV.le
  unfold Real.negMulLog at hmul
  have halg : V * (-(y / V * Real.log (y / V))) = -(y * Real.log (y / V)) := by
    field_simp [hV.ne']
  linarith

private lemma y_sq_le_log_bound {y V : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) (hV0 : 0 < V) (hV14 : V ≤ 1 / 4) :
    y ^ 2 ≤ 4 / Real.log (4 / V) * (y * Real.log (y / V) + Real.exp (-1) * V) + Real.exp 1 * V * y := by
  have h4V_gt : Real.exp 1 < 4 / V := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h16 : (16 : ℝ) ≤ 4 / V := by rw [le_div_iff₀ hV0]; linarith
    linarith
  have hlog4V : 1 < Real.log (4 / V) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h4V_gt
  have hM_nn : 0 ≤ 4 / Real.log (4 / V) := by positivity
  have hterm_nn : 0 ≤ y * Real.log (y / V) + Real.exp (-1) * V := y_log_div_add_inv_e_nn hy0 hV0
  by_cases hye : y ≤ Real.exp 1 * V
  · have h1 : y ^ 2 ≤ Real.exp 1 * V * y := by nlinarith
    have h2 : 0 ≤ 4 / Real.log (4 / V) * (y * Real.log (y / V) + Real.exp (-1) * V) := mul_nonneg hM_nn hterm_nn
    linarith
  · push Not at hye
    have hypos : 0 < y := lt_trans (mul_pos (Real.exp_pos 1) hV0) hye
    have hlogyV_gt : 1 < Real.log (y / V) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ hV0).mpr hye)
    -- Show y / log(y/V) ≤ 4 / log(4/V) via monotonicity on [e*V, 4]
    let ψ : ℝ → ℝ := fun u => u / Real.log (u / V)
    have hdψ : ∀ u ∈ Set.Icc (Real.exp 1 * V) 4,
        HasDerivAt ψ ((Real.log (u / V) - 1) / Real.log (u / V) ^ 2) u := by
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le (mul_pos (Real.exp_pos 1) hV0) hu.1
      have hlog_ge : 1 ≤ Real.log (u / V) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hV0).mpr hu.1)
      have hd_log : HasDerivAt (fun x : ℝ => Real.log (x / V)) (1 / u) u := by
        have h := ((hasDerivAt_id' u).div_const V).log (div_pos hupos hV0).ne'
        exact h.congr_deriv (by field_simp [hupos.ne', hV0.ne'])
      have hq := (hasDerivAt_id' u).fun_div hd_log (by linarith)
      exact hq.congr_deriv (by field_simp [hupos.ne'])
    have hmono : MonotoneOn ψ (Set.Icc (Real.exp 1 * V) 4) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.exp 1 * V) 4)
        (fun u hu => (hdψ u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hdψ u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
      intro u hu; have hu' := interior_subset hu; rw [(hdψ u hu').deriv]
      have hlog_ge : 1 ≤ Real.log (u / V) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hV0).mpr hu'.1)
      exact div_nonneg (by linarith) (sq_nonneg _)
    have hle := hmono ⟨hye.le, hy4⟩ ⟨by linarith [(lt_div_iff₀ hV0).mp h4V_gt], le_rfl⟩ hy4
    dsimp [ψ] at hle
    have hy2 : y ^ 2 ≤ 4 / Real.log (4 / V) * (y * Real.log (y / V)) := by
      have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hypos (by linarith : 0 < Real.log (y / V))).le
      have hlhs : y / Real.log (y / V) * (y * Real.log (y / V)) = y ^ 2 := by
        field_simp [show Real.log (y / V) ≠ 0 by linarith]
      linarith
    have hextra : 0 ≤ 4 / Real.log (4 / V) * (Real.exp (-1) * V) + Real.exp 1 * V * y := by positivity
    linarith

private lemma thm5a_coord_id {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) (i : Fin n) :
    avg (fun x => ‖(f x - f (fl x i)) / 2‖ ^ 2) =
      avg (fun x => ‖((f ^ 2) x - (f ^ 2) (fl x i)) / 2‖ ^ 2) / 4 +
      avg (fun x => ‖(f x - f (fl x i)) / 2‖ ^ 4) := by
  have hpt : ∀ x : Fin n → Bool,
      ‖(f x - f (fl x i)) / 2‖ ^ 2 =
        ‖((f ^ 2) x - (f ^ 2) (fl x i)) / 2‖ ^ 2 / 4 + ‖(f x - f (fl x i)) / 2‖ ^ 4 := fun x => by
    set z := f x; set w := f (fl x i)
    have hz : ‖z‖ = 1 := hf x; have hw : ‖w‖ = 1 := hf (fl x i)
    have hpara : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 4 := by
      have h : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
      rw [hz, hw] at h; linarith
    have hd2 : ‖((f ^ 2) x - (f ^ 2) (fl x i)) / 2‖ ^ 2 = ‖(z - w) / 2‖ ^ 2 * ‖z + w‖ ^ 2 := by
      rw [Pi.pow_apply, Pi.pow_apply, show (z ^ 2 - w ^ 2) / 2 = ((z - w) / 2) * (z + w) by ring,
        norm_mul, mul_pow]
    have hzw : ‖z + w‖ ^ 2 = 4 * (1 - ‖(z - w) / 2‖ ^ 2) := by
      rw [norm_div, Complex.norm_ofNat, div_pow]; norm_num; linarith
    rw [hd2, hzw]; ring
  rw [show avg (fun x => ‖((f ^ 2) x - (f ^ 2) (fl x i)) / 2‖ ^ 2) / 4 =
    (1 / 4 : ℝ) * avg (fun x => ‖((f ^ 2) x - (f ^ 2) (fl x i)) / 2‖ ^ 2) by ring,
    ← avg_const_mul, ← avg_add]
  exact congrArg avg (funext fun x => by rw [hpt x]; ring)

private lemma thm5b_var_lower {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    let V (g : (Fin n → Bool) → ℂ) := 1 - ‖avc g‖ ^ 2
    V f = avg (fun x => ‖f x - avc f‖ ^ 2) ∧
    4 * V f - 3 * V f ^ 2 - avg (fun x => ‖f x - avc f‖ ^ 4) ≤ V (f ^ 2) := by
  intro V
  set μ : ℂ := avc f
  have hV_eq_u : V f = avg (fun x => ‖f x - μ‖ ^ 2) := by
    have hpt : ∀ x : Fin n → Bool, ‖f x - μ‖ ^ 2 =
        1 + ‖μ‖ ^ 2 - 2 * ((f x).re * μ.re + (f x).im * μ.im) := fun x => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hf1 : Complex.normSq (f x) = 1 := by rw [Complex.normSq_eq_norm_sq, hf x]; norm_num
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hf1 ⊢; linarith
    simp_rw [hpt]; rw [avg_sub, avg_const, avg_const_mul, avg_add,
      show avg (fun x => (f x).re * μ.re) = μ.re * avg (fun x => (f x).re) by
        rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _),
      show avg (fun x => (f x).im * μ.im) = μ.im * avg (fun x => (f x).im) by
        rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _),
      ← avc_re f, ← avc_im f]
    have hμsq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    dsimp [V, μ] at hμsq ⊢; linarith
  refine ⟨hV_eq_u, ?_⟩
  let δ : (Fin n → Bool) → ℂ := fun x => f x - μ
  have havg_δ : avc δ = 0 := by
    have hre : (avc δ).re = 0 := by
      rw [avc_re]; change avg (fun x => (f x).re - μ.re) = 0
      rw [avg_sub, avg_const, ← avc_re]; exact sub_self _
    have him : (avc δ).im = 0 := by
      rw [avc_im]; change avg (fun x => (f x).im - μ.im) = 0
      rw [avg_sub, avg_const, ← avc_im]; exact sub_self _
    exact Complex.ext hre him
  have havg_f2 : avc (f ^ 2) = μ ^ 2 + avc (δ ^ 2) := by
    have hpt : f ^ 2 = fun x => μ ^ 2 + 2 * μ * δ x + (δ ^ 2) x := funext fun x => by
      simp only [Pi.pow_apply, δ]; ring
    rw [hpt, avc_add, avc_add, avc_const, avc_const_mul, havg_δ]; ring
  have hnorm_δ2 : ‖avc (δ ^ 2)‖ ≤ V f := by
    calc ‖avc (δ ^ 2)‖ ≤ avg (fun x => ‖(δ ^ 2) x‖) := norm_avc_le (δ ^ 2)
      _ = avg (fun x => ‖f x - μ‖ ^ 2) := congrArg avg (funext fun x => by simp [δ])
      _ = V f := hV_eq_u.symm
  have hcross_pt : ∀ x : Fin n → Bool,
      2 * ((starRingEnd ℂ (μ ^ 2) * (δ ^ 2) x).re) =
        (V f - ‖δ x‖ ^ 2) ^ 2 - 2 * ‖μ‖ ^ 2 * ‖δ x‖ ^ 2 := fun x => by
    set w : ℂ := starRingEnd ℂ μ * δ x
    have hw_re : 2 * w.re = V f - ‖δ x‖ ^ 2 := by
      have h1 : ‖δ x‖ ^ 2 = 1 + ‖μ‖ ^ 2 - 2 * ((f x).re * μ.re + (f x).im * μ.im) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        have hf1 : Complex.normSq (f x) = 1 := by rw [Complex.normSq_eq_norm_sq, hf x]; norm_num
        simp only [Complex.normSq_apply, δ, Complex.sub_re, Complex.sub_im] at hf1 ⊢; linarith
      have hμsq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hre : w.re = μ.re * (f x).re + μ.im * (f x).im - (μ.re ^ 2 + μ.im ^ 2) := by
        dsimp [w, δ]; simp; ring
      dsimp [V, μ] at h1 hμsq hre ⊢; linarith
    have hw_sq : starRingEnd ℂ (μ ^ 2) * (δ ^ 2) x = w ^ 2 := by
      dsimp [w]; simp only [map_pow]; ring
    have hw_norm : ‖w‖ ^ 2 = ‖μ‖ ^ 2 * ‖δ x‖ ^ 2 := by
      dsimp [w]; rw [norm_mul, Complex.norm_conj, mul_pow]
    have hre_sq : 2 * (w ^ 2).re = (2 * w.re) ^ 2 - 2 * ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re]; ring
    rw [hw_sq, hre_sq, hw_re, hw_norm]; ring
  have hcross_avg : 2 * (starRingEnd ℂ (μ ^ 2) * avc (δ ^ 2)).re =
      -2 * V f + V f ^ 2 + avg (fun x => ‖δ x‖ ^ 4) := by
    have hre : (starRingEnd ℂ (μ ^ 2) * avc (δ ^ 2)).re =
        avg (fun x => (starRingEnd ℂ (μ ^ 2) * (δ ^ 2) x).re) := by
      rw [Complex.mul_re, avc_re, avc_im, ← avg_const_mul, ← avg_const_mul, ← avg_sub]
      exact congrArg avg (funext fun x => by rw [Complex.mul_re])
    rw [hre, ← avg_const_mul]
    simp_rw [hcross_pt]
    have hexp : ∀ x, (V f - ‖δ x‖ ^ 2) ^ 2 - 2 * ‖μ‖ ^ 2 * ‖δ x‖ ^ 2 =
        V f ^ 2 - 2 * (V f + ‖μ‖ ^ 2) * ‖δ x‖ ^ 2 + ‖δ x‖ ^ 4 := fun x => by ring
    simp_rw [hexp]; rw [avg_add, avg_sub, avg_const, avg_const_mul, ← hV_eq_u]
    have hVμ : V f + ‖μ‖ ^ 2 = 1 := by dsimp [V, μ]; ring
    rw [hVμ]; ring
  have hnorm_sum : ‖μ ^ 2 + avc (δ ^ 2)‖ ^ 2 =
      ‖μ ^ 2‖ ^ 2 + 2 * (starRingEnd ℂ (μ ^ 2) * avc (δ ^ 2)).re + ‖avc (δ ^ 2)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hμ4 : ‖μ ^ 2‖ ^ 2 = (1 - V f) ^ 2 := by rw [norm_pow]; dsimp [V, μ]; ring
  have hδ2_sq : ‖avc (δ ^ 2)‖ ^ 2 ≤ V f ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (avc (δ ^ 2)), hnorm_δ2]) hnorm_δ2
  dsimp [V]; rw [havg_f2, hnorm_sum, hμ4, hcross_avg]; linarith

private lemma thm5b_var_log {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    let d (g : (Fin n → Bool) → ℂ) i x := ‖(g x - g (fl x i)) / 2‖
    let ic g := ∑ i : Fin n, avg (fun x => d g i x ^ 2)
    let V (g : (Fin n → Bool) → ℂ) := 1 - ‖avc g‖ ^ 2
    Real.negMulLog (V f) - 1 / 4 * Real.negMulLog (V (f ^ 2)) ≤ 5 * ic f := by
  intro d ic V
  set μ : ℂ := avc f
  have h5b_both := thm5b_var_lower f hf
  have hV_eq_u : V f = avg (fun x => ‖f x - μ‖ ^ 2) := h5b_both.1
  have h5b : 4 * V f - 3 * V f ^ 2 - avg (fun x => ‖f x - μ‖ ^ 4) ≤ V (f ^ 2) := h5b_both.2
  have hV_nn : 0 ≤ V f := by rw [hV_eq_u]; exact avg_nonneg fun _ => sq_nonneg _
  have hV_le1 : V f ≤ 1 := by dsimp [V]; linarith [sq_nonneg ‖avc f‖]
  have hV2_nn : 0 ≤ V (f ^ 2) := by
    have h := norm_avc_le (f ^ 2)
    have h1 : avg (fun x => ‖(f ^ 2) x‖) = 1 := by
      have : ∀ x, ‖(f ^ 2) x‖ = 1 := fun x => by simp [hf x]
      simp_rw [this]; exact avg_const 1
    rw [h1] at h
    have hsq : ‖avc (f ^ 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (avc (f ^ 2))]
    dsimp [V]; linarith
  have hV2_le1 : V (f ^ 2) ≤ 1 := by dsimp [V]; linarith [sq_nonneg ‖avc (f ^ 2)‖]
  have hV_le_ic : V f ≤ ic f := by
    have hre := poincare_real (fun x => (f x).re)
    have him := poincare_real (fun x => (f x).im)
    have hsum_sq : avg (fun x => (f x).re ^ 2) + avg (fun x => (f x).im ^ 2) = 1 := by
      rw [← avg_add]
      have h1 : ∀ x, (f x).re ^ 2 + (f x).im ^ 2 = 1 := fun x => by
        have := hf x; rw [← sq_eq_one_iff.mpr (Or.inl this), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith
      simp_rw [h1]; exact avg_const 1
    have hV_split : V f = (avg (fun x => (f x).re ^ 2) - avg (fun x => (f x).re) ^ 2) +
        (avg (fun x => (f x).im ^ 2) - avg (fun x => (f x).im) ^ 2) := by
      dsimp [V]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, avc_re, avc_im]; linarith
    have hic_split : ic f = dirE (fun x => (f x).re) + dirE (fun x => (f x).im) := by
      dsimp [ic, d]; unfold dirE; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← avg_add]; refine congrArg avg (funext fun x => ?_)
      rw [di_sq_eq_dr, di_sq_eq_dr]; unfold dr
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
    linarith
  have hV2_le_4V : V (f ^ 2) ≤ 4 * V f := by
    have hmin : V (f ^ 2) ≤ avg (fun x => ‖(f ^ 2) x - μ ^ 2‖ ^ 2) := by
      have hpt : ∀ x : Fin n → Bool, ‖(f ^ 2) x - μ ^ 2‖ ^ 2 =
          ‖(f ^ 2) x - avc (f ^ 2)‖ ^ 2 + ‖avc (f ^ 2) - μ ^ 2‖ ^ 2 +
            2 * (starRingEnd ℂ ((f ^ 2) x - avc (f ^ 2)) * (avc (f ^ 2) - μ ^ 2)).re := fun x => by
        have h1 : (f ^ 2) x - μ ^ 2 = ((f ^ 2) x - avc (f ^ 2)) + (avc (f ^ 2) - μ ^ 2) := by ring
        rw [h1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring
      have hV2_u : V (f ^ 2) = avg (fun x => ‖(f ^ 2) x - avc (f ^ 2)‖ ^ 2) := by
        have hpt2 : ∀ x, ‖(f ^ 2) x - avc (f ^ 2)‖ ^ 2 =
            1 + ‖avc (f ^ 2)‖ ^ 2 - 2 * (((f ^ 2) x).re * (avc (f ^ 2)).re + ((f ^ 2) x).im * (avc (f ^ 2)).im) := fun x => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          have hf2 : Complex.normSq ((f ^ 2) x) = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [hf x]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hf2 ⊢; linarith
        simp_rw [hpt2]; rw [avg_sub, avg_const, avg_const_mul, avg_add,
          show avg (fun x => ((f ^ 2) x).re * (avc (f ^ 2)).re) = (avc (f ^ 2)).re * avg (fun x => ((f ^ 2) x).re) by
            rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _),
          show avg (fun x => ((f ^ 2) x).im * (avc (f ^ 2)).im) = (avc (f ^ 2)).im * avg (fun x => ((f ^ 2) x).im) by
            rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _),
          ← avc_re (f ^ 2), ← avc_im (f ^ 2)]
        have hsq : ‖avc (f ^ 2)‖ ^ 2 = (avc (f ^ 2)).re ^ 2 + (avc (f ^ 2)).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        dsimp [V]; linarith
      have hzero : avg (fun x => (starRingEnd ℂ ((f ^ 2) x - avc (f ^ 2)) * (avc (f ^ 2) - μ ^ 2)).re) = 0 := by
        set c := avc (f ^ 2) - μ ^ 2
        have hrew : ∀ x, (starRingEnd ℂ ((f ^ 2) x - avc (f ^ 2)) * c).re =
            c.re * (((f ^ 2) x).re - (avc (f ^ 2)).re) + c.im * (((f ^ 2) x).im - (avc (f ^ 2)).im) := fun x => by
          rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
        simp_rw [hrew]; rw [avg_add, avg_const_mul, avg_const_mul, avg_sub, avg_sub, avg_const, avg_const,
          ← avc_re (f ^ 2), ← avc_im (f ^ 2)]; ring
      simp_rw [hpt]; rw [avg_add, avg_add, avg_const, avg_const_mul, hzero, ← hV2_u]
      linarith [sq_nonneg ‖avc (f ^ 2) - μ ^ 2‖]
    have hpt4 : ∀ x, ‖(f ^ 2) x - μ ^ 2‖ ^ 2 ≤ 4 * ‖f x - μ‖ ^ 2 := fun x => by
      have hfac : (f ^ 2) x - μ ^ 2 = (f x - μ) * (f x + μ) := by simp [Pi.pow_apply]; ring
      rw [hfac, norm_mul, mul_pow]
      have hμ_le1 : ‖μ‖ ≤ 1 := by
        calc ‖μ‖ ≤ avg (fun y => ‖f y‖) := norm_avc_le f
          _ = 1 := by simp_rw [hf]; exact avg_const 1
      have hsum_le2 : ‖f x + μ‖ ≤ 2 := (norm_add_le (f x) μ).trans (by rw [hf x]; linarith)
      have hsq4 : ‖f x + μ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (f x + μ)]
      nlinarith [sq_nonneg ‖f x - μ‖]
    calc V (f ^ 2) ≤ avg (fun x => ‖(f ^ 2) x - μ ^ 2‖ ^ 2) := hmin
      _ ≤ avg (fun x => 4 * ‖f x - μ‖ ^ 2) := avg_mono hpt4
      _ = 4 * V f := by rw [avg_const_mul, hV_eq_u]
  by_cases hV_big : 1 / 4 < V f
  · have hlog : -Real.log (V f) ≤ Real.log 4 := by
      rw [show Real.log 4 = -Real.log (1 / 4 : ℝ) by rw [one_div, Real.log_inv, neg_neg]]
      linarith [Real.log_le_log (by norm_num) hV_big.le]
    have hlog4 : Real.log 4 < 5 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hL2_nn : 0 ≤ Real.negMulLog (V (f ^ 2)) := Real.negMulLog_nonneg hV2_nn hV2_le1
    have hL1_le : Real.negMulLog (V f) ≤ 5 * V f := by unfold Real.negMulLog; nlinarith
    linarith
  · push Not at hV_big
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · rw [← hV0, Real.negMulLog_zero]
      have hL2_nn : 0 ≤ Real.negMulLog (V (f ^ 2)) := Real.negMulLog_nonneg hV2_nn hV2_le1
      have hic_nn : 0 ≤ ic f := Finset.sum_nonneg fun i _ => avg_nonneg fun _ => sq_nonneg _
      linarith
    · have hL2_ge : 1 / 4 * Real.negMulLog (V (f ^ 2)) ≥
          1 / 4 * V (f ^ 2) * (Real.log (1 / V f) - Real.log 4) := by
        rcases hV2_nn.eq_or_lt with hV20 | hV2pos
        · rw [← hV20]; simp
        · have hlog_ge : Real.log (1 / V f) - Real.log 4 ≤ Real.log (1 / V (f ^ 2)) := by
            rw [← Real.log_div (div_pos one_pos hVpos).ne' (by norm_num)]
            have heq : 1 / V f / 4 = 1 / (4 * V f) := by ring
            rw [heq]; exact Real.log_le_log (by positivity)
              (one_div_le_one_div_of_le hV2pos hV2_le_4V)
          have hrew : Real.negMulLog (V (f ^ 2)) = V (f ^ 2) * Real.log (1 / V (f ^ 2)) := by
            unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
          rw [hrew]; nlinarith
      have hlog1V_pos : 0 < Real.log (1 / V f) :=
        Real.log_pos ((one_lt_div hVpos).mpr (by linarith))
      have hdiff_step : Real.negMulLog (V f) - 1 / 4 * Real.negMulLog (V (f ^ 2)) ≤
          1 / 4 * (4 * V f - V (f ^ 2)) * Real.log (1 / V f) + 2 * Real.log 2 * V f := by
        have hrew1 : Real.negMulLog (V f) = V f * Real.log (1 / V f) := by
          unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
        rw [hrew1]; rw [hlog4] at hL2_ge; nlinarith [hV2_le_4V]
      let u : (Fin n → Bool) → ℝ := fun x => ‖f x - μ‖
      have hdirE_u : dirE u ≤ ic f := by
        unfold dirE; dsimp [ic, d]; refine Finset.sum_le_sum fun i _ => avg_mono fun x => ?_
        rw [di_sq_eq_dr]; unfold dr
        have htri : |u x - u (fl x i)| ≤ ‖f x - f (fl x i)‖ := by
          dsimp [u]
          have h := abs_norm_sub_norm_le (f x - μ) (f (fl x i) - μ)
          simpa only [sub_sub_sub_cancel_right] using h
        have hsq : (u x - u (fl x i)) ^ 2 ≤ ‖f x - f (fl x i)‖ ^ 2 := by
          rw [← sq_abs (u x - u (fl x i))]
          exact sq_le_sq' (by linarith [abs_nonneg (u x - u (fl x i)), norm_nonneg (f x - f (fl x i))]) htri
        rw [norm_div, Complex.norm_ofNat, div_pow]; norm_num; linarith
      have hlsi_u : avg (fun x => u x ^ 2 * Real.log (u x ^ 2 / V f)) ≤ 2 * ic f := by
        have hlsi := gross_lsi_negMulLog n u
        rw [← hV_eq_u] at hlsi
        have hrew : avg (fun x => u x ^ 2 * Real.log (u x ^ 2 / V f)) =
            Real.negMulLog (V f) - avg (fun x => Real.negMulLog (u x ^ 2)) := by
          have hpt : ∀ x, u x ^ 2 * Real.log (u x ^ 2 / V f) =
              -Real.negMulLog (u x ^ 2) - u x ^ 2 * Real.log (V f) := fun x => by
            rcases (sq_nonneg (u x)).eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · rw [Real.log_div hpos.ne' hVpos.ne']; unfold Real.negMulLog; ring
          simp_rw [hpt]; rw [avg_sub, show avg (fun x => -Real.negMulLog (u x ^ 2)) =
            -avg (fun x => Real.negMulLog (u x ^ 2)) by simpa using avg_const_mul (-1) (fun x => Real.negMulLog (u x ^ 2)),
            show avg (fun x => u x ^ 2 * Real.log (V f)) = Real.log (V f) * avg (fun x => u x ^ 2) by
              rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _), ← hV_eq_u]
          unfold Real.negMulLog; ring
        rw [hrew]; linarith
      have hu4_le : avg (fun x => u x ^ 4) ≤
          4 / Real.log (4 / V f) * (2 * ic f + Real.exp (-1) * V f) + Real.exp 1 * V f ^ 2 := by
        have hμ_le1 : ‖μ‖ ≤ 1 := by
          calc ‖μ‖ ≤ avg (fun y => ‖f y‖) := norm_avc_le f
            _ = 1 := by simp_rw [hf]; exact avg_const 1
        have hpt : ∀ x, u x ^ 4 ≤
            4 / Real.log (4 / V f) * (u x ^ 2 * Real.log (u x ^ 2 / V f) + Real.exp (-1) * V f) +
              Real.exp 1 * V f * u x ^ 2 := fun x => by
          have hu2 : u x ≤ 2 := (norm_sub_le (f x) μ).trans (by rw [hf x]; linarith)
          have hy4 : u x ^ 2 ≤ 4 := by nlinarith [norm_nonneg (f x - μ)]
          have h := y_sq_le_log_bound (sq_nonneg (u x)) hy4 hVpos hV_big
          rwa [show (u x ^ 2) ^ 2 = u x ^ 4 by ring] at h
        have hmono := avg_mono hpt
        rw [avg_add, avg_const_mul, avg_add, avg_const, avg_const_mul, ← hV_eq_u] at hmono
        have hlog4V_pos : 0 < Real.log (4 / V f) :=
          Real.log_pos ((one_lt_div hVpos).mpr (by linarith))
        have hM_nn : 0 ≤ 4 / Real.log (4 / V f) := by positivity
        have hstep : 4 / Real.log (4 / V f) * (avg (fun x => u x ^ 2 * Real.log (u x ^ 2 / V f)) + Real.exp (-1) * V f) ≤
            4 / Real.log (4 / V f) * (2 * ic f + Real.exp (-1) * V f) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_nn
        nlinarith
      have hlog4V_pos : 0 < Real.log (4 / V f) :=
        Real.log_pos ((one_lt_div hVpos).mpr (by linarith))
      have hrat_le1 : Real.log (1 / V f) / Real.log (4 / V f) ≤ 1 :=
        (div_le_one hlog4V_pos).mpr
          (Real.log_le_log (div_pos one_pos hVpos) (div_le_div_of_nonneg_right (by norm_num) hVpos.le))
      have hV_logV : V f * Real.log (1 / V f) ≤ Real.exp (-1) := by
        have h := negMulLog_le_inv_exp hV_nn
        have hrew : Real.negMulLog (V f) = V f * Real.log (1 / V f) := by
          unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
        linarith
      have h4V_sub : 4 * V f - V (f ^ 2) ≤ (3 + Real.exp 1) * V f ^ 2 +
          4 / Real.log (4 / V f) * (2 * ic f + Real.exp (-1) * V f) := by linarith
      have hmul_log := mul_le_mul_of_nonneg_right h4V_sub (by linarith : 0 ≤ 1 / 4 * Real.log (1 / V f))
      have he_inv_le : Real.exp (-1) ≤ 37 / 100 := by
        rw [Real.exp_neg]
        have he : (100 / 37 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 100 / 37) he
        norm_num at hinv; linarith
      have hconst1 : (3 + Real.exp 1) / 4 * (V f * Real.log (1 / V f)) ≤ 3 / 5 := by
        have h1 : (3 + Real.exp 1) / 4 * (V f * Real.log (1 / V f)) ≤ (3 + Real.exp 1) / 4 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hV_logV (by positivity)
        have h2 : (3 + Real.exp 1) / 4 * Real.exp (-1) = 3 / 4 * Real.exp (-1) + 1 / 4 := by
          have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
          linarith [show (3 + Real.exp 1) / 4 * Real.exp (-1) =
            3 / 4 * Real.exp (-1) + 1 / 4 * (Real.exp 1 * Real.exp (-1)) by ring]
        linarith
      have hic_nn : 0 ≤ ic f := le_trans hV_nn hV_le_ic
      have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
      have halg1 : ((3 + Real.exp 1) * V f ^ 2 + 4 / Real.log (4 / V f) * (2 * ic f + Real.exp (-1) * V f)) *
          (1 / 4 * Real.log (1 / V f)) =
          (3 + Real.exp 1) / 4 * (V f * Real.log (1 / V f)) * V f +
          (Real.log (1 / V f) / Real.log (4 / V f)) * (2 * ic f + Real.exp (-1) * V f) := by
        field_simp [hlog4V_pos.ne']
      rw [halg1] at hmul_log
      have hstep2 : (Real.log (1 / V f) / Real.log (4 / V f)) * (2 * ic f + Real.exp (-1) * V f) ≤
          2 * ic f + Real.exp (-1) * V f :=
        mul_le_of_le_one_left (add_nonneg (by linarith) (mul_nonneg (Real.exp_pos (-1)).le hV_nn)) hrat_le1
      have hstep3 : (3 + Real.exp 1) / 4 * (V f * Real.log (1 / V f)) * V f ≤ 3 / 5 * V f :=
        mul_le_mul_of_nonneg_right hconst1 hV_nn
      have h4 : 1 / 4 * (4 * V f - V (f ^ 2)) * Real.log (1 / V f) ≤
          2 * ic f + (3 / 5 + Real.exp (-1)) * V f := by linarith
      have h5 : (3 / 5 + Real.exp (-1) + 2 * Real.log 2) * V f ≤ 3 * ic f := by
        have hc : 3 / 5 + Real.exp (-1) + 2 * Real.log 2 ≤ 3 := by linarith
        exact (mul_le_mul_of_nonneg_right hc hV_nn).trans (by linarith)
      linarith

private lemma thm5c_coord_sq {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) (i : Fin n) :
    let d (g : (Fin n → Bool) → ℂ) i x := ‖(g x - g (fl x i)) / 2‖
    let ci g i := avg (fun x => d g i x ^ 2)
    h2 (ci f i) - 1 / 4 * h2 (ci (f ^ 2) i) ≤ 4 * ci f i + 4 * ∑ j : Fin n, avg (dr (d f i) j) := by
  intro d ci
  have h5a_i := thm5a_coord_id f hf i
  let g : (Fin n → Bool) → ℝ := d f i
  set a := ci f i; set b := ci (f ^ 2) i
  set Ei := ∑ j : Fin n, avg (dr g j)
  have hEi_eq : Ei = dirE g := by
    dsimp [Ei]; unfold dirE; refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg avg (funext fun x => (di_sq_eq_dr g j x).symm)
  have ha0 : 0 ≤ a := avg_nonneg fun _ => sq_nonneg _
  have hg_le1 : ∀ x, g x ≤ 1 := fun x => by
    dsimp [g, d]; rw [norm_div, Complex.norm_ofNat]
    have h := norm_sub_le (f x) (f (fl x i)); rw [hf x, hf (fl x i)] at h; linarith
  have ha1 : a ≤ 1 := by
    calc a = avg (fun x => g x ^ 2) := rfl
      _ ≤ avg (fun _ => (1 : ℝ)) := avg_mono fun x => by nlinarith [norm_nonneg ((f x - f (fl x i)) / 2), hg_le1 x]
      _ = 1 := avg_const 1
  have hb0 : 0 ≤ b := avg_nonneg fun _ => sq_nonneg _
  have hb_eq : 4 * a - b = 4 * avg (fun x => g x ^ 4) := by linarith [h5a_i]
  have hb_le_4a : b ≤ 4 * a := by
    have : 0 ≤ avg (fun x => g x ^ 4) := avg_nonneg fun _ => by positivity
    linarith
  have hb1 : b ≤ 1 := by
    have hpt : ∀ x, d (f ^ 2) i x ^ 2 ≤ 1 := fun x => by
      dsimp [d]; rw [norm_div, Complex.norm_ofNat]
      have h := norm_sub_le (f x ^ 2) (f (fl x i) ^ 2)
      rw [norm_pow, norm_pow, hf x, hf (fl x i)] at h
      have h1 : ‖f x ^ 2 - f (fl x i) ^ 2‖ / 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (f x ^ 2 - f (fl x i) ^ 2)]
    calc b ≤ avg (fun _ => (1 : ℝ)) := avg_mono hpt
      _ = 1 := avg_const 1
  have hEi_nn : 0 ≤ Ei := Finset.sum_nonneg fun j _ => avg_nonneg fun x => by unfold dr; positivity
  have hh2_split : h2 a - 1 / 4 * h2 b ≤ a + Real.negMulLog a - 1 / 4 * Real.negMulLog b := by
    unfold h2
    have h1 : Real.negMulLog (1 - a) ≤ a := by linarith [negMulLog_le_one_sub (by linarith : 0 ≤ 1 - a)]
    have h2' : 0 ≤ Real.negMulLog (1 - b) := Real.negMulLog_nonneg (by linarith) (by linarith)
    linarith
  by_cases ha_big : 1 / 4 < a
  · have hlog : -Real.log a ≤ Real.log 4 := by
      rw [show Real.log 4 = -Real.log (1 / 4 : ℝ) by rw [one_div, Real.log_inv, neg_neg]]
      linarith [Real.log_le_log (by norm_num) ha_big.le]
    have hlog4 : Real.log 4 < 3 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hLb_nn : 0 ≤ Real.negMulLog b := Real.negMulLog_nonneg hb0 hb1
    have hLa_le : Real.negMulLog a ≤ 3 * a := by unfold Real.negMulLog; nlinarith
    linarith
  · push Not at ha_big
    rcases ha0.eq_or_lt with ha_eq0 | hapos
    · rw [← ha_eq0] at hh2_split ⊢
      rw [Real.negMulLog_zero] at hh2_split
      have hLb_nn : 0 ≤ Real.negMulLog b := Real.negMulLog_nonneg hb0 hb1
      linarith
    · have hLb_ge : 1 / 4 * Real.negMulLog b ≥ 1 / 4 * b * (Real.log (1 / a) - Real.log 4) := by
        rcases hb0.eq_or_lt with hb_eq0 | hbpos
        · rw [← hb_eq0]; simp
        · have hlog_ge : Real.log (1 / a) - Real.log 4 ≤ Real.log (1 / b) := by
            rw [← Real.log_div (div_pos one_pos hapos).ne' (by norm_num)]
            have heq : 1 / a / 4 = 1 / (4 * a) := by ring
            rw [heq]; exact Real.log_le_log (by positivity)
              (one_div_le_one_div_of_le hbpos hb_le_4a)
          have hrew : Real.negMulLog b = b * Real.log (1 / b) := by
            unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
          rw [hrew]; nlinarith
      have hlog1a_pos : 0 < Real.log (1 / a) := Real.log_pos ((one_lt_div hapos).mpr (by linarith))
      have hstep1 : Real.negMulLog a - 1 / 4 * Real.negMulLog b ≤
          avg (fun x => g x ^ 4) * Real.log (1 / a) + Real.log 4 * a := by
        have hrew : Real.negMulLog a = a * Real.log (1 / a) := by
          unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
        have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        rw [hrew]; nlinarith [hb_eq, hb_le_4a]
      have hpt_g : ∀ x, g x ^ 4 * Real.log (1 / a) ≤
          2 * (g x ^ 2 * Real.log (g x ^ 2 / a) + Real.exp (-1) * a) + 2 * Real.exp (-1) * g x ^ 2 := by
        intro x
        set y := g x ^ 2
        have hy0 : 0 ≤ y := sq_nonneg _
        have hy1 : y ≤ 1 := by dsimp [y]; nlinarith [norm_nonneg ((f x - f (fl x i)) / 2), hg_le1 x]
        have hterm_nn : 0 ≤ y * Real.log (y / a) + Real.exp (-1) * a := y_log_div_add_inv_e_nn hy0 hapos
        have hy4 : g x ^ 4 = y ^ 2 := by dsimp [y]; ring
        rw [hy4]
        by_cases hysq : y ≤ Real.sqrt a
        · have hsq_log : Real.sqrt a * Real.log (1 / a) ≤ 2 * Real.exp (-1) := by
            have h1 := negMulLog_le_inv_exp (Real.sqrt_nonneg a)
            have hrew : Real.sqrt a * Real.log (1 / a) = 2 * Real.negMulLog (Real.sqrt a) := by
              unfold Real.negMulLog
              rw [one_div, Real.log_inv, Real.log_sqrt hapos.le]; ring
            linarith
          have h1 : y ^ 2 * Real.log (1 / a) ≤ 2 * Real.exp (-1) * y := by
            calc y ^ 2 * Real.log (1 / a) = y * (y * Real.log (1 / a)) := by ring
              _ ≤ y * (Real.sqrt a * Real.log (1 / a)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hysq hlog1a_pos.le) hy0
              _ ≤ y * (2 * Real.exp (-1)) := mul_le_mul_of_nonneg_left hsq_log hy0
              _ = 2 * Real.exp (-1) * y := by ring
          linarith
        · push Not at hysq
          have hlog_ge : 1 / 2 * Real.log (1 / a) ≤ Real.log (y / a) := by
            have hdiv_ge : 1 / Real.sqrt a ≤ y / a := by
              rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hapos) hapos, one_mul]
              calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt hapos.le).symm
                _ ≤ y * Real.sqrt a := mul_le_mul_of_nonneg_right hysq.le (Real.sqrt_nonneg a)
            have h1 : Real.log (1 / Real.sqrt a) ≤ Real.log (y / a) :=
              Real.log_le_log (by positivity) hdiv_ge
            have h2' : Real.log (1 / Real.sqrt a) = 1 / 2 * Real.log (1 / a) := by
              rw [one_div (Real.sqrt a), one_div a, Real.log_inv, Real.log_inv, Real.log_sqrt hapos.le]; ring
            linarith
          have h1 : y ^ 2 * Real.log (1 / a) ≤ 2 * (y * Real.log (y / a)) := by
            calc y ^ 2 * Real.log (1 / a) ≤ y * Real.log (1 / a) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) hlog1a_pos.le
              _ = 2 * (y * (1 / 2 * Real.log (1 / a))) := by ring
              _ ≤ 2 * (y * Real.log (y / a)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ge hy0) (by norm_num)
          have hextra : 0 ≤ 2 * (Real.exp (-1) * a) + 2 * Real.exp (-1) * y := by positivity
          linarith
      have hlsi_g : avg (fun x => g x ^ 2 * Real.log (g x ^ 2 / a)) ≤ 2 * Ei := by
        have hlsi := gross_lsi_negMulLog n g
        rw [← hEi_eq] at hlsi
        have hrew : avg (fun x => g x ^ 2 * Real.log (g x ^ 2 / a)) =
            Real.negMulLog a - avg (fun x => Real.negMulLog (g x ^ 2)) := by
          have hpt : ∀ x, g x ^ 2 * Real.log (g x ^ 2 / a) =
              -Real.negMulLog (g x ^ 2) - g x ^ 2 * Real.log a := fun x => by
            rcases (sq_nonneg (g x)).eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · rw [Real.log_div hpos.ne' hapos.ne']; unfold Real.negMulLog; ring
          simp_rw [hpt]; rw [avg_sub, show avg (fun x => -Real.negMulLog (g x ^ 2)) =
            -avg (fun x => Real.negMulLog (g x ^ 2)) by simpa using avg_const_mul (-1) (fun x => Real.negMulLog (g x ^ 2)),
            show avg (fun x => g x ^ 2 * Real.log a) = Real.log a * a by
              rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _)]
          unfold Real.negMulLog; ring
        rw [hrew]; linarith
      have havg_g4 : avg (fun x => g x ^ 4) * Real.log (1 / a) ≤ 4 * Ei + 4 * Real.exp (-1) * a := by
        have hmono := avg_mono hpt_g
        have hlhs : avg (fun x => g x ^ 4 * Real.log (1 / a)) = avg (fun x => g x ^ 4) * Real.log (1 / a) := by
          rw [mul_comm, ← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _)
        rw [hlhs, avg_add, avg_const_mul, avg_add, avg_const, avg_const_mul] at hmono
        change avg (fun x => g x ^ 4) * Real.log (1 / a) ≤
          2 * (avg (fun x => g x ^ 2 * Real.log (g x ^ 2 / a)) + Real.exp (-1) * a) + 2 * Real.exp (-1) * a at hmono
        linarith
      have hconst : 1 + Real.log 4 + 4 * Real.exp (-1) ≤ 4 := by
        have hlog4 : Real.log 4 < 14 / 10 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        have he_inv : Real.exp (-1) < 37 / 100 := by
          rw [Real.exp_neg]
          have he : (100 / 37 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 100 / 37) he
          norm_num at hinv; linarith
        linarith
      nlinarith

private theorem thm5_s1_squaring (n : ℕ) (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    let d (g : (Fin n → Bool) → ℂ) i x := ‖(g x - g (fl x i)) / 2‖
    let ci g i := avg (fun x => d g i x ^ 2)
    let ic g := ∑ i : Fin n, ci g i
    let V (g : (Fin n → Bool) → ℂ) := 1 - ‖avc g‖ ^ 2
    ic f = ic (f ^ 2) / 4 + ∑ i : Fin n, avg (fun x => d f i x ^ 4) ∧
    4 * V f - 3 * V f ^ 2 - avg (fun x => ‖f x - avc f‖ ^ 4) ≤ V (f ^ 2) ∧
    ∀ α : ℝ, 1 / 4 ≤ α →
      Real.negMulLog (V f) - α * Real.negMulLog (V (f ^ 2)) ≤ 5 * ic f ∧
      (∑ i : Fin n, h2 (ci f i)) - α * ∑ i : Fin n, h2 (ci (f ^ 2) i) ≤
        4 * ic f + 4 * ∑ i : Fin n, ∑ j : Fin n, avg (dr (d f i) j) := by
  intro d ci ic V
  have h5a : ic f = ic (f ^ 2) / 4 + ∑ i : Fin n, avg (fun x => d f i x ^ 4) := by
    dsimp [ic, ci, d]; simp_rw [thm5a_coord_id f hf]; rw [Finset.sum_add_distrib, ← Finset.sum_div]; rfl
  have h5b : 4 * V f - 3 * V f ^ 2 - avg (fun x => ‖f x - avc f‖ ^ 4) ≤ V (f ^ 2) :=
    (thm5b_var_lower f hf).2
  have h5b_q : Real.negMulLog (V f) - 1 / 4 * Real.negMulLog (V (f ^ 2)) ≤ 5 * ic f :=
    thm5b_var_log f hf
  have h5c_q : (∑ i : Fin n, h2 (ci f i)) - 1 / 4 * ∑ i : Fin n, h2 (ci (f ^ 2) i) ≤
      4 * ic f + 4 * ∑ i : Fin n, ∑ j : Fin n, avg (dr (d f i) j) := by
    dsimp [ic]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => thm5c_coord_sq f hf i
  have hV2_nn : 0 ≤ V (f ^ 2) := by
    have h := norm_avc_le (f ^ 2)
    have h1 : avg (fun x => ‖(f ^ 2) x‖) = 1 := by
      have : ∀ x, ‖(f ^ 2) x‖ = 1 := fun x => by simp [hf x]
      simp_rw [this]; exact avg_const 1
    rw [h1] at h
    have hsq : ‖avc (f ^ 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (avc (f ^ 2))]
    dsimp [V]; linarith
  have hV2_le1 : V (f ^ 2) ≤ 1 := by dsimp [V]; linarith [sq_nonneg ‖avc (f ^ 2)‖]
  have hL2_nn : 0 ≤ Real.negMulLog (V (f ^ 2)) := Real.negMulLog_nonneg hV2_nn hV2_le1
  have hh2_sum_nn : 0 ≤ ∑ i : Fin n, h2 (ci (f ^ 2) i) := by
    refine Finset.sum_nonneg fun i _ => h2_nonneg (avg_nonneg fun _ => sq_nonneg _) ?_
    have hpt : ∀ x, d (f ^ 2) i x ^ 2 ≤ 1 := fun x => by
      dsimp [d]; rw [norm_div, Complex.norm_ofNat]
      have h := norm_sub_le (f x ^ 2) (f (fl x i) ^ 2)
      rw [norm_pow, norm_pow, hf x, hf (fl x i)] at h
      nlinarith [norm_nonneg (f x ^ 2 - f (fl x i) ^ 2)]
    calc ci (f ^ 2) i ≤ avg (fun _ => (1 : ℝ)) := avg_mono hpt
      _ = 1 := avg_const 1
  refine ⟨h5a, h5b, fun α hα => ⟨by nlinarith, by nlinarith⟩⟩

end OMA.FEIR27H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R27.H1 := by
  refine ⟨fun δ => OMA.FEIR27H1.thm3_angle_doubling_scalar δ, fun n => ⟨fun f => ?_, fun f hf => ?_⟩⟩
  · have h1 := fun τ (h0 : 0 < τ) (h1 : τ ≤ 1) => OMA.FEIR27H1.thm1_light_epiv_fei n f h0 h1
    have h2a := OMA.FEIR27H1.thm2a_marginal_concavity n f
    have h2b := OMA.FEIR27H1.thm2b_cesaro_han n f
    have h4 := OMA.FEIR27H1.thm4_plaquette_chow_liu n f
    exact ⟨h1, h2a, h2b.1, h2b.2, h4.1, h4.2⟩
  · have hpow2 : ∀ (u : (Fin n → Bool) → ℝ), u ^ 2 = fun x => u x ^ 2 :=
      fun u => funext fun x => Pi.pow_apply u 2 x
    have hpow4 : ∀ (u : (Fin n → Bool) → ℝ), u ^ 4 = fun x => u x ^ 4 :=
      fun u => funext fun x => Pi.pow_apply u 4 x
    have h3 := OMA.FEIR27H1.thm3_angle_doubling_complex n f hf
    have h5 := OMA.FEIR27H1.thm5_s1_squaring n f hf
    simp only [Set.mem_Icc, Function.comp_def, hpow2, hpow4]
    exact ⟨h3, h5.1, h5.2.1, h5.2.2⟩
