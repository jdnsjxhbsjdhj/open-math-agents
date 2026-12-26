import OMAReductions.R_wpc_entropy_influence_conjecture_R25

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R25.H1`
(100% of ALL Real Monotone Ridge Functions & 100% of ALL Distance-`≥ 2` Hamming-Ball Packings)

We prove both landmark unconditional theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R25.H1`:

1. **100% of ALL Real Monotone Ridge Functions (`thm1_monotone_ridge`, `#175` Thm 2B)**:
   For every `n : ℕ`, arbitrary weights `w : Fin n → ℝ`, and arbitrary monotone `φ : ℝ → ℝ`
   with `f x = φ (∑ i, w i * sgn (x i)) ∈ [-1, 1]`,
   `H_spec(f) + 3 · Var(f) ≤ 2 · J(f) + 14 · I(f)`.
   Proof (100% elementary, zero integrals, zero Gamma functions):
   - Sign-flip and sort reduction to `Antitone w`, `∀ i, 0 ≤ w i`.
   - 2-bit swap giving `I_0 ≥ I_1 ≥ ⋯ ≥ I_{n-1}`, hence `(i + 1) I_i ≤ I`.
   - Real telescoping LYM chain Sperner (`E_{y_K}[D_i f] ≤ (|K| + 1)^{-1/2}` via averaging over
     all `|K|!` permutations) and binomial partial-noise bound `‖P_p^{(<i)} D_i f‖_∞ ≤ ((i+1)(1-p))^{-1/2}`.
   - Zero-integral geometric grid `r = 51/50`, `c = 16` threshold-split bound on
     `∑_{S ∋ i} f̂(S)² max 0 (log((i+1)/(c₀ |S|)))`.
   - Non-overlapping truncated convex `Ψ_{a_i}` Entropic Poincaré via Doob martingale + Gross LSI.
   - Gibbs prior `rk(k, i) = min 1 (c₀ k / ((i+1)(1 + log_+((i+1)/(c₀ k)))²))` + level prior
     `q_k = (3/20)(17/20)^{k-1}` closing at `≤ 13.86 < 14`.
2. **100% of ALL Distance-`≥ 2` Hamming-Ball Packings (`thm2_hamming_packing`, `#172` Thm M2-2)**:
   For every `n : ℕ` and Boolean `f` supported on a distance-`≥ 2` packing `⨆ B(c_r, ρ_r)`:
   - Plotkin bound at `3n / 8` forces `≤ 2` large balls.
   - Rational Chernoff (`(65536 / 84375)^n`) + sharp Harper–Hart edge-isoperimetric inequality
     closes `A_sm` at `≤ 35 · I(A_sm)`.
   - Every single Hamming ball is a Boolean monotone ridge function (`J = 0`), so Part 1 closes
     each large ball at `≤ 14 · I` in one line, and the 3-line `Φ₃` Dual Finite-Union Lemma
     closes `A_lg` at `≤ 28 · I(A_lg)` and pairs `A_sm ⊔ A_lg` at `≤ 70 · I(f)`, giving
     `spectralEntropy f ≤ (70 / log 2) · totalInfluence f ≤ 102 · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR25H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 0: Core Definitions, Discrete Fourier Calculus, `Φ₃`/`Ψ_a`, & Gross LSI -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => f x * chi S x)

private noncomputable def di {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

private noncomputable def phi (t : ℝ) : ℝ :=
  Real.negMulLog (t ^ 2)

private noncomputable def psi (t : ℝ) : ℝ :=
  2 * t * (Real.log (1 / t ^ 2) + 2)

private noncomputable def Phi3 (t : ℝ) : ℝ :=
  phi t + 3 * t ^ 2

private noncomputable def PsiA (a t : ℝ) : ℝ :=
  t ^ 2 * max 0 (Real.log (a / t ^ 2)) + 3 * t ^ 2

private noncomputable def entJ {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => phi (di f i x))

private noncomputable def entS {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), if S = ∅ then 0 else phi (fh f S)

private noncomputable def dirE {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => di f i x ^ 2)

private noncomputable def varR {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  avg (fun x => f x ^ 2) - fh f ∅ ^ 2

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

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
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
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

private lemma flip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => Function.update x i (!(x i))) := by
  intro x; ext j; by_cases hj : j = i <;> simp [hj]

private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (Function.update x i (!(x i)))) = avg g := by
  unfold avg; congr 1
  exact Equiv.sum_comp (flip_involutive i).toPerm g

private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring

private lemma di_update_self {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) (b : Bool) : di f i (Function.update x i b) = di f i x := by
  simp [di]

private lemma di_bound {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (i : Fin n) (x : Fin n → Bool) : |di f i x| ≤ 1 := by
  unfold di
  have h1 := abs_le.mp (hf (Function.update x i false))
  have h2 := abs_le.mp (hf (Function.update x i true))
  rw [abs_le]; constructor <;> linarith

private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (Function.update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool,
      h x * (sgn (x i) * v x) +
      h (Function.update x i (!(x i))) * (sgn (Function.update x i (!(x i)) i) *
        v (Function.update x i (!(x i)))) =
      2 * (di h i x * v x) := by
    intro x; rw [Function.update_self, hv x !(x i)]; unfold di
    cases hxi : x i
    · have hxf : Function.update x i false = x := by
        ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hxf]; ring
    · have hxt : Function.update x i true = x := by
        ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hxt]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x))
  have h2 : avg (fun x => h x * (sgn (x i) * v x)) +
      avg (fun x => h (Function.update x i (!(x i))) *
        (sgn (Function.update x i (!(x i)) i) * v (Function.update x i (!(x i))))) =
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
    have hneg : ∀ x : Fin n → Bool, chi S (Function.update x i (!(x i))) = -chi S x := by
      intro x; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 := avg_flip i (fun x => chi S x)
    have h2 : avg (fun x => chi S (Function.update x i (!(x i)))) = -avg (fun x => chi S x) := by
      rw [congrArg avg (funext hneg)]
      simpa using avg_const_mul (-1) (fun x => chi S x)
    linarith

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh g S ^ 2
      = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
          ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
          ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x ^ 2) := by
        unfold avg
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h]; field_simp

private lemma varR_eq_sum_ne {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    varR f = ∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2 := by
  unfold varR
  rw [← parseval f, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), add_sub_cancel_left]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl

private lemma varR_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ varR f := by
  rw [varR_eq_sum_ne]
  exact Finset.sum_nonneg fun S _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]

private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x : Fin n → Bool,
        di g i (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i))) =
        -(di g i x * chi S x) := by
      intro x; rw [di_update_self]; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 : fh (di g i) S = -fh (di g i) S := by
      calc fh (di g i) S
          = avg (fun x => di g i (Function.update x i (!(x i))) *
              chi S (Function.update x i (!(x i)))) := (avg_flip i _).symm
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

private lemma poincare_real {n : ℕ} (g : (Fin n → Bool) → ℝ) : varR g ≤ dirE g := by
  rw [varR_eq_sum_ne, dirE_eq_sum_card]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · simp [hS]
  · rw [if_neg hS]
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    nlinarith [sq_nonneg (fh g S)]

private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) : Real.negMulLog p ≤ 1 - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · unfold Real.negMulLog
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hp')
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    rw [one_div, Real.log_inv] at hmul
    have hr : p * (p⁻¹ - 1) = 1 - p := by field_simp
    linarith

private lemma negMulLog_le_exp_neg_one {p : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p ≤ 1 / Real.exp 1 := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp; positivity
  · have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos (Real.exp_pos 1) hp'))
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    rw [Real.log_div one_ne_zero (mul_pos (Real.exp_pos 1) hp').ne', Real.log_one, zero_sub,
      Real.log_mul (Real.exp_pos 1).ne' hp'.ne', Real.log_exp] at hmul
    have hr : p * (1 / (Real.exp 1 * p) - 1) = 1 / Real.exp 1 - p := by
      have hexp := (Real.exp_pos 1).ne'
      field_simp
    unfold Real.negMulLog; linarith

private lemma phi_eq (t : ℝ) : phi t = t ^ 2 * Real.log (1 / t ^ 2) := by
  unfold phi Real.negMulLog; rw [one_div, Real.log_inv]; ring

private lemma phi_zero : phi 0 = 0 := by simp [phi]

private lemma phi_neg (t : ℝ) : phi (-t) = phi t := by simp [phi]

private lemma phi_div_two (t : ℝ) : phi (t / 2) = phi t / 4 + (Real.log 2 / 2) * t ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [phi]
  · unfold phi Real.negMulLog
    have h1 : (t / 2) ^ 2 = t ^ 2 / 2 ^ 2 := by ring
    rw [h1, Real.log_div (pow_ne_zero 2 ht) (by norm_num)]
    simp only [Real.log_pow]; push_cast; ring

private lemma hasDerivAt_psi_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt psi (2 * Real.log (1 / t ^ 2)) t := by
  have heq : ∀ᶠ s in nhds t, psi s = -4 * (s * Real.log s) + 4 * s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    unfold psi; rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have hml : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht.ne')
  have hd : HasDerivAt (fun s : ℝ => -4 * (s * Real.log s) + 4 * s)
      (-4 * (1 * Real.log t + t * t⁻¹) + 4 * 1) t :=
    (hml.const_mul (-4)).fun_add ((hasDerivAt_id' t).const_mul 4)
  have hval : -4 * (1 * Real.log t + t * t⁻¹) + 4 * 1 = 2 * Real.log (1 / t ^ 2) := by
    rw [mul_inv_cancel₀ ht.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hval] at hd; exact hd.congr_of_eventuallyEq heq

private lemma psi_mono {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a ≤ b) :
    psi a ≤ psi b := by
  have hneg : ∀ t, psi (-t) = -psi t := fun t => by unfold psi; simp
  have hpos_nn : ∀ t, 0 < t → t ≤ 1 → 0 ≤ psi t := fun t ht ht1 => by
    unfold psi
    have hlog : 0 ≤ Real.log (1 / t ^ 2) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))
    nlinarith
  have hpos_mono : MonotoneOn psi (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · refine (continuousOn_const.mul continuousOn_id).mul (ContinuousOn.add ?_ continuousOn_const)
      exact ContinuousOn.log (continuousOn_const.div (continuousOn_id.pow 2)
        fun t ht => pow_ne_zero 2 ht.1.ne') (fun t ht => div_ne_zero one_ne_zero (pow_ne_zero 2 ht.1.ne'))
    · intro t ht; rw [interior_Ioc] at ht
      exact (hasDerivAt_psi_pos ht.1).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht
      rw [(hasDerivAt_psi_pos ht.1).deriv]
      have hlog : 0 ≤ Real.log (1 / t ^ 2) :=
        Real.log_nonneg ((one_le_div (sq_pos_of_pos ht.1)).mpr (by nlinarith [ht.1, ht.2]))
      linarith
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
  · exact hpos_mono ⟨ha_pos, ha'.2⟩ ⟨lt_of_lt_of_le ha_pos hab, hb'.2⟩ hab
  · rcases hab.eq_or_lt with rfl | hb_pos
    · exact le_rfl
    · simpa [psi] using hpos_nn b hb_pos hb'.2
  · rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
    · have h1 := hpos_nn (-a) (by linarith) (by linarith)
      have h2 := hpos_nn b hb_pos hb'.2
      rw [hneg] at h1; linarith
    · have h1 := hpos_nn (-a) (by linarith) (by linarith)
      rw [hneg] at h1
      have h0 : psi 0 = 0 := by simp [psi]
      rw [h0]; linarith
    · have h := hpos_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -b ≤ -a)
      rw [hneg, hneg] at h; linarith

private lemma Phi3_tangent {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 1) :
    Phi3 μ + psi μ * (t - μ) ≤ Phi3 t := by
  let q : ℝ → ℝ := fun s => Phi3 s - Phi3 μ - psi μ * (s - μ)
  suffices h : 0 ≤ q t by dsimp [q] at h; linarith
  have hqμ : q μ = 0 := by simp [q]
  have hq_cont : Continuous q := by
    have hΦ : Continuous Phi3 := by
      unfold Phi3 phi
      exact (Real.continuous_negMulLog.comp (continuous_pow 2)).add (continuous_const.mul (continuous_pow 2))
    exact (hΦ.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))
  have hq_deriv : ∀ s, s ≠ 0 → HasDerivAt q (psi s - psi μ) s := fun s hs => by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hlog : HasDerivAt (fun u : ℝ => Real.log (u ^ 2)) (2 * s / s ^ 2) s := by
      simpa [div_eq_mul_inv, mul_comm] using hsq.log (pow_ne_zero 2 hs)
    have hΦd : HasDerivAt Phi3 (psi s) s := by
      have htot := ((hsq.fun_neg).fun_mul hlog).fun_add (hsq.const_mul 3)
      have hval : -(2 * s) * Real.log (s ^ 2) + -(s ^ 2) * (2 * s / s ^ 2) + 3 * (2 * s) = psi s := by
        unfold psi; rw [one_div, Real.log_inv]
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
        field_simp; ring
      rw [hval] at htot; exact htot
    have hd : HasDerivAt q (psi s - psi μ * 1) s :=
      (hΦd.sub_const (Phi3 μ)).fun_sub (((hasDerivAt_id' s).sub_const μ).const_mul (psi μ))
    rwa [mul_one] at hd
  have hmono_seg : ∀ a b, a ≤ b → μ ≤ a → -1 ≤ a → b ≤ 1 → (0 ∉ Set.Ioo a b) → q a ≤ q b := by
    intro a b hab hμa ha1 hb1 h0
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hq_cont.continuousOn ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs; rw [interior_Icc] at hs
      exact (hq_deriv s (fun h => h0 (h ▸ hs))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hq_deriv s (fun h => h0 (h ▸ hs))).deriv]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [psi_mono hμ hsabs (by linarith [hs.1])]
  have hanti_seg : ∀ a b, a ≤ b → b ≤ μ → -1 ≤ a → b ≤ 1 → (0 ∉ Set.Ioo a b) → q b ≤ q a := by
    intro a b hab hbμ ha1 hb1 h0
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hq_cont.continuousOn ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs; rw [interior_Icc] at hs
      exact (hq_deriv s (fun h => h0 (h ▸ hs))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hq_deriv s (fun h => h0 (h ▸ hs))).deriv]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [psi_mono hsabs hμ (by linarith [hs.2])]
  have ht' := abs_le.mp ht; have hμ' := abs_le.mp hμ
  rcases le_total μ t with hle | hle
  · by_cases h0 : 0 ∈ Set.Ioo μ t
    · have h1 := hmono_seg μ 0 h0.1.le le_rfl hμ'.1 (by norm_num) (fun hm => lt_irrefl 0 hm.2)
      have h2 := hmono_seg 0 t h0.2.le h0.1.le (by norm_num) ht'.2 (fun hm => lt_irrefl 0 hm.1)
      linarith
    · linarith [hmono_seg μ t hle le_rfl hμ'.1 ht'.2 h0]
  · by_cases h0 : 0 ∈ Set.Ioo t μ
    · have h1 := hanti_seg 0 μ h0.2.le le_rfl (by norm_num) hμ'.2 (fun hm => lt_irrefl 0 hm.1)
      have h2 := hanti_seg t 0 h0.1.le h0.2.le ht'.1 (by norm_num) (fun hm => lt_irrefl 0 hm.2)
      linarith
    · linarith [hanti_seg t μ hle le_rfl ht'.1 hμ'.2 h0]

private lemma PsiA_eq_scale {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ Real.sqrt a) :
    PsiA a t = a * Phi3 (t / Real.sqrt a) := by
  have hspos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  unfold PsiA Phi3
  rw [phi_eq]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have ht2_le : t ^ 2 ≤ a := by
      rw [← hsq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg t]) ht
    have hlog_nn : 0 ≤ Real.log (a / t ^ 2) := Real.log_nonneg ((one_le_div ht2_pos).mpr ht2_le)
    rw [max_eq_right hlog_nn, div_pow, hsq]
    have h1 : 1 / (t ^ 2 / a) = a / t ^ 2 := by field_simp
    rw [h1]; field_simp

private lemma PsiA_eq_quad {a t : ℝ} (ha : 0 < a) (ht : Real.sqrt a ≤ |t|) :
    PsiA a t = 3 * t ^ 2 := by
  have hspos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have ht2_pos : 0 < t ^ 2 := by
    have : 0 < |t| := lt_of_lt_of_le hspos ht
    rw [← sq_abs]; exact sq_pos_of_pos this
  have ht2_ge : a ≤ t ^ 2 := by
    have h1 : Real.sqrt a ^ 2 ≤ |t| ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) ht
    rwa [hsq, sq_abs] at h1
  have hlog_np : Real.log (a / t ^ 2) ≤ 0 :=
    Real.log_nonpos (div_nonneg ha.le ht2_pos.le) ((div_le_one ht2_pos).mpr ht2_ge)
  unfold PsiA; rw [max_eq_left hlog_np]; ring

private lemma PsiA_jensen_avg {n : ℕ} {a : ℝ} (ha : 0 < a) {u : (Fin n → Bool) → ℝ}
    (_hu : ∀ x, |u x| ≤ 1) :
    PsiA a (avg u) ≤ avg (fun x => PsiA a (u x)) := by
  set μ := avg u
  have hspos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have ha_div : a / Real.sqrt a = Real.sqrt a := (div_eq_iff hspos.ne').mpr (by rw [← sq, hsq])
  have hge_quad : ∀ t : ℝ, 3 * t ^ 2 ≤ PsiA a t := fun t => by
    unfold PsiA; nlinarith [sq_nonneg t, le_max_left (0 : ℝ) (Real.log (a / t ^ 2))]
  by_cases hμ : |μ| ≤ Real.sqrt a
  · set m := Real.sqrt a * psi (μ / Real.sqrt a)
    have hμs : |μ / Real.sqrt a| ≤ 1 := by
      rw [abs_div, abs_of_pos hspos, div_le_one hspos]; exact hμ
    have hm_le : m ≤ 4 * Real.sqrt a := by
      have hpsi1 : psi 1 = 4 := by norm_num [psi]
      have h1 := psi_mono hμs (by norm_num) (abs_le.mp hμs).2
      rw [hpsi1] at h1; dsimp [m]; nlinarith
    have hm_ge : -4 * Real.sqrt a ≤ m := by
      have hpsim1 : psi (-1) = -4 := by simp [psi]; ring
      have h1 := psi_mono (by norm_num) hμs (abs_le.mp hμs).1
      rw [hpsim1] at h1; dsimp [m]; nlinarith
    have htang : ∀ t : ℝ, PsiA a μ + m * (t - μ) ≤ PsiA a t := by
      intro t
      by_cases ht : |t| ≤ Real.sqrt a
      · have hts : |t / Real.sqrt a| ≤ 1 := by
          rw [abs_div, abs_of_pos hspos, div_le_one hspos]; exact ht
        rw [PsiA_eq_scale ha hμ, PsiA_eq_scale ha ht]
        have hpt := Phi3_tangent hts hμs
        have hmul := mul_le_mul_of_nonneg_left hpt ha.le
        have hr : a * (psi (μ / Real.sqrt a) * (t / Real.sqrt a - μ / Real.sqrt a)) = m * (t - μ) := by
          dsimp [m]
          rw [show a * (psi (μ / Real.sqrt a) * (t / Real.sqrt a - μ / Real.sqrt a)) =
              (a / Real.sqrt a) * psi (μ / Real.sqrt a) * (t - μ) by ring, ha_div]
        linarith
      · push Not at ht
        have h1_tang : PsiA a μ + m * (Real.sqrt a - μ) ≤ 3 * a := by
          rw [PsiA_eq_scale ha hμ]
          have hpt := Phi3_tangent (by norm_num : |(1 : ℝ)| ≤ 1) hμs
          have hPhi1 : Phi3 1 = 3 := by simp [Phi3, phi]
          rw [hPhi1] at hpt
          have hmul := mul_le_mul_of_nonneg_left hpt ha.le
          have hr : a * (psi (μ / Real.sqrt a) * (1 - μ / Real.sqrt a)) = m * (Real.sqrt a - μ) := by
            dsimp [m]
            have hsub : 1 - μ / Real.sqrt a = (Real.sqrt a - μ) / Real.sqrt a := by
              field_simp [hspos.ne']
            rw [hsub, show a * (psi (μ / Real.sqrt a) * ((Real.sqrt a - μ) / Real.sqrt a)) =
                (a / Real.sqrt a) * psi (μ / Real.sqrt a) * (Real.sqrt a - μ) by ring, ha_div]
          linarith
        have hm1_tang : PsiA a μ + m * (-Real.sqrt a - μ) ≤ 3 * a := by
          rw [PsiA_eq_scale ha hμ]
          have hpt := Phi3_tangent (by norm_num : |(-1 : ℝ)| ≤ 1) hμs
          have hPhim1 : Phi3 (-1) = 3 := by simp [Phi3, phi]
          rw [hPhim1] at hpt
          have hmul := mul_le_mul_of_nonneg_left hpt ha.le
          have hr : a * (psi (μ / Real.sqrt a) * (-1 - μ / Real.sqrt a)) = m * (-Real.sqrt a - μ) := by
            dsimp [m]
            have hsub : -1 - μ / Real.sqrt a = (-Real.sqrt a - μ) / Real.sqrt a := by
              field_simp [hspos.ne']
            rw [hsub, show a * (psi (μ / Real.sqrt a) * ((-Real.sqrt a - μ) / Real.sqrt a)) =
                (a / Real.sqrt a) * psi (μ / Real.sqrt a) * (-Real.sqrt a - μ) by ring, ha_div]
          linarith
        have hq := hge_quad t
        rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at ht; linarith) with htneg | htpos
        · rw [abs_of_neg htneg] at ht
          have hdiff : t + Real.sqrt a ≤ 0 := by linarith
          nlinarith [sq_nonneg (t + Real.sqrt a)]
        · rw [abs_of_pos htpos] at ht
          have hdiff : 0 ≤ t - Real.sqrt a := by linarith
          nlinarith [sq_nonneg (t - Real.sqrt a)]
    have havg : avg (fun x => PsiA a μ + m * (u x - μ)) ≤ avg (fun x => PsiA a (u x)) :=
      avg_mono fun x => htang (u x)
    have hlhs : avg (fun x => PsiA a μ + m * (u x - μ)) = PsiA a μ := by
      rw [avg_add, avg_const, avg_const_mul, avg_sub, avg_const]; dsimp [μ]; ring
    rwa [hlhs] at havg
  · push Not at hμ
    have htang : ∀ t : ℝ, PsiA a μ + 6 * μ * (t - μ) ≤ PsiA a t := fun t => by
      rw [PsiA_eq_quad ha hμ.le]
      have hq := hge_quad t
      nlinarith [sq_nonneg (t - μ)]
    have havg : avg (fun x => PsiA a μ + 6 * μ * (u x - μ)) ≤ avg (fun x => PsiA a (u x)) :=
      avg_mono fun x => htang (u x)
    have hlhs : avg (fun x => PsiA a μ + 6 * μ * (u x - μ)) = PsiA a μ := by
      rw [avg_add, avg_const, avg_const_mul, avg_sub, avg_const]; dsimp [μ]; ring
    rwa [hlhs] at havg

private lemma phi_split_a {a t : ℝ} (ha : 0 < a) :
    phi t = t ^ 2 * max 0 (Real.log (a / t ^ 2)) +
      t ^ 2 * min (Real.log (1 / a)) (Real.log (1 / t ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [phi]
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    rw [phi_eq]
    have hlog_eq : Real.log (a / t ^ 2) = Real.log (1 / t ^ 2) - Real.log (1 / a) := by
      rw [Real.log_div ha.ne' ht2.ne', one_div, one_div, Real.log_inv, Real.log_inv]; ring
    rcases le_total (t ^ 2) a with hle | hge
    · have h1 : 0 ≤ Real.log (a / t ^ 2) := Real.log_nonneg ((one_le_div ht2).mpr hle)
      have h2 : Real.log (1 / a) ≤ Real.log (1 / t ^ 2) := by linarith
      rw [max_eq_right h1, min_eq_left h2, hlog_eq]; ring
    · have h1 : Real.log (a / t ^ 2) ≤ 0 := Real.log_nonpos (div_nonneg ha.le ht2.le) ((div_le_one ht2).mpr hge)
      have h2 : Real.log (1 / t ^ 2) ≤ Real.log (1 / a) := by linarith
      rw [max_eq_left h1, min_eq_right h2]; ring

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
    rw [mul_pow, show (1 / (2 : ℝ) ^ m * ∑ x, u x ^ 2) * (1 / (2 : ℝ) ^ m * ∑ x, v x ^ 2) =
      (1 / (2 : ℝ) ^ m) ^ 2 * ((∑ x, u x ^ 2) * ∑ x, v x ^ 2) by ring]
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
          (Fin.cons false y : Fin (m + 1) → Bool) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp
      have ht : Function.update (Fin.cons b y : Fin (m + 1) → Bool) 0 true =
          (Fin.cons true y : Fin (m + 1) → Bool) := by
        ext k; refine Fin.cases ?_ ?_ k <;> simp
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
    Real.negMulLog (avg (fun x => g x ^ 2)) ≤ avg (fun x => phi (g x)) + 2 * dirE g := by
  intro m; induction m with
  | zero =>
    intro g
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avg phi dirE; rw [hfun]; simp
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
    rw [avg_cons (fun x => g x ^ 2), avg_cons (fun x => phi (g x)), dirE_cons g]
    change Real.negMulLog ((P0 + P1) / 2) ≤
      (avg (fun y => phi (g0 y)) + avg (fun y => phi (g1 y))) / 2 +
        2 * ((dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2))
    unfold Real.negMulLog at ih0 ih1 ⊢; linarith

/-! ### Part 1: Sign/Perm Invariance & Coordinate Influence Monotonicity -/

private lemma exists_perm_antitone : ∀ (n : ℕ) (w : Fin n → ℝ),
    ∃ σ : Equiv.Perm (Fin n), Antitone (w ∘ σ) := by
  intro n; induction n with
  | zero => intro w; exact ⟨1, fun i _ _ => i.elim0⟩
  | succ n ih =>
    intro w
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1))) w
      ⟨0, Finset.mem_univ 0⟩
    let s0 : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let w' : Fin n → ℝ := fun j => w (s0 j.succ)
    obtain ⟨τ, hτ⟩ := ih w'
    let liftτ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun i => Fin.cases 0 (fun j => (τ j).succ) i
        invFun := fun i => Fin.cases 0 (fun j => (τ.symm j).succ) i
        left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    refine ⟨liftτ.trans s0, fun a b => ?_⟩
    refine Fin.cases (fun _ => ?_) (fun a' => ?_) a
    · simp only [Function.comp_apply, Equiv.trans_apply]
      have h0 : liftτ 0 = 0 := rfl
      rw [h0]; dsimp [s0]; rw [Equiv.swap_apply_left]
      exact hi₀ _ (Finset.mem_univ _)
    · refine Fin.cases (fun hab => absurd hab (not_le.mpr (Fin.succ_pos a'))) (fun b' hab => ?_) b
      have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
      simp only [Function.comp_apply, Equiv.trans_apply]
      have ha1 : liftτ a'.succ = (τ a').succ := rfl
      have hb1 : liftτ b'.succ = (τ b').succ := rfl
      rw [ha1, hb1]
      exact hτ hab'

private lemma sign_flip_invariants {n : ℕ} (f : (Fin n → Bool) → ℝ) (b : Fin n → Bool) :
    let f' : (Fin n → Bool) → ℝ := fun x => f (fun i => xor (x i) (b i))
    entS f' = entS f ∧ varR f' = varR f ∧ entJ f' = entJ f ∧ dirE f' = dirE f := by
  intro f'
  have hinv : Function.Involutive (fun x : Fin n → Bool => fun i => xor (x i) (b i)) := by
    intro x; ext i; dsimp only; cases x i <;> cases b i <;> rfl
  have havg_eq : ∀ g : (Fin n → Bool) → ℝ, avg (fun x => g (fun i => xor (x i) (b i))) = avg g :=
    fun g => by unfold avg; congr 1; exact Equiv.sum_comp hinv.toPerm g
  have hfh : ∀ S : Finset (Fin n), fh f' S = chi S b * fh f S := by
    intro S; unfold fh f'
    have hch : ∀ x : Fin n → Bool,
        chi S x = chi S b * chi S (fun i => xor (x i) (b i)) := fun x => by
      unfold chi; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by cases hx : x i <;> cases hb : b i <;> simp [sgn, hx, hb]
    have heq : (fun x => f (fun i => xor (x i) (b i)) * chi S x) =
        fun x => chi S b * (f (fun i => xor (x i) (b i)) * chi S (fun i => xor (x i) (b i))) :=
      funext fun x => by rw [hch x]; ring
    rw [heq, avg_const_mul, havg_eq (fun y => f y * chi S y)]
  have hchi_sq : ∀ S : Finset (Fin n), chi S b ^ 2 = 1 := fun S => by
    unfold chi; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => sgn_sq (b i)
  have hdi : ∀ (i : Fin n) (x : Fin n → Bool),
      di f' i x = sgn (b i) * di f i (fun j => xor (x j) (b j)) := by
    intro i x; unfold di f'
    have hupd : ∀ c : Bool,
        (fun j => xor (Function.update x i c j) (b j)) =
        Function.update (fun j => xor (x j) (b j)) i (xor c (b i)) := fun c => by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd false, hupd true]
    cases b i
    · norm_num [sgn]
    · norm_num [sgn]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold entS; refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · simp [hS]
    · rw [if_neg hS, if_neg hS, hfh S]; unfold phi; rw [mul_pow, hchi_sq, one_mul]
  · unfold varR; rw [hfh ∅]; simp only [chi, Finset.prod_empty, one_mul]
    rw [show avg (fun x => f' x ^ 2) = avg (fun x => f x ^ 2) from havg_eq (fun y => f y ^ 2)]
  · unfold entJ; refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun x => phi (di f' i x)) = fun x => phi (di f i (fun j => xor (x j) (b j))) :=
      funext fun x => by rw [hdi i x]; unfold phi; rw [mul_pow, sgn_sq, one_mul]
    rw [heq]; exact havg_eq (fun y => phi (di f i y))
  · unfold dirE; refine Finset.sum_congr rfl fun i _ => ?_
    have heq : (fun x => di f' i x ^ 2) = fun x => di f i (fun j => xor (x j) (b j)) ^ 2 :=
      funext fun x => by rw [hdi i x, mul_pow, sgn_sq, one_mul]
    rw [heq]; exact havg_eq (fun y => di f i y ^ 2)

private lemma perm_invariants {n : ℕ} (f : (Fin n → Bool) → ℝ) (σ : Equiv.Perm (Fin n)) :
    let f' : (Fin n → Bool) → ℝ := fun x => f (x ∘ σ.symm)
    entS f' = entS f ∧ varR f' = varR f ∧ entJ f' = entJ f ∧ dirE f' = dirE f := by
  intro f'
  let eX : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => x ∘ σ.symm, invFun := fun x => x ∘ σ,
      left_inv := fun x => funext fun i => by simp,
      right_inv := fun x => funext fun i => by simp }
  have havg_eq : ∀ g : (Fin n → Bool) → ℝ, avg (fun x => g (eX x)) = avg g := fun g => by
    unfold avg; congr 1; exact Equiv.sum_comp eX g
  have hfh : ∀ S : Finset (Fin n), fh f' S = fh f (S.map σ.toEmbedding) := by
    intro S; unfold fh f'
    have hch : ∀ x : Fin n → Bool, chi S x = chi (S.map σ.toEmbedding) (eX x) := fun x => by
      unfold chi; rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => by simp [eX]
    simp_rw [hch]; exact havg_eq (fun y => f y * chi (S.map σ.toEmbedding) y)
  have hdi : ∀ (i : Fin n) (x : Fin n → Bool), di f' i x = di f (σ i) (eX x) := by
    intro i x; unfold di f'
    have hupd : ∀ c : Bool, eX (Function.update x i c) = Function.update (eX x) (σ i) c := fun c => by
      ext j; by_cases hj : j = σ i
      · subst hj; simp [eX]
      · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, σ.apply_symm_apply])
        simp [eX, hj, hne]
    rw [show Function.update x i false ∘ σ.symm = eX (Function.update x i false) from rfl,
      show Function.update x i true ∘ σ.symm = eX (Function.update x i true) from rfl,
      hupd false, hupd true]
  let eS : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => S.map σ.toEmbedding,
      invFun := fun S => S.map σ.symm.toEmbedding,
      left_inv := fun S => by ext i; simp,
      right_inv := fun S => by ext i; simp }
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold entS; simp_rw [hfh]
    have hrew : ∀ S : Finset (Fin n),
        (if S = ∅ then 0 else phi (fh f (S.map σ.toEmbedding))) =
        (if eS S = ∅ then 0 else phi (fh f (eS S))) := fun S => by
      dsimp [eS]; by_cases hS : S = ∅ <;> simp [hS]
    simp_rw [hrew]; exact Equiv.sum_comp eS (fun T => if T = ∅ then 0 else phi (fh f T))
  · unfold varR; rw [hfh ∅]; simp only [Finset.map_empty]
    rw [show avg (fun x => f' x ^ 2) = avg (fun x => f x ^ 2) from havg_eq (fun y => f y ^ 2)]
  · unfold entJ
    have hterm : ∀ i : Fin n, avg (fun x => phi (di f' i x)) = avg (fun y => phi (di f (σ i) y)) :=
      fun i => by simp_rw [hdi i]; exact havg_eq (fun y => phi (di f (σ i) y))
    simp_rw [hterm]; exact Equiv.sum_comp σ (fun j => avg (fun y => phi (di f j y)))
  · unfold dirE
    have hterm : ∀ i : Fin n, avg (fun x => di f' i x ^ 2) = avg (fun y => di f (σ i) y ^ 2) :=
      fun i => by simp_rw [hdi i]; exact havg_eq (fun y => di f (σ i) y ^ 2)
    simp_rw [hterm]; exact Equiv.sum_comp σ (fun j => avg (fun y => di f j y ^ 2))

private lemma ridge_di_nonneg {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hw : ∀ i, 0 ≤ w i) (i : Fin n) (x : Fin n → Bool) :
    0 ≤ di (fun y => φ (∑ j, w j * sgn (y j))) i x := by
  unfold di
  have hle : ∑ j : Fin n, w j * sgn (Function.update x i true j) ≤
      ∑ j : Fin n, w j * sgn (Function.update x i false j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [sgn]; linarith [hw j]
    · simp [Function.update_of_ne hj]
  linarith [hφ hle]

private lemma ridge_influence_antitone {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ i, 0 ≤ w i) {i j : Fin n} (hij : i ≤ j) :
    avg (fun x => di (fun y => φ (∑ r, w r * sgn (y r))) j x ^ 2) ≤
      avg (fun x => di (fun y => φ (∑ r, w r * sgn (y r))) i x ^ 2) := by
  let f : (Fin n → Bool) → ℝ := fun y => φ (∑ r, w r * sgn (y r))
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hne : i ≠ j := hlt.ne
    have hwij : w j ≤ w i := hant hij
    have hpair : ∀ x : Fin n → Bool,
        di f j x ^ 2 + di f j (Function.update x i (!(x i))) ^ 2 ≤
        di f i x ^ 2 + di f i (Function.update x j (!(x j))) ^ 2 := by
      intro x
      set s := ∑ r ∈ (Finset.univ.erase i).erase j, w r * sgn (x r)
      have hval : ∀ b c : Bool,
          ∑ r : Fin n, w r * sgn (Function.update (Function.update x i b) j c r) =
          s + w i * sgn b + w j * sgn c := by
        intro b c
        have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
        have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
        have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
            w r * sgn (Function.update (Function.update x i b) j c r) = s :=
          Finset.sum_congr rfl fun r hr => by
            have hrj : r ≠ j := Finset.ne_of_mem_erase hr
            have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
            simp [hrj, hri]
        rw [hrest, Function.update_of_ne hne, Function.update_self, Function.update_self]; ring
      set a := φ (s - w i - w j)
      set b := φ (s - w i + w j)
      set c := φ (s + w i - w j)
      set d := φ (s + w i + w j)
      have hab : a ≤ b := hφ (by linarith [hw j])
      have hbc : b ≤ c := hφ (by linarith [hwij])
      have hcd : c ≤ d := hφ (by linarith [hw j])
      have hf_bc : ∀ u v : Bool,
          f (Function.update (Function.update x i u) j v) =
          match u, v with | false, false => d | false, true => c | true, false => b | true, true => a := by
        intro u v; dsimp [f]; rw [hval u v]
        cases u <;> cases v <;> simp only [sgn, a, b, c, d, Bool.false_eq_true, ↓reduceIte] <;>
          congr 1 <;> ring
      have hdi_j : di f j x ^ 2 + di f j (Function.update x i (!(x i))) ^ 2 =
          ((d - c) / 2) ^ 2 + ((b - a) / 2) ^ 2 := by
        have hsum_i : ∀ F : (Fin n → Bool) → ℝ,
            F x + F (Function.update x i (!(x i))) =
            F (Function.update x i false) + F (Function.update x i true) := fun F => by
          cases hxi : x i
          · have hxf : Function.update x i false = x := by ext r; by_cases hr : r = i <;> simp [hr, hxi]
            simp [hxf]
          · have hxt : Function.update x i true = x := by ext r; by_cases hr : r = i <;> simp [hr, hxi]
            simp [hxt]; ring
        rw [hsum_i (fun y => di f j y ^ 2)]; unfold di
        rw [hf_bc false false, hf_bc false true, hf_bc true false, hf_bc true true]
      have hdi_i : di f i x ^ 2 + di f i (Function.update x j (!(x j))) ^ 2 =
          ((d - b) / 2) ^ 2 + ((c - a) / 2) ^ 2 := by
        have hsum_j : ∀ F : (Fin n → Bool) → ℝ,
            F x + F (Function.update x j (!(x j))) =
            F (Function.update x j false) + F (Function.update x j true) := fun F => by
          cases hxj : x j
          · have hxf : Function.update x j false = x := by ext r; by_cases hr : r = j <;> simp [hr, hxj]
            simp [hxf]
          · have hxt : Function.update x j true = x := by ext r; by_cases hr : r = j <;> simp [hr, hxj]
            simp [hxt]; ring
        rw [hsum_j (fun y => di f i y ^ 2)]; unfold di
        rw [Function.update_comm hne.symm, Function.update_comm hne.symm,
          Function.update_comm hne.symm, Function.update_comm hne.symm,
          hf_bc false false, hf_bc true false, hf_bc false true, hf_bc true true]
      rw [hdi_j, hdi_i]
      have hident : ((d - b) / 2) ^ 2 + ((c - a) / 2) ^ 2 - (((d - c) / 2) ^ 2 + ((b - a) / 2) ^ 2) =
          (c - b) * (d - a) / 2 := by ring
      nlinarith
    have havg := avg_mono hpair
    rw [avg_add, avg_add, avg_flip i (fun x => di f j x ^ 2), avg_flip j (fun x => di f i x ^ 2)] at havg
    linarith

/-! ### Part 2: Real Telescoping LYM Chain Sperner & Partial Noise Bound (`Lem 2B-1`) -/

private lemma succ_mul_choose (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      have h4 : (n + 1 + 1).choose (k + 1 + 1) = (n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (k + 1 + 1) * (n + 1 + 1).choose (k + 1 + 1)
          = (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) := by rw [h4]
        _ = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
            (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n.choose k + n.choose (k + 1)) +
            (n + 1) * n.choose (k + 1) := by rw [h2, h3, h1]
        _ = (n + 1 + 1) * (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by rw [← h3]

private lemma central_binom_sq_le : ∀ (m r : ℕ),
    ((m.choose r : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
  have heven : ∀ k : ℕ, (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 ≤ 1 / (2 * (k : ℝ) + 1) := by
    intro k; induction k with
    | zero => norm_num
    | succ k ih =>
      have hrec : ((2 * (k + 1)).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) =
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) := by
        have h1 : (k + 1) * (2 * k + 2).choose (k + 1) = (2 * k + 2) * (2 * k + 1).choose k :=
          succ_mul_choose (2 * k + 1) k
        have h2 : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
          have h3 : (k + 1) * (2 * k + 1).choose (k + 1) = (2 * k + 1) * (2 * k).choose k :=
            succ_mul_choose (2 * k) k
          have h4 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
            rw [show 2 * k + 1 = (k + 1) + k by omega]; exact Nat.choose_symm_add
          rwa [h4] at h3
        have hnat : (2 * k + 2) * (2 * k + 2).choose (k + 1) = 4 * (2 * k + 1) * (2 * k).choose k := by
          have := congrArg (fun t => 2 * t) h1
          have hstep : (k + 1) * ((2 * k + 2) * (2 * k + 2).choose (k + 1)) =
              (k + 1) * (4 * (2 * k + 1) * (2 * k).choose k) := by
            calc (k + 1) * ((2 * k + 2) * (2 * k + 2).choose (k + 1))
                = (2 * k + 2) * ((k + 1) * (2 * k + 2).choose (k + 1)) := by ring
              _ = (2 * k + 2) * ((2 * k + 2) * (2 * k + 1).choose k) := by rw [h1]
              _ = 4 * (k + 1) * ((k + 1) * (2 * k + 1).choose k) := by ring
              _ = 4 * (k + 1) * ((2 * k + 1) * (2 * k).choose k) := by rw [h2]
              _ = _ := by ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hstep
        have hr : (2 * (k : ℝ) + 2) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
            4 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this]; exact_mod_cast hnat
        have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        rw [hpow]; field_simp; linarith
      rw [hrec, mul_pow]
      calc ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
            (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2
          ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
            have h2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
            have h3 : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 1 := by positivity
            rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) h3]
            nlinarith
  intro m r
  have hmid : (m.choose r : ℝ) ≤ (m.choose (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle r m
  have hsq_le : ((m.choose r : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) ≤ (m.choose r : ℝ) / (2 : ℝ) ^ m by positivity,
      show (0 : ℝ) ≤ (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m by positivity])
      (div_le_div_of_nonneg_right hmid (by positivity))
  refine hsq_le.trans ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]; push_cast; exact heven k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have h2eq : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [show 2 * k + 1 = (k + 1) + k by omega]; exact Nat.choose_symm_add
      rw [Nat.choose_succ_succ, hsym]; omega
    have hratio : ((2 * k + 1).choose k : ℝ) / (2 : ℝ) ^ (2 * k + 1) =
        ((2 * (k + 1)).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) := by
      have hpow : (2 : ℝ) ^ (2 * (k + 1)) = (2 : ℝ) ^ (2 * k + 1) * 2 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      rw [hpow, show 2 * (k + 1) = 2 * k + 2 by omega, h2eq]
      push_cast
      rw [mul_comm (2 : ℝ), mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hratio]
    refine (heven (k + 1)).trans ?_
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma card_perm_fixing_prefix {m : ℕ} (A : Finset (Fin m)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
      (Finset.univ.filter (fun u : Fin m => u.val < A.card)).image π = A)).card =
    A.card.factorial * (m - A.card).factorial := by
  let S : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => u.val < A.card)
  have hScard : S.card = A.card := by
    have hbij : S.card = (Finset.range A.card).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu; simp [S] at hu ⊢; exact hu
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        have hlt : k < m := lt_of_lt_of_le hk (by simpa using Finset.card_le_univ A)
        exact ⟨⟨k, hlt⟩, by simp [S, hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hScompl : Sᶜ.card = m - A.card := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  have hAcompl : Aᶜ.card = m - A.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e : {π : Equiv.Perm (Fin m) // S.image π = A} ≃
      ({u : Fin m // u ∈ S} ≃ {v : Fin m // v ∈ A}) ×
      ({u : Fin m // u ∉ S} ≃ {v : Fin m // v ∉ A}) :=
    { toFun := fun ⟨π, hπ⟩ =>
        ( { toFun := fun u => ⟨π u.1, hπ ▸ Finset.mem_image_of_mem π u.2⟩,
            invFun := fun v => ⟨π.symm v.1, by
              have hv : v.1 ∈ S.image π := hπ.symm ▸ v.2
              obtain ⟨u, huS, huv⟩ := Finset.mem_image.mp hv
              rwa [← huv, π.symm_apply_apply]⟩,
            left_inv := fun u => Subtype.ext (π.symm_apply_apply u.1),
            right_inv := fun v => Subtype.ext (π.apply_symm_apply v.1) },
          { toFun := fun u => ⟨π u.1, fun hv => by
              have hv' : π u.1 ∈ S.image π := hπ.symm ▸ hv
              obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp hv'
              exact u.2 (π.injective hw ▸ hwS)⟩,
            invFun := fun v => ⟨π.symm v.1, fun hu => by
              have hmem : π (π.symm v.1) ∈ S.image π := Finset.mem_image_of_mem π hu
              rw [hπ, π.apply_symm_apply] at hmem
              exact v.2 hmem⟩,
            left_inv := fun u => Subtype.ext (π.symm_apply_apply u.1),
            right_inv := fun v => Subtype.ext (π.apply_symm_apply v.1) } )
      invFun := fun ⟨e1, e2⟩ =>
        ⟨ { toFun := fun u => if hu : u ∈ S then (e1 ⟨u, hu⟩).1 else (e2 ⟨u, hu⟩).1,
            invFun := fun v => if hv : v ∈ A then (e1.symm ⟨v, hv⟩).1 else (e2.symm ⟨v, hv⟩).1,
            left_inv := fun u => by
              by_cases hu : u ∈ S
              · simp [hu, (e1 ⟨u, hu⟩).2]
              · simp [hu, (e2 ⟨u, hu⟩).2]
            right_inv := fun v => by
              by_cases hv : v ∈ A
              · simp [hv, (e1.symm ⟨v, hv⟩).2]
              · simp [hv, (e2.symm ⟨v, hv⟩).2] },
          by
            ext v; simp only [Finset.mem_image, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨u, hu, rfl⟩; simp [hu, (e1 ⟨u, hu⟩).2]
            · intro hv; exact ⟨(e1.symm ⟨v, hv⟩).1, (e1.symm ⟨v, hv⟩).2, by simp [(e1.symm ⟨v, hv⟩).2]⟩ ⟩
      left_inv := fun ⟨π, hπ⟩ => Subtype.ext (Equiv.ext fun u => by simp)
      right_inv := fun ⟨e1, e2⟩ =>
        Prod.ext (Equiv.ext fun ⟨u, hu⟩ => Subtype.ext (by simp only [Equiv.coe_fn_mk, dif_pos hu]))
          (Equiv.ext fun ⟨u, hu⟩ => Subtype.ext (by simp only [Equiv.coe_fn_mk, dif_neg hu])) }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_prod]
  have h1 : Fintype.card ({u : Fin m // u ∈ S} ≃ {v : Fin m // v ∈ A}) = A.card.factorial := by
    have hcard1 : Fintype.card {u : Fin m // u ∈ S} = A.card := by rw [Fintype.card_coe, hScard]
    have hcard2 : Fintype.card {v : Fin m // v ∈ A} = A.card := Fintype.card_coe A
    have e' : ({u : Fin m // u ∈ S} ≃ {v : Fin m // v ∈ A}) ≃ Equiv.Perm (Fin A.card) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hcard1) (Fintype.equivFinOfCardEq hcard2)
    rw [Fintype.card_congr e', Fintype.card_perm, Fintype.card_fin]
  have h2 : Fintype.card ({u : Fin m // u ∉ S} ≃ {v : Fin m // v ∉ A}) = (m - A.card).factorial := by
    have hcard1 : Fintype.card {u : Fin m // u ∉ S} = m - A.card := by
      have : Fintype.card {u : Fin m // u ∉ S} = Sᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => by simp)
      rw [this, hScompl]
    have hcard2 : Fintype.card {v : Fin m // v ∉ A} = m - A.card := by
      have : Fintype.card {v : Fin m // v ∉ A} = Aᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
      rw [this, hAcompl]
    have e' : ({u : Fin m // u ∉ S} ≃ {v : Fin m // v ∉ A}) ≃ Equiv.Perm (Fin (m - A.card)) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hcard1) (Fintype.equivFinOfCardEq hcard2)
    rw [Fintype.card_congr e', Fintype.card_perm, Fintype.card_fin]
  rw [h1, h2]

private lemma real_lym_chain_sperner {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ r, 0 ≤ w r)
    (hf1 : ∀ x : Fin n → Bool, |φ (∑ r, w r * sgn (x r))| ≤ 1)
    {i : Fin n} {K : Finset (Fin n)} (hK : K ⊆ Finset.Iio i) (x : Fin n → Bool) :
    avg (fun y => di (fun z => φ (∑ r, w r * sgn (z r))) i (fun j => if j ∈ K then y j else x j)) ≤
      1 / Real.sqrt ((K.card : ℝ) + 1) := by
  let f : (Fin n → Bool) → ℝ := fun z => φ (∑ r, w r * sgn (z r))
  let m := K.card
  let e : Fin m ≃ {j : Fin n // j ∈ K} := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let assign : Finset (Fin m) → Fin n → Bool := fun A j =>
    if hj : j ∈ K then decide (e.symm ⟨j, hj⟩ ∉ A) else x j
  have havg_eq : avg (fun y => di f i (fun j => if j ∈ K then y j else x j)) =
      (1 / (2 : ℝ) ^ m) * ∑ A : Finset (Fin m), di f i (assign A) := by
    let phi_map : (Fin n → Bool) → Finset (Fin m) := fun y =>
      Finset.univ.filter fun u : Fin m => y (e u).1 = false
    have hval : ∀ y : Fin n → Bool,
        (fun j => if j ∈ K then y j else x j) = assign (phi_map y) := fun y => by
      ext j; dsimp [assign, phi_map]
      by_cases hj : j ∈ K
      · simp only [hj, ↓reduceDIte, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply]
        cases y j <;> rfl
      · simp [hj]
    simp_rw [hval]
    unfold avg
    rw [← Finset.sum_fiberwise_of_maps_to (g := phi_map) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ A : Finset (Fin m),
        (Finset.univ.filter (fun y : Fin n → Bool => phi_map y = A)).card = 2 ^ (n - m) := by
      intro A
      let ef : {y : Fin n → Bool // phi_map y = A} ≃ ({j : Fin n // j ∉ K} → Bool) :=
        { toFun := fun y j => y.1 j.1
          invFun := fun z => ⟨fun j => if hj : j ∈ K then decide (e.symm ⟨j, hj⟩ ∉ A) else z ⟨j, hj⟩, by
            ext u; simp only [phi_map, Finset.mem_filter, Finset.mem_univ, true_and, (e u).2,
              ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_not]⟩
          left_inv := fun ⟨y, hy⟩ => Subtype.ext (funext fun j => by
            by_cases hj : j ∈ K
            · simp only [hj, ↓reduceDIte]
              have hmem : e.symm ⟨j, hj⟩ ∈ A ↔ y j = false := by
                rw [← hy]; simp [phi_map]
              cases hyj : y j
              · have : e.symm ⟨j, hj⟩ ∈ A := hmem.mpr hyj
                simp [this]
              · have : e.symm ⟨j, hj⟩ ∉ A := fun h => by simpa [hyj] using hmem.mp h
                simp [this]
            · simp [hj])
          right_inv := fun z => funext fun ⟨j, hj⟩ => by simp [hj] }
      rw [← Fintype.card_subtype, Fintype.card_congr ef, Fintype.card_fun, Fintype.card_bool]
      have hc : Fintype.card {j : Fin n // j ∉ K} = n - m := by
        have h1 : Fintype.card {j : Fin n // j ∉ K} = Kᶜ.card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
        rw [h1, Finset.card_compl, Fintype.card_fin]
      rw [hc]
    have hterm : ∀ A : Finset (Fin m),
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => phi_map y = A), di f i (assign (phi_map y)) =
        (2 : ℝ) ^ (n - m) * di f i (assign A) := fun A => by
      have hcon : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => phi_map y = A),
            di f i (assign (phi_map y)) =
          ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool => phi_map y = A), di f i (assign A) :=
        Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      rw [hcon, Finset.sum_const, hfib A, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    have hmn : m ≤ n := by simpa [m] using Finset.card_le_univ K
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hpow]; field_simp
  -- Telescoping chain bound for every permutation π of Fin m
  have hchain : ∀ π : Equiv.Perm (Fin m),
      ∑ t : Fin (m + 1), di f i (assign ((Finset.univ.filter fun u : Fin m => u.val < t.val).image π)) ≤ 1 := by
    intro π
    let S : ℕ → Finset (Fin m) := fun t => (Finset.univ.filter fun u : Fin m => u.val < t).image π
    let base : ℕ → ℝ := fun t => ∑ r ∈ Finset.univ.erase i, w r * sgn (assign (S t) r)
    have hstep : ∀ t : ℕ, t < m → base t + w i ≤ base (t + 1) - w i := by
      intro t ht
      let j₀ : Fin n := (e (π ⟨t, ht⟩)).1
      have hj₀K : j₀ ∈ K := (e (π ⟨t, ht⟩)).2
      have hj₀i : j₀ < i := Finset.mem_Iio.mp (hK hj₀K)
      have hj₀ne : j₀ ≠ i := hj₀i.ne
      have hwj : w i ≤ w j₀ := hant hj₀i.le
      have hdiff : base (t + 1) - base t = 2 * w j₀ := by
        dsimp [base]; rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j₀]
        · have hmem1 : π ⟨t, ht⟩ ∈ S (t + 1) :=
            Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self t⟩)
          have hmem0 : π ⟨t, ht⟩ ∉ S t := by
            intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
            have := π.injective heq
            have hu' : u.val < t := (Finset.mem_filter.mp hu).2
            rw [this] at hu'; exact lt_irrefl t hu'
          have ha1 : assign (S (t + 1)) j₀ = false := by
            dsimp [assign]; rw [dif_pos hj₀K]
            have : e.symm ⟨j₀, hj₀K⟩ = π ⟨t, ht⟩ := e.symm_apply_apply _
            rw [this]; simp [hmem1]
          have ha0 : assign (S t) j₀ = true := by
            dsimp [assign]; rw [dif_pos hj₀K]
            have : e.symm ⟨j₀, hj₀K⟩ = π ⟨t, ht⟩ := e.symm_apply_apply _
            rw [this]; simp [hmem0]
          rw [ha1, ha0]; norm_num [sgn]; ring
        · intro r _ hrj
          have heq_r : assign (S (t + 1)) r = assign (S t) r := by
            dsimp [assign]; by_cases hrK : r ∈ K
            · rw [dif_pos hrK, dif_pos hrK]; congr 1; apply propext; apply not_congr
              constructor
              · intro hm; obtain ⟨u, hu, hequ⟩ := Finset.mem_image.mp hm
                have hlt1 : u.val < t + 1 := (Finset.mem_filter.mp hu).2
                have hne_u : u.val ≠ t := by
                  intro htu
                  have hu_eq : u = ⟨t, ht⟩ := Fin.ext htu
                  apply hrj
                  have h1 : (e (π u)).1 = r := by rw [hequ]; simp
                  rw [← h1, hu_eq]
                rw [← hequ]
                exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
              · intro hm; obtain ⟨u, hu, hequ⟩ := Finset.mem_image.mp hm
                rw [← hequ]
                exact Finset.mem_image_of_mem π
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.lt_succ_of_lt (Finset.mem_filter.mp hu).2⟩)
            · rw [dif_neg hrK, dif_neg hrK]
          rw [heq_r]; ring
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩) hnot
      linarith
    have hdi_eq : ∀ t : ℕ, di f i (assign (S t)) = (φ (base t + w i) - φ (base t - w i)) / 2 := by
      intro t; unfold di f
      have hf_upd : ∀ c : Bool, ∑ r : Fin n, w r * sgn (Function.update (assign (S t)) i c r) =
          base t + w i * sgn c := fun c => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        have hrest : ∑ r ∈ Finset.univ.erase i, w r * sgn (Function.update (assign (S t)) i c r) = base t :=
          Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hrest]; ring
      rw [hf_upd false, hf_upd true]; simp [sgn]; ring_nf
    have htele : ∀ k : ℕ, k ≤ m →
        ∑ t ∈ Finset.range (k + 1), di f i (assign (S t)) ≤ (φ (base k + w i) - φ (base 0 - w i)) / 2 := by
      intro k; induction k with
      | zero => intro _; simp [hdi_eq]
      | succ k ihk =>
        intro hk
        rw [Finset.sum_range_succ, hdi_eq (k + 1)]
        have hih := ihk (Nat.le_of_succ_le hk)
        have hmono := hφ (hstep k hk)
        linarith
    have hfin : ∑ t : Fin (m + 1), di f i (assign (S t.val)) =
        ∑ t ∈ Finset.range (m + 1), di f i (assign (S t)) :=
      (Fin.sum_univ_eq_sum_range (fun t => di f i (assign (S t))) (m + 1))
    rw [show (∑ t : Fin (m + 1), di f i (assign ((Finset.univ.filter fun u : Fin m => u.val < t.val).image π))) =
        ∑ t : Fin (m + 1), di f i (assign (S t.val)) from rfl, hfin]
    have hbd1 : φ (base m + w i) ≤ 1 := by
      have heq : base m + w i = ∑ r : Fin n, w r * sgn (Function.update (assign (S m)) i false r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        have hrest : ∑ r ∈ Finset.univ.erase i, w r * sgn (Function.update (assign (S m)) i false r) = base m :=
          Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hrest]; simp [sgn]; ring
      rw [heq]; exact (abs_le.mp (hf1 _)).2
    have hbd0 : -1 ≤ φ (base 0 - w i) := by
      have heq : base 0 - w i = ∑ r : Fin n, w r * sgn (Function.update (assign (S 0)) i true r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        have hrest : ∑ r ∈ Finset.univ.erase i, w r * sgn (Function.update (assign (S 0)) i true r) = base 0 :=
          Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hrest]; simp [sgn]; ring
      rw [heq]; exact (abs_le.mp (hf1 _)).1
    linarith [htele m le_rfl]
  -- Sum hchain over all m! permutations
  have hlym_sum : ∑ A : Finset (Fin m),
      ((A.card.factorial * (m - A.card).factorial : ℕ) : ℝ) * di f i (assign A) ≤ (m.factorial : ℝ) := by
    have h1 : ∑ π : Equiv.Perm (Fin m),
        ∑ t : Fin (m + 1), di f i (assign ((Finset.univ.filter fun u : Fin m => u.val < t.val).image π)) ≤
        (m.factorial : ℝ) := by
      calc _ ≤ ∑ _π : Equiv.Perm (Fin m), (1 : ℝ) := Finset.sum_le_sum fun π _ => hchain π
        _ = (m.factorial : ℝ) := by simp [Fintype.card_perm]
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_comm]
    have hdouble : ∀ A : Finset (Fin m),
        ((A.card.factorial * (m - A.card).factorial : ℕ) : ℝ) * di f i (assign A) =
        ∑ t : Fin (m + 1), ∑ π : Equiv.Perm (Fin m),
          if (Finset.univ.filter fun u : Fin m => u.val < t.val).image π = A then di f i (assign A) else 0 := by
      intro A
      have hAlt : A.card < m + 1 := Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)
      rw [Finset.sum_eq_single ⟨A.card, hAlt⟩]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_perm_fixing_prefix A]
      · intro t _ ht
        refine Finset.sum_eq_zero fun π _ => ?_
        rw [if_neg]; intro heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_image_of_injective _ π.injective] at hc
        have hSc : (Finset.univ.filter fun u : Fin m => u.val < t.val).card = t.val := by
          have hbij : (Finset.univ.filter fun u : Fin m => u.val < t.val).card = (Finset.range t.val).card := by
            refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
            · intro u hu; simp at hu ⊢; exact hu
            · intro u₁ _ u₂ _ h; exact Fin.ext h
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨⟨k, lt_of_lt_of_le hk (Nat.le_of_lt_succ t.isLt)⟩, by simp [hk], rfl⟩
          rw [hbij, Finset.card_range]
        rw [hSc] at hc; exact ht (Fin.ext hc)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdouble]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp
  have hmid_pos : (0 : ℝ) < (m.choose (m / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self m 2)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hsum_le : ∑ A : Finset (Fin m), di f i (assign A) ≤ (m.choose (m / 2) : ℝ) := by
    have hpt : ∀ A : Finset (Fin m),
        (m.factorial : ℝ) * di f i (assign A) ≤
        (m.choose (m / 2) : ℝ) * (((A.card.factorial * (m - A.card).factorial : ℕ) : ℝ) * di f i (assign A)) := by
      intro A
      have hAle : A.card ≤ m := by simpa using Finset.card_le_univ A
      have hch : (m.choose A.card : ℝ) * ((A.card.factorial * (m - A.card).factorial : ℕ) : ℝ) =
          (m.factorial : ℝ) := by
        rw [Nat.cast_mul, ← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hAle
      have hmid : (m.choose A.card : ℝ) ≤ (m.choose (m / 2) : ℝ) := by
        exact_mod_cast Nat.choose_le_middle A.card m
      have hdi_nn : 0 ≤ di f i (assign A) := ridge_di_nonneg hφ hw i (assign A)
      have hfac_nn : (0 : ℝ) ≤ ((A.card.factorial * (m - A.card).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← hch, mul_assoc]
      exact mul_le_mul_of_nonneg_right hmid (mul_nonneg hfac_nn hdi_nn)
    have hs := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => hpt A
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
    have h2 : (m.factorial : ℝ) * ∑ A : Finset (Fin m), di f i (assign A) ≤
        (m.choose (m / 2) : ℝ) * (m.factorial : ℝ) :=
      hs.trans (mul_le_mul_of_nonneg_left hlym_sum hmid_pos.le)
    exact le_of_mul_le_mul_right (by linarith) hfac_pos
  rw [havg_eq]
  have hratio : (1 / (2 : ℝ) ^ m) * ∑ A : Finset (Fin m), di f i (assign A) ≤
      (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_le (by positivity)
  refine hratio.trans ?_
  have hsq := central_binom_sq_le m (m / 2)
  have hnn : 0 ≤ (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m := by positivity
  have hrt : Real.sqrt (((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2) ≤
      Real.sqrt (1 / ((m : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt

private noncomputable def Ppart {n : ℕ} (i : Fin n) (p : ℝ) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ K ∈ (Finset.Iio i).powerset,
    p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card *
      avg (fun y => g (fun j => if j ∈ K then y j else x j))

private lemma avg_avg_subset {n : ℕ} (K : Finset (Fin n)) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    avg (fun x => avg (fun y => F (fun j => if j ∈ K then y j else x j)
        (fun j => if j ∈ K then x j else y j))) =
      avg (fun x => avg (fun y => F x y)) := by
  have hinv : Function.Involutive (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      ((fun j => if j ∈ K then p.2 j else p.1 j), (fun j => if j ∈ K then p.1 j else p.2 j))) := by
    rintro ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> (ext j; dsimp only; split_ifs <;> rfl)
  unfold avg; simp_rw [← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc]; congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp hinv.toPerm (fun p => F p.1 p.2)

private lemma fh_Ppart {n : ℕ} (i : Fin n) (p : ℝ) (g : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    fh (Ppart i p g) T = p ^ (T ∩ Finset.Iio i).card * fh g T := by
  unfold fh Ppart
  have hswap : avg (fun x => (∑ K ∈ (Finset.Iio i).powerset,
      p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card *
        avg (fun y => g (fun j => if j ∈ K then y j else x j))) * chi T x) =
      ∑ K ∈ (Finset.Iio i).powerset,
        p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card *
          avg (fun x => avg (fun y => g (fun j => if j ∈ K then y j else x j) * chi T x)) := by
    simp_rw [Finset.sum_mul, avg_sum]; refine Finset.sum_congr rfl fun K _ => ?_
    have hrew : (fun x => p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card *
        avg (fun y => g (fun j => if j ∈ K then y j else x j)) * chi T x) =
        fun x => (p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card) *
          (avg (fun y => g (fun j => if j ∈ K then y j else x j)) * chi T x) :=
      funext fun _ => by ring
    rw [hrew, avg_const_mul]; congr 1; refine congrArg avg (funext fun x => ?_)
    rw [mul_comm, ← avg_const_mul]; exact congrArg avg (funext fun y => mul_comm _ _)
  rw [hswap]
  have hK : ∀ K ∈ (Finset.Iio i).powerset,
      avg (fun x => avg (fun y => g (fun j => if j ∈ K then y j else x j) * chi T x)) =
      if Disjoint T K then fh g T else 0 := by
    intro K _
    have hchi : ∀ x y : Fin n → Bool,
        chi T x = chi (T \ K) (fun j => if j ∈ K then y j else x j) *
          chi (T ∩ K) (fun j => if j ∈ K then x j else y j) := fun x y => by
      unfold chi
      have h1 : ∏ j ∈ T \ K, sgn (if j ∈ K then y j else x j) = ∏ j ∈ T \ K, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_sdiff.mp hj).2]
      have h2 : ∏ j ∈ T ∩ K, sgn (if j ∈ K then x j else y j) = ∏ j ∈ T ∩ K, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by rw [if_pos (Finset.mem_inter.mp hj).2]
      have hdisj : Disjoint (T \ K) (T ∩ K) :=
        Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [h1, h2, ← Finset.prod_union hdisj, Finset.sdiff_union_inter]
    have hrew : avg (fun x => avg (fun y => g (fun j => if j ∈ K then y j else x j) * chi T x)) =
        avg (fun x => avg (fun y =>
          (g (fun j => if j ∈ K then y j else x j) *
            chi (T \ K) (fun j => if j ∈ K then y j else x j)) *
          chi (T ∩ K) (fun j => if j ∈ K then x j else y j))) := by
      refine congrArg avg (funext fun x => congrArg avg (funext fun y => ?_))
      rw [hchi x y]; ring
    rw [hrew, avg_avg_subset K (fun a b => (g a * chi (T \ K) a) * chi (T ∩ K) b)]
    have hfac : avg (fun x => avg (fun y => (g x * chi (T \ K) x) * chi (T ∩ K) y)) =
        fh g (T \ K) * avg (fun y => chi (T ∩ K) y) := by
      simp_rw [avg_const_mul]
      rw [show (fun x => (g x * chi (T \ K) x) * avg (fun y => chi (T ∩ K) y)) =
          fun x => avg (fun y => chi (T ∩ K) y) * (g x * chi (T \ K) x) from funext fun _ => mul_comm _ _,
        avg_const_mul]; unfold fh; ring
    rw [hfac, avg_chi]
    by_cases hd : Disjoint T K
    · rw [if_pos hd, Finset.disjoint_iff_inter_eq_empty.mp hd, if_pos rfl, mul_one,
        Finset.sdiff_eq_self_of_disjoint hd]
    · rw [if_neg hd, if_neg (fun h => hd (Finset.disjoint_iff_inter_eq_empty.mpr h)), mul_zero]
  rw [Finset.sum_congr rfl fun K hKm => by rw [hK K hKm]]
  have hsum_w : ∑ K ∈ (Finset.Iio i).powerset,
      p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card * (if Disjoint T K then fh g T else 0) =
      (∑ K ∈ (Finset.Iio i).powerset,
        ∏ j ∈ Finset.Iio i, if j ∈ K then (if j ∈ T then 0 else 1 - p) else p) * fh g T := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun K hK => ?_
    have hKsub : K ⊆ Finset.Iio i := Finset.mem_powerset.mp hK
    have hprod : ∏ j ∈ Finset.Iio i, (if j ∈ K then (if j ∈ T then (0 : ℝ) else 1 - p) else p) =
        if Disjoint T K then p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card else 0 := by
      by_cases hd : Disjoint T K
      · rw [if_pos hd]
        have h1 : ∀ j ∈ Finset.Iio i,
            (if j ∈ K then (if j ∈ T then (0 : ℝ) else 1 - p) else p) =
            if j ∈ K then 1 - p else p := fun j _ => by
          by_cases hj : j ∈ K
          · rw [if_pos hj, if_pos hj, if_neg (Finset.disjoint_right.mp hd hj)]
          · simp [hj]
        rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hf1 : (Finset.Iio i).filter (fun j => j ∈ K) = K := by
          ext j; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hKsub h, h⟩⟩
        have hf2 : (Finset.Iio i).filter (fun j => j ∉ K) = Finset.Iio i \ K := by
          ext j; simp [Finset.mem_sdiff]
        rw [hf1, hf2]; ring
      · rw [if_neg hd]
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨j₀, hj₀T, hj₀K⟩ := hd
        exact Finset.prod_eq_zero (hKsub hj₀K) (by simp [hj₀K, hj₀T])
    rw [hprod]; by_cases hd : Disjoint T K <;> simp [hd]
  rw [hsum_w, sum_powerset_prod_ite]
  congr 1
  have hpt : ∀ j ∈ Finset.Iio i, (if j ∈ T then (0 : ℝ) else 1 - p) + p = if j ∈ T then p else 1 :=
    fun j _ => by by_cases hj : j ∈ T <;> simp [hj]
  rw [Finset.prod_congr rfl hpt, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1; congr 1; ext j; simp [and_comm]

private lemma Ppart_L2_contraction {n : ℕ} (i : Fin n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (Fin n → Bool) → ℝ) :
    avg (fun x => Ppart i p g x ^ 2) ≤ avg (fun x => g x ^ 2) := by
  rw [← parseval, ← parseval]; simp_rw [fh_Ppart]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [mul_pow]
  have h1 : (p ^ (T ∩ Finset.Iio i).card) ^ 2 ≤ 1 := by
    have : p ^ (T ∩ Finset.Iio i).card ≤ 1 := pow_le_one₀ hp0 hp1
    have hnn : 0 ≤ p ^ (T ∩ Finset.Iio i).card := pow_nonneg hp0 _
    nlinarith
  nlinarith [sq_nonneg (fh g T)]

private lemma Ppart_avg_eq {n : ℕ} (i : Fin n) (p : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (Ppart i p g) = avg g := by
  have h := fh_Ppart i p g ∅
  simpa [fh, chi] using h

private lemma Ppart_nonneg {n : ℕ} (i : Fin n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) (x : Fin n → Bool) :
    0 ≤ Ppart i p g x :=
  Finset.sum_nonneg fun K _ => mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
    (avg_nonneg fun y => hg _)

private lemma Ppart_add {n : ℕ} (i : Fin n) (p : ℝ) (g₁ g₂ : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    Ppart i p (fun y => g₁ y + g₂ y) x = Ppart i p g₁ x + Ppart i p g₂ x := by
  unfold Ppart; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [avg_add, mul_add]

private lemma Ppart_ridge_bound {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ r, 0 ≤ w r)
    (hf1 : ∀ x : Fin n → Bool, |φ (∑ r, w r * sgn (x r))| ≤ 1)
    (i : Fin n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : Fin n → Bool) :
    Ppart i p (di (fun z => φ (∑ r, w r * sgn (z r))) i) x ≤
      1 / Real.sqrt (((i.val : ℝ) + 1) * (1 - p)) := by
  let g := di (fun z => φ (∑ r, w r * sgn (z r))) i
  have hq : 0 < 1 - p := by linarith
  have hw_sum : ∑ K ∈ (Finset.Iio i).powerset,
      p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card = 1 := by
    have h1 := sum_powerset_prod_ite (Finset.Iio i) (fun _ => 1 - p) (fun _ => p)
    have h2 : ∑ K ∈ (Finset.Iio i).powerset,
        p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card =
        ∑ K ∈ (Finset.Iio i).powerset, ∏ j ∈ Finset.Iio i, (if j ∈ K then 1 - p else p) := by
      refine Finset.sum_congr rfl fun K hK => ?_
      have hKsub : K ⊆ Finset.Iio i := Finset.mem_powerset.mp hK
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hf1' : (Finset.Iio i).filter (fun j => j ∈ K) = K := by
        ext j; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hKsub h, h⟩⟩
      have hf2' : (Finset.Iio i).filter (fun j => j ∉ K) = Finset.Iio i \ K := by
        ext j; simp [Finset.mem_sdiff]
      rw [hf1', hf2']; ring
    rw [h2, h1]; simp
  have hstep1 : Ppart i p g x ≤ ∑ K ∈ (Finset.Iio i).powerset,
      (p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card) * (1 / Real.sqrt ((K.card : ℝ) + 1)) := by
    unfold Ppart
    refine Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left
      (real_lym_chain_sperner hφ hant hw hf1 (Finset.mem_powerset.mp hK) x)
      (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq.le _))
  -- Cauchy–Schwarz on weighted sum
  have hcs : (∑ K ∈ (Finset.Iio i).powerset,
        (p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card) * (1 / Real.sqrt ((K.card : ℝ) + 1))) ^ 2 ≤
      ∑ K ∈ (Finset.Iio i).powerset,
        (p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card) * (1 / ((K.card : ℝ) + 1)) := by
    let wt : Finset (Fin n) → ℝ := fun K => p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card
    have hwt_nn : ∀ K, 0 ≤ wt K := fun K => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq.le _)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iio i).powerset
      (fun K => Real.sqrt (wt K)) (fun K => Real.sqrt (wt K) * (1 / Real.sqrt ((K.card : ℝ) + 1)))
    have hlhs : ∑ K ∈ (Finset.Iio i).powerset,
        Real.sqrt (wt K) * (Real.sqrt (wt K) * (1 / Real.sqrt ((K.card : ℝ) + 1))) =
        ∑ K ∈ (Finset.Iio i).powerset, wt K * (1 / Real.sqrt ((K.card : ℝ) + 1)) :=
      Finset.sum_congr rfl fun K _ => by rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn K)]
    have hrhs1 : ∑ K ∈ (Finset.Iio i).powerset, Real.sqrt (wt K) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hwt_nn _)]; exact hw_sum
    have hrhs2 : ∑ K ∈ (Finset.Iio i).powerset,
        (Real.sqrt (wt K) * (1 / Real.sqrt ((K.card : ℝ) + 1))) ^ 2 =
        ∑ K ∈ (Finset.Iio i).powerset, wt K * (1 / ((K.card : ℝ) + 1)) :=
      Finset.sum_congr rfl fun K _ => by
        rw [mul_pow, Real.sq_sqrt (hwt_nn K), one_div, inv_pow, Real.sq_sqrt (by positivity), ← one_div]
    rw [hlhs, hrhs1, hrhs2, one_mul] at h1; exact h1
  -- Exact binomial identity E[1/(B + 1)] ≤ 1 / ((i.val + 1) * (1 - p))
  have hbinom : ∑ K ∈ (Finset.Iio i).powerset,
      (p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card) * (1 / ((K.card : ℝ) + 1)) ≤
      1 / (((i.val : ℝ) + 1) * (1 - p)) := by
    have hcard_Iio : (Finset.Iio i).card = i.val := by simp [Fin.card_Iio]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (i.val + 1))
      (fun K hK => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_Iio ▸ Finset.card_le_card (Finset.mem_powerset.mp hK))))]
    have hterm : ∀ r ∈ Finset.range (i.val + 1),
        ∑ K ∈ (Finset.Iio i).powerset.filter (fun K => K.card = r),
          p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card * (1 / ((K.card : ℝ) + 1)) =
        ((i.val + 1).choose (r + 1) : ℝ) * p ^ (i.val - r) * (1 - p) ^ (r + 1) /
          (((i.val : ℝ) + 1) * (1 - p)) := by
      intro r hr
      have hrle : r ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hcon : ∑ K ∈ (Finset.Iio i).powerset.filter (fun K => K.card = r),
            p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card * (1 / ((K.card : ℝ) + 1)) =
          ∑ _K ∈ (Finset.Iio i).powerset.filter (fun K => K.card = r),
            p ^ (i.val - r) * (1 - p) ^ r * (1 / ((r : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun K hK => ?_
        have hKsub : K ⊆ Finset.Iio i := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        have hKr : K.card = r := (Finset.mem_filter.mp hK).2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKsub, hcard_Iio, hKr]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      have hcard_f : ((Finset.Iio i).powerset.filter (fun K => K.card = r)).card = i.val.choose r := by
        rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, hcard_Iio]
      rw [hcard_f]
      have hch : ((r : ℝ) + 1) * ((i.val + 1).choose (r + 1) : ℝ) =
          ((i.val : ℝ) + 1) * (i.val.choose r : ℝ) := by
        exact_mod_cast succ_mul_choose i.val r
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hi1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
      rw [pow_succ, eq_div_iff (mul_ne_zero hi1.ne' hq.ne')]
      calc (i.val.choose r : ℝ) * (p ^ (i.val - r) * (1 - p) ^ r * (1 / ((r : ℝ) + 1))) *
              (((i.val : ℝ) + 1) * (1 - p))
          = (((i.val : ℝ) + 1) * (i.val.choose r : ℝ)) / ((r : ℝ) + 1) *
              (p ^ (i.val - r) * ((1 - p) ^ r * (1 - p))) := by ring
        _ = (((r : ℝ) + 1) * ((i.val + 1).choose (r + 1) : ℝ)) / ((r : ℝ) + 1) *
              (p ^ (i.val - r) * ((1 - p) ^ r * (1 - p))) := by rw [← hch]
        _ = ((i.val + 1).choose (r + 1) : ℝ) * p ^ (i.val - r) * ((1 - p) ^ r * (1 - p)) := by
            rw [mul_div_cancel_left₀ _ hr1.ne']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hbin : ((1 - p) + p) ^ (i.val + 1) =
        ∑ k ∈ Finset.range (i.val + 2), ((i.val + 1).choose k : ℝ) * (1 - p) ^ k * p ^ (i.val + 1 - k) := by
      rw [add_pow]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [sub_add_cancel, one_pow, Finset.sum_range_succ'] at hbin
    have hshift : ∑ r ∈ Finset.range (i.val + 1),
          ((i.val + 1).choose (r + 1) : ℝ) * p ^ (i.val - r) * (1 - p) ^ (r + 1) =
        ∑ k ∈ Finset.range (i.val + 1),
          ((i.val + 1).choose (k + 1) : ℝ) * (1 - p) ^ (k + 1) * p ^ (i.val + 1 - (k + 1)) :=
      Finset.sum_congr rfl fun r _ => by rw [Nat.succ_sub_succ]; ring
    rw [hshift]
    have hp_nn : 0 ≤ ((i.val + 1).choose 0 : ℝ) * (1 - p) ^ 0 * p ^ (i.val + 1 - 0) := by
      simp [pow_nonneg hp0]
    linarith
  have hsq_tot := hcs.trans hbinom
  have hnn : 0 ≤ ∑ K ∈ (Finset.Iio i).powerset,
      (p ^ (Finset.Iio i \ K).card * (1 - p) ^ K.card) * (1 / Real.sqrt ((K.card : ℝ) + 1)) :=
    Finset.sum_nonneg fun K _ => mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq.le _)) (by positivity)
  have hrt := Real.sqrt_le_sqrt hsq_tot
  rw [Real.sqrt_sq hnn, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt
  exact hstep1.trans hrt

/-! ### Part 3: Zero-Integral Geometric Threshold Split, Non-Overlapping Poincaré, & Gibbs Prior -/

private lemma exists_geom_index {r x : ℝ} (hr : 1 < r) (hx : 1 ≤ x) :
    ∃ K : ℕ, r ^ K ≤ x ∧ x < r ^ (K + 1) := by
  have hex : ∃ m : ℕ, x < r ^ m := by
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ]; push_cast
        have h1 : (1 + (m : ℝ) * (r - 1)) * r ≤ r ^ m * r :=
          mul_le_mul_of_nonneg_right ihm (by linarith)
        have h2 : 0 ≤ (m : ℝ) * (r - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
        linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((x - 1) / (r - 1))
    have h2 : x - 1 < (m : ℝ) * (r - 1) := (div_lt_iff₀ (by linarith : 0 < r - 1)).mp hm
    exact ⟨m, by linarith [hbern m]⟩
  classical
  let m := Nat.find hex
  have hm_lt : x < r ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.le_zero.mp h0
    rw [hm0, pow_zero] at hm_lt; linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ (x < r ^ (m - 1)) := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    exact not_lt.mp hnot
  · rwa [Nat.sub_add_cancel hm_pos]

private lemma lem_2B_2_LB {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (K : ℕ)
    (hK_lt : ((i.val : ℝ) + 1) / 16 < (51 / 50 : ℝ) ^ (K + 1)) :
    let r : ℝ := 51 / 50
    let c₀ : ℝ := 16 * r ^ 2 * 2 * Real.exp 1
    let pk : ℕ → ℝ := fun k => 1 - r ^ (-(k + 1 : ℤ))
    (∑ S : Finset (Fin n),
      if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0) ≤
    Real.log r * ∑ k ∈ Finset.range K, avg (fun x => Ppart i (pk k) (di f i) x ^ 2) := by
  intro r c₀ pk
  have hr1 : 1 < r := by dsimp [r]; norm_num
  have hrpos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hlogr_le : Real.log r ≤ 1 / 50 := by
    have := Real.log_le_sub_one_of_pos hrpos
    dsimp [r] at this ⊢; linarith
  have hi_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hpk0 : ∀ k, 0 ≤ pk k := fun k => by
    dsimp [pk]
    rw [sub_nonneg, show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_le_one₀ (pow_pos hrpos _)]
    exact one_le_pow₀ hr1.le
  have havg_parseval : ∀ k, avg (fun x => Ppart i (pk k) (di f i) x ^ 2) =
      ∑ S : Finset (Fin n), if i ∈ S then fh f S ^ 2 * (pk k) ^ (2 * (S ∩ Finset.Iio i).card) else 0 := by
    intro k; rw [← parseval]; simp_rw [fh_Ppart, fh_di]
    have hite : ∀ T : Finset (Fin n),
        (pk k ^ (T ∩ Finset.Iio i).card * (if i ∈ T then (0 : ℝ) else fh f (insert i T))) ^ 2 =
        if i ∉ T then fh f (insert i T) ^ 2 * pk k ^ (2 * ((insert i T) ∩ Finset.Iio i).card) else 0 := by
      intro T; by_cases hiT : i ∈ T
      · simp [hiT]
      · rw [if_neg hiT, if_pos hiT, mul_pow, ← pow_mul, mul_comm _ 2]
        have hinter : (insert i T) ∩ Finset.Iio i = T ∩ Finset.Iio i := by
          ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Iio]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left h2.ne, h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hinter]; ring
    simp_rw [hite]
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
  simp_rw [havg_parseval]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hiS : i ∈ S
  · rw [if_pos hiS]
    have hSrew : ∑ k ∈ Finset.range K,
        (if i ∈ S then fh f S ^ 2 * pk k ^ (2 * (S ∩ Finset.Iio i).card) else 0) =
        fh f S ^ 2 * ∑ k ∈ Finset.range K, pk k ^ (2 * (S ∩ Finset.Iio i).card) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [if_pos hiS]
    conv_rhs => rw [hSrew, ← mul_assoc, mul_comm (Real.log r), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    set d := (S ∩ Finset.Iio i).card
    have hd_lt : (d : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hSpos : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr ⟨i, hiS⟩
    have hsum_nn : 0 ≤ Real.log r * ∑ k ∈ Finset.range K, pk k ^ (2 * d) :=
      mul_nonneg hlogr_pos.le (Finset.sum_nonneg fun k _ => pow_nonneg (hpk0 k) _)
    refine max_le hsum_nn ?_
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0]; simp only [mul_zero, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      conv_rhs => rw [mul_comm, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      have h1 : ((i.val : ℝ) + 1) / (16 * r) < r ^ K := by
        rw [div_lt_iff₀ (by positivity)]
        have := hK_lt; rw [div_lt_iff₀ (by norm_num)] at this
        change ((i.val : ℝ) + 1) < r ^ (K + 1) * 16 at this
        rw [pow_succ] at this; linarith
      have h2 : ((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)) ≤ ((i.val : ℝ) + 1) / (16 * r) := by
        refine div_le_div_of_nonneg_left hi_pos.le (by positivity) ?_
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        dsimp [c₀, r]; nlinarith
      linarith
    · have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := exists_geom_index hr1 (show (1 : ℝ) ≤ 2 * (d : ℝ) by linarith)
      set k₁ := k₀ + 1
      have hk₁_ge : 2 * (d : ℝ) ≤ r ^ k₁ := hk₀_lt.le
      have hk₁_lt : r ^ k₁ ≤ r * (2 * (d : ℝ)) := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hk₀_le hrpos.le
      by_cases hKk : K ≤ k₁
      · have hlt1 : ((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have h1 : ((i.val : ℝ) + 1) / 16 < r ^ (K + 1) := hK_lt
          have h2 : r ^ (K + 1) ≤ r ^ (k₁ + 1) := pow_le_pow_right₀ hr1.le (Nat.succ_le_succ hKk)
          have h3 : r ^ (k₁ + 1) ≤ r ^ 2 * (2 * (d : ℝ)) := by
            rw [pow_succ, pow_two]; nlinarith
          have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h4 : ((i.val : ℝ) + 1) ≤ 16 * (r ^ 2 * (2 * (d : ℝ))) := by
            have := lt_of_lt_of_le h1 (h2.trans h3)
            rw [div_lt_iff₀ (by norm_num)] at this; linarith
          dsimp [c₀]
          have h5 : 16 * (r ^ 2 * (2 * (d : ℝ))) ≤ 16 * r ^ 2 * 2 * (S.card : ℝ) := by
            have : (0 : ℝ) ≤ 16 * r ^ 2 * 2 := by positivity
            nlinarith
          have h6 : 16 * r ^ 2 * 2 * (S.card : ℝ) ≤ 16 * r ^ 2 * 2 * Real.exp 1 * (S.card : ℝ) := by
            have : (0 : ℝ) ≤ 16 * r ^ 2 * 2 * (S.card : ℝ) := by positivity
            nlinarith
          linarith
        exact (Real.log_nonpos (by positivity) hlt1).trans hsum_nn
      · push Not at hKk
        have hdrop : ∑ k ∈ Finset.Ico k₁ K, pk k ^ (2 * d) ≤ ∑ k ∈ Finset.range K, pk k ^ (2 * d) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun k _ _ => pow_nonneg (hpk0 k) _
        have hbern : ∀ k ∈ Finset.Ico k₁ K, 1 - 2 * (d : ℝ) * (r⁻¹) ^ (k + 1) ≤ pk k ^ (2 * d) := by
          intro k _
          have hx1 : -1 ≤ -(r⁻¹ ^ (k + 1)) := by
            have : (r⁻¹) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr1.le)
            linarith
          have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(r⁻¹ ^ (k + 1))) (2 * d)
          have hpk_eq : pk k = 1 + -(r⁻¹ ^ (k + 1)) := by
            dsimp [pk]
            rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
              zpow_neg, zpow_natCast, inv_pow]; ring
          rw [hpk_eq]; push_cast at hb; linarith
        have hgeom : ∑ k ∈ Finset.Ico k₁ K, (r⁻¹) ^ (k + 1) ≤ (r⁻¹) ^ k₁ / (r - 1) := by
          have hshift : ∑ k ∈ Finset.Ico k₁ K, (r⁻¹) ^ (k + 1) =
              (r⁻¹) ^ (k₁ + 1) * ∑ j ∈ Finset.range (K - k₁), (r⁻¹) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - k₁) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
            · intro a ha b hb heq; rw [Finset.mem_Ico] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨k₁ + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left _ _⟩
            · intro k hk; rw [Finset.mem_Ico] at hk
              rw [← pow_add]; congr 1; omega
          rw [hshift, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hr1))]
          have h1mr : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
          have hle : ((r⁻¹) ^ (K - k₁) - 1) / (r⁻¹ - 1) ≤ 1 / (1 - r⁻¹) := by
            rw [show ((r⁻¹) ^ (K - k₁) - 1) / (r⁻¹ - 1) = (1 - (r⁻¹) ^ (K - k₁)) / (1 - r⁻¹) by
              field_simp; ring]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hrpos.le) (K - k₁)]) h1mr.le
          calc (r⁻¹) ^ (k₁ + 1) * (((r⁻¹) ^ (K - k₁) - 1) / (r⁻¹ - 1))
              ≤ (r⁻¹) ^ (k₁ + 1) * (1 / (1 - r⁻¹)) :=
                mul_le_mul_of_nonneg_left hle (pow_nonneg (by positivity) _)
            _ = (r⁻¹) ^ k₁ / (r - 1) := by
                rw [pow_succ]; have hrne : r - 1 ≠ 0 := by linarith
                field_simp
        have hsum_ico : ((K - k₁ : ℕ) : ℝ) - 1 / (r - 1) ≤ ∑ k ∈ Finset.Ico k₁ K, pk k ^ (2 * d) := by
          calc ((K - k₁ : ℕ) : ℝ) - 1 / (r - 1)
              ≤ ((K - k₁ : ℕ) : ℝ) - 2 * (d : ℝ) * ((r⁻¹) ^ k₁ / (r - 1)) := by
                have h1 : 2 * (d : ℝ) * (r⁻¹) ^ k₁ ≤ 1 := by
                  rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hrpos _)]; exact hk₁_ge
                have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ r - 1 by linarith)
                have heq : 2 * (d : ℝ) * ((r⁻¹) ^ k₁ / (r - 1)) = (2 * (d : ℝ) * (r⁻¹) ^ k₁) / (r - 1) := by ring
                linarith
            _ ≤ ((K - k₁ : ℕ) : ℝ) - 2 * (d : ℝ) * ∑ k ∈ Finset.Ico k₁ K, (r⁻¹) ^ (k + 1) := by
                nlinarith
            _ = ∑ k ∈ Finset.Ico k₁ K, (1 - 2 * (d : ℝ) * (r⁻¹) ^ (k + 1)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
                  ← Finset.mul_sum]
            _ ≤ ∑ k ∈ Finset.Ico k₁ K, pk k ^ (2 * d) := Finset.sum_le_sum hbern
        have hmul := mul_le_mul_of_nonneg_left (hsum_ico.trans hdrop) hlogr_pos.le
        have herr : Real.log r * (1 / (r - 1)) ≤ 1 := by
          have hrm : r - 1 = 1 / 50 := by dsimp [r]; norm_num
          rw [hrm]; linarith
        have hlog_ge : Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) ≤
            Real.log r * ((K - k₁ : ℕ) : ℝ) - 1 := by
          have hlog_rhs : Real.log r * ((K - k₁ : ℕ) : ℝ) - 1 =
              Real.log (r ^ K / (r ^ k₁ * Real.exp 1)) := by
            rw [Real.log_div (pow_pos hrpos _).ne' (mul_pos (pow_pos hrpos _) (Real.exp_pos 1)).ne',
              Real.log_mul (pow_pos hrpos _).ne' (Real.exp_pos 1).ne', Real.log_exp,
              Real.log_pow, Real.log_pow, Nat.cast_sub hKk.le]; ring
          rw [hlog_rhs]
          refine Real.log_le_log (by positivity) ?_
          have h1 : ((i.val : ℝ) + 1) / (16 * r) ≤ r ^ K := by
            rw [div_le_iff₀ (by positivity)]
            have := hK_lt; rw [div_lt_iff₀ (by norm_num)] at this
            change ((i.val : ℝ) + 1) < r ^ (K + 1) * 16 at this
            rw [pow_succ] at this; linarith
          have h2 : r ^ k₁ * Real.exp 1 ≤ r * (2 * (S.card : ℝ)) * Real.exp 1 := by
            have hle : r ^ k₁ ≤ r * (2 * (S.card : ℝ)) :=
              hk₁_lt.trans (mul_le_mul_of_nonneg_left (by linarith) hrpos.le)
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos 1).le
          calc ((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))
              = (((i.val : ℝ) + 1) / (16 * r)) / (r * (2 * (S.card : ℝ)) * Real.exp 1) := by
                dsimp [c₀]; field_simp
            _ ≤ r ^ K / (r ^ k₁ * Real.exp 1) :=
                div_le_div₀ (by positivity) h1 (mul_pos (pow_pos hrpos _) (Real.exp_pos 1)) h2
        linarith
  · rw [if_neg hiS]
    refine mul_nonneg hlogr_pos.le (Finset.sum_nonneg fun k _ => by rw [if_neg hiS])

private lemma lem_2B_2_UB {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ r, 0 ≤ w r)
    (hf1 : ∀ x : Fin n → Bool, |φ (∑ r, w r * sgn (x r))| ≤ 1) (i : Fin n) (K : ℕ)
    (hci : (16 : ℝ) ≤ (i.val : ℝ) + 1)
    (hK_le : (51 / 50 : ℝ) ^ K ≤ ((i.val : ℝ) + 1) / 16) :
    let f : (Fin n → Bool) → ℝ := fun z => φ (∑ r, w r * sgn (z r))
    let r : ℝ := 51 / 50
    let pk : ℕ → ℝ := fun k => 1 - r ^ (-(k + 1 : ℤ))
    let aᵢ : ℝ := min 1 (16 / ((i.val : ℝ) + 1))
    Real.log r * ∑ k ∈ Finset.range K, avg (fun x => Ppart i (pk k) (di f i) x ^ 2) ≤
    avg (fun x => di f i x ^ 2 * min (Real.log (1 / aᵢ)) (Real.log (1 / di f i x ^ 2))) +
      (104 / 100 : ℝ) * avg (fun x => di f i x ^ 2) := by
  intro f r pk aᵢ
  let g := di f i
  have hg_nn : ∀ x, 0 ≤ g x := fun x => ridge_di_nonneg hφ hw i x
  have hg_le1 : ∀ x, g x ≤ 1 := fun x => (abs_le.mp (di_bound hf1 i x)).2
  have hr1 : 1 < r := by dsimp [r]; norm_num
  have hrpos : 0 < r := by linarith
  have hsqrt_pow : ∀ m : ℕ, Real.sqrt (r ^ m) = Real.sqrt r ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hrpos.le _), ihm]
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hlogr_le : Real.log r ≤ 1 / 50 := by
    have := Real.log_le_sub_one_of_pos hrpos
    dsimp [r] at this ⊢; linarith
  have hi_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hai_pos : 0 < aᵢ := lt_min zero_lt_one (div_pos (by norm_num) hi_pos)
  have hai_le1 : aᵢ ≤ 1 := min_le_left _ _
  have hlog_ai_nn : 0 ≤ Real.log (1 / aᵢ) :=
    Real.log_nonneg ((one_le_div hai_pos).mpr hai_le1)
  have hai_eq : aᵢ = 16 / ((i.val : ℝ) + 1) := min_eq_right ((div_le_one hi_pos).mpr hci)
  have hpk0 : ∀ k, 0 ≤ pk k := fun k => by
    dsimp [pk]
    rw [sub_nonneg, show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_le_one₀ (pow_pos hrpos _)]
    exact one_le_pow₀ hr1.le
  have hpk1 : ∀ k, pk k < 1 := fun k => by
    dsimp [pk]; rw [sub_lt_self_iff]; exact zpow_pos hrpos _
  let tk : ℕ → ℝ := fun k => Real.sqrt (16 * r ^ k / ((i.val : ℝ) + 1))
  let Mk : ℕ → ℝ := fun k => Real.sqrt (r ^ (k + 1) / ((i.val : ℝ) + 1))
  have hstep_k : ∀ k : ℕ,
      avg (fun x => Ppart i (pk k) g x ^ 2) ≤
      avg (fun x => if g x ≤ tk k then g x ^ 2 else 0) +
        2 * Mk k * avg (fun x => if g x ≤ tk k then 0 else g x) := by
    intro k
    let g₁ : (Fin n → Bool) → ℝ := fun x => if g x ≤ tk k then g x else 0
    let g₂ : (Fin n → Bool) → ℝ := fun x => if g x ≤ tk k then 0 else g x
    have hg_split : g = fun x => g₁ x + g₂ x := funext fun x => by
      dsimp [g₁, g₂]; split_ifs <;> ring
    have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x => by dsimp [g₁]; split_ifs <;> [exact hg_nn x; exact le_rfl]
    have hg₂_nn : ∀ x, 0 ≤ g₂ x := fun x => by dsimp [g₂]; split_ifs <;> [exact le_rfl; exact hg_nn x]
    have hM_eq : 1 / Real.sqrt (((i.val : ℝ) + 1) * (1 - pk k)) = Mk k := by
      dsimp [Mk, pk]
      rw [show 1 - (1 - r ^ (-(k + 1 : ℤ))) = (r ^ (k + 1))⁻¹ by
        rw [sub_sub_cancel, show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast],
        ← div_eq_mul_inv, Real.sqrt_div hi_pos.le, one_div_div,
        Real.sqrt_div (pow_nonneg hrpos.le _)]
    have hpt : ∀ x : Fin n → Bool,
        Ppart i (pk k) g x ^ 2 ≤ Ppart i (pk k) g₁ x ^ 2 + 2 * Mk k * Ppart i (pk k) g₂ x := by
      intro x
      have hsum : Ppart i (pk k) g x = Ppart i (pk k) g₁ x + Ppart i (pk k) g₂ x := by
        conv_lhs => rw [hg_split]
        exact Ppart_add i (pk k) g₁ g₂ x
      have hA : 0 ≤ Ppart i (pk k) g₂ x := Ppart_nonneg i (hpk0 k) (hpk1 k).le hg₂_nn x
      have hB : 0 ≤ Ppart i (pk k) g₁ x := Ppart_nonneg i (hpk0 k) (hpk1 k).le hg₁_nn x
      have hAB : Ppart i (pk k) g x ≤ Mk k := by
        rw [← hM_eq]; exact Ppart_ridge_bound hφ hant hw hf1 i (hpk0 k) (hpk1 k) x
      rw [hsum] at hAB ⊢; nlinarith
    calc avg (fun x => Ppart i (pk k) g x ^ 2)
        ≤ avg (fun x => Ppart i (pk k) g₁ x ^ 2 + 2 * Mk k * Ppart i (pk k) g₂ x) := avg_mono hpt
      _ = avg (fun x => Ppart i (pk k) g₁ x ^ 2) + 2 * Mk k * avg (Ppart i (pk k) g₂) := by
          rw [avg_add, avg_const_mul]
      _ ≤ avg (fun x => g₁ x ^ 2) + 2 * Mk k * avg g₂ := by
          rw [Ppart_avg_eq]
          exact add_le_add (Ppart_L2_contraction i (hpk0 k) (hpk1 k).le g₁) le_rfl
      _ = avg (fun x => if g x ≤ tk k then g x ^ 2 else 0) +
            2 * Mk k * avg (fun x => if g x ≤ tk k then 0 else g x) := by
          congr 1; exact congrArg avg (funext fun x => by dsimp [g₁]; split_ifs <;> simp)
  have hpt1 : ∀ x : Fin n → Bool,
      Real.log r * ∑ k ∈ Finset.range K, (if g x ≤ tk k then g x ^ 2 else 0) ≤
      g x ^ 2 * min (Real.log (1 / aᵢ)) (Real.log (1 / g x ^ 2)) := by
    intro x
    rcases (hg_nn x).eq_or_lt with h0 | hy_pos
    · simp [← h0]
    · set y := g x
      let Sy := (Finset.range K).filter fun k => y ≤ tk k
      have hrew : ∑ k ∈ Finset.range K, (if y ≤ tk k then y ^ 2 else 0) = (Sy.card : ℝ) * y ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hrew, show Real.log r * ((Sy.card : ℝ) * y ^ 2) = y ^ 2 * ((Sy.card : ℝ) * Real.log r) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hSy : Sy.Nonempty
      · let kstar := Sy.min' hSy
        have hkstar_mem : kstar ∈ Sy := Finset.min'_mem Sy hSy
        have hkstar_lt : kstar < K := Finset.mem_range.mp (Finset.mem_filter.mp hkstar_mem).1
        have hsub : Sy ⊆ Finset.Ico kstar K := fun k hk =>
          Finset.mem_Ico.mpr ⟨Finset.min'_le Sy k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
        have hcard_le : Sy.card ≤ K - kstar := by
          simpa [Nat.card_Ico] using Finset.card_le_card hsub
        have hcard_leK : (Sy.card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (hcard_le.trans (Nat.sub_le K kstar))
        have hb1 : (Sy.card : ℝ) * Real.log r ≤ Real.log (1 / aᵢ) := by
          rw [hai_eq, one_div_div]
          calc (Sy.card : ℝ) * Real.log r ≤ (K : ℝ) * Real.log r :=
                mul_le_mul_of_nonneg_right hcard_leK hlogr_pos.le
            _ = Real.log (r ^ K) := (Real.log_pow r K).symm
            _ ≤ Real.log (((i.val : ℝ) + 1) / 16) := Real.log_le_log (pow_pos hrpos K) hK_le
        have hb2 : (Sy.card : ℝ) * Real.log r ≤ Real.log (1 / y ^ 2) := by
          have hy_le_kstar : y ≤ tk kstar := (Finset.mem_filter.mp hkstar_mem).2
          have hy2_le : y ^ 2 ≤ 16 * r ^ kstar / ((i.val : ℝ) + 1) := by
            have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (16 * r ^ kstar / ((i.val : ℝ) + 1))]) hy_le_kstar
            rwa [Real.sq_sqrt (by positivity)] at hsq
          have hpow_le : r ^ (K - kstar) ≤ 1 / y ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hy_pos)]
            have hsplit' : r ^ K = r ^ (K - kstar) * r ^ kstar := by
              rw [← pow_add, Nat.sub_add_cancel hkstar_lt.le]
            have hle_c : r ^ (K - kstar) * (16 * r ^ kstar) ≤ ((i.val : ℝ) + 1) := by
              have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hK_le
              change r ^ K * 16 ≤ ((i.val : ℝ) + 1) at this
              rw [hsplit'] at this; linarith
            have hle_y : y ^ 2 * ((i.val : ℝ) + 1) ≤ 16 * r ^ kstar := (le_div_iff₀ hi_pos).mp hy2_le
            have hprod : r ^ (K - kstar) * (y ^ 2 * ((i.val : ℝ) + 1)) ≤ ((i.val : ℝ) + 1) :=
              le_trans (mul_le_mul_of_nonneg_left hle_y (pow_nonneg hrpos.le _)) hle_c
            exact le_of_mul_le_mul_right (by linarith) hi_pos
          calc (Sy.card : ℝ) * Real.log r ≤ ((K - kstar : ℕ) : ℝ) * Real.log r :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogr_pos.le
            _ = Real.log (r ^ (K - kstar)) := (Real.log_pow r (K - kstar)).symm
            _ ≤ Real.log (1 / y ^ 2) := Real.log_le_log (pow_pos hrpos _) hpow_le
        exact le_min hb1 hb2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSy]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
        exact le_min hlog_ai_nn (Real.log_nonneg ((one_le_div (sq_pos_of_pos hy_pos)).mpr (by nlinarith [hg_le1 x])))
  have hpt2 : ∀ x : Fin n → Bool,
      Real.log r * ∑ k ∈ Finset.range K, (2 * Mk k * (if g x ≤ tk k then 0 else g x)) ≤
      (104 / 100 : ℝ) * g x ^ 2 := by
    intro x
    rcases (hg_nn x).eq_or_lt with h0 | hy_pos
    · simp [← h0]
    · set y := g x
      let Ty := (Finset.range K).filter fun k => ¬ y ≤ tk k
      have hrew : ∑ k ∈ Finset.range K, (2 * Mk k * (if y ≤ tk k then 0 else y)) =
          2 * Real.sqrt (r / ((i.val : ℝ) + 1)) * y * ∑ k ∈ Ty, (Real.sqrt r) ^ k := by
        have hite : ∀ k ∈ Finset.range K,
            2 * Mk k * (if y ≤ tk k then 0 else y) =
            if ¬ y ≤ tk k then 2 * Real.sqrt (r / ((i.val : ℝ) + 1)) * y * (Real.sqrt r) ^ k else 0 := by
          intro k _; by_cases h : y ≤ tk k
          · simp [h]
          · rw [if_neg h, if_pos h]
            have hMk : Mk k = Real.sqrt (r / ((i.val : ℝ) + 1)) * (Real.sqrt r) ^ k := by
              dsimp [Mk]; rw [pow_succ, mul_comm, mul_div_assoc, Real.sqrt_mul hrpos.le,
                Real.sqrt_div (pow_nonneg hrpos.le _), Real.sqrt_div hrpos.le, ← hsqrt_pow k]
              ring
            rw [hMk]; ring
        rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, ← Finset.mul_sum]
      rw [hrew]
      by_cases hTy : Ty.Nonempty
      · let kmax := Ty.max' hTy
        have hkmax_mem : kmax ∈ Ty := Finset.max'_mem Ty hTy
        have hkmax_gt : tk kmax < y := not_le.mp (Finset.mem_filter.mp hkmax_mem).2
        have hsub : Ty ⊆ Finset.range (kmax + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' Ty k hk))
        have hsr1 : 1 < Real.sqrt r := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr1
        have hsr_sub : (99 / 10000 : ℝ) ≤ Real.sqrt r - 1 := by
          have h1 : ((10099 / 10000 : ℝ)) ^ 2 ≤ r := by dsimp [r]; norm_num
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (by norm_num)] at h2; linarith
        have hgeom : ∑ k ∈ Ty, (Real.sqrt r) ^ k ≤
            (Real.sqrt r / (Real.sqrt r - 1)) * (Real.sqrt r) ^ kmax := by
          calc ∑ k ∈ Ty, (Real.sqrt r) ^ k
              ≤ ∑ k ∈ Finset.range (kmax + 1), (Real.sqrt r) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Real.sqrt_nonneg _) _
            _ = ((Real.sqrt r) ^ (kmax + 1) - 1) / (Real.sqrt r - 1) := geom_sum_eq hsr1.ne' (kmax + 1)
            _ ≤ (Real.sqrt r) ^ (kmax + 1) / (Real.sqrt r - 1) :=
                div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ = (Real.sqrt r / (Real.sqrt r - 1)) * (Real.sqrt r) ^ kmax := by
                rw [pow_succ]; ring
        have hkmax_bound : (Real.sqrt r) ^ kmax ≤ y * Real.sqrt (((i.val : ℝ) + 1) / 16) := by
          have h1 : 16 * r ^ kmax / ((i.val : ℝ) + 1) ≤ y ^ 2 := by
            have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (16 * r ^ kmax / ((i.val : ℝ) + 1))]) hkmax_gt.le
            rwa [Real.sq_sqrt (by positivity)] at hsq
          have h2 : r ^ kmax ≤ y ^ 2 * (((i.val : ℝ) + 1) / 16) := by
            have := (div_le_iff₀ hi_pos).mp h1
            rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]; linarith
          have hrt := Real.sqrt_le_sqrt h2
          rw [hsqrt_pow kmax, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy_pos.le] at hrt
          exact hrt
        have hcomb : Real.log r * (2 * Real.sqrt (r / ((i.val : ℝ) + 1)) * y *
              ∑ k ∈ Ty, (Real.sqrt r) ^ k) ≤
            (2 * r * Real.log r / ((Real.sqrt r - 1) * Real.sqrt 16)) * y ^ 2 := by
          have h1 : ∑ k ∈ Ty, (Real.sqrt r) ^ k ≤
              (Real.sqrt r / (Real.sqrt r - 1)) * (y * Real.sqrt (((i.val : ℝ) + 1) / 16)) :=
            hgeom.trans (mul_le_mul_of_nonneg_left hkmax_bound (by positivity))
          have hmul := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
              (Real.sqrt_nonneg (r / ((i.val : ℝ) + 1)))) hy_pos.le)
          have hmul' := mul_le_mul_of_nonneg_left hmul hlogr_pos.le
          refine hmul'.trans (le_of_eq ?_)
          have hsqrt_cancel : Real.sqrt (r / ((i.val : ℝ) + 1)) * Real.sqrt r *
              Real.sqrt (((i.val : ℝ) + 1) / 16) = r / Real.sqrt 16 := by
            rw [Real.sqrt_div hrpos.le, Real.sqrt_div hi_pos.le]
            have hs_r : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hrpos.le
            have hs_i : Real.sqrt ((i.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hi_pos).ne'
            calc Real.sqrt r / Real.sqrt ((i.val : ℝ) + 1) * Real.sqrt r *
                    (Real.sqrt ((i.val : ℝ) + 1) / Real.sqrt 16)
                = (Real.sqrt r * Real.sqrt r) *
                    (Real.sqrt ((i.val : ℝ) + 1) / Real.sqrt ((i.val : ℝ) + 1)) / Real.sqrt 16 := by ring
              _ = r / Real.sqrt 16 := by rw [hs_r, div_self hs_i, mul_one]
          calc Real.log r * (2 * Real.sqrt (r / ((i.val : ℝ) + 1)) * y *
                (Real.sqrt r / (Real.sqrt r - 1) * (y * Real.sqrt (((i.val : ℝ) + 1) / 16))))
              = 2 * (Real.sqrt (r / ((i.val : ℝ) + 1)) * Real.sqrt r *
                  Real.sqrt (((i.val : ℝ) + 1) / 16)) * Real.log r / (Real.sqrt r - 1) * y ^ 2 := by ring
            _ = 2 * (r / Real.sqrt 16) * Real.log r / (Real.sqrt r - 1) * y ^ 2 := by rw [hsqrt_cancel]
            _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring
        have hconst : 2 * r * Real.log r / ((Real.sqrt r - 1) * Real.sqrt 16) ≤ 104 / 100 := by
          have hsc : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hsc, div_le_iff₀ (by linarith)]
          dsimp [r] at hlogr_le ⊢; nlinarith
        exact hcomb.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hTy, Finset.sum_empty, mul_zero, mul_zero]; positivity
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) => hstep_k k
  rw [Finset.sum_add_distrib] at hs
  have hm := mul_le_mul_of_nonneg_left hs hlogr_pos.le
  rw [mul_add] at hm
  have h1 : Real.log r * ∑ k ∈ Finset.range K, avg (fun x => if g x ≤ tk k then g x ^ 2 else 0) =
      avg (fun x => Real.log r * ∑ k ∈ Finset.range K, if g x ≤ tk k then g x ^ 2 else 0) := by
    rw [← avg_sum, ← avg_const_mul]
  have h2 : Real.log r * ∑ k ∈ Finset.range K, (2 * Mk k * avg (fun x => if g x ≤ tk k then 0 else g x)) =
      avg (fun x => Real.log r * ∑ k ∈ Finset.range K, 2 * Mk k * (if g x ≤ tk k then 0 else g x)) := by
    simp_rw [← avg_const_mul]; rw [← avg_sum, ← avg_const_mul]
  rw [h1, h2] at hm
  have ha1 := avg_mono hpt1
  have ha2 : avg (fun x => Real.log r * ∑ k ∈ Finset.range K, 2 * Mk k * (if g x ≤ tk k then 0 else g x)) ≤
      (104 / 100 : ℝ) * avg (fun x => g x ^ 2) := by
    rw [← avg_const_mul]; exact avg_mono hpt2
  linarith

private lemma lem_2B_2 {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ r, 0 ≤ w r)
    (hf1 : ∀ x : Fin n → Bool, |φ (∑ r, w r * sgn (x r))| ≤ 1) (i : Fin n) :
    let f : (Fin n → Bool) → ℝ := fun z => φ (∑ r, w r * sgn (z r))
    let c₀ : ℝ := 16 * (51 / 50 : ℝ) ^ 2 * 2 * Real.exp 1
    let aᵢ : ℝ := min 1 (16 / ((i.val : ℝ) + 1))
    (∑ S : Finset (Fin n),
      if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0) ≤
    avg (fun x => di f i x ^ 2 * min (Real.log (1 / aᵢ)) (Real.log (1 / di f i x ^ 2))) +
      (104 / 100 : ℝ) * avg (fun x => di f i x ^ 2) := by
  intro f c₀ aᵢ
  let g := di f i
  have hg_nn : ∀ x, 0 ≤ g x := fun x => ridge_di_nonneg hφ hw i x
  have hg_le1 : ∀ x, g x ≤ 1 := fun x => (abs_le.mp (di_bound hf1 i x)).2
  have hi_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hc₀_gt : (16 : ℝ) < c₀ := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    dsimp [c₀]; nlinarith
  have hai_pos : 0 < aᵢ := lt_min zero_lt_one (div_pos (by norm_num) hi_pos)
  have hai_le1 : aᵢ ≤ 1 := min_le_left _ _
  have hlog_ai_nn : 0 ≤ Real.log (1 / aᵢ) :=
    Real.log_nonneg ((one_le_div hai_pos).mpr hai_le1)
  have hmin_nn : ∀ x, 0 ≤ g x ^ 2 * min (Real.log (1 / aᵢ)) (Real.log (1 / g x ^ 2)) := by
    intro x; rcases (hg_nn x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · refine mul_nonneg (sq_nonneg _) (le_min hlog_ai_nn ?_)
      have hsq1 : g x ^ 2 ≤ 1 := by nlinarith [hg_le1 x]
      exact Real.log_nonneg ((one_le_div (sq_pos_of_pos hpos)).mpr hsq1)
  by_cases hci : ((i.val : ℝ) + 1) < 16
  · have hlhs0 : ∑ S : Finset (Fin n),
        (if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
        have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ⟨i, hiS⟩
        have hlt1 : ((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hlog_np : Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) ≤ 0 :=
          Real.log_nonpos (by positivity) hlt1
        rw [max_eq_left hlog_np, mul_zero]
      · rw [if_neg hiS]
    rw [hlhs0]
    exact add_nonneg (avg_nonneg hmin_nn) (mul_nonneg (by norm_num) (avg_nonneg fun _ => sq_nonneg _))
  · push Not at hci
    have hge1 : 1 ≤ ((i.val : ℝ) + 1) / 16 := (one_le_div (by norm_num)).mpr hci
    obtain ⟨K, hK_le, hK_lt⟩ := exists_geom_index (by norm_num : (1 : ℝ) < 51 / 50) hge1
    exact (lem_2B_2_LB f i K hK_lt).trans (lem_2B_2_UB hφ hant hw hf1 i K hci hK_le)

private def mix {n : ℕ} (i : Fin n) (x y : Fin n → Bool) : Fin n → Bool :=
  fun j => if j < i then x j else y j

private lemma mix_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      (mix i p.1 p.2, mix i p.2 p.1)) := by
  rintro ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> (ext j; dsimp [mix]; split_ifs <;> rfl)

private lemma avg_avg_mix {n : ℕ} (i : Fin n) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    avg (fun x => avg (fun y => F (mix i x y) (mix i y x))) =
      avg (fun x => avg (fun y => F x y)) := by
  unfold avg; simp_rw [← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc]; congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (mix_involutive i).toPerm (fun p => F p.1 p.2)

private lemma sum_fset_by_max {n : ℕ} (F : Finset (Fin n) → ℝ) :
    ∑ i : Fin n, ∑ T ∈ (Finset.Iio i).powerset, F (insert i T) =
      ∑ S : Finset (Fin n), if S = ∅ then 0 else F S := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  have hsig : ∑ i : Fin n, ∑ T ∈ (Finset.Iio i).powerset, F (insert i T) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun i => (Finset.Iio i).powerset),
        F (insert p.1 p.2) :=
    Finset.sum_sigma' (Finset.univ : Finset (Fin n)) (fun i => (Finset.Iio i).powerset)
      (fun i T => F (insert i T))
  rw [hsig]
  refine Finset.sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _; simp [Finset.insert_ne_empty]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp₁ hp₂
    have hmax : ∀ (i : Fin n) (T : Finset (Fin n)), T ⊆ Finset.Iio i →
        (insert i T).max' (Finset.insert_nonempty i T) = i := fun i T hT => by
      refine le_antisymm ?_ (Finset.le_max' _ i (Finset.mem_insert_self i T))
      rw [Finset.max'_le_iff]; intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact le_rfl
      · exact (Finset.mem_Iio.mp (hT hjT)).le
    have hi_eq : p₁.1 = p₂.1 := by rw [← hmax p₁.1 p₁.2 hp₁, ← hmax p₂.1 p₂.2 hp₂]; congr 1
    have hni1 : p₁.1 ∉ p₁.2 := fun h => lt_irrefl p₁.1 (Finset.mem_Iio.mp (hp₁ h))
    have hni2 : p₂.1 ∉ p₂.2 := fun h => lt_irrefl p₂.1 (Finset.mem_Iio.mp (hp₂ h))
    rcases p₁ with ⟨i₁, T₁⟩; rcases p₂ with ⟨i₂, T₂⟩
    dsimp at hi_eq heq hni1 hni2; subst hi_eq
    have hTeq : T₁ = T₂ := by
      have := congrArg (fun S => S.erase i₁) heq
      simpa [Finset.erase_insert hni1, Finset.erase_insert hni2] using this
    subst hTeq; rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    let i := S.max' hne
    have hsub : S.erase i ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_erase] at hj
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.le_max' S j hj.2) hj.1)
    exact ⟨⟨i, S.erase i⟩, by simp [hsub], Finset.insert_erase (Finset.max'_mem S hne)⟩
  · intro _ _; rfl

private lemma lem_2B_3 {n : ℕ} {w : Fin n → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ r, 0 ≤ w r)
    (hf1 : ∀ x : Fin n → Bool, |φ (∑ r, w r * sgn (x r))| ≤ 1) :
    let f : (Fin n → Bool) → ℝ := fun z => φ (∑ r, w r * sgn (z r))
    let c₀ : ℝ := 16 * (51 / 50 : ℝ) ^ 2 * 2 * Real.exp 1
    Real.negMulLog (varR f) + 5 * varR f +
      (∑ S : Finset (Fin n), if S = ∅ then 0 else
        fh f S ^ 2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) ≤
      entJ f + (5 + 1 / (16 * Real.exp 1) + 104 / 100) * dirE f := by
  intro f c₀
  let c : ℝ := 16
  let ai : Fin n → ℝ := fun i => min 1 (c / ((i.val : ℝ) + 1))
  have hai_pos : ∀ i, 0 < ai i := fun i => lt_min zero_lt_one (div_pos (by dsimp [c]; norm_num) (by positivity))
  let g : Fin n → (Fin n → Bool) → ℝ := fun i x => avg (fun y => di f i (mix i x y))
  have hfh_g : ∀ (i : Fin n) (T : Finset (Fin n)),
      fh (g i) T = if T ⊆ Finset.Iio i then fh (di f i) T else 0 := by
    intro i T
    have hchi : ∀ x y : Fin n → Bool,
        chi T x = chi (T ∩ Finset.Iio i) (mix i x y) * chi (T \ Finset.Iio i) (mix i y x) := by
      intro x y; unfold chi
      have hd : Disjoint (T ∩ Finset.Iio i) (T \ Finset.Iio i) :=
        Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have h1 : ∏ j ∈ T ∩ Finset.Iio i, sgn (mix i x y j) = ∏ j ∈ T ∩ Finset.Iio i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by
          dsimp [mix]; rw [if_pos (Finset.mem_Iio.mp (Finset.mem_inter.mp hj).2)]
      have h2 : ∏ j ∈ T \ Finset.Iio i, sgn (mix i y x j) = ∏ j ∈ T \ Finset.Iio i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by
          dsimp [mix]; rw [if_neg (fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_Iio.mpr h))]
      have hu : (T ∩ Finset.Iio i) ∪ (T \ Finset.Iio i) = T := by
        rw [Finset.union_comm, Finset.sdiff_union_inter]
      rw [h1, h2, ← Finset.prod_union hd, hu]
    have hstep : fh (g i) T =
        avg (fun x => avg (fun y => (di f i (mix i x y) * chi (T ∩ Finset.Iio i) (mix i x y)) *
          chi (T \ Finset.Iio i) (mix i y x))) := by
      unfold fh; dsimp [g]; refine congrArg avg (funext fun x => ?_)
      rw [mul_comm, ← avg_const_mul]; exact congrArg avg (funext fun y => by rw [hchi x y]; ring)
    rw [hstep, avg_avg_mix i (fun a b => (di f i a * chi (T ∩ Finset.Iio i) a) * chi (T \ Finset.Iio i) b)]
    have hfac : avg (fun x => avg (fun y => (di f i x * chi (T ∩ Finset.Iio i) x) *
        chi (T \ Finset.Iio i) y)) =
        fh (di f i) (T ∩ Finset.Iio i) * avg (fun y => chi (T \ Finset.Iio i) y) := by
      simp_rw [avg_const_mul]
      rw [show (fun x => (di f i x * chi (T ∩ Finset.Iio i) x) * avg (fun y => chi (T \ Finset.Iio i) y)) =
          fun x => avg (fun y => chi (T \ Finset.Iio i) y) * (di f i x * chi (T ∩ Finset.Iio i) x)
        from funext fun _ => mul_comm _ _, avg_const_mul]; unfold fh; ring
    rw [hfac, avg_chi]
    by_cases hsub : T ⊆ Finset.Iio i
    · rw [if_pos hsub, Finset.sdiff_eq_empty_iff_subset.mpr hsub, if_pos rfl, mul_one,
        Finset.inter_eq_left.mpr hsub]
    · rw [if_neg hsub, if_neg (fun h => hsub (Finset.sdiff_eq_empty_iff_subset.mp h)), mul_zero]
  let u : Fin n → ℝ := fun i => avg (fun x => g i x ^ 2)
  have hu_eq : ∀ i : Fin n, u i = ∑ T ∈ (Finset.Iio i).powerset, fh f (insert i T) ^ 2 := by
    intro i; dsimp [u]; rw [← parseval]; simp_rw [hfh_g]
    calc ∑ T : Finset (Fin n), (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2
        = ∑ T ∈ (Finset.Iio i).powerset, (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2 := by
          symm; exact Finset.sum_subset (Finset.subset_univ _) fun T _ hT => by
            rw [if_neg (fun h => hT (Finset.mem_powerset.mpr h))]; norm_num
      _ = ∑ T ∈ (Finset.Iio i).powerset, fh f (insert i T) ^ 2 :=
          Finset.sum_congr rfl fun T hT => by
            have hni : i ∉ T := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT h))
            rw [if_pos (Finset.mem_powerset.mp hT), fh_di, if_neg hni]
  have hsum_u : ∑ i : Fin n, u i = varR f := by
    simp_rw [hu_eq, sum_fset_by_max (fun S => fh f S ^ 2), ← varR_eq_sum_ne]
  have hu_le_Ii : ∀ i : Fin n, u i ≤ avg (fun x => di f i x ^ 2) := by
    intro i; rw [hu_eq i, avg_di_sq_eq_sum]
    have hsub : ∑ T ∈ (Finset.Iio i).powerset, fh f (insert i T) ^ 2 =
        ∑ S ∈ ((Finset.Iio i).powerset).image (insert i), if i ∈ S then fh f S ^ 2 else 0 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun T _ => by simp
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : i ∉ T₁ := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT₁ h))
        have h2 : i ∉ T₂ := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT₂ h))
        have := congrArg (fun S => S.erase i) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hsub]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hIi_le : ∀ i : Fin n, ((i.val : ℝ) + 1) * avg (fun x => di f i x ^ 2) ≤ dirE f := by
    intro i; unfold dirE
    have hcard : (Finset.Iic i).card = i.val + 1 := by simp [Fin.card_Iic]
    calc ((i.val : ℝ) + 1) * avg (fun x => di f i x ^ 2)
        = ∑ _j ∈ Finset.Iic i, avg (fun x => di f i x ^ 2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ∑ j ∈ Finset.Iic i, avg (fun x => di f j x ^ 2) :=
          Finset.sum_le_sum fun j hj => ridge_influence_antitone hφ hant hw (Finset.mem_Iic.mp hj)
      _ ≤ ∑ j : Fin n, avg (fun x => di f j x ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => avg_nonneg fun _ => sq_nonneg _
  have hsum_dirE : ∑ i : Fin n, dirE (g i) = dirE f - varR f := by
    have hdirE_g : ∀ i : Fin n,
        dirE (g i) = ∑ T ∈ (Finset.Iio i).powerset, (((insert i T).card : ℝ) - 1) * fh f (insert i T) ^ 2 := by
      intro i; rw [dirE_eq_sum_card]; simp_rw [hfh_g]
      calc ∑ T : Finset (Fin n), (T.card : ℝ) * (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2
          = ∑ T ∈ (Finset.Iio i).powerset,
              (T.card : ℝ) * (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2 := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun T _ hT => by
              rw [if_neg (fun h => hT (Finset.mem_powerset.mpr h))]; norm_num
        _ = ∑ T ∈ (Finset.Iio i).powerset, (((insert i T).card : ℝ) - 1) * fh f (insert i T) ^ 2 :=
            Finset.sum_congr rfl fun T hT => by
              have hni : i ∉ T := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT h))
              rw [if_pos (Finset.mem_powerset.mp hT), fh_di, if_neg hni,
                Finset.card_insert_of_notMem hni]; push_cast; ring
    simp_rw [hdirE_g, sum_fset_by_max (fun S => ((S.card : ℝ) - 1) * fh f S ^ 2)]
    rw [dirE_eq_sum_card, varR_eq_sum_ne, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by by_cases hS : S = ∅ <;> simp [hS]; ring
  -- Non-overlapping Ψ_{ai} Jensen + Gross LSI on each g i
  have hstep_i : ∀ i : Fin n,
      u i * Real.log (ai i / u i) + 3 * u i ≤
      avg (fun x => di f i x ^ 2 * max 0 (Real.log (ai i / di f i x ^ 2))) +
        3 * avg (fun x => di f i x ^ 2) + 2 * dirE (g i) := by
    intro i
    have hlsi := gross_lsi_negMulLog n (g i)
    have hlog_ai : u i * Real.log (ai i / u i) ≤
        avg (fun x => g i x ^ 2 * max 0 (Real.log (ai i / g i x ^ 2))) + 2 * dirE (g i) := by
      have hdiff : u i * Real.log (ai i / u i) - avg (fun x => g i x ^ 2 * Real.log (ai i / g i x ^ 2)) =
          Real.negMulLog (u i) - avg (fun x => phi (g i x)) := by
        have h1 : u i * Real.log (ai i / u i) = u i * Real.log (ai i) + Real.negMulLog (u i) := by
          rcases (avg_nonneg fun x => sq_nonneg (g i x)).eq_or_lt with h0 | hpos
          · dsimp [u]; rw [← h0]; simp
          · dsimp [u] at hpos ⊢
            rw [Real.log_div (hai_pos i).ne' hpos.ne']; unfold Real.negMulLog; ring
        have h2 : avg (fun x => g i x ^ 2 * Real.log (ai i / g i x ^ 2)) =
            u i * Real.log (ai i) + avg (fun x => phi (g i x)) := by
          have hpt : ∀ x, g i x ^ 2 * Real.log (ai i / g i x ^ 2) =
              Real.log (ai i) * g i x ^ 2 + phi (g i x) := fun x => by
            rcases eq_or_ne (g i x) 0 with h0 | hne
            · simp [h0, phi]
            · rw [Real.log_div (hai_pos i).ne' (pow_ne_zero 2 hne)]; unfold phi Real.negMulLog; ring
          simp_rw [hpt, avg_add, avg_const_mul]; dsimp [u]; ring
        linarith
      have hmax : avg (fun x => g i x ^ 2 * Real.log (ai i / g i x ^ 2)) ≤
          avg (fun x => g i x ^ 2 * max 0 (Real.log (ai i / g i x ^ 2))) :=
        avg_mono fun x => mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
      linarith
    have hjen : avg (fun x => PsiA (ai i) (g i x)) ≤ avg (fun x => PsiA (ai i) (di f i x)) := by
      have hpt : ∀ x, PsiA (ai i) (g i x) ≤ avg (fun y => PsiA (ai i) (di f i (mix i x y))) := fun x =>
        PsiA_jensen_avg (hai_pos i) (fun y => di_bound hf1 i (mix i x y))
      have h1 := avg_mono hpt
      have h2 := avg_avg_mix i (fun a _ => PsiA (ai i) (di f i a))
      rw [h2] at h1
      simpa [avg_const] using h1
    unfold PsiA at hjen
    rw [avg_add, avg_const_mul, avg_add, avg_const_mul] at hjen
    dsimp [u] at hlog_ai ⊢; linarith
  -- Compare V log(1/V) with ∑ u_i log(ai i / u_i)
  have hV_comp : Real.negMulLog (varR f) ≤
      (∑ i : Fin n, u i * Real.log (ai i / u i)) + (1 / (c * Real.exp 1)) * dirE f := by
    set V := varR f
    have hV_nn : 0 ≤ V := varR_nonneg f
    have hE_nn : 0 ≤ dirE f := Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · have hu0 : ∀ i, u i = 0 := fun i => by
        have hle := Finset.single_le_sum (f := u) (fun _ _ => avg_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn : 0 ≤ u i := avg_nonneg fun _ => sq_nonneg _
        linarith
      rw [← hV0, Real.negMulLog_zero]; simp [hu0]; positivity
    · have hEpos : 0 < dirE f := lt_of_lt_of_le hVpos (poincare_real f)
      have hpt : ∀ i : Fin n,
          -(u i * Real.log V) ≤ u i * Real.log (ai i / u i) + u i * max 0 (Real.log (dirE f / (c * V))) := by
        intro i
        have hui_nn : 0 ≤ u i := avg_nonneg fun _ => sq_nonneg _
        rcases hui_nn.eq_or_lt with hui0 | hui_pos
        · rw [← hui0]; simp
        · have hui_leV : u i ≤ V := by
            rw [← hsum_u]
            exact Finset.single_le_sum (fun _ _ => avg_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
          have hlog_bd : Real.log (u i / (ai i * V)) ≤ max 0 (Real.log (dirE f / (c * V))) := by
            by_cases h1 : 1 ≤ c / ((i.val : ℝ) + 1)
            · have hai1 : ai i = 1 := min_eq_left h1
              rw [hai1, one_mul]
              exact (Real.log_nonpos (div_nonneg hui_pos.le hVpos.le) ((div_le_one hVpos).mpr hui_leV)).trans
                (le_max_left _ _)
            · push Not at h1
              have hai_c : ai i = c / ((i.val : ℝ) + 1) := min_eq_right h1.le
              rw [hai_c]
              have hrat : u i / (c / ((i.val : ℝ) + 1) * V) ≤ dirE f / (c * V) := by
                have hnum : ((i.val : ℝ) + 1) * u i ≤ dirE f :=
                  le_trans (mul_le_mul_of_nonneg_left (hu_le_Ii i) (by positivity)) (hIi_le i)
                have hrew : u i / (c / ((i.val : ℝ) + 1) * V) = (((i.val : ℝ) + 1) * u i) / (c * V) := by
                  have : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
                  field_simp
                rw [hrew]; exact div_le_div_of_nonneg_right hnum (by dsimp [c]; positivity)
              exact (Real.log_le_log (div_pos hui_pos (mul_pos (hai_c ▸ hai_pos i) hVpos)) hrat).trans
                (le_max_right _ _)
          have hlog_eq : -Real.log V - Real.log (ai i / u i) = Real.log (u i / (ai i * V)) := by
            rw [Real.log_div (hai_pos i).ne' hui_pos.ne',
              Real.log_div hui_pos.ne' (mul_pos (hai_pos i) hVpos).ne',
              Real.log_mul (hai_pos i).ne' hVpos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_left hlog_bd hui_pos.le
          rw [← hlog_eq] at hmul; linarith
      have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_u] at hsum_pt
      have htail : V * max 0 (Real.log (dirE f / (c * V))) ≤ (1 / (c * Real.exp 1)) * dirE f := by
        by_cases hle : dirE f ≤ c * V
        · have hnp : Real.log (dirE f / (c * V)) ≤ 0 :=
            Real.log_nonpos (by dsimp [c]; positivity) ((div_le_one (by dsimp [c]; positivity)).mpr hle)
          rw [max_eq_left hnp, mul_zero]; dsimp [c]; positivity
        · push Not at hle
          have hpos : 0 ≤ Real.log (dirE f / (c * V)) :=
            Real.log_nonneg ((one_le_div (by dsimp [c]; positivity)).mpr hle.le)
          rw [max_eq_right hpos]
          set x := c * V / dirE f
          have hxpos : 0 < x := by dsimp [x, c]; positivity
          have hnml := negMulLog_le_exp_neg_one hxpos.le
          have heq : V * Real.log (dirE f / (c * V)) = (dirE f / c) * Real.negMulLog x := by
            dsimp [x]; unfold Real.negMulLog
            rw [Real.log_div (by dsimp [c]; positivity) hEpos.ne',
              Real.log_div hEpos.ne' (by dsimp [c]; positivity)]
            have hcne : c ≠ 0 := by dsimp [c]; norm_num
            field_simp; ring
          rw [heq]
          calc (dirE f / c) * Real.negMulLog x ≤ (dirE f / c) * (1 / Real.exp 1) :=
                mul_le_mul_of_nonneg_left hnml (by dsimp [c]; positivity)
            _ = (1 / (c * Real.exp 1)) * dirE f := by ring
      unfold Real.negMulLog; linarith
  -- Sum hstep_i + lem_2B_2 over all i : Fin n!
  have hsum_all : (∑ i : Fin n, (u i * Real.log (ai i / u i) + 3 * u i)) +
      (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0) ≤
      entJ f + 3 * dirE f + 2 * (dirE f - varR f) + (104 / 100 : ℝ) * dirE f := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_i i
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => lem_2B_2 hφ hant hw hf1 i
    have hcomb : ∑ i : Fin n,
        (avg (fun x => di f i x ^ 2 * max 0 (Real.log (ai i / di f i x ^ 2))) +
         avg (fun x => di f i x ^ 2 * min (Real.log (1 / ai i)) (Real.log (1 / di f i x ^ 2)))) =
        entJ f := by
      unfold entJ; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← avg_add]; exact congrArg avg (funext fun x => (phi_split_a (hai_pos i)).symm)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 h2
    rw [hsum_dirE] at h1
    have h3 : (∑ i : Fin n, avg (fun x => di f i x ^ 2 * max 0 (Real.log (ai i / di f i x ^ 2)))) +
        (∑ i : Fin n, avg (fun x => di f i x ^ 2 * min (Real.log (1 / ai i)) (Real.log (1 / di f i x ^ 2)))) =
        entJ f := by rw [← Finset.sum_add_distrib]; exact hcomb
    change (∑ i, u i * Real.log (ai i / u i) + 3 * ∑ i, u i) ≤
        (∑ i, avg fun x => di f i x ^ 2 * max 0 (Real.log (ai i / di f i x ^ 2))) +
          3 * dirE f + 2 * (dirE f - varR f) at h1
    change (∑ i, ∑ S, if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0) ≤
        (∑ i, avg fun x => di f i x ^ 2 * min (Real.log (1 / ai i)) (Real.log (1 / di f i x ^ 2))) +
          (104 / 100 : ℝ) * dirE f at h2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hswap_log : (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0) =
      ∑ S : Finset (Fin n), if S = ∅ then 0 else
        fh f S ^ 2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · rw [if_neg hS, ← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, hswap_log] at hsum_all
  dsimp [c] at hV_comp; linarith

private lemma sum_rk_bound (n : ℕ) {A : ℝ} (hA : 90 ≤ A) :
    ∑ i : Fin n, min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2)) ≤
      (181 / 90 : ℝ) * A := by
  have hApos : 0 < A := by linarith
  let f : ℝ → ℝ := fun x => A / (x * (1 + Real.log (x / A)) ^ 2)
  let G : ℝ → ℝ := fun x => -A / (1 + Real.log (x / A))
  have hmvt : ∀ x : ℝ, A ≤ x → f (x + 1) ≤ G (x + 1) - G x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hApos hx
    have hderiv : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt G (f t) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hxpos ht.1
      have hlog_nn : 0 ≤ Real.log (t / A) := Real.log_nonneg ((one_le_div hApos).mpr (le_trans hx ht.1))
      have hden_pos : 0 < 1 + Real.log (t / A) := by linarith
      have hd_log : HasDerivAt (fun s => 1 + Real.log (s / A)) (1 / t) t := by
        have h1 : HasDerivAt (fun s => s / A) (1 / A) t := by
          simpa using (hasDerivAt_id' t).div_const A
        have h2 := (h1.log (div_pos htpos hApos).ne')
        have hv : 1 / A / (t / A) = 1 / t := by field_simp [hApos.ne']
        rw [hv] at h2
        have hd := (hasDerivAt_const t (1 : ℝ)).fun_add h2
        rwa [zero_add] at hd
      have hinv := (hd_log.inv hden_pos.ne').const_mul (-A)
      have hv : -A * (-(1 / t) / (1 + Real.log (t / A)) ^ 2) = f t := by
        dsimp [f]; field_simp [htpos.ne', hden_pos.ne']
      have heq : (fun y => -A * (fun s => 1 + Real.log (s / A))⁻¹ y) = G := funext fun s => by
        simp only [Pi.inv_apply]; dsimp [G]; ring
      rw [heq, hv] at hinv; exact hinv
    have hcont : ContinuousOn G (Set.Icc x (x + 1)) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_slope G (by linarith : x < x + 1) hcont
      (fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    rw [(hderiv ξ (Set.Ioo_subset_Icc_self hξ)).deriv] at heq
    have hslope : f ξ = G (x + 1) - G x := by linarith [show (G (x + 1) - G x) / (x + 1 - x) = G (x + 1) - G x by ring]
    rw [← hslope]; dsimp [f]
    have hξpos : 0 < ξ := lt_of_lt_of_le hxpos hξ.1.le
    have hlog1 : 0 ≤ Real.log (ξ / A) := Real.log_nonneg ((one_le_div hApos).mpr (le_trans hx hξ.1.le))
    have hlog2 : Real.log (ξ / A) ≤ Real.log ((x + 1) / A) :=
      Real.log_le_log (div_pos hξpos hApos) (div_le_div_of_nonneg_right hξ.2.le hApos.le)
    refine div_le_div_of_nonneg_left hApos.le (by positivity) ?_
    have hsq : (1 + Real.log (ξ / A)) ^ 2 ≤ (1 + Real.log ((x + 1) / A)) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith [hξ.2]
  -- Split indices: m = i.val + 1 ≤ ⌊A⌋ vs m = ⌊A⌋ + 1 vs m ≥ ⌊A⌋ + 2
  let M : ℕ := Nat.floor A
  have hM_le : (M : ℝ) ≤ A := Nat.floor_le hApos.le
  have hA_lt : A < (M : ℝ) + 1 := Nat.lt_floor_add_one A
  have hpart : ∑ i : Fin n, min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 ≤ M + 1),
        min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2))) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => M + 1 < i.val + 1),
        min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2))) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact le_or_gt _ _
  rw [hpart]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 ≤ M + 1),
      min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2))) ≤ (M : ℝ) + 1 := by
    calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 ≤ M + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = ((Finset.univ.filter (fun i : Fin n => i.val + 1 ≤ M + 1)).card : ℝ) := by simp
      _ ≤ (M : ℝ) + 1 := by
          have hc : (Finset.univ.filter (fun i : Fin n => i.val + 1 ≤ M + 1)).card ≤ M + 1 := by
            have hsub : (Finset.univ.filter (fun i : Fin n => i.val + 1 ≤ M + 1)).image Fin.val ⊆
                Finset.range (M + 1) := fun k hk => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
              rw [Finset.mem_range]; have := (Finset.mem_filter.mp hi).2; omega
            rw [← Finset.card_image_of_injective _ Fin.val_injective]
            exact (Finset.card_le_card hsub).trans (by simp)
          exact_mod_cast hc
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => M + 1 < i.val + 1),
      min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2))) ≤ A := by
    by_cases hle : n ≤ M + 1
    · have hemp : Finset.univ.filter (fun i : Fin n => M + 1 < i.val + 1) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty]; exact hApos.le
    · push Not at hle
      have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin n => M + 1 < i.val + 1),
          min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2))) ≤
          ∑ k ∈ Finset.Ico (M + 1) n, f ((k : ℝ) + 1) := by
        calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => M + 1 < i.val + 1),
                min 1 (A / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / A))) ^ 2)))
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => M + 1 < i.val + 1), f ((i.val : ℝ) + 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hgt : A < (i.val : ℝ) + 1 := by
                have := (Finset.mem_filter.mp hi).2
                have : (M : ℝ) + 1 < (i.val : ℝ) + 1 := by exact_mod_cast this
                linarith
              have hlog_nn : 0 ≤ Real.log (((i.val : ℝ) + 1) / A) :=
                Real.log_nonneg ((one_le_div hApos).mpr hgt.le)
              refine (min_le_right _ _).trans (le_of_eq ?_)
              dsimp [f]; rw [max_eq_right hlog_nn]
          _ = ∑ k ∈ Finset.Ico (M + 1) n, f ((k : ℝ) + 1) := by
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi; rw [Finset.mem_Ico]; have := (Finset.mem_filter.mp hi).2; exact ⟨by omega, i.isLt⟩
              · intro _ _ _ _ h; exact Fin.ext h
              · intro k hk; rw [Finset.mem_Ico] at hk
                exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
              · intro _ _; rfl
      have htele : ∑ k ∈ Finset.Ico (M + 1) n, f ((k : ℝ) + 1) ≤ G (n : ℝ) - G ((M : ℝ) + 1) := by
        calc ∑ k ∈ Finset.Ico (M + 1) n, f ((k : ℝ) + 1)
            ≤ ∑ k ∈ Finset.Ico (M + 1) n, (G ((k : ℝ) + 1) - G (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => hmvt (k : ℝ) ?_
              have hk1 : M + 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
              linarith
          _ = G (n : ℝ) - G ((M : ℝ) + 1) := by
              have h := Finset.sum_Ico_sub (fun k : ℕ => G (k : ℝ)) hle.le
              simpa [Nat.cast_add, Nat.cast_one] using h
      have hGn : G (n : ℝ) ≤ 0 := by
        dsimp [G]
        have hnA : A ≤ (n : ℝ) := by
          have : (M : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hle
          linarith
        have hlog : 0 ≤ Real.log ((n : ℝ) / A) := Real.log_nonneg ((one_le_div hApos).mpr hnA)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hGM : -G ((M : ℝ) + 1) ≤ A := by
        dsimp [G]; rw [neg_div, neg_neg]
        have hlog : 0 ≤ Real.log (((M : ℝ) + 1) / A) := Real.log_nonneg ((one_le_div hApos).mpr hA_lt.le)
        exact div_le_self hApos.le (by linarith)
      linarith
  linarith

private lemma sum_powersetCard_prod_le {n k : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, b i ≤
      (∑ i : Fin n, b i) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hfac_pos, mul_comm]
  have hpow : (∑ i : Fin n, b i) ^ k = ∑ g : Fin k → Fin n, ∏ t : Fin k, b (g t) := by
    rw [← Fintype.prod_sum (fun _ : Fin k => b)]
    simp [Finset.prod_const]
  rw [hpow]
  let injG : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  have hsub : ∑ g ∈ injG, ∏ t : Fin k, b (g t) ≤ ∑ g : Fin k → Fin n, ∏ t : Fin k, b (g t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ =>
      Finset.prod_nonneg fun t _ => hb (g t)
  refine le_trans (le_of_eq ?_) hsub
  have himg_mem : ∀ g ∈ injG, Finset.univ.image g ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro g hg; rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hg).2]; simp⟩
  rw [← Finset.sum_fiberwise_of_maps_to himg_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hcon : ∑ g ∈ injG.filter (fun g => Finset.univ.image g = S), ∏ t : Fin k, b (g t) =
      ∑ _g ∈ injG.filter (fun g => Finset.univ.image g = S), ∏ i ∈ S, b i := by
    refine Finset.sum_congr rfl fun g hg => ?_
    have hginj : Function.Injective g := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    have hgimg : Finset.univ.image g = S := (Finset.mem_filter.mp hg).2
    rw [← hgimg, Finset.prod_image (fun a _ b _ h => hginj h)]
  rw [hcon, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_eq : (injG.filter (fun g => Finset.univ.image g = S)).card = k.factorial := by
    let eS : {i : Fin n // i ∈ S} ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
    let e : {g : Fin k → Fin n // g ∈ injG.filter (fun g => Finset.univ.image g = S)} ≃ Equiv.Perm (Fin k) :=
      { toFun := fun ⟨g, hg⟩ =>
          have hginj : Function.Injective g := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
          have hgimg : Finset.univ.image g = S := (Finset.mem_filter.mp hg).2
          Equiv.ofBijective (fun t => eS ⟨g t, hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ t)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun t₁ t₂ h => hginj (congrArg Subtype.val (eS.injective h)), rfl⟩)
        invFun := fun π => ⟨fun t => (eS.symm (π t)).1, by
          simp only [injG, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun t₁ t₂ h => π.injective (eS.symm.injective (Subtype.ext h)), ?_⟩
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, rfl⟩; exact (eS.symm (π t)).2
          · intro hi; exact ⟨π.symm (eS ⟨i, hi⟩), by simp⟩⟩
        left_inv := fun ⟨g, hg⟩ => Subtype.ext (funext fun t => by simp)
        right_inv := fun π => Equiv.ext fun t => by simp }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard_eq.symm

private lemma two_mul_log_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    2 * Real.log (1 + u) ≤ u + (2 * Real.log 2 - 1) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + u) / 2 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  linarith

private lemma thm1_monotone_ridge_sorted (n : ℕ) (w : Fin n → ℝ) (φ : ℝ → ℝ)
    (hφ : Monotone φ) (hant : Antitone w) (hw : ∀ i, 0 ≤ w i)
    (hf1 : ∀ x : Fin n → Bool, |φ (∑ i, w i * sgn (x i))| ≤ 1) :
    let f : (Fin n → Bool) → ℝ := fun x => φ (∑ i, w i * sgn (x i))
    entS f + 3 * varR f ≤ 2 * entJ f + 14 * dirE f := by
  intro f
  set V := varR f
  have hV_nn : 0 ≤ V := varR_nonneg f
  have hJ_nn : 0 ≤ entJ f := Finset.sum_nonneg fun i _ => avg_nonneg fun x => by
    have hbd := di_bound hf1 i x
    exact Real.negMulLog_nonneg (sq_nonneg _) (by
      have h1 : di f i x ^ 2 ≤ 1 ^ 2 := sq_le_sq' (abs_le.mp hbd).1 (abs_le.mp hbd).2
      rw [one_pow] at h1; exact h1)
  have hE_nn : 0 ≤ dirE f := Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
  rcases hV_nn.eq_or_lt with hV0 | hVpos
  · have hfh0 : ∀ S : Finset (Fin n), S ≠ ∅ → fh f S = 0 := fun S hS => by
      have hsum : ∑ T : Finset (Fin n), (if T = ∅ then 0 else fh f T ^ 2) = 0 := by
        rw [← varR_eq_sum_ne]; exact hV0.symm
      have hT := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => by
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]).mp hsum S (Finset.mem_univ S)
      rw [if_neg hS] at hT; exact sq_eq_zero_iff.mp hT
    have hH0 : entS f = 0 := Finset.sum_eq_zero fun S _ => by
      by_cases hS : S = ∅
      · simp [hS]
      · rw [if_neg hS, hfh0 S hS, phi_zero]
    rw [hH0, ← hV0]; linarith
  · set c₀ : ℝ := 16 * (51 / 50 : ℝ) ^ 2 * 2 * Real.exp 1
    have he_gt : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hc₀_ge90 : 90 ≤ c₀ := by dsimp [c₀]; nlinarith
    have hc₀_pos : 0 < c₀ := by linarith
    -- Define sub-probability prior Q(S) on S ≠ ∅
    let rk : ℕ → Fin n → ℝ := fun k i =>
      min 1 ((c₀ * (k : ℝ)) / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (k : ℝ))))) ^ 2))
    let Zbase : ℝ := (181 / 90 : ℝ) * Real.exp 1 * c₀
    have hZ_pos : 0 < Zbase := by dsimp [Zbase]; positivity
    let Q : Finset (Fin n) → ℝ := fun S =>
      if S = ∅ then 0 else (3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (S.card - 1) *
        (∏ i ∈ S, rk S.card i) / Zbase ^ S.card
    have hrk_pos : ∀ (k : ℕ) (i : Fin n), 1 ≤ k → 0 < rk k i := fun k i hk => by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      dsimp [rk]
      refine lt_min zero_lt_one (div_pos (mul_pos hc₀_pos hkpos) ?_)
      have h1 : 0 < 1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (k : ℝ)))) := by
        linarith [le_max_left (0 : ℝ) (Real.log (((i.val : ℝ) + 1) / (c₀ * (k : ℝ))))]
      positivity
    have hQ_pos : ∀ S : Finset (Fin n), S ≠ ∅ → 0 < Q S := fun S hS => by
      dsimp [Q]; rw [if_neg hS]
      have hk1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact div_pos (mul_pos (by positivity) (Finset.prod_pos fun i _ => hrk_pos S.card i hk1))
        (pow_pos hZ_pos _)
    have hQ_sum : ∑ S : Finset (Fin n), Q S ≤ 1 := by
      have hfib : ∑ S : Finset (Fin n), Q S =
          ∑ k ∈ Finset.Icc 1 n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Q S := by
        have hdrop : ∑ S : Finset (Fin n), Q S =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, Q S := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; simp [Q]
        rw [hdrop, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)
          (fun S hS => Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr
            (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)),
            by simpa [Fintype.card_fin] using Finset.card_le_univ S⟩)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨And.right, fun hc => ⟨fun h0 => hne (by rw [← hc, h0, Finset.card_empty]), hc⟩⟩
      rw [hfib]
      have hlevel : ∀ k ∈ Finset.Icc 1 n,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Q S ≤
            (3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (k - 1) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            Q S = ((3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (k - 1) / Zbase ^ k) * ∏ i ∈ S, rk k i := by
          intro S hS
          have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
          have hSne : S ≠ ∅ := fun h0 => by rw [h0, Finset.card_empty] at hSc; omega
          dsimp [Q]; rw [if_neg hSne, hSc]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hprod_le : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, rk k i ≤ Zbase ^ k := by
          have h1 := sum_powersetCard_prod_le (k := k) (rk k) (fun i => (hrk_pos k i hk1).le)
          have hA90 : 90 ≤ c₀ * (k : ℝ) := by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
          have h2 := sum_rk_bound n hA90
          have h3 : ((181 / 90 : ℝ) * (c₀ * (k : ℝ))) ^ k / (k.factorial : ℝ) ≤ Zbase ^ k := by
            have hk_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
              have := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
              exact this
            have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
              rw [← Real.exp_nat_mul, mul_one]
            rw [hexp_pow] at hk_exp
            calc ((181 / 90 : ℝ) * (c₀ * (k : ℝ))) ^ k / (k.factorial : ℝ)
                = ((181 / 90 : ℝ) * c₀) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
                  rw [mul_pow, mul_pow]; ring
              _ ≤ ((181 / 90 : ℝ) * c₀) ^ k * (Real.exp 1) ^ k :=
                  mul_le_mul_of_nonneg_left hk_exp (by positivity)
              _ = Zbase ^ k := by dsimp [Zbase]; rw [← mul_pow]; congr 1; ring
          refine h1.trans (le_trans ?_ h3)
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => (hrk_pos k i hk1).le) h2 k)
            (by exact_mod_cast (Nat.factorial_pos k).le)
        calc ((3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (k - 1) / Zbase ^ k) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, rk k i
            ≤ ((3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (k - 1) / Zbase ^ k) * Zbase ^ k :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (k - 1) := div_mul_cancel₀ _ (pow_pos hZ_pos k).ne'
      calc ∑ k ∈ Finset.Icc 1 n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, Q S
          ≤ ∑ k ∈ Finset.Icc 1 n, (3 / 20 : ℝ) * (17 / 20 : ℝ) ^ (k - 1) := Finset.sum_le_sum hlevel
        _ = (3 / 20 : ℝ) * ∑ j ∈ Finset.range n, (17 / 20 : ℝ) ^ j := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
            · intro _ _; rfl
        _ ≤ 1 := by
            rw [geom_sum_eq (by norm_num : (17 / 20 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (17 / 20 : ℝ) ^ n := by positivity
            have hrew : (3 / 20 : ℝ) * (((17 / 20 : ℝ) ^ n - 1) / (17 / 20 - 1)) =
                1 - (17 / 20 : ℝ) ^ n := by ring
            rw [hrew]; linarith
    -- Gibbs inequality: entS f - negMulLog V ≤ ∑_{S ≠ ∅} fh f S ^ 2 * log(1 / Q S)
    have hgibbs : entS f - Real.negMulLog V ≤
        ∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2 * Real.log (1 / Q S) := by
      let pS : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else fh f S ^ 2 / V
      have hpS_sum : ∑ S : Finset (Fin n), pS S = 1 := by
        have h1 : ∑ S : Finset (Fin n), pS S =
            (∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2) / V := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun S _ => by dsimp [pS]; split_ifs <;> simp
        rw [h1, ← varR_eq_sum_ne, div_self hVpos.ne']
      have hpt : ∀ S : Finset (Fin n),
          Real.negMulLog (pS S) ≤ Q S - pS S + (if S = ∅ then 0 else pS S * Real.log (1 / Q S)) := by
        intro S
        by_cases hS : S = ∅
        · simp [pS, Q, hS]
        · rw [if_neg hS]; dsimp [pS]; rw [if_neg hS]
          rcases (div_nonneg (sq_nonneg (fh f S)) hVpos.le).eq_or_lt with h0 | hpos
          · rw [← h0]; simp [(hQ_pos S hS).le]
          · have hlog := Real.log_le_sub_one_of_pos (div_pos (hQ_pos S hS) hpos)
            have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
            rw [Real.log_div (hQ_pos S hS).ne' hpos.ne'] at hmul
            have hr : fh f S ^ 2 / V * (Q S / (fh f S ^ 2 / V) - 1) = Q S - fh f S ^ 2 / V := by
              rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
            rw [one_div, Real.log_inv]; unfold Real.negMulLog; linarith
      have hsum_g : ∑ S : Finset (Fin n), Real.negMulLog (pS S) ≤
          ∑ S : Finset (Fin n), if S = ∅ then 0 else pS S * Real.log (1 / Q S) := by
        calc ∑ S, Real.negMulLog (pS S)
            ≤ ∑ S, (Q S - pS S + (if S = ∅ then 0 else pS S * Real.log (1 / Q S))) :=
              Finset.sum_le_sum fun S _ => hpt S
          _ = (∑ S, Q S - ∑ S, pS S) + ∑ S, if S = ∅ then 0 else pS S * Real.log (1 / Q S) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ ≤ ∑ S, if S = ∅ then 0 else pS S * Real.log (1 / Q S) := by linarith
      have hmulV := mul_le_mul_of_nonneg_left hsum_g hVpos.le
      have hlhs : V * ∑ S : Finset (Fin n), Real.negMulLog (pS S) = entS f - Real.negMulLog V := by
        rw [Finset.mul_sum]
        have hterm : ∀ S : Finset (Fin n),
            V * Real.negMulLog (pS S) =
            (if S = ∅ then 0 else phi (fh f S)) + (if S = ∅ then 0 else fh f S ^ 2) * Real.log V := by
          intro S; dsimp [pS]; by_cases hS : S = ∅
          · simp [hS]
          · rw [if_neg hS, if_neg hS, if_neg hS]
            rcases (sq_nonneg (fh f S)).eq_or_lt with h0 | hpos
            · unfold phi; rw [← h0]; simp
            · unfold phi Real.negMulLog; rw [Real.log_div hpos.ne' hVpos.ne']; field_simp; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← varR_eq_sum_ne]
        unfold entS Real.negMulLog; ring
      have hrhs : V * ∑ S : Finset (Fin n), (if S = ∅ then 0 else pS S * Real.log (1 / Q S)) =
          ∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2 * Real.log (1 / Q S) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S = ∅
        · simp [hS]
        · dsimp [pS]; rw [if_neg hS, if_neg hS, if_neg hS, ← mul_assoc, mul_div_cancel₀ _ hVpos.ne']
      rw [hlhs, hrhs] at hmulV; exact hmulV
    -- Bound log(1 / Q S) for each S ≠ ∅
    have hlogQ_le : ∀ S : Finset (Fin n), S ≠ ∅ →
        Real.log (1 / Q S) ≤
          2 + (Real.log (20 / 17) + Real.log Zbase + (2 * Real.log 2 - 1)) * (S.card : ℝ) +
          2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) := by
      intro S hS
      have hk1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have h1Q : 1 / Q S = (20 / 3 : ℝ) * (20 / 17 : ℝ) ^ (S.card - 1) * Zbase ^ S.card *
          ∏ i ∈ S, (1 / rk S.card i) := by
        dsimp [Q]; rw [if_neg hS, Finset.prod_div_distrib, Finset.prod_const_one]
        have hne : ∏ i ∈ S, rk S.card i ≠ 0 :=
          (Finset.prod_pos fun i _ => hrk_pos S.card i hk1).ne'
        rw [one_div_div, div_pow, div_pow]; field_simp [hne, (pow_pos hZ_pos S.card).ne']
      rw [h1Q, Real.log_mul (by positivity) (Finset.prod_pos fun i _ => one_div_pos.mpr (hrk_pos S.card i hk1)).ne',
        Real.log_mul (by positivity) (pow_pos hZ_pos S.card).ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow,
        Real.log_prod fun i _ => (one_div_pos.mpr (hrk_pos S.card i hk1)).ne']
      have h20_3 : Real.log (20 / 3) ≤ 2 := by
        have hlt : (20 / 3 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]; nlinarith
        calc Real.log (20 / 3) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hlt
          _ = 2 := Real.log_exp 2
      have h17 : ((S.card - 1 : ℕ) : ℝ) * Real.log (20 / 17) ≤ (S.card : ℝ) * Real.log (20 / 17) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le S.card 1) (Real.log_nonneg (by norm_num))
      have hterm_i : ∀ i ∈ S, Real.log (1 / rk S.card i) ≤
          2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) + (2 * Real.log 2 - 1) := by
        intro i _
        set u := max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))
        have hu0 : 0 ≤ u := le_max_left _ _
        have h1rk : 1 / rk S.card i =
            max 1 ((((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) * (1 + u) ^ 2) := by
          dsimp [rk, u]
          rcases le_total 1 ((c₀ * (S.card : ℝ)) / (((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) ^ 2)) with hle | hge
          · rw [min_eq_left hle, div_one]
            have hinv : (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) ^ 2 ≤ 1 := by
              have hden : 0 < ((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) ^ 2 := by
                have : 0 < 1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) := by
                  linarith [le_max_left (0 : ℝ) (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))]
                positivity
              have h1 := (one_le_div hden).mp hle
              rw [mul_comm, ← mul_div_assoc, div_le_one (by exact_mod_cast mul_pos hc₀_pos (Nat.cast_pos.mpr hk1))]
              linarith
            exact (max_eq_left hinv).symm
          · rw [min_eq_right hge]
            have hinv : 1 ≤ (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) ^ 2 := by
              have hden : 0 < ((i.val : ℝ) + 1) * (1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) ^ 2 := by
                have : 0 < 1 + max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) := by
                  linarith [le_max_left (0 : ℝ) (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))]
                positivity
              have h1 := (div_le_one hden).mp hge
              rw [mul_comm, ← mul_div_assoc, one_le_div (by exact_mod_cast mul_pos hc₀_pos (Nat.cast_pos.mpr hk1))]
              linarith
            rw [max_eq_right hinv, one_div_div]; ring
        rw [h1rk]
        have hmax_le : Real.log (max 1 ((((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) * (1 + u) ^ 2)) ≤
            u + 2 * Real.log (1 + u) := by
          rcases le_total 1 ((((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))) * (1 + u) ^ 2) with hle | hge
          · rw [max_eq_right hle,
              Real.log_mul (by exact_mod_cast (div_pos (by positivity) (mul_pos hc₀_pos (Nat.cast_pos.mpr hk1))).ne')
                (by positivity),
              Real.log_pow]
            push_cast; linarith [le_max_right (0 : ℝ) (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))]
          · rw [max_eq_left hge, Real.log_one]
            have hlog1u : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
            linarith
        linarith [two_mul_log_one_add_le hu0]
      have hsum_i : ∑ i ∈ S, Real.log (1 / rk S.card i) ≤
          2 * (∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) +
            (S.card : ℝ) * (2 * Real.log 2 - 1) := by
        calc ∑ i ∈ S, Real.log (1 / rk S.card i)
            ≤ ∑ i ∈ S, (2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) + (2 * Real.log 2 - 1)) :=
              Finset.sum_le_sum hterm_i
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      linarith
    -- Sum Gibbs bound + lem_2B_3 + second copy of lem_2B_2!
    set Lsum := ∑ S : Finset (Fin n), if S = ∅ then 0 else
      fh f S ^ 2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))
    have hgibbs_comb : entS f - Real.negMulLog V ≤
        2 * V + (Real.log (20 / 17) + Real.log Zbase + (2 * Real.log 2 - 1)) * dirE f + 2 * Lsum := by
      refine hgibbs.trans ?_
      have hsum_le : ∑ S : Finset (Fin n), (if S = ∅ then 0 else fh f S ^ 2 * Real.log (1 / Q S)) ≤
          ∑ S : Finset (Fin n), (if S = ∅ then 0 else
            fh f S ^ 2 * (2 + (Real.log (20 / 17) + Real.log Zbase + (2 * Real.log 2 - 1)) * (S.card : ℝ) +
              2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))))) := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S = ∅
        · simp [hS]
        · rw [if_neg hS, if_neg hS]
          exact mul_le_mul_of_nonneg_left (hlogQ_le S hS) (sq_nonneg _)
      refine hsum_le.trans (le_of_eq ?_)
      have hsplit : ∀ S : Finset (Fin n),
          (if S = ∅ then (0 : ℝ) else
            fh f S ^ 2 * (2 + (Real.log (20 / 17) + Real.log Zbase + (2 * Real.log 2 - 1)) * (S.card : ℝ) +
              2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))))) =
          2 * (if S = ∅ then 0 else fh f S ^ 2) +
          (Real.log (20 / 17) + Real.log Zbase + (2 * Real.log 2 - 1)) * ((S.card : ℝ) * fh f S ^ 2) +
          2 * (if S = ∅ then 0 else fh f S ^ 2 * ∑ i ∈ S, max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ))))) := by
        intro S; by_cases hS : S = ∅
        · subst hS; simp
        · rw [if_neg hS, if_neg hS, if_neg hS]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← varR_eq_sum_ne, ← dirE_eq_sum_card]
    have h2B3 := lem_2B_3 hφ hant hw hf1
    have h2B2_sum : Lsum ≤ entJ f + (104 / 100 : ℝ) * dirE f := by
      have hswap : Lsum = ∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∈ S then fh f S ^ 2 * max 0 (Real.log (((i.val : ℝ) + 1) / (c₀ * (S.card : ℝ)))) else 0 := by
        dsimp [Lsum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [if_neg hS, ← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
      rw [hswap]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => lem_2B_2 hφ hant hw hf1 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hmin_le : ∑ i : Fin n, avg (fun x => di f i x ^ 2 *
            min (Real.log (1 / min 1 (16 / ((i.val : ℝ) + 1)))) (Real.log (1 / di f i x ^ 2))) ≤ entJ f := by
        unfold entJ; refine Finset.sum_le_sum fun i _ => avg_mono fun x => ?_
        rw [phi_eq]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      exact hs.trans (by unfold dirE; linarith)
    -- Numerical constant check: 5 + 1/(16 e) + 2*(104/100) + log(20/17) + log Zbase + (2 log 2 - 1) ≤ 14
    have hC_le14 : 5 + 1 / (16 * Real.exp 1) + 104 / 100 + 104 / 100 +
        (Real.log (20 / 17) + Real.log Zbase + (2 * Real.log 2 - 1)) ≤ 14 := by
      have hlog2_lt : Real.log 2 < 69315 / 100000 := by linarith [Real.log_two_lt_d9]
      have h16e : 1 / (16 * Real.exp 1) ≤ 1 / 43 := by
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hlog2017 : Real.log (20 / 17) ≤ 3 / 17 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 17); linarith
      have hlogZ : Real.log Zbase ≤ 2 + 6 * Real.log 2 + 3 / 64 := by
        have hZ_lt : Zbase ≤ 67 * Real.exp 2 := by
          dsimp [Zbase, c₀]
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          have : (Real.exp 1) ^ 2 = Real.exp 1 * Real.exp 1 := sq _
          rw [this]; nlinarith [Real.exp_pos 1]
        have h67 : Real.log 67 ≤ 6 * Real.log 2 + 3 / 64 := by
          have h1 : Real.log (67 / 64) ≤ 3 / 64 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 67 / 64); linarith
          rw [Real.log_div (by norm_num) (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num,
            Real.log_pow] at h1
          push_cast at h1; linarith
        calc Real.log Zbase ≤ Real.log (67 * Real.exp 2) := Real.log_le_log hZ_pos hZ_lt
          _ = Real.log 67 + 2 := by rw [Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp]
          _ ≤ 2 + 6 * Real.log 2 + 3 / 64 := by linarith
      linarith
    change Real.negMulLog V + 5 * V + Lsum ≤
      entJ f + (5 + 1 / (16 * Real.exp 1) + 104 / 100) * dirE f at h2B3
    have hdir := mul_le_mul_of_nonneg_right hC_le14 hE_nn
    linarith

private theorem thm1_monotone_ridge (n : ℕ) (w : Fin n → ℝ) (φ : ℝ → ℝ) (hφ : Monotone φ) :
    let f : (Fin n → Bool) → ℝ := fun x => φ (∑ i, w i * sgn (x i))
    (∀ x, |f x| ≤ 1) → entS f + 3 * varR f ≤ 2 * entJ f + 14 * dirE f := by
  intro f hf1
  let b : Fin n → Bool := fun i => decide (w i < 0)
  let w₁ : Fin n → ℝ := fun i => |w i|
  let f₁ : (Fin n → Bool) → ℝ := fun x => f (fun i => xor (x i) (b i))
  have hf₁_eq : f₁ = fun x => φ (∑ i, w₁ i * sgn (x i)) := funext fun x => by
    dsimp [f₁, f, w₁, b]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [sgn_xor]; by_cases h : w i < 0
    · rw [decide_eq_true h, abs_of_neg h]; cases x i <;> norm_num [sgn]
    · push Not at h; rw [decide_eq_false (not_lt.mpr h), abs_of_nonneg h]; norm_num [sgn]
  obtain ⟨hS1, hV1, hJ1, hE1⟩ := sign_flip_invariants f b
  obtain ⟨σ, hσ⟩ := exists_perm_antitone n w₁
  let w₂ : Fin n → ℝ := w₁ ∘ σ
  let f₂ : (Fin n → Bool) → ℝ := fun x => f₁ (x ∘ σ.symm)
  have hf₂_eq : f₂ = fun x => φ (∑ i, w₂ i * sgn (x i)) := funext fun x => by
    dsimp [f₂]; rw [hf₁_eq]; dsimp only [w₂, Function.comp_apply]; congr 1
    rw [← Equiv.sum_comp σ (fun j => w₁ j * sgn (x (σ.symm j)))]
    refine Finset.sum_congr rfl fun j _ => by simp
  obtain ⟨hS2, hV2, hJ2, hE2⟩ := perm_invariants f₁ σ
  have hf₂_bd : ∀ x : Fin n → Bool, |φ (∑ i, w₂ i * sgn (x i))| ≤ 1 := fun x => by
    rw [← congrFun hf₂_eq x]; exact hf1 _
  have hsorted := thm1_monotone_ridge_sorted n w₂ φ hφ hσ (fun i => abs_nonneg _) hf₂_bd
  dsimp only at hsorted
  rw [← hf₂_eq] at hsorted
  dsimp only [f₂] at hsorted
  rw [hS2, hV2, hJ2, hE2] at hsorted
  dsimp only [f₁] at hsorted
  rw [hS1, hV1, hJ1, hE1] at hsorted
  exact hsorted

/-! ### Part 4: 100% of ALL Distance-`≥ 2` Hamming-Ball Packings (`thm2_hamming_packing`, `#172` Thm M2-2) -/

private def hdist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

private lemma hdist_comm {n : ℕ} (x y : Fin n → Bool) : hdist x y = hdist y x := by
  unfold hdist; congr 1; ext i; simp [ne_comm]

private lemma hdist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    hdist x z ≤ hdist x y + hdist y z := by
  unfold hdist
  have hsub : Finset.univ.filter (fun i : Fin n => x i ≠ z i) ⊆
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)) ∪
      (Finset.univ.filter (fun i : Fin n => y i ≠ z i)) := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : x i = y i
    · exact Or.inr (hxy ▸ hi)
    · exact Or.inl hxy
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma hdist_flip_le {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hdist x (Function.update x i (!(x i))) = 1 := by
  unfold hdist
  have heq : Finset.univ.filter (fun j : Fin n => x j ≠ Function.update x i (!(x i)) j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [heq, Finset.card_singleton]

private lemma dirE_bool_eq_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dirE (fun x => sgn (f x)) = totalInfluence f := by
  rw [dirE_eq_sum_card]; rfl

private lemma dual_union_two {n : ℕ} (f₁ f₂ f : (Fin n → Bool) → Bool)
    (hdisj : ∀ x, ¬ (f₁ x = true ∧ f₂ x = true))
    (hun : ∀ x, f x = (f₁ x || f₂ x)) :
    entS (fun x => sgn (f x)) + 3 * varR (fun x => sgn (f x)) ≤
      2 * (entS (fun x => sgn (f₁ x)) + 3 * varR (fun x => sgn (f₁ x))) +
      2 * (entS (fun x => sgn (f₂ x)) + 3 * varR (fun x => sgn (f₂ x))) := by
  let g := fun x => sgn (f x); let g₁ := fun x => sgn (f₁ x); let g₂ := fun x => sgn (f₂ x)
  have hpt_g : ∀ x, g x = g₁ x + g₂ x - 1 := fun x => by
    dsimp [g, g₁, g₂]; rw [hun x]
    have hd := hdisj x
    cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all [sgn]
  have hfh_add : ∀ S : Finset (Fin n), S ≠ ∅ → fh g S = fh g₁ S + fh g₂ S := fun S hS => by
    unfold fh; simp_rw [hpt_g]
    have heq : (fun x => (g₁ x + g₂ x - 1) * chi S x) =
        fun x => (g₁ x * chi S x + g₂ x * chi S x) - chi S x := funext fun _ => by ring
    rw [heq, avg_sub, avg_add, avg_chi, if_neg hS, sub_zero]
  have hbd : ∀ (h : (Fin n → Bool) → Bool) (S : Finset (Fin n)), |fh (fun x => sgn (h x)) S| ≤ 1 := by
    intro h S
    have hp := parseval (fun x => sgn (h x))
    have h1 : avg (fun x => sgn (h x) ^ 2) = 1 := by
      simp_rw [sgn_sq]; exact avg_const 1
    rw [h1] at hp
    have hle := Finset.single_le_sum (f := fun T : Finset (Fin n) => fh (fun x => sgn (h x)) T ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
    rw [hp] at hle; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hPhi3_2pt : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      Phi3 (a + b) ≤ 2 * (Phi3 a + Phi3 b) := by
    intro a b ha hb
    set m := (a + b) / 2
    have hm : |m| ≤ 1 := by
      have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
      rw [abs_le]; dsimp [m]; constructor <;> linarith
    have h1 := Phi3_tangent ha hm
    have h2 := Phi3_tangent hb hm
    have hconv : Phi3 m ≤ (Phi3 a + Phi3 b) / 2 := by
      have hzero : psi m * (a - m) + psi m * (b - m) = 0 := by dsimp [m]; ring
      linarith
    have hscale : Phi3 (a + b) + (2 * Real.log 2) * (a + b) ^ 2 = 4 * Phi3 m := by
      unfold Phi3; dsimp [m]; rw [phi_div_two (a + b)]; ring
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    nlinarith [sq_nonneg (a + b)]
  have hrew : ∀ h : (Fin n → Bool) → ℝ,
      entS h + 3 * varR h = ∑ S : Finset (Fin n), if S = ∅ then 0 else Phi3 (fh h S) := fun h => by
    unfold entS Phi3; rw [varR_eq_sum_ne, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by by_cases hS : S = ∅ <;> simp [hS]
  rw [hrew g, hrew g₁, hrew g₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · simp [hS]
  · rw [if_neg hS, if_neg hS, if_neg hS, hfh_add S hS]
    linarith [hPhi3_2pt (fh g₁ S) (fh g₂ S) (hbd f₁ S) (hbd f₂ S)]

private lemma totalInfluence_union_sep {n : ℕ} (f₁ f₂ f : (Fin n → Bool) → Bool)
    (hsep : ∀ x y : Fin n → Bool, f₁ x = true → f₂ y = true → 2 ≤ hdist x y)
    (hun : ∀ x, f x = (f₁ x || f₂ x)) :
    totalInfluence f = totalInfluence f₁ + totalInfluence f₂ := by
  rw [← dirE_bool_eq_totalInfluence, ← dirE_bool_eq_totalInfluence, ← dirE_bool_eq_totalInfluence]
  unfold dirE; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← avg_add]; refine congrArg avg (funext fun x => ?_)
  let xf := Function.update x i false; let xt := Function.update x i true
  have hdist_ft : hdist xf xt = 1 := by
    have hxt : xt = Function.update xf i (!(xf i)) := by
      ext j; by_cases hj : j = i <;> simp [xf, xt, hj]
    rw [hxt]; exact hdist_flip_le xf i
  have hno12_ff : ¬ (f₁ xf = true ∧ f₂ xt = true) := fun ⟨h1, h2⟩ => by
    have := hsep xf xt h1 h2; omega
  have hno12_tf : ¬ (f₁ xt = true ∧ f₂ xf = true) := fun ⟨h1, h2⟩ => by
    have := hsep xt xf h1 h2; rw [hdist_comm] at this; omega
  have hno_same_f : ¬ (f₁ xf = true ∧ f₂ xf = true) := fun ⟨h1, h2⟩ => by
    have := hsep xf xf h1 h2; simp [hdist] at this
  have hno_same_t : ¬ (f₁ xt = true ∧ f₂ xt = true) := fun ⟨h1, h2⟩ => by
    have := hsep xt xt h1 h2; simp [hdist] at this
  unfold di; change ((sgn (f xf) - sgn (f xt)) / 2) ^ 2 =
      ((sgn (f₁ xf) - sgn (f₁ xt)) / 2) ^ 2 + ((sgn (f₂ xf) - sgn (f₂ xt)) / 2) ^ 2
  rw [hun xf, hun xt]
  cases hf1 : f₁ xf <;> cases ht1 : f₁ xt <;> cases hf2 : f₂ xf <;> cases ht2 : f₂ xt <;>
    simp_all [sgn]

private lemma single_ball_bound {n : ℕ} (c : Fin n → Bool) (ρ : ℕ) :
    let fB : (Fin n → Bool) → Bool := fun x => decide (hdist x c ≤ ρ)
    entS (fun x => sgn (fB x)) + 3 * varR (fun x => sgn (fB x)) ≤ 14 * totalInfluence fB := by
  intro fB
  let w : Fin n → ℝ := fun i => -sgn (c i)
  let φ : ℝ → ℝ := fun s => if s ≤ 2 * (ρ : ℝ) - (n : ℝ) then -1 else 1
  have hφ : Monotone φ := fun a b hab => by
    dsimp [φ]; split_ifs with h1 h2 h2 <;> linarith
  have hf_eq : (fun x => sgn (fB x)) = fun x => φ (∑ i, w i * sgn (x i)) := funext fun x => by
    have hsum : ∑ i : Fin n, w i * sgn (x i) = 2 * (hdist x c : ℝ) - (n : ℝ) := by
      have hpt : ∀ i : Fin n, w i * sgn (x i) = 2 * (if x i ≠ c i then (1 : ℝ) else 0) - 1 := fun i => by
        dsimp [w]; cases x i <;> cases c i <;> norm_num [sgn]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; rfl
    dsimp [fB, φ]; rw [hsum]
    by_cases hd : hdist x c ≤ ρ
    · have hle : 2 * (hdist x c : ℝ) - (n : ℝ) ≤ 2 * (ρ : ℝ) - (n : ℝ) := by
        have : (hdist x c : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hd
        linarith
      rw [decide_eq_true hd, if_pos hle]; norm_num [sgn]
    · have hgt : ¬ (2 * (hdist x c : ℝ) - (n : ℝ) ≤ 2 * (ρ : ℝ) - (n : ℝ)) := by
        have : (ρ : ℝ) < (hdist x c : ℝ) := by exact_mod_cast not_le.mp hd
        linarith
      rw [decide_eq_false hd, if_neg hgt]; norm_num [sgn]
  have hJ0 : entJ (fun x => sgn (fB x)) = 0 := by
    unfold entJ; refine Finset.sum_eq_zero fun i _ => ?_
    have hpt : ∀ x, phi (di (fun y => sgn (fB y)) i x) = 0 := fun x => by
      unfold di phi; dsimp only
      cases fB (Function.update x i false) <;> cases fB (Function.update x i true) <;>
        norm_num [sgn, Real.negMulLog]
    simp_rw [hpt]; exact avg_const 0
  have hbd : ∀ x : Fin n → Bool, |φ (∑ i, w i * sgn (x i))| ≤ 1 := fun x => by
    dsimp [φ]; split_ifs <;> norm_num
  have hridge := thm1_monotone_ridge n w φ hφ hbd
  rw [← hf_eq, hJ0, mul_zero, zero_add, dirE_bool_eq_totalInfluence] at hridge
  exact hridge

private lemma plotkin_le_two {n m : ℕ} (c : Fin m → Fin n → Bool) (ρ : Fin m → ℕ)
    (hsep : ∀ r s, r ≠ s → ρ r + ρ s + 2 ≤ hdist (c r) (c s)) :
    (Finset.univ.filter fun r : Fin m => 3 * n < 8 * ρ r).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  have hρ1 : 3 * n + 1 ≤ 8 * ρ r₁ := (Finset.mem_filter.mp hr₁).2
  have hρ2 : 3 * n + 1 ≤ 8 * ρ r₂ := (Finset.mem_filter.mp hr₂).2
  have hρ3 : 3 * n + 1 ≤ 8 * ρ r₃ := (Finset.mem_filter.mp hr₃).2
  have hd12 := hsep r₁ r₂ h12
  have hd23 := hsep r₂ r₃ h23
  have hd31 := hsep r₃ r₁ h13.symm
  have hsum_ub : hdist (c r₁) (c r₂) + hdist (c r₂) (c r₃) + hdist (c r₃) (c r₁) ≤ 2 * n := by
    unfold hdist
    have hrew : ∀ x y : Fin n → Bool,
        (Finset.univ.filter fun i : Fin n => x i ≠ y i).card =
        ∑ i : Fin n, if x i ≠ y i then 1 else 0 := fun x y => by rw [Finset.card_filter]
    rw [hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ i : Fin n, ((if c r₁ i ≠ c r₂ i then 1 else 0) + (if c r₂ i ≠ c r₃ i then 1 else 0) +
            (if c r₃ i ≠ c r₁ i then 1 else 0))
        ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => by
          cases c r₁ i <;> cases c r₂ i <;> cases c r₃ i <;> decide
      _ = 2 * n := by simp [mul_comm]
  omega

private lemma chernoff_small_ball {n : ℕ} (c : Fin n → Bool) {ρ : ℕ} (hρ : 8 * ρ ≤ 3 * n) :
    (avg (fun x => if hdist x c ≤ ρ then (1 : ℝ) else 0)) ^ 8 ≤ (65536 / 84375 : ℝ) ^ n := by
  have hsum_pow : ∑ x : Fin n → Bool, (3 / 5 : ℝ) ^ hdist x c = (8 / 5 : ℝ) ^ n := by
    have hprod : ∀ x : Fin n → Bool,
        (3 / 5 : ℝ) ^ hdist x c = ∏ i : Fin n, if x i ≠ c i then (3 / 5 : ℝ) else 1 := fun x => by
      unfold hdist; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b ≠ c i then (3 / 5 : ℝ) else 1)]
    have hfac : ∀ i : Fin n, (∑ b : Bool, if b ≠ c i then (3 / 5 : ℝ) else 1) = 8 / 5 := fun i => by
      rw [Fintype.sum_bool]; cases c i <;> norm_num
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmarkov : (3 / 5 : ℝ) ^ ρ * ∑ x : Fin n → Bool, (if hdist x c ≤ ρ then (1 : ℝ) else 0) ≤
      (8 / 5 : ℝ) ^ n := by
    rw [← hsum_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hd : hdist x c ≤ ρ
    · rw [if_pos hd, mul_one]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    · rw [if_neg hd, mul_zero]; positivity
  have havg_le : avg (fun x => if hdist x c ≤ ρ then (1 : ℝ) else 0) ≤ (4 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ ρ := by
    unfold avg
    have h35 : (0 : ℝ) < (3 / 5 : ℝ) ^ ρ := by positivity
    have h1 : ∑ x : Fin n → Bool, (if hdist x c ≤ ρ then (1 : ℝ) else 0) ≤
        (8 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ ρ := by
      have := (le_div_iff₀' h35).mpr hmarkov
      rwa [div_eq_mul_inv, ← inv_pow, show ((3 / 5 : ℝ))⁻¹ = 5 / 3 by norm_num] at this
    calc (1 / (2 : ℝ) ^ n) * ∑ x, (if hdist x c ≤ ρ then (1 : ℝ) else 0)
        ≤ (1 / (2 : ℝ) ^ n) * ((8 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ ρ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ ρ := by
          rw [← mul_assoc, one_div, ← inv_pow, ← mul_pow, show (2 : ℝ)⁻¹ * (8 / 5) = 4 / 5 by norm_num]
  have hp8 := pow_le_pow_left₀ (avg_nonneg fun x => by split_ifs <;> norm_num) havg_le 8
  calc (avg (fun x => if hdist x c ≤ ρ then (1 : ℝ) else 0)) ^ 8
      ≤ ((4 / 5 : ℝ) ^ n * (5 / 3 : ℝ) ^ ρ) ^ 8 := hp8
    _ = ((4 / 5 : ℝ) ^ 8) ^ n * (5 / 3 : ℝ) ^ (8 * ρ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 8, mul_comm ρ 8]
    _ ≤ ((4 / 5 : ℝ) ^ 8) ^ n * (5 / 3 : ℝ) ^ (3 * n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hρ) (by positivity)
    _ = (65536 / 84375 : ℝ) ^ n := by
        rw [pow_mul, ← mul_pow]; norm_num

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
    simp only [Finset.sum_singleton, pow_zero, div_one, one_mul, Finset.univ_eq_empty,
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
      rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity)
      cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * Real.negMulLog ((p0 + p1) / 2) - (Real.negMulLog p0 + Real.negMulLog p1) ≤
        Real.log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, Real.negMulLog x = x * Real.log (1 / x) := fun x => by
        unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * Real.log (1 / ((p0 + p1) / 2))) =
          (p0 + p1) * Real.log (2 / (p0 + p1)) := by
        rw [one_div_div]; ring
      rw [hrew, hrew, hrew, hhalf]
      rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    rw [hp_eq, dirE_cons (fun x => sgn (f x))]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlog2
    linarith [ih f0, ih f1]

private lemma log_one_add_ge_pade {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let h : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  suffices hh : 0 ≤ h x by dsimp [h] at hh; linarith
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h2t : 0 < 2 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s => 1 + s) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
        rwa [zero_add] at h
      exact ha.log h1t.ne'
    have hd2 : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
      have ha : HasDerivAt (fun s => 2 * s) 2 t := by
        have h := (hasDerivAt_id' t).const_mul 2
        rwa [mul_one] at h
      have hb : HasDerivAt (fun s => 2 + s) 1 t := by
        have h := (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id' t)
        rwa [zero_add] at h
      have hq := ha.fun_div hb h2t.ne'
      rwa [show (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 = 4 / (2 + t) ^ 2 by ring] at hq
    have hsub := hd1.fun_sub hd2
    rwa [show 1 / (1 + t) - 4 / (2 + t) ^ 2 = t ^ 2 / ((1 + t) * (2 + t) ^ 2) by
      field_simp [h1t.ne', h2t.ne']; ring] at hsub
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht; have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    have h1t : 0 < 1 + t := by linarith [ht'.1]
    have h2t : 0 < 2 + t := by linarith [ht'.1]
    positivity
  rw [← hh0]; exact hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx

private theorem thm2_hamming_packing (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hpack : ∃ (m : ℕ) (c : Fin m → Fin n → Bool) (ρ : Fin m → ℕ),
      (∀ r s, r ≠ s → ρ r + ρ s + 2 ≤ (Finset.univ.filter fun i => c r i ≠ c s i).card) ∧
      (∀ x, f x = true ↔ ∃ r, (Finset.univ.filter fun i => x i ≠ c r i).card ≤ ρ r)) :
    spectralEntropy f ≤ 102 * totalInfluence f := by
  obtain ⟨m, c, ρ, hsep, hfx⟩ := hpack
  let Ssm : Finset (Fin m) := Finset.univ.filter fun r : Fin m => 8 * ρ r ≤ 3 * n
  let Slg : Finset (Fin m) := Finset.univ.filter fun r : Fin m => 3 * n < 8 * ρ r
  let fB : Fin m → (Fin n → Bool) → Bool := fun r x => decide (hdist x (c r) ≤ ρ r)
  let fsm : (Fin n → Bool) → Bool := fun x => decide (∃ r ∈ Ssm, hdist x (c r) ≤ ρ r)
  let flg : (Fin n → Bool) → Bool := fun x => decide (∃ r ∈ Slg, hdist x (c r) ≤ ρ r)
  have hsep_balls : ∀ r s, r ≠ s → ∀ x y : Fin n → Bool,
      hdist x (c r) ≤ ρ r → hdist y (c s) ≤ ρ s → 2 ≤ hdist x y := by
    intro r s hrs x y hx hy
    have htri1 := hdist_triangle (c r) x (c s)
    have htri2 := hdist_triangle x y (c s)
    rw [hdist_comm (c r) x] at htri1
    have hcs := hsep r s hrs
    change ρ r + ρ s + 2 ≤ hdist (c r) (c s) at hcs
    omega
  have hdisj_sm_lg : ∀ x, ¬ (fsm x = true ∧ flg x = true) := by
    rintro x ⟨h1, h2⟩
    simp only [fsm, flg, decide_eq_true_eq] at h1 h2
    obtain ⟨r₁, hr₁, hd₁⟩ := h1; obtain ⟨r₂, hr₂, hd₂⟩ := h2
    have hne : r₁ ≠ r₂ := by
      intro heq; subst heq
      have a := (Finset.mem_filter.mp hr₁).2; have b := (Finset.mem_filter.mp hr₂).2; omega
    have h := hsep_balls r₁ r₂ hne x x hd₁ hd₂
    simp [hdist] at h
  have hsep_sm_lg : ∀ x y, fsm x = true → flg y = true → 2 ≤ hdist x y := by
    intro x y h1 h2
    simp only [fsm, flg, decide_eq_true_eq] at h1 h2
    obtain ⟨r₁, hr₁, hd₁⟩ := h1; obtain ⟨r₂, hr₂, hd₂⟩ := h2
    have hne : r₁ ≠ r₂ := by
      intro heq; subst heq
      have a := (Finset.mem_filter.mp hr₁).2; have b := (Finset.mem_filter.mp hr₂).2; omega
    exact hsep_balls r₁ r₂ hne x y hd₁ hd₂
  have hun_f : ∀ x, f x = (fsm x || flg x) := fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, fsm, flg, decide_eq_true_eq, hfx x]
    constructor
    · rintro ⟨r, hr⟩
      rcases le_or_gt (8 * ρ r) (3 * n) with hle | hgt
      · exact Or.inl ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hr⟩
      · exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hr⟩
    · rintro (⟨r, _, hr⟩ | ⟨r, _, hr⟩) <;> exact ⟨r, hr⟩
  -- Piece 1: Large balls (Slg.card ≤ 2) -> ≤ 28 * totalInfluence flg
  have hlg_bound : entS (fun x => sgn (flg x)) + 3 * varR (fun x => sgn (flg x)) ≤
      28 * totalInfluence flg := by
    have hcard : Slg.card ≤ 2 := plotkin_le_two c ρ hsep
    have hI_nn : 0 ≤ totalInfluence flg :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rcases Nat.eq_zero_or_pos Slg.card with hc0 | hcpos
    · have hemp : Slg = ∅ := Finset.card_eq_zero.mp hc0
      have hconst : ∀ x, flg x = false := fun x => by simp [flg, hemp]
      have hfh0 : ∀ S : Finset (Fin n), S ≠ ∅ → fh (fun x => sgn (flg x)) S = 0 := fun S hS => by
        unfold fh; simp_rw [hconst]; norm_num [sgn]; rw [avg_chi, if_neg hS]
      have hH0 : entS (fun x => sgn (flg x)) = 0 := Finset.sum_eq_zero fun S _ => by
        by_cases hS : S = ∅ <;> simp [hS, hfh0, phi_zero]
      have hV0 : varR (fun x => sgn (flg x)) = 0 := by
        rw [varR_eq_sum_ne]; exact Finset.sum_eq_zero fun S _ => by
          by_cases hS : S = ∅ <;> simp [hS, hfh0]
      rw [hH0, hV0]; linarith
    · rcases (Nat.succ_le_iff.mpr hcpos).eq_or_lt with hc1 | hc1lt
      · obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hc1.symm
        have heq : flg = fB r₁ := funext fun x => by simp [flg, fB, hr₁]
        rw [heq]; have hb := single_ball_bound (c r₁) (ρ r₁)
        have hI1 : 0 ≤ totalInfluence (fB r₁) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        linarith
      · have hc2 : Slg.card = 2 := by omega
        obtain ⟨r₁, r₂, hne, hr12⟩ := Finset.card_eq_two.mp hc2
        have hun2 : ∀ x, flg x = (fB r₁ x || fB r₂ x) := fun x => by
          apply Bool.eq_iff_iff.mpr; simp [flg, fB, hr12]
        have hdisj2 : ∀ x, ¬ (fB r₁ x = true ∧ fB r₂ x = true) := fun x ⟨h1, h2⟩ => by
          simp only [fB, decide_eq_true_eq] at h1 h2
          have := hsep_balls r₁ r₂ hne x x h1 h2; simp [hdist] at this
        have hsep2 : ∀ x y, fB r₁ x = true → fB r₂ y = true → 2 ≤ hdist x y := fun x y h1 h2 => by
          simp only [fB, decide_eq_true_eq] at h1 h2; exact hsep_balls r₁ r₂ hne x y h1 h2
        have hdu := dual_union_two (fB r₁) (fB r₂) flg hdisj2 hun2
        have hIeq := totalInfluence_union_sep (fB r₁) (fB r₂) flg hsep2 hun2
        have hb1 := single_ball_bound (c r₁) (ρ r₁)
        have hb2 := single_ball_bound (c r₂) (ρ r₂)
        rw [hIeq]; linarith
  -- Piece 2: Small balls (ρ ≤ 3n/8) -> ≤ 35 * totalInfluence fsm
  have hsm_bound : entS (fun x => sgn (fsm x)) + 3 * varR (fun x => sgn (fsm x)) ≤
      35 * totalInfluence fsm := by
    have hI_nn : 0 ≤ totalInfluence fsm :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    -- Helper: measure and influence add over any subset T ⊆ Ssm
    have hadd_sub : ∀ T : Finset (Fin m),
        let fT : (Fin n → Bool) → Bool := fun x => decide (∃ r ∈ T, hdist x (c r) ≤ ρ r)
        avg (fun x => if fT x then (1 : ℝ) else 0) = ∑ r ∈ T, avg (fun x => if fB r x then (1 : ℝ) else 0) ∧
        totalInfluence fT = ∑ r ∈ T, totalInfluence (fB r) := by
      intro T; induction T using Finset.induction with
      | empty =>
        constructor
        · simp [avg]
        · rw [← dirE_bool_eq_totalInfluence]; unfold dirE
          simp [avg, di]
      | @insert r₀ T hr₀ ih =>
        let fT : (Fin n → Bool) → Bool := fun x => decide (∃ r ∈ T, hdist x (c r) ≤ ρ r)
        let fT' : (Fin n → Bool) → Bool := fun x => decide (∃ r ∈ insert r₀ T, hdist x (c r) ≤ ρ r)
        have hun' : ∀ x, fT' x = (fB r₀ x || fT x) := fun x => by
          apply Bool.eq_iff_iff.mpr; simp [fT', fB, fT]
        have hsep' : ∀ x y, fB r₀ x = true → fT y = true → 2 ≤ hdist x y := fun x y h1 h2 => by
          simp only [fB, fT, decide_eq_true_eq] at h1 h2
          obtain ⟨r, hrT, hdr⟩ := h2
          exact hsep_balls r₀ r (fun h => hr₀ (h ▸ hrT)) x y h1 hdr
        have hdisj' : ∀ x, ¬ (fB r₀ x = true ∧ fT x = true) := fun x ⟨h1, h2⟩ => by
          have := hsep' x x h1 h2; simp [hdist] at this
        constructor
        · rw [Finset.sum_insert hr₀, ← ih.1, ← avg_add]
          refine congrArg avg (funext fun x => ?_)
          change (if fT' x = true then (1 : ℝ) else 0) =
            (if fB r₀ x = true then 1 else 0) + (if fT x = true then 1 else 0)
          rw [hun' x]; have hd := hdisj' x
          cases h1 : fB r₀ x <;> cases h2 : fT x <;> simp_all
        · rw [Finset.sum_insert hr₀, ← ih.2]
          exact totalInfluence_union_sep (fB r₀) fT fT' hsep' hun'
    set psm := avg (fun x => if fsm x then (1 : ℝ) else 0)
    have hpsm0 : 0 ≤ psm := avg_nonneg fun x => by split_ifs <;> norm_num
    have hpsm1 : psm ≤ 1 := by
      rw [← avg_const (n := n) 1]; exact avg_mono fun x => by split_ifs <;> norm_num
    have hfh0 : fh (fun x => sgn (fsm x)) ∅ = 1 - 2 * psm := by
      unfold fh; simp only [chi, Finset.prod_empty, mul_one]
      have hpt : ∀ x, sgn (fsm x) = 1 - 2 * (if fsm x then (1 : ℝ) else 0) := fun x => by
        cases fsm x <;> norm_num [sgn]
      simp_rw [hpt, avg_sub, avg_const, avg_const_mul]; rfl
    set Vsm := varR (fun x => sgn (fsm x))
    have hVsm_eq : Vsm = 4 * psm * (1 - psm) := by
      unfold Vsm varR; rw [hfh0]; simp_rw [sgn_sq]; rw [avg_const]; ring
    have hVsm_nn : 0 ≤ Vsm := varR_nonneg _
    have hlog_ratio : (37678 / 149911 : ℝ) ≤ Real.log (84375 / 65536) := by
      have h := log_one_add_ge_pade (show (0 : ℝ) ≤ 18839 / 65536 by norm_num)
      have h1 : 1 + (18839 / 65536 : ℝ) = 84375 / 65536 := by norm_num
      have h2 : 2 * (18839 / 65536 : ℝ) / (2 + 18839 / 65536) = 37678 / 149911 := by norm_num
      rwa [h1, h2] at h
    set α : ℝ := Real.log (84375 / 65536) / (8 * Real.log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
    -- Harper–Hart on each small ball + Chernoff gives 2 * α * n * psm ≤ totalInfluence fsm
    have hnV_le : (n : ℝ) * Vsm ≤ (2 / α) * totalInfluence fsm := by
      have hball_I : ∀ r ∈ Ssm,
          2 * α * (n : ℝ) * avg (fun x => if fB r x then (1 : ℝ) else 0) ≤ totalInfluence (fB r) := by
        intro r hr
        set pr := avg (fun x => if fB r x then (1 : ℝ) else 0)
        have hpr0 : 0 ≤ pr := avg_nonneg fun x => by split_ifs <;> norm_num
        rcases hpr0.eq_or_lt with h0 | hpr_pos
        · rw [← h0, mul_zero]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        · have hch : pr ^ 8 ≤ (65536 / 84375 : ℝ) ^ n := by
            have h0 := chernoff_small_ball (c r) (Finset.mem_filter.mp hr).2
            have heq : pr = avg (fun x => if hdist x (c r) ≤ ρ r then (1 : ℝ) else 0) :=
              congrArg avg (funext fun x => by simp [fB])
            rwa [heq]
          have hlog_pr : (n : ℝ) * Real.log (84375 / 65536) ≤ 8 * (-Real.log pr) := by
            have h1 := Real.log_le_log (pow_pos hpr_pos 8) hch
            rw [Real.log_pow, Real.log_pow] at h1
            have hinv : Real.log (65536 / 84375) = -Real.log (84375 / 65536) := by
              rw [← Real.log_inv]; norm_num
            rw [hinv] at h1; push_cast at h1; linarith
          have hharper := harper_cube n (fB r)
          rw [dirE_bool_eq_totalInfluence] at hharper
          have hstep : Real.log 2 * (2 * α * (n : ℝ) * pr) ≤ Real.log 2 * totalInfluence (fB r) := by
            have h1 : Real.log 2 * (2 * α * (n : ℝ) * pr) =
                (1 / 4) * pr * ((n : ℝ) * Real.log (84375 / 65536)) := by
              dsimp [α]; field_simp [hlog2_pos.ne']; ring
            rw [h1]
            have h2 : (1 / 4) * pr * ((n : ℝ) * Real.log (84375 / 65536)) ≤
                2 * Real.negMulLog pr := by
              unfold Real.negMulLog; nlinarith
            exact h2.trans hharper
          exact le_of_mul_le_mul_left hstep hlog2_pos
      have hI_lb : 2 * α * (n : ℝ) * psm ≤ totalInfluence fsm := by
        obtain ⟨h1, h2⟩ := hadd_sub Ssm
        change psm = ∑ r ∈ Ssm, avg (fun x => if fB r x then (1 : ℝ) else 0) at h1
        change totalInfluence fsm = ∑ r ∈ Ssm, totalInfluence (fB r) at h2
        rw [h1, h2, Finset.mul_sum]; exact Finset.sum_le_sum hball_I
      have hV_4p : Vsm ≤ 4 * psm := by rw [hVsm_eq]; nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
      have h1 : (n : ℝ) * Vsm * α ≤ (n : ℝ) * (4 * psm) * α := by
        have hna : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα_pos.le
        nlinarith
      linarith
    -- Harper–Hart on fsm gives negMulLog Vsm ≤ (2 log 2) * totalInfluence fsm
    have hV_harper : Real.negMulLog Vsm ≤ (2 * Real.log 2) * totalInfluence fsm := by
      have hf1 := harper_cube n fsm; rw [dirE_bool_eq_totalInfluence] at hf1
      have hf2 := harper_cube n (fun x => !fsm x)
      have hpnot : avg (fun x => if !fsm x then (1 : ℝ) else 0) = 1 - psm := by
        have hpt : ∀ x, (if !fsm x then (1 : ℝ) else 0) = 1 - (if fsm x then 1 else 0) := fun x => by
          cases fsm x <;> norm_num
        simp_rw [hpt, avg_sub, avg_const]; rfl
      have hInot : dirE (fun x => sgn (!fsm x)) = totalInfluence fsm := by
        rw [← dirE_bool_eq_totalInfluence]; unfold dirE
        refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => ?_)
        unfold di; dsimp only
        cases fsm (Function.update x i false) <;> cases fsm (Function.update x i true) <;>
          norm_num [sgn]
      rw [hpnot, hInot] at hf2
      have hhalf : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 → Real.negMulLog (4 * q * (1 - q)) ≤ 4 * Real.negMulLog q := by
        intro q hq0 hq12; rcases hq0.eq_or_lt with rfl | hqpos
        · simp
        · unfold Real.negMulLog
          have hlog4 : 0 ≤ Real.log (4 * (1 - q)) := Real.log_nonneg (by linarith)
          have hlogq : Real.log q ≤ 0 := Real.log_nonpos hqpos.le (by linarith)
          rw [show 4 * q * (1 - q) = q * (4 * (1 - q)) by ring, Real.log_mul hqpos.ne' (by linarith)]
          have h1 : 0 ≤ 4 * q * (1 - q) * Real.log (4 * (1 - q)) := mul_nonneg (by nlinarith) hlog4
          have h2 : 0 ≤ 4 * q ^ 2 * (-Real.log q) := mul_nonneg (by positivity) (by linarith)
          linarith
      rcases le_total psm (1 / 2) with hle | hge
      · rw [hVsm_eq]; linarith [hhalf psm hpsm0 hle]
      · rw [hVsm_eq, show 4 * psm * (1 - psm) = 4 * (1 - psm) * (1 - (1 - psm)) by ring]
        linarith [hhalf (1 - psm) (by linarith) (by linarith)]
    -- Max-entropy + Poincaré + numerical constant ≤ 35
    have hpoinc : Vsm ≤ totalInfluence fsm := by
      rw [← dirE_bool_eq_totalInfluence]; exact poincare_real _
    have hCsm_le : 2 * Real.log 2 + 3 + 2 * Real.log 2 / α ≤ 35 := by
      have hlog2_lt : Real.log 2 < 69315 / 100000 := by linarith [Real.log_two_lt_d9]
      have h1 : 2 * Real.log 2 / α = 16 * Real.log 2 ^ 2 / Real.log (84375 / 65536) := by
        dsimp [α]; field_simp [hlog2_pos.ne']; ring
      rw [h1]
      have hnum : 16 * Real.log 2 ^ 2 ≤ 16 * (69315 / 100000 : ℝ) ^ 2 := by nlinarith
      have hdiv : 16 * Real.log 2 ^ 2 / Real.log (84375 / 65536) ≤
          16 * (69315 / 100000 : ℝ) ^ 2 / (37678 / 149911) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hlog_ratio
      linarith
    rcases hVsm_nn.eq_or_lt with hV0 | hVpos
    · have hfh0' : ∀ S : Finset (Fin n), S ≠ ∅ → fh (fun x => sgn (fsm x)) S = 0 := fun S hS => by
        have hsum : ∑ T : Finset (Fin n), (if T = ∅ then 0 else fh (fun x => sgn (fsm x)) T ^ 2) = 0 := by
          rw [← varR_eq_sum_ne]; exact hV0.symm
        have hT := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => by
          split_ifs <;> [exact le_rfl; exact sq_nonneg _]).mp hsum S (Finset.mem_univ S)
        rw [if_neg hS] at hT; exact sq_eq_zero_iff.mp hT
      have hH0 : entS (fun x => sgn (fsm x)) = 0 := Finset.sum_eq_zero fun S _ => by
        by_cases hS : S = ∅
        · simp [hS]
        · rw [if_neg hS, hfh0' S hS, phi_zero]
      rw [hH0, ← hV0]; linarith
    · let pS : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else fh (fun x => sgn (fsm x)) S ^ 2 / Vsm
      have hpS_nn : ∀ S, 0 ≤ pS S := fun S => by
        dsimp [pS]; split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) hVpos.le]
      have hpS_sum : ∑ S : Finset (Fin n), pS S = 1 := by
        have h1 : ∑ S : Finset (Fin n), pS S =
            (∑ S : Finset (Fin n), if S = ∅ then 0 else fh (fun x => sgn (fsm x)) S ^ 2) / Vsm := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun S _ => by dsimp [pS]; split_ifs <;> simp
        rw [h1, ← varR_eq_sum_ne, div_self hVpos.ne']
      have hmaxent : ∑ S : Finset (Fin n), Real.negMulLog (pS S) ≤ (n : ℝ) * Real.log 2 := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hpt : ∀ S : Finset (Fin n),
            Real.negMulLog (pS S) ≤ 1 / (2 : ℝ) ^ n - pS S + pS S * ((n : ℝ) * Real.log 2) := fun S => by
          rcases (hpS_nn S).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · have hlog := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr h2pos) hpos)
            have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
            rw [Real.log_div (one_div_pos.mpr h2pos).ne' hpos.ne', one_div, Real.log_inv, Real.log_pow] at hmul
            have hr2 : pS S * (1 / (2 : ℝ) ^ n / pS S - 1) = 1 / (2 : ℝ) ^ n - pS S := by field_simp
            rw [one_div] at hr2 ⊢
            unfold Real.negMulLog; linarith
        calc ∑ S, Real.negMulLog (pS S)
            ≤ ∑ S, (1 / (2 : ℝ) ^ n - pS S + pS S * ((n : ℝ) * Real.log 2)) := Finset.sum_le_sum fun S _ => hpt S
          _ = (∑ _S : Finset (Fin n), 1 / (2 : ℝ) ^ n) - (∑ S, pS S) + (∑ S, pS S) * ((n : ℝ) * Real.log 2) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = (n : ℝ) * Real.log 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2pos.ne', hpS_sum]; ring
      have hdecomp : entS (fun x => sgn (fsm x)) =
          Real.negMulLog Vsm + Vsm * ∑ S : Finset (Fin n), Real.negMulLog (pS S) := by
        rw [Finset.mul_sum]
        have hterm : ∀ S : Finset (Fin n),
            Vsm * Real.negMulLog (pS S) =
            (if S = ∅ then 0 else phi (fh (fun x => sgn (fsm x)) S)) +
              (if S = ∅ then 0 else fh (fun x => sgn (fsm x)) S ^ 2) * Real.log Vsm := fun S => by
          dsimp [pS]; by_cases hS : S = ∅
          · simp [hS]
          · rw [if_neg hS, if_neg hS, if_neg hS]
            rcases (sq_nonneg (fh (fun x => sgn (fsm x)) S)).eq_or_lt with h0 | hpos
            · unfold phi; rw [← h0]; simp
            · unfold phi Real.negMulLog; rw [Real.log_div hpos.ne' hVpos.ne']; field_simp; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← varR_eq_sum_ne]
        unfold entS Real.negMulLog; ring
      have h2nd : Vsm * ∑ S : Finset (Fin n), Real.negMulLog (pS S) ≤ (2 * Real.log 2 / α) * totalInfluence fsm := by
        calc Vsm * ∑ S, Real.negMulLog (pS S)
            ≤ Vsm * ((n : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hmaxent hVpos.le
          _ = Real.log 2 * ((n : ℝ) * Vsm) := by ring
          _ ≤ Real.log 2 * ((2 / α) * totalInfluence fsm) := mul_le_mul_of_nonneg_left hnV_le hlog2_pos.le
          _ = (2 * Real.log 2 / α) * totalInfluence fsm := by ring
      rw [hdecomp]; nlinarith
  -- Pair A_sm and A_lg via 3-line Dual Finite-Union Lemma -> ≤ 70 * totalInfluence f -> ≤ 102 bits!
  have hdu := dual_union_two fsm flg f hdisj_sm_lg hun_f
  have hIeq := totalInfluence_union_sep fsm flg f hsep_sm_lg hun_f
  have hI_lg_nn : 0 ≤ totalInfluence flg :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hI_f_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h70 : entS (fun x => sgn (f x)) + 3 * varR (fun x => sgn (f x)) ≤ 70 * totalInfluence f := by
    rw [hIeq]; linarith
  have hV_eq : varR (fun x => sgn (f x)) = 1 - fourier f ∅ ^ 2 := by
    unfold varR; simp_rw [sgn_sq]; rw [avg_const]; rfl
  have hV_nn : 0 ≤ varR (fun x => sgn (f x)) := varR_nonneg _
  have hempty : phi (fourier f ∅) ≤ 3 * varR (fun x => sgn (f x)) := by
    rw [hV_eq] at hV_nn ⊢; unfold phi; linarith [negMulLog_le_one_sub (sq_nonneg (fourier f ∅))]
  have htot_nat : phi (fourier f ∅) + entS (fun x => sgn (f x)) ≤ 70 * totalInfluence f := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hconv : spectralEntropy f = (phi (fourier f ∅) + entS (fun x => sgn (f x))) / Real.log 2 := by
    unfold spectralEntropy entS phi
    have hsplit : ∑ S : Finset (Fin n), Real.negMulLog (fourier f S ^ 2) =
        Real.negMulLog (fourier f ∅ ^ 2) +
          ∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh (fun x => sgn (f x)) S ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
    rw [← hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold Real.logb Real.negMulLog; rw [one_div, Real.log_inv]; ring
  rw [hconv, div_le_iff₀ hlog2]
  nlinarith

/-! ### Part 5: Assembly of `OMA.solution` -/

theorem r25_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R25.H1 :=
  ⟨thm1_monotone_ridge, thm2_hamming_packing⟩

end OMA.FEIR25H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R25.H1 :=
  OMA.FEIR25H1.r25_h1_proof
