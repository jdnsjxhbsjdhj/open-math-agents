import OMAReductions.R_wpc_entropy_influence_conjecture_R21

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R21.H1`
(Door 1 Entropic Dirichlet Tangent Foundational Package)

We prove all four unconditional theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R21.H1` for pure-`L²` natural-log functionals on
`f : (Fin n → Bool) → ℝ`:

1. **Universal Harmonic-Cancellation Immunity (`thm1_harmonic`)**:
   For every `f : (Fin n → Bool) → ℝ` with `∀ x, |f x| ≤ 1`,
   `-⟨L f, K f⟩ ≤ 2 · (‖L f‖₂² - dirE f) - entJ f`,
   from monotonicity of `ψ(t) = 2 t (log(1 / t²) + 2) = Φ₃'(t)` on `[-1, 1]` and the exact
   commutator `L (D_i f) = D_i (L f) - D_i f`.
2. **Degree-`≤ 2` Entropic Dirichlet Inequality & Linear Heat-Flow Tangent (`thm2_deg2`)**:
   For every real `f ∈ [-1, 1]^{2^n}` with `deg(f) ≤ 2`,
   `entS f ≤ entJ f + 3 · dirE f` (in fact with constant `log 6 < 3`) AND the exact
   heat-flow tangent bound `∑_{S ≠ ∅} |S| · negMulLog(f̂(S)²) - ⟨L f, K f⟩ ≤ 2 ‖L f‖₂² + dirE f`
   (`R'_Δ₂(f) ≤ 3`, via pointwise `Q₃(D_i f) ≥ 0`, affine fourth moment `E[u⁴] ≤ 3 E[u²]²`,
   and the elementary derivative bound `ψ(b) - ψ(a) ≥ 2 (b - a) log(1 / (a² + b²))`).
3. **Zero-`k` Non-Mean-Zero `k`-Fold Product Tensorization (`thm3_prod_tensor`)**:
   For every `k`-fold disjoint-block product `f x = ∏ r, u r x` with `|u r x| ≤ 1` satisfying
   `entS (u r) ≤ entJ (u r) + c · dirE (u r)`,
   `entS f ≤ entJ f + (c + 3) · dirE f` (zero `k`-dependence, via the `Φ₃` supporting-line
   inequality `ϕ(μ_r) - E[ϕ(u_r)] ≤ 3 Var(u_r) ≤ 3 I(u_r)` and `α_r = min(1, ∑_{s ≠ r} I_s / v_s)`),
   and exact `entS f ≤ entJ f + c · dirE f` when all `u r` are mean-zero.
4. **Exact Sharp Symmetric Boolean Heat-Flow Inequality (`thm4_sym_bool`)**:
   For every symmetric Boolean `f : (Fin n → Bool) → Bool`,
   `∑_{S ≠ ∅} |S| · negMulLog(f̂(S)²) ≤ (4 · log 2) · ∑_S |S|² · f̂(S)²`,
   via adjacent-jump sign alternation `d(j) d(j + 1) ≤ 0`, edge-flip pairing giving
   `E[(L f)²] ≥ ((n + 1) / 2) · I(f)`, and even-integer Fourier granularity `|f̂(S)| ≥ 2^{-(n-1)}`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR21H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 0: Core Definitions and Discrete Fourier Calculus -/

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

private noncomputable def entJ {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => phi (di f i x))

private noncomputable def entS {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), if S = ∅ then 0 else phi (fh f S)

private noncomputable def dirE {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => di f i x ^ 2)

private noncomputable def lap {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, sgn (x i) * di f i x

private noncomputable def kf {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, sgn (x i) * di f i x * Real.log (1 / di f i x ^ 2)

private noncomputable def dirPhi3 {n : ℕ} (u : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ j, avg (fun x => di u j x * di (fun y => psi (u y)) j x)

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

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

private lemma di_update_self {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) (b : Bool) :
    di f i (Function.update x i b) = di f i x := by
  simp [di]

private lemma di_bound {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (i : Fin n) (x : Fin n → Bool) : |di f i x| ≤ 1 := by
  unfold di
  have h1 := hf (Function.update x i false)
  have h2 := hf (Function.update x i true)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma di_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ)
    (i : Fin n) (x : Fin n → Bool) :
    di (fun y => ∑ j ∈ s, g j y) i x = ∑ j ∈ s, di (g j) i x := by
  simp only [di, ← Finset.sum_sub_distrib, Finset.sum_div]

private lemma di_comm {n : ℕ} (f : (Fin n → Bool) → ℝ) (i j : Fin n) (x : Fin n → Bool) :
    di (di f i) j x = di (di f j) i x := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [di, Function.update_comm hij]
    ring

private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (Function.update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool,
      h x * (sgn (x i) * v x) +
      h (Function.update x i (!(x i))) * (sgn (Function.update x i (!(x i)) i) *
        v (Function.update x i (!(x i)))) =
      2 * (di h i x * v x) := by
    intro x
    rw [Function.update_self, hv x !(x i)]
    unfold di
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
  rw [h1, avg_const_mul] at h2
  linarith

private lemma sum_avg_di_mul_di {n : ℕ} (u v : (Fin n → Bool) → ℝ) :
    ∑ j : Fin n, avg (fun x => di u j x * di v j x) = avg (fun x => lap u x * v x) := by
  have hterm : ∀ j : Fin n,
      avg (fun x => di u j x * di v j x) = avg (fun x => (sgn (x j) * di u j x) * v x) := by
    intro j
    calc avg (fun x => di u j x * di v j x)
        = avg (fun x => di v j x * di u j x) := congrArg avg (funext fun x => mul_comm _ _)
      _ = avg (fun x => v x * (sgn (x j) * di u j x)) :=
          avg_di_mul_indep j v (di u j) (di_update_self u j)
      _ = avg (fun x => (sgn (x j) * di u j x) * v x) :=
          congrArg avg (funext fun x => mul_comm _ _)
  simp_rw [hterm, ← avg_sum]
  refine congrArg avg (funext fun x => ?_)
  simp only [lap, Finset.sum_mul]

private lemma lap_di {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    lap (di f i) x = di (lap f) i x - di f i x := by
  have h1 : di (lap f) i x = ∑ j : Fin n, di (fun y => sgn (y j) * di f j y) i x := by
    unfold lap; exact di_sum Finset.univ _ i x
  rw [h1]
  unfold lap
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag1 : sgn (x i) * di (di f i) i x = 0 := by
    simp [di]
  have hdiag2 : di (fun y => sgn (y i) * di f i y) i x = di f i x := by
    unfold di
    simp only [Function.update_self, Function.update_idem, sgn]
    norm_num
  have hoff : ∑ j ∈ Finset.univ.erase i, sgn (x j) * di (di f i) j x =
      ∑ j ∈ Finset.univ.erase i, di (fun y => sgn (y j) * di f j y) i x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [di_comm f i j x]
    unfold di
    simp only [Function.update_of_ne hji]
    ring
  rw [hdiag1, hdiag2, hoff]; ring

private lemma sum_powerset_prod {ι : Type*} [DecidableEq ι] (A : Finset ι) (a : ι → ℝ) :
    ∑ S ∈ A.powerset, ∏ i ∈ S, a i = ∏ i ∈ A, (1 + a i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j S, a i = a j * ∑ S ∈ A.powerset, ∏ i ∈ S, a i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        exact Finset.prod_insert (fun h => hj (Finset.mem_powerset.mp hS h))
      rw [h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun T => T.erase j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro S hS him
      rw [Finset.mem_image] at him
      rcases him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma sum_fset_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) :=
    fun S => (Finset.prod_mul_distrib).symm
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp, sum_powerset_prod]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    have h2 : ∀ i : Fin n, 1 + sgn (x i) * sgn (x i) = 2 := fun i => by
      cases x i <;> norm_num [sgn]
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  symm
  calc ∑ S : Finset (Fin n), fh g S * chi S x
      = (1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n), ∑ y, g y * (chi S y * chi S x) := by
        simp only [fh, avg]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) * ∑ y, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) * (g x * (2 : ℝ) ^ n) := by
        congr 1; simp [sum_fset_chi]
    _ = g x := by field_simp

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh g S ^ 2
      = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
          ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
          ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x ^ 2) := by
        unfold avg
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h]; field_simp

private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x : Fin n → Bool,
        di g i (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i))) =
        -(di g i x * chi S x) := by
      intro x
      rw [di_update_self]
      unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 : fh (di g i) S = -fh (di g i) S := by
      calc fh (di g i) S
          = avg (fun x => di g i (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i)))) :=
            (avg_flip i _).symm
        _ = avg (fun x => -(di g i x * chi S x)) := congrArg avg (funext hneg)
        _ = -fh (di g i) S := by
            simpa [fh] using avg_const_mul (-1) (fun x => di g i x * chi S x)
    linarith
  · rw [if_neg hi]
    unfold fh
    have hind : ∀ x b, chi S (Function.update x i b) = chi S x := fun x b =>
      Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    rw [avg_di_mul_indep i g (chi S) hind]
    refine congrArg avg (funext fun x => ?_)
    unfold chi; rw [Finset.prod_insert hi]

private lemma fh_lap {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fh (lap g) S = (S.card : ℝ) * fh g S := by
  have h1 : fh (lap g) S = ∑ i : Fin n, avg (fun x => (sgn (x i) * di g i x) * chi S x) := by
    unfold fh lap
    rw [← avg_sum]
    exact congrArg avg (funext fun x => Finset.sum_mul _ _ _)
  rw [h1]
  have hterm : ∀ i : Fin n,
      avg (fun x => (sgn (x i) * di g i x) * chi S x) = if i ∈ S then fh g S else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hchi : ∀ x : Fin n → Bool,
          (sgn (x i) * di g i x) * chi S x = di g i x * chi (S.erase i) x := by
        intro x; unfold chi
        rw [← Finset.mul_prod_erase S _ hi]
        have := sgn_mul_self (x i)
        calc sgn (x i) * di g i x * (sgn (x i) * ∏ j ∈ S.erase i, sgn (x j))
            = (sgn (x i) * sgn (x i)) * (di g i x * ∏ j ∈ S.erase i, sgn (x j)) := by ring
          _ = di g i x * ∏ j ∈ S.erase i, sgn (x j) := by rw [this, one_mul]
      calc avg (fun x => (sgn (x i) * di g i x) * chi S x)
          = fh (di g i) (S.erase i) := congrArg avg (funext hchi)
        _ = fh g S := by rw [fh_di, if_neg (Finset.notMem_erase i S), Finset.insert_erase hi]
    · rw [if_neg hi]
      have hchi : ∀ x : Fin n → Bool,
          (sgn (x i) * di g i x) * chi S x = di g i x * chi (insert i S) x := by
        intro x; unfold chi; rw [Finset.prod_insert hi]; ring
      calc avg (fun x => (sgn (x i) * di g i x) * chi S x)
          = fh (di g i) (insert i S) := congrArg avg (funext hchi)
        _ = 0 := by rw [fh_di, if_pos (Finset.mem_insert_self i S)]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1; simp

private lemma sum_sum_fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    ∑ i : Fin n, ∑ T : Finset (Fin n), F (fh (di g i) T) =
    ∑ S : Finset (Fin n), (S.card : ℝ) * F (fh g S) := by
  have hstep : ∀ i : Fin n,
      ∑ T : Finset (Fin n), F (fh (di g i) T) =
      ∑ S : Finset (Fin n), if i ∈ S then F (fh g S) else 0 := by
    intro i
    simp_rw [fh_di]
    have hite : ∀ T : Finset (Fin n),
        F (if i ∈ T then 0 else fh g (insert i T)) =
        if i ∉ T then F (fh g (insert i T)) else 0 := by
      intro T; by_cases hi : i ∈ T <;> simp [hi, hF0]
    simp_rw [hite]
    rw [← Finset.sum_filter (p := fun T : Finset (Fin n) => i ∉ T) (s := Finset.univ)]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact ⟨S.erase i, by simp, Finset.insert_erase hS⟩
    · intro _ _; rfl
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1; simp

private lemma dirE_eq_sum_card {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    dirE g = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
  unfold dirE
  simp_rw [← parseval]
  exact sum_sum_fh_di g (fun t => t ^ 2) (by norm_num)

private lemma avg_lap_sq_eq {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    avg (fun x => lap g x ^ 2) = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh g S ^ 2 := by
  rw [← parseval]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fh_lap, mul_pow]

private lemma poincare_real {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g x ^ 2) - fh g ∅ ^ 2 ≤ dirE g := by
  rw [← parseval, dirE_eq_sum_card]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  simp only [add_sub_cancel_left, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
  nlinarith [sq_nonneg (fh g S)]

/-! ### Part 1: Analytic Properties of `phi`, `psi`, and `Phi3` -/

private lemma phi_eq (t : ℝ) : phi t = t ^ 2 * Real.log (1 / t ^ 2) := by
  unfold phi Real.negMulLog; rw [one_div, Real.log_inv]; ring

private lemma phi_zero : phi 0 = 0 := by simp [phi]

private lemma phi_one : phi 1 = 0 := by simp [phi]

private lemma phi_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ phi t := by
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2; linarith
  exact Real.negMulLog_nonneg (sq_nonneg t) ht2

private lemma phi_mul (a b : ℝ) : phi (a * b) = b ^ 2 * phi a + a ^ 2 * phi b := by
  by_cases ha : a = 0
  · subst ha; simp [phi]
  by_cases hb : b = 0
  · subst hb; simp [phi]
  unfold phi Real.negMulLog
  rw [mul_pow, Real.log_mul (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)]
  ring

private lemma phi_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    phi (∏ r ∈ s, a r) = ∑ r ∈ s, phi (a r) * ∏ t ∈ s.erase r, a t ^ 2 := by
  induction s using Finset.induction with
  | empty => simp [phi]
  | @insert r s hr ih =>
    rw [Finset.prod_insert hr, phi_mul, ih, Finset.sum_insert hr, Finset.erase_insert hr,
      Finset.prod_pow, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hur : u ≠ r := ne_of_mem_of_not_mem hu hr
      rw [Finset.erase_insert_of_ne hur.symm, Finset.prod_insert (by simp [hr])]
      ring

private lemma psi_zero : psi 0 = 0 := by simp [psi]

private lemma psi_neg (t : ℝ) : psi (-t) = -psi t := by
  unfold psi; simp

private lemma hasDerivAt_psi_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt psi (2 * Real.log (1 / t ^ 2)) t := by
  have heq : ∀ᶠ s in nhds t, psi s = -4 * (s * Real.log s) + 4 * s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    unfold psi
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  have hml : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht.ne')
  have hd : HasDerivAt (fun s : ℝ => -4 * (s * Real.log s) + 4 * s)
      (-4 * (1 * Real.log t + t * t⁻¹) + 4 * 1) t :=
    (hml.const_mul (-4)).fun_add ((hasDerivAt_id' t).const_mul 4)
  have hval : -4 * (1 * Real.log t + t * t⁻¹) + 4 * 1 = 2 * Real.log (1 / t ^ 2) := by
    rw [mul_inv_cancel₀ ht.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq heq

private lemma psi_sub_ge {M a b : ℝ} (hM : 0 < M) (ha : |a| ≤ M) (hb : |b| ≤ M) (hab : a ≤ b) :
    2 * (b - a) * Real.log (1 / M ^ 2) ≤ psi b - psi a := by
  let g : ℝ → ℝ := fun t => psi t - 2 * Real.log (1 / M ^ 2) * t
  suffices hmono : g a ≤ g b by simp only [g] at hmono; linarith
  have hg_neg : ∀ t, g (-t) = -g t := fun t => by simp [g, psi_neg]; ring
  have hg_zero : g 0 = 0 := by simp [g, psi_zero]
  have hg_pos_nn : ∀ t, 0 < t → t ≤ M → 0 ≤ g t := by
    intro t ht htM
    have hlog : Real.log (1 / M ^ 2) ≤ Real.log (1 / t ^ 2) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity)
        (sq_le_sq' (by linarith) htM))
    have : g t = 2 * t * (Real.log (1 / t ^ 2) - Real.log (1 / M ^ 2) + 2) := by
      simp only [g, psi]; ring
    rw [this]; nlinarith
  have hg_pos_mono : MonotoneOn g (Set.Ioc 0 M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 M) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      refine (continuousOn_const.mul continuousOn_id).mul (ContinuousOn.add ?_ continuousOn_const)
      refine ContinuousOn.log (continuousOn_const.div (continuousOn_id.pow 2)
        fun t ht => pow_ne_zero 2 ht.1.ne') (fun t ht => div_ne_zero one_ne_zero (pow_ne_zero 2 ht.1.ne'))
    · intro t ht
      rw [interior_Ioc] at ht
      have hd : HasDerivAt g (2 * Real.log (1 / t ^ 2) - 2 * Real.log (1 / M ^ 2) * 1) t :=
        (hasDerivAt_psi_pos ht.1).fun_sub ((hasDerivAt_id' t).const_mul (2 * Real.log (1 / M ^ 2)))
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hd : HasDerivAt g (2 * Real.log (1 / t ^ 2) - 2 * Real.log (1 / M ^ 2) * 1) t :=
        (hasDerivAt_psi_pos ht.1).fun_sub ((hasDerivAt_id' t).const_mul (2 * Real.log (1 / M ^ 2)))
      rw [hd.deriv]
      simp only [mul_one]
      have ht0 : 0 < t := ht.1
      have hlog : Real.log (1 / M ^ 2) ≤ Real.log (1 / t ^ 2) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity)
          (sq_le_sq' (by linarith) ht.2.le))
      linarith
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
  · exact hg_pos_mono ⟨ha_pos, ha'.2⟩ ⟨lt_of_lt_of_le ha_pos hab, hb'.2⟩ hab
  · rcases hab.eq_or_lt with rfl | hb_pos
    · exact le_rfl
    · rw [hg_zero]; exact hg_pos_nn b hb_pos hb'.2
  · rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
    · have h1 : 0 ≤ g (-a) := hg_pos_nn (-a) (by linarith) (by linarith)
      have h2 : 0 ≤ g b := hg_pos_nn b hb_pos hb'.2
      rw [hg_neg] at h1; linarith
    · have h1 : 0 ≤ g (-a) := hg_pos_nn (-a) (by linarith) (by linarith)
      rw [hg_neg] at h1; rw [hg_zero]; linarith
    · have h := hg_pos_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -b ≤ -a)
      rw [hg_neg, hg_neg] at h; linarith

private lemma psi_mono {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a ≤ b) :
    psi a ≤ psi b := by
  have h := psi_sub_ge zero_lt_one ha hb hab
  simp only [one_pow, div_one, Real.log_one, mul_zero] at h
  linarith

private lemma hasDerivAt_Phi3_ne {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt Phi3 (psi t) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s ^ 2)) (2 * t / t ^ 2) t := by
    simpa [div_eq_mul_inv, mul_comm] using hsq.log (pow_ne_zero 2 ht)
  have hmul : HasDerivAt (fun s : ℝ => -(s ^ 2) * Real.log (s ^ 2))
      (-(2 * t) * Real.log (t ^ 2) + -(t ^ 2) * (2 * t / t ^ 2)) t :=
    (hsq.neg).mul hlog
  have htot := hmul.add (hsq.const_mul 3)
  have hval : -(2 * t) * Real.log (t ^ 2) + -(t ^ 2) * (2 * t / t ^ 2) + 3 * (2 * t) = psi t := by
    unfold psi; rw [one_div, Real.log_inv]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp; ring
  rw [hval] at htot
  exact htot

private lemma continuous_Phi3 : Continuous Phi3 := by
  unfold Phi3 phi
  exact (Real.continuous_negMulLog.comp (continuous_pow 2)).add
    (continuous_const.mul (continuous_pow 2))

private lemma Phi3_tangent {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 1) :
    Phi3 μ + psi μ * (t - μ) ≤ Phi3 t := by
  let q : ℝ → ℝ := fun s => Phi3 s - Phi3 μ - psi μ * (s - μ)
  suffices h : 0 ≤ q t by simp only [q] at h; linarith
  have hqμ : q μ = 0 := by simp [q]
  have hq_cont : Continuous q :=
    (continuous_Phi3.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hq_deriv : ∀ s, s ≠ 0 → HasDerivAt q (psi s - psi μ) s := fun s hs => by
    have hd : HasDerivAt q (psi s - psi μ * 1) s :=
      ((hasDerivAt_Phi3_ne hs).sub_const (Phi3 μ)).fun_sub
        (((hasDerivAt_id' s).sub_const μ).const_mul (psi μ))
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
  have ht' := abs_le.mp ht
  have hμ' := abs_le.mp hμ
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

private lemma Phi3_jensen {n : ℕ} {u : (Fin n → Bool) → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    phi (fh u ∅) - avg (fun x => phi (u x)) ≤ 3 * (avg (fun x => u x ^ 2) - fh u ∅ ^ 2) := by
  let μ := fh u ∅
  have hμ_eq : μ = avg u := by simp [μ, fh, chi]
  have hμ_abs : |μ| ≤ 1 := by
    rw [hμ_eq, abs_le]
    have h1 : avg (fun _ : Fin n → Bool => (-1 : ℝ)) ≤ avg u :=
      avg_mono fun x => (abs_le.mp (hu x)).1
    have h2 : avg u ≤ avg (fun _ : Fin n → Bool => (1 : ℝ)) :=
      avg_mono fun x => (abs_le.mp (hu x)).2
    rw [avg_const] at h1 h2; exact ⟨h1, h2⟩
  have havg : avg (fun x => Phi3 μ + psi μ * (u x - μ)) ≤ avg (fun x => Phi3 (u x)) :=
    avg_mono fun x => Phi3_tangent (hu x) hμ_abs
  have hlhs : avg (fun x => Phi3 μ + psi μ * (u x - μ)) = Phi3 μ := by
    rw [avg_add, avg_const, avg_const_mul, avg_sub, avg_const, ← hμ_eq]; ring
  have hrhs : avg (fun x => Phi3 (u x)) = avg (fun x => phi (u x)) + 3 * avg (fun x => u x ^ 2) := by
    unfold Phi3; rw [avg_add, avg_const_mul]
  rw [hlhs, hrhs] at havg
  unfold Phi3 at havg
  linarith

/-! ### Theorem 1: Universal Harmonic-Cancellation Immunity -/

private lemma dirPhi3_nonneg {n : ℕ} {u : (Fin n → Bool) → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    0 ≤ dirPhi3 u := by
  refine Finset.sum_nonneg fun j _ => avg_nonneg fun x => ?_
  unfold di
  have ha := hu (Function.update x j false)
  have hb := hu (Function.update x j true)
  set a := u (Function.update x j false)
  set b := u (Function.update x j true)
  rcases le_total a b with hab | hba
  · have hp := psi_mono ha hb hab; nlinarith
  · have hp := psi_mono hb ha hba; nlinarith

private lemma sum_dirPhi3_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∑ i : Fin n, dirPhi3 (di f i) =
    2 * avg (fun x => lap f x * kf f x) + 4 * avg (fun x => lap f x ^ 2) -
      2 * entJ f - 4 * dirE f := by
  have h1 : ∀ i : Fin n, dirPhi3 (di f i) = avg (fun x => lap (di f i) x * psi (di f i x)) :=
    fun i => sum_avg_di_mul_di (di f i) (fun y => psi (di f i y))
  simp_rw [h1, lap_di]
  have hsplit : ∀ i : Fin n,
      avg (fun x => (di (lap f) i x - di f i x) * psi (di f i x)) =
      2 * avg (fun x => lap f x * (sgn (x i) * di f i x * Real.log (1 / di f i x ^ 2))) +
      4 * avg (fun x => lap f x * (sgn (x i) * di f i x)) -
      2 * avg (fun x => phi (di f i x)) -
      4 * avg (fun x => di f i x ^ 2) := by
    intro i
    have ht1 : avg (fun x => di (lap f) i x * (di f i x * Real.log (1 / di f i x ^ 2))) =
        avg (fun x => lap f x * (sgn (x i) * di f i x * Real.log (1 / di f i x ^ 2))) := by
      have hind : ∀ x b,
          di f i (Function.update x i b) * Real.log (1 / di f i (Function.update x i b) ^ 2) =
          di f i x * Real.log (1 / di f i x ^ 2) := fun x b => by rw [di_update_self]
      rw [avg_di_mul_indep i (lap f) _ hind]
      exact congrArg avg (funext fun x => by ring)
    have ht2 : avg (fun x => di (lap f) i x * di f i x) =
        avg (fun x => lap f x * (sgn (x i) * di f i x)) :=
      avg_di_mul_indep i (lap f) (di f i) (di_update_self f i)
    have hpt : ∀ x : Fin n → Bool,
        (di (lap f) i x - di f i x) * psi (di f i x) =
        2 * (di (lap f) i x * (di f i x * Real.log (1 / di f i x ^ 2))) +
        4 * (di (lap f) i x * di f i x) -
        2 * phi (di f i x) -
        4 * (di f i x ^ 2) := fun x => by
      rw [phi_eq]; unfold psi; ring
    calc avg (fun x => (di (lap f) i x - di f i x) * psi (di f i x))
        = avg (fun x =>
            2 * (di (lap f) i x * (di f i x * Real.log (1 / di f i x ^ 2))) +
            4 * (di (lap f) i x * di f i x) -
            2 * phi (di f i x) - 4 * (di f i x ^ 2)) := congrArg avg (funext hpt)
      _ = 2 * avg (fun x => di (lap f) i x * (di f i x * Real.log (1 / di f i x ^ 2))) +
          4 * avg (fun x => di (lap f) i x * di f i x) -
          2 * avg (fun x => phi (di f i x)) - 4 * avg (fun x => di f i x ^ 2) := by
          rw [avg_sub, avg_sub, avg_add, avg_const_mul, avg_const_mul, avg_const_mul, avg_const_mul]
      _ = _ := by rw [ht1, ht2]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hk : ∑ i : Fin n,
      avg (fun x => lap f x * (sgn (x i) * di f i x * Real.log (1 / di f i x ^ 2))) =
      avg (fun x => lap f x * kf f x) := by
    rw [← avg_sum]; exact congrArg avg (funext fun x => (Finset.mul_sum _ _ _).symm)
  have hl : ∑ i : Fin n, avg (fun x => lap f x * (sgn (x i) * di f i x)) =
      avg (fun x => lap f x ^ 2) := by
    rw [← avg_sum]
    exact congrArg avg (funext fun x => by rw [← Finset.mul_sum]; unfold lap; ring)
  rw [hk, hl]; rfl

private theorem thm1_harmonic (n : ℕ) (f : (Fin n → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    -avg (fun x => lap f x * kf f x) ≤
      2 * (avg (fun x => lap f x ^ 2) - dirE f) - entJ f := by
  have hnn : 0 ≤ ∑ i : Fin n, dirPhi3 (di f i) :=
    Finset.sum_nonneg fun i _ => dirPhi3_nonneg (di_bound hf i)
  rw [sum_dirPhi3_eq] at hnn
  linarith

/-! ### Theorem 2: Degree-`≤ 2` Entropic Dirichlet Inequality & Linear Heat-Flow Tangent -/

private lemma affine_fourth_moment : ∀ (n : ℕ) (c : ℝ) (w : Fin n → ℝ),
    avg (fun x : Fin n → Bool => (c + ∑ j, w j * sgn (x j)) ^ 4) ≤
      3 * (c ^ 2 + ∑ j, w j ^ 2) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro c w; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, avg_const]
    have : 0 ≤ c ^ 4 := by positivity
    linarith [show (c ^ 2) ^ 2 = c ^ 4 by ring]
  | succ n ih =>
    intro c w
    let w' : Fin n → ℝ := fun j => w j.succ
    have hsum_cons : ∀ G : (Fin (n + 1) → Bool) → ℝ,
        avg G = (avg (fun y : Fin n → Bool => G (Fin.cons false y)) +
          avg (fun y : Fin n → Bool => G (Fin.cons true y))) / 2 := by
      intro G; unfold avg
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) G,
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, pow_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk]
      rw [Finset.sum_add_distrib]
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp; ring
    have hsplit : ∀ b (y : Fin n → Bool),
        c + ∑ j : Fin (n + 1), w j * sgn (Fin.cons b y j) =
        (c + ∑ j : Fin n, w' j * sgn (y j)) + w 0 * sgn b := by
      intro b y; rw [Fin.sum_univ_succ]; simp [w']; ring
    rw [hsum_cons]
    simp_rw [hsplit]
    have havg_pair : ∀ y : Fin n → Bool,
        (((c + ∑ j, w' j * sgn (y j)) + w 0 * sgn false) ^ 4 +
         ((c + ∑ j, w' j * sgn (y j)) + w 0 * sgn true) ^ 4) / 2 =
        (c + ∑ j, w' j * sgn (y j)) ^ 4 +
          6 * w 0 ^ 2 * (c + ∑ j, w' j * sgn (y j)) ^ 2 + w 0 ^ 4 := fun y => by
      simp [sgn]; ring
    have hcomb : (avg (fun y => ((c + ∑ j, w' j * sgn (y j)) + w 0 * sgn false) ^ 4) +
        avg (fun y => ((c + ∑ j, w' j * sgn (y j)) + w 0 * sgn true) ^ 4)) / 2 =
        avg (fun y => (c + ∑ j, w' j * sgn (y j)) ^ 4) +
          6 * w 0 ^ 2 * avg (fun y => (c + ∑ j, w' j * sgn (y j)) ^ 2) + w 0 ^ 4 := by
      rw [← avg_add, show ∀ r : ℝ, r / 2 = (1 / 2) * r from fun _ => by ring, ← avg_const_mul]
      calc avg (fun y => 1 / 2 * (((c + ∑ j, w' j * sgn (y j)) + w 0 * sgn false) ^ 4 +
            ((c + ∑ j, w' j * sgn (y j)) + w 0 * sgn true) ^ 4))
          = avg (fun y => (c + ∑ j, w' j * sgn (y j)) ^ 4 +
              6 * w 0 ^ 2 * (c + ∑ j, w' j * sgn (y j)) ^ 2 + w 0 ^ 4) :=
            congrArg avg (funext fun y => by linarith [havg_pair y])
        _ = _ := by rw [avg_add, avg_add, avg_const_mul, avg_const]
    have h2nd : avg (fun y : Fin n → Bool => (c + ∑ j, w' j * sgn (y j)) ^ 2) =
        c ^ 2 + ∑ j, w' j ^ 2 := by
      let g : (Fin n → Bool) → ℝ := fun y => c + ∑ j, w' j * sgn (y j)
      have hfh : ∀ S : Finset (Fin n), fh g S =
          if S = ∅ then c else ∑ j : Fin n, if S = {j} then w' j else 0 := by
        intro S
        have hsum_chi : ∀ T : Finset (Fin n),
            avg (fun y => chi T y) = if T = ∅ then 1 else 0 := by
          intro T
          by_cases hT : T = ∅
          · subst hT; simp [chi, avg_const]
          · rw [if_neg hT]
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
            have hneg : ∀ y, chi T (Function.update y i (!(y i))) = -chi T y := by
              intro y; unfold chi
              rw [← Finset.mul_prod_erase T _ hi, ← Finset.mul_prod_erase T _ hi,
                Function.update_self]
              have hr : ∏ k ∈ T.erase i, sgn (Function.update y i (!(y i)) k) =
                  ∏ k ∈ T.erase i, sgn (y k) :=
                Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
              rw [hr]; cases y i <;> simp [sgn]
            have hf := avg_flip i (fun y => chi T y)
            rw [show (fun y => chi T (Function.update y i (!(y i)))) = (fun y => -chi T y) from
              funext hneg, show avg (fun y => -chi T y) = -avg (fun y => chi T y) from by
                simpa using avg_const_mul (-1) (fun y => chi T y)] at hf
            linarith
        have heq : fh g S = c * avg (fun y => chi S y) +
            ∑ j : Fin n, w' j * avg (fun y => sgn (y j) * chi S y) := by
          unfold fh g
          calc avg (fun y => (c + ∑ j, w' j * sgn (y j)) * chi S y)
              = avg (fun y => c * chi S y + ∑ j, w' j * (sgn (y j) * chi S y)) :=
                congrArg avg (funext fun y => by
                  rw [add_mul, Finset.sum_mul]
                  congr 1; exact Finset.sum_congr rfl fun j _ => by ring)
            _ = _ := by
                rw [avg_add, avg_const_mul, avg_sum]
                congr 1; exact Finset.sum_congr rfl fun j _ => avg_const_mul _ _
        rw [heq, hsum_chi]
        have hjs : ∀ j : Fin n, avg (fun y => sgn (y j) * chi S y) =
            if S = {j} then 1 else 0 := by
          intro j
          by_cases hj : j ∈ S
          · have hch : ∀ y, sgn (y j) * chi S y = chi (S.erase j) y := fun y => by
              unfold chi; rw [← Finset.mul_prod_erase S _ hj, ← mul_assoc, sgn_mul_self, one_mul]
            rw [congrArg avg (funext hch), hsum_chi]
            by_cases hsj : S = {j}
            · subst hsj; simp
            · have hne : S.erase j ≠ ∅ := by
                intro he; apply hsj; rw [← Finset.insert_erase hj, he]; simp
              simp [hsj, hne]
          · have hch : ∀ y, sgn (y j) * chi S y = chi (insert j S) y := fun y => by
              unfold chi; rw [Finset.prod_insert hj]
            rw [congrArg avg (funext hch), hsum_chi]
            have hne1 : insert j S ≠ ∅ := Finset.insert_ne_empty j S
            have hne2 : S ≠ {j} := fun h => hj (h ▸ Finset.mem_singleton_self j)
            simp [hne1, hne2]
        simp_rw [hjs]
        by_cases hS : S = ∅
        · subst hS
          have hne : ∀ j : Fin n, (∅ : Finset (Fin n)) ≠ {j} := fun j => (Finset.singleton_ne_empty j).symm
          simp [hne]
        · simp [hS]
      rw [show (fun y => (c + ∑ j, w' j * sgn (y j)) ^ 2) = fun y => g y ^ 2 from rfl,
        ← parseval]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      have h0 : fh g ∅ ^ 2 = c ^ 2 := by rw [hfh ∅]; simp
      rw [h0]; congr 1
      have hne : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fh g S ^ 2 = ∑ j : Fin n, if S = {j} then w' j ^ 2 else 0 := by
        intro S hS
        rw [hfh S, if_neg (Finset.ne_of_mem_erase hS)]
        by_cases hex : ∃ j : Fin n, S = {j}
        · obtain ⟨j, rfl⟩ := hex
          have huniq : ∀ k : Fin n, ({j} : Finset (Fin n)) = {k} ↔ j = k :=
            fun k => Finset.singleton_inj
          simp [huniq]
        · push Not at hex; simp [hex]
      rw [Finset.sum_congr rfl hne, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmem : ({j} : Finset (Fin n)) ∈ Finset.univ.erase ∅ := by simp
      simp [hmem]
    rw [hcomb, h2nd, Fin.sum_univ_succ]
    have hih := ih c w'
    have h0nn : 0 ≤ w 0 ^ 4 := by positivity
    nlinarith [show ∑ j : Fin n, w j.succ ^ 2 = ∑ j, w' j ^ 2 from rfl]

private lemma affine_repr {n : ℕ} {u : (Fin n → Bool) → ℝ}
    (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fh u S = 0) (x : Fin n → Bool) :
    u x = fh u ∅ + ∑ j : Fin n, fh u {j} * sgn (x j) := by
  rw [fourier_inversion u x, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  simp only [chi, Finset.prod_empty, mul_one]; congr 1
  have hcard1 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fh u S * ∏ i ∈ S, sgn (x i) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
        fh u S * ∏ i ∈ S, sgn (x i) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1))
      (s₂ := Finset.univ.erase ∅) (by
        intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0; subst h0; simp at hS)]
    intro S hS hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [hdeg S (by omega), zero_mul]
  rw [hcard1]
  refine Finset.sum_bij (fun S hS =>
      (Finset.card_eq_one.mp (by simpa using hS)).choose) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro S₁ hS₁ S₂ hS₂ heq
    have hc1 := (Finset.card_eq_one.mp (by simpa using hS₁)).choose_spec
    have hc2 := (Finset.card_eq_one.mp (by simpa using hS₂)).choose_spec
    rw [hc1, hc2, heq]
  · intro j _
    refine ⟨{j}, by simp, ?_⟩
    have hc := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
    exact (Finset.singleton_inj.mp hc).symm
  · intro S hS
    have hc := (Finset.card_eq_one.mp (by simpa using hS)).choose_spec
    conv_lhs => rw [hc]
    simp

private lemma affine_parseval {n : ℕ} {u : (Fin n → Bool) → ℝ}
    (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fh u S = 0) :
    avg (fun x => u x ^ 2) = fh u ∅ ^ 2 + ∑ j : Fin n, fh u {j} ^ 2 := by
  rw [← parseval, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; congr 1
  have hcard1 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fh u S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), fh u S ^ 2 := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1))
      (s₂ := Finset.univ.erase ∅) (by
        intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0; subst h0; simp at hS)]
    intro S hS hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [hdeg S (by omega)]; norm_num
  rw [hcard1]
  refine Finset.sum_bij (fun S hS =>
      (Finset.card_eq_one.mp (by simpa using hS)).choose) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro S₁ hS₁ S₂ hS₂ heq
    have hc1 := (Finset.card_eq_one.mp (by simpa using hS₁)).choose_spec
    have hc2 := (Finset.card_eq_one.mp (by simpa using hS₂)).choose_spec
    rw [hc1, hc2, heq]
  · intro j _
    refine ⟨{j}, by simp, ?_⟩
    have hc := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
    exact (Finset.singleton_inj.mp hc).symm
  · intro S hS
    have hc := (Finset.card_eq_one.mp (by simpa using hS)).choose_spec
    conv_lhs => rw [hc]

private lemma affine_l1_le_one {n : ℕ} {u : (Fin n → Bool) → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fh u S = 0) :
    ∑ j : Fin n, |fh u {j}| ≤ 1 := by
  by_cases h0 : 0 ≤ fh u ∅
  · let x : Fin n → Bool := fun j => decide (fh u {j} < 0)
    have hterm : ∀ j, fh u {j} * sgn (x j) = |fh u {j}| := fun j => by
      by_cases hj : fh u {j} < 0
      · simp [x, hj, sgn, abs_of_neg hj]
      · push Not at hj; simp [x, show ¬ fh u {j} < 0 by linarith, sgn, abs_of_nonneg hj]
    have hval := affine_repr hdeg x
    simp_rw [hterm] at hval
    linarith [(abs_le.mp (hu x)).2]
  · push Not at h0
    let x : Fin n → Bool := fun j => decide (0 ≤ fh u {j})
    have hterm : ∀ j, fh u {j} * sgn (x j) = -|fh u {j}| := fun j => by
      by_cases hj : 0 ≤ fh u {j}
      · simp [x, hj, sgn, abs_of_nonneg hj]
      · push Not at hj; simp [x, show ¬ 0 ≤ fh u {j} by linarith, sgn, abs_of_neg hj]
    have hval := affine_repr hdeg x
    simp_rw [hterm, Finset.sum_neg_distrib] at hval
    linarith [(abs_le.mp (hu x)).1]

private lemma affine_ent_lower {n : ℕ} {u : (Fin n → Bool) → ℝ}
    (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fh u S = 0) :
    avg (fun x => u x ^ 2) * Real.log (1 / avg (fun x => u x ^ 2)) -
      Real.log 3 * avg (fun x => u x ^ 2) ≤ avg (fun x => phi (u x)) := by
  set V := avg (fun x => u x ^ 2)
  have hVnn : 0 ≤ V := avg_nonneg fun x => sq_nonneg _
  rcases hVnn.eq_or_lt with hV0 | hVpos
  · rw [← hV0]; simp only [zero_mul, mul_zero, sub_self]
    have hu0 : ∀ x, u x = 0 := by
      intro x
      have hs : ∑ y : Fin n → Bool, u y ^ 2 = 0 := by
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        unfold V avg at hV0; nlinarith [one_div_pos.mpr h2]
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (u y))).mp hs x
        (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hsq
    simp [hu0, phi_zero, avg_const]
  · have h4 : avg (fun x => u x ^ 4) ≤ 3 * V ^ 2 := by
      have heq : (fun x => u x ^ 4) = fun x => (fh u ∅ + ∑ j, fh u {j} * sgn (x j)) ^ 4 :=
        funext fun x => congrArg (· ^ 4) (affine_repr hdeg x)
      rw [heq, show V = fh u ∅ ^ 2 + ∑ j, fh u {j} ^ 2 from affine_parseval hdeg]
      exact affine_fourth_moment n (fh u ∅) (fun j => fh u {j})
    have hpt : ∀ x : Fin n → Bool,
        -phi (u x) - u x ^ 2 * Real.log (3 * V) ≤ u x ^ 4 / (3 * V) - u x ^ 2 := by
      intro x
      by_cases hux : u x = 0
      · rw [hux]; simp [phi_zero]
      · have hpos : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos (by positivity : 0 < 3 * V))
        rw [Real.log_div hpos.ne' (by positivity)] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog hpos.le
        have hmul : u x ^ 2 * (u x ^ 2 / (3 * V) - 1) = u x ^ 4 / (3 * V) - u x ^ 2 := by
          field_simp
        rw [hmul] at hm
        unfold phi Real.negMulLog; linarith
    have havg := avg_mono hpt
    have hlhs : avg (fun x => -phi (u x) - u x ^ 2 * Real.log (3 * V)) =
        -avg (fun x => phi (u x)) - V * Real.log (3 * V) := by
      rw [avg_sub]
      have ha1 : avg (fun x => -phi (u x)) = -avg (fun x => phi (u x)) := by
        simpa using avg_const_mul (-1) (fun x => phi (u x))
      have ha2 : avg (fun x => u x ^ 2 * Real.log (3 * V)) = V * Real.log (3 * V) := by
        calc avg (fun x => u x ^ 2 * Real.log (3 * V))
            = avg (fun x => Real.log (3 * V) * u x ^ 2) := congrArg avg (funext fun _ => mul_comm _ _)
          _ = Real.log (3 * V) * V := avg_const_mul _ _
          _ = V * Real.log (3 * V) := mul_comm _ _
      rw [ha1, ha2]
    have hrhs : avg (fun x => u x ^ 4 / (3 * V) - u x ^ 2) ≤ 0 := by
      rw [avg_sub, show (fun x => u x ^ 4 / (3 * V)) = fun x => (1 / (3 * V)) * u x ^ 4 from
        funext fun _ => by ring, avg_const_mul]
      have hdiv : 1 / (3 * V) * avg (fun x => u x ^ 4) ≤ 1 / (3 * V) * (3 * V ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have hsimp : 1 / (3 * V) * (3 * V ^ 2) = V := by field_simp
      linarith
    rw [hlhs] at havg
    have hlog3V : Real.log (3 * V) = Real.log 3 - Real.log (1 / V) := by
      rw [Real.log_mul (by norm_num) hVpos.ne', one_div, Real.log_inv]; ring
    rw [hlog3V] at havg
    linarith

private lemma lin_spec_upper {n : ℕ} (a : Fin n → ℝ) (hl1 : ∑ j, |a j| ≤ 1) :
    ∑ j, phi (a j) ≤ 2 * (∑ j, a j ^ 2) * Real.log (1 / ∑ j, a j ^ 2) := by
  set V1 := ∑ j, a j ^ 2
  have hV1nn : 0 ≤ V1 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hV1nn.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [mul_zero, zero_mul]
    have ha0 : ∀ j, a j = 0 := fun j =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).mp
        h0.symm j (Finset.mem_univ j))
    simp [ha0, phi_zero]
  · have hpt : ∀ j : Fin n,
        phi (a j) - 2 * a j ^ 2 * Real.log (1 / V1) ≤ 2 * (V1 * |a j| - a j ^ 2) := by
      intro j
      by_cases haj : a j = 0
      · rw [haj]; simp [phi_zero]
      · have habs : 0 < |a j| := abs_pos.mpr haj
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos habs)
        rw [Real.log_div hpos.ne' habs.ne'] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog (sq_nonneg (a j))
        have hmul : a j ^ 2 * (V1 / |a j| - 1) = V1 * |a j| - a j ^ 2 := by
          rw [show a j ^ 2 = |a j| ^ 2 from (sq_abs (a j)).symm]
          field_simp
        rw [hmul] at hm
        have hphi : phi (a j) = -2 * a j ^ 2 * Real.log |a j| := by
          unfold phi Real.negMulLog
          rw [show a j ^ 2 = |a j| ^ 2 from (sq_abs (a j)).symm, Real.log_pow]; push_cast; ring
        rw [hphi, one_div, Real.log_inv]; linarith
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    have h2 : ∑ j, 2 * a j ^ 2 * Real.log (1 / V1) = 2 * V1 * Real.log (1 / V1) := by
      calc ∑ j, 2 * a j ^ 2 * Real.log (1 / V1)
          = (2 * Real.log (1 / V1)) * ∑ j, a j ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 2 * V1 * Real.log (1 / V1) := by ring
    rw [h2] at hs
    have hm := mul_le_mul_of_nonneg_left hl1 hpos.le
    linarith [hs, hm]

private lemma gibbs_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (1 / x) ≤ x * Real.log (1 / y) + (y - x) := by
  rcases hx.eq_or_lt with rfl | hxp
  · simp [hy.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hy hxp)
    have h2 : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [h2, mul_add]
    have h3 := mul_le_mul_of_nonneg_left h1 hxp.le
    have h4 : x * (y / x - 1) = y - x := by field_simp
    linarith

private lemma two_term_ent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log (1 / a) + b * Real.log (1 / b) ≤
      (a + b) * Real.log (1 / (a + b)) + Real.log 2 * (a + b) := by
  have hs : 0 ≤ a + b := add_nonneg ha hb
  rcases hs.eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have h1 := gibbs_nat ha (by positivity : 0 < (a + b) / 2)
    have h2 := gibbs_nat hb (by positivity : 0 < (a + b) / 2)
    have hlog : Real.log (1 / ((a + b) / 2)) = Real.log (1 / (a + b)) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) two_pos.ne']; congr 1; field_simp
    rw [hlog] at h1 h2; linarith

private lemma negMulLog_le_exp_neg_one {p : ℝ} (hp : 0 ≤ p) :
    p * Real.log (1 / p) ≤ Real.exp (-1) := by
  have h := gibbs_nat hp (Real.exp_pos (-1))
  simp only [one_div, Real.log_inv, Real.log_exp] at h ⊢
  linarith

private lemma affine_dirPhi3_lower {n : ℕ} {u : (Fin n → Bool) → ℝ}
    (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fh u S = 0) :
    2 * (∑ j : Fin n, fh u {j} ^ 2) *
      (Real.log (1 / avg (fun x => u x ^ 2)) - Real.log 2) ≤ dirPhi3 u := by
  set V := avg (fun x => u x ^ 2)
  refine le_trans ?_ (le_rfl : dirPhi3 u ≤ dirPhi3 u)
  have hterm : ∀ j : Fin n,
      2 * fh u {j} ^ 2 * (Real.log (1 / V) - Real.log 2) ≤
      avg (fun x => di u j x * di (fun y => psi (u y)) j x) := by
    intro j
    by_cases haj : fh u {j} = 0
    · rw [haj]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul]
      have hdi0 : ∀ x, di u j x = 0 := fun x => by
        unfold di; rw [affine_repr hdeg, affine_repr hdeg]
        have hs : ∑ k : Fin n, fh u {k} * sgn (Function.update x j false k) =
            ∑ k : Fin n, fh u {k} * sgn (Function.update x j true k) :=
          Finset.sum_congr rfl fun k _ => by
            by_cases hk : k = j
            · subst hk; simp [haj]
            · simp [hk]
        rw [hs]; ring
      simp [hdi0, avg_const]
    · have hdi_eq : ∀ x, di u j x = fh u {j} := fun x => by
        unfold di; rw [affine_repr hdeg, affine_repr hdeg]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hr : ∑ k ∈ Finset.univ.erase j, fh u {k} * sgn (Function.update x j false k) =
            ∑ k ∈ Finset.univ.erase j, fh u {k} * sgn (Function.update x j true k) :=
          Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        rw [hr, Function.update_self, Function.update_self]; simp [sgn]; ring
      have hVpos : 0 < V := by
        rw [show V = fh u ∅ ^ 2 + ∑ k, fh u {k} ^ 2 from affine_parseval hdeg]
        have : 0 < fh u {j} ^ 2 := sq_pos_of_ne_zero haj
        have : fh u {j} ^ 2 ≤ ∑ k, fh u {k} ^ 2 :=
          Finset.single_le_sum (f := fun k => fh u {k} ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        linarith [sq_nonneg (fh u ∅)]
      have hpair_pos : ∀ x, 0 < u (Function.update x j false) ^ 2 +
          u (Function.update x j true) ^ 2 := by
        intro x
        have hdiff : u (Function.update x j false) - u (Function.update x j true) =
            2 * fh u {j} := by have := hdi_eq x; unfold di at this; linarith
        have hsq : (u (Function.update x j false) - u (Function.update x j true)) ^ 2 =
            4 * fh u {j} ^ 2 := by rw [hdiff]; ring
        have hsum_sq := sq_nonneg (u (Function.update x j false) + u (Function.update x j true))
        have hposj := sq_pos_of_ne_zero haj
        linarith [show 2 * (u (Function.update x j false) ^ 2 + u (Function.update x j true) ^ 2) =
          (u (Function.update x j false) - u (Function.update x j true)) ^ 2 +
          (u (Function.update x j false) + u (Function.update x j true)) ^ 2 by ring]
      have hpt : ∀ x,
          2 * fh u {j} ^ 2 * Real.log (1 / (u (Function.update x j false) ^ 2 +
            u (Function.update x j true) ^ 2)) ≤
          di u j x * di (fun y => psi (u y)) j x := by
        intro x
        set a := u (Function.update x j false)
        set b := u (Function.update x j true)
        set M := Real.sqrt (a ^ 2 + b ^ 2)
        have hM2 : M ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (hpair_pos x).le
        have hMpos : 0 < M := Real.sqrt_pos.mpr (hpair_pos x)
        have haM : |a| ≤ M := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
        have hbM : |b| ≤ M := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
        have hprod : 2 * (a - b) ^ 2 * Real.log (1 / M ^ 2) ≤ (a - b) * (psi a - psi b) := by
          rcases le_total a b with hab | hba
          · have h := psi_sub_ge hMpos haM hbM hab
            nlinarith
          · have h := psi_sub_ge hMpos hbM haM hba
            nlinarith
        rw [hM2] at hprod
        have hdiff : a - b = 2 * fh u {j} := by have := hdi_eq x; unfold di at this; linarith
        rw [hdi_eq x]; unfold di; dsimp only
        change 2 * fh u {j} ^ 2 * Real.log (1 / (a ^ 2 + b ^ 2)) ≤
          fh u {j} * ((psi a - psi b) / 2)
        rw [hdiff] at hprod; linarith
      have havg_sum : avg (fun x => u (Function.update x j false) ^ 2 +
          u (Function.update x j true) ^ 2) = 2 * V := by
        have hp : ∀ x, u (Function.update x j false) ^ 2 + u (Function.update x j true) ^ 2 =
            u x ^ 2 + u (Function.update x j (!(x j))) ^ 2 := by
          intro x
          cases hxj : x j
          · have hxf : Function.update x j false = x := by
              ext k; by_cases hk : k = j <;> simp [hk, hxj]
            simp [hxf]
          · have hxt : Function.update x j true = x := by
              ext k; by_cases hk : k = j <;> simp [hk, hxj]
            simp [hxt, add_comm]
        rw [congrArg avg (funext hp), avg_add, avg_flip j (fun x => u x ^ 2)]; ring
      have hlog_avg : Real.log (1 / V) - Real.log 2 ≤
          avg (fun x => Real.log (1 / (u (Function.update x j false) ^ 2 +
            u (Function.update x j true) ^ 2))) := by
        have hje : ∀ x,
            Real.log (u (Function.update x j false) ^ 2 + u (Function.update x j true) ^ 2) -
              Real.log (2 * V) ≤
            (u (Function.update x j false) ^ 2 + u (Function.update x j true) ^ 2) / (2 * V) - 1 := by
          intro x
          have h := Real.log_le_sub_one_of_pos (div_pos (hpair_pos x) (by positivity : 0 < 2 * V))
          rwa [Real.log_div (hpair_pos x).ne' (by positivity)] at h
        have ha := avg_mono hje
        rw [avg_sub, avg_const, avg_sub, avg_const,
          show (fun x => (u (Function.update x j false) ^ 2 +
            u (Function.update x j true) ^ 2) / (2 * V)) =
            fun x => (1 / (2 * V)) * (u (Function.update x j false) ^ 2 +
              u (Function.update x j true) ^ 2) from funext fun _ => by ring,
          avg_const_mul, havg_sum] at ha
        have h1 : 1 / (2 * V) * (2 * V) = 1 := by field_simp
        rw [h1, sub_self] at ha
        have hneg : avg (fun x => Real.log (1 / (u (Function.update x j false) ^ 2 +
            u (Function.update x j true) ^ 2))) =
            -avg (fun x => Real.log (u (Function.update x j false) ^ 2 +
              u (Function.update x j true) ^ 2)) := by
          calc avg (fun x => Real.log (1 / (u (Function.update x j false) ^ 2 +
                u (Function.update x j true) ^ 2)))
              = avg (fun x => -Real.log (u (Function.update x j false) ^ 2 +
                  u (Function.update x j true) ^ 2)) :=
                congrArg avg (funext fun x => by rw [one_div, Real.log_inv])
            _ = _ := by simpa using avg_const_mul (-1) _
        rw [hneg]
        rw [Real.log_mul two_pos.ne' hVpos.ne'] at ha
        rw [one_div, Real.log_inv]
        linarith
      calc 2 * fh u {j} ^ 2 * (Real.log (1 / V) - Real.log 2)
          ≤ 2 * fh u {j} ^ 2 * avg (fun x => Real.log (1 / (u (Function.update x j false) ^ 2 +
              u (Function.update x j true) ^ 2))) :=
            mul_le_mul_of_nonneg_left hlog_avg (by positivity)
        _ = avg (fun x => 2 * fh u {j} ^ 2 * Real.log (1 / (u (Function.update x j false) ^ 2 +
              u (Function.update x j true) ^ 2))) := (avg_const_mul _ _).symm
        _ ≤ avg (fun x => di u j x * di (fun y => psi (u y)) j x) := avg_mono hpt
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  calc 2 * (∑ j, fh u {j} ^ 2) * (Real.log (1 / V) - Real.log 2)
      = ∑ j, 2 * fh u {j} ^ 2 * (Real.log (1 / V) - Real.log 2) := by
        rw [mul_assoc, mul_comm (∑ j, fh u {j} ^ 2), ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ dirPhi3 u := hs

private lemma const_log12_inv_e : Real.log 3 + 2 * Real.log 2 + Real.exp (-1) ≤ 3 := by
  have he : (271 : ℝ) / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hlog12 : Real.log 12 ≤ 5 / 2 := by
    have h144 : (144 : ℝ) ≤ Real.exp 5 := by
      have hp : ((271 : ℝ) / 100) ^ 5 ≤ Real.exp 1 ^ 5 :=
        pow_le_pow_left₀ (by norm_num) he.le 5
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp ⊢; linarith
    have h2l := Real.log_le_log (by norm_num) h144
    rw [Real.log_exp, show (144 : ℝ) = 12 ^ 2 by norm_num, Real.log_pow] at h2l
    push_cast at h2l; linarith
  have heq : Real.log 3 + 2 * Real.log 2 = Real.log 12 := by
    rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  linarith

private lemma affine_Q3_nonneg {n : ℕ} {u : (Fin n → Bool) → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fh u S = 0) :
    2 * (∑ S : Finset (Fin n), phi (fh u S)) ≤
      2 * avg (fun x => phi (u x)) + 6 * avg (fun x => u x ^ 2) + dirPhi3 u := by
  set V := avg (fun x => u x ^ 2)
  set V0 := fh u ∅ ^ 2
  set V1 := ∑ j : Fin n, fh u {j} ^ 2
  have hVeq : V = V0 + V1 := affine_parseval hdeg
  have hV0nn : 0 ≤ V0 := sq_nonneg _
  have hV1nn : 0 ≤ V1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hspec_eq : ∑ S : Finset (Fin n), phi (fh u S) = phi (fh u ∅) + ∑ j, phi (fh u {j}) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; congr 1
    have hcard1 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), phi (fh u S) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), phi (fh u S) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1))
        (s₂ := Finset.univ.erase ∅) (by
          intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h0; subst h0; simp at hS)]
      intro S hS hnot
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      rw [hdeg S (by omega), phi_zero]
    rw [hcard1]
    refine Finset.sum_bij (fun S hS =>
        (Finset.card_eq_one.mp (by simpa using hS)).choose) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq
      have hc1 := (Finset.card_eq_one.mp (by simpa using hS₁)).choose_spec
      have hc2 := (Finset.card_eq_one.mp (by simpa using hS₂)).choose_spec
      rw [hc1, hc2, heq]
    · intro j _
      refine ⟨{j}, by simp, ?_⟩
      have hc := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
      exact (Finset.singleton_inj.mp hc).symm
    · intro S hS
      have hc := (Finset.card_eq_one.mp (by simpa using hS)).choose_spec
      conv_lhs => rw [hc]
  rw [hspec_eq]
  rcases (add_nonneg hV0nn hV1nn).eq_or_lt with h0 | hVpos
  · have hV0z : V0 = 0 := by linarith
    have hV1z : V1 = 0 := by linarith
    have ha0 : fh u ∅ = 0 := sq_eq_zero_iff.mp hV0z
    have haj : ∀ j, fh u {j} = 0 := fun j =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hV1z j
        (Finset.mem_univ j))
    have hu0 : ∀ x, u x = 0 := fun x => by rw [affine_repr hdeg, ha0]; simp [haj]
    have hVz : V = 0 := by linarith
    simp [hVz, hu0, ha0, haj, phi_zero, dirPhi3, di, avg_const]
  · rw [← hVeq] at hVpos
    have hlow := affine_ent_lower hdeg
    have hlin := lin_spec_upper (fun j => fh u {j}) (affine_l1_le_one hu hdeg)
    have hdir := affine_dirPhi3_lower hdeg
    have htwo := two_term_ent hV0nn hV1nn
    rw [← hVeq] at htwo
    have hV1_ent : V1 * Real.log (1 / V1) ≤ V1 * Real.log (1 / V) + Real.exp (-1) * V := by
      rcases hV1nn.eq_or_lt with h10 | h1p
      · rw [← h10]; simp; positivity
      · have hp := negMulLog_le_exp_neg_one (div_nonneg h1p.le hVpos.le)
        have hlog : Real.log (1 / (V1 / V)) = Real.log (1 / V1) - Real.log (1 / V) := by
          rw [one_div_div, Real.log_div hVpos.ne' h1p.ne', one_div, one_div, Real.log_inv,
            Real.log_inv]; ring
        rw [hlog] at hp
        have hm := mul_le_mul_of_nonneg_right hp hVpos.le
        have hsimp : V1 / V * (Real.log (1 / V1) - Real.log (1 / V)) * V =
            V1 * Real.log (1 / V1) - V1 * Real.log (1 / V) := by field_simp
        linarith
    have hphi0 : phi (fh u ∅) = V0 * Real.log (1 / V0) := phi_eq (fh u ∅)
    have hlog2nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hV1leV : V1 ≤ V := by linarith
    have hc := const_log12_inv_e
    have hmul1 : 2 * V1 * Real.log 2 ≤ 2 * V * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hlog2nn
    have hmul2 : (Real.log 3 + 2 * Real.log 2 + Real.exp (-1)) * V ≤ 3 * V :=
      mul_le_mul_of_nonneg_right hc hVpos.le
    linarith [hphi0, hlin, htwo, hV1_ent, hlow, hdir, hmul1, hmul2]

private theorem thm2_deg2 (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hdeg : ∀ S : Finset (Fin n), 2 < S.card → fh f S = 0) :
    entS f ≤ entJ f + 3 * dirE f ∧
    (∑ S : Finset (Fin n), if S = ∅ then 0 else (S.card : ℝ) * phi (fh f S)) -
      avg (fun x => lap f x * kf f x) ≤ 2 * avg (fun x => lap f x ^ 2) + dirE f := by
  have hdeg_di : ∀ i (S : Finset (Fin n)), 1 < S.card → fh (di f i) S = 0 := by
    intro i S hS; rw [fh_di]
    split_ifs with hi
    · rfl
    · exact hdeg (insert i S) (by rw [Finset.card_insert_of_notMem hi]; omega)
  constructor
  · have hcoord : ∀ i : Fin n,
        phi (fh (di f i) ∅) + (1 / 2 : ℝ) * ∑ j, phi (fh (di f i) {j}) ≤
        avg (fun x => phi (di f i x)) + 3 * avg (fun x => di f i x ^ 2) := by
      intro i
      let u := di f i
      have hu := di_bound hf i
      have hdu := hdeg_di i
      have hlow := affine_ent_lower hdu
      have hlin := lin_spec_upper (fun j => fh u {j}) (affine_l1_le_one hu hdu)
      have htwo := two_term_ent (sq_nonneg (fh u ∅))
        (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (fh u {j}))
      rw [← affine_parseval hdu] at htwo
      have hphi0 : phi (fh u ∅) = fh u ∅ ^ 2 * Real.log (1 / fh u ∅ ^ 2) := phi_eq _
      have hlog6 : Real.log 2 + Real.log 3 ≤ 3 := by
        have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      have hVnn : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
      have hmul : (Real.log 2 + Real.log 3) * avg (fun x => u x ^ 2) ≤
          3 * avg (fun x => u x ^ 2) := mul_le_mul_of_nonneg_right hlog6 hVnn
      linarith [hphi0, hlin, htwo, hlow, hmul]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    have hlhs : ∑ i : Fin n, (phi (fh (di f i) ∅) + (1 / 2 : ℝ) * ∑ j, phi (fh (di f i) {j})) =
        entS f := by
      have heq_i : ∀ i : Fin n,
          phi (fh (di f i) ∅) + (1 / 2 : ℝ) * ∑ j, phi (fh (di f i) {j}) =
          ∑ S : Finset (Fin n),
            if i ∈ S then (1 / (S.card : ℝ)) * phi (fh f S) else 0 := by
        intro i
        have h0 : phi (fh (di f i) ∅) = phi (fh f {i}) := by
          rw [fh_di, if_neg (Finset.notMem_empty i)]; simp
        have h1 : (1 / 2 : ℝ) * ∑ j, phi (fh (di f i) {j}) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card = 2),
              (1 / 2 : ℝ) * phi (fh f S) := by
          rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          have hself : (1 / 2 : ℝ) * phi (fh (di f i) {i}) = 0 := by
            rw [fh_di, if_pos (Finset.mem_singleton_self i), phi_zero, mul_zero]
          rw [hself, add_zero]
          refine Finset.sum_bij (fun j _ => ({i, j} : Finset (Fin n))) ?_ ?_ ?_ ?_
          · intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [Finset.card_pair hji.symm]
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 : j₁ ≠ i := Finset.ne_of_mem_erase hj₁
            have h2 : j₂ ≠ i := Finset.ne_of_mem_erase hj₂
            have hm : j₁ ∈ ({i, j₂} : Finset (Fin n)) := heq ▸ by simp
            simp [h1] at hm; exact hm
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            have hcard1 : (S.erase i).card = 1 := by
              rw [Finset.card_erase_of_mem hS.1, hS.2]
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
            have hji : j ≠ i := by
              intro he; subst he
              have : j ∈ S.erase j := hj ▸ Finset.mem_singleton_self j
              exact Finset.notMem_erase j S this
            refine ⟨j, by simp [hji], ?_⟩
            rw [← Finset.insert_erase hS.1, hj]
          · intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            rw [fh_di, if_neg (by simp [hji.symm])]
        rw [h0, h1]
        have htot : ∑ S : Finset (Fin n),
            (if i ∈ S then (1 / (S.card : ℝ)) * phi (fh f S) else 0) =
            phi (fh f {i}) +
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card = 2),
                (1 / 2 : ℝ) * phi (fh f S) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ({i} : Finset (Fin n)))]
          have hsi : (if i ∈ ({i} : Finset (Fin n)) then
              (1 / (({i} : Finset (Fin n)).card : ℝ)) * phi (fh f {i}) else 0) =
              phi (fh f {i}) := by simp
          rw [hsi]; congr 1
          rw [← Finset.sum_subset
            (s₁ := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card = 2))
            (s₂ := Finset.univ.erase {i}) (by
              intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro he; rw [he] at hS; simp at hS)]
          · refine Finset.sum_congr rfl fun S hS => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            simp [hS.1, hS.2]
          · intro S hS hnot
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            by_cases hi : i ∈ S
            · rw [if_pos hi]
              have hne2 : S.card ≠ 2 := fun h => hnot ⟨hi, h⟩
              have hne1 : S.card ≠ 1 := fun h => by
                obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
                have : i = k := by simpa [hk] using hi
                exact hS (by rw [hk, this])
              have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
              rw [hdeg S (by omega), phi_zero, mul_zero]
            · rw [if_neg hi]
        rw [htot]
      simp_rw [heq_i]
      rw [Finset.sum_comm]
      unfold entS
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · rw [if_neg hS, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfS : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
          simp
        rw [hfS]
        have hpos : (0 : ℝ) < (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        field_simp
    rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; exact hsum
  · have hQ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      affine_Q3_nonneg (di_bound hf i) (hdeg_di i)
    rw [← Finset.mul_sum, sum_sum_fh_di f phi phi_zero, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_dirPhi3_eq] at hQ
    have hite : ∑ S : Finset (Fin n),
        (if S = ∅ then 0 else (S.card : ℝ) * phi (fh f S)) =
        ∑ S : Finset (Fin n), (S.card : ℝ) * phi (fh f S) :=
      Finset.sum_congr rfl fun S _ => by by_cases hS : S = ∅ <;> simp [hS]
    rw [hite]; unfold entJ at hQ; unfold dirE at hQ ⊢; linarith

/-! ### Theorem 3: Zero-`k` Non-Mean-Zero `k`-Fold Product Tensorization -/

private lemma avg_prod_indep : ∀ {n k : ℕ} (blk : Fin n → Fin k)
    (g : Fin k → (Fin n → Bool) → ℝ),
    (∀ r i x b, blk i ≠ r → g r (Function.update x i b) = g r x) →
    avg (fun x => ∏ r, g r x) = ∏ r, avg (g r) := by
  intro n
  induction n with
  | zero =>
    intro k _ g _
    have havg0 : ∀ h : (Fin 0 → Bool) → ℝ, avg h = h Fin.elim0 := fun h => by
      simp only [avg, pow_zero, div_one, one_mul]
      rw [Finset.sum_eq_single Fin.elim0]
      · intro x _ hx; exfalso; exact hx (funext fun i => i.elim0)
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    simp_rw [havg0]
  | succ n ih =>
    intro k blk g hind
    let r0 := blk 0
    let blk' : Fin n → Fin k := fun j => blk j.succ
    let gf : Fin k → (Fin n → Bool) → ℝ := fun r y => g r (Fin.cons false y)
    let gt : Fin k → (Fin n → Bool) → ℝ := fun r y => g r (Fin.cons true y)
    have hcons_upd : ∀ (b c : Bool) (j : Fin n) (y : Fin n → Bool),
        Fin.cons b (Function.update y j c) =
          Function.update (Fin.cons (α := fun _ => Bool) b y) j.succ c := by
      intro b c j y; ext i
      cases i using Fin.cases with
      | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp
      | succ i' => by_cases h : i' = j <;> simp [h]
    have hindf : ∀ r j y c, blk' j ≠ r → gf r (Function.update y j c) = gf r y := by
      intro r j y c hne; simp only [gf, hcons_upd]; exact hind r j.succ _ c hne
    have hindt : ∀ r j y c, blk' j ≠ r → gt r (Function.update y j c) = gt r y := by
      intro r j y c hne; simp only [gt, hcons_upd]; exact hind r j.succ _ c hne
    have havg_cons : ∀ h : (Fin (n + 1) → Bool) → ℝ,
        avg h = (avg (fun y => h (Fin.cons false y)) +
          avg (fun y => h (Fin.cons true y))) / 2 := by
      intro h; unfold avg
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) h,
        Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk]
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp; ring
    have heq_other : ∀ r, r ≠ r0 → gf r = gt r := by
      intro r hr; funext y; simp only [gf, gt]
      have h0 : Function.update (Fin.cons (α := fun _ => Bool) true y) 0 false =
          Fin.cons (α := fun _ => Bool) false y := by
        ext i; cases i using Fin.cases <;> simp
      rw [← h0]; exact hind r 0 (Fin.cons true y) false hr.symm
    have havg_other : ∀ r, r ≠ r0 → avg (g r) = avg (gf r) := by
      intro r hr; rw [havg_cons, show (fun y => g r (Fin.cons false y)) = gf r from rfl,
        show (fun y => g r (Fin.cons true y)) = gt r from rfl, ← heq_other r hr]; ring
    rw [havg_cons, show (fun y => ∏ r, g r (Fin.cons false y)) = fun y => ∏ r, gf r y from rfl,
      show (fun y => ∏ r, g r (Fin.cons true y)) = fun y => ∏ r, gt r y from rfl,
      ih blk' gf hindf, ih blk' gt hindt]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
    have hprod_eq : ∏ r ∈ Finset.univ.erase r0, avg (gt r) =
        ∏ r ∈ Finset.univ.erase r0, avg (gf r) :=
      Finset.prod_congr rfl fun r hr => by rw [heq_other r (Finset.ne_of_mem_erase hr)]
    have hprod_g : ∏ r ∈ Finset.univ.erase r0, avg (g r) =
        ∏ r ∈ Finset.univ.erase r0, avg (gf r) :=
      Finset.prod_congr rfl fun r hr => havg_other r (Finset.ne_of_mem_erase hr)
    rw [hprod_eq, hprod_g, havg_cons (g r0)]
    ring

private lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ r ∈ s, 0 ≤ a r ∧ a r ≤ 1) :
    1 - ∏ r ∈ s, (1 - a r) ≤ ∑ r ∈ s, a r := by
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.prod_insert hr, Finset.sum_insert hr]
    have har := ha r (Finset.mem_insert_self r s)
    have hih := ih fun t ht => ha t (Finset.mem_insert_of_mem ht)
    have hprod_le : ∏ t ∈ s, (1 - a t) ≤ 1 :=
      Finset.prod_le_one (fun t ht => by linarith [(ha t (Finset.mem_insert_of_mem ht)).2])
        (fun t ht => by linarith [(ha t (Finset.mem_insert_of_mem ht)).1])
    have hprod_nn : 0 ≤ ∏ t ∈ s, (1 - a t) :=
      Finset.prod_nonneg fun t ht => by linarith [(ha t (Finset.mem_insert_of_mem ht)).2]
    nlinarith

private lemma fh_indep_eq_zero {n : ℕ} {g : (Fin n → Bool) → ℝ} {i : Fin n}
    (hg : ∀ x b, g (Function.update x i b) = g x) {S : Finset (Fin n)} (hi : i ∈ S) :
    fh g S = 0 := by
  have hneg : ∀ x, g (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i))) =
      -(g x * chi S x) := by
    intro x; rw [hg]; unfold chi
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
    have hr : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
        ∏ j ∈ S.erase i, sgn (x j) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hr]; cases x i <;> simp [sgn]
  have hf := avg_flip i (fun x => g x * chi S x)
  rw [show (fun x => g (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i)))) =
      fun x => -(g x * chi S x) from funext hneg,
    show avg (fun x => -(g x * chi S x)) = -avg (fun x => g x * chi S x) from by
      simpa using avg_const_mul (-1) _] at hf
  unfold fh; linarith

private theorem thm3_prod_tensor (n k : ℕ) (blk : Fin n → Fin k)
    (u : Fin k → (Fin n → Bool) → ℝ) (c : ℝ)
    (hbnd : ∀ r x, |u r x| ≤ 1)
    (hind : ∀ r i x b, blk i ≠ r → u r (Function.update x i b) = u r x)
    (hstar : ∀ r, entS (u r) ≤ entJ (u r) + c * dirE (u r)) :
    entS (fun x => ∏ r, u r x) ≤
      entJ (fun x => ∏ r, u r x) + (c + 3) * dirE (fun x => ∏ r, u r x) ∧
    ((∀ r, fh (u r) ∅ = 0) →
      entS (fun x => ∏ r, u r x) ≤
        entJ (fun x => ∏ r, u r x) + c * dirE (fun x => ∏ r, u r x)) := by
  let f : (Fin n → Bool) → ℝ := fun x => ∏ r, u r x
  let v : Fin k → ℝ := fun r => avg (fun x => u r x ^ 2)
  let μ : Fin k → ℝ := fun r => fh (u r) ∅
  let Ephi : Fin k → ℝ := fun r => avg (fun x => phi (u r x))
  have hv_nn : ∀ r, 0 ≤ v r := fun r => avg_nonneg fun x => sq_nonneg _
  by_cases hzero : ∃ r, v r = 0
  · obtain ⟨r0, hr0⟩ := hzero
    have hur0 : ∀ x, u r0 x = 0 := by
      intro x
      have hs : ∑ y : Fin n → Bool, u r0 y ^ 2 = 0 := by
        have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        unfold v avg at hr0; nlinarith [one_div_pos.mpr h2]
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hs x (Finset.mem_univ x))
    have hf0 : ∀ x, f x = 0 := fun x =>
      Finset.prod_eq_zero (Finset.mem_univ r0) (hur0 x)
    have hS0 : entS f = 0 := by
      unfold entS; refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs; · rfl
      · simp [fh, hf0, avg_const, phi_zero]
    have hJ0 : entJ f = 0 := by
      unfold entJ; simp [di, hf0, phi_zero, avg_const]
    have hE0 : dirE f = 0 := by
      unfold dirE; simp [di, hf0, avg_const]
    exact ⟨by simp [f, hS0, hJ0, hE0], fun _ => by simp [f, hS0, hJ0, hE0]⟩
  · push Not at hzero
    have hv_pos : ∀ r, 0 < v r := fun r => lt_of_le_of_ne (hv_nn r) (hzero r).symm
    let Vnot : Fin k → ℝ := fun r => ∏ s ∈ Finset.univ.erase r, v s
    let Mnot2 : Fin k → ℝ := fun r => ∏ s ∈ Finset.univ.erase r, μ s ^ 2
    have hVnot_pos : ∀ r, 0 < Vnot r := fun r => Finset.prod_pos fun s _ => hv_pos s
    have hdi_f : ∀ i x, di f i x = di (u (blk i)) i x *
        ∏ s ∈ Finset.univ.erase (blk i), u s x := by
      intro i x; unfold di f
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i))]
      have hpf : ∏ s ∈ Finset.univ.erase (blk i), u s (Function.update x i false) =
          ∏ s ∈ Finset.univ.erase (blk i), u s x :=
        Finset.prod_congr rfl fun s hs => hind s i x false (Finset.ne_of_mem_erase hs).symm
      have hpt : ∏ s ∈ Finset.univ.erase (blk i), u s (Function.update x i true) =
          ∏ s ∈ Finset.univ.erase (blk i), u s x :=
        Finset.prod_congr rfl fun s hs => hind s i x true (Finset.ne_of_mem_erase hs).symm
      rw [hpf, hpt]; ring
    have hdi_indep : ∀ r i, blk i = r →
        ∀ j x b, blk j ≠ r → di (u r) i (Function.update x j b) = di (u r) i x := by
      intro r i hi j x b hne
      have hji : j ≠ i := fun h => hne (h ▸ hi)
      unfold di
      rw [Function.update_comm hji, Function.update_comm hji,
        hind r j _ b hne, hind r j _ b hne]
    have hdi_other_zero : ∀ r i, blk i ≠ r → ∀ x, di (u r) i x = 0 := by
      intro r i hi x; unfold di; rw [hind r i x false hi, hind r i x true hi]; ring
    have hdirE_r : ∀ r, dirE (u r) = ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
        avg (fun x => di (u r) i x ^ 2) := by
      intro r; unfold dirE
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => blk i = r) Finset.univ)]
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [hdi_other_zero r i hnot, avg_const]
    have hentJ_r : ∀ r, entJ (u r) = ∑ i ∈ Finset.univ.filter (fun i => blk i = r),
        avg (fun x => phi (di (u r) i x)) := by
      intro r; unfold entJ
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => blk i = r) Finset.univ)]
      intro i _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [hdi_other_zero r i hnot, phi_zero, avg_const]
    have havg_di2 : ∀ i, avg (fun x => di f i x ^ 2) =
        avg (fun x => di (u (blk i)) i x ^ 2) * Vnot (blk i) := by
      intro i
      let g : Fin k → (Fin n → Bool) → ℝ := fun s x =>
        if s = blk i then di (u (blk i)) i x ^ 2 else u s x ^ 2
      have hprod : (fun x => di f i x ^ 2) = fun x => ∏ s, g s x := by
        funext x; rw [hdi_f, mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i))]
        simp only [g, ite_true]; rw [← Finset.prod_pow]; congr 1
        exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
      rw [hprod, avg_prod_indep blk g (fun s j x b hne => by
        by_cases hs : s = blk i
        · subst hs; simp only [g, ite_true]; rw [hdi_indep (blk i) i rfl j x b hne]
        · simp only [g, if_neg hs]; rw [hind s j x b hne])]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i))]
      simp only [g, ite_true]; congr 1
      exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs, v]
    have hdirE_f : dirE f = ∑ r, dirE (u r) * Vnot r := by
      conv_lhs => unfold dirE
      simp_rw [havg_di2]
      rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdirE_r r, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]
    have havg_phi_di : ∀ i, avg (fun x => phi (di f i x)) =
        avg (fun x => phi (di (u (blk i)) i x)) * Vnot (blk i) +
        avg (fun x => di (u (blk i)) i x ^ 2) *
          ∑ s ∈ Finset.univ.erase (blk i), Ephi s *
            ∏ t ∈ (Finset.univ.erase (blk i)).erase s, v t := by
      intro i
      have hpt : ∀ x, phi (di f i x) =
          phi (di (u (blk i)) i x) * ∏ s ∈ Finset.univ.erase (blk i), u s x ^ 2 +
          ∑ s ∈ Finset.univ.erase (blk i),
            di (u (blk i)) i x ^ 2 * (phi (u s x) *
              ∏ t ∈ (Finset.univ.erase (blk i)).erase s, u t x ^ 2) := by
        intro x; rw [hdi_f, phi_mul, phi_finset_prod, Finset.prod_pow, Finset.mul_sum]; ring
      rw [congrArg avg (funext hpt), avg_add, avg_sum, Finset.mul_sum]
      congr 1
      · let g : Fin k → (Fin n → Bool) → ℝ := fun s x =>
          if s = blk i then phi (di (u (blk i)) i x) else u s x ^ 2
        have hp : (fun x => phi (di (u (blk i)) i x) *
            ∏ s ∈ Finset.univ.erase (blk i), u s x ^ 2) = fun x => ∏ s, g s x := by
          funext x; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i))]
          simp only [g, ite_true]; congr 1
          exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
        rw [hp, avg_prod_indep blk g (fun s j x b hne => by
          by_cases hs : s = blk i
          · subst hs; simp only [g, ite_true]; rw [hdi_indep (blk i) i rfl j x b hne]
          · simp only [g, if_neg hs]; rw [hind s j x b hne])]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i))]
        simp only [g, ite_true]; congr 1
        exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs, v]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hsi : s ≠ blk i := Finset.ne_of_mem_erase hs
        let g : Fin k → (Fin n → Bool) → ℝ := fun t x =>
          if t = blk i then di (u (blk i)) i x ^ 2
          else if t = s then phi (u s x) else u t x ^ 2
        have hp : (fun x => di (u (blk i)) i x ^ 2 *
            (phi (u s x) * ∏ t ∈ (Finset.univ.erase (blk i)).erase s, u t x ^ 2)) =
            fun x => ∏ t, g t x := by
          funext x
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i)),
            ← Finset.mul_prod_erase _ _ hs]
          simp only [g, ite_true, if_neg hsi]; congr 2
          exact Finset.prod_congr rfl fun t ht => by
            have hts : t ≠ s := Finset.ne_of_mem_erase ht
            have hti : t ≠ blk i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
            simp [hti, hts]
        rw [hp, avg_prod_indep blk g (fun t j x b hne => by
          by_cases hti : t = blk i
          · subst hti; simp only [g, ite_true]; rw [hdi_indep (blk i) i rfl j x b hne]
          · by_cases hts : t = s
            · subst hts; simp only [g, if_neg hti, ite_true]; rw [hind t j x b hne]
            · simp only [g, if_neg hti, if_neg hts]; rw [hind t j x b hne])]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (blk i)),
          ← Finset.mul_prod_erase _ _ hs]
        simp only [g, ite_true, if_neg hsi]; congr 2
        exact Finset.prod_congr rfl fun t ht => by
          have hts : t ≠ s := Finset.ne_of_mem_erase ht
          have hti : t ≠ blk i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
          simp [hti, hts, v]
    let Sr : Fin k → ℝ := fun r => ∑ s ∈ Finset.univ.erase r, dirE (u s) / v s
    have hentJ_f : entJ f = ∑ r, Vnot r * (entJ (u r) + Sr r * Ephi r) := by
      conv_lhs => unfold entJ
      simp_rw [havg_phi_di]
      rw [Finset.sum_add_distrib]
      have hpart1 : ∑ i : Fin n, avg (fun x => phi (di (u (blk i)) i x)) * Vnot (blk i) =
          ∑ r, Vnot r * entJ (u r) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hentJ_r r, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]; ring
      have hpart2 : ∑ i : Fin n, avg (fun x => di (u (blk i)) i x ^ 2) *
          (∑ s ∈ Finset.univ.erase (blk i), Ephi s *
            ∏ t ∈ (Finset.univ.erase (blk i)).erase s, v t) =
          ∑ r, Vnot r * (Sr r * Ephi r) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have hstep : ∀ s : Fin k,
            ∑ i ∈ Finset.univ.filter (fun i => blk i = s),
              avg (fun x => di (u (blk i)) i x ^ 2) *
                (∑ r ∈ Finset.univ.erase (blk i), Ephi r *
                  ∏ t ∈ (Finset.univ.erase (blk i)).erase r, v t) =
            ∑ r : Fin k, if r ≠ s then
              dirE (u s) * Ephi r * ∏ t ∈ (Finset.univ.erase s).erase r, v t else 0 := by
          intro s
          have hc : ∀ i ∈ Finset.univ.filter (fun i => blk i = s),
              avg (fun x => di (u (blk i)) i x ^ 2) *
                (∑ r ∈ Finset.univ.erase (blk i), Ephi r *
                  ∏ t ∈ (Finset.univ.erase (blk i)).erase r, v t) =
              avg (fun x => di (u s) i x ^ 2) *
                (∑ r ∈ Finset.univ.erase s, Ephi r *
                  ∏ t ∈ (Finset.univ.erase s).erase r, v t) := fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, ← hdirE_r s, Finset.mul_sum,
            ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun r : Fin k => r ≠ s) = Finset.univ.erase s := by
            ext r; simp
          rw [hf]; exact Finset.sum_congr rfl fun r _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun s : Fin k => r ≠ s) = Finset.univ.erase r := by
          ext s; simp [ne_comm]
        rw [hf]; simp only [Sr, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsr : s ≠ r := Finset.ne_of_mem_erase hs
        have hVeq : Vnot r = v s * ∏ t ∈ (Finset.univ.erase r).erase s, v t :=
          (Finset.mul_prod_erase _ _ hs).symm
        have herase : (Finset.univ.erase s).erase r = (Finset.univ.erase r).erase s :=
          Finset.erase_right_comm
        rw [hVeq, herase]
        have hvs := (hv_pos s).ne'
        field_simp
      rw [hpart1, hpart2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hfh_f : ∀ S : Finset (Fin n),
        fh f S = ∏ r, fh (u r) (S.filter (fun i => blk i = r)) := by
      intro S; unfold fh f
      have hchi : ∀ x, chi S x = ∏ r, chi (S.filter (fun i => blk i = r)) x := fun x => by
        unfold chi
        exact (Finset.prod_fiberwise_of_maps_to (g := blk) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) _).symm
      have hpt : (fun x => (∏ r, u r x) * chi S x) =
          fun x => ∏ r, u r x * chi (S.filter (fun i => blk i = r)) x := by
        funext x; rw [hchi x, Finset.prod_mul_distrib]
      rw [hpt]
      exact avg_prod_indep blk _ fun r i x b hne => by
        rw [hind r i x b hne]; congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter] at hj
        simp [show j ≠ i from fun h => hne (h ▸ hj.2)]
    have hfull_eq : ∑ S : Finset (Fin n), phi (fh f S) =
        ∑ r, Vnot r * (∑ T : Finset (Fin n), phi (fh (u r) T)) := by
      simp_rw [hfh_f, phi_finset_prod]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsum_all : ∑ t : Fin k → Finset (Fin n),
          phi (fh (u r) (t r)) * ∏ s ∈ Finset.univ.erase r, fh (u s) (t s) ^ 2 =
          Vnot r * ∑ T : Finset (Fin n), phi (fh (u r) T) := by
        let G : Fin k → Finset (Fin n) → ℝ := fun s T =>
          if s = r then phi (fh (u r) T) else fh (u s) T ^ 2
        have hpt : ∀ t : Fin k → Finset (Fin n),
            phi (fh (u r) (t r)) * ∏ s ∈ Finset.univ.erase r, fh (u s) (t s) ^ 2 =
            ∏ s, G s (t s) := by
          intro t; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
          simp only [G, ite_true]; congr 1
          exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
        simp_rw [hpt]
        rw [← Fintype.prod_sum G, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [G, ite_true]
        have hp : ∏ s ∈ Finset.univ.erase r, ∑ T : Finset (Fin n),
            (if s = r then phi (fh (u r) T) else fh (u s) T ^ 2) = Vnot r :=
          Finset.prod_congr rfl fun s hs => by
            simp only [if_neg (Finset.ne_of_mem_erase hs)]; exact parseval (u s)
        rw [hp, mul_comm]
      rw [← hsum_all]
      let good : Finset (Fin k → Finset (Fin n)) :=
        Finset.univ.filter (fun t => ∀ s i, i ∈ t s → blk i = s)
      have hsub : ∑ t : Fin k → Finset (Fin n),
          phi (fh (u r) (t r)) * ∏ s ∈ Finset.univ.erase r, fh (u s) (t s) ^ 2 =
          ∑ t ∈ good, phi (fh (u r) (t r)) * ∏ s ∈ Finset.univ.erase r, fh (u s) (t s) ^ 2 := by
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun t : Fin k → Finset (Fin n) => ∀ s i, i ∈ t s → blk i = s)
            Finset.univ)]
        intro t _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        push Not at hnot
        obtain ⟨s, i, his, hne⟩ := hnot
        have hz : fh (u s) (t s) = 0 := fh_indep_eq_zero (fun x b => hind s i x b hne) his
        by_cases hsr : s = r
        · subst hsr; simp [hz, phi_zero]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := s) (by simp [hsr]) (by simp [hz]))
      rw [hsub]
      refine Finset.sum_bij (fun S _ s => S.filter (fun i => blk i = s)) ?_ ?_ ?_ ?_
      · intro S _; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
        intro s i hi; exact hi.2
      · intro S₁ _ S₂ _ heq
        ext i
        have := congrArg (fun t => i ∈ t (blk i)) heq
        simpa using this
      · intro t ht
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨Finset.univ.biUnion t, Finset.mem_univ _, ?_⟩
        funext s; ext i
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨s', his'⟩, hbi⟩
          have hs' : s' = s := (ht s' i his').symm.trans hbi
          exact hs' ▸ his'
        · intro his; exact ⟨⟨s, his⟩, ht s i his⟩
      · intro _ _; rfl
    have hsplit_full : ∀ (h : (Fin n → Bool) → ℝ),
        entS h = (∑ S : Finset (Fin n), phi (fh h S)) - phi (fh h ∅) := by
      intro h; unfold entS
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      simp only [ite_true, zero_add, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun S hS => if_neg (Finset.ne_of_mem_erase hS)
    have hphi_empty_f : phi (fh f ∅) = ∑ r, phi (μ r) * Mnot2 r := by
      rw [hfh_f ∅]; simp only [Finset.filter_empty]; exact phi_finset_prod Finset.univ μ
    have hentS_f : entS f = ∑ r, (Vnot r * entS (u r) + (Vnot r - Mnot2 r) * phi (μ r)) := by
      rw [hsplit_full f, hfull_eq, hphi_empty_f, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hs := hsplit_full (u r)
      change entS (u r) = (∑ S : Finset (Fin n), phi (fh (u r) S)) - phi (μ r) at hs
      rw [hs]; ring
    have hdiff : entS f - entJ f =
        ∑ r, (Vnot r * (entS (u r) - entJ (u r)) +
          ((Vnot r - Mnot2 r) * phi (μ r) - Sr r * Vnot r * Ephi r)) := by
      rw [hentS_f, hentJ_f, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hEphi_nn : ∀ r, 0 ≤ Ephi r := fun r => avg_nonneg fun x => phi_nonneg (hbnd r x)
    have hμ_abs : ∀ r, |μ r| ≤ 1 := fun r => by
      have hm : μ r = avg (u r) := by simp [μ, fh, chi]
      rw [hm, abs_le]
      exact ⟨by linarith [avg_mono (fun x => (abs_le.mp (hbnd r x)).1), avg_const (n := n) (-1)],
        by linarith [avg_mono (fun x => (abs_le.mp (hbnd r x)).2), avg_const (n := n) 1]⟩
    have hphiμ_nn : ∀ r, 0 ≤ phi (μ r) := fun r => phi_nonneg (hμ_abs r)
    have hSr_nn : ∀ r, 0 ≤ Sr r := fun r =>
      Finset.sum_nonneg fun s _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
        avg_nonneg fun _ => sq_nonneg _) (hv_pos s).le
    constructor
    · have hterm : ∀ r,
          Vnot r * (entS (u r) - entJ (u r)) +
            ((Vnot r - Mnot2 r) * phi (μ r) - Sr r * Vnot r * Ephi r) ≤
          (c + 3) * (dirE (u r) * Vnot r) := by
        intro r
        have h1 : Vnot r * (entS (u r) - entJ (u r)) ≤ c * (dirE (u r) * Vnot r) := by
          have := mul_le_mul_of_nonneg_left
            (show entS (u r) - entJ (u r) ≤ c * dirE (u r) by linarith [hstar r]) (hVnot_pos r).le
          linarith
        set α := min 1 (Sr r)
        have hα1 : α ≤ 1 := min_le_left _ _
        have hαS : α ≤ Sr r := min_le_right _ _
        have hα_nn : 0 ≤ α := le_min zero_le_one (hSr_nn r)
        have hratio : Vnot r - Mnot2 r ≤ α * Vnot r := by
          have hM_nn : 0 ≤ Mnot2 r := Finset.prod_nonneg fun _ _ => sq_nonneg _
          have hle1 : Vnot r - Mnot2 r ≤ 1 * Vnot r := by linarith
          have hleS : Vnot r - Mnot2 r ≤ Sr r * Vnot r := by
            have hdiv : 1 - Mnot2 r / Vnot r ≤ Sr r := by
              have hprod : Mnot2 r / Vnot r =
                  ∏ s ∈ Finset.univ.erase r, (1 - (v s - μ s ^ 2) / v s) := by
                unfold Mnot2 Vnot
                rw [← Finset.prod_div_distrib]
                refine Finset.prod_congr rfl fun s _ => ?_
                have := (hv_pos s).ne'; field_simp; ring
              rw [hprod]
              refine le_trans (one_sub_prod_le_sum _ _ fun s _ => ?_) ?_
              · have hvar : 0 ≤ v s - μ s ^ 2 := by
                  have hp := parseval (u s)
                  have hs : μ s ^ 2 ≤ ∑ S : Finset (Fin n), fh (u s) S ^ 2 :=
                    Finset.single_le_sum (f := fun S : Finset (Fin n) => fh (u s) S ^ 2)
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)
                  linarith
                exact ⟨div_nonneg hvar (hv_pos s).le,
                  (div_le_one (hv_pos s)).mpr (by linarith [sq_nonneg (μ s)])⟩
              · refine Finset.sum_le_sum fun s _ =>
                  div_le_div_of_nonneg_right (poincare_real (u s)) (hv_pos s).le
            have hm := mul_le_mul_of_nonneg_right hdiv (hVnot_pos r).le
            have hsimp : (1 - Mnot2 r / Vnot r) * Vnot r = Vnot r - Mnot2 r := by
              have := (hVnot_pos r).ne'; field_simp
            linarith
          exact (le_min hle1 hleS).trans (by
            rcases le_total 1 (Sr r) with h | h
            · simp [α, min_eq_left h]
            · simp [α, min_eq_right h])
        have hjen : phi (μ r) - Ephi r ≤ 3 * dirE (u r) :=
          (Phi3_jensen (hbnd r)).trans (by linarith [poincare_real (u r)])
        have hE_nn : 0 ≤ dirE (u r) :=
          Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
        have h2 : (Vnot r - Mnot2 r) * phi (μ r) - Sr r * Vnot r * Ephi r ≤
            α * Vnot r * (phi (μ r) - Ephi r) := by
          have ha : (Vnot r - Mnot2 r) * phi (μ r) ≤ α * Vnot r * phi (μ r) :=
            mul_le_mul_of_nonneg_right hratio (hphiμ_nn r)
          have hb : α * Vnot r * Ephi r ≤ Sr r * Vnot r * Ephi r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαS (hVnot_pos r).le)
              (hEphi_nn r)
          linarith
        have h3 : α * Vnot r * (phi (μ r) - Ephi r) ≤ 3 * (dirE (u r) * Vnot r) := by
          calc α * Vnot r * (phi (μ r) - Ephi r)
              ≤ α * Vnot r * (3 * dirE (u r)) :=
                mul_le_mul_of_nonneg_left hjen (mul_nonneg hα_nn (hVnot_pos r).le)
            _ ≤ 1 * Vnot r * (3 * dirE (u r)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hα1 (hVnot_pos r).le) (by linarith)
            _ = 3 * (dirE (u r) * Vnot r) := by ring
        linarith
      have htot := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hterm r
      rw [← Finset.mul_sum, ← hdirE_f] at htot
      linarith
    · intro hmz
      have hterm : ∀ r,
          Vnot r * (entS (u r) - entJ (u r)) +
            ((Vnot r - Mnot2 r) * phi (μ r) - Sr r * Vnot r * Ephi r) ≤
          c * (dirE (u r) * Vnot r) := by
        intro r
        have hμ0 : phi (μ r) = 0 := by simp [μ, hmz r, phi_zero]
        rw [hμ0, mul_zero, zero_sub]
        have h1 : Vnot r * (entS (u r) - entJ (u r)) ≤ c * (dirE (u r) * Vnot r) := by
          have := mul_le_mul_of_nonneg_left
            (show entS (u r) - entJ (u r) ≤ c * dirE (u r) by linarith [hstar r]) (hVnot_pos r).le
          linarith
        have h2 : 0 ≤ Sr r * Vnot r * Ephi r :=
          mul_nonneg (mul_nonneg (hSr_nn r) (hVnot_pos r).le) (hEphi_nn r)
        linarith
      have htot := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hterm r
      rw [← Finset.mul_sum, ← hdirE_f] at htot
      linarith

/-! ### Theorem 4: Exact Sharp Symmetric Boolean Heat-Flow Inequality -/

private def wt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

private lemma wt_le {n : ℕ} (x : Fin n → Bool) : wt x ≤ n := by
  calc wt x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_fin n

private lemma wt_update_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    wt (Function.update x i true) = wt x + 1 := by
  unfold wt
  have heq : Finset.univ.filter (fun j => Function.update x i true j = true) =
      insert i (Finset.univ.filter (fun j => x j = true)) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [heq, Finset.card_insert_of_notMem (by simp [hi])]

private lemma wt_update_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    wt (Function.update x i false) = wt x - 1 := by
  unfold wt
  have heq : Finset.univ.filter (fun j => Function.update x i false j = true) =
      (Finset.univ.filter (fun j => x j = true)).erase i := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [heq, Finset.card_erase_of_mem (by simp [hi])]

private lemma wt_pos_of_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    0 < wt x :=
  Finset.card_pos.mpr ⟨i, by simp [hi]⟩

private lemma wt_lt_of_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    wt x < n := by
  have h := wt_update_true x i hi
  have hle := wt_le (Function.update x i true)
  omega

private lemma sym_eq_of_wt_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x)
    {x y : Fin n → Bool} (hw : wt x = wt y) : f x = f y := by
  have hcT : Fintype.card {i : Fin n // x i = true} =
      Fintype.card {i : Fin n // y i = true} := by
    simpa [wt, Fintype.card_subtype] using hw
  have hcF : Fintype.card {i : Fin n // x i = false} =
      Fintype.card {i : Fin n // y i = false} := by
    have hx : Fintype.card {i : Fin n // x i = true} +
        Fintype.card {i : Fin n // x i = false} = n := by
      simp only [Fintype.card_subtype]
      have hd : Disjoint (Finset.univ.filter fun i => x i = true)
          (Finset.univ.filter fun i => x i = false) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hd]
      have hu : (Finset.univ.filter fun i => x i = true) ∪
          (Finset.univ.filter fun i => x i = false) = Finset.univ := by
        ext i; cases x i <;> simp
      rw [hu, Finset.card_fin]
    have hy : Fintype.card {i : Fin n // y i = true} +
        Fintype.card {i : Fin n // y i = false} = n := by
      simp only [Fintype.card_subtype]
      have hd : Disjoint (Finset.univ.filter fun i => y i = true)
          (Finset.univ.filter fun i => y i = false) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hd]
      have hu : (Finset.univ.filter fun i => y i = true) ∪
          (Finset.univ.filter fun i => y i = false) = Finset.univ := by
        ext i; cases y i <;> simp
      rw [hu, Finset.card_fin]
    omega
  let eT : {i : Fin n // x i = true} ≃ {i : Fin n // y i = true} := Fintype.equivOfCardEq hcT
  let eF : {i : Fin n // x i = false} ≃ {i : Fin n // y i = false} := Fintype.equivOfCardEq hcF
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if h : x i = true then (eT ⟨i, h⟩).1
        else (eF ⟨i, Bool.eq_false_iff.mpr h⟩).1
      invFun := fun j => if h : y j = true then (eT.symm ⟨j, h⟩).1
        else (eF.symm ⟨j, Bool.eq_false_iff.mpr h⟩).1
      left_inv := fun i => by
        by_cases h : x i = true
        · have hy : y (eT ⟨i, h⟩).1 = true := (eT ⟨i, h⟩).2
          simp [h, hy]
        · have hy : y (eF ⟨i, Bool.eq_false_iff.mpr h⟩).1 = false :=
            (eF ⟨i, Bool.eq_false_iff.mpr h⟩).2
          simp [h, hy]
      right_inv := fun j => by
        by_cases h : y j = true
        · have hx : x (eT.symm ⟨j, h⟩).1 = true := (eT.symm ⟨j, h⟩).2
          simp [h, hx]
        · have hx : x (eF.symm ⟨j, Bool.eq_false_iff.mpr h⟩).1 = false :=
            (eF.symm ⟨j, Bool.eq_false_iff.mpr h⟩).2
          simp [h, hx] }
  have hcomp : y ∘ σ = x := by
    funext i; simp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
    by_cases h : x i = true
    · simp [h, (eT ⟨i, h⟩).2]
    · simp [h, (eF ⟨i, Bool.eq_false_iff.mpr h⟩).2]
  rw [← hcomp, hsym σ y]

private lemma bool_fourier_granularity {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (hne : S_wpc_entropy_influence_conjecture.fourier f S ≠ 0) :
    Real.log (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
      2 * ((n : ℝ) - 1) * Real.log 2 := by
  let a : (Fin n → Bool) → ℤ := fun x =>
    (if f x then (-1 : ℤ) else 1) * ∏ i ∈ S, (if x i then (-1 : ℤ) else 1)
  have hcast : ∀ x, (a x : ℝ) = sgn (f x) * ∏ i ∈ S, sgn (x i) := by
    intro x; simp only [a, Int.cast_mul, Int.cast_prod]
    congr 1
    · cases f x <;> simp [sgn]
    · refine Finset.prod_congr rfl fun i _ => by cases x i <;> simp [sgn]
  have hpm : ∀ x, a x = 1 ∨ a x = -1 := by
    intro x
    have hp : ∀ T : Finset (Fin n),
        (∏ i ∈ T, (if x i then (-1 : ℤ) else 1)) = 1 ∨
        (∏ i ∈ T, (if x i then (-1 : ℤ) else 1)) = -1 := by
      intro T; induction T using Finset.induction with
      | empty => left; simp
      | @insert i T hi ih =>
        rw [Finset.prod_insert hi]
        cases x i <;> rcases ih with h | h <;> simp [h]
    rcases hp S with h | h <;> cases f x <;> simp [a, h]
  have heven : Even (∑ x : Fin n → Bool, a x) := by
    have hadd : Even (∑ x : Fin n → Bool, (a x + 1)) :=
      Finset.even_sum (fun x => a x + 1) fun x _ => by
        rcases hpm x with h | h <;> rw [h]
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one] at hadd
    have h2ev : Even ((2 ^ n : ℕ) : ℤ) := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨(2 ^ (n - 1) : ℕ), by ring⟩
    exact (Int.even_add.mp hadd).mpr h2ev
  have hsum_ne : ∑ x : Fin n → Bool, a x ≠ 0 := by
    intro hz; apply hne
    unfold S_wpc_entropy_influence_conjecture.fourier
    simp_rw [← hcast, ← Int.cast_sum, hz, Int.cast_zero, mul_zero]
  obtain ⟨m, hm⟩ := heven
  have hm_ne : m ≠ 0 := fun h => hsum_ne (by omega)
  have habs_ge : (2 : ℝ) ≤ |((∑ x : Fin n → Bool, a x : ℤ) : ℝ)| := by
    have hi : (2 : ℤ) ≤ |∑ x : Fin n → Bool, a x| := by
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · rw [hm, abs_of_neg (by omega)]; omega
      · rw [hm, abs_of_pos (by omega)]; omega
    exact_mod_cast hi
  have hf_ge : (1 / (2 : ℝ) ^ (n - 1)) ^ 2 ≤ S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
    rw [← sq_abs (S_wpc_entropy_influence_conjecture.fourier f S)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    unfold S_wpc_entropy_influence_conjecture.fourier
    simp_rw [← hcast, ← Int.cast_sum]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    calc 1 / (2 : ℝ) ^ (n - 1) = 1 / (2 * (2 : ℝ) ^ (n - 1)) * 2 := by field_simp
      _ ≤ 1 / (2 * (2 : ℝ) ^ (n - 1)) * |((∑ x, a x : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left habs_ge (by positivity)
  have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 / (2 : ℝ) ^ (n - 1)) ^ 2) hf_ge
  have hlog := Real.log_le_log (by positivity) hdiv
  have hrhs : Real.log (1 / (1 / (2 : ℝ) ^ (n - 1)) ^ 2) = 2 * ((n : ℝ) - 1) * Real.log 2 := by
    rw [show 1 / (1 / (2 : ℝ) ^ (n - 1)) ^ 2 = ((2 : ℝ) ^ (n - 1)) ^ 2 by field_simp,
      Real.log_pow, Real.log_pow, Nat.cast_sub hn]
    push_cast; ring
  linarith

private theorem thm4_sym_bool (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) :
    (∑ S : Finset (Fin n),
      if S = ∅ then 0 else (S.card : ℝ) * phi (S_wpc_entropy_influence_conjecture.fourier f S)) ≤
    (4 * Real.log 2) * ∑ S : Finset (Fin n),
      (S.card : ℝ) ^ 2 * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hlhs : ∑ S : Finset (Fin 0),
        (if S = ∅ then (0 : ℝ) else
          (S.card : ℝ) * phi (S_wpc_entropy_influence_conjecture.fourier f S)) = 0 :=
      Finset.sum_eq_zero fun S _ => by rw [Finset.eq_empty_of_isEmpty S]; simp
    rw [hlhs]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
      (Finset.sum_nonneg fun _ _ => by positivity)
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let g : (Fin n → Bool) → ℝ := fun x => sgn (f x)
    let F : ℕ → Bool := fun w => f (fun i => decide (i.val < w))
    have hf_eq_F : ∀ x : Fin n → Bool, f x = F (wt x) := by
      intro x; apply sym_eq_of_wt_eq hsym
      unfold wt
      have hcard : (Finset.univ.filter (fun i : Fin n => decide (i.val < wt x) = true)).card =
          wt x := by
        have hsub : Finset.univ.filter (fun i : Fin n => decide (i.val < wt x) = true) =
            (Finset.range (wt x)).attach.image
              (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) (wt_le x)⟩) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
            Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.val, hi, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact hk
        rw [hsub, Finset.card_image_of_injective _ (fun a b hab => by
          ext; exact congrArg Fin.val hab), Finset.card_attach, Finset.card_range]
      exact hcard.symm
    let d : ℕ → ℝ := fun j => (sgn (F j) - sgn (F (j + 1))) / 2
    have hd_alt : ∀ j, d j * d (j + 1) ≤ 0 := by
      intro j; simp only [d, sgn]
      cases F j <;> cases F (j + 1) <;> cases F (j + 2) <;> norm_num
    have hnabla_false : ∀ x i, x i = false → sgn (x i) * di g i x = d (wt x) := by
      intro x i hi
      have hxf : Function.update x i false = x := by
        ext j; by_cases hj : j = i <;> simp [hj, hi]
      simp only [hi, sgn, di, g, hxf, hf_eq_F, wt_update_true x i hi, d,
        Bool.false_eq_true, ite_false]; ring
    have hnabla_true : ∀ x i, x i = true → sgn (x i) * di g i x = -d (wt x - 1) := by
      intro x i hi
      have hxt : Function.update x i true = x := by
        ext j; by_cases hj : j = i <;> simp [hj, hi]
      have hpos := wt_pos_of_true x i hi
      have hsucc : wt x - 1 + 1 = wt x := Nat.sub_add_cancel hpos
      simp only [hi, sgn, di, g, hxt, hf_eq_F, wt_update_false x i hi, d, hsucc,
        ite_true]; ring
    have hcntT : ∀ x : Fin n → Bool,
        (Finset.univ.filter (fun i => x i = true)).card = wt x := fun _ => rfl
    have hcntF : ∀ x : Fin n → Bool,
        (Finset.univ.filter (fun i => x i = false)).card = n - wt x := by
      intro x
      have hd : Disjoint (Finset.univ.filter fun i => x i = true)
          (Finset.univ.filter fun i => x i = false) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; cases h2
      have hu : (Finset.univ.filter fun i => x i = true) ∪
          (Finset.univ.filter fun i => x i = false) = Finset.univ := by
        ext i; cases x i <;> simp
      have h := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_fin] at h; unfold wt; omega
    let B : (Fin n → Bool) → Fin n → ℝ := fun x i =>
      if x i = false then ((n - wt x : ℕ) : ℝ) * d (wt x) ^ 2
      else (wt x : ℝ) * d (wt x - 1) ^ 2
    have hlap_ge : ∀ x, ∑ i, B x i ≤ lap g x ^ 2 := by
      intro x
      have hlap_eq : lap g x = ((n - wt x : ℕ) : ℝ) * d (wt x) -
          (wt x : ℝ) * d (wt x - 1) := by
        unfold lap
        have hsp : ∀ i, sgn (x i) * di g i x =
            if x i = false then d (wt x) else -d (wt x - 1) := fun i => by
          by_cases hxi : x i = false
          · rw [hnabla_false x i hxi, if_pos hxi]
          · have hxt : x i = true := by cases h : x i <;> simp_all
            rw [hnabla_true x i hxt, if_neg hxi]
        simp_rw [hsp, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        have hfT : Finset.univ.filter (fun i => ¬ x i = false) =
            Finset.univ.filter (fun i => x i = true) := by ext i; cases x i <;> simp
        rw [hfT, hcntF, hcntT]; ring
      have hB_eq : ∑ i, B x i = ((n - wt x : ℕ) : ℝ) ^ 2 * d (wt x) ^ 2 +
          (wt x : ℝ) ^ 2 * d (wt x - 1) ^ 2 := by
        simp only [B, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        have hfT : Finset.univ.filter (fun i => ¬ x i = false) =
            Finset.univ.filter (fun i => x i = true) := by ext i; cases x i <;> simp
        rw [hfT, hcntF, hcntT]; ring
      rw [hlap_eq, hB_eq]
      by_cases hw0 : wt x = 0
      · rw [hw0]; simp [mul_pow]
      · have hw1 : wt x - 1 + 1 = wt x := Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)
        have halt := hd_alt (wt x - 1)
        rw [hw1] at halt
        have hprod : 0 ≤ ((n - wt x : ℕ) : ℝ) * (wt x : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hcross : 2 * (((n - wt x : ℕ) : ℝ) * (wt x : ℝ)) *
            (d (wt x - 1) * d (wt x)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) halt
        linarith [show (((n - wt x : ℕ) : ℝ) * d (wt x) - (wt x : ℝ) * d (wt x - 1)) ^ 2 =
            ((n - wt x : ℕ) : ℝ) ^ 2 * d (wt x) ^ 2 + (wt x : ℝ) ^ 2 * d (wt x - 1) ^ 2 -
            2 * (((n - wt x : ℕ) : ℝ) * (wt x : ℝ)) * (d (wt x - 1) * d (wt x)) by ring]
    have hB_pair : ∀ x i,
        B x i + B (Function.update x i (!(x i))) i = ((n : ℝ) + 1) * di g i x ^ 2 := by
      intro x i
      cases hxi : x i
      · have hlt := wt_lt_of_false x i hxi
        have hdi : di g i x ^ 2 = d (wt x) ^ 2 := by
          have := hnabla_false x i hxi; simp [hxi, sgn] at this; rw [this]
        simp only [B, hxi, ite_true, Bool.not_false, Function.update_self,
          Bool.true_eq_false, ite_false, wt_update_true x i hxi, Nat.add_sub_cancel, hdi]
        have hcast : ((n - wt x : ℕ) : ℝ) + ((wt x + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
          rw [Nat.cast_sub hlt.le]; push_cast; ring
        rw [← add_mul, hcast]
      · have hpos := wt_pos_of_true x i hxi
        have hle := wt_le x
        have hdi : di g i x ^ 2 = d (wt x - 1) ^ 2 := by
          have := hnabla_true x i hxi; simp [hxi, sgn] at this; rw [this]
        simp only [B, hxi, Bool.true_eq_false, ite_false, Bool.not_true, Function.update_self,
          ite_true, wt_update_false x i hxi, hdi]
        have hcast : (wt x : ℝ) + ((n - (wt x - 1) : ℕ) : ℝ) = (n : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hpos]; push_cast; ring
        rw [← add_mul, hcast]
    have hL2_ge : (((n : ℝ) + 1) / 2) * dirE g ≤ avg (fun x => lap g x ^ 2) := by
      have h1 : ∑ i : Fin n, avg (fun x => B x i) ≤ avg (fun x => lap g x ^ 2) := by
        rw [← avg_sum]; exact avg_mono hlap_ge
      have h2 : 2 * ∑ i : Fin n, avg (fun x => B x i) = ((n : ℝ) + 1) * dirE g := by
        unfold dirE; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hf := avg_flip i (fun x => B x i)
        have ha : avg (fun x => B x i) + avg (fun x => B (Function.update x i (!(x i))) i) =
            avg (fun x => ((n : ℝ) + 1) * di g i x ^ 2) := by
          rw [← avg_add]; exact congrArg avg (funext fun x => hB_pair x i)
        rw [hf, avg_const_mul] at ha; linarith
      linarith
    have hfh_eq : ∀ S, fh g S = S_wpc_entropy_influence_conjecture.fourier f S := fun _ => rfl
    have hI_nn : 0 ≤ dirE g := Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hgran : ∑ S : Finset (Fin n),
        (if S = ∅ then 0 else (S.card : ℝ) * phi (S_wpc_entropy_influence_conjecture.fourier f S)) ≤
        2 * ((n : ℝ) - 1) * Real.log 2 * dirE g := by
      rw [dirE_eq_sum_card, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [hfh_eq S]
      by_cases hS : S = ∅
      · subst hS; simp
      · rw [if_neg hS]
        by_cases hfz : S_wpc_entropy_influence_conjecture.fourier f S = 0
        · rw [hfz, phi_zero]; simp
        · rw [phi_eq]
          have hg := bool_fourier_granularity hn f S hfz
          have hnn : 0 ≤ (S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
          have hm := mul_le_mul_of_nonneg_left hg hnn
          linarith
    rw [avg_lap_sq_eq] at hL2_ge
    simp_rw [hfh_eq] at hL2_ge
    have hcoef : 2 * ((n : ℝ) - 1) * Real.log 2 ≤ (4 * Real.log 2) * (((n : ℝ) + 1) / 2) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef hI_nn
    have h2 := mul_le_mul_of_nonneg_left hL2_ge (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
    linarith [hgran, h1, h2]

theorem r21_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R21.H1 :=
  ⟨thm1_harmonic, thm2_deg2, thm3_prod_tensor, thm4_sym_bool⟩

end OMA.FEIR21H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R21.H1 :=
  OMA.FEIR21H1.r21_h1_proof
