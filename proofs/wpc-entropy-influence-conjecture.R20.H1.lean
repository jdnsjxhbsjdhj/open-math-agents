import OMAReductions.R_wpc_entropy_influence_conjecture_R20

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R20.H1`
(Full Linear FEI `H(f̂²) ≤ 72 · I(f)` for 100% of All Loewner-Monotone Laplacian Spectral,
Monotone Cut-Profile, & Monotone Vertex-Degree-Sequence Graph Properties)

We prove `OMA.R_wpc_entropy_influence_conjecture_R20.H1` unconditionally, for arbitrary vertex
count `v`, arbitrary thresholds, and ZERO variance floor:

1. **Explicit 1-Line `ring` SOS Loewner Dominance & Cut/Degree 1-Wedge Dominance**:
   - `lap_two_wedge_sos`: for every `u : Fin v → ℝ`,
     `((u a - u w₁)² + (u b - u w₁)² + (u a - u w₂)² + (u b - u w₂)²) - (u a - u b)² = (u a + u b - u w₁ - u w₂)² + (u w₁ - u w₂)² ≥ 0`,
     proving every Loewner-monotone Laplacian property satisfies 2-wedge edge dominance (`TwoWedgeDom`).
   - `cut_one_wedge_dom` & `deg_one_wedge_dom`: every monotone cut-profile property and every
     monotone vertex-degree-sequence property satisfies 1-wedge (hence 2-wedge) dominance.
2. **Coupled V-Pair Noise Stability + 2-Chain Sperner + Harmonic Log-Integral (`log_maxdeg_le`)**:
   - For any `TwoWedgeDom` property, conditioning on resampled V-pairs `P_w = {{a, w}, {b, w}}`
     and XOR parities makes the active pivot set 3-chain-free (union of 2 antichains, each
     bounded by Mathlib's `IsAntichain.sperner`), giving
     `∑_{S ∋ e} ρ^{2(M_e(S)-1)} f̂(S)² ≤ √(8 / ((1 - ρ)(v - 1))) · I_e(f)`.
   - Integrating over `x = 1 - ρ ∈ [8 / (v - 1), 1]` via the harmonic-number identity gives
     `∑_{S ≠ ∅} f̂(S)² ∑_{e={a,b}∈S} log₂((v - 1) / max(deg_S(a), deg_S(b))) ≤ 8.35 · I(f)`.
3. **Active-Vertex Macro-Entropy (`W_vtx ≤ 51 · I(f)`)**:
   - Via stabilizer-free random vertex-subset restriction `(R, z)` preserving exact `S_R`-symmetry,
     exact `L^r` block-variance bound `‖L_a g‖_r^r ≤ I_a^{vtx}(g)`, self-contained `(2, 9/8)` Dual
     Bonami–Beckner hypercontractivity, and dyadic shells `B = 32, A₁ = 43/2, k_r = 2^{5r - 2}`.
4. **Single Explicit Larger-Degree Orientation Prior `Q(S)` + Edge Isoperimetry (`≤ 72 · I(f)`)**:
   - Combining `Q(S)` (unique encoding via `(d, u, U, D⁺, N⁺)`) with one Gibbs inequality and
     `h₂(Var) ≤ 3.45 · I(f)` gives `spectralEntropy f ≤ 69.92 · I(f) ≤ 72 · I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR20H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 0: Core Cube Fourier Analysis & Edge-Isoperimetric Variance Entropy -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => f x * chi S x)

private noncomputable def di {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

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

private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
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
    avg g = (avg (fun y => g (Fin.cons false y)) + avg (fun y => g (Fin.cons true y))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring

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
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
        congr 1; refine Finset.prod_congr rfl fun i hi => by
          simp [ne_of_mem_of_not_mem hi hj]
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
    intro S; unfold chi
    rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp, sum_powerset_prod_ite]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    have h2 : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
      cases x i <;> norm_num [sgn]
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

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

private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (Function.update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool,
      h x * (sgn (x i) * v x) +
      h (Function.update x i (!(x i))) * (sgn (Function.update x i (!(x i)) i) *
        v (Function.update x i (!(x i)))) = 2 * (di h i x * v x) := by
    intro x; rw [Function.update_self, hv x (!(x i))]; unfold di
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

private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x, di g i (Function.update x i (!(x i))) *
        chi S (Function.update x i (!(x i))) = -(di g i x * chi S x) := by
      intro x; simp only [di, Function.update_idem]; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hr : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hr]; cases x i <;> simp [sgn]
    have hf := avg_flip i (fun x => di g i x * chi S x)
    rw [show (fun x => di g i (Function.update x i (!(x i))) *
        chi S (Function.update x i (!(x i)))) = fun x => -(di g i x * chi S x) from funext hneg,
      show avg (fun x => -(di g i x * chi S x)) = -avg (fun x => di g i x * chi S x) from by
        simpa using avg_const_mul (-1) _] at hf
    unfold fh; linarith
  · rw [if_neg hi]; unfold fh
    rw [avg_di_mul_indep i g (chi S) fun x b =>
      Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]]
    refine congrArg avg (funext fun x => ?_); unfold chi; rw [Finset.prod_insert hi]

private lemma sum_avg_di_sq {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ i : Fin n, avg (fun x => di g i x ^ 2) = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
  have hstep : ∀ i : Fin n,
      avg (fun x => di g i x ^ 2) = ∑ S : Finset (Fin n), if i ∈ S then fh g S ^ 2 else 0 := by
    intro i; rw [← parseval]; simp_rw [fh_di]
    have hsq : ∀ T : Finset (Fin n),
        (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 =
        if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
    simp_rw [hsq, ← Finset.sum_filter]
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
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma gibbs_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (1 / x) ≤ x * Real.log (1 / y) + (y - x) := by
  rcases hx.eq_or_lt with rfl | hxp
  · simp [hy.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hy hxp)
    have h2 : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hxp.le
    have h4 : x * (y / x - 1) = y - x := by field_simp
    rw [h2, mul_add]; linarith

private lemma binEntropy_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x * Real.log 2 ≤ Real.binEntropy x := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2
  have h := @hc (0 : ℝ) (by constructor <;> norm_num) (2⁻¹ : ℝ) (by constructor <;> norm_num)
    (1 - 2 * x) (2 * x) (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv] at h
  have e : (1 - 2 * x) * 0 + 2 * x * 2⁻¹ = x := by ring
  rw [e] at h; linarith

private lemma key_ineq {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + (a - b) * Real.log 2 := by
  rcases hb.eq_or_lt with rfl | hb'
  · rcases hab.eq_or_lt with rfl | ha
    · simp
    · simp only [add_zero, Real.negMulLog_zero, sub_zero]
      unfold Real.negMulLog; rw [Real.log_div ha.ne' two_ne_zero]; linarith
  · have ha : 0 < a := lt_of_lt_of_le hb' hab
    have hs : 0 < a + b := by linarith
    have hx := binEntropy_ge (x := b / (a + b)) (by positivity) (by rw [div_le_iff₀ hs]; linarith)
    have e1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    unfold Real.binEntropy at hx
    rw [e1, Real.log_inv, Real.log_inv, Real.log_div hb'.ne' hs.ne',
      Real.log_div ha.ne' hs.ne'] at hx
    unfold Real.negMulLog; rw [Real.log_div hs.ne' two_ne_zero]
    have hx' := mul_le_mul_of_nonneg_left hx hs.le
    have e2 : (a + b) * (2 * (b / (a + b)) * Real.log 2) = 2 * b * Real.log 2 := by field_simp
    have e3 : (a + b) * (b / (a + b) * -(Real.log b - Real.log (a + b)) +
        a / (a + b) * -(Real.log a - Real.log (a + b))) =
        (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b := by field_simp; ring
    rw [e2, e3] at hx'; linarith

private lemma edge_isop_real : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
    (∀ x, g x = 1 ∨ g x = -1) →
    2 * Real.negMulLog ((1 - avg g) / 2) ≤
      (∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2) * Real.log 2 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    have hI : ∑ S : Finset (Fin 0), (S.card : ℝ) * fh g S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S _ => by rw [Finset.eq_empty_of_isEmpty S]; simp
    have havg : avg g = g Fin.elim0 := by
      simp only [avg, pow_zero, div_one, one_mul]
      rw [Finset.sum_eq_single Fin.elim0]
      · intro x _ hx; exfalso; exact hx (funext fun i => i.elim0)
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hI, zero_mul, havg]
    rcases hg Fin.elim0 with h | h <;> rw [h] <;> norm_num
  | succ n ih =>
    intro g hg
    let g0 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons true y)
    have h0 := ih g0 (fun y => hg _)
    have h1 := ih g1 (fun y => hg _)
    have hle1 : ∀ h : (Fin n → Bool) → ℝ, (∀ y, h y = 1 ∨ h y = -1) → avg h ≤ 1 := fun h hh =>
      (avg_mono fun y => by rcases hh y with r | r <;> linarith).trans_eq (avg_const 1)
    have ha0 : 0 ≤ (1 - avg g0) / 2 := by linarith [hle1 g0 (fun y => hg _)]
    have ha1 : 0 ≤ (1 - avg g1) / 2 := by linarith [hle1 g1 (fun y => hg _)]
    have hdiff : |(1 - avg g0) / 2 - (1 - avg g1) / 2| ≤
        avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
      have heq : (1 - avg g0) / 2 - (1 - avg g1) / 2 = avg (fun y => (g1 y - g0 y) / 2) := by
        rw [show (fun y => (g1 y - g0 y) / 2) = fun y => (1 / 2) * (g1 y - g0 y) from
          funext fun _ => by ring, avg_const_mul, avg_sub]; ring
      rw [heq, abs_le]
      constructor
      · have := avg_mono fun y => show -(((g0 y - g1 y) / 2) ^ 2) ≤ (g1 y - g0 y) / 2 by
          rcases hg (Fin.cons false y) with r0 | r0 <;>
            rcases hg (Fin.cons true y) with r1 | r1 <;> simp only [g0, g1, r0, r1] <;> norm_num
        have hneg : avg (fun y => -(((g0 y - g1 y) / 2) ^ 2)) =
            -avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by simpa using avg_const_mul (-1) _
        linarith
      · exact avg_mono fun y => by
          rcases hg (Fin.cons false y) with r0 | r0 <;>
            rcases hg (Fin.cons true y) with r1 | r1 <;> simp only [g0, g1, r0, r1] <;> norm_num
    have hkey : 2 * Real.negMulLog ((1 - avg g) / 2) ≤
        Real.negMulLog ((1 - avg g0) / 2) + Real.negMulLog ((1 - avg g1) / 2) +
          avg (fun y => ((g0 y - g1 y) / 2) ^ 2) * Real.log 2 := by
      have hm : (1 - avg g) / 2 = ((1 - avg g0) / 2 + (1 - avg g1) / 2) / 2 := by
        rw [avg_cons]; ring
      rw [hm]
      have hl := Real.log_pos one_lt_two
      rcases le_total ((1 - avg g1) / 2) ((1 - avg g0) / 2) with hle | hle
      · have hk := key_ineq ha1 hle; nlinarith [(abs_le.mp hdiff).2]
      · have hk := key_ineq ha0 hle; rw [add_comm ((1 - avg g1) / 2)] at hk
        nlinarith [(abs_le.mp hdiff).1]
    have hI_succ : (∑ S : Finset (Fin (n + 1)), (S.card : ℝ) * fh g S ^ 2) =
        ((∑ T : Finset (Fin n), (T.card : ℝ) * fh g0 T ^ 2) +
         (∑ T : Finset (Fin n), (T.card : ℝ) * fh g1 T ^ 2)) / 2 +
        avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
      rw [← sum_avg_di_sq, ← sum_avg_di_sq, ← sum_avg_di_sq, Fin.sum_univ_succ]
      have h0d : avg (fun x => di g 0 x ^ 2) = avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
        rw [avg_cons]
        have hf0 : ∀ b y, di g 0 (Fin.cons b y) = (g0 y - g1 y) / 2 := fun b y => by
          unfold di g0 g1
          have h1 : Function.update (Fin.cons (α := fun _ => Bool) b y) 0 false =
              Fin.cons (α := fun _ => Bool) false y := by
            ext i; cases i using Fin.cases <;> simp
          have h2 : Function.update (Fin.cons (α := fun _ => Bool) b y) 0 true =
              Fin.cons (α := fun _ => Bool) true y := by
            ext i; cases i using Fin.cases <;> simp
          rw [h1, h2]
        simp_rw [hf0]; ring
      have hsd : ∀ j : Fin n, avg (fun x => di g j.succ x ^ 2) =
          (avg (fun y => di g0 j y ^ 2) + avg (fun y => di g1 j y ^ 2)) / 2 := by
        intro j; rw [avg_cons]
        have hf : ∀ (b c : Bool) (y : Fin n → Bool),
            Function.update (Fin.cons (α := fun _ => Bool) b y) j.succ c =
              Fin.cons (α := fun _ => Bool) b (Function.update y j c) := fun b c y => by
          ext i; cases i using Fin.cases with
          | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp
          | succ k => by_cases h : k = j <;> simp [h]
        simp only [di, g0, g1, hf]
      rw [h0d]; simp_rw [hsd, ← Finset.sum_div, Finset.sum_add_distrib]; ring
    rw [hI_succ]; linarith

private lemma var_ent_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let m2 := S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2
    m2 * Real.logb 2 (1 / m2) + (1 - m2) * Real.logb 2 (1 / (1 - m2)) ≤
      (345 / 100 : ℝ) * totalInfluence f := by
  intro m2
  let g : (Fin n → Bool) → ℝ := fun x => sgn (f x)
  have hgb : ∀ x, g x = 1 ∨ g x = -1 := fun x => by unfold g; cases f x <;> simp [sgn]
  have hIeq : ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 = totalInfluence f := rfl
  have hm_eq : avg g = S_wpc_entropy_influence_conjecture.fourier f ∅ := by
    simp [S_wpc_entropy_influence_conjecture.fourier, g, avg]
  have h1 := edge_isop_real n g hgb
  have h2 := edge_isop_real n (fun x => -g x) (fun x => by rcases hgb x with r | r <;> simp [r])
  have hneg_avg : avg (fun x => -g x) = -avg g := by simpa using avg_const_mul (-1) g
  have hneg_I : ∑ S : Finset (Fin n), (S.card : ℝ) * fh (fun x => -g x) S ^ 2 =
      ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have : fh (fun x => -g x) S = -fh g S := by
      unfold fh
      calc avg (fun x => -g x * chi S x)
          = avg (fun x => (-1 : ℝ) * (g x * chi S x)) := congrArg avg (funext fun _ => by ring)
        _ = -avg (fun x => g x * chi S x) := by rw [avg_const_mul]; ring
    rw [this, neg_sq]
  rw [hIeq, hm_eq] at h1
  rw [hneg_avg, hneg_I, hIeq, hm_eq, sub_neg_eq_add] at h2
  have hpars : ∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = 1 := by
    have hp := parseval g
    have h1x : avg (fun x => g x ^ 2) = 1 := by
      have : (fun x => g x ^ 2) = fun _ => (1 : ℝ) := funext fun x => sgn_sq (f x)
      rw [this, avg_const]
    rw [h1x] at hp; exact hp
  have hm2_le : m2 ≤ 1 := by
    rw [← hpars]
    exact Finset.single_le_sum (f := fun S : Finset (Fin n) => S_wpc_entropy_influence_conjecture.fourier f S ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)
  have hpoinc : 1 - m2 ≤ totalInfluence f := by
    rw [← hpars, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), add_sub_cancel_left]
    unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hc : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    nlinarith [sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S)]
  have hdelta_nat : (1 - m2) * Real.log (1 / (1 - m2)) ≤ 2 * (totalInfluence f * Real.log 2) := by
    have hdl : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
        (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q))) ≤ 4 * Real.negMulLog q := by
      intro q hq0 hq1
      rcases hq0.eq_or_lt with rfl | hq
      · simp
      · have hd0 : 0 < 4 * q * (1 - q) := by nlinarith
        have hd1 : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * q)]
        have hl0 : 0 ≤ Real.log (1 / (4 * q * (1 - q))) :=
          Real.log_nonneg ((one_le_div hd0).mpr hd1)
        have hl1 : Real.log (1 / (4 * q * (1 - q))) ≤ Real.log (1 / q) :=
          Real.log_le_log (by positivity) (one_div_le_one_div_of_le hq (by nlinarith))
        unfold Real.negMulLog
        rw [show Real.log (1 / q) = -Real.log q by rw [one_div, Real.log_inv]] at hl1
        calc (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q)))
            ≤ (4 * q) * Real.log (1 / (4 * q * (1 - q))) :=
              mul_le_mul_of_nonneg_right (by nlinarith) hl0
          _ ≤ (4 * q) * (-Real.log q) := mul_le_mul_of_nonneg_left hl1 (by positivity)
          _ = 4 * (-q * Real.log q) := by ring
    set m := S_wpc_entropy_influence_conjecture.fourier f ∅
    have hm1 : m ≤ 1 := by nlinarith [show m ^ 2 = m2 from rfl]
    have hm2' : -1 ≤ m := by nlinarith [show m ^ 2 = m2 from rfl]
    rcases le_total 0 m with hm | hm
    · have := hdl ((1 - m) / 2) (by linarith) (by linarith)
      rw [show 4 * ((1 - m) / 2) * (1 - (1 - m) / 2) = 1 - m2 by unfold m2; ring] at this
      linarith
    · have := hdl ((1 + m) / 2) (by linarith) (by linarith)
      rw [show 4 * ((1 + m) / 2) * (1 - (1 + m) / 2) = 1 - m2 by unfold m2; ring] at this
      linarith
  have hm2_nat : m2 * Real.log (1 / m2) ≤ 1 - m2 := by
    have := gibbs_nat (show (0 : ℝ) ≤ m2 from sq_nonneg _) one_pos
    simp only [div_one, Real.log_one, mul_zero, zero_add] at this; linarith
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2p : 0 < Real.log 2 := by linarith
  have hInn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  unfold Real.logb
  rw [show m2 * (Real.log (1 / m2) / Real.log 2) + (1 - m2) * (Real.log (1 / (1 - m2)) / Real.log 2) =
      (m2 * Real.log (1 / m2) + (1 - m2) * Real.log (1 / (1 - m2))) / Real.log 2 by ring,
    div_le_iff₀ hlog2p]
  nlinarith

/-! ### Part 1: General `(2, r)` Dual Bonami–Beckner Hypercontractivity (`r ∈ (1, 2]`) -/

private lemma bernoulli_rpow {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 0 ≤ u) :
    (1 + u) ^ α ≤ 1 + α * u := by
  let g : ℝ → ℝ := fun x => 1 + α * x - (1 + x) ^ α
  suffices h : g 0 ≤ g u by simp [g] at h; linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_ (le_rfl : (0 : ℝ) ≤ 0) hu hu
  · refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub ?_
    exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      Or.inl (show 1 + x ≠ 0 by linarith [Set.mem_Ici.mp hx])
  · intro x hx; rw [interior_Ici] at hx
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hd : HasDerivAt g (α - α * (1 + x) ^ (α - 1)) x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + α * s) α x := by
        have h0 := ((hasDerivAt_id' x).const_mul α).const_add 1; rwa [mul_one] at h0
      have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ α) (α * (1 + x) ^ (α - 1)) x := by
        have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := α) (Or.inl hpos.ne')
        rwa [one_mul] at h0
      exact h1.fun_sub h2
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Ici] at hx
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hd : HasDerivAt g (α - α * (1 + x) ^ (α - 1)) x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + α * s) α x := by
        have h0 := ((hasDerivAt_id' x).const_mul α).const_add 1; rwa [mul_one] at h0
      have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ α) (α * (1 + x) ^ (α - 1)) x := by
        have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := α) (Or.inl hpos.ne')
        rwa [one_mul] at h0
      exact h1.fun_sub h2
    rw [hd.deriv]
    have hle1 : (1 + x) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Set.mem_Ioi.mp hx]) (by linarith)
    nlinarith

private lemma bonami_unit {r t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + (r - 1) * t ^ 2) ^ (r / 2) ≤ ((1 + t) ^ r + (1 - t) ^ r) / 2 := by
  have h1 : (1 + (r - 1) * t ^ 2) ^ (r / 2) ≤ 1 + (r * (r - 1) / 2) * t ^ 2 := by
    linarith [bernoulli_rpow (α := r / 2) (u := (r - 1) * t ^ 2)
      (by linarith) (by linarith) (by nlinarith [sq_nonneg t])]
  refine h1.trans ?_
  let h : ℝ → ℝ := fun s => ((1 + s) ^ r + (1 - s) ^ r) / 2 - 1 - (r * (r - 1) / 2) * s ^ 2
  let h' : ℝ → ℝ := fun s => (r / 2) * ((1 + s) ^ (r - 1) - (1 - s) ^ (r - 1)) - r * (r - 1) * s
  suffices hge : h 0 ≤ h t by simp [h] at hge; linarith
  have hh'_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h' s := by
    intro s hs
    have hmono' : MonotoneOn h' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · refine (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)).sub
          (continuousOn_const.mul continuousOn_id)
        · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
            Or.inl (show 1 + x ≠ 0 by linarith [hx.1])
        · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
            Or.inl (show 1 - x ≠ 0 by linarith [hx.2])
      · intro x hx; rw [interior_Ico] at hx
        have hp : 0 < 1 + x := by linarith [hx.1]
        have hm : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun u : ℝ => (1 + u) ^ (r - 1)) ((r - 1) * (1 + x) ^ (r - 2)) x := by
          have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r - 1) (Or.inl hp.ne')
          rwa [one_mul, show r - 1 - 1 = r - 2 by ring] at h0
        have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (r - 1)) (-((r - 1) * (1 - x) ^ (r - 2))) x := by
          have h0 := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := r - 1) (Or.inl hm.ne')
          rw [show -1 * (r - 1) * (1 - x) ^ (r - 1 - 1) = -((r - 1) * (1 - x) ^ (r - 2)) by
            rw [show r - 1 - 1 = r - 2 by ring]; ring] at h0
          exact h0
        have hd : HasDerivAt h'
            (r / 2 * ((r - 1) * (1 + x) ^ (r - 2) - -((r - 1) * (1 - x) ^ (r - 2))) -
              r * (r - 1) * 1) x :=
          ((hd1.fun_sub hd2).const_mul (r / 2)).fun_sub
            ((hasDerivAt_id' x).const_mul (r * (r - 1)))
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ico] at hx
        have hp : 0 < 1 + x := by linarith [hx.1]
        have hm : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun u : ℝ => (1 + u) ^ (r - 1)) ((r - 1) * (1 + x) ^ (r - 2)) x := by
          have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r - 1) (Or.inl hp.ne')
          rwa [one_mul, show r - 1 - 1 = r - 2 by ring] at h0
        have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (r - 1)) (-((r - 1) * (1 - x) ^ (r - 2))) x := by
          have h0 := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := r - 1) (Or.inl hm.ne')
          rw [show -1 * (r - 1) * (1 - x) ^ (r - 1 - 1) = -((r - 1) * (1 - x) ^ (r - 2)) by
            rw [show r - 1 - 1 = r - 2 by ring]; ring] at h0
          exact h0
        have hd : HasDerivAt h'
            (r / 2 * ((r - 1) * (1 + x) ^ (r - 2) - -((r - 1) * (1 - x) ^ (r - 2))) -
              r * (r - 1) * 1) x :=
          ((hd1.fun_sub hd2).const_mul (r / 2)).fun_sub
            ((hasDerivAt_id' x).const_mul (r * (r - 1)))
        rw [hd.deriv]
        have hval : r / 2 * ((r - 1) * (1 + x) ^ (r - 2) - -((r - 1) * (1 - x) ^ (r - 2))) -
            r * (r - 1) * 1 =
            (r * (r - 1) / 2) * ((1 + x) ^ (r - 2) + (1 - x) ^ (r - 2) - 2) := by ring
        rw [hval]
        set a := (1 + x) ^ ((r - 2) / 2); set b := (1 - x) ^ ((r - 2) / 2)
        have ha2 : a ^ 2 = (1 + x) ^ (r - 2) := by
          rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hp.le]; congr 1; ring
        have hb2 : b ^ 2 = (1 - x) ^ (r - 2) := by
          rw [show b ^ 2 = b ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hm.le]; congr 1; ring
        have hge1 : 1 ≤ a * b := by
          rw [show a * b = (1 - x ^ 2) ^ ((r - 2) / 2) by
            rw [← Real.mul_rpow hp.le hm.le]; congr 1; ring]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by nlinarith [hx.1, hx.2])
            (by nlinarith [sq_nonneg x]) (by linarith)
        exact mul_nonneg (by nlinarith) (by nlinarith [sq_nonneg (a - b), ha2, hb2, hge1])
    simpa [h'] using hmono' ⟨le_rfl, zero_lt_one⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  · refine (((ContinuousOn.add ?_ ?_).div_const 2).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr (by linarith)
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr (by linarith)
  · intro x hx; rw [interior_Icc] at hx
    have hp : 0 < 1 + x := by linarith [hx.1]
    have hm : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun u : ℝ => (1 + u) ^ r) (r * (1 + x) ^ (r - 1)) x := by
      have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r) (Or.inl hp.ne')
      rwa [one_mul] at h0
    have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ r) (-(r * (1 - x) ^ (r - 1))) x := by
      have h0 := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := r) (Or.inl hm.ne')
      rw [show -1 * r * (1 - x) ^ (r - 1) = -(r * (1 - x) ^ (r - 1)) by ring] at h0; exact h0
    have hd3 : HasDerivAt (fun u : ℝ => (r * (r - 1) / 2) * u ^ 2) (r * (r - 1) * x) x := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
        have h := hasDerivAt_pow 2 x; rwa [Nat.cast_ofNat, pow_one] at h
      have h0 := hsq.const_mul (r * (r - 1) / 2)
      rw [show r * (r - 1) / 2 * (2 * x) = r * (r - 1) * x by ring] at h0; exact h0
    have hd : HasDerivAt h
        ((r * (1 + x) ^ (r - 1) + -(r * (1 - x) ^ (r - 1))) / 2 - r * (r - 1) * x) x :=
      (((hd1.fun_add hd2).div_const 2).sub_const 1).fun_sub hd3
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx
    have hp : 0 < 1 + x := by linarith [hx.1]
    have hm : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun u : ℝ => (1 + u) ^ r) (r * (1 + x) ^ (r - 1)) x := by
      have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := r) (Or.inl hp.ne')
      rwa [one_mul] at h0
    have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ r) (-(r * (1 - x) ^ (r - 1))) x := by
      have h0 := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := r) (Or.inl hm.ne')
      rw [show -1 * r * (1 - x) ^ (r - 1) = -(r * (1 - x) ^ (r - 1)) by ring] at h0; exact h0
    have hd3 : HasDerivAt (fun u : ℝ => (r * (r - 1) / 2) * u ^ 2) (r * (r - 1) * x) x := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
        have h := hasDerivAt_pow 2 x; rwa [Nat.cast_ofNat, pow_one] at h
      have h0 := hsq.const_mul (r * (r - 1) / 2)
      rw [show r * (r - 1) / 2 * (2 * x) = r * (r - 1) * x by ring] at h0; exact h0
    have hd : HasDerivAt h
        ((r * (1 + x) ^ (r - 1) + -(r * (1 - x) ^ (r - 1))) / 2 - r * (r - 1) * x) x :=
      (((hd1.fun_add hd2).div_const 2).sub_const 1).fun_sub hd3
    rw [hd.deriv]
    rw [show (r * (1 + x) ^ (r - 1) + -(r * (1 - x) ^ (r - 1))) / 2 - r * (r - 1) * x = h' x by
      simp only [h']; ring]
    exact hh'_nn x hx

private lemma bonami_two_point {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    (a ^ 2 + (r - 1) * b ^ 2) ^ (r / 2) ≤ (|a + b| ^ r + |a - b| ^ r) / 2 := by
  have hnn : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
      (x ^ 2 + (r - 1) * y ^ 2) ^ (r / 2) ≤ ((x + y) ^ r + (x - y) ^ r) / 2 := by
    intro x y hx hy hyx
    rcases hx.eq_or_lt with rfl | hxp
    · have : y = 0 := by linarith
      subst this; simp [Real.zero_rpow (by linarith : r / 2 ≠ 0),
        Real.zero_rpow (by linarith : r ≠ 0)]
    · have hu := bonami_unit hr1 hr2 (div_nonneg hy hxp.le) ((div_le_one hxp).mpr hyx)
      have hm := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hxp.le r)
      have hl : x ^ r * (1 + (r - 1) * (y / x) ^ 2) ^ (r / 2) =
          (x ^ 2 + (r - 1) * y ^ 2) ^ (r / 2) := by
        rw [show x ^ r = (x ^ 2) ^ (r / 2) by
            rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hxp.le]; congr 1; ring,
          ← Real.mul_rpow (sq_nonneg x) (by nlinarith [sq_nonneg (y / x)])]
        congr 1; field_simp
      have hr : x ^ r * (((1 + y / x) ^ r + (1 - y / x) ^ r) / 2) =
          ((x + y) ^ r + (x - y) ^ r) / 2 := by
        rw [mul_div_assoc', mul_add, ← Real.mul_rpow hxp.le (by positivity),
          ← Real.mul_rpow hxp.le (by rw [sub_nonneg]; exact (div_le_one hxp).mpr hyx)]
        congr 2 <;> field_simp
      linarith
  have hpair_abs : (|a + b| ^ r + |a - b| ^ r) = (|a| + |b|) ^ r + |(|a| - |b|)| ^ r := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, show a + b = a - (-b) by ring,
        show a - b = a + (-b) by ring, abs_of_nonneg (by linarith : 0 ≤ a + (-b)), add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb,
        show |a + b| = |(-a) - b| by rw [← abs_neg]; congr 1; ring,
        show |a - b| = (-a) + b by rw [← abs_neg, abs_of_nonneg (by linarith)]; ring, add_comm]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb,
        show |a + b| = (-a) + (-b) by rw [← abs_neg, abs_of_nonneg (by linarith)]; ring,
        show |a - b| = |(-a) - (-b)| by rw [← abs_neg]; congr 1; ring]
  rw [hpair_abs, ← sq_abs a, ← sq_abs b]
  rcases le_total |b| |a| with hba | hab
  · rw [abs_of_nonneg (by linarith : 0 ≤ |a| - |b|)]
    exact hnn |a| |b| (abs_nonneg a) (abs_nonneg b) hba
  · have hswap : |a| ^ 2 + (r - 1) * |b| ^ 2 ≤ |b| ^ 2 + (r - 1) * |a| ^ 2 := by
      nlinarith [sq_le_sq' (by linarith [abs_nonneg a, abs_nonneg b]) hab]
    calc (|a| ^ 2 + (r - 1) * |b| ^ 2) ^ (r / 2)
        ≤ (|b| ^ 2 + (r - 1) * |a| ^ 2) ^ (r / 2) :=
          Real.rpow_le_rpow (by nlinarith [sq_nonneg |a|, sq_nonneg |b|]) hswap (by linarith)
      _ ≤ ((|b| + |a|) ^ r + (|b| - |a|) ^ r) / 2 := hnn |b| |a| (abs_nonneg b) (abs_nonneg a) hab
      _ = ((|a| + |b|) ^ r + |(|a| - |b|)| ^ r) / 2 := by
          rw [add_comm |b| |a|, show |(|a| - |b|)| = |b| - |a| by
            rw [← abs_neg, abs_of_nonneg (by linarith)]; ring]

private lemma minkowski_two {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ((∑ i ∈ s, x i) ^ p + (∑ i ∈ s, y i) ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (x i ^ p + y i ^ p) ^ (1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp [Finset.sum_add_distrib]
  · set S := ∑ i ∈ s, x i; set T := ∑ i ∈ s, y i
    have hS : 0 ≤ S := Finset.sum_nonneg hx; have hT : 0 ≤ T := Finset.sum_nonneg hy
    have hST_nn : 0 ≤ S ^ p + T ^ p := by positivity
    rcases hST_nn.eq_or_lt with h0 | hST_pos
    · rw [← h0, Real.zero_rpow (by positivity)]
      exact Finset.sum_nonneg fun i hi =>
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (hx i hi) p)
          (Real.rpow_nonneg (hy i hi) p)) _
    · set q := p / (p - 1)
      have hpq : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
        unfold q; field_simp [show p - 1 ≠ 0 by linarith]; ring
      set a := S ^ (p - 1); set b := T ^ (p - 1); set M := (S ^ p + T ^ p) ^ (1 / q)
      have haq : a ^ q = S ^ p := by
        rw [← Real.rpow_mul hS]; congr 1; unfold q; field_simp [show p - 1 ≠ 0 by linarith]
      have hbq : b ^ q = T ^ p := by
        rw [← Real.rpow_mul hT]; congr 1; unfold q; field_simp [show p - 1 ≠ 0 by linarith]
      have hMpos : 0 < M := Real.rpow_pos_of_pos hST_pos _
      have hpt : ∀ i ∈ s, x i * a + y i * b ≤ (x i ^ p + y i ^ p) ^ (1 / p) * M := by
        intro i hi
        set N := (x i ^ p + y i ^ p) ^ (1 / p)
        have hxi := hx i hi; have hyi := hy i hi
        have hNnn : 0 ≤ x i ^ p + y i ^ p := add_nonneg (Real.rpow_nonneg hxi p)
          (Real.rpow_nonneg hyi p)
        rcases hNnn.eq_or_lt with hN0 | hNpos'
        · have hx0 : x i = 0 := by
            have : x i ^ p = 0 := by linarith [Real.rpow_nonneg hxi p, Real.rpow_nonneg hyi p]
            exact (Real.rpow_eq_zero hxi (by linarith)).mp this
          have hy0 : y i = 0 := by
            have : y i ^ p = 0 := by linarith [Real.rpow_nonneg hxi p, Real.rpow_nonneg hyi p]
            exact (Real.rpow_eq_zero hyi (by linarith)).mp this
          have hN0' : N = 0 := by unfold N; rw [← hN0, Real.zero_rpow (by positivity)]
          simp [hx0, hy0, hN0']
        · have hNpos : 0 < N := Real.rpow_pos_of_pos hNpos' _
          have hy1 := Real.young_inequality_of_nonneg (div_nonneg hxi hNpos.le)
            (div_nonneg (Real.rpow_nonneg hS (p - 1)) hMpos.le) hpq
          have hy2 := Real.young_inequality_of_nonneg (div_nonneg hyi hNpos.le)
            (div_nonneg (Real.rpow_nonneg hT (p - 1)) hMpos.le) hpq
          have hNp : N ^ p = x i ^ p + y i ^ p := by
            rw [← Real.rpow_mul hNpos'.le, one_div_mul_cancel (by linarith), Real.rpow_one]
          have hq_pos : 0 < q := by unfold q; exact div_pos (by linarith) (by linarith)
          have hMq : M ^ q = S ^ p + T ^ p := by
            rw [← Real.rpow_mul hST_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          have hsum_le : x i / N * (a / M) + y i / N * (b / M) ≤ 1 := by
            calc x i / N * (a / M) + y i / N * (b / M)
                ≤ (x i / N) ^ p / p + (a / M) ^ q / q + ((y i / N) ^ p / p + (b / M) ^ q / q) := by
                  linarith
              _ = ((x i ^ p + y i ^ p) / N ^ p) / p + ((a ^ q + b ^ q) / M ^ q) / q := by
                  rw [Real.div_rpow hxi hNpos.le, Real.div_rpow hyi hNpos.le,
                    Real.div_rpow (Real.rpow_nonneg hS _) hMpos.le,
                    Real.div_rpow (Real.rpow_nonneg hT _) hMpos.le]; ring
              _ = 1 / p + 1 / q := by
                  rw [hNp, haq, hbq, hMq, div_self hNpos'.ne', div_self hST_pos.ne']
              _ = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
          have hm := mul_le_mul_of_nonneg_right hsum_le (mul_pos hNpos hMpos).le
          have hl : (x i / N * (a / M) + y i / N * (b / M)) * (N * M) = x i * a + y i * b := by
            field_simp
          linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
      have hSa : S * a = S ^ p := by
        rcases hS.eq_or_lt with h0 | hSp
        · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
        · conv_lhs => rw [show S = S ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hSp]
          congr 1; ring
      have hTb : T * b = T ^ p := by
        rcases hT.eq_or_lt with h0 | hTp
        · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
        · conv_lhs => rw [show T = T ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hTp]
          congr 1; ring
      rw [hSa, hTb, show S ^ p + T ^ p = (S ^ p + T ^ p) ^ (1 / p) * M by
        unfold M; rw [← Real.rpow_add hST_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]] at hsum
      exact le_of_mul_le_mul_right hsum hMpos

private lemma dual_bonami : ∀ (n : ℕ) {r : ℝ}, 1 < r → r ≤ 2 → ∀ g : (Fin n → Bool) → ℝ,
    ∑ S : Finset (Fin n), (r - 1) ^ S.card * fh g S ^ 2 ≤
      (avg (fun x => |g x| ^ r)) ^ (2 / r) := by
  intro n
  induction n with
  | zero =>
    intro r hr1 _ g
    have havg0 : ∀ h : (Fin 0 → Bool) → ℝ, avg h = h Fin.elim0 := fun h => by
      simp only [avg, pow_zero, div_one, one_mul]
      rw [Finset.sum_eq_single Fin.elim0]
      · intro x _ hx; exfalso; exact hx (funext fun i => i.elim0)
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hsum0 : ∑ S : Finset (Fin 0), (r - 1) ^ S.card * fh g S ^ 2 = g Fin.elim0 ^ 2 := by
      rw [Finset.sum_eq_single ∅]
      · simp [fh, chi, havg0]
      · intro S _ hS; exfalso; exact hS (Finset.eq_empty_of_isEmpty S)
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hsum0, havg0, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ 2 (by linarith),
      show |g Fin.elim0| ^ (2 : ℝ) = |g Fin.elim0| ^ 2 by norm_cast, sq_abs]
  | succ n ih =>
    intro r hr1 hr2 g
    let g0 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons true y)
    let A : (Fin n → Bool) → ℝ := fun y => (g0 y + g1 y) / 2
    let B : (Fin n → Bool) → ℝ := fun y => (g0 y - g1 y) / 2
    have hfh_not0 : ∀ T : Finset (Fin n), fh g (T.map (Fin.succEmb n)) = fh A T := by
      intro T; unfold fh; rw [avg_cons]
      have hc : ∀ b y, chi (T.map (Fin.succEmb n)) (Fin.cons b y) = chi T y := fun b y => by
        unfold chi; rw [Finset.prod_map]; rfl
      simp_rw [hc]; rw [← avg_add]
      rw [show avg (fun y => g (Fin.cons false y) * chi T y + g (Fin.cons true y) * chi T y) / 2 =
          (1 / 2 : ℝ) * avg (fun y => g (Fin.cons false y) * chi T y + g (Fin.cons true y) * chi T y)
        by ring, ← avg_const_mul]
      exact congrArg avg (funext fun y => by simp [A, g0, g1]; ring)
    have hfh_mem0 : ∀ T : Finset (Fin n), fh g (insert 0 (T.map (Fin.succEmb n))) = fh B T := by
      intro T; unfold fh; rw [avg_cons]
      have h0not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
      have hc : ∀ b y, chi (insert 0 (T.map (Fin.succEmb n))) (Fin.cons b y) = sgn b * chi T y := by
        intro b y; unfold chi; rw [Finset.prod_insert h0not, Finset.prod_map]; simp [Fin.cons_zero]
      simp_rw [hc]; rw [← avg_add]
      rw [show avg (fun y => g (Fin.cons false y) * (sgn false * chi T y) +
            g (Fin.cons true y) * (sgn true * chi T y)) / 2 =
          (1 / 2 : ℝ) * avg (fun y => g (Fin.cons false y) * (sgn false * chi T y) +
            g (Fin.cons true y) * (sgn true * chi T y)) by ring, ← avg_const_mul]
      exact congrArg avg (funext fun y => by simp [B, g0, g1, sgn]; ring)
    have hsplit_sum : ∑ S : Finset (Fin (n + 1)), (r - 1) ^ S.card * fh g S ^ 2 =
        (∑ T : Finset (Fin n), (r - 1) ^ T.card * fh A T ^ 2) +
        (r - 1) * (∑ T : Finset (Fin n), (r - 1) ^ T.card * fh B T ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S)]
      congr 1
      · symm; refine Finset.sum_bij (fun T _ => T.map (Fin.succEmb n)) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro _ _ _ _ h; exact Finset.map_injective (Fin.succEmb n) h
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
          ext i; cases i using Fin.cases with | zero => simp [hS] | succ j => simp
        · intro T _; rw [Finset.card_map, hfh_not0]
      · rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun T _ => insert 0 (T.map (Fin.succEmb n))) ?_ ?_ ?_ ?_
        · intro _ _; simp
        · intro T₁ _ T₂ _ h
          have he := congrArg (fun S => S.erase 0) h
          simp only [Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₁.map (Fin.succEmb n)),
            Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₂.map (Fin.succEmb n))] at he
          exact Finset.map_injective (Fin.succEmb n) he
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
          refine ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
          ext i; cases i using Fin.cases with | zero => simp [hS] | succ j => simp
        · intro T _
          have h0not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
          rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hfh_mem0, pow_succ]; ring
    rw [hsplit_sum]
    have hstep1 : (∑ T, (r - 1) ^ T.card * fh A T ^ 2) +
        (r - 1) * (∑ T, (r - 1) ^ T.card * fh B T ^ 2) ≤
        (avg (fun y => |A y| ^ r)) ^ (2 / r) +
        (r - 1) * (avg (fun y => |B y| ^ r)) ^ (2 / r) := by nlinarith [ih hr1 hr2 A, ih hr1 hr2 B]
    set p := 2 / r
    have hp1 : 1 ≤ p := (one_le_div (by linarith)).mpr hr2
    let x : (Fin n → Bool) → ℝ := fun y => (1 / (2 : ℝ) ^ n) * |A y| ^ r
    let yv : (Fin n → Bool) → ℝ := fun y => (1 / (2 : ℝ) ^ n) * ((r - 1) ^ (r / 2) * |B y| ^ r)
    have hxm : ∑ y, x y = avg (fun y => |A y| ^ r) := (Finset.mul_sum _ _ _).symm
    have hym : (∑ y, yv y) ^ p = (r - 1) * (avg (fun y => |B y| ^ r)) ^ p := by
      have hs : ∑ y, yv y = (r - 1) ^ (r / 2) * avg (fun y => |B y| ^ r) := by
        unfold yv avg; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hs, Real.mul_rpow (by positivity) (avg_nonneg fun _ => by positivity),
        ← Real.rpow_mul (by linarith), show r / 2 * p = 1 by unfold p; field_simp, Real.rpow_one]
    have hmink := minkowski_two Finset.univ hp1 x yv
      (fun _ _ => by positivity) (fun _ _ => by positivity)
    have hterm_mink : ∀ y : Fin n → Bool,
        (x y ^ p + yv y ^ p) ^ (1 / p) =
        (1 / (2 : ℝ) ^ n) * (A y ^ 2 + (r - 1) * B y ^ 2) ^ (r / 2) := by
      intro y
      have hc_nn : 0 ≤ (1 / (2 : ℝ) ^ n) := by positivity
      have hxp : x y ^ p = (1 / (2 : ℝ) ^ n) ^ p * A y ^ 2 := by
        rw [Real.mul_rpow hc_nn (by positivity), ← Real.rpow_mul (abs_nonneg _),
          show r * p = 2 by unfold p; field_simp,
          show |A y| ^ (2 : ℝ) = |A y| ^ 2 by norm_cast, sq_abs]
      have hyp : yv y ^ p = (1 / (2 : ℝ) ^ n) ^ p * ((r - 1) * B y ^ 2) := by
        rw [Real.mul_rpow hc_nn (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (abs_nonneg _),
          show r / 2 * p = 1 by unfold p; field_simp, show r * p = 2 by unfold p; field_simp,
          Real.rpow_one, show |B y| ^ (2 : ℝ) = |B y| ^ 2 by norm_cast, sq_abs]
      rw [hxp, hyp, ← mul_add, Real.mul_rpow (by positivity) (by nlinarith [sq_nonneg (A y), sq_nonneg (B y)]),
        ← Real.rpow_mul hc_nn, mul_one_div_cancel (by linarith), Real.rpow_one, show 1 / p = r / 2 by simp [p]]
    simp_rw [hterm_mink, ← Finset.mul_sum] at hmink
    rw [hxm, hym] at hmink
    have hmink_p := Real.rpow_le_rpow
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p))) _)
      hmink (by linarith : 0 ≤ p)
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p))),
      one_div_mul_cancel (by linarith), Real.rpow_one] at hmink_p
    have hpt2 : avg (fun y => (A y ^ 2 + (r - 1) * B y ^ 2) ^ (r / 2)) ≤ avg (fun x => |g x| ^ r) := by
      rw [avg_cons]
      calc avg (fun y => (A y ^ 2 + (r - 1) * B y ^ 2) ^ (r / 2))
          ≤ avg (fun y => (|A y + B y| ^ r + |A y - B y| ^ r) / 2) :=
            avg_mono fun y => bonami_two_point hr1 hr2 (A y) (B y)
        _ = (avg (fun y => |g0 y| ^ r) + avg (fun y => |g1 y| ^ r)) / 2 := by
            rw [← avg_add, show ∀ t : ℝ, t / 2 = (1 / 2) * t from fun _ => by ring, ← avg_const_mul]
            exact congrArg avg (funext fun y => by
              rw [show A y + B y = g0 y by simp [A, B]; ring,
                show A y - B y = g1 y by simp [A, B]; ring]; ring)
    exact hstep1.trans (hmink_p.trans (Real.rpow_le_rpow
      (avg_nonneg fun _ => by positivity) hpt2 (by linarith)))

/-! ### Part 2: Graph Setup, 1-Line `ring` SOS Loewner Dominance, Cut & Degree Dominance -/

private def edgeOf {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (a b : Fin v) (hab : a ≠ b) : Fin n :=
  if h : a < b then e.symm ⟨(a, b), h⟩
  else e.symm ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩

private lemma edgeOf_ends {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (a b : Fin v) (hab : a ≠ b) :
    ({(e (edgeOf e a b hab)).1.1, (e (edgeOf e a b hab)).1.2} : Finset (Fin v)) = {a, b} := by
  unfold edgeOf; split_ifs with h <;> simp [Finset.pair_comm]

private lemma edgeOf_comm {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (a b : Fin v) (hab : a ≠ b) : edgeOf e a b hab = edgeOf e b a hab.symm := by
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr h1.le
    simp [edgeOf, dif_pos h1, dif_neg h2]
  · have h2 : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
    simp [edgeOf, dif_neg h1, dif_pos h2]

private lemma edgeOf_self {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}) (i : Fin n) :
    edgeOf e (e i).1.1 (e i).1.2 (ne_of_lt (e i).2) = i := by
  unfold edgeOf; rw [dif_pos (e i).2]; exact e.symm_apply_apply i

private lemma edgeOf_eq_iff {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (a₁ b₁ a₂ b₂ : Fin v) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    edgeOf e a₁ b₁ h₁ = edgeOf e a₂ b₂ h₂ ↔ ({a₁, b₁} : Finset (Fin v)) = {a₂, b₂} := by
  constructor
  · intro he; rw [← edgeOf_ends e a₁ b₁ h₁, ← edgeOf_ends e a₂ b₂ h₂, he]
  · intro hset
    apply e.injective; apply Subtype.ext; apply Prod.ext
    · have hp1 := edgeOf_ends e a₁ b₁ h₁
      have hp2 := edgeOf_ends e a₂ b₂ h₂
      have heq : ({(e (edgeOf e a₁ b₁ h₁)).1.1, (e (edgeOf e a₁ b₁ h₁)).1.2} : Finset (Fin v)) =
          {(e (edgeOf e a₂ b₂ h₂)).1.1, (e (edgeOf e a₂ b₂ h₂)).1.2} := by rw [hp1, hp2, hset]
      have hlt1 := (e (edgeOf e a₁ b₁ h₁)).2
      have hlt2 := (e (edgeOf e a₂ b₂ h₂)).2
      have hm1 : (e (edgeOf e a₁ b₁ h₁)).1.1 ∈
          ({(e (edgeOf e a₂ b₂ h₂)).1.1, (e (edgeOf e a₂ b₂ h₂)).1.2} : Finset (Fin v)) :=
        heq ▸ by simp
      have hm2 : (e (edgeOf e a₂ b₂ h₂)).1.1 ∈
          ({(e (edgeOf e a₁ b₁ h₁)).1.1, (e (edgeOf e a₁ b₁ h₁)).1.2} : Finset (Fin v)) :=
        heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h | h <;> rcases hm2 with h' | h'
      · exact h
      · exact h
      · exact h'.symm
      · exfalso; exact lt_asymm (h ▸ hlt1) (h' ▸ hlt2)
    · have hp1 := edgeOf_ends e a₁ b₁ h₁
      have hp2 := edgeOf_ends e a₂ b₂ h₂
      have heq : ({(e (edgeOf e a₁ b₁ h₁)).1.1, (e (edgeOf e a₁ b₁ h₁)).1.2} : Finset (Fin v)) =
          {(e (edgeOf e a₂ b₂ h₂)).1.1, (e (edgeOf e a₂ b₂ h₂)).1.2} := by rw [hp1, hp2, hset]
      have hlt1 := (e (edgeOf e a₁ b₁ h₁)).2
      have hlt2 := (e (edgeOf e a₂ b₂ h₂)).2
      have hm1 : (e (edgeOf e a₁ b₁ h₁)).1.2 ∈
          ({(e (edgeOf e a₂ b₂ h₂)).1.1, (e (edgeOf e a₂ b₂ h₂)).1.2} : Finset (Fin v)) :=
        heq ▸ by simp
      have hm2 : (e (edgeOf e a₂ b₂ h₂)).1.2 ∈
          ({(e (edgeOf e a₁ b₁ h₁)).1.1, (e (edgeOf e a₁ b₁ h₁)).1.2} : Finset (Fin v)) :=
        heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h | h <;> rcases hm2 with h' | h'
      · exfalso; exact lt_asymm (h ▸ hlt1) (h' ▸ hlt2)
      · exact h'.symm
      · exact h
      · exact h

/-- **1-Line Exact Algebraic SOS Loewner Dominance Identity**:
for any vector `u : Fin v → ℝ`, replacing edge `{a, b}` by the two V-pairs
`P_{w₁} ∪ P_{w₂} = {{a, w₁}, {b, w₁}, {a, w₂}, {b, w₂}}` increases the Laplacian quadratic form
by `(u a + u b - u w₁ - u w₂)² + (u w₁ - u w₂)² ≥ 0`. -/
private lemma lap_two_wedge_sos {v : ℕ} (u : Fin v → ℝ) (a b w₁ w₂ : Fin v) :
    ((u a - u w₁) ^ 2 + (u b - u w₁) ^ 2 + (u a - u w₂) ^ 2 + (u b - u w₂) ^ 2) -
      (u a - u b) ^ 2 =
    (u a + u b - u w₁ - u w₂) ^ 2 + (u w₁ - u w₂) ^ 2 := by ring

/-- **1-Line Cut-Profile 1-Wedge Dominance**:
for any bipartition `U : Fin v → Bool`, replacing edge `{a, b}` by the V-pair
`P_w = {{a, w}, {b, w}}` never decreases the cut size. -/
private lemma cut_one_wedge_dom (ua ub uw : Bool) :
    (if ua != ub then (1 : ℕ) else 0) ≤
    (if ua != uw then 1 else 0) + (if ub != uw then 1 else 0) := by
  cases ua <;> cases ub <;> cases uw <;> decide

private def GraphSym {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin v)) (x y : Fin n → Bool),
    (∀ i j, ({(e i).1.1, (e i).1.2} : Finset (Fin v)) = {σ (e j).1.1, σ (e j).1.2} → x i = y j) →
    f x = f y

private def TwoWedgeDom {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) : Prop :=
  (∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true) ∧
  (∀ (i₀ : Fin n) (w₁ w₂ : Fin v),
    let a := (e i₀).1.1; let b := (e i₀).1.2
    ∀ (hw1a : w₁ ≠ a) (hw1b : w₁ ≠ b) (hw2a : w₂ ≠ a) (hw2b : w₂ ≠ b) (_hw12 : w₁ ≠ w₂),
    ∀ x y : Fin n → Bool,
      (∀ i, i ≠ i₀ → x i = true → y i = true) →
      x (edgeOf e a w₁ hw1a.symm) = false →
      x (edgeOf e b w₁ hw1b.symm) = false →
      x (edgeOf e a w₂ hw2a.symm) = false →
      x (edgeOf e b w₂ hw2b.symm) = false →
      y (edgeOf e a w₁ hw1a.symm) = true →
      y (edgeOf e b w₁ hw1b.symm) = true →
      y (edgeOf e a w₂ hw2a.symm) = true →
      y (edgeOf e b w₂ hw2b.symm) = true →
      f x = true → f y = true)

private lemma twoWedge_five_sum {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (i₀ : Fin n) (w₁ w₂ : Fin v)
    (hw1a : w₁ ≠ (e i₀).1.1) (hw1b : w₁ ≠ (e i₀).1.2)
    (hw2a : w₂ ≠ (e i₀).1.1) (hw2b : w₂ ≠ (e i₀).1.2) (hw12 : w₁ ≠ w₂)
    (g : Fin n → ℝ) :
    let a := (e i₀).1.1
    let b := (e i₀).1.2
    let e1 := edgeOf e a w₁ hw1a.symm
    let e2 := edgeOf e b w₁ hw1b.symm
    let e3 := edgeOf e a w₂ hw2a.symm
    let e4 := edgeOf e b w₂ hw2b.symm
    ∑ i ∈ ({i₀, e1, e2, e3, e4} : Finset (Fin n)), g i = g i₀ + g e1 + g e2 + g e3 + g e4 := by
  intro a b e1 e2 e3 e4
  have hab : a ≠ b := ne_of_lt (e i₀).2
  have hw1a' : w₁ ≠ a := hw1a
  have hw1b' : w₁ ≠ b := hw1b
  have hw2a' : w₂ ≠ a := hw2a
  have hw2b' : w₂ ≠ b := hw2b
  have h0 : i₀ = edgeOf e a b hab := (edgeOf_self e i₀).symm
  have h12 : e1 ≠ e2 := by
    intro h; rw [edgeOf_eq_iff] at h
    have hm : a ∈ ({b, w₁} : Finset (Fin v)) := h ▸ by simp
    simp [hab, hw1a'.symm] at hm
  have h13 : e1 ≠ e3 := by
    intro h; rw [edgeOf_eq_iff] at h
    have hm : w₁ ∈ ({a, w₂} : Finset (Fin v)) := h ▸ by simp
    simp [hw1a', hw12] at hm
  have h14 : e1 ≠ e4 := by
    intro h; rw [edgeOf_eq_iff] at h
    have hm : a ∈ ({b, w₂} : Finset (Fin v)) := h ▸ by simp
    simp [hab, hw2a'.symm] at hm
  have h23 : e2 ≠ e3 := by
    intro h; rw [edgeOf_eq_iff] at h
    have hm : b ∈ ({a, w₂} : Finset (Fin v)) := h ▸ by simp
    simp [hab.symm, hw2b'.symm] at hm
  have h24 : e2 ≠ e4 := by
    intro h; rw [edgeOf_eq_iff] at h
    have hm : w₁ ∈ ({b, w₂} : Finset (Fin v)) := h ▸ by simp
    simp [hw1b', hw12] at hm
  have h34 : e3 ≠ e4 := by
    intro h; rw [edgeOf_eq_iff] at h
    have hm : a ∈ ({b, w₂} : Finset (Fin v)) := h ▸ by simp
    simp [hab, hw2a'.symm] at hm
  have h01 : i₀ ≠ e1 := by
    rw [h0]; intro h; rw [edgeOf_eq_iff] at h
    have hm : w₁ ∈ ({a, b} : Finset (Fin v)) := h.symm ▸ by simp
    simp [hw1a', hw1b'] at hm
  have h02 : i₀ ≠ e2 := by
    rw [h0]; intro h; rw [edgeOf_eq_iff] at h
    have hm : w₁ ∈ ({a, b} : Finset (Fin v)) := h.symm ▸ by simp
    simp [hw1a', hw1b'] at hm
  have h03 : i₀ ≠ e3 := by
    rw [h0]; intro h; rw [edgeOf_eq_iff] at h
    have hm : w₂ ∈ ({a, b} : Finset (Fin v)) := h.symm ▸ by simp
    simp [hw2a', hw2b'] at hm
  have h04 : i₀ ≠ e4 := by
    rw [h0]; intro h; rw [edgeOf_eq_iff] at h
    have hm : w₂ ∈ ({a, b} : Finset (Fin v)) := h.symm ▸ by simp
    simp [hw2a', hw2b'] at hm
  have h0_ni : i₀ ∉ ({e1, e2, e3, e4} : Finset (Fin n)) := by simp [h01, h02, h03, h04]
  have h1_ni : e1 ∉ ({e2, e3, e4} : Finset (Fin n)) := by simp [h12, h13, h14]
  have h2_ni : e2 ∉ ({e3, e4} : Finset (Fin n)) := by simp [h23, h24]
  have h3_ni : e3 ∉ ({e4} : Finset (Fin n)) := by simp [h34]
  rw [Finset.sum_insert h0_ni, Finset.sum_insert h1_ni, Finset.sum_insert h2_ni,
    Finset.sum_insert h3_ni, Finset.sum_singleton]
  ring

private lemma loewner_imp_twoWedgeDom {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool)
    (hloew : ∀ x y : Fin n → Bool,
      (∀ u : Fin v → ℝ,
        (∑ i, if x i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) ≤
        (∑ i, if y i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0)) →
      f x = true → f y = true) : TwoWedgeDom e f := by
  constructor
  · intro x y hxy
    refine hloew x y fun u => Finset.sum_le_sum fun i _ => ?_
    cases hxi : x i
    · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> positivity
    · rw [hxy i hxi]
  · intro i₀ w₁ w₂ a b hw1a hw1b hw2a hw2b hw12 x y hxy hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4
    refine hloew x y fun u => ?_
    let e1 := edgeOf e a w₁ hw1a.symm
    let e2 := edgeOf e b w₁ hw1b.symm
    let e3 := edgeOf e a w₂ hw2a.symm
    let e4 := edgeOf e b w₂ hw2b.symm
    let Q : Finset (Fin n) := {i₀, e1, e2, e3, e4}
    have hsplit : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = (∑ i ∈ Q, g i) + ∑ i ∈ Finset.univ \ Q, g i :=
      fun g => by rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Q)]
    rw [hsplit, hsplit]
    have hrest : ∑ i ∈ Finset.univ \ Q, (if x i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) ≤
        ∑ i ∈ Finset.univ \ Q, (if y i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hni0 : i ≠ i₀ := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ by simp [Q])
      cases hxi : x i
      · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> positivity
      · rw [hxy i hni0 hxi]
    have hsq_eq : ∀ (p q : Fin v) (hpq : p ≠ q),
        (u (e (edgeOf e p q hpq)).1.1 - u (e (edgeOf e p q hpq)).1.2) ^ 2 = (u p - u q) ^ 2 := by
      intro p q hpq; unfold edgeOf; split_ifs with h
      · simp
      · simp; ring
    have hQ_sum : ∀ g : Fin n → ℝ, ∑ i ∈ Q, g i = g i₀ + g e1 + g e2 + g e3 + g e4 :=
      fun g => twoWedge_five_sum e i₀ w₁ w₂ hw1a hw1b hw2a hw2b hw12 g
    have hsq1 : (u (e e1).1.1 - u (e e1).1.2) ^ 2 = (u a - u w₁) ^ 2 := hsq_eq a w₁ hw1a.symm
    have hsq2 : (u (e e2).1.1 - u (e e2).1.2) ^ 2 = (u b - u w₁) ^ 2 := hsq_eq b w₁ hw1b.symm
    have hsq3 : (u (e e3).1.1 - u (e e3).1.2) ^ 2 = (u a - u w₂) ^ 2 := hsq_eq a w₂ hw2a.symm
    have hsq4 : (u (e e4).1.1 - u (e e4).1.2) ^ 2 = (u b - u w₂) ^ 2 := hsq_eq b w₂ hw2b.symm
    have hQx : ∑ i ∈ Q, (if x i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) ≤ (u a - u b) ^ 2 := by
      rw [hQ_sum, hx1, hx2, hx3, hx4]
      simp only [Bool.false_eq_true, ite_false, add_zero]
      cases hxi0 : x i₀
      · simp only [Bool.false_eq_true, ite_false]; exact sq_nonneg _
      · simp only [ite_true]; exact le_rfl
    have hQy : (u a - u w₁) ^ 2 + (u b - u w₁) ^ 2 + (u a - u w₂) ^ 2 + (u b - u w₂) ^ 2 ≤
        ∑ i ∈ Q, (if y i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0) := by
      rw [hQ_sum, hy1, hy2, hy3, hy4]
      simp only [ite_true]
      rw [hsq1, hsq2, hsq3, hsq4]
      have h0nn : 0 ≤ (if y i₀ = true then (u (e i₀).1.1 - u (e i₀).1.2) ^ 2 else 0) := by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      linarith
    have hsos := lap_two_wedge_sos u a b w₁ w₂
    have hsqnn : 0 ≤ (u a + u b - u w₁ - u w₂) ^ 2 + (u w₁ - u w₂) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

private lemma cutMono_imp_twoWedgeDom {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool)
    (hcut : ∀ x y : Fin n → Bool,
      (∀ U : Fin v → Bool,
        (∑ i, if x i && (U (e i).1.1 != U (e i).1.2) then (1 : ℕ) else 0) ≤
        (∑ i, if y i && (U (e i).1.1 != U (e i).1.2) then 1 else 0)) →
      f x = true → f y = true) : TwoWedgeDom e f := by
  refine loewner_imp_twoWedgeDom e f fun x y hL => hcut x y fun U => ?_
  let u : Fin v → ℝ := fun z => if U z then 1 else 0
  have hcast : ∀ z : Fin n → Bool,
      ((∑ i, if z i && (U (e i).1.1 != U (e i).1.2) then (1 : ℕ) else 0 : ℕ) : ℝ) =
      ∑ i, if z i then (u (e i).1.1 - u (e i).1.2) ^ 2 else 0 := by
    intro z; push_cast; refine Finset.sum_congr rfl fun i _ => ?_
    cases hzi : z i <;> cases h1 : U (e i).1.1 <;> cases h2 : U (e i).1.2 <;> simp [u, h1, h2]
  have h1 := hL u; rw [← hcast x, ← hcast y] at h1; exact_mod_cast h1

private lemma degMono_imp_twoWedgeDom {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool)
    (hdeg : ∀ x y : Fin n → Bool,
      (∀ a : Fin v,
        (∑ i, if x i && ((e i).1.1 == a || (e i).1.2 == a) then (1 : ℕ) else 0) ≤
        (∑ i, if y i && ((e i).1.1 == a || (e i).1.2 == a) then 1 else 0)) →
      f x = true → f y = true) : TwoWedgeDom e f := by
  refine cutMono_imp_twoWedgeDom e f fun x y hcut => hdeg x y fun a => ?_
  let U : Fin v → Bool := fun z => z == a
  have heq : ∀ z : Fin n → Bool,
      (∑ i, if z i && ((e i).1.1 == a || (e i).1.2 == a) then (1 : ℕ) else 0) =
      ∑ i, if z i && (U (e i).1.1 != U (e i).1.2) then 1 else 0 := by
    intro z; refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (e i).1.1 ≠ (e i).1.2 := ne_of_lt (e i).2
    by_cases h1 : (e i).1.1 = a
    · have h2 : (e i).1.2 ≠ a := fun h => hne (h1.trans h.symm)
      simp [U, h1, h2]
    · by_cases h2 : (e i).1.2 = a
      · simp [U, h1, h2]
      · simp [U, h1, h2]
  rw [heq x, heq y]; exact hcut U

/-! ### Part 3: 2-Chain Sperner, Coupled V-Pair Noise Stability, & Harmonic Log-Integral -/

private lemma succ_mul_choose_eq : ∀ n r : ℕ,
    (n + 1) * Nat.choose n r = Nat.choose (n + 1) (r + 1) * (r + 1) := by
  intro n; induction n with
  | zero => intro r; cases r <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    intro r; cases r with
    | zero => simp [Nat.choose_one_right]
    | succ r =>
      have h1 := ih r; have h2 := ih (r + 1)
      rw [Nat.choose_succ_succ (n + 1) (r + 1), Nat.choose_succ_succ n r]
      have h3 := Nat.choose_succ_succ n r; nlinarith

private lemma choose_even_sq_le (k : ℕ) :
    ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 ≤ 1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep1 : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
        (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      have hnat := succ_mul_choose_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        simpa [show 2 * k + 1 - k = k + 1 by omega] using Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      rw [hsym] at hnat
      have hr : ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) =
          (Nat.choose (2 * k + 1) k : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linarith
    have hstep2 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
      have hnat := succ_mul_choose_eq (2 * k + 1) k
      have heq := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
        (show Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) = (2 * Nat.choose (2 * k + 1) k) * (k + 1) by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]; linarith)
      exact_mod_cast heq
    have hrec : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) := by
      rw [hstep2, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have h1 : (Nat.choose (2 * k + 1) k : ℝ) =
          (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith
      rw [h1]; field_simp
    rw [hrec, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)))
    have hsimp : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) =
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 := by field_simp
    have hfin : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

private lemma choose_middle_div_pow_le (m : ℕ) :
    (Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hsq : ((Nat.choose m (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, show (2 * k) / 2 = k by omega]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_even_sq_le k
    · rw [show (2 * k + 1) / 2 = k by omega]
      have hstep2 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
        have hnat := succ_mul_choose_eq (2 * k + 1) k
        exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
          (show Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) = (2 * Nat.choose (2 * k + 1) k) * (k + 1) by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega]; linarith)
      have heq : (Nat.choose (2 * k + 1) k : ℝ) / (2 : ℝ) ^ (2 * k + 1) =
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) := by
        conv_rhs => rw [hstep2, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        rw [mul_comm (2 : ℝ) (Nat.choose (2 * k + 1) k : ℝ),
          mul_div_mul_right _ _ (two_ne_zero (α := ℝ))]
      rw [heq]
      exact (choose_even_sq_le (k + 1)).trans (by
        push_cast; exact one_div_le_one_div_of_le (by positivity) (by linarith))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

private lemma two_chain_sperner {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Finset α))
    (h3 : ∀ s ∈ A, ∀ t ∈ A, ∀ u ∈ A, s ⊂ t → t ⊂ u → False) :
    (A.card : ℝ) / (2 : ℝ) ^ Fintype.card α ≤ 2 / Real.sqrt ((Fintype.card α : ℝ) + 1) := by
  let A₁ : Finset (Finset α) := A.filter fun s => ∀ t ∈ A, ¬ (t ⊂ s)
  let A₂ : Finset (Finset α) := A \ A₁
  have hanti1 : IsAntichain (· ⊆ ·) (A₁ : Set (Finset α)) := by
    intro s hs t ht hne hsub
    have hss : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact (Finset.mem_filter.mp ht).2 s (Finset.mem_filter.mp hs).1 hss
  have hanti2 : IsAntichain (· ⊆ ·) (A₂ : Set (Finset α)) := by
    intro s hs t ht hne hsub
    have hss : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hsA : s ∈ A := (Finset.mem_sdiff.mp hs).1
    have htA : t ∈ A := (Finset.mem_sdiff.mp ht).1
    have hsnot : s ∉ A₁ := (Finset.mem_sdiff.mp hs).2
    simp only [A₁, Finset.mem_filter, hsA, true_and] at hsnot
    push Not at hsnot
    obtain ⟨r, hrA, hrs⟩ := hsnot
    exact h3 r hrA s hsA t htA hrs hss
  have hc1 := hanti1.sperner
  have hc2 := hanti2.sperner
  have hcard : A.card = A₁.card + A₂.card := by
    have hu : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset
      (Finset.filter_subset (fun s => ∀ t ∈ A, ¬ (t ⊂ s)) A)
    rw [← hu, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hle : (A.card : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
      2 * ((Nat.choose (Fintype.card α) (Fintype.card α / 2) : ℝ) / (2 : ℝ) ^ Fintype.card α) := by
    have hc : (A.card : ℝ) ≤ 2 * (Nat.choose (Fintype.card α) (Fintype.card α / 2) : ℝ) := by
      have : A.card ≤ 2 * Nat.choose (Fintype.card α) (Fintype.card α / 2) := by omega
      exact_mod_cast this
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc (by positivity)
  have hcm := choose_middle_div_pow_le (Fintype.card α)
  have hmul : 2 * ((Nat.choose (Fintype.card α) (Fintype.card α / 2) : ℝ) / (2 : ℝ) ^ Fintype.card α) ≤
      2 / Real.sqrt ((Fintype.card α : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hcm (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (1 / Real.sqrt ((Fintype.card α : ℝ) + 1)) =
      2 / Real.sqrt ((Fintype.card α : ℝ) + 1) by ring]
  exact hle.trans hmul

private lemma binom_inv_succ_le {α : Type*} [DecidableEq α] (W : Finset α) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) * (1 / ((K.card : ℝ) + 1)) ≤
      1 / (((W.card : ℝ) + 1) * q) := by
  have hgrp : ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
        (1 / ((K.card : ℝ) + 1)) =
      ∑ k ∈ Finset.range (W.card + 1),
        (Nat.choose W.card k : ℝ) * q ^ k * (1 - q) ^ (W.card - k) * (1 / ((k : ℝ) + 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (W.card + 1))
      (fun K hK => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hK))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ K ∈ W.powerset.filter (fun K => K.card = k),
        q ^ K.card * (1 - q) ^ (W.card - K.card) * (1 / ((K.card : ℝ) + 1)) =
        q ^ k * (1 - q) ^ (W.card - k) * (1 / ((k : ℝ) + 1)) := fun K hK => by
      rw [(Finset.mem_filter.mp hK).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hcard : (W.powerset.filter (fun K => K.card = k)).card = Nat.choose W.card k := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    rw [hcard]; ring
  rw [hgrp]
  have hterm : ∀ k ∈ Finset.range (W.card + 1),
      (Nat.choose W.card k : ℝ) * q ^ k * (1 - q) ^ (W.card - k) * (1 / ((k : ℝ) + 1)) =
      (1 / (((W.card : ℝ) + 1) * q)) *
        ((Nat.choose (W.card + 1) (k + 1) : ℝ) * q ^ (k + 1) * (1 - q) ^ (W.card + 1 - (k + 1))) := by
    intro k _
    have hs : ((W.card : ℝ) + 1) * (Nat.choose W.card k : ℝ) =
        (Nat.choose (W.card + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast succ_mul_choose_eq W.card k
    rw [Nat.add_sub_add_right, pow_succ]
    have hW1 : (W.card : ℝ) + 1 ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hq' : q ≠ 0 := hq0.ne'
    have hchoose : (Nat.choose W.card k : ℝ) / ((k : ℝ) + 1) =
        (Nat.choose (W.card + 1) (k + 1) : ℝ) / ((W.card : ℝ) + 1) := by
      rw [div_eq_div_iff hk1 hW1]; linarith
    calc (Nat.choose W.card k : ℝ) * q ^ k * (1 - q) ^ (W.card - k) * (1 / ((k : ℝ) + 1))
        = ((Nat.choose W.card k : ℝ) / ((k : ℝ) + 1)) * (q ^ k * (1 - q) ^ (W.card - k)) := by ring
      _ = ((Nat.choose (W.card + 1) (k + 1) : ℝ) / ((W.card : ℝ) + 1)) *
            (q ^ k * (1 - q) ^ (W.card - k)) := by rw [hchoose]
      _ = (1 / (((W.card : ℝ) + 1) * q)) *
            ((Nat.choose (W.card + 1) (k + 1) : ℝ) * (q ^ k * q) * (1 - q) ^ (W.card - k)) := by
          rw [one_div, mul_inv,
            show ((W.card : ℝ) + 1)⁻¹ * q⁻¹ *
              ((Nat.choose (W.card + 1) (k + 1) : ℝ) * (q ^ k * q) * (1 - q) ^ (W.card - k)) =
              ((Nat.choose (W.card + 1) (k + 1) : ℝ) / ((W.card : ℝ) + 1)) *
                (q ^ k * (1 - q) ^ (W.card - k)) * (q * q⁻¹) by ring,
            mul_inv_cancel₀ hq', mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ k ∈ Finset.range (W.card + 1),
      (Nat.choose (W.card + 1) (k + 1) : ℝ) * q ^ (k + 1) * (1 - q) ^ (W.card + 1 - (k + 1)) ≤ 1 := by
    have hfull := add_pow q (1 - q) (W.card + 1)
    rw [add_sub_cancel, one_pow] at hfull
    rw [Finset.sum_range_succ'] at hfull
    simp only [Nat.sub_zero] at hfull
    have h0 : 0 ≤ q ^ 0 * (1 - q) ^ (W.card + 1) * (Nat.choose (W.card + 1) 0 : ℝ) := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    have heq : ∑ k ∈ Finset.range (W.card + 1),
        (Nat.choose (W.card + 1) (k + 1) : ℝ) * q ^ (k + 1) * (1 - q) ^ (W.card + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (W.card + 1),
          q ^ (k + 1) * (1 - q) ^ (W.card + 1 - (k + 1)) * (Nat.choose (W.card + 1) (k + 1) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [heq]; linarith
  have := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤ 1 / (((W.card : ℝ) + 1) * q))
  linarith

private noncomputable def avgOver {n : ℕ} (g : (Fin n → Bool) → ℝ) (E : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ E.card) * ∑ y : E → Bool, g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)

private lemma avgOver_avg {n : ℕ} (g : (Fin n → Bool) → ℝ) (E : Finset (Fin n)) :
    avg (avgOver g E) = avg g := by
  have h2 : (2 : ℝ) ^ E.card ≠ 0 := by positivity
  unfold avg avgOver
  rw [← Finset.mul_sum, Finset.sum_comm]
  have htot : ∑ y : E → Bool, ∑ x : Fin n → Bool,
      g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) =
      (2 : ℝ) ^ E.card * ∑ x : Fin n → Bool, g x := by
    rw [← Fintype.sum_prod_type']
    let sw : Equiv.Perm ((E → Bool) × (Fin n → Bool)) :=
      { toFun := fun p => (fun k => p.2 k.1, fun i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 i)
        invFun := fun p => (fun k => p.2 k.1, fun i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 i)
        left_inv := fun p => by
          apply Prod.ext
          · funext k; simp
          · funext i; by_cases hi : i ∈ E <;> simp [hi]
        right_inv := fun p => by
          apply Prod.ext
          · funext k; simp
          · funext i; by_cases hi : i ∈ E <;> simp [hi] }
    have hcomp := Equiv.sum_comp sw (fun p => g p.2)
    dsimp only [sw, Equiv.coe_fn_mk] at hcomp
    rw [hcomp, Fintype.sum_prod_type (fun p : (E → Bool) × (Fin n → Bool) => g p.2)]
    simp [Finset.sum_const, Fintype.card_bool]
  rw [htot, show (1 / (2 : ℝ) ^ n) * ((1 / (2 : ℝ) ^ E.card) * ((2 : ℝ) ^ E.card * ∑ x, g x)) =
    (1 / (2 : ℝ) ^ n * ∑ x, g x) * ((2 : ℝ) ^ E.card / (2 : ℝ) ^ E.card) by ring,
    div_self h2, mul_one]

private lemma avgOver_fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (E T : Finset (Fin n)) :
    fh (avgOver g E) T = if Disjoint T E then fh g T else 0 := by
  by_cases hd : Disjoint T E
  · rw [if_pos hd]
    unfold fh avgOver avg
    have hchi : ∀ (x : Fin n → Bool) (y : E → Bool),
        chi T x = chi T (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) := fun x y => by
      unfold chi; refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ E := Finset.disjoint_left.mp hd hi
      simp [hnot]
    have hsw : ∑ x : Fin n → Bool, ∑ y : E → Bool,
        g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) * chi T x =
        (2 : ℝ) ^ E.card * ∑ x : Fin n → Bool, g x * chi T x := by
      have h1 : ∑ x : Fin n → Bool, ∑ y : E → Bool,
          g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) * chi T x =
          ∑ p : (E → Bool) × (Fin n → Bool),
            g (fun i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 i) *
              chi T (fun i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 i) := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        exact Finset.sum_congr rfl fun p _ => by rw [← hchi p.2 p.1]
      let sw : Equiv.Perm ((E → Bool) × (Fin n → Bool)) :=
        { toFun := fun p => (fun k => p.2 k.1, fun i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 i)
          invFun := fun p => (fun k => p.2 k.1, fun i => if hi : i ∈ E then p.1 ⟨i, hi⟩ else p.2 i)
          left_inv := fun p => by
            apply Prod.ext
            · funext k; simp
            · funext i; by_cases hi : i ∈ E <;> simp [hi]
          right_inv := fun p => by
            apply Prod.ext
            · funext k; simp
            · funext i; by_cases hi : i ∈ E <;> simp [hi] }
      have hcomp := Equiv.sum_comp sw (fun p => g p.2 * chi T p.2)
      dsimp only [sw, Equiv.coe_fn_mk] at hcomp
      rw [h1, hcomp, Fintype.sum_prod_type (fun p : (E → Bool) × (Fin n → Bool) => g p.2 * chi T p.2)]
      simp [Finset.sum_const, Fintype.card_bool]
    have h2e : (2 : ℝ) ^ E.card ≠ 0 := by positivity
    calc 1 / (2 : ℝ) ^ n * ∑ x, (1 / (2 : ℝ) ^ E.card *
            ∑ y : E → Bool, g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)) * chi T x
        = (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ E.card) *
            ∑ x, ∑ y : E → Bool,
              g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) * chi T x := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [mul_assoc, Finset.sum_mul]
      _ = 1 / (2 : ℝ) ^ n * ∑ x, g x * chi T x := by
          rw [hsw, show (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ E.card) *
              ((2 : ℝ) ^ E.card * ∑ x, g x * chi T x) =
              (1 / (2 : ℝ) ^ n * ∑ x, g x * chi T x) * ((2 : ℝ) ^ E.card / (2 : ℝ) ^ E.card) by ring,
            div_self h2e, mul_one]
  · rw [if_neg hd]
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨j, hjT, hjE⟩ := hd
    have hind : ∀ x, avgOver g E (Function.update x j (!(x j))) = avgOver g E x := fun x => by
      unfold avgOver; congr 1; refine Finset.sum_congr rfl fun y _ => congrArg g (funext fun i => ?_)
      by_cases hi : i ∈ E
      · simp [hi]
      · simp [hi, show i ≠ j from fun h => hi (h ▸ hjE)]
    have hneg : ∀ x, avgOver g E (Function.update x j (!(x j))) *
        chi T (Function.update x j (!(x j))) = -(avgOver g E x * chi T x) := by
      intro x; rw [hind x]; unfold chi
      rw [← Finset.mul_prod_erase T _ hjT, ← Finset.mul_prod_erase T _ hjT, Function.update_self]
      have hr : ∏ i ∈ T.erase j, sgn (Function.update x j (!(x j)) i) =
          ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hr]; cases x j <;> simp [sgn]
    have hf := avg_flip j (fun x => avgOver g E x * chi T x)
    rw [show (fun x => avgOver g E (Function.update x j (!(x j))) *
        chi T (Function.update x j (!(x j)))) = fun x => -(avgOver g E x * chi T x) from funext hneg,
      show avg (fun x => -(avgOver g E x * chi T x)) = -avg (fun x => avgOver g E x * chi T x) from by
        simpa using avg_const_mul (-1) _] at hf
    unfold fh; linarith

private def vpairP {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (i₀ : Fin n) (w : Fin v) : Finset (Fin n) :=
  if hw : w ≠ (e i₀).1.1 ∧ w ≠ (e i₀).1.2 then
    {edgeOf e (e i₀).1.1 w hw.1.symm, edgeOf e (e i₀).1.2 w hw.2.symm}
  else ∅

private lemma vpairP_eq {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (i₀ : Fin n) {w : Fin v} (hwa : w ≠ (e i₀).1.1) (hwb : w ≠ (e i₀).1.2) :
    vpairP e i₀ w = {edgeOf e (e i₀).1.1 w hwa.symm, edgeOf e (e i₀).1.2 w hwb.symm} := by
  unfold vpairP; exact dif_pos ⟨hwa, hwb⟩

private lemma vpairP_props {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}) (i₀ : Fin n) :
    let W : Finset (Fin v) := (Finset.univ.erase (e i₀).1.1).erase (e i₀).1.2
    (∀ w ∈ W, (vpairP e i₀ w).card = 2) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (vpairP e i₀ w₁) (vpairP e i₀ w₂)) ∧
    (∀ w ∈ W, i₀ ∉ vpairP e i₀ w) := by
  intro W
  set a := (e i₀).1.1
  set b := (e i₀).1.2
  have hab : a ≠ b := ne_of_lt (e i₀).2
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hwb : w ≠ b := Finset.ne_of_mem_erase hw
    have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    rw [vpairP_eq e i₀ hwa hwb]
    refine Finset.card_pair ?_
    rw [ne_eq, edgeOf_eq_iff]; intro hs
    have : a ∈ ({b, w} : Finset (Fin v)) := hs ▸ by simp [a]
    simp [hab, hwa.symm] at this
  · intro w₁ hw1 w₂ hw2 h12
    have h1b : w₁ ≠ b := Finset.ne_of_mem_erase hw1
    have h1a : w₁ ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw1)
    have h2b : w₂ ≠ b := Finset.ne_of_mem_erase hw2
    have h2a : w₂ ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw2)
    rw [vpairP_eq e i₀ h1a h1b, vpairP_eq e i₀ h2a h2b, Finset.disjoint_left]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro i (rfl | rfl) (h | h) <;> rw [edgeOf_eq_iff] at h
    · have : w₁ ∈ ({a, w₂} : Finset (Fin v)) := h ▸ by simp
      simp [h1a, h12] at this
    · have : w₁ ∈ ({b, w₂} : Finset (Fin v)) := h ▸ by simp
      simp [h1b, h12] at this
    · have : w₁ ∈ ({a, w₂} : Finset (Fin v)) := h ▸ by simp
      simp [h1a, h12] at this
    · have : w₁ ∈ ({b, w₂} : Finset (Fin v)) := h ▸ by simp
      simp [h1b, h12] at this
  · intro w hw
    have hwb : w ≠ b := Finset.ne_of_mem_erase hw
    have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    rw [vpairP_eq e i₀ hwa hwb]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have h0 : i₀ = edgeOf e a b hab := (edgeOf_self e i₀).symm
    rintro (h | h)
    · conv_lhs at h => rw [h0]
      rw [edgeOf_eq_iff] at h
      have : w ∈ ({a, b} : Finset (Fin v)) := h.symm ▸ by simp
      simp [hwa, hwb] at this
    · conv_lhs at h => rw [h0]
      rw [edgeOf_eq_iff] at h
      have : w ∈ ({a, b} : Finset (Fin v)) := h.symm ▸ by simp
      simp [hwa, hwb] at this

private lemma di_twoWedge_bool {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hdom : TwoWedgeDom e f) (i₀ : Fin n) (x : Fin n → Bool) :
    di (fun y => sgn (f y)) i₀ x = 0 ∨ di (fun y => sgn (f y)) i₀ x = 1 := by
  unfold di
  by_cases hf0 : f (Function.update x i₀ false) = true
  · have hf1 : f (Function.update x i₀ true) = true :=
      hdom.1 _ _ (fun j hj => by
        by_cases h : j = i₀
        · subst h; simp at hj
        · simp [h] at hj ⊢; exact hj) hf0
    left; simp [hf0, hf1, sgn]
  · have hf0' : f (Function.update x i₀ false) = false := Bool.eq_false_iff.mpr hf0
    cases hf1 : f (Function.update x i₀ true)
    · left; simp [hf0', hf1, sgn]
    · right; simp [hf0', hf1, sgn]

private lemma vpair_gR_pt_bound {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hdom : TwoWedgeDom e f) (i₀ : Fin n)
    (R : Finset (Fin v)) (hRW : R ⊆ (Finset.univ.erase (e i₀).1.1).erase (e i₀).1.2)
    (x : Fin n → Bool) :
    avgOver (di (fun y => sgn (f y)) i₀) (R.biUnion (vpairP e i₀)) x ≤
      (1 / (2 : ℝ) ^ R.card) * ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1) := by
  set a := (e i₀).1.1
  set b := (e i₀).1.2
  have hab : a ≠ b := ne_of_lt (e i₀).2
  set W : Finset (Fin v) := (Finset.univ.erase a).erase b
  set g : (Fin n → Bool) → ℝ := di (fun y => sgn (f y)) i₀
  set ER : Finset (Fin n) := R.biUnion (vpairP e i₀)
  obtain ⟨hP_card, hP_disj, hP_ni0⟩ := vpairP_props e i₀
  have hER_card : ER.card = 2 * R.card := by
    unfold ER
    rw [Finset.card_biUnion (fun w₁ hw1 w₂ hw2 h12 => hP_disj w₁ (hRW hw1) w₂ (hRW hw2) h12)]
    calc ∑ w ∈ R, (vpairP e i₀ w).card = ∑ _w ∈ R, 2 :=
          Finset.sum_congr rfl fun w hw => hP_card w (hRW hw)
      _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have ha_inc : ∀ w (hwa : w ≠ a),
      (e (edgeOf e a w hwa.symm)).1.1 = a ∨ (e (edgeOf e a w hwa.symm)).1.2 = a := fun w hwa => by
    have h := edgeOf_ends e a w hwa.symm
    have ha_mem : a ∈ ({(e (edgeOf e a w hwa.symm)).1.1,
        (e (edgeOf e a w hwa.symm)).1.2} : Finset (Fin v)) := h.symm ▸ by simp
    simpa [eq_comm] using ha_mem
  have hna_inc : ∀ w (hwa : w ≠ a) (hwb : w ≠ b),
      ¬ ((e (edgeOf e b w hwb.symm)).1.1 = a ∨ (e (edgeOf e b w hwb.symm)).1.2 = a) := fun w hwa hwb h => by
    have he := edgeOf_ends e b w hwb.symm
    have ha_mem : a ∈ ({b, w} : Finset (Fin v)) := by
      rw [← he]
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    simp [hab, hwa.symm] at ha_mem
  -- Re-index y : ER → Bool by (p : R → Bool × Bool) where p w = (y_{a,w}, y_{b,w})
  let enc : (ER → Bool) ≃ ({w : Fin v // w ∈ R} → Bool × Bool) :=
    { toFun := fun y w =>
        have hwb : w.1 ≠ b := Finset.ne_of_mem_erase (hRW w.2)
        have hwa : w.1 ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hRW w.2))
        have h1 : edgeOf e a w.1 hwa.symm ∈ ER :=
          Finset.mem_biUnion.mpr ⟨w.1, w.2, by rw [vpairP_eq e i₀ hwa hwb]; simp [a]⟩
        have h2 : edgeOf e b w.1 hwb.symm ∈ ER :=
          Finset.mem_biUnion.mpr ⟨w.1, w.2, by rw [vpairP_eq e i₀ hwa hwb]; simp [b]⟩
        (y ⟨edgeOf e a w.1 hwa.symm, h1⟩, y ⟨edgeOf e b w.1 hwb.symm, h2⟩)
      invFun := fun p k =>
        have hex : ∃ w ∈ R, k.1 ∈ vpairP e i₀ w := Finset.mem_biUnion.mp k.2
        if (e k.1).1.1 = a ∨ (e k.1).1.2 = a then
          (p ⟨hex.choose, hex.choose_spec.1⟩).1
        else
          (p ⟨hex.choose, hex.choose_spec.1⟩).2
      left_inv := fun y => by
        funext k
        dsimp only
        have hex : ∃ w ∈ R, k.1 ∈ vpairP e i₀ w := Finset.mem_biUnion.mp k.2
        set w := hex.choose
        have hw : w ∈ R := hex.choose_spec.1
        have hkP : k.1 ∈ vpairP e i₀ w := hex.choose_spec.2
        have hwb : w ≠ b := Finset.ne_of_mem_erase (hRW hw)
        have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hRW hw))
        rw [vpairP_eq e i₀ hwa hwb] at hkP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkP
        rcases hkP with h1 | h2
        · rw [if_pos (h1 ▸ ha_inc w hwa)]
          exact congrArg y (Subtype.ext h1.symm)
        · rw [if_neg (h2 ▸ hna_inc w hwa hwb)]
          exact congrArg y (Subtype.ext h2.symm)
      right_inv := fun p => by
        funext w
        have hwb : w.1 ≠ b := Finset.ne_of_mem_erase (hRW w.2)
        have hwa : w.1 ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hRW w.2))
        apply Prod.ext
        · have hmem : edgeOf e a w.1 hwa.symm ∈ ER :=
            Finset.mem_biUnion.mpr ⟨w.1, w.2, by rw [vpairP_eq e i₀ hwa hwb]; simp [a]⟩
          have hex : ∃ w' ∈ R, edgeOf e a w.1 hwa.symm ∈ vpairP e i₀ w' := Finset.mem_biUnion.mp hmem
          have hweq : hex.choose = w.1 := by
            by_contra hne
            have hd := hP_disj hex.choose (hRW hex.choose_spec.1) w.1 (hRW w.2) hne
            exact Finset.disjoint_left.mp hd hex.choose_spec.2
              (by rw [vpairP_eq e i₀ hwa hwb]; simp [a])
          dsimp only
          rw [if_pos (ha_inc w.1 hwa)]
          exact congrArg (fun u => (p u).1) (Subtype.ext hweq)
        · have hmem : edgeOf e b w.1 hwb.symm ∈ ER :=
            Finset.mem_biUnion.mpr ⟨w.1, w.2, by rw [vpairP_eq e i₀ hwa hwb]; simp [b]⟩
          have hex : ∃ w' ∈ R, edgeOf e b w.1 hwb.symm ∈ vpairP e i₀ w' := Finset.mem_biUnion.mp hmem
          have hweq : hex.choose = w.1 := by
            by_contra hne
            have hd := hP_disj hex.choose (hRW hex.choose_spec.1) w.1 (hRW w.2) hne
            exact Finset.disjoint_left.mp hd hex.choose_spec.2
              (by rw [vpairP_eq e i₀ hwa hwb]; simp [b])
          dsimp only
          rw [if_neg (hna_inc w.1 hwa hwb)]
          exact congrArg (fun u => (p u).2) (Subtype.ext hweq) }
  let evalP : ({w : Fin v // w ∈ R} → Bool × Bool) → Fin n → Bool :=
    fun p i => if hi : i ∈ ER then enc.symm p ⟨i, hi⟩ else x i
  have hsum_enc : ∑ y : ER → Bool, g (fun i => if hi : i ∈ ER then y ⟨i, hi⟩ else x i) =
      ∑ p : ({w : Fin v // w ∈ R} → Bool × Bool), g (evalP p) := by
    rw [← Equiv.sum_comp enc.symm]
  let eqSet : ({w : Fin v // w ∈ R} → Bool × Bool) → Finset (Fin v) :=
    fun p => R.attach.filter (fun w => (p w).1 = (p w).2) |>.image Subtype.val
  have heq_sub : ∀ p, eqSet p ∈ R.powerset := fun p =>
    Finset.mem_powerset.mpr fun w hw => by
      obtain ⟨⟨w', hw'⟩, _, rfl⟩ := Finset.mem_image.mp hw; exact hw'
  have hfiber : ∀ K ∈ R.powerset,
      ∑ p ∈ Finset.univ.filter (fun p => eqSet p = K), g (evalP p) ≤
      (2 : ℝ) ^ R.card * (2 / Real.sqrt ((K.card : ℝ) + 1)) := by
    intro K hK
    have hKR : K ⊆ R := Finset.mem_powerset.mp hK
    let mkP : ({w : Fin v // w ∈ R \ K} → Bool) → Finset {w : Fin v // w ∈ K} →
        ({w : Fin v // w ∈ R} → Bool × Bool) := fun bad z w =>
      if hwK : w.1 ∈ K then
        (decide (⟨w.1, hwK⟩ ∈ z), decide (⟨w.1, hwK⟩ ∈ z))
      else
        (bad ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hwK⟩⟩, !bad ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hwK⟩⟩)
    have hmk_eq : ∀ bad z, eqSet (mkP bad z) = K := by
      intro bad z; ext w
      simp only [eqSet, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨hwR, h⟩
        by_contra hwK
        simp only [mkP, dif_neg hwK] at h
        cases bad ⟨w, Finset.mem_sdiff.mpr ⟨hwR, hwK⟩⟩ <;> simp at h
      · intro hwK; refine ⟨hKR hwK, ?_⟩; simp [mkP, dif_pos hwK]
    have hsum_fib : ∑ p ∈ Finset.univ.filter (fun p => eqSet p = K), g (evalP p) =
        ∑ bad : ({w : Fin v // w ∈ R \ K} → Bool),
          ∑ z : Finset {w : Fin v // w ∈ K}, g (evalP (mkP bad z)) := by
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij (fun q _ => mkP q.1 q.2) ?_ ?_ ?_ ?_
      · intro q _; simp [hmk_eq]
      · intro q₁ _ q₂ _ heq
        apply Prod.ext
        · funext w
          have hwR : w.1 ∈ R := (Finset.mem_sdiff.mp w.2).1
          have hwK : w.1 ∉ K := (Finset.mem_sdiff.mp w.2).2
          have h := congrArg (fun p => (p ⟨w.1, hwR⟩).1) heq
          simpa [mkP, dif_neg hwK] using h
        · ext w
          have h := congrArg (fun p => (p ⟨w.1, hKR w.2⟩).1) heq
          simpa [mkP, dif_pos w.2] using h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let bad : {w : Fin v // w ∈ R \ K} → Bool := fun w => (p ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩).1
        let z : Finset {w : Fin v // w ∈ K} := Finset.univ.filter fun w => (p ⟨w.1, hKR w.2⟩).1 = true
        refine ⟨(bad, z), Finset.mem_univ _, ?_⟩
        funext w
        by_cases hwK : w.1 ∈ K
        · have heqw : (p w).1 = (p w).2 := by
            have hm : w.1 ∈ eqSet p := hp.symm ▸ hwK
            obtain ⟨⟨w', hw'⟩, hf, rfl⟩ := Finset.mem_image.mp hm
            exact (Finset.mem_filter.mp hf).2
          simp only [mkP, dif_pos hwK, z, Finset.mem_filter, Finset.mem_univ, true_and]
          apply Prod.ext
          · cases h1 : (p w).1 <;> simp
          · rw [← heqw]; cases h1 : (p w).1 <;> simp
        · have hnew : (p w).1 ≠ (p w).2 := by
            intro h; apply hwK; rw [← hp]
            exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩
          simp only [mkP, dif_neg hwK, bad]
          apply Prod.ext
          · rfl
          · cases h1 : (p w).1 <;> cases h2 : (p w).2 <;> simp_all
      · intro _ _; rfl
    rw [hsum_fib]
    have hbad_bound : ∀ bad : ({w : Fin v // w ∈ R \ K} → Bool),
        ∑ z : Finset {w : Fin v // w ∈ K}, g (evalP (mkP bad z)) ≤
        (2 : ℝ) ^ K.card * (2 / Real.sqrt ((K.card : ℝ) + 1)) := by
      intro bad
      let A : Finset (Finset {w : Fin v // w ∈ K}) :=
        Finset.univ.filter fun z => g (evalP (mkP bad z)) = 1
      have hsumA : ∑ z : Finset {w : Fin v // w ∈ K}, g (evalP (mkP bad z)) = (A.card : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · calc ∑ z ∈ A, g (evalP (mkP bad z)) = ∑ _z ∈ A, (1 : ℝ) :=
              Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp hz).2
            _ = (A.card : ℝ) := by simp
        · intro z _ hnot
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          rcases di_twoWedge_bool e f hdom i₀ (evalP (mkP bad z)) with h0 | h1
          · exact h0
          · exact (hnot h1).elim
      have hno3 : ∀ z₁ ∈ A, ∀ z₂ ∈ A, ∀ z₃ ∈ A, z₁ ⊂ z₂ → z₂ ⊂ z₃ → False := by
        intro z₁ hz1 z₂ _ z₃ hz3 h12 h23
        obtain ⟨w₁, hw1_2, hw1_1⟩ := Finset.exists_of_ssubset h12
        obtain ⟨w₂, hw2_3, hw2_2⟩ := Finset.exists_of_ssubset h23
        have hw12 : w₁.1 ≠ w₂.1 := fun h => hw2_2 (Subtype.ext h ▸ hw1_2)
        have hw1W : w₁.1 ∈ W := hRW (hKR w₁.2)
        have hw2W : w₂.1 ∈ W := hRW (hKR w₂.2)
        have hw1b : w₁.1 ≠ b := Finset.ne_of_mem_erase hw1W
        have hw1a : w₁.1 ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw1W)
        have hw2b : w₂.1 ≠ b := Finset.ne_of_mem_erase hw2W
        have hw2a : w₂.1 ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw2W)
        have hg1 : g (evalP (mkP bad z₁)) = 1 := (Finset.mem_filter.mp hz1).2
        have hg3 : g (evalP (mkP bad z₃)) = 1 := (Finset.mem_filter.mp hz3).2
        have hf1t : f (Function.update (evalP (mkP bad z₁)) i₀ true) = true := by
          by_contra h
          have hf1f : f (Function.update (evalP (mkP bad z₁)) i₀ true) = false :=
            Bool.eq_false_iff.mpr h
          have hf0f : f (Function.update (evalP (mkP bad z₁)) i₀ false) = false := by
            by_contra h0
            have ht := hdom.1
              (Function.update (evalP (mkP bad z₁)) i₀ false)
              (Function.update (evalP (mkP bad z₁)) i₀ true)
              (fun j hj => by
                by_cases hj0 : j = i₀
                · subst hj0; simp at hj
                · simp [hj0] at hj ⊢; exact hj)
              (Bool.eq_true_of_not_eq_false (by simpa using h0))
            rw [ht] at hf1f; cases hf1f
          simp [g, di, hf0f, hf1f, sgn] at hg1
        have hf3f : f (Function.update (evalP (mkP bad z₃)) i₀ false) = false := by
          by_contra h
          have hf0t : f (Function.update (evalP (mkP bad z₃)) i₀ false) = true :=
            Bool.eq_true_of_not_eq_false (by simpa using h)
          have hf1t' := hdom.1
            (Function.update (evalP (mkP bad z₃)) i₀ false)
            (Function.update (evalP (mkP bad z₃)) i₀ true)
            (fun j hj => by
              by_cases hj0 : j = i₀
              · subst hj0; simp at hj
              · simp [hj0] at hj ⊢; exact hj) hf0t
          simp [g, di, hf0t, hf1t', sgn] at hg3
        have heval_edge : ∀ z (w : {w : Fin v // w ∈ K}) (hwa : w.1 ≠ a) (hwb : w.1 ≠ b),
            evalP (mkP bad z) (edgeOf e a w.1 hwa.symm) = decide (w ∈ z) ∧
            evalP (mkP bad z) (edgeOf e b w.1 hwb.symm) = decide (w ∈ z) := by
          intro z w hwa hwb
          have hm1 : edgeOf e a w.1 hwa.symm ∈ ER :=
            Finset.mem_biUnion.mpr ⟨w.1, hKR w.2, by rw [vpairP_eq e i₀ hwa hwb]; simp [a]⟩
          have hm2 : edgeOf e b w.1 hwb.symm ∈ ER :=
            Finset.mem_biUnion.mpr ⟨w.1, hKR w.2, by rw [vpairP_eq e i₀ hwa hwb]; simp [b]⟩
          have he1 := congrArg (fun p => (p ⟨w.1, hKR w.2⟩).1) (enc.apply_symm_apply (mkP bad z))
          have he2 := congrArg (fun p => (p ⟨w.1, hKR w.2⟩).2) (enc.apply_symm_apply (mkP bad z))
          simp only [evalP, dif_pos hm1, dif_pos hm2]
          simp only [enc, Equiv.coe_fn_mk, mkP, dif_pos w.2] at he1 he2
          exact ⟨he1, he2⟩
        have hni0_e : ∀ (w : {w : Fin v // w ∈ K}) (hwa : w.1 ≠ a) (hwb : w.1 ≠ b),
            edgeOf e a w.1 hwa.symm ≠ i₀ ∧ edgeOf e b w.1 hwb.symm ≠ i₀ := fun w hwa hwb => by
          have h := hP_ni0 w.1 (hRW (hKR w.2))
          rw [vpairP_eq e i₀ hwa hwb] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          push Not at h; exact ⟨h.1.symm, h.2.symm⟩
        have hmono_13 : ∀ i, i ≠ i₀ →
            Function.update (evalP (mkP bad z₁)) i₀ true i = true →
            Function.update (evalP (mkP bad z₃)) i₀ false i = true := by
          intro i hi h1i
          rw [Function.update_of_ne hi] at h1i ⊢
          by_cases hiE : i ∈ ER
          · obtain ⟨w, hwR, hiP⟩ := Finset.mem_biUnion.mp hiE
            have hwb : w ≠ b := Finset.ne_of_mem_erase (hRW hwR)
            have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hRW hwR))
            rw [vpairP_eq e i₀ hwa hwb] at hiP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hiP
            by_cases hwK : w ∈ K
            · rcases hiP with rfl | rfl
              · rw [(heval_edge z₁ ⟨w, hwK⟩ hwa hwb).1] at h1i
                rw [(heval_edge z₃ ⟨w, hwK⟩ hwa hwb).1]
                exact decide_eq_true (h23.subset (h12.subset (of_decide_eq_true h1i)))
              · rw [(heval_edge z₁ ⟨w, hwK⟩ hwa hwb).2] at h1i
                rw [(heval_edge z₃ ⟨w, hwK⟩ hwa hwb).2]
                exact decide_eq_true (h23.subset (h12.subset (of_decide_eq_true h1i)))
            · rcases hiP with rfl | rfl
              · have e1 := congrArg (fun p => (p ⟨w, hwR⟩).1) (enc.apply_symm_apply (mkP bad z₁))
                have e3 := congrArg (fun p => (p ⟨w, hwR⟩).1) (enc.apply_symm_apply (mkP bad z₃))
                simp only [evalP, dif_pos hiE] at h1i ⊢
                simp only [enc, Equiv.coe_fn_mk, mkP, dif_neg hwK] at e1 e3
                rw [e3, ← e1]; exact h1i
              · have e1 := congrArg (fun p => (p ⟨w, hwR⟩).2) (enc.apply_symm_apply (mkP bad z₁))
                have e3 := congrArg (fun p => (p ⟨w, hwR⟩).2) (enc.apply_symm_apply (mkP bad z₃))
                simp only [evalP, dif_pos hiE] at h1i ⊢
                simp only [enc, Equiv.coe_fn_mk, mkP, dif_neg hwK] at e1 e3
                rw [e3, ← e1]; exact h1i
          · simp only [evalP, dif_neg hiE] at h1i ⊢; exact h1i
        have hw1_in3 : w₁ ∈ z₃ := h23.subset hw1_2
        have hw2_ni1 : w₂ ∉ z₁ := fun h => hw2_2 (h12.subset h)
        have hft3 := hdom.2 i₀ w₁.1 w₂.1 hw1a hw1b hw2a hw2b hw12
          (Function.update (evalP (mkP bad z₁)) i₀ true)
          (Function.update (evalP (mkP bad z₃)) i₀ false) hmono_13
          (by rw [Function.update_of_ne (hni0_e w₁ hw1a hw1b).1, (heval_edge z₁ w₁ hw1a hw1b).1]; simp [hw1_1])
          (by rw [Function.update_of_ne (hni0_e w₁ hw1a hw1b).2, (heval_edge z₁ w₁ hw1a hw1b).2]; simp [hw1_1])
          (by rw [Function.update_of_ne (hni0_e w₂ hw2a hw2b).1, (heval_edge z₁ w₂ hw2a hw2b).1]; simp [hw2_ni1])
          (by rw [Function.update_of_ne (hni0_e w₂ hw2a hw2b).2, (heval_edge z₁ w₂ hw2a hw2b).2]; simp [hw2_ni1])
          (by rw [Function.update_of_ne (hni0_e w₁ hw1a hw1b).1, (heval_edge z₃ w₁ hw1a hw1b).1]; simp [hw1_in3])
          (by rw [Function.update_of_ne (hni0_e w₁ hw1a hw1b).2, (heval_edge z₃ w₁ hw1a hw1b).2]; simp [hw1_in3])
          (by rw [Function.update_of_ne (hni0_e w₂ hw2a hw2b).1, (heval_edge z₃ w₂ hw2a hw2b).1]; simp [hw2_3])
          (by rw [Function.update_of_ne (hni0_e w₂ hw2a hw2b).2, (heval_edge z₃ w₂ hw2a hw2b).2]; simp [hw2_3])
          hf1t
        rw [hft3] at hf3f; cases hf3f
      have hsp := two_chain_sperner A hno3
      rw [Fintype.card_coe] at hsp
      rw [hsumA]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K.card)).mp hsp |>.trans_eq (mul_comm _ _)
    calc ∑ bad : ({w : Fin v // w ∈ R \ K} → Bool),
            ∑ z : Finset {w : Fin v // w ∈ K}, g (evalP (mkP bad z))
        ≤ ∑ _bad : ({w : Fin v // w ∈ R \ K} → Bool),
            (2 : ℝ) ^ K.card * (2 / Real.sqrt ((K.card : ℝ) + 1)) :=
          Finset.sum_le_sum fun bad _ => hbad_bound bad
      _ = (2 : ℝ) ^ R.card * (2 / Real.sqrt ((K.card : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hKR,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.card_le_card hKR)]
  unfold avgOver; rw [hER_card, hsum_enc]
  rw [← Finset.sum_fiberwise_of_maps_to (g := eqSet) (t := R.powerset) (fun p _ => heq_sub p)]
  calc (1 / (2 : ℝ) ^ (2 * R.card)) * ∑ K ∈ R.powerset,
          ∑ p ∈ Finset.univ.filter (fun p => eqSet p = K), g (evalP p)
      ≤ (1 / (2 : ℝ) ^ (2 * R.card)) * ∑ K ∈ R.powerset,
          (2 : ℝ) ^ R.card * (2 / Real.sqrt ((K.card : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber) (by positivity)
    _ = (1 / (2 : ℝ) ^ R.card) * ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1) := by
        rw [← Finset.mul_sum, ← mul_assoc]; congr 1
        rw [show (2 : ℝ) ^ (2 * R.card) = (2 : ℝ) ^ R.card * (2 : ℝ) ^ R.card by
          rw [two_mul, pow_add]]
        have h2r : (2 : ℝ) ^ R.card ≠ 0 := by positivity
        rw [show 1 / ((2 : ℝ) ^ R.card * (2 : ℝ) ^ R.card) * (2 : ℝ) ^ R.card =
          (1 / (2 : ℝ) ^ R.card) * ((2 : ℝ) ^ R.card / (2 : ℝ) ^ R.card) by ring,
          div_self h2r, mul_one]

private lemma vpair_noise_stab {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hdom : TwoWedgeDom e f) (i₀ : Fin n)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let a := (e i₀).1.1; let b := (e i₀).1.2
    let degS : Finset (Fin n) → Fin v → ℕ := fun S u =>
      (S.filter fun i => (e i).1.1 = u ∨ (e i).1.2 = u).card
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i₀ ∈ S),
      ρ ^ (2 * (max (degS S a) (degS S b) - 1)) *
        S_wpc_entropy_influence_conjecture.fourier f S ^ 2 ≤
      Real.sqrt (8 / ((1 - ρ) * ((v : ℝ) - 1))) *
        avg (fun x => di (fun y => sgn (f y)) i₀ x ^ 2) := by
  intro a b degS
  let W : Finset (Fin v) := (Finset.univ.erase a).erase b
  have hab : a ≠ b := ne_of_lt (e i₀).2
  have hWcard : W.card = v - 2 := by
    have hb : b ∈ (Finset.univ : Finset (Fin v)).erase a := by simp [hab.symm]
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  have hv2 : 2 ≤ v := by
    have h1 : a.val < b.val := (e i₀).2; omega
  let g : (Fin n → Bool) → ℝ := di (fun y => sgn (f y)) i₀
  have hg_bool : ∀ x, g x = 0 ∨ g x = 1 := di_twoWedge_bool e f hdom i₀
  have hg_sq : ∀ x, g x ^ 2 = g x := fun x => by rcases hg_bool x with h | h <;> simp [h]
  have hg_nn : ∀ x, 0 ≤ g x := fun x => by rcases hg_bool x with h | h <;> simp [h]
  obtain ⟨_, hP_disj, _⟩ := vpairP_props e i₀
  let ER : Finset (Fin v) → Finset (Fin n) := fun R => R.biUnion (vpairP e i₀)
  let gR : Finset (Fin v) → (Fin n → Bool) → ℝ := fun R => avgOver g (ER R)
  have hgR_avg : ∀ R, avg (gR R) = avg g := fun R => avgOver_avg g (ER R)
  have hfh_gR : ∀ R (T : Finset (Fin n)), fh (gR R) T = if Disjoint T (ER R) then fh g T else 0 :=
    fun R T => avgOver_fh g (ER R) T
  have hgR_pt : ∀ R ⊆ W, ∀ x, gR R x ≤
      (1 / (2 : ℝ) ^ R.card) * ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1) :=
    fun R hRW x => vpair_gR_pt_bound e f hdom i₀ R hRW x
  have hR_bound : ∀ R ⊆ W, avg (fun x => gR R x ^ 2) ≤
      avg (fun x => g x ^ 2) * ((1 / (2 : ℝ) ^ R.card) *
        ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1)) := by
    intro R hRW
    have hgR_nn : ∀ x, 0 ≤ gR R x := fun x =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hg_nn _)
    calc avg (fun x => gR R x ^ 2)
        ≤ avg (fun x => gR R x * ((1 / (2 : ℝ) ^ R.card) *
            ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1))) :=
          avg_mono fun x => by rw [sq]; exact mul_le_mul_of_nonneg_left (hgR_pt R hRW x) (hgR_nn x)
      _ = avg (gR R) * ((1 / (2 : ℝ) ^ R.card) *
            ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1)) := by
          rw [show (fun x => gR R x * ((1 / (2 : ℝ) ^ R.card) *
              ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1))) =
            fun x => ((1 / (2 : ℝ) ^ R.card) *
              ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1)) * gR R x from
            funext fun _ => mul_comm _ _, avg_const_mul, mul_comm]
      _ = avg (fun x => g x ^ 2) * ((1 / (2 : ℝ) ^ R.card) *
            ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1)) := by
          rw [hgR_avg R, show (fun x => g x ^ 2) = g from funext hg_sq]
  -- Average over R ⊆ W with weights (1 - ρ)^|R| * ρ^(|W| - |R|)
  have hwt_nn : ∀ R ∈ W.powerset, 0 ≤ (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) := fun _ _ =>
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ0 _)
  have havg_R : ∑ R ∈ W.powerset, (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) *
      avg (fun x => gR R x ^ 2) ≤
      avg (fun x => g x ^ 2) * Real.sqrt (8 / ((1 - ρ) * ((v : ℝ) - 1))) := by
    set q := (1 - ρ) / 2
    have hq0 : 0 < q := by unfold q; linarith
    have hq1 : q ≤ 1 := by unfold q; linarith
    have hK_marg : ∑ R ∈ W.powerset, (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) *
        ((1 / (2 : ℝ) ^ R.card) * ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1)) =
        ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
          (2 / Real.sqrt ((K.card : ℝ) + 1)) := by
      have h1 : ∀ R ∈ W.powerset, (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) *
          ((1 / (2 : ℝ) ^ R.card) * ∑ K ∈ R.powerset, 2 / Real.sqrt ((K.card : ℝ) + 1)) =
          ∑ K ∈ W.powerset, if K ⊆ R then
            q ^ R.card * ρ ^ (W.card - R.card) * (2 / Real.sqrt ((K.card : ℝ) + 1)) else 0 := by
        intro R hR
        rw [← Finset.sum_filter]
        have hf : W.powerset.filter (fun K => K ⊆ R) = R.powerset := by
          ext K; simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hR), h⟩⟩
        rw [hf, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        have hqR : q ^ R.card = (1 - ρ) ^ R.card * (1 / (2 : ℝ) ^ R.card) := by
          unfold q; rw [div_pow]; ring
        rw [hqR]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hKW : K ⊆ W := Finset.mem_powerset.mp hK
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      have hbij : ∑ R ∈ W.powerset.filter (fun R => K ⊆ R), q ^ R.card * ρ ^ (W.card - R.card) =
          q ^ K.card * ∑ S ∈ (W \ K).powerset,
            ∏ w ∈ W \ K, (if w ∈ S then q else ρ) := by
        rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun S _ => K ∪ S) ?_ ?_ ?_ ?_
        · intro S hS
          have hSW : S ⊆ W \ K := Finset.mem_powerset.mp hS
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hKW (hSW.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hd1 : Disjoint K S₁ := Disjoint.mono_right (Finset.mem_powerset.mp hS₁) Finset.disjoint_sdiff
          have hd2 : Disjoint K S₂ := Disjoint.mono_right (Finset.mem_powerset.mp hS₂) Finset.disjoint_sdiff
          have := congrArg (fun R => R \ K) heq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_powerset] at hR
          exact ⟨R \ K, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hR.1 le_rfl),
            Finset.union_sdiff_of_subset hR.2⟩
        · intro S hS
          have hSW : S ⊆ W \ K := Finset.mem_powerset.mp hS
          have hd : Disjoint K S := Disjoint.mono_right hSW Finset.disjoint_sdiff
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
            Finset.card_union_of_disjoint hd, pow_add]
          have hf1 : ((W \ K).filter (fun w => w ∈ S)).card = S.card := by
            congr 1; ext w; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSW h, h⟩⟩
          have hf2 : ((W \ K).filter (fun w => w ∉ S)).card = W.card - (K.card + S.card) := by
            have he : (W \ K).filter (fun w => w ∉ S) = (W \ K) \ S := by
              ext w; simp [Finset.mem_sdiff]
            rw [he, Finset.card_sdiff, Finset.inter_eq_left.mpr hSW,
              Finset.card_sdiff, Finset.inter_eq_left.mpr hKW]; omega
          rw [hf1, hf2]; ring
      rw [hbij, sum_powerset_prod_ite, Finset.prod_const,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hKW,
        show q + ρ = 1 - q by unfold q; ring]
    have hsum_step : ∑ R ∈ W.powerset, (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) *
        avg (fun x => gR R x ^ 2) ≤
        avg (fun x => g x ^ 2) * ∑ K ∈ W.powerset,
          q ^ K.card * (1 - q) ^ (W.card - K.card) * (2 / Real.sqrt ((K.card : ℝ) + 1)) := by
      rw [← hK_marg, Finset.mul_sum]
      refine Finset.sum_le_sum fun R hR => ?_
      have := mul_le_mul_of_nonneg_left (hR_bound R (Finset.mem_powerset.mp hR)) (hwt_nn R hR)
      linarith
    -- Cauchy-Schwarz on the K sum
    have hcs : (∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
          (2 / Real.sqrt ((K.card : ℝ) + 1))) ^ 2 ≤
        4 * ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
          (1 / ((K.card : ℝ) + 1)) := by
      have hp1 : ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) = 1 := by
        have h : ∀ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) =
            ∏ w ∈ W, (if w ∈ K then q else 1 - q) := fun K hK => by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have h1 : (W.filter (fun w => w ∈ K)).card = K.card := by
            congr 1; ext w; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hK h, h⟩⟩
          have h2 : (W.filter (fun w => w ∉ K)).card = W.card - K.card := by
            have : W.filter (fun w => w ∉ K) = W \ K := by ext w; simp [Finset.mem_sdiff]
            rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hK)]
          rw [h1, h2]
        rw [Finset.sum_congr rfl h, sum_powerset_prod_ite]
        exact Finset.prod_eq_one fun _ _ => by ring
      let aK : Finset (Fin v) → ℝ := fun K => Real.sqrt (q ^ K.card * (1 - q) ^ (W.card - K.card))
      let bK : Finset (Fin v) → ℝ := fun K =>
        Real.sqrt (q ^ K.card * (1 - q) ^ (W.card - K.card)) * (2 / Real.sqrt ((K.card : ℝ) + 1))
      have hqnn : ∀ K : Finset (Fin v), 0 ≤ q ^ K.card * (1 - q) ^ (W.card - K.card) := fun K =>
        mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (by linarith) _)
      have habK : ∀ K, aK K * bK K =
          q ^ K.card * (1 - q) ^ (W.card - K.card) * (2 / Real.sqrt ((K.card : ℝ) + 1)) := fun K => by
        unfold aK bK; rw [← mul_assoc, Real.mul_self_sqrt (hqnn K)]
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq W.powerset aK bK
      simp_rw [habK] at hcs0
      have ha2 : ∑ K ∈ W.powerset, aK K ^ 2 = 1 := by
        rw [← hp1]; exact Finset.sum_congr rfl fun K _ => Real.sq_sqrt (hqnn K)
      have hb2 : ∑ K ∈ W.powerset, bK K ^ 2 =
          4 * ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
            (1 / ((K.card : ℝ) + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ => ?_
        unfold bK; rw [mul_pow, Real.sq_sqrt (hqnn K), div_pow (2 : ℝ), Real.sq_sqrt (by positivity)]; ring
      rw [ha2, hb2, one_mul] at hcs0; exact hcs0
    have hbin := binom_inv_succ_le W hq0 hq1
    have hsqrt_le : ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
          (2 / Real.sqrt ((K.card : ℝ) + 1)) ≤ Real.sqrt (8 / ((1 - ρ) * ((v : ℝ) - 1))) := by
      have hsq : (∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
            (2 / Real.sqrt ((K.card : ℝ) + 1))) ^ 2 ≤ 8 / ((1 - ρ) * ((v : ℝ) - 1)) := by
        have hW1 : (W.card : ℝ) + 1 = (v : ℝ) - 1 := by
          rw [hWcard, Nat.cast_sub hv2]; push_cast; ring
        have h4 : 4 * (1 / (((W.card : ℝ) + 1) * q)) = 8 / ((1 - ρ) * ((v : ℝ) - 1)) := by
          rw [hW1]; unfold q; field_simp; ring
        linarith
      have hnn : 0 ≤ ∑ K ∈ W.powerset, q ^ K.card * (1 - q) ^ (W.card - K.card) *
          (2 / Real.sqrt ((K.card : ℝ) + 1)) := Finset.sum_nonneg fun _ _ => by positivity
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq hnn] at this
    exact hsum_step.trans (mul_le_mul_of_nonneg_left hsqrt_le (avg_nonneg fun _ => sq_nonneg _))
  -- Lower bound LHS by Fourier expansion of gR R
  have hlhs_eq : ∑ R ∈ W.powerset, (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) *
      avg (fun x => gR R x ^ 2) =
      ∑ T : Finset (Fin n),
        ρ ^ (W.filter fun w => (T ∩ vpairP e i₀ w).Nonempty).card * fh g T ^ 2 := by
    have hparsR : ∀ R, avg (fun x => gR R x ^ 2) =
        ∑ T : Finset (Fin n), if Disjoint T (ER R) then fh g T ^ 2 else 0 := fun R => by
      rw [← parseval]; refine Finset.sum_congr rfl fun T _ => ?_
      rw [hfh_gR R T]; split_ifs <;> simp
    simp_rw [hparsR, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hdisj_iff : ∀ R ∈ W.powerset,
        Disjoint T (ER R) ↔ ∀ w ∈ W, (T ∩ vpairP e i₀ w).Nonempty → w ∉ R := by
      intro R hR; unfold ER; rw [Finset.disjoint_biUnion_right]
      constructor
      · intro h w _ hne hwR; obtain ⟨i, hi⟩ := hne
        exact Finset.disjoint_left.mp (h w hwR) (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
      · intro h w hwR; rw [Finset.disjoint_left]; intro i hiT hiP
        exact h w (Finset.mem_powerset.mp hR hwR) ⟨i, Finset.mem_inter.mpr ⟨hiT, hiP⟩⟩ hwR
    have hterm : ∀ R ∈ W.powerset,
        (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) * (if Disjoint T (ER R) then fh g T ^ 2 else 0) =
        (∏ w ∈ W, if w ∈ R then (if (T ∩ vpairP e i₀ w).Nonempty then 0 else 1 - ρ) else ρ) * fh g T ^ 2 := by
      intro R hR
      by_cases hd : Disjoint T (ER R)
      · rw [if_pos hd]
        have hall := (hdisj_iff R hR).mp hd
        have hp : ∏ w ∈ W, (if w ∈ R then (if (T ∩ vpairP e i₀ w).Nonempty then (0 : ℝ) else 1 - ρ) else ρ) =
            (1 - ρ) ^ R.card * ρ ^ (W.card - R.card) := by
          have hc : ∀ w ∈ W, (if w ∈ R then (if (T ∩ vpairP e i₀ w).Nonempty then (0 : ℝ) else 1 - ρ) else ρ) =
              if w ∈ R then 1 - ρ else ρ := fun w hw => by
            by_cases hwR : w ∈ R
            · have hnot : ¬ (T ∩ vpairP e i₀ w).Nonempty := fun hne => hall w hw hne hwR
              simp [hwR, hnot]
            · simp [hwR]
          rw [Finset.prod_congr rfl hc, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have h1 : (W.filter (fun w => w ∈ R)).card = R.card := by
            congr 1; ext w; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hR h, h⟩⟩
          have h2 : (W.filter (fun w => w ∉ R)).card = W.card - R.card := by
            have : W.filter (fun w => w ∉ R) = W \ R := by ext w; simp [Finset.mem_sdiff]
            rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hR)]
          rw [h1, h2]
        rw [hp]
      · rw [if_neg hd, mul_zero]
        have hnot := (hdisj_iff R hR).not.mp hd; push Not at hnot
        obtain ⟨w, hwW, hne, hwR⟩ := hnot
        have hz : ∏ w' ∈ W, (if w' ∈ R then (if (T ∩ vpairP e i₀ w').Nonempty then (0 : ℝ) else 1 - ρ) else ρ) = 0 :=
          Finset.prod_eq_zero hwW (by simp [hwR, hne])
        rw [hz, zero_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_powerset_prod_ite]
    congr 1
    have hp : ∀ w ∈ W, (if (T ∩ vpairP e i₀ w).Nonempty then (0 : ℝ) else 1 - ρ) + ρ =
        if (T ∩ vpairP e i₀ w).Nonempty then ρ else 1 := fun w _ => by split_ifs <;> ring
    rw [Finset.prod_congr rfl hp, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  -- Compare m(T) ≤ 2 * (max (degS (insert i₀ T) a) (degS (insert i₀ T) b) - 1)
  have hsum_le : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i₀ ∈ S),
      ρ ^ (2 * (max (degS S a) (degS S b) - 1)) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 ≤
      ∑ T : Finset (Fin n), ρ ^ (W.filter fun w => (T ∩ vpairP e i₀ w).Nonempty).card * fh g T ^ 2 := by
    have hrhs : ∑ T : Finset (Fin n), ρ ^ (W.filter fun w => (T ∩ vpairP e i₀ w).Nonempty).card * fh g T ^ 2 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i₀ ∉ T),
          ρ ^ (W.filter fun w => (T ∩ vpairP e i₀ w).Nonempty).card *
            S_wpc_entropy_influence_conjecture.fourier f (insert i₀ T) ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin n) => i₀ ∉ T) Finset.univ)]
      · refine Finset.sum_congr rfl fun T hT => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rw [fh_di, if_neg hT]; rfl
      · intro T _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        rw [fh_di, if_pos hnot]; norm_num
    rw [hrhs]
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i₀ ∈ S),
        ρ ^ (2 * (max (degS S a) (degS S b) - 1)) *
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i₀ ∉ T),
          ρ ^ (2 * (max (degS (insert i₀ T) a) (degS (insert i₀ T) b) - 1)) *
            S_wpc_entropy_influence_conjecture.fourier f (insert i₀ T) ^ 2 := by
      symm; refine Finset.sum_bij (fun T _ => insert i₀ T) ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
        have := congrArg (fun S => S.erase i₀) heq
        simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact ⟨S.erase i₀, by simp, Finset.insert_erase hS⟩
      · intro _ _; rfl
    rw [hbij]; refine Finset.sum_le_sum fun T hT => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1.le ?_) (sq_nonneg _)
    let Fa := T.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a
    let Fb := T.filter fun i => (e i).1.1 = b ∨ (e i).1.2 = b
    have hsub_u : (W.filter fun w => (T ∩ vpairP e i₀ w).Nonempty).card ≤ (Fa ∪ Fb).card := by
      have hinj : ∀ w ∈ W.filter (fun w => (T ∩ vpairP e i₀ w).Nonempty), ∃ i ∈ Fa ∪ Fb, i ∈ vpairP e i₀ w := by
        intro w hw
        have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hw).2
        have hiT : i ∈ T := (Finset.mem_inter.mp hi).1
        have hiP : i ∈ vpairP e i₀ w := (Finset.mem_inter.mp hi).2
        have hwb : w ≠ b := Finset.ne_of_mem_erase hwW
        have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwW)
        rw [vpairP_eq e i₀ hwa hwb] at hiP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiP
        refine ⟨i, ?_, (Finset.mem_inter.mp hi).2⟩
        rcases hiP with rfl | rfl
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiT, ?_⟩)
          have h := edgeOf_ends e a w hwa.symm
          have ha_mem : a ∈ ({(e (edgeOf e a w hwa.symm)).1.1, (e (edgeOf e a w hwa.symm)).1.2} : Finset (Fin v)) :=
            h.symm ▸ by simp
          simpa [eq_comm] using ha_mem
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiT, ?_⟩)
          have h := edgeOf_ends e b w hwb.symm
          have hb_mem : b ∈ ({(e (edgeOf e b w hwb.symm)).1.1, (e (edgeOf e b w hwb.symm)).1.2} : Finset (Fin v)) :=
            h.symm ▸ by simp
          simpa [eq_comm] using hb_mem
      classical
      let f_pick : Fin v → Fin n := fun w =>
        if h : w ∈ W.filter (fun w => (T ∩ vpairP e i₀ w).Nonempty) then (hinj w h).choose else i₀
      refine Finset.card_le_card_of_injOn f_pick (fun w hw => by
        have hw' := Finset.mem_coe.mp hw
        simp only [Finset.mem_coe, f_pick, dif_pos hw']
        exact (hinj w hw').choose_spec.1) ?_
      intro w₁ hw1 w₂ hw2 heq
      have hw1' := Finset.mem_coe.mp hw1
      have hw2' := Finset.mem_coe.mp hw2
      by_contra hne
      simp only [f_pick, dif_pos hw1', dif_pos hw2'] at heq
      have h1 := (hinj w₁ hw1').choose_spec.2
      have h2 := (hinj w₂ hw2').choose_spec.2
      rw [heq] at h1
      exact Finset.disjoint_left.mp
        (hP_disj w₁ (Finset.mem_filter.mp hw1').1 w₂ (Finset.mem_filter.mp hw2').1 hne) h1 h2
    have hda : degS (insert i₀ T) a = Fa.card + 1 := by
      unfold degS Fa; rw [Finset.filter_insert, if_pos (Or.inl rfl),
        Finset.card_insert_of_notMem (fun h => hT (Finset.mem_filter.mp h).1)]
    have hdb : degS (insert i₀ T) b = Fb.card + 1 := by
      unfold degS Fb; rw [Finset.filter_insert, if_pos (Or.inr rfl),
        Finset.card_insert_of_notMem (fun h => hT (Finset.mem_filter.mp h).1)]
    have hcu : (Fa ∪ Fb).card ≤ Fa.card + Fb.card := Finset.card_union_le Fa Fb
    omega
  linarith [hsum_le, hlhs_eq, havg_R]

private lemma harmonic_le_log_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) + 1 := by
  have hpos : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (k : ℝ) + 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Finset.sum_range_succ]
      cases k with
      | zero => simp
      | succ r =>
        have ih' := ih (by omega)
        have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hstep : 1 / ((r : ℝ) + 2) ≤ Real.log (((r : ℝ) + 2) / ((r : ℝ) + 1)) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hr1 hr2)
          rw [Real.log_div hr1.ne' hr2.ne'] at h
          rw [Real.log_div hr2.ne' hr1.ne']
          have hsub : 1 - ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 / ((r : ℝ) + 2) := by
            rw [sub_eq_iff_eq_add, show (1 : ℝ) / ((r : ℝ) + 2) + ((r : ℝ) + 1) / ((r : ℝ) + 2) =
              ((r : ℝ) + 2) / ((r : ℝ) + 2) by ring, div_self hr2.ne']
          linarith
        rw [Real.log_div hr2.ne' hr1.ne'] at hstep
        push_cast at ih' ⊢
        rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring]
        linarith
  cases m with
  | zero => simp
  | succ k =>
    have h1 := hpos (k + 1) (by omega)
    have hlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

private lemma harmonic_integral_lb {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (D : ℕ) :
    Real.log (1 / c) - ∑ j ∈ Finset.range D, (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∫ x in c..1, (1 - x) ^ D / x := by
  have hcont_inv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc c 1) :=
    continuousOn_inv₀.mono fun x hx => by
      rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne'
  have hcont_pow : ContinuousOn (fun x : ℝ => (1 - x) ^ D / x) (Set.uIcc c 1) :=
    ((continuousOn_const.sub continuousOn_id).pow D).div continuousOn_id fun x hx => by
      rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne'
  have hlog : ∫ x in c..1, x⁻¹ = Real.log (1 / c) :=
    integral_inv_of_pos hc0 one_pos
  have hgeom_pt : ∀ x : ℝ, x ≠ 0 →
      x⁻¹ - (1 - x) ^ D / x = ∑ j ∈ Finset.range D, (1 - x) ^ j := by
    intro x hx
    have h := geom_sum_mul (1 - x) D
    have h1 : (1 - x) - 1 = -x := by ring
    rw [h1] at h
    have h2 : (∑ j ∈ Finset.range D, (1 - x) ^ j) * x = 1 - (1 - x) ^ D := by linarith
    field_simp; linarith
  have hsub : Real.log (1 / c) - ∫ x in c..1, (1 - x) ^ D / x =
      ∫ x in c..1, ∑ j ∈ Finset.range D, (1 - x) ^ j := by
    rw [← hlog, ← intervalIntegral.integral_sub (hcont_inv.intervalIntegrable) (hcont_pow.intervalIntegrable)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hc1] at hx
    exact hgeom_pt x (lt_of_lt_of_le hc0 hx.1).ne'
  have hle_01 : ∫ x in c..1, ∑ j ∈ Finset.range D, (1 - x) ^ j ≤
      ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range D, (1 - x) ^ j := by
    have hcont_sum : Continuous (fun x : ℝ => ∑ j ∈ Finset.range D, (1 - x) ^ j) :=
      continuous_finsetSum _ fun j _ => (continuous_const.sub continuous_id).pow j
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_sum.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
      (hcont_sum.intervalIntegrable (μ := MeasureTheory.volume) c 1)
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..c, ∑ j ∈ Finset.range D, (1 - x) ^ j :=
      intervalIntegral.integral_nonneg hc0.le fun x hx =>
        Finset.sum_nonneg fun j _ => pow_nonneg (by linarith [hx.2]) j
    linarith
  have heval : ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range D, (1 - x) ^ j =
      ∑ j ∈ Finset.range D, (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [intervalIntegral.integral_finsetSum (f := fun j x => (1 - x) ^ j) fun j _ =>
      ((continuous_const.sub continuous_id).pow j).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := intervalIntegral.integral_comp_sub_left (fun u => u ^ j) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at h
    rw [h, integral_pow]; norm_num
  linarith

private lemma sqrt_integral_ub {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫ x in c..1, Real.sqrt (c / x) / x ≤ 2 := by
  have hF : ∀ x ∈ Set.uIcc c 1,
      HasDerivAt (fun t : ℝ => -2 * Real.sqrt c * t ^ (-(1 / 2 : ℝ)))
        (Real.sqrt (c / x) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hc1] at hx
    have hxp : 0 < x := lt_of_lt_of_le hc0 hx.1
    have hd := ((hasDerivAt_id' x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hxp.ne')).const_mul
      (-2 * Real.sqrt c)
    have hval : -2 * Real.sqrt c * (1 * -(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) =
        Real.sqrt (c / x) / x := by
      rw [Real.sqrt_div hc0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have hxpow : x ^ (-(1 / 2 : ℝ) - 1) = (x ^ (1 / 2 : ℝ))⁻¹ / x := by
        rw [← Real.rpow_neg hxp.le, div_eq_mul_inv (x ^ (-(1 / 2 : ℝ))) x,
          ← Real.rpow_neg_one x, ← Real.rpow_add hxp]
        rfl
      rw [hxpow]; ring
    rw [← hval]
    exact hd
  have hcont : ContinuousOn (fun x : ℝ => Real.sqrt (c / x) / x) (Set.uIcc c 1) :=
    ((continuousOn_const.div continuousOn_id fun x hx => by
      rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne').sqrt).div
      continuousOn_id fun x hx => by
        rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  rw [Real.one_rpow, Real.rpow_neg hc0.le, ← Real.sqrt_eq_rpow]
  have hsc : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hc0).ne'
  have hsimp : -2 * Real.sqrt c * 1 - -2 * Real.sqrt c * (Real.sqrt c)⁻¹ = 2 - 2 * Real.sqrt c := by
    calc -2 * Real.sqrt c * 1 - -2 * Real.sqrt c * (Real.sqrt c)⁻¹
        = 2 * (Real.sqrt c * (Real.sqrt c)⁻¹) - 2 * Real.sqrt c := by ring
      _ = 2 - 2 * Real.sqrt c := by rw [hsc]; ring
  rw [hsimp]; linarith [Real.sqrt_nonneg c]

private lemma log_maxdeg_le {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hdom : TwoWedgeDom e f) :
    let degS : Finset (Fin n) → Fin v → ℕ := fun S u =>
      (S.filter fun i => (e i).1.1 = u ∨ (e i).1.2 = u).card
    ∑ S : Finset (Fin n),
      S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ)) ≤
      (835 / 100 : ℝ) * totalInfluence f := by
  intro degS
  have hInn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2p : 0 < Real.log 2 := by linarith
  by_cases hv : v ≤ 9
  · have hstep : ∀ S : Finset (Fin n),
        S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ)) ≤
        (835 / 100 : ℝ) * ((S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2) := by
      intro S
      have hterm : ∀ i ∈ S,
          Real.logb 2 (((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ)) ≤ 3 := by
        intro i hi
        have hM1 : 1 ≤ max (degS S (e i).1.1) (degS S (e i).1.2) :=
          le_trans (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, Or.inl rfl⟩⟩) (le_max_left _ _)
        have hv2 : 2 ≤ v := by have := (e i).2; omega
        have hle8 : ((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ) ≤ 8 := by
          have h1 : (1 : ℝ) ≤ (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ) := by exact_mod_cast hM1
          have hv9 : (v : ℝ) ≤ 9 := by exact_mod_cast hv
          rw [div_le_iff₀ (by linarith)]; linarith
        have hpos : 0 < ((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ) := by
          have hv2' : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
          have hM1' : (1 : ℝ) ≤ (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ) := by exact_mod_cast hM1
          exact div_pos (by linarith) (by linarith)
        calc Real.logb 2 (((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ))
            ≤ Real.logb 2 8 := Real.logb_le_logb_of_le one_lt_two hpos hle8
          _ = 3 := by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]; norm_num
      have hs : ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ)) ≤
          3 * (S.card : ℝ) := by
        calc _ ≤ ∑ _i ∈ S, (3 : ℝ) := Finset.sum_le_sum hterm
          _ = 3 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have := mul_le_mul_of_nonneg_left hs (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S))
      nlinarith [sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S), Nat.cast_nonneg (α := ℝ) S.card]
    calc _ ≤ ∑ S, (835 / 100 : ℝ) * ((S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2) :=
          Finset.sum_le_sum fun S _ => hstep S
      _ = (835 / 100 : ℝ) * totalInfluence f := (Finset.mul_sum _ _ _).symm
  · push Not at hv
    set c : ℝ := 8 / ((v : ℝ) - 1)
    have hv1 : (9 : ℝ) ≤ (v : ℝ) - 1 := by
      have : (10 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    have hc0 : 0 < c := by unfold c; positivity
    have hc1 : c ≤ 1 := by unfold c; rw [div_le_one (by linarith)]; linarith
    have hcoord : ∀ i₀ : Fin n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i₀ ∈ S),
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.log (((v : ℝ) - 1) / (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) : ℝ)) ≤
        (4 * Real.log 2 + 3) * avg (fun x => di (fun y => sgn (f y)) i₀ x ^ 2) := by
      intro i₀
      let F := Finset.univ.filter (fun S : Finset (Fin n) => i₀ ∈ S)
      have hIi_eq : avg (fun x => di (fun y => sgn (f y)) i₀ x ^ 2) =
          ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
        rw [← parseval]; simp_rw [fh_di]
        have hsq : ∀ T : Finset (Fin n),
            (if i₀ ∈ T then (0 : ℝ) else fh (fun y => sgn (f y)) (insert i₀ T)) ^ 2 =
            if i₀ ∉ T then S_wpc_entropy_influence_conjecture.fourier f (insert i₀ T) ^ 2 else 0 :=
          fun T => by by_cases hi : i₀ ∈ T <;> simp [hi, fh, avg, chi, S_wpc_entropy_influence_conjecture.fourier]
        simp_rw [hsq, ← Finset.sum_filter]
        refine Finset.sum_bij (fun T _ => insert i₀ T) ?_ ?_ ?_ ?_
        · intro _ _; simp [F]
        · intro T₁ hT₁ T₂ hT₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
          have := congrArg (fun S => S.erase i₀) heq
          simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
        · intro S hS; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          exact ⟨S.erase i₀, by simp, Finset.insert_erase hS⟩
        · intro _ _; rfl
      have hpt_S : ∀ S ∈ F,
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.log (((v : ℝ) - 1) / (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) : ℝ)) ≤
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 * (4 * Real.log 2 + 1) +
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            ∫ x in c..1, (1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x := by
        intro S hS
        have hiS : i₀ ∈ S := (Finset.mem_filter.mp hS).2
        set k := max (degS S (e i₀).1.1) (degS S (e i₀).1.2)
        have hk1 : 1 ≤ k := le_trans (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hiS, Or.inl rfl⟩⟩)
          (le_max_left _ _)
        have hharm := harmonic_integral_lb hc0 hc1 (2 * (k - 1))
        have hH := harmonic_le_log_add_one (2 * (k - 1))
        have hlog_k : Real.log (((2 * (k - 1) : ℕ) : ℝ) + 1) ≤ Real.log 2 + Real.log (k : ℝ) := by
          rw [← Real.log_mul two_pos.ne' (by exact_mod_cast (by omega : k ≠ 0) : (k : ℝ) ≠ 0)]
          refine Real.log_le_log (by positivity) ?_
          have : 2 * (k - 1) + 1 ≤ 2 * k := by omega
          exact_mod_cast this
        have hlog_split : Real.log (((v : ℝ) - 1) / (k : ℝ)) =
            Real.log (1 / c) + 3 * Real.log 2 - Real.log (k : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have h1c : 1 / c = ((v : ℝ) - 1) / 8 := by unfold c; field_simp
          rw [h1c, Real.log_div (by linarith) hkpos.ne', Real.log_div (by linarith) (by norm_num),
            show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
          push_cast; ring
        have hbound : Real.log (((v : ℝ) - 1) / (k : ℝ)) ≤
            4 * Real.log 2 + 1 + ∫ x in c..1, (1 - x) ^ (2 * (k - 1)) / x := by linarith
        have hmul := mul_le_mul_of_nonneg_left hbound
          (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S))
        rw [mul_add] at hmul
        simpa only [k, Nat.cast_max] using hmul
      have hsum_int : ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            ∫ x in c..1, (1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x ≤
          2 * avg (fun x => di (fun y => sgn (f y)) i₀ x ^ 2) := by
        have hint : ∀ S ∈ F, IntervalIntegrable
            (fun x : ℝ => S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x))
            MeasureTheory.volume c 1 := fun S _ =>
          (continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).pow _).div
            continuousOn_id fun x hx => by
              rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne')).intervalIntegrable
        have hswap : ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ∫ x in c..1, (1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x =
            ∫ x in c..1, ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x) := by
          simp_rw [← intervalIntegral.integral_const_mul]
          exact (intervalIntegral.integral_finsetSum hint).symm
        rw [hswap]
        have hpt_x : ∀ x ∈ Set.Icc c 1,
            ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x) ≤
            avg (fun y => di (fun z => sgn (f z)) i₀ y ^ 2) * (Real.sqrt (c / x) / x) := by
          intro x hx
          have hxp : 0 < x := lt_of_lt_of_le hc0 hx.1
          have hst := vpair_noise_stab e f hdom i₀ (ρ := 1 - x) (by linarith [hx.2]) (by linarith)
          rw [show 1 - (1 - x) = x by ring, show 8 / (x * ((v : ℝ) - 1)) = c / x by
            unfold c; field_simp] at hst
          have hdiv := div_le_div_of_nonneg_right hst hxp.le
          have hl : (∑ S ∈ F, (1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) *
              S_wpc_entropy_influence_conjecture.fourier f S ^ 2) / x =
              ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
                ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ => by ring
          rw [hl] at hdiv; linarith [show Real.sqrt (c / x) *
            avg (fun y => di (fun z => sgn (f z)) i₀ y ^ 2) / x =
            avg (fun y => di (fun z => sgn (f z)) i₀ y ^ 2) * (Real.sqrt (c / x) / x) by ring]
        have hrhs_int : IntervalIntegrable (fun x : ℝ =>
            avg (fun y => di (fun z => sgn (f z)) i₀ y ^ 2) * (Real.sqrt (c / x) / x))
            MeasureTheory.volume c 1 :=
          (continuousOn_const.mul (((continuousOn_const.div continuousOn_id fun x hx => by
            rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne').sqrt).div
            continuousOn_id fun x hx => by
              rw [Set.uIcc_of_le hc1] at hx; exact (lt_of_lt_of_le hc0 hx.1).ne')).intervalIntegrable
        have hsum_int_fn : IntervalIntegrable
            (fun x : ℝ => ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x))
            MeasureTheory.volume c 1 := by
          have heq : (∑ S ∈ F, fun x : ℝ => S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x)) =
            fun x : ℝ => ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ((1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x) :=
            funext fun x => Finset.sum_apply x F _
          rw [← heq]
          exact IntervalIntegrable.sum F hint
        have hmono := intervalIntegral.integral_mono_on hc1 hsum_int_fn hrhs_int hpt_x
        rw [intervalIntegral.integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (sqrt_integral_ub hc0 hc1)
          (avg_nonneg fun _ => sq_nonneg _) |>.trans_eq (mul_comm _ _))
      calc ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              Real.log (((v : ℝ) - 1) / (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) : ℝ))
          ≤ (∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2) * (4 * Real.log 2 + 1) +
            ∑ S ∈ F, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              ∫ x in c..1, (1 - x) ^ (2 * (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) - 1)) / x := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum hpt_S
        _ ≤ (4 * Real.log 2 + 3) * avg (fun x => di (fun y => sgn (f y)) i₀ x ^ 2) := by
            rw [← hIi_eq]; linarith
    have hsum := Finset.sum_le_sum fun i₀ (_ : i₀ ∈ Finset.univ) => hcoord i₀
    rw [← Finset.mul_sum, sum_avg_di_sq] at hsum
    have hswap_sum : ∑ i₀ : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i₀ ∈ S),
        S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.log (((v : ℝ) - 1) / (max (degS S (e i₀).1.1) (degS S (e i₀).1.2) : ℝ)) =
        (∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS S (e i).1.1) (degS S (e i).1.2) : ℝ))) *
          Real.log 2 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (fun i : Fin n => i ∈ S) = S by ext i; simp,
        ← Finset.mul_sum, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      unfold Real.logb; field_simp
    rw [hswap_sum] at hsum
    have hIeq : ∑ S : Finset (Fin n), (S.card : ℝ) * fh (fun y => sgn (f y)) S ^ 2 = totalInfluence f := rfl
    rw [hIeq] at hsum
    nlinarith

/-! ### Part 4: Active-Vertex Macro-Entropy `W_vtx ≤ 51 · I(f)` (`#99` Thm 3) -/

private def actV {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) : Finset (Fin v) :=
  Finset.univ.filter fun u => ∃ i ∈ S, (e i).1.1 = u ∨ (e i).1.2 = u

private lemma actV_card_le_two_mul {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) : (actV e S).card ≤ 2 * S.card := by
  have hsub : actV e S ⊆ S.biUnion fun i => {(e i).1.1, (e i).1.2} := by
    intro u hu; simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨i, hiS, he⟩ := hu
    exact Finset.mem_biUnion.mpr ⟨i, hiS, by rcases he with rfl | rfl <;> simp⟩
  calc (actV e S).card ≤ (S.biUnion fun i => ({(e i).1.1, (e i).1.2} : Finset (Fin v))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ S, ({(e i).1.1, (e i).1.2} : Finset (Fin v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum fun i _ => Finset.card_le_two
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_degS_eq_two_mul {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) :
    ∑ u ∈ actV e S, (S.filter fun i => (e i).1.1 = u ∨ (e i).1.2 = u).card = 2 * S.card := by
  have h1 : ∑ u ∈ actV e S, (S.filter fun i => (e i).1.1 = u ∨ (e i).1.2 = u).card =
      ∑ u ∈ actV e S, ∑ i ∈ S, (if (e i).1.1 = u ∨ (e i).1.2 = u then 1 else 0) :=
    Finset.sum_congr rfl fun u _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  calc ∑ i ∈ S, ∑ u ∈ actV e S, (if (e i).1.1 = u ∨ (e i).1.2 = u then 1 else 0)
      = ∑ _i ∈ S, 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hm1 : (e i).1.1 ∈ actV e S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, Or.inl rfl⟩
        have hm2 : (e i).1.2 ∈ actV e S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, Or.inr rfl⟩
        have hne : (e i).1.1 ≠ (e i).1.2 := ne_of_lt (e i).2
        rw [← Finset.sum_filter]
        have hf : (actV e S).filter (fun u => (e i).1.1 = u ∨ (e i).1.2 = u) = {(e i).1.1, (e i).1.2} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h; rcases h.2 with rfl | rfl <;> simp
          · intro h
            rcases h with rfl | rfl
            · exact ⟨hm1, Or.inl rfl⟩
            · exact ⟨hm2, Or.inr rfl⟩
        rw [hf, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hne]
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have haj := ha j (Finset.mem_insert_self j s)
    have hih := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hp1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => by linarith [(ha i (Finset.mem_insert_of_mem hi)).2])
        (fun i hi => by linarith [(ha i (Finset.mem_insert_of_mem hi)).1])
    have hp0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => by linarith [(ha i (Finset.mem_insert_of_mem hi)).2]
    nlinarith

private lemma choose_le_pow_exp (v u : ℕ) (hu : 1 ≤ u) :
    (Nat.choose v u : ℝ) ≤ (Real.exp 1 * (v : ℝ) / (u : ℝ)) ^ u := by
  have h1 : (Nat.choose v u : ℝ) * (u.factorial : ℝ) ≤ (v : ℝ) ^ u := by
    have hnat : ∀ (m k : ℕ), Nat.choose m k * k.factorial ≤ m ^ k := by
      intro m k; induction k generalizing m with
      | zero => simp
      | succ k ih =>
        cases m with
        | zero => simp
        | succ w =>
          have hstep := succ_mul_choose_eq w k
          calc Nat.choose (w + 1) (k + 1) * (k + 1).factorial
              = Nat.choose (w + 1) (k + 1) * ((k + 1) * k.factorial) := by rw [Nat.factorial_succ]
            _ = (Nat.choose (w + 1) (k + 1) * (k + 1)) * k.factorial := by ring
            _ = ((w + 1) * Nat.choose w k) * k.factorial := by rw [← hstep]
            _ = (w + 1) * (Nat.choose w k * k.factorial) := by ring
            _ ≤ (w + 1) * w ^ k := Nat.mul_le_mul_left (w + 1) (ih w)
            _ ≤ (w + 1) * (w + 1) ^ k := Nat.mul_le_mul_left (w + 1) (Nat.pow_le_pow_left (Nat.le_succ w) k)
            _ = (w + 1) ^ (k + 1) := by rw [pow_succ']
    exact_mod_cast hnat v u
  have h2 : (u : ℝ) ^ u / (u.factorial : ℝ) ≤ Real.exp (u : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) u) (u + 1)
    have hmem : u ∈ Finset.range (u + 1) := Finset.mem_range.mpr (Nat.lt_succ_self u)
    exact (Finset.single_le_sum (fun j _ => by positivity) hmem).trans hsum
  have hfact : (0 : ℝ) < (u.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos u
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hexp : Real.exp (u : ℝ) = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, mul_pow, ← hexp]
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (v : ℝ) ^ u / (u : ℝ) ^ u)
  have hleft : (v : ℝ) ^ u / (u : ℝ) ^ u * ((u : ℝ) ^ u / (u.factorial : ℝ)) =
      (v : ℝ) ^ u / (u.factorial : ℝ) := by field_simp
  have hright : (v : ℝ) ^ u / (u : ℝ) ^ u * Real.exp (u : ℝ) =
      Real.exp (u : ℝ) * (v : ℝ) ^ u / (u : ℝ) ^ u := by ring
  rw [hleft, hright] at hmul
  exact ((le_div_iff₀ hfact).mpr h1).trans hmul

private lemma block_var_lp_le {n : ℕ} (E : Finset (Fin n)) (g : (Fin n → Bool) → Bool)
    {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    let Eavg : (Fin n → Bool) → ℝ := fun x =>
      (1 / (2 : ℝ) ^ E.card) * ∑ y : E → Bool, sgn (g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i))
    let Lg : (Fin n → Bool) → ℝ := fun x => sgn (g x) - Eavg x
    avg (fun x => |Lg x| ^ r) ≤ avg (fun x => Lg x ^ 2) := by
  intro Eavg Lg
  -- Fiberwise over E: on each fiber with q = Pr_E[g = false], E[|Lg|^r] = 2^r q(1-q)((1-q)^{r-1}+q^{r-1}) <= 4 q(1-q)
  have hfiber_ineq : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      q * (2 * (1 - q)) ^ r + (1 - q) * (2 * q) ^ r ≤ 4 * q * (1 - q) := by
    intro q hq0 hq1
    rcases hq0.eq_or_lt with rfl | hqp
    · simp [Real.zero_rpow (by linarith : r ≠ 0)]
    rcases hq1.eq_or_lt with rfl | hq1'
    · simp [Real.zero_rpow (by linarith : r ≠ 0)]
    have hconc : (1 - q) ^ (r - 1) + q ^ (r - 1) ≤ 2 ^ (2 - r) := by
      have ha : ((1 - q) ^ (r - 1) + q ^ (r - 1)) / 2 ≤ ((1 - q + q) / 2) ^ (r - 1) := by
        have hc := Real.concaveOn_rpow (by linarith : 0 ≤ r - 1) (by linarith : r - 1 ≤ 1)
        have h := hc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 1 - q)) (Set.mem_Ici.mpr hq0)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        simp only [smul_eq_mul] at h
        have heq1 : (1 / 2 : ℝ) * (1 - q) + (1 / 2 : ℝ) * q = (1 - q + q) / 2 := by ring
        rw [heq1] at h; linarith
      rw [show (1 - q + q) / 2 = (2 : ℝ)⁻¹ by ring, Real.inv_rpow two_pos.le] at ha
      have h2 : 2 * ((2 : ℝ) ^ (r - 1))⁻¹ = (2 : ℝ) ^ (2 - r) := by
        rw [← Real.rpow_neg two_pos.le]
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos]; congr 1; ring
      linarith
    have hfac : q * (2 * (1 - q)) ^ r + (1 - q) * (2 * q) ^ r =
        2 ^ r * q * (1 - q) * ((1 - q) ^ (r - 1) + q ^ (r - 1)) := by
      rw [Real.mul_rpow two_pos.le (by linarith), Real.mul_rpow two_pos.le hqp.le]
      have h1 : (1 - q) ^ r = (1 - q) * (1 - q) ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add (by linarith : 0 < 1 - q), Real.rpow_one]
      have h2 : q ^ r = q * q ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hqp, Real.rpow_one]
      rw [h1, h2]; ring
    rw [hfac]
    have hpow : (2 : ℝ) ^ r * (2 : ℝ) ^ (2 - r) = 4 := by
      rw [← Real.rpow_add two_pos, show r + (2 - r) = (2 : ℝ) by ring]; norm_num
    calc 2 ^ r * q * (1 - q) * ((1 - q) ^ (r - 1) + q ^ (r - 1))
        ≤ 2 ^ r * q * (1 - q) * 2 ^ (2 - r) :=
          mul_le_mul_of_nonneg_left hconc (by positivity)
      _ = 4 * q * (1 - q) := by
          calc 2 ^ r * q * (1 - q) * 2 ^ (2 - r) = (2 ^ r * 2 ^ (2 - r)) * q * (1 - q) := by ring
            _ = 4 * q * (1 - q) := by rw [hpow]
  -- Average over fiber E via avgOver_avg
  have havg_fiber : ∀ H : (Fin n → Bool) → ℝ,
      avg H = (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (1 / (2 : ℝ) ^ E.card) *
        ∑ y : E → Bool, H (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) := fun H =>
    (avgOver_avg H E).symm
  rw [havg_fiber (fun x => |Lg x| ^ r), havg_fiber (fun x => Lg x ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have hEavg_indep : ∀ y : E → Bool,
      Eavg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = Eavg x := fun y => by
    unfold Eavg; congr 1; refine Finset.sum_congr rfl fun z _ => congrArg (sgn ∘ g) (funext fun i => by
      by_cases hi : i ∈ E <;> simp [hi])
  let S_f := Finset.univ.filter fun y : E → Bool =>
    g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false
  set q : ℝ := (S_f.card : ℝ) / (2 : ℝ) ^ E.card
  have h2E : (0 : ℝ) < (2 : ℝ) ^ E.card := by positivity
  have hcard_all : Fintype.card (E → Bool) = 2 ^ E.card := by
    simp
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one h2E).mpr (by
    have hle : S_f.card ≤ 2 ^ E.card := hcard_all ▸ Finset.card_le_univ S_f
    exact_mod_cast hle)
  have hnot_card : (Finset.univ.filter (fun y : E → Bool =>
      ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false)).card =
      2 ^ E.card - S_f.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun y : E → Bool => g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false)
    rw [Finset.card_univ, hcard_all] at h
    change S_f.card + _ = 2 ^ E.card at h
    omega
  have hEavg_eq : Eavg x = 2 * q - 1 := by
    unfold Eavg
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : E → Bool => g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false)]
    have h1 : ∑ y ∈ S_f, sgn (g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)) = (S_f.card : ℝ) := by
      calc _ = ∑ _y ∈ S_f, (1 : ℝ) := Finset.sum_congr rfl fun y hy => by
            rw [(Finset.mem_filter.mp hy).2]; simp [sgn]
        _ = (S_f.card : ℝ) := by simp
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : E → Bool =>
          ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false),
          sgn (g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)) =
        -((2 : ℝ) ^ E.card - (S_f.card : ℝ)) := by
      calc _ = ∑ _y ∈ Finset.univ.filter (fun y : E → Bool =>
              ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false), (-1 : ℝ) :=
            Finset.sum_congr rfl fun y hy => by
              have ht : g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = true :=
                Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hy).2
              rw [ht]; simp [sgn]
        _ = -((2 : ℝ) ^ E.card - (S_f.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hnot_card, Nat.cast_sub (hcard_all ▸ Finset.card_le_univ S_f)]
            push_cast; ring
    rw [h1, h2]; unfold q; field_simp; ring
  have hlhs_f : (1 / (2 : ℝ) ^ E.card) * ∑ y : E → Bool,
      |Lg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)| ^ r =
      q * (2 * (1 - q)) ^ r + (1 - q) * (2 * q) ^ r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : E → Bool => g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false)]
    have h1 : ∑ y ∈ S_f, |Lg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)| ^ r =
        (S_f.card : ℝ) * (2 * (1 - q)) ^ r := by
      calc _ = ∑ _y ∈ S_f, (2 * (1 - q)) ^ r := Finset.sum_congr rfl fun y hy => by
            simp only [Lg, hEavg_indep, hEavg_eq, (Finset.mem_filter.mp hy).2, sgn,
              Bool.false_eq_true, ite_false]
            rw [show 1 - (2 * q - 1) = 2 * (1 - q) by ring, abs_of_nonneg (by linarith)]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : E → Bool =>
          ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false),
          |Lg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i)| ^ r =
        ((2 : ℝ) ^ E.card - (S_f.card : ℝ)) * (2 * q) ^ r := by
      calc _ = ∑ _y ∈ Finset.univ.filter (fun y : E → Bool =>
              ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false), (2 * q) ^ r :=
            Finset.sum_congr rfl fun y hy => by
              have ht := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hy).2
              simp only [Lg, hEavg_indep, hEavg_eq, ht, sgn, ite_true]
              rw [show -1 - (2 * q - 1) = -(2 * q) by ring, abs_neg, abs_of_nonneg (by linarith)]
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, hnot_card, Nat.cast_sub (hcard_all ▸ Finset.card_le_univ S_f)]
            push_cast; ring
    rw [h1, h2]; unfold q; field_simp
  have hrhs_f : (1 / (2 : ℝ) ^ E.card) * ∑ y : E → Bool,
      Lg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) ^ 2 = 4 * q * (1 - q) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : E → Bool => g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false)]
    have h1 : ∑ y ∈ S_f, Lg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) ^ 2 =
        (S_f.card : ℝ) * (2 * (1 - q)) ^ 2 := by
      calc _ = ∑ _y ∈ S_f, (2 * (1 - q)) ^ 2 := Finset.sum_congr rfl fun y hy => by
            simp only [Lg, hEavg_indep, hEavg_eq, (Finset.mem_filter.mp hy).2, sgn,
              Bool.false_eq_true, ite_false]; ring
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : E → Bool =>
          ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false),
          Lg (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) ^ 2 =
        ((2 : ℝ) ^ E.card - (S_f.card : ℝ)) * (2 * q) ^ 2 := by
      calc _ = ∑ _y ∈ Finset.univ.filter (fun y : E → Bool =>
              ¬ g (fun i => if hi : i ∈ E then y ⟨i, hi⟩ else x i) = false), (2 * q) ^ 2 :=
            Finset.sum_congr rfl fun y hy => by
              have ht := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hy).2
              simp only [Lg, hEavg_indep, hEavg_eq, ht, sgn, ite_true]; ring
        _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul, hnot_card, Nat.cast_sub (hcard_all ▸ Finset.card_le_univ S_f)]
            push_cast; ring
    rw [h1, h2]; unfold q; field_simp; ring
  rw [hlhs_f, hrhs_f]; exact hfiber_ineq q hq0 hq1

private def restrE {n : ℕ} (f : (Fin n → Bool) → Bool) (E : Finset (Fin n))
    (z x : Fin n → Bool) : Bool :=
  f (fun i => if i ∈ E then x i else z i)

private lemma fh_restrE_z_swap {n : ℕ} (f : (Fin n → Bool) → Bool) (E A B : Finset (Fin n))
    (hA : A ⊆ E) (hd : Disjoint B E) :
    ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
        sgn (f (fun i => if i ∈ E then x i else z i)) *
          (∏ i ∈ A, sgn (x i)) * (∏ i ∈ B, sgn (z i)) =
      (2 : ℝ) ^ n * ∑ w : Fin n → Bool, sgn (f w) * ∏ i ∈ A ∪ B, sgn (w i) := by
  let sw : Equiv.Perm ((Fin n → Bool) × (Fin n → Bool)) :=
    { toFun := fun p =>
        (fun i => if i ∈ E then p.2 i else p.1 i, fun i => if i ∈ E then p.1 i else p.2 i)
      invFun := fun p =>
        (fun i => if i ∈ E then p.2 i else p.1 i, fun i => if i ∈ E then p.1 i else p.2 i)
      left_inv := fun p => by
        apply Prod.ext
        · funext i; by_cases hi : i ∈ E <;> simp [hi]
        · funext i; by_cases hi : i ∈ E <;> simp [hi]
      right_inv := fun p => by
        apply Prod.ext
        · funext i; by_cases hi : i ∈ E <;> simp [hi]
        · funext i; by_cases hi : i ∈ E <;> simp [hi] }
  rw [← Fintype.sum_prod_type']
  have hpt : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      sgn (f (fun i => if i ∈ E then p.2 i else p.1 i)) *
        (∏ i ∈ A, sgn (p.2 i)) * (∏ i ∈ B, sgn (p.1 i)) =
      sgn (f (sw p).1) * ∏ i ∈ A ∪ B, sgn ((sw p).1 i) := fun p => by
    have hAB : Disjoint A B := Disjoint.mono_left hA hd.symm
    rw [Finset.prod_union hAB, mul_assoc]
    congr 1
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi => by simp [sw, hA hi])
      (Finset.prod_congr rfl fun i hi => by simp [sw, Finset.disjoint_left.mp hd hi])
  have hcomp := Equiv.sum_comp sw (fun p => sgn (f p.1) * ∏ i ∈ A ∪ B, sgn (p.1 i))
  dsimp only [sw, Equiv.coe_fn_mk] at hcomp
  rw [Finset.sum_congr rfl fun p _ => hpt p]
  dsimp only [sw, Equiv.coe_fn_mk]
  rw [hcomp, Fintype.sum_prod_type (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      sgn (f p.1) * ∏ i ∈ A ∪ B, sgn (p.1 i))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]

private lemma fh_restrE_z {n : ℕ} (f : (Fin n → Bool) → Bool) (E A B : Finset (Fin n)) (hA : A ⊆ E) :
    fh (fun z => S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A) B =
      if Disjoint B E then S_wpc_entropy_influence_conjecture.fourier f (A ∪ B) else 0 := by
  by_cases hd : Disjoint B E
  · rw [if_pos hd]
    have hsw := fh_restrE_z_swap f E A B hA hd
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    set Ssum := ∑ w : Fin n → Bool, sgn (f w) * ∏ i ∈ A ∪ B, sgn (w i)
    have hfact : ∑ z : Fin n → Bool,
        ((1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
            sgn (f (fun i => if i ∈ E then x i else z i)) * ∏ i ∈ A, sgn (x i)) *
          ∏ i ∈ B, sgn (z i)) =
        (1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
          sgn (f (fun i => if i ∈ E then x i else z i)) *
            (∏ i ∈ A, sgn (x i)) * (∏ i ∈ B, sgn (z i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by rw [mul_assoc, Finset.sum_mul]
    have hgoal : fh (fun z => S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A) B =
        (1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool,
          ((1 / (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
              sgn (f (fun i => if i ∈ E then x i else z i)) * ∏ i ∈ A, sgn (x i)) *
            ∏ i ∈ B, sgn (z i)) := rfl
    have hrhs : S_wpc_entropy_influence_conjecture.fourier f (A ∪ B) = (1 / (2 : ℝ) ^ n) * Ssum := rfl
    rw [hgoal, hrhs, hfact, hsw]
    have hsimp : (1 / (2 : ℝ) ^ n) * ((1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * Ssum)) =
        (1 / (2 : ℝ) ^ n * Ssum) * ((2 : ℝ) ^ n / (2 : ℝ) ^ n) := by ring
    rw [hsimp, div_self h2n, mul_one]
  · rw [if_neg hd]
    rw [Finset.not_disjoint_iff] at hd; obtain ⟨j, hjB, hjE⟩ := hd
    have hind : ∀ z, restrE f E (Function.update z j (!(z j))) = restrE f E z := fun z =>
      funext fun x => congrArg f (funext fun i => by
        by_cases hi : i ∈ E
        · simp [hi]
        · simp [hi, show i ≠ j from fun h => hi (h ▸ hjE)])
    have hneg : ∀ z, S_wpc_entropy_influence_conjecture.fourier (restrE f E (Function.update z j (!(z j)))) A *
        chi B (Function.update z j (!(z j))) =
        -(S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A * chi B z) := by
      intro z; rw [hind z]; unfold chi
      rw [← Finset.mul_prod_erase B _ hjB, ← Finset.mul_prod_erase B _ hjB, Function.update_self]
      have hr : ∏ i ∈ B.erase j, sgn (Function.update z j (!(z j)) i) =
          ∏ i ∈ B.erase j, sgn (z i) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hr]; cases z j <;> simp [sgn]
    have hf := avg_flip j (fun z => S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A * chi B z)
    rw [show (fun z => S_wpc_entropy_influence_conjecture.fourier (restrE f E (Function.update z j (!(z j)))) A *
        chi B (Function.update z j (!(z j)))) =
        fun z => -(S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A * chi B z) from funext hneg,
      show avg (fun z => -(S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A * chi B z)) =
        -avg (fun z => S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A * chi B z) from by
          simpa using avg_const_mul (-1) _] at hf
    unfold fh; linarith

private lemma avg_fourier_restrE_sq {n : ℕ} (f : (Fin n → Bool) → Bool) (E A : Finset (Fin n)) :
    avg (fun z => S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A ^ 2) =
      if A ⊆ E then
        ∑ B ∈ (Finset.univ \ E).powerset, S_wpc_entropy_influence_conjecture.fourier f (A ∪ B) ^ 2
      else 0 := by
  by_cases hA : A ⊆ E
  · rw [if_pos hA, ← parseval]
    simp_rw [fh_restrE_z f E A _ hA]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ E).powerset)]
    · refine Finset.sum_congr rfl fun B hB => ?_
      have hd : Disjoint B E :=
        Finset.disjoint_left.mpr fun i hiB => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hB hiB)).2
      rw [if_pos hd]
    · intro B _ hnot
      have hnd : ¬ Disjoint B E := fun hd => hnot (Finset.mem_powerset.mpr fun i hiB =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp hd hiB⟩)
      rw [if_neg hnd]; norm_num
  · rw [if_neg hA]
    have hzero : ∀ z, S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A = 0 := by
      intro z
      obtain ⟨j, hjA, hjE⟩ := Finset.not_subset.mp hA
      have hind : ∀ x, restrE f E z (Function.update x j (!(x j))) = restrE f E z x := fun x =>
        congrArg f (funext fun i => by
          by_cases hi : i ∈ E
          · simp [hi, show i ≠ j from fun h => hjE (h ▸ hi)]
          · simp [hi])
      have hneg : ∀ x, sgn (restrE f E z (Function.update x j (!(x j)))) *
          chi A (Function.update x j (!(x j))) = -(sgn (restrE f E z x) * chi A x) := by
        intro x; rw [hind x]; unfold chi
        rw [← Finset.mul_prod_erase A _ hjA, ← Finset.mul_prod_erase A _ hjA, Function.update_self]
        have hr : ∏ i ∈ A.erase j, sgn (Function.update x j (!(x j)) i) =
            ∏ i ∈ A.erase j, sgn (x i) :=
          Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hr]; cases x j <;> simp [sgn]
      have hf := avg_flip j (fun x => sgn (restrE f E z x) * chi A x)
      rw [show (fun x => sgn (restrE f E z (Function.update x j (!(x j)))) *
          chi A (Function.update x j (!(x j)))) = fun x => -(sgn (restrE f E z x) * chi A x) from funext hneg,
        show avg (fun x => -(sgn (restrE f E z x) * chi A x)) = -avg (fun x => sgn (restrE f E z x) * chi A x) from by
          simpa using avg_const_mul (-1) _] at hf
      have : S_wpc_entropy_influence_conjecture.fourier (restrE f E z) A =
          avg (fun x => sgn (restrE f E z x) * chi A x) := rfl
      linarith
    simp_rw [hzero]; simp [avg_const]

private lemma sym_restr_shell_bound {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hsym : GraphSym e f) (k : ℕ) (hk1 : 1 ≤ k) (hkv : k ≤ v)
    (dmax : ℝ) (_hdmax : 0 ≤ dmax) :
    let E_in : Finset (Fin v) → Finset (Fin n) := fun R =>
      Finset.univ.filter fun i => (e i).1.1 ∈ R ∨ (e i).1.2 ∈ R
    let restr : Finset (Fin v) → (Fin n → Bool) → (Fin n → Bool) → Bool := fun R z x =>
      f (fun i => if i ∈ E_in R then x i else z i)
    let Q : Finset (Fin v) → (Fin n → Bool) → ℝ := fun R z =>
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) =>
        A ⊆ E_in R ∧ (actV e A ∩ R).card = 1 ∧ (A.card : ℝ) ≤ dmax),
        S_wpc_entropy_influence_conjecture.fourier (restr R z) A ^ 2
    (1 / (Nat.choose v k : ℝ)) * ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
      avg (fun z => Q R z) ≤
      (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) *
        ((k : ℝ) / (v : ℝ)) * (2 * totalInfluence f) := by
  intro E_in restr Q
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hch_pos : (0 : ℝ) < (Nat.choose v k : ℝ) := by exact_mod_cast Nat.choose_pos hkv
  let Ea : Fin v → Finset (Fin n) := fun a =>
    Finset.univ.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a
  let Ivtx : ((Fin n → Bool) → Bool) → Fin v → ℝ := fun g a =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => a ∈ actV e S),
      S_wpc_entropy_influence_conjecture.fourier g S ^ 2
  -- Step 1: Pointwise bound Q R z <= 2^{(27/16) dmax} * k^{-7/16} * sum_{a in R} Ivtx (restr R z) a
  have hQ_pt : ∀ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k, ∀ z : Fin n → Bool,
      Q R z ≤ (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) *
        ∑ a ∈ R, Ivtx (restr R z) a := by
    intro R hR z
    have hRcard : R.card = k := (Finset.mem_powersetCard.mp hR).2
    let g := restr R z
    set J := ∑ a ∈ R, Ivtx g a
    have hJnn : 0 ≤ J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    -- Step 1a: S_R-symmetry of g gives Ivtx g a = J / k for all a ∈ R
    have hsym_Ivtx : ∀ a ∈ R, ∀ b ∈ R, Ivtx g a = Ivtx g b := by
      intro a ha b hb
      let σ : Equiv.Perm (Fin v) := Equiv.swap a b
      let π : Equiv.Perm (Fin n) :=
        { toFun := fun i => edgeOf e (σ (e i).1.1) (σ (e i).1.2) (σ.injective.ne (ne_of_lt (e i).2))
          invFun := fun i => edgeOf e (σ (e i).1.1) (σ (e i).1.2) (σ.injective.ne (ne_of_lt (e i).2))
          left_inv := fun i => by
            dsimp only
            have h1 := edgeOf_ends e (σ (e i).1.1) (σ (e i).1.2) (σ.injective.ne (ne_of_lt (e i).2))
            have hσ2 : ∀ u : Fin v, σ (σ u) = u := Equiv.swap_apply_self a b
            have him := congrArg (Finset.image σ) h1
            simp only [Finset.image_insert, Finset.image_singleton, hσ2] at him
            conv_rhs => rw [← edgeOf_self e i]
            rw [edgeOf_eq_iff]; exact him
          right_inv := fun i => by
            dsimp only
            have h1 := edgeOf_ends e (σ (e i).1.1) (σ (e i).1.2) (σ.injective.ne (ne_of_lt (e i).2))
            have hσ2 : ∀ u : Fin v, σ (σ u) = u := Equiv.swap_apply_self a b
            have him := congrArg (Finset.image σ) h1
            simp only [Finset.image_insert, Finset.image_singleton, hσ2] at him
            conv_rhs => rw [← edgeOf_self e i]
            rw [edgeOf_eq_iff]; exact him }
      have hπ_ends : ∀ i, ({(e (π i)).1.1, (e (π i)).1.2} : Finset (Fin v)) = {σ (e i).1.1, σ (e i).1.2} :=
        fun i => edgeOf_ends e _ _ (σ.injective.ne (ne_of_lt (e i).2))
      have hπ_in : ∀ i, π i ∈ E_in R ↔ i ∈ E_in R := by
        intro i; simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and]
        have hσR : ∀ u : Fin v, σ u ∈ R ↔ u ∈ R := fun u => by
          by_cases hua : u = a
          · subst hua; simp [σ, ha, hb]
          · by_cases hub : u = b
            · subst hub; simp [σ, ha, hb]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne hua hub]
        have he := hπ_ends i
        have h1 : (e (π i)).1.1 ∈ R ∨ (e (π i)).1.2 ∈ R ↔
            ∃ u ∈ ({(e (π i)).1.1, (e (π i)).1.2} : Finset (Fin v)), u ∈ R := by simp
        have h2 : (e i).1.1 ∈ R ∨ (e i).1.2 ∈ R ↔
            ∃ u ∈ ({σ (e i).1.1, σ (e i).1.2} : Finset (Fin v)), u ∈ R := by simp [hσR]
        rw [h1, he, ← h2]
      have hπ_inv : ∀ i : Fin n, π (π i) = i := fun i => π.left_inv i
      have hπ_fix_out : ∀ i, i ∉ E_in R → π i = i := by
        intro i hi
        simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and] at hi; push Not at hi
        have h1a : (e i).1.1 ≠ a := fun h => hi.1 (h ▸ ha)
        have h1b : (e i).1.1 ≠ b := fun h => hi.1 (h ▸ hb)
        have h2a : (e i).1.2 ≠ a := fun h => hi.2 (h ▸ ha)
        have h2b : (e i).1.2 ≠ b := fun h => hi.2 (h ▸ hb)
        conv_rhs => rw [← edgeOf_self e i]
        simp only [π, Equiv.coe_fn_mk]
        rw [edgeOf_eq_iff]
        simp only [σ, Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_of_ne_of_ne h2a h2b]
      have hg_perm : ∀ x : Fin n → Bool, g (x ∘ π) = g x := by
        intro x; unfold g restr
        apply hsym σ
        intro i j hij
        have hiπ : i = π j := by
          rw [← edgeOf_self e i]; simp only [π, Equiv.coe_fn_mk]; rw [edgeOf_eq_iff]; exact hij
        subst hiπ
        by_cases hj : j ∈ E_in R
        · simp [hj, (hπ_in j).mpr hj, hπ_inv j]
        · simp [hj, hπ_fix_out j hj]
      have hfh_perm : ∀ S : Finset (Fin n),
          S_wpc_entropy_influence_conjecture.fourier g (S.image π) =
          S_wpc_entropy_influence_conjecture.fourier g S := by
        intro S; unfold S_wpc_entropy_influence_conjecture.fourier; congr 1
        let φ : Equiv.Perm (Fin n → Bool) := Equiv.arrowCongr π (Equiv.refl Bool)
        rw [← Equiv.sum_comp φ.symm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hφ : φ.symm x = x ∘ π := rfl
        rw [hφ, hg_perm x, Finset.prod_image (fun i _ j _ h => π.injective h)]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by simp [Function.comp, hπ_inv i]
      have hact_img : ∀ S : Finset (Fin n), a ∈ actV e S ↔ b ∈ actV e (S.image π) := by
        intro S; simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨i, hiS, hi⟩
          refine ⟨π i, ⟨i, hiS, rfl⟩, ?_⟩
          have hb_mem : b ∈ ({(e (π i)).1.1, (e (π i)).1.2} : Finset (Fin v)) := by
            rw [hπ_ends i]; rcases hi with rfl | rfl <;> simp [σ]
          simpa [eq_comm] using hb_mem
        · rintro ⟨j, ⟨i, hiS, rfl⟩, hj⟩
          refine ⟨i, hiS, ?_⟩
          have hb_mem : b ∈ ({σ (e i).1.1, σ (e i).1.2} : Finset (Fin v)) := by
            rw [← hπ_ends i]; rcases hj with h | h <;> simp [h]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
          rcases hb_mem with h | h
          · left; have := congrArg σ h; simpa [σ] using this.symm
          · right; have := congrArg σ h; simpa [σ] using this.symm
      unfold Ivtx
      refine Finset.sum_bij (fun S _ => S.image π) ?_ ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact (hact_img S).mp hS
      · intro S₁ _ S₂ _ h; exact Finset.image_injective π.injective h
      · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨T.image π.symm, ?_, by ext i; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hact_img]; simpa [show (T.image π.symm).image π = T by ext i; simp] using hT
      · intro S _; rw [hfh_perm S]
    have hIvtx_eq : ∀ a ∈ R, Ivtx g a = J / (k : ℝ) := by
      intro a ha
      have hJeq : J = (k : ℝ) * Ivtx g a := by
        calc J = ∑ _b ∈ R, Ivtx g a := Finset.sum_congr rfl fun b hb => hsym_Ivtx b hb a ha
          _ = (k : ℝ) * Ivtx g a := by rw [Finset.sum_const, nsmul_eq_mul, hRcard]
      rw [hJeq]; field_simp
    -- Step 1b: Bound Q R z <= 1 and Q R z <= 8^dmax * k * (J/k)^{16/9}
    have hQ_le1 : Q R z ≤ 1 := by
      have hp := parseval (fun x => sgn (g x))
      have h1x : avg (fun x => sgn (g x) ^ 2) = 1 := by
        rw [show (fun x => sgn (g x) ^ 2) = fun _ => (1 : ℝ) from funext fun x => sgn_sq (g x),
          avg_const]
      rw [h1x] at hp
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hp.le
    have hQ_bonami : Q R z ≤ (8 : ℝ) ^ dmax * (k : ℝ) * (J / (k : ℝ)) ^ (16 / 9 : ℝ) := by
      have hsum_R : Q R z ≤ ∑ a ∈ R, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) =>
          a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax), S_wpc_entropy_influence_conjecture.fourier g A ^ 2 := by
        let FA := Finset.univ.filter fun A : Finset (Fin n) =>
          A ⊆ E_in R ∧ (actV e A ∩ R).card = 1 ∧ (A.card : ℝ) ≤ dmax
        have hpt : ∀ A ∈ FA, S_wpc_entropy_influence_conjecture.fourier g A ^ 2 ≤
            ∑ a ∈ R, if a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax then
              S_wpc_entropy_influence_conjecture.fourier g A ^ 2 else 0 := by
          intro A hA
          simp only [FA, Finset.mem_filter, Finset.mem_univ, true_and] at hA
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA.2.1
          have ha_mem : a ∈ actV e A ∩ R := ha ▸ Finset.mem_singleton_self a
          have haR : a ∈ R := (Finset.mem_inter.mp ha_mem).2
          have haA : a ∈ actV e A := (Finset.mem_inter.mp ha_mem).1
          have hle := Finset.single_le_sum
            (f := fun b => if b ∈ actV e A ∧ (A.card : ℝ) ≤ dmax then
              S_wpc_entropy_influence_conjecture.fourier g A ^ 2 else 0)
            (fun b _ => by split_ifs <;> positivity) haR
          rw [if_pos ⟨haA, hA.2.2⟩] at hle
          exact hle
        calc Q R z ≤ ∑ A ∈ FA, ∑ a ∈ R, if a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax then
                S_wpc_entropy_influence_conjecture.fourier g A ^ 2 else 0 := Finset.sum_le_sum hpt
          _ = ∑ a ∈ R, ∑ A ∈ FA, if a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax then
                S_wpc_entropy_influence_conjecture.fourier g A ^ 2 else 0 := Finset.sum_comm
          _ ≤ ∑ a ∈ R, ∑ A : Finset (Fin n), if a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax then
                S_wpc_entropy_influence_conjecture.fourier g A ^ 2 else 0 :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity
          _ = _ := Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
      have hcoord_a : ∀ a ∈ R,
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax),
            S_wpc_entropy_influence_conjecture.fourier g A ^ 2 ≤
          (8 : ℝ) ^ dmax * (Ivtx g a) ^ (16 / 9 : ℝ) := by
        intro a _
        let Eavg : (Fin n → Bool) → ℝ := avgOver (fun y => sgn (g y)) (Ea a)
        let La : (Fin n → Bool) → ℝ := fun x => sgn (g x) - Eavg x
        have hfh_La : ∀ S : Finset (Fin n),
            fh La S = if a ∈ actV e S then S_wpc_entropy_influence_conjecture.fourier g S else 0 := by
          intro S
          have hdisj : Disjoint S (Ea a) ↔ a ∉ actV e S := by
            simp only [Finset.disjoint_left, Ea, actV, Finset.mem_filter, Finset.mem_univ, true_and]
            push Not; rfl
          have hfh_E : fh Eavg S = if Disjoint S (Ea a) then
              S_wpc_entropy_influence_conjecture.fourier g S else 0 :=
            avgOver_fh (fun y => sgn (g y)) (Ea a) S
          have hsub : fh La S = S_wpc_entropy_influence_conjecture.fourier g S - fh Eavg S := by
            unfold fh La; rw [show (fun x => (sgn (g x) - Eavg x) * chi S x) =
              fun x => sgn (g x) * chi S x - Eavg x * chi S x from funext fun _ => sub_mul _ _ _, avg_sub]; rfl
          rw [hsub, hfh_E]
          by_cases haS : a ∈ actV e S
          · rw [if_pos haS, if_neg (fun hd => (hdisj.mp hd) haS), sub_zero]
          · rw [if_neg haS, if_pos (hdisj.mpr haS), sub_self]
        have hLa_sq : avg (fun x => La x ^ 2) = Ivtx g a := by
          rw [← parseval]; simp_rw [hfh_La]
          have hsq : ∀ S : Finset (Fin n),
              (if a ∈ actV e S then S_wpc_entropy_influence_conjecture.fourier g S else 0) ^ 2 =
              if a ∈ actV e S then S_wpc_entropy_influence_conjecture.fourier g S ^ 2 else 0 :=
            fun S => by by_cases haS : a ∈ actV e S <;> simp [haS]
          simp_rw [hsq, ← Finset.sum_filter]; rfl
        have hdb := dual_bonami n (r := (9 / 8 : ℝ)) (by norm_num) (by norm_num) La
        have hlp := block_var_lp_le (Ea a) g (r := (9 / 8 : ℝ)) (by norm_num) (by norm_num)
        have hr_eq : (9 / 8 : ℝ) - 1 = 1 / 8 := by norm_num
        have h2r_eq : (2 : ℝ) / (9 / 8 : ℝ) = 16 / 9 := by norm_num
        rw [hr_eq, h2r_eq] at hdb
        have hbon2 : ∑ S : Finset (Fin n), (1 / 8 : ℝ) ^ S.card * fh La S ^ 2 ≤
            (Ivtx g a) ^ (16 / 9 : ℝ) :=
          hdb.trans (Real.rpow_le_rpow (avg_nonneg fun _ => by positivity) (hlp.trans_eq hLa_sq) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hbon2 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) dmax)
        refine (le_trans ?_ hmul)
        rw [Finset.mul_sum]
        refine (Finset.sum_le_univ_sum_of_nonneg
          (s := Finset.univ.filter fun A : Finset (Fin n) => a ∈ actV e A ∧ (A.card : ℝ) ≤ dmax)
          fun _ => by positivity).trans' ?_
        refine Finset.sum_le_sum fun A hA => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [hfh_La A, if_pos hA.1]
        have hpow1 : (1 : ℝ) ≤ (8 : ℝ) ^ dmax * (1 / 8 : ℝ) ^ A.card := by
          rw [show (1 / 8 : ℝ) ^ A.card = (8 : ℝ) ^ (-(A.card : ℝ)) by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)],
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 8)]
          exact Real.one_le_rpow (by norm_num) (by linarith [hA.2])
        nlinarith [sq_nonneg (S_wpc_entropy_influence_conjecture.fourier g A)]
      calc Q R z ≤ ∑ a ∈ R, (8 : ℝ) ^ dmax * (Ivtx g a) ^ (16 / 9 : ℝ) :=
            hsum_R.trans (Finset.sum_le_sum hcoord_a)
        _ = ∑ _a ∈ R, (8 : ℝ) ^ dmax * (J / (k : ℝ)) ^ (16 / 9 : ℝ) :=
            Finset.sum_congr rfl fun a ha => by rw [hIvtx_eq a ha]
        _ = (8 : ℝ) ^ dmax * (k : ℝ) * (J / (k : ℝ)) ^ (16 / 9 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hRcard]; ring
    -- Step 1c: Combine Q <= 1 and Q <= 8^dmax * k^{-7/9} * J^{16/9} by raising to 9/16!
    have hQ_nn : 0 ≤ Q R z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hQ_pow : Q R z ^ (16 / 9 : ℝ) ≤ Q R z := by
      rcases hQ_nn.eq_or_lt with h0 | hQp
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · calc Q R z ^ (16 / 9 : ℝ) ≤ Q R z ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hQp hQ_le1 (by norm_num)
          _ = Q R z := Real.rpow_one _
    have hQ_comb : Q R z ^ (16 / 9 : ℝ) ≤
        ((2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) * J) ^ (16 / 9 : ℝ) := by
      calc Q R z ^ (16 / 9 : ℝ) ≤ Q R z := hQ_pow
        _ ≤ (8 : ℝ) ^ dmax * (k : ℝ) * (J / (k : ℝ)) ^ (16 / 9 : ℝ) := hQ_bonami
        _ = ((2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) * J) ^ (16 / 9 : ℝ) := by
            rw [Real.div_rpow hJnn hkpos.le, Real.mul_rpow (by positivity) hJnn,
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hkpos.le,
              show (8 : ℝ) ^ dmax = (2 : ℝ) ^ (3 * dmax) by
                rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)],
              show (27 / 16 : ℝ) * dmax * (16 / 9) = 3 * dmax by ring,
              show -(7 / 16 : ℝ) * (16 / 9) = -(7 / 9 : ℝ) by ring]
            have hk_eq : (k : ℝ) * (J ^ (16 / 9 : ℝ) / (k : ℝ) ^ (16 / 9 : ℝ)) =
                (k : ℝ) ^ (-(7 / 9 : ℝ)) * J ^ (16 / 9 : ℝ) := by
              rw [mul_div_left_comm, mul_comm (J ^ (16 / 9 : ℝ))]
              congr 1
              conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
              rw [← Real.rpow_sub hkpos]; congr 1; norm_num
            rw [mul_assoc, hk_eq, mul_assoc]
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hQ_nn _) hQ_comb (by norm_num : (0 : ℝ) ≤ 9 / 16)
    rw [← Real.rpow_mul hQ_nn, ← Real.rpow_mul (by positivity),
      show (16 / 9 : ℝ) * (9 / 16) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hfin
    exact hfin
  -- Step 2: Exact Parseval over z: avg_z (Ivtx (restr R z) a) = Ivtx f a for all a ∈ R!
  have havg_Ivtx : ∀ R (a : Fin v), a ∈ R → avg (fun z => Ivtx (restr R z) a) = Ivtx f a := by
    intro R a haR
    have hpars_A : ∀ A : Finset (Fin n),
        avg (fun z => S_wpc_entropy_influence_conjecture.fourier (restr R z) A ^ 2) =
        if A ⊆ E_in R then
          ∑ B ∈ (Finset.univ \ E_in R).powerset,
            S_wpc_entropy_influence_conjecture.fourier f (A ∪ B) ^ 2
        else 0 := fun A => avg_fourier_restrE_sq f (E_in R) A
    unfold Ivtx; rw [avg_sum]; simp_rw [hpars_A]
    rw [← Finset.sum_subset (Finset.filter_subset (fun A : Finset (Fin n) => A ⊆ E_in R) _)]
    · rw [Finset.sum_congr rfl fun A hA => if_pos (Finset.mem_filter.mp hA).2]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hp ⊢
        simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨i, hiA, hia⟩ := hp.1.1
        exact ⟨i, Finset.mem_union_left _ hiA, hia⟩
      · intro p₁ hp1 p₂ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hp1 hp2
        have hA1 := hp1.1.2; have hB1 := hp1.2; have hA2 := hp2.1.2; have hB2 := hp2.2
        have he1 : p₁.1 = p₂.1 := by
          ext i; have hm := congrArg (i ∈ ·) heq; simp only [Finset.mem_union] at hm
          constructor
          · intro hi; have hiE := hA1 hi
            rcases hm.mp (Or.inl hi) with h | h
            · exact h
            · exact ((Finset.mem_sdiff.mp (hB2 h)).2 hiE).elim
          · intro hi; have hiE := hA2 hi
            rcases hm.mpr (Or.inl hi) with h | h
            · exact h
            · exact ((Finset.mem_sdiff.mp (hB1 h)).2 hiE).elim
        have he2 : p₁.2 = p₂.2 := by
          ext i; have hm := congrArg (i ∈ ·) heq; simp only [Finset.mem_union] at hm
          constructor
          · intro hi; have hiE := (Finset.mem_sdiff.mp (hB1 hi)).2
            rcases hm.mp (Or.inr hi) with h | h
            · exact (hiE (hA2 h)).elim
            · exact h
          · intro hi; have hiE := (Finset.mem_sdiff.mp (hB2 hi)).2
            rcases hm.mpr (Or.inr hi) with h | h
            · exact (hiE (hA1 h)).elim
            · exact h
        exact Sigma.ext he1 (heq_of_eq he2)
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨⟨S ∩ E_in R, S \ E_in R⟩, ?_, by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
        refine ⟨⟨?_, Finset.inter_subset_right⟩, Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl⟩
        simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        obtain ⟨i, hiS, hia⟩ := hS
        refine ⟨i, Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hia⟩
        rcases hia with rfl | rfl
        · exact Or.inl haR
        · exact Or.inr haR
      · intro _ _; rfl
    · intro A hA_mem hnot
      have hna : ¬ A ⊆ E_in R := fun h => hnot (Finset.mem_filter.mpr ⟨hA_mem, h⟩)
      rw [if_neg hna]
  -- Step 3: Average over R ∈ powersetCard k!
  have hsum_R_le : (1 / (Nat.choose v k : ℝ)) *
      ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k, avg (fun z => Q R z) ≤
      (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) *
        ((1 / (Nat.choose v k : ℝ)) * ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
          ∑ a ∈ R, Ivtx f a) := by
    have hmul_rhs : (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) *
        ((1 / (Nat.choose v k : ℝ)) * ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
          ∑ a ∈ R, Ivtx f a) =
        (1 / (Nat.choose v k : ℝ)) * ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
          ((2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) * ∑ a ∈ R, Ivtx f a) := by
      rw [← Finset.mul_sum]; ring
    rw [hmul_rhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hR => ?_) (by positivity)
    have h1 := avg_mono (hQ_pt R hR)
    have hrhs : avg (fun z => (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) *
          ∑ a ∈ R, Ivtx (restr R z) a) =
        (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) * ∑ a ∈ R, Ivtx f a := by
      rw [avg_const_mul, avg_sum]; congr 1
      exact Finset.sum_congr rfl fun a ha => havg_Ivtx R a ha
    exact h1.trans_eq hrhs
  have havg_vtx : (1 / (Nat.choose v k : ℝ)) *
      ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k, ∑ a ∈ R, Ivtx f a =
      ((k : ℝ) / (v : ℝ)) * ∑ a : Fin v, Ivtx f a := by
    have hswap : ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k, ∑ a ∈ R, Ivtx f a =
        ∑ a : Fin v, ((Finset.univ : Finset (Fin v)).powersetCard k |>.filter (a ∈ ·)).card * Ivtx f a := by
      have h1 : ∀ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
          ∑ a ∈ R, Ivtx f a = ∑ a : Fin v, if a ∈ R then Ivtx f a else 0 := fun R _ => by
        rw [← Finset.sum_filter]; congr 1; ext a; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcnt : ∀ a : Fin v,
        (((Finset.univ : Finset (Fin v)).powersetCard k).filter (a ∈ ·)).card =
        Nat.choose (v - 1) (k - 1) := by
      intro a
      have hbij : (((Finset.univ : Finset (Fin v)).powersetCard k).filter (a ∈ ·)).card =
          ((Finset.univ.erase a).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun R _ => R.erase a) ?_ ?_ ?_
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hR.1.1,
            by rw [Finset.card_erase_of_mem hR.2, hR.1.2]⟩
        · intro R₁ hR1 R₂ hR2 heq
          have ha1 := (Finset.mem_filter.mp hR1).2; have ha2 := (Finset.mem_filter.mp hR2).2
          rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
        · intro T hT
          simp only [Finset.mem_powersetCard] at hT
          have haT : a ∉ T := fun h => Finset.notMem_erase a Finset.univ (hT.1 h)
          refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem haT, hT.2]; omega⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    have hpas : (v : ℝ) * (Nat.choose (v - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose v k : ℝ) := by
      have h := succ_mul_choose_eq (v - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v), Nat.sub_add_cancel hk1] at h
      have hr : (v : ℝ) * (Nat.choose (v - 1) (k - 1) : ℝ) = (Nat.choose v k : ℝ) * (k : ℝ) := by
        exact_mod_cast h
      linarith
    rw [hswap]; simp_rw [hcnt, ← Finset.mul_sum]
    have hrat : (1 / (Nat.choose v k : ℝ)) * (Nat.choose (v - 1) (k - 1) : ℝ) = (k : ℝ) / (v : ℝ) := by
      field_simp; linarith
    rw [← mul_assoc, hrat]
  have hIvtx_le : ∑ a : Fin v, Ivtx f a ≤ 2 * totalInfluence f := by
    have hsum : ∑ a : Fin v, Ivtx f a =
        ∑ S : Finset (Fin n), ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
      unfold Ivtx; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
      have : Finset.univ.filter (fun a : Fin v => a ∈ actV e S) = actV e S := by ext a; simp
      rw [this]
    rw [hsum]; unfold totalInfluence; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hc : ((actV e S).card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast actV_card_le_two_mul e S
    nlinarith [sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S)]
  rw [havg_vtx] at hsum_R_le
  exact hsum_R_le.trans (by
    have : 0 ≤ (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) * ((k : ℝ) ^ (-(7 / 16 : ℝ))) * ((k : ℝ) / (v : ℝ)) := by
      positivity
    nlinarith)

private lemma hypergeom_hit_lb (v u k : ℕ) (hu : 2 ≤ u) (hk : 1 ≤ k)
    (huk : u * k ≤ v / 4) (huv : 1000 * u ≤ v) :
    (7 / 10 : ℝ) * ((k : ℝ) / (v : ℝ)) ≤ (Nat.choose (v - u) (k - 1) : ℝ) / (Nat.choose v k : ℝ) := by
  have hv_pos : 0 < v := by omega
  have hkv : k ≤ v := by have : 2 * k ≤ u * k := Nat.mul_le_mul_right k hu; omega
  have hvuk : k - 1 ≤ v - u := by have : 2 * k ≤ u * k := Nat.mul_le_mul_right k hu; omega
  have hch_pos : (0 : ℝ) < (Nat.choose v k : ℝ) := by exact_mod_cast Nat.choose_pos hkv
  -- Exact ratio: C(v - u, k - 1) / C(v, k) = (k / v) * ∏_{i=0}^{u-2} (v - k - i) / (v - 1 - i)
  have hprod_eq : ∀ m : ℕ, m + 1 ≤ v - k + 1 →
      (Nat.choose (v - (m + 1)) (k - 1) : ℝ) / (Nat.choose v k : ℝ) =
      ((k : ℝ) / (v : ℝ)) * ∏ i ∈ Finset.range m,
        (((v - k - i : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro _; simp only [zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
      have h := succ_mul_choose_eq (v - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v), Nat.sub_add_cancel hk] at h
      have hr : (v : ℝ) * (Nat.choose (v - 1) (k - 1) : ℝ) = (Nat.choose v k : ℝ) * (k : ℝ) := by
        exact_mod_cast h
      have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
      field_simp; linarith
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
      have hstep : ((v - 1 - m : ℕ) : ℝ) * (Nat.choose (v - (m + 2)) (k - 1) : ℝ) =
          ((v - k - m : ℕ) : ℝ) * (Nat.choose (v - (m + 1)) (k - 1) : ℝ) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ v - (m + 2) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ v - (m + 1) by omega)
        have hf1 : (v - (m + 1)).factorial = (v - 1 - m) * (v - (m + 2)).factorial := by
          have : v - (m + 1) = (v - (m + 2)) + 1 := by omega
          rw [this, Nat.factorial_succ]; congr 1; omega
        have hf2 : (v - (m + 1) - (k - 1)).factorial = (v - k - m) * (v - (m + 2) - (k - 1)).factorial := by
          have : v - (m + 1) - (k - 1) = (v - (m + 2) - (k - 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]; congr 1; omega
        have hmul : (v - 1 - m) * Nat.choose (v - (m + 2)) (k - 1) *
            ((k - 1).factorial * (v - (m + 2) - (k - 1)).factorial) =
            (v - k - m) * Nat.choose (v - (m + 1)) (k - 1) *
            ((k - 1).factorial * (v - (m + 2) - (k - 1)).factorial) := by
          calc (v - 1 - m) * Nat.choose (v - (m + 2)) (k - 1) *
                ((k - 1).factorial * (v - (m + 2) - (k - 1)).factorial)
              = (v - 1 - m) * (Nat.choose (v - (m + 2)) (k - 1) * (k - 1).factorial *
                  (v - (m + 2) - (k - 1)).factorial) := by ring
            _ = (v - 1 - m) * (v - (m + 2)).factorial := by rw [h1]
            _ = (v - (m + 1)).factorial := hf1.symm
            _ = Nat.choose (v - (m + 1)) (k - 1) * (k - 1).factorial *
                  (v - (m + 1) - (k - 1)).factorial := h2.symm
            _ = _ := by rw [hf2]; ring
        have hpos : 0 < (k - 1).factorial * (v - (m + 2) - (k - 1)).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hnat := Nat.eq_of_mul_eq_mul_right hpos hmul
        exact_mod_cast hnat
      have hden : ((v - 1 - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : v - 1 - m ≠ 0)
      field_simp; linarith
  have hpe := hprod_eq (u - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hpe
  rw [hpe, mul_comm (7 / 10 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfac_eq : ∀ i ∈ Finset.range (u - 1),
      ((v - k - i : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ) =
      1 - ((k - 1 : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ) := by
    intro i hi; have hiu := Finset.mem_range.mp hi
    have hden : ((v - 1 - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : v - 1 - i ≠ 0)
    have hsub : ((v - k - i : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = ((v - 1 - i : ℕ) : ℝ) := by
      have : v - k - i + (k - 1) = v - 1 - i := by omega
      exact_mod_cast this
    field_simp; linarith
  rw [Finset.prod_congr rfl hfac_eq]
  have hweier := one_sub_prod_le_sum (Finset.range (u - 1))
    (fun i => ((k - 1 : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ)) (fun i hi => by
      have hiu := Finset.mem_range.mp hi
      refine ⟨by positivity, (div_le_one (by exact_mod_cast (by omega : 0 < v - 1 - i))).mpr ?_⟩
      exact_mod_cast (by omega : k - 1 ≤ v - 1 - i))
  have hsum_ub : ∑ i ∈ Finset.range (u - 1), ((k - 1 : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ) ≤ 3 / 10 := by
    have hterm : ∀ i ∈ Finset.range (u - 1),
        ((k - 1 : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ) ≤ (k : ℝ) / ((v : ℝ) - (u : ℝ)) := by
      intro i hi; have hiu := Finset.mem_range.mp hi
      have hnum : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hden : (v : ℝ) - (u : ℝ) ≤ ((v - 1 - i : ℕ) : ℝ) := by
        have : v - u ≤ v - 1 - i := by omega
        have hcast : ((v - u : ℕ) : ℝ) ≤ ((v - 1 - i : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_sub (by omega : u ≤ v)] at hcast
      have hvu_pos : 0 < (v : ℝ) - (u : ℝ) := by
        have : (u : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : u < v)
        linarith
      calc ((k - 1 : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ)
          ≤ (k : ℝ) / ((v - 1 - i : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (k : ℝ) / ((v : ℝ) - (u : ℝ)) := div_le_div_of_nonneg_left (by positivity) hvu_pos hden
    calc ∑ i ∈ Finset.range (u - 1), ((k - 1 : ℕ) : ℝ) / ((v - 1 - i : ℕ) : ℝ)
        ≤ ∑ _i ∈ Finset.range (u - 1), (k : ℝ) / ((v : ℝ) - (u : ℝ)) := Finset.sum_le_sum hterm
      _ = ((u - 1 : ℕ) : ℝ) * ((k : ℝ) / ((v : ℝ) - (u : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (u : ℝ) * (k : ℝ) / ((v : ℝ) - (u : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le u 1) (by positivity))
            (by
              have : (u : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : u < v)
              linarith)
      _ ≤ 3 / 10 := by
          have huk' : (u : ℝ) * (k : ℝ) ≤ (v : ℝ) / 4 := by
            have h1 : 4 * (u * k) ≤ v := by omega
            have h2 : (4 : ℝ) * ((u : ℝ) * (k : ℝ)) ≤ (v : ℝ) := by exact_mod_cast h1
            linarith
          have huv' : 1000 * (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
          have hvu_pos : 0 < (v : ℝ) - (u : ℝ) := by
            have : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
            linarith
          rw [div_le_iff₀ hvu_pos]; linarith
  linarith

private lemma dyadic_shell_bound {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hsym : GraphSym e f)
    (hInn : 0 ≤ totalInfluence f) (hlog2e : Real.logb 2 (Real.exp 1) ≤ 3 / 2)
    (Fset : Finset (Finset (Fin n))) (r : ℕ) (hr4 : 4 ≤ r)
    (dmax cL : ℝ) (hdmax : 0 ≤ dmax) (hcL : 0 < cL)
    (hF : ∀ S ∈ Fset, 2 ≤ (actV e S).card ∧ 32 ^ r * (actV e S).card ≤ v ∧ v < 32 ^ (r + 1) * (actV e S).card)
    (hlight : ∀ S ∈ Fset, cL * ((actV e S).card : ℝ) ≤
      (((actV e S).filter fun a =>
        ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax).card : ℝ)) :
    ∑ S ∈ Fset, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
      ((10 / 7 : ℝ) / cL) * (5 * ((r : ℝ) + 1) + 3 / 2) *
        (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) *
        (2 * totalInfluence f) := by
  by_cases hF_empty : Fset = ∅
  · rw [hF_empty, Finset.sum_empty]; positivity
  · obtain ⟨S0, hS0⟩ := Finset.nonempty_iff_ne_empty.mpr hF_empty
    have hS0m := hF S0 hS0
    have hu0 := hS0m.1
    set k := 2 ^ (5 * r - 2)
    have hk_eq : 4 * k = 32 ^ r := by
      unfold k; rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul,
        show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (5 * r - 2) = 5 * r by omega]
    have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by norm_num)
    have hkv : k ≤ v := by have := hS0m.2.1; nlinarith
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hch_pos : (0 : ℝ) < (Nat.choose v k : ℝ) := by exact_mod_cast Nat.choose_pos hkv
    let E_in : Finset (Fin v) → Finset (Fin n) := fun R =>
      Finset.univ.filter fun i => (e i).1.1 ∈ R ∨ (e i).1.2 ∈ R
    let restr : Finset (Fin v) → (Fin n → Bool) → (Fin n → Bool) → Bool := fun R z x =>
      f (fun i => if i ∈ E_in R then x i else z i)
    let Q : Finset (Fin v) → (Fin n → Bool) → ℝ := fun R z =>
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) =>
        A ⊆ E_in R ∧ (actV e A ∩ R).card = 1 ∧ (A.card : ℝ) ≤ dmax),
        S_wpc_entropy_influence_conjecture.fourier (restr R z) A ^ 2
    have hcapture : ∀ S ∈ Fset,
        (7 / 10 : ℝ) * cL * (((actV e S).card : ℝ) * ((k : ℝ) / (v : ℝ))) *
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 ≤
        (1 / (Nat.choose v k : ℝ)) *
          ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
            if ∃ a ∈ (actV e S).filter (fun a =>
              ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax),
              actV e S ∩ R = {a} then
              S_wpc_entropy_influence_conjecture.fourier f S ^ 2 else 0 := by
      intro S hS
      have hSm := hF S hS
      have hu2 := hSm.1
      set u := (actV e S).card
      have huk : u * k ≤ v / 4 := by
        have h1 : 4 * (u * k) = 32 ^ r * u := by rw [← hk_eq]; ring
        have h2 := hSm.2.1; omega
      have huv : 1000 * u ≤ v := by
        have h32 : 1000 ≤ 32 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr4)
        have h2 := hSm.2.1; nlinarith
      let L := (actV e S).filter fun a =>
        ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax
      have hcnt_hit : ((((Finset.univ : Finset (Fin v)).powersetCard k).filter
          fun R => ∃ a ∈ L, actV e S ∩ R = {a}).card : ℝ) =
          (L.card : ℝ) * (Nat.choose (v - u) (k - 1) : ℝ) := by
        have hnat : (((Finset.univ : Finset (Fin v)).powersetCard k).filter
            fun R => ∃ a ∈ L, actV e S ∩ R = {a}).card =
            L.card * Nat.choose (v - u) (k - 1) := by
          have hbij : (((Finset.univ : Finset (Fin v)).powersetCard k).filter
              fun R => ∃ a ∈ L, actV e S ∩ R = {a}).card =
              (L ×ˢ ((Finset.univ \ actV e S).powersetCard (k - 1))).card := by
            symm
            refine Finset.card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
            · intro p hp
              obtain ⟨haL, hT⟩ := Finset.mem_product.mp hp
              have haV : p.1 ∈ actV e S := (Finset.mem_filter.mp haL).1
              have hTsub : p.2 ⊆ Finset.univ \ actV e S := (Finset.mem_powersetCard.mp hT).1
              have hTcard : p.2.card = k - 1 := (Finset.mem_powersetCard.mp hT).2
              have ha_ni : p.1 ∉ p.2 := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 haV
              simp only [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem ha_ni, hTcard]; omega⟩,
                p.1, haL, ?_⟩
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hwV, rfl | hwT⟩
                · rfl
                · exact ((Finset.mem_sdiff.mp (hTsub hwT)).2 hwV).elim
              · rintro rfl; exact ⟨haV, Or.inl rfl⟩
            · intro p₁ hp1 p₂ hp2 heq
              obtain ⟨ha1, hT1⟩ := Finset.mem_product.mp hp1
              obtain ⟨ha2, hT2⟩ := Finset.mem_product.mp hp2
              have ha1V : p₁.1 ∈ actV e S := (Finset.mem_filter.mp ha1).1
              have ha2V : p₂.1 ∈ actV e S := (Finset.mem_filter.mp ha2).1
              have hT1sub := (Finset.mem_powersetCard.mp hT1).1
              have hT2sub := (Finset.mem_powersetCard.mp hT2).1
              have ha1_eq : p₁.1 = p₂.1 := by
                have hm : p₁.1 ∈ insert p₂.1 p₂.2 := heq ▸ Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp hm with h | h
                · exact h
                · exact ((Finset.mem_sdiff.mp (hT2sub h)).2 ha1V).elim
              have ha1_ni : p₁.1 ∉ p₁.2 := fun h => (Finset.mem_sdiff.mp (hT1sub h)).2 ha1V
              have ha2_ni : p₂.1 ∉ p₂.2 := fun h => (Finset.mem_sdiff.mp (hT2sub h)).2 ha2V
              have hT_eq : p₁.2 = p₂.2 := by
                have := congrArg (fun R => R.erase p₁.1) heq
                rw [ha1_eq] at this
                simpa [Finset.erase_insert (ha1_eq ▸ ha1_ni), Finset.erase_insert ha2_ni] using this
              exact Prod.ext ha1_eq hT_eq
            · intro R hR
              simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
              obtain ⟨⟨_, hRcard⟩, a, haL, hcap⟩ := hR
              have haR : a ∈ R := (Finset.mem_inter.mp (hcap ▸ Finset.mem_singleton_self a)).2
              refine ⟨(a, R.erase a), Finset.mem_product.mpr ⟨haL, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩,
                Finset.insert_erase haR⟩
              · intro w hw; simp only [Finset.mem_erase] at hw
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwV => hw.1 ?_⟩
                have : w ∈ ({a} : Finset (Fin v)) := hcap ▸ Finset.mem_inter.mpr ⟨hwV, hw.2⟩
                exact Finset.mem_singleton.mp this
              · rw [Finset.card_erase_of_mem haR, hRcard]
          rw [hbij, Finset.card_product, Finset.card_powersetCard,
            Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_fin]
        exact_mod_cast hnat
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt_hit]
      have hhg := hypergeom_hit_lb v u k hu2 hk1 huk huv
      have hLge := hlight S hS
      have hstep : (7 / 10 : ℝ) * cL * ((u : ℝ) * ((k : ℝ) / (v : ℝ))) ≤
          (1 / (Nat.choose v k : ℝ)) * ((L.card : ℝ) * (Nat.choose (v - u) (k - 1) : ℝ)) := by
        rw [show (1 / (Nat.choose v k : ℝ)) * ((L.card : ℝ) * (Nat.choose (v - u) (k - 1) : ℝ)) =
            (L.card : ℝ) * ((Nat.choose (v - u) (k - 1) : ℝ) / (Nat.choose v k : ℝ)) by ring]
        have h1 : cL * (u : ℝ) * ((7 / 10 : ℝ) * ((k : ℝ) / (v : ℝ))) ≤
            (L.card : ℝ) * ((Nat.choose (v - u) (k - 1) : ℝ) / (Nat.choose v k : ℝ)) :=
          mul_le_mul hLge hhg (by positivity) (Nat.cast_nonneg _)
        linarith
      have := mul_le_mul_of_nonneg_right hstep (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S))
      linarith
    have hR_Q : ∀ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
        ∑ S ∈ Fset, (if ∃ a ∈ (actV e S).filter (fun a =>
            ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax),
            actV e S ∩ R = {a} then S_wpc_entropy_influence_conjecture.fourier f S ^ 2 else 0) ≤
        avg (fun z => Q R z) := by
      intro R _
      have hpars_Q : avg (fun z => Q R z) =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) =>
            A ⊆ E_in R ∧ (actV e A ∩ R).card = 1 ∧ (A.card : ℝ) ≤ dmax),
            ∑ B ∈ (Finset.univ \ E_in R).powerset,
              S_wpc_entropy_influence_conjecture.fourier f (A ∪ B) ^ 2 := by
        unfold Q; rw [avg_sum]; refine Finset.sum_congr rfl fun A hA => ?_
        have hAsub : A ⊆ E_in R := (Finset.mem_filter.mp hA).2.1
        have hsq := avg_fourier_restrE_sq f (E_in R) A
        rw [if_pos hAsub] at hsq
        exact hsq
      rw [hpars_Q, ← Finset.sum_filter, Finset.sum_sigma']
      have hius : ∀ A : Finset (Fin n), (A ∩ E_in R) ∪ (A \ E_in R) = A := fun A => by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      let S_hit := Fset.filter fun S =>
        ∃ a ∈ (actV e S).filter (fun a =>
          ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax),
          actV e S ∩ R = {a}
      let S_img := S_hit.image (fun S => (⟨S ∩ E_in R, S \ E_in R⟩ :
        Sigma fun _ : Finset (Fin n) => Finset (Fin n)))
      have himg : ∑ p ∈ S_img, S_wpc_entropy_influence_conjecture.fourier f (p.1 ∪ p.2) ^ 2 =
          ∑ S ∈ S_hit, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun S _ => by rw [hius S]
        · intro S₁ _ S₂ _ heq
          have h1 : S₁ ∩ E_in R = S₂ ∩ E_in R := congrArg Sigma.fst heq
          have h2 : S₁ \ E_in R = S₂ \ E_in R := eq_of_heq (Sigma.mk.inj heq).2
          rw [← hius S₁, ← hius S₂, h1, h2]
      change ∑ S ∈ S_hit, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 ≤ _
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro p hp
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, a, haL, hcap⟩ := Finset.mem_filter.mp hS
      have haV : a ∈ actV e S := (Finset.mem_filter.mp haL).1
      have hdeg_le : ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax :=
        (Finset.mem_filter.mp haL).2
      have haR : a ∈ R := (Finset.mem_inter.mp (hcap ▸ Finset.mem_singleton_self a)).2
      have hS_in : S ∩ E_in R = S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a := by
        ext i; simp only [Finset.mem_inter, Finset.mem_filter, E_in, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hiS, h1 | h2⟩
          · refine ⟨hiS, Or.inl ?_⟩
            have hm : (e i).1.1 ∈ ({a} : Finset (Fin v)) := hcap ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, Or.inl rfl⟩, h1⟩
            exact Finset.mem_singleton.mp hm
          · refine ⟨hiS, Or.inr ?_⟩
            have hm : (e i).1.2 ∈ ({a} : Finset (Fin v)) := hcap ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, Or.inr rfl⟩, h2⟩
            exact Finset.mem_singleton.mp hm
        · rintro ⟨hiS, rfl | rfl⟩
          · exact ⟨hiS, Or.inl haR⟩
          · exact ⟨hiS, Or.inr haR⟩
      have hcapA : actV e (S ∩ E_in R) ∩ R = {a} := by
        ext w; simp only [Finset.mem_inter, actV, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, hi, hw⟩, hwR⟩
          have : w ∈ ({a} : Finset (Fin v)) := hcap ▸ Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi.1, hw⟩, hwR⟩
          exact Finset.mem_singleton.mp this
        · rintro rfl
          simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and] at haV
          obtain ⟨i, hiS, hia⟩ := haV
          refine ⟨⟨i, ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hia⟩, haR⟩
          rcases hia with h | h
          · exact Or.inl (h.symm ▸ haR)
          · exact Or.inr (h.symm ▸ haR)
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      exact ⟨⟨Finset.inter_subset_right, by rw [hcapA, Finset.card_singleton],
        by rw [hS_in]; exact hdeg_le⟩,
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl⟩
    have hlog_dr : ∀ S ∈ Fset,
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
          ((actV e S).card : ℝ) * (5 * ((r : ℝ) + 1) + 3 / 2) := by
      intro S hS
      have hSm := hF S hS
      have hu2 := hSm.1
      have huv : (actV e S).card ≤ v := by
        calc (actV e S).card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ _
          _ = v := Finset.card_fin v
      have hupos : (0 : ℝ) < ((actV e S).card : ℝ) := by exact_mod_cast (by omega : 0 < (actV e S).card)
      have hch_pos : (0 : ℝ) < (Nat.choose v (actV e S).card : ℝ) := by exact_mod_cast Nat.choose_pos huv
      have hv_lt : (v : ℝ) / ((actV e S).card : ℝ) ≤ (32 : ℝ) ^ (r + 1) := by
        rw [div_le_iff₀ hupos]
        have : (v : ℝ) < (32 : ℝ) ^ (r + 1) * ((actV e S).card : ℝ) := by exact_mod_cast hSm.2.2
        linarith
      have hlog_vu : Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ)) ≤ 5 * ((r : ℝ) + 1) := by
        calc Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))
            ≤ Real.logb 2 ((32 : ℝ) ^ (r + 1)) := Real.logb_le_logb_of_le one_lt_two (div_pos hvpos hupos) hv_lt
          _ = 5 * ((r : ℝ) + 1) := by
              rw [show (32 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (5 * (r + 1)) by
                rw [pow_mul]; norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
              push_cast; ring
      calc Real.logb 2 (Nat.choose v (actV e S).card : ℝ)
          ≤ Real.logb 2 ((Real.exp 1 * (v : ℝ) / ((actV e S).card : ℝ)) ^ (actV e S).card) :=
            Real.logb_le_logb_of_le one_lt_two hch_pos (choose_le_pow_exp v _ (by omega))
        _ = ((actV e S).card : ℝ) * (Real.logb 2 (Real.exp 1) +
              Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))) := by
            rw [Real.logb_pow, mul_div_assoc, Real.logb_mul (Real.exp_pos 1).ne' (div_pos hvpos hupos).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hupos.le
    have hsum_cap : (7 / 10 : ℝ) * cL * ((k : ℝ) / (v : ℝ)) *
        ∑ S ∈ Fset, ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 ≤
        (1 / (Nat.choose v k : ℝ)) * ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
          avg (fun z => Q R z) := by
      calc (7 / 10 : ℝ) * cL * ((k : ℝ) / (v : ℝ)) *
            ∑ S ∈ Fset, ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2
          = ∑ S ∈ Fset, (7 / 10 : ℝ) * cL * (((actV e S).card : ℝ) * ((k : ℝ) / (v : ℝ))) *
              S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
        _ ≤ ∑ S ∈ Fset, (1 / (Nat.choose v k : ℝ)) *
              ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
                if ∃ a ∈ (actV e S).filter (fun a =>
                  ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax),
                  actV e S ∩ R = {a} then
                  S_wpc_entropy_influence_conjecture.fourier f S ^ 2 else 0 :=
            Finset.sum_le_sum hcapture
        _ = (1 / (Nat.choose v k : ℝ)) * ∑ R ∈ (Finset.univ : Finset (Fin v)).powersetCard k,
              ∑ S ∈ Fset, if ∃ a ∈ (actV e S).filter (fun a =>
                ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax),
                actV e S ∩ R = {a} then
                S_wpc_entropy_influence_conjecture.fourier f S ^ 2 else 0 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hR_Q) (by positivity)
    have hsym_b := sym_restr_shell_bound e f hsym k hk1 hkv dmax hdmax
    have hcomb := hsum_cap.trans hsym_b
    have hkv_pos : 0 < (k : ℝ) / (v : ℝ) := div_pos hkpos hvpos
    have hu_sum : ∑ S ∈ Fset, ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 ≤
        ((10 / 7 : ℝ) / cL) * (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) *
          (2 * totalInfluence f) := by
      have hk_pow : ((k : ℝ) ^ (-(7 / 16 : ℝ))) = (2 : ℝ) ^ (-(7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) := by
        have hk_cast : (k : ℝ) = (2 : ℝ) ^ ((5 * r - 2 : ℕ) : ℝ) := by
          unfold k; rw [Real.rpow_natCast]; norm_cast
        rw [hk_cast, ← Real.rpow_mul two_pos.le, Nat.cast_sub (by omega : 2 ≤ 5 * r)]
        push_cast; congr 1; ring
      rw [hk_pow] at hcomb
      have hpow_merge : (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax) *
          (2 : ℝ) ^ (-(7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) =
          (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [hpow_merge] at hcomb
      have hdiv := le_of_mul_le_mul_right (by linarith :
        ((7 / 10 : ℝ) * cL * ∑ S ∈ Fset, ((actV e S).card : ℝ) *
            S_wpc_entropy_influence_conjecture.fourier f S ^ 2) * ((k : ℝ) / (v : ℝ)) ≤
        ((2 : ℝ) ^ ((27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) *
            (2 * totalInfluence f)) * ((k : ℝ) / (v : ℝ))) hkv_pos
      have hdiv2 := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (10 / 7 : ℝ) / cL)
      have hcanc : (10 / 7 : ℝ) / cL * ((7 / 10 : ℝ) * cL *
          ∑ S ∈ Fset, ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2) =
          ∑ S ∈ Fset, ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
        rw [← mul_assoc, show (10 / 7 : ℝ) / cL * ((7 / 10 : ℝ) * cL) = cL / cL by ring,
          div_self hcL.ne', one_mul]
      linarith
    calc ∑ S ∈ Fset, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.logb 2 (Nat.choose v (actV e S).card : ℝ)
        ≤ (5 * ((r : ℝ) + 1) + 3 / 2) *
            ∑ S ∈ Fset, ((actV e S).card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
          have := mul_le_mul_of_nonneg_left (hlog_dr S hS) (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S))
          linarith
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hu_sum (by positivity : 0 ≤ 5 * ((r : ℝ) + 1) + 3 / 2)
          linarith

private lemma active_vtx_macro_entropy {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hsym : GraphSym e f) :
    ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
      (51 : ℝ) * totalInfluence f := by
  have hInn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlog2e : Real.logb 2 (Real.exp 1) ≤ 3 / 2 := by
    have he : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hl := Real.logb_le_logb_of_le one_lt_two (by positivity) he.le
    rw [Real.logb_pow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two] at hl
    push_cast at hl; linarith
  let S_ne := Finset.univ.erase (∅ : Finset (Fin n))
  let S_easy := S_ne.filter fun S =>
    Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤ 43 * (S.card : ℝ)
  let S_macro := S_ne.filter fun S =>
    ¬ Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤ 43 * (S.card : ℝ)
  have hsplit : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) =
      (∑ S ∈ S_easy, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ)) +
      (∑ S ∈ S_macro, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S_ne _ _).symm
  have heasy : ∑ S ∈ S_easy, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤ 43 * totalInfluence f := by
    unfold totalInfluence; rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ S_easy, 43 * ((S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2) :=
          Finset.sum_le_sum fun S hS => by
            nlinarith [(Finset.mem_filter.mp hS).2, sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S)]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  -- Classify S ∈ S_macro into dyadic shells D_r: v / 32^{r+1} < u ≤ v / 32^r for r ≥ 4!
  have hmacro_u : ∀ S ∈ S_macro, 2 ≤ (actV e S).card ∧ 32 ^ 4 * (actV e S).card ≤ v := by
    intro S hS
    have hne : S ≠ ∅ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hS).1
    obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hu2 : 2 ≤ (actV e S).card := by
      have hsub : ({(e i).1.1, (e i).1.2} : Finset (Fin v)) ⊆ actV e S := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, by rcases hu with rfl | rfl <;> simp⟩
      calc 2 = ({(e i).1.1, (e i).1.2} : Finset (Fin v)).card := (Finset.card_pair (ne_of_lt (e i).2)).symm
        _ ≤ (actV e S).card := Finset.card_le_card hsub
    have huv : (actV e S).card ≤ v := by
      calc (actV e S).card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ _
        _ = v := Finset.card_fin v
    have hgt : 43 * (S.card : ℝ) < Real.logb 2 (Nat.choose v (actV e S).card : ℝ) := by
      have := (Finset.mem_filter.mp hS).2; linarith
    have hu2S : ((actV e S).card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast actV_card_le_two_mul e S
    have hch_ub := choose_le_pow_exp v (actV e S).card (by omega)
    have hupos : (0 : ℝ) < ((actV e S).card : ℝ) := by exact_mod_cast (by omega : 0 < (actV e S).card)
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hch_pos : (0 : ℝ) < (Nat.choose v (actV e S).card : ℝ) := by
      exact_mod_cast Nat.choose_pos huv
    have hlog_ub : Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
        ((actV e S).card : ℝ) * (Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ)) + 3 / 2) := by
      calc Real.logb 2 (Nat.choose v (actV e S).card : ℝ)
          ≤ Real.logb 2 ((Real.exp 1 * (v : ℝ) / ((actV e S).card : ℝ)) ^ (actV e S).card) :=
            Real.logb_le_logb_of_le one_lt_two hch_pos hch_ub
        _ = ((actV e S).card : ℝ) * Real.logb 2 (Real.exp 1 * ((v : ℝ) / ((actV e S).card : ℝ))) := by
            rw [Real.logb_pow, mul_div_assoc]
        _ = ((actV e S).card : ℝ) * (Real.logb 2 (Real.exp 1) +
              Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))) := by
            rw [Real.logb_mul (Real.exp_pos 1).ne' (div_pos hvpos hupos).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hupos.le
    have hlog_gt : (20 : ℝ) < Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ)) := by nlinarith
    have hpow_lt : (32 : ℝ) ^ (4 : ℕ) < (v : ℝ) / ((actV e S).card : ℝ) := by
      have h20 : Real.logb 2 ((32 : ℝ) ^ (4 : ℕ)) = 20 := by
        rw [show (32 : ℝ) ^ (4 : ℕ) = (2 : ℝ) ^ (20 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]; norm_num
      rw [← h20] at hlog_gt
      by_contra hle; push Not at hle
      linarith [Real.logb_le_logb_of_le one_lt_two (div_pos hvpos hupos) hle]
    have hmul : (32 : ℝ) ^ (4 : ℕ) * ((actV e S).card : ℝ) ≤ (v : ℝ) :=
      ((lt_div_iff₀ hupos).mp hpow_lt).le
    exact ⟨hu2, by exact_mod_cast hmul⟩
  -- For each shell r ≥ 4, bound D_r = {S ∈ S_macro | v < 32^{r+1} * u(S) ∧ 32^r * u(S) ≤ v}
  let Dr : ℕ → Finset (Finset (Fin n)) := fun r =>
    S_macro.filter fun S => 32 ^ r * (actV e S).card ≤ v ∧ v < 32 ^ (r + 1) * (actV e S).card
  have hDr_spec : ∀ (r : ℕ) S, S ∈ Dr r →
      2 ≤ (actV e S).card ∧ 32 ^ r * (actV e S).card ≤ v ∧ v < 32 ^ (r + 1) * (actV e S).card := by
    intro r S hS
    have hSm := Finset.mem_filter.mp hS
    exact ⟨(hmacro_u S hSm.1).1, hSm.2.1, hSm.2.2⟩
  -- Shell r = 4 (dmax = 1, cL = 33/43)
  have hr4_bound : ∑ S ∈ Dr 4, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤ (155 / 100 : ℝ) * totalInfluence f := by
    have hlight4 : ∀ S ∈ Dr 4, (33 / 43 : ℝ) * ((actV e S).card : ℝ) ≤
        (((actV e S).filter fun a =>
          ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ 1).card : ℝ) := by
      intro S hS
      have hSm := Finset.mem_filter.mp hS
      have hu2 := (hmacro_u S hSm.1).1
      have huv : (actV e S).card ≤ v := by
        calc (actV e S).card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ _
          _ = v := Finset.card_fin v
      have hupos : (0 : ℝ) < ((actV e S).card : ℝ) := by exact_mod_cast (by omega : 0 < (actV e S).card)
      have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
      have hch_pos : (0 : ℝ) < (Nat.choose v (actV e S).card : ℝ) := by exact_mod_cast Nat.choose_pos huv
      have hgt : 43 * (S.card : ℝ) < Real.logb 2 (Nat.choose v (actV e S).card : ℝ) := by
        have := (Finset.mem_filter.mp hSm.1).2; linarith
      have hv_lt : (v : ℝ) / ((actV e S).card : ℝ) ≤ (32 : ℝ) ^ 5 := by
        rw [div_le_iff₀ hupos]
        have : (v : ℝ) < (32 : ℝ) ^ 5 * ((actV e S).card : ℝ) := by exact_mod_cast hSm.2.2
        linarith
      have hlog_ub : Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
          ((actV e S).card : ℝ) * (53 / 2) := by
        have hl : Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ)) ≤ 25 := by
          calc Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))
              ≤ Real.logb 2 ((32 : ℝ) ^ 5) := Real.logb_le_logb_of_le one_lt_two (div_pos hvpos hupos) hv_lt
            _ = 25 := by rw [show (32 : ℝ) ^ 5 = (2 : ℝ) ^ (25 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one one_lt_two]; norm_num
        calc Real.logb 2 (Nat.choose v (actV e S).card : ℝ)
            ≤ Real.logb 2 ((Real.exp 1 * (v : ℝ) / ((actV e S).card : ℝ)) ^ (actV e S).card) :=
              Real.logb_le_logb_of_le one_lt_two hch_pos (choose_le_pow_exp v _ (by omega))
          _ = ((actV e S).card : ℝ) * (Real.logb 2 (Real.exp 1) +
                Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))) := by
              rw [Real.logb_pow, mul_div_assoc, Real.logb_mul (Real.exp_pos 1).ne' (div_pos hvpos hupos).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hupos.le
      -- Every a ∈ actV e S has deg ≥ 1, and heavy ones have deg ≥ 2!
      let L := (actV e S).filter fun a =>
        ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ 1
      let H := (actV e S).filter fun a =>
        ¬ ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ 1
      have hcard_sum : L.card + H.card = (actV e S).card :=
        Finset.card_filter_add_card_filter_not _
      have hdeg_lb : (L.card : ℝ) + 2 * (H.card : ℝ) ≤ 2 * (S.card : ℝ) := by
        have hsum_deg : (∑ a ∈ actV e S, ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ)) =
            2 * (S.card : ℝ) := by exact_mod_cast sum_degS_eq_two_mul e S
        rw [← hsum_deg, ← Finset.sum_filter_add_sum_filter_not (actV e S)
          (fun a => ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ 1)]
        have h1 : (L.card : ℝ) ≤ ∑ a ∈ L, ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) := by
          calc (L.card : ℝ) = ∑ _a ∈ L, (1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun a ha => by
                have haV := (Finset.mem_filter.mp ha).1
                simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and] at haV
                obtain ⟨i, hiS, hia⟩ := haV
                exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hia⟩⟩
        have h2 : 2 * (H.card : ℝ) ≤ ∑ a ∈ H, ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) := by
          calc 2 * (H.card : ℝ) = ∑ _a ∈ H, (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun a ha => by
                have hgt1 : 1 < ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) := by
                  have := (Finset.mem_filter.mp ha).2; linarith
                have hnat : 2 ≤ (S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card := by
                  have : 1 < (S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card := by exact_mod_cast hgt1
                  omega
                exact_mod_cast hnat
        linarith
      have hc_cast : (L.card : ℝ) + (H.card : ℝ) = ((actV e S).card : ℝ) := by exact_mod_cast hcard_sum
      linarith
    have h4 := dyadic_shell_bound e f hsym hInn hlog2e (Dr 4) 4 le_rfl 1 (33 / 43) zero_le_one
      (by norm_num) (hDr_spec 4) hlight4
    have hpow4 : (2 : ℝ) ^ ((27 / 16 : ℝ) * 1 - (7 / 16 : ℝ) * (5 * (4 : ℝ) - 2)) ≤ 1 / 64 := by
      have h1 : (27 / 16 : ℝ) * 1 - (7 / 16 : ℝ) * (5 * (4 : ℝ) - 2) ≤ -6 := by norm_num
      calc (2 : ℝ) ^ ((27 / 16 : ℝ) * 1 - (7 / 16 : ℝ) * (5 * (4 : ℝ) - 2))
          ≤ (2 : ℝ) ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 1 / 64 := by norm_num
    push_cast at h4
    have hnum : ((10 / 7 : ℝ) / (33 / 43)) * (5 * ((4 : ℝ) + 1) + 3 / 2) * (1 / 64) * 2 ≤ 155 / 100 := by
      norm_num
    have h4' : ((10 / 7 : ℝ) / (33 / 43)) * (5 * ((4 : ℝ) + 1) + 3 / 2) *
        (2 : ℝ) ^ ((27 / 16 : ℝ) * 1 - (7 / 16 : ℝ) * (5 * (4 : ℝ) - 2)) * (2 * totalInfluence f) ≤
        (155 / 100 : ℝ) * totalInfluence f := by
      have hpre_nn : 0 ≤ ((10 / 7 : ℝ) / (33 / 43)) * (5 * ((4 : ℝ) + 1) + 3 / 2) := by norm_num
      have hstep1 := mul_le_mul_of_nonneg_left hpow4 hpre_nn
      nlinarith
    exact h4.trans h4'
  -- Shells r ≥ 5 (dmax = 3*(5r + 13/2)/43, cL = 1/3)
  have hr5_bound : ∀ r : ℕ, 5 ≤ r →
      ∑ S ∈ Dr r, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
        ((30 / 7 : ℝ) * (1 / 80)) * (5 * ((r : ℝ) + 1) + 3 / 2) * (2 / 5 : ℝ) ^ (r - 5) *
          (2 * totalInfluence f) := by
    intro r hr5
    set dmax : ℝ := 3 * (5 * ((r : ℝ) + 1) + 3 / 2) / 43
    have hdmax_nn : 0 ≤ dmax := by unfold dmax; positivity
    have hlight_r : ∀ S ∈ Dr r, (1 / 3 : ℝ) * ((actV e S).card : ℝ) ≤
        (((actV e S).filter fun a =>
          ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax).card : ℝ) := by
      intro S hS
      have hSm := Finset.mem_filter.mp hS
      have hu2 := (hmacro_u S hSm.1).1
      have huv : (actV e S).card ≤ v := by
        calc (actV e S).card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ _
          _ = v := Finset.card_fin v
      have hupos : (0 : ℝ) < ((actV e S).card : ℝ) := by exact_mod_cast (by omega : 0 < (actV e S).card)
      have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
      have hch_pos : (0 : ℝ) < (Nat.choose v (actV e S).card : ℝ) := by exact_mod_cast Nat.choose_pos huv
      have hgt : 43 * (S.card : ℝ) < Real.logb 2 (Nat.choose v (actV e S).card : ℝ) := by
        have := (Finset.mem_filter.mp hSm.1).2; linarith
      have hv_lt : (v : ℝ) / ((actV e S).card : ℝ) ≤ (32 : ℝ) ^ (r + 1) := by
        rw [div_le_iff₀ hupos]
        have : (v : ℝ) < (32 : ℝ) ^ (r + 1) * ((actV e S).card : ℝ) := by exact_mod_cast hSm.2.2
        linarith
      have hlog_ub : Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
          ((actV e S).card : ℝ) * (5 * ((r : ℝ) + 1) + 3 / 2) := by
        have hl : Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ)) ≤ 5 * ((r : ℝ) + 1) := by
          calc Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))
              ≤ Real.logb 2 ((32 : ℝ) ^ (r + 1)) := Real.logb_le_logb_of_le one_lt_two (div_pos hvpos hupos) hv_lt
            _ = 5 * ((r : ℝ) + 1) := by
                rw [show (32 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (5 * (r + 1)) by rw [pow_mul]; norm_num,
                  Real.logb_pow, Real.logb_self_eq_one one_lt_two]; push_cast; ring
        calc Real.logb 2 (Nat.choose v (actV e S).card : ℝ)
            ≤ Real.logb 2 ((Real.exp 1 * (v : ℝ) / ((actV e S).card : ℝ)) ^ (actV e S).card) :=
              Real.logb_le_logb_of_le one_lt_two hch_pos (choose_le_pow_exp v _ (by omega))
          _ = ((actV e S).card : ℝ) * (Real.logb 2 (Real.exp 1) +
                Real.logb 2 ((v : ℝ) / ((actV e S).card : ℝ))) := by
              rw [Real.logb_pow, mul_div_assoc, Real.logb_mul (Real.exp_pos 1).ne' (div_pos hvpos hupos).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hupos.le
      let L := (actV e S).filter fun a =>
        ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax
      let H := (actV e S).filter fun a =>
        ¬ ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax
      have hcard_sum : (L.card : ℝ) + (H.card : ℝ) = ((actV e S).card : ℝ) := by
        exact_mod_cast Finset.card_filter_add_card_filter_not _
      have hH_le : dmax * (H.card : ℝ) ≤ 2 * (S.card : ℝ) := by
        have hsum_deg : (∑ a ∈ actV e S, ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ)) =
            2 * (S.card : ℝ) := by exact_mod_cast sum_degS_eq_two_mul e S
        rw [← hsum_deg]
        calc dmax * (H.card : ℝ) = ∑ _a ∈ H, dmax := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ H, ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) :=
              Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.mp ha).2; linarith
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun a => ¬ ((S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card : ℝ) ≤ dmax) (actV e S))
              fun _ _ _ => Nat.cast_nonneg _
      have hdmax_pos : 0 < dmax := by unfold dmax; positivity
      have hH_frac : (H.card : ℝ) ≤ (2 / 3 : ℝ) * ((actV e S).card : ℝ) := by
        have h2S : 2 * (S.card : ℝ) ≤ (2 / 3 : ℝ) * dmax * ((actV e S).card : ℝ) := by
          unfold dmax; linarith
        nlinarith
      linarith
    have hr_b := dyadic_shell_bound e f hsym hInn hlog2e (Dr r) r (by omega) dmax (1 / 3) hdmax_nn
      (by norm_num) (hDr_spec r) hlight_r
    have hexp_le : (27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2) ≤
        -(19 / 3 : ℝ) - (3 / 2 : ℝ) * ((r - 5 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr5]; push_cast; unfold dmax
      have hr5' : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
      linarith
    have h2_19_3 : (2 : ℝ) ^ (-(19 / 3 : ℝ)) ≤ 1 / 80 := by
      have h80 : (80 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (19 / 3 : ℝ) := by positivity
      have hle : (80 : ℝ) ≤ (2 : ℝ) ^ (19 / 3 : ℝ) := by
        have hp := Real.rpow_le_rpow (by norm_num) h80 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast 80 3, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
          show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast 2 19, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat] at hp
        rwa [show (19 : ℝ) * (1 / 3) = 19 / 3 by norm_num] at hp
      rw [Real.rpow_neg two_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hle
    have h2_3_2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / 5 := by
      have h52 : (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : ((5 / 2 : ℝ)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
        have hp := Real.rpow_le_rpow (by norm_num) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (5 / 2) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast 2 3, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat] at hp
        rwa [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num] at hp
      rw [Real.rpow_neg two_pos.le, ← one_div, show (2 / 5 : ℝ) = 1 / (5 / 2) by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) h52
    have hpow_ub : (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2)) ≤
        (1 / 80 : ℝ) * (2 / 5 : ℝ) ^ (r - 5) := by
      calc (2 : ℝ) ^ ((27 / 16 : ℝ) * dmax - (7 / 16 : ℝ) * (5 * (r : ℝ) - 2))
          ≤ (2 : ℝ) ^ (-(19 / 3 : ℝ) - (3 / 2 : ℝ) * ((r - 5 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (2 : ℝ) ^ (-(19 / 3 : ℝ)) * ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (r - 5) := by
            rw [sub_eq_add_neg, Real.rpow_add two_pos, ← Real.rpow_natCast,
              ← Real.rpow_mul two_pos.le]; congr 2; ring
        _ ≤ (1 / 80 : ℝ) * (2 / 5 : ℝ) ^ (r - 5) :=
            mul_le_mul h2_19_3 (pow_le_pow_left₀ (by positivity) h2_3_2 _) (by positivity) (by norm_num)
    have h10_3 : (10 / 7 : ℝ) / (1 / 3) = 30 / 7 := by norm_num
    rw [h10_3] at hr_b
    exact hr_b.trans (by
      have hnn1 : 0 ≤ (30 / 7 : ℝ) * (5 * ((r : ℝ) + 1) + 3 / 2) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hpow_ub hnn1
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * totalInfluence f)
      linarith)
  -- Sum over all shells r ∈ {4, ..., v + 4} (every S ∈ S_macro lies in some Dr r with 4 ≤ r < v + 5!)
  have hmacro_sum : ∑ S ∈ S_macro, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
        Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤ 8 * totalInfluence f := by
    have hcov : ∀ S ∈ S_macro, ∃ r ∈ Finset.Ico 4 (v + 5), S ∈ Dr r := by
      intro S hS
      have hmu := hmacro_u S hS
      have hu_pos : 0 < (actV e S).card := by omega
      have hbound : v < 32 ^ (v + 5) * (actV e S).card := by
        have h32 : v < 32 ^ (v + 5) := by
          calc v < 2 ^ v := Nat.lt_two_pow_self
            _ ≤ 2 ^ (v + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ 32 ^ (v + 5) := Nat.pow_le_pow_left (by norm_num) _
        nlinarith
      let T := (Finset.range (v + 5)).filter fun r => 32 ^ r * (actV e S).card ≤ v
      have h4T : 4 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmu.2⟩
      set r := T.max' ⟨4, h4T⟩
      have hrT : r ∈ T := Finset.max'_mem T ⟨4, h4T⟩
      have hr4 : 4 ≤ r := Finset.le_max' T 4 h4T
      have hr_lt : r < v + 5 := Finset.mem_range.mp (Finset.mem_filter.mp hrT).1
      have hr_le : 32 ^ r * (actV e S).card ≤ v := (Finset.mem_filter.mp hrT).2
      have hr_gt : v < 32 ^ (r + 1) * (actV e S).card := by
        by_contra hle; push Not at hle
        by_cases hnext : r + 1 < v + 5
        · have hmem : r + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnext, hle⟩
          have := Finset.le_max' T (r + 1) hmem; omega
        · have heq : r + 1 = v + 5 := by omega
          rw [heq] at hle; omega
      exact ⟨r, Finset.mem_Ico.mpr ⟨hr4, hr_lt⟩, Finset.mem_filter.mpr ⟨hS, hr_le, hr_gt⟩⟩
    have hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Dr r₁) (Dr r₂) := by
      intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro S h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : 32 ^ (r₁ + 1) ≤ 32 ^ r₂ := Nat.pow_le_pow_right (by norm_num) hlt
        nlinarith
      · have hp : 32 ^ (r₂ + 1) ≤ 32 ^ r₁ := Nat.pow_le_pow_right (by norm_num) hgt
        nlinarith
    have hbiU : S_macro = (Finset.Ico 4 (v + 5)).biUnion Dr := by
      ext S; simp only [Finset.mem_biUnion]
      exact ⟨hcov S, fun ⟨_, _, hS⟩ => (Finset.mem_filter.mp hS).1⟩
    rw [hbiU, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne)]
    have hIco : Finset.Ico 4 (v + 5) = insert 4 (Finset.Ico 5 (v + 5)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have htail : ∑ r ∈ Finset.Ico 5 (v + 5),
        ∑ S ∈ Dr r, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
        ((30 / 7 : ℝ) * (1 / 80)) * 59 * (2 * totalInfluence f) := by
      have hre : ∑ r ∈ Finset.Ico 5 (v + 5),
          ∑ S ∈ Dr r, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤
          ∑ m ∈ Finset.range v,
            ((30 / 7 : ℝ) * (1 / 80)) * (63 / 2 + 5 * (m : ℝ)) * (2 / 5 : ℝ) ^ m *
              (2 * totalInfluence f) := by
        rw [show Finset.Ico 5 (v + 5) = (Finset.range v).image (· + 5) by
          ext r; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨r - 5, by omega, by omega⟩, fun ⟨m, hm, heq⟩ => by omega⟩,
          Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_le_sum fun m _ => ?_
        have hb := hr5_bound (m + 5) (by omega)
        rw [Nat.add_sub_cancel] at hb
        push_cast at hb
        linarith [show 5 * ((m : ℝ) + 5 + 1) + 3 / 2 = 63 / 2 + 5 * (m : ℝ) by ring]
      have hsum_exact : ∑ m ∈ Finset.range v, (63 / 2 + 5 * (m : ℝ)) * (2 / 5 : ℝ) ^ m ≤ 59 := by
        have hstep : ∀ M : ℕ,
            ∑ m ∈ Finset.range M, (63 / 2 + 5 * (m : ℝ)) * (2 / 5 : ℝ) ^ m =
            1045 / 18 - (1045 / 18 + (25 / 3) * (M : ℝ)) * (2 / 5 : ℝ) ^ M := by
          intro M; induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
        rw [hstep v]
        have hnn : 0 ≤ (1045 / 18 + (25 / 3) * (v : ℝ)) * (2 / 5 : ℝ) ^ v := by positivity
        linarith [show (1045 / 18 : ℝ) ≤ 59 by norm_num]
      have hfac : ∑ m ∈ Finset.range v,
            ((30 / 7 : ℝ) * (1 / 80)) * (63 / 2 + 5 * (m : ℝ)) * (2 / 5 : ℝ) ^ m *
              (2 * totalInfluence f) =
          (((30 / 7 : ℝ) * (1 / 80)) * (2 * totalInfluence f)) *
            ∑ m ∈ Finset.range v, (63 / 2 + 5 * (m : ℝ)) * (2 / 5 : ℝ) ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfac] at hre
      have hcoeff_nn : 0 ≤ ((30 / 7 : ℝ) * (1 / 80)) * (2 * totalInfluence f) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_exact hcoeff_nn
      linarith
    linarith [hr4_bound, htail]
  linarith [hsplit, heasy, hmacro_sum]

/-! ### Part 5: Explicit Larger-Degree Orientation Prior `Q(S)` & Final Closure (`≤ 72 · I(f)`) -/

private lemma comp_card_le (u d : ℕ) :
    ((Finset.univ : Finset (Fin u → Fin (d + 1))).filter (fun D => ∑ a, (D a).val = d)).card ≤
      Nat.choose (u + d) d := by
  have hhockey : ∀ a b : ℕ, ∑ j ∈ Finset.range (b + 1), Nat.choose (a + j) j = Nat.choose (a + b + 1) b := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ih, show a + (b + 1) = a + b + 1 by omega,
        Nat.choose_succ_succ (a + b + 1) b]
  induction u generalizing d with
  | zero =>
    calc _ ≤ (Finset.univ : Finset (Fin 0 → Fin (d + 1))).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = Nat.choose (0 + d) d := by simp
  | succ u ih =>
    let F := (Finset.univ : Finset (Fin (u + 1) → Fin (d + 1))).filter (fun D => ∑ a, (D a).val = d)
    have hsplit : F.card = ∑ k ∈ Finset.range (d + 1),
        (F.filter fun D => (D 0).val = k).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun D : Fin (u + 1) → Fin (d + 1) => (D 0).val)
        (t := Finset.range (d + 1)) (fun D _ => Finset.mem_range.mpr (D 0).2)]
      exact Finset.sum_congr rfl fun k _ => (Finset.card_eq_sum_ones _).symm
    rw [hsplit]
    have hfib : ∀ k ∈ Finset.range (d + 1),
        (F.filter fun D => (D 0).val = k).card ≤
        ((Finset.univ : Finset (Fin u → Fin (d - k + 1))).filter
          (fun D' => ∑ a, (D' a).val = d - k)).card := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.card_le_card_of_injOn
        (fun D a => if hDF : D ∈ F ∧ (D 0).val = k then
          ⟨(D a.succ).val, by
            have hs := (Finset.mem_filter.mp hDF.1).2
            rw [Fin.sum_univ_succ, hDF.2] at hs
            have hle : (D a.succ).val ≤ ∑ b : Fin u, (D b.succ).val :=
              Finset.single_le_sum (f := fun b : Fin u => (D b.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            omega⟩
          else ⟨0, Nat.succ_pos _⟩) ?_ ?_
      · intro D hD
        rw [Finset.mem_coe] at hD ⊢
        have hD' := Finset.mem_filter.mp hD
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hs := (Finset.mem_filter.mp hD'.1).2
        rw [Fin.sum_univ_succ, hD'.2] at hs
        simp only [dif_pos hD']
        omega
      · intro D₁ hD1 D₂ hD2 heq
        rw [Finset.mem_coe] at hD1 hD2
        have h1 := Finset.mem_filter.mp hD1
        have h2 := Finset.mem_filter.mp hD2
        funext i; cases i using Fin.cases with
        | zero => exact Fin.ext (h1.2.trans h2.2.symm)
        | succ j =>
          have hj := congrArg (fun g => (g j).val) heq
          dsimp only at hj
          rw [dif_pos h1, dif_pos h2] at hj
          exact Fin.ext hj
    calc ∑ k ∈ Finset.range (d + 1), (F.filter fun D => (D 0).val = k).card
        ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose (u + (d - k)) (d - k) :=
          Finset.sum_le_sum fun k hk => (hfib k hk).trans (ih (d - k))
      _ = ∑ j ∈ Finset.range (d + 1), Nat.choose (u + j) j := by
          refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
          · intro k₁ hk1 k₂ hk2 h; have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega
          · intro j hj; refine ⟨d - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩
          · intro _ _; rfl
      _ = Nat.choose (u + d + 1) d := hhockey u d
      _ = Nat.choose (u + 1 + d) d := by congr 1; omega

private lemma choose_3d_le (d : ℕ) : (Nat.choose (3 * d) d : ℝ) ≤ (27 / 4 : ℝ) ^ d := by
  have hbin := add_pow (1 / 2 : ℝ) (1 : ℝ) (3 * d)
  have hterm : (1 / 2 : ℝ) ^ d * (1 : ℝ) ^ (3 * d - d) * (Nat.choose (3 * d) d : ℝ) ≤
      (1 / 2 + 1 : ℝ) ^ (3 * d) := by
    rw [hbin]
    exact Finset.single_le_sum
      (f := fun k => (1 / 2 : ℝ) ^ k * (1 : ℝ) ^ (3 * d - k) * (Nat.choose (3 * d) k : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : d < 3 * d + 1))
  simp only [one_pow, mul_one] at hterm
  have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ (2 : ℝ) ^ d)
  have hl : (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d * (Nat.choose (3 * d) d : ℝ)) = (Nat.choose (3 * d) d : ℝ) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  have hr : (2 : ℝ) ^ d * (1 / 2 + 1 : ℝ) ^ (3 * d) = (27 / 4 : ℝ) ^ d := by
    rw [show (1 / 2 + 1 : ℝ) ^ (3 * d) = ((3 / 2 : ℝ) ^ 3) ^ d by rw [← pow_mul]; norm_num,
      ← mul_pow]; norm_num
  linarith

private lemma two_d_sub_one_pow5_le (d : ℕ) (hd : 1 ≤ d) :
    ((2 * d - 1 : ℕ) : ℝ) ^ 5 ≤ (16 : ℝ) ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      cases k with
      | zero => norm_num
      | succ k =>
        have hk1 : 1 ≤ k + 2 := by omega
        have hih := ih hk1
        have hstep : ((2 * (k + 3) - 1 : ℕ) : ℝ) ^ 5 ≤ 16 * ((2 * (k + 2) - 1 : ℕ) : ℝ) ^ 5 := by
          have ha : (2 * (k + 3) - 1 : ℕ) = 2 * k + 5 := by omega
          have hb : (2 * (k + 2) - 1 : ℕ) = 2 * k + 3 := by omega
          rw [ha, hb]; push_cast
          have h53 : (2 * (k : ℝ) + 5) ≤ (5 / 3 : ℝ) * (2 * (k : ℝ) + 3) := by linarith
          calc (2 * (k : ℝ) + 5) ^ 5 ≤ ((5 / 3 : ℝ) * (2 * (k : ℝ) + 3)) ^ 5 :=
                pow_le_pow_left₀ (by positivity) h53 5
            _ = (5 / 3 : ℝ) ^ 5 * (2 * (k : ℝ) + 3) ^ 5 := by rw [mul_pow]
            _ ≤ 16 * (2 * (k : ℝ) + 3) ^ 5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        calc ((2 * (k + 3) - 1 : ℕ) : ℝ) ^ 5
            ≤ 16 * ((2 * (k + 2) - 1 : ℕ) : ℝ) ^ 5 := hstep
          _ ≤ 16 * (16 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = (16 : ℝ) ^ (k + 3) := by ring

private def degS_fn {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (a : Fin v) : ℕ :=
  (S.filter fun i => (e i).1.1 = a ∨ (e i).1.2 = a).card

private def src_fn {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (i : Fin n) : Fin v :=
  if degS_fn e S (e i).1.2 > degS_fn e S (e i).1.1 then (e i).1.2 else (e i).1.1

private def dst_fn {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (i : Fin n) : Fin v :=
  if degS_fn e S (e i).1.2 > degS_fn e S (e i).1.1 then (e i).1.1 else (e i).1.2

private def outNbr_fn {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (a : Fin v) : Finset (Fin v) :=
  (S.filter fun i => src_fn e S i = a).image (dst_fn e S)

private def outDeg_fn {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (a : Fin v) : ℕ :=
  (outNbr_fn e S a).card

private noncomputable def graphQ {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) : ℝ :=
  (1 / (2 : ℝ) ^ S.card) * (1 / (2 * (S.card : ℝ) - 1)) *
    (1 / (Nat.choose v (actV e S).card : ℝ)) *
    (1 / (Nat.choose ((actV e S).card + S.card) S.card : ℝ)) *
    ∏ a ∈ actV e S, (1 / (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ))

private lemma src_max {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (i : Fin n) :
    degS_fn e S (src_fn e S i) = max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) := by
  unfold src_fn
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

private lemma src_dst_ne {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (i : Fin n) : src_fn e S i ≠ dst_fn e S i := by
  unfold src_fn dst_fn
  split_ifs
  · exact (ne_of_lt (e i).2).symm
  · exact ne_of_lt (e i).2

private lemma src_dst_ends {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (i : Fin n) :
    ({src_fn e S i, dst_fn e S i} : Finset (Fin v)) = {(e i).1.1, (e i).1.2} := by
  unfold src_fn dst_fn
  split_ifs
  · exact Finset.pair_comm _ _
  · rfl

private lemma outDeg_eq {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (a : Fin v) :
    outDeg_fn e S a = (S.filter fun i => src_fn e S i = a).card := by
  unfold outDeg_fn outNbr_fn
  refine Finset.card_image_of_injOn fun i₁ hi1 i₂ hi2 heq => ?_
  have hs1 := (Finset.mem_filter.mp hi1).2; have hs2 := (Finset.mem_filter.mp hi2).2
  rw [← edgeOf_self e i₁, ← edgeOf_self e i₂, edgeOf_eq_iff, ← src_dst_ends e S i₁,
    ← src_dst_ends e S i₂, hs1, hs2, heq]

private lemma sum_outDeg {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) : ∑ a ∈ actV e S, outDeg_fn e S a = S.card := by
  simp_rw [outDeg_eq e S]
  rw [← Finset.card_biUnion]
  · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hiS, _⟩; exact hiS
    · intro hiS; refine ⟨src_fn e S i, ?_, hiS, rfl⟩
      simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨i, hiS, ?_⟩; unfold src_fn; split_ifs <;> simp
  · intro a₁ _ a₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma outNbr_sub {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (a : Fin v) : outNbr_fn e S a ⊆ (actV e S).erase a := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hiS, hs⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_erase.mpr ⟨(hs ▸ src_dst_ne e S i).symm, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, ?_⟩
  unfold dst_fn; split_ifs <;> simp

private lemma graphQ_pos {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (hS : S ∈ Finset.univ.erase (∅ : Finset (Fin n))) :
    0 < graphQ e S := by
  have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
  have hd1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have huv : (actV e S).card ≤ v := (Finset.card_le_univ _).trans_eq (Finset.card_fin v)
  have h2d1 : (0 : ℝ) < 2 * (S.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hd1
    linarith
  have hc1 : (0 : ℝ) < (Nat.choose v (actV e S).card : ℝ) := by exact_mod_cast Nat.choose_pos huv
  have hc2 : (0 : ℝ) < (Nat.choose ((actV e S).card + S.card) S.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left S.card (actV e S).card)
  have hc3 : 0 < ∏ a ∈ actV e S, (1 / (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ)) :=
    Finset.prod_pos fun a ha => div_pos one_pos (by
      exact_mod_cast Nat.choose_pos (by
        have hle := Finset.card_le_card (outNbr_sub e S a)
        rwa [Finset.card_erase_of_mem ha] at hle))
  unfold graphQ; positivity

private lemma graphQ_sum_le_one {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2}) :
    ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), graphQ e S ≤ 1 := by
  let S_ne := Finset.univ.erase (∅ : Finset (Fin n))
  have hU_fiber : ∀ (d u : ℕ) (U : Finset (Fin v)), 1 ≤ d → 2 ≤ u → U.card = u →
      ∑ S ∈ S_ne.filter (fun S => S.card = d ∧ actV e S = U),
        ∏ a ∈ U, (1 / (Nat.choose (u - 1) (outDeg_fn e S a) : ℝ)) ≤
      (Nat.choose (u + d) d : ℝ) := by
    intro d u U hd1 hu2 hUcard
    let eU : Fin u ≃ {a : Fin v // a ∈ U} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
    let degVec : Finset (Fin n) → (Fin u → Fin (d + 1)) := fun S idx =>
      ⟨min d (outDeg_fn e S (eU idx).1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    let ValidD := (Finset.univ : Finset (Fin u → Fin (d + 1))).filter (fun D => ∑ idx, (D idx).val = d)
    have hmap_valid : ∀ S ∈ S_ne.filter (fun S => S.card = d ∧ actV e S = U), degVec S ∈ ValidD := by
      intro S hS
      obtain ⟨_, hdS, hUS⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsum_d : ∑ a ∈ U, outDeg_fn e S a = d := by rw [← hUS, sum_outDeg e S, hdS]
      have hle_d : ∀ a ∈ U, outDeg_fn e S a ≤ d := fun a ha => by
        rw [← hsum_d]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
      have hsum_eU : ∑ idx : Fin u, (degVec S idx).val = ∑ a : {a : Fin v // a ∈ U}, outDeg_fn e S a.1 := by
        rw [← Equiv.sum_comp eU]
        exact Finset.sum_congr rfl fun idx _ => Nat.min_eq_right (hle_d (eU idx).1 (eU idx).2)
      rw [hsum_eU, Finset.sum_coe_sort U (outDeg_fn e S), hsum_d]
    rw [← Finset.sum_fiberwise_of_maps_to hmap_valid]
    have hD_fiber : ∀ D ∈ ValidD,
        ∑ S ∈ (S_ne.filter (fun S => S.card = d ∧ actV e S = U)).filter (fun S => degVec S = D),
          ∏ a ∈ U, (1 / (Nat.choose (u - 1) (outDeg_fn e S a) : ℝ)) ≤ 1 := by
      intro D _
      let F_D := (S_ne.filter (fun S => S.card = d ∧ actV e S = U)).filter (fun S => degVec S = D)
      have hprod_eq : ∀ S ∈ F_D,
          ∏ a ∈ U, (1 / (Nat.choose (u - 1) (outDeg_fn e S a) : ℝ)) =
          1 / (∏ idx : Fin u, (Nat.choose (u - 1) (D idx).val : ℝ)) := by
        intro S hS
        obtain ⟨hS1, hSD⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hdS, hUS⟩ := Finset.mem_filter.mp hS1
        have hle_d : ∀ a ∈ U, outDeg_fn e S a ≤ d := fun a ha => by
          rw [← hdS, ← sum_outDeg e S, hUS]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
        congr 1; rw [← Finset.prod_coe_sort U, ← Equiv.prod_comp eU]
        refine Finset.prod_congr rfl fun idx _ => ?_
        have := congrArg (fun g => (g idx).val) hSD
        simp only [degVec, Nat.min_eq_right (hle_d (eU idx).1 (eU idx).2)] at this
        rw [this]
      have hcard_FD : F_D.card ≤ ∏ idx : Fin u, Nat.choose (u - 1) (D idx).val := by
        let tgt : Finset ((idx : Fin u) → Finset (Fin v)) :=
          Fintype.piFinset fun idx => (U.erase (eU idx).1).powersetCard (D idx).val
        have hcard_tgt : tgt.card = ∏ idx : Fin u, Nat.choose (u - 1) (D idx).val := by
          rw [Fintype.card_piFinset]
          refine Finset.prod_congr rfl fun idx _ => ?_
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem (eU idx).2, hUcard]
        rw [← hcard_tgt]
        refine Finset.card_le_card_of_injOn (fun S idx => outNbr_fn e S (eU idx).1) ?_ ?_
        · intro S hS
          have hS' := Finset.mem_coe.mp hS
          obtain ⟨hS1, hSD⟩ := Finset.mem_filter.mp hS'
          obtain ⟨_, hdS, hUS⟩ := Finset.mem_filter.mp hS1
          have hle_d : ∀ a ∈ U, outDeg_fn e S a ≤ d := fun a ha => by
            rw [← hdS, ← sum_outDeg e S, hUS]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
          rw [Finset.mem_coe, Fintype.mem_piFinset]; intro idx
          refine Finset.mem_powersetCard.mpr ⟨hUS ▸ outNbr_sub e S (eU idx).1, ?_⟩
          have := congrArg (fun g => (g idx).val) hSD
          simp only [degVec, Nat.min_eq_right (hle_d (eU idx).1 (eU idx).2)] at this
          exact this
        · intro S₁ hS1 S₂ hS2 heq
          have hS1' := Finset.mem_coe.mp hS1
          have hS2' := Finset.mem_coe.mp hS2
          have hU1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS1').1).2.2
          have hU2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS2').1).2.2
          have hrec : ∀ S, actV e S = U → ∀ i, i ∈ S ↔
              ∃ idx : Fin u, ((e i).1.1 = (eU idx).1 ∧ (e i).1.2 ∈ outNbr_fn e S (eU idx).1) ∨
                ((e i).1.2 = (eU idx).1 ∧ (e i).1.1 ∈ outNbr_fn e S (eU idx).1) := by
            intro S hUS i; constructor
            · intro hiS
              have hsU : src_fn e S i ∈ U := by
                rw [← hUS]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, ?_⟩
                unfold src_fn; split_ifs <;> simp
              refine ⟨eU.symm ⟨src_fn e S i, hsU⟩, ?_⟩
              have hidx : (eU (eU.symm ⟨src_fn e S i, hsU⟩)).1 = src_fn e S i := by simp
              have hdm : dst_fn e S i ∈ outNbr_fn e S (src_fn e S i) :=
                Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, rfl⟩, rfl⟩
              rw [hidx]
              dsimp only [src_fn] at hdm ⊢
              dsimp only [dst_fn] at hdm
              split_ifs at hdm ⊢
              · exact Or.inr ⟨rfl, hdm⟩
              · exact Or.inl ⟨rfl, hdm⟩
            · rintro ⟨idx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · obtain ⟨j, hj, hdst⟩ := Finset.mem_image.mp h2
                obtain ⟨hjS, hsrc⟩ := Finset.mem_filter.mp hj
                have hij : i = j := by
                  rw [← edgeOf_self e i, ← edgeOf_self e j, edgeOf_eq_iff, ← src_dst_ends e S j,
                    hsrc, hdst, h1]
                exact hij ▸ hjS
              · obtain ⟨j, hj, hdst⟩ := Finset.mem_image.mp h2
                obtain ⟨hjS, hsrc⟩ := Finset.mem_filter.mp hj
                have hij : i = j := by
                  rw [← edgeOf_self e i, ← edgeOf_self e j, edgeOf_eq_iff, ← src_dst_ends e S j,
                    hsrc, hdst, h1, Finset.pair_comm]
                exact hij ▸ hjS
          ext i; rw [hrec S₁ hU1 i, hrec S₂ hU2 i]
          simp_rw [congrFun heq]
      rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
      by_cases hFD0 : F_D.card = 0
      · simp [hFD0]
      · have hprod_pos : (0 : ℝ) < ∏ idx : Fin u, (Nat.choose (u - 1) (D idx).val : ℝ) := by
          have hne : (∏ idx : Fin u, Nat.choose (u - 1) (D idx).val) ≠ 0 := by omega
          have hpos : 0 < ∏ idx : Fin u, Nat.choose (u - 1) (D idx).val := Nat.pos_of_ne_zero hne
          exact_mod_cast hpos
        have hle_r : (F_D.card : ℝ) ≤ ∏ idx : Fin u, (Nat.choose (u - 1) (D idx).val : ℝ) := by
          exact_mod_cast hcard_FD
        rw [mul_one_div, div_le_one hprod_pos]; exact hle_r
    calc ∑ D ∈ ValidD, ∑ S ∈ (S_ne.filter (fun S => S.card = d ∧ actV e S = U)).filter
            (fun S => degVec S = D), ∏ a ∈ U, (1 / (Nat.choose (u - 1) (outDeg_fn e S a) : ℝ))
        ≤ ∑ _D ∈ ValidD, (1 : ℝ) := Finset.sum_le_sum hD_fiber
      _ = (ValidD.card : ℝ) := by simp
      _ ≤ (Nat.choose (u + d) d : ℝ) := by exact_mod_cast comp_card_le u d
  have hd_fiber : ∀ d ∈ Finset.Icc 1 n,
      ∑ S ∈ S_ne.filter (fun S => S.card = d), graphQ e S ≤ (1 / (2 : ℝ) ^ d) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hmap_u : ∀ S ∈ S_ne.filter (fun S => S.card = d),
        (actV e S).card ∈ Finset.Icc 2 (min v (2 * d)) := by
      intro S hS
      obtain ⟨hne, hdS⟩ := Finset.mem_filter.mp hS
      obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hne)
      have hu2 : 2 ≤ (actV e S).card := by
        have hsub : ({(e i).1.1, (e i).1.2} : Finset (Fin v)) ⊆ actV e S := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, by rcases ha with rfl | rfl <;> simp⟩
        calc 2 = ({(e i).1.1, (e i).1.2} : Finset (Fin v)).card := (Finset.card_pair (ne_of_lt (e i).2)).symm
          _ ≤ (actV e S).card := Finset.card_le_card hsub
      have huv : (actV e S).card ≤ v := (Finset.card_le_univ _).trans_eq (Finset.card_fin v)
      have hu2d : (actV e S).card ≤ 2 * d := hdS ▸ actV_card_le_two_mul e S
      exact Finset.mem_Icc.mpr ⟨hu2, le_min huv hu2d⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap_u]
    have hu_step : ∀ u ∈ Finset.Icc 2 (min v (2 * d)),
        ∑ S ∈ (S_ne.filter (fun S => S.card = d)).filter (fun S => (actV e S).card = u), graphQ e S ≤
        (1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) := by
      intro u hu
      have hu2 : 2 ≤ u := (Finset.mem_Icc.mp hu).1
      have huv : u ≤ v := le_trans (Finset.mem_Icc.mp hu).2 (min_le_left _ _)
      have hmap_U : ∀ S ∈ (S_ne.filter (fun S => S.card = d)).filter (fun S => (actV e S).card = u),
          actV e S ∈ (Finset.univ : Finset (Fin v)).powersetCard u := fun S hS =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap_U]
      have hU_step : ∀ U ∈ (Finset.univ : Finset (Fin v)).powersetCard u,
          ∑ S ∈ ((S_ne.filter (fun S => S.card = d)).filter (fun S => (actV e S).card = u)).filter
            (fun S => actV e S = U), graphQ e S ≤
          (1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) * (1 / (Nat.choose v u : ℝ)) := by
        intro U hU
        have hUcard : U.card = u := (Finset.mem_powersetCard.mp hU).2
        have hfilt : ((S_ne.filter (fun S => S.card = d)).filter (fun S => (actV e S).card = u)).filter
            (fun S => actV e S = U) = S_ne.filter (fun S => S.card = d ∧ actV e S = U) := by
          ext S; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ => ⟨h1, h2, h4⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, h2⟩, h3 ▸ hUcard⟩, h3⟩⟩
        rw [hfilt]
        have hconst_Q : ∀ S ∈ S_ne.filter (fun S => S.card = d ∧ actV e S = U),
            graphQ e S = ((1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) * (1 / (Nat.choose v u : ℝ)) *
              (1 / (Nat.choose (u + d) d : ℝ))) *
              ∏ a ∈ U, (1 / (Nat.choose (u - 1) (outDeg_fn e S a) : ℝ)) := by
          intro S hS; obtain ⟨_, hdS, hUS⟩ := Finset.mem_filter.mp hS
          unfold graphQ; rw [hdS, hUS, hUcard]
        rw [Finset.sum_congr rfl hconst_Q, ← Finset.mul_sum]
        have hc2 : (0 : ℝ) < (Nat.choose (u + d) d : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_left d u)
        have hpre_nn : 0 ≤ (1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) *
            (1 / (Nat.choose v u : ℝ)) * (1 / (Nat.choose (u + d) d : ℝ)) := by
          have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have h2d1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
          positivity
        calc _ ≤ ((1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) * (1 / (Nat.choose v u : ℝ)) *
                (1 / (Nat.choose (u + d) d : ℝ))) * (Nat.choose (u + d) d : ℝ) :=
              mul_le_mul_of_nonneg_left (hU_fiber d u U hd1 hu2 hUcard) hpre_nn
          _ = _ := by rw [mul_assoc, one_div_mul_cancel hc2.ne', mul_one]
      calc _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin v)).powersetCard u,
              (1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) * (1 / (Nat.choose v u : ℝ)) :=
            Finset.sum_le_sum hU_step
        _ = (Nat.choose v u : ℝ) * ((1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) *
              (1 / (Nat.choose v u : ℝ))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
        _ = _ := by
            have hc : (Nat.choose v u : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos huv).ne'
            field_simp
    calc _ ≤ ∑ _u ∈ Finset.Icc 2 (min v (2 * d)), (1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1)) :=
          Finset.sum_le_sum hu_step
      _ = ((Finset.Icc 2 (min v (2 * d))).card : ℝ) * ((1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ) - 1) * ((1 / (2 : ℝ) ^ d) * (1 / (2 * (d : ℝ) - 1))) := by
          have hcard_le : (Finset.Icc 2 (min v (2 * d))).card ≤ 2 * d - 1 := by
            rw [Nat.card_Icc]; omega
          have hcr : ((Finset.Icc 2 (min v (2 * d))).card : ℝ) ≤ 2 * (d : ℝ) - 1 := by
            have : ((Finset.Icc 2 (min v (2 * d))).card : ℝ) ≤ ((2 * d - 1 : ℕ) : ℝ) := by
              exact_mod_cast hcard_le
            rwa [Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
          have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have h2d1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
          exact mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = 1 / (2 : ℝ) ^ d := by
          have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          field_simp [show 2 * (d : ℝ) - 1 ≠ 0 by linarith]
  have hmap_d : ∀ S ∈ S_ne, S.card ∈ Finset.Icc 1 n := fun S hS =>
    Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)),
      (Finset.card_le_univ S).trans_eq (Finset.card_fin n)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap_d]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ d ∈ Finset.Icc 1 n, ∑ S ∈ S_ne.filter (fun S => S.card = d), graphQ e S
      ≤ ∑ d ∈ Finset.Icc 1 n, (1 / (2 : ℝ) ^ d) := Finset.sum_le_sum hd_fiber
    _ = ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) := by
        rw [show Finset.Icc 1 n = (Finset.range n).image (· + 1) by
          ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ => ⟨d - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ => by omega⟩,
          Finset.sum_image (fun a _ b _ h => by omega)]
        exact Finset.sum_congr rfl fun k _ => by rw [one_div_pow]
    _ = 1 - (1 / 2 : ℝ) ^ n := hgeom n
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma graphQ_log_ub {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (S : Finset (Fin n)) (hS : S ∈ Finset.univ.erase (∅ : Finset (Fin n))) :
    Real.logb 2 (1 / graphQ e S) ≤
      ((180 + 280 + 145 + 107) / 100 : ℝ) * (S.card : ℝ) +
      Real.logb 2 (Nat.choose v (actV e S).card : ℝ) +
      ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) := by
  have hlog2p : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
  have hd1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hu2 : 2 ≤ (actV e S).card := by
    obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hsub : ({(e i).1.1, (e i).1.2} : Finset (Fin v)) ⊆ actV e S := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, by rcases ha with rfl | rfl <;> simp⟩
    calc 2 = ({(e i).1.1, (e i).1.2} : Finset (Fin v)).card := (Finset.card_pair (ne_of_lt (e i).2)).symm
      _ ≤ (actV e S).card := Finset.card_le_card hsub
  have huv : (actV e S).card ≤ v := (Finset.card_le_univ _).trans_eq (Finset.card_fin v)
  have h2d1_pos : (0 : ℝ) < 2 * (S.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hd1
    linarith
  have hc1_pos : (0 : ℝ) < (Nat.choose v (actV e S).card : ℝ) := by exact_mod_cast Nat.choose_pos huv
  have hc2_pos : (0 : ℝ) < (Nat.choose ((actV e S).card + S.card) S.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left S.card (actV e S).card)
  have hc3_pos : ∀ a ∈ actV e S, (0 : ℝ) < (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ) :=
    fun a ha => by
      exact_mod_cast Nat.choose_pos (by
        have hle := Finset.card_le_card (outNbr_sub e S a)
        rwa [Finset.card_erase_of_mem ha] at hle)
  have h1Q : 1 / graphQ e S = (2 : ℝ) ^ S.card * (2 * (S.card : ℝ) - 1) *
      (Nat.choose v (actV e S).card : ℝ) * (Nat.choose ((actV e S).card + S.card) S.card : ℝ) *
      ∏ a ∈ actV e S, (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ) := by
    unfold graphQ
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    have hp : ∏ a ∈ actV e S, (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ) ≠ 0 :=
      (Finset.prod_pos hc3_pos).ne'
    field_simp
  rw [h1Q, Real.logb_mul (by positivity) (Finset.prod_pos hc3_pos).ne',
    Real.logb_mul (by positivity) hc2_pos.ne',
    Real.logb_mul (by positivity) hc1_pos.ne',
    Real.logb_mul (by positivity) h2d1_pos.ne',
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hb1 : (S.card : ℝ) + Real.logb 2 (2 * (S.card : ℝ) - 1) ≤ (180 / 100 : ℝ) * (S.card : ℝ) := by
    have hp5 := two_d_sub_one_pow5_le S.card hd1
    have hcast : ((2 * S.card - 1 : ℕ) : ℝ) = 2 * (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * S.card)]; push_cast; ring
    rw [hcast] at hp5
    have hl := Real.logb_le_logb_of_le one_lt_two (pow_pos h2d1_pos 5) hp5
    rw [Real.logb_pow, show (16 : ℝ) ^ S.card = (2 : ℝ) ^ (4 * S.card) by rw [pow_mul]; norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hl
    push_cast at hl; linarith
  have hb2 : Real.logb 2 (Nat.choose ((actV e S).card + S.card) S.card : ℝ) ≤
      (280 / 100 : ℝ) * (S.card : ℝ) := by
    have hle3 : (Nat.choose ((actV e S).card + S.card) S.card : ℝ) ≤ (27 / 4 : ℝ) ^ S.card := by
      have h1 : Nat.choose ((actV e S).card + S.card) S.card ≤ Nat.choose (3 * S.card) S.card :=
        Nat.choose_le_choose S.card (by have := actV_card_le_two_mul e S; omega)
      exact (by exact_mod_cast h1 : (Nat.choose _ _ : ℝ) ≤ _).trans (choose_3d_le S.card)
    have h27 : Real.logb 2 (27 / 4 : ℝ) ≤ 280 / 100 := by
      have hp : ((27 / 4 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 14 := by norm_num
      have hl := Real.logb_le_logb_of_le one_lt_two (by norm_num) hp
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hl
      push_cast at hl; linarith
    calc Real.logb 2 (Nat.choose ((actV e S).card + S.card) S.card : ℝ)
        ≤ Real.logb 2 ((27 / 4 : ℝ) ^ S.card) := Real.logb_le_logb_of_le one_lt_two hc2_pos hle3
      _ = (S.card : ℝ) * Real.logb 2 (27 / 4 : ℝ) := Real.logb_pow 2 (27 / 4 : ℝ) S.card
      _ ≤ (280 / 100 : ℝ) * (S.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hb3 : Real.logb 2 (∏ a ∈ actV e S, (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ)) ≤
      ((145 + 107) / 100 : ℝ) * (S.card : ℝ) +
      ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) := by
    have hlog_prod : Real.logb 2 (∏ a ∈ actV e S, (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ)) =
        ∑ a ∈ actV e S, Real.logb 2 (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ) := by
      unfold Real.logb; rw [Real.log_prod (fun a ha => (hc3_pos a ha).ne'), Finset.sum_div]
    rw [hlog_prod]
    have hlog2_lb : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he_lb : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog2e_ub : Real.logb 2 (Real.exp 1) ≤ 145 / 100 := by
      unfold Real.logb; rw [Real.log_exp, div_le_iff₀ hlog2p]; linarith
    have hterm_a : ∀ a ∈ actV e S,
        Real.logb 2 (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ) ≤
        (145 / 100 : ℝ) * (outDeg_fn e S a : ℝ) +
        (1 / (Real.exp 1 * Real.log 2)) * (degS_fn e S a : ℝ) +
        (outDeg_fn e S a : ℝ) * Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ)) := by
      intro a ha
      have hda_pos : 1 ≤ degS_fn e S a := by
        simp only [actV, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨i, hiS, hia⟩ := ha
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hia⟩⟩
      have hda_r : (0 : ℝ) < (degS_fn e S a : ℝ) := by exact_mod_cast (by omega : 0 < degS_fn e S a)
      cases hk0 : outDeg_fn e S a with
      | zero =>
        simp only [Nat.choose_zero_right, Nat.cast_one, Real.logb_one, Nat.cast_zero,
          mul_zero, zero_mul, add_zero, zero_add]
        positivity
      | succ m =>
        have hk_pos : 1 ≤ m + 1 := Nat.succ_pos m
        have hk_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk_pos
        have hu1_le : (((actV e S).card - 1 : ℕ) : ℝ) ≤ (v : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ (actV e S).card)]; push_cast
          have : ((actV e S).card : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
          linarith
        have hu1_pos : (0 : ℝ) < (((actV e S).card - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < (actV e S).card - 1)
        have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by linarith
        have hch := choose_le_pow_exp ((actV e S).card - 1) (m + 1) hk_pos
        have hch_v : (Nat.choose ((actV e S).card - 1) (m + 1) : ℝ) ≤
            (Real.exp 1 * ((v : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) :=
          hch.trans (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu1_le (Real.exp_pos 1).le) hk_r.le) _)
        have hc_pos : (0 : ℝ) < (Nat.choose ((actV e S).card - 1) (m + 1) : ℝ) := by
          rw [← hk0]; exact hc3_pos a ha
        have hlog_ch : Real.logb 2 (Nat.choose ((actV e S).card - 1) (m + 1) : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * (Real.logb 2 (Real.exp 1) +
              Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ)) +
              Real.logb 2 ((degS_fn e S a : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
          have hdiv_eq : (((v : ℝ) - 1) / (degS_fn e S a : ℝ)) * ((degS_fn e S a : ℝ) / ((m + 1 : ℕ) : ℝ)) =
              ((v : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) := by field_simp [hda_r.ne', hk_r.ne']
          calc Real.logb 2 (Nat.choose ((actV e S).card - 1) (m + 1) : ℝ)
              ≤ Real.logb 2 ((Real.exp 1 * ((v : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) :=
                Real.logb_le_logb_of_le one_lt_two hc_pos hch_v
            _ = ((m + 1 : ℕ) : ℝ) * Real.logb 2 (Real.exp 1 *
                  ((((v : ℝ) - 1) / (degS_fn e S a : ℝ)) * ((degS_fn e S a : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by
                rw [Real.logb_pow, hdiv_eq, mul_div_assoc]
            _ = _ := by
                rw [Real.logb_mul (Real.exp_pos 1).ne'
                      (mul_pos (div_pos hv1_pos hda_r) (div_pos hda_r hk_r)).ne',
                  Real.logb_mul (div_pos hv1_pos hda_r).ne' (div_pos hda_r hk_r).ne', add_assoc]
        have hlog_x : ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((degS_fn e S a : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (1 / (Real.exp 1 * Real.log 2)) * (degS_fn e S a : ℝ) := by
          have hle := Real.log_le_sub_one_of_pos
            (div_pos (div_pos hda_r hk_r) (Real.exp_pos 1))
          rw [Real.log_div (div_pos hda_r hk_r).ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
          unfold Real.logb
          have hm := mul_le_mul_of_nonneg_left hle hk_r.le
          have hs : ((m + 1 : ℕ) : ℝ) * ((degS_fn e S a : ℝ) / ((m + 1 : ℕ) : ℝ) / Real.exp 1) =
              (degS_fn e S a : ℝ) / Real.exp 1 := by field_simp [hk_r.ne', (Real.exp_pos 1).ne']
          have hle2 : ((m + 1 : ℕ) : ℝ) * Real.log ((degS_fn e S a : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
              (degS_fn e S a : ℝ) / Real.exp 1 := by linarith
          have hd2 := div_le_div_of_nonneg_right hle2 hlog2p.le
          rw [mul_div_assoc] at hd2
          exact hd2.trans_eq (by ring)
        nlinarith
    have hsum_max : ∑ a ∈ actV e S, (outDeg_fn e S a : ℝ) * Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ)) =
        ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) := by
      have h1 : ∀ a ∈ actV e S,
          (outDeg_fn e S a : ℝ) * Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ)) =
          ∑ i ∈ S.filter (fun i => src_fn e S i = a),
            Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) := by
        intro a _
        rw [outDeg_eq e S a]
        calc ((S.filter fun i => src_fn e S i = a).card : ℝ) * Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ))
            = ∑ _i ∈ S.filter (fun i => src_fn e S i = a), Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := Finset.sum_congr rfl fun i hi => by
              rw [← (Finset.mem_filter.mp hi).2, src_max e S i, Nat.cast_max]
      rw [Finset.sum_congr rfl h1]
      exact Finset.sum_fiberwise_of_maps_to (g := src_fn e S) (t := actV e S)
        (fun i hi => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, ?_⟩
          unfold src_fn; split_ifs <;> simp)
        (fun i => Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)))
    have hsum_out : ∑ a ∈ actV e S, (outDeg_fn e S a : ℝ) = (S.card : ℝ) := by
      exact_mod_cast sum_outDeg e S
    have hsum_deg : ∑ a ∈ actV e S, (degS_fn e S a : ℝ) = 2 * (S.card : ℝ) := by
      exact_mod_cast sum_degS_eq_two_mul e S
    have h2el : 2 / (Real.exp 1 * Real.log 2) ≤ 107 / 100 := by
      rw [div_le_iff₀ (mul_pos (Real.exp_pos 1) hlog2p)]; nlinarith
    calc ∑ a ∈ actV e S, Real.logb 2 (Nat.choose ((actV e S).card - 1) (outDeg_fn e S a) : ℝ)
        ≤ ∑ a ∈ actV e S, ((145 / 100 : ℝ) * (outDeg_fn e S a : ℝ) +
            (1 / (Real.exp 1 * Real.log 2)) * (degS_fn e S a : ℝ) +
            (outDeg_fn e S a : ℝ) * Real.logb 2 (((v : ℝ) - 1) / (degS_fn e S a : ℝ))) :=
          Finset.sum_le_sum hterm_a
      _ = (145 / 100 : ℝ) * (S.card : ℝ) + (2 / (Real.exp 1 * Real.log 2)) * (S.card : ℝ) +
            ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hsum_out, hsum_deg, hsum_max]; ring
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  linarith

private theorem twoWedge_graph_fei {n v : ℕ} (e : Fin n ≃ {p : Fin v × Fin v // p.1 < p.2})
    (f : (Fin n → Bool) → Bool) (hsym : GraphSym e f) (hdom : TwoWedgeDom e f) :
    spectralEntropy f ≤ 72 * totalInfluence f := by
  have hInn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let S_ne := Finset.univ.erase (∅ : Finset (Fin n))
  set m2 := S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2
  have hpars : ∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = 1 := by
    have hp := parseval (fun x => sgn (f x))
    have h1x : avg (fun x => sgn (f x) ^ 2) = 1 := by
      rw [show (fun x => sgn (f x) ^ 2) = fun _ => (1 : ℝ) from funext fun x => sgn_sq (f x), avg_const]
    rw [h1x] at hp; exact hp
  have hV_eq : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = 1 - m2 := by
    have h := Finset.add_sum_erase Finset.univ
      (fun S => S_wpc_entropy_influence_conjecture.fourier f S ^ 2) (Finset.mem_univ ∅)
    linarith
  have hV_nn : 0 ≤ 1 - m2 := by rw [← hV_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hV_nn.eq_or_lt with hV0 | hVpos
  · have hfz : ∀ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S = 0 := fun S hS =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        (hV_eq.trans hV0.symm) S hS)
    have hm2_1 : m2 = 1 := by linarith
    have hspec0 : spectralEntropy f = 0 := by
      unfold spectralEntropy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      have h0 : S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2 *
          Real.logb 2 (1 / S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2) = 0 := by
        rw [show S_wpc_entropy_influence_conjecture.fourier f ∅ ^ 2 = m2 from rfl, hm2_1]; simp
      have hrest : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) = 0 :=
        Finset.sum_eq_zero fun S hS => by simp [hfz S hS]
      linarith
    linarith
  · have hQ_sum_le1 := graphQ_sum_le_one e
    have hlog2p : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hgibbs_ne : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
        (1 - m2) * Real.logb 2 (1 / (1 - m2)) +
          ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 * Real.logb 2 (1 / graphQ e S) := by
      have hpt : ∀ S ∈ S_ne,
          (S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) *
            Real.log (1 / (S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2))) ≤
          (S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) * Real.log (1 / graphQ e S) +
            (graphQ e S - S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) := fun S hS =>
        gibbs_nat (div_nonneg (sq_nonneg _) hVpos.le) (graphQ_pos e S hS)
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hV_eq,
        div_self hVpos.ne'] at hs
      have hmul := mul_le_mul_of_nonneg_left (hs.trans (by linarith [hQ_sum_le1])) hVpos.le
      rw [Finset.mul_sum, Finset.mul_sum] at hmul
      have hl : ∑ S ∈ S_ne, (1 - m2) * ((S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) *
            Real.log (1 / (S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)))) =
          (∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.log (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2)) -
            (1 - m2) * Real.log (1 / (1 - m2)) := by
        have ht : ∀ S ∈ S_ne, (1 - m2) * ((S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) *
              Real.log (1 / (S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)))) =
            S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              Real.log (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) -
              S_wpc_entropy_influence_conjecture.fourier f S ^ 2 * Real.log (1 / (1 - m2)) := by
          intro S _
          by_cases hf0 : S_wpc_entropy_influence_conjecture.fourier f S = 0
          · simp [hf0]
          · have hf2 : 0 < S_wpc_entropy_influence_conjecture.fourier f S ^ 2 := sq_pos_of_ne_zero hf0
            rw [show 1 / (S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) =
              (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) / (1 / (1 - m2)) by field_simp,
              Real.log_div (by positivity) (by positivity)]
            field_simp
        rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.sum_mul, hV_eq]
      have hr : ∑ S ∈ S_ne, (1 - m2) * ((S_wpc_entropy_influence_conjecture.fourier f S ^ 2 / (1 - m2)) *
            Real.log (1 / graphQ e S)) =
          ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 * Real.log (1 / graphQ e S) :=
        Finset.sum_congr rfl fun S _ => by field_simp
      rw [hl, hr] at hmul
      have hdiv := div_le_div_of_nonneg_right (show ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.log (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
          (1 - m2) * Real.log (1 / (1 - m2)) +
            ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 * Real.log (1 / graphQ e S) by linarith) hlog2p.le
      rw [add_div, Finset.sum_div, Finset.sum_div] at hdiv
      simpa only [Real.logb, mul_div_assoc] using hdiv
    have hvar := var_ent_le f
    have hvtx := active_vtx_macro_entropy e f hsym
    have hlogm := log_maxdeg_le e f hdom
    have hspec_split : spectralEntropy f =
        m2 * Real.logb 2 (1 / m2) +
          ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.logb 2 (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) := by
      unfold spectralEntropy; exact (Finset.add_sum_erase _ _ (Finset.mem_univ ∅)).symm
    have hsum_logQ : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (1 / graphQ e S) ≤
        ((180 + 280 + 145 + 107) / 100 : ℝ) * totalInfluence f +
        (∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (Nat.choose v (actV e S).card : ℝ)) +
        (∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ))) := by
      have hterm : ∀ S ∈ S_ne,
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 * Real.logb 2 (1 / graphQ e S) ≤
          ((180 + 280 + 145 + 107) / 100 : ℝ) *
            ((S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2) +
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            Real.logb 2 (Nat.choose v (actV e S).card : ℝ) +
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) :=
        fun S hS => by
          have := mul_le_mul_of_nonneg_left (graphQ_log_ub e S hS) (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier f S))
          linarith
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hIeq : ∑ S ∈ S_ne, (S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2 =
          totalInfluence f := by
        unfold totalInfluence
        have h := Finset.add_sum_erase Finset.univ
          (fun S : Finset (Fin n) => (S.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier f S ^ 2)
          (Finset.mem_univ ∅)
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at h
        exact h
      have hlogeq : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) =
          ∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) := by
        have h := Finset.add_sum_erase Finset.univ
          (fun S : Finset (Fin n) => S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
            ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)))
          (Finset.mem_univ ∅)
        simp only [Finset.sum_empty, mul_zero, zero_add] at h
        exact h
      rw [hIeq, hlogeq] at hs; exact hs
    have hvar' : m2 * Real.logb 2 (1 / m2) + (1 - m2) * Real.logb 2 (1 / (1 - m2)) ≤
        (345 / 100 : ℝ) * totalInfluence f := hvar
    have hvtx' : ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          Real.logb 2 (Nat.choose v (actV e S).card : ℝ) ≤ (51 : ℝ) * totalInfluence f := hvtx
    have hlogm' : ∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
          ∑ i ∈ S, Real.logb 2 (((v : ℝ) - 1) / (max (degS_fn e S (e i).1.1) (degS_fn e S (e i).1.2) : ℝ)) ≤
        (835 / 100 : ℝ) * totalInfluence f := hlogm
    calc spectralEntropy f
        = m2 * Real.logb 2 (1 / m2) +
            ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              Real.logb 2 (1 / S_wpc_entropy_influence_conjecture.fourier f S ^ 2) := hspec_split
      _ ≤ (m2 * Real.logb 2 (1 / m2) + (1 - m2) * Real.logb 2 (1 / (1 - m2))) +
            ∑ S ∈ S_ne, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 *
              Real.logb 2 (1 / graphQ e S) := by
          have := add_le_add (le_refl (m2 * Real.logb 2 (1 / m2))) hgibbs_ne
          rw [← add_assoc] at this; exact this
      _ ≤ (345 / 100 : ℝ) * totalInfluence f +
            (((180 + 280 + 145 + 107) / 100 : ℝ) * totalInfluence f +
              (51 : ℝ) * totalInfluence f + (835 / 100 : ℝ) * totalInfluence f) :=
          add_le_add hvar' (hsum_logQ.trans (add_le_add (add_le_add le_rfl hvtx') hlogm'))
      _ ≤ 72 * totalInfluence f := by linarith only [hInn]

theorem r20_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R20.H1 := by
  intro n v e f hsym hclass
  rcases hclass with hloew | hcut | hdeg
  · exact twoWedge_graph_fei e f hsym (loewner_imp_twoWedgeDom e f hloew)
  · exact twoWedge_graph_fei e f hsym (cutMono_imp_twoWedgeDom e f hcut)
  · exact twoWedge_graph_fei e f hsym (degMono_imp_twoWedgeDom e f hdeg)

end OMA.FEIR20H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R20.H1 :=
  OMA.FEIR20H1.r20_h1_proof
