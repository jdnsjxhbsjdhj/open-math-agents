import OMAReductions.R_wpc_entropy_influence_conjecture_R26

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R26.H1`

We prove all five general-Boolean and real-hypercube theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R26.H1`:

1. **R29 Thm 1 (`thm1_sumset_floor`)**: exact slope-`1` sumset entropy floor and general `k`-fold
   XOR sumset bound for every probability distribution on `Fin n → Bool`, via coordinatewise
   conditional-entropy subadditivity (Gibbs inequality) and `φ₂(q) ≤ 2 q`.
2. **R28 Thm 1 (`thm2_mde_peeling`)**: exact two-function `MDE` block-peeling sandwich
   `0 ≤ H(p₁ * p₂) - E_z[H_full(g₁ · (g₂)_z)] ≤ 2 · min(I(g₁), I(g₂))` for all `L²`-unit real
   functions `g₁, g₂`, via Fourier convolution on shifts `z`, Jensen, and Gross LSI.
3. **R32 Thm 1 (`thm3_plaquette_epiv`)**: exact 2D-plaquette symmetry
   `I_j(1_{E_i}) = I_i(1_{E_j}) = (1/8)(1 - E_x[g(x) g(x^{⊕i}) g(x^{⊕j}) g(x^{⊕i⊕j})])`,
   diamagnetic bound `E_piv(f) ≤ E(f) - I(f)`, and exact pivotal-energy stability
   `E_z[E_piv(f · f_z)] = 2 ∑_{i ≠ j} I_j(1_{E_i}) (1 - 4 I_j(1_{E_i})) ≤ 2 E_piv(f)`.
4. **R31 Thm 2 (`thm4_epiv_fei_r7`)**: KKLMS-free global `E_piv` FEI bound
   `κ_f(p) ≤ 3 + (log 2) · p · (E_piv / I)`, global bound
   `H_full(f) ≤ (2 · max 0 (log ((log 2 / 2) · (E_piv / I))) + 5) · I`, and explicit `(R7)`,
   via Russo–Margulis differentiation, single-coordinate block peeling, Harper edge-isoperimetry,
   and Han's inequality.
5. **R24 Thm 24.1 + Fresh-Tab Thm 1 (`thm5_barq_etot_sandwich`)**: two-sided quantitative
   Gross-LSI sandwich `2 - 2 · bar_q(g) ≤ E_tot(g) ≤ 2 - (2 / 3) · bar_q(g)` for all real `g`
   with `I(g) > 0`, via `ψ(s) ≥ s² / 2` and `(1 - t⁴) artanh(t) ≤ t + t³ / 3`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR26H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 0: Core Definitions, Discrete Fourier Calculus, Gross LSI, & Harper–Hart -/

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

private def xr {n : ℕ} (x z : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (z i)

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]

private lemma fl_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    fl (fl x i) j = fl (fl x j) i := by
  ext k; by_cases hki : k = i
  · subst hki; simp [fl, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [fl, hij.symm]
    · simp [fl, hki, hkj]

private lemma xr_invol {n : ℕ} (z : Fin n → Bool) :
    Function.Involutive (fun x : Fin n → Bool => xr x z) := by
  intro x; ext i; simp [xr]

private lemma xr_comm {n : ℕ} (x z : Fin n → Bool) : xr x z = xr z x := by
  ext i; simp [xr, Bool.xor_comm]

private lemma xr_fl_left {n : ℕ} (x z : Fin n → Bool) (i : Fin n) :
    xr (fl x i) z = fl (xr x z) i := by
  ext j; by_cases hj : j = i
  · subst hj; simp [xr, fl]
  · simp [xr, fl, hj]

private lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : chi S x ^ 2 = 1 := by
  unfold chi; rw [← Finset.prod_pow]; simp [sgn_sq]

private lemma chi_xr {n : ℕ} (S : Finset (Fin n)) (x z : Fin n → Bool) :
    chi S (xr x z) = chi S x * chi S z := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => sgn_xor (x i) (z i)

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have h1 : ∀ A : Finset (Fin n),
      chi A x = ∏ i : Fin n, if i ∈ A then sgn (x i) else 1 := fun A => by
    unfold chi; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, Finset.mem_symmDiff, sgn_mul_self]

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

private lemma avg_xr {n : ℕ} (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (xr x z)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (xr_invol z).toPerm g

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

private lemma di_sq_eq_fl {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    di g i x ^ 2 = ((g x - g (fl x i)) / 2) ^ 2 := by
  unfold di fl
  cases hxi : x i
  · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [hf]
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

private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  symm
  calc ∑ S : Finset (Fin n), fh g S * chi S x
      = (2 : ℝ)⁻¹ ^ n * ∑ S : Finset (Fin n), ∑ y, g y * (chi S y * chi S x) := by
        simp only [fh, avg]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_assoc, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = (2 : ℝ)⁻¹ ^ n * ∑ y, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (2 : ℝ)⁻¹ ^ n * (g x * (2 : ℝ) ^ n) := by
        congr 1; simp_rw [sum_fset_chi]; simp
    _ = g x := by rw [inv_pow]; field_simp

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
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hw1, one_mul] at hsum
    change (∑ i, w i * Real.negMulLog (u i)) + M * Real.log M ≤ M - M at hsum
    unfold Real.negMulLog at hsum ⊢; linarith

/-! ### Part 1: R29 Thm 1 — Exact Slope-`1` & `k`-Fold Sumset Entropy Floor -/

private lemma cond_ent_subadd {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (φ : α → β) (μ : (Fin n → α) → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) :
    let ν (y : Fin n → β) := ∑ x : Fin n → α, if (fun i => φ (x i)) = y then μ x else 0
    let μi (i : Fin n) (a : α) := ∑ x : Fin n → α, if x i = a then μ x else 0
    let νi (i : Fin n) (b : β) := ∑ a : α, if φ a = b then μi i a else 0
    (∑ x, Real.negMulLog (μ x)) - (∑ y, Real.negMulLog (ν y)) ≤
      ∑ i : Fin n, ((∑ a, Real.negMulLog (μi i a)) - (∑ b, Real.negMulLog (νi i b))) := by
  intro ν μi νi
  have hμi_nn : ∀ i a, 0 ≤ μi i a := fun i a =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ0 x; exact le_rfl]
  have hνi_nn : ∀ i b, 0 ≤ νi i b := fun i b =>
    Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hμi_nn i a; exact le_rfl]
  have hν_nn : ∀ y, 0 ≤ ν y := fun y =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ0 x; exact le_rfl]
  have hν_sum : ∑ y, ν y = 1 := by
    simp only [ν]; rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n → α, (∑ y : Fin n → β, if (fun i => φ (x i)) = y then μ x else 0) = μ x :=
      fun x => by simp
    simp_rw [hinner]; exact hμ1
  have hνi_eq : ∀ i b, νi i b = ∑ x : Fin n → α, if φ (x i) = b then μ x else 0 := fun i b => by
    simp only [νi, μi]
    have hrew : ∀ a : α, (if φ a = b then ∑ x : Fin n → α, if x i = a then μ x else 0 else 0) =
        ∑ x : Fin n → α, if φ a = b ∧ x i = a then μ x else 0 := fun a => by
      by_cases h : φ a = b <;> simp [h]
    simp_rw [hrew]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : φ (x i) = b
    · rw [if_pos h]
      rw [Finset.sum_eq_single (x i)]
      · simp [h]
      · intro a _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg h]; refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : x i = a
      · subst ha; simp [h]
      · simp [ha]
  let q : (Fin n → α) → ℝ := fun x => ν (fun i => φ (x i)) * ∏ i : Fin n, (μi i (x i) / νi i (φ (x i)))
  have hq_nn : ∀ x, 0 ≤ q x := fun x =>
    mul_nonneg (hν_nn _) (Finset.prod_nonneg fun i _ => div_nonneg (hμi_nn i _) (hνi_nn i _))
  have hq_sum : ∑ x, q x = 1 := by
    have hgrp : ∑ x : Fin n → α, q x = ∑ y : Fin n → β, ∑ x : Fin n → α,
        if (fun i => φ (x i)) = y then q x else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by simp
    rw [hgrp, ← hν_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy0 : ν y = 0
    · rw [hy0]; refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hxy
      · simp [q, hxy, hy0]
      · rfl
    · have hypos : 0 < ν y := lt_of_le_of_ne (hν_nn y) (Ne.symm hy0)
      have hνi_pos : ∀ i, 0 < νi i (y i) := fun i => by
        rw [hνi_eq i (y i)]
        have hle : ν y ≤ ∑ x : Fin n → α, if φ (x i) = y i then μ x else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (congrFun h1 i)).elim
          · exact hμ0 x
          · exact le_rfl
        linarith
      have hrew : ∀ x : Fin n → α, (if (fun i => φ (x i)) = y then q x else 0) =
          ν y * ∏ i : Fin n, (if φ (x i) = y i then μi i (x i) / νi i (y i) else 0) := fun x => by
        by_cases hxy : (fun i => φ (x i)) = y
        · rw [if_pos hxy]; dsimp [q]; rw [hxy]; congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [if_pos (congrFun hxy i), congrFun hxy i]
        · rw [if_neg hxy]
          have hex : ∃ i, φ (x i) ≠ y i := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          obtain ⟨i, hi⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun i a => if φ a = y i then μi i a / νi i (y i) else 0)]
      have hprod1 : ∏ i : Fin n, ∑ a : α, (if φ a = y i then μi i a / νi i (y i) else 0) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        have hs : ∑ a : α, (if φ a = y i then μi i a / νi i (y i) else 0) =
            (∑ a : α, if φ a = y i then μi i a else 0) / νi i (y i) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [hs]; exact div_self (hνi_pos i).ne'
      rw [hprod1, mul_one]
  -- Pointwise Gibbs inequality
  have hpt : ∀ x : Fin n → α,
      Real.negMulLog (μ x) + μ x * Real.log (ν (fun i => φ (x i))) -
        ∑ i : Fin n, (-(μ x * Real.log (μi i (x i))) + μ x * Real.log (νi i (φ (x i)))) ≤
      q x - μ x := by
    intro x
    rcases (hμ0 x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; exact hq_nn x
    · have hνpos : 0 < ν (fun i => φ (x i)) := by
        have hle : μ x ≤ ν (fun i => φ (x i)) := by
          have := Finset.single_le_sum (f := fun x' => if (fun i => φ (x' i)) = (fun i => φ (x i)) then μ x' else 0)
            (fun x' _ => by split_ifs <;> [exact hμ0 x'; exact le_rfl]) (Finset.mem_univ x)
          simpa using this
        linarith
      have hμipos : ∀ i, 0 < μi i (x i) := fun i => by
        have hle : μ x ≤ μi i (x i) := by
          have := Finset.single_le_sum (f := fun x' => if x' i = x i then μ x' else 0)
            (fun x' _ => by split_ifs <;> [exact hμ0 x'; exact le_rfl]) (Finset.mem_univ x)
          simpa using this
        linarith
      have hνipos : ∀ i, 0 < νi i (φ (x i)) := fun i => by
        have hle : μi i (x i) ≤ νi i (φ (x i)) := by
          have := Finset.single_le_sum (f := fun a => if φ a = φ (x i) then μi i a else 0)
            (fun a _ => by split_ifs <;> [exact hμi_nn i a; exact le_rfl]) (Finset.mem_univ (x i))
          simpa using this
        linarith [hμipos i]
      have hqpos : 0 < q x := mul_pos hνpos (Finset.prod_pos fun i _ => div_pos (hμipos i) (hνipos i))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlog_eq : Real.log (q x / μ x) = Real.log (ν (fun i => φ (x i))) - Real.log (μ x) +
          ∑ i : Fin n, (Real.log (μi i (x i)) - Real.log (νi i (φ (x i)))) := by
        rw [Real.log_div hqpos.ne' hpos.ne', Real.log_mul hνpos.ne'
          (Finset.prod_pos fun i _ => div_pos (hμipos i) (hνipos i)).ne',
          Real.log_prod (fun i _ => (div_pos (hμipos i) (hνipos i)).ne')]
        have hdiv : ∀ i, Real.log (μi i (x i) / νi i (φ (x i))) =
            Real.log (μi i (x i)) - Real.log (νi i (φ (x i))) := fun i =>
          Real.log_div (hμipos i).ne' (hνipos i).ne'
        simp_rw [hdiv]; ring
      rw [hlog_eq] at hmul
      have hrhs : μ x * (q x / μ x - 1) = q x - μ x := by field_simp [hpos.ne']
      have hsum_eq : μ x * ∑ i : Fin n, (Real.log (μi i (x i)) - Real.log (νi i (φ (x i)))) =
          -(∑ i : Fin n, (-(μ x * Real.log (μi i (x i))) + μ x * Real.log (νi i (φ (x i))))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      unfold Real.negMulLog; linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, hμ1, sub_self] at hsum
  have hν_ent : ∑ x : Fin n → α, μ x * Real.log (ν (fun i => φ (x i))) =
      -(∑ y : Fin n → β, Real.negMulLog (ν y)) := by
    have h1 : ∑ y : Fin n → β, Real.negMulLog (ν y) =
        ∑ y : Fin n → β, -(∑ x : Fin n → α, if (fun i => φ (x i)) = y then μ x * Real.log (ν y) else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold Real.negMulLog; rw [neg_mul]; congr 1
      conv_lhs => dsimp only [ν]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [h1, Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by simp
  have hmarg_ent : ∑ x : Fin n → α, ∑ i : Fin n,
        (-(μ x * Real.log (μi i (x i))) + μ x * Real.log (νi i (φ (x i)))) =
      ∑ i : Fin n, ((∑ a : α, Real.negMulLog (μi i a)) - ∑ b : β, Real.negMulLog (νi i b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib]
    have hA : ∑ x : Fin n → α, -(μ x * Real.log (μi i (x i))) = ∑ a : α, Real.negMulLog (μi i a) := by
      have h1 : ∑ a : α, Real.negMulLog (μi i a) =
          ∑ a : α, ∑ x : Fin n → α, if x i = a then -(μ x * Real.log (μi i a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold Real.negMulLog; rw [neg_mul]
        conv_lhs => dsimp only [μi]
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by simp
    have hB : ∑ x : Fin n → α, μ x * Real.log (νi i (φ (x i))) =
        -(∑ b : β, Real.negMulLog (νi i b)) := by
      have h1 : ∑ b : β, Real.negMulLog (νi i b) =
          ∑ b : β, -(∑ x : Fin n → α, if φ (x i) = b then μ x * Real.log (νi i b) else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hl := hνi_eq i b
        unfold Real.negMulLog; rw [neg_mul]; congr 1
        rw [hl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [h1, Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by simp
    rw [hA, hB]; ring
  rw [hν_ent, hmarg_ent] at hsum; linarith

private def xorFin : ∀ {k : ℕ}, (Fin k → Bool) → Bool
  | 0, _ => false
  | _ + 1, v => xor (v 0) (xorFin (fun r => v r.succ))

private lemma ent_prod_fin {α : Type*} [Fintype α] (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) : ∀ k : ℕ,
    ∑ v : Fin k → α, Real.negMulLog (∏ r : Fin k, p (v r)) =
      (k : ℝ) * ∑ a : α, Real.negMulLog (p a) := by
  intro k; induction k with
  | zero =>
    have hfun : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim v Fin.elim0
    rw [hfun]; simp
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => α)), Fintype.sum_prod_type]
    have hpt : ∀ (a : α) (v : Fin k → α),
        Real.negMulLog (∏ r : Fin (k + 1), p ((Fin.consEquiv (fun _ => α) (a, v)) r)) =
        Real.negMulLog (p a) * (∏ r : Fin k, p (v r)) +
        p a * Real.negMulLog (∏ r : Fin k, p (v r)) := by
      intro a v
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rcases (hp0 a).eq_or_lt with ha0 | hapos
      · rw [← ha0]; simp
      · have hvnn : 0 ≤ ∏ r : Fin k, p (v r) := Finset.prod_nonneg fun r _ => hp0 (v r)
        rcases hvnn.eq_or_lt with hv0 | hvpos
        · rw [← hv0]; simp
        · unfold Real.negMulLog; rw [Real.log_mul hapos.ne' hvpos.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    have hprod1 : ∑ v : Fin k → α, ∏ r : Fin k, p (v r) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) a => p a)]; simp [hp1]
    rw [hprod1, hp1, one_mul, mul_one]; push_cast; ring

private lemma bern_xor_prob (q : ℝ) : ∀ k : ℕ,
    ∑ v : Fin k → Bool,
      (if xorFin v then ∏ r : Fin k, (if v r then q else 1 - q) else 0) =
      (1 - (1 - 2 * q) ^ k) / 2 := by
  intro k; induction k with
  | zero =>
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim v Fin.elim0
    rw [hfun]; simp [xorFin]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hsum1 : ∑ v : Fin k → Bool, ∏ r : Fin k, (if v r = true then q else 1 - q) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = true then q else 1 - q)]
      refine Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp
    have hF : ∑ v : Fin k → Bool,
        (if xorFin v = false then ∏ r : Fin k, (if v r then q else 1 - q) else 0) =
        1 - (1 - (1 - 2 * q) ^ k) / 2 := by
      have hsplit : ∑ v : Fin k → Bool,
          ((if xorFin v then ∏ r : Fin k, (if v r then q else 1 - q) else 0) +
           (if xorFin v = false then ∏ r : Fin k, (if v r then q else 1 - q) else 0)) =
          ∑ v : Fin k → Bool, ∏ r : Fin k, (if v r then q else 1 - q) :=
        Finset.sum_congr rfl fun v _ => by cases xorFin v <;> simp
      rw [Finset.sum_add_distrib, ih, hsum1] at hsplit; linarith
    have htrue : ∑ v : Fin k → Bool,
        (if xorFin (Fin.consEquiv (fun _ => Bool) (true, v)) then
          ∏ r : Fin (k + 1), (if (Fin.consEquiv (fun _ => Bool) (true, v)) r then q else 1 - q)
        else 0) = q * (1 - (1 - (1 - 2 * q) ^ k) / 2) := by
      rw [← hF, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, xorFin, Fin.cons_zero, Fin.cons_succ,
        Fin.prod_univ_succ, Bool.true_xor, ite_true]
      cases xorFin v <;> simp
    have hfalse : ∑ v : Fin k → Bool,
        (if xorFin (Fin.consEquiv (fun _ => Bool) (false, v)) then
          ∏ r : Fin (k + 1), (if (Fin.consEquiv (fun _ => Bool) (false, v)) r then q else 1 - q)
        else 0) = (1 - q) * ((1 - (1 - 2 * q) ^ k) / 2) := by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, xorFin, Fin.cons_zero, Fin.cons_succ,
        Fin.prod_univ_succ, Bool.false_xor, Bool.false_eq_true, ite_false]
      cases xorFin v <;> simp
    rw [htrue, hfalse, pow_succ]; ring

private lemma phi2_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * h2 q - h2 (2 * q * (1 - q)) ≤ 2 * q := by
  rcases hq0.eq_or_lt with rfl | hqpos
  · simp [h2]
  · rcases hq1.eq_or_lt with rfl | hqlt1
    · simp [h2]
    · have h1mq : 0 < 1 - q := by linarith
      set a := q ^ 2; set b := (1 - q) ^ 2
      have ha : 0 < a := sq_pos_of_pos hqpos
      have hb : 0 < b := sq_pos_of_pos h1mq
      have hab : a + b = 1 - 2 * q * (1 - q) := by dsimp [a, b]; ring
      have hab_pos : 0 < a + b := by positivity
      have hab_le1 : a + b ≤ 1 := by rw [hab]; nlinarith
      have hdecomp : 2 * h2 q - h2 (2 * q * (1 - q)) =
          2 * q * (1 - q) * Real.log 2 + a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) := by
        unfold h2 Real.negMulLog
        rw [← hab, Real.log_mul (by positivity) h1mq.ne', Real.log_mul (by norm_num) hqpos.ne',
          Real.log_div hab_pos.ne' ha.ne', Real.log_div hab_pos.ne' hb.ne']
        have hla : Real.log a = 2 * Real.log q := by dsimp [a]; rw [Real.log_pow]; push_cast; ring
        have hlb : Real.log b = 2 * Real.log (1 - q) := by dsimp [b]; rw [Real.log_pow]; push_cast; ring
        rw [hla, hlb]; dsimp [a, b]; ring
      have hb_le : b * Real.log ((a + b) / b) ≤ a := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hab_pos hb)
        have hmul := mul_le_mul_of_nonneg_left hlog hb.le
        have hr : b * ((a + b) / b - 1) = a := by field_simp [hb.ne']; ring
        linarith
      have ha_le : a * Real.log ((a + b) / a) ≤ -2 * q ^ 2 * Real.log q := by
        have hle : (a + b) / a ≤ 1 / a := div_le_div_of_nonneg_right hab_le1 ha.le
        have hlog : Real.log ((a + b) / a) ≤ Real.log (1 / a) :=
          Real.log_le_log (div_pos hab_pos ha) hle
        have hmul := mul_le_mul_of_nonneg_left hlog ha.le
        have hrew : a * Real.log (1 / a) = -2 * q ^ 2 * Real.log q := by
          dsimp [a]; rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
        linarith
      have hexp_half : Real.exp (-(1 / 2 : ℝ)) < 607 / 1000 := by
        have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have hgt : (1000 / 607 : ℝ) < Real.exp (1 / 2 : ℝ) := by
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          nlinarith
        rw [Real.exp_neg]
        calc (Real.exp (1 / 2 : ℝ))⁻¹ < (1000 / 607 : ℝ)⁻¹ :=
              inv_strictAnti₀ (by norm_num) hgt
          _ = 607 / 1000 := by norm_num
      have hlog_step : 2 * (1 - q) * Real.log 2 + q - 2 * q * Real.log q ≤
          2 * Real.log 2 + Real.exp (-(1 / 2 : ℝ)) := by
        have hcpos : 0 < 1 / (2 * Real.exp (1 / 2 : ℝ) * q) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hcpos
        have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * q)
        rw [one_div, Real.log_inv, Real.log_mul (by positivity) hqpos.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hmul
        have hrhs : 2 * q * ((2 * Real.exp (1 / 2 : ℝ) * q)⁻¹ - 1) =
            Real.exp (-(1 / 2 : ℝ)) - 2 * q := by
          rw [Real.exp_neg]; field_simp [hqpos.ne', (Real.exp_pos _).ne']
        linarith
      have hconst : 2 * Real.log 2 + Real.exp (-(1 / 2 : ℝ)) ≤ 2 := by
        linarith [Real.log_two_lt_d9, hexp_half]
      have hq_mul : q * (2 * (1 - q) * Real.log 2 + q - 2 * q * Real.log q) ≤ q * 2 :=
        mul_le_mul_of_nonneg_left (le_trans hlog_step hconst) hqpos.le
      have halg : 2 * q * (1 - q) * Real.log 2 + a + (-2 * q ^ 2 * Real.log q) =
          q * (2 * (1 - q) * Real.log 2 + q - 2 * q * Real.log q) := by dsimp [a]; ring
      linarith

private theorem thm1_sumset_floor (n : ℕ) (p : (Fin n → Bool) → ℝ)
    (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) :
    let xr' (x z : Fin n → Bool) i := xor (x i) (z i)
    let q i := ∑ w, if w i then p w else 0
    let cv (k : ℕ) : (Fin n → Bool) → ℝ :=
      Nat.rec (fun u => if ∀ i, !u i then 1 else 0) (fun _ a u => ∑ w, p w * a (xr' w u)) k
    (∀ k : ℕ, (k : ℝ) * (∑ w, Real.negMulLog (p w)) - (∑ w, Real.negMulLog (cv k w)) ≤
      ∑ i, ((k : ℝ) * h2 (q i) - h2 ((1 - (1 - 2 * q i) ^ k) / 2))) ∧
    (∑ w, Real.negMulLog (p w)) ≤
      (∑ w, Real.negMulLog (cv 2 w)) - (∑ w, Real.negMulLog (p w)) + 2 * ∑ i, q i := by
  intro xr' q cv
  have hmain : ∀ k : ℕ, (k : ℝ) * (∑ w, Real.negMulLog (p w)) - (∑ w, Real.negMulLog (cv k w)) ≤
      ∑ i, ((k : ℝ) * h2 (q i) - h2 ((1 - (1 - 2 * q i) ^ k) / 2)) := by
    intro k
    let μ : (Fin n → Fin k → Bool) → ℝ := fun x => ∏ r : Fin k, p (fun i => x i r)
    have hμ0 : ∀ x, 0 ≤ μ x := fun x => Finset.prod_nonneg fun r _ => hp0 _
    let eFlip : (Fin n → Fin k → Bool) ≃ (Fin k → Fin n → Bool) := Equiv.piComm (fun _ _ => Bool)
    have hμ1 : ∑ x : Fin n → Fin k → Bool, μ x = 1 := by
      have h1 : ∑ x : Fin n → Fin k → Bool, μ x =
          ∑ w : Fin k → Fin n → Bool, ∏ r : Fin k, p (w r) := by
        rw [← Equiv.sum_comp eFlip.symm]; rfl
      rw [h1, ← Fintype.prod_sum (fun (_ : Fin k) w => p w)]; simp [hp1]
    have hsub := cond_ent_subadd (xorFin (k := k)) μ hμ0 hμ1
    have hHμ : ∑ x : Fin n → Fin k → Bool, Real.negMulLog (μ x) =
        (k : ℝ) * ∑ w : Fin n → Bool, Real.negMulLog (p w) := by
      have h1 : ∑ x : Fin n → Fin k → Bool, Real.negMulLog (μ x) =
          ∑ w : Fin k → Fin n → Bool, Real.negMulLog (∏ r : Fin k, p (w r)) := by
        rw [← Equiv.sum_comp eFlip.symm]; rfl
      rw [h1]; exact ent_prod_fin p hp0 hp1 k
    -- Identify pushforward ν with cv k
    have hν_eq : ∀ m : ℕ, ∀ u : Fin n → Bool,
        (∑ x : Fin n → Fin m → Bool,
          if (fun i => xorFin (x i)) = u then ∏ r : Fin m, p (fun i => x i r) else 0) = cv m u := by
      intro m; induction m with
      | zero =>
        intro u
        have hfun : (Finset.univ : Finset (Fin n → Fin 0 → Bool)) = {fun _ => Fin.elim0} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext i r; exact r.elim0
        rw [hfun]; simp only [Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, xorFin]
        change (if (fun _ : Fin n => false) = u then (1 : ℝ) else 0) =
          if ∀ i : Fin n, (!u i) = true then 1 else 0
        have hiff : ((fun _ : Fin n => false) = u) ↔ (∀ i : Fin n, (!u i) = true) := by
          constructor
          · intro h i; rw [← h]; rfl
          · intro h; ext i; specialize h i; cases hui : u i <;> simp_all
        by_cases h : ∀ i : Fin n, (!u i) = true
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      | succ m ihm =>
        intro u
        let e1 : ((Fin n → Bool) × (Fin n → Fin m → Bool)) ≃ (Fin n → Fin (m + 1) → Bool) :=
          { toFun := fun ⟨w, x⟩ i => Fin.cons (w i) (x i)
            invFun := fun y => (fun i => y i 0, fun i r => y i r.succ)
            left_inv := fun ⟨w, x⟩ => by ext i <;> simp
            right_inv := fun y => by ext i r; refine Fin.cases ?_ ?_ r <;> simp }
        rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
        have hpt_e : ∀ (w : Fin n → Bool) (x : Fin n → Fin m → Bool),
            (if (fun i => xorFin (e1 (w, x) i)) = u then ∏ r : Fin (m + 1), p (fun i => e1 (w, x) i r) else 0) =
            if (fun i => xor (w i) (xorFin (x i))) = u then p w * ∏ r : Fin m, p (fun i => x i r) else 0 := by
          intro w x; simp only [e1, Equiv.coe_fn_mk, xorFin, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
        simp_rw [hpt_e]
        change ∑ w : Fin n → Bool, ∑ x : Fin n → Fin m → Bool,
            (if (fun i => xor (w i) (xorFin (x i))) = u then
              p w * ∏ r : Fin m, p (fun i => x i r) else 0) =
          ∑ w : Fin n → Bool, p w * cv m (xr' w u)
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← ihm (xr' w u), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : ((fun i => xor (w i) (xorFin (x i))) = u) ↔ ((fun i => xorFin (x i)) = xr' w u) := by
          constructor <;> intro h <;> ext i
          · have hi := congrFun h i; dsimp [xr']; rw [← hi]; cases w i <;> cases xorFin (x i) <;> rfl
          · have hi := congrFun h i; dsimp [xr'] at hi; rw [hi]; cases w i <;> cases u i <;> rfl
        by_cases hx : (fun i => xorFin (x i)) = xr' w u
        · rw [if_pos (hiff.mpr hx), if_pos hx]
        · rw [if_neg (fun h' => hx (hiff.mp h')), if_neg hx, mul_zero]
    -- Identify coordinate marginals μi and νi
    have hμi_eq : ∀ (i : Fin n) (v : Fin k → Bool),
        (∑ x : Fin n → Fin k → Bool, if x i = v then μ x else 0) =
        ∏ r : Fin k, (if v r then q i else 1 - q i) := by
      intro i v
      have h1 : (∑ x : Fin n → Fin k → Bool, if x i = v then μ x else 0) =
          ∑ w : Fin k → Fin n → Bool, if (fun r => w r i) = v then ∏ r : Fin k, p (w r) else 0 := by
        rw [← Equiv.sum_comp eFlip.symm]; rfl
      rw [h1]
      have h2 : ∀ w : Fin k → Fin n → Bool,
          (if (fun r => w r i) = v then ∏ r : Fin k, p (w r) else 0) =
          ∏ r : Fin k, (if w r i = v r then p (w r) else 0) := fun w => by
        by_cases hw : (fun r => w r i) = v
        · rw [if_pos hw]; exact Finset.prod_congr rfl fun r _ => by rw [if_pos (congrFun hw r)]
        · rw [if_neg hw]
          have hex : ∃ r, w r i ≠ v r := by by_contra hall; push Not at hall; exact hw (funext hall)
          obtain ⟨r, hr⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)).symm
      simp_rw [h2]
      rw [← Fintype.prod_sum (fun r (w : Fin n → Bool) => if w i = v r then p w else 0)]
      refine Finset.prod_congr rfl fun r _ => ?_
      cases hvr : v r
      · simp only [Bool.false_eq_true, ite_false]
        have hsplit : (∑ w : Fin n → Bool, if w i = true then p w else 0) +
            (∑ w : Fin n → Bool, if w i = false then p w else 0) = ∑ w : Fin n → Bool, p w := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by cases w i <;> simp
        dsimp [q]; linarith
      · simp [q]
    have hHμi : ∀ i : Fin n,
        ∑ v : Fin k → Bool, Real.negMulLog (∑ x : Fin n → Fin k → Bool, if x i = v then μ x else 0) =
        (k : ℝ) * h2 (q i) := by
      intro i; simp_rw [hμi_eq i]
      have hqi0 : 0 ≤ q i := Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hp0 w; exact le_rfl]
      have hqi1 : q i ≤ 1 := by
        rw [← hp1]; exact Finset.sum_le_sum fun w _ => by split_ifs <;> [exact le_rfl; exact hp0 w]
      have hb0 : ∀ b : Bool, 0 ≤ (if b = true then q i else 1 - q i) := fun b => by
        cases b <;> simp <;> linarith
      have hb1 : ∑ b : Bool, (if b = true then q i else 1 - q i) = 1 := by rw [Fintype.sum_bool]; simp
      rw [ent_prod_fin (fun b : Bool => if b = true then q i else 1 - q i) hb0 hb1 k, Fintype.sum_bool]
      simp [h2]
    have hHνi : ∀ i : Fin n,
        ∑ b : Bool, Real.negMulLog (∑ v : Fin k → Bool,
          if xorFin v = b then (∑ x : Fin n → Fin k → Bool, if x i = v then μ x else 0) else 0) =
        h2 ((1 - (1 - 2 * q i) ^ k) / 2) := by
      intro i; simp_rw [hμi_eq i]; rw [Fintype.sum_bool]
      have ht : ∑ v : Fin k → Bool,
          (if xorFin v = true then ∏ r : Fin k, (if v r then q i else 1 - q i) else 0) =
          (1 - (1 - 2 * q i) ^ k) / 2 := by simpa using bern_xor_prob (q i) k
      have htot : ∑ v : Fin k → Bool, ∏ r : Fin k, (if v r = true then q i else 1 - q i) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = true then q i else 1 - q i)]
        refine Finset.prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp
      have hf : ∑ v : Fin k → Bool,
          (if xorFin v = false then ∏ r : Fin k, (if v r then q i else 1 - q i) else 0) =
          1 - (1 - (1 - 2 * q i) ^ k) / 2 := by
        have hsp : (∑ v : Fin k → Bool,
              if xorFin v = true then ∏ r : Fin k, (if v r then q i else 1 - q i) else 0) +
            (∑ v : Fin k → Bool,
              if xorFin v = false then ∏ r : Fin k, (if v r then q i else 1 - q i) else 0) =
            ∑ v : Fin k → Bool, ∏ r : Fin k, (if v r then q i else 1 - q i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by cases xorFin v <;> simp
        linarith
      rw [ht, hf]; rfl
    have hν_ent_eq : ∑ y : Fin n → Bool, Real.negMulLog
        (∑ x : Fin n → Fin k → Bool, if (fun i => xorFin (x i)) = y then μ x else 0) =
        ∑ y : Fin n → Bool, Real.negMulLog (cv k y) :=
      Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog (hν_eq k y)
    dsimp only at hsub
    rw [hHμ, hν_ent_eq] at hsub
    simp_rw [hHμi, hHνi] at hsub
    exact hsub
  refine ⟨hmain, ?_⟩
  have h2_bound := hmain 2
  have hsum_le : ∑ i : Fin n, (((2 : ℕ) : ℝ) * h2 (q i) - h2 ((1 - (1 - 2 * q i) ^ 2) / 2)) ≤
      2 * ∑ i : Fin n, q i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hqi0 : 0 ≤ q i := Finset.sum_nonneg fun w _ => by split_ifs <;> [exact hp0 w; exact le_rfl]
    have hqi1 : q i ≤ 1 := by
      rw [← hp1]; exact Finset.sum_le_sum fun w _ => by split_ifs <;> [exact le_rfl; exact hp0 w]
    have halg : (1 - (1 - 2 * q i) ^ 2) / 2 = 2 * q i * (1 - q i) := by ring
    push_cast; rw [halg]; exact phi2_le_two_mul hqi0 hqi1
  push_cast at h2_bound; linarith

/-! ### Part 2: R28 Thm 1 — Exact Two-Function `MDE` Block-Peeling Sandwich -/

private lemma fh_mul_shift {n : ℕ} (g₁ g₂ : (Fin n → Bool) → ℝ) (z : Fin n → Bool)
    (U : Finset (Fin n)) :
    fh (fun x => g₁ x * g₂ (xr x z)) U =
      ∑ T : Finset (Fin n), (fh g₁ (symmDiff T U) * fh g₂ T) * chi T z := by
  have hexp : ∀ x : Fin n → Bool, g₁ x * g₂ (xr x z) * chi U x =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (fh g₁ S * fh g₂ T * chi T z) * chi (symmDiff (symmDiff S T) U) x := by
    intro x
    conv_lhs => rw [fourier_inversion g₁ x, fourier_inversion g₂ (xr x z)]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hc1 := chi_mul_chi S T x
    have hc2 := chi_mul_chi (symmDiff S T) U x
    rw [chi_xr T x z, ← hc2, ← hc1]; ring
  unfold fh; rw [congrArg avg (funext hexp), avg_sum]
  have hinner : ∀ S : Finset (Fin n),
      avg (fun x => ∑ T : Finset (Fin n),
        (fh g₁ S * fh g₂ T * chi T z) * chi (symmDiff (symmDiff S T) U) x) =
      ∑ T : Finset (Fin n), (fh g₁ S * fh g₂ T * chi T z) *
        (if symmDiff (symmDiff S T) U = ∅ then 1 else 0) := fun S => by
    rw [avg_sum]; refine Finset.sum_congr rfl fun T _ => ?_
    rw [avg_const_mul, avg_chi]
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hiff : ∀ S : Finset (Fin n), symmDiff (symmDiff S T) U = ∅ ↔ S = symmDiff T U := fun S => by
    constructor
    · intro h
      have h1 : symmDiff S T = U := symmDiff_eq_bot.mp h
      calc S = symmDiff (symmDiff S T) T := by rw [symmDiff_symmDiff_cancel_right]
        _ = symmDiff U T := by rw [h1]
        _ = symmDiff T U := symmDiff_comm U T
    · intro h; subst h
      rw [symmDiff_comm T U, symmDiff_symmDiff_cancel_right, symmDiff_self]; rfl
  rw [Finset.sum_eq_single (symmDiff T U)]
  · rw [if_pos ((hiff _).mpr rfl), mul_one]; rfl
  · intro S _ hne; rw [if_neg (fun h => hne ((hiff S).mp h)), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma fh_of_lin_comb {n : ℕ} (c : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fh (fun z => ∑ S : Finset (Fin n), c S * chi S z) T = c T := by
  unfold fh
  have h1 : (fun z => (∑ S : Finset (Fin n), c S * chi S z) * chi T z) =
      fun z => ∑ S : Finset (Fin n), c S * chi (symmDiff S T) z := funext fun z => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by rw [mul_assoc, chi_mul_chi]
  rw [h1, avg_sum]
  have h2 : ∀ S : Finset (Fin n), avg (fun z => c S * chi (symmDiff S T) z) =
      if S = T then c S else 0 := fun S => by
    rw [avg_const_mul, avg_chi]
    by_cases h : S = T
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (symmDiff_eq_bot.mp (by rwa [Finset.bot_eq_empty]))), mul_zero]
  simp_rw [h2]; simp

private theorem thm2_mde_peeling (n : ℕ) (g₁ g₂ : (Fin n → Bool) → ℝ)
    (hg₁ : avg (g₁ ^ 2) = 1) (hg₂ : avg (g₂ ^ 2) = 1) :
    let I (g : (Fin n → Bool) → ℝ) := ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2
    let d := (∑ U : Finset (Fin n),
        Real.negMulLog (∑ S : Finset (Fin n), fh g₁ S ^ 2 * fh g₂ (symmDiff S U) ^ 2)) -
      avg (fun z => ∑ U : Finset (Fin n),
        Real.negMulLog (fh (g₁ * fun x => g₂ (xr x z)) U ^ 2))
    0 ≤ d ∧ d ≤ 2 * min (I g₁) (I g₂) := by
  intro I d
  let F : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U z => fh (g₁ * fun x => g₂ (xr x z)) U
  let G : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U z => chi U z * F U z
  have hF_fh : ∀ U T : Finset (Fin n), fh (F U) T = fh g₁ (symmDiff T U) * fh g₂ T := by
    intro U T
    have hF_eq : F U = fun z => ∑ S : Finset (Fin n), (fh g₁ (symmDiff S U) * fh g₂ S) * chi S z :=
      funext fun z => fh_mul_shift g₁ g₂ z U
    rw [hF_eq]; exact fh_of_lin_comb _ T
  have hG_fh : ∀ U S : Finset (Fin n), fh (G U) S = fh g₁ S * fh g₂ (symmDiff S U) := by
    intro U S
    have hG_eq : G U = fun z => ∑ T : Finset (Fin n), (fh g₁ T * fh g₂ (symmDiff T U)) * chi T z := by
      ext z
      change chi U z * fh (fun x => g₁ x * g₂ (xr x z)) U = _
      rw [fh_mul_shift g₁ g₂ z U, Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => symmDiff T U) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T₁ _ T₂ _ h
        calc T₁ = symmDiff (symmDiff T₁ U) U := by rw [symmDiff_symmDiff_cancel_right]
          _ = symmDiff (symmDiff T₂ U) U := by rw [h]
          _ = T₂ := by rw [symmDiff_symmDiff_cancel_right]
      · intro T _; exact ⟨symmDiff T U, Finset.mem_univ _, symmDiff_symmDiff_cancel_right U T⟩
      · intro T _
        rw [symmDiff_symmDiff_cancel_right U T, ← chi_mul_chi T U z]; ring
    rw [hG_eq]; exact fh_of_lin_comb _ S
  have hG_sq : ∀ U z, G U z ^ 2 = F U z ^ 2 := fun U z => by
    dsimp [G]; rw [mul_pow, chi_sq U z, one_mul]
  have havg_F : ∀ U : Finset (Fin n),
      avg (fun z => F U z ^ 2) = ∑ S : Finset (Fin n), fh g₁ S ^ 2 * fh g₂ (symmDiff S U) ^ 2 := by
    intro U
    have h1 : avg (fun z => F U z ^ 2) = avg (fun z => G U z ^ 2) :=
      congrArg avg (funext fun z => (hG_sq U z).symm)
    rw [h1, ← parseval (G U)]
    exact Finset.sum_congr rfl fun S _ => by rw [hG_fh U S, mul_pow]
  have hd_eq : d = ∑ U : Finset (Fin n),
      (Real.negMulLog (avg (fun z => F U z ^ 2)) - avg (fun z => Real.negMulLog (F U z ^ 2))) := by
    dsimp [d]; rw [avg_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun U _ => by rw [havg_F U]
  have hp1 : ∑ S : Finset (Fin n), fh g₁ S ^ 2 = 1 := by rw [parseval g₁]; exact hg₁
  have hp2 : ∑ S : Finset (Fin n), fh g₂ S ^ 2 = 1 := by rw [parseval g₂]; exact hg₂
  constructor
  · rw [hd_eq]; refine Finset.sum_nonneg fun U _ => ?_
    have hj := jensen_negMulLog (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) (fun z => F U z ^ 2)
      (fun _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin, inv_pow])
      (fun z => sq_nonneg _)
    simp only [← Finset.mul_sum] at hj; unfold avg; linarith
  · rw [hd_eq, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), le_min_iff]; constructor
    · have hU : ∀ U : Finset (Fin n),
          Real.negMulLog (avg (fun z => F U z ^ 2)) - avg (fun z => Real.negMulLog (F U z ^ 2)) ≤
            2 * dirE (G U) := fun U => by
        have hlsi := gross_lsi_negMulLog n (G U)
        simp_rw [hG_sq U] at hlsi; linarith
      calc ∑ U : Finset (Fin n),
            (Real.negMulLog (avg (fun z => F U z ^ 2)) - avg (fun z => Real.negMulLog (F U z ^ 2)))
          ≤ ∑ U : Finset (Fin n), 2 * dirE (G U) := Finset.sum_le_sum fun U _ => hU U
        _ = 2 * ∑ U : Finset (Fin n), ∑ S : Finset (Fin n),
              (S.card : ℝ) * (fh g₁ S ^ 2 * fh g₂ (symmDiff S U) ^ 2) := by
            rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun U _ => ?_
            rw [dirE_eq_sum_card (G U)]
            exact Finset.sum_congr rfl fun S _ => by rw [hG_fh U S, mul_pow]
        _ = 2 * ∑ S : Finset (Fin n), ((S.card : ℝ) * fh g₁ S ^ 2) *
              ∑ U : Finset (Fin n), fh g₂ (symmDiff S U) ^ 2 := by
            congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => by ring
        _ = 2 * I g₁ := by
            congr 1; dsimp [I]; refine Finset.sum_congr rfl fun S _ => ?_
            have hbij : ∑ U : Finset (Fin n), fh g₂ (symmDiff S U) ^ 2 =
                ∑ T : Finset (Fin n), fh g₂ T ^ 2 := by
              refine Finset.sum_bij (fun U _ => symmDiff S U) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro U₁ _ U₂ _ h
                calc U₁ = symmDiff S (symmDiff S U₁) := by rw [symmDiff_symmDiff_cancel_left]
                  _ = symmDiff S (symmDiff S U₂) := by rw [h]
                  _ = U₂ := by rw [symmDiff_symmDiff_cancel_left]
              · intro T _; exact ⟨symmDiff S T, Finset.mem_univ _, symmDiff_symmDiff_cancel_left S T⟩
              · intro _ _; rfl
            rw [hbij, hp2, mul_one]
    · have hU : ∀ U : Finset (Fin n),
          Real.negMulLog (avg (fun z => F U z ^ 2)) - avg (fun z => Real.negMulLog (F U z ^ 2)) ≤
            2 * dirE (F U) := fun U => by linarith [gross_lsi_negMulLog n (F U)]
      calc ∑ U : Finset (Fin n),
            (Real.negMulLog (avg (fun z => F U z ^ 2)) - avg (fun z => Real.negMulLog (F U z ^ 2)))
          ≤ ∑ U : Finset (Fin n), 2 * dirE (F U) := Finset.sum_le_sum fun U _ => hU U
        _ = 2 * ∑ U : Finset (Fin n), ∑ T : Finset (Fin n),
              (T.card : ℝ) * (fh g₁ (symmDiff T U) ^ 2 * fh g₂ T ^ 2) := by
            rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun U _ => ?_
            rw [dirE_eq_sum_card (F U)]
            exact Finset.sum_congr rfl fun T _ => by rw [hF_fh U T, mul_pow]
        _ = 2 * ∑ T : Finset (Fin n), ((T.card : ℝ) * fh g₂ T ^ 2) *
              ∑ U : Finset (Fin n), fh g₁ (symmDiff T U) ^ 2 := by
            congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => by ring
        _ = 2 * I g₂ := by
            congr 1; dsimp [I]; refine Finset.sum_congr rfl fun T _ => ?_
            have hbij : ∑ U : Finset (Fin n), fh g₁ (symmDiff T U) ^ 2 =
                ∑ S : Finset (Fin n), fh g₁ S ^ 2 := by
              refine Finset.sum_bij (fun U _ => symmDiff T U) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro U₁ _ U₂ _ h
                calc U₁ = symmDiff T (symmDiff T U₁) := by rw [symmDiff_symmDiff_cancel_left]
                  _ = symmDiff T (symmDiff T U₂) := by rw [h]
                  _ = U₂ := by rw [symmDiff_symmDiff_cancel_left]
              · intro S _; exact ⟨symmDiff T S, Finset.mem_univ _, symmDiff_symmDiff_cancel_left T S⟩
              · intro _ _; rfl
            rw [hbij, hp1, mul_one]

/-! ### Part 3: R32 Thm 1 — Exact 2D-Plaquette Symmetry & Pivotal-Energy Stability -/

private noncomputable def pivInd {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  if f x ≠ f (fl x i) then 1 else 0

private noncomputable def Iji {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : ℝ :=
  avg (fun x => ((pivInd f i x - pivInd f i (fl x j)) / 2) ^ 2)

private noncomputable def Epiv {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Iji f i j

private lemma Iji_self {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Iji f i i = 0 := by
  unfold Iji
  have h0 : ∀ x : Fin n → Bool, ((pivInd f i x - pivInd f i (fl x i)) / 2) ^ 2 = 0 := fun x => by
    unfold pivInd; have hinv : fl (fl x i) i = x := fl_invol i x; rw [hinv]
    by_cases h : f x ≠ f (fl x i)
    · rw [if_pos h, if_pos h.symm]; ring
    · push Not at h; rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]; ring
  simp [h0, avg]

private lemma Iji_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : 0 ≤ Iji f i j :=
  avg_nonneg fun _ => sq_nonneg _

private lemma Iji_plaquette {n : ℕ} (f : (Fin n → Bool) → Bool) {i j : Fin n} (hij : i ≠ j) :
    Iji f i j = (1 - avg (fun x =>
      sgn (f x) * sgn (f (fl x i)) * sgn (f (fl x j)) * sgn (f (fl (fl x i) j)))) / 8 := by
  have hpt : ∀ x : Fin n → Bool,
      ((pivInd f i x - pivInd f i (fl x j)) / 2) ^ 2 =
      (1 - sgn (f x) * sgn (f (fl x i)) * sgn (f (fl x j)) * sgn (f (fl (fl x i) j))) / 8 := by
    intro x; unfold pivInd; rw [fl_comm hij.symm x]
    cases f x <;> cases f (fl x i) <;> cases f (fl x j) <;> cases f (fl (fl x i) j) <;>
      norm_num [sgn]
  unfold Iji; rw [congrArg avg (funext hpt)]
  have hdiv : avg (fun x => (1 - sgn (f x) * sgn (f (fl x i)) * sgn (f (fl x j)) *
        sgn (f (fl (fl x i) j))) / 8) =
      (1 / 8 : ℝ) * avg (fun x => 1 - sgn (f x) * sgn (f (fl x i)) * sgn (f (fl x j)) *
        sgn (f (fl (fl x i) j))) := by
    rw [← avg_const_mul]; refine congrArg avg (funext fun x => by ring)
  rw [hdiv, avg_sub, avg_const]; ring

private lemma Iji_symm {n : ℕ} (f : (Fin n → Bool) → Bool) {i j : Fin n} (hij : i ≠ j) :
    Iji f i j = Iji f j i := by
  rw [Iji_plaquette f hij, Iji_plaquette f hij.symm]
  congr 2; refine congrArg avg (funext fun x => ?_)
  rw [fl_comm hij x]; ring

private lemma Epiv_le_energy_sub_inf {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Epiv f ≤ (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh (fun x => sgn (f x)) S ^ 2) -
      ∑ S : Finset (Fin n), (S.card : ℝ) * fh (fun x => sgn (f x)) S ^ 2 := by
  let s : (Fin n → Bool) → ℝ := fun x => sgn (f x)
  have hpt : ∀ i j x, ((pivInd f i x - pivInd f i (fl x j)) / 2) ^ 2 ≤ di (di s i) j x ^ 2 := by
    intro i j x
    rw [← di_sq_eq_fl (pivInd f i) j x]
    have habs : ∀ y, pivInd f i y = |di s i y| := fun y => by
      unfold pivInd di s fl
      cases hy : y i
      · have hf : Function.update y i false = y := by ext k; by_cases hk : k = i <;> simp [hk, hy]
        simp only [hf, Bool.not_false]
        cases f y <;> cases f (Function.update y i true) <;> norm_num [sgn]
      · have ht : Function.update y i true = y := by ext k; by_cases hk : k = i <;> simp [hk, hy]
        simp only [ht, Bool.not_true]
        cases f y <;> cases f (Function.update y i false) <;> norm_num [sgn]
    have htri : |di (pivInd f i) j x| ≤ |di (di s i) j x| := by
      unfold di; rw [habs, habs, abs_div, abs_div]
      exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) (by norm_num)
    nlinarith [sq_abs (di (pivInd f i) j x), sq_abs (di (di s i) j x), abs_nonneg (di (pivInd f i) j x)]
  have hstep : Epiv f ≤ ∑ i : Fin n, dirE (di s i) := by
    unfold Epiv dirE; refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact avg_mono (hpt i j)
  have hrhs : ∑ i : Fin n, dirE (di s i) =
      (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh s S ^ 2) -
      ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2 := by
    have hi_eq : ∀ i : Fin n, dirE (di s i) =
        ∑ S : Finset (Fin n), if i ∈ S then ((S.card : ℝ) - 1) * fh s S ^ 2 else 0 := fun i => by
      rw [dirE_eq_sum_card]; simp_rw [fh_di]
      have hrew : ∀ T : Finset (Fin n), (T.card : ℝ) * (if i ∈ T then (0 : ℝ) else fh s (insert i T)) ^ 2 =
          if i ∉ T then (T.card : ℝ) * fh s (insert i T) ^ 2 else 0 := fun T => by
        by_cases hi : i ∈ T <;> simp [hi]
      simp_rw [hrew]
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
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rw [Finset.card_insert_of_notMem hT]; push_cast; ring
    simp_rw [hi_eq]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
      congr 1; ext i; simp
    rw [hcard]; ring
  linarith

private theorem thm3_plaquette_epiv (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let s x := sgn (f x)
    let m := avg (fun z => Epiv (fun x => xor (f x) (f (xr x z))))
    (∀ i j, i ≠ j → Iji f i j = Iji f j i ∧
      Iji f i j = (1 - avg (fun x => s x * s (fl x i) * s (fl x j) * s (fl (fl x i) j))) / 8) ∧
    Epiv f ≤ (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh s S ^ 2) -
      ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2 ∧
    m = 2 * ∑ i : Fin n, ∑ j : Fin n, Iji f i j * (1 - 4 * Iji f i j) ∧
    m ≤ 2 * Epiv f := by
  intro s m
  have hm_eq : m = 2 * ∑ i : Fin n, ∑ j : Fin n, Iji f i j * (1 - 4 * Iji f i j) := by
    dsimp [m]; unfold Epiv; rw [avg_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avg_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [Iji_self, avg]
    · let q : (Fin n → Bool) → ℝ := fun x =>
        s x * s (fl x i) * s (fl x j) * s (fl (fl x i) j)
      have hpl : ∀ z : Fin n → Bool,
          Iji (fun x => xor (f x) (f (xr x z))) i j =
          (1 - avg (fun x => q x * q (xr x z))) / 8 := fun z => by
        rw [Iji_plaquette _ hij]; congr 2; refine congrArg avg (funext fun x => ?_)
        dsimp [q, s]; simp_rw [sgn_xor, xr_fl_left]; ring
      simp_rw [hpl]
      have havg_q : avg (fun z => avg (fun x => q x * q (xr x z))) = avg q ^ 2 := by
        calc avg (fun z => avg (fun x => q x * q (xr x z)))
            = avg (fun x => avg (fun z => q x * q (xr x z))) := by
              unfold avg; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          _ = avg (fun x => q x * avg (fun z => q (xr x z))) := by
              refine congrArg avg (funext fun x => avg_const_mul _ _)
          _ = avg (fun x => q x * avg q) := by
              refine congrArg avg (funext fun x => by
                rw [show (fun z => q (xr x z)) = fun z => q (xr z x) from funext fun z => by rw [xr_comm],
                  avg_xr x q])
          _ = avg q ^ 2 := by
              have h := avg_const_mul (avg q) q
              have : avg (fun x => q x * avg q) = avg (fun x => avg q * q x) :=
                congrArg avg (funext fun x => mul_comm _ _)
              rw [this, h, sq]
      have hlin : avg (fun z => (1 - avg (fun x => q x * q (xr x z))) / 8) =
          (1 - avg (fun z => avg (fun x => q x * q (xr x z)))) / 8 := by
        have h1 : avg (fun z => (1 - avg (fun x => q x * q (xr x z))) / 8) =
            (1 / 8 : ℝ) * avg (fun z => 1 - avg (fun x => q x * q (xr x z))) := by
          rw [← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
        rw [h1, avg_sub, avg_const]; ring
      rw [hlin, havg_q]
      have hIq : Iji f i j = (1 - avg q) / 8 := Iji_plaquette f hij
      rw [hIq]; ring
  refine ⟨fun i j hij => ⟨Iji_symm f hij, Iji_plaquette f hij⟩, Epiv_le_energy_sub_inf f, hm_eq, ?_⟩
  rw [hm_eq]; unfold Epiv; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hnn := Iji_nonneg f i j; nlinarith

/-! ### Part 4: R31 Thm 2 — KKLMS-Free Global `E_piv` FEI Bound & Explicit `(R7)` -/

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
    -- Decompose Finset (Fin (n + 1)) ≃ Bool × Finset (Fin n) via membership of 0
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
    -- Drop 0 term: H(p) - H(q)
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
    -- For each j : Fin n, conditioning reduces entropy: H(p) - H_drop(j.succ)(p) ≤ H(q) - H_drop(j)(q)
    have hdrop_succ : ∀ j : Fin n,
        (∑ S : Finset (Fin (n + 1)), Real.negMulLog (p S)) -
          (∑ S : Finset (Fin (n + 1)), if j.succ ∈ S then 0 else Real.negMulLog (p S + p (insert j.succ S))) ≤
        (∑ T : Finset (Fin n), Real.negMulLog (q T)) -
          (∑ T : Finset (Fin n), if j ∈ T then 0 else Real.negMulLog (q T + q (insert j T))) := by
      intro j
      -- Split Finset (Fin n) ≃ Bool × {T : Finset (Fin n) // j ∉ T}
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
    (entF h - (entF h0 + entF h1) / 2 ≤
      (entF h - ∑ S : Finset (Fin n), if i ∈ S then 0 else
        Real.negMulLog (fh h S ^ 2 + fh h (insert i S) ^ 2)) + 2 * Ii) ∧
    (entF h - (entF h0 + entF h1) / 2 ≤ 3 * Ii + Real.negMulLog Ii) := by
  intro h0 h1 Ii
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
  -- Rewrite entF h0 and entF h1 over i ∉ S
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
  have hlsi_sum : (∑ S : Finset (Fin n), if i ∈ S then 0 else
        Real.negMulLog (fh h S ^ 2 + fh h (insert i S) ^ 2)) - (entF h0 + entF h1) / 2 ≤ 2 * Ii := by
    rw [hent01, hIi_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [if_neg hi]
      set u := fh h S; set v := fh h (insert i S)
      have h2pt := two_point_gross_lsi (u + v) (u - v)
      have hr : ((u + v) ^ 2 + (u - v) ^ 2) / 2 = u ^ 2 + v ^ 2 := by ring
      have hd : ((u + v) - (u - v)) ^ 2 / 2 = 2 * v ^ 2 := by ring
      rw [hr, hd] at h2pt; unfold Real.negMulLog; linarith
  refine ⟨by linarith, ?_⟩
  -- Now bound entF h - ∑_{i ∉ S} negMulLog (u^2 + v^2) ≤ h2 Ii ≤ Ii + negMulLog Ii
  have hent_split : entF h = ∑ S : Finset (Fin n),
      if i ∈ S then 0 else Real.negMulLog (fh h S ^ 2) + Real.negMulLog (fh h (insert i S) ^ 2) := by
    unfold entF
    have hsplit : ∑ S : Finset (Fin n), Real.negMulLog (fh h S ^ 2) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), Real.negMulLog (fh h S ^ 2)) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), Real.negMulLog (fh h S ^ 2)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)]
      simp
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
  have hcond_le : entF h - (∑ S : Finset (Fin n), if i ∈ S then 0 else
      Real.negMulLog (fh h S ^ 2 + fh h (insert i S) ^ 2)) ≤ h2 Ii := by
    rw [hent_split, ← Finset.sum_sub_distrib]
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
  unfold h2 at hcond_le; linarith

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
      rw [di_sq_eq_fl, di_sq_eq_fl]; unfold restr fl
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
        rw [di_sq_eq_fl]; unfold pivInd; have hinv : fl (fl x j) j = x := fl_invol j x; rw [hinv]
        by_cases h : restr f S z x ≠ restr f S z (fl x j)
        · rw [if_pos h, if_pos h.symm]; ring
        · push Not at h; rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]; ring
      simp [h0, avg]
    · by_cases hjS : j ∈ S
      · rw [if_pos (Finset.mem_erase.mpr ⟨hji, hjS⟩)]
        have hpt : ∀ z x : Fin n → Bool,
            di (pivInd (restr f S z) i) j x ^ 2 =
            ((pivInd f i (fun k => if k ∈ S then x k else z k) -
              pivInd f i (fl (fun k => if k ∈ S then x k else z k) j)) / 2) ^ 2 := fun z x => by
          rw [di_sq_eq_fl]; unfold pivInd restr fl
          have hfl : ∀ (u : Fin n → Bool) (r : Fin n), r ∈ S →
              (fun k => if k ∈ S then Function.update u r (!(u r)) k else z k) =
              Function.update (fun k => if k ∈ S then u k else z k) r
                (!(if r ∈ S then u r else z r)) := fun u r hr => by
            ext k; by_cases hkr : k = r
            · subst hkr; simp [hr]
            · simp [hkr]
          rw [hfl x i hi, hfl x j hjS, hfl (Function.update x j (!(x j))) i hi, hfl x j hjS]
          simp only [hi, hjS, ite_true, Function.update_of_ne (Ne.symm hji)]
        simp_rw [hpt]
        exact avg_restr_sum_pair S (fun w => ((pivInd f i w - pivInd f i (fl w j)) / 2) ^ 2)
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
  rw [Finset.sum_congr rfl h1, sum_powerset_prod_ite]
  simp

private lemma hasDerivAt_bern_poly {n : ℕ} (F : Finset (Fin n) → ℝ) (p : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ S : Finset (Fin n), t ^ S.card * (1 - t) ^ (n - S.card) * F S)
      (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) p := by
  have hterm : ∀ S : Finset (Fin n),
      HasDerivAt (fun t : ℝ => t ^ S.card * (1 - t) ^ (n - S.card) * F S)
        (((S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (n - S.card) -
          ((n - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (n - S.card - 1)) * F S) p := fun S => by
    have hd1 : HasDerivAt (fun t : ℝ => t ^ S.card) ((S.card : ℝ) * p ^ (S.card - 1)) p :=
      hasDerivAt_pow S.card p
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (n - S.card))
        (((n - S.card : ℕ) : ℝ) * (1 - p) ^ (n - S.card - 1) * (-1)) p := by
      have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) p := by
        simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
      exact h1mt.fun_pow (n - S.card)
    have hmul := (hd1.fun_mul hd2).mul_const (F S)
    exact hmul.congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun S _ => hterm S
  refine hsum.congr_deriv ?_
  -- Match the two algebraic sums
  have hpos_part : ∑ S : Finset (Fin n), (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (n - S.card) * F S =
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F (insert i S) := by
    have h1 : ∀ S : Finset (Fin n),
        (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (n - S.card) * F S =
        ∑ i : Fin n, if i ∈ S then p ^ (S.card - 1) * (1 - p) ^ (n - S.card) * F S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by congr 1; ext i; simp
      rw [hc]; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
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
      have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hS
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hS⟩
      have hsub : n - 1 - (S.card - 1) = n - S.card := by omega
      rw [hcard, hsub, Finset.insert_erase hS]
  have hneg_part : ∑ S : Finset (Fin n),
        ((n - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (n - S.card - 1) * F S =
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F S := by
    have h1 : ∀ S : Finset (Fin n),
        ((n - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (n - S.card - 1) * F S =
        ∑ i : Fin n, if i ∉ S then p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
        rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        simp
      have hsub : n - 1 - S.card = n - S.card - 1 := by omega
      rw [hc, hsub]; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [hpos_part, hneg_part]

private noncomputable def restrF {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  avg (fun z => entF (fun x => sgn (restr f S z x)))

private noncomputable def restrHp {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) * restrF f S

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
  unfold restrHp
  rw [Finset.sum_eq_single ∅]
  · simp [restrF_empty]
  · intro S _ hne
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [zero_pow hpos.ne', zero_mul, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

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
        intro heq; apply hne
        exact Finset.eq_univ_of_card S (by simpa using heq)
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

private lemma restrHp_upper {n : ℕ} (f : (Fin n → Bool) → Bool) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let s x := sgn (f x)
    let t := ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2
    restrHp f p ≤ 3 * p * t + Real.log 2 * p ^ 2 * Epiv f := by
  intro s t
  set F := restrF f; set Hp := restrHp f; set E := Epiv f
  have hdiff_harper : ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S →
      F (insert i S) - F S ≤
        3 * avg (fun x => di s i x ^ 2) + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j := by
    intro i S hi
    dsimp [F]; rw [restrF_diff f i S hi]
    have hpt : ∀ z : Fin n → Bool,
        entF (fun x => sgn (restr f (insert i S) z x)) -
          (entF (fun x => sgn (restr f (insert i S) z (Function.update x i false))) +
           entF (fun x => sgn (restr f (insert i S) z (Function.update x i true)))) / 2 ≤
        3 * avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) +
          (2 * Real.log 2) * dirE (pivInd (restr f (insert i S) z) i) := fun z => by
      have hh1 : avg (fun x => sgn (restr f (insert i S) z x) ^ 2) = 1 := by
        simp [sgn_sq, avg_const]
      have hpeel := (single_coord_peel (fun x => sgn (restr f (insert i S) z x)) hh1 i).2
      have hharper := harper_indicator (fun x => decide (restr f (insert i S) z x ≠ restr f (insert i S) z (fl x i)))
      have hind_eq : (fun x => if decide (restr f (insert i S) z x ≠ restr f (insert i S) z (fl x i)) then (1 : ℝ) else 0) =
          pivInd (restr f (insert i S) z) i := funext fun x => by unfold pivInd; simp
      have hdi_eq : avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) =
          avg (fun x => pivInd (restr f (insert i S) z) i x) := by
        refine congrArg avg (funext fun x => ?_)
        rw [di_sq_eq_fl]; unfold pivInd
        cases restr f (insert i S) z x <;> cases restr f (insert i S) z (fl x i) <;> norm_num [sgn]
      rw [hind_eq] at hharper; rw [hdi_eq] at hpeel; linarith
    calc avg (fun z => entF (fun x => sgn (restr f (insert i S) z x)) -
            (entF (fun x => sgn (restr f (insert i S) z (Function.update x i false))) +
             entF (fun x => sgn (restr f (insert i S) z (Function.update x i true)))) / 2)
        ≤ avg (fun z => 3 * avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2) +
            (2 * Real.log 2) * dirE (pivInd (restr f (insert i S) z) i)) := avg_mono hpt
      _ = 3 * avg (fun z => avg (fun x => di (fun y => sgn (restr f (insert i S) z y)) i x ^ 2)) +
          (2 * Real.log 2) * avg (fun z => dirE (pivInd (restr f (insert i S) z) i)) := by
          rw [avg_add, avg_const_mul, avg_const_mul]
      _ = 3 * avg (fun x => di s i x ^ 2) + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j := by
          rw [avg_restr_di_sq f (insert i S) i, if_pos (Finset.mem_insert_self i S),
            avg_restr_epiv_coord f (insert i S) (Finset.mem_insert_self i S), Finset.erase_insert hi]
  -- Derivative bound Hp'(p) ≤ 3 * t + (2 * log 2) * p * E for p ∈ [0, 1]
  have hHp_deriv_le : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) ≤
      3 * t + (2 * Real.log 2) * p * E := by
    intro p hp
    have hp0 : 0 ≤ p := hp.1; have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
    have ht_eq : t = ∑ i : Fin n, avg (fun x => di s i x ^ 2) := (dirE_eq_sum_card s).symm
    have hE_eq : E = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Iji f i j := by
      dsimp [E]; unfold Epiv; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Iji_self, zero_add]
    have h1 : (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) ≤
        ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          p ^ S.card * (1 - p) ^ (n - 1 - S.card) *
            (3 * avg (fun x => di s i x ^ 2) + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact mul_le_mul_of_nonneg_left (hdiff_harper i S hS) (by positivity)
    have h2 : ∀ i : Fin n,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          p ^ S.card * (1 - p) ^ (n - 1 - S.card) *
            (3 * avg (fun x => di s i x ^ 2) + (2 * Real.log 2) * ∑ j ∈ S, Iji f i j) =
        3 * avg (fun x => di s i x ^ 2) + (2 * Real.log 2) * p * ∑ j ∈ Finset.univ.erase i, Iji f i j := by
      intro i
      have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S) = (Finset.univ.erase i).powerset := by
        ext S; simp [Finset.subset_iff]
      have hcard_er : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
      simp_rw [mul_add]; rw [Finset.sum_add_distrib]
      have hA : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
            p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (3 * avg (fun x => di s i x ^ 2)) =
          3 * avg (fun x => di s i x ^ 2) := by
        rw [← Finset.sum_mul, hfilt, ← hcard_er, sum_binom_compl p (Finset.univ.erase i), one_mul]
      have hB : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
            p ^ S.card * (1 - p) ^ (n - 1 - S.card) * ((2 * Real.log 2) * ∑ j ∈ S, Iji f i j) =
          (2 * Real.log 2) * p * ∑ j ∈ Finset.univ.erase i, Iji f i j := by
        have hrew : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
            p ^ S.card * (1 - p) ^ (n - 1 - S.card) * ((2 * Real.log 2) * ∑ j ∈ S, Iji f i j) =
            ∑ j ∈ Finset.univ.erase i, if j ∈ S then
              (2 * Real.log 2) * (p ^ S.card * (1 - p) ^ (n - 1 - S.card)) * Iji f i j else 0 := by
          intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          have hsub : (Finset.univ.erase i).filter (· ∈ S) = S := by
            ext j; simp; exact fun hj => ne_of_mem_of_not_mem hj hS
          rw [hsub]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.sum_filter]
        let A := (Finset.univ.erase i).erase j
        have hAcard : A.card = n - 2 := by
          dsimp [A]; rw [Finset.card_erase_of_mem hj, hcard_er]; omega
        have hbij : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)).filter (fun S => j ∈ S),
              (2 * Real.log 2) * (p ^ S.card * (1 - p) ^ (n - 1 - S.card)) * Iji f i j =
            ∑ T ∈ A.powerset, (2 * Real.log 2) * p * Iji f i j *
              (p ^ T.card * (1 - p) ^ (A.card - T.card)) := by
          refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            rw [Finset.mem_powerset]; intro k hk
            have hk' := Finset.mem_erase.mp hk
            exact Finset.mem_erase.mpr ⟨hk'.1, Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hk'.2 hS.1, Finset.mem_univ k⟩⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
            have := congrArg (insert j) heq
            simpa [Finset.insert_erase hS₁.2, Finset.insert_erase hS₂.2] using this
          · intro T hT
            have hTsub := Finset.mem_powerset.mp hT
            have hiT : i ∉ T := fun h => by have := hTsub h; simp [A] at this
            have hjT : j ∉ T := fun h => by have := hTsub h; simp [A] at this
            refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, and_true]
            intro h; rcases h with rfl | h'
            · exact hji rfl
            · exact hiT h'
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hS.2⟩
            have hsc : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hS.2
            have hn2 : n ≥ 2 := by
              have hcard_le := Finset.card_le_univ (({i, j} : Finset (Fin n)))
              rw [Finset.card_pair hji.symm, Fintype.card_fin] at hcard_le; exact hcard_le
            have hsub : A.card - (S.erase j).card = n - 1 - S.card := by rw [hAcard, hsc]; omega
            rw [hsub, hsc, show p ^ S.card = p * p ^ (S.card - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]; ring]; ring
        rw [hbij, ← Finset.mul_sum, sum_binom_compl p A, mul_one]
      rw [hA, hB]
    have hsum2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h2 i
    rw [hsum2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← ht_eq, ← hE_eq] at h1
    exact h1
  -- Integrate from 0 to p via MVT
  have hHp_le : ∀ p ∈ Set.Icc (0 : ℝ) 1, Hp p ≤ 3 * p * t + Real.log 2 * p ^ 2 * E := by
    intro p hp
    let G : ℝ → ℝ := fun u => 3 * u * t + Real.log 2 * u ^ 2 * E - Hp u
    have hdG : ∀ u : ℝ, HasDerivAt G
        (3 * t + 2 * Real.log 2 * u * E -
          ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
            u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (F (insert i S) - F S)) u := fun u => by
      have hd1 : HasDerivAt (fun x : ℝ => 3 * x * t) (3 * t) u := by
        have h := ((hasDerivAt_id' u).const_mul (3 : ℝ)).mul_const t; rwa [mul_one] at h
      have hd2 : HasDerivAt (fun x : ℝ => Real.log 2 * x ^ 2 * E) (2 * Real.log 2 * u * E) u := by
        have h := ((hasDerivAt_pow 2 u).const_mul (Real.log 2)).mul_const E
        exact h.congr_deriv (by push_cast; ring)
      exact (hd1.fun_add hd2).fun_sub (hasDerivAt_bern_poly F u)
    have hmono : MonotoneOn G (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun u _ => (hdG u).continuousAt.continuousWithinAt)
        (fun u _ => (hdG u).differentiableAt.differentiableWithinAt) ?_
      intro u hu; rw [(hdG u).deriv]; linarith [hHp_deriv_le u (interior_subset hu)]
    have h0 : G 0 = 0 := by dsimp [G, Hp]; rw [restrHp_zero]; ring
    have hge : G 0 ≤ G p := hmono ⟨le_rfl, zero_le_one⟩ hp hp.1
    dsimp [G] at hge; linarith
  exact hHp_le p hp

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
          2 * avg (fun x => di h i x ^ 2) := fun i _ => (single_coord_peel h hh1 i).1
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
          -- negMulLog(a + b) ≤ negMulLog a + negMulLog b for a, b ≥ 0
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
  -- Convert p * Hp'(p) - Hp(p) ≤ 2 * p * t
  have hode_diff : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      p * (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) - Hp p ≤ 2 * p * t := by
    intro p hp
    have hp0 : 0 ≤ p := hp.1; have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
    have hreidx : p * (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) =
        ∑ C : Finset (Fin n), p ^ C.card * (1 - p) ^ (n - C.card) *
          ∑ i ∈ C, (F C - F (C.erase i)) := by
      rw [Finset.mul_sum]
      have h1 : ∀ i : Fin n, p * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
            p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S) =
          ∑ C : Finset (Fin n), if i ∈ C then
            p ^ C.card * (1 - p) ^ (n - C.card) * (F C - F (C.erase i)) else 0 := fun i => by
        rw [Finset.mul_sum, ← Finset.sum_filter (p := fun C : Finset (Fin n) => i ∈ C) (s := Finset.univ)]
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
      ((2 * u * t - (u * (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (F (insert i S) - F S)) - Hp u)) / (u ^ 2 * t)) u := by
    intro u hu
    have hupos : 0 < u := lt_of_lt_of_le hp₀ hu.1
    have hd_log : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 / u) u := by
      have h := (Real.hasDerivAt_log hupos.ne').const_mul (2 : ℝ)
      exact h.congr_deriv (by rw [div_eq_mul_inv])
    have hd_den : HasDerivAt (fun x : ℝ => x * t) t u := by
      simpa using (hasDerivAt_id' u).mul_const t
    have hd_quot := (hasDerivAt_bern_poly F u).fun_div hd_den (mul_pos hupos ht).ne'
    have htn : t ≠ 0 := ht.ne'
    have htot := hd_log.fun_sub hd_quot
    exact htot.congr_deriv (by dsimp [Hp, F]; unfold restrHp; field_simp [hupos.ne', htn])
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

private theorem thm4_epiv_fei_r7 (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let s x := sgn (f x)
    let t := ∑ S : Finset (Fin n), (S.card : ℝ) * fh s S ^ 2
    let E := Epiv f
    (0 < t → ∀ p : ℝ, 0 < p → p ≤ 1 →
      (∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) *
        avg (fun z => entF (fun x => sgn (restr f S z x)))) / (p * t) ≤
      3 + Real.log 2 * p * (E / t)) ∧
    entF s ≤ (2 * max 0 (Real.log (Real.log 2 / 2 * (E / t))) + 5) * t ∧
    (0 < t → ∀ c : ℝ, 5 ≤ c → c * t ≤ entF s →
      2 / Real.log 2 * Real.exp ((c - 5) / 2) ≤ E / t) := by
  intro s t E
  have hpart1 : 0 < t → ∀ p : ℝ, 0 < p → p ≤ 1 →
      restrHp f p / (p * t) ≤ 3 + Real.log 2 * p * (E / t) := by
    intro ht p hp0 hp1
    rw [div_le_iff₀ (mul_pos hp0 ht)]
    calc restrHp f p ≤ 3 * p * t + Real.log 2 * p ^ 2 * E := restrHp_upper f ⟨hp0.le, hp1⟩
      _ = (3 + Real.log 2 * p * (E / t)) * (p * t) := by field_simp [ht.ne']
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpart2 : entF s ≤ (2 * max 0 (Real.log (Real.log 2 / 2 * (E / t))) + 5) * t := by
    rcases ht_nn.eq_or_lt with ht0 | htpos
    · have hne0 : ∀ S : Finset (Fin n), S ≠ ∅ → fh s S ^ 2 = 0 := fun S hS => by
        have hc : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hle : (S.card : ℝ) * fh s S ^ 2 ≤ t :=
          Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ S)
        nlinarith [sq_nonneg (fh s S)]
      have hempty : fh s ∅ ^ 2 = 1 := by
        have hp := parseval s
        have h1 : avg (fun x => s x ^ 2) = 1 := by
          have hsq : (fun x => s x ^ 2) = fun _ => 1 := funext fun x => sgn_sq (f x)
          rw [hsq, avg_const]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hp
        have hrest : ∑ S ∈ Finset.univ.erase ∅, fh s S ^ 2 = 0 :=
          Finset.sum_eq_zero fun S hS => hne0 S (Finset.ne_of_mem_erase hS)
        linarith
      have hent0 : entF s = 0 := by
        unfold entF; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hempty, Real.negMulLog_one, zero_add]
        exact Finset.sum_eq_zero fun S hS => by rw [hne0 S (Finset.ne_of_mem_erase hS), Real.negMulLog_zero]
      rw [hent0, ← ht0, mul_zero]
    · set α := Real.log 2 / 2 * (E / t)
      by_cases hα : α ≤ 1
      · have h1 := hpart1 htpos 1 zero_lt_one le_rfl
        rw [one_mul, restrHp_one, mul_one] at h1
        have hle5 : entF s / t ≤ 5 := by
          have : Real.log 2 * (E / t) ≤ 2 := by dsimp [α] at hα; linarith
          linarith
        have hmax : 0 ≤ max 0 (Real.log α) := le_max_left _ _
        have hfin : entF s / t ≤ 2 * max 0 (Real.log α) + 5 := by linarith
        exact (div_le_iff₀ htpos).mp hfin
      · push Not at hα
        have hp₀_pos : 0 < 1 / α := div_pos one_pos (by linarith)
        have hp₀_le1 : 1 / α ≤ 1 := (div_le_one (by linarith)).mpr hα.le
        have hode := restrHp_ode f htpos hp₀_pos hp₀_le1
        have hcap := hpart1 htpos (1 / α) hp₀_pos hp₀_le1
        have hprod : Real.log 2 * (1 / α) * (E / t) = 2 := by
          have hEne : E ≠ 0 := by
            intro hE0; dsimp [α] at hα; rw [hE0, zero_div, mul_zero] at hα; linarith
          dsimp [α]; field_simp [hlog2.ne', htpos.ne', hEne]
        have hlog_pos : 0 ≤ Real.log α := Real.log_nonneg hα.le
        rw [one_div_one_div] at hode
        rw [hprod] at hcap
        have hfin : entF s / t ≤ 2 * max 0 (Real.log α) + 5 := by
          rw [max_eq_right hlog_pos]; linarith
        exact (div_le_iff₀ htpos).mp hfin
  refine ⟨hpart1, hpart2, ?_⟩
  intro htpos c hc5 hct
  have h1 := hpart1 htpos 1 zero_lt_one le_rfl
  rw [one_mul, restrHp_one, mul_one] at h1
  have hα_ge1 : 1 ≤ Real.log 2 / 2 * (E / t) := by
    have hct' : c ≤ entF s / t := (le_div_iff₀ htpos).mpr hct
    linarith
  have hα_pos : 0 < Real.log 2 / 2 * (E / t) := lt_of_lt_of_le zero_lt_one hα_ge1
  have hlog_nn : 0 ≤ Real.log (Real.log 2 / 2 * (E / t)) := Real.log_nonneg hα_ge1
  have h2' : entF s / t ≤ 2 * Real.log (Real.log 2 / 2 * (E / t)) + 5 := by
    have hp2' := (div_le_iff₀ htpos).mpr hpart2
    rw [max_eq_right hlog_nn] at hp2'
    exact hp2'
  have hct' : c ≤ entF s / t := (le_div_iff₀ htpos).mpr hct
  have hlog_ge : (c - 5) / 2 ≤ Real.log (Real.log 2 / 2 * (E / t)) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log hα_pos] at hexp
  calc 2 / Real.log 2 * Real.exp ((c - 5) / 2)
      ≤ 2 / Real.log 2 * (Real.log 2 / 2 * (E / t)) :=
        mul_le_mul_of_nonneg_left hexp (div_nonneg (by norm_num) hlog2.le)
    _ = E / t := by field_simp [hlog2.ne']

/-! ### Part 5: R24 Thm 24.1 + Fresh-Tab Thm 1 — Two-Sided `bar_q`–`E_tot` Sandwich -/

private lemma psi_ge_half_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ 2 / 2 ≤ ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2 := by
  by_cases hs_eq1 : s = 1
  · subst hs_eq1; simp only [one_pow, show (1 : ℝ) + 1 = 2 by norm_num, sub_self, zero_mul, add_zero]
    linarith [Real.log_two_gt_d9]
  · have hslt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
    let φ : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
    let φ' : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hdφ : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have h1 := ha.fun_mul (ha.log h1pt.ne')
      have h2 := hb.fun_mul (hb.log h1mt.ne')
      have h3 := hasDerivAt_pow 2 t
      have htot := (h1.fun_add h2).fun_sub h3
      exact htot.congr_deriv (by dsimp [φ']; field_simp [h1pt.ne', h1mt.ne']; norm_num; ring)
    have hdφ' : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ' (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have h3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have htot := ((ha.log h1pt.ne').fun_sub (hb.log h1mt.ne')).fun_sub h3
      exact htot.congr_deriv (by field_simp [h1pt.ne', h1mt.ne', h1mt2]; ring)
    have hmono' : MonotoneOn φ' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hdφ' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hdφ' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht; have ht' := interior_subset ht; rw [(hdφ' t ht').deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      positivity
    have hmono : MonotoneOn φ (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hdφ t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hdφ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht; have ht' := interior_subset ht; rw [(hdφ t ht').deriv]
      have h0 : φ' 0 = 0 := by simp [φ']
      rw [← h0]; exact hmono' ⟨le_rfl, zero_lt_one⟩ ht' ht'.1
    have h0 : φ 0 = 0 := by simp [φ]
    have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hs0, hslt1⟩ hs0
    dsimp [φ] at hge h0; linarith

private lemma one_sub_t4_artanh_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t ^ 4) * (Real.log ((1 + t) / (1 - t)) / 2) ≤ t + t ^ 3 / 3 := by
  let H : ℝ → ℝ := fun u => u + u ^ 3 / 3 - (1 - u ^ 4) * (Real.log ((1 + u) / (1 - u)) / 2)
  have hdH : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt H (2 * u ^ 3 * Real.log ((1 + u) / (1 - u))) u := by
    intro u hu
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hrat : 0 < (1 + u) / (1 - u) := div_pos h1pu h1mu
    have hd1 : HasDerivAt (fun x : ℝ => x + x ^ 3 / 3) (1 + u ^ 2) u := by
      have h := (hasDerivAt_id' u).fun_add ((hasDerivAt_pow 3 u).div_const 3)
      exact h.congr_deriv (by norm_num)
    have hd_poly : HasDerivAt (fun x : ℝ => 1 - x ^ 4) (-4 * u ^ 3) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 4 u)
      exact h.congr_deriv (by norm_num)
    have hd_artanh : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)) / 2) (1 / (1 - u ^ 2)) u := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      have hq := (ha.fun_div hb h1mu.ne').log hrat.ne' |>.div_const 2
      have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      exact hq.congr_deriv (by field_simp [h1pu.ne', h1mu.ne', h1mu2]; ring)
    have htot := hd1.fun_sub (hd_poly.fun_mul hd_artanh)
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    exact htot.congr_deriv (by field_simp [h1mu2]; ring)
  have hmono : MonotoneOn H (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun u hu => (hdH u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdH u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu; have hu' := interior_subset hu; rw [(hdH u hu').deriv]
    have h1mu : 0 < 1 - u := by linarith [hu'.2]
    have hlog : 0 ≤ Real.log ((1 + u) / (1 - u)) :=
      Real.log_nonneg ((one_le_div h1mu).mpr (by linarith [hu'.1]))
    have hu0 : 0 ≤ u := hu'.1
    positivity
  have h0 : H 0 = 0 := by simp [H]
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [H] at hge h0; linarith

private lemma psi_upper_t {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let q := t ^ 2 / (1 + t ^ 2)
    let s := 2 * t / (1 + t ^ 2)
    ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2 ≤ 2 * q - (2 / 3) * q ^ 2 := by
  intro q s
  let G : ℝ → ℝ := fun u =>
    2 * (u ^ 2 / (1 + u ^ 2)) - (2 / 3) * (u ^ 2 / (1 + u ^ 2)) ^ 2 -
    ((1 + 2 * u / (1 + u ^ 2)) * Real.log (1 + 2 * u / (1 + u ^ 2)) +
     (1 - 2 * u / (1 + u ^ 2)) * Real.log (1 - 2 * u / (1 + u ^ 2))) / 2
  have hdG : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt G (4 / (1 + u ^ 2) ^ 3 *
        (u + u ^ 3 / 3 - (1 - u ^ 4) * (Real.log ((1 + u) / (1 - u)) / 2))) u := by
    intro u hu
    have h1pu : 0 < 1 + u := by linarith [hu.1]
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have hden : 0 < 1 + u ^ 2 := by positivity
    have h1ps : 1 + 2 * u / (1 + u ^ 2) = (1 + u) ^ 2 / (1 + u ^ 2) := by
      field_simp [hden.ne']; ring
    have h1ms : 1 - 2 * u / (1 + u ^ 2) = (1 - u) ^ 2 / (1 + u ^ 2) := by
      field_simp [hden.ne']; ring
    have h1ps_pos : 0 < 1 + 2 * u / (1 + u ^ 2) := by rw [h1ps]; positivity
    have h1ms_pos : 0 < 1 - 2 * u / (1 + u ^ 2) := by rw [h1ms]; positivity
    have hd_den : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)
      exact h.congr_deriv (by norm_num)
    have hd_q : HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) (2 * u / (1 + u ^ 2) ^ 2) u := by
      have h := (hasDerivAt_pow 2 u).fun_div hd_den hden.ne'
      exact h.congr_deriv (by field_simp [hden.ne']; norm_num; ring)
    have hd_s : HasDerivAt (fun x : ℝ => 2 * x / (1 + x ^ 2)) (2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      have h := hnum.fun_div hd_den hden.ne'
      exact h.congr_deriv (by field_simp [hden.ne']; ring)
    have hd_rhs : HasDerivAt (fun x : ℝ => 2 * (x ^ 2 / (1 + x ^ 2)) - (2 / 3) * (x ^ 2 / (1 + x ^ 2)) ^ 2)
        ((2 - (4 / 3) * (u ^ 2 / (1 + u ^ 2))) * (2 * u / (1 + u ^ 2) ^ 2)) u := by
      have h1 := hd_q.const_mul (2 : ℝ)
      have h2 := (hd_q.fun_pow 2).const_mul (2 / 3 : ℝ)
      have h := h1.fun_sub h2
      exact h.congr_deriv (by norm_num; ring)
    have hd_1ps : HasDerivAt (fun x : ℝ => 1 + 2 * x / (1 + x ^ 2)) (2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add hd_s
    have hd_1ms : HasDerivAt (fun x : ℝ => 1 - 2 * x / (1 + x ^ 2)) (-(2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2)) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hd_s
    have hd_psi : HasDerivAt (fun x : ℝ =>
        ((1 + 2 * x / (1 + x ^ 2)) * Real.log (1 + 2 * x / (1 + x ^ 2)) +
         (1 - 2 * x / (1 + x ^ 2)) * Real.log (1 - 2 * x / (1 + x ^ 2))) / 2)
        ((2 * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) *
          (Real.log (1 + 2 * u / (1 + u ^ 2)) - Real.log (1 - 2 * u / (1 + u ^ 2))) / 2) u := by
      have ha := hd_1ps.fun_mul (hd_1ps.log h1ps_pos.ne')
      have hb := hd_1ms.fun_mul (hd_1ms.log h1ms_pos.ne')
      have h := (ha.fun_add hb).div_const 2
      exact h.congr_deriv (by rw [mul_div_cancel₀ _ h1ps_pos.ne', mul_div_cancel₀ _ h1ms_pos.ne']; ring)
    have hlog_eq : Real.log (1 + 2 * u / (1 + u ^ 2)) - Real.log (1 - 2 * u / (1 + u ^ 2)) =
        2 * Real.log ((1 + u) / (1 - u)) := by
      rw [h1ps, h1ms, Real.log_div (by positivity) hden.ne', Real.log_div (by positivity) hden.ne',
        Real.log_pow, Real.log_pow, Real.log_div h1pu.ne' h1mu.ne']
      push_cast; ring
    have htot := hd_rhs.fun_sub hd_psi
    exact htot.congr_deriv (by rw [hlog_eq]; field_simp [hden.ne']; ring)
  have hmono : MonotoneOn G (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun u hu => (hdG u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdG u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu; have hu' := interior_subset hu; rw [(hdG u hu').deriv]
    have hle := one_sub_t4_artanh_le hu'.1 hu'.2
    exact mul_nonneg (by positivity) (by linarith)
  have h0 : G 0 = 0 := by simp [G]
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [G, q, s] at hge h0 ⊢; linarith

private lemma pair_sandwich (a b : ℝ) :
    let r := a ^ 2 + b ^ 2
    let e := Real.negMulLog r - (Real.negMulLog ((a + b) ^ 2) + Real.negMulLog ((a - b) ^ 2)) / 2
    2 * b ^ 2 - 2 * (b ^ 4 / r) ≤ e ∧ e ≤ 2 * b ^ 2 - (2 / 3) * (b ^ 4 / r) := by
  intro r e
  by_cases hr0 : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [e, r, ha, hb]
  · have hrpos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
    set s := 2 * |a| * |b| / r
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := (div_le_one hrpos).mpr (by
      have : (|a| - |b|) ^ 2 ≥ 0 := sq_nonneg _
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      dsimp [r]; nlinarith)
    have he_eq : e = r * (((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2) := by
      have hsym : (Real.negMulLog ((a + b) ^ 2) + Real.negMulLog ((a - b) ^ 2)) =
          (Real.negMulLog ((|a| + |b|) ^ 2) + Real.negMulLog ((|a| - |b|) ^ 2)) := by
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · rw [abs_of_nonneg ha, abs_of_nonneg hb]
        · rw [abs_of_nonneg ha, abs_of_nonpos hb]
          rw [show (a + -b) ^ 2 = (a - b) ^ 2 by ring, show (a - -b) ^ 2 = (a + b) ^ 2 by ring, add_comm]
        · rw [abs_of_nonpos ha, abs_of_nonneg hb]
          rw [show (-a + b) ^ 2 = (a - b) ^ 2 by ring, show (-a - b) ^ 2 = (a + b) ^ 2 by ring, add_comm]
        · rw [abs_of_nonpos ha, abs_of_nonpos hb]
          rw [show (-a + -b) ^ 2 = (a + b) ^ 2 by ring, show (-a - -b) ^ 2 = (a - b) ^ 2 by ring]
      have h1ps : r * (1 + s) = (|a| + |b|) ^ 2 := by
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a; have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
        have hab : a ^ 2 + b ^ 2 ≠ 0 := hrpos.ne'
        dsimp [s, r]; rw [mul_add, mul_one, mul_div_cancel₀ _ hab, ← ha2, ← hb2]; ring
      have h1ms : r * (1 - s) = (|a| - |b|) ^ 2 := by
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a; have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
        have hab : a ^ 2 + b ^ 2 ≠ 0 := hrpos.ne'
        dsimp [s, r]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hab, ← ha2, ← hb2]; ring
      have hA : Real.negMulLog ((|a| + |b|) ^ 2) =
          -(r * (1 + s) * Real.log r + r * (1 + s) * Real.log (1 + s)) := by
        rw [← h1ps]; unfold Real.negMulLog
        have h1ps_pos : 0 < 1 + s := by linarith
        rw [Real.log_mul hrpos.ne' h1ps_pos.ne']; ring
      have hB : Real.negMulLog ((|a| - |b|) ^ 2) =
          -(r * (1 - s) * Real.log r + r * (1 - s) * Real.log (1 - s)) := by
        rw [← h1ms]; unfold Real.negMulLog
        rcases hs1.eq_or_lt with h1 | hlt1
        · rw [h1]; simp
        · have h1ms_pos : 0 < 1 - s := by linarith
          rw [Real.log_mul hrpos.ne' h1ms_pos.ne']; ring
      dsimp [e]; rw [hsym, hA, hB]; unfold Real.negMulLog; ring
    constructor
    · have hlow := psi_ge_half_sq hs0 hs1
      have hmul := mul_le_mul_of_nonneg_left hlow hrpos.le
      have hlhs : r * (s ^ 2 / 2) = 2 * b ^ 2 - 2 * (b ^ 4 / r) := by
        dsimp [s]; field_simp [hrpos.ne']; rw [sq_abs, sq_abs]; dsimp [r]; ring
      linarith
    · by_cases hba : |b| < |a|
      · have hapos : 0 < |a| := lt_of_le_of_lt (abs_nonneg b) hba
        set t := |b| / |a|
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t < 1 := (div_lt_one hapos).mpr hba
        have hup := psi_upper_t ht0 ht1
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a; have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
        have ha_ne : a ≠ 0 := abs_ne_zero.mp hapos.ne'
        have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
        have hab : a ^ 2 + b ^ 2 ≠ 0 := hrpos.ne'
        have h1pt2 : 1 + b ^ 2 / a ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by rw [add_div, div_self ha2_ne]
        have hs_eq : 2 * t / (1 + t ^ 2) = s := by
          dsimp [t, s, r]; rw [div_pow, ha2, hb2, h1pt2]
          field_simp [hapos.ne', ha_ne, ha2_ne, hab]; rw [ha2]
        have hq_eq : t ^ 2 / (1 + t ^ 2) = b ^ 2 / r := by
          dsimp [t, r]; rw [div_pow, ha2, hb2, h1pt2]
          field_simp [ha_ne, ha2_ne, hab]
        dsimp only at hup
        rw [hs_eq, hq_eq] at hup
        have hmul := mul_le_mul_of_nonneg_left hup hrpos.le
        have hrhs : r * (2 * (b ^ 2 / r) - 2 / 3 * (b ^ 2 / r) ^ 2) = 2 * b ^ 2 - 2 / 3 * (b ^ 4 / r) := by
          field_simp [hrpos.ne']
        linarith
      · push Not at hba
        -- |a| ≤ |b| implies q = b^2/r ≥ 1/2, and ψ(s) ≤ log 2 < 5/6 ≤ 2q - (2/3)q^2
        have hpsi_le : ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2 ≤ Real.log 2 := by
          have h1 : (1 + s) * Real.log (1 + s) ≤ (1 + s) * Real.log 2 :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
          have h2 : (1 - s) * Real.log (1 - s) ≤ (1 - s) * Real.log 2 := by
            rcases hs1.eq_or_lt with h1' | hlt1
            · rw [h1']; simp
            · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
          linarith
        set q := b ^ 2 / r
        have hq_ge : 1 / 2 ≤ q := by
          dsimp [q, r]; rw [div_le_div_iff₀ (by norm_num) hrpos]
          have : |a| ^ 2 ≤ |b| ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hba)
          rw [sq_abs, sq_abs] at this; linarith
        have hq_le1 : q ≤ 1 := (div_le_one hrpos).mpr (by dsimp [r]; nlinarith)
        have hquad : Real.log 2 ≤ 2 * q - (2 / 3) * q ^ 2 := by
          have hlog2 : Real.log 2 < 5 / 6 := by linarith [Real.log_two_lt_d9]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left (le_trans hpsi_le hquad) hrpos.le
        have hrhs : r * (2 * q - 2 / 3 * q ^ 2) = 2 * b ^ 2 - 2 / 3 * (b ^ 4 / r) := by
          dsimp [q]; field_simp [hrpos.ne']
        linarith

private theorem thm5_barq_etot_sandwich (n : ℕ) (g : (Fin n → Bool) → ℝ)
    (hIpos : 0 < ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2) :
    let Ig := ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2
    let u := fh g
    let b i S := u (insert i S)
    let Et := (∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then 0 else
      Real.negMulLog (u S ^ 2 + b i S ^ 2) -
        (Real.negMulLog ((u S + b i S) ^ 2) + Real.negMulLog ((u S - b i S) ^ 2)) / 2) / Ig
    let bq := (∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then 0 else
      b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) / Ig
    2 - 2 * bq ≤ Et ∧ Et ≤ 2 - 2 / 3 * bq := by
  intro Ig u b Et bq
  have hIg_eq : ∑ i : Fin n, ∑ S : Finset (Fin n), (if i ∈ S then 0 else b i S ^ 2) = Ig := by
    have h1 : ∀ i : Fin n, ∑ S : Finset (Fin n), (if i ∈ S then 0 else b i S ^ 2) =
        avg (fun x => di g i x ^ 2) := fun i => by
      rw [avg_di_sq_eq_sum]
      have hrew : ∀ S : Finset (Fin n), (if i ∈ S then (0 : ℝ) else b i S ^ 2) =
          if i ∉ S then b i S ^ 2 else 0 := fun S => by by_cases hi : i ∈ S <;> simp [hi]
      simp_rw [hrew]
      rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∉ S) (s := Finset.univ)]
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
    simp_rw [h1]; exact dirE_eq_sum_card g
  have hlow_sum : 2 * Ig - 2 * (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then 0 else b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) ≤
      ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then 0 else
        Real.negMulLog (u S ^ 2 + b i S ^ 2) -
          (Real.negMulLog ((u S + b i S) ^ 2) + Real.negMulLog ((u S - b i S) ^ 2)) / 2 := by
    rw [← hIg_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [if_neg hi]; exact (pair_sandwich (u S) (b i S)).1
  have hup_sum : ∑ i : Fin n, ∑ S : Finset (Fin n), (if i ∈ S then 0 else
        Real.negMulLog (u S ^ 2 + b i S ^ 2) -
          (Real.negMulLog ((u S + b i S) ^ 2) + Real.negMulLog ((u S - b i S) ^ 2)) / 2) ≤
      2 * Ig - (2 / 3) * (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then 0 else b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) := by
    rw [← hIg_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [if_neg hi]; exact (pair_sandwich (u S) (b i S)).2
  constructor
  · dsimp [Et, bq]
    have hdiv := div_le_div_of_nonneg_right hlow_sum hIpos.le
    have hlhs : (2 * Ig - 2 * ∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then 0 else b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) / Ig =
        2 - 2 * ((∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∈ S then 0 else b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) / Ig) := by
      rw [sub_div, mul_div_cancel_right₀ _ hIpos.ne', mul_div_assoc]
    linarith
  · dsimp [Et, bq]
    have hdiv := div_le_div_of_nonneg_right hup_sum hIpos.le
    have hrhs : (2 * Ig - 2 / 3 * ∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then 0 else b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) / Ig =
        2 - 2 / 3 * ((∑ i : Fin n, ∑ S : Finset (Fin n),
          if i ∈ S then 0 else b i S ^ 4 / (u S ^ 2 + b i S ^ 2)) / Ig) := by
      rw [sub_div, mul_div_cancel_right₀ _ hIpos.ne', mul_div_assoc]
    linarith

end OMA.FEIR26H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R26.H1 := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    exact OMA.FEIR26H1.thm1_sumset_floor n p hp0 hp1
  · intro g₁ g₂ hg₁ hg₂
    exact OMA.FEIR26H1.thm2_mde_peeling n g₁ g₂ hg₁ hg₂
  · intro f
    have h3 := OMA.FEIR26H1.thm3_plaquette_epiv n f
    have h4 := OMA.FEIR26H1.thm4_epiv_fei_r7 n f
    exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4.1, h4.2.1, h4.2.2⟩
  · intro g hI
    exact OMA.FEIR26H1.thm5_barq_etot_sandwich n g hI
