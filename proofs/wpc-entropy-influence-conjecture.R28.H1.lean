import OMAReductions.R_wpc_entropy_influence_conjecture_R28

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R28.H1`

We prove all five Phase-60 general-Boolean, complex-`S^1`, orthogonal Lens-8, and gated-parity
theorems bundled in `OMA.R_wpc_entropy_influence_conjecture_R28.H1`:

1. **Sharpened `log (1 + exp 1)` Degree-Entropy, Exact Discrete Multinomial-KL Identity, & Exact
   `I^{(4)}`-Mixture Bound (`#220` Thm 1)**:
   - `H_deg(f) ≤ L(V(f)) + log (1 + exp 1) * I(f)` for every `L^2`-unit `f : (Fin n → Bool) → ℂ`,
   - `0 ≤ D_KL(p_f ‖ Q̃_f)` and `H_full(f) + D_KL(p_f ‖ Q̃_f) = H_deg(f) - E_f[log (|S|!)] + I(f) H(w)`,
   - `I^{(4)} H(w^{(4)}) ≤ I(f) H(w) - (1/4) I(f^2) H(w^{(2)}) ≤ I^{(4)} H(w^{(4)}) + I(f) h_2(I^{(4)}/I)`
     for every `S^1`-valued `f`.
2. **Sharp `S^1` Energy Squaring & Discrete Gradient `L^4` Inequality (`#220` Thm 2 Lemma 1 &
   Part 1)**:
   - `E[(∑_j ‖L_j v‖^2)^2] ≤ 9 M^2 E[‖L v‖^2]` for all `v : (Fin n → Bool) → ℂ` with `‖v x‖ ≤ M`,
   - `E(f^2) ≤ 16 E(f)` for all `S^1`-valued `f`.
3. **Spectral-Spread FEI, Single-Step Block-Peeling, & Tightened Gate-5 Twin (`#220` Thm 3 +
   `#227` W2-2A & W2-3(1))**:
   - `H_deg(f) ≤ (2 log 2 + log (1 + exp 1)) I(f)` and
     `H_full(f) ≤ (2 log 2 + log (1 + exp 1) + 1) I(f) + I(f) H(w) - E_f[|S| log |S|]`,
   - `wH(f) ≤ (2 log 2 + 3) E(f) + E(f) H(v) - E_f[|S|^2 log |S|]`,
   - Block-Peeling `H(W_{Z^c}) ≤ 2 I_Z + E_z[H_full(f_{z,Z})]`,
     `H_full(f) - H(W_{Z^c}) ≤ ∑_{i ∈ Z} h_2(I_i)`, and `I_Z + E_z[I(f_{z,Z})] = I(f)`.
4. **Real `(A)+(B)+(C)` Lens-8 Universal Harmonic Floor & Exact `AND_n` Quantization (`#219`
   Thm L8-1)**:
   - For every orthogonal matrix `O` (`O * Oᵀ = 1`) satisfying `(A)` with `p T = (O ∅ T)^2` and
     `V = 1 - p ∅ > 0`, `p ∅ ≤ (1/2) ∑_{S≠∅} ∑_{T≠∅, T≠S} p S p T / (p S + p T)`,
     `√(4 - 3 V) ≤ ∑_{S≠∅} √(p S)`, and for `n ≥ 2` with `∀ S ≠ ∅, p S = α`, `2^(2 - 2 n) ≤ α`.
5. **Exact Gated-Parity `g_{r,D}` Spectrum (`#222` Thm 3.1)**:
   - `I(g_{r,D}) = 2^(-r) (r + D)`, `E(g_{r,D}) ≥ 2^(-r) D^2`, and
     `H_full(g_{r,D}) ≤ (4 log 2) I(g_{r,D})`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR28H1

open OMA.S_wpc_entropy_influence_conjecture Matrix

/-! ### Part 0: Core Discrete Fourier, Complex Fourier, Gross LSI, Harper, & Perspective Entropy Toolkit -/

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

private noncomputable def h2 (q : ℝ) : ℝ :=
  Real.negMulLog q + Real.negMulLog (1 - q)

private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

private noncomputable def dr {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (g x - g (fl x i)) ^ 2 / 4

private noncomputable def fhc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℂ :=
  (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)

private noncomputable def Pc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℝ :=
  ‖fhc g S‖ ^ 2

private noncomputable def lc {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n)
    (x : Fin n → Bool) : ℂ :=
  (g x - g (fl x i)) / 2

private noncomputable def mc {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n)
    (x : Fin n → Bool) : ℂ :=
  (g x + g (fl x i)) / 2

private noncomputable def perspEnt {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ i, a i) * ∑ i, Real.negMulLog (a i / ∑ j, a j)

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma fl_invol {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x :=
  fl_invol i x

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

private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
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

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i) := by
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [sq] using sgn_sq (x i)
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := by ext i; simp [Finset.mem_symmDiff]
  have hdisj : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  rw [hsd, Finset.prod_union hdisj, h1, h2]
  calc ((∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i)) *
        ((∏ i ∈ T \ S, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
          ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ T \ S, sgn (x i) := by rw [hsq, mul_one]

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

private lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi]; rw [avg_chi]
  have hiff : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  by_cases h : S = T
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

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

private lemma fh_lap_coord {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (fun x => (g x - g (fl x i)) / 2) S = if i ∈ S then fh g S else 0 := by
  have hchi_fl : ∀ x : Fin n → Bool, chi S (fl x i) = if i ∈ S then -chi S x else chi S x := by
    intro x; by_cases hi : i ∈ S
    · rw [if_pos hi]; unfold chi fl
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    · rw [if_neg hi]; unfold chi fl
      exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
  have hfl_avg : avg (fun x => g (fl x i) * chi S x) = if i ∈ S then -fh g S else fh g S := by
    rw [← avg_flip i (fun x => g (fl x i) * chi S x)]
    simp_rw [fl_fl, hchi_fl]
    by_cases hi : i ∈ S
    · rw [if_pos hi]; simp only [if_pos hi, mul_neg]
      simpa [fh] using avg_const_mul (-1) (fun x => g x * chi S x)
    · rw [if_neg hi]; simp only [if_neg hi]; rfl
  have hlin : fh (fun x => (g x - g (fl x i)) / 2) S =
      (fh g S - avg (fun x => g (fl x i) * chi S x)) / 2 := by
    unfold fh
    rw [show avg (fun x => (g x - g (fl x i)) / 2 * chi S x) =
      (1 / 2 : ℝ) * avg (fun x => g x * chi S x - g (fl x i) * chi S x) by
      rw [← avg_const_mul]; exact congrArg avg (funext fun x => by ring)]
    rw [avg_sub]; ring
  rw [hlin, hfl_avg]; by_cases hi : i ∈ S <;> simp [hi]

private lemma fhc_re {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    (fhc g S).re = fh (fun x => (g x).re) S := by
  unfold fhc fh avg chi
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : (∏ i ∈ S, (sgn (x i) : ℂ)) = ((∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma fhc_im {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    (fhc g S).im = fh (fun x => (g x).im) S := by
  unfold fhc fh avg chi
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : (∏ i ∈ S, (sgn (x i) : ℂ)) = ((∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma Pc_eq_re_im {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    Pc g S = fh (fun x => (g x).re) S ^ 2 + fh (fun x => (g x).im) S ^ 2 := by
  unfold Pc
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, fhc_re, fhc_im]; ring

private lemma parseval_complex {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    ∑ S : Finset (Fin n), Pc g S = avg (fun x => ‖g x‖ ^ 2) := by
  simp_rw [Pc_eq_re_im, Finset.sum_add_distrib, parseval, ← avg_add]
  refine congrArg avg (funext fun x => ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma fhc_lc {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n) (S : Finset (Fin n)) :
    fhc (lc g i) S = if i ∈ S then fhc g S else 0 := by
  apply Complex.ext
  · rw [fhc_re]
    have hre : (fun x => (lc g i x).re) = fun x => ((g x).re - (g (fl x i)).re) / 2 := by
      ext x; simp [lc]
    rw [hre, fh_lap_coord]; by_cases hi : i ∈ S <;> simp [hi, fhc_re]
  · rw [fhc_im]
    have him : (fun x => (lc g i x).im) = fun x => ((g x).im - (g (fl x i)).im) / 2 := by
      ext x; simp [lc]
    rw [him, fh_lap_coord]; by_cases hi : i ∈ S <;> simp [hi, fhc_im]

private lemma fhc_sum_lc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (fun x => ∑ j, lc g j x) S = (S.card : ℂ) * fhc g S := by
  have hlin : fhc (fun x => ∑ j, lc g j x) S = ∑ j : Fin n, fhc (lc g j) S := by
    unfold fhc
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hlin]; simp_rw [fhc_lc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma avg_norm_lc_sq {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n) :
    avg (fun x => ‖lc g i x‖ ^ 2) = ∑ S : Finset (Fin n) with i ∈ S, Pc g S := by
  rw [← parseval_complex (lc g i)]
  have hterm : ∀ S : Finset (Fin n), Pc (lc g i) S = if i ∈ S then Pc g S else 0 := fun S => by
    unfold Pc; rw [fhc_lc]; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hterm, Finset.sum_filter]

private lemma avg_norm_lap_sq {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    avg (fun x => ‖∑ j, lc g j x‖ ^ 2) = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc g S := by
  rw [← parseval_complex (fun x => ∑ j, lc g j x)]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold Pc; rw [fhc_sum_lc, norm_mul, Complex.norm_natCast, mul_pow]

private lemma Pc_ofReal {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    Pc (fun x => (g x : ℂ)) S = fh g S ^ 2 := by
  rw [Pc_eq_re_im]
  have him : fh (fun _ : Fin n → Bool => (0 : ℝ)) S = 0 := by
    unfold fh avg; simp
  simp [him]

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

private lemma negMulLog_mul_pos {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) :
    Real.negMulLog (c * q) = c * Real.negMulLog q + q * Real.negMulLog c := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  · unfold Real.negMulLog; rw [Real.log_mul hc.ne' hq'.ne']; ring

private lemma perspEnt_eq_sum_sub {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    perspEnt a = (∑ i, Real.negMulLog (a i)) - Real.negMulLog (∑ i, a i) := by
  unfold perspEnt
  set S := ∑ i, a i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
  rcases hS.eq_or_lt with hS0 | hSpos
  · have ha0 : ∀ i, a i = 0 := fun i =>
      le_antisymm (hS0 ▸ Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (ha i)
    simp [← hS0, ha0]
  · rw [Finset.mul_sum]
    have hterm : ∀ i, S * Real.negMulLog (a i / S) = Real.negMulLog (a i) + a i * Real.log S := by
      intro i
      rcases (ha i).eq_or_lt with hai0 | haipos
      · rw [← hai0]; simp
      · unfold Real.negMulLog; rw [Real.log_div haipos.ne' hSpos.ne']
        field_simp [hSpos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    change (∑ i, Real.negMulLog (a i)) + S * Real.log S =
      (∑ i, Real.negMulLog (a i)) - Real.negMulLog S
    unfold Real.negMulLog; ring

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

private lemma negMulLog_add_diff_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b) =
      (a + b) * h2 (a / (a + b)) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rcases hab.eq_or_lt with hab0 | habpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, h2]
  · have h1m : 1 - a / (a + b) = b / (a + b) := by field_simp [habpos.ne']; ring
    unfold h2; rw [h1m]
    have hA : (a + b) * Real.negMulLog (a / (a + b)) = Real.negMulLog a + a * Real.log (a + b) := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · unfold Real.negMulLog; rw [Real.log_div hapos.ne' habpos.ne']; field_simp [habpos.ne']; ring
    have hB : (a + b) * Real.negMulLog (b / (a + b)) = Real.negMulLog b + b * Real.log (a + b) := by
      rcases hb.eq_or_lt with rfl | hbpos
      · simp
      · unfold Real.negMulLog; rw [Real.log_div hbpos.ne' habpos.ne']; field_simp [habpos.ne']; ring
    rw [mul_add, hA, hB]; unfold Real.negMulLog; ring

private lemma negMulLog_add_diff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b) := by
  rw [negMulLog_add_diff_eq ha hb]
  have hab : 0 ≤ a + b := add_nonneg ha hb
  rcases hab.eq_or_lt with hab0 | habpos
  · rw [← hab0, zero_mul]
  · exact mul_nonneg habpos.le (h2_nonneg (div_nonneg ha habpos.le) ((div_le_one habpos).mpr (by linarith)))

private lemma persp_h2_jensen {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, (Real.negMulLog (a i) + Real.negMulLog (b i) - Real.negMulLog (a i + b i)) ≤
      Real.negMulLog (∑ i, a i) + Real.negMulLog (∑ i, b i) - Real.negMulLog (∑ i, (a i + b i)) := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  have hAB_eq : ∑ i, (a i + b i) = A + B := Finset.sum_add_distrib
  rw [hAB_eq, negMulLog_add_diff_eq hA hB]
  rcases (add_nonneg hA hB).eq_or_lt with hAB0 | hABpos
  · have hzero : ∀ i, a i = 0 ∧ b i = 0 := fun i => by
      have hle : a i + b i ≤ A + B := by
        rw [← hAB_eq]; exact Finset.single_le_sum (fun j _ => add_nonneg (ha j) (hb j)) (Finset.mem_univ i)
      constructor <;> linarith [ha i, hb i]
    have hlhs : ∑ i, (Real.negMulLog (a i) + Real.negMulLog (b i) - Real.negMulLog (a i + b i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(hzero i).1, (hzero i).2]; simp
    rw [hlhs, ← hAB0, zero_mul]
  · let w : ι → ℝ := fun i => (a i + b i) / (A + B)
    let u : ι → ℝ := fun i => a i / (a i + b i)
    have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (add_nonneg (ha i) (hb i)) hABpos.le
    have hw1 : ∑ i, w i = 1 := by
      dsimp [w]; rw [← Finset.sum_div, hAB_eq, div_self hABpos.ne']
    have hu0 : ∀ i, 0 ≤ u i := fun i => div_nonneg (ha i) (add_nonneg (ha i) (hb i))
    have hu1 : ∀ i, u i ≤ 1 := fun i => by
      dsimp [u]
      rcases (add_nonneg (ha i) (hb i)).eq_or_lt with h0 | hpos
      · rw [← h0, div_zero]; norm_num
      · exact (div_le_one hpos).mpr (by linarith [hb i])
    have hwu : ∑ i, w i * u i = A / (A + B) := by
      have hterm : ∀ i, w i * u i = a i / (A + B) := fun i => by
        dsimp [w, u]
        rcases (add_nonneg (ha i) (hb i)).eq_or_lt with h0 | hpos
        · have hai0 : a i = 0 := by linarith [ha i, hb i]
          rw [hai0]; simp
        · field_simp [hpos.ne', hABpos.ne']
      simp_rw [hterm, ← Finset.sum_div]; rfl
    have hwu1 : ∑ i, w i * (1 - u i) = 1 - A / (A + B) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, hwu]
    have hj1 := jensen_negMulLog w u hw hw1 hu0
    have hj2 := jensen_negMulLog w (fun i => 1 - u i) hw hw1 (fun i => by linarith [hu1 i])
    rw [hwu] at hj1; rw [hwu1] at hj2
    have hsum_h2 : ∑ i, w i * h2 (u i) ≤ h2 (A / (A + B)) := by
      unfold h2; simp_rw [mul_add, Finset.sum_add_distrib]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_h2 hABpos.le
    rw [Finset.mul_sum] at hmul
    have hlhs : ∑ i, (Real.negMulLog (a i) + Real.negMulLog (b i) - Real.negMulLog (a i + b i)) =
        ∑ i, (A + B) * (w i * h2 (u i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [negMulLog_add_diff_eq (ha i) (hb i)]
      dsimp [w, u]; field_simp [hABpos.ne']
    rw [hlhs]; exact hmul

/-! ### Part 0b: Gross LSI & Harper Edge-Isoperimetry -/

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
  have h0 : avg (fun x => di g 0 x ^ 2) =
      avg (fun y => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
    rw [avg_cons]
    have hpt : ∀ (b : Bool) (y : Fin m → Bool),
        di g 0 (Fin.cons b y) = (g (Fin.cons false y) - g (Fin.cons true y)) / 2 := by
      intro b y; unfold di
      have hupd : ∀ c : Bool,
          Function.update (Fin.cons (α := fun _ => Bool) b y) (0 : Fin (m + 1)) c =
            Fin.cons (α := fun _ => Bool) c y := by
        intro c; ext k; refine Fin.cases ?_ ?_ k
        · simp
        · intro j; simp [Fin.succ_ne_zero]
      rw [hupd false, hupd true]
    simp_rw [hpt]; ring
  have hsucc : ∀ j : Fin m, avg (fun x => di g j.succ x ^ 2) =
      (avg (fun y => di (fun z => g (Fin.cons false z)) j y ^ 2) +
       avg (fun y => di (fun z => g (Fin.cons true z)) j y ^ 2)) / 2 := by
    intro j; rw [avg_cons]
    have hpt : ∀ (b : Bool) (y : Fin m → Bool),
        di g j.succ (Fin.cons b y) = di (fun z => g (Fin.cons b z)) j y := by
      intro b y; unfold di
      have hupd : ∀ c : Bool,
          Function.update (Fin.cons (α := fun _ => Bool) b y) j.succ c =
            Fin.cons (α := fun _ => Bool) b (Function.update y j c) := by
        intro c; ext k; refine Fin.cases ?_ ?_ k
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

/-! ### Part 1: Sharpened `log (1 + exp 1)` Degree-Entropy, Multinomial-KL, & `I^{(4)}`-Mixture (`#220` Thm 1) -/

private lemma geom_max_ent {n : ℕ} (q : ℕ → ℝ) (hq0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ q k)
    (hq1 : ∑ k ∈ Finset.Icc 1 n, q k = 1) :
    let μ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * q k
    (1 ≤ μ) ∧ (∑ k ∈ Finset.Icc 1 n, Real.negMulLog (q k) ≤ μ * h2 (1 / μ)) := by
  intro μ
  have hμ1 : 1 ≤ μ := by
    rw [← hq1]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    nlinarith [hq0 k hk]
  refine ⟨hμ1, ?_⟩
  rcases eq_or_lt_of_le hμ1 with hμ_eq1 | hμ_gt1
  · have hq_gt1 : ∀ k ∈ Finset.Icc 1 n, k ≠ 1 → q k = 0 := by
      intro k hk hne
      have hdiff : ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) - 1) * q j = 0 := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hq1]; linarith
      have hnn : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ((j : ℝ) - 1) * q j := fun j hj => by
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        exact mul_nonneg (by linarith) (hq0 j hj)
      have h0 : ((k : ℝ) - 1) * q k = 0 :=
        le_antisymm (hdiff ▸ Finset.single_le_sum hnn hk) (hnn k hk)
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hpos : 0 < (k : ℝ) - 1 := by
        have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
    have hq_sum : ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (q k) = 0 := by
      by_cases h1n : 1 ≤ n
      · have hq1' : q 1 = 1 := by
          rw [← hq1]; symm
          exact Finset.sum_eq_single 1 (fun k hk hne => hq_gt1 k hk hne)
            (fun h => absurd (Finset.mem_Icc.mpr ⟨le_rfl, h1n⟩) h)
        rw [Finset.sum_eq_single 1]
        · rw [hq1']; simp
        · intro k hk hne; rw [hq_gt1 k hk hne]; simp
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, h1n⟩) h
      · have hemp : Finset.Icc 1 n = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp] at hq1; norm_num at hq1
    rw [hq_sum, ← hμ_eq1]; simp [h2]
  · set x := 1 / μ
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := (div_lt_one (by linarith)).mpr hμ_gt1
    have h1mx : 0 < 1 - x := by linarith
    let g : ℕ → ℝ := fun k => x * (1 - x) ^ (k - 1)
    have hg_pos : ∀ k, 0 < g k := fun k => mul_pos hx0 (pow_pos h1mx _)
    have hg_sum : ∑ k ∈ Finset.Icc 1 n, g k ≤ 1 := by
      have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, g k = 1 - (1 - x) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          dsimp [g]; ring
      rw [hgeom n]; linarith [pow_nonneg h1mx.le n]
    have hpt : ∀ k ∈ Finset.Icc 1 n,
        Real.negMulLog (q k) + q k * Real.log (g k) ≤ g k - q k := by
      intro k hk
      rcases (hq0 k hk).eq_or_lt with hq_eq0 | hq_pos
      · rw [← hq_eq0]; simp; exact (hg_pos k).le
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hg_pos k) hq_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
        rw [Real.log_div (hg_pos k).ne' hq_pos.ne'] at hmul
        have hrhs : q k * (g k / q k - 1) = g k - q k := by field_simp [hq_pos.ne']
        unfold Real.negMulLog; linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1] at hsum
    have hlog_g : ∀ k ∈ Finset.Icc 1 n,
        Real.log (g k) = Real.log x + ((k : ℝ) - 1) * Real.log (1 - x) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp [g]; rw [Real.log_mul hx0.ne' (pow_pos h1mx _).ne', Real.log_pow, Nat.cast_sub hk1]
      simp
    have hsum_log : ∑ k ∈ Finset.Icc 1 n, q k * Real.log (g k) =
        Real.log x + (μ - 1) * Real.log (1 - x) := by
      calc ∑ k ∈ Finset.Icc 1 n, q k * Real.log (g k)
          = ∑ k ∈ Finset.Icc 1 n, (q k * Real.log x + ((k : ℝ) * q k - q k) * Real.log (1 - x)) := by
            refine Finset.sum_congr rfl fun k hk => by rw [hlog_g k hk]; ring
        _ = (∑ k ∈ Finset.Icc 1 n, q k) * Real.log x +
              ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * q k) - ∑ k ∈ Finset.Icc 1 n, q k) * Real.log (1 - x) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib]
        _ = Real.log x + (μ - 1) * Real.log (1 - x) := by rw [hq1, one_mul]
    have hμh2 : μ * h2 x = -Real.log x - (μ - 1) * Real.log (1 - x) := by
      unfold h2 Real.negMulLog; dsimp [x]
      have hμne : μ ≠ 0 := by linarith
      field_simp [hμne]; ring
    rw [hsum_log] at hsum; linarith

private lemma x_add_h2_le_log_one_add_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + h2 x ≤ Real.log (1 + Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1e : 0 < 1 + Real.exp 1 := by linarith
  set p := Real.exp 1 / (1 + Real.exp 1)
  have hp0 : 0 < p := div_pos he h1e
  have h1mp : 1 - p = 1 / (1 + Real.exp 1) := by dsimp [p]; field_simp [h1e.ne']; ring
  have h1mp0 : 0 < 1 - p := by rw [h1mp]; positivity
  have hlogp : Real.log p = 1 - Real.log (1 + Real.exp 1) := by
    dsimp [p]; rw [Real.log_div he.ne' h1e.ne', Real.log_exp]
  have hlog1mp : Real.log (1 - p) = -Real.log (1 + Real.exp 1) := by
    rw [h1mp, one_div, Real.log_inv]
  have hterm1 : Real.negMulLog x + x * Real.log p ≤ p - x := by
    rcases hx0.eq_or_lt with rfl | hxpos
    · simp; exact hp0.le
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hp0 hxpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
      rw [Real.log_div hp0.ne' hxpos.ne'] at hmul
      have hr : x * (p / x - 1) = p - x := by field_simp [hxpos.ne']
      unfold Real.negMulLog; linarith
  have hterm2 : Real.negMulLog (1 - x) + (1 - x) * Real.log (1 - p) ≤ (1 - p) - (1 - x) := by
    rcases (show 0 ≤ 1 - x by linarith).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos h1mp0 hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [Real.log_div h1mp0.ne' hpos.ne'] at hmul
      have hr : (1 - x) * ((1 - p) / (1 - x) - 1) = (1 - p) - (1 - x) := by field_simp [hpos.ne']
      unfold Real.negMulLog; linarith
  rw [hlogp] at hterm1; rw [hlog1mp] at hterm2
  unfold h2; linarith

private lemma fact_mul_sum_prod_le_pow {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∀ k : ℕ, ∑ S : Finset (Fin n) with S.card = k,
      (k.factorial : ℝ) * ∏ i ∈ S, w i ≤ (∑ i : Fin n, w i) ^ k := by
  intro k; induction k with
  | zero =>
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.card = 0) = {∅} := by
      ext S; simp
    rw [hfilt]; simp
  | succ k ih =>
    have hstep : ∑ S : Finset (Fin n) with S.card = k + 1,
        ((k + 1).factorial : ℝ) * ∏ i ∈ S, w i =
        ∑ T : Finset (Fin n) with T.card = k,
          ∑ j : Fin n with j ∉ T, w j * ((k.factorial : ℝ) * ∏ i ∈ T, w i) := by
      have hlhs : ∀ S : Finset (Fin n), S.card = k + 1 →
          ((k + 1).factorial : ℝ) * ∏ i ∈ S, w i =
          ∑ j ∈ S, w j * ((k.factorial : ℝ) * ∏ i ∈ S.erase j, w i) := by
        intro S hS
        have hterm : ∀ j ∈ S, w j * ((k.factorial : ℝ) * ∏ i ∈ S.erase j, w i) =
            (k.factorial : ℝ) * ∏ i ∈ S, w i := fun j hj => by
          rw [show w j * ((k.factorial : ℝ) * ∏ i ∈ S.erase j, w i) =
            (k.factorial : ℝ) * (w j * ∏ i ∈ S.erase j, w i) by ring,
            Finset.mul_prod_erase S w hj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS,
          Nat.factorial_succ, Nat.cast_mul]; ring
      calc ∑ S : Finset (Fin n) with S.card = k + 1, ((k + 1).factorial : ℝ) * ∏ i ∈ S, w i
          = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1),
              ∑ j ∈ S, w j * ((k.factorial : ℝ) * ∏ i ∈ S.erase j, w i) :=
            Finset.sum_congr rfl fun S hS => hlhs S (Finset.mem_filter.mp hS).2
        _ = ∑ p ∈ (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k + 1)).sigma (fun S => S),
              w p.2 * ((k.factorial : ℝ) * ∏ i ∈ p.1.erase p.2, w i) := by
            rw [Finset.sum_sigma]
        _ = ∑ q ∈ (Finset.univ.filter (fun T : Finset (Fin n) => T.card = k)).sigma
              (fun T => Finset.univ.filter (fun j : Fin n => j ∉ T)),
              w q.2 * ((k.factorial : ℝ) * ∏ i ∈ q.1, w i) := by
            refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
            · rintro ⟨S, j⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1]; omega, Finset.notMem_erase j S⟩
            · rintro ⟨S₁, j₁⟩ hp₁ ⟨S₂, j₂⟩ hp₂ heq
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              have hj : j₁ = j₂ := by injection heq
              have hS : S₁.erase j₁ = S₂.erase j₂ := by injection heq
              subst hj
              have h1 := congrArg (insert j₁) hS
              rw [Finset.insert_erase hp₁.2, Finset.insert_erase hp₂.2] at h1
              exact Sigma.ext h1 (heq_of_eq rfl)
            · rintro ⟨T, j⟩ hq
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              refine ⟨⟨insert j T, j⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1], Finset.mem_insert_self j T⟩
              · simp [Finset.erase_insert hq.2]
            · intro _ _; rfl
        _ = ∑ T : Finset (Fin n) with T.card = k,
              ∑ j : Fin n with j ∉ T, w j * ((k.factorial : ℝ) * ∏ i ∈ T, w i) := by
            rw [Finset.sum_sigma]
    rw [hstep]
    have hle : ∑ T : Finset (Fin n) with T.card = k,
        ∑ j : Fin n with j ∉ T, w j * ((k.factorial : ℝ) * ∏ i ∈ T, w i) ≤
        ∑ T : Finset (Fin n) with T.card = k,
          (∑ j : Fin n, w j) * ((k.factorial : ℝ) * ∏ i ∈ T, w i) := by
      refine Finset.sum_le_sum fun T _ => ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hw j) ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => hw i)
    rw [← Finset.mul_sum] at hle
    calc _ ≤ (∑ j : Fin n, w j) * ∑ T : Finset (Fin n) with T.card = k,
              (k.factorial : ℝ) * ∏ i ∈ T, w i := hle
      _ ≤ (∑ j : Fin n, w j) * (∑ j : Fin n, w j) ^ k :=
            mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun i _ => hw i)
      _ = (∑ j : Fin n, w j) ^ (k + 1) := by rw [pow_succ']

private lemma sum_J_eq_I {n : ℕ} (f : (Fin n → Bool) → ℂ) :
    (∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, Pc f S) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private theorem thm1_multinom_deg {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : avg (fun x => ‖f x‖ ^ 2) = 1) :
    let p := Pc f
    let I := ∑ S : Finset (Fin n), (S.card : ℝ) * p S
    let J i := ∑ S : Finset (Fin n) with i ∈ S, p S
    let D := ∑ k ∈ Finset.range (n + 1), Real.negMulLog (∑ S : Finset (Fin n) with S.card = k, p S)
    let H := ∑ S : Finset (Fin n), Real.negMulLog (p S)
    let q (S : Finset (Fin n)) :=
      (∑ T : Finset (Fin n) with T.card = S.card, p T) * (S.card.factorial : ℝ) * ∏ i ∈ S, (J i / I)
    let K1 := ∑ S : Finset (Fin n), p S * Real.log (p S / q S)
    D ≤ Real.negMulLog (1 - p ∅) + Real.log (1 + Real.exp 1) * I ∧
    0 ≤ K1 ∧
    H + K1 = D - (∑ S : Finset (Fin n), p S * Real.log (S.card.factorial : ℝ)) + perspEnt J := by
  intro p I J D H q K1
  have hp_nn : ∀ S, 0 ≤ p S := fun S => sq_nonneg _
  have hp_sum : ∑ S : Finset (Fin n), p S = 1 := by
    dsimp [p]; rw [parseval_complex, hf]
  have hI_eq : I = ∑ i : Fin n, J i := (sum_J_eq_I f).symm
  have hJ_nn : ∀ i, 0 ≤ J i := fun i => Finset.sum_nonneg fun S _ => hp_nn S
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn S)
  let W : ℕ → ℝ := fun k => ∑ S : Finset (Fin n) with S.card = k, p S
  have hW_nn : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun S _ => hp_nn S
  have hW0 : W 0 = p ∅ := by
    dsimp [W]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.card = 0) = {∅} := by
      ext S; simp
    rw [hfilt, Finset.sum_singleton]
  have hW_sum : ∑ k ∈ Finset.range (n + 1), W k = 1 := by
    dsimp [W]; rw [← hp_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))]
    intro S _; exact Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S))
  have hWI : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * W k = I := by
    dsimp [W, I]
    have h1 : ∀ k ∈ Finset.range (n + 1), (k : ℝ) * ∑ S : Finset (Fin n) with S.card = k, p S =
        ∑ S : Finset (Fin n) with S.card = k, (S.card : ℝ) * p S := fun k _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S))) _
  have hrange_split : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  -- Part 1a: Degree-Entropy bound
  have hdeg : D ≤ Real.negMulLog (1 - p ∅) + Real.log (1 + Real.exp 1) * I := by
    set V := 1 - p ∅
    have hp0_le1 : p ∅ ≤ 1 := by
      rw [← hp_sum]; exact Finset.single_le_sum (fun S _ => hp_nn S) (Finset.mem_univ ∅)
    have hV_nn : 0 ≤ V := by linarith
    have hV_sum : ∑ k ∈ Finset.Icc 1 n, W k = V := by
      have h := hW_sum; rw [hrange_split, Finset.sum_insert (by simp), hW0] at h; linarith
    have hI_icc : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * W k = I := by
      have h := hWI; rw [hrange_split, Finset.sum_insert (by simp)] at h; simpa using h
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · have hW_zero : ∀ k ∈ Finset.Icc 1 n, W k = 0 := fun k hk =>
        le_antisymm (by rw [hV0, ← hV_sum]; exact Finset.single_le_sum (fun j _ => hW_nn j) hk) (hW_nn k)
      have hD0 : D = 0 := by
        change ∑ k ∈ Finset.range (n + 1), Real.negMulLog (W k) = 0
        rw [hrange_split, Finset.sum_insert (by simp), hW0, show p ∅ = 1 by linarith]
        rw [Finset.sum_eq_zero fun k hk => by rw [hW_zero k hk]; simp]; simp
      rw [hD0, ← hV0]; simp
      exact mul_nonneg (Real.log_nonneg (by linarith [Real.exp_pos 1])) hI_nn
    · let r : ℕ → ℝ := fun k => W k / V
      have hr0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ r k := fun k _ => div_nonneg (hW_nn k) hVpos.le
      have hr1 : ∑ k ∈ Finset.Icc 1 n, r k = 1 := by
        dsimp [r]; rw [← Finset.sum_div, hV_sum, div_self hVpos.ne']
      have hμ_eq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * r k = I / V := by
        dsimp [r]; rw [← hI_icc, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      obtain ⟨hμ1, hgeom⟩ := geom_max_ent r hr0 hr1
      rw [hμ_eq] at hμ1 hgeom
      have hI_pos : 0 < I := by
        have := mul_le_mul_of_nonneg_right hμ1 hVpos.le
        rw [div_mul_cancel₀ _ hVpos.ne'] at this; linarith
      have hD_split : D = Real.negMulLog (1 - V) + Real.negMulLog V +
          V * ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) := by
        change ∑ k ∈ Finset.range (n + 1), Real.negMulLog (W k) = _
        rw [hrange_split, Finset.sum_insert (by simp), hW0, show p ∅ = 1 - V by linarith]
        have hsum_r : ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (W k) =
            Real.negMulLog V + V * ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) := by
          have hterm : ∀ k ∈ Finset.Icc 1 n,
              Real.negMulLog (W k) = V * Real.negMulLog (r k) + r k * Real.negMulLog V := fun k hk => by
            rw [← negMulLog_mul_pos hVpos (hr0 k hk)]
            dsimp [r]; rw [mul_div_cancel₀ _ hVpos.ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hr1, one_mul]; ring
        rw [hsum_r]; ring
      have h1mV : Real.negMulLog (1 - V) ≤ V := by
        have := negMulLog_le_one_sub (show 0 ≤ 1 - V by linarith [hp_nn ∅])
        linarith
      have hVgeom : V * ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) ≤ I * h2 (V / I) := by
        have hmul := mul_le_mul_of_nonneg_left hgeom hVpos.le
        rw [one_div_div] at hmul
        have heq : V * (I / V * h2 (V / I)) = I * h2 (V / I) := by field_simp [hVpos.ne']
        linarith
      have hxh2 : V / I + h2 (V / I) ≤ Real.log (1 + Real.exp 1) :=
        x_add_h2_le_log_one_add_exp (div_nonneg hVpos.le hI_pos.le)
          ((div_le_one hI_pos).mpr (by have := (one_le_div hVpos).mp hμ1; linarith))
      have hImul := mul_le_mul_of_nonneg_left hxh2 hI_pos.le
      have hVI : I * (V / I + h2 (V / I)) = V + I * h2 (V / I) := by field_simp [hI_pos.ne']
      linarith
  -- Part 1b: Nonnegativity of K1 (Gibbs inequality for sub-probability q)
  have hq_nn : ∀ S, 0 ≤ q S := fun S =>
    mul_nonneg (mul_nonneg (hW_nn S.card) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun i _ => div_nonneg (hJ_nn i) hI_nn)
  have hq_sum_le1 : ∑ S : Finset (Fin n), q S ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))]
    rw [← hW_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpull : ∑ S : Finset (Fin n) with S.card = k, q S =
        W k * ∑ S : Finset (Fin n) with S.card = k,
          (k.factorial : ℝ) * ∏ i ∈ S, (J i / I) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
      have hk : S.card = k := (Finset.mem_filter.mp hS).2
      dsimp [q, W]; rw [hk]; ring
    rw [hpull]
    have hfact := fact_mul_sum_prod_le_pow (fun i => J i / I) (fun i => div_nonneg (hJ_nn i) hI_nn) k
    have hwsum : ∑ i : Fin n, J i / I ≤ 1 := by
      rw [← Finset.sum_div, ← hI_eq]
      rcases hI_nn.eq_or_lt with hI0 | hIpos
      · rw [← hI0, div_zero]; norm_num
      · rw [div_self hIpos.ne']
    have hpow : (∑ i : Fin n, J i / I) ^ k ≤ 1 :=
      pow_le_one₀ (Finset.sum_nonneg fun i _ => div_nonneg (hJ_nn i) hI_nn) hwsum
    calc W k * ∑ S : Finset (Fin n) with S.card = k, (k.factorial : ℝ) * ∏ i ∈ S, (J i / I)
        ≤ W k * 1 := mul_le_mul_of_nonneg_left (le_trans hfact hpow) (hW_nn k)
      _ = W k := mul_one _
  have hq_pos_of_p_pos : ∀ S, 0 < p S → 0 < q S := by
    intro S hpS
    have hWS : 0 < W S.card := lt_of_lt_of_le hpS
      (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩))
    have hfact_pos : (0 : ℝ) < (S.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos S.card
    dsimp [q]; refine mul_pos (mul_pos hWS hfact_pos) ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · have hIpos : 0 < I := by
        have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hle : (S.card : ℝ) * p S ≤ I :=
          Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T)) (Finset.mem_univ S)
        nlinarith
      refine Finset.prod_pos fun i hi => div_pos ?_ hIpos
      exact lt_of_lt_of_le hpS
        (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩))
  have hK1_nn : 0 ≤ K1 := by
    have hpt : ∀ S : Finset (Fin n), p S - q S ≤ p S * Real.log (p S / q S) := by
      intro S
      rcases (hp_nn S).eq_or_lt with hp0 | hppos
      · rw [← hp0]; simp; exact hq_nn S
      · have hqpos := hq_pos_of_p_pos S hppos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
        have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
        have hinv : Real.log (q S / p S) = -Real.log (p S / q S) := by
          rw [Real.log_div hqpos.ne' hppos.ne', Real.log_div hppos.ne' hqpos.ne']; ring
        have hrhs : p S * (q S / p S - 1) = q S - p S := by field_simp [hppos.ne']
        rw [hinv, hrhs] at hmul; linarith
    have hsum := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hpt S
    rw [Finset.sum_sub_distrib, hp_sum] at hsum
    linarith
  -- Part 1c: Exact Multinomial-KL Identity
  have hid : H + K1 = D - (∑ S : Finset (Fin n), p S * Real.log (S.card.factorial : ℝ)) + perspEnt J := by
    have hterm : ∀ S : Finset (Fin n),
        Real.negMulLog (p S) + p S * Real.log (p S / q S) =
          -(p S * Real.log (W S.card)) - p S * Real.log (S.card.factorial : ℝ) -
            ∑ i ∈ S, p S * Real.log (J i / I) := by
      intro S
      rcases (hp_nn S).eq_or_lt with hp0 | hppos
      · rw [← hp0]; simp
      · have hqpos := hq_pos_of_p_pos S hppos
        have hWS : 0 < W S.card := lt_of_lt_of_le hppos
          (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩))
        have hfact : (0 : ℝ) < (S.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos S.card
        have hprod_pos : 0 < ∏ i ∈ S, (J i / I) := by
          by_cases hS : S = ∅
          · subst hS; simp
          · have hIpos : 0 < I := by
              have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
                exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
              have hle : (S.card : ℝ) * p S ≤ I :=
                Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T)) (Finset.mem_univ S)
              nlinarith
            exact Finset.prod_pos fun i hi => div_pos (lt_of_lt_of_le hppos
              (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩))) hIpos
        have hlog_prod : Real.log (∏ i ∈ S, (J i / I)) = ∑ i ∈ S, Real.log (J i / I) := by
          refine Real.log_prod fun i hi => ?_
          have hIpos : 0 < I := by
            have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast Finset.one_le_card.mpr ⟨i, hi⟩
            have hle : (S.card : ℝ) * p S ≤ I :=
              Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T)) (Finset.mem_univ S)
            nlinarith
          exact (div_pos (lt_of_lt_of_le hppos
            (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩))) hIpos).ne'
        have hlogq : Real.log (q S) = Real.log (W S.card) + Real.log (S.card.factorial : ℝ) +
            ∑ i ∈ S, Real.log (J i / I) := by
          dsimp [q]
          rw [Real.log_mul (mul_pos hWS hfact).ne' hprod_pos.ne',
            Real.log_mul hWS.ne' hfact.ne', hlog_prod]
        rw [Real.log_div hppos.ne' hqpos.ne', hlogq, mul_sub, mul_add, mul_add, Finset.mul_sum]
        unfold Real.negMulLog; ring
    have hsum : H + K1 =
        (∑ S : Finset (Fin n), -(p S * Real.log (W S.card))) -
        (∑ S : Finset (Fin n), p S * Real.log (S.card.factorial : ℝ)) -
        (∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (J i / I)) := by
      dsimp [H, K1]; rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun S _ => hterm S,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hD_eq : ∑ S : Finset (Fin n), -(p S * Real.log (W S.card)) = D := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
        (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))]
      dsimp [D]; refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          -(p S * Real.log (W S.card)) = -(p S * Real.log (W k)) := fun S hS => by
        rw [(Finset.mem_filter.mp hS).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ← Finset.sum_mul]
      unfold Real.negMulLog; dsimp [W]; ring
    have hG_eq : -(∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (J i / I)) = perspEnt J := by
      have hswap : ∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (J i / I) =
          ∑ i : Fin n, J i * Real.log (J i / I) := by
        have h1 : ∀ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (J i / I) =
            ∑ i : Fin n, if i ∈ S then p S * Real.log (J i / I) else 0 := fun S => by
          rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [J]; rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      rw [hswap, ← Finset.sum_neg_distrib]
      unfold perspEnt; rw [← hI_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hI_nn.eq_or_lt with hI0 | hIpos
      · have hJi0 : J i = 0 :=
          le_antisymm (by rw [hI0, hI_eq]; exact Finset.single_le_sum (fun j _ => hJ_nn j) (Finset.mem_univ i)) (hJ_nn i)
        rw [← hI0, hJi0]; simp
      · unfold Real.negMulLog; field_simp [hIpos.ne']
    rw [hsum, hD_eq]; linarith
  exact ⟨hdeg, hK1_nn, hid⟩

private lemma coord_s1_split {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) (i : Fin n) :
    avg (fun x => ‖lc f i x‖ ^ 2) =
      avg (fun x => ‖lc (f ^ 2) i x‖ ^ 2) / 4 + avg (fun x => ‖lc f i x‖ ^ 4) := by
  have hpt : ∀ x : Fin n → Bool,
      ‖lc f i x‖ ^ 2 = ‖lc (f ^ 2) i x‖ ^ 2 / 4 + ‖lc f i x‖ ^ 4 := fun x => by
    unfold lc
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
  rw [show avg (fun x => ‖lc (f ^ 2) i x‖ ^ 2) / 4 =
    (1 / 4 : ℝ) * avg (fun x => ‖lc (f ^ 2) i x‖ ^ 2) by ring,
    ← avg_const_mul, ← avg_add]
  exact congrArg avg (funext fun x => by rw [hpt x]; ring)

private theorem thm1_i4_mixture {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    let J (g : (Fin n → Bool) → ℂ) i := ∑ S : Finset (Fin n) with i ∈ S, Pc g S
    let m i := avg (fun x => ‖lc f i x‖ ^ 4)
    let I := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
    perspEnt m ≤ perspEnt (J f) - perspEnt (J (f ^ 2)) / 4 ∧
    perspEnt (J f) - perspEnt (J (f ^ 2)) / 4 ≤ perspEnt m + I * h2 ((∑ i, m i) / I) := by
  intro J m I
  let a : Fin n → ℝ := m
  let b : Fin n → ℝ := fun i => J (f ^ 2) i / 4
  have ha : ∀ i, 0 ≤ a i := fun i => avg_nonneg fun x => by positivity
  have hb : ∀ i, 0 ≤ b i := fun i => div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (by norm_num)
  have hab_eq : ∀ i, a i + b i = J f i := fun i => by
    dsimp [a, b, m, J]
    rw [← avg_norm_lc_sq f i, ← avg_norm_lc_sq (f ^ 2) i, coord_s1_split f hf i]; ring
  have hsum_ab : ∑ i, (a i + b i) = I := by
    simp_rw [hab_eq]; exact sum_J_eq_I f
  have hGb : perspEnt b = perspEnt (J (f ^ 2)) / 4 := by
    unfold perspEnt; dsimp [b]
    rw [← Finset.sum_div]
    have hdiv : ∀ i, J (f ^ 2) i / 4 / ((∑ j, J (f ^ 2) j) / 4) = J (f ^ 2) i / ∑ j, J (f ^ 2) j :=
      fun i => div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0) _ _
    simp_rw [hdiv]; ring
  have hdiff_eq : perspEnt (J f) - perspEnt (J (f ^ 2)) / 4 - perspEnt m =
      (Real.negMulLog (∑ i, a i) + Real.negMulLog (∑ i, b i) - Real.negMulLog (∑ i, (a i + b i))) -
      ∑ i, (Real.negMulLog (a i) + Real.negMulLog (b i) - Real.negMulLog (a i + b i)) := by
    rw [← hGb, show J f = fun i => a i + b i from funext fun i => (hab_eq i).symm]
    rw [perspEnt_eq_sum_sub (fun i => a i + b i) (fun i => add_nonneg (ha i) (hb i)),
      perspEnt_eq_sum_sub a ha, perspEnt_eq_sum_sub b hb]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hlo : 0 ≤ perspEnt (J f) - perspEnt (J (f ^ 2)) / 4 - perspEnt m := by
    rw [hdiff_eq]; linarith [persp_h2_jensen a b ha hb]
  have hhi : perspEnt (J f) - perspEnt (J (f ^ 2)) / 4 - perspEnt m ≤
      I * h2 ((∑ i, m i) / I) := by
    rw [hdiff_eq]
    have hsum_nn : 0 ≤ ∑ i, (Real.negMulLog (a i) + Real.negMulLog (b i) - Real.negMulLog (a i + b i)) :=
      Finset.sum_nonneg fun i _ => negMulLog_add_diff_nonneg (ha i) (hb i)
    have hA_nn : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
    have hB_nn : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
    have htop : Real.negMulLog (∑ i, a i) + Real.negMulLog (∑ i, b i) - Real.negMulLog (∑ i, (a i + b i)) =
        I * h2 ((∑ i, m i) / I) := by
      rw [Finset.sum_add_distrib, negMulLog_add_diff_eq hA_nn hB_nn, ← Finset.sum_add_distrib, hsum_ab]
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Sharp `S^1` Energy Squaring & Discrete Gradient `L^4` Inequality (`#220` Thm 2) -/

private theorem thm2_s1_energy_sq {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (f ^ 2) S ≤
      16 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc f S := by
  rw [← avg_norm_lap_sq (f ^ 2), ← avg_norm_lap_sq f, ← avg_const_mul]
  refine avg_mono fun x => ?_
  have hcdc : ∑ j : Fin n, lc (f ^ 2) j x =
      2 * f x * (∑ j : Fin n, lc f j x) - 2 * ∑ j : Fin n, (lc f j x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold lc; rw [Pi.pow_apply, Pi.pow_apply]; ring
  have hre_id : ∀ j : Fin n, ‖lc f j x‖ ^ 2 = ((starRingEnd ℂ (f x)) * lc f j x).re := fun j => by
    unfold lc
    set a := f x; set b := f (fl x j)
    have ha : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, hf x]; norm_num
    have hb : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hf (fl x j)]; norm_num
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im] at ha hb ⊢
    norm_num; linarith
  have hsq_sum_le : ‖∑ j : Fin n, (lc f j x) ^ 2‖ ≤ ‖∑ j : Fin n, lc f j x‖ := by
    calc ‖∑ j : Fin n, (lc f j x) ^ 2‖
        ≤ ∑ j : Fin n, ‖(lc f j x) ^ 2‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖lc f j x‖ ^ 2 := Finset.sum_congr rfl fun j _ => norm_pow _ 2
      _ = ∑ j : Fin n, ((starRingEnd ℂ (f x)) * lc f j x).re := Finset.sum_congr rfl fun j _ => hre_id j
      _ = ((starRingEnd ℂ (f x)) * ∑ j : Fin n, lc f j x).re := by
            rw [Finset.mul_sum, Complex.re_sum]
      _ ≤ ‖(starRingEnd ℂ (f x)) * ∑ j : Fin n, lc f j x‖ := Complex.re_le_norm _
      _ = ‖∑ j : Fin n, lc f j x‖ := by rw [norm_mul, Complex.norm_conj, hf x, one_mul]
  have hnorm_le : ‖∑ j : Fin n, lc (f ^ 2) j x‖ ≤ 4 * ‖∑ j : Fin n, lc f j x‖ := by
    rw [hcdc]
    calc ‖2 * f x * (∑ j : Fin n, lc f j x) - 2 * ∑ j : Fin n, (lc f j x) ^ 2‖
        ≤ ‖2 * f x * (∑ j : Fin n, lc f j x)‖ + ‖2 * ∑ j : Fin n, (lc f j x) ^ 2‖ :=
          norm_sub_le _ _
      _ = 2 * ‖∑ j : Fin n, lc f j x‖ + 2 * ‖∑ j : Fin n, (lc f j x) ^ 2‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hf x, mul_one]
      _ ≤ 2 * ‖∑ j : Fin n, lc f j x‖ + 2 * ‖∑ j : Fin n, lc f j x‖ := by linarith
      _ = 4 * ‖∑ j : Fin n, lc f j x‖ := by ring
  nlinarith [norm_nonneg (∑ j : Fin n, lc (f ^ 2) j x), norm_nonneg (∑ j : Fin n, lc f j x)]

private lemma avg_real_lap_symm {n : ℕ} (p q : (Fin n → Bool) → ℝ) (j : Fin n) :
    avg (fun x => p x * ((q x - q (fl x j)) / 2)) =
      avg (fun x => ((p x - p (fl x j)) / 2) * ((q x - q (fl x j)) / 2)) := by
  have h1 := avg_flip j (fun x => p x * ((q x - q (fl x j)) / 2))
  simp_rw [fl_fl] at h1
  have hadd : avg (fun x => p x * ((q x - q (fl x j)) / 2)) +
      avg (fun x => p (fl x j) * ((q (fl x j) - q x) / 2)) =
      2 * avg (fun x => ((p x - p (fl x j)) / 2) * ((q x - q (fl x j)) / 2)) := by
    rw [← avg_add, ← avg_const_mul]
    exact congrArg avg (funext fun x => by ring)
  linarith

private theorem thm2_grad_l4 {n : ℕ} (v : (Fin n → Bool) → ℂ) (M : ℝ) (hv : ∀ x, ‖v x‖ ≤ M) :
    avg (fun x => (∑ j : Fin n, ‖lc v j x‖ ^ 2) ^ 2) ≤
      9 * M ^ 2 * avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (v (fun _ => false))) (hv (fun _ => false))
  let g : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin n, ‖lc v j x‖ ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  let nv : (Fin n → Bool) → ℝ := fun x => ‖v x‖ ^ 2
  -- Pointwise identity: ‖lc v j x‖^2 = Re(conj(v x) * lc v j x) - (1/2) * ((nv x - nv (fl x j)) / 2)
  have hpt_j : ∀ x j, ‖lc v j x‖ ^ 2 =
      ((starRingEnd ℂ (v x)) * lc v j x).re - (1 / 2 : ℝ) * ((nv x - nv (fl x j)) / 2) := by
    intro x j; unfold lc; dsimp [nv]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    norm_num; ring
  have hg_id : ∀ x, g x =
      ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re -
        (1 / 2 : ℝ) * ∑ j : Fin n, ((nv x - nv (fl x j)) / 2) := by
    intro x; dsimp [g]; simp_rw [hpt_j x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.mul_sum, Complex.re_sum]
  have havg_g2 : avg (fun x => g x ^ 2) =
      avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) -
        (1 / 2 : ℝ) * ∑ j : Fin n,
          avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) := by
    have h1 : avg (fun x => g x ^ 2) =
        avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) -
          (1 / 2 : ℝ) * avg (fun x => ∑ j : Fin n, g x * ((nv x - nv (fl x j)) / 2)) := by
      rw [← avg_const_mul, ← avg_sub]
      refine congrArg avg (funext fun x => ?_)
      calc g x ^ 2 = g x * (((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re -
              (1 / 2 : ℝ) * ∑ j : Fin n, ((nv x - nv (fl x j)) / 2)) := by rw [sq, ← hg_id x]
        _ = g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re -
              (1 / 2 : ℝ) * ∑ j : Fin n, g x * ((nv x - nv (fl x j)) / 2) := by
            rw [mul_sub, mul_left_comm]; congr 2; exact Finset.mul_sum _ _ _
    rw [h1, avg_sum]
    congr 2; refine Finset.sum_congr rfl fun j _ => avg_real_lap_symm g nv j
  -- Term 1 bound: ≤ M * sqrt(avg(g^2)) * sqrt(avg(‖Lv‖^2))
  have hterm1 : avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) ≤
      M * Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
    have hle : avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) ≤
        M * avg (fun x => g x * ‖∑ j : Fin n, lc v j x‖) := by
      rw [← avg_const_mul]; refine avg_mono fun x => ?_
      have hre : ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re ≤ M * ‖∑ j : Fin n, lc v j x‖ := by
        calc ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re
            ≤ ‖(starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x‖ := Complex.re_le_norm _
          _ = ‖v x‖ * ‖∑ j : Fin n, lc v j x‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ M * ‖∑ j : Fin n, lc v j x‖ := mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _)
      have := mul_le_mul_of_nonneg_left hre (hg_nn x); linarith
    have hcs := avg_mul_le_sqrt_mul_sqrt g (fun x => ‖∑ j : Fin n, lc v j x‖)
    have hmul := mul_le_mul_of_nonneg_left hcs hM
    linarith
  -- Helper identity for discrete difference of ‖w‖^2
  have hdiff_norm_sq : ∀ (w : (Fin n → Bool) → ℂ) (j : Fin n) (x : Fin n → Bool),
      |(‖w x‖ ^ 2 - ‖w (fl x j)‖ ^ 2) / 2| ≤ 2 * ‖mc w j x‖ * ‖lc w j x‖ := by
    intro w j x
    have hid : (‖w x‖ ^ 2 - ‖w (fl x j)‖ ^ 2) / 2 =
        2 * ((starRingEnd ℂ (mc w j x)) * lc w j x).re := by
      unfold mc lc
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      norm_num; ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |((starRingEnd ℂ (mc w j x)) * lc w j x).re| ≤ ‖mc w j x‖ * ‖lc w j x‖ := by
      calc |((starRingEnd ℂ (mc w j x)) * lc w j x).re|
          ≤ ‖(starRingEnd ℂ (mc w j x)) * lc w j x‖ := Complex.abs_re_le_norm _
        _ = ‖mc w j x‖ * ‖lc w j x‖ := by rw [norm_mul, Complex.norm_conj]
    linarith
  have hnv_bd : ∀ j x, |(nv x - nv (fl x j)) / 2| ≤ 2 * M * ‖lc v j x‖ := fun j x => by
    have h1 := hdiff_norm_sq v j x
    have hm : ‖mc v j x‖ ≤ M := by
      unfold mc; rw [norm_div, Complex.norm_ofNat]
      have := norm_add_le (v x) (v (fl x j))
      linarith [hv x, hv (fl x j)]
    have h2 : 2 * ‖mc v j x‖ * ‖lc v j x‖ ≤ 2 * M * ‖lc v j x‖ := by
      nlinarith [norm_nonneg (lc v j x)]
    exact le_trans h1 h2
  have hg_diff_bd : ∀ j x, |(g x - g (fl x j)) / 2| ≤
      ∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc v k) j x‖ * ‖lc (lc v k) j x‖ := by
    intro j x
    have hsub : (g x - g (fl x j)) / 2 =
        ∑ k ∈ Finset.univ.erase j, (‖lc v k x‖ ^ 2 - ‖lc v k (fl x j)‖ ^ 2) / 2 := by
      dsimp [g]; rw [← Finset.sum_sub_distrib, Finset.sum_div]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hself : ‖lc v j (fl x j)‖ = ‖lc v j x‖ := by
        unfold lc; rw [fl_fl, show (v (fl x j) - v x) / 2 = -((v x - v (fl x j)) / 2) by ring, norm_neg]
      rw [hself]; simp
    rw [hsub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hdiff_norm_sq (lc v k) j x)
  -- Term 2 bound via Cauchy-Schwarz over (x, j, k ≠ j)
  have hterm2 : -(1 / 2 : ℝ) * ∑ j : Fin n,
        avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
      2 * M * Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
    let S_idx : Finset ((Fin n → Bool) × Fin n × Fin n) :=
      Finset.univ.filter fun p => p.2.2 ≠ p.2.1
    let aF : (Fin n → Bool) × Fin n × Fin n → ℝ :=
      fun p => ‖lc v p.2.1 p.1‖ * ‖mc (lc v p.2.2) p.2.1 p.1‖
    let bF : (Fin n → Bool) × Fin n × Fin n → ℝ :=
      fun p => ‖lc (lc v p.2.2) p.2.1 p.1‖
    have hstep1 : -(1 / 2 : ℝ) * ∑ j : Fin n,
          avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
        2 * M * ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p) := by
      have hle_j : ∀ j : Fin n,
          -avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
          4 * M * avg (fun x => ∑ k ∈ Finset.univ.erase j,
            (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖) := by
        intro j
        rw [show -avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) =
          avg (fun x => -(((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2))) by
          simpa using (avg_const_mul (-1) _).symm]
        rw [← avg_const_mul]
        refine avg_mono fun x => ?_
        have h1 : -(((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
            |(g x - g (fl x j)) / 2| * |(nv x - nv (fl x j)) / 2| := by
          rw [← abs_mul]; exact neg_le_abs _
        have h2 : |(g x - g (fl x j)) / 2| * |(nv x - nv (fl x j)) / 2| ≤
            (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc v k) j x‖ * ‖lc (lc v k) j x‖) *
              (2 * M * ‖lc v j x‖) :=
          mul_le_mul (hg_diff_bd j x) (hnv_bd j x) (abs_nonneg _)
            (Finset.sum_nonneg fun k _ => by positivity)
        have h3 : (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc v k) j x‖ * ‖lc (lc v k) j x‖) *
              (2 * M * ‖lc v j x‖) =
            4 * M * ∑ k ∈ Finset.univ.erase j,
              (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle_j j
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum_j
      have hrewrite : ∑ j : Fin n, avg (fun x => ∑ k ∈ Finset.univ.erase j,
            (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖) =
          (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p := by
        unfold avg; rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        have hprod : ∑ p ∈ S_idx, aF p * bF p =
            ∑ x : Fin n → Bool, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
              (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖ := by
          dsimp [S_idx, aF, bF]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext k; simp) fun k _ => rfl
        rw [hprod]
      rw [hrewrite] at hsum_j; linarith
    have hcs : ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p) ^ 2 ≤
        ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2) * ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S_idx aF bF
      rw [mul_pow, show ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2) * ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2) =
        ((2 : ℝ)⁻¹ ^ n) ^ 2 * ((∑ p ∈ S_idx, aF p ^ 2) * ∑ p ∈ S_idx, bF p ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    -- Bound Factor 1: (2⁻¹^n * ∑ aF^2) ≤ avg (g^2)
    have hfac1 : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2 ≤ avg (fun x => g x ^ 2) := by
      have hre : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2 =
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2) := by
        dsimp [S_idx, aF]; unfold avg; simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        have hif : ∀ k : Fin n,
            (∑ x : Fin n → Bool, if k ≠ j then (‖lc v j x‖ * ‖mc (lc v k) j x‖) ^ 2 else 0) =
            if k ≠ j then ∑ x : Fin n → Bool, ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2 else 0 := fun k => by
          by_cases hkj : k ≠ j
          · rw [if_pos hkj]; simp only [if_pos hkj, mul_pow]
          · rw [if_neg hkj]; simp [hkj]
        simp_rw [hif, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
      rw [hre]
      have hjk : ∀ j k : Fin n,
          avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2) ≤
          avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) := fun j k => by
        have hpara : ∀ x, ‖mc (lc v k) j x‖ ^ 2 ≤ (‖lc v k x‖ ^ 2 + ‖lc v k (fl x j)‖ ^ 2) / 2 := fun x => by
          unfold mc; rw [norm_div, Complex.norm_ofNat, div_pow]
          have h := norm_add_le (lc v k x) (lc v k (fl x j))
          have h1 : (‖lc v k x‖ + ‖lc v k (fl x j)‖) ^ 2 ≤ 2 * (‖lc v k x‖ ^ 2 + ‖lc v k (fl x j)‖ ^ 2) := by
            nlinarith [sq_nonneg (‖lc v k x‖ - ‖lc v k (fl x j)‖)]
          have h2 : ‖lc v k x + lc v k (fl x j)‖ ^ 2 ≤ (‖lc v k x‖ + ‖lc v k (fl x j)‖) ^ 2 := by
            nlinarith [norm_nonneg (lc v k x + lc v k (fl x j))]
          linarith
        have hsym : avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) =
            avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) := by
          rw [← avg_flip j (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2)]
          refine congrArg avg (funext fun x => ?_)
          rw [fl_fl]
          have hself : ‖lc v j (fl x j)‖ = ‖lc v j x‖ := by
            unfold lc; rw [fl_fl, show (v (fl x j) - v x) / 2 = -((v x - v (fl x j)) / 2) by ring, norm_neg]
          rw [hself]
        calc avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2)
            ≤ avg (fun x => (‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2 + ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) / 2) := by
              refine avg_mono fun x => ?_
              have := mul_le_mul_of_nonneg_left (hpara x) (sq_nonneg ‖lc v j x‖); linarith
          _ = (avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) +
               avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2)) / 2 := by
              rw [show avg (fun x => (‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2 + ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) / 2) =
                (1 / 2 : ℝ) * avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2 + ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) by
                rw [← avg_const_mul]; exact congrArg avg (funext fun x => by ring), avg_add]; ring
          _ = avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) := by rw [hsym]; ring
      calc ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2)
          ≤ ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hjk j k
        _ ≤ ∑ j : Fin n, ∑ k : Fin n, avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun k _ _ => avg_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ = avg (fun x => g x ^ 2) := by
            simp_rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
            dsimp [g]; rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    -- Bound Factor 2: (2⁻¹^n * ∑ bF^2) ≤ avg (‖Lv‖^2)
    have hfac2 : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2 ≤ avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) := by
      have hre : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2 =
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, avg (fun x => ‖lc (lc v k) j x‖ ^ 2) := by
        dsimp [S_idx, bF]; unfold avg; simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        have hif : ∀ k : Fin n,
            (∑ x : Fin n → Bool, if k ≠ j then ‖lc (lc v k) j x‖ ^ 2 else 0) =
            if k ≠ j then ∑ x : Fin n → Bool, ‖lc (lc v k) j x‖ ^ 2 else 0 := fun k => by
          by_cases hkj : k ≠ j <;> simp [hkj]
        simp_rw [hif, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
      rw [hre, avg_norm_lap_sq]
      have hjk : ∀ j k : Fin n, avg (fun x => ‖lc (lc v k) j x‖ ^ 2) =
          ∑ S : Finset (Fin n), if j ∈ S ∧ k ∈ S then Pc v S else 0 := fun j k => by
        rw [avg_norm_lc_sq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold Pc; rw [fhc_lc]
        by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [hj, hk]
      simp_rw [hjk]
      calc ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, ∑ S : Finset (Fin n), (if j ∈ S ∧ k ∈ S then Pc v S else 0)
          ≤ ∑ j : Fin n, ∑ k : Fin n, ∑ S : Finset (Fin n), (if j ∈ S ∧ k ∈ S then Pc v S else 0) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun k _ _ => Finset.sum_nonneg fun S _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
        _ = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc v S := by
            have hsw : ∀ j : Fin n,
                ∑ k : Fin n, ∑ S : Finset (Fin n), (if j ∈ S ∧ k ∈ S then Pc v S else 0) =
                ∑ S : Finset (Fin n), ∑ k : Fin n, (if j ∈ S ∧ k ∈ S then Pc v S else 0) :=
              fun j => Finset.sum_comm
            simp_rw [hsw]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            have hinner : ∀ j : Fin n,
                ∑ k : Fin n, (if j ∈ S ∧ k ∈ S then Pc v S else 0) =
                if j ∈ S then (S.card : ℝ) * Pc v S else 0 := fun j => by
              by_cases hj : j ∈ S
              · rw [if_pos hj]; simp only [hj, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                congr 1; simp
              · rw [if_neg hj]; simp [hj]
            simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [show (Finset.univ.filter fun j : Fin n => j ∈ S).card = S.card by simp]; ring
    have hA_nn : 0 ≤ (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)
    have hB_nn : 0 ≤ (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)
    have hprod_le : ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p) ^ 2 ≤
        avg (fun x => g x ^ 2) * avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) :=
      le_trans hcs (mul_le_mul hfac1 hfac2 hB_nn (avg_nonneg fun _ => sq_nonneg _))
    have hsqrt_le : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p ≤
        Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
      have hsq : (Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2))) ^ 2 =
          avg (fun x => g x ^ 2) * avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
      have hrhs_nn : 0 ≤ Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : 0 ≤ 2 * M)
    linarith
  have hcomb : avg (fun x => g x ^ 2) ≤
      3 * M * Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
    linarith
  set X := avg (fun x => g x ^ 2)
  set Y := avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)
  have hX : 0 ≤ X := avg_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ Y := avg_nonneg fun _ => sq_nonneg _
  rcases hX.eq_or_lt with hX0 | hXpos
  · rw [← hX0]; positivity
  · have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have hdiv : Real.sqrt X ≤ 3 * M * Real.sqrt Y := by
      nlinarith [Real.mul_self_sqrt hX]
    have hsq : X ≤ (3 * M * Real.sqrt Y) ^ 2 := by
      rw [← Real.sq_sqrt hX]
      nlinarith [Real.sqrt_nonneg X, Real.sqrt_nonneg Y]
    rw [mul_pow, mul_pow, Real.sq_sqrt hY] at hsq; linarith

/-! ### Part 3: Spectral-Spread FEI, Tightened Gate-5 Twin, & Block-Peeling (`#220` Thm 3 + `#227`) -/

private lemma stirling_lower : ∀ k : ℕ, (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log (k.factorial : ℝ) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      set n := m + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hmul
      have hrhs : (n : ℝ) * (((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1) = 1 := by
        push_cast; field_simp [hn_pos.ne']; ring
      have hfact : Real.log ((n + 1).factorial : ℝ) =
          Real.log ((n + 1 : ℕ) : ℝ) + Real.log (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul hn1_pos.ne' (by exact_mod_cast (Nat.factorial_pos n).ne')]
      rw [hfact]; push_cast at hmul hrhs ⊢; linarith

private lemma negMulLog_var_bool_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Real.negMulLog (1 - fh (sgn ∘ f) ∅ ^ 2) ≤
      (2 * Real.log 2) * ∑ S : Finset (Fin n), (S.card : ℝ) * fh (sgn ∘ f) S ^ 2 := by
  have haux : ∀ g : (Fin n → Bool) → Bool,
      avg (fun x => if g x then (1 : ℝ) else 0) ≤ 1 / 2 →
      Real.negMulLog (1 - fh (sgn ∘ g) ∅ ^ 2) ≤
        (2 * Real.log 2) * ∑ S : Finset (Fin n), (S.card : ℝ) * fh (sgn ∘ g) S ^ 2 := by
    intro g hμ_le
    set μ := avg (fun x => if g x then (1 : ℝ) else 0)
    have hμ0 : 0 ≤ μ := avg_nonneg fun x => by split_ifs <;> norm_num
    have hfh0 : fh (sgn ∘ g) ∅ = 1 - 2 * μ := by
      unfold fh chi; simp only [Finset.prod_empty, mul_one]
      have hpt : ∀ x, (sgn ∘ g) x = 1 - 2 * (if g x then (1 : ℝ) else 0) := fun x => by
        simp only [Function.comp_apply]; cases g x <;> norm_num [sgn]
      simp_rw [hpt]; rw [avg_sub, avg_const, avg_const_mul]
    set V := 1 - fh (sgn ∘ g) ∅ ^ 2
    have hV_eq : V = 4 * μ * (1 - μ) := by dsimp [V]; rw [hfh0]; ring
    have hI_eq : ∑ S : Finset (Fin n), (S.card : ℝ) * fh (sgn ∘ g) S ^ 2 = dirE (sgn ∘ g) :=
      (dirE_eq_sum_card (sgn ∘ g)).symm
    rw [hI_eq]
    have hharper : 2 * Real.negMulLog μ ≤ Real.log 2 * dirE (sgn ∘ g) := harper_cube n g
    rcases le_or_gt μ (1 / 4) with hμ14 | hμ_gt14
    · rcases hμ0.eq_or_lt with hμ_eq0 | hμ_pos
      · have hV0 : V = 0 := by rw [hV_eq, ← hμ_eq0]; ring
        have hI_nn : 0 ≤ dirE (sgn ∘ g) := Finset.sum_nonneg fun i _ => avg_nonneg fun _ => sq_nonneg _
        change Real.negMulLog V ≤ _; rw [hV0]; simp; exact mul_nonneg (by positivity) hI_nn
      · have h1mμ_pos : 0 < 1 - μ := by linarith
        have h4m_ge1 : 1 ≤ 4 * (1 - μ) := by linarith
        have hlog_nn : 0 ≤ Real.log (4 * (1 - μ)) := Real.log_nonneg h4m_ge1
        have hLV : Real.negMulLog V ≤ 4 * Real.negMulLog μ := by
          rw [hV_eq]; unfold Real.negMulLog
          rw [show 4 * μ * (1 - μ) = (4 * (1 - μ)) * μ by ring,
            Real.log_mul (by linarith) hμ_pos.ne']
          have hlogμ_neg : Real.log μ ≤ 0 := Real.log_nonpos hμ_pos.le (by linarith)
          have h1 : 0 ≤ (4 * (1 - μ) * μ) * Real.log (4 * (1 - μ)) := mul_nonneg (by positivity) hlog_nn
          have h2 : -(4 * (1 - μ) * μ) * Real.log μ ≤ -(4 * μ) * Real.log μ := by
            have hμsq : 0 ≤ 4 * μ ^ 2 * (-Real.log μ) := mul_nonneg (by positivity) (by linarith)
            linarith
          linarith
        change Real.negMulLog V ≤ _; linarith
    · have hV_ge : 3 / 4 ≤ V := by rw [hV_eq]; nlinarith
      have hV_le1 : V ≤ 1 := by dsimp [V]; linarith [sq_nonneg (fh (sgn ∘ g) ∅)]
      have hLV : Real.negMulLog V ≤ 1 / 4 := by
        have := negMulLog_le_one_sub (by linarith : 0 ≤ V); linarith
      have hV_le_I : V ≤ dirE (sgn ∘ g) := by
        rw [← hI_eq]
        have hsum1 : ∑ S : Finset (Fin n), fh (sgn ∘ g) S ^ 2 = 1 := by
          rw [parseval]; convert avg_const (n := n) (1 : ℝ) using 2; ext x; exact sgn_sq (g x)
        have hV_sum : V = ∑ S ∈ Finset.univ.erase ∅, fh (sgn ∘ g) S ^ 2 := by
          dsimp [V]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at hsum1; linarith
        rw [hV_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), Finset.card_empty,
          Nat.cast_zero, zero_mul, zero_add]
        refine Finset.sum_le_sum fun S hS => ?_
        have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
        nlinarith [sq_nonneg (fh (sgn ∘ g) S)]
      have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      change Real.negMulLog V ≤ _; nlinarith
  set μ := avg (fun x => if f x then (1 : ℝ) else 0)
  rcases le_or_gt μ (1 / 2) with hle | hgt
  · exact haux f hle
  · let f' : (Fin n → Bool) → Bool := fun x => !(f x)
    have hμ' : avg (fun x => if f' x then (1 : ℝ) else 0) ≤ 1 / 2 := by
      have hpt : ∀ x, (if f' x then (1 : ℝ) else 0) = 1 - (if f x then (1 : ℝ) else 0) := fun x => by
        dsimp [f']; by_cases hfx : f x = true <;> simp [hfx]
      simp_rw [hpt]; rw [avg_sub, avg_const]; linarith
    have hfh' : ∀ S : Finset (Fin n), fh (sgn ∘ f') S = -fh (sgn ∘ f) S := fun S => by
      unfold fh
      have hpt : ∀ x, (sgn ∘ f') x * chi S x = -((sgn ∘ f) x * chi S x) := fun x => by
        dsimp [f']; cases f x <;> simp [sgn]
      simp_rw [hpt]; simpa using avg_const_mul (-1) (fun x => (sgn ∘ f) x * chi S x)
    have h := haux f' hμ'
    simp_rw [hfh', neg_sq] at h
    exact h

private lemma plaquette_le_pair {n : ℕ} (f : (Fin n → Bool) → Bool) {i j : Fin n} (hij : i ≠ j) :
    avg (fun x => dr (dr (sgn ∘ f) i) j x) ≤
      ∑ S : Finset (Fin n) with i ∈ S ∧ j ∈ S, fh (sgn ∘ f) S ^ 2 := by
  let s := sgn ∘ f
  have hpair_eq : (∑ S : Finset (Fin n) with i ∈ S ∧ j ∈ S, fh s S ^ 2) =
      avg (fun x => di (di s i) j x ^ 2) := by
    rw [← parseval (di (di s i) j)]
    have hfh2 : ∀ T : Finset (Fin n), fh (di (di s i) j) T =
        if i ∈ T ∨ j ∈ T then 0 else fh s (insert i (insert j T)) := fun T => by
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
        (if i ∈ T ∨ j ∈ T then (0 : ℝ) else fh s (insert i (insert j T))) ^ 2 =
        if i ∉ T ∧ j ∉ T then fh s (insert i (insert j T)) ^ 2 else 0 := fun T => by
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [hsq, ← Finset.sum_filter (p := fun T : Finset (Fin n) => i ∉ T ∧ j ∉ T) (s := Finset.univ)]
    symm
    refine Finset.sum_bij (fun T _ => insert i (insert j T)) ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      have h1 := congrArg (fun S => (S.erase i).erase j) heq
      have hi1 : i ∉ insert j T₁ := by simp [hij, hT₁.1]
      have hi2 : i ∉ insert j T₂ := by simp [hij, hT₂.1]
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2,
        Finset.erase_insert hT₁.2, Finset.erase_insert hT₂.2] using h1
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨(S.erase j).erase i, ?_, ?_⟩
      · simp [Finset.mem_erase, hij.symm]
      · rw [Finset.insert_comm i j, Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, hS.1⟩)]
        exact Finset.insert_erase hS.2
    · intro _ _; rfl
  rw [hpair_eq]
  refine avg_mono fun x => ?_
  let x00 := Function.update (Function.update x i false) j false
  let x01 := Function.update (Function.update x i false) j true
  let x10 := Function.update (Function.update x i true) j false
  let x11 := Function.update (Function.update x i true) j true
  have hcomm : ∀ a b : Bool,
      Function.update (Function.update x j b) i a = Function.update (Function.update x i a) j b :=
    fun a b => Function.update_comm hij.symm b a x
  have hdidi : di (di s i) j x = (s x00 - s x10 - s x01 + s x11) / 4 := by
    unfold di; rw [hcomm false false, hcomm true false, hcomm false true, hcomm true true]; ring
  have hdep : ∀ b : Bool, dr s i (Function.update x j b) =
      (s (Function.update (Function.update x i false) j b) -
       s (Function.update (Function.update x i true) j b)) ^ 2 / 4 := fun b => by
    rw [← di_sq_eq_dr]; unfold di; rw [hcomm false b, hcomm true b]; ring
  have hdr_eq : dr (dr s i) j x =
      ((dr s i (Function.update x j false) - dr s i (Function.update x j true)) ^ 2) / 4 := by
    rw [← di_sq_eq_dr]; unfold di; ring
  rw [hdidi, hdr_eq, hdep false, hdep true]
  dsimp [s, x00, x01, x10, x11]
  cases f x00 <;> cases f x01 <;> cases f x10 <;> cases f x11 <;> norm_num [sgn]

private lemma sum_negMulLog_inf_le_two_log2_E_sub_I {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let p := fun S : Finset (Fin n) => fh (sgn ∘ f) S ^ 2
    let I := ∑ S : Finset (Fin n), (S.card : ℝ) * p S
    let E := ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * p S
    ∑ i : Fin n, Real.negMulLog (∑ S : Finset (Fin n) with i ∈ S, p S) ≤
      (2 * Real.log 2) * (E - I) := by
  intro p I E
  have hi_bd : ∀ i : Fin n,
      Real.negMulLog (∑ S : Finset (Fin n) with i ∈ S, p S) ≤
      (2 * Real.log 2) * ∑ j ∈ Finset.univ.erase i, ∑ S : Finset (Fin n) with i ∈ S ∧ j ∈ S, p S := by
    intro i
    let bi : (Fin n → Bool) → Bool := fun x => xor (f x) (f (fl x i))
    have hbi_eq : ∀ x, (if bi x then (1 : ℝ) else 0) = dr (sgn ∘ f) i x := fun x => by
      dsimp [bi]; unfold dr; simp only [Function.comp_apply]
      by_cases hx1 : f x = true <;> by_cases hx2 : f (fl x i) = true <;> simp [hx1, hx2, sgn] <;> norm_num
    have havg_bi : avg (fun x => if bi x then (1 : ℝ) else 0) = ∑ S : Finset (Fin n) with i ∈ S, p S := by
      simp_rw [hbi_eq, ← di_sq_eq_dr, avg_di_sq_eq_sum, Finset.sum_filter]; dsimp [p]
    have hdirE_bi : dirE (fun x => if bi x then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase i, avg (fun x => dr (dr (sgn ∘ f) i) j x) := by
      unfold dirE
      simp_rw [di_sq_eq_dr]
      have hfn : (fun x => if bi x then (1 : ℝ) else 0) = dr (sgn ∘ f) i := funext hbi_eq
      rw [hfn, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hself : avg (fun x => dr (dr (sgn ∘ f) i) i x) = 0 := by
        have h0 : ∀ x, dr (dr (sgn ∘ f) i) i x = 0 := fun x => by
          unfold dr; rw [fl_fl]; ring
        simp_rw [h0]; exact avg_const 0
      rw [hself, zero_add]
    have hh := harper_indicator bi
    rw [havg_bi, hdirE_bi] at hh
    refine le_trans hh (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_le_sum fun j hj => plaquette_le_pair f (Finset.ne_of_mem_erase hj).symm
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi_bd i
  rw [← Finset.mul_sum] at hsum
  have hEI : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ S : Finset (Fin n) with i ∈ S ∧ j ∈ S, p S = E - I := by
    have hrew : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.erase i, ∑ S : Finset (Fin n) with i ∈ S ∧ j ∈ S, p S =
        ∑ S : Finset (Fin n), ∑ j ∈ Finset.univ.erase i, if i ∈ S ∧ j ∈ S then p S else 0 := fun i => by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    simp_rw [hrew]; rw [Finset.sum_comm]
    dsimp [E, I]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hinner : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.erase i, (if i ∈ S ∧ j ∈ S then p S else 0) =
        if i ∈ S then ((S.card : ℝ) - 1) * p S else 0 := fun i => by
      by_cases hi : i ∈ S
      · rw [if_pos hi]; simp only [hi, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.erase i).filter (fun j => j ∈ S) = S.erase i := by
          ext j; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩), Nat.cast_one]
      · rw [if_neg hi]; simp [hi]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun i : Fin n => i ∈ S).card = S.card by simp]; ring
  rw [hEI] at hsum; exact hsum

private theorem thm3_gate5_twin {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let s : (Fin n → Bool) → ℂ := fun x => (sgn (f x) : ℂ)
    let E := ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc s S
    let Ei i := ∑ S : Finset (Fin n) with i ∈ S, (S.card : ℝ) * Pc s S
    ∑ S : Finset (Fin n), (S.card : ℝ) * Real.negMulLog (Pc s S) ≤
      (2 * Real.log 2 + 3) * E + perspEnt Ei -
        ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc s S * Real.log (S.card : ℝ) := by
  intro s E Ei
  let p : Finset (Fin n) → ℝ := Pc s
  have hp_real : ∀ S, p S = fh (sgn ∘ f) S ^ 2 := fun S => Pc_ofReal (sgn ∘ f) S
  have hp_nn : ∀ S, 0 ≤ p S := fun S => sq_nonneg _
  set I := ∑ S : Finset (Fin n), (S.card : ℝ) * p S
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn S)
  have hE_ge_I : I ≤ E := by
    refine Finset.sum_le_sum fun S _ => ?_
    have hle : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) S.card
    exact mul_le_mul_of_nonneg_right hle (hp_nn S)
  have hEi_nn : ∀ i, 0 ≤ Ei i := fun i =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn S)
  have hEi_sum : ∑ i : Fin n, Ei i = E := by
    dsimp [Ei, E]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun i : Fin n => i ∈ S).card = S.card by simp]; ring
  rcases hI_nn.eq_or_lt with hI0 | hIpos
  · have hp_ne0 : ∀ S : Finset (Fin n), S ≠ ∅ → p S = 0 := by
      intro S hS
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hle : (S.card : ℝ) * p S ≤ 0 := by
        rw [hI0]; exact Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T)) (Finset.mem_univ S)
      nlinarith [hp_nn S]
    have hE0 : E = 0 := by
      change ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * p S = 0
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · rw [hp_ne0 S hS]; simp
    have hEi0 : ∀ i, Ei i = 0 := fun i =>
      le_antisymm (by rw [← hE0, ← hEi_sum]; exact Finset.single_le_sum (fun j _ => hEi_nn j) (Finset.mem_univ i)) (hEi_nn i)
    have hL0 : ∑ S : Finset (Fin n), (S.card : ℝ) * Real.negMulLog (p S) = 0 :=
      Finset.sum_eq_zero fun S _ => by
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [hp_ne0 S hS]; simp
    have hlog0 : ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * p S * Real.log (S.card : ℝ) = 0 :=
      Finset.sum_eq_zero fun S _ => by
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [hp_ne0 S hS]; simp
    have hG0 : perspEnt Ei = 0 := by unfold perspEnt; simp [hEi0]
    change ∑ S, (S.card : ℝ) * Real.negMulLog (p S) ≤ _
    rw [hL0, hE0, hG0, hlog0]; norm_num
  · have hEpos : 0 < E := lt_of_lt_of_le hIpos hE_ge_I
    let W : ℕ → ℝ := fun k => ∑ S : Finset (Fin n) with S.card = k, p S
    have hW_nn : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun S _ => hp_nn S
    let r : ℕ → ℝ := fun k => (k : ℝ) * W k / I
    have hr0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ r k := fun k _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW_nn k)) hIpos.le
    have hWI : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * W k = I := by
      have h1 : ∀ k ∈ Finset.range (n + 1), (k : ℝ) * W k =
          ∑ S : Finset (Fin n) with S.card = k, (S.card : ℝ) * p S := fun k _ => by
        dsimp [W]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2]
      have htot := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
        (g := Finset.card) (t := Finset.range (n + 1))
        (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))
        (fun S => (S.card : ℝ) * p S)
      rw [← Finset.sum_congr rfl h1] at htot
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at htot; simpa using htot
    have hWE : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * W k = E := by
      have h1 : ∀ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * W k =
          ∑ S : Finset (Fin n) with S.card = k, (S.card : ℝ) ^ 2 * p S := fun k _ => by
        dsimp [W]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2]
      have htot := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin n))))
        (g := Finset.card) (t := Finset.range (n + 1))
        (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))
        (fun S => (S.card : ℝ) ^ 2 * p S)
      rw [← Finset.sum_congr rfl h1] at htot
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at htot; simpa using htot
    have hr1 : ∑ k ∈ Finset.Icc 1 n, r k = 1 := by
      dsimp [r]; rw [← Finset.sum_div, hWI, div_self hIpos.ne']
    have hr_mean : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * r k = E / I := by
      dsimp [r]; rw [← hWE, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    -- Sub-probability Qtilde^(E) on S
    let QE : Finset (Fin n) → ℝ := fun S =>
      r S.card * (S.card.factorial : ℝ) * ∏ i ∈ S, (Ei i / E)
    have hQE_nn : ∀ S, 0 ≤ QE S := fun S =>
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW_nn S.card)) hIpos.le)
        (Nat.cast_nonneg _)) (Finset.prod_nonneg fun i _ => div_nonneg (hEi_nn i) hEpos.le)
    have hQE_sum : ∑ S : Finset (Fin n), QE S ≤ 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
        (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))]
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : ∑ S : Finset (Fin n) with S.card = 0, QE S = 0 :=
        Finset.sum_eq_zero fun S hS => by dsimp [QE, r]; rw [(Finset.mem_filter.mp hS).2]; simp
      rw [h0, zero_add, ← hr1]
      refine Finset.sum_le_sum fun k hk => ?_
      have hpull : ∑ S : Finset (Fin n) with S.card = k, QE S =
          r k * ∑ S : Finset (Fin n) with S.card = k, (k.factorial : ℝ) * ∏ i ∈ S, (Ei i / E) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        dsimp [QE]; rw [(Finset.mem_filter.mp hS).2]; ring
      rw [hpull]
      have hfact := fact_mul_sum_prod_le_pow (fun i => Ei i / E) (fun i => div_nonneg (hEi_nn i) hEpos.le) k
      have hv1 : ∑ i : Fin n, Ei i / E = 1 := by rw [← Finset.sum_div, hEi_sum, div_self hEpos.ne']
      rw [hv1, one_pow] at hfact
      calc r k * ∑ S : Finset (Fin n) with S.card = k, (k.factorial : ℝ) * ∏ i ∈ S, (Ei i / E)
          ≤ r k * 1 := mul_le_mul_of_nonneg_left hfact (hr0 k hk)
        _ = r k := mul_one _
    -- Gibbs inequality on μ_I(S) = |S| * p S / I vs QE(S)
    have hgibbs : ∑ S : Finset (Fin n), (S.card : ℝ) * Real.negMulLog (p S) ≤
        I * (∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) +
          ∑ k ∈ Finset.Icc 1 n, r k * Real.log (k : ℝ)) +
        Real.negMulLog I + perspEnt Ei -
        ∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (S.card.factorial : ℝ) := by
      have hpt : ∀ S : Finset (Fin n),
          ((S.card : ℝ) * p S / I) - QE S ≤
          (S.card : ℝ) * p S / I * Real.log (((S.card : ℝ) * p S / I) / QE S) := by
        intro S
        by_cases hS0 : (S.card : ℝ) * p S = 0
        · rw [hS0]; simp; exact hQE_nn S
        · have hScard_pos : 0 < S.card := by
            by_contra h0; apply hS0; simp [Nat.eq_zero_of_not_pos h0]
          have hSc_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard_pos
          have hpS_pos : 0 < p S := lt_of_le_of_ne (hp_nn S) (fun h => hS0 (by rw [← h, mul_zero]))
          have hμ_pos : 0 < (S.card : ℝ) * p S / I := div_pos (mul_pos hSc_r hpS_pos) hIpos
          have hWS_pos : 0 < W S.card := lt_of_lt_of_le hpS_pos
            (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩))
          have hrS_pos : 0 < r S.card := div_pos (mul_pos hSc_r hWS_pos) hIpos
          have hfact_pos : (0 : ℝ) < (S.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos S.card
          have hprod_pos : 0 < ∏ i ∈ S, (Ei i / E) := Finset.prod_pos fun i hi =>
            div_pos (lt_of_lt_of_le (mul_pos hSc_r hpS_pos)
              (Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩))) hEpos
          have hQE_pos : 0 < QE S := mul_pos (mul_pos hrS_pos hfact_pos) hprod_pos
          have hlog := Real.log_le_sub_one_of_pos (div_pos hQE_pos hμ_pos)
          have hmul := mul_le_mul_of_nonneg_left hlog hμ_pos.le
          have hinv : Real.log (QE S / ((S.card : ℝ) * p S / I)) =
              -Real.log (((S.card : ℝ) * p S / I) / QE S) := by
            rw [Real.log_div hQE_pos.ne' hμ_pos.ne', Real.log_div hμ_pos.ne' hQE_pos.ne']; ring
          have hrhs : (S.card : ℝ) * p S / I * (QE S / ((S.card : ℝ) * p S / I) - 1) =
              QE S - (S.card : ℝ) * p S / I := by field_simp [hμ_pos.ne']
          rw [hinv, hrhs] at hmul; linarith
      have hsum_nn : 0 ≤ ∑ S : Finset (Fin n),
          (S.card : ℝ) * p S / I * Real.log (((S.card : ℝ) * p S / I) / QE S) := by
        have hs := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hpt S
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hIpos.ne'] at hs
        linarith
      have hmul_I := mul_nonneg hIpos.le hsum_nn
      rw [Finset.mul_sum] at hmul_I
      have hexp : ∀ S : Finset (Fin n),
          I * ((S.card : ℝ) * p S / I * Real.log (((S.card : ℝ) * p S / I) / QE S)) =
          -(S.card : ℝ) * Real.negMulLog (p S) + (S.card : ℝ) * p S * Real.log (S.card : ℝ) -
          (S.card : ℝ) * p S * Real.log I - (S.card : ℝ) * p S * Real.log (r S.card) -
          (S.card : ℝ) * p S * Real.log (S.card.factorial : ℝ) -
          ∑ i ∈ S, (S.card : ℝ) * p S * Real.log (Ei i / E) := by
        intro S
        by_cases hS0 : (S.card : ℝ) * p S = 0
        · rcases mul_eq_zero.mp hS0 with hSc | hp0
          · simp [hSc]
          · simp [hp0]
        · have hScard_pos : 0 < S.card := by
            by_contra h0; apply hS0; simp [Nat.eq_zero_of_not_pos h0]
          have hSc_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard_pos
          have hpS_pos : 0 < p S := lt_of_le_of_ne (hp_nn S) (fun h => hS0 (by rw [← h, mul_zero]))
          have hμ_pos : 0 < (S.card : ℝ) * p S / I := div_pos (mul_pos hSc_r hpS_pos) hIpos
          have hWS_pos : 0 < W S.card := lt_of_lt_of_le hpS_pos
            (Finset.single_le_sum (fun T _ => hp_nn T) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, rfl⟩))
          have hrS_pos : 0 < r S.card := div_pos (mul_pos hSc_r hWS_pos) hIpos
          have hfact_pos : (0 : ℝ) < (S.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos S.card
          have hprod_pos : 0 < ∏ i ∈ S, (Ei i / E) := Finset.prod_pos fun i hi =>
            div_pos (lt_of_lt_of_le (mul_pos hSc_r hpS_pos)
              (Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩))) hEpos
          have hQE_pos : 0 < QE S := mul_pos (mul_pos hrS_pos hfact_pos) hprod_pos
          have hlog_prod : Real.log (∏ i ∈ S, (Ei i / E)) = ∑ i ∈ S, Real.log (Ei i / E) :=
            Real.log_prod fun i hi => (div_pos (lt_of_lt_of_le (mul_pos hSc_r hpS_pos)
              (Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hp_nn T))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hi⟩))) hEpos).ne'
          have hlog_num : Real.log ((S.card : ℝ) * p S / I) =
              Real.log (S.card : ℝ) + Real.log (p S) - Real.log I := by
            rw [Real.log_div (mul_pos hSc_r hpS_pos).ne' hIpos.ne',
              Real.log_mul hSc_r.ne' hpS_pos.ne']
          have hlog_den : Real.log (QE S) =
              Real.log (r S.card) + Real.log (S.card.factorial : ℝ) + ∑ i ∈ S, Real.log (Ei i / E) := by
            dsimp [QE]; rw [Real.log_mul (mul_pos hrS_pos hfact_pos).ne' hprod_pos.ne',
              Real.log_mul hrS_pos.ne' hfact_pos.ne', hlog_prod]
          rw [Real.log_div hμ_pos.ne' hQE_pos.ne', hlog_num, hlog_den]
          have hcancel : I * ((S.card : ℝ) * p S / I) = (S.card : ℝ) * p S := by field_simp [hIpos.ne']
          unfold Real.negMulLog
          calc I * ((S.card : ℝ) * p S / I * (Real.log ↑S.card + Real.log (p S) - Real.log I -
                (Real.log (r S.card) + Real.log ↑S.card.factorial + ∑ i ∈ S, Real.log (Ei i / E))))
              = (I * ((S.card : ℝ) * p S / I)) * (Real.log ↑S.card + Real.log (p S) - Real.log I -
                (Real.log (r S.card) + Real.log ↑S.card.factorial + ∑ i ∈ S, Real.log (Ei i / E))) := by ring
            _ = (S.card : ℝ) * p S * (Real.log ↑S.card + Real.log (p S) - Real.log I -
                (Real.log (r S.card) + Real.log ↑S.card.factorial + ∑ i ∈ S, Real.log (Ei i / E))) := by rw [hcancel]
            _ = _ := by rw [mul_sub, mul_add, mul_add, Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl fun S _ => hexp S] at hmul_I
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hmul_I
      -- Identify each summed piece
      have hsum_logI : ∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log I = -Real.negMulLog I := by
        rw [← Finset.sum_mul]; unfold Real.negMulLog; ring
      have hsum_logk : ∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (S.card : ℝ) =
          I * ∑ k ∈ Finset.Icc 1 n, r k * Real.log (k : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
          (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))]
        have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0 : ∑ S : Finset (Fin n) with S.card = 0, (S.card : ℝ) * p S * Real.log (S.card : ℝ) = 0 :=
          Finset.sum_eq_zero fun S hS => by rw [(Finset.mem_filter.mp hS).2]; simp
        rw [h0, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            (S.card : ℝ) * p S * Real.log (S.card : ℝ) = p S * ((k : ℝ) * Real.log (k : ℝ)) := fun S hS => by
          rw [(Finset.mem_filter.mp hS).2]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        dsimp [r, W]; field_simp [hIpos.ne']
      have hsum_logr : -(∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (r S.card)) =
          I * ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
          (fun S _ => Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)))]
        have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0 : ∑ S : Finset (Fin n) with S.card = 0, (S.card : ℝ) * p S * Real.log (r S.card) = 0 :=
          Finset.sum_eq_zero fun S hS => by rw [(Finset.mem_filter.mp hS).2]; simp
        rw [h0, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            (S.card : ℝ) * p S * Real.log (r S.card) = p S * ((k : ℝ) * Real.log (r k)) := fun S hS => by
          rw [(Finset.mem_filter.mp hS).2]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        dsimp [r, W]; unfold Real.negMulLog; field_simp [hIpos.ne']
      have hsum_Ei : -(∑ S : Finset (Fin n), ∑ i ∈ S, (S.card : ℝ) * p S * Real.log (Ei i / E)) =
          perspEnt Ei := by
        have hswap : ∑ S : Finset (Fin n), ∑ i ∈ S, (S.card : ℝ) * p S * Real.log (Ei i / E) =
            ∑ i : Fin n, Ei i * Real.log (Ei i / E) := by
          have h1 : ∀ S : Finset (Fin n), ∑ i ∈ S, (S.card : ℝ) * p S * Real.log (Ei i / E) =
              ∑ i : Fin n, if i ∈ S then (S.card : ℝ) * p S * Real.log (Ei i / E) else 0 := fun S => by
            rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [Ei]; rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
        rw [hswap, ← Finset.sum_neg_distrib]
        unfold perspEnt; rw [hEi_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold Real.negMulLog; field_simp [hEpos.ne']
      rw [hsum_logI, hsum_logk] at hmul_I
      linarith
    -- Upper bound H(r) ≤ log(E/I) + 1
    have hHr : ∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) ≤ Real.log (E / I) + 1 := by
      obtain ⟨hμ1, hgeom⟩ := geom_max_ent r hr0 hr1
      rw [hr_mean] at hμ1 hgeom
      set μ := E / I
      have hμ_le : μ * h2 (1 / μ) ≤ Real.log μ + 1 := by
        rcases eq_or_lt_of_le hμ1 with h1 | hgt1
        · rw [← h1]; simp [h2]
        · have hμm1 : 0 < μ - 1 := by linarith
          have hμpos : 0 < μ := by linarith
          have h1m : 1 - 1 / μ = (μ - 1) / μ := by field_simp [hμpos.ne']
          have heq : μ * h2 (1 / μ) = Real.log μ + (μ - 1) * Real.log (μ / (μ - 1)) := by
            unfold h2 Real.negMulLog; rw [h1m, one_div, Real.log_inv, Real.log_div hμm1.ne' hμpos.ne',
              Real.log_div hμpos.ne' hμm1.ne']
            field_simp [hμpos.ne']; ring
          have hlog := Real.log_le_sub_one_of_pos (div_pos hμpos hμm1)
          have hmul := mul_le_mul_of_nonneg_left hlog hμm1.le
          have hrhs : (μ - 1) * (μ / (μ - 1) - 1) = 1 := by field_simp [hμm1.ne']; ring
          rw [heq]; linarith
      exact le_trans hgeom hμ_le
    -- Upper bound E_{μ_I}[log |S|] ≤ log(E/I)
    have hlogk_bd : ∑ k ∈ Finset.Icc 1 n, r k * Real.log (k : ℝ) ≤ Real.log (E / I) := by
      have hμpos : 0 < E / I := div_pos hEpos hIpos
      have hpt : ∀ k ∈ Finset.Icc 1 n,
          r k * (Real.log (k : ℝ) - Real.log (E / I)) ≤ r k * ((k : ℝ) / (E / I) - 1) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hμpos)
        rw [Real.log_div hk_pos.ne' hμpos.ne'] at hlog
        exact mul_le_mul_of_nonneg_left hlog (hr0 k hk)
      have hsum := Finset.sum_le_sum hpt
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, hr1, one_mul] at hsum
      have hleft : ∑ k ∈ Finset.Icc 1 n, r k * ((k : ℝ) / (E / I)) = 1 := by
        have hrew : ∀ k ∈ Finset.Icc 1 n, r k * ((k : ℝ) / (E / I)) = (k : ℝ) * r k / (E / I) :=
          fun k _ => by ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, hr_mean, div_self hμpos.ne']
      rw [hleft] at hsum; linarith
    -- Upper bound 2 * I * log(E/I) ≤ 2 * (E - I)
    have h2Ilog : 2 * I * Real.log (E / I) ≤ 2 * (E - I) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hEpos hIpos)
      have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * I)
      have hrhs : 2 * I * (E / I - 1) = 2 * (E - I) := by field_simp [hIpos.ne']
      linarith
    -- Upper bound Real.negMulLog I ≤ (2 * log 2) * (E - I)
    have hLI : Real.negMulLog I ≤ (2 * Real.log 2) * (E - I) := by
      rcases le_or_gt 1 I with hI1 | hI_lt1
      · have hL_le0 : Real.negMulLog I ≤ 0 := by
          unfold Real.negMulLog; nlinarith [Real.log_nonneg hI1]
        have hrhs_nn : 0 ≤ (2 * Real.log 2) * (E - I) := mul_nonneg (by positivity) (by linarith)
        linarith
      · have hI_sum : ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, p S = I := sum_J_eq_I s
        have hle_sum : Real.negMulLog I ≤ ∑ i : Fin n, Real.negMulLog (∑ S : Finset (Fin n) with i ∈ S, p S) := by
          have hlhs : Real.negMulLog I = ∑ i : Fin n, -(∑ S : Finset (Fin n) with i ∈ S, p S) * Real.log I := by
            calc Real.negMulLog I = -(I * Real.log I) := by unfold Real.negMulLog; ring
              _ = -((∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, p S) * Real.log I) := by rw [hI_sum]
              _ = ∑ i : Fin n, -(∑ S : Finset (Fin n) with i ∈ S, p S) * Real.log I := by
                rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
          rw [hlhs]
          refine Finset.sum_le_sum fun i _ => ?_
          set qi := ∑ S : Finset (Fin n) with i ∈ S, p S
          have hqi_nn : 0 ≤ qi := Finset.sum_nonneg fun S _ => hp_nn S
          rcases hqi_nn.eq_or_lt with hqi0 | hqi_pos
          · rw [← hqi0]; simp
          · have hqi_le : qi ≤ I := by
              rw [← hI_sum]
              exact Finset.single_le_sum (f := fun j : Fin n => ∑ S : Finset (Fin n) with j ∈ S, p S)
                (fun j _ => Finset.sum_nonneg fun S _ => hp_nn S) (Finset.mem_univ i)
            have hlog_le : Real.log qi ≤ Real.log I := Real.log_le_log hqi_pos hqi_le
            unfold Real.negMulLog; nlinarith
        have hharper := sum_negMulLog_inf_le_two_log2_E_sub_I f
        have hrew : (∑ i : Fin n, Real.negMulLog (∑ S : Finset (Fin n) with i ∈ S, p S)) =
            ∑ i : Fin n, Real.negMulLog (∑ S : Finset (Fin n) with i ∈ S, fh (sgn ∘ f) S ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => congrArg Real.negMulLog (Finset.sum_congr rfl fun S _ => hp_real S)
        have hE_rew : E = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh (sgn ∘ f) S ^ 2 :=
          Finset.sum_congr rfl fun S _ => by rw [← hp_real S]
        have hI_rew : I = ∑ S : Finset (Fin n), (S.card : ℝ) * fh (sgn ∘ f) S ^ 2 :=
          Finset.sum_congr rfl fun S _ => by rw [← hp_real S]
        rw [hrew, hI_rew] at hle_sum; rw [hE_rew, hI_rew]; exact le_trans hle_sum hharper
    -- Stirling bound on -∑ |S| p(S) log(|S|!)
    have hstirl : -(∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (S.card.factorial : ℝ)) ≤
        E - ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * p S * Real.log (S.card : ℝ) := by
      have hsum : ∑ S : Finset (Fin n), ((S.card : ℝ) ^ 2 * p S * Real.log (S.card : ℝ) - (S.card : ℝ) ^ 2 * p S) ≤
          ∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (S.card.factorial : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        have hmul := mul_le_mul_of_nonneg_left (stirling_lower S.card)
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (hp_nn S))
        linarith
      rw [Finset.sum_sub_distrib] at hsum; linarith
    have hIcomb : I * (∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) +
          ∑ k ∈ Finset.Icc 1 n, r k * Real.log (k : ℝ)) ≤ 2 * E - I := by
      have h1 : I * (∑ k ∈ Finset.Icc 1 n, Real.negMulLog (r k) +
            ∑ k ∈ Finset.Icc 1 n, r k * Real.log (k : ℝ)) ≤ I * (2 * Real.log (E / I) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hIpos.le
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdrop : 0 ≤ (2 * Real.log 2 + 1) * I := mul_nonneg (by linarith) hIpos.le
    linarith

-- Block-Peeling helpers
private lemma sum_restr_eq {n : ℕ} (Z : Finset (Fin n)) (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, g (fun i => if i ∈ Z then z i else x i) =
      ∑ y : Fin n → Bool, (if ∀ i ∈ Z, y i = z i then (2 : ℝ) ^ Z.card else 0) * g y := by
  induction Z using Finset.induction generalizing g with
  | empty => simp
  | @insert j A hj ih =>
    have hupd_eq : ∀ x : Fin n → Bool,
        (fun i => if i ∈ insert j A then z i else x i) =
        Function.update (fun i => if i ∈ A then z i else x i) j (z j) := fun x => by
      ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hupd_eq]
    rw [ih (fun y => g (Function.update y j (z j)))]
    have hpair : ∀ y : Fin n → Bool,
        (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) +
        (if ∀ i ∈ A, fl y j i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update (fl y j) j (z j)) =
        2 * ((if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j))) := by
      intro y
      have hA : (∀ i ∈ A, fl y j i = z i) ↔ (∀ i ∈ A, y i = z i) :=
        forall₂_congr fun i hi => by simp [fl, ne_of_mem_of_not_mem hi hj]
      have hfu : Function.update (fl y j) j (z j) = Function.update y j (z j) := by
        ext i; by_cases hij : i = j <;> simp [fl, hij]
      simp only [hA, hfu]; ring
    have hsplit : ∑ y : Fin n → Bool,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) =
        ∑ y : Fin n → Bool with y j = z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g y +
        ∑ y : Fin n → Bool with y j ≠ z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → Bool => y j = z j)]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyj : y j = z j := (Finset.mem_filter.mp hy).2
      rw [show Function.update y j (z j) = y by ext i; by_cases hij : i = j <;> simp [hij, hyj]]
    have hbij : ∑ y : Fin n → Bool with y j ≠ z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) =
        ∑ y : Fin n → Bool with y j = z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g y := by
      refine Finset.sum_bij (fun y _ => fl y j) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        unfold fl; rw [Function.update_self]; cases hyj : y j <;> cases hzj : z j <;> simp_all
      · intro y₁ _ y₂ _ heq; have := congrArg (fun x => fl x j) heq; simpa [fl_fl] using this
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨fl y j, ?_, fl_fl y j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold fl; rw [Function.update_self]; cases hyj : y j <;> cases hzj : z j <;> simp_all
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hA : (∀ i ∈ A, fl y j i = z i) ↔ (∀ i ∈ A, y i = z i) :=
          forall₂_congr fun i hi => by simp [fl, ne_of_mem_of_not_mem hi hj]
        have hfu : Function.update y j (z j) = fl y j := by
          ext i; by_cases hij : i = j
          · subst hij; unfold fl; rw [Function.update_self, Function.update_self]
            cases hyj : y i <;> cases hzj : z i <;> simp_all
          · simp [fl, hij]
        simp only [hA, hfu]
    rw [hsplit, hbij, ← two_mul, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_insert_of_notMem hj, pow_succ']
    by_cases hyj : y j = z j
    · by_cases hA : ∀ i ∈ A, y i = z i
      · have hins : ∀ i ∈ insert j A, y i = z i := fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hiA
          · exact hyj
          · exact hA i hiA
        rw [if_pos hyj, if_pos hA, if_pos hins]; ring
      · have hins : ¬(∀ i ∈ insert j A, y i = z i) := fun h => hA fun i hi => h i (Finset.mem_insert_of_mem hi)
        rw [if_pos hyj, if_neg hA, if_neg hins]; ring
    · have hins : ¬(∀ i ∈ insert j A, y i = z i) := fun h => hyj (h j (Finset.mem_insert_self j A))
      rw [if_neg hyj, if_neg hins]; ring

private lemma fh_restr_eq {n : ℕ} (h : (Fin n → Bool) → ℝ) (Z : Finset (Fin n)) (z : Fin n → Bool)
    (T : Finset (Fin n)) :
    fh (fun x => h fun i => if i ∈ Z then z i else x i) T =
      if Disjoint T Z then ∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z else 0 := by
  by_cases hTZ : Disjoint T Z
  · rw [if_pos hTZ]
    have hchi_eq : ∀ x : Fin n → Bool, chi T x = chi T (fun i => if i ∈ Z then z i else x i) := fun x => by
      unfold chi; refine Finset.prod_congr rfl fun i hi => ?_
      have hiZ : i ∉ Z := Finset.disjoint_left.mp hTZ hi
      simp [hiZ]
    have hsum_pow : ∀ y : Fin n → Bool,
        ∑ R ∈ Z.powerset, chi R y * chi R z = if ∀ i ∈ Z, y i = z i then (2 : ℝ) ^ Z.card else 0 := by
      intro y
      have hterm : ∀ R ∈ Z.powerset, chi R y * chi R z =
          ∏ i ∈ Z, (if i ∈ R then sgn (y i) * sgn (z i) else 1) := fun R hR => by
        unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
        exact Finset.prod_congr (by ext i; simp [Finset.mem_powerset.mp hR]) fun _ _ => rfl
      rw [Finset.sum_congr rfl hterm, sum_powerset_prod_ite]
      by_cases hall : ∀ i ∈ Z, y i = z i
      · rw [if_pos hall]
        have h2 : ∀ i ∈ Z, sgn (y i) * sgn (z i) + 1 = 2 := fun i hi => by
          rw [hall i hi]; cases z i <;> norm_num [sgn]
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
      · rw [if_neg hall]; push Not at hall
        obtain ⟨i, hiZ, hne⟩ := hall
        refine Finset.prod_eq_zero hiZ ?_
        cases hyi : y i <;> cases hzi : z i <;> simp_all [sgn]
    calc fh (fun x => h fun i => if i ∈ Z then z i else x i) T
        = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, h (fun i => if i ∈ Z then z i else x i) *
            chi T (fun i => if i ∈ Z then z i else x i) := by
          unfold fh avg; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [← hchi_eq x]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, (if ∀ i ∈ Z, y i = z i then (2 : ℝ) ^ Z.card else 0) * (h y * chi T y) := by
          congr 1; exact sum_restr_eq Z z (fun y => h y * chi T y)
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, (∑ R ∈ Z.powerset, chi R y * chi R z) * (h y * chi T y) := by
          congr 1; refine Finset.sum_congr rfl fun y _ => by rw [hsum_pow y]
      _ = ∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R hR => ?_
          have hdisj : Disjoint R T := Disjoint.mono_left (Finset.mem_powerset.mp hR) hTZ.symm
          have hchi_u : ∀ y, chi (R ∪ T) y = chi R y * chi T y := fun y => by
            unfold chi; exact Finset.prod_union hdisj
          unfold fh avg; dsimp only
          rw [mul_right_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hchi_u y]; ring
  · rw [if_neg hTZ]
    rw [Finset.not_disjoint_iff] at hTZ
    obtain ⟨i, hiT, hiZ⟩ := hTZ
    let r : (Fin n → Bool) → ℝ := fun x => h fun j => if j ∈ Z then z j else x j
    have hind : ∀ x, r (fl x i) = r x := fun x => by
      dsimp [r]; congr 1; ext j
      by_cases hj : j ∈ Z
      · simp [hj]
      · have hji : j ≠ i := (ne_of_mem_of_not_mem hiZ hj).symm
        simp [fl, hj, hji]
    have hneg : ∀ x, r (fl x i) * chi T (fl x i) = -(r x * chi T x) := fun x => by
      rw [hind x]; unfold chi fl
      rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT, Function.update_self]
      have hrest : ∏ j ∈ T.erase i, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ T.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 : fh r T = -fh r T := by
      calc fh r T = avg (fun x => r (fl x i) * chi T (fl x i)) := (avg_flip i _).symm
        _ = avg (fun x => -(r x * chi T x)) := congrArg avg (funext hneg)
        _ = -fh r T := by simpa [fh] using avg_const_mul (-1) (fun x => r x * chi T x)
    linarith

private lemma ent_sdiff_subadd {n : ℕ} (p : Finset (Fin n) → ℝ) (hp0 : ∀ S, 0 ≤ p S)
    (hp1 : ∑ S : Finset (Fin n), p S = 1) (Z : Finset (Fin n)) :
    (∑ S : Finset (Fin n), Real.negMulLog (p S)) -
      (∑ T : Finset (Fin n) with Disjoint T Z, Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, p S)) ≤
      ∑ i ∈ Z, h2 (∑ S : Finset (Fin n) with i ∈ S, p S) := by
  induction Z using Finset.induction with
  | empty =>
    have h1 : ∑ T : Finset (Fin n) with Disjoint T ∅,
        Real.negMulLog (∑ S : Finset (Fin n) with S \ ∅ = T, p S) =
        ∑ S : Finset (Fin n), Real.negMulLog (p S) := by
      have hfilt : (Finset.univ.filter fun T : Finset (Fin n) => Disjoint T ∅) = Finset.univ := by
        ext T; simp
      rw [hfilt]; refine Finset.sum_congr rfl fun T _ => ?_
      have hinner : (Finset.univ.filter fun S : Finset (Fin n) => S \ ∅ = T) = {T} := by
        ext S; simp
      rw [hinner, Finset.sum_singleton]
    rw [h1, sub_self, Finset.sum_empty]
  | @insert j A hj ih =>
    rw [Finset.sum_insert hj]
    let q : Finset (Fin n) → ℝ := fun T => if Disjoint T A then ∑ S : Finset (Fin n) with S \ A = T, p S else 0
    have hq_nn : ∀ T, 0 ≤ q T := fun T => by
      dsimp [q]; split_ifs
      · exact Finset.sum_nonneg fun S _ => hp0 S
      · exact le_rfl
    have hHA : ∑ T : Finset (Fin n) with Disjoint T A,
        Real.negMulLog (∑ S : Finset (Fin n) with S \ A = T, p S) =
        ∑ T : Finset (Fin n), Real.negMulLog (q T) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ => by dsimp [q]; split_ifs <;> simp
    have hHins : ∑ T : Finset (Fin n) with Disjoint T (insert j A),
        Real.negMulLog (∑ S : Finset (Fin n) with S \ insert j A = T, p S) =
        ∑ T : Finset (Fin n) with j ∉ T, Real.negMulLog (q T + q (insert j T)) := by
      have hdisj_eq : ∀ T : Finset (Fin n), Disjoint T (insert j A) ↔ j ∉ T ∧ Disjoint T A := fun T => by
        rw [Finset.disjoint_insert_right]
      have hsum_eq : ∀ T : Finset (Fin n), j ∉ T → Disjoint T A →
          ∑ S : Finset (Fin n) with S \ insert j A = T, p S = q T + q (insert j T) := by
        intro T hjT hTA
        have hTA' : Disjoint (insert j T) A := Finset.disjoint_insert_left.mpr ⟨hj, hTA⟩
        dsimp [q]; rw [if_pos hTA, if_pos hTA']
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hS
            by_cases hjS : j ∈ S
            · right; ext k
              have hk := Finset.ext_iff.mp hS k
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hk ⊢
              by_cases hkj : k = j
              · subst hkj; simp [hjS, hj]
              · simp [hkj]; tauto
            · left; ext k
              have hk := Finset.ext_iff.mp hS k
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hk ⊢
              by_cases hkj : k = j
              · subst hkj; simp [hjS, hjT]
              · tauto
          · rintro (hS | hS)
            · ext k
              have hk := Finset.ext_iff.mp hS k
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hk ⊢
              by_cases hkj : k = j
              · subst hkj; simp [hjT]
              · simp [hkj]; tauto
            · ext k
              have hk := Finset.ext_iff.mp hS k
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hk ⊢
              by_cases hkj : k = j
              · subst hkj; simp [hjT]
              · simp [hkj]; tauto
        · rw [Finset.disjoint_left]; intro S hS1 hS2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
          have h := hS1.symm.trans hS2
          have : j ∈ T := by rw [h]; exact Finset.mem_insert_self j T
          exact hjT this
      symm
      calc ∑ T : Finset (Fin n) with j ∉ T, Real.negMulLog (q T + q (insert j T))
          = ∑ T : Finset (Fin n) with j ∉ T ∧ Disjoint T A, Real.negMulLog (q T + q (insert j T)) := by
            symm; refine Finset.sum_subset (fun T hT => by simp_all) fun T hT hnot => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hnot
            have hnotA : ¬ Disjoint T A := fun h => hnot ⟨hT, h⟩
            have hnotA' : ¬ Disjoint (insert j T) A := fun h => hnotA (Disjoint.mono_left (Finset.subset_insert j T) h)
            dsimp [q]; rw [if_neg hnotA, if_neg hnotA']; simp
        _ = ∑ T : Finset (Fin n) with Disjoint T (insert j A),
              Real.negMulLog (∑ S : Finset (Fin n) with S \ insert j A = T, p S) := by
            refine Finset.sum_congr (by ext T; simp [hdisj_eq]) fun T hT => ?_
            have ⟨hjT, hTA⟩ := (hdisj_eq T).mp (Finset.mem_filter.mp hT).2
            rw [hsum_eq T hjT hTA]
    have hsplit_q : ∑ T : Finset (Fin n), Real.negMulLog (q T) =
        ∑ T : Finset (Fin n) with j ∉ T, (Real.negMulLog (q T) + Real.negMulLog (q (insert j T))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => j ∉ T),
        Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun T _ => T.erase j) ?_ ?_ ?_ ?_
      · intro T _; simp
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT₁ hT₂
        have := congrArg (insert j) heq
        simpa [Finset.insert_erase hT₁, Finset.insert_erase hT₂] using this
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact ⟨insert j T, by simp, Finset.erase_insert hT⟩
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT
        rw [Finset.insert_erase hT]
    have hstep : (∑ T : Finset (Fin n), Real.negMulLog (q T)) -
        (∑ T : Finset (Fin n) with j ∉ T, Real.negMulLog (q T + q (insert j T))) ≤
        h2 (∑ S : Finset (Fin n) with j ∈ S, p S) := by
      rw [hsplit_q, ← Finset.sum_sub_distrib]
      let ι := {T : Finset (Fin n) // j ∉ T}
      let a : ι → ℝ := fun T => q T.1
      let b : ι → ℝ := fun T => q (insert j T.1)
      have hjens := persp_h2_jensen a b (fun T => hq_nn T.1) (fun T => hq_nn _)
      have hsub_eq : ∀ f : Finset (Fin n) → ℝ,
          (∑ T : Finset (Fin n) with j ∉ T, f T) = ∑ T : ι, f T.1 := fun f =>
        Finset.sum_subtype (Finset.univ.filter fun T : Finset (Fin n) => j ∉ T)
          (p := fun T => j ∉ T) (fun T => by simp) f
      have hlhs : ∑ T : Finset (Fin n) with j ∉ T,
            (Real.negMulLog (q T) + Real.negMulLog (q (insert j T)) - Real.negMulLog (q T + q (insert j T))) =
          ∑ T : ι, (Real.negMulLog (a T) + Real.negMulLog (b T) - Real.negMulLog (a T + b T)) :=
        hsub_eq (fun T => Real.negMulLog (q T) + Real.negMulLog (q (insert j T)) - Real.negMulLog (q T + q (insert j T)))
      have hsum_b : ∑ T : ι, b T = ∑ S : Finset (Fin n) with j ∈ S, p S := by
        rw [← hsub_eq (fun T => q (insert j T))]
        calc ∑ T : Finset (Fin n) with j ∉ T, q (insert j T)
            = ∑ T : Finset (Fin n) with j ∈ T, q T := by
              refine Finset.sum_bij (fun T _ => insert j T) ?_ ?_ ?_ ?_
              · intro T _; simp
              · intro T₁ hT₁ T₂ hT₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
                have := congrArg (fun S => S.erase j) heq
                simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
              · intro T hT
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
                exact ⟨T.erase j, by simp, Finset.insert_erase hT⟩
              · intro _ _; rfl
          _ = ∑ T : Finset (Fin n) with j ∈ T ∧ Disjoint T A, ∑ S : Finset (Fin n) with S \ A = T, p S := by
              dsimp [q]; rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun T _ => by by_cases h1 : j ∈ T <;> by_cases h2 : Disjoint T A <;> simp [h1, h2]
          _ = ∑ S : Finset (Fin n) with j ∈ S, p S := by
              have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun S : Finset (Fin n) => j ∈ S)
                (t := Finset.univ.filter fun T : Finset (Fin n) => j ∈ T ∧ Disjoint T A)
                (g := fun S => S \ A) (f := p) ?_
              · rw [← hfib]; refine Finset.sum_congr rfl fun T hT => ?_
                have ⟨hjT, _⟩ := (Finset.mem_filter.mp hT).2
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hS; refine ⟨?_, hS⟩; rw [← hS] at hjT; exact (Finset.mem_sdiff.mp hjT).1
                · exact fun h => h.2
              · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
                exact ⟨Finset.mem_sdiff.mpr ⟨hS, hj⟩, Finset.sdiff_disjoint⟩
      have hsum_ab : ∑ T : ι, (a T + b T) = 1 := by
        rw [← hsub_eq (fun T => q T + q (insert j T))]
        have htot : ∑ T : Finset (Fin n) with j ∉ T, (q T + q (insert j T)) = ∑ T : Finset (Fin n), q T := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => j ∉ T)]
          congr 1; symm
          refine Finset.sum_bij (fun T _ => T.erase j) ?_ ?_ ?_ ?_
          · intro T _; simp
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT₁ hT₂
            have := congrArg (insert j) heq
            simpa [Finset.insert_erase hT₁, Finset.insert_erase hT₂] using this
          · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            exact ⟨insert j T, by simp, Finset.erase_insert hT⟩
          · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT
            rw [Finset.insert_erase hT]
        rw [htot]; dsimp [q]; rw [← Finset.sum_filter]
        rw [Finset.sum_fiberwise_of_maps_to (g := fun S => S \ A)
          (t := Finset.univ.filter fun T : Finset (Fin n) => Disjoint T A)
          (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩) p, hp1]
      have hsum_a : ∑ T : ι, a T = 1 - ∑ S : Finset (Fin n) with j ∈ S, p S := by
        rw [Finset.sum_add_distrib] at hsum_ab; linarith
      rw [hlhs]; rw [hsum_a, hsum_b, hsum_ab] at hjens
      have hL1 : Real.negMulLog 1 = 0 := by simp [Real.negMulLog]
      rw [hL1, sub_zero] at hjens
      unfold h2; linarith
    rw [hHA] at ih; rw [hHins]; linarith

private theorem thm3_block_peeling {n : ℕ} (f : (Fin n → Bool) → Bool) (Z : Finset (Fin n)) :
    let s : (Fin n → Bool) → ℂ := fun x => (sgn (f x) : ℂ)
    let r (z x : Fin n → Bool) : ℂ := s fun i => if i ∈ Z then z i else x i
    let iz := ∑ i ∈ Z, ∑ S : Finset (Fin n) with i ∈ S, Pc s S
    let hc := ∑ T : Finset (Fin n) with Disjoint T Z,
      Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, Pc s S)
    hc ≤ 2 * iz + avg (fun z => ∑ S : Finset (Fin n), Real.negMulLog (Pc (r z) S)) ∧
    (∑ S : Finset (Fin n), Real.negMulLog (Pc s S)) - hc ≤
      ∑ i ∈ Z, h2 (∑ S : Finset (Fin n) with i ∈ S, Pc s S) ∧
    iz + avg (fun z => ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (r z) S) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * Pc s S := by
  intro s r iz hc
  let h : (Fin n → Bool) → ℝ := sgn ∘ f
  let rz : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun z x => h fun i => if i ∈ Z then z i else x i
  have hPs : ∀ S, Pc s S = fh h S ^ 2 := fun S => Pc_ofReal h S
  have hPr : ∀ z S, Pc (r z) S = fh (rz z) S ^ 2 := fun z S => Pc_ofReal (rz z) S
  have hp_sum1 : ∑ S : Finset (Fin n), Pc s S = 1 := by
    rw [parseval_complex]
    have h1 : ∀ x, ‖s x‖ ^ 2 = 1 := fun x => by
      dsimp [s]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact sgn_sq (f x)
    simp_rw [h1]; exact avg_const 1
  -- For each T with Disjoint T Z, analyze u_T(z) := fh (rz z) T
  have hu_fh : ∀ (T : Finset (Fin n)), Disjoint T Z → ∀ S : Finset (Fin n),
      fh (fun z => fh (rz z) T) S = if S ⊆ Z then fh h (S ∪ T) else 0 := by
    intro T hTZ S
    have hrew : (fun z => fh (rz z) T) = fun z => ∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z :=
      funext fun z => by rw [fh_restr_eq h Z z T, if_pos hTZ]
    rw [hrew]
    have hlin : avg (fun z => (∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z) * chi S z) =
        ∑ R ∈ Z.powerset, fh h (R ∪ T) * avg (fun z => chi R z * chi S z) := by
      simp_rw [Finset.sum_mul, avg_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [← avg_const_mul]; exact congrArg avg (funext fun z => by ring)
    change avg (fun z => (∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z) * chi S z) = _
    rw [hlin]; simp_rw [avg_chi_mul_chi]
    by_cases hSZ : S ⊆ Z
    · rw [if_pos hSZ, Finset.sum_eq_single S]
      · simp
      · intro R _ hRS; simp [hRS]
      · intro hnot; exact absurd (Finset.mem_powerset.mpr hSZ) hnot
    · rw [if_neg hSZ]
      refine Finset.sum_eq_zero fun R hR => ?_
      have hRS : R ≠ S := fun heq => hSZ (heq ▸ Finset.mem_powerset.mp hR)
      simp [hRS]
  have hu_parseval : ∀ T : Finset (Fin n), Disjoint T Z →
      avg (fun z => fh (rz z) T ^ 2) = ∑ S : Finset (Fin n) with S \ Z = T, fh h S ^ 2 := by
    intro T hTZ
    rw [← parseval (fun z => fh (rz z) T)]
    simp_rw [hu_fh T hTZ]
    have hsq : ∀ R : Finset (Fin n), (if R ⊆ Z then fh h (R ∪ T) else 0) ^ 2 =
        if R ⊆ Z then fh h (R ∪ T) ^ 2 else 0 := fun R => by split_ifs <;> simp
    simp_rw [hsq, ← Finset.sum_filter]
    refine Finset.sum_bij (fun R _ => R ∪ T) ?_ ?_ ?_ ?_
    · intro R hR; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hiR | hiT, hiZ⟩
        · exact absurd (hR hiR) hiZ
        · exact hiT
      · intro hiT; exact ⟨Or.inr hiT, Finset.disjoint_left.mp hTZ hiT⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR₁ hR₂
      ext i
      have hi := Finset.ext_iff.mp heq i
      simp only [Finset.mem_union] at hi
      constructor
      · intro hi1; rcases hi.mp (Or.inl hi1) with h2 | hT
        · exact h2
        · exact absurd (hR₁ hi1) (Finset.disjoint_left.mp hTZ hT)
      · intro hi2; rcases hi.mpr (Or.inl hi2) with h1 | hT
        · exact h1
        · exact absurd (hR₂ hi2) (Finset.disjoint_left.mp hTZ hT)
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨S ∩ Z, by simp, ?_⟩
      rw [← hS]; ext i; simp; tauto
    · intro _ _; rfl
  have hu_dirE : ∀ T : Finset (Fin n), Disjoint T Z →
      dirE (fun z => fh (rz z) T) =
        ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * fh h S ^ 2 := by
    intro T hTZ
    rw [dirE_eq_sum_card (fun z => fh (rz z) T)]
    simp_rw [hu_fh T hTZ]
    have hsq : ∀ R : Finset (Fin n), (R.card : ℝ) * (if R ⊆ Z then fh h (R ∪ T) else 0) ^ 2 =
        if R ⊆ Z then (R.card : ℝ) * fh h (R ∪ T) ^ 2 else 0 := fun R => by split_ifs <;> simp
    simp_rw [hsq, ← Finset.sum_filter]
    refine Finset.sum_bij (fun R _ => R ∪ T) ?_ ?_ ?_ ?_
    · intro R hR; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hiR | hiT, hiZ⟩
        · exact absurd (hR hiR) hiZ
        · exact hiT
      · intro hiT; exact ⟨Or.inr hiT, Finset.disjoint_left.mp hTZ hiT⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR₁ hR₂
      ext i; have hi := Finset.ext_iff.mp heq i; simp only [Finset.mem_union] at hi
      constructor
      · intro hi1; rcases hi.mp (Or.inl hi1) with h2 | hT
        · exact h2
        · exact absurd (hR₁ hi1) (Finset.disjoint_left.mp hTZ hT)
      · intro hi2; rcases hi.mpr (Or.inl hi2) with h1 | hT
        · exact h1
        · exact absurd (hR₂ hi2) (Finset.disjoint_left.mp hTZ hT)
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨S ∩ Z, by simp, ?_⟩
      rw [← hS]; ext i; simp; tauto
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
      have hinter : (R ∪ T) ∩ Z = R := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hiR | hiT, hiZ⟩
          · exact hiR
          · exact absurd hiZ (Finset.disjoint_left.mp hTZ hiT)
        · intro hiR; exact ⟨Or.inl hiR, hR hiR⟩
      rw [hinter]
  have hiz_eq : iz = ∑ S : Finset (Fin n), ((S ∩ Z).card : ℝ) * fh h S ^ 2 := by
    dsimp [iz]; simp_rw [hPs, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1; rw [show (Z.filter fun i => i ∈ S) = S ∩ Z by ext i; simp [and_comm]]
  -- Part A: hc ≤ 2 * iz + avg (H ∘ r)
  have hpartA : hc ≤ 2 * iz + avg (fun z => ∑ S : Finset (Fin n), Real.negMulLog (Pc (r z) S)) := by
    have hT_lsi : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => Disjoint T Z),
        Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, fh h S ^ 2) ≤
        avg (fun z => Real.negMulLog (fh (rz z) T ^ 2)) +
        2 * ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * fh h S ^ 2 := by
      intro T hT
      have hTZ : Disjoint T Z := (Finset.mem_filter.mp hT).2
      have hlsi := gross_lsi_negMulLog n (fun z => fh (rz z) T)
      rw [hu_parseval T hTZ, hu_dirE T hTZ] at hlsi; exact hlsi
    have hsum := Finset.sum_le_sum hT_lsi
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← avg_sum] at hsum
    have hhc : hc = ∑ T : Finset (Fin n) with Disjoint T Z,
        Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, fh h S ^ 2) := by
      dsimp [hc]; refine Finset.sum_congr rfl fun T _ => congrArg Real.negMulLog (Finset.sum_congr rfl fun S _ => hPs S)
    have hfib : ∑ T : Finset (Fin n) with Disjoint T Z,
        ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * fh h S ^ 2 = iz := by
      rw [hiz_eq]
      exact Finset.sum_fiberwise_of_maps_to (g := fun S => S \ Z)
        (t := Finset.univ.filter fun T : Finset (Fin n) => Disjoint T Z)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩) _
    have hr_ent : ∀ z : Fin n → Bool,
        ∑ T : Finset (Fin n) with Disjoint T Z, Real.negMulLog (fh (rz z) T ^ 2) =
        ∑ S : Finset (Fin n), Real.negMulLog (Pc (r z) S) := fun z => by
      simp_rw [hPr z]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hnot => ?_
      have hnotD : ¬ Disjoint T Z := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [fh_restr_eq h Z z T, if_neg hnotD]; simp
    simp_rw [hr_ent] at hsum; rw [← hhc, hfib] at hsum; linarith
  -- Part B: H s - hc ≤ ∑ i ∈ Z, h2 (J s i)
  have hpartB : (∑ S : Finset (Fin n), Real.negMulLog (Pc s S)) - hc ≤
      ∑ i ∈ Z, h2 (∑ S : Finset (Fin n) with i ∈ S, Pc s S) :=
    ent_sdiff_subadd (Pc s) (fun _ => sq_nonneg _) hp_sum1 Z
  -- Part C: iz + avg (I ∘ r) = I s
  have hpartC : iz + avg (fun z => ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (r z) S) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * Pc s S := by
    have hr_I : ∀ z : Fin n → Bool,
        ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (r z) S =
        ∑ T : Finset (Fin n) with Disjoint T Z, (T.card : ℝ) * fh (rz z) T ^ 2 := fun z => by
      simp_rw [hPr z]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hnot => ?_
      have hnotD : ¬ Disjoint T Z := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [fh_restr_eq h Z z T, if_neg hnotD]; simp
    simp_rw [hr_I, avg_sum, avg_const_mul]
    have hrew : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => Disjoint T Z),
        (T.card : ℝ) * avg (fun z => fh (rz z) T ^ 2) =
        ∑ S : Finset (Fin n) with S \ Z = T, ((S \ Z).card : ℝ) * fh h S ^ 2 := fun T hT => by
      rw [hu_parseval T (Finset.mem_filter.mp hT).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl hrew, Finset.sum_fiberwise_of_maps_to (g := fun S => S \ Z)
      (t := Finset.univ.filter fun T : Finset (Fin n) => Disjoint T Z)
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩) _]
    rw [hiz_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcard : (S ∩ Z).card + (S \ Z).card = S.card := by
      rw [add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S Z),
        Finset.sdiff_union_inter]
    rw [hPs S, ← add_mul, ← Nat.cast_add, hcard]
  exact ⟨hpartA, hpartB, hpartC⟩

/-! ### Part 4: Real `(A)+(B)+(C)` Lens-8 Universal Harmonic Floor & Exact `AND_n` Quantization (`#219` Thm L8-1) -/

private lemma harm_superadd_two {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    a₁ * b₁ / (a₁ + b₁) + a₂ * b₂ / (a₂ + b₂) ≤
      (a₁ + a₂) * (b₁ + b₂) / ((a₁ + a₂) + (b₁ + b₂)) := by
  rcases (add_nonneg ha₁ hb₁).eq_or_lt with h10 | h1pos
  · have ha1 : a₁ = 0 := by linarith
    have hb1 : b₁ = 0 := by linarith
    simp [ha1, hb1]
  rcases (add_nonneg ha₂ hb₂).eq_or_lt with h20 | h2pos
  · have ha2 : a₂ = 0 := by linarith
    have hb2 : b₂ = 0 := by linarith
    simp [ha2, hb2]
  have htot : 0 < (a₁ + a₂) + (b₁ + b₂) := by linarith
  rw [div_add_div _ _ h1pos.ne' h2pos.ne', div_le_div_iff₀ (mul_pos h1pos h2pos) htot]
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]

private lemma harm_superadd_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i / (a i + b i) ≤
      (∑ i ∈ s, a i) * (∑ i ∈ s, b i) / ((∑ i ∈ s, a i) + ∑ i ∈ s, b i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have ha_x := ha x (Finset.mem_insert_self x s)
    have hb_x := hb x (Finset.mem_insert_self x s)
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hA_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha_s
    have hB_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb_s
    calc a x * b x / (a x + b x) + ∑ i ∈ s, a i * b i / (a i + b i)
        ≤ a x * b x / (a x + b x) +
            (∑ i ∈ s, a i) * (∑ i ∈ s, b i) / ((∑ i ∈ s, a i) + ∑ i ∈ s, b i) :=
          add_le_add le_rfl (ih ha_s hb_s)
      _ ≤ (a x + ∑ i ∈ s, a i) * (b x + ∑ i ∈ s, b i) /
            ((a x + ∑ i ∈ s, a i) + (b x + ∑ i ∈ s, b i)) :=
          harm_superadd_two ha_x hb_x hA_nn hB_nn

private lemma harm_mono_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb : 0 ≤ b) :
    a₁ * b / (a₁ + b) ≤ a₂ * b / (a₂ + b) := by
  have ha₂ : 0 ≤ a₂ := le_trans ha₁ ha
  rcases (add_nonneg ha₁ hb).eq_or_lt with h10 | h1pos
  · have h1 : a₁ = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2]
  · have h2pos : 0 < a₂ + b := by linarith
    rw [div_le_div_iff₀ h1pos h2pos]; nlinarith [sq_nonneg b]

private theorem thm4_lens8_abc {n : ℕ} (O : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hO : O * Oᵀ = 1)
    (hA : ∀ U T, O ∅ T * O U T = O ∅ (symmDiff T U) * O U (symmDiff T U)) :
    let p T := O ∅ T ^ 2
    let V := 1 - p ∅
    0 < V →
    p ∅ ≤ (∑ S : Finset (Fin n) with S ≠ ∅,
      ∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ S, p S * p T / (p S + p T)) / 2 ∧
    Real.sqrt (4 - 3 * V) ≤ ∑ S : Finset (Fin n) with S ≠ ∅, Real.sqrt (p S) ∧
    (2 ≤ n → ∀ α : ℝ, (∀ S ≠ ∅, p S = α) → (2 : ℝ) ^ ((2 : ℤ) - 2 * n) ≤ α) := by
  intro p V hVpos
  have hp_nn : ∀ T, 0 ≤ p T := fun T => sq_nonneg _
  have hOtO : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have hrow : ∀ U W : Finset (Fin n), ∑ T : Finset (Fin n), O U T * O W T = if U = W then 1 else 0 := by
    intro U W
    have h := congrFun (congrFun hO U) W
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hcol : ∀ T W : Finset (Fin n), ∑ U : Finset (Fin n), O U T * O U W = if T = W then 1 else 0 := by
    intro T W
    have h := congrFun (congrFun hOtO T) W
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hp_sum : ∑ T : Finset (Fin n), p T = 1 := by
    have h := hrow ∅ ∅
    simpa [p, sq] using h
  have hV_eq : ∑ T : Finset (Fin n) with T ≠ ∅, p T = V := by
    have h := hp_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h
    have hfilt : (Finset.univ.filter fun T : Finset (Fin n) => T ≠ ∅) = Finset.univ.erase ∅ := by
      ext T; simp
    rw [hfilt]; dsimp [V]; linarith
  have h0s : ∀ X : Finset (Fin n), symmDiff ∅ X = X := fun X => by ext i; simp [Finset.mem_symmDiff]
  have hcol0 : ∑ U : Finset (Fin n) with U ≠ ∅, O U ∅ ^ 2 = V := by
    have h := hcol ∅ ∅
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h
    have hfilt : (Finset.univ.filter fun U : Finset (Fin n) => U ≠ ∅) = Finset.univ.erase ∅ := by
      ext U; simp
    rw [hfilt]; dsimp [V, p]; simp only [↓reduceIte, sq] at h ⊢; linarith
  let hU (U T : Finset (Fin n)) : ℝ := p T * p (symmDiff T U) / (p T + p (symmDiff T U))
  let RU (U : Finset (Fin n)) : ℝ := (∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ U, hU U T) / 2
  have hhU_nn : ∀ U T, 0 ≤ hU U T := fun U T =>
    div_nonneg (mul_nonneg (hp_nn _) (hp_nn _)) (add_nonneg (hp_nn _) (hp_nn _))
  have hRU_nn : ∀ U, 0 ≤ RU U := fun U =>
    div_nonneg (Finset.sum_nonneg fun T _ => hhU_nn U T) (by norm_num)
  -- Master pointwise bound for every U ≠ ∅
  have hmaster_U : ∀ U : Finset (Fin n), U ≠ ∅ →
      p ∅ * O U ∅ ^ 2 ≤ hU U ∅ * RU U / (hU U ∅ + RU U) := by
    intro U hUne
    let B : Finset (Fin n) → ℝ := fun T => O ∅ T * O U T
    have hB_symm : ∀ T, B (symmDiff T U) = B T := fun T => (hA U T).symm
    have hB_sum0 : ∑ T : Finset (Fin n), B T = 0 := by
      have h := hrow ∅ U; rw [if_neg hUne.symm] at h; exact h
    have hBU_eq : B U = B ∅ := by
      have := hB_symm ∅; rwa [h0s U] at this
    let S_rem : Finset (Finset (Fin n)) := Finset.univ.filter fun T => T ≠ ∅ ∧ T ≠ U
    have h2B0 : 2 * B ∅ = -(∑ T ∈ S_rem, B T) := by
      have hpart : ∑ T : Finset (Fin n), B T = B ∅ + B U + ∑ T ∈ S_rem, B T := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hUne, Finset.mem_univ U⟩), add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr (by ext T; simp [S_rem, and_comm]) fun _ _ => rfl
      rw [hpart, hBU_eq] at hB_sum0; linarith
    let cU : Finset (Fin n) → ℝ := fun T => if hU U T = 0 then 0 else B T / Real.sqrt (hU U T)
    have hB_fact : ∀ T, B T = Real.sqrt (hU U T) * cU T := fun T => by
      dsimp [cU]; split_ifs with h0
      · rw [h0, Real.sqrt_zero, zero_mul]
        have hzero : p T = 0 ∨ p (symmDiff T U) = 0 := by
          dsimp [hU] at h0
          rcases div_eq_zero_iff.mp h0 with hmul | hadd
          · exact mul_eq_zero.mp hmul
          · left; linarith [hp_nn T, hp_nn (symmDiff T U)]
        rcases hzero with h1 | h2
        · have : O ∅ T = 0 := sq_eq_zero_iff.mp h1
          dsimp [B]; rw [this, zero_mul]
        · have : O ∅ (symmDiff T U) = 0 := sq_eq_zero_iff.mp h2
          rw [← hB_symm T]; dsimp [B]; rw [this, zero_mul]
      · have hpos : 0 < hU U T := lt_of_le_of_ne (hhU_nn U T) (Ne.symm h0)
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hcU_sq : ∀ T, cU T ^ 2 ≤ O U T ^ 2 + O U (symmDiff T U) ^ 2 := fun T => by
      dsimp [cU]; split_ifs with h0
      · norm_num; positivity
      · have hpos : 0 < hU U T := lt_of_le_of_ne (hhU_nn U T) (Ne.symm h0)
        have hpT_pos : 0 < p T := by
          by_contra hle; have h1 : p T = 0 := le_antisymm (not_lt.mp hle) (hp_nn T)
          dsimp [hU] at h0; exact h0 (by simp [h1])
        have hpTU_pos : 0 < p (symmDiff T U) := by
          by_contra hle; have h1 : p (symmDiff T U) = 0 := le_antisymm (not_lt.mp hle) (hp_nn _)
          dsimp [hU] at h0; exact h0 (by simp [h1])
        rw [div_pow, Real.sq_sqrt hpos.le]
        have hBT2 : B T ^ 2 = p T * O U T ^ 2 := by dsimp [B, p]; ring
        have hBTU2 : B T ^ 2 = p (symmDiff T U) * O U (symmDiff T U) ^ 2 := by
          rw [← hB_symm T]; dsimp [B, p]; ring
        have hsum_eq : (O U T ^ 2 + O U (symmDiff T U) ^ 2) * hU U T = B T ^ 2 := by
          dsimp [hU]
          have hadd : p T + p (symmDiff T U) ≠ 0 := (add_pos hpT_pos hpTU_pos).ne'
          field_simp [hadd]
          nlinarith [hBT2, hBTU2]
        rw [div_le_iff₀ hpos]; linarith
    have hsum_cU : ∑ T ∈ S_rem, cU T ^ 2 ≤ 2 * (1 - O U ∅ ^ 2 - O U U ^ 2) := by
      calc ∑ T ∈ S_rem, cU T ^ 2
          ≤ ∑ T ∈ S_rem, (O U T ^ 2 + O U (symmDiff T U) ^ 2) := Finset.sum_le_sum fun T _ => hcU_sq T
        _ = (∑ T ∈ S_rem, O U T ^ 2) + ∑ T ∈ S_rem, O U (symmDiff T U) ^ 2 := Finset.sum_add_distrib
        _ = 2 * ∑ T ∈ S_rem, O U T ^ 2 := by
            have hbij : ∑ T ∈ S_rem, O U (symmDiff T U) ^ 2 = ∑ T ∈ S_rem, O U T ^ 2 := by
              refine Finset.sum_bij (fun T _ => symmDiff T U) ?_ ?_ ?_ ?_
              · intro T hT; simp only [S_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
                refine ⟨fun h => hT.2 (symmDiff_eq_bot.mp h), fun h => hT.1 ?_⟩
                have := congrArg (fun X => symmDiff X U) h; simpa using this
              · intro T₁ _ T₂ _ heq; have := congrArg (fun X => symmDiff X U) heq; simpa using this
              · intro T hT; refine ⟨symmDiff T U, ?_, by simp⟩
                simp only [S_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
                refine ⟨fun h => hT.2 (symmDiff_eq_bot.mp h), fun h => hT.1 ?_⟩
                have := congrArg (fun X => symmDiff X U) h; simpa using this
              · intro _ _; rfl
            rw [hbij]; ring
        _ = 2 * (1 - O U ∅ ^ 2 - O U U ^ 2) := by
            have hnorm := hrow U U
            have hpart : ∑ T : Finset (Fin n), O U T ^ 2 = O U ∅ ^ 2 + O U U ^ 2 + ∑ T ∈ S_rem, O U T ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hUne, Finset.mem_univ U⟩), add_assoc]
              congr 1; congr 1
              refine Finset.sum_congr (by ext T; simp [S_rem, and_comm]) fun _ _ => rfl
            simp only [↓reduceIte, sq] at hnorm hpart ⊢; linarith
    have hcs : (∑ T ∈ S_rem, B T) ^ 2 ≤ (∑ T ∈ S_rem, hU U T) * (∑ T ∈ S_rem, cU T ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S_rem (fun T => Real.sqrt (hU U T)) cU
      have h1 : ∑ T ∈ S_rem, Real.sqrt (hU U T) * cU T = ∑ T ∈ S_rem, B T :=
        Finset.sum_congr rfl fun T _ => (hB_fact T).symm
      have h2 : ∑ T ∈ S_rem, Real.sqrt (hU U T) ^ 2 = ∑ T ∈ S_rem, hU U T :=
        Finset.sum_congr rfl fun T _ => Real.sq_sqrt (hhU_nn U T)
      rw [h1, h2] at h; exact h
    have hB0_sq : B ∅ ^ 2 ≤ RU U * (1 - O U ∅ ^ 2 - O U U ^ 2) := by
      have hsum_hU : ∑ T ∈ S_rem, hU U T = 2 * RU U := by dsimp [RU, S_rem]; ring
      have h4 : 4 * B ∅ ^ 2 ≤ (2 * RU U) * (2 * (1 - O U ∅ ^ 2 - O U U ^ 2)) := by
        have h1 : 4 * B ∅ ^ 2 = (∑ T ∈ S_rem, B T) ^ 2 := by
          calc 4 * B ∅ ^ 2 = (2 * B ∅) ^ 2 := by ring
            _ = (-(∑ T ∈ S_rem, B T)) ^ 2 := by rw [h2B0]
            _ = (∑ T ∈ S_rem, B T) ^ 2 := neg_sq _
        have h2 := le_trans hcs (mul_le_mul_of_nonneg_left hsum_cU (Finset.sum_nonneg fun T _ => hhU_nn U T))
        rw [hsum_hU] at h2; linarith
      linarith
    have hB0_eq : B ∅ ^ 2 = p ∅ * O U ∅ ^ 2 := by dsimp [B, p]; ring
    rw [← hB0_eq]
    rcases (hhU_nn U ∅).eq_or_lt with h0 | hpos
    · have hB0_zero : B ∅ = 0 := by
        have hzero : p ∅ = 0 ∨ p U = 0 := by
          dsimp [hU] at h0; rw [h0s U] at h0
          rcases div_eq_zero_iff.mp h0.symm with hmul | hadd
          · exact mul_eq_zero.mp hmul
          · left; linarith [hp_nn ∅, hp_nn U]
        rcases hzero with h1 | h2
        · have : O ∅ ∅ = 0 := sq_eq_zero_iff.mp h1; dsimp [B]; rw [this, zero_mul]
        · have : O ∅ U = 0 := sq_eq_zero_iff.mp h2; rw [← hBU_eq]; dsimp [B]; rw [this, zero_mul]
      rw [hB0_zero, zero_pow (by norm_num : 2 ≠ 0)]; exact div_nonneg (mul_nonneg (hhU_nn U ∅) (hRU_nn U)) (add_nonneg (hhU_nn U ∅) (hRU_nn U))
    · have hp0_pos : 0 < p ∅ := by
        by_contra hle; have h1 : p ∅ = 0 := le_antisymm (not_lt.mp hle) (hp_nn ∅)
        dsimp [hU] at hpos; rw [h1, zero_mul, zero_div] at hpos; exact lt_irrefl 0 hpos
      have hpU_pos : 0 < p U := by
        by_contra hle; have h1 : p U = 0 := le_antisymm (not_lt.mp hle) (hp_nn U)
        dsimp [hU] at hpos; rw [h0s U, h1, mul_zero, zero_div] at hpos; exact lt_irrefl 0 hpos
      have hOU_sum : (O U ∅ ^ 2 + O U U ^ 2) * hU U ∅ = B ∅ ^ 2 := by
        dsimp [hU]; rw [h0s U]
        have hB1 : B ∅ ^ 2 = p ∅ * O U ∅ ^ 2 := by dsimp [B, p]; ring
        have hB2 : B ∅ ^ 2 = p U * O U U ^ 2 := by rw [← hBU_eq]; dsimp [B, p]; ring
        field_simp [(add_pos hp0_pos hpU_pos).ne']
        nlinarith [hB1, hB2]
      have hden_pos : 0 < hU U ∅ + RU U := by linarith [hRU_nn U]
      rw [le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hB0_sq hpos.le
      nlinarith [hOU_sum]
  -- Sum master bound over U ≠ ∅
  have hsum_master : p ∅ * V ≤
      ∑ U : Finset (Fin n) with U ≠ ∅, hU U ∅ * RU U / (hU U ∅ + RU U) := by
    rw [← hcol0, Finset.mul_sum]
    exact Finset.sum_le_sum fun U hU' => hmaster_U U (Finset.mem_filter.mp hU').2
  -- Identify R := ∑_{U≠∅} RU U = (1/2) ∑_{S≠∅} ∑_{T≠∅, T≠S} p S p T / (p S + p T)
  set R_tot := (∑ S : Finset (Fin n) with S ≠ ∅,
      ∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ S, p S * p T / (p S + p T)) / 2
  have hR_eq : ∑ U : Finset (Fin n) with U ≠ ∅, RU U = R_tot := by
    dsimp [RU, R_tot]; rw [← Finset.sum_div]; congr 1
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨symmDiff q.2 q.1, q.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨U, T⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨fun h => hq.2.2 (symmDiff_eq_bot.mp h), hq.2.1, fun h => hq.1 ?_⟩
      have := congrArg (fun X => symmDiff T X) h; simpa [symmDiff_symmDiff_cancel_left] using this.symm
    · rintro ⟨U₁, T₁⟩ _ ⟨U₂, T₂⟩ _ heq
      have hT : T₁ = T₂ := by injection heq
      have hS : symmDiff T₁ U₁ = symmDiff T₂ U₂ := by injection heq
      subst hT
      have hU' := congrArg (fun X => symmDiff T₁ X) hS
      simp only [symmDiff_symmDiff_cancel_left] at hU'
      exact Sigma.ext hU' (heq_of_eq rfl)
    · rintro ⟨S, T⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨⟨symmDiff T S, T⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => hq.2.2 (symmDiff_eq_bot.mp h), hq.2.1, fun h => hq.1 ?_⟩
        have := congrArg (fun X => symmDiff T X) h
        simpa [symmDiff_symmDiff_cancel_left] using this.symm
      · simp [symmDiff_symmDiff_cancel_left]
    · rintro ⟨U, T⟩ _; dsimp [hU]; ring
  -- Part 4a: Universal harmonic floor p ∅ ≤ R_tot
  have hpart4a : p ∅ ≤ R_tot := by
    set A_sum := ∑ U : Finset (Fin n) with U ≠ ∅, hU U ∅
    have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun U _ => hhU_nn U ∅
    have hR_nn : 0 ≤ R_tot := by rw [← hR_eq]; exact Finset.sum_nonneg fun U _ => hRU_nn U
    have hA_le_V : A_sum ≤ V := by
      rw [← hV_eq]
      refine Finset.sum_le_sum fun U _ => ?_
      dsimp [hU]; rw [h0s U]
      rcases (add_nonneg (hp_nn ∅) (hp_nn U)).eq_or_lt with h0 | hpos
      · have : p U = 0 := by linarith [hp_nn ∅, hp_nn U]
        simp [this]
      · rw [div_le_iff₀ hpos]; nlinarith [hp_nn ∅, hp_nn U]
    have hsup := harm_superadd_finset (Finset.univ.filter fun U : Finset (Fin n) => U ≠ ∅)
      (fun U => hU U ∅) RU (fun U _ => hhU_nn U ∅) (fun U _ => hRU_nn U)
    rw [hR_eq] at hsup
    have hmono := harm_mono_left hA_nn hA_le_V hR_nn
    have h1 : p ∅ * V ≤ V * R_tot / (V + R_tot) := le_trans hsum_master (le_trans hsup hmono)
    have hVR_pos : 0 < V + R_tot := by linarith
    rw [le_div_iff₀ hVR_pos] at h1
    have h2 : p ∅ * V * V ≤ R_tot * V * V := by
      have hV1 : 1 - p ∅ = V := rfl
      nlinarith only [h1, hV1]
    have h3 : p ∅ * V ≤ R_tot * V := le_of_mul_le_mul_right h2 hVpos
    exact le_of_mul_le_mul_right h3 hVpos
  -- Part 4b: Universal l^1 floor √(4 - 3 V) ≤ ∑_{S≠∅} √(p S)
  have hpart4b : Real.sqrt (4 - 3 * V) ≤ ∑ S : Finset (Fin n) with S ≠ ∅, Real.sqrt (p S) := by
    have hamhm : ∀ S T : Finset (Fin n), p S * p T / (p S + p T) ≤ Real.sqrt (p S) * Real.sqrt (p T) / 2 := by
      intro S T
      rcases (add_nonneg (hp_nn S) (hp_nn T)).eq_or_lt with h0 | hpos
      · have hS : p S = 0 := by linarith [hp_nn S, hp_nn T]
        simp [hS]
      · rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        have hsq : (Real.sqrt (p S) * Real.sqrt (p T)) ^ 2 = p S * p T := by
          rw [mul_pow, Real.sq_sqrt (hp_nn S), Real.sq_sqrt (hp_nn T)]
        have hge : 2 * (Real.sqrt (p S) * Real.sqrt (p T)) ≤ p S + p T := by
          nlinarith [sq_nonneg (Real.sqrt (p S) - Real.sqrt (p T)),
            Real.sq_sqrt (hp_nn S), Real.sq_sqrt (hp_nn T)]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (p S)) (Real.sqrt_nonneg (p T))]
    have hR_le : R_tot ≤ ((∑ S : Finset (Fin n) with S ≠ ∅, Real.sqrt (p S)) ^ 2 - V) / 4 := by
      set L1 := ∑ S : Finset (Fin n) with S ≠ ∅, Real.sqrt (p S)
      have hsq_split : ∑ S : Finset (Fin n) with S ≠ ∅,
            ∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ S, Real.sqrt (p S) * Real.sqrt (p T) =
          L1 ^ 2 - V := by
        have h1 : L1 ^ 2 = ∑ S : Finset (Fin n) with S ≠ ∅,
            ∑ T : Finset (Fin n) with T ≠ ∅, Real.sqrt (p S) * Real.sqrt (p T) := by
          dsimp [L1]; rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
        have h2 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅),
            ∑ T : Finset (Fin n) with T ≠ ∅, Real.sqrt (p S) * Real.sqrt (p T) =
            p S + ∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ S, Real.sqrt (p S) * Real.sqrt (p T) := by
          intro S hS
          rw [← Finset.add_sum_erase _ _ hS, Real.mul_self_sqrt (hp_nn S)]
          congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T; simp [and_comm]
        rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, hV_eq]; ring
      have hle1 : ∑ S : Finset (Fin n) with S ≠ ∅,
            ∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ S, p S * p T / (p S + p T) ≤
          (∑ S : Finset (Fin n) with S ≠ ∅,
            ∑ T : Finset (Fin n) with T ≠ ∅ ∧ T ≠ S, Real.sqrt (p S) * Real.sqrt (p T)) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun S _ => ?_
        rw [Finset.sum_div]; exact Finset.sum_le_sum fun T _ => hamhm S T
      rw [hsq_split] at hle1; dsimp [R_tot]; linarith
    have h4m3V : 4 - 3 * V ≤ (∑ S : Finset (Fin n) with S ≠ ∅, Real.sqrt (p S)) ^ 2 := by
      have hp0_eq : p ∅ = 1 - V := by dsimp [V]; ring
      linarith
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun S _ => Real.sqrt_nonneg _, h4m3V⟩
  -- Part 4c: Exact AND_n quantization for constant p S = α (S ≠ ∅), n ≥ 2
  have hpart4c : 2 ≤ n → ∀ α : ℝ, (∀ S ≠ ∅, p S = α) → (2 : ℝ) ^ ((2 : ℤ) - 2 * n) ≤ α := by
    intro hn2 α hα
    set N : ℝ := (2 : ℝ) ^ n
    have hN_card : ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) = N := by
      simp [N]
    have hN_ge4 : 4 ≤ N := by
      dsimp [N]
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
    have hcard_ne : ((Finset.univ.filter fun S : Finset (Fin n) => S ≠ ∅).card : ℝ) = N - 1 := by
      have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S ≠ ∅) = Finset.univ.erase ∅ := by
        ext S; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ ∅),
        Nat.cast_sub (Finset.one_le_card.mpr ⟨∅, Finset.mem_univ ∅⟩), Nat.cast_one, hN_card]
    have hV_α : V = (N - 1) * α := by
      rw [← hV_eq, Finset.sum_congr rfl fun S hS => hα S (Finset.mem_filter.mp hS).2,
        Finset.sum_const, nsmul_eq_mul, hcard_ne]
    have hα_pos : 0 < α := by nlinarith
    have hp0_α : p ∅ = 1 - (N - 1) * α := by dsimp [V] at hV_α; linarith
    have hzpow : (2 : ℝ) ^ ((2 : ℤ) - 2 * (n : ℤ)) = 4 / N ^ 2 := by
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      rw [zpow_sub₀ h2ne, show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, zpow_ofNat, pow_mul]
      dsimp [N]
      have h4 : ((2 : ℝ) ^ 2) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h4]; norm_num
    rw [hzpow, div_le_iff₀ (by positivity : 0 < N ^ 2)]
    rcases (hp_nn ∅).eq_or_lt with hp0_zero | hp0_pos
    · have h1 : (N - 1) * α = 1 := by linarith
      nlinarith [sq_nonneg (N - 2)]
    · have hRU_val : ∀ U : Finset (Fin n), U ≠ ∅ → RU U = (N - 2) * α / 4 := by
        intro U hUne
        have hcard_rem : ((Finset.univ.filter fun T : Finset (Fin n) => T ≠ ∅ ∧ T ≠ U).card : ℝ) = N - 2 := by
          have hfilt : (Finset.univ.filter fun T : Finset (Fin n) => T ≠ ∅ ∧ T ≠ U) =
              (Finset.univ.erase ∅).erase U := by ext T; simp [and_comm]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hUne, Finset.mem_univ U⟩),
            Finset.card_erase_of_mem (Finset.mem_univ ∅)]
          have h2le : 2 ≤ (Finset.univ : Finset (Finset (Fin n))).card := by
            have : (4 : ℝ) ≤ ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) := by rw [hN_card]; exact hN_ge4
            exact_mod_cast (by linarith : (2 : ℝ) ≤ ((Finset.univ : Finset (Finset (Fin n))).card : ℝ))
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hN_card]; norm_num; ring
        have hterm : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T ≠ ∅ ∧ T ≠ U),
            hU U T = α / 2 := by
          intro T hT
          have ⟨hT0, hTU⟩ := (Finset.mem_filter.mp hT).2
          have hsym_ne : symmDiff T U ≠ ∅ := fun h => hTU (symmDiff_eq_bot.mp h)
          dsimp [hU]; rw [hα T hT0, hα (symmDiff T U) hsym_ne]
          field_simp [hα_pos.ne']; ring
        dsimp [RU]; rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_rem]; ring
      have hhU_val : ∀ U : Finset (Fin n), U ≠ ∅ → hU U ∅ = p ∅ * α / (p ∅ + α) := by
        intro U hUne; dsimp [hU]; rw [h0s U, hα U hUne]
      set h0 := p ∅ * α / (p ∅ + α)
      set R0 := (N - 2) * α / 4
      have hterm_eq : ∀ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ≠ ∅),
          hU U ∅ * RU U / (hU U ∅ + RU U) = h0 * R0 / (h0 + R0) := by
        intro U hU'; have hUne := (Finset.mem_filter.mp hU').2
        rw [hhU_val U hUne, hRU_val U hUne]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, hcard_ne, hV_α] at hsum_master
      have hNm1 : 0 < N - 1 := by linarith only [hN_ge4]
      have h1 : p ∅ * α ≤ h0 * R0 / (h0 + R0) := by nlinarith only [hsum_master, hNm1]
      have hh0_pos : 0 < h0 := div_pos (mul_pos hp0_pos hα_pos) (add_pos hp0_pos hα_pos)
      have hR0_nn : 0 ≤ R0 := by dsimp [R0]; nlinarith only [hN_ge4, hα_pos]
      have hden_pos : 0 < h0 + R0 := by linarith only [hh0_pos, hR0_nn]
      rw [le_div_iff₀ hden_pos] at h1
      have hh0_mul : (p ∅ + α) * h0 = p ∅ * α := by dsimp [h0]; field_simp [(add_pos hp0_pos hα_pos).ne']
      have h2 : p ∅ * α * ((p ∅ + α) * (h0 + R0)) ≤ p ∅ * α * R0 := by
        have hm := mul_le_mul_of_nonneg_left h1 (add_pos hp0_pos hα_pos).le
        have hlhs : (p ∅ + α) * (p ∅ * α * (h0 + R0)) = p ∅ * α * ((p ∅ + α) * (h0 + R0)) := by ring
        have hrhs : (p ∅ + α) * (h0 * R0) = p ∅ * α * R0 := by rw [← mul_assoc, hh0_mul]
        linarith only [hm, hlhs, hrhs]
      have h3 : (p ∅ + α) * (h0 + R0) ≤ R0 := le_of_mul_le_mul_left h2 (mul_pos hp0_pos hα_pos)
      have h4 : p ∅ * α + (p ∅ + α) * R0 ≤ R0 := by
        have hexp : (p ∅ + α) * (h0 + R0) = p ∅ * α + (p ∅ + α) * R0 := by
          rw [mul_add, hh0_mul]
        linarith only [h3, hexp]
      have h5 : p ∅ * α ≤ (1 - (p ∅ + α)) * R0 := by linarith only [h4]
      have h6 : 1 - (p ∅ + α) = (N - 2) * α := by linarith only [hp0_α]
      rw [h6] at h5
      have h7 : p ∅ * α ≤ ((N - 2) ^ 2 * α / 4) * α := by
        have : (N - 2) * α * R0 = ((N - 2) ^ 2 * α / 4) * α := by dsimp [R0]; ring
        linarith only [h5, this]
      have h8 : p ∅ ≤ (N - 2) ^ 2 * α / 4 := le_of_mul_le_mul_right h7 hα_pos
      have h9 : 4 * (1 - (N - 1) * α) ≤ (N - 2) ^ 2 * α := by linarith only [h8, hp0_α]
      have h10 : 4 * (N - 1) + (N - 2) ^ 2 = N ^ 2 := by ring
      nlinarith only [h9, h10]
  exact ⟨hpart4a, hpart4b, hpart4c⟩

/-! ### Part 5: Exact Gated-Parity `g_{r,D}` Spectrum (`#222` Thm 3.1) -/

private lemma sum_powerset_card {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    ∑ R ∈ A.powerset, (R.card : ℝ) = (A.card : ℝ) * (2 : ℝ) ^ A.card / 2 := by
  have hbij : ∑ R ∈ A.powerset, ((A \ R).card : ℝ) = ∑ R ∈ A.powerset, (R.card : ℝ) := by
    refine Finset.sum_bij (fun R _ => A \ R) ?_ ?_ ?_ ?_
    · intro R _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro R₁ hR₁ R₂ hR₂ heq
      have h1 := Finset.mem_powerset.mp hR₁
      have h2 := Finset.mem_powerset.mp hR₂
      have := congrArg (fun X => A \ X) heq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro R hR
      exact ⟨A \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩
    · intro _ _; rfl
  have hadd : 2 * ∑ R ∈ A.powerset, (R.card : ℝ) = ∑ R ∈ A.powerset, (A.card : ℝ) := by
    calc 2 * ∑ R ∈ A.powerset, (R.card : ℝ)
        = (∑ R ∈ A.powerset, (R.card : ℝ)) + ∑ R ∈ A.powerset, ((A \ R).card : ℝ) := by
          rw [two_mul, hbij]
      _ = ∑ R ∈ A.powerset, ((R.card : ℝ) + ((A \ R).card : ℝ)) := (Finset.sum_add_distrib).symm
      _ = ∑ R ∈ A.powerset, (A.card : ℝ) := by
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [← Nat.cast_add, add_comm R.card _, Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hR)]
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hadd
  linarith

private theorem thm5_gated_parity (r D : ℕ) (g : (Fin (r + D) → Bool) → Bool)
    (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hg : ∀ x, sgn (g x) = if ∀ i : Fin r, x (Fin.castAdd D i) = true
      then ∏ j : Fin D, sgn (x (Fin.natAdd r j)) else 1) :
    totalInfluence g = (2 : ℝ)⁻¹ ^ r * ((r : ℝ) + (D : ℝ)) ∧
    (2 : ℝ)⁻¹ ^ r * (D : ℝ) ^ 2 ≤ ∑ S : Finset (Fin (r + D)), (S.card : ℝ) ^ 2 * fourier g S ^ 2 ∧
    ∑ S : Finset (Fin (r + D)), Real.negMulLog (fourier g S ^ 2) ≤ 4 * Real.log 2 * totalInfluence g := by
  let Uset : Finset (Fin (r + D)) := Finset.univ.image (Fin.castAdd D)
  let Vset : Finset (Fin (r + D)) := Finset.univ.image (Fin.natAdd r)
  have hU_card : Uset.card = r := by
    dsimp [Uset]; rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]; simp
  have hV_card : Vset.card = D := by
    dsimp [Vset]; rw [Finset.card_image_of_injective _ (Fin.natAdd_injective D r)]; simp
  have hUV_disj : Disjoint Uset Vset := by
    rw [Finset.disjoint_left]; intro k hkU hkV
    simp only [Uset, Vset, Finset.mem_image, Finset.mem_univ, true_and] at hkU hkV
    obtain ⟨i, rfl⟩ := hkU; obtain ⟨j, hj⟩ := hkV
    have hlt : (Fin.castAdd D i).val < r := by simp [i.isLt]
    have hge : r ≤ (Fin.natAdd r j).val := Nat.le_add_right r j.val
    rw [hj] at hge; omega
  have hUV_univ : Uset ∪ Vset = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hk : k.val < r
    · left; simp only [Uset, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · right; simp only [Vset, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨k.val - r, by omega⟩, Fin.ext (by simp; omega)⟩
  have hV_ne : Vset ≠ ∅ := by
    intro h; have := congrArg Finset.card h; rw [hV_card, Finset.card_empty] at this; omega
  let Af : (Fin (r + D) → Bool) → ℝ := fun x => ∏ i ∈ Uset, (1 - sgn (x i)) / 2
  have hAf_val : ∀ x, Af x = if ∀ i : Fin r, x (Fin.castAdd D i) = true then 1 else 0 := by
    intro x; dsimp [Af]
    by_cases hall : ∀ i : Fin r, x (Fin.castAdd D i) = true
    · rw [if_pos hall]
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [Uset, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨i, rfl⟩ := hk; rw [hall i]; norm_num [sgn]
    · rw [if_neg hall]; push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) ?_
      have hfalse : x (Fin.castAdd D i) = false := Bool.eq_false_iff.mpr hi
      rw [hfalse]; norm_num [sgn]
  have hchiV : ∀ x, chi Vset x = ∏ j : Fin D, sgn (x (Fin.natAdd r j)) := fun x => by
    unfold chi; dsimp [Vset]
    exact Finset.prod_image fun a _ b _ h => Fin.natAdd_injective D r h
  have hsg : ∀ x, sgn (g x) = 1 - Af x + Af x * chi Vset x := fun x => by
    rw [hg x, hAf_val x, hchiV x]; split_ifs <;> ring
  have hAf_exp : ∀ x, Af x = (2 : ℝ)⁻¹ ^ r * ∑ T ∈ Uset.powerset, (-1 : ℝ) ^ T.card * chi T x := by
    intro x; dsimp [Af]
    have h1 : ∏ i ∈ Uset, (1 - sgn (x i)) / 2 = (2 : ℝ)⁻¹ ^ Uset.card * ∏ i ∈ Uset, (1 + (-sgn (x i))) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [h1, hU_card, Finset.prod_one_add]
    congr 1; refine Finset.sum_congr rfl fun T _ => ?_
    unfold chi; rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hfhA : ∀ S : Finset (Fin (r + D)),
      fh Af S = if S ⊆ Uset then (2 : ℝ)⁻¹ ^ r * (-1 : ℝ) ^ S.card else 0 := by
    intro S; unfold fh; simp_rw [hAf_exp]
    have hlin : avg (fun x => ((2 : ℝ)⁻¹ ^ r * ∑ T ∈ Uset.powerset, (-1 : ℝ) ^ T.card * chi T x) * chi S x) =
        (2 : ℝ)⁻¹ ^ r * ∑ T ∈ Uset.powerset, (-1 : ℝ) ^ T.card * avg (fun x => chi T x * chi S x) := by
      have h1 : ∀ x, ((2 : ℝ)⁻¹ ^ r * ∑ T ∈ Uset.powerset, (-1 : ℝ) ^ T.card * chi T x) * chi S x =
          (2 : ℝ)⁻¹ ^ r * ∑ T ∈ Uset.powerset, (-1 : ℝ) ^ T.card * (chi T x * chi S x) := fun x => by
        rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun T _ => by ring
      simp_rw [h1, avg_const_mul, avg_sum, avg_const_mul]
    rw [hlin]; simp_rw [avg_chi_mul_chi]
    by_cases hSU : S ⊆ Uset
    · rw [if_pos hSU, Finset.sum_eq_single S]
      · simp
      · intro T _ hTS; simp [hTS]
      · intro hnot; exact absurd (Finset.mem_powerset.mpr hSU) hnot
    · rw [if_neg hSU, mul_eq_zero]; right
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTS : T ≠ S := fun heq => hSU (heq ▸ Finset.mem_powerset.mp hT)
      simp [hTS]
  have hsym_sub : ∀ S : Finset (Fin (r + D)), symmDiff S Vset ⊆ Uset ↔ Vset ⊆ S := by
    intro S; constructor
    · intro hsub i hiV
      by_contra hiS
      have hmem : i ∈ symmDiff S Vset := Finset.mem_symmDiff.mpr (Or.inr ⟨hiV, hiS⟩)
      exact Finset.disjoint_left.mp hUV_disj (hsub hmem) hiV
    · intro hVS i hi
      have hiU : i ∈ Uset ∨ i ∈ Vset := by
        have := Finset.mem_univ i; rw [← hUV_univ, Finset.mem_union] at this; exact this
      rcases hiU with hU | hV
      · exact hU
      · exfalso
        rcases Finset.mem_symmDiff.mp hi with ⟨_, hnotV⟩ | ⟨_, hnotS⟩
        · exact hnotV hV
        · exact hnotS (hVS hV)
  have hfourier_eq : ∀ S : Finset (Fin (r + D)), fourier g S = fh (sgn ∘ g) S := fun S => by
    unfold S_wpc_entropy_influence_conjecture.fourier fh avg chi; simp only [Function.comp_apply, one_div, inv_pow]
  have hspec : ∀ S : Finset (Fin (r + D)),
      fourier g S = (if S = ∅ then 1 else 0) -
        (if S ⊆ Uset then (2 : ℝ)⁻¹ ^ r * (-1 : ℝ) ^ S.card else 0) +
        (if Vset ⊆ S then (2 : ℝ)⁻¹ ^ r * (-1 : ℝ) ^ (symmDiff S Vset).card else 0) := by
    intro S; rw [hfourier_eq]; unfold fh
    have hpt : ∀ x, (sgn ∘ g) x * chi S x =
        chi S x - Af x * chi S x + Af x * chi (symmDiff S Vset) x := fun x => by
      simp only [Function.comp_apply, hsg x]
      have hcm : chi Vset x * chi S x = chi (symmDiff S Vset) x := by
        rw [mul_comm, chi_mul_chi]
      linarith [show Af x * chi Vset x * chi S x = Af x * (chi Vset x * chi S x) by ring,
        congrArg (Af x * ·) hcm]
    simp_rw [hpt, avg_add, avg_sub]
    change avg (chi S) - fh Af S + fh Af (symmDiff S Vset) = _
    rw [avg_chi, hfhA S, hfhA (symmDiff S Vset)]
    by_cases hVS : Vset ⊆ S
    · rw [if_pos ((hsym_sub S).mpr hVS), if_pos hVS]
    · rw [if_neg (fun h => hVS ((hsym_sub S).mp h)), if_neg hVS]
  have hdisj_cases : ∀ S : Finset (Fin (r + D)), S ⊆ Uset → ¬ Vset ⊆ S := fun S hSU hVS => by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hV_ne
    exact Finset.disjoint_left.mp hUV_disj (hSU (hVS hv)) hv
  have hsq_val : ∀ S : Finset (Fin (r + D)),
      fourier g S ^ 2 =
        if S = ∅ then (1 - (2 : ℝ)⁻¹ ^ r) ^ 2
        else if S ⊆ Uset ∨ Vset ⊆ S then ((2 : ℝ)⁻¹ ^ r) ^ 2
        else 0 := by
    intro S; rw [hspec S]
    by_cases h0 : S = ∅
    · subst h0; rw [if_pos rfl, if_pos rfl, if_pos (Finset.empty_subset Uset),
        if_neg (hdisj_cases ∅ (Finset.empty_subset Uset))]; simp
    · rw [if_neg h0, if_neg h0]
      by_cases hSU : S ⊆ Uset
      · rw [if_pos (Or.inl hSU), if_pos hSU, if_neg (hdisj_cases S hSU)]
        simp only [zero_sub, add_zero, neg_sq, mul_pow,
          show ((-1 : ℝ) ^ S.card) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, mul_one]
      · by_cases hVS : Vset ⊆ S
        · rw [if_pos (Or.inr hVS), if_neg hSU, if_pos hVS]
          simp only [sub_zero, zero_add, mul_pow,
            show ((-1 : ℝ) ^ (symmDiff S Vset).card) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, mul_one]
        · rw [if_neg (not_or.mpr ⟨hSU, hVS⟩), if_neg hSU, if_neg hVS]; norm_num
  -- Helper to sum any function F over all S via the three disjoint regions
  have hsum_decomp : ∀ F : Finset (Fin (r + D)) → ℝ, (∀ S, fourier g S ^ 2 = 0 → F S = 0) →
      ∑ S : Finset (Fin (r + D)), F S =
        F ∅ + (∑ R ∈ Uset.powerset.erase ∅, F R) + ∑ R ∈ Uset.powerset, F (R ∪ Vset) := by
    intro F hF0
    let A1 := Uset.powerset.erase ∅
    let A2 := Uset.powerset.image (· ∪ Vset)
    have h0_A1 : (∅ : Finset (Fin (r + D))) ∉ A1 := Finset.notMem_erase ∅ _
    have h0_A2 : (∅ : Finset (Fin (r + D))) ∉ A2 := by
      simp only [A2, Finset.mem_image]; rintro ⟨R, _, hR⟩
      exact hV_ne (Finset.union_eq_empty.mp hR).2
    have hA1_A2 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]; intro S hS1 hS2
      have hSU : S ⊆ Uset := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS1)
      simp only [A2, Finset.mem_image] at hS2
      obtain ⟨R, _, rfl⟩ := hS2
      exact hdisj_cases (R ∪ Vset) hSU Finset.subset_union_right
    have hA2_sum : ∑ S ∈ A2, F S = ∑ R ∈ Uset.powerset, F (R ∪ Vset) := by
      dsimp [A2]; refine Finset.sum_image fun R₁ hR₁ R₂ hR₂ heq => ?_
      have h1 := Finset.mem_powerset.mp hR₁; have h2 := Finset.mem_powerset.mp hR₂
      ext i; have hi := Finset.ext_iff.mp heq i; simp only [Finset.mem_union] at hi
      constructor
      · intro hi1; rcases hi.mp (Or.inl hi1) with h | hV
        · exact h
        · exact absurd hV (Finset.disjoint_left.mp hUV_disj (h1 hi1))
      · intro hi2; rcases hi.mpr (Or.inl hi2) with h | hV
        · exact h
        · exact absurd hV (Finset.disjoint_left.mp hUV_disj (h2 hi2))
    have hsub : ∑ S ∈ insert ∅ (A1 ∪ A2), F S = ∑ S : Finset (Fin (r + D)), F S := by
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      apply hF0 S; rw [hsq_val S]
      have hS0 : S ≠ ∅ := by rintro rfl; exact hnot (Finset.mem_insert_self ∅ _)
      have hnotU : ¬ S ⊆ Uset := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_union_left A2
        (Finset.mem_erase.mpr ⟨hS0, Finset.mem_powerset.mpr h⟩)))
      have hnotV : ¬ Vset ⊆ S := fun h => by
        apply hnot; refine Finset.mem_insert_of_mem (Finset.mem_union_right A1 ?_)
        simp only [A2, Finset.mem_image, Finset.mem_powerset]
        refine ⟨S \ Vset, ?_, Finset.sdiff_union_of_subset h⟩
        intro i hi; have h1 := Finset.mem_sdiff.mp hi
        have hu : i ∈ Uset ∨ i ∈ Vset := by
          have := Finset.mem_univ i; rw [← hUV_univ, Finset.mem_union] at this; exact this
        exact hu.resolve_right h1.2
      rw [if_neg hS0, if_neg (by push Not; exact ⟨hnotU, hnotV⟩)]
    rw [← hsub, Finset.sum_insert (by simp [h0_A1, h0_A2]), Finset.sum_union hA1_A2, hA2_sum]; ring
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  -- Part 5a: totalInfluence g = 2⁻¹ ^ r * (r + D)
  have hI_val : totalInfluence g = (2 : ℝ)⁻¹ ^ r * ((r : ℝ) + (D : ℝ)) := by
    unfold totalInfluence
    rw [hsum_decomp (fun S => (S.card : ℝ) * fourier g S ^ 2) (fun S h => by rw [h, mul_zero])]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    have h1 : ∑ R ∈ Uset.powerset.erase ∅, (R.card : ℝ) * fourier g R ^ 2 =
        ((2 : ℝ)⁻¹ ^ r) ^ 2 * ∑ R ∈ Uset.powerset, (R.card : ℝ) := by
      have hterm : ∀ R ∈ Uset.powerset.erase ∅, (R.card : ℝ) * fourier g R ^ 2 =
          ((2 : ℝ)⁻¹ ^ r) ^ 2 * (R.card : ℝ) := fun R hR => by
        rw [hsq_val R, if_neg (Finset.ne_of_mem_erase hR),
          if_pos (Or.inl (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hR)))]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1; rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Uset)]; simp
    have h2 : ∑ R ∈ Uset.powerset, ((R ∪ Vset).card : ℝ) * fourier g (R ∪ Vset) ^ 2 =
        ((2 : ℝ)⁻¹ ^ r) ^ 2 * ((∑ R ∈ Uset.powerset, (R.card : ℝ)) + (D : ℝ) * (2 : ℝ) ^ r) := by
      have hterm : ∀ R ∈ Uset.powerset, ((R ∪ Vset).card : ℝ) * fourier g (R ∪ Vset) ^ 2 =
          ((2 : ℝ)⁻¹ ^ r) ^ 2 * ((R.card : ℝ) + (D : ℝ)) := fun R hR => by
        have hne : R ∪ Vset ≠ ∅ := fun h => hV_ne (Finset.union_eq_empty.mp h).2
        have hdisj : Disjoint R Vset := Disjoint.mono_left (Finset.mem_powerset.mp hR) hUV_disj
        rw [hsq_val (R ∪ Vset), if_neg hne, if_pos (Or.inr Finset.subset_union_right),
          Finset.card_union_of_disjoint hdisj, hV_card, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_powerset, hU_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [h1, h2, sum_powerset_card Uset, hU_card, inv_pow]
    field_simp [h2r_pos.ne']; ring
  -- Part 5b: 2⁻¹ ^ r * D ^ 2 ≤ E(g)
  have hE_val : (2 : ℝ)⁻¹ ^ r * (D : ℝ) ^ 2 ≤
      ∑ S : Finset (Fin (r + D)), (S.card : ℝ) ^ 2 * fourier g S ^ 2 := by
    rw [hsum_decomp (fun S => (S.card : ℝ) ^ 2 * fourier g S ^ 2) (fun S h => by rw [h, mul_zero])]
    have hnn1 : 0 ≤ ((∅ : Finset (Fin (r + D))).card : ℝ) ^ 2 * fourier g ∅ ^ 2 +
        ∑ R ∈ Uset.powerset.erase ∅, (R.card : ℝ) ^ 2 * fourier g R ^ 2 :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have h2 : (2 : ℝ)⁻¹ ^ r * (D : ℝ) ^ 2 ≤
        ∑ R ∈ Uset.powerset, ((R ∪ Vset).card : ℝ) ^ 2 * fourier g (R ∪ Vset) ^ 2 := by
      have hterm : ∀ R ∈ Uset.powerset, ((2 : ℝ)⁻¹ ^ r) ^ 2 * (D : ℝ) ^ 2 ≤
          ((R ∪ Vset).card : ℝ) ^ 2 * fourier g (R ∪ Vset) ^ 2 := fun R hR => by
        have hne : R ∪ Vset ≠ ∅ := fun h => hV_ne (Finset.union_eq_empty.mp h).2
        have hdisj : Disjoint R Vset := Disjoint.mono_left (Finset.mem_powerset.mp hR) hUV_disj
        rw [hsq_val (R ∪ Vset), if_neg hne, if_pos (Or.inr Finset.subset_union_right),
          Finset.card_union_of_disjoint hdisj, hV_card, Nat.cast_add]
        have hsq_le : (D : ℝ) ^ 2 ≤ ((R.card : ℝ) + (D : ℝ)) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) R.card, Nat.cast_nonneg (α := ℝ) D]
        have := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ((2 : ℝ)⁻¹ ^ r)); linarith
      calc (2 : ℝ)⁻¹ ^ r * (D : ℝ) ^ 2
          = ∑ _R ∈ Uset.powerset, ((2 : ℝ)⁻¹ ^ r) ^ 2 * (D : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_powerset, hU_card, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat, inv_pow]; field_simp [h2r_pos.ne']
        _ ≤ ∑ R ∈ Uset.powerset, ((R ∪ Vset).card : ℝ) ^ 2 * fourier g (R ∪ Vset) ^ 2 :=
            Finset.sum_le_sum hterm
    linarith
  -- Part 5c: H_full(g) ≤ 4 * log 2 * I(g)
  have hH_val : ∑ S : Finset (Fin (r + D)), Real.negMulLog (fourier g S ^ 2) ≤
      4 * Real.log 2 * totalInfluence g := by
    rw [hsum_decomp (fun S => Real.negMulLog (fourier g S ^ 2)) (fun S h => by rw [h]; simp)]
    have h0_bd : Real.negMulLog (fourier g ∅ ^ 2) ≤ 4 * Real.log 2 * ((2 : ℝ)⁻¹ ^ r * (D : ℝ)) := by
      rw [hsq_val ∅, if_pos rfl]
      have h1 : Real.negMulLog ((1 - (2 : ℝ)⁻¹ ^ r) ^ 2) ≤ 1 - (1 - (2 : ℝ)⁻¹ ^ r) ^ 2 :=
        negMulLog_le_one_sub (sq_nonneg _)
      have h2 : 1 - (1 - (2 : ℝ)⁻¹ ^ r) ^ 2 ≤ 2 * (2 : ℝ)⁻¹ ^ r := by nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ r)]
      have hlog2 : 2 ≤ 4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hpow_nn : 0 ≤ (2 : ℝ)⁻¹ ^ r := by positivity
      have h3 : 2 * (2 : ℝ)⁻¹ ^ r ≤ 4 * Real.log 2 * (2 : ℝ)⁻¹ ^ r :=
        mul_le_mul_of_nonneg_right hlog2 hpow_nn
      have h4 : 4 * Real.log 2 * (2 : ℝ)⁻¹ ^ r ≤ 4 * Real.log 2 * ((2 : ℝ)⁻¹ ^ r * (D : ℝ)) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * Real.log 2) hpow_nn]
      linarith
    have hL_pow : Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2) = ((2 : ℝ)⁻¹ ^ r) ^ 2 * (2 * (r : ℝ) * Real.log 2) := by
      unfold Real.negMulLog; rw [Real.log_pow, Real.log_pow, Real.log_inv]; push_cast; ring
    have h1_sum : ∑ R ∈ Uset.powerset.erase ∅, Real.negMulLog (fourier g R ^ 2) ≤
        ((2 : ℝ) ^ r) * Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2) := by
      have hterm : ∀ R ∈ Uset.powerset.erase ∅,
          Real.negMulLog (fourier g R ^ 2) = Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2) := fun R hR => by
        rw [hsq_val R, if_neg (Finset.ne_of_mem_erase hR),
          if_pos (Or.inl (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hR)))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Uset.powerset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ r := by
        have : (Uset.powerset.erase ∅).card ≤ Uset.powerset.card := Finset.card_erase_le
        rw [Finset.card_powerset, hU_card] at this; exact_mod_cast this
      have hL_nn : 0 ≤ Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2) := by rw [hL_pow]; positivity
      exact mul_le_mul_of_nonneg_right hcard_le hL_nn
    have h2_sum : ∑ R ∈ Uset.powerset, Real.negMulLog (fourier g (R ∪ Vset) ^ 2) =
        ((2 : ℝ) ^ r) * Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2) := by
      have hterm : ∀ R ∈ Uset.powerset,
          Real.negMulLog (fourier g (R ∪ Vset) ^ 2) = Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2) := fun R _ => by
        have hne : R ∪ Vset ≠ ∅ := fun h => hV_ne (Finset.union_eq_empty.mp h).2
        rw [hsq_val (R ∪ Vset), if_neg hne, if_pos (Or.inr Finset.subset_union_right)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, hU_card,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hnonempty : 2 * ((2 : ℝ) ^ r * Real.negMulLog (((2 : ℝ)⁻¹ ^ r) ^ 2)) =
        4 * Real.log 2 * ((2 : ℝ)⁻¹ ^ r * (r : ℝ)) := by
      rw [hL_pow, inv_pow]; field_simp [h2r_pos.ne']; ring
    rw [hI_val]; linarith
  exact ⟨hI_val, hE_val, hH_val⟩

end OMA.FEIR28H1

/-- **Complete unconditional proof of `OMA.R_wpc_entropy_influence_conjecture_R28.H1`**. -/
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R28.H1 := by
  refine ⟨fun n => ?_, fun r D g hr hD hg => OMA.FEIR28H1.thm5_gated_parity r D g hr hD hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a: L²-unit degree-entropy + exact Multinomial-KL
    intro f hf
    exact OMA.FEIR28H1.thm1_multinom_deg f hf
  · -- Part 1b + 2a: S¹ I^{(4)}-mixture + sharp energy squaring
    intro f hf
    have hmix := OMA.FEIR28H1.thm1_i4_mixture f hf
    have henergy := OMA.FEIR28H1.thm2_s1_energy_sq f hf
    exact ⟨hmix.1, hmix.2, henergy⟩
  · -- Part 2b: Discrete gradient L⁴ inequality
    intro v M hv
    exact OMA.FEIR28H1.thm2_grad_l4 v M hv
  · -- Part 3: Boolean degree-entropy, Spectral-Spread FEI, Gate-5 Twin, & Block-Peeling
    intro f
    let s : (Fin n → Bool) → ℂ := fun x => (OMA.S_wpc_entropy_influence_conjecture.sgn (f x) : ℂ)
    have hs_unit : OMA.FEIR28H1.avg (fun x => ‖s x‖ ^ 2) = 1 := by
      have h1 : ∀ x, ‖s x‖ ^ 2 = 1 := fun x => by
        dsimp [s]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact OMA.FEIR28H1.sgn_sq (f x)
      simp_rw [h1]; exact OMA.FEIR28H1.avg_const 1
    obtain ⟨hdeg_u, hK1_nn, hid⟩ := OMA.FEIR28H1.thm1_multinom_deg s hs_unit
    have hPc_real : ∀ S : Finset (Fin n),
        OMA.FEIR28H1.Pc s S = OMA.FEIR28H1.fh (OMA.S_wpc_entropy_influence_conjecture.sgn ∘ f) S ^ 2 :=
      fun S => OMA.FEIR28H1.Pc_ofReal _ S
    have hvar : Real.negMulLog (1 - OMA.FEIR28H1.Pc s ∅) ≤
        (2 * Real.log 2) * ∑ S : Finset (Fin n), (S.card : ℝ) * OMA.FEIR28H1.Pc s S := by
      simpa only [hPc_real] using OMA.FEIR28H1.negMulLog_var_bool_le f
    have hdeg_b : ∑ k ∈ Finset.range (n + 1),
          Real.negMulLog (∑ S : Finset (Fin n) with S.card = k, OMA.FEIR28H1.Pc s S) ≤
        (2 * Real.log 2 + Real.log (1 + Real.exp 1)) *
          ∑ S : Finset (Fin n), (S.card : ℝ) * OMA.FEIR28H1.Pc s S := by
      linarith
    have hspread : ∑ S : Finset (Fin n), Real.negMulLog (OMA.FEIR28H1.Pc s S) ≤
        (2 * Real.log 2 + Real.log (1 + Real.exp 1) + 1) *
          (∑ S : Finset (Fin n), (S.card : ℝ) * OMA.FEIR28H1.Pc s S) +
        OMA.FEIR28H1.perspEnt (fun i => ∑ S : Finset (Fin n) with i ∈ S, OMA.FEIR28H1.Pc s S) -
        ∑ S : Finset (Fin n), (S.card : ℝ) * OMA.FEIR28H1.Pc s S * Real.log (S.card : ℝ) := by
      have hstirl : ∑ S : Finset (Fin n),
            ((S.card : ℝ) * OMA.FEIR28H1.Pc s S * Real.log (S.card : ℝ) -
             (S.card : ℝ) * OMA.FEIR28H1.Pc s S) ≤
          ∑ S : Finset (Fin n), OMA.FEIR28H1.Pc s S * Real.log (S.card.factorial : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        have hmul := mul_le_mul_of_nonneg_left (OMA.FEIR28H1.stirling_lower S.card)
          (sq_nonneg ‖OMA.FEIR28H1.fhc s S‖)
        change _ ≤ OMA.FEIR28H1.Pc s S * Real.log (S.card.factorial : ℝ)
        dsimp [OMA.FEIR28H1.Pc] at hmul ⊢; linarith
      rw [Finset.sum_sub_distrib] at hstirl
      linarith
    have hgate5 := OMA.FEIR28H1.thm3_gate5_twin f
    have hpeel := fun Z => OMA.FEIR28H1.thm3_block_peeling f Z
    exact ⟨hdeg_b, hspread, hgate5, hpeel⟩
  · -- Part 4: Real (A)+(B)+(C) Lens-8 floor & AND_n quantization
    intro O hO hA
    exact OMA.FEIR28H1.thm4_lens8_abc O hO hA
