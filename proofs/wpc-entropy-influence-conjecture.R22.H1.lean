import OMAReductions.R_wpc_entropy_influence_conjecture_R22

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R22.H1`
(Arbitrary-Degree Level-`≤ D` `(*)` + Soft-`A` `Φ*`-Orlicz–Hodge Primal–Dual Equivalence)

We prove all three conjuncts of `OMA.R_wpc_entropy_influence_conjecture_R22.H1` unconditionally:

1. **Arbitrary-Degree Level-`≤ D` Entropic Dirichlet Inequality (`thm_O2_primal`)**:
   For every `n`, every `D ≥ 1`, every `η ∈ (0, 1]`, and every (arbitrary-degree!) real function
   `f : (Fin n → Bool) → ℝ` with `∀ x, |f x| ≤ 1`,
   `∑_{1 ≤ |S| ≤ D} negMulLog (f̂(S)²) ≤ exp η · J(f) + (exp η · (2 D / η + 2) + 1) · I(f)`,
   with **ZERO `D`-factor on `J(f)`**.
   Proof: (i) Shearer/Shannon subadditivity via Gibbs against the marginal product measure gives
   `H_{≤ D}(f) ≤ ∑_i negMulLog (w_i) + I(f)`; (ii) self-contained general `(2, r)` Dual Bonami–
   Beckner hypercontractivity (`r = 2 - η / D`, via 2-point AM–GM convexity + 2-component Minkowski)
   gives `w_i ≤ (1 - η / D)^{-(D - 1)} M_{i, r}^{2 / r} ≤ exp η · M_{i, r}^{2 / r}`; (iii) 1-line
   supporting-line Jensen on convex `h_p(y) = negMulLog (y^p) + ((2p - 1)/(p - 1)) y^p` (`p = 2 / r`)
   closes with `C_p = 2 D / η + 1`, plus `negMulLog (λ) ≤ e^{-1} ≤ exp η`.
2. **Bounded-Degree Orlicz–Hodge Dual Bound (`thm_O2_dual`)**:
   For every `n`, `D ≥ 1`, `η ∈ (0, 1]`, mean-zero `ψ` of degree `≤ D`, and `f ∈ [-1, 1]^{2^n}`,
   `⟨f, ψ⟩ - (J(f) + (2 D / η + 6) · I(f)) ≤ exp η · ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))`,
   using `4 + 2 η ≤ 4 exp η`.
3. **Soft-`A` Orlicz–Hodge Primal–Dual Equivalence & Weak Duality (`thm_O1`)**:
   For every `n`, `A ≥ 1`, `c ≥ 3`:
   - exact iff-equivalence between primal Soft-`A` `(*)`
     `H_spec(f) + (3 + 2 log A) Var(f) ≤ A · J(f) + A c · I(f)` and the dual inequality
     `⟨f, ψ⟩ - (J(f) + c · I(f)) ≤ A · ∑_{S ≠ ∅} Φ₃^*(ψ̂(S))` (via `ψ̂(S) = Φ₃'(f̂(S) / A)` and
     exact Fenchel equality `Φ₃^*(Φ₃'(t)) = t Φ₃'(t) - Φ₃(t)` on `[-1, 1]`);
   - weak duality against any flow-residual decomposition `ψ = div H + u`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR22H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 0: Core Definitions and Discrete Fourier Analysis -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => f x * chi S x)

private noncomputable def di {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (f (Function.update x i false) - f (Function.update x i true)) / 2

private noncomputable def entJ {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => Real.negMulLog (di f i x ^ 2))

private noncomputable def dirE {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => di f i x ^ 2)

private noncomputable def phi (t : ℝ) : ℝ := Real.negMulLog (t ^ 2)

private noncomputable def psi (t : ℝ) : ℝ := 2 * t * (Real.log (1 / t ^ 2) + 2)

private noncomputable def Phic (c t : ℝ) : ℝ := Real.negMulLog (t ^ 2) + c * t ^ 2

private noncomputable def cs (c s : ℝ) : ℝ :=
  sSup {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = s * t - (Real.negMulLog (t ^ 2) + c * t ^ 2)}

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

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
    avg g = (avg (fun y => g (Fin.cons false y)) + avg (fun y => g (Fin.cons true y))) / 2 := by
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

private lemma abs_chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : |chi S x| = 1 := by
  unfold chi; rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_sgn (x i)

private lemma abs_fh_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (S : Finset (Fin n)) : |fh f S| ≤ 1 := by
  unfold fh avg
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
  calc 1 / (2 : ℝ) ^ n * |∑ x, f x * chi S x|
      ≤ 1 / (2 : ℝ) ^ n * ∑ x, |f x * chi S x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ n * ∑ _x : Fin n → Bool, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        rw [abs_mul, abs_chi, mul_one]; exact hf x
    _ = 1 := avg_const 1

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
        congr 1; refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := ne_of_mem_of_not_mem hi hj
        simp [hij]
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

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp only [ite_true]
    rw [show chi (∅ : Finset (Fin n)) = fun _ => 1 from funext fun _ => by simp [chi], avg_const]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg : ∀ x, chi S (Function.update x i (!(x i))) = -chi S x := by
      intro x; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hr : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hr]; cases x i <;> simp [sgn]
    have hf := avg_flip i (chi S)
    rw [show (fun x => chi S (Function.update x i (!(x i)))) = fun x => -chi S x from funext hneg,
      show avg (fun x => -chi S x) = -avg (chi S) from by simpa using avg_const_mul (-1) (chi S)] at hf
    linarith

private lemma avg_chi_mul {n : ℕ} (S T : Finset (Fin n)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hmul : ∀ x, chi S x * chi T x = chi (symmDiff S T) x := by
    intro x; unfold chi
    have hS : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
      conv_lhs => rw [← Finset.sdiff_union_inter S T]
      exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
    have hT : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
      conv_lhs => rw [← Finset.sdiff_union_inter T S, Finset.inter_comm T S]
      exact Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S)
    have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => sgn_mul_self (x i)
    rw [hS, hT, symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
    calc (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) *
          ((∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)))
        = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
          ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
      _ = _ := by rw [hsq, mul_one]
  rw [congrArg avg (funext hmul), avg_chi]
  simp

private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  symm
  calc ∑ S : Finset (Fin n), fh g S * chi S x
      = (1 / (2 : ℝ) ^ n) * ∑ S : Finset (Fin n), ∑ y, g y * (chi S y * chi S x) := by
        simp only [fh, avg]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_assoc, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) * ∑ y, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) * (g x * (2 : ℝ) ^ n) := by congr 1; simp [sum_fset_chi]
    _ = g x := by field_simp

private lemma plancherel {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    avg (fun x => f x * g x) = ∑ S : Finset (Fin n), fh f S * fh g S := by
  calc avg (fun x => f x * g x)
      = avg (fun x => ∑ S : Finset (Fin n), fh g S * (f x * chi S x)) :=
        congrArg avg (funext fun x => by
          conv_lhs => rw [fourier_inversion g x]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring)
    _ = ∑ S : Finset (Fin n), fh g S * fh f S := by
        rw [avg_sum]; exact Finset.sum_congr rfl fun S _ => avg_const_mul _ _
    _ = ∑ S : Finset (Fin n), fh f S * fh g S :=
        Finset.sum_congr rfl fun S _ => mul_comm _ _

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  simpa [sq] using (plancherel g g).symm

private lemma fh_sum_chi {n : ℕ} (a : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fh (fun x => ∑ S, a S * chi S x) T = a T := by
  unfold fh
  calc avg (fun x => (∑ S, a S * chi S x) * chi T x)
      = avg (fun x => ∑ S, a S * (chi S x * chi T x)) :=
        congrArg avg (funext fun x => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => by ring)
    _ = ∑ S, a S * avg (fun x => chi S x * chi T x) := by
        rw [avg_sum]; exact Finset.sum_congr rfl fun S _ => avg_const_mul _ _
    _ = a T := by simp [avg_chi_mul]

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
      intro x; rw [di_update_self]; unfold chi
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

private lemma dirE_eq_sum_card {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    dirE g = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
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
  unfold dirE; simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma nabla_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    (f x - f (Function.update x i (!(x i)))) / 2 = sgn (x i) * di f i x := by
  unfold di
  cases hxi : x i
  · have hxf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [sgn, hxf]
  · have hxt : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [sgn, hxt]; ring

private lemma div_adj {n : ℕ} (f h : (Fin n → Bool) → ℝ) (i : Fin n) :
    avg (fun x => f x * ((h x - h (Function.update x i (!(x i)))) / 2)) =
    avg (fun x => (sgn (x i) * di f i x) * h x) := by
  have hflip : avg (fun x => f x * h (Function.update x i (!(x i)))) =
      avg (fun x => f (Function.update x i (!(x i))) * h x) := by
    rw [← avg_flip i (fun x => f x * h (Function.update x i (!(x i))))]
    refine congrArg avg (funext fun x => ?_)
    have hinv : Function.update (Function.update x i (!(x i))) i
        (!(Function.update x i (!(x i)) i)) = x := flip_involutive i x
    rw [hinv]
  calc avg (fun x => f x * ((h x - h (Function.update x i (!(x i)))) / 2))
      = (avg (fun x => f x * h x) - avg (fun x => f x * h (Function.update x i (!(x i))))) / 2 := by
        rw [← avg_sub, show ∀ r : ℝ, r / 2 = (1 / 2) * r from fun _ => by ring, ← avg_const_mul]
        exact congrArg avg (funext fun x => by ring)
    _ = (avg (fun x => f x * h x) - avg (fun x => f (Function.update x i (!(x i))) * h x)) / 2 := by
        rw [hflip]
    _ = avg (fun x => (sgn (x i) * di f i x) * h x) := by
        rw [← avg_sub, show ∀ r : ℝ, r / 2 = (1 / 2) * r from fun _ => by ring, ← avg_const_mul]
        exact congrArg avg (funext fun x => by rw [← nabla_eq]; ring)

/-! ### Part 1: Elementary Entropy, `Φ₃`, and Fenchel Conjugate Lemmas -/

private lemma gibbs_nat {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ x * Real.log (1 / y) + (y - x) := by
  rcases hx.eq_or_lt with rfl | hxp
  · simp [hy.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hy hxp)
    have h2 : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hxp.le
    have h4 : x * (y / x - 1) = y - x := by field_simp
    have h5 : Real.negMulLog x = x * Real.log (1 / x) := by
      unfold Real.negMulLog; rw [one_div, Real.log_inv]; ring
    rw [h5, h2, mul_add]; linarith

private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) : Real.negMulLog p ≤ 1 - p := by
  have := gibbs_nat hp one_pos; simp at this; linarith

private lemma negMulLog_le_exp_neg_one {p : ℝ} (hp : 0 ≤ p) :
    Real.negMulLog p ≤ Real.exp (-1) := by
  have h := gibbs_nat hp (Real.exp_pos (-1))
  rw [one_div, Real.log_inv, Real.log_exp] at h; linarith

private lemma negMulLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  rcases ha.eq_or_lt with rfl | hap
  · simp
  rcases hb.eq_or_lt with rfl | hbp
  · simp
  unfold Real.negMulLog; rw [Real.log_mul hap.ne' hbp.ne']; ring

private lemma psi_zero : psi 0 = 0 := by simp [psi]

private lemma psi_neg (t : ℝ) : psi (-t) = -psi t := by unfold psi; simp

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
  have hpos_nn : ∀ t, 0 < t → t ≤ 1 → 0 ≤ psi t := by
    intro t ht ht1
    have hl : 0 ≤ Real.log (1 / t ^ 2) :=
      Real.log_nonneg (one_le_div (by positivity) |>.mpr (by nlinarith))
    unfold psi; nlinarith
  have hpos_mono : MonotoneOn psi (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · refine (continuousOn_const.mul continuousOn_id).mul (ContinuousOn.add ?_ continuousOn_const)
      exact ContinuousOn.log (continuousOn_const.div (continuousOn_id.pow 2)
        fun t ht => pow_ne_zero 2 ht.1.ne') (fun t ht => div_ne_zero one_ne_zero (pow_ne_zero 2 ht.1.ne'))
    · intro t ht; rw [interior_Ioc] at ht
      exact (hasDerivAt_psi_pos ht.1).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht
      rw [(hasDerivAt_psi_pos ht.1).deriv]
      have ht0 : 0 < t := ht.1
      have hl : 0 ≤ Real.log (1 / t ^ 2) :=
        Real.log_nonneg (one_le_div (by positivity) |>.mpr (by nlinarith [ht.1, ht.2]))
      linarith
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  rcases lt_trichotomy 0 a with hap | rfl | han
  · exact hpos_mono ⟨hap, ha'.2⟩ ⟨lt_of_lt_of_le hap hab, hb'.2⟩ hab
  · rcases hab.eq_or_lt with rfl | hbp
    · exact le_rfl
    · rw [psi_zero]; exact hpos_nn b hbp hb'.2
  · rcases lt_trichotomy 0 b with hbp | rfl | hbn
    · have h1 := hpos_nn (-a) (by linarith) (by linarith); rw [psi_neg] at h1
      linarith [hpos_nn b hbp hb'.2]
    · have h1 := hpos_nn (-a) (by linarith) (by linarith); rw [psi_neg] at h1
      rw [psi_zero]; linarith
    · have h := hpos_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -b ≤ -a)
      rw [psi_neg, psi_neg] at h; linarith

private lemma hasDerivAt_Phi3_ne {t : ℝ} (ht : t ≠ 0) : HasDerivAt (Phic 3) (psi t) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    have h := hasDerivAt_pow 2 t; rwa [Nat.cast_ofNat, pow_one] at h
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s ^ 2)) (2 * t / t ^ 2) t := by
    have h := hsq.log (pow_ne_zero 2 ht); exact h
  have htot : HasDerivAt (fun s : ℝ => -(s ^ 2) * Real.log (s ^ 2) + 3 * s ^ 2)
      (-(2 * t) * Real.log (t ^ 2) + -(t ^ 2) * (2 * t / t ^ 2) + 3 * (2 * t)) t :=
    ((hsq.fun_neg).fun_mul hlog).fun_add (hsq.const_mul 3)
  have hval : -(2 * t) * Real.log (t ^ 2) + -(t ^ 2) * (2 * t / t ^ 2) + 3 * (2 * t) = psi t := by
    unfold psi; rw [one_div, Real.log_inv]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht; field_simp; ring
  rw [hval] at htot; exact htot

private lemma Phi3_tangent {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 1) :
    Phic 3 μ + psi μ * (t - μ) ≤ Phic 3 t := by
  let q : ℝ → ℝ := fun s => Phic 3 s - Phic 3 μ - psi μ * (s - μ)
  suffices h : 0 ≤ q t by simp only [q] at h; linarith
  have hqμ : q μ = 0 := by simp [q]
  have hq_cont : Continuous q := by
    unfold q Phic
    exact (((Real.continuous_negMulLog.comp (continuous_pow 2)).add
      (continuous_const.mul (continuous_pow 2))).sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hq_d : ∀ s, s ≠ 0 → HasDerivAt q (psi s - psi μ) s := fun s hs => by
    have hd : HasDerivAt q (psi s - psi μ * 1) s :=
      ((hasDerivAt_Phi3_ne hs).sub_const (Phic 3 μ)).fun_sub
        (((hasDerivAt_id' s).sub_const μ).const_mul (psi μ))
    rwa [mul_one] at hd
  have hm : ∀ a b, a ≤ b → μ ≤ a → -1 ≤ a → b ≤ 1 → (0 ∉ Set.Ioo a b) → q a ≤ q b := by
    intro a b hab hμa ha1 hb1 h0
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hq_cont.continuousOn ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs; rw [interior_Icc] at hs
      exact (hq_d s (fun h => h0 (h ▸ hs))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; rw [(hq_d s (fun h => h0 (h ▸ hs))).deriv]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [psi_mono hμ hsabs (by linarith [hs.1])]
  have ha : ∀ a b, a ≤ b → b ≤ μ → -1 ≤ a → b ≤ 1 → (0 ∉ Set.Ioo a b) → q b ≤ q a := by
    intro a b hab hbμ ha1 hb1 h0
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hq_cont.continuousOn ?_ ?_
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro s hs; rw [interior_Icc] at hs
      exact (hq_d s (fun h => h0 (h ▸ hs))).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; rw [(hq_d s (fun h => h0 (h ▸ hs))).deriv]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith [psi_mono hsabs hμ (by linarith [hs.2])]
  have ht' := abs_le.mp ht; have hμ' := abs_le.mp hμ
  rcases le_total μ t with hle | hle
  · by_cases h0 : 0 ∈ Set.Ioo μ t
    · linarith [hm μ 0 h0.1.le le_rfl hμ'.1 (by norm_num) (fun h => lt_irrefl 0 h.2),
        hm 0 t h0.2.le h0.1.le (by norm_num) ht'.2 (fun h => lt_irrefl 0 h.1)]
    · linarith [hm μ t hle le_rfl hμ'.1 ht'.2 h0]
  · by_cases h0 : 0 ∈ Set.Ioo t μ
    · linarith [ha 0 μ h0.2.le le_rfl (by norm_num) hμ'.2 (fun h => lt_irrefl 0 h.1),
        ha t 0 h0.1.le h0.2.le ht'.1 (by norm_num) (fun h => lt_irrefl 0 h.2)]
    · linarith [ha t μ hle le_rfl ht'.1 hμ'.2 h0]

private lemma Phi3_jensen {n : ℕ} {u : (Fin n → Bool) → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    Real.negMulLog (fh u ∅ ^ 2) ≤ avg (fun x => Real.negMulLog (u x ^ 2)) +
      3 * avg (fun x => u x ^ 2) := by
  let μ := fh u ∅
  have hμ_eq : μ = avg u := by simp [μ, fh, chi]
  have hμ_abs : |μ| ≤ 1 := by
    rw [hμ_eq, abs_le]
    exact ⟨by linarith [avg_mono (fun x => (abs_le.mp (hu x)).1), avg_const (n := n) (-1)],
      by linarith [avg_mono (fun x => (abs_le.mp (hu x)).2), avg_const (n := n) 1]⟩
  have havg := avg_mono fun x => Phi3_tangent (hu x) hμ_abs
  have hlhs : avg (fun x => Phic 3 μ + psi μ * (u x - μ)) = Phic 3 μ := by
    rw [avg_add, avg_const, avg_const_mul, avg_sub, avg_const, ← hμ_eq]; ring
  have hrhs : avg (fun x => Phic 3 (u x)) =
      avg (fun x => Real.negMulLog (u x ^ 2)) + 3 * avg (fun x => u x ^ 2) := by
    unfold Phic; rw [avg_add, avg_const_mul]
  rw [hlhs, hrhs] at havg; unfold Phic at havg; nlinarith [sq_nonneg μ]

private lemma cs_bddAbove (c s : ℝ) :
    BddAbove {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = s * t - (Real.negMulLog (t ^ 2) + c * t ^ 2)} := by
  refine ⟨|s| - min 0 c, ?_⟩
  rintro r ⟨t, ht, rfl⟩
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hnml : 0 ≤ Real.negMulLog (t ^ 2) := Real.negMulLog_nonneg (sq_nonneg t) ht2
  have hst : s * t ≤ |s| := by
    calc s * t ≤ |s * t| := le_abs_self _
      _ = |s| * |t| := abs_mul s t
      _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg s)
      _ = |s| := mul_one _
  have hct : min 0 c ≤ c * t ^ 2 := by
    rcases le_total 0 c with hc | hc
    · rw [min_eq_left hc]; positivity
    · rw [min_eq_right hc]; nlinarith
  linarith

private lemma cs_nonempty (c s : ℝ) :
    {r | ∃ t ∈ Set.Icc (-1 : ℝ) 1, r = s * t - (Real.negMulLog (t ^ 2) + c * t ^ 2)}.Nonempty :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

private lemma fenchel_le (c s t : ℝ) (ht : |t| ≤ 1) : s * t ≤ Phic c t + cs c s := by
  have h : s * t - Phic c t ≤ cs c s :=
    le_csSup (cs_bddAbove c s) ⟨t, abs_le.mp ht, rfl⟩
  linarith

private lemma cs3_nonneg (s : ℝ) : 0 ≤ cs 3 s := by
  have h := fenchel_le 3 s 0 (by norm_num); simp [Phic] at h; linarith

private lemma cs3_psi {t : ℝ} (ht : |t| ≤ 1) : cs 3 (psi t) = psi t * t - Phic 3 t := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (cs_nonempty 3 (psi t)) ?_
    rintro r ⟨u, hu, rfl⟩
    have := Phi3_tangent (abs_le.mpr hu) ht
    unfold Phic at this ⊢; linarith
  · linarith [fenchel_le 3 (psi t) t ht]

private lemma Phi3_div_scale {A : ℝ} (hA : 1 ≤ A) (t : ℝ) :
    A * Phic 3 (t / A) = (Real.negMulLog (t ^ 2) + (3 + 2 * Real.log A) * t ^ 2) / A := by
  have hApos : 0 < A := by linarith
  by_cases ht : t = 0
  · subst ht; simp [Phic]
  · unfold Phic Real.negMulLog
    rw [div_pow, Real.log_div (pow_ne_zero 2 ht) (pow_ne_zero 2 hApos.ne'),
      Real.log_pow, Real.log_pow]
    push_cast; field_simp; ring

/-! ### Part 2: General `(2, r)` Dual Bonami–Beckner Hypercontractivity (`r ∈ (1, 2]`) -/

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
    have hge1 : 1 ≤ 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hd : HasDerivAt g (α - α * (1 + x) ^ (α - 1)) x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + α * s) α x := by
        have h0 := ((hasDerivAt_id' x).const_mul α).const_add 1; rwa [mul_one] at h0
      have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ α) (α * (1 + x) ^ (α - 1)) x := by
        have h0 := ((hasDerivAt_id' x).const_add 1).rpow_const (p := α) (Or.inl hpos.ne')
        rwa [one_mul] at h0
      exact h1.fun_sub h2
    rw [hd.deriv]
    have hle1 : (1 + x) ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    nlinarith

private lemma bonami_unit {r t : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + (r - 1) * t ^ 2) ^ (r / 2) ≤ ((1 + t) ^ r + (1 - t) ^ r) / 2 := by
  have h1 : (1 + (r - 1) * t ^ 2) ^ (r / 2) ≤ 1 + (r * (r - 1) / 2) * t ^ 2 := by
    have := bernoulli_rpow (α := r / 2) (u := (r - 1) * t ^ 2)
      (by linarith) (by linarith) (by nlinarith [sq_nonneg t])
    linarith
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
        have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (r - 1))
            (-((r - 1) * (1 - x) ^ (r - 2))) x := by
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
        have hd2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (r - 1))
            (-((r - 1) * (1 - x) ^ (r - 2))) x := by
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
        set a := (1 + x) ^ ((r - 2) / 2)
        set b := (1 - x) ^ ((r - 2) / 2)
        have ha2 : a ^ 2 = (1 + x) ^ (r - 2) := by
          rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hp.le]; congr 1; ring
        have hb2 : b ^ 2 = (1 - x) ^ (r - 2) := by
          rw [show b ^ 2 = b ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hm.le]; congr 1; ring
        have hab : a * b = (1 - x ^ 2) ^ ((r - 2) / 2) := by
          rw [← Real.mul_rpow hp.le hm.le]; congr 1; ring
        have hge1 : 1 ≤ a * b := by
          rw [hab]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by nlinarith [hx.1, hx.2])
            (by nlinarith [sq_nonneg x]) (by linarith)
        have ham : 2 ≤ (1 + x) ^ (r - 2) + (1 - x) ^ (r - 2) := by
          nlinarith [sq_nonneg (a - b), ha2, hb2, hge1]
        exact mul_nonneg (by nlinarith) (by linarith)
    have := hmono' ⟨le_rfl, zero_lt_one⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
    simpa [h'] using this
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
    have heq : (r * (1 + x) ^ (r - 1) + -(r * (1 - x) ^ (r - 1))) / 2 - r * (r - 1) * x = h' x := by
      simp only [h']; ring
    rw [heq]; exact hh'_nn x hx

private lemma bonami_two_point {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    (a ^ 2 + (r - 1) * b ^ 2) ^ (r / 2) ≤ (|a + b| ^ r + |a - b| ^ r) / 2 := by
  have hnonneg : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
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
    exact hnonneg |a| |b| (abs_nonneg a) (abs_nonneg b) hba
  · have hswap : |a| ^ 2 + (r - 1) * |b| ^ 2 ≤ |b| ^ 2 + (r - 1) * |a| ^ 2 := by
      have : |a| ^ 2 ≤ |b| ^ 2 := sq_le_sq' (by linarith [abs_nonneg a, abs_nonneg b]) hab
      nlinarith
    calc (|a| ^ 2 + (r - 1) * |b| ^ 2) ^ (r / 2)
        ≤ (|b| ^ 2 + (r - 1) * |a| ^ 2) ^ (r / 2) :=
          Real.rpow_le_rpow (by nlinarith [sq_nonneg |a|, sq_nonneg |b|]) hswap (by linarith)
      _ ≤ ((|b| + |a|) ^ r + (|b| - |a|) ^ r) / 2 :=
          hnonneg |b| |a| (abs_nonneg b) (abs_nonneg a) hab
      _ = ((|a| + |b|) ^ r + |(|a| - |b|)| ^ r) / 2 := by
          rw [add_comm |b| |a|, show |(|a| - |b|)| = |b| - |a| by
            rw [← abs_neg, abs_of_nonneg (by linarith)]; ring]

private lemma minkowski_two {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (x y : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ((∑ i ∈ s, x i) ^ p + (∑ i ∈ s, y i) ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (x i ^ p + y i ^ p) ^ (1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp [Finset.sum_add_distrib]
  · set S := ∑ i ∈ s, x i
    set T := ∑ i ∈ s, y i
    have hS : 0 ≤ S := Finset.sum_nonneg hx
    have hT : 0 ≤ T := Finset.sum_nonneg hy
    have hST_nn : 0 ≤ S ^ p + T ^ p := by positivity
    rcases hST_nn.eq_or_lt with h0 | hST_pos
    · rw [← h0, Real.zero_rpow (by positivity)]
      exact Finset.sum_nonneg fun i hi =>
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (hx i hi) p)
          (Real.rpow_nonneg (hy i hi) p)) _
    · set q := p / (p - 1)
      have hq1 : 1 < q := by rw [one_lt_div (by linarith)]; linarith
      have hpq : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
        unfold q; field_simp [show p - 1 ≠ 0 by linarith]; ring
      set a := S ^ (p - 1)
      set b := T ^ (p - 1)
      have haq : a ^ q = S ^ p := by
        rw [← Real.rpow_mul hS]; congr 1; unfold q; field_simp [show p - 1 ≠ 0 by linarith]
      have hbq : b ^ q = T ^ p := by
        rw [← Real.rpow_mul hT]; congr 1; unfold q; field_simp [show p - 1 ≠ 0 by linarith]
      set M := (S ^ p + T ^ p) ^ (1 / q)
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
          have hMq : M ^ q = S ^ p + T ^ p := by
            rw [← Real.rpow_mul hST_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
          have hsum_le : x i / N * (a / M) + y i / N * (b / M) ≤ 1 := by
            calc x i / N * (a / M) + y i / N * (b / M)
                ≤ (x i / N) ^ p / p + (a / M) ^ q / q + ((y i / N) ^ p / p + (b / M) ^ q / q) := by
                  linarith
              _ = ((x i ^ p + y i ^ p) / N ^ p) / p + ((a ^ q + b ^ q) / M ^ q) / q := by
                  rw [Real.div_rpow hxi hNpos.le, Real.div_rpow hyi hNpos.le,
                    Real.div_rpow (Real.rpow_nonneg hS _) hMpos.le,
                    Real.div_rpow (Real.rpow_nonneg hT _) hMpos.le]
                  ring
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
      rw [hSa, hTb] at hsum
      have hpow_split : S ^ p + T ^ p = (S ^ p + T ^ p) ^ (1 / p) * M := by
        unfold M; rw [← Real.rpow_add hST_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
      rw [hpow_split] at hsum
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
    have hfh_not0 : ∀ T : Finset (Fin n),
        fh g (T.map (Fin.succEmb n)) = fh A T := by
      intro T; unfold fh; rw [avg_cons]
      have hc : ∀ b y, chi (T.map (Fin.succEmb n)) (Fin.cons b y) = chi T y := fun b y => by
        unfold chi; rw [Finset.prod_map]; rfl
      simp_rw [hc]; rw [← avg_add]
      rw [show avg (fun y => g (Fin.cons false y) * chi T y + g (Fin.cons true y) * chi T y) / 2 =
          (1 / 2 : ℝ) * avg (fun y => g (Fin.cons false y) * chi T y + g (Fin.cons true y) * chi T y)
        by ring, ← avg_const_mul]
      exact congrArg avg (funext fun y => by simp [A, g0, g1]; ring)
    have hfh_mem0 : ∀ T : Finset (Fin n),
        fh g (insert 0 (T.map (Fin.succEmb n))) = fh B T := by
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
        · intro T _; simp
        · intro T₁ _ T₂ _ h; exact Finset.map_injective (Fin.succEmb n) h
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
          ext i; cases i using Fin.cases with
          | zero => simp [hS]
          | succ j => simp
        · intro T _; rw [Finset.card_map, hfh_not0]
      · rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun T _ => insert 0 (T.map (Fin.succEmb n))) ?_ ?_ ?_ ?_
        · intro T _; simp
        · intro T₁ _ T₂ _ h
          have he := congrArg (fun S => S.erase 0) h
          simp only [Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₁.map (Fin.succEmb n)),
            Finset.erase_insert (by simp : (0 : Fin (n + 1)) ∉ T₂.map (Fin.succEmb n))] at he
          exact Finset.map_injective (Fin.succEmb n) he
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
          refine ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
          ext i; cases i using Fin.cases with
          | zero => simp [hS]
          | succ j => simp
        · intro T _
          have h0not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
          rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hfh_mem0, pow_succ]; ring
    rw [hsplit_sum]
    have hihA := ih hr1 hr2 A
    have hihB := ih hr1 hr2 B
    have hstep1 : (∑ T, (r - 1) ^ T.card * fh A T ^ 2) +
        (r - 1) * (∑ T, (r - 1) ^ T.card * fh B T ^ 2) ≤
        (avg (fun y => |A y| ^ r)) ^ (2 / r) +
        (r - 1) * (avg (fun y => |B y| ^ r)) ^ (2 / r) := by nlinarith
    set p := 2 / r
    have hp1 : 1 ≤ p := (one_le_div (by linarith)).mpr hr2
    have h1p : 1 / p = r / 2 := by simp [p]
    let x : (Fin n → Bool) → ℝ := fun y => (1 / (2 : ℝ) ^ n) * |A y| ^ r
    let yv : (Fin n → Bool) → ℝ := fun y => (1 / (2 : ℝ) ^ n) * ((r - 1) ^ (r / 2) * |B y| ^ r)
    have hxm : ∑ y, x y = avg (fun y => |A y| ^ r) := (Finset.mul_sum _ _ _).symm
    have hym : (∑ y, yv y) ^ p = (r - 1) * (avg (fun y => |B y| ^ r)) ^ p := by
      have hs : ∑ y, yv y = (r - 1) ^ (r / 2) * avg (fun y => |B y| ^ r) := by
        unfold yv avg; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hs, Real.mul_rpow (by positivity) (avg_nonneg fun _ => by positivity),
        ← Real.rpow_mul (by linarith), show r / 2 * p = 1 by unfold p; field_simp, Real.rpow_one]
    have hmink := minkowski_two Finset.univ hp1 x yv
      (fun y _ => mul_nonneg (by positivity) (by positivity))
      (fun y _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity)))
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
        rw [Real.mul_rpow hc_nn (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (abs_nonneg _),
          show r / 2 * p = 1 by unfold p; field_simp,
          show r * p = 2 by unfold p; field_simp, Real.rpow_one,
          show |B y| ^ (2 : ℝ) = |B y| ^ 2 by norm_cast, sq_abs]
      rw [hxp, hyp, ← mul_add, Real.mul_rpow (by positivity) (by nlinarith [sq_nonneg (A y), sq_nonneg (B y)]),
        ← Real.rpow_mul hc_nn, mul_one_div_cancel (by linarith), Real.rpow_one, h1p]
    simp_rw [hterm_mink, ← Finset.mul_sum] at hmink
    rw [hxm, hym] at hmink
    have hmink_p := Real.rpow_le_rpow
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p))) _)
      hmink (by linarith : 0 ≤ p)
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (avg_nonneg fun _ => by positivity) p))),
      one_div_mul_cancel (by linarith), Real.rpow_one] at hmink_p
    have hpt2 : avg (fun y => (A y ^ 2 + (r - 1) * B y ^ 2) ^ (r / 2)) ≤
        avg (fun x => |g x| ^ r) := by
      rw [avg_cons]
      calc avg (fun y => (A y ^ 2 + (r - 1) * B y ^ 2) ^ (r / 2))
          ≤ avg (fun y => (|A y + B y| ^ r + |A y - B y| ^ r) / 2) :=
            avg_mono fun y => bonami_two_point hr1 hr2 (A y) (B y)
        _ = (avg (fun y => |g0 y| ^ r) + avg (fun y => |g1 y| ^ r)) / 2 := by
            rw [← avg_add, show ∀ t : ℝ, t / 2 = (1 / 2) * t from fun _ => by ring,
              ← avg_const_mul]
            exact congrArg avg (funext fun y => by
              have h1 : A y + B y = g0 y := by simp [A, B]; ring
              have h2 : A y - B y = g1 y := by simp [A, B]; ring
              rw [h1, h2]; ring)
    exact hstep1.trans (hmink_p.trans (Real.rpow_le_rpow
      (avg_nonneg fun _ => by positivity) hpt2 (by linarith)))

/-! ### Part 3: Shearer Subadditivity & `h_p`-Convexity (`thm_O2_primal` & `thm_O2_dual`) -/

private lemma shearer_level_le {n D : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) ≤
    (∑ i : Fin n, Real.negMulLog
      (∑ S : Finset (Fin n), if (1 ≤ S.card ∧ S.card ≤ D) ∧ i ∈ S then fh f S ^ 2 else 0)) +
      dirE f := by
  let FD : Finset (Finset (Fin n)) := Finset.univ.filter fun S => 1 ≤ S.card ∧ S.card ≤ D
  let w : Fin n → ℝ := fun i => ∑ S ∈ FD, if i ∈ S then fh f S ^ 2 else 0
  have hlhs_eq : (∑ S : Finset (Fin n),
      if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) =
      ∑ S ∈ FD, Real.negMulLog (fh f S ^ 2) := by
    rw [← Finset.sum_filter]
  have hwi_eq : ∀ i : Fin n,
      (∑ S : Finset (Fin n), if (1 ≤ S.card ∧ S.card ≤ D) ∧ i ∈ S then fh f S ^ 2 else 0) = w i := by
    intro i; unfold w FD; rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
  rw [hlhs_eq]; simp_rw [hwi_eq]
  set W := ∑ S ∈ FD, fh f S ^ 2
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWle1 : W ≤ 1 := by
    calc W ≤ ∑ S : Finset (Fin n), fh f S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = avg (fun x => f x ^ 2) := parseval f
      _ ≤ avg (fun _ : Fin n → Bool => (1 : ℝ)) := avg_mono fun x => by
          nlinarith [(abs_le.mp (hf x)).1, (abs_le.mp (hf x)).2]
      _ = 1 := avg_const 1
  have hdir_nn : 0 ≤ dirE f := Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
  rcases hWnn.eq_or_lt with hW0 | hWpos
  · have hfz : ∀ S ∈ FD, fh f S = 0 := fun S hS =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hW0.symm S hS)
    have h1 : ∑ S ∈ FD, Real.negMulLog (fh f S ^ 2) = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [hfz S hS]
    have h2 : ∑ i, Real.negMulLog (w i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : w i = 0 := Finset.sum_eq_zero fun S hS => by simp [hfz S hS]
        simp [this]
    linarith
  · let p : Finset (Fin n) → ℝ := fun S => fh f S ^ 2 / W
    let q : Fin n → ℝ := fun i => w i / W
    have hp_nn : ∀ S, 0 ≤ p S := fun S => div_nonneg (sq_nonneg _) hWpos.le
    have hp_sum : ∑ S ∈ FD, p S = 1 := by
      unfold p; rw [← Finset.sum_div, div_self hWpos.ne']
    have hq_eq : ∀ i, q i = ∑ S ∈ FD, if i ∈ S then p S else 0 := by
      intro i; unfold q w p; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    have h1q_eq : ∀ i, 1 - q i = ∑ S ∈ FD, if i ∉ S then p S else 0 := by
      intro i; rw [← hp_sum, hq_eq i, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
    have hq_nn : ∀ i, 0 ≤ q i := fun i => div_nonneg
      (Finset.sum_nonneg fun S _ => by split_ifs <;> positivity) hWpos.le
    have hq_le1 : ∀ i, q i ≤ 1 := fun i => by
      have h1 : 0 ≤ 1 - q i := by
        rw [h1q_eq]
        exact Finset.sum_nonneg fun S _ => by by_cases hi : i ∈ S <;> simp [hi, hp_nn S]
      linarith
    let μ : Finset (Fin n) → ℝ := fun S => ∏ i : Fin n, if i ∈ S then q i else 1 - q i
    have hμ_nn : ∀ S, 0 ≤ μ S := fun S => Finset.prod_nonneg fun i _ => by
      split_ifs; · exact hq_nn i
      · linarith [hq_le1 i]
    have hμ_sum : ∑ S : Finset (Fin n), μ S = 1 := by
      unfold μ
      rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
        ext S; simp, sum_powerset_prod_ite]
      exact Finset.prod_eq_one fun i _ => by ring
    have hsubadd : ∑ S ∈ FD, Real.negMulLog (p S) ≤
        ∑ i : Fin n, (Real.negMulLog (q i) + Real.negMulLog (1 - q i)) := by
      have hpt : ∀ S ∈ FD, Real.negMulLog (p S) ≤
          (∑ i : Fin n, if i ∈ S then p S * Real.log (1 / q i)
            else p S * Real.log (1 / (1 - q i))) + (μ S - p S) := by
        intro S hS
        rcases (hp_nn S).eq_or_lt with hp0 | hpp
        · rw [← hp0]; simp [hμ_nn S]
        · have hfac_pos : ∀ i : Fin n, 0 < (if i ∈ S then q i else 1 - q i) := by
            intro i; by_cases hi : i ∈ S
            · rw [if_pos hi, hq_eq i]
              exact lt_of_lt_of_le hpp (by
                simpa [hi] using Finset.single_le_sum (f := fun T => if i ∈ T then p T else 0)
                  (fun T _ => by split_ifs <;> [exact hp_nn T; exact le_rfl]) hS)
            · rw [if_neg hi, h1q_eq i]
              exact lt_of_lt_of_le hpp (by
                simpa [hi] using Finset.single_le_sum (f := fun T => if i ∉ T then p T else 0)
                  (fun T _ => by by_cases hT : i ∈ T <;> simp [hT, hp_nn T]) hS)
          have hμp : 0 < μ S := Finset.prod_pos fun i _ => hfac_pos i
          have hg := gibbs_nat hpp.le hμp
          have hlog : Real.log (1 / μ S) =
              ∑ i : Fin n, Real.log (1 / (if i ∈ S then q i else 1 - q i)) := by
            unfold μ; rw [one_div, Real.log_inv, Real.log_prod (fun i _ => (hfac_pos i).ne'),
              ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [one_div, Real.log_inv]
          rw [hlog, Finset.mul_sum] at hg
          refine hg.trans_eq ?_; congr 1
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
      calc ∑ S ∈ FD, Real.negMulLog (p S)
          ≤ (∑ S ∈ FD, ∑ i : Fin n, if i ∈ S then p S * Real.log (1 / q i)
              else p S * Real.log (1 / (1 - q i))) + (∑ S ∈ FD, μ S - ∑ S ∈ FD, p S) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum hpt
        _ ≤ ∑ S ∈ FD, ∑ i : Fin n, if i ∈ S then p S * Real.log (1 / q i)
              else p S * Real.log (1 / (1 - q i)) := by
            have hle1 : ∑ S ∈ FD, μ S ≤ 1 := by
              rw [← hμ_sum]; exact Finset.sum_le_univ_sum_of_nonneg hμ_nn
            linarith [hp_sum]
        _ = ∑ i : Fin n, (Real.negMulLog (q i) + Real.negMulLog (1 - q i)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            have hsp : ∀ S, (if i ∈ S then p S * Real.log (1 / q i)
                else p S * Real.log (1 / (1 - q i))) =
                (if i ∈ S then p S else 0) * Real.log (1 / q i) +
                (if i ∉ S then p S else 0) * Real.log (1 / (1 - q i)) := fun S => by
              by_cases hi : i ∈ S <;> simp [hi]
            simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_mul, ← hq_eq i, ← h1q_eq i]
            unfold Real.negMulLog; rw [one_div, one_div, Real.log_inv, Real.log_inv]; ring
    have hsum_w : ∑ i : Fin n, w i = ∑ S ∈ FD, (S.card : ℝ) * fh f S ^ 2 := by
      unfold w; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
    have hW_le_sw : W ≤ ∑ i, w i := by
      rw [hsum_w]; refine Finset.sum_le_sum fun S hS => ?_
      have hc : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hS).2.1
      nlinarith [sq_nonneg (fh f S)]
    have hsw_le_dir : ∑ i, w i ≤ dirE f := by
      rw [hsum_w, dirE_eq_sum_card]
      exact Finset.sum_le_univ_sum_of_nonneg fun S => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h2 : ∑ i, Real.negMulLog (1 - q i) ≤ (∑ i, w i) / W := by
      calc ∑ i, Real.negMulLog (1 - q i)
          ≤ ∑ i, (1 - (1 - q i)) := Finset.sum_le_sum fun i _ =>
            negMulLog_le_one_sub (by linarith [hq_le1 i])
        _ = (∑ i, w i) / W := by simp [q, Finset.sum_div]
    have hcomb : ∑ S ∈ FD, Real.negMulLog (p S) ≤
        (∑ i, Real.negMulLog (q i)) + (∑ i, w i) / W := by
      rw [Finset.sum_add_distrib] at hsubadd; linarith [hsubadd, h2]
    have hmul := mul_le_mul_of_nonneg_left hcomb hWpos.le
    have hlhs_scale : W * ∑ S ∈ FD, Real.negMulLog (p S) =
        (∑ S ∈ FD, Real.negMulLog (fh f S ^ 2)) - W * Real.log (1 / W) := by
      rw [Finset.mul_sum]
      have hterm : ∀ S ∈ FD, W * Real.negMulLog (p S) =
          Real.negMulLog (fh f S ^ 2) - fh f S ^ 2 * Real.log (1 / W) := by
        intro S _
        have h := negMulLog_mul (sq_nonneg (fh f S)) (by positivity : 0 ≤ 1 / W)
        rw [show fh f S ^ 2 * (1 / W) = p S by unfold p; ring] at h
        rw [h, mul_add]
        have h1 : W * (fh f S ^ 2 * Real.negMulLog (1 / W)) = -fh f S ^ 2 * Real.log (1 / W) := by
          unfold Real.negMulLog; field_simp
        have h2 : W * (1 / W * Real.negMulLog (fh f S ^ 2)) = Real.negMulLog (fh f S ^ 2) := by
          field_simp
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hrhs_scale : W * ∑ i, Real.negMulLog (q i) =
        (∑ i, Real.negMulLog (w i)) - (∑ i, w i) * Real.log (1 / W) := by
      rw [Finset.mul_sum]
      have hterm : ∀ i, W * Real.negMulLog (q i) =
          Real.negMulLog (w i) - w i * Real.log (1 / W) := by
        intro i
        have hwnn : 0 ≤ w i := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have h := negMulLog_mul hwnn (by positivity : 0 ≤ 1 / W)
        rw [show w i * (1 / W) = q i by unfold q; ring] at h
        rw [h, mul_add]
        have h1 : W * (w i * Real.negMulLog (1 / W)) = -w i * Real.log (1 / W) := by
          unfold Real.negMulLog; field_simp
        have h2 : W * (1 / W * Real.negMulLog (w i)) = Real.negMulLog (w i) := by field_simp
        linarith
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hlhs_scale, mul_add, hrhs_scale, mul_div_cancel₀ _ hWpos.ne'] at hmul
    have hlogW_nn : 0 ≤ Real.log (1 / W) :=
      Real.log_nonneg ((one_le_div hWpos).mpr hWle1)
    nlinarith

private lemma hp_jensen {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    {y : (Fin n → Bool) → ℝ} (hy0 : ∀ x, 0 ≤ y x) (hy1 : ∀ x, y x ≤ 1) :
    let Cp := (2 * p - 1) / (p - 1)
    Real.negMulLog (avg y ^ p) + Cp * avg y ^ p ≤
      avg (fun x => Real.negMulLog (y x ^ p)) + Cp * avg (fun x => y x ^ p) := by
  intro Cp
  let hp : ℝ → ℝ := fun t => Real.negMulLog (t ^ p) + Cp * t ^ p
  let dhp : ℝ → ℝ := fun t => if t = 0 then 0 else p * t ^ (p - 1) * (-p * Real.log t + Cp - 1)
  have hCp1 : Cp - 1 = p / (p - 1) := by
    unfold Cp; field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hdhp_nn : ∀ t, 0 < t → t ≤ 1 → 0 ≤ dhp t := by
    intro t ht ht1
    simp only [dhp, if_neg ht.ne']
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
    have hpos1 : 0 ≤ p * t ^ (p - 1) := by positivity
    have hpos2 : 0 ≤ -p * Real.log t + Cp - 1 := by
      rw [show -p * Real.log t + Cp - 1 = -p * Real.log t + (Cp - 1) by ring, hCp1]
      have : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
      nlinarith
    exact mul_nonneg hpos1 hpos2
  have hdhp_mono : MonotoneOn dhp (Set.Icc 0 1) := by
    have hmono_pos : MonotoneOn dhp (Set.Ioc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
      · have heq : Set.EqOn dhp (fun t => p * t ^ (p - 1) * (-p * Real.log t + Cp - 1))
            (Set.Ioc 0 1) := fun t ht => if_neg ht.1.ne'
        refine ContinuousOn.congr ?_ heq
        exact (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl ht.1.ne')).mul
          (((continuousOn_const.mul (continuousOn_id.log fun t ht => ht.1.ne')).add
            continuousOn_const).sub continuousOn_const)
      · intro t ht; rw [interior_Ioc] at ht
        have heq : ∀ᶠ s in nhds t, dhp s = p * s ^ (p - 1) * (-p * Real.log s + Cp - 1) := by
          filter_upwards [lt_mem_nhds ht.1] with s hs; exact if_neg hs.ne'
        have h1 : HasDerivAt (fun s : ℝ => p * s ^ (p - 1)) (p * ((p - 1) * t ^ (p - 2))) t := by
          have h0 := ((hasDerivAt_id' t).rpow_const (p := p - 1) (Or.inl ht.1.ne')).const_mul p
          rwa [one_mul, show p - 1 - 1 = p - 2 by ring] at h0
        have h2 : HasDerivAt (fun s : ℝ => -p * Real.log s + Cp - 1) (-p * t⁻¹) t :=
          (((Real.hasDerivAt_log ht.1.ne').const_mul (-p)).add_const Cp).sub_const 1
        exact (h1.fun_mul h2).congr_of_eventuallyEq heq |>.differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ioc] at ht
        have heq : ∀ᶠ s in nhds t, dhp s = p * s ^ (p - 1) * (-p * Real.log s + Cp - 1) := by
          filter_upwards [lt_mem_nhds ht.1] with s hs; exact if_neg hs.ne'
        have h1 : HasDerivAt (fun s : ℝ => p * s ^ (p - 1)) (p * ((p - 1) * t ^ (p - 2))) t := by
          have h0 := ((hasDerivAt_id' t).rpow_const (p := p - 1) (Or.inl ht.1.ne')).const_mul p
          rwa [one_mul, show p - 1 - 1 = p - 2 by ring] at h0
        have h2 : HasDerivAt (fun s : ℝ => -p * Real.log s + Cp - 1) (-p * t⁻¹) t :=
          (((Real.hasDerivAt_log ht.1.ne').const_mul (-p)).add_const Cp).sub_const 1
        rw [((h1.fun_mul h2).congr_of_eventuallyEq heq).deriv]
        have hpow : t ^ (p - 1) * t⁻¹ = t ^ (p - 2) := by
          rw [show t⁻¹ = t ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add ht.1]
          congr 1; ring
        have hsimpl : p * ((p - 1) * t ^ (p - 2)) * (-p * Real.log t + Cp - 1) +
            p * t ^ (p - 1) * (-p * t⁻¹) =
            p * t ^ (p - 2) * (-p * (p - 1) * Real.log t + ((p - 1) * (Cp - 1) - p)) := by
          calc p * ((p - 1) * t ^ (p - 2)) * (-p * Real.log t + Cp - 1) +
                p * t ^ (p - 1) * (-p * t⁻¹)
              = p * ((p - 1) * t ^ (p - 2)) * (-p * Real.log t + Cp - 1) -
                p ^ 2 * (t ^ (p - 1) * t⁻¹) := by ring
            _ = _ := by rw [hpow]; ring
        have hzero : (p - 1) * (Cp - 1) - p = 0 := by
          rw [hCp1]; field_simp [show p - 1 ≠ 0 by linarith]; ring
        rw [hsimpl, hzero, add_zero]
        have ht0 : 0 < t := ht.1
        have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
        have hp_nn : 0 ≤ p * (p - 1) := by nlinarith
        exact mul_nonneg (by positivity) (by nlinarith)
    intro a ha b hb hab
    rcases ha.1.eq_or_lt with rfl | hap
    · rcases hab.eq_or_lt with rfl | hbp
      · exact le_rfl
      · simp only [dhp, ite_true]; exact hdhp_nn b hbp hb.2
    · exact hmono_pos ⟨hap, ha.2⟩ ⟨lt_of_lt_of_le hap hab, hb.2⟩ hab
  have hhp_deriv : ∀ t, 0 < t → HasDerivAt hp (dhp t) t := by
    intro t ht
    have hheq : ∀ᶠ s in nhds t, hp s = -p * (s ^ p * Real.log s) + Cp * s ^ p := by
      filter_upwards [lt_mem_nhds ht] with s hs
      unfold hp Real.negMulLog; rw [Real.log_rpow hs]; ring
    have hsp : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t := by
      have h0 := (hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')
      rwa [one_mul] at h0
    have hprod := hsp.fun_mul (Real.hasDerivAt_log ht.ne')
    have htot := (hprod.const_mul (-p)).fun_add (hsp.const_mul Cp)
    have hval : -p * (p * t ^ (p - 1) * Real.log t + t ^ p * t⁻¹) + Cp * (p * t ^ (p - 1)) =
        dhp t := by
      simp only [dhp, if_neg ht.ne']
      have hpow : t ^ p * t⁻¹ = t ^ (p - 1) := by
        rw [show t⁻¹ = t ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add ht, ← sub_eq_add_neg]
      rw [hpow]; ring
    rw [hval] at htot; exact htot.congr_of_eventuallyEq hheq
  have hhp_cont : ContinuousOn hp (Set.Icc 0 1) := by
    unfold hp
    have hrp : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc 0 1) :=
      continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)
    exact (Real.continuous_negMulLog.continuousOn.comp hrp (fun _ _ => Set.mem_univ _)).add
      (continuousOn_const.mul hrp)
  have htan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      hp μ + dhp μ * (t - μ) ≤ hp t := by
    intro t ht μ hμ
    let q : ℝ → ℝ := fun s => hp s - hp μ - dhp μ * (s - μ)
    suffices h : 0 ≤ q t by simp only [q] at h; linarith
    have hq_cont : ContinuousOn q (Set.Icc 0 1) :=
      (hhp_cont.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hqμ : q μ = 0 := by simp [q]
    rcases le_total μ t with hle | hle
    · have := monotoneOn_of_deriv_nonneg (convex_Icc μ t)
        (hq_cont.mono fun s hs => ⟨hμ.1.trans hs.1, hs.2.trans ht.2⟩)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hsp : 0 < s := lt_of_le_of_lt hμ.1 hs.1
          have hd : HasDerivAt q (dhp s - dhp μ * 1) s :=
            ((hhp_deriv s hsp).sub_const _).fun_sub
              (((hasDerivAt_id' s).sub_const μ).const_mul (dhp μ))
          exact hd.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hsp : 0 < s := lt_of_le_of_lt hμ.1 hs.1
          have hd : HasDerivAt q (dhp s - dhp μ * 1) s :=
            ((hhp_deriv s hsp).sub_const (hp μ)).fun_sub
              (((hasDerivAt_id' s).sub_const μ).const_mul (dhp μ))
          rw [hd.deriv]; simp only [mul_one, sub_nonneg]
          exact hdhp_mono hμ ⟨hsp.le, hs.2.le.trans ht.2⟩ hs.1.le)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      linarith
    · have := antitoneOn_of_deriv_nonpos (convex_Icc t μ)
        (hq_cont.mono fun s hs => ⟨ht.1.trans hs.1, hs.2.trans hμ.2⟩)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hsp : 0 < s := lt_of_le_of_lt ht.1 hs.1
          have hd : HasDerivAt q (dhp s - dhp μ * 1) s :=
            ((hhp_deriv s hsp).sub_const _).fun_sub
              (((hasDerivAt_id' s).sub_const μ).const_mul (dhp μ))
          exact hd.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hsp : 0 < s := lt_of_le_of_lt ht.1 hs.1
          have hd : HasDerivAt q (dhp s - dhp μ * 1) s :=
            ((hhp_deriv s hsp).sub_const (hp μ)).fun_sub
              (((hasDerivAt_id' s).sub_const μ).const_mul (dhp μ))
          rw [hd.deriv]; simp only [mul_one, sub_nonpos]
          exact hdhp_mono ⟨hsp.le, hs.2.le.trans hμ.2⟩ hμ hs.2.le)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      linarith
  set μ := avg y
  have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨avg_nonneg hy0, (avg_mono hy1).trans_eq (avg_const 1)⟩
  have havg := avg_mono fun x => htan (y x) ⟨hy0 x, hy1 x⟩ μ hμ_mem
  have hlhs : avg (fun x => hp μ + dhp μ * (y x - μ)) = hp μ := by
    rw [avg_add, avg_const, avg_const_mul, avg_sub, avg_const]; ring
  have hrhs : avg (fun x => hp (y x)) =
      avg (fun x => Real.negMulLog (y x ^ p)) + Cp * avg (fun x => y x ^ p) := by
    unfold hp; rw [avg_add, avg_const_mul]
  rw [hlhs, hrhs] at havg; exact havg

private lemma rpow_avg_le_avg_rpow {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    {y : (Fin n → Bool) → ℝ} (hy0 : ∀ x, 0 ≤ y x) :
    avg y ^ p ≤ avg (fun x => y x ^ p) := by
  have hc := convexOn_rpow hp1
  have h := hc.map_sum_le (t := Finset.univ) (w := fun _ : Fin n → Bool => 1 / (2 : ℝ) ^ n)
    (p := y) (fun _ _ => by positivity)
    (by simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin])
    (fun x _ => hy0 x)
  simpa only [smul_eq_mul, ← Finset.mul_sum, avg] using h

private theorem thm_O2_primal (n D : ℕ) (η : ℝ) (hD : 1 ≤ D) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (f : (Fin n → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) ≤
      Real.exp η * entJ f + (Real.exp η * (2 * (D : ℝ) / η + 2) + 1) * dirE f := by
  have hsh := shearer_level_le (D := D) hf
  refine hsh.trans ?_
  have hexp_ge1 : 1 ≤ Real.exp η := Real.one_le_exp hη0.le
  suffices hcoord : ∀ i : Fin n,
      Real.negMulLog (∑ S : Finset (Fin n),
        if (1 ≤ S.card ∧ S.card ≤ D) ∧ i ∈ S then fh f S ^ 2 else 0) ≤
      Real.exp η * avg (fun x => Real.negMulLog (di f i x ^ 2)) +
        Real.exp η * (2 * (D : ℝ) / η + 2) * avg (fun x => di f i x ^ 2) by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    unfold entJ dirE; linarith
  intro i
  let u := di f i
  have hu : ∀ x, |u x| ≤ 1 := di_bound hf i
  have hwi_eq : (∑ S : Finset (Fin n),
      if (1 ≤ S.card ∧ S.card ≤ D) ∧ i ∈ S then fh f S ^ 2 else 0) =
      ∑ T : Finset (Fin n), if T.card ≤ D - 1 then fh u T ^ 2 else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    have hsub : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ D - 1), fh u T ^ 2 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ D - 1 ∧ i ∉ T), fh u T ^ 2 := by
      rw [← Finset.sum_subset
        (s₁ := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ D - 1 ∧ i ∉ T))
        (s₂ := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ D - 1))
        (by intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢; exact hT.1)]
      intro T hT hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hnot
      have hi : i ∈ T := by by_contra hn; exact hnot ⟨hT, hn⟩
      rw [show fh u T = 0 from by rw [fh_di, if_pos hi]]; norm_num
    rw [hsub]
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      rw [Finset.card_insert_of_notMem hT.2]; exact ⟨⟨by omega, by omega⟩, by simp⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hT₁.2, Finset.erase_insert hT₂.2] using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨S.erase i, ?_, Finset.insert_erase hS.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_erase]
      have h1 := hS.1.1; have h2 := hS.1.2
      rw [Finset.card_erase_of_mem hS.2]; exact ⟨by omega, not_false⟩
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [fh_di, if_neg hT.2]
  rw [hwi_eq]
  have hJi_nn : 0 ≤ avg (fun x => Real.negMulLog (u x ^ 2)) :=
    avg_nonneg fun x => Real.negMulLog_nonneg (sq_nonneg _)
      (by nlinarith [(abs_le.mp (hu x)).1, (abs_le.mp (hu x)).2])
  have hIi_nn : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  rcases hD.eq_or_lt with rfl | hD2
  · have hT0 : ∑ T : Finset (Fin n), (if T.card ≤ 1 - 1 then fh u T ^ 2 else 0) = fh u ∅ ^ 2 := by
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro T _ hT; rw [if_neg]; intro hc; exact hT (Finset.card_eq_zero.mp (by omega))
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hT0]
    have hjen := Phi3_jensen hu
    have hc_ge : (3 : ℝ) ≤ Real.exp η * (2 * ((1 : ℕ) : ℝ) / η + 2) := by
      have : (2 : ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
      push_cast; nlinarith
    nlinarith
  · have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD2' : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 2 ≤ D by omega)
    have hηD_lt : η / (D : ℝ) < 1 := (div_lt_one hDpos).mpr (by linarith)
    set r := 2 - η / (D : ℝ)
    have hr1 : 1 < r := by linarith
    have hr2 : r < 2 := by linarith [div_pos hη0 hDpos]
    set p := 2 / r
    have hp1 : 1 < p := (one_lt_div (by linarith)).mpr hr2
    have hfactor : (1 / (r - 1)) ^ (D - 1) ≤ Real.exp η := by
      have hrm : r - 1 = ((D : ℝ) - η) / (D : ℝ) := by unfold r; field_simp; ring
      have hpos : 0 < (D : ℝ) - η := by linarith
      have hlog : Real.log ((1 / (r - 1)) ^ (D - 1)) ≤ η := by
        rw [Real.log_pow, hrm, one_div_div]
        have hl := Real.log_le_sub_one_of_pos (div_pos hDpos hpos)
        have hsub : (D : ℝ) / ((D : ℝ) - η) - 1 = η / ((D : ℝ) - η) := by field_simp; ring
        rw [hsub] at hl
        have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (D - 1))
        have hD1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) - η := by
          rw [Nat.cast_sub (by omega : 1 ≤ D)]; push_cast; linarith
        have hratio : ((D - 1 : ℕ) : ℝ) * (η / ((D : ℝ) - η)) ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
        linarith
      calc (1 / (r - 1)) ^ (D - 1) = Real.exp (Real.log ((1 / (r - 1)) ^ (D - 1))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp η := Real.exp_le_exp.mpr hlog
    let y : (Fin n → Bool) → ℝ := fun x => |u x| ^ r
    have hy0 : ∀ x, 0 ≤ y x := fun x => Real.rpow_nonneg (abs_nonneg _) r
    have hy1 : ∀ x, y x ≤ 1 := fun x => Real.rpow_le_one (abs_nonneg _) (hu x) (by linarith)
    set wi := ∑ T : Finset (Fin n), if T.card ≤ D - 1 then fh u T ^ 2 else 0
    set s := avg y ^ p
    have hwi_nn : 0 ≤ wi := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hs_nn : 0 ≤ s := Real.rpow_nonneg (avg_nonneg hy0) p
    have hs_le1 : s ≤ 1 := Real.rpow_le_one (avg_nonneg hy0)
      ((avg_mono hy1).trans_eq (avg_const 1)) (by linarith)
    have hwi_le : wi ≤ Real.exp η * s := by
      have hrm_le1 : r - 1 ≤ 1 := by linarith
      have h1 : (r - 1) ^ (D - 1) * wi ≤ ∑ T : Finset (Fin n), (r - 1) ^ T.card * fh u T ^ 2 := by
        unfold wi; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun T _ => ?_
        by_cases hc : T.card ≤ D - 1
        · rw [if_pos hc]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by linarith) hrm_le1 hc) (sq_nonneg _)
        · rw [if_neg hc, mul_zero]; positivity
      have h2 := h1.trans (dual_bonami n hr1 hr2.le u)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / (r - 1)) ^ (D - 1))
      have hcancel : (1 / (r - 1)) ^ (D - 1) * ((r - 1) ^ (D - 1) * wi) = wi := by
        rw [← mul_assoc, ← mul_pow, one_div_mul_cancel (by linarith), one_pow, one_mul]
      rw [hcancel] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right hfactor hs_nn)
    have hs_le_I : s ≤ avg (fun x => u x ^ 2) := by
      have h := rpow_avg_le_avg_rpow hp1.le hy0
      refine h.trans_eq (congrArg avg (funext fun x => ?_))
      simp only [y, ← Real.rpow_mul (abs_nonneg _), show r * p = 2 by unfold p; field_simp,
        show |u x| ^ (2 : ℝ) = |u x| ^ 2 by norm_cast, sq_abs]
    have hCp_eq : (2 * p - 1) / (p - 1) = 2 * (D : ℝ) / η + 1 := by
      have hr0 : r ≠ 0 := by linarith
      have hη0' : η ≠ 0 := hη0.ne'
      have hD0' : (D : ℝ) ≠ 0 := hDpos.ne'
      have h2D : 2 * (D : ℝ) - η ≠ 0 := by linarith
      have hp1' : p - 1 = (η / (D : ℝ)) / r := by unfold p r; field_simp [h2D]; ring
      have h2p1 : 2 * p - 1 = (2 + η / (D : ℝ)) / r := by unfold p r; field_simp [h2D]; ring
      rw [h2p1, hp1', div_div_div_cancel_right₀ hr0]; field_simp
    have hjen := hp_jensen hp1 hy0 hy1
    simp only [hCp_eq] at hjen
    have hyp_eq : ∀ x, y x ^ p = u x ^ 2 := fun x => by
      simp only [y, ← Real.rpow_mul (abs_nonneg _), show r * p = 2 by unfold p; field_simp,
        show |u x| ^ (2 : ℝ) = |u x| ^ 2 by norm_cast, sq_abs]
    simp_rw [hyp_eq] at hjen
    have hs_ent : Real.negMulLog s ≤ avg (fun x => Real.negMulLog (u x ^ 2)) +
        (2 * (D : ℝ) / η + 1) * avg (fun x => u x ^ 2) := by
      have hcp_nn : 0 ≤ (2 * (D : ℝ) / η + 1) * s := mul_nonneg (by positivity) hs_nn
      linarith
    rcases hs_nn.eq_or_lt with hs0 | hspos
    · have hw0 : wi = 0 := by linarith [show Real.exp η * s = 0 by rw [← hs0, mul_zero]]
      rw [hw0, Real.negMulLog_zero]; positivity
    · set lam := wi / s
      have hlam_nn : 0 ≤ lam := div_nonneg hwi_nn hspos.le
      have hlam_le : lam ≤ Real.exp η := (div_le_iff₀ hspos).mpr (by linarith)
      have hsplit : Real.negMulLog wi = lam * Real.negMulLog s + s * Real.negMulLog lam := by
        rw [show wi = lam * s by unfold lam; field_simp]; exact negMulLog_mul hlam_nn hspos.le
      have h1 : lam * Real.negMulLog s ≤ Real.exp η * Real.negMulLog s :=
        mul_le_mul_of_nonneg_right hlam_le (Real.negMulLog_nonneg hspos.le hs_le1)
      have h2 : Real.negMulLog lam ≤ Real.exp η :=
        (negMulLog_le_exp_neg_one hlam_nn).trans (Real.exp_le_exp.mpr (by linarith))
      have h3 : s * Real.negMulLog lam ≤ Real.exp η * avg (fun x => u x ^ 2) :=
        (mul_le_mul_of_nonneg_left h2 hspos.le).trans (by nlinarith [Real.exp_pos η])
      nlinarith [Real.exp_pos η]

private theorem thm_O2_dual (n D : ℕ) (η : ℝ) (hD : 1 ≤ D) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (ψ f : (Fin n → Bool) → ℝ) (hψ0 : fh ψ ∅ = 0)
    (hψdeg : ∀ S : Finset (Fin n), D < S.card → fh ψ S = 0)
    (hf : ∀ x, |f x| ≤ 1) :
    avg (fun x => f x * ψ x) - (entJ f + (2 * (D : ℝ) / η + 6) * dirE f) ≤
      Real.exp η * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S) := by
  set A := Real.exp η
  have hA1 : 1 ≤ A := Real.one_le_exp hη0.le
  have hApos : 0 < A := by linarith
  have hO2 := thm_O2_primal n D η hD hη0 hη1 f hf
  have hvar : ∑ S : Finset (Fin n), (if 1 ≤ S.card ∧ S.card ≤ D then fh f S ^ 2 else 0) ≤ dirE f := by
    rw [dirE_eq_sum_card]; refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with h
    · have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h.1
      nlinarith [sq_nonneg (fh f S)]
    · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hplan : avg (fun x => f x * ψ x) =
      ∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then fh f S * fh ψ S else 0 := by
    rw [plancherel]; refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp [hψ0]
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      by_cases hle : S.card ≤ D
      · simp [h1, hle]
      · simp [h1, hle, hψdeg S (by omega)]
  have hfen : avg (fun x => f x * ψ x) ≤
      (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then
        (Real.negMulLog (fh f S ^ 2) + (3 + 2 * η) * fh f S ^ 2) / A else 0) +
      A * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S) := by
    rw [hplan, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · rw [if_neg hS]
      by_cases hD' : 1 ≤ S.card ∧ S.card ≤ D
      · rw [if_pos hD', if_pos hD']
        have ht : |fh f S / A| ≤ 1 := by
          rw [abs_div, abs_of_pos hApos]; exact (div_le_one hApos).mpr ((abs_fh_le_one hf S).trans hA1)
        have hfl := fenchel_le 3 (fh ψ S) (fh f S / A) ht
        have hm := mul_le_mul_of_nonneg_left hfl hApos.le
        have hsc := Phi3_div_scale hA1 (fh f S)
        rw [show Real.log A = η from Real.log_exp η] at hsc
        have hl : A * (fh ψ S * (fh f S / A)) = fh f S * fh ψ S := by field_simp
        linarith
      · rw [if_neg hD', if_neg hD', zero_add]; exact mul_nonneg hApos.le (cs3_nonneg _)
  have hsum_split : (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then
      (Real.negMulLog (fh f S ^ 2) + (3 + 2 * η) * fh f S ^ 2) / A else 0) =
      ((∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) +
        (3 + 2 * η) * ∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then fh f S ^ 2 else 0) / A := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [hsum_split] at hfen
  have h4exp : 4 + 2 * η ≤ 4 * A := by linarith [Real.add_one_le_exp η]
  have hE_nn : 0 ≤ dirE f := Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
  have hnum : (∑ S : Finset (Fin n),
        if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) +
      (3 + 2 * η) * (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then fh f S ^ 2 else 0) ≤
      A * (entJ f + (2 * (D : ℝ) / η + 6) * dirE f) := by
    nlinarith [hO2, hvar, h4exp, hE_nn]
  have hdiv : ((∑ S : Finset (Fin n),
        if 1 ≤ S.card ∧ S.card ≤ D then Real.negMulLog (fh f S ^ 2) else 0) +
      (3 + 2 * η) * (∑ S : Finset (Fin n), if 1 ≤ S.card ∧ S.card ≤ D then fh f S ^ 2 else 0)) / A ≤
      entJ f + (2 * (D : ℝ) / η + 6) * dirE f :=
    (div_le_iff₀ hApos).mpr (by linarith [hnum])
  linarith

/-! ### Part 4: Soft-`A` Orlicz–Hodge Primal–Dual Equivalence & Weak Duality (`thm_O1`) -/

private theorem thm_O1 (n : ℕ) (A c : ℝ) (hA : 1 ≤ A) (_hc : 3 ≤ c) :
    ((∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)) +
        (3 + 2 * Real.log A) * (avg (fun x => f x ^ 2) - fh f ∅ ^ 2) ≤
        A * entJ f + A * c * dirE f) ↔
     (∀ ψ f : (Fin n → Bool) → ℝ, fh ψ ∅ = 0 → (∀ x, |f x| ≤ 1) →
      avg (fun x => f x * ψ x) - (entJ f + c * dirE f) ≤
        A * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S))) ∧
    (∀ (ψ u : (Fin n → Bool) → ℝ) (H : Fin n → (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → ℝ),
      (∀ x, (∑ i, (H i x - H i (Function.update x i (!(x i)))) / 2) + u x = ψ x) →
      (∀ x, |f x| ≤ 1) →
      avg (fun x => f x * ψ x) - (entJ f + c * dirE f) ≤
        avg (fun x => |u x|) + ∑ i, avg (fun x => cs c (H i x))) := by
  have hApos : 0 < A := by linarith
  have hvar_eq : ∀ f : (Fin n → Bool) → ℝ,
      avg (fun x => f x ^ 2) - fh f ∅ ^ 2 =
      ∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2 := by
    intro f; rw [← parseval, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), add_sub_cancel_left]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
  constructor
  · constructor
    · intro hprim ψ f hψ0 hf
      have hplan : avg (fun x => f x * ψ x) =
          ∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S * fh ψ S := by
        rw [plancherel]; refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S = ∅
        · subst hS; simp [hψ0]
        · rw [if_neg hS]
      have hfen : avg (fun x => f x * ψ x) ≤
          (∑ S : Finset (Fin n), if S = ∅ then 0 else A * Phic 3 (fh f S / A)) +
          A * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S) := by
        rw [hplan, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S = ∅
        · simp [hS]
        · rw [if_neg hS, if_neg hS, if_neg hS]
          have ht : |fh f S / A| ≤ 1 := by
            rw [abs_div, abs_of_pos hApos]
            exact (div_le_one hApos).mpr ((abs_fh_le_one hf S).trans hA)
          have hm := mul_le_mul_of_nonneg_left (fenchel_le 3 (fh ψ S) (fh f S / A) ht) hApos.le
          have hl : A * (fh ψ S * (fh f S / A)) = fh f S * fh ψ S := by field_simp
          linarith
      have hsc : (∑ S : Finset (Fin n), if S = ∅ then 0 else A * Phic 3 (fh f S / A)) =
          ((∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)) +
            (3 + 2 * Real.log A) * (avg (fun x => f x ^ 2) - fh f ∅ ^ 2)) / A := by
        rw [hvar_eq f, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S = ∅
        · simp [hS]
        · simp [hS, Phi3_div_scale hA]
      rw [hsc] at hfen
      have hdiv : ((∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)) +
          (3 + 2 * Real.log A) * (avg (fun x => f x ^ 2) - fh f ∅ ^ 2)) / A ≤
          entJ f + c * dirE f :=
        (div_le_iff₀ hApos).mpr (by linarith [hprim f hf])
      linarith
    · intro hdual f hf
      let a : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else psi (fh f S / A)
      let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S, a S * chi S x
      have hfhψ : ∀ S, fh ψ S = a S := fun S => fh_sum_chi a S
      have hψ0 : fh ψ ∅ = 0 := by simp [hfhψ, a]
      have hd := hdual ψ f hψ0 hf
      have hdiff : avg (fun x => f x * ψ x) -
          A * (∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S)) =
          ((∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)) +
            (3 + 2 * Real.log A) * (avg (fun x => f x ^ 2) - fh f ∅ ^ 2)) / A := by
        rw [plancherel, Finset.mul_sum, ← Finset.sum_sub_distrib, hvar_eq f, Finset.mul_sum,
          ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hfhψ S]
        by_cases hS : S = ∅
        · simp [hS, a]
        · simp only [a, if_neg hS]
          have ht : |fh f S / A| ≤ 1 := by
            rw [abs_div, abs_of_pos hApos]
            exact (div_le_one hApos).mpr ((abs_fh_le_one hf S).trans hA)
          rw [cs3_psi ht, ← Phi3_div_scale hA (fh f S)]
          field_simp; ring
      have hle : ((∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fh f S ^ 2)) +
          (3 + 2 * Real.log A) * (avg (fun x => f x ^ 2) - fh f ∅ ^ 2)) / A ≤
          entJ f + c * dirE f := by linarith
      have hm := (div_le_iff₀ hApos).mp hle
      linarith [show (entJ f + c * dirE f) * A = A * entJ f + A * c * dirE f by ring]
  · intro ψ u H f hdiv hf
    have hsplit : avg (fun x => f x * ψ x) =
        avg (fun x => f x * u x) + ∑ i : Fin n, avg (fun x => (sgn (x i) * di f i x) * H i x) := by
      calc avg (fun x => f x * ψ x)
          = avg (fun x => f x * u x + ∑ i, f x * ((H i x - H i (Function.update x i (!(x i)))) / 2)) :=
            congrArg avg (funext fun x => by rw [← hdiv x, mul_add, Finset.mul_sum]; ring)
        _ = avg (fun x => f x * u x) +
            ∑ i, avg (fun x => f x * ((H i x - H i (Function.update x i (!(x i)))) / 2)) := by
            rw [avg_add, avg_sum]
        _ = _ := by congr 1; exact Finset.sum_congr rfl fun i _ => div_adj f (H i) i
    have hu_le : avg (fun x => f x * u x) ≤ avg (fun x => |u x|) :=
      avg_mono fun x => by
        calc f x * u x ≤ |f x * u x| := le_abs_self _
          _ = |f x| * |u x| := abs_mul _ _
          _ ≤ 1 * |u x| := mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
          _ = |u x| := one_mul _
    have hH_le : ∀ i : Fin n,
        avg (fun x => (sgn (x i) * di f i x) * H i x) ≤
        avg (fun x => Real.negMulLog (di f i x ^ 2)) + c * avg (fun x => di f i x ^ 2) +
          avg (fun x => cs c (H i x)) := by
      intro i
      rw [← avg_const_mul, ← avg_add, ← avg_add]
      refine avg_mono fun x => ?_
      have ht : |sgn (x i) * di f i x| ≤ 1 := by
        rw [abs_mul, abs_sgn, one_mul]; exact di_bound hf i x
      have hfl := fenchel_le c (H i x) (sgn (x i) * di f i x) ht
      have hsq : (sgn (x i) * di f i x) ^ 2 = di f i x ^ 2 := by
        rw [mul_pow, sgn_sq, one_mul]
      unfold Phic at hfl; rw [hsq] at hfl; linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hH_le i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    unfold entJ dirE; linarith

private theorem thm_O2_dual_real (n : ℕ) (D η : ℝ) (hD : 1 ≤ D) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (ψ f : (Fin n → Bool) → ℝ) (hψ0 : fh ψ ∅ = 0)
    (hψdeg : ∀ S : Finset (Fin n), D < (S.card : ℝ) → fh ψ S = 0)
    (hf : ∀ x, |f x| ≤ 1) :
    avg (fun x => f x * ψ x) - (entJ f + (2 * D / η + 6) * dirE f) ≤
      Real.exp η * ∑ S : Finset (Fin n), if S = ∅ then 0 else cs 3 (fh ψ S) := by
  let Dn : ℕ := Nat.floor D
  have hDn1 : 1 ≤ Dn := Nat.le_floor (by exact_mod_cast hD)
  have hDn_le : (Dn : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hψdeg' : ∀ S : Finset (Fin n), Dn < S.card → fh ψ S = 0 :=
    fun S hS => hψdeg S ((Nat.floor_lt (by linarith)).mp hS)
  have h := thm_O2_dual n Dn η hDn1 hη0 hη1 ψ f hψ0 hψdeg' hf
  have hE_nn : 0 ≤ dirE f := Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
  have hdiv_le : 2 * (Dn : ℝ) / η ≤ 2 * D / η := div_le_div_of_nonneg_right (by linarith) hη0.le
  have hmul : (2 * (Dn : ℝ) / η + 6) * dirE f ≤ (2 * D / η + 6) * dirE f :=
    mul_le_mul_of_nonneg_right (by linarith) hE_nn
  linarith

theorem r22_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R22.H1 :=
  ⟨thm_O2_primal, thm_O2_dual_real, thm_O1⟩

end OMA.FEIR22H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R22.H1 :=
  OMA.FEIR22H1.r22_h1_proof
