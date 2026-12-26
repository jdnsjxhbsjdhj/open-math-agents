import OMAReductions.R_wpc_entropy_influence_conjecture_R23

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R23.H1`
(Door 1 Sharp `B₂` ROF, Universal `2D - 1`, Real `1-DL`, & Entropic Poincaré Package)

We prove all five unconditional theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R23.H1`:

1. **Universal `2D - 1` Real Bound (`thm1_univ_2D_sub_1`, `#170` Thm M2-4b)**:
   For every real `f : (Fin n → Bool) → ℝ` with `Var(f) ≤ 1` (even unbounded `‖f‖_∞`),
   `H_spec(f) ≤ J(f) + 2 · ∑_S |S|² f̂(S)² - I(f)`
   via Gibbs/Shannon subadditivity `h_b(q) ≤ negMulLog q + q` and Gross LSI on each `D_i f`.
2. **Exact Sharp Depth-Free Real-Leaf `B₂` ROFs (`thm2_real_b2_rof`, `#170` Thm M3-1)**:
   For every arbitrary-depth read-once formula `F` over `{NOT, XOR, AND, OR}` on pairwise disjoint
   real leaves `g_ℓ ∈ [-1, 1]` satisfying `H_spec(g_ℓ) ≤ J(g_ℓ) + c · I(g_ℓ)`,
   `H_spec(F) + (6 + 2 log 2) Var(F) ≤ J(F) + (c + 6 + 2 log 2) I(F)`,
   via the exact `Φ₃`-Lyapunov recursion with zero depth loss.
3. **Exact Sharp Depth-Free Boolean `B₂` ROFs (`thm3_bool_b2_rof`, `#170` M3-1 / `#172` M3-3)**:
   For every arbitrary-depth read-once Boolean `B₂` formula `f : (Fin n → Bool) → Bool`,
   `H_spec(sgn ∘ f) + (4 + 2 log 2) Var(sgn ∘ f) ≤ (4 + 2 log 2) I(f)`,
   hence `spectralEntropy f ≤ (2 + 4 / log 2) · totalInfluence f` (`≈ 7.77078 · I`, EXACT SHARP!).
4. **Real `1-Decision Lists` (`thm4_real_1DL`, `#170` Thm M3-3)**:
   For every (even non-monotone) real `1-Decision List` `f` in `[-1, 1]`,
   `H_spec(f) ≤ J(f) + (3 + 4 log 2) · I(f)`.
5. **Universal Hypercube Entropic Poincaré (`thm5_entropic_poincare`, `#175` Thm 2A)**:
   For every real `f : (Fin n → Bool) → ℝ` with `∀ x, |f x| ≤ 1`,
   `negMulLog (Var f) + 3 · Var f ≤ J(f) + 5 · I(f)`,
   via Doob martingale conditional expectations `g_i = E_{>i}[D_i f]`, Gross LSI, and `Φ₃`-Jensen.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR23H1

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

private noncomputable def varR {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  avg (fun x => f x ^ 2) - fh f ∅ ^ 2

private def SuppOn {n : ℕ} (g : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) : Prop :=
  ∀ i x b, i ∉ A → g (Function.update x i b) = g x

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

private lemma avg_split_coord {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    avg g = (avg (fun x => g (Function.update x i false)) +
      avg (fun x => g (Function.update x i true))) / 2 := by
  have hpair : ∀ x : Fin n → Bool,
      g x + g (Function.update x i (!(x i))) =
      g (Function.update x i false) + g (Function.update x i true) := by
    intro x
    cases hxi : x i
    · have hxf : Function.update x i false = x := by
        ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [hxf]
    · have hxt : Function.update x i true = x := by
        ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [hxt]; ring
  have h1 := avg_flip i g
  have h2 : avg g + avg (fun x => g (Function.update x i (!(x i)))) =
      avg (fun x => g (Function.update x i false)) + avg (fun x => g (Function.update x i true)) := by
    rw [← avg_add, ← avg_add]; exact congrArg avg (funext hpair)
  linarith

private lemma avg_sq_eq_zero_iff {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g x ^ 2) = 0 ↔ ∀ x, g x = 0 := by
  constructor
  · intro h x
    unfold avg at h
    have h2 : (1 / (2 : ℝ) ^ n) ≠ 0 := by positivity
    have hsum : ∑ y : Fin n → Bool, g y ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left h2
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g y)).mp hsum x (Finset.mem_univ x)
    exact sq_eq_zero_iff.mp hsq
  · intro h; simp [avg, h]

private lemma di_update_self {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) (b : Bool) :
    di f i (Function.update x i b) = di f i x := by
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
    intro S; unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      mul_one]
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

private lemma plancherel {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh f S * fh g S = avg (fun x => f x * g x) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh f S * fh g S
      = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
          ∑ x, ∑ y, f x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hmul : ((1 / (2 : ℝ) ^ n) * ∑ x, f x * chi S x) *
            ((1 / (2 : ℝ) ^ n) * ∑ y, g y * chi S y) =
            (1 / (2 : ℝ) ^ n) ^ 2 * ((∑ x, f x * chi S x) * ∑ y, g y * chi S y) := by ring
        rw [hmul]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, f x * g y *
          ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, f x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => f x * g x) := by
        unfold avg
        have h : ∑ x : Fin n → Bool, f x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, f x * g x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h]; field_simp

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  simpa [sq] using plancherel g g

private lemma varR_eq_sum_ne {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    varR f = ∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2 := by
  unfold varR
  rw [← parseval f, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  simp only [add_sub_cancel_left]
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
        _ = -fh (di g i) S := by
            simpa [fh] using avg_const_mul (-1) (fun x => di g i x * chi S x)
    linarith
  · rw [if_neg hi]; unfold fh
    have hind : ∀ x b, chi S (Function.update x i b) = chi S x := fun x b =>
      Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    rw [avg_di_mul_indep i g (chi S) hind]
    refine congrArg avg (funext fun x => ?_)
    unfold chi; rw [Finset.prod_insert hi]

private lemma avg_di_sq_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) :
    avg (fun x => di g i x ^ 2) = ∑ S : Finset (Fin n), if i ∈ S then fh g S ^ 2 else 0 := by
  rw [← parseval]
  simp_rw [fh_di]
  have hsq : ∀ T : Finset (Fin n),
      (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 =
      if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by
    by_cases hi : i ∈ T <;> simp [hi]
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
  unfold dirE
  simp_rw [avg_di_sq_eq_sum]
  rw [Finset.sum_comm]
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

/-! ### Part 1: Analytic Lemmas, `Φ₃` Convexity, and Gross Log-Sobolev Inequality -/

private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) : Real.negMulLog p ≤ 1 - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · unfold Real.negMulLog
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hp')
    have hmul := mul_le_mul_of_nonneg_left hlog hp'.le
    rw [one_div, Real.log_inv] at hmul
    have hr : p * (p⁻¹ - 1) = 1 - p := by field_simp
    linarith

private lemma negMulLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  unfold Real.negMulLog
  rw [Real.log_mul ha'.ne' hb'.ne']; ring

private lemma phi_eq (t : ℝ) : phi t = t ^ 2 * Real.log (1 / t ^ 2) := by
  unfold phi Real.negMulLog; rw [one_div, Real.log_inv]; ring

private lemma phi_zero : phi 0 = 0 := by simp [phi]

private lemma phi_one : phi 1 = 0 := by simp [phi]

private lemma phi_neg (t : ℝ) : phi (-t) = phi t := by simp [phi]

private lemma phi_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ phi t := by
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2; linarith
  exact Real.negMulLog_nonneg (sq_nonneg t) ht2

private lemma phi_mul (a b : ℝ) : phi (a * b) = b ^ 2 * phi a + a ^ 2 * phi b := by
  unfold phi; rw [mul_pow]; exact negMulLog_mul (sq_nonneg a) (sq_nonneg b)

private lemma phi_div_two (t : ℝ) : phi (t / 2) = phi t / 4 + (Real.log 2 / 2) * t ^ 2 := by
  have h := phi_mul t (1 / 2)
  have hhalf : phi (1 / 2) = Real.log 2 / 2 := by
    rw [phi_eq]
    have h4 : (1 : ℝ) / ((1 / 2 : ℝ) ^ 2) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; ring
  rw [show t / 2 = t * (1 / 2) by ring, h, hhalf]; ring

private lemma phi_le_two_mul_one_sub {μ : ℝ} (h0 : 0 ≤ μ) (_h1 : μ ≤ 1) :
    phi μ ≤ 2 * μ * (1 - μ) := by
  unfold phi Real.negMulLog
  rw [Real.log_pow]; push_cast
  have h := negMulLog_le_one_sub h0
  unfold Real.negMulLog at h
  nlinarith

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
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq heq

private lemma psi_mono {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a ≤ b) :
    psi a ≤ psi b := by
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
    · rw [psi_zero]; exact hpos_nn b hb_pos hb'.2
  · rcases lt_trichotomy 0 b with hb_pos | rfl | hb_neg
    · have h1 := hpos_nn (-a) (by linarith) (by linarith)
      have h2 := hpos_nn b hb_pos hb'.2
      rw [psi_neg] at h1; linarith
    · have h1 := hpos_nn (-a) (by linarith) (by linarith)
      rw [psi_neg] at h1; rw [psi_zero]; linarith
    · have h := hpos_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : -b ≤ -a)
      rw [psi_neg, psi_neg] at h; linarith

private lemma hasDerivAt_Phi3_ne {t : ℝ} (ht : t ≠ 0) : HasDerivAt Phi3 (psi t) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s ^ 2)) (2 * t / t ^ 2) t := by
    simpa [div_eq_mul_inv, mul_comm] using hsq.log (pow_ne_zero 2 ht)
  have htot := ((hsq.fun_neg).fun_mul hlog).fun_add (hsq.const_mul 3)
  have hval : -(2 * t) * Real.log (t ^ 2) + -(t ^ 2) * (2 * t / t ^ 2) + 3 * (2 * t) = psi t := by
    unfold psi; rw [one_div, Real.log_inv]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp; ring
  rw [hval] at htot; exact htot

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

private lemma Phi3_jensen_avg {n : ℕ} {u : (Fin n → Bool) → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    Phi3 (avg u) ≤ avg (fun x => Phi3 (u x)) := by
  let μ := avg u
  have hμ_abs : |μ| ≤ 1 := by
    rw [abs_le]
    have h1 : avg (fun _ : Fin n → Bool => (-1 : ℝ)) ≤ avg u :=
      avg_mono fun x => (abs_le.mp (hu x)).1
    have h2 : avg u ≤ avg (fun _ : Fin n → Bool => (1 : ℝ)) :=
      avg_mono fun x => (abs_le.mp (hu x)).2
    rw [avg_const] at h1 h2; exact ⟨h1, h2⟩
  have havg : avg (fun x => Phi3 μ + psi μ * (u x - μ)) ≤ avg (fun x => Phi3 (u x)) :=
    avg_mono fun x => Phi3_tangent (hu x) hμ_abs
  have hlhs : avg (fun x => Phi3 μ + psi μ * (u x - μ)) = Phi3 μ := by
    rw [avg_add, avg_const, avg_const_mul, avg_sub, avg_const]; ring
  rwa [hlhs] at havg

private lemma Phi3_jensen {n : ℕ} {u : (Fin n → Bool) → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    phi (fh u ∅) - avg (fun x => phi (u x)) ≤ 3 * varR u := by
  have hμ : fh u ∅ = avg u := by simp [fh, chi]
  have h := Phi3_jensen_avg hu
  unfold Phi3 at h
  rw [avg_add, avg_const_mul] at h
  unfold varR; rw [hμ]; linarith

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
    simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]
    linarith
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
      intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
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
      intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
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
    have h2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have h3 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  suffices hnonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 by
    have hsym : (|a| ^ 2 * Real.log (|a| ^ 2) + |b| ^ 2 * Real.log (|b| ^ 2)) / 2 -
        ((|a| ^ 2 + |b| ^ 2) / 2) * Real.log ((|a| ^ 2 + |b| ^ 2) / 2) ≤ (|a| - |b|) ^ 2 / 2 := by
      rcases le_total |b| |a| with hba | hab
      · exact hnonneg |a| |b| (abs_nonneg a) (abs_nonneg b) hba
      · have := hnonneg |b| |a| (abs_nonneg b) (abs_nonneg a) hab
        rw [add_comm (|b| ^ 2), show (|b| - |a|) ^ 2 = (|a| - |b|) ^ 2 by ring] at this
        linarith
    rw [sq_abs, sq_abs] at hsym; linarith
  intro u v hu0 hv0 hvu
  by_cases hu : u = 0
  · have hv : v = 0 := le_antisymm (hu ▸ hvu) hv0
    simp [hu, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    set s := (u + v) / 2
    set x := (u - v) / (u + v)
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
    have h1 : (1 / (2 : ℝ) ^ m) ^ 2 ≥ 0 := sq_nonneg _
    rw [mul_pow, show (1 / (2 : ℝ) ^ m * ∑ x, u x ^ 2) * (1 / (2 : ℝ) ^ m * ∑ x, v x ^ 2) =
      (1 / (2 : ℝ) ^ m) ^ 2 * ((∑ x, u x ^ 2) * ∑ x, v x ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hsum h1
  have hsq : (Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2))) ^ 2 =
      avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hp : 0 ≤ Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    dirE g = (dirE (fun y => g (Fin.cons false y)) + dirE (fun y => g (Fin.cons true y))) / 2 +
      avg (fun y => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
  unfold dirE
  rw [Fin.sum_univ_succ]
  have h0 : avg (fun x : Fin (m + 1) → Bool => di g 0 x ^ 2) =
      avg (fun y : Fin m → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
    rw [avg_cons]
    have hpt : ∀ b (y : Fin m → Bool),
        di g 0 (Fin.cons b y) = (g (Fin.cons false y) - g (Fin.cons true y)) / 2 := by
      intro b y; unfold di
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
       avg (fun y => di (fun z => g (Fin.cons true z)) j y ^ 2)) / 2 := by
    intro j; rw [avg_cons]
    have hpt : ∀ b (y : Fin m → Bool),
        di g j.succ (Fin.cons b y) = di (fun z => g (Fin.cons b z)) j y := by
      intro b y; unfold di
      have hupd : ∀ c : Bool,
          Function.update (Fin.cons b y : Fin (m + 1) → Bool) j.succ c =
            (Fin.cons b (Function.update y j c) : Fin (m + 1) → Bool) := by
        intro c; ext k; refine Fin.cases ?_ ?_ k
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
        · intro l; by_cases hl : l = j <;> simp [hl]
      rw [hupd false, hupd true]
    simp_rw [hpt]
  rw [h0]
  simp_rw [hsucc, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

private lemma gross_lsi_negMulLog : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    Real.negMulLog (avg (fun x => g x ^ 2)) ≤ avg (fun x => phi (g x)) + 2 * dirE g := by
  intro m
  induction m with
  | zero =>
    intro g
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avg phi dirE
    rw [hfun]; simp
  | succ m ih =>
    intro g
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    set P0 := avg (fun y => g0 y ^ 2)
    set P1 := avg (fun y => g1 y ^ 2)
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
    have ih0 := ih g0
    have ih1 := ih g1
    rw [avg_cons (fun x => g x ^ 2), avg_cons (fun x => phi (g x)), dirE_cons g]
    change Real.negMulLog ((P0 + P1) / 2) ≤
      (avg (fun y => phi (g0 y)) + avg (fun y => phi (g1 y))) / 2 +
        2 * ((dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2))
    unfold Real.negMulLog at ih0 ih1 ⊢
    linarith

/-! ### Part 2: Theorem 1 — Universal `2‖Lf‖₂² - I` Real Bound (`#170` Thm M2-4b) -/

private lemma shannon_subadd {n : ℕ} (p : Finset (Fin n) → ℝ) (hp : ∀ S, 0 ≤ p S)
    (hsum : ∑ S : Finset (Fin n), p S = 1) :
    ∑ S : Finset (Fin n), Real.negMulLog (p S) ≤
      ∑ i : Fin n, (Real.negMulLog (∑ S : Finset (Fin n), if i ∈ S then p S else 0) +
        ∑ S : Finset (Fin n), if i ∈ S then p S else 0) := by
  let q : Fin n → ℝ := fun i => ∑ S : Finset (Fin n), if i ∈ S then p S else 0
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    Finset.sum_nonneg fun S _ => by split_ifs <;> [exact hp S; exact le_rfl]
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    calc q i ≤ ∑ S : Finset (Fin n), p S :=
          Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact hp S]
      _ = 1 := hsum
  have h1mq : ∀ i, 1 - q i = ∑ S : Finset (Fin n), if i ∉ S then p S else 0 := fun i => by
    have hadd : q i + (∑ S : Finset (Fin n), if i ∉ S then p S else 0) = ∑ S, p S := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
    linarith
  let Q : Finset (Fin n) → ℝ := fun S => ∏ i : Fin n, if i ∈ S then q i else 1 - q i
  have hQsum : ∑ S : Finset (Fin n), Q S = 1 := by
    rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
      ext S; simp]
    rw [sum_powerset_prod_ite]
    simp [add_sub_cancel]
  have hQ_nn : ∀ S, 0 ≤ Q S := fun S =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> [exact hq0 i; linarith [hq1 i]]
  have hpt : ∀ S : Finset (Fin n),
      Real.negMulLog (p S) ≤ Q S - p S +
        ∑ i : Fin n, (if i ∈ S then -(p S * Real.log (q i)) else -(p S * Real.log (1 - q i))) := by
    intro S
    rcases (hp S).eq_or_lt with hp0 | hp_pos
    · rw [← hp0]; simp [hQ_nn S]
    · have hfac_pos : ∀ i : Fin n, 0 < (if i ∈ S then q i else 1 - q i) := fun i => by
        by_cases hi : i ∈ S
        · rw [if_pos hi]
          have hle : p S ≤ q i := by
            have := Finset.single_le_sum (f := fun T : Finset (Fin n) => if i ∈ T then p T else 0)
              (fun T _ => by split_ifs <;> [exact hp T; exact le_rfl]) (Finset.mem_univ S)
            simpa [hi] using this
          linarith
        · rw [if_neg hi, h1mq i]
          have hle : p S ≤ ∑ T : Finset (Fin n), if i ∉ T then p T else 0 := by
            have := Finset.single_le_sum (f := fun T : Finset (Fin n) => if i ∉ T then p T else 0)
              (fun T _ => by by_cases h : i ∉ T <;> simp [h, hp T]) (Finset.mem_univ S)
            simpa [hi] using this
          linarith
      have hQpos : 0 < Q S := Finset.prod_pos fun i _ => hfac_pos i
      have hgibbs : p S * Real.log (Q S / p S) ≤ Q S - p S := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hQpos hp_pos)
        have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
        have h3 : p S * (Q S / p S - 1) = Q S - p S := by field_simp
        linarith
      rw [Real.log_div hQpos.ne' hp_pos.ne'] at hgibbs
      have hlogQ : Real.log (Q S) = ∑ i : Fin n, Real.log (if i ∈ S then q i else 1 - q i) :=
        Real.log_prod fun i _ => (hfac_pos i).ne'
      have hsum_eq : -(p S * Real.log (Q S)) =
          ∑ i : Fin n, (if i ∈ S then -(p S * Real.log (q i)) else -(p S * Real.log (1 - q i))) := by
        rw [hlogQ, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
      unfold Real.negMulLog
      linarith
  calc ∑ S : Finset (Fin n), Real.negMulLog (p S)
      ≤ ∑ S : Finset (Fin n), (Q S - p S +
          ∑ i : Fin n, (if i ∈ S then -(p S * Real.log (q i)) else -(p S * Real.log (1 - q i)))) :=
        Finset.sum_le_sum fun S _ => hpt S
    _ = (∑ S, Q S - ∑ S, p S) +
        ∑ i : Fin n, ∑ S : Finset (Fin n),
          (if i ∈ S then -(p S * Real.log (q i)) else -(p S * Real.log (1 - q i))) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    _ = ∑ i : Fin n, (Real.negMulLog (q i) + Real.negMulLog (1 - q i)) := by
        rw [hQsum, hsum, sub_self, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsplit : ∑ S : Finset (Fin n),
            (if i ∈ S then -(p S * Real.log (q i)) else -(p S * Real.log (1 - q i))) =
            (∑ S : Finset (Fin n), if i ∈ S then -(p S * Real.log (q i)) else 0) +
            (∑ S : Finset (Fin n), if i ∉ S then -(p S * Real.log (1 - q i)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
        rw [hsplit]
        have h1 : (∑ S : Finset (Fin n), if i ∈ S then -(p S * Real.log (q i)) else 0) =
            Real.negMulLog (q i) := by
          unfold Real.negMulLog; dsimp [q]
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
        have h2 : (∑ S : Finset (Fin n), if i ∉ S then -(p S * Real.log (1 - q i)) else 0) =
            Real.negMulLog (1 - q i) := by
          unfold Real.negMulLog; rw [h1mq i, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
        rw [h1, h2]
    _ ≤ ∑ i : Fin n, (Real.negMulLog (q i) + q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := negMulLog_le_one_sub (show 0 ≤ 1 - q i by linarith [hq1 i])
        linarith

private lemma sum_dirE_di {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∑ i : Fin n, dirE (di f i) =
      (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh f S ^ 2) - dirE f := by
  have hstep : ∀ i : Fin n,
      dirE (di f i) = ∑ S : Finset (Fin n), if i ∈ S then ((S.card : ℝ) - 1) * fh f S ^ 2 else 0 := by
    intro i
    rw [dirE_eq_sum_card]
    simp_rw [fh_di]
    have hite : ∀ T : Finset (Fin n),
        (T.card : ℝ) * (if i ∈ T then (0 : ℝ) else fh f (insert i T)) ^ 2 =
        if i ∉ T then (T.card : ℝ) * fh f (insert i T) ^ 2 else 0 := fun T => by
      by_cases hi : i ∈ T <;> simp [hi]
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
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.card_insert_of_notMem hT]; push_cast; ring
  simp_rw [hstep]
  rw [Finset.sum_comm, dirE_eq_sum_card, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by simp
  rw [hcard]; ring

private theorem thm1_univ_2D_sub_1 (n : ℕ) (f : (Fin n → Bool) → ℝ) (hV : varR f ≤ 1) :
    entS f ≤ entJ f + 2 * (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh f S ^ 2) - dirE f := by
  set V := varR f
  have hV_nn : 0 ≤ V := varR_nonneg f
  rcases hV_nn.eq_or_lt with hV0 | hVpos
  · have hfh0 : ∀ S : Finset (Fin n), S ≠ ∅ → fh f S = 0 := by
      intro S hS
      have hsum : ∑ T : Finset (Fin n), (if T = ∅ then 0 else fh f T ^ 2) = 0 := by
        rw [← varR_eq_sum_ne]; exact hV0.symm
      have hT := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => by
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]).mp hsum S (Finset.mem_univ S)
      rw [if_neg hS] at hT
      exact sq_eq_zero_iff.mp hT
    have hH0 : entS f = 0 := Finset.sum_eq_zero fun S _ => by
      by_cases hS : S = ∅ <;> simp [hS, hfh0, phi_zero]
    have hE0 : dirE f = 0 := by
      rw [dirE_eq_sum_card]
      exact Finset.sum_eq_zero fun S _ => by
        by_cases hS : S = ∅
        · simp [hS]
        · simp [hfh0 S hS]
    have hL0 : ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S _ => by
        by_cases hS : S = ∅
        · simp [hS]
        · simp [hfh0 S hS]
    have hJ0 : entJ f = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdi0 : avg (fun x => di f i x ^ 2) = 0 := by
        rw [avg_di_sq_eq_sum]
        refine Finset.sum_eq_zero fun S _ => ?_
        by_cases hi : i ∈ S
        · have hne : S ≠ ∅ := Finset.ne_empty_of_mem hi
          simp [hi, hfh0 S hne]
        · simp [hi]
      have hall := (avg_sq_eq_zero_iff (di f i)).mp hdi0
      simp [avg, hall, phi_zero]
    rw [hH0, hJ0, hL0, hE0]; norm_num
  · let p : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else fh f S ^ 2 / V
    have hp_nn : ∀ S, 0 ≤ p S := fun S => by
      dsimp [p]; split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) hVpos.le]
    have hp_sum : ∑ S : Finset (Fin n), p S = 1 := by
      have h1 : ∑ S : Finset (Fin n), p S =
          (∑ S : Finset (Fin n), if S = ∅ then 0 else fh f S ^ 2) / V := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun S _ => by
          dsimp [p]; split_ifs <;> simp
      rw [h1, ← varR_eq_sum_ne]; exact div_self hVpos.ne'
    have hq_eq : ∀ i : Fin n,
        (∑ S : Finset (Fin n), if i ∈ S then p S else 0) = avg (fun x => di f i x ^ 2) / V := by
      intro i; rw [avg_di_sq_eq_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · have hne : S ≠ ∅ := Finset.ne_empty_of_mem hi
        simp [p, hi, hne]
      · simp [hi]
    have hsh := shannon_subadd p hp_nn hp_sum
    simp_rw [hq_eq] at hsh
    have hmul := mul_le_mul_of_nonneg_left hsh hVpos.le
    have hlhs : V * ∑ S : Finset (Fin n), Real.negMulLog (p S) =
        entS f - Real.negMulLog V := by
      rw [Finset.mul_sum]
      have hterm : ∀ S : Finset (Fin n),
          V * Real.negMulLog (p S) =
          (if S = ∅ then 0 else phi (fh f S)) - (if S = ∅ then 0 else fh f S ^ 2) * (-Real.log V) := by
        intro S; dsimp [p]
        by_cases hS : S = ∅
        · simp [hS]
        · rw [if_neg hS, if_neg hS, if_neg hS]
          have hnm := negMulLog_mul hVpos.le (div_nonneg (sq_nonneg (fh f S)) hVpos.le)
          rw [mul_div_cancel₀ _ hVpos.ne'] at hnm
          have hcancel : (fh f S ^ 2 / V) * (-V * Real.log V) = -(fh f S ^ 2 * Real.log V) := by
            field_simp [hVpos.ne']
          unfold phi; unfold Real.negMulLog at hnm ⊢
          linarith
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← varR_eq_sum_ne]
      unfold entS Real.negMulLog; ring
    have hrhs : V * ∑ i : Fin n, (Real.negMulLog (avg (fun x => di f i x ^ 2) / V) +
          avg (fun x => di f i x ^ 2) / V) =
        (∑ i : Fin n, Real.negMulLog (avg (fun x => di f i x ^ 2))) +
          dirE f * Real.log V + dirE f := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin n,
          V * (Real.negMulLog (avg (fun x => di f i x ^ 2) / V) +
            avg (fun x => di f i x ^ 2) / V) =
          Real.negMulLog (avg (fun x => di f i x ^ 2)) +
            avg (fun x => di f i x ^ 2) * Real.log V + avg (fun x => di f i x ^ 2) := by
        intro i
        have hI_nn : 0 ≤ avg (fun x => di f i x ^ 2) := avg_nonneg fun _ => sq_nonneg _
        have hnm := negMulLog_mul hVpos.le (div_nonneg hI_nn hVpos.le)
        rw [mul_div_cancel₀ _ hVpos.ne'] at hnm
        have hdiv : V * (avg (fun x => di f i x ^ 2) / V) = avg (fun x => di f i x ^ 2) :=
          mul_div_cancel₀ _ hVpos.ne'
        have hcancel : (avg (fun x => di f i x ^ 2) / V) * (-V * Real.log V) =
            -(avg (fun x => di f i x ^ 2) * Real.log V) := by
          field_simp [hVpos.ne']
        unfold Real.negMulLog at hnm ⊢
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
    rw [hlhs, hrhs] at hmul
    have hlsi : ∑ i : Fin n, Real.negMulLog (avg (fun x => di f i x ^ 2)) ≤
        entJ f + 2 * ((∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh f S ^ 2) - dirE f) := by
      calc ∑ i : Fin n, Real.negMulLog (avg (fun x => di f i x ^ 2))
          ≤ ∑ i : Fin n, (avg (fun x => phi (di f i x)) + 2 * dirE (di f i)) :=
            Finset.sum_le_sum fun i _ => gross_lsi_negMulLog n (di f i)
        _ = entJ f + 2 * ∑ i : Fin n, dirE (di f i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        _ = entJ f + 2 * ((∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fh f S ^ 2) - dirE f) := by
            rw [sum_dirE_di]
    have hlogV : Real.log V ≤ 0 := Real.log_nonpos hVpos.le hV
    have hpoinc : V ≤ dirE f := poincare_real f
    have hdrop : (dirE f - V) * Real.log V ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hlogV
    unfold Real.negMulLog at hmul hlsi
    linarith

/-! ### Part 3: Disjoint-Support Factorization & Theorems 2–3 (`B₂` ROFs) -/

private lemma suppOn_comp {n : ℕ} {g : (Fin n → Bool) → ℝ} {A : Finset (Fin n)}
    (hg : SuppOn g A) (F : ℝ → ℝ) : SuppOn (fun x => F (g x)) A := fun i x b hi => by
  dsimp only; rw [hg i x b hi]

private lemma suppOn_bin {n : ℕ} {g h : (Fin n → Bool) → ℝ} {A B : Finset (Fin n)}
    (hg : SuppOn g A) (hh : SuppOn h B) (F : ℝ → ℝ → ℝ) :
    SuppOn (fun x => F (g x) (h x)) (A ∪ B) := fun i x b hi => by
  rw [Finset.mem_union] at hi; push Not at hi
  dsimp only; rw [hg i x b hi.1, hh i x b hi.2]

private lemma suppOn_di {n : ℕ} {g : (Fin n → Bool) → ℝ} {A : Finset (Fin n)}
    (hg : SuppOn g A) (j : Fin n) : SuppOn (di g j) A := fun i x b hi => by
  unfold di
  by_cases hij : i = j
  · subst hij; simp
  · rw [Function.update_comm hij, Function.update_comm hij, hg i _ b hi, hg i _ b hi]

private lemma suppOn_chi {n : ℕ} {S A : Finset (Fin n)} (hSA : S ⊆ A) :
    SuppOn (chi S) A := fun i x b hi => by
  unfold chi
  exact Finset.prod_congr rfl fun j hj => by
    have hij : j ≠ i := fun h => hi (hSA (h ▸ hj))
    simp [hij]

private lemma fh_eq_zero_of_not_subset {n : ℕ} {g : (Fin n → Bool) → ℝ} {A S : Finset (Fin n)}
    (hg : SuppOn g A) (hS : ¬ S ⊆ A) : fh g S = 0 := by
  have hex : ∃ i ∈ S, i ∉ A := by
    by_contra hall; push Not at hall; exact hS hall
  obtain ⟨i, hiS, hiA⟩ := hex
  have hneg : ∀ x : Fin n → Bool,
      g (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i))) =
      -(g x * chi S x) := by
    intro x
    rw [hg i x (!(x i)) hiA]
    unfold chi
    rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase S _ hiS, Function.update_self]
    have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
        ∏ j ∈ S.erase i, sgn (x j) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; cases x i <;> simp [sgn]
  have h1 := avg_flip i (fun x => g x * chi S x)
  have h2 : avg (fun x => g (Function.update x i (!(x i))) * chi S (Function.update x i (!(x i)))) =
      -fh g S := by
    rw [congrArg avg (funext hneg)]
    simpa [fh] using avg_const_mul (-1) (fun x => g x * chi S x)
  unfold fh at h1 h2 ⊢; linarith

private lemma avg_mul_of_disjoint {n : ℕ} {g h : (Fin n → Bool) → ℝ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hg : SuppOn g A) (hh : SuppOn h B) :
    avg (fun x => g x * h x) = avg g * avg h := by
  rw [← plancherel, Finset.sum_eq_single ∅]
  · simp [fh, chi]
  · intro S _ hS
    by_cases hSA : S ⊆ A
    · have hSB : ¬ S ⊆ B := fun hSB => by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact Finset.disjoint_left.mp hAB (hSA hi) (hSB hi)
      rw [fh_eq_zero_of_not_subset hh hSB, mul_zero]
    · rw [fh_eq_zero_of_not_subset hg hSA, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ ∅) h0

private lemma fh_mul_of_disjoint {n : ℕ} {g h : (Fin n → Bool) → ℝ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hg : SuppOn g A) (hh : SuppOn h B) (S : Finset (Fin n)) :
    fh (fun x => g x * h x) S = if S ⊆ A ∪ B then fh g (S ∩ A) * fh h (S ∩ B) else 0 := by
  by_cases hS : S ⊆ A ∪ B
  · rw [if_pos hS]
    have hchi : ∀ x : Fin n → Bool, chi S x = chi (S ∩ A) x * chi (S ∩ B) x := by
      intro x; unfold chi
      rw [← Finset.prod_union (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hi => by rcases Finset.mem_union.mp (hS hi) with ha | hb <;> [exact Or.inl ⟨hi, ha⟩; exact Or.inr ⟨hi, hb⟩],
        fun h => h.elim And.left And.left⟩
    have heq : (fun x => (g x * h x) * chi S x) =
        fun x => (g x * chi (S ∩ A) x) * (h x * chi (S ∩ B) x) := funext fun x => by
      rw [hchi x]; ring
    unfold fh; rw [heq]
    have hg' : SuppOn (fun x => g x * chi (S ∩ A) x) A := fun i x b hi => by
      dsimp only; rw [hg i x b hi, suppOn_chi Finset.inter_subset_right i x b hi]
    have hh' : SuppOn (fun x => h x * chi (S ∩ B) x) B := fun i x b hi => by
      dsimp only; rw [hh i x b hi, suppOn_chi Finset.inter_subset_right i x b hi]
    exact avg_mul_of_disjoint hAB hg' hh'
  · rw [if_neg hS]
    exact fh_eq_zero_of_not_subset (suppOn_bin hg hh (· * ·)) hS

private lemma di_eq_zero_of_not_mem {n : ℕ} {g : (Fin n → Bool) → ℝ} {A : Finset (Fin n)}
    (hg : SuppOn g A) {i : Fin n} (hi : i ∉ A) (x : Fin n → Bool) : di g i x = 0 := by
  unfold di; rw [hg i x false hi, hg i x true hi]; ring

private lemma sum_fset_union_disjoint {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (G : Finset (Fin n) → ℝ) (hG : ∀ S, ¬ S ⊆ A ∪ B → G S = 0) :
    ∑ S : Finset (Fin n), G S =
      ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ B.powerset, G (S₁ ∪ S₂) := by
  rw [show ∑ S : Finset (Fin n), G S = ∑ S ∈ (A ∪ B).powerset, G S by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    exact hG S (fun h => hS (Finset.mem_powerset.mpr h))]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
    have h1 : (p₁.1 ∪ p₁.2) ∩ A = p₁.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₁.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hp₁.2), Finset.union_empty]
    have h2 : (p₂.1 ∪ p₂.2) ∩ A = p₂.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₂.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hp₂.2), Finset.union_empty]
    have h3 : (p₁.1 ∪ p₁.2) ∩ B = p₁.2 := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hp₁.1),
        Finset.empty_union, Finset.inter_eq_left.mpr hp₁.2]
    have h4 : (p₂.1 ∪ p₂.2) ∩ B = p₂.2 := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hp₂.1),
        Finset.empty_union, Finset.inter_eq_left.mpr hp₂.2]
    exact Prod.ext (by rw [← h1, ← h2, heq]) (by rw [← h3, ← h4, heq])
  · intro S hS
    rw [Finset.mem_powerset] at hS
    refine ⟨(S ∩ A, S ∩ B), by simp [Finset.inter_subset_right], ?_⟩
    ext i; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hi => by rcases Finset.mem_union.mp (hS hi) with ha | hb <;> [exact Or.inl ⟨hi, ha⟩; exact Or.inr ⟨hi, hb⟩]⟩
  · intro _ _; rfl

private lemma sum_powerset_supp {n : ℕ} {g : (Fin n → Bool) → ℝ} {A : Finset (Fin n)}
    (hg : SuppOn g A) (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    ∑ S ∈ A.powerset.erase ∅, F (fh g S) = ∑ S : Finset (Fin n), if S = ∅ then 0 else F (fh g S) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_subset (fun S hS => by
    simp only [Finset.mem_erase, Finset.mem_powerset] at hS
    simp [hS.1]) fun S hS hnot => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hnsub : ¬ S ⊆ A := fun hsub => hnot (Finset.mem_erase.mpr ⟨hS, Finset.mem_powerset.mpr hsub⟩)
  rw [fh_eq_zero_of_not_subset hg hnsub, hF0]

private lemma sum_split_coord_disjoint {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (G : Fin n → ℝ) (hG : ∀ i, i ∉ A ∪ B → G i = 0) :
    ∑ i : Fin n, G i = (∑ i ∈ A, G i) + (∑ i ∈ B, G i) := by
  rw [← Finset.sum_union hAB]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hG i hi

private lemma neg_invariants {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    entS (fun x => -g x) = entS g ∧
    entJ (fun x => -g x) = entJ g ∧
    dirE (fun x => -g x) = dirE g ∧
    varR (fun x => -g x) = varR g := by
  have hfh : ∀ S, fh (fun x => -g x) S = -fh g S := fun S => by
    unfold fh; simpa [neg_mul] using avg_const_mul (-1) (fun x => g x * chi S x)
  have hdi : ∀ i x, di (fun y => -g y) i x = -di g i x := fun i x => by unfold di; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold entS; refine Finset.sum_congr rfl fun S _ => by simp [hfh, phi_neg]
  · unfold entJ; refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => by simp [hdi, phi_neg])
  · unfold dirE; refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => by simp [hdi])
  · unfold varR; simp [hfh]

private lemma xor_identities {n : ℕ} {g h : (Fin n → Bool) → ℝ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hg : SuppOn g A) (hh : SuppOn h B) :
    let F := fun x => g x * h x
    let Mg := avg (fun x => g x ^ 2)
    let Mh := avg (fun x => h x ^ 2)
    varR F = Mh * varR g + Mg * varR h - varR g * varR h ∧
    dirE F = Mh * dirE g + Mg * dirE h ∧
    entJ F = Mh * entJ g + dirE g * avg (fun x => phi (h x)) +
      Mg * entJ h + dirE h * avg (fun x => phi (g x)) ∧
    entS F = Mh * entS g + varR h * phi (fh g ∅) + Mg * entS h + varR g * phi (fh h ∅) := by
  intro F Mg Mh
  have hMF : avg (fun x => F x ^ 2) = Mg * Mh := by
    have : (fun x => F x ^ 2) = fun x => g x ^ 2 * h x ^ 2 := funext fun x => by dsimp [F]; ring
    rw [this]; exact avg_mul_of_disjoint hAB (suppOn_comp hg (· ^ 2)) (suppOn_comp hh (· ^ 2))
  have hmuF : fh F ∅ = fh g ∅ * fh h ∅ := by
    simpa [F] using fh_mul_of_disjoint hAB hg hh ∅
  have hV : varR F = Mh * varR g + Mg * varR h - varR g * varR h := by
    unfold varR at *; rw [hMF, hmuF]; dsimp [Mg, Mh]; ring
  have hdi_A : ∀ i ∈ A, ∀ x, di F i x = di g i x * h x := fun i hi x => by
    have hiB : i ∉ B := Finset.disjoint_left.mp hAB hi
    unfold di; dsimp [F]; rw [hh i x false hiB, hh i x true hiB]; ring
  have hdi_B : ∀ i ∈ B, ∀ x, di F i x = g x * di h i x := fun i hi x => by
    have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
    unfold di; dsimp [F]; rw [hg i x false hiA, hg i x true hiA]; ring
  have hdi_out : ∀ i, i ∉ A ∪ B → ∀ x, di F i x = 0 := fun i hi x =>
    di_eq_zero_of_not_mem (suppOn_bin hg hh (· * ·)) hi x
  have hdirE_g : dirE g = ∑ i ∈ A, avg (fun x => di g i x ^ 2) := by
    unfold dirE; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hg hi]
  have hdirE_h : dirE h = ∑ i ∈ B, avg (fun x => di h i x ^ 2) := by
    unfold dirE; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hh hi]
  have hentJ_g : entJ g = ∑ i ∈ A, avg (fun x => phi (di g i x)) := by
    unfold entJ; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hg hi, phi_zero]
  have hentJ_h : entJ h = ∑ i ∈ B, avg (fun x => phi (di h i x)) := by
    unfold entJ; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hh hi, phi_zero]
  have hE : dirE F = Mh * dirE g + Mg * dirE h := by
    unfold dirE
    rw [sum_split_coord_disjoint hAB _ fun i hi => by simp [avg, hdi_out i hi]]
    have h1 : ∑ i ∈ A, avg (fun x => di F i x ^ 2) = Mh * dirE g := by
      rw [hdirE_g, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => di F i x ^ 2) = fun x => di g i x ^ 2 * h x ^ 2 := funext fun x => by
        rw [hdi_A i hi x]; ring
      rw [heq, avg_mul_of_disjoint hAB (suppOn_comp (suppOn_di hg i) (· ^ 2)) (suppOn_comp hh (· ^ 2))]
      ring
    have h2 : ∑ i ∈ B, avg (fun x => di F i x ^ 2) = Mg * dirE h := by
      rw [hdirE_h, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => di F i x ^ 2) = fun x => g x ^ 2 * di h i x ^ 2 := funext fun x => by
        rw [hdi_B i hi x]; ring
      rw [heq, avg_mul_of_disjoint hAB (suppOn_comp hg (· ^ 2)) (suppOn_comp (suppOn_di hh i) (· ^ 2))]
    rw [h1, h2]; rfl
  have hJ : entJ F = Mh * entJ g + dirE g * avg (fun x => phi (h x)) +
      Mg * entJ h + dirE h * avg (fun x => phi (g x)) := by
    unfold entJ
    rw [sum_split_coord_disjoint hAB _ fun i hi => by simp [avg, hdi_out i hi, phi_zero]]
    have h1 : ∑ i ∈ A, avg (fun x => phi (di F i x)) =
        Mh * entJ g + dirE g * avg (fun x => phi (h x)) := by
      rw [hentJ_g, hdirE_g, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => phi (di F i x)) =
          fun x => h x ^ 2 * phi (di g i x) + di g i x ^ 2 * phi (h x) := funext fun x => by
        rw [hdi_A i hi x, phi_mul]
      rw [heq, avg_add,
        show (fun x => h x ^ 2 * phi (di g i x)) = fun x => phi (di g i x) * h x ^ 2 from
          funext fun _ => mul_comm _ _,
        avg_mul_of_disjoint hAB (suppOn_comp (suppOn_di hg i) phi) (suppOn_comp hh (· ^ 2)),
        avg_mul_of_disjoint hAB (suppOn_comp (suppOn_di hg i) (· ^ 2)) (suppOn_comp hh phi)]
      dsimp [Mh]; ring
    have h2 : ∑ i ∈ B, avg (fun x => phi (di F i x)) =
        Mg * entJ h + dirE h * avg (fun x => phi (g x)) := by
      rw [hentJ_h, hdirE_h, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => phi (di F i x)) =
          fun x => g x ^ 2 * phi (di h i x) + di h i x ^ 2 * phi (g x) := funext fun x => by
        rw [hdi_B i hi x, phi_mul]; ring
      rw [heq, avg_add,
        avg_mul_of_disjoint hAB (suppOn_comp hg (· ^ 2)) (suppOn_comp (suppOn_di hh i) phi),
        show (fun x => di h i x ^ 2 * phi (g x)) = fun x => phi (g x) * di h i x ^ 2 from
          funext fun _ => mul_comm _ _,
        avg_mul_of_disjoint hAB (suppOn_comp hg phi) (suppOn_comp (suppOn_di hh i) (· ^ 2))]
      dsimp [Mg]; ring
    rw [h1, h2]; unfold entJ; ring
  have hS : entS F = Mh * entS g + varR h * phi (fh g ∅) + Mg * entS h + varR g * phi (fh h ∅) := by
    unfold entS
    rw [sum_fset_union_disjoint hAB _ fun S hS => by
      by_cases h0 : S = ∅
      · simp [h0]
      · rw [if_neg h0, fh_mul_of_disjoint hAB hg hh, if_neg hS, phi_zero]]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A)]
    have hS1_0 : ∑ S₂ ∈ B.powerset, (if ∅ ∪ S₂ = ∅ then 0 else phi (fh F (∅ ∪ S₂))) =
        fh g ∅ ^ 2 * entS h + varR h * phi (fh g ∅) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B)]
      simp only [Finset.empty_union, ite_true, zero_add]
      have hterm : ∀ S₂ ∈ B.powerset.erase ∅,
          (if S₂ = ∅ then 0 else phi (fh F S₂)) =
          fh g ∅ ^ 2 * phi (fh h S₂) + fh h S₂ ^ 2 * phi (fh g ∅) := by
        intro S₂ hS₂
        have hne : S₂ ≠ ∅ := (Finset.mem_erase.mp hS₂).1
        have hsub : S₂ ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₂).2
        rw [if_neg hne, fh_mul_of_disjoint hAB hg hh, if_pos (hsub.trans Finset.subset_union_right),
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hsub),
          Finset.inter_eq_left.mpr hsub, phi_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_powerset_supp hh phi phi_zero, sum_powerset_supp hh (· ^ 2) (by norm_num),
        ← varR_eq_sum_ne]; rfl
    have hS1_ne : ∀ S₁ ∈ A.powerset.erase ∅,
        ∑ S₂ ∈ B.powerset, (if S₁ ∪ S₂ = ∅ then 0 else phi (fh F (S₁ ∪ S₂))) =
        Mh * phi (fh g S₁) + fh g S₁ ^ 2 * (entS h + phi (fh h ∅)) := by
      intro S₁ hS₁
      have hne1 : S₁ ≠ ∅ := (Finset.mem_erase.mp hS₁).1
      have hsub1 : S₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₁).2
      have hterm : ∀ S₂ ∈ B.powerset,
          (if S₁ ∪ S₂ = ∅ then 0 else phi (fh F (S₁ ∪ S₂))) =
          fh h S₂ ^ 2 * phi (fh g S₁) + fh g S₁ ^ 2 * phi (fh h S₂) := by
        intro S₂ hS₂
        have hsub2 : S₂ ⊆ B := Finset.mem_powerset.mp hS₂
        have hne12 : S₁ ∪ S₂ ≠ ∅ := fun h => hne1 (Finset.union_eq_empty.mp h).1
        rw [if_neg hne12, fh_mul_of_disjoint hAB hg hh, if_pos (Finset.union_subset_union hsub1 hsub2)]
        have hiA : (S₁ ∪ S₂) ∩ A = S₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hsub1,
            Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hsub2), Finset.union_empty]
        have hiB : (S₁ ∪ S₂) ∩ B = S₂ := by
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hsub1),
            Finset.empty_union, Finset.inter_eq_left.mpr hsub2]
        rw [hiA, hiB, phi_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hBsq : ∑ S₂ ∈ B.powerset, fh h S₂ ^ 2 = Mh := by
        dsimp [Mh]; rw [← parseval h]
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
        rw [fh_eq_zero_of_not_subset hh (fun h => hS (Finset.mem_powerset.mpr h))]; norm_num
      have hBphi : ∑ S₂ ∈ B.powerset, phi (fh h S₂) = entS h + phi (fh h ∅) := by
        rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B),
          sum_powerset_supp hh phi phi_zero]; unfold entS; ring
      rw [hBsq, hBphi]
    rw [hS1_0, Finset.sum_congr rfl hS1_ne, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_powerset_supp hg phi phi_zero,
      sum_powerset_supp hg (· ^ 2) (by norm_num), ← varR_eq_sum_ne]
    have hVge : fh g ∅ ^ 2 + varR g = Mg := by unfold varR; dsimp [Mg]; ring
    rw [← hVge]; unfold entS; ring
  exact ⟨hV, hE, hJ, hS⟩

private lemma and_identities {n : ℕ} {g h : (Fin n → Bool) → ℝ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hg : SuppOn g A) (hh : SuppOn h B) :
    let F := fun x => (1 + g x + h x - g x * h x) / 2
    let u := fun x => (1 - g x) / 2
    let v := fun x => (1 - h x) / 2
    let Mu := avg (fun x => u x ^ 2)
    let Mv := avg (fun x => v x ^ 2)
    varR F = Mv * varR g + Mu * varR h - varR g * varR h / 4 ∧
    dirE F = Mv * dirE g + Mu * dirE h ∧
    entJ F = Mv * entJ g + dirE g * avg (fun x => phi (v x)) +
      Mu * entJ h + dirE h * avg (fun x => phi (u x)) ∧
    entS F = Mv * entS g + Mu * entS h +
      varR g * phi (fh v ∅) + varR h * phi (fh u ∅) + (Real.log 2 / 2) * varR g * varR h := by
  intro F u v Mu Mv
  have hu_supp : SuppOn u A := suppOn_comp hg fun t => (1 - t) / 2
  have hv_supp : SuppOn v B := suppOn_comp hh fun t => (1 - t) / 2
  have hF_eq : F = fun x => 1 - 2 * (u x * v x) := funext fun x => by dsimp [F, u, v]; ring
  have hF_supp : SuppOn F (A ∪ B) := by
    rw [hF_eq]; exact suppOn_comp (suppOn_bin hu_supp hv_supp (· * ·)) (fun t => 1 - 2 * t)
  have hVu : varR u = varR g / 4 := by
    have hfh0 : fh u ∅ = (1 - fh g ∅) / 2 := by
      unfold fh u; simp only [chi, Finset.prod_empty, mul_one]
      have : (fun x => (1 - g x) / 2) = fun x => (1 / 2) * (1 - g x) := funext fun _ => by ring
      rw [this, avg_const_mul, avg_sub, avg_const]; ring
    have hsq : avg (fun x => u x ^ 2) = (1 - 2 * fh g ∅ + avg (fun x => g x ^ 2)) / 4 := by
      have : (fun x => u x ^ 2) = fun x => (1 / 4) * ((1 - 2 * g x) + g x ^ 2) := funext fun _ => by
        dsimp [u]; ring
      rw [this, avg_const_mul, avg_add, avg_sub, avg_const, avg_const_mul]
      have hμ : avg g = fh g ∅ := by simp [fh, chi]
      rw [hμ]; ring
    unfold varR; rw [hsq, hfh0]; ring
  have hVv : varR v = varR h / 4 := by
    have hfh0 : fh v ∅ = (1 - fh h ∅) / 2 := by
      unfold fh v; simp only [chi, Finset.prod_empty, mul_one]
      have : (fun x => (1 - h x) / 2) = fun x => (1 / 2) * (1 - h x) := funext fun _ => by ring
      rw [this, avg_const_mul, avg_sub, avg_const]; ring
    have hsq : avg (fun x => v x ^ 2) = (1 - 2 * fh h ∅ + avg (fun x => h x ^ 2)) / 4 := by
      have : (fun x => v x ^ 2) = fun x => (1 / 4) * ((1 - 2 * h x) + h x ^ 2) := funext fun _ => by
        dsimp [v]; ring
      rw [this, avg_const_mul, avg_add, avg_sub, avg_const, avg_const_mul]
      have hμ : avg h = fh h ∅ := by simp [fh, chi]
      rw [hμ]; ring
    unfold varR; rw [hsq, hfh0]; ring
  have hV : varR F = Mv * varR g + Mu * varR h - varR g * varR h / 4 := by
    have huv := (xor_identities hAB hu_supp hv_supp).1
    have hVF : varR F = 4 * varR (fun x => u x * v x) := by
      have hfh0 : fh F ∅ = 1 - 2 * fh (fun x => u x * v x) ∅ := by
        rw [hF_eq]; unfold fh; simp only [chi, Finset.prod_empty, mul_one]
        rw [avg_sub, avg_const, avg_const_mul]
      have hsq : avg (fun x => F x ^ 2) =
          1 - 4 * fh (fun x => u x * v x) ∅ + 4 * avg (fun x => (u x * v x) ^ 2) := by
        rw [hF_eq]
        have : (fun x => (1 - 2 * (u x * v x)) ^ 2) =
            fun x => (1 - 4 * (u x * v x)) + 4 * (u x * v x) ^ 2 := funext fun _ => by ring
        rw [this, avg_add, avg_sub, avg_const, avg_const_mul, avg_const_mul]
        have hμ : avg (fun x => u x * v x) = fh (fun x => u x * v x) ∅ := by simp [fh, chi]
        rw [hμ]
      unfold varR; rw [hsq, hfh0]; ring
    rw [hVF, huv, hVu, hVv]; dsimp [Mu, Mv]; ring
  have hdi_A : ∀ i ∈ A, ∀ x, di F i x = di g i x * v x := fun i hi x => by
    have hiB : i ∉ B := Finset.disjoint_left.mp hAB hi
    rw [hF_eq]; unfold di; dsimp [u, v]
    rw [hh i x false hiB, hh i x true hiB]; ring
  have hdi_B : ∀ i ∈ B, ∀ x, di F i x = u x * di h i x := fun i hi x => by
    have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
    rw [hF_eq]; unfold di; dsimp [u, v]
    rw [hg i x false hiA, hg i x true hiA]; ring
  have hdi_out : ∀ i, i ∉ A ∪ B → ∀ x, di F i x = 0 := fun i hi x =>
    di_eq_zero_of_not_mem hF_supp hi x
  have hdirE_g : dirE g = ∑ i ∈ A, avg (fun x => di g i x ^ 2) := by
    unfold dirE; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hg hi]
  have hdirE_h : dirE h = ∑ i ∈ B, avg (fun x => di h i x ^ 2) := by
    unfold dirE; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hh hi]
  have hentJ_g : entJ g = ∑ i ∈ A, avg (fun x => phi (di g i x)) := by
    unfold entJ; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hg hi, phi_zero]
  have hentJ_h : entJ h = ∑ i ∈ B, avg (fun x => phi (di h i x)) := by
    unfold entJ; symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [avg, di_eq_zero_of_not_mem hh hi, phi_zero]
  have hE : dirE F = Mv * dirE g + Mu * dirE h := by
    unfold dirE
    rw [sum_split_coord_disjoint hAB _ fun i hi => by simp [avg, hdi_out i hi]]
    have h1 : ∑ i ∈ A, avg (fun x => di F i x ^ 2) = Mv * dirE g := by
      rw [hdirE_g, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => di F i x ^ 2) = fun x => di g i x ^ 2 * v x ^ 2 := funext fun x => by
        rw [hdi_A i hi x]; ring
      rw [heq, avg_mul_of_disjoint hAB (suppOn_comp (suppOn_di hg i) (· ^ 2)) (suppOn_comp hv_supp (· ^ 2))]
      dsimp [Mv]; ring
    have h2 : ∑ i ∈ B, avg (fun x => di F i x ^ 2) = Mu * dirE h := by
      rw [hdirE_h, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => di F i x ^ 2) = fun x => u x ^ 2 * di h i x ^ 2 := funext fun x => by
        rw [hdi_B i hi x]; ring
      rw [heq, avg_mul_of_disjoint hAB (suppOn_comp hu_supp (· ^ 2)) (suppOn_comp (suppOn_di hh i) (· ^ 2))]
    rw [h1, h2]; rfl
  have hJ : entJ F = Mv * entJ g + dirE g * avg (fun x => phi (v x)) +
      Mu * entJ h + dirE h * avg (fun x => phi (u x)) := by
    unfold entJ
    rw [sum_split_coord_disjoint hAB _ fun i hi => by simp [avg, hdi_out i hi, phi_zero]]
    have h1 : ∑ i ∈ A, avg (fun x => phi (di F i x)) =
        Mv * entJ g + dirE g * avg (fun x => phi (v x)) := by
      rw [hentJ_g, hdirE_g, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => phi (di F i x)) =
          fun x => v x ^ 2 * phi (di g i x) + di g i x ^ 2 * phi (v x) := funext fun x => by
        rw [hdi_A i hi x, phi_mul]
      rw [heq, avg_add,
        show (fun x => v x ^ 2 * phi (di g i x)) = fun x => phi (di g i x) * v x ^ 2 from
          funext fun _ => mul_comm _ _,
        avg_mul_of_disjoint hAB (suppOn_comp (suppOn_di hg i) phi) (suppOn_comp hv_supp (· ^ 2)),
        avg_mul_of_disjoint hAB (suppOn_comp (suppOn_di hg i) (· ^ 2)) (suppOn_comp hv_supp phi)]
      dsimp [Mv]; ring
    have h2 : ∑ i ∈ B, avg (fun x => phi (di F i x)) =
        Mu * entJ h + dirE h * avg (fun x => phi (u x)) := by
      rw [hentJ_h, hdirE_h, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq : (fun x => phi (di F i x)) =
          fun x => u x ^ 2 * phi (di h i x) + di h i x ^ 2 * phi (u x) := funext fun x => by
        rw [hdi_B i hi x, phi_mul]; ring
      rw [heq, avg_add,
        avg_mul_of_disjoint hAB (suppOn_comp hu_supp (· ^ 2)) (suppOn_comp (suppOn_di hh i) phi),
        show (fun x => di h i x ^ 2 * phi (u x)) = fun x => phi (u x) * di h i x ^ 2 from
          funext fun _ => mul_comm _ _,
        avg_mul_of_disjoint hAB (suppOn_comp hu_supp phi) (suppOn_comp (suppOn_di hh i) (· ^ 2))]
      dsimp [Mu]; ring
    rw [h1, h2]; unfold entJ; ring
  have hfh_ne : ∀ S : Finset (Fin n), S ≠ ∅ →
      fh F S = -2 * fh (fun x => u x * v x) S := fun S hS => by
    rw [hF_eq]; unfold fh
    have heq : (fun x => (1 - 2 * (u x * v x)) * chi S x) =
        fun x => chi S x - 2 * ((u x * v x) * chi S x) := funext fun _ => by ring
    rw [heq, avg_sub, avg_const_mul, avg_chi, if_neg hS]; ring
  have hfh_u_ne : ∀ S₁ : Finset (Fin n), S₁ ≠ ∅ → fh u S₁ = -fh g S₁ / 2 := fun S₁ hS₁ => by
    unfold fh u
    have heq : (fun x => (1 - g x) / 2 * chi S₁ x) =
        fun x => (1 / 2) * chi S₁ x - (1 / 2) * (g x * chi S₁ x) := funext fun _ => by ring
    rw [heq, avg_sub, avg_const_mul, avg_const_mul, avg_chi, if_neg hS₁]; ring
  have hfh_v_ne : ∀ S₂ : Finset (Fin n), S₂ ≠ ∅ → fh v S₂ = -fh h S₂ / 2 := fun S₂ hS₂ => by
    unfold fh v
    have heq : (fun x => (1 - h x) / 2 * chi S₂ x) =
        fun x => (1 / 2) * chi S₂ x - (1 / 2) * (h x * chi S₂ x) := funext fun _ => by ring
    rw [heq, avg_sub, avg_const_mul, avg_const_mul, avg_chi, if_neg hS₂]; ring
  have hS : entS F = Mv * entS g + Mu * entS h +
      varR g * phi (fh v ∅) + varR h * phi (fh u ∅) + (Real.log 2 / 2) * varR g * varR h := by
    unfold entS
    rw [sum_fset_union_disjoint hAB _ fun S hS => by
      by_cases h0 : S = ∅
      · simp [h0]
      · rw [if_neg h0, fh_eq_zero_of_not_subset hF_supp hS, phi_zero]]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A)]
    have hpieceB : ∑ S₂ ∈ B.powerset, (if ∅ ∪ S₂ = ∅ then 0 else phi (fh F (∅ ∪ S₂))) =
        fh u ∅ ^ 2 * entS h + varR h * phi (fh u ∅) := by
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B)]
      simp only [Finset.empty_union, ite_true, zero_add]
      have hterm : ∀ S₂ ∈ B.powerset.erase ∅,
          (if S₂ = ∅ then 0 else phi (fh F S₂)) =
          fh u ∅ ^ 2 * phi (fh h S₂) + fh h S₂ ^ 2 * phi (fh u ∅) := by
        intro S₂ hS₂
        have hne : S₂ ≠ ∅ := (Finset.mem_erase.mp hS₂).1
        have hsub : S₂ ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₂).2
        rw [if_neg hne, hfh_ne S₂ hne, fh_mul_of_disjoint hAB hu_supp hv_supp,
          if_pos (hsub.trans Finset.subset_union_right),
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hsub),
          Finset.inter_eq_left.mpr hsub, hfh_v_ne S₂ hne,
          show -2 * (fh u ∅ * (-fh h S₂ / 2)) = fh u ∅ * fh h S₂ by ring, phi_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_powerset_supp hh phi phi_zero, sum_powerset_supp hh (· ^ 2) (by norm_num),
        ← varR_eq_sum_ne]; rfl
    have hpieceA : ∀ S₁ ∈ A.powerset.erase ∅,
        ∑ S₂ ∈ B.powerset, (if S₁ ∪ S₂ = ∅ then 0 else phi (fh F (S₁ ∪ S₂))) =
        (fh v ∅ ^ 2 + varR h / 4) * phi (fh g S₁) +
          fh g S₁ ^ 2 * (phi (fh v ∅) + entS h / 4 + (Real.log 2 / 2) * varR h) := by
      intro S₁ hS₁
      have hne1 : S₁ ≠ ∅ := (Finset.mem_erase.mp hS₁).1
      have hsub1 : S₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₁).2
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B)]
      have h0 : (if S₁ ∪ ∅ = ∅ then 0 else phi (fh F (S₁ ∪ ∅))) =
          fh v ∅ ^ 2 * phi (fh g S₁) + fh g S₁ ^ 2 * phi (fh v ∅) := by
        rw [Finset.union_empty, if_neg hne1, hfh_ne S₁ hne1,
          fh_mul_of_disjoint hAB hu_supp hv_supp, if_pos (hsub1.trans Finset.subset_union_left),
          Finset.inter_eq_left.mpr hsub1,
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hsub1), hfh_u_ne S₁ hne1,
          show -2 * (-fh g S₁ / 2 * fh v ∅) = fh g S₁ * fh v ∅ by ring, phi_mul]
      have hne2 : ∀ S₂ ∈ B.powerset.erase ∅,
          (if S₁ ∪ S₂ = ∅ then 0 else phi (fh F (S₁ ∪ S₂))) =
          (fh h S₂ ^ 2 / 4) * phi (fh g S₁) +
            fh g S₁ ^ 2 * (phi (fh h S₂) / 4 + (Real.log 2 / 2) * fh h S₂ ^ 2) := by
        intro S₂ hS₂
        have hne2 : S₂ ≠ ∅ := (Finset.mem_erase.mp hS₂).1
        have hsub2 : S₂ ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hS₂).2
        have hne12 : S₁ ∪ S₂ ≠ ∅ := fun h => hne1 (Finset.union_eq_empty.mp h).1
        rw [if_neg hne12, hfh_ne _ hne12, fh_mul_of_disjoint hAB hu_supp hv_supp,
          if_pos (Finset.union_subset_union hsub1 hsub2)]
        have hiA : (S₁ ∪ S₂) ∩ A = S₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hsub1,
            Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hsub2), Finset.union_empty]
        have hiB : (S₁ ∪ S₂) ∩ B = S₂ := by
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hsub1),
            Finset.empty_union, Finset.inter_eq_left.mpr hsub2]
        rw [hiA, hiB, hfh_u_ne S₁ hne1, hfh_v_ne S₂ hne2,
          show -2 * (-fh g S₁ / 2 * (-fh h S₂ / 2)) = -(fh g S₁ * fh h S₂ / 2) by ring,
          phi_neg, phi_div_two, phi_mul]; ring
      rw [h0, Finset.sum_congr rfl hne2, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        sum_powerset_supp hh (· ^ 2) (by norm_num), sum_powerset_supp hh phi phi_zero,
        ← varR_eq_sum_ne]; unfold entS; ring
    rw [hpieceB, Finset.sum_congr rfl hpieceA, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_powerset_supp hg phi phi_zero,
      sum_powerset_supp hg (· ^ 2) (by norm_num), ← varR_eq_sum_ne]
    have hMu : fh u ∅ ^ 2 + varR g / 4 = Mu := by
      have : varR u = Mu - fh u ∅ ^ 2 := rfl
      linarith
    have hMv : fh v ∅ ^ 2 + varR h / 4 = Mv := by
      have : varR v = Mv - fh v ∅ ^ 2 := rfl
      linarith
    rw [← hMu, ← hMv]; unfold entS; ring
  exact ⟨hV, hE, hJ, hS⟩

private theorem thm2_real_b2_rof (n : ℕ) (c : ℝ) (F : (Fin n → Bool) → ℝ)
    (hF : ∃ S, ∀ P : ((Fin n → Bool) → ℝ) → Finset (Fin n) → Prop,
      (∀ g A, (∀ x, |g x| ≤ 1) → (∀ i x b, i ∉ A → g (Function.update x i b) = g x) →
        entS g ≤ entJ g + c * dirE g → P g A) →
      (∀ g A, P g A → P (fun x => -g x) A) →
      (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => g x * h x) (A ∪ B)) →
      (∀ g h A B, Disjoint A B → P g A → P h B →
        P (fun x => (1 + g x + h x - g x * h x) / 2) (A ∪ B)) →
      (∀ g h A B, Disjoint A B → P g A → P h B →
        P (fun x => (-1 + g x + h x + g x * h x) / 2) (A ∪ B)) →
      P F S) :
    entS F + (6 + 2 * Real.log 2) * varR F ≤ entJ F + (c + 6 + 2 * Real.log 2) * dirE F := by
  obtain ⟨S, hS⟩ := hF
  let A₀ : ℝ := 6 + 2 * Real.log 2
  let P : ((Fin n → Bool) → ℝ) → Finset (Fin n) → Prop := fun f S =>
    (∀ x, |f x| ≤ 1) ∧ SuppOn f S ∧ entS f + A₀ * varR f ≤ entJ f + (c + A₀) * dirE f
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hP_neg : ∀ g A, P g A → P (fun x => -g x) A := by
    intro g A ⟨hg1, hgS, hgL⟩
    obtain ⟨h1, h2, h3, h4⟩ := neg_invariants g
    refine ⟨fun x => by simpa using hg1 x, suppOn_comp hgS (-·), ?_⟩
    rw [h1, h2, h3, h4]; exact hgL
  have hP_and : ∀ g h A B, Disjoint A B → P g A → P h B →
      P (fun x => (1 + g x + h x - g x * h x) / 2) (A ∪ B) := by
    intro g h A B hAB ⟨hg1, hgS, hgL⟩ ⟨hh1, hhS, hhL⟩
    let u := fun x => (1 - g x) / 2
    let v := fun x => (1 - h x) / 2
    have hu1 : ∀ x, |u x| ≤ 1 := fun x => by
      have := abs_le.mp (hg1 x); rw [abs_le]; dsimp [u]; constructor <;> linarith
    have hv1 : ∀ x, |v x| ≤ 1 := fun x => by
      have := abs_le.mp (hh1 x); rw [abs_le]; dsimp [v]; constructor <;> linarith
    have hF1 : ∀ x, |(1 + g x + h x - g x * h x) / 2| ≤ 1 := fun x => by
      have h1 := abs_le.mp (hg1 x); have h2 := abs_le.mp (hh1 x)
      have hprod : 0 ≤ (1 - g x) * (1 - h x) := mul_nonneg (by linarith) (by linarith)
      have hprod2 : (1 - g x) * (1 - h x) ≤ 4 := by nlinarith
      rw [abs_le]; constructor <;> linarith
    obtain ⟨hV, hE, hJ, hEn⟩ := and_identities hAB hgS hhS
    have hMu_nn : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
    have hMv_nn : 0 ≤ avg (fun x => v x ^ 2) := avg_nonneg fun _ => sq_nonneg _
    have hVg_nn : 0 ≤ varR g := varR_nonneg g
    have hVh_nn : 0 ≤ varR h := varR_nonneg h
    have hEphi_u : 0 ≤ avg (fun x => phi (u x)) := avg_nonneg fun x => phi_nonneg (hu1 x)
    have hEphi_v : 0 ≤ avg (fun x => phi (v x)) := avg_nonneg fun x => phi_nonneg (hv1 x)
    have hjen_u : phi (fh u ∅) - avg (fun x => phi (u x)) ≤ 3 * (varR g / 4) := by
      have hj := Phi3_jensen hu1
      have hVu : varR u = varR g / 4 := by
        have hfh0 : fh u ∅ = (1 - fh g ∅) / 2 := by
          unfold fh u; simp only [chi, Finset.prod_empty, mul_one]
          rw [show (fun x => (1 - g x) / 2) = fun x => (1 / 2) * (1 - g x) from funext fun _ => by ring,
            avg_const_mul, avg_sub, avg_const]; ring
        have hsq : avg (fun x => u x ^ 2) = (1 - 2 * fh g ∅ + avg (fun x => g x ^ 2)) / 4 := by
          rw [show (fun x => u x ^ 2) = fun x => (1 / 4) * ((1 - 2 * g x) + g x ^ 2) from
            funext fun _ => by dsimp [u]; ring, avg_const_mul, avg_add, avg_sub, avg_const,
            avg_const_mul, show avg g = fh g ∅ by simp [fh, chi]]; ring
        unfold varR; rw [hsq, hfh0]; ring
      linarith
    have hjen_v : phi (fh v ∅) - avg (fun x => phi (v x)) ≤ 3 * (varR h / 4) := by
      have hj := Phi3_jensen hv1
      have hVv : varR v = varR h / 4 := by
        have hfh0 : fh v ∅ = (1 - fh h ∅) / 2 := by
          unfold fh v; simp only [chi, Finset.prod_empty, mul_one]
          rw [show (fun x => (1 - h x) / 2) = fun x => (1 / 2) * (1 - h x) from funext fun _ => by ring,
            avg_const_mul, avg_sub, avg_const]; ring
        have hsq : avg (fun x => v x ^ 2) = (1 - 2 * fh h ∅ + avg (fun x => h x ^ 2)) / 4 := by
          rw [show (fun x => v x ^ 2) = fun x => (1 / 4) * ((1 - 2 * h x) + h x ^ 2) from
            funext fun _ => by dsimp [v]; ring, avg_const_mul, avg_add, avg_sub, avg_const,
            avg_const_mul, show avg h = fh h ∅ by simp [fh, chi]]; ring
        unfold varR; rw [hsq, hfh0]; ring
      linarith
    have hpoinc_g := poincare_real g
    have hpoinc_h := poincare_real h
    have hcomb1 : varR g * phi (fh v ∅) - dirE g * avg (fun x => phi (v x)) ≤
        3 / 4 * varR g * varR h := by
      have h1 := mul_le_mul_of_nonneg_left hjen_v hVg_nn
      have h2 := mul_le_mul_of_nonneg_right hpoinc_g hEphi_v
      linarith
    have hcomb2 : varR h * phi (fh u ∅) - dirE h * avg (fun x => phi (u x)) ≤
        3 / 4 * varR g * varR h := by
      have h1 := mul_le_mul_of_nonneg_left hjen_u hVh_nn
      have h2 := mul_le_mul_of_nonneg_right hpoinc_h hEphi_u
      linarith
    refine ⟨hF1, suppOn_bin hgS hhS (fun a b => (1 + a + b - a * b) / 2), ?_⟩
    rw [hV, hE, hJ, hEn]
    have hm1 := mul_le_mul_of_nonneg_left hgL hMv_nn
    have hm2 := mul_le_mul_of_nonneg_left hhL hMu_nn
    dsimp [A₀] at hm1 hm2 ⊢
    linarith
  have hres : P F S := hS P
    (fun g A hg1 hgS hgH => ⟨hg1, hgS, by
      have hpoinc := poincare_real g
      have hA0 : 0 ≤ A₀ := by dsimp [A₀]; linarith
      have hm := mul_le_mul_of_nonneg_left hpoinc hA0
      linarith⟩)
    hP_neg
    (fun g h A B hAB ⟨hg1, hgS, hgL⟩ ⟨hh1, hhS, hhL⟩ => by
      obtain ⟨hV, hE, hJ, hEn⟩ := xor_identities hAB hgS hhS
      have hMg_nn : 0 ≤ avg (fun x => g x ^ 2) := avg_nonneg fun _ => sq_nonneg _
      have hMh_nn : 0 ≤ avg (fun x => h x ^ 2) := avg_nonneg fun _ => sq_nonneg _
      have hVg_nn : 0 ≤ varR g := varR_nonneg g
      have hVh_nn : 0 ≤ varR h := varR_nonneg h
      have hEphi_g : 0 ≤ avg (fun x => phi (g x)) := avg_nonneg fun x => phi_nonneg (hg1 x)
      have hEphi_h : 0 ≤ avg (fun x => phi (h x)) := avg_nonneg fun x => phi_nonneg (hh1 x)
      have hjen_g := Phi3_jensen hg1
      have hjen_h := Phi3_jensen hh1
      have hpoinc_g := poincare_real g
      have hpoinc_h := poincare_real h
      have hm1 := mul_le_mul_of_nonneg_left hgL hMh_nn
      have hm2 := mul_le_mul_of_nonneg_left hhL hMg_nn
      refine ⟨fun x => by rw [abs_mul]; nlinarith [hg1 x, hh1 x, abs_nonneg (g x), abs_nonneg (h x)],
        suppOn_bin hgS hhS (· * ·), ?_⟩
      rw [hV, hE, hJ, hEn]
      dsimp [A₀] at hm1 hm2 ⊢
      have hcomb1 : varR h * phi (fh g ∅) - dirE h * avg (fun x => phi (g x)) ≤
          3 * varR g * varR h := by
        have h1 := mul_le_mul_of_nonneg_left hjen_g hVh_nn
        have h2 := mul_le_mul_of_nonneg_right hpoinc_h hEphi_g
        linarith
      have hcomb2 : varR g * phi (fh h ∅) - dirE g * avg (fun x => phi (h x)) ≤
          3 * varR g * varR h := by
        have h1 := mul_le_mul_of_nonneg_left hjen_h hVg_nn
        have h2 := mul_le_mul_of_nonneg_right hpoinc_g hEphi_h
        linarith
      have hVprod : 0 ≤ 2 * Real.log 2 * (varR g * varR h) :=
        mul_nonneg (by linarith) (mul_nonneg hVg_nn hVh_nn)
      linarith)
    hP_and
    (fun g h A B hAB hg hh => by
      have heq : (fun x => (-1 + g x + h x + g x * h x) / 2) =
          fun x => -((1 + (-g x) + (-h x) - (-g x) * (-h x)) / 2) := funext fun _ => by ring
      rw [heq]
      exact hP_neg _ _ (hP_and _ _ A B hAB (hP_neg g A hg) (hP_neg h B hh)))
  have hfinal := hres.2.2
  dsimp [A₀] at hfinal
  linarith

private theorem thm3_bool_b2_rof (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hf : ∃ S, ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ b, P (fun _ => b) ∅) → (∀ i, P (fun x => x i) {i}) →
      (∀ g A, P g A → P (fun x => !g x) A) →
      (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => g x && h x) (A ∪ B)) →
      (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => g x || h x) (A ∪ B)) →
      (∀ g h A B, Disjoint A B → P g A → P h B → P (fun x => xor (g x) (h x)) (A ∪ B)) →
      P f S) :
    spectralEntropy f ≤ (2 + 4 / Real.log 2) * totalInfluence f := by
  obtain ⟨S, hS⟩ := hf
  let A₀ : ℝ := 4 + 2 * Real.log 2
  let sb : ((Fin n → Bool) → Bool) → (Fin n → Bool) → ℝ := fun g x => sgn (g x)
  let P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop := fun g A =>
    SuppOn (sb g) A ∧ entS (sb g) + A₀ * varR (sb g) ≤ A₀ * dirE (sb g)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM1 : ∀ g : (Fin n → Bool) → Bool, avg (fun x => sb g x ^ 2) = 1 := fun g => by
    have : (fun x => sb g x ^ 2) = fun _ => (1 : ℝ) := funext fun x => sgn_sq (g x)
    rw [this, avg_const]
  have hP_not : ∀ g A, P g A → P (fun x => !g x) A := by
    intro g A ⟨hgS, hgL⟩
    have heq : sb (fun x => !g x) = fun x => -sb g x := funext fun x => by
      dsimp [sb]; cases g x <;> norm_num [sgn]
    dsimp only [P]; rw [heq]
    obtain ⟨h1, _, h3, h4⟩ := neg_invariants (sb g)
    refine ⟨suppOn_comp hgS (-·), ?_⟩
    rw [h1, h3, h4]; exact hgL
  have hP_and : ∀ g h A B, Disjoint A B → P g A → P h B →
      P (fun x => g x && h x) (A ∪ B) := by
    intro g h A B hAB ⟨hgS, hgL⟩ ⟨hhS, hhL⟩
    have heq : sb (fun x => g x && h x) =
        fun x => (1 + sb g x + sb h x - sb g x * sb h x) / 2 := funext fun x => by
      dsimp [sb]; cases g x <;> cases h x <;> norm_num [sgn]
    dsimp only [P]; rw [heq]
    let u := fun x => (1 - sb g x) / 2
    let v := fun x => (1 - sb h x) / 2
    have hu01 : ∀ x, u x = 0 ∨ u x = 1 := fun x => by
      dsimp [u, sb]; cases g x <;> norm_num [sgn]
    have hv01 : ∀ x, v x = 0 ∨ v x = 1 := fun x => by
      dsimp [v, sb]; cases h x <;> norm_num [sgn]
    have hμu0 : 0 ≤ fh u ∅ := by
      simp only [fh, chi, Finset.prod_empty, mul_one]
      exact avg_nonneg fun x => by rcases hu01 x with h0 | h1 <;> linarith
    have hμu1 : fh u ∅ ≤ 1 := by
      simp only [fh, chi, Finset.prod_empty, mul_one]
      rw [← avg_const (n := n) 1]
      exact avg_mono fun x => by rcases hu01 x with h0 | h1 <;> linarith
    have hμv0 : 0 ≤ fh v ∅ := by
      simp only [fh, chi, Finset.prod_empty, mul_one]
      exact avg_nonneg fun x => by rcases hv01 x with h0 | h1 <;> linarith
    have hμv1 : fh v ∅ ≤ 1 := by
      simp only [fh, chi, Finset.prod_empty, mul_one]
      rw [← avg_const (n := n) 1]
      exact avg_mono fun x => by rcases hv01 x with h0 | h1 <;> linarith
    have hVu' : fh u ∅ * (1 - fh u ∅) = varR (sb g) / 4 := by
      have h2 : fh u ∅ = (1 - fh (sb g) ∅) / 2 := by
        unfold fh u; simp only [chi, Finset.prod_empty, mul_one]
        rw [show (fun x => (1 - sb g x) / 2) = fun x => (1 / 2) * (1 - sb g x) from
          funext fun _ => by ring, avg_const_mul, avg_sub, avg_const]; ring
      have h3 : varR (sb g) = 1 - fh (sb g) ∅ ^ 2 := by unfold varR; rw [hM1]
      nlinarith
    have hVv' : fh v ∅ * (1 - fh v ∅) = varR (sb h) / 4 := by
      have h2 : fh v ∅ = (1 - fh (sb h) ∅) / 2 := by
        unfold fh v; simp only [chi, Finset.prod_empty, mul_one]
        rw [show (fun x => (1 - sb h x) / 2) = fun x => (1 / 2) * (1 - sb h x) from
          funext fun _ => by ring, avg_const_mul, avg_sub, avg_const]; ring
      have h3 : varR (sb h) = 1 - fh (sb h) ∅ ^ 2 := by unfold varR; rw [hM1]
      nlinarith
    have hphi_u : phi (fh u ∅) ≤ varR (sb g) / 2 := by
      linarith [phi_le_two_mul_one_sub hμu0 hμu1]
    have hphi_v : phi (fh v ∅) ≤ varR (sb h) / 2 := by
      linarith [phi_le_two_mul_one_sub hμv0 hμv1]
    obtain ⟨hV, hE, _, hEn⟩ := and_identities hAB hgS hhS
    have hMu_nn : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
    have hMv_nn : 0 ≤ avg (fun x => v x ^ 2) := avg_nonneg fun _ => sq_nonneg _
    have hVg_nn : 0 ≤ varR (sb g) := varR_nonneg _
    have hVh_nn : 0 ≤ varR (sb h) := varR_nonneg _
    have hm1 := mul_le_mul_of_nonneg_left hgL hMv_nn
    have hm2 := mul_le_mul_of_nonneg_left hhL hMu_nn
    refine ⟨suppOn_bin hgS hhS (fun a b => (1 + a + b - a * b) / 2), ?_⟩
    rw [hV, hE, hEn]
    dsimp [A₀] at hm1 hm2 ⊢
    nlinarith
  have hres : P f S := hS P
    (fun b => by
      refine ⟨fun i x c _ => rfl, ?_⟩
      have hdi0 : ∀ i x, di (sb (fun _ => b)) i x = 0 := fun i x => by unfold di sb; ring
      have hfh0 : ∀ T : Finset (Fin n), T ≠ ∅ → fh (sb (fun _ => b)) T = 0 := fun T hT => by
        unfold fh sb; rw [avg_const_mul, avg_chi, if_neg hT, mul_zero]
      have hH0 : entS (sb (fun _ => b)) = 0 := Finset.sum_eq_zero fun T _ => by
        by_cases hT : T = ∅
        · simp [hT]
        · rw [if_neg hT, hfh0 T hT, phi_zero]
      have hV0 : varR (sb (fun _ => b)) = 0 := by
        rw [varR_eq_sum_ne]; exact Finset.sum_eq_zero fun T _ => by
          by_cases hT : T = ∅
          · simp [hT]
          · rw [if_neg hT, hfh0 T hT]; norm_num
      have hE0 : dirE (sb (fun _ => b)) = 0 := by
        unfold dirE; simp [avg, hdi0]
      rw [hH0, hV0, hE0]; norm_num)
    (fun i => by
      refine ⟨fun j x b hj => by
        have hij : i ≠ j := fun h => hj (by simp [h])
        dsimp [sb]; rw [Function.update_of_ne hij], ?_⟩
      have hfh : ∀ T : Finset (Fin n), fh (sb (fun x => x i)) T = if T = {i} then 1 else 0 := by
        intro T; unfold fh sb
        by_cases hi : i ∈ T
        · have hch : ∀ x : Fin n → Bool, sgn (x i) * chi T x = chi (T.erase i) x := fun x => by
            unfold chi; rw [← Finset.mul_prod_erase T _ hi, ← mul_assoc, sgn_mul_self, one_mul]
          rw [congrArg avg (funext hch), avg_chi]
          by_cases hTi : T = {i}
          · subst hTi; simp
          · have hne : T.erase i ≠ ∅ := fun h => hTi (by rw [← Finset.insert_erase hi, h]; simp)
            simp [hTi, hne]
        · have hch : ∀ x : Fin n → Bool, sgn (x i) * chi T x = chi (insert i T) x := fun x => by
            unfold chi; rw [Finset.prod_insert hi]
          have hne : insert i T ≠ ∅ := Finset.insert_ne_empty i T
          have hne2 : T ≠ {i} := fun h => hi (by simp [h])
          rw [congrArg avg (funext hch), avg_chi, if_neg hne, if_neg hne2]
      have hH0 : entS (sb (fun x => x i)) = 0 := Finset.sum_eq_zero fun T _ => by
        by_cases hT : T = ∅
        · simp [hT]
        · rw [if_neg hT, hfh T]; split_ifs <;> [exact phi_one; exact phi_zero]
      have hV1 : varR (sb (fun x => x i)) = 1 := by
        rw [varR_eq_sum_ne, Finset.sum_eq_single {i}]
        · simp [hfh]
        · intro T _ hT; split_ifs <;> [rfl; simp [hfh, hT]]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hE1 : dirE (sb (fun x => x i)) = 1 := by
        rw [dirE_eq_sum_card, Finset.sum_eq_single {i}]
        · simp [hfh]
        · intro T _ hT; simp [hfh, hT]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hH0, hV1, hE1]; linarith)
    hP_not
    hP_and
    (fun g h A B hAB hg hh => by
      have heq : (fun x => g x || h x) = fun x => !(!g x && !h x) := funext fun x => by
        cases g x <;> cases h x <;> rfl
      rw [heq]
      exact hP_not _ _ (hP_and _ _ A B hAB (hP_not g A hg) (hP_not h B hh)))
    (fun g h A B hAB ⟨hgS, hgL⟩ ⟨hhS, hhL⟩ => by
      have heq : sb (fun x => xor (g x) (h x)) = fun x => sb g x * sb h x := funext fun x => by
        dsimp [sb]; cases g x <;> cases h x <;> norm_num [sgn]
      dsimp only [P]; rw [heq]
      obtain ⟨hV, hE, _, hEn⟩ := xor_identities hAB hgS hhS
      rw [hM1 g, hM1 h, one_mul, one_mul] at hV hE hEn
      have hVg_nn : 0 ≤ varR (sb g) := varR_nonneg _
      have hVh_nn : 0 ≤ varR (sb h) := varR_nonneg _
      have hphi_g : phi (fh (sb g) ∅) ≤ varR (sb g) := by
        have h' := negMulLog_le_one_sub (sq_nonneg (fh (sb g) ∅))
        have hv : varR (sb g) = 1 - fh (sb g) ∅ ^ 2 := by unfold varR; rw [hM1]
        unfold phi; linarith
      have hphi_h : phi (fh (sb h) ∅) ≤ varR (sb h) := by
        have h' := negMulLog_le_one_sub (sq_nonneg (fh (sb h) ∅))
        have hv : varR (sb h) = 1 - fh (sb h) ∅ ^ 2 := by unfold varR; rw [hM1]
        unfold phi; linarith
      refine ⟨suppOn_bin hgS hhS (· * ·), ?_⟩
      rw [hV, hE, hEn]
      dsimp [A₀] at hgL hhL ⊢
      have h1 : varR (sb h) * phi (fh (sb g) ∅) ≤ varR (sb h) * varR (sb g) :=
        mul_le_mul_of_nonneg_left hphi_g hVh_nn
      have h2 : varR (sb g) * phi (fh (sb h) ∅) ≤ varR (sb g) * varR (sb h) :=
        mul_le_mul_of_nonneg_left hphi_h hVg_nn
      have h3 : 0 ≤ varR (sb g) * varR (sb h) := mul_nonneg hVg_nn hVh_nn
      nlinarith)
  have hbound := hres.2
  have hfh_eq : ∀ T, fh (sb f) T = fourier f T := fun _ => rfl
  have hE_eq : dirE (sb f) = totalInfluence f := by
    rw [dirE_eq_sum_card]; rfl
  have hV_eq : varR (sb f) = 1 - fourier f ∅ ^ 2 := by
    unfold varR; rw [hM1, hfh_eq]
  have hV_nn : 0 ≤ varR (sb f) := varR_nonneg _
  have hempty : phi (fourier f ∅) ≤ A₀ * varR (sb f) := by
    have h1 := negMulLog_le_one_sub (sq_nonneg (fourier f ∅))
    have hA1 : 1 ≤ A₀ := by dsimp [A₀]; linarith
    unfold phi; nlinarith
  have htot_nat : phi (fourier f ∅) + entS (sb f) ≤ A₀ * totalInfluence f := by
    rw [hE_eq] at hbound; linarith
  have hconv : spectralEntropy f = (phi (fourier f ∅) + entS (sb f)) / Real.log 2 := by
    unfold spectralEntropy entS phi
    have hsplit : ∑ T : Finset (Fin n), Real.negMulLog (fourier f T ^ 2) =
        Real.negMulLog (fourier f ∅ ^ 2) +
          ∑ T : Finset (Fin n), if T = ∅ then 0 else Real.negMulLog (fh (sb f) T ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr (by ext T; simp) fun _ _ => rfl
    rw [← hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold Real.logb Real.negMulLog; rw [one_div, Real.log_inv]; ring
  have hconst : A₀ / Real.log 2 = 2 + 4 / Real.log 2 := by
    dsimp [A₀]; field_simp; ring
  rw [hconv, ← hconst, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right htot_nat hlog2.le

/-! ### Part 4: Theorem 4 — Real `1-Decision Lists` (`#170` Thm M3-3) -/

private theorem thm4_real_1DL (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (hf : ∃ S, ∀ P : ((Fin n → Bool) → ℝ) → Finset (Fin n) → Prop,
      (∀ α, |α| ≤ 1 → P (fun _ => α) ∅) →
      (∀ g A i b α, i ∉ A → |α| ≤ 1 → P g A →
        P (fun x => if x i = b then α else g x) (insert i A)) →
      P f S) :
    entS f ≤ entJ f + (3 + 4 * Real.log 2) * dirE f := by
  obtain ⟨S, hS⟩ := hf
  let P : ((Fin n → Bool) → ℝ) → Finset (Fin n) → Prop := fun f A =>
    (∀ x, |f x| ≤ 1) ∧ SuppOn f A ∧ entS f ≤ entJ f + (3 + 4 * Real.log 2) * dirE f
  have hres : P f S := hS P
    (fun α hα => by
      refine ⟨fun _ => hα, fun _ _ _ _ => rfl, ?_⟩
      have hfh0 : ∀ T : Finset (Fin n), T ≠ ∅ → fh (fun _ => α) T = 0 := fun T hT => by
        unfold fh; rw [avg_const_mul, avg_chi, if_neg hT, mul_zero]
      have hH0 : entS (fun _ => α) = 0 := Finset.sum_eq_zero fun T _ => by
        by_cases hT : T = ∅
        · simp [hT]
        · rw [if_neg hT, hfh0 T hT, phi_zero]
      have hdi0 : ∀ (i : Fin n) (x : Fin n → Bool), di (fun _ => α) i x = 0 :=
        fun _ _ => by unfold di; ring
      have hJ0 : entJ (fun _ : Fin n → Bool => α) = 0 := by unfold entJ; simp [avg, hdi0, phi_zero]
      have hE0 : dirE (fun _ : Fin n → Bool => α) = 0 := by unfold dirE; simp [avg, hdi0]
      rw [hH0, hJ0, hE0]; norm_num)
    (fun g A i b α hiA hα ⟨hg1, hgS, hgH⟩ => by
      let h : (Fin n → Bool) → ℝ := fun x => if x i = b then α else g x
      have hh1 : ∀ x, |h x| ≤ 1 := fun x => by dsimp [h]; split_ifs <;> [exact hα; exact hg1 x]
      have hhS : SuppOn h (insert i A) := fun j x c hj => by
        rw [Finset.mem_insert] at hj; push Not at hj
        dsimp [h]; rw [Function.update_of_ne hj.1.symm, hgS j x c hj.2]
      have hdi_i : ∀ x, di h i x = sgn b * ((α - g x) / 2) := fun x => by
        unfold di; dsimp [h]
        rw [Function.update_self, Function.update_self, hgS i x false hiA, hgS i x true hiA]
        cases b
        · norm_num [sgn]
        · norm_num [sgn]; ring
      have hdi_ne : ∀ j, j ≠ i → ∀ x, di h j x = if x i = b then 0 else di g j x := fun j hji x => by
        unfold di; dsimp [h]
        rw [Function.update_of_ne hji.symm, Function.update_of_ne hji.symm]
        split_ifs <;> ring
      have hfh_not : ∀ T : Finset (Fin n), i ∉ T → T ≠ ∅ → fh h T = fh g T / 2 := by
        intro T hiT hT
        have hchi_ind : ∀ x c, chi T (Function.update x i c) = chi T x := fun x c =>
          Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hiT]
        unfold fh; rw [avg_split_coord i]
        have hfalse : ∀ x, h (Function.update x i false) * chi T (Function.update x i false) =
            (if b = false then α else g x) * chi T x := fun x => by
          rw [hchi_ind]; dsimp [h]; rw [Function.update_self, hgS i x false hiA]
          cases b <;> simp
        have htrue : ∀ x, h (Function.update x i true) * chi T (Function.update x i true) =
            (if b = true then α else g x) * chi T x := fun x => by
          rw [hchi_ind]; dsimp [h]; rw [Function.update_self, hgS i x true hiA]
          cases b <;> simp
        simp_rw [hfalse, htrue]
        cases b
        · simp only [ite_true, Bool.false_eq_true, ite_false]
          rw [avg_const_mul, avg_chi, if_neg hT, mul_zero, zero_add]
        · simp only [Bool.true_eq_false, ite_false, ite_true]
          rw [avg_const_mul, avg_chi, if_neg hT, mul_zero, add_zero]
      have hfh_ins : ∀ T : Finset (Fin n), i ∉ T →
          fh h (insert i T) = sgn b * (if T = ∅ then (α - fh g ∅) / 2 else -fh g T / 2) := by
        intro T hiT
        have hdi_eq := fh_di h i T
        rw [if_neg hiT] at hdi_eq
        rw [← hdi_eq]
        unfold fh
        have heq : (fun x => di h i x * chi T x) =
            fun x => sgn b * ((α / 2) * chi T x - (1 / 2) * (g x * chi T x)) := funext fun x => by
          rw [hdi_i x]; ring
        rw [heq, avg_const_mul, avg_sub, avg_const_mul, avg_const_mul, avg_chi]
        by_cases hT : T = ∅
        · subst hT; simp only [ite_true, mul_one]; ring
        · rw [if_neg hT, if_neg hT]; ring
      have hEnt : entS h = phi ((α - fh g ∅) / 2) + entS g / 2 + Real.log 2 * varR g := by
        unfold entS
        have hsplit : ∑ T : Finset (Fin n), (if T = ∅ then 0 else phi (fh h T)) =
            (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
              if T = ∅ then 0 else phi (fh h T)) +
            (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
              if T = ∅ then 0 else phi (fh h T)) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
          congr 1; ext T
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact (em (i ∈ T)).symm
        rw [hsplit]
        have hpart2 : ∑ S' ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
            (if S' = ∅ then 0 else phi (fh h S')) =
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
              phi (fh h (insert i T)) := by
          symm
          refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
          · intro _ _; simp
          · intro T₁ hT₁ T₂ hT₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
            have := congrArg (fun S' => S'.erase i) heq
            simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
          · intro S' hS'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
            exact ⟨S'.erase i, by simp, Finset.insert_erase hS'⟩
          · intro T _; simp [Finset.insert_ne_empty]
        rw [hpart2, ← Finset.sum_add_distrib]
        have h0mem : (∅ : Finset (Fin n)) ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T) := by simp
        rw [← Finset.add_sum_erase _ _ h0mem]
        have hterm0 : (if (∅ : Finset (Fin n)) = ∅ then 0 else phi (fh h ∅)) +
            phi (fh h (insert i ∅)) = phi ((α - fh g ∅) / 2) := by
          simp only [ite_true, zero_add]
          rw [hfh_ins ∅ (by simp), if_pos rfl, phi_mul, sgn_sq, one_mul]
          have hps : phi (sgn b) = 0 := by cases b <;> simp [sgn, phi_one, phi_neg]
          rw [hps, mul_zero, zero_add]
        have hterm_ne : ∀ T ∈ (Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T)).erase ∅,
            (if T = ∅ then 0 else phi (fh h T)) + phi (fh h (insert i T)) =
            phi (fh g T) / 2 + Real.log 2 * fh g T ^ 2 := by
          intro T hT
          have hne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
          have hiT : i ∉ T := (Finset.mem_filter.mp (Finset.mem_erase.mp hT).2).2
          rw [if_neg hne, hfh_not T hiT hne, hfh_ins T hiT, if_neg hne, phi_mul, sgn_sq, one_mul]
          have hps : phi (sgn b) = 0 := by cases b <;> simp [sgn, phi_one, phi_neg]
          rw [hps, mul_zero, zero_add, show -fh g T / 2 = -(fh g T / 2) by ring, phi_neg,
            phi_div_two]; ring
        rw [hterm0, Finset.sum_congr rfl hterm_ne, Finset.sum_add_distrib, ← Finset.sum_div,
          ← Finset.mul_sum]
        have hfilt_eq : ∀ F : ℝ → ℝ, F 0 = 0 →
            ∑ T ∈ (Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T)).erase ∅, F (fh g T) =
            ∑ T : Finset (Fin n), if T = ∅ then 0 else F (fh g T) := by
          intro F hF0
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
          refine Finset.sum_subset (fun T hT => by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
            exact hT.1) fun T hT hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          have hiT : i ∈ T := by
            by_contra hni; exact hnot (Finset.mem_erase.mpr ⟨hT, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hni⟩⟩)
          have hnsub : ¬ T ⊆ A := fun hsub => hiA (hsub hiT)
          rw [fh_eq_zero_of_not_subset hgS hnsub, hF0]
        rw [hfilt_eq phi phi_zero, hfilt_eq (· ^ 2) (by norm_num), ← varR_eq_sum_ne]; ring
      have hJ : entJ h = avg (fun x => phi ((α - g x) / 2)) + entJ g / 2 := by
        unfold entJ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi_g : avg (fun x => phi (di g i x)) = 0 := by
          simp [avg, di_eq_zero_of_not_mem hgS hiA, phi_zero]
        have hi_h : avg (fun x => phi (di h i x)) = avg (fun x => phi ((α - g x) / 2)) := by
          refine congrArg avg (funext fun x => ?_)
          rw [hdi_i x, phi_mul, sgn_sq, one_mul]
          have hps : phi (sgn b) = 0 := by cases b <;> simp [sgn, phi_one, phi_neg]
          rw [hps, mul_zero, zero_add]
        have hne : ∀ j ∈ Finset.univ.erase i,
            avg (fun x => phi (di h j x)) = avg (fun x => phi (di g j x)) / 2 := by
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          rw [avg_split_coord i]
          have hf : ∀ x, phi (di h j (Function.update x i false)) =
              if b = false then 0 else phi (di g j x) := fun x => by
            rw [hdi_ne j hji, Function.update_self, suppOn_di hgS j i x false hiA]
            cases b <;> simp [phi_zero]
          have ht : ∀ x, phi (di h j (Function.update x i true)) =
              if b = true then 0 else phi (di g j x) := fun x => by
            rw [hdi_ne j hji, Function.update_self, suppOn_di hgS j i x true hiA]
            cases b <;> simp [phi_zero]
          simp_rw [hf, ht]
          cases b <;> simp [avg_const]
        rw [hi_g, zero_add, hi_h, Finset.sum_congr rfl hne, ← Finset.sum_div]
      have hE : dirE h = ((α - fh g ∅) / 2) ^ 2 + varR g / 4 + dirE g / 2 := by
        unfold dirE
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi_g : avg (fun x => di g i x ^ 2) = 0 := by
          simp [avg, di_eq_zero_of_not_mem hgS hiA]
        have hi_h : avg (fun x => di h i x ^ 2) = ((α - fh g ∅) / 2) ^ 2 + varR g / 4 := by
          have heq : (fun x => di h i x ^ 2) =
              fun x => (α ^ 2 / 4 - (α / 2) * g x) + (1 / 4) * g x ^ 2 := funext fun x => by
            rw [hdi_i x, mul_pow, sgn_sq, one_mul]; ring
          rw [heq, avg_add, avg_sub, avg_const, avg_const_mul, avg_const_mul,
            show avg g = fh g ∅ by simp [fh, chi]]
          unfold varR; ring
        have hne : ∀ j ∈ Finset.univ.erase i,
            avg (fun x => di h j x ^ 2) = avg (fun x => di g j x ^ 2) / 2 := by
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          rw [avg_split_coord i]
          have hf : ∀ x, di h j (Function.update x i false) ^ 2 =
              if b = false then 0 else di g j x ^ 2 := fun x => by
            rw [hdi_ne j hji, Function.update_self, suppOn_di hgS j i x false hiA]
            cases b <;> simp
          have ht : ∀ x, di h j (Function.update x i true) ^ 2 =
              if b = true then 0 else di g j x ^ 2 := fun x => by
            rw [hdi_ne j hji, Function.update_self, suppOn_di hgS j i x true hiA]
            cases b <;> simp
          simp_rw [hf, ht]
          cases b <;> simp [avg_const]
        rw [hi_g, zero_add, hi_h, Finset.sum_congr rfl hne, ← Finset.sum_div]
      let u : (Fin n → Bool) → ℝ := fun x => (α - g x) / 2
      have hu1 : ∀ x, |u x| ≤ 1 := fun x => by
        have h1 := abs_le.mp hα; have h2 := abs_le.mp (hg1 x)
        rw [abs_le]; dsimp [u]; constructor <;> linarith
      have hjen := Phi3_jensen hu1
      have hfh_u : fh u ∅ = (α - fh g ∅) / 2 := by
        unfold fh u; simp only [chi, Finset.prod_empty, mul_one]
        rw [show (fun x => (α - g x) / 2) = fun x => (1 / 2) * (α - g x) from funext fun _ => by ring,
          avg_const_mul, avg_sub, avg_const]; ring
      have hVu : varR u = varR g / 4 := by
        have hsq : avg (fun x => u x ^ 2) = (α ^ 2 - 2 * α * fh g ∅ + avg (fun x => g x ^ 2)) / 4 := by
          rw [show (fun x => u x ^ 2) = fun x => (1 / 4) * ((α ^ 2 - 2 * α * g x) + g x ^ 2) from
            funext fun _ => by dsimp [u]; ring, avg_const_mul, avg_add, avg_sub, avg_const,
            avg_const_mul, show avg g = fh g ∅ by simp [fh, chi]]; ring
        unfold varR; rw [hsq, hfh_u]; ring
      rw [hfh_u, hVu] at hjen
      refine ⟨hh1, hhS, ?_⟩
      rw [hEnt, hJ, hE]
      have hsq_nn : 0 ≤ ((α - fh g ∅) / 2) ^ 2 := sq_nonneg _
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      nlinarith)
  exact hres.2.2

/-! ### Part 5: Theorem 5 — Universal Hypercube Entropic Poincaré (`#175` Thm 2A) -/

private def mix {n : ℕ} (i : Fin n) (x y : Fin n → Bool) : Fin n → Bool :=
  fun j => if j < i then x j else y j

private lemma mix_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      (mix i p.1 p.2, mix i p.2 p.1)) := by
  rintro ⟨x, y⟩; ext j <;> dsimp [mix] <;> split_ifs <;> rfl

private lemma avg_avg_mix {n : ℕ} (i : Fin n) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    avg (fun x => avg (fun y => F (mix i x y) (mix i y x))) =
      avg (fun x => avg (fun y => F x y)) := by
  unfold avg
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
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
      rw [Finset.max'_le_iff]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact le_rfl
      · exact (Finset.mem_Iio.mp (hT hjT)).le
    have hi_eq : p₁.1 = p₂.1 := by
      have h1 := hmax p₁.1 p₁.2 hp₁
      have h2 := hmax p₂.1 p₂.2 hp₂
      rw [← h1, ← h2]; congr 1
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
    have hiS : i ∈ S := Finset.max'_mem S hne
    have hsub : S.erase i ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_erase] at hj
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.le_max' S j hj.2) hj.1)
    exact ⟨⟨i, S.erase i⟩, by simp [hsub], Finset.insert_erase hiS⟩
  · intro _ _; rfl

private theorem thm5_entropic_poincare (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    Real.negMulLog (varR f) + 3 * varR f ≤ entJ f + 5 * dirE f := by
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
      unfold fh; dsimp [g]
      refine congrArg avg (funext fun x => ?_)
      rw [mul_comm, ← avg_const_mul]
      exact congrArg avg (funext fun y => by rw [hchi x y]; ring)
    rw [hstep, avg_avg_mix i (fun a b =>
      (di f i a * chi (T ∩ Finset.Iio i) a) * chi (T \ Finset.Iio i) b)]
    have hfac : avg (fun x => avg (fun y => (di f i x * chi (T ∩ Finset.Iio i) x) *
        chi (T \ Finset.Iio i) y)) =
        fh (di f i) (T ∩ Finset.Iio i) * avg (fun y => chi (T \ Finset.Iio i) y) := by
      have h1 : ∀ x, avg (fun y => (di f i x * chi (T ∩ Finset.Iio i) x) *
          chi (T \ Finset.Iio i) y) =
          (di f i x * chi (T ∩ Finset.Iio i) x) * avg (fun y => chi (T \ Finset.Iio i) y) := fun x =>
        avg_const_mul _ _
      simp_rw [h1]
      rw [show (fun x => (di f i x * chi (T ∩ Finset.Iio i) x) *
          avg (fun y => chi (T \ Finset.Iio i) y)) =
          fun x => avg (fun y => chi (T \ Finset.Iio i) y) *
            (di f i x * chi (T ∩ Finset.Iio i) x) from funext fun _ => mul_comm _ _,
        avg_const_mul]; unfold fh; ring
    rw [hfac, avg_chi]
    by_cases hsub : T ⊆ Finset.Iio i
    · rw [if_pos hsub, Finset.sdiff_eq_empty_iff_subset.mpr hsub, if_pos rfl, mul_one,
        Finset.inter_eq_left.mpr hsub]
    · rw [if_neg hsub, if_neg (fun h => hsub (Finset.sdiff_eq_empty_iff_subset.mp h)), mul_zero]
  let u : Fin n → ℝ := fun i => avg (fun x => g i x ^ 2)
  have hu_eq : ∀ i : Fin n, u i = ∑ T ∈ (Finset.Iio i).powerset, fh f (insert i T) ^ 2 := by
    intro i; dsimp [u]; rw [← parseval]; simp_rw [hfh_g]
    have h1 : ∑ T : Finset (Fin n), (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2 =
        ∑ T ∈ (Finset.Iio i).powerset, fh (di f i) T ^ 2 := by
      calc ∑ T : Finset (Fin n), (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2
          = ∑ T ∈ (Finset.Iio i).powerset, (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2 := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun T _ hT => by
              rw [if_neg (fun h => hT (Finset.mem_powerset.mpr h))]; norm_num
        _ = ∑ T ∈ (Finset.Iio i).powerset, fh (di f i) T ^ 2 :=
            Finset.sum_congr rfl fun T hT => by rw [if_pos (Finset.mem_powerset.mp hT)]
    rw [h1]; refine Finset.sum_congr rfl fun T hT => ?_
    have hni : i ∉ T := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT h))
    rw [fh_di, if_neg hni]
  have hsum_u : ∑ i : Fin n, u i = varR f := by
    simp_rw [hu_eq, sum_fset_by_max (fun S => fh f S ^ 2), ← varR_eq_sum_ne]
  have hdirE_g : ∀ i : Fin n,
      dirE (g i) = ∑ T ∈ (Finset.Iio i).powerset, (T.card : ℝ) * fh f (insert i T) ^ 2 := by
    intro i; rw [dirE_eq_sum_card]; simp_rw [hfh_g]
    have h1 : ∑ T : Finset (Fin n),
        (T.card : ℝ) * (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2 =
        ∑ T ∈ (Finset.Iio i).powerset, (T.card : ℝ) * fh (di f i) T ^ 2 := by
      calc ∑ T : Finset (Fin n), (T.card : ℝ) * (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2
          = ∑ T ∈ (Finset.Iio i).powerset,
              (T.card : ℝ) * (if T ⊆ Finset.Iio i then fh (di f i) T else 0) ^ 2 := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun T _ hT => by
              rw [if_neg (fun h => hT (Finset.mem_powerset.mpr h))]; norm_num
        _ = ∑ T ∈ (Finset.Iio i).powerset, (T.card : ℝ) * fh (di f i) T ^ 2 :=
            Finset.sum_congr rfl fun T hT => by rw [if_pos (Finset.mem_powerset.mp hT)]
    rw [h1]; refine Finset.sum_congr rfl fun T hT => ?_
    have hni : i ∉ T := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT h))
    rw [fh_di, if_neg hni]
  have hsum_dirE : ∑ i : Fin n, dirE (g i) = dirE f - varR f := by
    have hrew : ∀ i : Fin n,
        dirE (g i) = ∑ T ∈ (Finset.Iio i).powerset,
          (((insert i T).card : ℝ) - 1) * fh f (insert i T) ^ 2 := fun i => by
      rw [hdirE_g i]; refine Finset.sum_congr rfl fun T hT => ?_
      have hni : i ∉ T := fun h => lt_irrefl i (Finset.mem_Iio.mp (Finset.mem_powerset.mp hT h))
      rw [Finset.card_insert_of_notMem hni]; push_cast; ring
    simp_rw [hrew, sum_fset_by_max (fun S => ((S.card : ℝ) - 1) * fh f S ^ 2)]
    rw [dirE_eq_sum_card, varR_eq_sum_ne, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by
      by_cases hS : S = ∅ <;> simp [hS]; ring
  have hPhi3_le : ∀ i : Fin n,
      avg (fun x => phi (g i x)) + 3 * u i ≤
        avg (fun x => phi (di f i x)) + 3 * avg (fun x => di f i x ^ 2) := by
    intro i
    have hpt : ∀ x : Fin n → Bool,
        Phi3 (g i x) ≤ avg (fun y => Phi3 (di f i (mix i x y))) := fun x =>
      Phi3_jensen_avg (fun y => di_bound hf i (mix i x y))
    have havg : avg (fun x => Phi3 (g i x)) ≤
        avg (fun x => avg (fun y => Phi3 (di f i (mix i x y)))) := avg_mono hpt
    have hinv : avg (fun x => avg (fun y => Phi3 (di f i (mix i x y)))) =
        avg (fun x => Phi3 (di f i x)) := by
      have h1 := avg_avg_mix i (fun a _ => Phi3 (di f i a))
      rw [h1]; exact congrArg avg (funext fun x => avg_const _)
    rw [hinv] at havg
    unfold Phi3 at havg
    rw [avg_add, avg_const_mul, avg_add, avg_const_mul] at havg
    exact havg
  have hsubadd : Real.negMulLog (varR f) ≤ ∑ i : Fin n, Real.negMulLog (u i) := by
    set V := varR f
    have hV_nn : 0 ≤ V := varR_nonneg f
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · rw [← hV0, Real.negMulLog_zero]
      have hu0 : ∀ i, u i = 0 := fun i => by
        have hle := Finset.single_le_sum (f := u) (fun j _ => avg_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn : 0 ≤ u i := avg_nonneg fun _ => sq_nonneg _
        linarith
      simp [hu0]
    · have hpt : ∀ i : Fin n, -(u i * Real.log V) ≤ Real.negMulLog (u i) := fun i => by
        have hui_nn : 0 ≤ u i := avg_nonneg fun _ => sq_nonneg _
        rcases hui_nn.eq_or_lt with hui0 | hui_pos
        · rw [← hui0]; simp
        · have hui_le : u i ≤ V := by
            rw [← hsum_u]
            exact Finset.single_le_sum (fun j _ => avg_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
          have hlog := Real.log_le_log hui_pos hui_le
          unfold Real.negMulLog; nlinarith
      calc Real.negMulLog V = -(∑ i : Fin n, u i) * Real.log V := by
              rw [hsum_u]; unfold Real.negMulLog; ring
        _ = ∑ i : Fin n, -(u i * Real.log V) := by
              rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ ≤ ∑ i : Fin n, Real.negMulLog (u i) := Finset.sum_le_sum fun i _ => hpt i
  have hsum_step : ∑ i : Fin n, (Real.negMulLog (u i) + 3 * u i) ≤
      entJ f + 3 * dirE f + 2 * (dirE f - varR f) := by
    calc ∑ i : Fin n, (Real.negMulLog (u i) + 3 * u i)
        ≤ ∑ i : Fin n, ((avg (fun x => phi (g i x)) + 2 * dirE (g i)) + 3 * u i) :=
          Finset.sum_le_sum fun i _ => by linarith [gross_lsi_negMulLog n (g i)]
      _ ≤ ∑ i : Fin n, (avg (fun x => phi (di f i x)) +
            3 * avg (fun x => di f i x ^ 2) + 2 * dirE (g i)) :=
          Finset.sum_le_sum fun i _ => by linarith [hPhi3_le i]
      _ = entJ f + 3 * dirE f + 2 * ∑ i : Fin n, dirE (g i) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ = entJ f + 3 * dirE f + 2 * (dirE f - varR f) := by rw [hsum_dirE]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u] at hsum_step
  have hV_nn : 0 ≤ varR f := varR_nonneg f
  linarith

/-! ### Part 6: Assembly of `OMA.solution` -/

theorem r23_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R23.H1 := by
  intro n
  exact ⟨thm1_univ_2D_sub_1 n, thm2_real_b2_rof n, thm3_bool_b2_rof n,
    thm4_real_1DL n, thm5_entropic_poincare n⟩

end OMA.FEIR23H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R23.H1 :=
  OMA.FEIR23H1.r23_h1_proof
