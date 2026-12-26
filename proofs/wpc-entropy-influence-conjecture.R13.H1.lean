import OMAReductions.R_wpc_entropy_influence_conjecture_R13

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R13.H1`
(Universal Wreath Within-Orbit FEI & Full `(S_w ≀ S_m)` Linear FEI with Constant `160`)

We prove both conjuncts of `OMA.R_wpc_entropy_influence_conjecture_R13.H1` unconditionally:

1. **Universal Wreath Within-Orbit FEI**: for every `∏_{i=1}^k (S_{w_i} ≀ S_{m_i})`-invariant
   Boolean function `f : (Fin n → Bool) → Bool`,
   `∑ h, P_wh(h) · log₂(|O(h)|) ≤ 160 · totalInfluence f` (in fact `≤ 145 · totalInfluence f`),
   with ZERO dependence on `k`, `m_i`, or `w_i`.
2. **Unconditional Full `(S_w ≀ S_m)` Linear FEI**: for every `(S_w ≀ S_m)`-invariant Boolean
   function `f`, `spectralEntropy f ≤ 160 · totalInfluence f` (in fact `≤ 152 · totalInfluence f`).

## Proof outline
* **Part 1**: Cube Fourier analysis, discrete derivatives, nonlinear clipped-Hodge `L²`-contraction,
  non-product clipped-Hodge `L²`-bound (via AM–GM on off-diagonal mixed derivatives), Bonami `(4, 2)`
  hypercontractivity, Hoeffding tail bound, and Pascal middle-weight union repair.
* **Part 2**: Upgraded universal block within-orbit FEI (`W_inner ≤ 20 · I(f)`) via 1-line
  linearity on shells `r ≤ 13` and clipped-Hodge dyadic shell decay on `r ≥ 14`.
* **Part 3**: Wreath-orbit cardinality bound
  `|O(h)| ≤ (∏_i C(m_i, s_i)) · 2^{|S_0|} · (∏_b C(w_b, d_b))` via a 12-line weighted composition
  count (`q_t = 2^{-t}` in `Fintype.prod_sum`), simultaneously giving `W_multinom ≤ I(f)`.
* **Part 4**: Gross 2-point Log-Sobolev inequality on `{0, 1}^n`, edge-isoperimetric variance bound
  `V · ln(1/V) ≤ 2 · I(f)`, integer partition count `p(d) ≤ 2^{d-1}`, and `H_2(P_wh) ≤ 7 · I(f)`
  for `k = 1`.
* **Part 5**: Per-group outer block entropy `W_blk` via the outer split
  `ln C(m, s) > max(40 · d_tot, 3 · L_inner)` (`r ≥ 56`, unified width bound `w ≤ exp(10 c_r / 27)`),
  equivariant light-block non-product routing, zero-Stirling typical coordinate-state set
  `S_typ = {(u, c) : q_w(u, c) ≥ exp(-3r/10) / (2(w+1))}`, stabilizer orbit counting on
  `E_typ \ B_r`, block-1 Bonami `(4, 2)` on `g_rare`, and global Bonami `(4, 2)` + Chernoff on `B_r`.
* **Part 6**: Final closure for both Conjunct 1 (`≤ 145 · I ≤ 160 · I`) and Conjunct 2
  (`≤ (7 + 145) · I = 152 · I ≤ 160 · I`).
-/

-- Credit: @asystemoffields

namespace OMA.FEIR13H1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R13

/-! ### Part 1: Cube Fourier Analysis, Clipped-Hodge, Bonami `(4, 2)`, and Hoeffding -/

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

private noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

private noncomputable def chi {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi S x)

private noncomputable def noise {m : ℕ} (ρ : ℝ) (g : (Fin m → Bool) → ℝ)
    (x : Fin m → Bool) : ℝ :=
  ∑ S : Finset (Fin m), ρ ^ S.card * fhat g S * chi S x

private noncomputable def discDeriv {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (g (Function.update x j false) - g (Function.update x j true)) / 2

private lemma avg_add {m : ℕ} (g₁ g₂ : (Fin m → Bool) → ℝ) :
    avg (fun x => g₁ x + g₂ x) = avg g₁ + avg g₂ := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

private lemma avg_const_mul {m : ℕ} (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin m → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

private lemma avg_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

private lemma avg_mono {m : ℕ} {g₁ g₂ : (Fin m → Bool) → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    avg g₁ ≤ avg g₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma avg_const {m : ℕ} (c : ℝ) : avg (m := m) (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ c (by positivity)

private lemma avg_mul_sq_le {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => u x * v x) ^ 2 ≤ avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v) (by positivity)

private lemma avg_mul_le_sqrt {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => u x * v x) ≤
      Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2)) := by
  have hcs := avg_mul_sq_le u v
  have h1 : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_mul h1]
  calc avg (fun x => u x * v x)
      ≤ |avg (fun x => u x * v x)| := le_abs_self _
    _ = Real.sqrt (avg (fun x => u x * v x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (avg (fun x => u x ^ 2) * avg (fun x => v x ^ 2)) := Real.sqrt_le_sqrt hcs

private lemma chi_mul_eq_symmDiff {m : ℕ} (S T : Finset (Fin m)) (x : Fin m → Bool) :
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

private lemma avg_chi {m : ℕ} (S : Finset (Fin m)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  unfold avg chi
  have h1 : ∀ x : Fin m → Bool, ∏ i ∈ S, sgn (x i) =
      ∏ i : Fin m, (if i ∈ S then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  have h2 : ∀ i : Fin m, ∑ b : Bool, (if i ∈ S then sgn b else 1) =
      if i ∈ S then 0 else 2 := fun i => by split_ifs <;> simp [sgn]
  simp_rw [h2]
  split_ifs with hS
  · subst hS
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact div_self (by positivity)
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hzero : (if i ∈ S then (0 : ℝ) else 2) = 0 := if_pos hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_div]

private lemma avg_chi_mul {m : ℕ} (S T : Finset (Fin m)) :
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

private lemma fhat_linear_comb {m : ℕ} (c : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    fhat (fun x => ∑ T : Finset (Fin m), c T * chi T x) S = c S := by
  unfold fhat
  have h1 : (fun x => (∑ T : Finset (Fin m), c T * chi T x) * chi S x) =
      fun x => ∑ T : Finset (Fin m), c T * (chi T x * chi S x) := by
    funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1, avg_sum]
  simp_rw [avg_const_mul, avg_chi_mul]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma avg_linear_comb_mul {m : ℕ} (c : Finset (Fin m) → ℝ) (g : (Fin m → Bool) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      ∑ T : Finset (Fin m), c T * fhat g T := by
  have h1 : (fun x => (∑ T : Finset (Fin m), c T * chi T x) * g x) =
      fun x => ∑ T : Finset (Fin m), c T * (g x * chi T x) := by
    funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1, avg_sum]
  refine Finset.sum_congr rfl fun T _ => by rw [avg_const_mul]; rfl

private lemma avg_linear_comb_sq {m : ℕ} (c : Finset (Fin m) → ℝ) :
    avg (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 2) =
      ∑ T : Finset (Fin m), c T ^ 2 := by
  have hsq : (fun x => (∑ T : Finset (Fin m), c T * chi T x) ^ 2) =
      fun x => (∑ T : Finset (Fin m), c T * chi T x) *
        (∑ S : Finset (Fin m), c S * chi S x) := by funext x; ring
  rw [hsq, avg_linear_comb_mul]
  refine Finset.sum_congr rfl fun T _ => by rw [fhat_linear_comb, sq]

private lemma fourier_eq_fhat_sgn {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = fhat (fun x => sgn (f x)) S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier fhat avg chi
  rw [one_div_mul_eq_div]

private lemma fourier_expansion {m : ℕ} (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    ∑ S : Finset (Fin m), fhat g S * chi S x = g x := by
  have hS : ∀ y : Fin m → Bool,
      ∑ S : Finset (Fin m), chi S y * chi S x = if y = x then (2 : ℝ) ^ m else 0 := by
    intro y; unfold chi; simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin m), ∏ i ∈ S, sgn (y i) * sgn (x i) =
        ∏ i : Fin m, (sgn (y i) * sgn (x i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin m => sgn (y i) * sgn (x i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hyx
    · subst hyx
      have hterm : ∀ i : Fin m, sgn (y i) * sgn (y i) + 1 = 2 := fun i => by rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin m, y i ≠ x i := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (y i) * sgn (x i) + 1 = 0 := by
        cases hy : y i <;> cases hx : x i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∑ S : Finset (Fin m), fhat g S * chi S x =
      (∑ S : Finset (Fin m), ∑ y : Fin m → Bool, g y * (chi S y * chi S x)) / (2 : ℝ) ^ m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold fhat avg; rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, Finset.sum_comm]
  have h2 : ∀ y : Fin m → Bool,
      ∑ S : Finset (Fin m), g y * (chi S y * chi S x) =
      if y = x then g y * (2 : ℝ) ^ m else 0 := by
    intro y; rw [← Finset.mul_sum, hS y]; split_ifs <;> ring
  simp_rw [h2]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
  exact mul_div_cancel_right₀ (g x) (by positivity)

private lemma parseval_real {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∑ S : Finset (Fin m), fhat g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h := avg_linear_comb_sq (fhat g)
  simp_rw [fourier_expansion] at h
  exact h.symm

private lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_fhat_sgn]
  rw [parseval_real]
  have h1 : (fun x : Fin n → Bool => sgn (f x) ^ 2) = fun _ => (1 : ℝ) := by
    funext x; rw [sq, sgn_sq]
  rw [h1, avg_const]

private lemma avg_update_avg {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ) :
    avg h = avg (fun x => (h (Function.update x j false) + h (Function.update x j true)) / 2) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x j (!(x j))
      invFun := fun x => Function.update x j (!(x j))
      left_inv := fun x => by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi]
      right_inv := fun x => by
        funext i; by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update, hi] }
  have hpair : ∀ x : Fin n → Bool,
      h (Function.update x j false) + h (Function.update x j true) = h x + h (e x) := by
    intro x; cases hx : x j
    · have h1 : Function.update x j false = x := by
        funext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi]
      have h2 : Function.update x j true = e x := by simp [e, hx]
      rw [h1, h2]
    · have h1 : Function.update x j true = x := by
        funext i; by_cases hi : i = j
        · subst hi; simp [hx]
        · simp [Function.update, hi]
      have h2 : Function.update x j false = e x := by simp [e, hx]
      rw [h1, h2, add_comm]
  simp_rw [hpair]
  have he : avg (fun x => h (e x)) = avg h := by unfold avg; rw [Equiv.sum_comp e h]
  have hdiv : (fun x => (h x + h (e x)) / 2) = fun x => (1 / 2 : ℝ) * (h x + h (e x)) := by
    funext x; ring
  rw [hdiv, avg_const_mul, avg_add, he]; ring

private lemma discDeriv_indep {n : ℕ} (j : Fin n) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (b : Bool) :
    discDeriv j g (Function.update x j b) = discDeriv j g x := by
  unfold discDeriv; simp

private lemma discDeriv_comm_indep {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {g : (Fin n → Bool) → ℝ} (hg : ∀ x b, g (Function.update x j b) = g x)
    (x : Fin n → Bool) (b : Bool) :
    discDeriv i g (Function.update x j b) = discDeriv i g x := by
  unfold discDeriv
  rw [Function.update_comm hij.symm, Function.update_comm hij.symm, hg, hg]

private lemma chi_erase_indep {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (x : Fin n → Bool) (b : Bool) :
    chi (S.erase j) (Function.update x j b) = chi (S.erase j) x := by
  unfold chi
  refine Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma discDeriv_chi {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    discDeriv j (chi S) x = if j ∈ S then chi (S.erase j) x else 0 := by
  unfold discDeriv
  by_cases hj : j ∈ S
  · rw [if_pos hj]; unfold chi
    rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj]
    have hf : ∏ i ∈ S.erase j, sgn (Function.update x j false i) = ∏ i ∈ S.erase j, sgn (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have ht : ∏ i ∈ S.erase j, sgn (Function.update x j true i) = ∏ i ∈ S.erase j, sgn (x i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, Function.update_self, hf, ht]
    simp only [sgn, Bool.false_eq_true, ↓reduceIte]; ring
  · rw [if_neg hj]
    have hf : chi S (Function.update x j false) = chi S x := by
      unfold chi; refine Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h : i = j => hj (h ▸ hi))]
    have ht : chi S (Function.update x j true) = chi S x := by
      unfold chi; refine Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h : i = j => hj (h ▸ hi))]
    rw [hf, ht]; ring

private lemma discDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin n)
    (g : ι → (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discDeriv j (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, discDeriv j (g i) x := by
  unfold discDeriv; rw [← Finset.sum_sub_distrib, Finset.sum_div]

private lemma discDeriv_const_mul {n : ℕ} (j : Fin n) (c : ℝ)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discDeriv j (fun y => c * g y) x = c * discDeriv j g x := by
  unfold discDeriv; ring

private lemma avg_sgn_mul_indep {n : ℕ} (j : Fin n)
    (F g : (Fin n → Bool) → ℝ) (hg : ∀ x b, g (Function.update x j b) = g x) :
    avg (fun x => F x * (sgn (x j) * g x)) = avg (fun x => discDeriv j F x * g x) := by
  rw [avg_update_avg j]
  refine congrArg avg (funext fun x => ?_)
  simp only [Function.update_self, hg, sgn, Bool.false_eq_true, ↓reduceIte, discDeriv]; ring

private lemma fhat_discDeriv_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n)
    (T : Finset (Fin n)) :
    fhat (discDeriv j (fun x => sgn (f x))) T =
      if j ∈ T then 0 else fourier f (insert j T) := by
  unfold fhat
  by_cases hj : j ∈ T
  · rw [if_pos hj, avg_update_avg j]
    have hzero : ∀ x : Fin n → Bool,
        (discDeriv j (fun y => sgn (f y)) (Function.update x j false) *
          chi T (Function.update x j false) +
         discDeriv j (fun y => sgn (f y)) (Function.update x j true) *
          chi T (Function.update x j true)) / 2 = 0 := by
      intro x; rw [discDeriv_indep, discDeriv_indep]; unfold chi
      rw [← Finset.mul_prod_erase T _ hj, ← Finset.mul_prod_erase T _ hj]
      have hf : ∏ i ∈ T.erase j, sgn (Function.update x j false i) = ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have ht : ∏ i ∈ T.erase j, sgn (Function.update x j true i) = ∏ i ∈ T.erase j, sgn (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [Function.update_self, Function.update_self, hf, ht]
      simp only [sgn, Bool.false_eq_true, ↓reduceIte]; ring
    simp_rw [hzero]; exact avg_const 0
  · rw [if_neg hj, fourier_eq_fhat_sgn]; unfold fhat
    have hchi_indep : ∀ x b, chi T (Function.update x j b) = chi T x := by
      intro x b; unfold chi
      refine Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h : i = j => hj (h ▸ hi))]
    have hchi_ins : ∀ x, chi (insert j T) x = sgn (x j) * chi T x := fun x => by
      unfold chi; rw [Finset.prod_insert hj]
    simp_rw [hchi_ins]
    exact (avg_sgn_mul_indep j (fun x => sgn (f x)) (chi T) hchi_indep).symm

private lemma avg_discDeriv_sq_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun x => discDeriv j (fun y => sgn (f y)) x ^ 2) =
      ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
  rw [← parseval_real]
  simp_rw [fhat_discDeriv_bool]
  have h1 : ∑ T : Finset (Fin n), (if j ∈ T then (0 : ℝ) else fourier f (insert j T)) ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => j ∉ T), fourier f (insert j T) ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ => by split_ifs <;> norm_num
  have h2 : ∑ S : Finset (Fin n), (if j ∈ S then fourier f S ^ 2 else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S), fourier f S ^ 2 := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_bij (fun T _ => insert j T) ?_ ?_ ?_ ?_
  · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have hj₁ := (Finset.mem_filter.mp hT₁).2; have hj₂ := (Finset.mem_filter.mp hT₂).2
    ext i; have hi := Finset.ext_iff.mp heq i
    by_cases hij : i = j
    · subst hij; simp [hj₁, hj₂]
    · simpa [Finset.mem_insert, hij] using hi
  · intro S hS
    have hjS := (Finset.mem_filter.mp hS).2
    exact ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S⟩,
      Finset.insert_erase hjS⟩
  · intro _ _; rfl

private lemma avg_abs_discDeriv_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun x => |discDeriv j (fun y => sgn (f y)) x|) =
      ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
  have habs_sq : ∀ x : Fin n → Bool,
      |discDeriv j (fun y => sgn (f y)) x| = discDeriv j (fun y => sgn (f y)) x ^ 2 := by
    intro x; unfold discDeriv
    cases h0 : f (Function.update x j false) <;> cases h1 : f (Function.update x j true) <;>
      (simp [h0, h1, sgn]; try norm_num)
  simp_rw [habs_sq]
  exact avg_discDeriv_sq_bool f j

private lemma sum_block_avg_sgn_mul_indep_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (B : Finset (Fin n)) (A : Fin n → (Fin n → Bool) → ℝ) (T : ℝ)
    (hindep : ∀ j ∈ B, ∀ x b, A j (Function.update x j b) = A j x)
    (hbound : ∀ j ∈ B, ∀ x, |A j x| ≤ T) :
    ∑ j ∈ B, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤
      T * ∑ S : Finset (Fin n), ((S ∩ B).card : ℝ) * fourier f S ^ 2 := by
  have hterm : ∀ j ∈ B,
      avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤
        T * ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
    intro j hj
    rw [avg_sgn_mul_indep j (fun x => sgn (f x)) (A j) (hindep j hj), ← avg_abs_discDeriv_bool f j,
      ← avg_const_mul]
    refine avg_mono fun x => ?_
    calc discDeriv j (fun y => sgn (f y)) x * A j x
        ≤ |discDeriv j (fun y => sgn (f y)) x * A j x| := le_abs_self _
      _ = |discDeriv j (fun y => sgn (f y)) x| * |A j x| := abs_mul _ _
      _ ≤ |discDeriv j (fun y => sgn (f y)) x| * T :=
          mul_le_mul_of_nonneg_left (hbound j hj x) (abs_nonneg _)
      _ = T * |discDeriv j (fun y => sgn (f y)) x| := mul_comm _ _
  calc ∑ j ∈ B, avg (fun x => sgn (f x) * (sgn (x j) * A j x))
      ≤ ∑ j ∈ B, T * ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 :=
        Finset.sum_le_sum hterm
    _ = T * ∑ j ∈ B, ∑ S : Finset (Fin n), if j ∈ S then fourier f S ^ 2 else 0 := by
        rw [← Finset.mul_sum]
    _ = T * ∑ S : Finset (Fin n), ((S ∩ B).card : ℝ) * fourier f S ^ 2 := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (show (B.filter (fun j => j ∈ S)).card = (S ∩ B).card by
          congr 1; ext i; simp [and_comm])

private lemma sum_avg_sgn_mul_indep_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    (A : Fin n → (Fin n → Bool) → ℝ) (T : ℝ)
    (hindep : ∀ j x b, A j (Function.update x j b) = A j x)
    (hbound : ∀ j x, |A j x| ≤ T) :
    ∑ j : Fin n, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) ≤ T * totalInfluence f := by
  have h := sum_block_avg_sgn_mul_indep_le f Finset.univ A T (fun j _ => hindep j) (fun j _ => hbound j)
  simpa [totalInfluence] using h

private noncomputable def clip (T u : ℝ) : ℝ := max (-T) (min T u)

private noncomputable def phiClip (T u : ℝ) : ℝ := u - clip T u

private lemma abs_clip_le {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : |clip T u| ≤ T := by
  unfold clip; rw [abs_le]
  exact ⟨le_max_left (-T) (min T u), max_le (by linarith) (min_le_left T u)⟩

private lemma abs_phiClip_le_abs {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : |phiClip T u| ≤ |u| := by
  unfold phiClip clip
  rcases le_total u (-T) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rcases le_total u T with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg u
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith

private lemma phiClip_lipschitz {T : ℝ} (_hT : 0 ≤ T) (u v : ℝ) :
    |phiClip T u - phiClip T v| ≤ |u - v| := by
  have hmono : ∀ a b : ℝ, a ≤ b →
      0 ≤ phiClip T b - phiClip T a ∧ phiClip T b - phiClip T a ≤ b - a := by
    intro a b hab
    have hclip_le : clip T a ≤ clip T b := max_le_max_left (-T) (min_le_min_left T hab)
    have hclip_diff : clip T b - clip T a ≤ b - a := by
      unfold clip
      have h1 : min T b ≤ min T a + (b - a) := by
        rcases le_total T a with hTa | hTa
        · rw [min_eq_left hTa, min_eq_left (le_trans hTa hab)]; linarith
        · rw [min_eq_right hTa]; exact le_trans (min_le_right T b) (by linarith)
      have h2 : max (-T) (min T b) ≤ max (-T) (min T a) + (b - a) :=
        max_le (by linarith [le_max_left (-T) (min T a)]) (by linarith [le_max_right (-T) (min T a)])
      linarith
    unfold phiClip; constructor <;> linarith
  rcases le_total u v with huv | hvu
  · obtain ⟨h0, h1⟩ := hmono u v huv
    rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg h0, abs_of_nonneg (by linarith)]; exact h1
  · obtain ⟨h0, h1⟩ := hmono v u hvu
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; exact h1

private lemma abs_phiClip_le_sq_div {T : ℝ} (hT : 0 < T) (u : ℝ) :
    |phiClip T u| ≤ u ^ 2 / (4 * T) := by
  unfold phiClip clip
  rcases le_total u (-T) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (u + 2 * T)]
  · rcases le_total u T with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; positivity
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (u - 2 * T)]

private lemma lt_abs_of_phiClip_ne_zero {T : ℝ} (_hT : 0 ≤ T) {u : ℝ} (h : phiClip T u ≠ 0) :
    T < |u| := by
  by_contra hle; push Not at hle
  apply h; unfold phiClip clip
  rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1, sub_self]

private lemma avg_sgn_mul_sgn_mul_indep {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (b₁ b₂ : (Fin n → Bool) → ℝ)
    (hb₁ : ∀ x c, b₁ (Function.update x i c) = b₁ x)
    (hb₂ : ∀ x c, b₂ (Function.update x j c) = b₂ x) :
    avg (fun x => sgn (x i) * sgn (x j) * b₁ x * b₂ x) =
      avg (fun x => discDeriv j b₁ x * discDeriv i b₂ x) := by
  rw [avg_update_avg i]
  have hstep1 :
      (fun x => ((sgn (Function.update x i false i) * sgn (Function.update x i false j) *
            b₁ (Function.update x i false) * b₂ (Function.update x i false) +
          sgn (Function.update x i true i) * sgn (Function.update x i true j) *
            b₁ (Function.update x i true) * b₂ (Function.update x i true)) / 2)) =
      fun x => sgn (x j) * b₁ x * discDeriv i b₂ x := by
    funext x
    simp only [Function.update_self, Function.update_of_ne hij.symm, hb₁, sgn,
      Bool.false_eq_true, ↓reduceIte, discDeriv]; ring
  rw [hstep1, avg_update_avg j]
  refine congrArg avg (funext fun x => ?_)
  have hdb₂ : ∀ c, discDeriv i b₂ (Function.update x j c) = discDeriv i b₂ x :=
    discDeriv_comm_indep hij hb₂ x
  rw [Function.update_self, Function.update_self, hdb₂, hdb₂]
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, discDeriv]; ring

private lemma nonlinear_hodge_l2_contraction {n : ℕ} (B : Finset (Fin n))
    (a : Fin n → (Fin n → Bool) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hindep : ∀ i ∈ B, ∀ x c, a i (Function.update x i c) = a i x)
    (hcurl : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x, discDeriv j (a i) x = discDeriv i (a j) x) :
    avg (fun x => (∑ i ∈ B, sgn (x i) * phiClip T (a i x)) ^ 2) ≤
      avg (fun x => (∑ i ∈ B, sgn (x i) * a i x) ^ 2) := by
  have hexp : ∀ b : Fin n → (Fin n → Bool) → ℝ,
      avg (fun x => (∑ i ∈ B, sgn (x i) * b i x) ^ 2) =
        ∑ i ∈ B, ∑ j ∈ B, avg (fun x => sgn (x i) * sgn (x j) * b i x * b j x) := by
    intro b
    have h1 : (fun x => (∑ i ∈ B, sgn (x i) * b i x) ^ 2) =
        fun x => ∑ i ∈ B, ∑ j ∈ B, sgn (x i) * sgn (x j) * b i x * b j x := by
      funext x; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, avg_sum]; exact Finset.sum_congr rfl fun _ _ => avg_sum B _
  rw [hexp (fun i x => phiClip T (a i x)), hexp a]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases hij : i = j
  · subst hij; refine avg_mono fun x => ?_
    have hsq := sgn_sq (x i)
    have h1 : sgn (x i) * sgn (x i) * phiClip T (a i x) * phiClip T (a i x) =
        phiClip T (a i x) ^ 2 := by rw [hsq]; ring
    have h2 : sgn (x i) * sgn (x i) * a i x * a i x = a i x ^ 2 := by rw [hsq]; ring
    rw [h1, h2]; exact sq_le_sq.mpr (abs_phiClip_le_abs hT (a i x))
  · have hb_indep : ∀ l ∈ B, ∀ x c, phiClip T (a l (Function.update x l c)) = phiClip T (a l x) := by
      intro l hl x c; rw [hindep l hl x c]
    rw [avg_sgn_mul_sgn_mul_indep hij _ _ (hb_indep i hi) (hb_indep j hj),
      avg_sgn_mul_sgn_mul_indep hij _ _ (hindep i hi) (hindep j hj)]
    refine avg_mono fun x => ?_
    have hlip1 : |discDeriv j (fun y => phiClip T (a i y)) x| ≤ |discDeriv j (a i) x| := by
      unfold discDeriv; rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
    have hlip2 : |discDeriv i (fun y => phiClip T (a j y)) x| ≤ |discDeriv i (a j) x| := by
      unfold discDeriv; rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
    have hsym := hcurl i hi j hj hij x
    calc discDeriv j (fun y => phiClip T (a i y)) x * discDeriv i (fun y => phiClip T (a j y)) x
        ≤ |discDeriv j (fun y => phiClip T (a i y)) x * discDeriv i (fun y => phiClip T (a j y)) x| :=
          le_abs_self _
      _ = |discDeriv j (fun y => phiClip T (a i y)) x| * |discDeriv i (fun y => phiClip T (a j y)) x| :=
          abs_mul _ _
      _ ≤ |discDeriv j (a i) x| * |discDeriv i (a j) x| :=
          mul_le_mul hlip1 hlip2 (abs_nonneg _) (abs_nonneg _)
      _ = discDeriv j (a i) x * discDeriv i (a j) x := by rw [hsym, ← abs_mul, abs_mul_self]

/-- Non-product clipped-Hodge `L²` bound (without curl-free symmetry):
`‖∑_{i ∈ G} x_i φ_T(a_i)‖₂² ≤ ∑_{i ∈ G} ‖a_i‖₂² + ∑_{i ∈ G} ∑_{j ∈ G \ {i}} ‖D_j a_i‖₂²`. -/
private lemma nonprod_hodge_l2_bound {n : ℕ} (G : Finset (Fin n))
    (a : Fin n → (Fin n → Bool) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hindep : ∀ i ∈ G, ∀ x c, a i (Function.update x i c) = a i x) :
    avg (fun x => (∑ i ∈ G, sgn (x i) * phiClip T (a i x)) ^ 2) ≤
      (∑ i ∈ G, avg (fun x => a i x ^ 2)) +
      (∑ i ∈ G, ∑ j ∈ G.erase i, avg (fun x => discDeriv j (a i) x ^ 2)) := by
  have hexp :
      avg (fun x => (∑ i ∈ G, sgn (x i) * phiClip T (a i x)) ^ 2) =
        ∑ i ∈ G, ∑ j ∈ G,
          avg (fun x => sgn (x i) * sgn (x j) * phiClip T (a i x) * phiClip T (a j x)) := by
    have h1 : (fun x => (∑ i ∈ G, sgn (x i) * phiClip T (a i x)) ^ 2) =
        fun x => ∑ i ∈ G, ∑ j ∈ G,
          sgn (x i) * sgn (x j) * phiClip T (a i x) * phiClip T (a j x) := by
      funext x; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, avg_sum]; exact Finset.sum_congr rfl fun _ _ => avg_sum G _
  have hterm : ∀ i ∈ G, ∀ j ∈ G,
      avg (fun x => sgn (x i) * sgn (x j) * phiClip T (a i x) * phiClip T (a j x)) ≤
      if i = j then avg (fun x => a i x ^ 2)
      else (avg (fun x => discDeriv j (a i) x ^ 2) + avg (fun x => discDeriv i (a j) x ^ 2)) / 2 := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
      refine avg_mono fun x => ?_
      have hsq := sgn_sq (x i)
      have h1 : sgn (x i) * sgn (x i) * phiClip T (a i x) * phiClip T (a i x) =
          phiClip T (a i x) ^ 2 := by rw [hsq]; ring
      rw [h1]; exact sq_le_sq.mpr (abs_phiClip_le_abs hT (a i x))
    · rw [if_neg hij]
      have hb_indep : ∀ l ∈ G, ∀ x c, phiClip T (a l (Function.update x l c)) = phiClip T (a l x) := by
        intro l hl x c; rw [hindep l hl x c]
      rw [avg_sgn_mul_sgn_mul_indep hij _ _ (hb_indep i hi) (hb_indep j hj)]
      have hrhs : (avg (fun x => discDeriv j (a i) x ^ 2) + avg (fun x => discDeriv i (a j) x ^ 2)) / 2 =
          avg (fun x => (discDeriv j (a i) x ^ 2 + discDeriv i (a j) x ^ 2) / 2) := by
        rw [← avg_add, div_eq_mul_inv, mul_comm, ← avg_const_mul]
        refine congrArg avg (funext fun x => by ring)
      rw [hrhs]
      refine avg_mono fun x => ?_
      have hlip1 : |discDeriv j (fun y => phiClip T (a i y)) x| ≤ |discDeriv j (a i) x| := by
        unfold discDeriv; rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
      have hlip2 : |discDeriv i (fun y => phiClip T (a j y)) x| ≤ |discDeriv i (a j) x| := by
        unfold discDeriv; rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (phiClip_lipschitz hT _ _) (by norm_num)
      have h1 : discDeriv j (fun y => phiClip T (a i y)) x * discDeriv i (fun y => phiClip T (a j y)) x ≤
          |discDeriv j (a i) x| * |discDeriv i (a j) x| :=
        calc _ ≤ |discDeriv j (fun y => phiClip T (a i y)) x * discDeriv i (fun y => phiClip T (a j y)) x| :=
              le_abs_self _
          _ = |discDeriv j (fun y => phiClip T (a i y)) x| * |discDeriv i (fun y => phiClip T (a j y)) x| :=
              abs_mul _ _
          _ ≤ |discDeriv j (a i) x| * |discDeriv i (a j) x| :=
              mul_le_mul hlip1 hlip2 (abs_nonneg _) (abs_nonneg _)
      have ham : |discDeriv j (a i) x| * |discDeriv i (a j) x| ≤
          (discDeriv j (a i) x ^ 2 + discDeriv i (a j) x ^ 2) / 2 := by
        have hsq := sq_nonneg (|discDeriv j (a i) x| - |discDeriv i (a j) x|)
        rw [sub_sq, sq_abs, sq_abs] at hsq
        linarith
      linarith
  have hsum_le :
      avg (fun x => (∑ i ∈ G, sgn (x i) * phiClip T (a i x)) ^ 2) ≤
        ∑ i ∈ G, ∑ j ∈ G,
          if i = j then avg (fun x => a i x ^ 2)
          else (avg (fun x => discDeriv j (a i) x ^ 2) + avg (fun x => discDeriv i (a j) x ^ 2)) / 2 := by
    rw [hexp]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
  have hrhs_eq :
      (∑ i ∈ G, ∑ j ∈ G,
        if i = j then avg (fun x => a i x ^ 2)
        else (avg (fun x => discDeriv j (a i) x ^ 2) + avg (fun x => discDeriv i (a j) x ^ 2)) / 2) =
      (∑ i ∈ G, avg (fun x => a i x ^ 2)) +
      (∑ i ∈ G, ∑ j ∈ G.erase i, avg (fun x => discDeriv j (a i) x ^ 2)) := by
    have hsplit : ∀ i ∈ G,
        (∑ j ∈ G,
          if i = j then avg (fun x => a i x ^ 2)
          else (avg (fun x => discDeriv j (a i) x ^ 2) + avg (fun x => discDeriv i (a j) x ^ 2)) / 2) =
        avg (fun x => a i x ^ 2) +
        (∑ j ∈ G.erase i, avg (fun x => discDeriv j (a i) x ^ 2)) / 2 +
        (∑ j ∈ G.erase i, avg (fun x => discDeriv i (a j) x ^ 2)) / 2 := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi, if_pos rfl]
      have hrest :
          ∑ j ∈ G.erase i,
            (if i = j then avg (fun x => a i x ^ 2)
            else (avg (fun x => discDeriv j (a i) x ^ 2) + avg (fun x => discDeriv i (a j) x ^ 2)) / 2) =
          (∑ j ∈ G.erase i, avg (fun x => discDeriv j (a i) x ^ 2)) / 2 +
          (∑ j ∈ G.erase i, avg (fun x => discDeriv i (a j) x ^ 2)) / 2 := by
        rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [hrest, add_assoc]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div]
    have hswap :
        ∑ i ∈ G, ∑ j ∈ G.erase i, avg (fun x => discDeriv i (a j) x ^ 2) =
        ∑ i ∈ G, ∑ j ∈ G.erase i, avg (fun x => discDeriv j (a i) x ^ 2) := by
      have h1 : ∀ f2 : Fin n → Fin n → ℝ,
          ∑ i ∈ G, ∑ j ∈ G.erase i, f2 i j = ∑ i ∈ G, ∑ j ∈ G, if j ≠ i then f2 i j else 0 := by
        intro f2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [Finset.mem_erase, and_comm]
      rw [h1 (fun i j => avg (fun x => discDeriv i (a j) x ^ 2)),
        h1 (fun i j => avg (fun x => discDeriv j (a i) x ^ 2)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hne : i ≠ j
      · rw [if_pos hne, if_pos hne.symm]
      · rw [if_neg hne, if_neg (fun h => hne h.symm)]
    rw [hswap]; ring
  linarith

private lemma sum_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
      ∑ y : Fin m → Bool, (F (Fin.insertNth 0 false y) + F (Fin.insertNth 0 true y)) := by
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth 0 p.1 p.2
      invFun := fun x => (x 0, Fin.removeNth 0 x)
      left_inv := fun ⟨b, y⟩ => by ext <;> simp
      right_inv := fun x => Fin.insertNth_self_removeNth 0 x }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ b : Bool, F (Fin.insertNth 0 b y)) = _
  simp [add_comm]

private lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
      avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth0, Finset.sum_add_distrib, pow_succ, div_mul_eq_div_div, add_div]

private lemma not_mem_map_succAbove0 {m : ℕ} (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ T.map (Fin.succAboveEmb 0) := by
  intro h; rcases Finset.mem_map.mp h with ⟨i, _, hi⟩; exact Fin.succAbove_ne 0 i hi

private lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi; rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => by simp [Fin.succAboveEmb_apply]

private lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi; rw [Finset.prod_insert (not_mem_map_succAbove0 T), Fin.insertNth_apply_same]
  exact congrArg (sgn b * ·) (chi_map0 T b y)

private lemma sum_finset_split0 {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ T : Finset (Fin m), F (T.map (Fin.succAboveEmb 0)) +
      ∑ T : Finset (Fin m), F (insert 0 (T.map (Fin.succAboveEmb 0))) := by
  have hsz : ∀ k : Fin m, (0 : Fin (m + 1)).succAbove k = k.succ := fun k =>
    congrFun Fin.succAbove_zero k
  let e : (Bool × Finset (Fin m)) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.1 then insert 0 (p.2.map (Fin.succAboveEmb 0)) else p.2.map (Fin.succAboveEmb 0)
      invFun := fun S =>
        (decide ((0 : Fin (m + 1)) ∈ S),
          S.preimage (Fin.succAboveEmb 0) (Fin.succAboveEmb 0).injective.injOn)
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not,
            not_mem_map_succAbove0, not_false_eq_true, true_and]; ext i; simp
        · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq, Finset.mem_insert_self, true_and]
          ext i; simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
          constructor
          · rintro (h0 | ⟨j, hj, hji⟩)
            · exact absurd h0 (Fin.succAbove_ne 0 i)
            · exact (Fin.succAbove_right_injective hji) ▸ hj
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      right_inv := fun S => by
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · simp only [decide_eq_true h0, ↓reduceIte]; ext x
          refine Fin.cases (by simp [h0]) (fun i => ?_) x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          constructor
          · rintro (h | ⟨j, hj, hji⟩)
            · exact absurd h (Fin.succ_ne_zero i)
            · rw [hsz j] at hji; exact (Fin.succ_injective _ hji) ▸ (by simpa [hsz j] using hj)
          · intro hx; exact Or.inr ⟨i, by simpa [hsz i] using hx, hsz i⟩
        · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]; ext x
          refine Fin.cases (by simp [h0]) (fun i => ?_) x
          simp only [Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, hji⟩
            rw [hsz j] at hji; exact (Fin.succ_injective _ hji) ▸ (by simpa [hsz j] using hj)
          · intro hx; exact ⟨i, by simpa [hsz i] using hx, hsz i⟩ }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]; simp [e, add_comm]

private lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      fhat (fun y => (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat; rw [avg_insertNth0]; simp_rw [chi_map0]; rw [← avg_add]; unfold avg
  rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun _ _ => by ring)

private lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      fhat (fun y => (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) T := by
  unfold fhat; rw [avg_insertNth0]; simp_rw [chi_insert_map0]
  have hf : sgn false = 1 := rfl; have ht : sgn true = -1 := rfl
  simp_rw [hf, ht]; rw [← avg_add]; unfold avg; rw [div_right_comm, Finset.sum_div]
  refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun _ _ => by ring)

private lemma noise_insertNth0 {m : ℕ} (ρ : ℝ) (g : (Fin (m + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin m → Bool) :
    noise ρ g (Fin.insertNth 0 b y) =
      noise ρ (fun z => (g (Fin.insertNth 0 false z) + g (Fin.insertNth 0 true z)) / 2) y +
      ρ * sgn b *
        noise ρ (fun z => (g (Fin.insertNth 0 false z) - g (Fin.insertNth 0 true z)) / 2) y := by
  unfold noise; rw [sum_finset_split0]; congr 1
  · refine Finset.sum_congr rfl fun T _ => by rw [Finset.card_map, fhat_map0, chi_map0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by
      rw [Finset.card_insert_of_notMem (not_mem_map_succAbove0 T), Finset.card_map, pow_succ,
        fhat_insert_map0, chi_insert_map0]; ring

private lemma avg_add_sq_le {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun x => (u x + v x) ^ 2) ≤
      (Real.sqrt (avg (fun x => u x ^ 2)) + Real.sqrt (avg (fun x => v x ^ 2))) ^ 2 := by
  have hu : 0 ≤ avg (fun x => u x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ avg (fun x => v x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs := avg_mul_le_sqrt u v
  have hexp : avg (fun x => (u x + v x) ^ 2) =
      avg (fun x => u x ^ 2) + 2 * avg (fun x => u x * v x) + avg (fun x => v x ^ 2) := by
    have hpt : (fun x => (u x + v x) ^ 2) = fun x => u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := by
      funext x; ring
    rw [hpt, avg_add, avg_add, avg_const_mul]
  have hrhs : (Real.sqrt (avg (fun x => u x ^ 2)) + Real.sqrt (avg (fun x => v x ^ 2))) ^ 2 =
      avg (fun x => u x ^ 2) +
        2 * (Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2))) +
      avg (fun x => v x ^ 2) := by
    calc _ = Real.sqrt (avg (fun x => u x ^ 2)) ^ 2 +
            2 * (Real.sqrt (avg (fun x => u x ^ 2)) * Real.sqrt (avg (fun x => v x ^ 2))) +
            Real.sqrt (avg (fun x => v x ^ 2)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [hexp, hrhs]; linarith

private lemma bonami_4_2 : ∀ (m : ℕ) (ρ : ℝ) (_ : ρ ^ 2 = 1 / 3) (g : (Fin m → Bool) → ℝ),
    avg (fun x => noise ρ g x ^ 4) ≤ avg (fun x => g x ^ 2) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro ρ _ g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty T
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have hval : noise ρ g Fin.elim0 = g Fin.elim0 := by
      unfold noise fhat avg chi; rw [huniv, Finset.sum_singleton, hfun, Finset.sum_singleton]; simp
    unfold avg; rw [hfun, Finset.sum_singleton, Finset.sum_singleton, hval]
    simp only [pow_zero, div_one]; ring_nf; exact le_rfl
  | succ m ih =>
    intro ρ hρ g
    let u : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) + g (Fin.insertNth 0 true y)) / 2
    let v : (Fin m → Bool) → ℝ := fun y =>
      (g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2
    let A : (Fin m → Bool) → ℝ := noise ρ u
    let B : (Fin m → Bool) → ℝ := noise ρ v
    have hL : avg (fun x => noise ρ g x ^ 4) =
        avg (fun y => ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2) := by
      rw [avg_insertNth0]
      have h0 : ∀ y, noise ρ g (Fin.insertNth 0 false y) = A y + ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * 1 * B y = A y + ρ * B y; ring
      have h1 : ∀ y, noise ρ g (Fin.insertNth 0 true y) = A y - ρ * B y := by
        intro y; rw [noise_insertNth0]; change A y + ρ * (-1) * B y = A y - ρ * B y; ring
      simp_rw [h0, h1]; rw [← avg_add]; unfold avg; rw [div_right_comm, Finset.sum_div]
    have hpt : ∀ y, ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2 ≤ (A y ^ 2 + B y ^ 2) ^ 2 := by
      intro y; have hρ4 : ρ ^ 4 = 1 / 9 := by nlinarith [hρ]
      have hexp : ((A y + ρ * B y) ^ 4 + (A y - ρ * B y) ^ 4) / 2 =
          A y ^ 4 + 6 * ρ ^ 2 * A y ^ 2 * B y ^ 2 + ρ ^ 4 * B y ^ 4 := by ring
      rw [hexp, hρ, hρ4]; nlinarith [sq_nonneg (B y ^ 2)]
    have hstep1 : avg (fun x => noise ρ g x ^ 4) ≤ avg (fun y => (A y ^ 2 + B y ^ 2) ^ 2) := by
      rw [hL]; exact avg_mono hpt
    have hmink := avg_add_sq_le (fun y => A y ^ 2) (fun y => B y ^ 2)
    have hA4 : (fun y => (A y ^ 2) ^ 2) = fun y => A y ^ 4 := by funext y; ring
    have hB4 : (fun y => (B y ^ 2) ^ 2) = fun y => B y ^ 4 := by funext y; ring
    rw [hA4, hB4] at hmink
    have ihA : Real.sqrt (avg (fun y => A y ^ 4)) ≤ avg (fun y => u y ^ 2) :=
      le_trans (Real.sqrt_le_sqrt (ih ρ hρ u)) (le_of_eq (Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)))
    have ihB : Real.sqrt (avg (fun y => B y ^ 4)) ≤ avg (fun y => v y ^ 2) :=
      le_trans (Real.sqrt_le_sqrt (ih ρ hρ v)) (le_of_eq (Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)))
    have hsum2 : avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2) = avg (fun x => g x ^ 2) := by
      rw [avg_insertNth0, ← avg_add, ← avg_add]; unfold avg; rw [div_right_comm]; congr 1
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by dsimp only [u, v]; ring
    have hbase_nn : 0 ≤ Real.sqrt (avg (fun y => A y ^ 4)) + Real.sqrt (avg (fun y => B y ^ 4)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc avg (fun x => noise ρ g x ^ 4)
        ≤ (Real.sqrt (avg (fun y => A y ^ 4)) + Real.sqrt (avg (fun y => B y ^ 4))) ^ 2 :=
          le_trans hstep1 hmink
      _ ≤ (avg (fun y => u y ^ 2) + avg (fun y => v y ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hbase_nn (by linarith) 2
      _ = avg (fun x => g x ^ 2) ^ 2 := by rw [hsum2]

private lemma bonami_4_2_deg_le {m D : ℕ} (g : (Fin m → Bool) → ℝ)
    (hdeg : ∀ S : Finset (Fin m), D < S.card → fhat g S = 0) :
    Real.sqrt (avg (fun x => g x ^ 4)) ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := by
  let ρ : ℝ := 1 / Real.sqrt 3
  have hρsq : ρ ^ 2 = 1 / 3 := by dsimp only [ρ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let h : (Fin m → Bool) → ℝ := fun x =>
    ∑ S : Finset (Fin m), (Real.sqrt 3 ^ S.card * fhat g S) * chi S x
  have hnoise : noise ρ h = g := by
    funext x; unfold noise
    have hterm : ∀ S : Finset (Fin m), ρ ^ S.card * fhat h S * chi S x = fhat g S * chi S x := by
      intro S; rw [fhat_linear_comb]
      have hcancel : ρ ^ S.card * Real.sqrt 3 ^ S.card = 1 := by
        rw [← mul_pow, show ρ * Real.sqrt 3 = 1 by
          dsimp only [ρ]; exact one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
          one_pow]
      calc ρ ^ S.card * (Real.sqrt 3 ^ S.card * fhat g S) * chi S x
          = (ρ ^ S.card * Real.sqrt 3 ^ S.card) * fhat g S * chi S x := by ring
        _ = fhat g S * chi S x := by rw [hcancel, one_mul]
    simp_rw [hterm]; exact fourier_expansion g x
  have h4 : avg (fun x => g x ^ 4) ≤ avg (fun x => h x ^ 2) ^ 2 := by
    rw [← hnoise]; exact bonami_4_2 m ρ hρsq h
  have hh2 : avg (fun x => h x ^ 2) ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := by
    rw [avg_linear_comb_sq, ← parseval_real, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsq : (Real.sqrt 3 ^ S.card * fhat g S) ^ 2 = (3 : ℝ) ^ S.card * fhat g S ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    by_cases hle : S.card ≤ D
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (sq_nonneg _)
    · push Not at hle; rw [hdeg S hle, zero_pow (by norm_num), mul_zero, mul_zero]
  calc Real.sqrt (avg (fun x => g x ^ 4))
      ≤ Real.sqrt (avg (fun x => h x ^ 2) ^ 2) := Real.sqrt_le_sqrt h4
    _ = avg (fun x => h x ^ 2) := Real.sqrt_sq (avg_nonneg fun _ => sq_nonneg _)
    _ ≤ (3 : ℝ) ^ D * avg (fun x => g x ^ 2) := hh2

private def wt {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => y i = true)).card

private def isMid (m w : ℕ) : Prop := m ≤ 4 * w ∧ 4 * w ≤ 3 * m

private def isTail (m w : ℕ) : Prop := 4 * w < m ∨ 3 * m < 4 * w

private instance (m w : ℕ) : Decidable (isMid m w) := by unfold isMid; infer_instance
private instance (m w : ℕ) : Decidable (isTail m w) := by unfold isTail; infer_instance

private lemma not_isMid_iff_isTail (m w : ℕ) : ¬ isMid m w ↔ isTail m w := by
  unfold isMid isTail; omega

private lemma sum_sgn_eq_sub_two_wt {m : ℕ} (y : Fin m → Bool) :
    ∑ i : Fin m, sgn (y i) = (m : ℝ) - 2 * (wt y : ℝ) := by
  have h1 : ∀ i : Fin m, sgn (y i) = 1 - 2 * (if y i = true then (1 : ℝ) else 0) := fun i => by
    cases y i <;> (simp [sgn]; try norm_num)
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp [wt]

private lemma cosh_half_le_exp_eighth :
    (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 ≤ Real.exp (1 / 8 : ℝ) := by
  have he_lt : Real.exp 1 < 2.7225 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.6896 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hhalf_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by nlinarith [hhalf_sq, he_lt, hhalf_pos]
  have hhalf_gt : (1.64 : ℝ) < Real.exp (1 / 2 : ℝ) := by nlinarith [hhalf_sq, he_gt, hhalf_pos]
  have hneg_lt : Real.exp (-(1 / 2 : ℝ)) < 0.61 := by
    rw [Real.exp_neg, inv_lt_comm₀ hhalf_pos (by norm_num)]; linarith
  have hsum_lt : (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 < 1.13 := by linarith
  have he8_pow : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h113_pow : (1.13 : ℝ) ^ 8 < Real.exp (1 / 8 : ℝ) ^ 8 := by
    rw [he8_pow]; norm_num at *; linarith
  have h113_lt : (1.13 : ℝ) < Real.exp (1 / 8 : ℝ) := by
    by_contra hle; push Not at hle
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 8; linarith
  linarith

private lemma avg_exp_sum_sgn {m : ℕ} (t : ℝ) :
    avg (fun y : Fin m → Bool => Real.exp (t * ∑ i : Fin m, sgn (y i))) =
      ((Real.exp t + Real.exp (-t)) / 2) ^ m := by
  unfold avg
  have hprod : ∀ y : Fin m → Bool,
      Real.exp (t * ∑ i : Fin m, sgn (y i)) = ∏ i : Fin m, Real.exp (t * sgn (y i)) := fun y => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => Real.exp (t * sgn b))]
  have hinner : ∑ b : Bool, Real.exp (t * sgn b) = Real.exp t + Real.exp (-t) := by
    simp [sgn, add_comm]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]

private lemma hoeffding_tail_prob_le (m : ℕ) :
    avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(m : ℝ) / 8) := by
  have hpt : ∀ y : Fin m → Bool,
      Real.exp ((m : ℝ) / 4) * (if isTail m (wt y) then (1 : ℝ) else 0) ≤
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin m, sgn (y i)) +
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, sgn (y i)) := by
    intro y; split_ifs with ht
    · rw [mul_one, sum_sgn_eq_sub_two_wt]
      rcases ht with hlow | hhigh
      · have hlow_r : (4 : ℝ) * (wt y : ℝ) < (m : ℝ) := by exact_mod_cast hlow
        have h1 : Real.exp ((m : ℝ) / 4) ≤ Real.exp ((1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ)))]
      · have hhigh_r : (3 : ℝ) * (m : ℝ) < (4 : ℝ) * (wt y : ℝ) := by exact_mod_cast hhigh
        have h1 : Real.exp ((m : ℝ) / 4) ≤ Real.exp (-(1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos ((1 / 2 : ℝ) * ((m : ℝ) - 2 * (wt y : ℝ)))]
    · rw [mul_zero]; positivity
  have havg := avg_mono hpt
  rw [avg_const_mul, avg_add, avg_exp_sum_sgn (1 / 2 : ℝ), avg_exp_sum_sgn (-(1 / 2 : ℝ))] at havg
  have hsym : (Real.exp (-(1 / 2 : ℝ)) + Real.exp (-(-(1 / 2 : ℝ)))) / 2 =
      (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 := by rw [neg_neg, add_comm]
  rw [hsym] at havg
  have hpow : ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2) ^ m ≤ Real.exp ((m : ℝ) / 8) := by
    calc ((Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2) ^ m
        ≤ Real.exp (1 / 8 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) cosh_half_le_exp_eighth m
      _ = Real.exp ((m : ℝ) * (1 / 8 : ℝ)) := (Real.exp_nat_mul (1 / 8 : ℝ) m).symm
      _ = Real.exp ((m : ℝ) / 8) := by ring_nf
  have hle : Real.exp ((m : ℝ) / 4) *
      avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0) ≤
      2 * Real.exp ((m : ℝ) / 8) := by linarith
  have hpos : 0 < Real.exp ((m : ℝ) / 4) := Real.exp_pos _
  rw [← le_div_iff₀' hpos] at hle
  calc avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)
      ≤ 2 * Real.exp ((m : ℝ) / 8) / Real.exp ((m : ℝ) / 4) := hle
    _ = 2 * (Real.exp ((m : ℝ) / 8) / Real.exp ((m : ℝ) / 4)) := by ring
    _ = 2 * Real.exp (-(m : ℝ) / 8) := by rw [← Real.exp_sub]; congr 2; ring

private lemma card_wt_eq (m w : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Bool => wt y = w)).card = Nat.choose m w := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun y => Finset.univ.filter (fun i : Fin m => y i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun y => by funext i; cases hy : y i <;> simp [hy]
      right_inv := fun S => by ext i; simp }
  have h1 : (Finset.univ.filter (fun y : Fin m → Bool => wt y = w)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard w).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro S hS; rw [Finset.mem_powersetCard] at hS
      refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      change (e (e.symm S)).card = w; rw [e.apply_symm_apply]; exact hS.2
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_wt_except_eq {m : ℕ} (p₀ : Fin m) (u : ℕ) :
    (Finset.univ.filter (fun y : Fin m → Bool =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u)).card =
      2 * Nat.choose (m - 1) u := by
  let e : (Fin m → Bool) ≃ (Bool × Finset {q : Fin m // q ≠ p₀}) :=
    { toFun := fun y => (y p₀, Finset.univ.filter (fun q : {q : Fin m // q ≠ p₀} => y q.1 = true))
      invFun := fun ⟨b, S⟩ q => if hq : q = p₀ then b else decide (⟨q, hq⟩ ∈ S)
      left_inv := fun y => by
        funext q; by_cases hq : q = p₀
        · subst hq; simp
        · simp only [hq, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; cases y q <;> rfl
      right_inv := fun ⟨b, S⟩ => by ext <;> [simp; (rename_i q; simp [q.2])] }
  have hcard_eq : ∀ y : Fin m → Bool,
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = (e y).2.card := by
    intro y
    refine Finset.card_bij (fun q hq => ⟨q, Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1⟩) ?_ ?_ ?_
    · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val h
    · intro q hq; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩
  have hbij : (Finset.univ.filter (fun y : Fin m → Bool =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u)).card =
      ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.univ : Finset {q : Fin m // q ≠ p₀}).powersetCard u)).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy; rw [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨Finset.mem_univ _, Finset.subset_univ _, (hcard_eq y).symm.trans (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro p hp; rw [Finset.mem_product, Finset.mem_powersetCard] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [hcard_eq, e.apply_symm_apply]; exact hp.2.2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard,
    Finset.card_univ]
  have hc : Fintype.card {q : Fin m // q ≠ p₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

private lemma add_one_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.choose]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
      have h1 := ih k; have h2 := ih (k + 1)
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      nlinarith

private lemma choose_mul_sub_eq (m u : ℕ) (hu : u < m) :
    (m - u) * Nat.choose m u = m * Nat.choose (m - 1) u := by
  cases m with
  | zero => omega
  | succ m' =>
    have hu' : u ≤ m' := Nat.lt_succ_iff.mp hu
    have h1 := add_one_mul_choose_succ m' (m' - u)
    have h3 : Nat.choose m' (m' - u) = Nat.choose m' u := Nat.choose_symm hu'
    have h4 : m' - u + 1 = m' + 1 - u := by omega
    have h5 : Nat.choose (m' + 1) (m' - u + 1) = Nat.choose (m' + 1) u := by
      rw [h4]; exact Nat.choose_symm (by omega)
    rw [h3, h5, h4] at h1; simpa using h1

private lemma choose_mid_le_four_left {m u : ℕ} (hu : u < m) (hmid : isMid m u) :
    Nat.choose m u ≤ 4 * Nat.choose (m - 1) u := by
  have hmul := choose_mul_sub_eq m u hu
  have h1 : m ≤ 4 * (m - u) := by unfold isMid at hmid; omega
  have h2 : (m - u) * Nat.choose m u ≤ (m - u) * (4 * Nat.choose (m - 1) u) := by
    calc (m - u) * Nat.choose m u = m * Nat.choose (m - 1) u := hmul
      _ ≤ (4 * (m - u)) * Nat.choose (m - 1) u := Nat.mul_le_mul_right _ h1
      _ = (m - u) * (4 * Nat.choose (m - 1) u) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private lemma choose_mid_le_four_right {m u : ℕ} (hu : u < m) (hmid : isMid m (u + 1)) :
    Nat.choose m (u + 1) ≤ 4 * Nat.choose (m - 1) u := by
  cases m with
  | zero => omega
  | succ m' =>
    have hmul := add_one_mul_choose_succ m' u
    have h1 : m' + 1 ≤ 4 * (u + 1) := by unfold isMid at hmid; omega
    have h2 : (u + 1) * Nat.choose (m' + 1) (u + 1) ≤ (u + 1) * (4 * Nat.choose m' u) := by
      calc (u + 1) * Nat.choose (m' + 1) (u + 1) = (m' + 1) * Nat.choose m' u := hmul
        _ ≤ (4 * (u + 1)) * Nat.choose m' u := Nat.mul_le_mul_right _ h1
        _ = (u + 1) * (4 * Nat.choose m' u) := by ring
    simpa using Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos u)

private lemma exists_perm_of_wt_except {m : ℕ} (p p₀ : Fin m) (y y' : Fin m → Bool)
    (heq : ((Finset.univ.erase p).filter (fun q => y q = true)).card =
      ((Finset.univ.erase p₀).filter (fun q => y' q = true)).card) :
    ∃ τ : Equiv.Perm (Fin m), τ p = p₀ ∧ ∀ q : Fin m, q ≠ p → y' (τ q) = y q := by
  let T₁ := (Finset.univ.erase p).filter (fun q => y q = true)
  let T₂ := (Finset.univ.erase p₀).filter (fun q => y' q = true)
  let F₁ := (Finset.univ.erase p).filter (fun q => y q = false)
  let F₂ := (Finset.univ.erase p₀).filter (fun q => y' q = false)
  have hF : F₁.card = F₂.card := by
    have h1 : T₁.card + F₁.card = (Finset.univ.erase p).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; cases h : y q <;> simp [T₁, F₁, h]
      · rw [Finset.disjoint_left]; intro q h1 h2; simp [T₁, F₁] at h1 h2; rw [h1.2] at h2; cases h2.2
    have h2 : T₂.card + F₂.card = (Finset.univ.erase p₀).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; cases h : y' q <;> simp [T₂, F₂, h]
      · rw [Finset.disjoint_left]; intro q h1 h2; simp [T₂, F₂] at h1 h2; rw [h1.2] at h2; cases h2.2
    have he1 : (Finset.univ.erase p).card = (Finset.univ.erase p₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_erase_of_mem (Finset.mem_univ p₀)]
    have hT : T₁.card = T₂.card := heq; omega
  let cls₁ : Fin m → Fin 3 := fun q => if q = p then 0 else if y q = true then 1 else 2
  let cls₂ : Fin m → Fin 3 := fun q => if q = p₀ then 0 else if y' q = true then 1 else 2
  have hcard : ∀ c : Fin 3,
      Fintype.card {q : Fin m // cls₁ q = c} = Fintype.card {q : Fin m // cls₂ q = c} := by
    intro c; rw [Fintype.card_subtype, Fintype.card_subtype]; fin_cases c
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 0)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 0)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 0) = {p} := by
        ext q; by_cases h : q = p <;> simp [cls₁, h]; split_ifs <;> decide
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 0) = {p₀} := by
        ext q; by_cases h : q = p₀ <;> simp [cls₂, h]; split_ifs <;> decide
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 1)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 1)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 1) = T₁ := by
        ext q; by_cases h : q = p <;> [simp [cls₁, T₁, h]; (cases hy : y q <;> simp [cls₁, T₁, h, hy])]
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 1) = T₂ := by
        ext q; by_cases h : q = p₀ <;> [simp [cls₂, T₂, h]; (cases hy : y' q <;> simp [cls₂, T₂, h, hy])]
      rw [h1, h2, heq]
    · change (Finset.univ.filter (fun q : Fin m => cls₁ q = 2)).card =
          (Finset.univ.filter (fun q : Fin m => cls₂ q = 2)).card
      have h1 : Finset.univ.filter (fun q : Fin m => cls₁ q = 2) = F₁ := by
        ext q; by_cases h : q = p <;> [simp [cls₁, F₁, h]; (cases hy : y q <;> simp [cls₁, F₁, h, hy])]
      have h2 : Finset.univ.filter (fun q : Fin m => cls₂ q = 2) = F₂ := by
        ext q; by_cases h : q = p₀ <;> [simp [cls₂, F₂, h]; (cases hy : y' q <;> simp [cls₂, F₂, h, hy])]
      rw [h1, h2, hF]
  let e := Equiv.sigmaCongrRight fun c : Fin 3 => Fintype.equivOfCardEq (hcard c)
  let τ : Equiv.Perm (Fin m) :=
    ((Equiv.sigmaFiberEquiv cls₁).symm.trans e).trans (Equiv.sigmaFiberEquiv cls₂)
  have hcls : ∀ q : Fin m, cls₂ (τ q) = cls₁ q := by
    intro q
    have hmem : cls₂ (τ q) = (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).1 :=
      (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).2.2
    have hfst : (e ((Equiv.sigmaFiberEquiv cls₁).symm q)).1 = cls₁ q := by
      simp [e, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  refine ⟨τ, ?_, ?_⟩
  · have hp := hcls p; simp only [cls₁, ↓reduceIte] at hp; by_contra hne
    simp only [cls₂, hne, ↓reduceIte] at hp; split_ifs at hp <;> exact absurd hp (by decide)
  · intro q hq; have hq' := hcls q
    have hτne : τ q ≠ p₀ := by
      intro h0; rw [h0] at hq'; simp only [cls₂, ↓reduceIte, cls₁, hq] at hq'
      split_ifs at hq' <;> exact absurd hq' (by decide)
    simp only [cls₁, cls₂, hq, hτne, ↓reduceIte] at hq'
    cases hy : y q <;> cases hy' : y' (τ q) <;> simp_all

private lemma exists_vec_wt_except {m : ℕ} (p₀ : Fin m) {u : ℕ} (hu : u < m) :
    ∃ y : Fin m → Bool, ((Finset.univ.erase p₀).filter (fun q => y q = true)).card = u := by
  have hle : u ≤ (Finset.univ.erase p₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨fun q => decide (q ∈ S), ?_⟩
  have hfilt : (Finset.univ.erase p₀).filter (fun q => decide (q ∈ S) = true) = S := by
    ext q; simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  rw [hfilt, hScard]

private lemma middle_union_prob_le_four_cube {m : ℕ} (hm : 0 < m)
    (v : Fin m → (Fin m → Bool) → ℝ) (T : ℝ)
    (hsym : ∀ (p q : Fin m) (y y' : Fin m → Bool),
      ((Finset.univ.erase p).filter (fun r => y r = true)).card =
      ((Finset.univ.erase q).filter (fun r => y' r = true)).card →
      v p y = v q y') :
    let p₀ : Fin m := ⟨0, hm⟩
    avg (fun y : Fin m → Bool =>
        if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      4 * avg (fun y : Fin m → Bool => if T < |v p₀ y| then (1 : ℝ) else 0) := by
  intro p₀
  have hA : ∀ u : ℕ, ∃ val : ℝ, u < m →
      ∀ (p : Fin m) (y : Fin m → Bool),
        ((Finset.univ.erase p).filter (fun q => y q = true)).card = u → v p y = val := by
    intro u; by_cases hu : u < m
    · obtain ⟨y₀, hy₀⟩ := exists_vec_wt_except p₀ hu
      exact ⟨v p₀ y₀, fun _ p y hy => hsym p p₀ y y₀ (hy.trans hy₀.symm)⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose A hA using hA
  have hval_false : ∀ (y : Fin m → Bool) (p : Fin m), y p = false → wt y < m ∧ v p y = A (wt y) := by
    intro y p hp
    have hnot : p ∉ Finset.univ.filter (fun q : Fin m => y q = true) := by simp [hp]
    have hlt : wt y < m := by
      have hss : Finset.univ.filter (fun q : Fin m => y q = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.subset_univ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ p)⟩
      simpa [wt] using Finset.card_lt_card hss
    have heq : (Finset.univ.erase p).filter (fun q => y q = true) =
        Finset.univ.filter (fun q => y q = true) := by
      ext q
      by_cases hqp : q = p
      · subst hqp; simp [hp]
      · simp [hqp]
    exact ⟨hlt, hA (wt y) hlt p y (by rw [heq]; rfl)⟩
  have hval_true : ∀ (y : Fin m → Bool) (p : Fin m), y p = true →
      0 < wt y ∧ wt y - 1 < m ∧ v p y = A (wt y - 1) := by
    intro y p hp
    have hmem : p ∈ Finset.univ.filter (fun q : Fin m => y q = true) := by simp [hp]
    have hpos : 0 < wt y := Finset.card_pos.mpr ⟨p, hmem⟩
    have hle : wt y ≤ m := by
      calc wt y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    have hlt : wt y - 1 < m := by omega
    have heq : ((Finset.univ.erase p).filter (fun q => y q = true)).card = wt y - 1 := by
      have hfilt : (Finset.univ.erase p).filter (fun q => y q = true) =
          (Finset.univ.filter (fun q => y q = true)).erase p := by ext q; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem hmem]; rfl
    exact ⟨hpos, hlt, hA (wt y - 1) hlt p y heq⟩
  unfold avg; rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpt : ∀ y : Fin m → Bool,
      (if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      (if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) +
      (if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) := by
    intro y; by_cases h1 : isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y|
    · rw [if_pos h1]; by_cases h2 : isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)|
      · rw [if_pos h2]
        have h3 : (0 : ℝ) ≤ if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · rw [if_neg h2, zero_add]
        by_cases h3 : isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)|
        · rw [if_pos h3]
        · exfalso; rcases h1 with ⟨hmid, p, hp⟩; cases hyp : y p
          · obtain ⟨hlt, hvp⟩ := hval_false y p hyp; rw [hvp] at hp; exact h2 ⟨hmid, hlt, hp⟩
          · obtain ⟨hpos, _, hvp⟩ := hval_true y p hyp; rw [hvp] at hp; exact h3 ⟨hmid, hpos, hp⟩
    · rw [if_neg h1]
      have h2 : (0 : ℝ) ≤ if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then 1 else 0 := by
        split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  have hsum_le :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ ∃ p : Fin m, T < |v p y| then (1 : ℝ) else 0) ≤
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) +
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun y _ => hpt y
  have hwt_mem : ∀ y : Fin m → Bool, wt y ∈ Finset.range (m + 1) := by
    intro y; rw [Finset.mem_range]
    have hle : wt y ≤ m := by
      calc wt y ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
    omega
  have hsum1 :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m, if isMid m u ∧ T < |A u| then (Nat.choose m u : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := wt)
      (fun y _ => hwt_mem y), Finset.sum_range_succ]
    have hlast : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = m),
          if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := Finset.mem_range.mp hu
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u),
          if isMid m (wt y) ∧ wt y < m ∧ T < |A (wt y)| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u),
          if isMid m u ∧ T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]; simp [hum]
    rw [hcongr, Finset.sum_const, card_wt_eq, nsmul_eq_mul]; split_ifs <;> ring
  have hsum2 :
      (∑ y : Fin m → Bool, if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m, if isMid m (u + 1) ∧ T < |A u| then (Nat.choose m (u + 1) : ℝ) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := wt)
      (fun y _ => hwt_mem y), Finset.sum_range_succ']
    have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = 0),
          if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u + 1),
          if isMid m (wt y) ∧ 0 < wt y ∧ T < |A (wt y - 1)| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wt y = u + 1),
          if isMid m (u + 1) ∧ T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]; simp
    rw [hcongr, Finset.sum_const, card_wt_eq, nsmul_eq_mul]; split_ifs <;> ring
  have hrhs_eq :
      4 * (∑ y : Fin m → Bool, if T < |v p₀ y| then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.range m, if T < |A u| then (8 : ℝ) * (Nat.choose (m - 1) u : ℝ) else 0 := by
    let wtEx : (Fin m → Bool) → ℕ := fun y =>
      ((Finset.univ.erase p₀).filter (fun q => y q = true)).card
    have hmem : ∀ y : Fin m → Bool, wtEx y ∈ Finset.range m := by
      intro y; rw [Finset.mem_range]
      have hle : wtEx y ≤ (Finset.univ.erase p₀).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range m) (g := wtEx) (fun y _ => hmem y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := Finset.mem_range.mp hu
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => wtEx y = u),
          if T < |v p₀ y| then (1 : ℝ) else 0) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Bool => wtEx y = u),
          if T < |A u| then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => by rw [hA u hum p₀ y (Finset.mem_filter.mp hy).2]
    rw [hcongr, Finset.sum_const, card_wt_except_eq p₀ u, nsmul_eq_mul]; push_cast; split_ifs <;> ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib] at hsum_le; rw [hrhs_eq]
  refine le_trans hsum_le (Finset.sum_le_sum fun u hu => ?_)
  have hum : u < m := Finset.mem_range.mp hu
  by_cases hAu : T < |A u|
  · rw [if_pos hAu]
    have h1 : (if isMid m u ∧ T < |A u| then (Nat.choose m u : ℝ) else 0) ≤
        4 * (Nat.choose (m - 1) u : ℝ) := by
      split_ifs with h
      · exact_mod_cast choose_mid_le_four_left hum h.1
      · positivity
    have h2 : (if isMid m (u + 1) ∧ T < |A u| then (Nat.choose m (u + 1) : ℝ) else 0) ≤
        4 * (Nat.choose (m - 1) u : ℝ) := by
      split_ifs with h
      · exact_mod_cast choose_mid_le_four_right hum h.1
      · positivity
    linarith
  · simp [hAu]

private lemma choose_le_exp_mul_div_pow (m d : ℕ) (hd : 1 ≤ d) :
    (Nat.choose m d : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := by
  have hdesc_eq : (m.descFactorial d : ℝ) = (d.factorial : ℝ) * (Nat.choose m d : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m d
  have hdesc_le : (m.descFactorial d : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow m d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hch_le : (Nat.choose m d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]; linarith
  have hexp_ge : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
    have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), (d : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (d : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    exact le_trans hterm hsum
  have hrew : (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d =
      Real.exp (d : ℝ) * ((m : ℝ) ^ d / (d : ℝ) ^ d) := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc]
  rw [hrew]
  calc (Nat.choose m d : ℝ) ≤ (m : ℝ) ^ d / (d.factorial : ℝ) := hch_le
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * ((m : ℝ) ^ d / (d : ℝ) ^ d) := by
        have hdp : (d : ℝ) ^ d ≠ 0 := by positivity
        field_simp [hdp, ne_of_gt hfac_pos]
    _ ≤ Real.exp (d : ℝ) * ((m : ℝ) ^ d / (d : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hexp_ge (by positivity)

private lemma tail_decay_factor_le {m r : ℕ} (hr : 7 ≤ r) (hm : 2 ^ r ≤ m) :
    (3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) ≤
      (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r := by
  have hlog3 : Real.log 3 ≤ 6 / 5 := by
    have he6 : (3 : ℝ) ^ 5 < Real.exp 6 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow; norm_num at hpow ⊢; linarith
    have hlog := Real.log_lt_log (by positivity) he6
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  have h2r_ge : (128 : ℝ) ≤ (2 : ℝ) ^ r := by
    have hnat : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have : (128 : ℕ) ≤ 2 ^ r := by simpa using hnat
    exact_mod_cast this
  have h3_le : (3 : ℝ) ^ (m / 2 ^ r) ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) := by
    have hdiv : ((m / 2 ^ r : ℕ) : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self m (2 ^ r)
    calc (3 : ℝ) ^ (m / 2 ^ r)
        = Real.exp (Real.log ((3 : ℝ) ^ (m / 2 ^ r))) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (((m / 2 ^ r : ℕ) : ℝ) * Real.log 3) := by rw [Real.log_pow]
      _ ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by norm_num)))
  have hexp_comb :
      Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * Real.exp (-(m : ℝ) / 16) ≤
        Real.exp (-((2 : ℝ) ^ r / 20)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hcoef : (Real.log 3) / (2 : ℝ) ^ r ≤ (6 / 5 : ℝ) / 128 :=
      le_trans (div_le_div_of_nonneg_right hlog3 (by positivity))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2r_ge)
    have hm_r : (2 : ℝ) ^ r ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : ((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3 = (m : ℝ) * (Real.log 3 / (2 : ℝ) ^ r) := by ring
    rw [hstep]; nlinarith
  have hlin : ∀ k : ℕ, 7 ≤ k → (64 / 10 : ℝ) + ((k - 7 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 20 := by
    intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h1 : (2 : ℝ) ^ (7 + (j + 1)) / 20 = 2 * ((2 : ℝ) ^ (7 + j) / 20) := by
        rw [← add_assoc, pow_succ]; ring
      have h2 : (7 + (j + 1) - 7 : ℕ) = (7 + j - 7 : ℕ) + 1 := by omega
      rw [h1, h2]; push_cast; linarith [ih (by omega)]
  have hbase : Real.sqrt 2 * Real.exp (-(64 / 10 : ℝ)) ≤ (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ 7 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he6 : (387 : ℝ) < Real.exp 6 := by
      have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow; norm_num at hpow ⊢; linarith
    have he04 : (14 / 10 : ℝ) ≤ Real.exp (4 / 10 : ℝ) := by linarith [Real.add_one_le_exp (4 / 10 : ℝ)]
    have he64 : (400 : ℝ) ≤ Real.exp (64 / 10 : ℝ) := by
      have hsplit : Real.exp (64 / 10 : ℝ) = Real.exp 6 * Real.exp (4 / 10 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]; nlinarith
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpow7 : Real.sqrt 2 * Real.sqrt 2 ^ 7 = 16 := by
      calc Real.sqrt 2 * Real.sqrt 2 ^ 7 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
        _ = 2 ^ 4 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 16 := by norm_num
    rw [Real.exp_neg, div_pow, one_pow, mul_inv_le_iff₀ (Real.exp_pos _)]
    calc Real.sqrt 2
        = (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * (25 * (Real.sqrt 2 * Real.sqrt 2 ^ 7)) := by
          field_simp [ne_of_gt hsq2_pos]
      _ = (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * 400 := by rw [hpow7]; ring
      _ ≤ (1 / 25 : ℝ) * (1 / Real.sqrt 2 ^ 7) * Real.exp (64 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left he64 (by positivity)
  have hstep_exp : Real.exp (-((r - 7 : ℕ) : ℝ)) ≤ (1 / Real.sqrt 2) ^ (r - 7) := by
    have he_ge : Real.sqrt 2 ≤ Real.exp 1 := by
      have hsq2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) he_ge
    calc Real.exp (-((r - 7 : ℕ) : ℝ))
        = Real.exp (-1 : ℝ) ^ (r - 7) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / Real.sqrt 2) ^ (r - 7) := pow_le_pow_left₀ (by positivity) hinv (r - 7)
  have hsplit_r : (1 / Real.sqrt 2) ^ r = (1 / Real.sqrt 2) ^ 7 * (1 / Real.sqrt 2) ^ (r - 7) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  calc (3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))
      ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_right h3_le (by positivity)
    _ = Real.sqrt 2 * (Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * Real.log 3) * Real.exp (-(m : ℝ) / 16)) := by ring
    _ ≤ Real.sqrt 2 * Real.exp (-((2 : ℝ) ^ r / 20)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ ≤ Real.sqrt 2 * Real.exp (-((64 / 10 : ℝ) + ((r - 7 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hlin r hr))) (by positivity)
    _ = (Real.sqrt 2 * Real.exp (-(64 / 10 : ℝ))) * Real.exp (-((r - 7 : ℕ) : ℝ)) := by
        rw [neg_add, Real.exp_add]; ring
    _ ≤ ((1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ 7) * (1 / Real.sqrt 2) ^ (r - 7) :=
        mul_le_mul hbase hstep_exp (by positivity) (by positivity)
    _ = (1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r := by rw [hsplit_r]; ring

private lemma geom_arith_sum_le (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (K : ℕ) :
    ∑ j ∈ Finset.range K, (a + b * (j : ℝ)) * q ^ j ≤
      a / (1 - q) + b * q / (1 - q) ^ 2 := by
  have h1q : 1 - q ≠ 0 := by linarith
  have hexact : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, (a + b * (j : ℝ)) * q ^ j =
        (a / (1 - q) + b * q / (1 - q) ^ 2) -
        ((a + b * (m : ℝ)) / (1 - q) + b * q / (1 - q) ^ 2) * q ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [pow_succ]; field_simp [h1q]; ring
  rw [hexact K]
  have hrem : 0 ≤ ((a + b * (K : ℝ)) / (1 - q) + b * q / (1 - q) ^ 2) * q ^ K := by
    have h1q_pos : 0 < 1 - q := by linarith
    positivity
  linarith

private lemma fourier_eq_of_perm_gen {n : ℕ} {f : (Fin n → Bool) → Bool}
    {σ : Equiv.Perm (Fin n)} (hinv : ∀ x, f (x ∘ σ.symm) = f x)
    {S₁ S₂ : Finset (Fin n)} (hS : ∀ i, σ i ∈ S₂ ↔ i ∈ S₁) :
    fourier f S₂ = fourier f S₁ := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun x => x ∘ σ
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hf : f (e x) = f x := hinv x
  have hprod : ∏ j ∈ S₂, sgn (e x j) = ∏ i ∈ S₁, sgn (x i) := by
    symm
    refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi; exact (hS i).mpr hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj; exact ⟨σ.symm j, (hS (σ.symm j)).mp (by simpa using hj), by simp⟩
    · intro i _; simp [e]
  rw [hf, hprod]

/-! ### Part 2: Upgraded Universal Block Within-Orbit FEI (`W_inner ≤ 20 · I`) -/

private def degB {n M : ℕ} (blk : Fin n → Fin M) (b : Fin M) (S : Finset (Fin n)) : ℕ :=
  (S.filter (fun i => blk i = b)).card

private def blockSet {n M : ℕ} (blk : Fin n → Fin M) (b : Fin M) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => blk i = b)

private def inShell (m r d : ℕ) : Prop :=
  1 ≤ d ∧ d < m ∧ 2 ^ r * d ≤ m ∧ m < 2 ^ (r + 1) * d

private instance (m r d : ℕ) : Decidable (inShell m r d) := by unfold inShell; infer_instance

private noncomputable def shellCr (r : ℕ) : ℝ :=
  1 + ((r : ℝ) + 1) * Real.log 2

private noncomputable def shellMrTail (r : ℕ) : ℝ :=
  (201 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r

private lemma shellCr_pos (r : ℕ) : 0 < shellCr r := by
  unfold shellCr; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity

private lemma shellMrTail_pos (r : ℕ) : 0 < shellMrTail r := by
  unfold shellMrTail; have := shellCr_pos r; positivity

private lemma log_choose_le_shellCr_mul {m r d : ℕ} (hs : inShell m r d) :
    Real.log (Nat.choose m d : ℝ) ≤ shellCr r * (d : ℝ) := by
  obtain ⟨hd1, hdm, _, hhi⟩ := hs
  have hch_pos : (0 : ℝ) < (Nat.choose m d : ℝ) := by exact_mod_cast Nat.choose_pos (le_of_lt hdm)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hm_div : (m : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    rw [div_le_iff₀ hd_pos]; exact_mod_cast le_of_lt hhi
  have hpow_le : (Nat.choose m d : ℝ) ≤ (Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d := by
    calc (Nat.choose m d : ℝ)
        ≤ (Real.exp 1 * (m : ℝ) / (d : ℝ)) ^ d := choose_le_exp_mul_div_pow m d hd1
      _ = (Real.exp 1 * ((m : ℝ) / (d : ℝ))) ^ d := by ring_nf
      _ ≤ (Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm_div (by positivity)) d
  calc Real.log (Nat.choose m d : ℝ)
      ≤ Real.log ((Real.exp 1 * (2 : ℝ) ^ (r + 1)) ^ d) := Real.log_le_log hch_pos hpow_le
    _ = (d : ℝ) * Real.log (Real.exp 1 * (2 : ℝ) ^ (r + 1)) := Real.log_pow _ d
    _ = (d : ℝ) * (Real.log (Real.exp 1) + Real.log ((2 : ℝ) ^ (r + 1))) := by
        rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity)]
    _ = shellCr r * (d : ℝ) := by unfold shellCr; rw [Real.log_exp, Real.log_pow]; push_cast; ring

private lemma exists_unique_shell {n m d : ℕ} (hm : m ≤ n) (hd1 : 1 ≤ d) (hdm : d < m) :
    ∃ r ∈ Finset.range (n + 1), inShell m r d ∧
      ∀ r' ∈ Finset.range (n + 1), inShell m r' d → r' = r := by
  let r := Nat.log 2 (m / d)
  have hq_pos : 0 < m / d := Nat.div_pos (le_of_lt hdm) (by omega)
  have h2r_le_q : 2 ^ r ≤ m / d := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hq_lt : m / d < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m / d)
  have hlo : 2 ^ r * d ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h2r_le_q
  have hhi : m < 2 ^ (r + 1) * d := by
    have h1 := Nat.div_add_mod m d; have h2 : m % d < d := Nat.mod_lt m (by omega)
    have h4 : (m / d + 1) * d ≤ 2 ^ (r + 1) * d := Nat.mul_le_mul_right d hq_lt
    nlinarith
  have hr_lt : r < n + 1 := by
    have hpow_gt : r < 2 ^ r := Nat.lt_two_pow_self
    have h2r_le_m : 2 ^ r ≤ m := le_trans (by nlinarith : 2 ^ r ≤ 2 ^ r * d) hlo
    omega
  refine ⟨r, Finset.mem_range.mpr hr_lt, ⟨hd1, hdm, hlo, hhi⟩, ?_⟩
  intro r' _ hr'; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : 2 ^ (r' + 1) * d ≤ 2 ^ r * d :=
      Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num) hlt)
    linarith [hr'.2.2.2]
  · have hmul : 2 ^ (r + 1) * d ≤ 2 ^ r' * d :=
      Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num) hgt)
    linarith [hr'.2.2.1]

private lemma block_shell_l1_bound_tail {n M : ℕ} (blk : Fin n → Fin M)
    (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x)
    (b : Fin M) (r : ℕ) (hr7 : 7 ≤ r) (T : ℝ) (hT : 0 < T) :
    let B := blockSet blk b
    let m := B.card
    let shellSets := Finset.univ.filter (fun S : Finset (Fin n) => inShell m r (degB blk b S))
    let coeff : Finset (Fin n) → ℝ := fun S =>
      if S ∈ shellSets then fourier f S * Real.log (Nat.choose m (degB blk b S) : ℝ) else 0
    let a : Fin n → (Fin n → Bool) → ℝ := fun j x =>
      ∑ S ∈ shellSets.filter (fun S => j ∈ S),
        (coeff S / (degB blk b S : ℝ)) * chi (S.erase j) x
    let g : (Fin n → Bool) → ℝ := fun x => ∑ j ∈ B, sgn (x j) * phiClip T (a j x)
    let W : ℝ := ∑ S ∈ shellSets, fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)
    avg (fun x => |g x|) ≤ (shellMrTail r / T) * W := by
  intro B m shellSets coeff a g W
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun S hS =>
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt (Finset.mem_filter.mp hS).2.2.1)))
  by_cases hm2r : 2 ^ r ≤ m
  · have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hm2r
    have hsum_a_sq : ∑ j ∈ B, avg (fun x => a j x ^ 2) ≤ shellCr r * W := by
      have ha_l2 : ∀ j ∈ B, avg (fun x => a j x ^ 2) =
          ∑ S ∈ shellSets.filter (fun S => j ∈ S), (coeff S / (degB blk b S : ℝ)) ^ 2 := by
        intro j _
        let c_j : Finset (Fin n) → ℝ := fun U =>
          if j ∉ U ∧ insert j U ∈ shellSets then coeff (insert j U) / (degB blk b (insert j U) : ℝ)
          else 0
        have ha_eq : ∀ x, a j x = ∑ U : Finset (Fin n), c_j U * chi U x := by
          intro x; dsimp only [a, c_j]; simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]; symm
          refine Finset.sum_bij (fun U _ => insert j U) ?_ ?_ ?_ ?_
          · intro U hU; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).2.2, Finset.mem_insert_self j U⟩
          · intro U₁ hU₁ U₂ hU₂ heq
            have h1 := (Finset.mem_filter.mp hU₁).2.1; have h2 := (Finset.mem_filter.mp hU₂).2.1
            ext i; have hi := Finset.ext_iff.mp heq i
            by_cases hij : i = j
            · subst hij; simp [h1, h2]
            · simpa [Finset.mem_insert, hij] using hi
          · intro S hS; have h := Finset.mem_filter.mp hS
            exact ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S,
              by rw [Finset.insert_erase h.2]; exact h.1⟩, Finset.insert_erase h.2⟩
          · intro U hU; rw [Finset.erase_insert (Finset.mem_filter.mp hU).2.1]
        simp_rw [ha_eq]; rw [avg_linear_comb_sq]; symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
          (fun U : Finset (Fin n) => j ∉ U ∧ insert j U ∈ shellSets)))]
        · refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
          · intro S hS; have h := Finset.mem_filter.mp hS
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S,
              by rw [Finset.insert_erase h.2]; exact h.1⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
          · intro U hU; have h := (Finset.mem_filter.mp hU).2
            exact ⟨insert j U, Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩,
              Finset.erase_insert h.1⟩
          · intro S hS; have h := Finset.mem_filter.mp hS
            have hcond : j ∉ S.erase j ∧ insert j (S.erase j) ∈ shellSets :=
              ⟨Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩
            dsimp only [c_j]; rw [if_pos hcond, Finset.insert_erase h.2]
        · intro U _ hnot
          have : ¬ (j ∉ U ∧ insert j U ∈ shellSets) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [c_j]; rw [if_neg this, zero_pow (by norm_num)]
      calc ∑ j ∈ B, avg (fun x => a j x ^ 2)
          = ∑ j ∈ B, ∑ S ∈ shellSets, if j ∈ S then (coeff S / (degB blk b S : ℝ)) ^ 2 else 0 :=
            Finset.sum_congr rfl fun j hj => by rw [ha_l2 j hj, Finset.sum_filter]
        _ = ∑ S ∈ shellSets, ∑ j ∈ B, if j ∈ S then (coeff S / (degB blk b S : ℝ)) ^ 2 else 0 := Finset.sum_comm
        _ = ∑ S ∈ shellSets, (degB blk b S : ℝ) * (coeff S / (degB blk b S : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (B.filter (fun j => j ∈ S)).card = degB blk b S := by
              unfold degB; congr 1; ext i; simp [B, blockSet, and_comm]
            rw [hcard]
        _ ≤ ∑ S ∈ shellSets, shellCr r * (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hs := (Finset.mem_filter.mp hS).2
            have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by exact_mod_cast hs.1
            have hlog_le := log_choose_le_shellCr_mul hs
            have hlog_nn : 0 ≤ Real.log (Nat.choose m (degB blk b S) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hs.2.1))
            have hrew : (degB blk b S : ℝ) * (coeff S / (degB blk b S : ℝ)) ^ 2 =
                fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ) *
                  (Real.log (Nat.choose m (degB blk b S) : ℝ) / (degB blk b S : ℝ)) := by
              dsimp only [coeff]; rw [if_pos hS]; field_simp [ne_of_gt hd_pos]
            rw [hrew]
            have hdiv_le : Real.log (Nat.choose m (degB blk b S) : ℝ) / (degB blk b S : ℝ) ≤ shellCr r :=
              (div_le_iff₀ hd_pos).mpr hlog_le
            calc _ ≤ fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ) * shellCr r :=
                  mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (sq_nonneg _) hlog_nn)
              _ = _ := by ring
        _ = shellCr r * W := by rw [← Finset.mul_sum]
    let Bc := Finset.univ \ B
    let m' := Bc.card
    let eB : Fin m ≃ {i : Fin n // i ∈ B} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    let eBc : Fin m' ≃ {i : Fin n // i ∈ Bc} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    let eSplit : Fin m ⊕ Fin m' ≃ Fin n :=
      { toFun := Sum.elim (fun p => (eB p : Fin n)) (fun q => (eBc q : Fin n))
        invFun := fun i =>
          if hi : i ∈ B then Sum.inl (eB.symm ⟨i, hi⟩)
          else Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        left_inv := fun s => by
          cases s with
          | inl p => simp [(eB p).2]
          | inr q => have hnot : (eBc q : Fin n) ∉ B := (Finset.mem_sdiff.mp (eBc q).2).2; simp [hnot]
        right_inv := fun i => by by_cases hi : i ∈ B <;> simp [hi] }
    let eCube : ((Fin m → Bool) × (Fin m' → Bool)) ≃ (Fin n → Bool) :=
      { toFun := fun p i => Sum.elim p.1 p.2 (eSplit.symm i)
        invFun := fun x => (fun p => x (eSplit (Sum.inl p)), fun q => x (eSplit (Sum.inr q)))
        left_inv := fun ⟨y, z⟩ => by ext p <;> simp
        right_inv := fun x => by
          funext i; dsimp only; cases hs : eSplit.symm i with
          | inl p => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply]
          | inr q => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply] }
    have hmm' : m + m' = n := by
      have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff : Disjoint B Bc)
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    have havg_split : ∀ F : (Fin n → Bool) → ℝ,
        avg F = avg (fun z : Fin m' → Bool => avg (fun y : Fin m → Bool => F (eCube (y, z)))) := by
      intro F; unfold avg
      rw [← Equiv.sum_comp eCube F, Fintype.sum_prod_type_right, ← Finset.sum_div, div_div, ← pow_add, hmm']
    let wtB : (Fin n → Bool) → ℕ := fun x => (B.filter (fun i => x i = true)).card
    have hwtB_cube : ∀ y z, wtB (eCube (y, z)) = wt y := by
      intro y z; dsimp only [wtB, wt]; symm
      refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
      · intro p hp
        have heq : eCube (y, z) (eB p : Fin n) = y p := by
          change Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))) = y p; simp
        exact Finset.mem_filter.mpr ⟨(eB p).2, heq.trans (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
      · intro i hi; obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
        refine ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have heq : eCube (y, z) i = y (eB.symm ⟨i, hiB⟩) := by
          change Sum.elim y z (eSplit.symm i) = y (eB.symm ⟨i, hiB⟩); simp [eSplit, hiB]
        exact heq.symm.trans hit
    have ha_indep : ∀ j ∈ B, ∀ x c, a j (Function.update x j c) = a j x := by
      intro j _ x c; dsimp only [a]; exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep]
    have ha_curl : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ x, discDeriv j (a i) x = discDeriv i (a j) x := by
      intro i _ j _ hij x; dsimp only [a]; rw [discDeriv_sum, discDeriv_sum]
      have h1 : ∀ S ∈ shellSets.filter (fun S => i ∈ S),
          discDeriv j (fun y => (coeff S / (degB blk b S : ℝ)) * chi (S.erase i) y) x =
          if j ∈ S then (coeff S / (degB blk b S : ℝ)) * chi ((S.erase i).erase j) x else 0 := by
        intro S _; rw [discDeriv_const_mul, discDeriv_chi]
        have hmem : j ∈ S.erase i ↔ j ∈ S := Finset.mem_erase.trans (and_iff_right hij.symm)
        by_cases hj : j ∈ S
        · rw [if_pos (hmem.mpr hj), if_pos hj]
        · rw [if_neg (fun h => hj (hmem.mp h)), if_neg hj, mul_zero]
      have h2 : ∀ S ∈ shellSets.filter (fun S => j ∈ S),
          discDeriv i (fun y => (coeff S / (degB blk b S : ℝ)) * chi (S.erase j) y) x =
          if i ∈ S then (coeff S / (degB blk b S : ℝ)) * chi ((S.erase j).erase i) x else 0 := by
        intro S _; rw [discDeriv_const_mul, discDeriv_chi]
        have hmem : i ∈ S.erase j ↔ i ∈ S := Finset.mem_erase.trans (and_iff_right hij)
        by_cases hi : i ∈ S
        · rw [if_pos (hmem.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hmem.mp h)), if_neg hi, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun S _ => by rw [Finset.erase_right_comm]
      ext S; dsimp only [shellSets]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), coeff S * chi S x
    have hψ_eq : ∀ x, ∑ j ∈ B, sgn (x j) * a j x = ψ x := by
      intro x; dsimp only [a, ψ]; simp_rw [Finset.mul_sum]
      have h1 : ∀ j ∈ B,
          ∑ S ∈ shellSets.filter (fun S => j ∈ S),
            sgn (x j) * ((coeff S / (degB blk b S : ℝ)) * chi (S.erase j) x) =
          ∑ S ∈ shellSets, if j ∈ S then (coeff S / (degB blk b S : ℝ)) * chi S x else 0 := by
        intro j _; rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hchi : sgn (x j) * chi (S.erase j) x = chi S x := by
          unfold chi; exact Finset.mul_prod_erase S (fun i => sgn (x i)) (Finset.mem_filter.mp hS).2
        calc _ = (coeff S / (degB blk b S : ℝ)) * (sgn (x j) * chi (S.erase j) x) := by ring
          _ = _ := by rw [hchi]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ S ∈ shellSets, ∑ j ∈ B, (if j ∈ S then (coeff S / (degB blk b S : ℝ)) * chi S x else 0) =
          ∑ S ∈ shellSets, coeff S * chi S x := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (B.filter (fun j => j ∈ S)).card = degB blk b S := by
          unfold degB; congr 1; ext i; simp [B, blockSet, and_comm]
        have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2.1
        rw [hcard]; field_simp [ne_of_gt hd_pos]
      rw [h2]; exact Finset.sum_subset (Finset.subset_univ shellSets) fun S _ hnot => by
        dsimp only [coeff]; rw [if_neg hnot, zero_mul]
    have hg_l2 : avg (fun x => g x ^ 2) ≤ shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W := by
      have hcontr : avg (fun x => g x ^ 2) ≤ avg (fun x => ψ x ^ 2) := by
        have h := nonlinear_hodge_l2_contraction B a T (le_of_lt hT) ha_indep ha_curl
        simpa only [hψ_eq] using h
      have hψ_l2 : avg (fun x => ψ x ^ 2) ≤ shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W := by
        rw [avg_linear_comb_sq, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ shellSets)]
        · refine Finset.sum_le_sum fun S hS => ?_
          have hs := (Finset.mem_filter.mp hS).2
          have hlog_le := log_choose_le_shellCr_mul hs
          have hlog_nn : 0 ≤ Real.log (Nat.choose m (degB blk b S) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hs.2.1))
          have hd_le : (degB blk b S : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
            rw [le_div_iff₀ (by positivity)]
            have : degB blk b S * 2 ^ r ≤ m := by linarith [hs.2.2.1]
            exact_mod_cast this
          have hlog_cap : Real.log (Nat.choose m (degB blk b S) : ℝ) ≤
              shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) :=
            le_trans hlog_le (mul_le_mul_of_nonneg_left hd_le (le_of_lt (shellCr_pos r)))
          dsimp only [coeff]; rw [if_pos hS]
          calc (fourier f S * Real.log (Nat.choose m (degB blk b S) : ℝ)) ^ 2
              = (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) *
                  Real.log (Nat.choose m (degB blk b S) : ℝ) := by ring
            _ ≤ (fourier f S ^ 2 * Real.log (Nat.choose m (degB blk b S) : ℝ)) *
                  (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r)) :=
                mul_le_mul_of_nonneg_left hlog_cap (mul_nonneg (sq_nonneg _) hlog_nn)
            _ = _ := by ring
        · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_pow (by norm_num)]
      exact le_trans hcontr hψ_l2
    have ha_perm_eq : ∀ (σ : Equiv.Perm (Fin n)) (j j' : Fin n) (x x' : Fin n → Bool),
        (∀ i, blk (σ i) = blk i) → σ j = j' → (∀ i, i ≠ j → x' (σ i) = x i) → a j x = a j' x' := by
      intro σ j j' x x' hblk hσj hxx'; dsimp only [a]
      have hdeg_map : ∀ S : Finset (Fin n), degB blk b (S.map σ.toEmbedding) = degB blk b S := by
        intro S; dsimp only [degB]; symm
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hiS, rfl⟩, (hblk i).trans hib⟩
        · intro i₁ _ i₂ _ h; exact σ.injective h
        · intro i hi; obtain ⟨hiM, hib⟩ := Finset.mem_filter.mp hi
          rcases Finset.mem_map.mp hiM with ⟨i₀, hi₀S, rfl⟩
          exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, (hblk i₀).symm.trans hib⟩, rfl⟩
      refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS; obtain ⟨hsh, hjS⟩ := Finset.mem_filter.mp hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_map.mpr ⟨j, hjS, hσj⟩⟩
        rw [hdeg_map]; exact (Finset.mem_filter.mp hsh).2
      · intro S₁ _ S₂ _ heq; ext i; have hi := Finset.ext_iff.mp heq (σ i)
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi
        constructor
        · intro h; rcases hi.mp ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
        · intro h; rcases hi.mpr ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
      · intro S' hS'; obtain ⟨hsh', hj'S'⟩ := Finset.mem_filter.mp hS'
        let S := S'.map σ.symm.toEmbedding
        have hSmap : S.map σ.toEmbedding = S' := by ext i; simp [S]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, hSmap⟩
        · rw [← hdeg_map S, hSmap]; exact (Finset.mem_filter.mp hsh').2
        · refine Finset.mem_map.mpr ⟨j', hj'S', ?_⟩; simp [← hσj]
      · intro S hS; obtain ⟨hsh, _⟩ := Finset.mem_filter.mp hS
        have hshM : S.map σ.toEmbedding ∈ shellSets := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hdeg_map]; exact (Finset.mem_filter.mp hsh).2
        have hblk_symm : ∀ i, blk (σ.symm i) = blk i := fun i => by
          have h := hblk (σ.symm i); simpa using h.symm
        have hf_eq : fourier f (S.map σ.toEmbedding) = fourier f S :=
          fourier_eq_of_perm_gen (hsym σ.symm hblk_symm) fun i => by simp
        have hchi_eq : chi (S.erase j) x = chi ((S.map σ.toEmbedding).erase j') x' := by
          unfold chi; refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
          · intro i hi; obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
            exact Finset.mem_erase.mpr ⟨fun h => hne (σ.injective (h.trans hσj.symm)),
              Finset.mem_map.mpr ⟨i, hiS, rfl⟩⟩
          · intro i₁ _ i₂ _ h; exact σ.injective h
          · intro i' hi'; obtain ⟨hne', hi'M⟩ := Finset.mem_erase.mp hi'
            rcases Finset.mem_map.mp hi'M with ⟨i, hiS, rfl⟩
            exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hne' (h ▸ hσj), hiS⟩, rfl⟩
          · intro i hi; rw [hxx' i (Finset.ne_of_mem_erase hi)]
        dsimp only [coeff]; rw [if_pos hsh, if_pos hshM, hdeg_map, hf_eq, hchi_eq]
    let p₀ : Fin m := ⟨0, hm_pos⟩
    let j₀ : Fin n := (eB p₀ : Fin n)
    have hj₀B : j₀ ∈ B := (eB p₀).2
    have hsym_avg : ∀ j ∈ B, avg (fun x => a j x ^ 2) = avg (fun x => a j₀ x ^ 2) ∧
        avg (fun x => a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) =
        avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
      intro j hj; let σ := Equiv.swap j j₀
      have hblkσ : ∀ i, blk (σ i) = blk i := by
        intro i; have hjb := (Finset.mem_filter.mp hj).2; have hj₀b := (Finset.mem_filter.mp hj₀B).2
        by_cases h1 : i = j
        · subst h1; simp [σ, hjb, hj₀b]
        · by_cases h2 : i = j₀
          · subst h2; simp [σ, hjb, hj₀b]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hwtσ : ∀ x, wtB (x ∘ σ) = wtB x := by
        intro x; dsimp only [wtB]; refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hblkσ i).trans (Finset.mem_filter.mp hiB).2⟩, hit⟩
        · intro i₁ _ i₂ _ h; exact σ.injective h
        · intro i hi; obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
          refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hblkσ i).trans (Finset.mem_filter.mp hiB).2⟩, by simpa [σ] using hit⟩, by simp [σ]⟩
      let eSwap : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x => x ∘ σ
          invFun := fun x => x ∘ σ
          left_inv := fun x => by funext i; simp [σ]
          right_inv := fun x => by funext i; simp [σ] }
      have ha_eq : ∀ x, a j (x ∘ σ) = a j₀ x := fun x =>
        ha_perm_eq σ j j₀ (x ∘ σ) x hblkσ (Equiv.swap_apply_left j j₀) fun _ _ => rfl
      constructor
      · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
        exact Finset.sum_congr rfl fun x _ => by change a j (x ∘ σ) ^ 2 = a j₀ x ^ 2; rw [ha_eq x]
      · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
        exact Finset.sum_congr rfl fun x _ => by
          change a j (x ∘ σ) ^ 2 * (if isTail m (wtB (x ∘ σ)) then (1 : ℝ) else 0) =
            a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)
          rw [ha_eq x, hwtσ x]
    have hm_a0_sq : (m : ℝ) * avg (fun x => a j₀ x ^ 2) ≤ shellCr r * W := by
      have hsum_eq : ∑ j ∈ B, avg (fun x => a j x ^ 2) = (m : ℝ) * avg (fun x => a j₀ x ^ 2) := by
        calc _ = ∑ _j ∈ B, avg (fun x => a j₀ x ^ 2) := Finset.sum_congr rfl fun j hj => (hsym_avg j hj).1
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hmid_prob :
        avg (fun x => if isMid m (wtB x) ∧ ∃ j ∈ B, T < |a j x| then (1 : ℝ) else 0) ≤
          4 * avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) := by
      rw [havg_split, havg_split, ← avg_const_mul]; refine avg_mono fun z => ?_
      have hrew : (fun y : Fin m → Bool =>
          if isMid m (wtB (eCube (y, z))) ∧ ∃ j ∈ B, T < |a j (eCube (y, z))| then (1 : ℝ) else 0) =
          fun y : Fin m → Bool =>
            if isMid m (wt y) ∧ ∃ p : Fin m, T < |a (eB p : Fin n) (eCube (y, z))| then (1 : ℝ) else 0 := by
        funext y; rw [hwtB_cube y z]
        have hex : (∃ j ∈ B, T < |a j (eCube (y, z))|) ↔
            ∃ p : Fin m, T < |a (eB p : Fin n) (eCube (y, z))| :=
          ⟨fun ⟨j, hjB, hj⟩ => ⟨eB.symm ⟨j, hjB⟩, by simpa using hj⟩,
           fun ⟨p, hp⟩ => ⟨(eB p : Fin n), (eB p).2, hp⟩⟩
        simp [hex]
      rw [hrew]
      refine middle_union_prob_le_four_cube hm_pos (fun p y => a (eB p : Fin n) (eCube (y, z))) T ?_
      intro p q y y' hwt_eq; obtain ⟨τ, hτpq, hτy⟩ := exists_perm_of_wt_except p q y y' hwt_eq
      let σ : Equiv.Perm (Fin n) :=
        (eSplit.symm.trans (Equiv.sumCongr τ (Equiv.refl (Fin m')))).trans eSplit
      have hblkσ : ∀ i, blk (σ i) = blk i := by
        intro i; by_cases hi : i ∈ B
        · have h1 : σ i = (eB (τ (eB.symm ⟨i, hi⟩)) : Fin n) := by simp [σ, eSplit, hi]
          rw [h1]; exact ((Finset.mem_filter.mp (eB _).2).2).trans ((Finset.mem_filter.mp hi).2).symm
        · have h1 : σ i = i := by simp [σ, eSplit, hi]
          rw [h1]
      have hσj : σ (eB p : Fin n) = (eB q : Fin n) := by
        have hp : (eB p : Fin n) ∈ B := (eB p).2; simp [σ, eSplit, hp, hτpq]
      have hxx' : ∀ i, i ≠ (eB p : Fin n) → eCube (y', z) (σ i) = eCube (y, z) i := by
        intro i hi; by_cases hiB : i ∈ B
        · let p' := eB.symm ⟨i, hiB⟩
          have hp'ne : p' ≠ p := fun h => hi (by
            have := congrArg (fun u => (eB u : Fin n)) h; simpa [p'] using this)
          change Sum.elim y' z (eSplit.symm (σ i)) = Sum.elim y z (eSplit.symm i)
          rw [show eSplit.symm (σ i) = Sum.inl (τ p') by simp [σ, eSplit, hiB, p'],
            show eSplit.symm i = Sum.inl p' by simp [eSplit, hiB, p']]; exact hτy p' hp'ne
        · change Sum.elim y' z (eSplit.symm (σ i)) = Sum.elim y z (eSplit.symm i)
          rw [show σ i = i by simp [σ, eSplit, hiB],
            show eSplit.symm i = Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩⟩) by
              simp [eSplit, hiB]]
          rfl
      exact ha_perm_eq σ (eB p : Fin n) (eB q : Fin n) (eCube (y, z)) (eCube (y', z)) hblkσ hσj hxx'
    have hmid_bound :
        avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) ≤
          (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := by
      let ev : (Fin n → Bool) → ℝ := fun x =>
        if isMid m (wtB x) ∧ ∃ j ∈ B, T < |a j x| then (1 : ℝ) else 0
      have hpt : ∀ x, |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0) = |g x| * ev x := by
        intro x; by_cases hm_x : isMid m (wtB x)
        · by_cases hex : ∃ j ∈ B, T < |a j x|
          · simp [ev, hm_x, hex]
          · push Not at hex
            have hg0 : g x = 0 := Finset.sum_eq_zero fun j hj => by
              have hphi0 : phiClip T (a j x) = 0 := by
                by_contra hne; exact not_lt.mpr (hex j hj) (lt_abs_of_phiClip_ne_zero (le_of_lt hT) hne)
              rw [hphi0, mul_zero]
            simp [ev, hm_x, hg0]
        · simp [ev, hm_x]
      simp_rw [hpt]
      have hcs := avg_mul_le_sqrt (fun x => |g x|) ev
      have hev_sq : (fun x => ev x ^ 2) = ev := by funext x; dsimp only [ev]; split_ifs <;> norm_num
      have hg_abs_sq : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := by funext x; exact sq_abs (g x)
      rw [hg_abs_sq, hev_sq] at hcs
      have hmarkov : avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) ≤
          avg (fun x => a j₀ x ^ 2) / T ^ 2 := by
        rw [← show avg (fun x => (1 / T ^ 2) * a j₀ x ^ 2) = avg (fun x => a j₀ x ^ 2) / T ^ 2 by
          rw [avg_const_mul, one_div_mul_eq_div]]
        refine avg_mono fun x => ?_
        split_ifs with hlt
        · rw [one_div_mul_eq_div, one_le_div (by positivity)]
          exact sq_le_sq.mpr (by rw [abs_of_pos hT]; exact le_of_lt hlt)
        · positivity
      have hev_le : avg ev ≤ 4 * shellCr r * W / ((m : ℝ) * T ^ 2) := by
        have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have ha0_le : avg (fun x => a j₀ x ^ 2) ≤ shellCr r * W / (m : ℝ) :=
          (le_div_iff₀' hm_r_pos).mpr hm_a0_sq
        calc avg ev ≤ 4 * avg (fun x => if T < |a j₀ x| then (1 : ℝ) else 0) := hmid_prob
          _ ≤ 4 * (avg (fun x => a j₀ x ^ 2) / T ^ 2) := mul_le_mul_of_nonneg_left hmarkov (by norm_num)
          _ ≤ 4 * ((shellCr r * W / (m : ℝ)) / T ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha0_le (by positivity)) (by norm_num)
          _ = 4 * shellCr r * W / ((m : ℝ) * T ^ 2) := by ring
      have hcr_nn : 0 ≤ shellCr r := le_of_lt (shellCr_pos r)
      have hprod_eq :
          (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) * (4 * shellCr r * W / ((m : ℝ) * T ^ 2)) =
          (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T * W) ^ 2 := by
        have hm_r_ne : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
        have hsq2_pow : ((1 / Real.sqrt 2) ^ r) ^ 2 = 1 / (2 : ℝ) ^ r := by
          rw [← pow_mul, mul_comm r 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div_pow]
        calc _ = 4 * shellCr r ^ 2 * W ^ 2 * (1 / (2 : ℝ) ^ r) / T ^ 2 := by field_simp [hm_r_ne, ne_of_gt hT]
          _ = 4 * shellCr r ^ 2 * W ^ 2 * ((1 / Real.sqrt 2) ^ r) ^ 2 / T ^ 2 := by rw [hsq2_pow]
          _ = _ := by ring
      calc avg (fun x => |g x| * ev x)
          ≤ Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg ev) := hcs
        _ ≤ Real.sqrt (shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
            Real.sqrt (4 * shellCr r * W / ((m : ℝ) * T ^ 2)) :=
            mul_le_mul (Real.sqrt_le_sqrt hg_l2) (Real.sqrt_le_sqrt hev_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((shellCr r * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
              (4 * shellCr r * W / ((m : ℝ) * T ^ 2))) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((2 * shellCr r * (1 / Real.sqrt 2) ^ r / T * W) ^ 2) := by rw [hprod_eq]
        _ = (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := Real.sqrt_sq (by positivity)
    have htail_bound :
        avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
          ((1 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := by
      have hstep1 :
          avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
          ((m : ℝ) / (4 * T)) *
            avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
        have hpt : ∀ x,
            |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0) ≤
            ∑ j ∈ B, (1 / (4 * T)) * (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
          intro x
          have hind_nn : (0 : ℝ) ≤ if isTail m (wtB x) then 1 else 0 := by split_ifs <;> norm_num
          have hg_le : |g x| ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
            calc |g x| ≤ ∑ j ∈ B, |sgn (x j) * phiClip T (a j x)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j ∈ B, |phiClip T (a j x)| :=
                  Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_sgn, one_mul]
              _ ≤ ∑ j ∈ B, a j x ^ 2 / (4 * T) :=
                  Finset.sum_le_sum fun j _ => abs_phiClip_le_sq_div hT (a j x)
          calc |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)
              ≤ (∑ j ∈ B, a j x ^ 2 / (4 * T)) * (if isTail m (wtB x) then (1 : ℝ) else 0) :=
                mul_le_mul_of_nonneg_right hg_le hind_nn
            _ = ∑ j ∈ B, (1 / (4 * T)) * (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        calc avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
            ≤ avg (fun x => ∑ j ∈ B, (1 / (4 * T)) *
                (a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0))) := avg_mono hpt
          _ = (1 / (4 * T)) * ∑ j ∈ B,
                avg (fun x => a j x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
              rw [avg_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => avg_const_mul _ _
          _ = (1 / (4 * T)) * ∑ _j ∈ B,
                avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
              congr 1; exact Finset.sum_congr rfl fun j hj => (hsym_avg j hj).2
          _ = ((m : ℝ) / (4 * T)) *
                avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hslice_deg : ∀ (z : Fin m' → Bool) (U : Finset (Fin m)),
          m / 2 ^ r < U.card → fhat (fun y : Fin m → Bool => a j₀ (eCube (y, z))) U = 0 := by
        intro z U hU
        have hchi_split : ∀ (S : Finset (Fin n)) (y : Fin m → Bool),
            chi S (eCube (y, z)) =
              chi (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)) y *
              chi (Finset.univ.filter (fun q : Fin m' => (eBc q : Fin n) ∈ S)) z := by
          intro S y
          have hdisj : Disjoint (S ∩ B) (S ∩ Bc) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
          have hun : (S ∩ B) ∪ (S ∩ Bc) = S := by ext i; by_cases hi : i ∈ B <;> simp [Bc, hi]
          unfold chi; conv_lhs => rw [← hun]
          rw [Finset.prod_union hdisj]; congr 1
          · symm; refine Finset.prod_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_ ?_
            · intro p hp; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eB p).2⟩
            · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
            · intro i hi; obtain ⟨hiS, hiB⟩ := Finset.mem_inter.mp hi
              exact ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
            · intro p _; change sgn (y p) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inl p)))); simp
          · symm; refine Finset.prod_bij (fun q _ => (eBc q : Fin n)) ?_ ?_ ?_ ?_
            · intro q hq; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hq).2, (eBc q).2⟩
            · intro q₁ _ q₂ _ h; exact eBc.injective (Subtype.ext h)
            · intro i hi; obtain ⟨hiS, hiBc⟩ := Finset.mem_inter.mp hi
              exact ⟨eBc.symm ⟨i, hiBc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
            · intro q _; change sgn (z q) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inr q)))); simp
        unfold fhat
        have hexp : (fun y : Fin m → Bool => a j₀ (eCube (y, z)) * chi U y) =
            fun y : Fin m → Bool =>
              ∑ S ∈ shellSets.filter (fun S => j₀ ∈ S),
                ((coeff S / (degB blk b S : ℝ)) *
                  chi (Finset.univ.filter (fun q : Fin m' => (eBc q : Fin n) ∈ S.erase j₀)) z) *
                (chi (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)) y *
                  chi U y) := by
          funext y; dsimp only [a]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => by rw [hchi_split (S.erase j₀) y]; ring
        rw [hexp, avg_sum]; refine Finset.sum_eq_zero fun S hS => ?_
        rw [avg_const_mul, avg_chi_mul]
        have hsh := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hcard_le : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)).card ≤
            degB blk b S := by
          have h1 : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀)).card ≤
              (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)).card :=
            Finset.card_le_card fun p hp =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).2⟩
          have h2 : (Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S)).card = degB blk b S := by
            dsimp only [degB]; refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
            · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
                (Finset.mem_filter.mp (eB p).2).2⟩
            · intro p₁ _ p₂ _ h; exact eB.injective (Subtype.ext h)
            · intro i hi; obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
              have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib⟩
              exact ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
          omega
        have hd_le_div : degB blk b S ≤ m / 2 ^ r :=
          Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith [hsh.2.2.1])
        have hne : Finset.univ.filter (fun p : Fin m => (eB p : Fin n) ∈ S.erase j₀) ≠ U := by
          intro heq; rw [heq] at hcard_le; omega
        rw [if_neg hne, mul_zero]
      have hstep2 :
          avg (fun x => a j₀ x ^ 2 * (if isTail m (wtB x) then (1 : ℝ) else 0)) ≤
          ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
            avg (fun x => a j₀ x ^ 2) := by
        rw [havg_split, havg_split (fun x => a j₀ x ^ 2), ← avg_const_mul]
        refine avg_mono fun z => ?_
        have hrew : (fun y : Fin m → Bool =>
            a j₀ (eCube (y, z)) ^ 2 * (if isTail m (wtB (eCube (y, z))) then (1 : ℝ) else 0)) =
            fun y : Fin m → Bool =>
              a j₀ (eCube (y, z)) ^ 2 * (if isTail m (wt y) then (1 : ℝ) else 0) := by
          funext y; rw [hwtB_cube y z]
        rw [hrew]
        have hcs := avg_mul_le_sqrt (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 2)
          (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)
        have hpow4 : (fun y : Fin m → Bool => (a j₀ (eCube (y, z)) ^ 2) ^ 2) =
            fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 4 := by funext y; ring
        have hind_sq : (fun y : Fin m → Bool => (if isTail m (wt y) then (1 : ℝ) else 0) ^ 2) =
            fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0 := by
          funext y; split_ifs <;> norm_num
        rw [hpow4, hind_sq] at hcs
        have hbon := bonami_4_2_deg_le (fun y : Fin m → Bool => a j₀ (eCube (y, z))) (hslice_deg z)
        have hhoef : Real.sqrt (avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)) ≤
            Real.sqrt 2 * Real.exp (-(m : ℝ) / 16) := by
          have h1 := Real.sqrt_le_sqrt (hoeffding_tail_prob_le m)
          have hexp_sq : Real.exp (-(m : ℝ) / 8) = Real.exp (-(m : ℝ) / 16) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [hexp_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at h1
          exact h1
        calc avg (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 2 * (if isTail m (wt y) then (1 : ℝ) else 0))
            ≤ Real.sqrt (avg (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 4)) *
              Real.sqrt (avg (fun y : Fin m → Bool => if isTail m (wt y) then (1 : ℝ) else 0)) := hcs
          _ ≤ ((3 : ℝ) ^ (m / 2 ^ r) * avg (fun y : Fin m → Bool => a j₀ (eCube (y, z)) ^ 2)) *
              (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16)) :=
              mul_le_mul hbon hhoef (Real.sqrt_nonneg _)
                (mul_nonneg (by positivity) (avg_nonneg fun _ => sq_nonneg _))
          _ = _ := by ring
      have hdec := tail_decay_factor_le hr7 hm2r
      calc avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
          ≤ ((m : ℝ) / (4 * T)) *
              (((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) *
                avg (fun x => a j₀ x ^ 2)) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
        _ = ((3 : ℝ) ^ (m / 2 ^ r) * (Real.sqrt 2 * Real.exp (-(m : ℝ) / 16))) / (4 * T) *
              ((m : ℝ) * avg (fun x => a j₀ x ^ 2)) := by ring
        _ ≤ ((1 / 25 : ℝ) * (1 / Real.sqrt 2) ^ r) / (4 * T) * (shellCr r * W) :=
            mul_le_mul (div_le_div_of_nonneg_right hdec (by positivity)) hm_a0_sq
              (mul_nonneg (Nat.cast_nonneg m) (avg_nonneg fun _ => sq_nonneg _)) (by positivity)
        _ = ((1 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W := by ring
    have hsplit_g : avg (fun x => |g x|) =
        avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) +
        avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0)) := by
      rw [← avg_add]; refine congrArg avg (funext fun x => ?_)
      by_cases hm_x : isMid m (wtB x)
      · have ht_x : ¬ isTail m (wtB x) := fun h => (not_isMid_iff_isTail m (wtB x)).mpr h hm_x
        simp [hm_x, ht_x]
      · have ht_x : isTail m (wtB x) := (not_isMid_iff_isTail m (wtB x)).mp hm_x
        simp [hm_x, ht_x]
    rw [hsplit_g]; unfold shellMrTail
    calc avg (fun x => |g x| * (if isMid m (wtB x) then (1 : ℝ) else 0)) +
          avg (fun x => |g x| * (if isTail m (wtB x) then (1 : ℝ) else 0))
        ≤ (2 * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W +
          ((1 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T) * W :=
          add_le_add hmid_bound htail_bound
      _ = (201 / 100 : ℝ) * shellCr r * (1 / Real.sqrt 2) ^ r / T * W := by ring
  · have hempty : shellSets = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
      have hs := (Finset.mem_filter.mp hS).2
      have h1 : 2 ^ r * 1 ≤ 2 ^ r * degB blk b S := Nat.mul_le_mul_left _ hs.1
      exact hm2r (le_trans (by simpa using h1) hs.2.2.1)
    have hg0 : ∀ x, g x = 0 := fun x => Finset.sum_eq_zero fun j _ => by
      have ha0 : a j x = 0 := by dsimp only [a]; rw [hempty]; simp
      have hp0 : phiClip T 0 = 0 := by
        unfold phiClip clip; rw [min_eq_right (le_of_lt hT), max_eq_right (by linarith), sub_self]
      rw [ha0, hp0, mul_zero]
    have hW0 : W = 0 := by dsimp only [W]; rw [hempty]; simp
    simp_rw [hg0, abs_zero]; rw [avg_const 0, hW0, mul_zero]

private lemma sum_shellMrTail_ge14_le (n : ℕ) :
    (1 + 14 * Real.log 2) +
      4 * ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 14 ≤ r), shellMrTail r ≤
    20 * Real.log 2 := by
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : (1.414 : ℝ) < Real.sqrt 2 := by nlinarith
  have hsq2_lt : Real.sqrt 2 < 1.415 := by nlinarith
  set q := 1 / Real.sqrt 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one hsq2_pos]; linarith
  have hq14 : q ^ 14 = 1 / 128 := by
    dsimp only [q]; rw [div_pow, one_pow]
    have h14 : Real.sqrt 2 ^ 14 = 128 := by
      calc Real.sqrt 2 ^ 14 = (Real.sqrt 2 ^ 2) ^ 7 := by ring
        _ = 2 ^ 7 := by rw [hsq2_sq]
        _ = 128 := by norm_num
    rw [h14]
  have hsub : (Finset.range (n + 1)).filter (fun r => 14 ≤ r) ⊆
      (Finset.range (n + 1)).image (14 + ·) := by
    intro r hr; obtain ⟨hrn, hr14⟩ := Finset.mem_filter.mp hr
    rw [Finset.mem_range] at hrn
    exact Finset.mem_image.mpr ⟨r - 14, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le :
      ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 14 ≤ r), shellMrTail r ≤
      ((201 / 100 : ℝ) * (1 / 128)) *
        ((1 + 15 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => le_of_lt (shellMrTail_pos r))
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)] at h1
    have hterm : ∀ j : ℕ, shellMrTail (14 + j) =
        ((201 / 100 : ℝ) * (1 / 128)) *
          (((1 + 15 * Real.log 2) + Real.log 2 * (j : ℝ)) * q ^ j) := by
      intro j; unfold shellMrTail shellCr
      have hpow : (1 / Real.sqrt 2) ^ (14 + j) = (1 / 128 : ℝ) * q ^ j := by rw [pow_add, ← hq14]
      rw [hpow]; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum] at h1
    have hga := geom_arith_sum_le (1 + 15 * Real.log 2) (Real.log 2) q
      (by linarith) (by linarith) hq0 hq1 (n + 1)
    have h1mq : 1 / (1 - q) = 2 + Real.sqrt 2 := by
      have h1q : 1 - q ≠ 0 := by linarith
      rw [div_eq_iff h1q]
      dsimp only [q]
      field_simp [ne_of_gt hsq2_pos]
      nlinarith [hsq2_sq]
    have hqmq : q / (1 - q) ^ 2 = 4 + 3 * Real.sqrt 2 := by
      have h1q : 1 - q ≠ 0 := by linarith
      rw [div_eq_iff (pow_ne_zero 2 h1q)]
      have hq_sq : q ^ 2 = 1 / 2 := by dsimp only [q]; rw [div_pow, one_pow, hsq2_sq]
      have hsq2_eq : Real.sqrt 2 = 2 * q := by
        dsimp only [q]; field_simp [ne_of_gt hsq2_pos]; linarith [hsq2_sq]
      rw [hsq2_eq]; nlinarith [hq_sq]
    have hsimp : (1 + 15 * Real.log 2) / (1 - q) + Real.log 2 * q / (1 - q) ^ 2 =
        (1 + 15 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2) := by
      calc _ = (1 + 15 * Real.log 2) * (1 / (1 - q)) + Real.log 2 * (q / (1 - q) ^ 2) := by ring
        _ = _ := by rw [h1mq, hqmq]
    rw [hsimp] at hga
    exact le_trans h1 (mul_le_mul_of_nonneg_left hga (by positivity))
  have hnum : (1 + 15 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2) ≤ 45 := by
    nlinarith
  have htail_le : 4 * ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 14 ≤ r), shellMrTail r ≤ 3 := by
    have h1 : 4 * (((201 / 100 : ℝ) * (1 / 128)) * 45) ≤ 3 := by norm_num
    have h2 : 4 * ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 14 ≤ r), shellMrTail r ≤
        4 * (((201 / 100 : ℝ) * (1 / 128)) *
          ((1 + 15 * Real.log 2) * (2 + Real.sqrt 2) + Real.log 2 * (4 + 3 * Real.sqrt 2))) :=
      mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    nlinarith
  linarith

/-- Upgraded universal block within-orbit FEI (`#85` Thm 4): `W_inner_nat ≤ 20 · ln 2 · I(f)`. -/
private lemma inner_entropy_nat_le_twenty {n M : ℕ} (blk : Fin n → Fin M)
    (f : (Fin n → Bool) → Bool)
    (hsym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x) :
    ∑ b : Fin M, ∑ S : Finset (Fin n),
      fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ≤
    20 * Real.log 2 * totalInfluence f := by
  let shellSets : Fin M → ℕ → Finset (Finset (Fin n)) := fun b r =>
    Finset.univ.filter (fun S : Finset (Fin n) => inShell (blockSet blk b).card r (degB blk b S))
  let W : Fin M → ℕ → ℝ := fun b r =>
    ∑ S ∈ shellSets b r,
      fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)
  have hW_sum :
      (∑ b : Fin M, ∑ S : Finset (Fin n),
        fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) =
      ∑ b : Fin M, ∑ r ∈ Finset.range (n + 1), W b r := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) (shellSets b) := by
      intro r₁ hr₁ r₂ hr₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      have hs1 := (Finset.mem_filter.mp h1).2; have hs2 := (Finset.mem_filter.mp h2).2
      have hm_le : (blockSet blk b).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      obtain ⟨_, _, _, huniq⟩ := exists_unique_shell hm_le hs1.1 hs1.2.1
      exact hne ((huniq r₁ hr₁ hs1).trans (huniq r₂ hr₂ hs2).symm)
    rw [← Finset.sum_biUnion hdisj]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
    have hdeg_le : degB blk b S ≤ (blockSet blk b).card :=
      Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    by_cases h0 : degB blk b S = 0
    · rw [h0, Nat.choose_zero_right, Nat.cast_one, Real.log_one, mul_zero]
    · by_cases hm : degB blk b S = (blockSet blk b).card
      · rw [hm, Nat.choose_self, Nat.cast_one, Real.log_one, mul_zero]
      · exfalso
        have hm_le : (blockSet blk b).card ≤ n := by
          calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        obtain ⟨r, hr_mem, hr_sh, _⟩ := exists_unique_shell (d := degB blk b S) hm_le (by omega) (by omega)
        exact hnot (Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_sh⟩⟩)
  -- Head shells `r < 14`: 1-line linearity!
  have hhead_le :
      ∑ b : Fin M, ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 14), W b r ≤
      (1 + 14 * Real.log 2) * totalInfluence f := by
    have hblk_head : ∀ b : Fin M,
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 14), W b r ≤
        (1 + 14 * Real.log 2) * ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 := by
      intro b
      have hdisj : Set.PairwiseDisjoint
          (↑((Finset.range (n + 1)).filter (fun r => r < 14)) : Set ℕ) (shellSets b) := by
        intro r₁ hr₁ r₂ hr₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
        have hs1 := (Finset.mem_filter.mp h1).2; have hs2 := (Finset.mem_filter.mp h2).2
        have hm_le : (blockSet blk b).card ≤ n := by
          calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        obtain ⟨_, _, _, huniq⟩ := exists_unique_shell hm_le hs1.1 hs1.2.1
        exact hne ((huniq r₁ (Finset.mem_filter.mp hr₁).1 hs1).trans
          (huniq r₂ (Finset.mem_filter.mp hr₂).1 hs2).symm)
      have hpt : ∀ r ∈ (Finset.range (n + 1)).filter (fun r => r < 14),
          W b r ≤ ∑ S ∈ shellSets b r, (1 + 14 * Real.log 2) * ((degB blk b S : ℝ) * fourier f S ^ 2) := by
        intro r hr
        have hr13 : r + 1 ≤ 14 := by have := (Finset.mem_filter.mp hr).2; omega
        have hcr_le : shellCr r ≤ 1 + 14 * Real.log 2 := by
          unfold shellCr
          have h1 : ((r : ℝ) + 1) ≤ 14 := by exact_mod_cast hr13
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        refine Finset.sum_le_sum fun S hS => ?_
        have hlog_le := log_choose_le_shellCr_mul (Finset.mem_filter.mp hS).2
        have hd_nn : (0 : ℝ) ≤ (degB blk b S : ℝ) := Nat.cast_nonneg _
        have hstep : Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) ≤
            (1 + 14 * Real.log 2) * (degB blk b S : ℝ) :=
          le_trans hlog_le (mul_le_mul_of_nonneg_right hcr_le hd_nn)
        calc fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)
            ≤ fourier f S ^ 2 * ((1 + 14 * Real.log 2) * (degB blk b S : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
          _ = (1 + 14 * Real.log 2) * ((degB blk b S : ℝ) * fourier f S ^ 2) := by ring
      calc ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 14), W b r
          ≤ ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 14),
              ∑ S ∈ shellSets b r, (1 + 14 * Real.log 2) * ((degB blk b S : ℝ) * fourier f S ^ 2) :=
            Finset.sum_le_sum hpt
        _ = ∑ S ∈ ((Finset.range (n + 1)).filter (fun r => r < 14)).biUnion (shellSets b),
              (1 + 14 * Real.log 2) * ((degB blk b S : ℝ) * fourier f S ^ 2) :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ S : Finset (Fin n), (1 + 14 * Real.log 2) * ((degB blk b S : ℝ) * fourier f S ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
                (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        _ = (1 + 14 * Real.log 2) * ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 := by
            rw [← Finset.mul_sum]
    have hIB_sum : ∑ b : Fin M, ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 =
        totalInfluence f := by
      rw [Finset.sum_comm]; unfold totalInfluence
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul]; congr 1
      have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin M)))
        (f := blk) (fun _ _ => Finset.mem_univ _)
      exact_mod_cast h1.symm
    calc _ ≤ ∑ b : Fin M, (1 + 14 * Real.log 2) * ∑ S : Finset (Fin n), (degB blk b S : ℝ) * fourier f S ^ 2 :=
          Finset.sum_le_sum fun b _ => hblk_head b
      _ = (1 + 14 * Real.log 2) * totalInfluence f := by rw [← Finset.mul_sum, hIB_sum]
  -- Tail shells `14 ≤ r`: clipped-Hodge dyadic decay!
  set tailR := (Finset.range (n + 1)).filter (fun r => 14 ≤ r)
  set W_tail : ℝ := ∑ b : Fin M, ∑ r ∈ tailR, W b r
  have htail_le : W_tail ≤ (4 * ∑ r ∈ tailR, shellMrTail r) * totalInfluence f := by
    let T : ℕ → ℝ := fun r => 2 * shellMrTail r
    have hT_pos : ∀ r, 0 < T r := fun r => mul_pos (by norm_num) (shellMrTail_pos r)
    let coeff : Fin M → ℕ → Finset (Fin n) → ℝ := fun b r S =>
      if S ∈ shellSets b r then
        fourier f S * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)
      else 0
    let a : Fin M → ℕ → Fin n → (Fin n → Bool) → ℝ := fun b r j x =>
      ∑ S ∈ (shellSets b r).filter (fun S => j ∈ S),
        (coeff b r S / (degB blk b S : ℝ)) * chi (S.erase j) x
    let g : Fin M → ℕ → (Fin n → Bool) → ℝ := fun b r x =>
      ∑ j ∈ blockSet blk b, sgn (x j) * phiClip (T r) (a b r j x)
    have hW_decomp : ∀ b r,
        W b r = avg (fun x => sgn (f x) * g b r x) +
          ∑ j ∈ blockSet blk b, avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) := by
      intro b r
      let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), coeff b r S * chi S x
      have hW_ip : W b r = avg (fun x => sgn (f x) * ψ x) := by
        have hcomm : (fun x => sgn (f x) * ψ x) = fun x => ψ x * sgn (f x) := by funext x; ring
        rw [hcomm, avg_linear_comb_mul]; dsimp only [W]
        rw [← Finset.sum_subset (Finset.subset_univ (shellSets b r))]
        · refine Finset.sum_congr rfl fun S hS => by
            dsimp only [coeff]; rw [if_pos hS, ← fourier_eq_fhat_sgn]; ring
        · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_mul]
      have hψ_split : ∀ x, ψ x = g b r x + ∑ j ∈ blockSet blk b, sgn (x j) * clip (T r) (a b r j x) := by
        intro x
        have hsum_a : ∑ j ∈ blockSet blk b, sgn (x j) * a b r j x = ψ x := by
          dsimp only [a, ψ]; simp_rw [Finset.mul_sum]
          have h1 : ∀ j ∈ blockSet blk b,
              ∑ S ∈ (shellSets b r).filter (fun S => j ∈ S),
                sgn (x j) * ((coeff b r S / (degB blk b S : ℝ)) * chi (S.erase j) x) =
              ∑ S ∈ shellSets b r, if j ∈ S then (coeff b r S / (degB blk b S : ℝ)) * chi S x else 0 := by
            intro j _; rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hchi : sgn (x j) * chi (S.erase j) x = chi S x := by
              unfold chi; exact Finset.mul_prod_erase S (fun i => sgn (x i)) (Finset.mem_filter.mp hS).2
            calc _ = (coeff b r S / (degB blk b S : ℝ)) * (sgn (x j) * chi (S.erase j) x) := by ring
              _ = _ := by rw [hchi]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          have h2 : ∑ S ∈ shellSets b r,
                ∑ j ∈ blockSet blk b, (if j ∈ S then (coeff b r S / (degB blk b S : ℝ)) * chi S x else 0) =
              ∑ S ∈ shellSets b r, coeff b r S * chi S x := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((blockSet blk b).filter (fun j => j ∈ S)).card = degB blk b S := by
              unfold degB; congr 1; ext i; simp [blockSet, and_comm]
            have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2.1
            rw [hcard]; field_simp [ne_of_gt hd_pos]
          rw [h2]; exact Finset.sum_subset (Finset.subset_univ (shellSets b r)) fun S _ hnot => by
            dsimp only [coeff]; rw [if_neg hnot, zero_mul]
        rw [← hsum_a]; dsimp only [g]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by unfold phiClip; ring
      rw [hW_ip]
      have hmul : (fun x => sgn (f x) * ψ x) =
          fun x => sgn (f x) * g b r x +
            ∑ j ∈ blockSet blk b, sgn (f x) * (sgn (x j) * clip (T r) (a b r j x)) := by
        funext x; rw [hψ_split x, mul_add]; congr 1; exact Finset.mul_sum _ _ _
      rw [hmul, avg_add, avg_sum]
    have hG_bound : ∑ b : Fin M, ∑ r ∈ tailR, avg (fun x => sgn (f x) * g b r x) ≤ (1 / 2 : ℝ) * W_tail := by
      dsimp only [W_tail]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr7 : 7 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
      have hip_le : avg (fun x => sgn (f x) * g b r x) ≤ avg (fun x => |g b r x|) :=
        avg_mono fun x => calc sgn (f x) * g b r x ≤ |sgn (f x) * g b r x| := le_abs_self _
          _ = |sgn (f x)| * |g b r x| := abs_mul _ _
          _ = |g b r x| := by rw [abs_sgn, one_mul]
      have hsh := block_shell_l1_bound_tail blk f hsym b r hr7 (T r) (hT_pos r)
      have hratio : shellMrTail r / T r = 1 / 2 := by
        dsimp only [T]; field_simp [ne_of_gt (shellMrTail_pos r)]
      rw [hratio] at hsh; exact le_trans hip_le hsh
    have hH_bound :
        ∑ b : Fin M, ∑ r ∈ tailR, ∑ j ∈ blockSet blk b,
          avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) ≤
        (2 * ∑ r ∈ tailR, shellMrTail r) * totalInfluence f := by
      let A : Fin n → (Fin n → Bool) → ℝ := fun j x => ∑ r ∈ tailR, clip (T r) (a (blk j) r j x)
      have hrew :
          ∑ b : Fin M, ∑ r ∈ tailR, ∑ j ∈ blockSet blk b,
            avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) =
          ∑ j : Fin n, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) := by
        have hswap : ∀ b : Fin M,
            ∑ r ∈ tailR, ∑ j ∈ blockSet blk b,
              avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x))) =
            ∑ j ∈ blockSet blk b, avg (fun x => sgn (f x) * (sgn (x j) * A j x)) := by
          intro b; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : blk j = b := (Finset.mem_filter.mp hj).2
          rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
          dsimp only [A]; rw [hjb, Finset.mul_sum, Finset.mul_sum]
        simp_rw [hswap]
        exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := blk)
          (fun _ _ => Finset.mem_univ _) (fun j => avg (fun x => sgn (f x) * (sgn (x j) * A j x)))
      rw [hrew]
      refine sum_avg_sgn_mul_indep_le f A _ ?_ ?_
      · intro j x c; dsimp only [A]
        refine Finset.sum_congr rfl fun r _ => by
          congr 1; dsimp only [a]; exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep]
      · intro j x; dsimp only [A]
        calc |∑ r ∈ tailR, clip (T r) (a (blk j) r j x)|
            ≤ ∑ r ∈ tailR, |clip (T r) (a (blk j) r j x)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ tailR, T r := Finset.sum_le_sum fun r _ => abs_clip_le (le_of_lt (hT_pos r)) _
          _ = 2 * ∑ r ∈ tailR, shellMrTail r := by dsimp only [T]; rw [← Finset.mul_sum]
    have hsplit_tail : W_tail =
        (∑ b : Fin M, ∑ r ∈ tailR, avg (fun x => sgn (f x) * g b r x)) +
        (∑ b : Fin M, ∑ r ∈ tailR, ∑ j ∈ blockSet blk b,
          avg (fun x => sgn (f x) * (sgn (x j) * clip (T r) (a b r j x)))) := by
      dsimp only [W_tail]; simp_rw [hW_decomp, Finset.sum_add_distrib]
    linarith
  have hpart : ∑ b : Fin M, ∑ r ∈ Finset.range (n + 1), W b r =
      (∑ b : Fin M, ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < 14), W b r) + W_tail := by
    dsimp only [W_tail, tailR]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun r => r < 14) (W b)).symm
    rw [h1]; congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hC := sum_shellMrTail_ge14_le n
  rw [hW_sum, hpart]
  calc _ ≤ (1 + 14 * Real.log 2) * totalInfluence f +
            (4 * ∑ r ∈ tailR, shellMrTail r) * totalInfluence f := add_le_add hhead_le htail_le
    _ = ((1 + 14 * Real.log 2) + 4 * ∑ r ∈ tailR, shellMrTail r) * totalInfluence f := by ring
    _ ≤ (20 * Real.log 2) * totalInfluence f := mul_le_mul_of_nonneg_right hC hI_nn

/-! ### Part 3: Wreath-Orbit Cardinality Bound & 1-Line Multinomial Bound -/

private def grpBlks {M k : ℕ} (grp : Fin M → Fin k) (i : Fin k) : Finset (Fin M) :=
  Finset.univ.filter (fun b : Fin M => grp b = i)

private def activeBlks {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k) (i : Fin k)
    (S : Finset (Fin n)) : Finset (Fin M) :=
  (grpBlks grp i).filter (fun b => 1 ≤ degB blk b S)

private lemma sum_half_pow_Icc_le_one (D : ℕ) :
    ∑ t ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ t ≤ 1 := by
  have hexact : ∀ m : ℕ, ∑ t ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ t = 2 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have h1 : (1 : ℝ) + ∑ t ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ t =
      ∑ t ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ t := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht; congr 1; omega
  rw [hexact D] at h1
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D by positivity]

/-- 1-line weighted composition count (`q_t = 2^{-t}` via `Fintype.prod_sum`):
the number of positive assignments `f : A → {1, ..., D}` summing to `D` is at most `2^D`. -/
private lemma card_comp_le_two_pow {α : Type*} [DecidableEq α] (A : Finset α) (D : ℕ) :
    ((Finset.univ.filter (fun f : A → Fin (D + 1) =>
        (∀ b : A, 1 ≤ (f b : ℕ)) ∧ ∑ b : A, (f b : ℕ) = D)).card : ℝ) ≤ (2 : ℝ) ^ D := by
  set C := Finset.univ.filter (fun f : A → Fin (D + 1) =>
    (∀ b : A, 1 ≤ (f b : ℕ)) ∧ ∑ b : A, (f b : ℕ) = D)
  have hstep1 : (C.card : ℝ) * (1 / 2 : ℝ) ^ D ≤ 1 := by
    have hconst : (C.card : ℝ) * (1 / 2 : ℝ) ^ D =
        ∑ f ∈ C, ∏ b : A, (1 / 2 : ℝ) ^ (f b : ℕ) := by
      have hterm : ∀ f ∈ C, ∏ b : A, (1 / 2 : ℝ) ^ (f b : ℕ) = (1 / 2 : ℝ) ^ D := by
        intro f hf
        rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hf).2.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hle_all :
        ∑ f ∈ C, ∏ b : A, (1 / 2 : ℝ) ^ (f b : ℕ) ≤
        ∑ f : A → Fin (D + 1), ∏ b : A, if 1 ≤ (f b : ℕ) then (1 / 2 : ℝ) ^ (f b : ℕ) else 0 := by
      calc ∑ f ∈ C, ∏ b : A, (1 / 2 : ℝ) ^ (f b : ℕ)
          = ∑ f ∈ C, ∏ b : A, if 1 ≤ (f b : ℕ) then (1 / 2 : ℝ) ^ (f b : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun f hf => Finset.prod_congr rfl fun b _ => ?_
            rw [if_pos ((Finset.mem_filter.mp hf).2.1 b)]
        _ ≤ ∑ f : A → Fin (D + 1), ∏ b : A, if 1 ≤ (f b : ℕ) then (1 / 2 : ℝ) ^ (f b : ℕ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity)
    have hprod_eq :
        (∑ f : A → Fin (D + 1), ∏ b : A, if 1 ≤ (f b : ℕ) then (1 / 2 : ℝ) ^ (f b : ℕ) else 0) =
        ∏ _b : A, ∑ t : Fin (D + 1), if 1 ≤ (t : ℕ) then (1 / 2 : ℝ) ^ (t : ℕ) else 0 :=
      (Fintype.prod_sum (fun (_ : A) (t : Fin (D + 1)) =>
        if 1 ≤ (t : ℕ) then (1 / 2 : ℝ) ^ (t : ℕ) else 0)).symm
    have hinner : ∑ t : Fin (D + 1), (if 1 ≤ (t : ℕ) then (1 / 2 : ℝ) ^ (t : ℕ) else 0) ≤ 1 := by
      have heq : ∑ t : Fin (D + 1), (if 1 ≤ (t : ℕ) then (1 / 2 : ℝ) ^ (t : ℕ) else 0) =
          ∑ t ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ t := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun t _ => (t : ℕ)) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp ht).2, Nat.lt_succ_iff.mp t.2⟩
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro k hk; obtain ⟨hk1, hkD⟩ := Finset.mem_Icc.mp hk
          exact ⟨⟨k, Nat.lt_succ_of_le hkD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩
        · intro _ _; rfl
      rw [heq]; exact sum_half_pow_Icc_le_one D
    calc (C.card : ℝ) * (1 / 2 : ℝ) ^ D
        ≤ ∏ _b : A, ∑ t : Fin (D + 1), (if 1 ≤ (t : ℕ) then (1 / 2 : ℝ) ^ (t : ℕ) else 0) := by
          rw [hconst, ← hprod_eq]; exact hle_all
      _ ≤ ∏ _b : A, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (fun _ _ => hinner)
      _ = 1 := by simp
  have hmul := mul_le_mul_of_nonneg_right hstep1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D)
  have hcancel : (1 / 2 : ℝ) ^ D * (2 : ℝ) ^ D = 1 := by rw [← mul_pow]; norm_num
  linarith [show (C.card : ℝ) * (1 / 2 : ℝ) ^ D * (2 : ℝ) ^ D = (C.card : ℝ) by
    rw [mul_assoc, hcancel, mul_one]]

private lemma orb_profile_card_eq {n M : ℕ} (blk : Fin n → Fin M) (d : Fin M → Fin (n + 1)) :
    (Finset.univ.filter (fun S : Finset (Fin n) =>
        ∀ b : Fin M, degB blk b S = (d b : ℕ))).card =
      ∏ b : Fin M, Nat.choose (blockSet blk b).card (d b : ℕ) := by
  let O := Finset.univ.filter (fun S : Finset (Fin n) => ∀ b : Fin M, degB blk b S = (d b : ℕ))
  let F : Fin M → Type := fun b => {T : Finset (Fin n) // T ∈ (blockSet blk b).powersetCard (d b : ℕ)}
  let e : {S : Finset (Fin n) // S ∈ O} ≃ (∀ b : Fin M, F b) :=
    { toFun := fun ⟨S, hS⟩ b =>
        ⟨S.filter (fun i => blk i = b), by
          rw [Finset.mem_powersetCard]
          exact ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
            (Finset.mem_filter.mp hS).2 b⟩⟩
      invFun := fun g =>
        ⟨Finset.univ.biUnion (fun b : Fin M => (g b).1), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩
          have hfilt : (Finset.univ.biUnion (fun b' : Fin M => (g b').1)).filter
              (fun i => blk i = b) = (g b).1 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨b', hb'⟩, hib⟩
              have hb'eq := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (g b').2).1 hb')).2
              have : b' = b := hb'eq.symm.trans hib
              rwa [← this]
            · intro hi
              exact ⟨⟨b, hi⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (g b).2).1 hi)).2⟩
          unfold degB; rw [hfilt]; exact (Finset.mem_powersetCard.mp (g b).2).2⟩
      left_inv := fun ⟨S, _⟩ => by
        apply Subtype.ext; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨blk i, hi, rfl⟩⟩
      right_inv := fun g => by
        funext b; apply Subtype.ext; ext i
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨b', hb'⟩, hib⟩
          have hb'eq := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (g b').2).1 hb')).2
          have : b' = b := hb'eq.symm.trans hib; rwa [← this]
        · intro hi; exact ⟨⟨b, hi⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (g b).2).1 hi)).2⟩ }
  rw [← Fintype.card_coe O, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun b _ => by dsimp only [F]; rw [Fintype.card_coe, Finset.card_powersetCard]

/-- Upper bound on the cardinality of any wreath-product orbit `O(h)`:
`|O(h)| ≤ (∏_i C(m_i, s_i(S₀))) · 2^{|S₀|} · (∏_b C(|B_b|, deg_b(S₀)))`. -/
private lemma wreath_orbit_card_le {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
      (blockSet blk b₁).card = (blockSet blk b₂).card)
    (h : Fin k → Fin (n + 1) → Fin (M + 1)) {S₀ : Finset (Fin n)}
    (hS₀ : S₀ ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
      ∀ i : Fin k, ∀ t : Fin (n + 1),
        (Finset.univ.filter (fun b : Fin M =>
          grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))) :
    ((Finset.univ.filter (fun S : Finset (Fin n) =>
        ∀ i : Fin k, ∀ t : Fin (n + 1),
          (Finset.univ.filter (fun b : Fin M =>
            grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))).card : ℝ) ≤
      (∏ i : Fin k, (Nat.choose (grpBlks grp i).card (activeBlks blk grp i S₀).card : ℝ)) *
      (2 : ℝ) ^ S₀.card *
      (∏ b : Fin M, (Nat.choose (blockSet blk b).card (degB blk b S₀) : ℝ)) := by
  set O := Finset.univ.filter (fun S : Finset (Fin n) =>
    ∀ i : Fin k, ∀ t : Fin (n + 1),
      (Finset.univ.filter (fun b : Fin M =>
        grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))
  let prof : Finset (Fin n) → (Fin M → Fin (n + 1)) := fun S b =>
    ⟨degB blk b S, by
      have hle : degB blk b S ≤ n := by
        calc degB blk b S ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega⟩
  let P : Finset (Fin M → Fin (n + 1)) := O.image prof
  have hO_card : (O.card : ℝ) ≤ (P.card : ℝ) *
      (∏ b : Fin M, (Nat.choose (blockSet blk b).card (degB blk b S₀) : ℝ)) := by
    have hsum : O.card = ∑ d ∈ P, (O.filter (fun S => prof S = d)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := O) (t := P) (f := prof)
        (fun S hS => Finset.mem_image_of_mem prof hS)
      exact h1
    have hfiber : ∀ d ∈ P, (O.filter (fun S => prof S = d)).card ≤
        ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₀) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨S₁, hS₁O, rfl⟩
      have hsub : O.filter (fun S => prof S = prof S₁) ⊆
          Finset.univ.filter (fun S : Finset (Fin n) => ∀ b : Fin M, degB blk b S = (prof S₁ b : ℕ)) := by
        intro S hS
        obtain ⟨_, heq⟩ := Finset.mem_filter.mp hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => congrArg Fin.val (congrFun heq b)⟩
      have hle1 : (O.filter (fun S => prof S = prof S₁)).card ≤
          ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₁) := by
        calc _ ≤ (Finset.univ.filter (fun S : Finset (Fin n) =>
              ∀ b : Fin M, degB blk b S = (prof S₁ b : ℕ))).card := Finset.card_le_card hsub
          _ = ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₁) := orb_profile_card_eq blk (prof S₁)
      have hhist_eq : ∀ i : Fin k, ∀ t : Fin (n + 1),
          (Finset.univ.filter (fun b : Fin M =>
            grp b = i ∧ (S₀.filter (fun j => blk j = b)).card = (t : ℕ))).card =
          (Finset.univ.filter (fun b : Fin M =>
            grp b = i ∧ (S₁.filter (fun j => blk j = b)).card = (t : ℕ))).card :=
        fun i t => ((Finset.mem_filter.mp hS₀).2 i t).trans ((Finset.mem_filter.mp hS₁O).2 i t).symm
      obtain ⟨σ, π, hgrpπ, hblkσ, hmap⟩ := exists_wreath_perm_of_same_hist blk grp heq_sz hhist_eq
      have hdeg_eq : ∀ b : Fin M, degB blk (π b) S₁ = degB blk b S₀ := by
        intro b; unfold degB; symm
        refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
        · intro j hj; obtain ⟨hjS₀, hjb⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨(hmap j).mpr hjS₀, (hblkσ j).trans (congrArg π hjb)⟩
        · intro j₁ _ j₂ _ heq; exact σ.injective heq
        · intro j' hj'; obtain ⟨hj'S₁, hj'b⟩ := Finset.mem_filter.mp hj'
          refine ⟨σ.symm j', Finset.mem_filter.mpr ⟨(hmap (σ.symm j')).mp (by simpa using hj'S₁), ?_⟩, by simp⟩
          have h1 := hblkσ (σ.symm j'); rw [σ.apply_symm_apply] at h1
          exact π.injective (h1.symm.trans hj'b)
      have hprod_eq : ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₁) =
          ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₀) := by
        rw [← Equiv.prod_comp π]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [heq_sz (π b) b (hgrpπ b), hdeg_eq b]
      rwa [hprod_eq] at hle1
    have hnat : O.card ≤ P.card * ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₀) := by
      rw [hsum]
      calc ∑ d ∈ P, (O.filter (fun S => prof S = d)).card
          ≤ ∑ _d ∈ P, ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₀) :=
            Finset.sum_le_sum hfiber
        _ = P.card * ∏ b : Fin M, Nat.choose (blockSet blk b).card (degB blk b S₀) := by
            rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  -- Now bound `P.card ≤ ∏ i, choose m_i s_i * 2^{D_i}`
  let D : Fin k → ℕ := fun i => ∑ b ∈ grpBlks grp i, degB blk b S₀
  let s : Fin k → ℕ := fun i => (activeBlks blk grp i S₀).card
  let Choice : Fin k → Type := fun i =>
    Σ A : {T : Finset (Fin M) // T ∈ (grpBlks grp i).powersetCard (s i)},
      {f : A.1 → Fin (D i + 1) // (∀ b : A.1, 1 ≤ (f b : ℕ)) ∧ ∑ b : A.1, (f b : ℕ) = D i}
  have hP_props : ∀ d ∈ P, ∀ i : Fin k,
      ((grpBlks grp i).filter (fun b => 1 ≤ (d b : ℕ))).card = s i ∧
      ∑ b ∈ (grpBlks grp i).filter (fun b => 1 ≤ (d b : ℕ)), (d b : ℕ) = D i := by
    intro d hd i
    rcases Finset.mem_image.mp hd with ⟨S₁, hS₁O, rfl⟩
    have hhist_eq : ∀ i' : Fin k, ∀ t : Fin (n + 1),
        (Finset.univ.filter (fun b : Fin M =>
          grp b = i' ∧ (S₀.filter (fun j => blk j = b)).card = (t : ℕ))).card =
        (Finset.univ.filter (fun b : Fin M =>
          grp b = i' ∧ (S₁.filter (fun j => blk j = b)).card = (t : ℕ))).card :=
      fun i' t => ((Finset.mem_filter.mp hS₀).2 i' t).trans ((Finset.mem_filter.mp hS₁O).2 i' t).symm
    obtain ⟨σ, π, hgrpπ, hblkσ, hmap⟩ := exists_wreath_perm_of_same_hist blk grp heq_sz hhist_eq
    have hdeg_eq : ∀ b : Fin M, degB blk (π b) S₁ = degB blk b S₀ := by
      intro b; unfold degB; symm
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj; obtain ⟨hjS₀, hjb⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨(hmap j).mpr hjS₀, (hblkσ j).trans (congrArg π hjb)⟩
      · intro j₁ _ j₂ _ heq; exact σ.injective heq
      · intro j' hj'; obtain ⟨hj'S₁, hj'b⟩ := Finset.mem_filter.mp hj'
        refine ⟨σ.symm j', Finset.mem_filter.mpr ⟨(hmap (σ.symm j')).mp (by simpa using hj'S₁), ?_⟩, by simp⟩
        have h1 := hblkσ (σ.symm j'); rw [σ.apply_symm_apply] at h1
        exact π.injective (h1.symm.trans hj'b)
    constructor
    · dsimp only [s, activeBlks, prof]
      symm
      refine Finset.card_bij (fun b _ => π b) ?_ ?_ ?_
      · intro b hb; obtain ⟨hbG, hbd⟩ := Finset.mem_filter.mp hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hgrpπ b).trans (Finset.mem_filter.mp hbG).2⟩, ?_⟩
        rw [hdeg_eq b]; exact hbd
      · intro b₁ _ b₂ _ heq; exact π.injective heq
      · intro b' hb'; obtain ⟨hb'G, hb'd⟩ := Finset.mem_filter.mp hb'
        have hgb : grp (π.symm b') = i := by
          have h1 := hgrpπ (π.symm b'); rw [π.apply_symm_apply] at h1
          exact h1.symm.trans (Finset.mem_filter.mp hb'G).2
        refine ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩, ?_⟩, by simp⟩
        have h2 := hdeg_eq (π.symm b'); rw [π.apply_symm_apply] at h2
        rw [← h2]; exact hb'd
    · dsimp only [D, prof]
      have hsum_act : ∑ b ∈ (grpBlks grp i).filter (fun b => 1 ≤ degB blk b S₁), degB blk b S₁ =
          ∑ b ∈ grpBlks grp i, degB blk b S₁ := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
        have : ¬ (1 ≤ degB blk b S₁) := fun h1 => hnot (Finset.mem_filter.mpr ⟨hb, h1⟩)
        omega
      rw [hsum_act]
      symm
      refine Finset.sum_bij (fun b _ => π b) ?_ ?_ ?_ ?_
      · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgrpπ b).trans (Finset.mem_filter.mp hb).2⟩
      · intro b₁ _ b₂ _ heq; exact π.injective heq
      · intro b' hb'
        have hgb : grp (π.symm b') = i := by
          have h1 := hgrpπ (π.symm b'); rw [π.apply_symm_apply] at h1
          exact h1.symm.trans (Finset.mem_filter.mp hb').2
        exact ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩, by simp⟩
      · intro b _; exact (hdeg_eq b).symm
  let enc : {d : Fin M → Fin (n + 1) // d ∈ P} → (∀ i : Fin k, Choice i) := fun ⟨d, hd⟩ i =>
    let A : Finset (Fin M) := (grpBlks grp i).filter (fun b => 1 ≤ (d b : ℕ))
    ⟨⟨A, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (hP_props d hd i).1⟩⟩,
     ⟨fun b => ⟨(d b.1 : ℕ), by
        have hle : (d b.1 : ℕ) ≤ D i :=
          le_trans (Finset.single_le_sum (f := fun x => (d x : ℕ)) (fun _ _ => Nat.zero_le _) b.2)
            (hP_props d hd i).2.le
        omega⟩,
      ⟨fun b => (Finset.mem_filter.mp b.2).2, by
        have h1 : (∑ b : A, (d b.1 : ℕ)) = ∑ b ∈ A, (d b : ℕ) :=
          Finset.sum_coe_sort A (fun x => (d x : ℕ))
        exact h1.trans (hP_props d hd i).2⟩⟩⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
    apply Subtype.ext; funext b
    let i := grp b
    have hi := congrFun heq i
    have hAeq : (grpBlks grp i).filter (fun b' => 1 ≤ (d₁ b' : ℕ)) =
        (grpBlks grp i).filter (fun b' => 1 ≤ (d₂ b' : ℕ)) := by
      have := congrArg (fun c : Choice i => c.1.1) hi
      exact this
    have hbG : b ∈ grpBlks grp i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    by_cases h1 : 1 ≤ (d₁ b : ℕ)
    · have hbA1 : b ∈ (grpBlks grp i).filter (fun b' => 1 ≤ (d₁ b' : ℕ)) :=
        Finset.mem_filter.mpr ⟨hbG, h1⟩
      have hbA2 : b ∈ (grpBlks grp i).filter (fun b' => 1 ≤ (d₂ b' : ℕ)) := hAeq ▸ hbA1
      have hval : (d₁ b : ℕ) = (d₂ b : ℕ) := by
        have hcast : ∀ (c₁ c₂ : Choice i), c₁ = c₂ →
            ∀ (hb₁ : b ∈ c₁.1.1) (hb₂ : b ∈ c₂.1.1), (c₁.2.1 ⟨b, hb₁⟩ : ℕ) = (c₂.2.1 ⟨b, hb₂⟩ : ℕ) := by
          intro c₁ c₂ hc; subst hc; intro _ _; rfl
        exact hcast (enc ⟨d₁, hd₁⟩ i) (enc ⟨d₂, hd₂⟩ i) hi hbA1 hbA2
      exact Fin.ext hval
    · have h2 : ¬ (1 ≤ (d₂ b : ℕ)) := by
        intro h2; have hbA2 : b ∈ (grpBlks grp i).filter (fun b' => 1 ≤ (d₂ b' : ℕ)) :=
          Finset.mem_filter.mpr ⟨hbG, h2⟩
        have hbA1 := hAeq ▸ hbA2
        exact h1 (Finset.mem_filter.mp hbA1).2
      have hd10 : (d₁ b : ℕ) = 0 := by omega
      have hd20 : (d₂ b : ℕ) = 0 := by omega
      exact Fin.ext (hd10.trans hd20.symm)
  have hP_card : (P.card : ℝ) ≤
      (∏ i : Fin k, (Nat.choose (grpBlks grp i).card (s i) : ℝ)) * (2 : ℝ) ^ S₀.card := by
    have hcard_le : P.card ≤ Fintype.card (∀ i : Fin k, Choice i) := by
      rw [← Fintype.card_coe P]
      exact Fintype.card_le_of_injective enc henc_inj
    have hcard_le_r : (P.card : ℝ) ≤ ∏ i : Fin k, (Fintype.card (Choice i) : ℝ) := by
      rw [Fintype.card_pi] at hcard_le
      exact_mod_cast hcard_le
    have hCi : ∀ i : Fin k, (Fintype.card (Choice i) : ℝ) ≤
        (Nat.choose (grpBlks grp i).card (s i) : ℝ) * (2 : ℝ) ^ (D i) := by
      intro i
      dsimp only [Choice]
      rw [Fintype.card_sigma, Nat.cast_sum]
      calc ∑ A : {T : Finset (Fin M) // T ∈ (grpBlks grp i).powersetCard (s i)},
              (Fintype.card {f : A.1 → Fin (D i + 1) // (∀ b : A.1, 1 ≤ (f b : ℕ)) ∧ ∑ b : A.1, (f b : ℕ) = D i} : ℝ)
          ≤ ∑ _A : {T : Finset (Fin M) // T ∈ (grpBlks grp i).powersetCard (s i)}, (2 : ℝ) ^ (D i) := by
            refine Finset.sum_le_sum fun A _ => ?_
            rw [Fintype.card_subtype]
            exact card_comp_le_two_pow A.1 (D i)
        _ = (Fintype.card {T : Finset (Fin M) // T ∈ (grpBlks grp i).powersetCard (s i)} : ℝ) * (2 : ℝ) ^ (D i) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Nat.choose (grpBlks grp i).card (s i) : ℝ) * (2 : ℝ) ^ (D i) := by
            rw [Fintype.card_coe, Finset.card_powersetCard]
    have hsumD : ∑ i : Fin k, D i = S₀.card := by
      dsimp only [D]
      have h1 : ∑ i : Fin k, ∑ b ∈ grpBlks grp i, degB blk b S₀ = ∑ b : Fin M, degB blk b S₀ :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := grp)
          (fun _ _ => Finset.mem_univ _) (fun b => degB blk b S₀)
      rw [h1]
      exact (Finset.card_eq_sum_card_fiberwise (s := S₀) (t := (Finset.univ : Finset (Fin M)))
        (f := blk) (fun _ _ => Finset.mem_univ _)).symm
    calc (P.card : ℝ)
        ≤ ∏ i : Fin k, (Fintype.card (Choice i) : ℝ) := hcard_le_r
      _ ≤ ∏ i : Fin k, ((Nat.choose (grpBlks grp i).card (s i) : ℝ) * (2 : ℝ) ^ (D i)) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hCi i)
      _ = (∏ i : Fin k, (Nat.choose (grpBlks grp i).card (s i) : ℝ)) * ∏ i : Fin k, (2 : ℝ) ^ (D i) :=
          Finset.prod_mul_distrib
      _ = (∏ i : Fin k, (Nat.choose (grpBlks grp i).card (s i) : ℝ)) * (2 : ℝ) ^ S₀.card := by
          rw [Finset.prod_pow_eq_pow_sum, hsumD]
  exact le_trans hO_card (mul_le_mul_of_nonneg_right hP_card
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))

/-! ### Part 4: Gross 2-Point Log-Sobolev Inequality & Between-Histogram Bound (`H_2(P_wh) ≤ 7 · I`) -/

private lemma gross_lsi_unit_interval (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) ^ 2 * Real.log ((1 + t) ^ 2) + (1 - t) ^ 2 * Real.log ((1 - t) ^ 2)) / 2 -
      (1 + t ^ 2) * Real.log (1 + t ^ 2) ≤ 2 * t ^ 2 := by
  by_cases ht_eq1 : t = 1
  · subst ht_eq1
    have h4 : Real.log ((1 + 1 : ℝ) ^ 2) = 2 * Real.log 2 := by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.log_pow]; push_cast; ring
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    rw [h4]
    norm_num
    linarith
  · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
    let g : ℝ → ℝ := fun x =>
      2 * x ^ 2 + (1 + x ^ 2) * Real.log (1 + x ^ 2) -
        ((1 + x) ^ 2 * Real.log ((1 + x) ^ 2) + (1 - x) ^ 2 * Real.log ((1 - x) ^ 2)) / 2
    let g' : ℝ → ℝ := fun x =>
      4 * x + 2 * x * Real.log (1 + x ^ 2) -
        (1 + x) * Real.log ((1 + x) ^ 2) + (1 - x) * Real.log ((1 - x) ^ 2)
    have hderiv_g : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' x) x := by
      intro x hx
      have h1px : 0 < 1 + x := by linarith [hx.1]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have h1px2 : 0 < 1 + x ^ 2 := by positivity
      have hd1 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x :=
        ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun y : ℝ => (1 + y ^ 2) * Real.log (1 + y ^ 2))
          (2 * x * Real.log (1 + x ^ 2) + 2 * x) x := by
        have hpoly : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x :=
          ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by ring)
        exact (hpoly.mul (hpoly.log (ne_of_gt h1px2))).congr_deriv
          (by field_simp [ne_of_gt h1px2])
      have hd3 : HasDerivAt (fun y : ℝ => (1 + y) ^ 2 * Real.log ((1 + y) ^ 2))
          (2 * (1 + x) * Real.log ((1 + x) ^ 2) + 2 * (1 + x)) x := by
        have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hsq : HasDerivAt (fun y : ℝ => (1 + y) ^ 2) (2 * (1 + x)) x :=
          (hlin.pow 2).congr_deriv (by ring)
        exact (hsq.mul (hsq.log (ne_of_gt (pow_pos h1px 2)))).congr_deriv
          (by field_simp [ne_of_gt h1px])
      have hd4 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2 * Real.log ((1 - y) ^ 2))
          (-2 * (1 - x) * Real.log ((1 - x) ^ 2) - 2 * (1 - x)) x := by
        have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        have hsq : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x :=
          (hlin.pow 2).congr_deriv (by ring)
        exact (hsq.mul (hsq.log (ne_of_gt (pow_pos h1mx 2)))).congr_deriv
          (by field_simp [ne_of_gt h1mx]; ring)
      exact ((hd1.add hd2).sub ((hd3.add hd4).div_const 2)).congr_deriv (by dsimp only [g']; ring)
    have hderiv_g' : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g' (2 * Real.log ((1 + x ^ 2) / (1 - x ^ 2)) + 4 * x ^ 2 / (1 + x ^ 2)) x := by
      intro x hx
      have h1px : 0 < 1 + x := by linarith [hx.1]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have h1px2 : 0 < 1 + x ^ 2 := by positivity
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1 : HasDerivAt (fun y : ℝ => 4 * y) 4 x :=
        ((hasDerivAt_id x).const_mul 4).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun y : ℝ => 2 * y * Real.log (1 + y ^ 2))
          (2 * Real.log (1 + x ^ 2) + 4 * x ^ 2 / (1 + x ^ 2)) x := by
        have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x :=
          ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
        have hpoly : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x :=
          ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by ring)
        exact (h2y.mul (hpoly.log (ne_of_gt h1px2))).congr_deriv
          (by field_simp [ne_of_gt h1px2]; ring)
      have hd3 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log ((1 + y) ^ 2))
          (Real.log ((1 + x) ^ 2) + 2) x := by
        have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
        have hsq : HasDerivAt (fun y : ℝ => (1 + y) ^ 2) (2 * (1 + x)) x :=
          (hlin.pow 2).congr_deriv (by ring)
        exact (hlin.mul (hsq.log (ne_of_gt (pow_pos h1px 2)))).congr_deriv
          (by field_simp [ne_of_gt h1px])
      have hd4 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log ((1 - y) ^ 2))
          (-Real.log ((1 - x) ^ 2) - 2) x := by
        have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        have hsq : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - x)) x :=
          (hlin.pow 2).congr_deriv (by ring)
        exact (hlin.mul (hsq.log (ne_of_gt (pow_pos h1mx 2)))).congr_deriv
          (by field_simp [ne_of_gt h1mx]; ring)
      have hlog_comb : 2 * Real.log (1 + x ^ 2) - Real.log ((1 + x) ^ 2) - Real.log ((1 - x) ^ 2) =
          2 * Real.log ((1 + x ^ 2) / (1 - x ^ 2)) := by
        have hprod : (1 + x) ^ 2 * (1 - x) ^ 2 = (1 - x ^ 2) ^ 2 := by ring
        rw [Real.log_div (ne_of_gt h1px2) (ne_of_gt h1mx2)]
        have h1 : Real.log ((1 + x) ^ 2) + Real.log ((1 - x) ^ 2) = 2 * Real.log (1 - x ^ 2) := by
          rw [← Real.log_mul (ne_of_gt (pow_pos h1px 2)) (ne_of_gt (pow_pos h1mx 2)),
            hprod, Real.log_pow]; push_cast; ring
        linarith
      exact (((hd1.add hd2).sub hd3).add hd4).congr_deriv (by linarith)
    have hg'_mono : MonotoneOn g' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun x hx => (hderiv_g' x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_g' x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hderiv_g' x hxm).deriv]
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
        have hratio : 1 ≤ (1 + x ^ 2) / (1 - x ^ 2) := by
          rw [one_le_div h1mx2]; nlinarith [sq_nonneg x]
        have hlog_nn : 0 ≤ Real.log ((1 + x ^ 2) / (1 - x ^ 2)) := Real.log_nonneg hratio
        positivity
    have hg'_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g' x := by
      intro x hx
      have h0 : g' 0 = 0 := by dsimp only [g']; norm_num
      rw [← h0]
      exact hg'_mono ⟨le_rfl, by norm_num⟩ hx hx.1
    have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun x hx => (hderiv_g x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_g x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hderiv_g x hxm).deriv]
        exact hg'_nn x hxm
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
    have hgt : 0 ≤ g t := by rw [← hg0]; exact hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht_lt1⟩ ht0
    dsimp only [g] at hgt
    linarith

private lemma gross_lsi_1bit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  have hsym : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 := by
    intro u v hu hv hvu
    by_cases hu0 : u = 0
    · have hv0 : v = 0 := le_antisymm (hu0 ▸ hvu) hv
      simp [hu0, hv0]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      set s := (u + v) / 2
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      set t := (u - v) / (u + v)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hu_eq : u = s * (1 + t) := by dsimp only [s, t]; field_simp [show u + v ≠ 0 by linarith]; ring
      have hv_eq : v = s * (1 - t) := by dsimp only [s, t]; field_simp [show u + v ≠ 0 by linarith]; ring
      have hunit := gross_lsi_unit_interval t ht0 ht1
      have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg s)
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have h1pt2_nn : 0 ≤ (1 + t) ^ 2 := sq_nonneg _
      have h1mt2_nn : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
      have h1pt2_pos : 0 < (1 + t) ^ 2 := by positivity
      have hlog_u : u ^ 2 * Real.log (u ^ 2) =
          s ^ 2 * ((1 + t) ^ 2 * Real.log ((1 + t) ^ 2) + (1 + t) ^ 2 * Real.log (s ^ 2)) := by
        rw [hu_eq, mul_pow, Real.log_mul (ne_of_gt hs2_pos) (ne_of_gt h1pt2_pos)]; ring
      have hlog_v : v ^ 2 * Real.log (v ^ 2) =
          s ^ 2 * ((1 - t) ^ 2 * Real.log ((1 - t) ^ 2) + (1 - t) ^ 2 * Real.log (s ^ 2)) := by
        by_cases ht1' : t = 1
        · rw [hv_eq, ht1']; norm_num
        · have h1mt2_pos : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith [lt_of_le_of_ne ht1 ht1'])
          rw [hv_eq, mul_pow, Real.log_mul (ne_of_gt hs2_pos) (ne_of_gt h1mt2_pos)]; ring
      have hlog_mid : ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) =
          s ^ 2 * ((1 + t ^ 2) * Real.log (1 + t ^ 2) + (1 + t ^ 2) * Real.log (s ^ 2)) := by
        have hmid_eq : (u ^ 2 + v ^ 2) / 2 = s ^ 2 * (1 + t ^ 2) := by rw [hu_eq, hv_eq]; ring
        rw [hmid_eq, Real.log_mul (ne_of_gt hs2_pos) (by positivity)]; ring
      have hrhs_eq : (u - v) ^ 2 / 2 = s ^ 2 * (2 * t ^ 2) := by rw [hu_eq, hv_eq]; ring
      rw [hlog_u, hlog_v, hlog_mid, hrhs_eq]
      linarith
  rcases le_total b a with hba | hab
  · exact hsym a b ha hb hba
  · have h := hsym b a hb ha hab
    have h1 : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    have h2 : b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 := by ring
    have h3 : b ^ 2 * Real.log (b ^ 2) + a ^ 2 * Real.log (a ^ 2) =
        a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2) := by ring
    rw [h1, h2, h3] at h
    exact h

private lemma gross_lsi_cube : ∀ (m : ℕ) (F : (Fin m → Bool) → ℝ), (∀ x, 0 ≤ F x) →
    avg (fun x => F x ^ 2 * Real.log (F x ^ 2)) -
      avg (fun x => F x ^ 2) * Real.log (avg (fun x => F x ^ 2)) ≤
    2 * ∑ j : Fin m, avg (fun x => discDeriv j F x ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro F _
    unfold avg
    simp
  | succ m ih =>
    intro F hF
    let F₀ : (Fin m → Bool) → ℝ := fun y => F (Fin.insertNth 0 false y)
    let F₁ : (Fin m → Bool) → ℝ := fun y => F (Fin.insertNth 0 true y)
    let H : (Fin m → Bool) → ℝ := fun y => Real.sqrt ((F₀ y ^ 2 + F₁ y ^ 2) / 2)
    have hH_nn : ∀ y, 0 ≤ H y := fun _ => Real.sqrt_nonneg _
    have hH_sq : ∀ y, H y ^ 2 = (F₀ y ^ 2 + F₁ y ^ 2) / 2 := fun y => Real.sq_sqrt (by positivity)
    have havg_sq : avg (fun x => F x ^ 2) = avg (fun y => H y ^ 2) := by
      rw [avg_insertNth0, ← avg_add]; unfold avg; rw [div_right_comm, Finset.sum_div]
      refine congrArg (· / (2 : ℝ) ^ m) (Finset.sum_congr rfl fun y _ => (hH_sq y).symm)
    have havg_ent : avg (fun x => F x ^ 2 * Real.log (F x ^ 2)) =
        avg (fun y => (F₀ y ^ 2 * Real.log (F₀ y ^ 2) + F₁ y ^ 2 * Real.log (F₁ y ^ 2)) / 2) := by
      rw [avg_insertNth0, ← avg_add]; unfold avg; rw [div_right_comm, Finset.sum_div]
    have hchain :
        avg (fun x => F x ^ 2 * Real.log (F x ^ 2)) -
          avg (fun x => F x ^ 2) * Real.log (avg (fun x => F x ^ 2)) =
        avg (fun y => (F₀ y ^ 2 * Real.log (F₀ y ^ 2) + F₁ y ^ 2 * Real.log (F₁ y ^ 2)) / 2 -
            H y ^ 2 * Real.log (H y ^ 2)) +
        (avg (fun y => H y ^ 2 * Real.log (H y ^ 2)) -
          avg (fun y => H y ^ 2) * Real.log (avg (fun y => H y ^ 2))) := by
      rw [havg_ent, havg_sq]
      have hsub : avg (fun y => (F₀ y ^ 2 * Real.log (F₀ y ^ 2) + F₁ y ^ 2 * Real.log (F₁ y ^ 2)) / 2 -
            H y ^ 2 * Real.log (H y ^ 2)) =
          avg (fun y => (F₀ y ^ 2 * Real.log (F₀ y ^ 2) + F₁ y ^ 2 * Real.log (F₁ y ^ 2)) / 2) -
          avg (fun y => H y ^ 2 * Real.log (H y ^ 2)) := by
        unfold avg; rw [Finset.sum_sub_distrib, sub_div]
      linarith
    have hbit0 : avg (fun y => (F₀ y ^ 2 * Real.log (F₀ y ^ 2) + F₁ y ^ 2 * Real.log (F₁ y ^ 2)) / 2 -
          H y ^ 2 * Real.log (H y ^ 2)) ≤ 2 * avg (fun x => discDeriv 0 F x ^ 2) := by
      have h1 : avg (fun y => (F₀ y ^ 2 * Real.log (F₀ y ^ 2) + F₁ y ^ 2 * Real.log (F₁ y ^ 2)) / 2 -
            H y ^ 2 * Real.log (H y ^ 2)) ≤ avg (fun y => (F₀ y - F₁ y) ^ 2 / 2) :=
        avg_mono fun y => by rw [hH_sq y]; exact gross_lsi_1bit (hF _) (hF _)
      have h2 : 2 * avg (fun x => discDeriv 0 F x ^ 2) = avg (fun y => (F₀ y - F₁ y) ^ 2 / 2) := by
        rw [avg_insertNth0]
        have hupd0 : ∀ (b : Bool) (y : Fin m → Bool),
            discDeriv 0 F (Fin.insertNth 0 b y) = (F₀ y - F₁ y) / 2 := by
          intro b y; unfold discDeriv; dsimp only [F₀, F₁]
          have hf : Function.update (Fin.insertNth (α := fun _ => Bool) 0 b y) 0 false =
              Fin.insertNth (α := fun _ => Bool) 0 false y := by
            funext i; refine Fin.cases (by simp) (fun k => by simp) i
          have ht : Function.update (Fin.insertNth (α := fun _ => Bool) 0 b y) 0 true =
              Fin.insertNth (α := fun _ => Bool) 0 true y := by
            funext i; refine Fin.cases (by simp) (fun k => by simp) i
          rw [hf, ht]
        simp_rw [hupd0]
        have havg2 : 2 * ((avg (fun y => ((F₀ y - F₁ y) / 2) ^ 2) +
            avg (fun y => ((F₀ y - F₁ y) / 2) ^ 2)) / 2) =
            2 * avg (fun y => ((F₀ y - F₁ y) / 2) ^ 2) := by ring
        rw [havg2, ← avg_const_mul]
        refine congrArg avg (funext fun y => by ring)
      linarith
    have hrest : ∀ j : Fin m,
        avg (fun y => discDeriv j H y ^ 2) ≤ avg (fun x => discDeriv j.succ F x ^ 2) := by
      intro j
      have hrhs :
          (avg (fun y => discDeriv j.succ F (Fin.insertNth (α := fun _ => Bool) 0 false y) ^ 2) +
            avg (fun y => discDeriv j.succ F (Fin.insertNth (α := fun _ => Bool) 0 true y) ^ 2)) / 2 =
          avg (fun y => (discDeriv j.succ F (Fin.insertNth (α := fun _ => Bool) 0 false y) ^ 2 +
            discDeriv j.succ F (Fin.insertNth (α := fun _ => Bool) 0 true y) ^ 2) / 2) := by
        rw [← avg_add]; unfold avg; rw [div_right_comm, Finset.sum_div]
      rw [avg_insertNth0, hrhs]
      refine avg_mono fun y => ?_
      have hupd : ∀ (b c : Bool),
          Function.update (Fin.insertNth (α := fun _ => Bool) 0 b y) j.succ c =
          Fin.insertNth (α := fun _ => Bool) 0 b (Function.update y j c) := by
        intro b c; funext i
        refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero j).symm]) (fun k => ?_) i
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update, hkj, Fin.succ_inj]
      have hcs : ∀ u₀ u₁ v₀ v₁ : ℝ,
          (Real.sqrt ((u₀ ^ 2 + u₁ ^ 2) / 2) - Real.sqrt ((v₀ ^ 2 + v₁ ^ 2) / 2)) ^ 2 ≤
          ((u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2) / 2 := by
        intro u₀ u₁ v₀ v₁
        have h1 : Real.sqrt ((u₀ ^ 2 + u₁ ^ 2) / 2) ^ 2 = (u₀ ^ 2 + u₁ ^ 2) / 2 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt ((v₀ ^ 2 + v₁ ^ 2) / 2) ^ 2 = (v₀ ^ 2 + v₁ ^ 2) / 2 := Real.sq_sqrt (by positivity)
        have h3 : (u₀ * v₀ + u₁ * v₁) / 2 ≤
            Real.sqrt ((u₀ ^ 2 + u₁ ^ 2) / 2) * Real.sqrt ((v₀ ^ 2 + v₁ ^ 2) / 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hsq : ((u₀ * v₀ + u₁ * v₁) / 2) ^ 2 ≤ ((u₀ ^ 2 + u₁ ^ 2) / 2) * ((v₀ ^ 2 + v₁ ^ 2) / 2) := by
            nlinarith [sq_nonneg (u₀ * v₁ - u₁ * v₀)]
          calc (u₀ * v₀ + u₁ * v₁) / 2 ≤ |(u₀ * v₀ + u₁ * v₁) / 2| := le_abs_self _
            _ = Real.sqrt (((u₀ * v₀ + u₁ * v₁) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ _ := Real.sqrt_le_sqrt hsq
        nlinarith [h1, h2, h3]
      have hpt := hcs (F₀ (Function.update y j false)) (F₁ (Function.update y j false))
        (F₀ (Function.update y j true)) (F₁ (Function.update y j true))
      unfold discDeriv; dsimp only [H, F₀, F₁]
      rw [hupd false false, hupd false true, hupd true false, hupd true true]
      nlinarith
    have hih := ih H hH_nn
    have hsum_succ : ∑ j : Fin (m + 1), avg (fun x => discDeriv j F x ^ 2) =
        avg (fun x => discDeriv 0 F x ^ 2) + ∑ j : Fin m, avg (fun x => discDeriv j.succ F x ^ 2) :=
      Fin.sum_univ_succ _
    have hsum_le : ∑ j : Fin m, avg (fun y => discDeriv j H y ^ 2) ≤
        ∑ j : Fin m, avg (fun x => discDeriv j.succ F x ^ 2) :=
      Finset.sum_le_sum fun j _ => hrest j
    rw [hchain, hsum_succ]; linarith

private lemma var_log_le_two_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (1 - fourier f ∅ ^ 2) * Real.log (1 / (1 - fourier f ∅ ^ 2)) ≤ 2 * totalInfluence f := by
  set p := avg (fun x : Fin n → Bool => if f x = true then (1 : ℝ) else 0)
  have hp_nn : 0 ≤ p := avg_nonneg fun x => by split_ifs <;> norm_num
  have hp_le1 : p ≤ 1 := by
    rw [← avg_const (m := n) (1 : ℝ)]; exact avg_mono fun x => by split_ifs <;> norm_num
  have hf0_eq : fourier f ∅ = 1 - 2 * p := by
    rw [fourier_eq_fhat_sgn]; unfold fhat; dsimp only [p]
    have hchi : ∀ x : Fin n → Bool, chi (∅ : Finset (Fin n)) x = 1 := fun _ => by simp [chi]
    simp_rw [hchi, mul_one]
    have hpt : (fun x : Fin n → Bool => sgn (f x)) =
        fun x => 1 + (-2 : ℝ) * (if f x = true then (1 : ℝ) else 0) := by
      funext x; cases f x <;> (simp [sgn]; try norm_num)
    rw [hpt, avg_add, avg_const, avg_const_mul]; ring
  have hV_eq : 1 - fourier f ∅ ^ 2 = 4 * p * (1 - p) := by rw [hf0_eq]; ring
  have hlsi_ind : ∀ b : Bool,
      let q := avg (fun x : Fin n → Bool => if f x = b then (1 : ℝ) else 0)
      q * Real.log (1 / q) ≤ (1 / 2 : ℝ) * totalInfluence f := by
    intro b q
    let F : (Fin n → Bool) → ℝ := fun x => if f x = b then 1 else 0
    have hF_nn : ∀ x, 0 ≤ F x := fun x => by dsimp only [F]; split_ifs <;> norm_num
    have hF_sq : ∀ x, F x ^ 2 = F x := fun x => by dsimp only [F]; split_ifs <;> norm_num
    have hF_ent : avg (fun x => F x ^ 2 * Real.log (F x ^ 2)) = 0 := by
      have h0 : (fun x => F x ^ 2 * Real.log (F x ^ 2)) = fun _ => (0 : ℝ) := by
        funext x; rw [hF_sq x]; dsimp only [F]; split_ifs <;> simp
      rw [h0, avg_const]
    have hlsi := gross_lsi_cube n F hF_nn
    simp_rw [hF_sq] at hlsi
    have hF_ent' : avg (fun x => F x * Real.log (F x)) = 0 := by
      have h0 : (fun x => F x * Real.log (F x)) = fun _ => (0 : ℝ) := by
        funext x; dsimp only [F]; split_ifs <;> simp
      rw [h0, avg_const]
    rw [hF_ent'] at hlsi
    have hd_eq : ∀ j : Fin n, avg (fun x => discDeriv j F x ^ 2) =
        (1 / 4 : ℝ) * avg (fun x => discDeriv j (fun y => sgn (f y)) x ^ 2) := by
      intro j; rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_)
      unfold discDeriv; dsimp only [F]
      cases b <;> cases f (Function.update x j false) <;> cases f (Function.update x j true) <;>
        (simp [sgn]; try norm_num)
    have hsum_I : ∑ j : Fin n, avg (fun x => discDeriv j (fun y => sgn (f y)) x ^ 2) = totalInfluence f := by
      simp_rw [avg_discDeriv_sq_bool]
      rw [Finset.sum_comm]; unfold totalInfluence
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hlog_inv : q * Real.log (1 / q) = -(q * Real.log q) := by
      rw [one_div, Real.log_inv]; ring
    have hsum_F : 2 * ∑ j : Fin n, avg (fun x => discDeriv j F x ^ 2) = (1 / 2 : ℝ) * totalInfluence f := by
      simp_rw [hd_eq, ← Finset.mul_sum, hsum_I]; ring
    have hq_eq : avg F = q := rfl
    rw [hq_eq, hsum_F] at hlsi
    linarith
  have hcore : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 → q * Real.log (1 / q) ≤ (1 / 2 : ℝ) * totalInfluence f →
      (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q))) ≤ 2 * totalInfluence f := by
    intro q hq0 hq_half hq_lsi
    by_cases hq : q = 0
    · simp [hq]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
      have h4q_ge : q ≤ 4 * q * (1 - q) := by nlinarith
      have h4q_le4 : 4 * q * (1 - q) ≤ 4 * q := by nlinarith
      have h4q_le1 : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (2 * q - 1)]
      have h4q_pos : 0 < 4 * q * (1 - q) := by nlinarith
      have hlog_le : Real.log (1 / (4 * q * (1 - q))) ≤ Real.log (1 / q) :=
        Real.log_le_log (one_div_pos.mpr h4q_pos) (one_div_le_one_div_of_le hq_pos h4q_ge)
      have hlog_nn : 0 ≤ Real.log (1 / (4 * q * (1 - q))) :=
        Real.log_nonneg ((one_le_div h4q_pos).mpr h4q_le1)
      calc (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q)))
          ≤ (4 * q) * Real.log (1 / q) := mul_le_mul h4q_le4 hlog_le hlog_nn (by linarith)
        _ = 4 * (q * Real.log (1 / q)) := by ring
        _ ≤ 2 * totalInfluence f := by linarith
  rw [hV_eq]
  rcases le_total p (1 / 2) with hp_le | hp_ge
  · exact hcore p hp_nn hp_le (hlsi_ind true)
  · have hq_eq : avg (fun x : Fin n → Bool => if f x = false then (1 : ℝ) else 0) = 1 - p := by
      have h1 : (fun x : Fin n → Bool => if f x = false then (1 : ℝ) else 0) =
          fun x => 1 + (-1 : ℝ) * (if f x = true then (1 : ℝ) else 0) := by
        funext x; cases f x <;> simp
      rw [h1, avg_add, avg_const, avg_const_mul]; dsimp only [p]; ring
    have hq_lsi := hlsi_ind false
    rw [hq_eq] at hq_lsi
    have h := hcore (1 - p) (by linarith) (by linarith) hq_lsi
    have hsym_eq : 4 * (1 - p) * (1 - (1 - p)) = 4 * p * (1 - p) := by ring
    rwa [hsym_eq] at h

private def prefSet : List ℕ → Finset ℕ
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => insert a ((prefSet (b :: rest)).image (a + ·))

private lemma prefSet_subset_Ico (L : List ℕ) (hpos : ∀ x ∈ L, 1 ≤ x) :
    prefSet L ⊆ Finset.Ico 1 L.sum := by
  induction L with
  | nil => simp [prefSet]
  | cons a t ih =>
    cases t with
    | nil => simp [prefSet]
    | cons b rest =>
      intro x hx
      simp only [prefSet, Finset.mem_insert, Finset.mem_image] at hx
      have ha1 : 1 ≤ a := hpos a (by simp)
      have hb1 : 1 ≤ b := hpos b (by simp)
      have hpos' : ∀ y ∈ b :: rest, 1 ≤ y := fun y hy => hpos y (by simp [hy])
      have hsum_eq : (a :: b :: rest).sum = a + (b :: rest).sum := by simp
      rw [Finset.mem_Ico, hsum_eq]
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · have hbr : 1 ≤ (b :: rest).sum := by
          have : (b :: rest).sum = b + rest.sum := by simp
          omega
        omega
      · have hyI := Finset.mem_Ico.mp (ih hpos' hy)
        omega

private lemma prefSet_inj : ∀ (L₁ L₂ : List ℕ),
    (∀ x ∈ L₁, 1 ≤ x) → (∀ x ∈ L₂, 1 ≤ x) →
    L₁.sum = L₂.sum → prefSet L₁ = prefSet L₂ → L₁ = L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ hpos₂ hsum _
    cases L₂ with
    | nil => rfl
    | cons a t =>
      have ha1 : 1 ≤ a := hpos₂ a (by simp)
      simp at hsum; omega
  | cons a₁ t₁ ih =>
    intro L₂ hpos₁ hpos₂ hsum hpref
    cases t₁ with
    | nil =>
      cases L₂ with
      | nil => have ha1 : 1 ≤ a₁ := hpos₁ a₁ (by simp); simp at hsum; omega
      | cons a₂ t₂ =>
        cases t₂ with
        | nil => simp at hsum; exact congrArg (fun x => [x]) hsum
        | cons b₂ r₂ =>
          have hmem : a₂ ∈ prefSet (a₂ :: b₂ :: r₂) := by simp [prefSet]
          rw [← hpref] at hmem; simp [prefSet] at hmem
    | cons b₁ r₁ =>
      cases L₂ with
      | nil => have ha1 : 1 ≤ a₁ := hpos₁ a₁ (by simp); simp at hsum; omega
      | cons a₂ t₂ =>
        cases t₂ with
        | nil =>
          have hmem : a₁ ∈ prefSet (a₁ :: b₁ :: r₁) := by simp [prefSet]
          rw [hpref] at hmem; simp [prefSet] at hmem
        | cons b₂ r₂ =>
          have ha1 : 1 ≤ a₁ := hpos₁ a₁ (by simp)
          have ha2 : 1 ≤ a₂ := hpos₂ a₂ (by simp)
          have hpos1' : ∀ x ∈ b₁ :: r₁, 1 ≤ x := fun x hx => hpos₁ x (by simp [hx])
          have hpos2' : ∀ x ∈ b₂ :: r₂, 1 ≤ x := fun x hx => hpos₂ x (by simp [hx])
          have hgt1 : ∀ y ∈ prefSet (b₁ :: r₁), 1 ≤ y := fun y hy =>
            (Finset.mem_Ico.mp (prefSet_subset_Ico _ hpos1' hy)).1
          have hgt2 : ∀ y ∈ prefSet (b₂ :: r₂), 1 ≤ y := fun y hy =>
            (Finset.mem_Ico.mp (prefSet_subset_Ico _ hpos2' hy)).1
          have ha_eq : a₁ = a₂ := by
            have h1in2 : a₁ ∈ prefSet (a₂ :: b₂ :: r₂) := by rw [← hpref]; simp [prefSet]
            have h2in1 : a₂ ∈ prefSet (a₁ :: b₁ :: r₁) := by rw [hpref]; simp [prefSet]
            simp only [prefSet, Finset.mem_insert, Finset.mem_image] at h1in2 h2in1
            have hle1 : a₂ ≤ a₁ := by
              rcases h1in2 with h | ⟨y, hy, hyEq⟩
              · omega
              · have := hgt2 y hy; omega
            have hle2 : a₁ ≤ a₂ := by
              rcases h2in1 with h | ⟨y, hy, hyEq⟩
              · omega
              · have := hgt1 y hy; omega
            omega
          subst ha_eq
          have hpref' : prefSet (b₁ :: r₁) = prefSet (b₂ :: r₂) := by
            ext y
            have hy : a₁ + y ∈ prefSet (a₁ :: b₁ :: r₁) ↔ a₁ + y ∈ prefSet (a₁ :: b₂ :: r₂) := by
              rw [hpref]
            simp only [prefSet, Finset.mem_insert, Finset.mem_image] at hy
            constructor
            · intro hy1
              rcases hy.mp (Or.inr ⟨y, hy1, rfl⟩) with heq | ⟨z, hz, hzeq⟩
              · have := hgt1 y hy1; omega
              · have : z = y := by omega
                rwa [← this]
            · intro hy2
              rcases hy.mpr (Or.inr ⟨y, hy2, rfl⟩) with heq | ⟨z, hz, hzeq⟩
              · have := hgt2 y hy2; omega
              · have : z = y := by omega
                rwa [← this]
          have hsum' : (b₁ :: r₁).sum = (b₂ :: r₂).sum := by
            simp only [List.sum_cons] at hsum ⊢; omega
          have htail := ih (b₂ :: r₂) hpos1' hpos2' hsum' hpref'
          exact congrArg (a₁ :: ·) htail

private lemma card_hist_degree_le {n m d : ℕ} (_hd : 1 ≤ d) :
    (Finset.univ.filter (fun h : Fin 1 → Fin (n + 1) → Fin (m + 1) =>
      (∑ t : Fin (n + 1), (h 0 t : ℕ) = m) ∧
      (∑ t : Fin (n + 1), (t : ℕ) * (h 0 t : ℕ) = d))).card ≤ 2 ^ (d - 1) := by
  set H := Finset.univ.filter (fun h : Fin 1 → Fin (n + 1) → Fin (m + 1) =>
    (∑ t : Fin (n + 1), (h 0 t : ℕ) = m) ∧
    (∑ t : Fin (n + 1), (t : ℕ) * (h 0 t : ℕ) = d))
  let parts : (Fin 1 → Fin (n + 1) → Fin (m + 1)) → List ℕ := fun h =>
    (List.finRange n).flatMap fun i => List.replicate (h 0 i.succ : ℕ) (i.val + 1)
  have hparts_pos : ∀ h, ∀ x ∈ parts h, 1 ≤ x := by
    intro h x hx
    simp only [parts, List.mem_flatMap, List.mem_replicate] at hx
    rcases hx with ⟨i, _, _, rfl⟩; omega
  have hparts_sum : ∀ h ∈ H, (parts h).sum = d := by
    intro h hh
    have hsum := (Finset.mem_filter.mp hh).2.2
    have hflat : (parts h).sum = ∑ i : Fin n, (i.val + 1) * (h 0 i.succ : ℕ) := by
      dsimp only [parts]
      have h1 : ((List.finRange n).flatMap fun i => List.replicate (h 0 i.succ : ℕ) (i.val + 1)).sum =
          ((List.finRange n).map fun i => (List.replicate (h 0 i.succ : ℕ) (i.val + 1)).sum).sum := by
        rw [List.flatMap, List.sum_flatten, List.map_map]
        rfl
      rw [h1]
      have h2 : ∀ i : Fin n, (List.replicate (h 0 i.succ : ℕ) (i.val + 1)).sum =
          (i.val + 1) * (h 0 i.succ : ℕ) := fun i => by
        rw [List.sum_replicate, smul_eq_mul, mul_comm]
      simp_rw [h2]
      rw [← Fin.sum_univ_def]
    rw [hflat, ← hsum, Fin.sum_univ_succ]
    simp
  have hparts_count : ∀ (h : Fin 1 → Fin (n + 1) → Fin (m + 1)) (j : Fin n),
      (parts h).count (j.val + 1) = (h 0 j.succ : ℕ) := by
    intro h j
    dsimp only [parts]
    rw [List.count_flatMap]
    have hterm : ∀ i : Fin n,
        (List.replicate (h 0 i.succ : ℕ) (i.val + 1)).count (j.val + 1) =
        if i = j then (h 0 j.succ : ℕ) else 0 := by
      intro i
      rw [List.count_replicate]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        simp [hij, hne]
    have hmap : ((List.finRange n).map fun i =>
          (List.replicate (h 0 i.succ : ℕ) (i.val + 1)).count (j.val + 1)).sum =
        ∑ i : Fin n, (if i = j then (h 0 j.succ : ℕ) else 0) := by
      simp_rw [hterm]; rw [← Fin.sum_univ_def]
    change ((List.finRange n).map fun i =>
        (List.replicate (h 0 i.succ : ℕ) (i.val + 1)).count (j.val + 1)).sum = _
    rw [hmap, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
  have hinj : Set.InjOn (fun h => prefSet (parts h)) (↑H : Set _) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hL : parts h₁ = parts h₂ :=
      prefSet_inj (parts h₁) (parts h₂) (hparts_pos h₁) (hparts_pos h₂)
        ((hparts_sum h₁ hh₁).trans (hparts_sum h₂ hh₂).symm) heq
    funext z t
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    refine Fin.cases ?_ (fun j => ?_) t
    · have hs1 := (Finset.mem_filter.mp hh₁).2.1
      have hs2 := (Finset.mem_filter.mp hh₂).2.1
      rw [Fin.sum_univ_succ] at hs1 hs2
      have hsucc : ∀ j : Fin n, (h₁ 0 j.succ : ℕ) = (h₂ 0 j.succ : ℕ) := fun j => by
        rw [← hparts_count h₁ j, ← hparts_count h₂ j, hL]
      have hsum_eq : ∑ j : Fin n, (h₁ 0 j.succ : ℕ) = ∑ j : Fin n, (h₂ 0 j.succ : ℕ) :=
        Finset.sum_congr rfl fun j _ => hsucc j
      exact Fin.ext (by omega)
    · exact Fin.ext (by rw [← hparts_count h₁ j, ← hparts_count h₂ j, hL])
  have hmaps : ∀ h ∈ H, prefSet (parts h) ∈ (Finset.Ico 1 d).powerset := by
    intro h hh
    rw [Finset.mem_powerset]
    have hsub := prefSet_subset_Ico (parts h) (hparts_pos h)
    rwa [hparts_sum h hh] at hsub
  have hcard_le := Finset.card_le_card_of_injOn (fun h => prefSet (parts h)) hmaps hinj
  rw [Finset.card_powerset, Nat.card_Ico] at hcard_le
  exact hcard_le

private lemma gibbs_uniform_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hQ : 0 < ∑ i ∈ s, p i) :
    ∑ i ∈ s, p i * Real.log (1 / p i) ≤
      (∑ i ∈ s, p i) * Real.log (1 / ∑ i ∈ s, p i) + (∑ i ∈ s, p i) * Real.log (s.card : ℝ) := by
  set Q := ∑ i ∈ s, p i
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := by
    have hne : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      dsimp only [Q] at hQ; rw [hempty, Finset.sum_empty] at hQ; linarith
    exact_mod_cast Finset.card_pos.mpr hne
  have hpt : ∀ i ∈ s,
      p i * Real.log (1 / p i) - p i * (Real.log (1 / Q) + Real.log (s.card : ℝ)) ≤
      Q / (s.card : ℝ) - p i := by
    intro i hi
    have hpi_nn := hp i hi
    by_cases hpi0 : p i = 0
    · rw [hpi0, zero_mul, zero_mul, sub_zero, sub_zero]
      exact div_nonneg (le_of_lt hQ) (le_of_lt hs_pos)
    · have hpi_pos : 0 < p i := lt_of_le_of_ne hpi_nn (Ne.symm hpi0)
      have hg := Real.log_le_sub_one_of_pos (div_pos (div_pos hQ hs_pos) hpi_pos)
      have hlog_eq : Real.log ((Q / (s.card : ℝ)) / p i) =
          Real.log (1 / p i) - (Real.log (1 / Q) + Real.log (s.card : ℝ)) := by
        rw [Real.log_div (ne_of_gt (div_pos hQ hs_pos)) (ne_of_gt hpi_pos),
          Real.log_div (ne_of_gt hQ) (ne_of_gt hs_pos),
          one_div, Real.log_inv, one_div, Real.log_inv]; ring
      rw [hlog_eq] at hg
      have hmul := mul_le_mul_of_nonneg_left hg hpi_nn
      have hrhs : p i * (Q / (s.card : ℝ) / p i - 1) = Q / (s.card : ℝ) - p i := by
        field_simp [ne_of_gt hpi_pos]
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hs_pos), sub_self] at hsum
  linarith

private lemma between_hist_entropy_le_seven {n m : ℕ} (blk : Fin n → Fin m)
    (f : (Fin n → Bool) → Bool) :
    ∑ h : Fin 1 → Fin (n + 1) → Fin (m + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ i : Fin 1, ∀ t : Fin (n + 1),
            (Finset.univ.filter (fun b : Fin m =>
              (0 : Fin 1) = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
        fourier f S ^ 2) *
      Real.logb 2 (1 / (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ i : Fin 1, ∀ t : Fin (n + 1),
            (Finset.univ.filter (fun b : Fin m =>
              (0 : Fin 1) = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
        fourier f S ^ 2))
    ≤ 7 * totalInfluence f := by
  let O : (Fin 1 → Fin (n + 1) → Fin (m + 1)) → Finset (Finset (Fin n)) := fun h =>
    Finset.univ.filter (fun S : Finset (Fin n) =>
      ∀ i : Fin 1, ∀ t : Fin (n + 1),
        (Finset.univ.filter (fun b : Fin m =>
          (0 : Fin 1) = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))
  let P : (Fin 1 → Fin (n + 1) → Fin (m + 1)) → ℝ := fun h => ∑ S ∈ O h, fourier f S ^ 2
  let degH : (Fin 1 → Fin (n + 1) → Fin (m + 1)) → ℕ := fun h =>
    ∑ t : Fin (n + 1), (t : ℕ) * (h 0 t : ℕ)
  have hS_deg : ∀ h (S : Finset (Fin n)), S ∈ O h →
      (∑ t : Fin (n + 1), (h 0 t : ℕ) = m) ∧ S.card = degH h := by
    intro h S hS
    have hh := (Finset.mem_filter.mp hS).2 0
    have hfib : ∀ t : Fin (n + 1),
        (Finset.univ.filter (fun b : Fin m => (S.filter (fun j => blk j = b)).card = (t : ℕ))).card =
        (h 0 t : ℕ) := by
      intro t; simpa using hh t
    let dmap : Fin m → Fin (n + 1) := fun b =>
      ⟨(S.filter (fun j => blk j = b)).card, by
        have hle : (S.filter (fun j => blk j = b)).card ≤ n := by
          calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        omega⟩
    have hfilt_eq : ∀ t : Fin (n + 1),
        Finset.univ.filter (fun b : Fin m => dmap b = t) =
        Finset.univ.filter (fun b : Fin m => (S.filter (fun j => blk j = b)).card = (t : ℕ)) := by
      intro t; ext b; simp [dmap, Fin.ext_iff]
    constructor
    · have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin (n + 1)))) (f := dmap) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      calc ∑ t : Fin (n + 1), (h 0 t : ℕ)
          = ∑ t : Fin (n + 1), (Finset.univ.filter (fun b : Fin m => dmap b = t)).card :=
            Finset.sum_congr rfl fun t _ => by rw [hfilt_eq t, hfib t]
        _ = m := h1.symm
    · have h1 : S.card = ∑ b : Fin m, (dmap b : ℕ) :=
        Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin m)))
          (f := blk) (fun _ _ => Finset.mem_univ _)
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (n + 1))))
        (g := dmap) (fun _ _ => Finset.mem_univ _)]
      dsimp only [degH]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hcongr : ∑ b ∈ Finset.univ.filter (fun b : Fin m => dmap b = t), (dmap b : ℕ) =
          ∑ _b ∈ Finset.univ.filter (fun b : Fin m => dmap b = t), (t : ℕ) :=
        Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hfilt_eq t, hfib t, mul_comm]
  -- Define valid histograms (those with nonempty O h)
  let V := Finset.univ.filter (fun h : Fin 1 → Fin (n + 1) → Fin (m + 1) => (O h).Nonempty)
  have hsum_V : ∑ h : Fin 1 → Fin (n + 1) → Fin (m + 1), P h * Real.logb 2 (1 / P h) =
      ∑ h ∈ V, P h * Real.logb 2 (1 / P h) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ V) fun h _ hnot => ?_
    have hempty : O h = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [P, hempty]
  have hV_deg_le : ∀ h ∈ V, degH h ≤ n := by
    intro h hh; obtain ⟨S, hS⟩ := (Finset.mem_filter.mp hh).2
    rw [← (hS_deg h S hS).2]
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  rw [hsum_V, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := degH)
    (fun h hh => Finset.mem_range.mpr (Nat.lt_succ_of_le (hV_deg_le h hh))),
    Finset.sum_range_succ']
  let Q : ℕ → ℝ := fun d => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = d), fourier f S ^ 2
  have hQ_eq : ∀ d ∈ Finset.range (n + 1),
      ∑ h ∈ V.filter (fun h => degH h = d), P h = Q d := by
    intro d _
    have hdisj : Set.PairwiseDisjoint (↑(V.filter (fun h => degH h = d)) : Set _) O := by
      intro h₁ _ h₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
      apply hne; funext i t
      exact Fin.ext (((Finset.mem_filter.mp h1).2 i t).symm.trans ((Finset.mem_filter.mp h2).2 i t))
    dsimp only [P, Q]
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, V]
    constructor
    · rintro ⟨h, ⟨_, hdeg⟩, hSO⟩
      rw [(hS_deg h S hSO).2, hdeg]
    · intro hSc
      let hS : Fin 1 → Fin (n + 1) → Fin (m + 1) := fun _ t =>
        ⟨(Finset.univ.filter (fun b : Fin m => (S.filter (fun j => blk j = b)).card = (t : ℕ))).card, by
          have hle : (Finset.univ.filter (fun b : Fin m =>
              (S.filter (fun j => blk j = b)).card = (t : ℕ))).card ≤ m := by
            calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = m := by simp
          omega⟩
      have hmem : S ∈ O hS := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i t => ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp [hS]
      exact ⟨hS, ⟨⟨S, hmem⟩, ((hS_deg hS S hmem).2.symm.trans hSc)⟩, hmem⟩
  -- Degree 0 term
  have hdeg0 : ∑ h ∈ V.filter (fun h => degH h = 0), P h * Real.logb 2 (1 / P h) ≤
      2 * totalInfluence f := by
    have hcard_le1 : ∀ h ∈ V.filter (fun h => degH h = 0), O h = {∅} := by
      intro h hh
      obtain ⟨hV, hd0⟩ := Finset.mem_filter.mp hh
      obtain ⟨S₀, hS₀⟩ := (Finset.mem_filter.mp hV).2
      have hS₀_empty : S₀ = ∅ := Finset.card_eq_zero.mp ((hS_deg h S₀ hS₀).2.trans hd0)
      subst hS₀_empty
      ext S
      simp only [Finset.mem_singleton]
      exact ⟨fun hS => Finset.card_eq_zero.mp ((hS_deg h S hS).2.trans hd0), fun h => h ▸ hS₀⟩
    have huniq : (V.filter (fun h => degH h = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro h₁ hh₁ h₂ hh₂
      have h1 : ∅ ∈ O h₁ := by rw [hcard_le1 h₁ hh₁]; simp
      have h2 : ∅ ∈ O h₂ := by rw [hcard_le1 h₂ hh₂]; simp
      funext i t
      exact Fin.ext (((Finset.mem_filter.mp h1).2 i t).symm.trans ((Finset.mem_filter.mp h2).2 i t))
    have h0_bound : fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) ≤ 2 * totalInfluence f := by
      set p := fourier f ∅ ^ 2
      have hp0 : 0 ≤ p := sq_nonneg _
      have hpar := parseval_bool f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpar
      have hvar_eq : 1 - p = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 := by linarith
      have hvar_le : 1 - p ≤ totalInfluence f := by
        rw [hvar_eq]; unfold totalInfluence
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
        refine Finset.sum_le_sum fun S hS => ?_
        have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
        nlinarith [sq_nonneg (fourier f S)]
      by_cases hp : p = 0
      · simp [hp]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
        have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp_pos)
        have hmul : p * Real.log (1 / p) ≤ 1 - p := by
          have h1 := mul_le_mul_of_nonneg_left hlog hp0
          have h2 : p * (1 / p - 1) = 1 - p := by field_simp [ne_of_gt hp_pos]
          linarith
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hvar_nn : 0 ≤ 1 - p := by
          rw [hvar_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hent : p * Real.logb 2 (1 / p) ≤ 2 * (1 - p) := by
          rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]; nlinarith
        linarith
    rcases (Finset.card_le_one_iff_subset_singleton.mp huniq) with ⟨h₀, hsub⟩
    by_cases hh₀ : h₀ ∈ V.filter (fun h => degH h = 0)
    · have heq : V.filter (fun h => degH h = 0) = {h₀} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hh₀)
      rw [heq, Finset.sum_singleton]
      have hP0 : P h₀ = fourier f ∅ ^ 2 := by dsimp only [P]; rw [hcard_le1 h₀ hh₀, Finset.sum_singleton]
      rw [hP0]; exact h0_bound
    · have hempty : V.filter (fun h => degH h = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro h hh; exact hh₀ ((Finset.mem_singleton.mp (hsub hh)) ▸ hh)
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  -- Degree d ≥ 1 terms
  have hdeg_pos : ∀ d ∈ Finset.range n,
      ∑ h ∈ V.filter (fun h => degH h = d + 1), P h * Real.logb 2 (1 / P h) ≤
      Q (d + 1) * Real.logb 2 (1 / Q (d + 1)) + (d : ℝ) * Q (d + 1) := by
    intro d hd
    set Fd := V.filter (fun h => degH h = d + 1)
    have hQ_eqd : ∑ h ∈ Fd, P h = Q (d + 1) := hQ_eq (d + 1) (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hd; omega))
    have hQ_nn : 0 ≤ Q (d + 1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hFd_card : (Fd.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hsub : Fd ⊆ Finset.univ.filter (fun h : Fin 1 → Fin (n + 1) → Fin (m + 1) =>
          (∑ t : Fin (n + 1), (h 0 t : ℕ) = m) ∧
          (∑ t : Fin (n + 1), (t : ℕ) * (h 0 t : ℕ) = d + 1)) := by
        intro h hh
        obtain ⟨hV, hdeg⟩ := Finset.mem_filter.mp hh
        obtain ⟨S, hS⟩ := (Finset.mem_filter.mp hV).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_deg h S hS).1, hdeg⟩
      have hle := le_trans (Finset.card_le_card hsub) (card_hist_degree_le (n := n) (m := m) (d := d + 1) (by omega))
      exact_mod_cast hle
    by_cases hQ0 : Q (d + 1) = 0
    · have hall0 : ∀ h ∈ Fd, P h = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun h _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp (hQ_eqd.trans hQ0)
      have h0 : ∑ h ∈ Fd, P h * Real.logb 2 (1 / P h) = 0 :=
        Finset.sum_eq_zero fun h hh => by rw [hall0 h hh, zero_mul]
      rw [h0, hQ0]; simp
    · have hQ_pos : 0 < Q (d + 1) := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
      have hFd_pos : (0 : ℝ) < (Fd.card : ℝ) := by
        have hne : Fd.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hQ_eqd; exact hQ0 hQ_eqd.symm
        exact_mod_cast Finset.card_pos.mpr hne
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hgibbs_sum : ∑ h ∈ Fd, P h * Real.log (1 / P h) ≤
          Q (d + 1) * Real.log (1 / Q (d + 1)) + Q (d + 1) * Real.log (Fd.card : ℝ) := by
        have h := gibbs_uniform_sum_le Fd P (fun h _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (hQ_eqd.symm ▸ hQ_pos)
        rwa [hQ_eqd] at h
      have hcard_log : Real.log (Fd.card : ℝ) ≤ (d : ℝ) * Real.log 2 := by
        calc Real.log (Fd.card : ℝ) ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log hFd_pos hFd_card
          _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
      have hnat_bound : ∑ h ∈ Fd, P h * Real.log (1 / P h) ≤
          Q (d + 1) * Real.log (1 / Q (d + 1)) + (d : ℝ) * Q (d + 1) * Real.log 2 := by
        have hmul := mul_le_mul_of_nonneg_left hcard_log hQ_nn
        linarith
      have hrew_lhs : ∑ h ∈ Fd, P h * Real.logb 2 (1 / P h) =
          (∑ h ∈ Fd, P h * Real.log (1 / P h)) / Real.log 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun h _ => by rw [Real.logb, mul_div_assoc]
      rw [hrew_lhs, Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      have hcancel : (Q (d + 1) * Real.log (1 / Q (d + 1)) / Real.log 2 + (d : ℝ) * Q (d + 1)) * Real.log 2 =
          Q (d + 1) * Real.log (1 / Q (d + 1)) + (d : ℝ) * Q (d + 1) * Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
  -- Sum over d ∈ Finset.range n of Q (d+1) * logb 2 (1 / Q (d+1)) and d * Q (d+1)
  set Vtot := ∑ d ∈ Finset.range n, Q (d + 1)
  have hVtot_eq : Vtot = 1 - fourier f ∅ ^ 2 := by
    have hpar := parseval_bool f
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp)))] at hpar
    rw [Finset.sum_range_succ'] at hpar
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0), fourier f S ^ 2 =
        fourier f ∅ ^ 2 := by
      have hf0 : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = {∅} := by
        ext S; simp [Finset.card_eq_zero]
      rw [hf0, Finset.sum_singleton]
    rw [h0] at hpar
    dsimp only [Vtot, Q]; linarith
  have hI_eq : ∑ d ∈ Finset.range n, ((d + 1 : ℕ) : ℝ) * Q (d + 1) = totalInfluence f := by
    unfold totalInfluence
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp))), Finset.sum_range_succ']
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0),
        (S.card : ℝ) * fourier f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [(Finset.mem_filter.mp hS).2]; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [Q]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  have hdQ_le : ∑ d ∈ Finset.range n, (d : ℝ) * Q (d + 1) ≤ totalInfluence f := by
    rw [← hI_eq]
    refine Finset.sum_le_sum fun d _ => ?_
    have hQnn : 0 ≤ Q (d + 1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    push_cast; nlinarith
  have hQ_ent_le : ∑ d ∈ Finset.range n, Q (d + 1) * Real.logb 2 (1 / Q (d + 1)) ≤
      4 * totalInfluence f := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hVnn : 0 ≤ Vtot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hV0 : Vtot = 0
    · have hall0 : ∀ d ∈ Finset.range n, Q (d + 1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hV0
      have h0 : ∑ d ∈ Finset.range n, Q (d + 1) * Real.logb 2 (1 / Q (d + 1)) = 0 :=
        Finset.sum_eq_zero fun d hd => by rw [hall0 d hd, zero_mul]
      rw [h0]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · have hV_pos : 0 < Vtot := lt_of_le_of_ne hVnn (Ne.symm hV0)
      have hgibbs : ∑ d ∈ Finset.range n, Q (d + 1) * Real.log (1 / Q (d + 1)) ≤
          Vtot * Real.log (1 / Vtot) + Real.log 2 * totalInfluence f := by
        have hpt : ∀ d ∈ Finset.range n,
            Q (d + 1) * Real.log (1 / Q (d + 1)) -
              Q (d + 1) * (Real.log (1 / Vtot) + ((d + 1 : ℕ) : ℝ) * Real.log 2) ≤
            Vtot * (1 / 2 : ℝ) ^ (d + 1) - Q (d + 1) := by
          intro d _
          have hQnn : 0 ≤ Q (d + 1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          by_cases hQ0 : Q (d + 1) = 0
          · simp [hQ0]; positivity
          · have hQ_pos : 0 < Q (d + 1) := lt_of_le_of_ne hQnn (Ne.symm hQ0)
            have hg := Real.log_le_sub_one_of_pos (div_pos (mul_pos hV_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (d + 1))) hQ_pos)
            have hlog_eq : Real.log ((Vtot * (1 / 2 : ℝ) ^ (d + 1)) / Q (d + 1)) =
                Real.log (1 / Q (d + 1)) - (Real.log (1 / Vtot) + ((d + 1 : ℕ) : ℝ) * Real.log 2) := by
              rw [Real.log_div (ne_of_gt (mul_pos hV_pos (by positivity))) (ne_of_gt hQ_pos),
                Real.log_mul (ne_of_gt hV_pos) (by positivity), Real.log_pow,
                one_div, Real.log_inv, one_div, Real.log_inv, one_div, Real.log_inv]
              ring
            rw [hlog_eq] at hg
            have hmul := mul_le_mul_of_nonneg_left hg hQnn
            have hrhs : Q (d + 1) * (Vtot * (1 / 2 : ℝ) ^ (d + 1) / Q (d + 1) - 1) =
                Vtot * (1 / 2 : ℝ) ^ (d + 1) - Q (d + 1) := by field_simp [ne_of_gt hQ_pos]
            linarith
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
        have hgeo : ∑ d ∈ Finset.range n, Vtot * (1 / 2 : ℝ) ^ (d + 1) ≤ Vtot := by
          rw [← Finset.mul_sum]
          have h1 : ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ (d + 1) = ∑ t ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ t := by
            refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
            · intro d hd; rw [Finset.mem_range] at hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _ _ _ h; omega
            · intro t ht; obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
              exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          rw [h1]
          calc Vtot * ∑ t ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ t ≤ Vtot * 1 :=
                mul_le_mul_of_nonneg_left (sum_half_pow_Icc_le_one n) hVnn
            _ = Vtot := mul_one _
        have hmid_eq : ∑ d ∈ Finset.range n, Q (d + 1) * (Real.log (1 / Vtot) + ((d + 1 : ℕ) : ℝ) * Real.log 2) =
            Vtot * Real.log (1 / Vtot) + Real.log 2 * totalInfluence f := by
          have hsplit : ∀ d ∈ Finset.range n,
              Q (d + 1) * (Real.log (1 / Vtot) + ((d + 1 : ℕ) : ℝ) * Real.log 2) =
              Q (d + 1) * Real.log (1 / Vtot) + Real.log 2 * (((d + 1 : ℕ) : ℝ) * Q (d + 1)) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hI_eq]
        rw [hmid_eq] at hsum
        linarith
      have hvar_lsi := var_log_le_two_totalInfluence f
      rw [← hVtot_eq] at hvar_lsi
      have hrew : ∑ d ∈ Finset.range n, Q (d + 1) * Real.logb 2 (1 / Q (d + 1)) =
          (∑ d ∈ Finset.range n, Q (d + 1) * Real.log (1 / Q (d + 1))) / Real.log 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by rw [Real.logb, mul_div_assoc]
      have hI_nn : 0 ≤ totalInfluence f :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      rw [hrew, div_le_iff₀ hlog2_pos]
      nlinarith
  have hsum_pos :
      ∑ d ∈ Finset.range n, ∑ h ∈ V.filter (fun h => degH h = d + 1), P h * Real.logb 2 (1 / P h) ≤
      5 * totalInfluence f := by
    have h1 := Finset.sum_le_sum hdeg_pos
    rw [Finset.sum_add_distrib] at h1
    linarith
  linarith

/-! ### Part 5: Outer Outer-Block Shell Machinery (`#85` Thm 5: Light-Block Routing, Zero-Stirling `S_typ`, Chernoff, Stabilizer Counting) -/

private lemma le_choose_of_lt : ∀ (w d : ℕ), 1 ≤ d → d < w → w ≤ Nat.choose w d := by
  intro w
  induction w with
  | zero => intro d _ h; omega
  | succ w ih =>
    intro d hd1 hdw
    by_cases h1 : d = 1
    · subst h1; simp
    · by_cases hw : d = w
      · subst hw
        rw [← Nat.choose_symm (by omega : d ≤ d + 1), show d + 1 - d = 1 by omega]; simp
      · cases d with
        | zero => omega
        | succ d' =>
          rw [Nat.choose_succ_succ]
          have hA : w ≤ Nat.choose w d' := ih d' (by omega) (by omega)
          have hB : w ≤ Nat.choose w d'.succ := ih d'.succ (by omega) (by omega)
          omega

private lemma card_wt_and_bit_eq {w : ℕ} (hw : 1 ≤ w) (q₀ : Fin w) (u : ℕ) (c : Bool) :
    ((Finset.univ.filter (fun v : Fin w → Bool => wt v = u ∧ v q₀ = c)).card : ℝ) =
      ((if c = false then w - u else u) * Nat.choose w u : ℝ) / (w : ℝ) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  let e : (Fin w → Bool) ≃ (Bool × Finset {q : Fin w // q ≠ q₀}) :=
    { toFun := fun v => (v q₀, Finset.univ.filter (fun q : {q : Fin w // q ≠ q₀} => v q.1 = true))
      invFun := fun ⟨b, S⟩ q => if hq : q = q₀ then b else decide (⟨q, hq⟩ ∈ S)
      left_inv := fun v => by
        funext q; by_cases hq : q = q₀
        · subst hq; simp
        · simp only [hq, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; cases v q <;> rfl
      right_inv := fun ⟨b, S⟩ => by ext <;> [simp; (rename_i q; simp [q.2])] }
  have hwt_e : ∀ v : Fin w → Bool, wt v = (e v).2.card + if v q₀ = true then 1 else 0 := by
    intro v; unfold wt
    have hcard_other : ((Finset.univ.erase q₀).filter (fun q => v q = true)).card = (e v).2.card := by
      refine Finset.card_bij (fun q hq => ⟨q, Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1⟩) ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro q hq; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp hq).2⟩, Subtype.ext rfl⟩
    rw [← hcard_other]
    have hfilt : (Finset.univ.erase q₀).filter (fun q => v q = true) =
        (Finset.univ.filter (fun q : Fin w => v q = true)).erase q₀ := by ext q; simp [and_comm]
    rw [hfilt]
    cases hv : v q₀
    · simp [Finset.erase_eq_of_notMem, hv]
    · have hmem : q₀ ∈ Finset.univ.filter (fun q : Fin w => v q = true) := by simp [hv]
      have h1 := Finset.card_erase_add_one hmem
      rw [if_pos rfl]
      exact h1.symm
  have hc_sub : Fintype.card {q : Fin w // q ≠ q₀} = w - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  cases c with
  | false =>
    simp only [↓reduceIte]
    have hbij : (Finset.univ.filter (fun v : Fin w → Bool => wt v = u ∧ v q₀ = false)).card =
        Nat.choose (w - 1) u := by
      have h1 : (Finset.univ.filter (fun v : Fin w → Bool => wt v = u ∧ v q₀ = false)).card =
          ((Finset.univ : Finset {q : Fin w // q ≠ q₀}).powersetCard u).card := by
        refine Finset.card_bij (fun v _ => (e v).2) ?_ ?_ ?_
        · intro v hv; obtain ⟨hwt, hvf⟩ := (Finset.mem_filter.mp hv).2
          rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
          have := hwt_e v; rw [hvf] at this; simp at this; omega
        · intro v₁ hv₁ v₂ hv₂ heq
          apply e.injective; apply Prod.ext
          · exact (Finset.mem_filter.mp hv₁).2.2.trans (Finset.mem_filter.mp hv₂).2.2.symm
          · exact heq
        · intro S hS; rw [Finset.mem_powersetCard] at hS
          refine ⟨e.symm (false, S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · have h2 := hwt_e (e.symm (false, S))
            have hf : (e.symm (false, S)) q₀ = false := by
              have := congrArg Prod.fst (e.apply_symm_apply (false, S)); exact this
            have hs : (e (e.symm (false, S))).2 = S := congrArg Prod.snd (e.apply_symm_apply (false, S))
            rw [hf, hs] at h2; simp at h2; omega
          · exact congrArg Prod.fst (e.apply_symm_apply (false, S))
          · exact congrArg Prod.snd (e.apply_symm_apply (false, S))
      rw [h1, Finset.card_powersetCard, Finset.card_univ, hc_sub]
    rw [hbij, eq_div_iff (ne_of_gt hw_pos)]
    by_cases hu : u < w
    · have hnat := choose_mul_sub_eq w u hu
      have hcast : ((w - u) * Nat.choose w u : ℕ) = (w * Nat.choose (w - 1) u : ℕ) := hnat
      have hcast_r : ((w - u : ℕ) : ℝ) * (Nat.choose w u : ℝ) = (w : ℝ) * (Nat.choose (w - 1) u : ℝ) := by
        exact_mod_cast hcast
      linarith
    · have huw : w ≤ u := by omega
      have hch0 : Nat.choose (w - 1) u = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hsub0 : w - u = 0 := by omega
      simp [hch0, hsub0]
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte]
    cases u with
    | zero =>
      have hempty : Finset.univ.filter (fun v : Fin w → Bool => wt v = 0 ∧ v q₀ = true) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨hwt, hvt⟩ := (Finset.mem_filter.mp hv).2
        have := hwt_e v; rw [hvt] at this; simp at this; omega
      simp [hempty]
    | succ u' =>
      have hbij : (Finset.univ.filter (fun v : Fin w → Bool => wt v = u' + 1 ∧ v q₀ = true)).card =
          Nat.choose (w - 1) u' := by
        have h1 : (Finset.univ.filter (fun v : Fin w → Bool => wt v = u' + 1 ∧ v q₀ = true)).card =
            ((Finset.univ : Finset {q : Fin w // q ≠ q₀}).powersetCard u').card := by
          refine Finset.card_bij (fun v _ => (e v).2) ?_ ?_ ?_
          · intro v hv; obtain ⟨hwt, hvt⟩ := (Finset.mem_filter.mp hv).2
            rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
            have := hwt_e v; rw [hvt] at this; simp at this; omega
          · intro v₁ hv₁ v₂ hv₂ heq
            apply e.injective; apply Prod.ext
            · exact (Finset.mem_filter.mp hv₁).2.2.trans (Finset.mem_filter.mp hv₂).2.2.symm
            · exact heq
          · intro S hS; rw [Finset.mem_powersetCard] at hS
            refine ⟨e.symm (true, S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · have h2 := hwt_e (e.symm (true, S))
              have ht : (e.symm (true, S)) q₀ = true := congrArg Prod.fst (e.apply_symm_apply (true, S))
              have hs : (e (e.symm (true, S))).2 = S := congrArg Prod.snd (e.apply_symm_apply (true, S))
              rw [ht, hs] at h2; simp at h2; omega
            · exact congrArg Prod.fst (e.apply_symm_apply (true, S))
            · exact congrArg Prod.snd (e.apply_symm_apply (true, S))
        rw [h1, Finset.card_powersetCard, Finset.card_univ, hc_sub]
      rw [hbij, eq_div_iff (ne_of_gt hw_pos)]
      cases w with
      | zero => omega
      | succ w' =>
        have hnat := add_one_mul_choose_succ w' u'
        have hcast_r : (((u' + 1 : ℕ) : ℝ) * (Nat.choose (w' + 1) (u' + 1) : ℝ)) =
            ((w' + 1 : ℕ) : ℝ) * (Nat.choose w' u' : ℝ) := by exact_mod_cast hnat
        simp only [Nat.add_sub_cancel]
        linarith

private lemma chernoff_bin_lower_le (m w u : ℕ) :
    let p : ℝ := (Nat.choose w u : ℝ) / (2 : ℝ) ^ w
    let Nu : (Fin m → Fin w → Bool) → ℕ := fun y =>
      (Finset.univ.filter (fun i : Fin m => wt (y i) = u)).card
    (∑ y : Fin m → Fin w → Bool, if (Nu y : ℝ) < (m : ℝ) * p / 2 then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (m * w) ≤
      Real.exp (-((m : ℝ) * p) / 8) := by
  intro p Nu
  have hp_eq : p = avg (fun v : Fin w → Bool => if wt v = u then (1 : ℝ) else 0) := by
    unfold avg; rw [Finset.sum_boole, card_wt_eq]
  have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
  have h1bit : avg (fun v : Fin w → Bool => Real.exp (-(if wt v = u then (1 : ℝ) else 0))) =
      1 - p * (1 - Real.exp (-1 : ℝ)) := by
    have hpt : (fun v : Fin w → Bool => Real.exp (-(if wt v = u then (1 : ℝ) else 0))) =
        fun v => 1 + (Real.exp (-1 : ℝ) - 1) * (if wt v = u then (1 : ℝ) else 0) := by
      funext v; split_ifs <;> simp
    rw [hpt, avg_add, avg_const, avg_const_mul, ← hp_eq]; ring
  have h1bit_le : 1 - p * (1 - Real.exp (-1 : ℝ)) ≤ Real.exp (-(p * (1 - Real.exp (-1 : ℝ)))) := by
    have h := Real.add_one_le_exp (-(p * (1 - Real.exp (-1 : ℝ))))
    linarith
  have hpt : ∀ y : Fin m → Fin w → Bool,
      Real.exp (-((m : ℝ) * p / 2)) * (if (Nu y : ℝ) < (m : ℝ) * p / 2 then (1 : ℝ) else 0) ≤
      ∏ i : Fin m, Real.exp (-(if wt (y i) = u then (1 : ℝ) else 0)) := by
    intro y
    have hprod : ∏ i : Fin m, Real.exp (-(if wt (y i) = u then (1 : ℝ) else 0)) =
        Real.exp (-(Nu y : ℝ)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_boole]
    rw [hprod]
    split_ifs with hlt
    · rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
    · rw [mul_zero]; positivity
  have hsum_le :
      Real.exp (-((m : ℝ) * p / 2)) *
        ((∑ y : Fin m → Fin w → Bool, if (Nu y : ℝ) < (m : ℝ) * p / 2 then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (m * w)) ≤
      (∑ y : Fin m → Fin w → Bool, ∏ i : Fin m, Real.exp (-(if wt (y i) = u then (1 : ℝ) else 0))) /
        (2 : ℝ) ^ (m * w) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
  have hprod_sum :
      (∑ y : Fin m → Fin w → Bool, ∏ i : Fin m, Real.exp (-(if wt (y i) = u then (1 : ℝ) else 0))) /
        (2 : ℝ) ^ (m * w) =
      (avg (fun v : Fin w → Bool => Real.exp (-(if wt v = u then (1 : ℝ) else 0)))) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Fin w → Bool) =>
      Real.exp (-(if wt v = u then (1 : ℝ) else 0)))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm m w, pow_mul, ← div_pow]; rfl
  have hpow_le : (avg (fun v : Fin w → Bool => Real.exp (-(if wt v = u then (1 : ℝ) else 0)))) ^ m ≤
      Real.exp (-((m : ℝ) * p * (1 - Real.exp (-1 : ℝ)))) := by
    rw [h1bit]
    have hnn : 0 ≤ 1 - p * (1 - Real.exp (-1 : ℝ)) := by
      rw [← h1bit]; exact avg_nonneg fun _ => le_of_lt (Real.exp_pos _)
    calc (1 - p * (1 - Real.exp (-1 : ℝ))) ^ m
        ≤ Real.exp (-(p * (1 - Real.exp (-1 : ℝ)))) ^ m := pow_le_pow_left₀ hnn h1bit_le m
      _ = Real.exp ((m : ℝ) * (-(p * (1 - Real.exp (-1 : ℝ))))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-((m : ℝ) * p * (1 - Real.exp (-1 : ℝ)))) := by ring_nf
  have he_neg : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
    have he1 : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hcomb : Real.exp (-((m : ℝ) * p / 2)) *
      ((∑ y : Fin m → Fin w → Bool, if (Nu y : ℝ) < (m : ℝ) * p / 2 then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (m * w)) ≤
      Real.exp (-((m : ℝ) * p * (1 - Real.exp (-1 : ℝ)))) := by
    rw [hprod_sum] at hsum_le; exact le_trans hsum_le hpow_le
  rw [← le_div_iff₀' (Real.exp_pos _)] at hcomb
  calc _ ≤ Real.exp (-((m : ℝ) * p * (1 - Real.exp (-1 : ℝ)))) / Real.exp (-((m : ℝ) * p / 2)) := hcomb
    _ = Real.exp (-((m : ℝ) * p * (1 - Real.exp (-1 : ℝ))) - (-((m : ℝ) * p / 2))) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-((m : ℝ) * p) / 8) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg m) hp_nn])

private noncomputable def outerMr (r : ℕ) : ℝ :=
  (8 / 100 : ℝ) * (92 / 100 : ℝ) ^ (r - 56)

private lemma outerMr_pos (r : ℕ) : 0 < outerMr r := by
  unfold outerMr; positivity

private lemma outer_decay_bounds {r : ℕ} (hr : 56 ≤ r) :
    let cr := shellCr r
    let wUp := 2 * Real.exp ((10 / 27 : ℝ) * cr)
    cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r +
      (cr / 2) * (3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) +
      (cr / 2) * Real.sqrt wUp *
        Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
          cr * Real.log 3 / 40)) ≤
      outerMr r := by
  intro cr wUp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have he1_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog3_le : Real.log 3 ≤ 11 / 10 := by
    have hpow : (3 : ℝ) ^ 10 < Real.exp 11 := by
      have h1 : (2.718 : ℝ) ^ 11 < Real.exp 1 ^ 11 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at h1
      norm_num at h1 ⊢; linarith
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  have hexp_step : Real.exp (-(9 / 100 : ℝ) * (j : ℝ)) ≤ (92 / 100 : ℝ) ^ j := by
    have h1 : Real.exp (-(9 / 100 : ℝ)) ≤ 92 / 100 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h := Real.add_one_le_exp (9 / 100 : ℝ); linarith
    calc Real.exp (-(9 / 100 : ℝ) * (j : ℝ))
        = Real.exp (-(9 / 100 : ℝ)) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (92 / 100 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) h1 j
  have hcr_le : cr ≤ 41 * Real.exp ((2 / 100 : ℝ) * (j : ℝ)) := by
    have h1 : cr ≤ 41 * (1 + (2 / 100 : ℝ) * (j : ℝ)) := by
      dsimp only [cr]; unfold shellCr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 := Real.add_one_le_exp ((2 / 100 : ℝ) * (j : ℝ))
    linarith
  have hcr_pos : 0 < cr := shellCr_pos (56 + j)
  -- Term 1 ≤ (1/100) * (92/100)^j
  have ht1 : cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ)) *
      (1 / Real.sqrt 2) ^ (56 + j) ≤ (1 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := by
    have hcr32 : cr ^ (3 / 2 : ℝ) ≤ 263 * Real.exp ((3 / 100 : ℝ) * (j : ℝ)) := by
      have h41 : (41 : ℝ) ^ (3 / 2 : ℝ) ≤ 263 := by
        have hsq : ((41 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 41 ^ 3 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 41) (3 / 2 : ℝ)]
      have hexp32 : (Real.exp ((2 / 100 : ℝ) * (j : ℝ))) ^ (3 / 2 : ℝ) =
          Real.exp ((3 / 100 : ℝ) * (j : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; ring
      calc cr ^ (3 / 2 : ℝ)
          ≤ (41 * Real.exp ((2 / 100 : ℝ) * (j : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (le_of_lt hcr_pos) hcr_le (by norm_num)
        _ = (41 : ℝ) ^ (3 / 2 : ℝ) * Real.exp ((3 / 100 : ℝ) * (j : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)), hexp32]
        _ ≤ 263 * Real.exp ((3 / 100 : ℝ) * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right h41 (le_of_lt (Real.exp_pos _))
    have hsq2_pow : (1 / Real.sqrt 2) ^ (56 + j) = Real.exp (-(((56 + j : ℕ) : ℝ) * (Real.log 2 / 2))) := by
      have h1 : 1 / Real.sqrt 2 = Real.exp (-(Real.log 2 / 2)) := by
        rw [Real.exp_neg, one_div]; congr 1
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
      rw [h1, ← Real.exp_nat_mul]; congr 1; ring
    have he10 : (26300 : ℝ) ≤ Real.exp (10976 / 1000 : ℝ) := by
      have h10 : (2.718 : ℝ) ^ 10 < Real.exp 10 := by
        have := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 10 ≠ 0)
        rw [← Real.exp_nat_mul, mul_one] at this; exact this
      have hfrac : (1976 / 1000 : ℝ) ≤ Real.exp (976 / 1000 : ℝ) := by
        linarith [Real.add_one_le_exp (976 / 1000 : ℝ)]
      have hsplit : Real.exp (10976 / 1000 : ℝ) = Real.exp 10 * Real.exp (976 / 1000 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]; norm_num at h10 ⊢; nlinarith
    have hbase : 263 * Real.exp (-(10976 / 1000 : ℝ)) ≤ 1 / 100 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    rw [hsq2_pow]
    calc cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ)) *
          Real.exp (-(((56 + j : ℕ) : ℝ) * (Real.log 2 / 2)))
        ≤ (263 * Real.exp ((3 / 100 : ℝ) * (j : ℝ))) *
          (Real.exp ((3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ)) *
            Real.exp (-(((56 + j : ℕ) : ℝ) * (Real.log 2 / 2)))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcr32 (by positivity)
      _ = 263 * Real.exp ((3 / 100 : ℝ) * (j : ℝ) +
            ((56 + j : ℕ) : ℝ) * ((3 / 20 : ℝ) - Real.log 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ 263 * Real.exp (-(10976 / 1000 : ℝ) + -(9 / 100 : ℝ) * (j : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ = (263 * Real.exp (-(10976 / 1000 : ℝ))) * Real.exp (-(9 / 100 : ℝ) * (j : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ (1 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := mul_le_mul hbase hexp_step (by positivity) (by norm_num)
  -- Term 2 ≤ (6/100) * (92/100)^j
  have ht2 : (cr / 2) * (3 : ℝ) ^ (Nat.floor (cr / 20)) *
      Real.exp (-(3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ)) ≤ (6 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := by
    have h3_le : (3 : ℝ) ^ (Nat.floor (cr / 20)) ≤ Real.exp ((11 / 200 : ℝ) * cr) := by
      have hfl : ((Nat.floor (cr / 20) : ℕ) : ℝ) ≤ cr / 20 := Nat.floor_le (by positivity)
      calc (3 : ℝ) ^ (Nat.floor (cr / 20))
          = Real.exp (((Nat.floor (cr / 20) : ℕ) : ℝ) * Real.log 3) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp ((cr / 20) * (11 / 10 : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul hfl hlog3_le (Real.log_nonneg (by norm_num)) (by positivity))
        _ = Real.exp ((11 / 200 : ℝ) * cr) := by congr 1; ring
    have he6 : (205 / 6 : ℝ) * 10 ≤ Real.exp (617 / 100 : ℝ) := by
      have h6 : (2.718 : ℝ) ^ 6 < Real.exp 6 := by
        have := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 6 ≠ 0)
        rw [← Real.exp_nat_mul, mul_one] at this; exact this
      have hle : Real.exp 6 ≤ Real.exp (617 / 100 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      norm_num at h6 ⊢; linarith
    have hbase : (41 / 2 : ℝ) * Real.exp (-(617 / 100 : ℝ)) ≤ 6 / 100 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have hexp_bound : (2 / 100 : ℝ) * (j : ℝ) + (11 / 200 : ℝ) * cr - (3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ) ≤
        -(617 / 100 : ℝ) + -(9 / 100 : ℝ) * (j : ℝ) := by
      dsimp only [cr]; unfold shellCr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc (cr / 2) * (3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ))
        ≤ ((41 / 2 : ℝ) * Real.exp ((2 / 100 : ℝ) * (j : ℝ))) *
          (Real.exp ((11 / 200 : ℝ) * cr) * Real.exp (-(3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h3_le (by positivity))
            (by positivity) (by positivity)
      _ = (41 / 2 : ℝ) * Real.exp ((2 / 100 : ℝ) * (j : ℝ) + (11 / 200 : ℝ) * cr -
            (3 / 20 : ℝ) * ((56 + j : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (41 / 2 : ℝ) * Real.exp (-(617 / 100 : ℝ) + -(9 / 100 : ℝ) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
      _ = ((41 / 2 : ℝ) * Real.exp (-(617 / 100 : ℝ))) * Real.exp (-(9 / 100 : ℝ) * (j : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ (6 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := mul_le_mul hbase hexp_step (by positivity) (by norm_num)
  -- Term 3 ≤ (1/100) * (92/100)^j
  have ht3 : (cr / 2) * Real.sqrt wUp *
      Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
        cr * Real.log 3 / 40)) ≤ (1 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := by
    have h2pow : (2 : ℝ) ^ (56 + j) = Real.exp (((56 + j : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hchern_ge : (17 : ℝ) * (1 + (13 / 100 : ℝ) * (j : ℝ)) ≤
        (1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp := by
      dsimp only [wUp]
      rw [h2pow]
      have hrew : (1 / 32 : ℝ) * Real.exp (((56 + j : ℕ) : ℝ) * Real.log 2) *
            Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / (2 * Real.exp ((10 / 27 : ℝ) * cr)) =
          (1 / 64 : ℝ) * Real.exp (((56 + j : ℕ) : ℝ) * (Real.log 2 - 3 / 10) - (10 / 27 : ℝ) * cr) := by
        rw [mul_assoc (1 / 32 : ℝ), ← Real.exp_add, mul_div_mul_comm, ← Real.exp_sub]; congr 1
        · norm_num
        · congr 1; ring
      rw [hrew]
      have hexp_ge : 7 + (13 / 100 : ℝ) * (j : ℝ) ≤
          ((56 + j : ℕ) : ℝ) * (Real.log 2 - 3 / 10) - (10 / 27 : ℝ) * cr := by
        dsimp only [cr]; unfold shellCr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have he7 : (1088 : ℝ) ≤ Real.exp 7 := by
        have h7 : (2.718 : ℝ) ^ 7 < Real.exp 7 := by
          have := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 7 ≠ 0)
          rw [← Real.exp_nat_mul, mul_one] at this; exact this
        norm_num at h7 ⊢; linarith
      have hj_lin : 1 + (13 / 100 : ℝ) * (j : ℝ) ≤ Real.exp ((13 / 100 : ℝ) * (j : ℝ)) := by
        linarith [Real.add_one_le_exp ((13 / 100 : ℝ) * (j : ℝ))]
      calc (17 : ℝ) * (1 + (13 / 100 : ℝ) * (j : ℝ))
          = (1 / 64 : ℝ) * (1088 * (1 + (13 / 100 : ℝ) * (j : ℝ))) := by ring
        _ ≤ (1 / 64 : ℝ) * (Real.exp 7 * Real.exp ((13 / 100 : ℝ) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul he7 hj_lin (by positivity) (by positivity)) (by norm_num)
        _ = (1 / 64 : ℝ) * Real.exp (7 + (13 / 100 : ℝ) * (j : ℝ)) := by rw [Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) (by norm_num)
    have hbon_le : cr * Real.log 3 / 40 ≤ (12 / 10 : ℝ) + (2 / 100 : ℝ) * (j : ℝ) := by
      have h1 : cr * Real.log 3 ≤ cr * (11 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog3_le (le_of_lt hcr_pos)
      dsimp only [cr] at h1 ⊢; unfold shellCr at h1 ⊢; push_cast at h1 ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hsq_wUp : Real.sqrt wUp ≤ (142 / 100 : ℝ) * Real.exp ((5 / 27 : ℝ) * cr) := by
      dsimp only [wUp]
      have hexp_sq : Real.exp ((10 / 27 : ℝ) * cr) = Real.exp ((5 / 27 : ℝ) * cr) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp_sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
      have hsq2 : Real.sqrt 2 ≤ 142 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hsq2 (le_of_lt (Real.exp_pos _))
    have h5cr : (5 / 27 : ℝ) * cr ≤ (751 / 100 : ℝ) + (13 / 100 : ℝ) * (j : ℝ) := by
      dsimp only [cr]; unfold shellCr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have he8 : (2920 : ℝ) ≤ Real.exp 8 := by
      have h8 : (2.718 : ℝ) ^ 8 < Real.exp 8 := by
        have := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 8 ≠ 0)
        rw [← Real.exp_nat_mul, mul_one] at this; exact this
      norm_num at h8 ⊢; linarith
    have hbase : ((41 / 2 : ℝ) * (142 / 100 : ℝ)) * Real.exp (-8 : ℝ) ≤ 1 / 100 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have hcomb_exp :
        (2 / 100 : ℝ) * (j : ℝ) + (5 / 27 : ℝ) * cr -
          ((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
            cr * Real.log 3 / 40) ≤
        -8 + -(9 / 100 : ℝ) * (j : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc (cr / 2) * Real.sqrt wUp *
          Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
            cr * Real.log 3 / 40))
        ≤ ((41 / 2 : ℝ) * Real.exp ((2 / 100 : ℝ) * (j : ℝ))) *
          ((142 / 100 : ℝ) * Real.exp ((5 / 27 : ℝ) * cr)) *
          Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
            cr * Real.log 3 / 40)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hsq_wUp (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = ((41 / 2 : ℝ) * (142 / 100 : ℝ)) *
          Real.exp ((2 / 100 : ℝ) * (j : ℝ) + (5 / 27 : ℝ) * cr -
            ((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
              cr * Real.log 3 / 40)) := by
          have h1 : Real.exp ((2 / 100 : ℝ) * (j : ℝ)) * Real.exp ((5 / 27 : ℝ) * cr) *
              Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
                cr * Real.log 3 / 40)) =
              Real.exp ((2 / 100 : ℝ) * (j : ℝ) + (5 / 27 : ℝ) * cr -
                ((1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) / wUp -
                  cr * Real.log 3 / 40)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1
          rw [← h1]; ring
      _ ≤ ((41 / 2 : ℝ) * (142 / 100 : ℝ)) * Real.exp (-8 + -(9 / 100 : ℝ) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb_exp) (by positivity)
      _ = (((41 / 2 : ℝ) * (142 / 100 : ℝ)) * Real.exp (-8 : ℝ)) * Real.exp (-(9 / 100 : ℝ) * (j : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ (1 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := mul_le_mul hbase hexp_step (by positivity) (by norm_num)
  unfold outerMr
  simp only [Nat.add_sub_cancel_left]
  linarith

private lemma sum_outerMr_le (n : ℕ) :
    4 * ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 56 ≤ r), outerMr r ≤ 6 * Real.log 2 := by
  have hsub : (Finset.range (n + 1)).filter (fun r => 56 ≤ r) ⊆
      (Finset.range (n + 1)).image (56 + ·) := by
    intro r hr; obtain ⟨hrn, hr56⟩ := Finset.mem_filter.mp hr
    rw [Finset.mem_range] at hrn
    exact Finset.mem_image.mpr ⟨r - 56, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le : ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 56 ≤ r), outerMr r ≤ 1 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => le_of_lt (outerMr_pos r))
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)] at h1
    have hterm : ∀ j : ℕ, outerMr (56 + j) = (8 / 100 : ℝ) * (92 / 100 : ℝ) ^ j := fun j => by
      unfold outerMr; simp
    simp_rw [hterm, ← Finset.mul_sum] at h1
    have hgeom : ∑ j ∈ Finset.range (n + 1), (92 / 100 : ℝ) ^ j ≤ 1 / (1 - 92 / 100 : ℝ) := by
      have hga := geom_arith_sum_le 1 0 (92 / 100 : ℝ) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (n + 1)
      simpa using hga
    have hmul : (8 / 100 : ℝ) * ∑ j ∈ Finset.range (n + 1), (92 / 100 : ℝ) ^ j ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 8 / 100)
      linarith
    exact le_trans h1 hmul
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith


private def grpCoords {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k) (g₀ : Fin k) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => grp (blk j) = g₀)

private def sBlk {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k) (g₀ : Fin k)
    (S : Finset (Fin n)) : ℕ :=
  (activeBlks blk grp g₀ S).card

private def dTotGrp {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k) (g₀ : Fin k)
    (S : Finset (Fin n)) : ℕ :=
  ∑ b ∈ grpBlks grp g₀, degB blk b S

private noncomputable def lInnerGrp {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (S : Finset (Fin n)) : ℝ :=
  ∑ b ∈ grpBlks grp g₀, Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)

private noncomputable def isOuter {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (S : Finset (Fin n)) : Prop :=
  1 ≤ sBlk blk grp g₀ S ∧ sBlk blk grp g₀ S < (grpBlks grp g₀).card ∧
    40 * (dTotGrp blk grp g₀ S : ℝ) <
      Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) ∧
    3 * lInnerGrp blk grp g₀ S <
      Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ)

private lemma dTotGrp_eq_card_inter {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (S : Finset (Fin n)) :
    dTotGrp blk grp g₀ S = (S ∩ grpCoords blk grp g₀).card := by
  unfold dTotGrp degB grpBlks grpCoords
  rw [← Finset.card_biUnion]
  · congr 1; ext j
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨b, hgb, hjS, hjb⟩; exact ⟨hjS, hjb.symm ▸ hgb⟩
    · rintro ⟨hjS, hgb⟩; exact ⟨blk j, hgb, hjS, rfl⟩
  · intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma sBlk_le_dTotGrp {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (S : Finset (Fin n)) :
    sBlk blk grp g₀ S ≤ dTotGrp blk grp g₀ S := by
  unfold sBlk dTotGrp
  calc (activeBlks blk grp g₀ S).card
      = ∑ _b ∈ activeBlks blk grp g₀ S, 1 := by simp
    _ ≤ ∑ b ∈ activeBlks blk grp g₀ S, degB blk b S :=
        Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
    _ ≤ ∑ b ∈ grpBlks grp g₀, degB blk b S :=
        Finset.sum_le_sum_of_subset fun b hb => (Finset.mem_filter.mp hb).1

private lemma lInnerGrp_nonneg {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (S : Finset (Fin n)) :
    0 ≤ lInnerGrp blk grp g₀ S := by
  unfold lInnerGrp
  refine Finset.sum_nonneg fun b _ => Real.log_nonneg ?_
  have hle : degB blk b S ≤ (blockSet blk b).card :=
    Finset.card_le_card fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  exact_mod_cast Nat.choose_pos hle

private lemma outer_r_ge_56 {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) {r : ℕ} {S : Finset (Fin n)}
    (hm : isOuter blk grp g₀ S) (hsh : inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S)) :
    56 ≤ r := by
  have hs_pos : (0 : ℝ) < (sBlk blk grp g₀ S : ℝ) := by exact_mod_cast hm.1
  have hs_le : (sBlk blk grp g₀ S : ℝ) ≤ (dTotGrp blk grp g₀ S : ℝ) := by
    exact_mod_cast sBlk_le_dTotGrp blk grp g₀ S
  have hlog := log_choose_le_shellCr_mul hsh
  have hlt : 40 * (sBlk blk grp g₀ S : ℝ) < shellCr r * (sBlk blk grp g₀ S : ℝ) := by
    linarith [hm.2.2.1]
  have hcr_gt : (40 : ℝ) < shellCr r := by nlinarith
  unfold shellCr at hcr_gt
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  by_contra hr_lt
  push Not at hr_lt
  have hr_le : ((r : ℝ) + 1) ≤ 56 := by exact_mod_cast hr_lt
  nlinarith

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma outer_width_le_wUp {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (hw : 1 ≤ w) (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w)
    {r : ℕ} {S : Finset (Fin n)}
    (hm : isOuter blk grp g₀ S) (hsh : inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S)) :
    (w : ℝ) + 1 ≤ 2 * Real.exp ((10 / 27 : ℝ) * shellCr r) := by
  set cr := shellCr r
  have hcr_pos : 0 < cr := shellCr_pos r
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hw1_le_2w : (w : ℝ) + 1 ≤ 2 * (w : ℝ) := by
    have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  by_cases hw_small : (w : ℝ) < cr / 4
  · have hexp := Real.add_one_le_exp ((10 / 27 : ℝ) * cr)
    linarith
  · push Not at hw_small
    set A := activeBlks blk grp g₀ S
    set s := sBlk blk grp g₀ S
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hm.1
    set F := A.filter (fun b => degB blk b S = w)
    set P := A.filter (fun b => degB blk b S ≠ w)
    have hFP : F.card + P.card = s :=
      card_filter_add_card_filter_not A (fun b => degB blk b S = w)
    have hlog := log_choose_le_shellCr_mul hsh
    have hd_lt : (dTotGrp blk grp g₀ S : ℝ) < (cr / 40) * (s : ℝ) := by linarith [hm.2.2.1]
    have hF_le_d : w * F.card ≤ dTotGrp blk grp g₀ S := by
      unfold dTotGrp
      calc w * F.card = ∑ _b ∈ F, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ b ∈ F, degB blk b S := Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2.symm
        _ ≤ ∑ b ∈ grpBlks grp g₀, degB blk b S :=
            Finset.sum_le_sum_of_subset fun b hb =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have hF_le_d_r : (w : ℝ) * (F.card : ℝ) ≤ (dTotGrp blk grp g₀ S : ℝ) := by exact_mod_cast hF_le_d
    have hF_lt : (F.card : ℝ) < (1 / 10 : ℝ) * (s : ℝ) := by nlinarith
    have hP_gt : (9 / 10 : ℝ) * (s : ℝ) < (P.card : ℝ) := by
      have hFP_r : (F.card : ℝ) + (P.card : ℝ) = (s : ℝ) := by exact_mod_cast hFP
      linarith
    have hP_log_le : (P.card : ℝ) * Real.log (w : ℝ) ≤ lInnerGrp blk grp g₀ S := by
      unfold lInnerGrp
      have hsub : P ⊆ grpBlks grp g₀ := fun b hb =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have hsum1 : (P.card : ℝ) * Real.log (w : ℝ) = ∑ _b ∈ P, Real.log (w : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum1]
      refine le_trans (Finset.sum_le_sum fun b hb => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => Real.log_nonneg ?_)
      · have hbA := (Finset.mem_filter.mp hb).1
        have hne := (Finset.mem_filter.mp hb).2
        have hbG : b ∈ grpBlks grp g₀ := hsub hb
        have hbw : (blockSet blk b).card = w := hsz b hbG
        have hd1 : 1 ≤ degB blk b S := (Finset.mem_filter.mp hbA).2
        have hdw : degB blk b S ≤ w := by
          rw [← hbw]
          exact Finset.card_le_card fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        have hlt : degB blk b S < w := lt_of_le_of_ne hdw hne
        rw [hbw]
        exact Real.log_le_log hw_pos (by exact_mod_cast le_choose_of_lt w (degB blk b S) hd1 hlt)
      · have hle : degB blk b S ≤ (blockSet blk b).card :=
          Finset.card_le_card fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        exact_mod_cast Nat.choose_pos hle
    have hL_lt : lInnerGrp blk grp g₀ S < (cr / 3) * (s : ℝ) := by linarith [hm.2.2.2]
    have hlogw_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast hw)
    have hlogw_le : Real.log (w : ℝ) ≤ (10 / 27 : ℝ) * cr := by nlinarith
    have hw_le_exp : (w : ℝ) ≤ Real.exp ((10 / 27 : ℝ) * cr) := by
      calc (w : ℝ) = Real.exp (Real.log (w : ℝ)) := (Real.exp_log hw_pos).symm
        _ ≤ Real.exp ((10 / 27 : ℝ) * cr) := Real.exp_le_exp.mpr hlogw_le
    linarith

private noncomputable def lightBlks {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (r : ℕ) (S : Finset (Fin n)) : Finset (Fin M) :=
  (activeBlks blk grp g₀ S).filter (fun b => degB blk b S ≤ Nat.floor (shellCr r / 20))

private lemma two_mul_lightBlks_gt {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) {r : ℕ} {S : Finset (Fin n)}
    (hm : isOuter blk grp g₀ S) (hsh : inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S)) :
    sBlk blk grp g₀ S < 2 * (lightBlks blk grp g₀ r S).card := by
  set A := activeBlks blk grp g₀ S
  set L := lightBlks blk grp g₀ r S
  set H := A.filter (fun b => ¬ degB blk b S ≤ Nat.floor (shellCr r / 20))
  have hLH : L.card + H.card = sBlk blk grp g₀ S :=
    card_filter_add_card_filter_not A (fun b => degB blk b S ≤ Nat.floor (shellCr r / 20))
  have hcr_pos : 0 < shellCr r := shellCr_pos r
  have hlog := log_choose_le_shellCr_mul hsh
  have hd_lt : (dTotGrp blk grp g₀ S : ℝ) < (shellCr r / 40) * (sBlk blk grp g₀ S : ℝ) := by
    linarith [hm.2.2.1]
  have hH_le : (shellCr r / 20) * (H.card : ℝ) ≤ (dTotGrp blk grp g₀ S : ℝ) := by
    have hsum1 : (shellCr r / 20) * (H.card : ℝ) = ∑ _b ∈ H, (shellCr r / 20) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum1]
    have hsub : H ⊆ grpBlks grp g₀ := fun b hb =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    calc ∑ _b ∈ H, (shellCr r / 20)
        ≤ ∑ b ∈ H, (degB blk b S : ℝ) := Finset.sum_le_sum fun b hb => by
          have hgt : Nat.floor (shellCr r / 20) < degB blk b S :=
            Nat.lt_of_not_le (Finset.mem_filter.mp hb).2
          have hfl := Nat.lt_floor_add_one (shellCr r / 20)
          have hcast : ((Nat.floor (shellCr r / 20) : ℕ) : ℝ) + 1 ≤ (degB blk b S : ℝ) := by
            exact_mod_cast hgt
          linarith
      _ ≤ ∑ b ∈ grpBlks grp g₀, (degB blk b S : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ = (dTotGrp blk grp g₀ S : ℝ) := by unfold dTotGrp; push_cast; rfl
  have h2H_lt : (2 : ℝ) * (H.card : ℝ) < (sBlk blk grp g₀ S : ℝ) := by nlinarith
  have h2H_nat : 2 * H.card < sBlk blk grp g₀ S := by exact_mod_cast h2H_lt
  omega

private noncomputable def routeAlpha {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (r : ℕ) (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  if j ∈ S ∧ blk j ∈ lightBlks blk grp g₀ r S then
    1 / (((lightBlks blk grp g₀ r S).card : ℝ) * (degB blk (blk j) S : ℝ))
  else 0

private lemma sum_routeAlpha_eq_one {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) {r : ℕ} {S : Finset (Fin n)}
    (hm : isOuter blk grp g₀ S) (hsh : inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S)) :
    ∑ j ∈ grpCoords blk grp g₀, routeAlpha blk grp g₀ r S j = 1 := by
  set L := lightBlks blk grp g₀ r S
  have hL_pos : 0 < L.card := by
    have h1 := two_mul_lightBlks_gt blk grp g₀ hm hsh
    have h2 := hm.1
    dsimp only [L]; omega
  have hL_r_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL_pos
  have hfib :
      ∑ j ∈ grpCoords blk grp g₀, routeAlpha blk grp g₀ r S j =
      ∑ b ∈ grpBlks grp g₀, ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b),
        routeAlpha blk grp g₀ r S j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk)]
    intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  rw [hfib]
  have hterm : ∀ b ∈ grpBlks grp g₀,
      ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b), routeAlpha blk grp g₀ r S j =
      if b ∈ L then 1 / (L.card : ℝ) else 0 := by
    intro b hb
    by_cases hbL : b ∈ L
    · rw [if_pos hbL]
      have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).2
      have hrew :
          ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b), routeAlpha blk grp g₀ r S j =
          ∑ j ∈ ((grpCoords blk grp g₀).filter (fun j => blk j = b)).filter (fun j => j ∈ S),
            1 / ((L.card : ℝ) * (degB blk b S : ℝ)) := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : blk j = b := (Finset.mem_filter.mp hj).2
        unfold routeAlpha
        have hbL' : b ∈ lightBlks blk grp g₀ r S := hbL
        rw [hjb]; by_cases hjS : j ∈ S <;> simp [hjS, hbL', L]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((grpCoords blk grp g₀).filter (fun j => blk j = b)).filter (fun j => j ∈ S)).card =
          degB blk b S := by
        unfold degB; congr 1; ext j
        simp only [Finset.mem_filter, grpCoords, Finset.mem_univ, true_and]
        have hgb : grp b = g₀ := (Finset.mem_filter.mp hb).2
        constructor
        · rintro ⟨⟨_, hjb⟩, hjS⟩; exact ⟨hjS, hjb⟩
        · rintro ⟨hjS, hjb⟩; exact ⟨⟨hjb.symm ▸ hgb, hjb⟩, hjS⟩
      rw [hcard]
      field_simp [ne_of_gt hL_r_pos, ne_of_gt hd_pos]
    · rw [if_neg hbL]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjb : blk j = b := (Finset.mem_filter.mp hj).2
      have hbL' : b ∉ lightBlks blk grp g₀ r S := hbL
      unfold routeAlpha; rw [hjb]; simp [hbL']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (grpBlks grp g₀).filter (fun b => b ∈ L) = L := by
    ext b; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hbL
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1
  rw [hsub]
  field_simp [ne_of_gt hL_r_pos]

private lemma sum_routeAlpha_sq_le {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) {r : ℕ} {S : Finset (Fin n)}
    (hm : isOuter blk grp g₀ S) (hsh : inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S)) :
    ∑ j ∈ grpCoords blk grp g₀, routeAlpha blk grp g₀ r S j ^ 2 ≤ 2 / (sBlk blk grp g₀ S : ℝ) := by
  set L := lightBlks blk grp g₀ r S
  have hL_gt := two_mul_lightBlks_gt blk grp g₀ hm hsh
  have hs_pos : (0 : ℝ) < (sBlk blk grp g₀ S : ℝ) := by exact_mod_cast hm.1
  have hL_pos : 0 < L.card := by have h2 := hm.1; dsimp only [L]; omega
  have hL_r_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL_pos
  have hfib :
      ∑ j ∈ grpCoords blk grp g₀, routeAlpha blk grp g₀ r S j ^ 2 =
      ∑ b ∈ grpBlks grp g₀, ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b),
        routeAlpha blk grp g₀ r S j ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk)]
    intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  rw [hfib]
  have hterm : ∀ b ∈ grpBlks grp g₀,
      ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b), routeAlpha blk grp g₀ r S j ^ 2 ≤
      if b ∈ L then 1 / ((L.card : ℝ) ^ 2) else 0 := by
    intro b hb
    by_cases hbL : b ∈ L
    · rw [if_pos hbL]
      have hd1 : 1 ≤ degB blk b S := (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).2
      have hd_r_ge1 : (1 : ℝ) ≤ (degB blk b S : ℝ) := by exact_mod_cast hd1
      have hd_pos : (0 : ℝ) < (degB blk b S : ℝ) := by linarith
      have hrew :
          ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b), routeAlpha blk grp g₀ r S j ^ 2 =
          ∑ j ∈ ((grpCoords blk grp g₀).filter (fun j => blk j = b)).filter (fun j => j ∈ S),
            (1 / ((L.card : ℝ) * (degB blk b S : ℝ))) ^ 2 := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : blk j = b := (Finset.mem_filter.mp hj).2
        have hbL' : b ∈ lightBlks blk grp g₀ r S := hbL
        unfold routeAlpha
        rw [hjb]; by_cases hjS : j ∈ S <;> simp [hjS, hbL', L]
      rw [hrew, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((grpCoords blk grp g₀).filter (fun j => blk j = b)).filter (fun j => j ∈ S)).card =
          degB blk b S := by
        unfold degB; congr 1; ext j
        simp only [Finset.mem_filter, grpCoords, Finset.mem_univ, true_and]
        have hgb : grp b = g₀ := (Finset.mem_filter.mp hb).2
        constructor
        · rintro ⟨⟨_, hjb⟩, hjS⟩; exact ⟨hjS, hjb⟩
        · rintro ⟨hjS, hjb⟩; exact ⟨⟨hjb.symm ▸ hgb, hjb⟩, hjS⟩
      rw [hcard]
      have heq : (degB blk b S : ℝ) * (1 / ((L.card : ℝ) * (degB blk b S : ℝ))) ^ 2 =
          1 / ((L.card : ℝ) ^ 2 * (degB blk b S : ℝ)) := by
        field_simp [ne_of_gt hL_r_pos, ne_of_gt hd_pos]
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    · rw [if_neg hbL]
      have h0 : ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b),
          routeAlpha blk grp g₀ r S j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjb : blk j = b := (Finset.mem_filter.mp hj).2
        have hbL' : b ∉ lightBlks blk grp g₀ r S := hbL
        unfold routeAlpha; rw [hjb]; simp [hbL']
      linarith
  calc ∑ b ∈ grpBlks grp g₀, ∑ j ∈ (grpCoords blk grp g₀).filter (fun j => blk j = b),
        routeAlpha blk grp g₀ r S j ^ 2
      ≤ ∑ b ∈ grpBlks grp g₀, if b ∈ L then 1 / ((L.card : ℝ) ^ 2) else 0 := Finset.sum_le_sum hterm
    _ = 1 / (L.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : (grpBlks grp g₀).filter (fun b => b ∈ L) = L := by
          ext b; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hbL
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1
        rw [hsub]; field_simp [ne_of_gt hL_r_pos]
    _ ≤ 2 / (sBlk blk grp g₀ S : ℝ) := by
        rw [div_le_div_iff₀ hL_r_pos hs_pos]
        have hcast : (sBlk blk grp g₀ S : ℝ) ≤ 2 * (L.card : ℝ) := by exact_mod_cast le_of_lt hL_gt
        linarith

private lemma routeAlpha_eq_zero_of_notMem {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (r : ℕ) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
    routeAlpha blk grp g₀ r S j = 0 := by
  unfold routeAlpha; simp [hj]

private noncomputable def outerShellSets {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (r : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S : Finset (Fin n) =>
    isOuter blk grp g₀ S ∧ inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S))

private lemma mem_outerShellSets {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (r : ℕ) (S : Finset (Fin n)) :
    S ∈ outerShellSets blk grp g₀ r ↔
      isOuter blk grp g₀ S ∧ inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S) := by
  classical
  unfold outerShellSets
  simp

private noncomputable def outerField {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool) (r : ℕ) (j : Fin n) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ (outerShellSets blk grp g₀ r).filter (fun S => j ∈ S),
    routeAlpha blk grp g₀ r S j *
      Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
      fourier f S * chi (S.erase j) x

private lemma outerField_indep {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool) (r : ℕ) (j : Fin n) (x : Fin n → Bool) (c : Bool) :
    outerField blk grp g₀ f r j (Function.update x j c) = outerField blk grp g₀ f r j x := by
  unfold outerField
  exact Finset.sum_congr rfl fun S _ => by rw [chi_erase_indep]

private lemma outerField_reconstruct {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool) (r : ℕ) (x : Fin n → Bool) :
    ∑ j ∈ grpCoords blk grp g₀, sgn (x j) * outerField blk grp g₀ f r j x =
      ∑ S ∈ outerShellSets blk grp g₀ r,
        Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
          fourier f S * chi S x := by
  set D := outerShellSets blk grp g₀ r
  set G := grpCoords blk grp g₀
  have h1 : ∀ j ∈ G, sgn (x j) * outerField blk grp g₀ f r j x =
      ∑ S ∈ D, routeAlpha blk grp g₀ r S j *
        (Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
          fourier f S * chi S x) := by
    intro j _
    unfold outerField
    rw [Finset.mul_sum]
    have hfilt : ∑ S ∈ D, routeAlpha blk grp g₀ r S j *
        (Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
          fourier f S * chi S x) =
        ∑ S ∈ D.filter (fun S => j ∈ S), routeAlpha blk grp g₀ r S j *
          (Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
            fourier f S * chi S x) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      have hj : j ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨‹S ∈ D›, h⟩)
      rw [routeAlpha_eq_zero_of_notMem blk grp g₀ r S j hj, zero_mul]
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hjS := (Finset.mem_filter.mp hS).2
    have hchi : sgn (x j) * chi (S.erase j) x = chi S x := by
      unfold chi; exact Finset.mul_prod_erase S (fun i => sgn (x i)) hjS
    calc sgn (x j) * (routeAlpha blk grp g₀ r S j *
          Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
          fourier f S * chi (S.erase j) x)
        = routeAlpha blk grp g₀ r S j *
          (Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
            fourier f S * (sgn (x j) * chi (S.erase j) x)) := by ring
      _ = _ := by rw [hchi]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_mul]
  have hmem : isOuter blk grp g₀ S ∧ inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S) :=
    (mem_outerShellSets blk grp g₀ r S).mp hS
  rw [sum_routeAlpha_eq_one blk grp g₀ hmem.1 hmem.2, one_mul]

private lemma outerField_l2_at {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool) (r : ℕ) (j : Fin n) :
    avg (fun x => outerField blk grp g₀ f r j x ^ 2) =
      ∑ S ∈ (outerShellSets blk grp g₀ r).filter (fun S => j ∈ S),
        (routeAlpha blk grp g₀ r S j *
          Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
          fourier f S) ^ 2 := by
  set D := outerShellSets blk grp g₀ r
  let c : Finset (Fin n) → ℝ := fun U =>
    if j ∉ U ∧ insert j U ∈ D then
      routeAlpha blk grp g₀ r (insert j U) j *
        Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ (insert j U)) : ℝ) *
        fourier f (insert j U)
    else 0
  have ha_eq : ∀ x, outerField blk grp g₀ f r j x = ∑ U : Finset (Fin n), c U * chi U x := by
    intro x
    unfold outerField
    dsimp only [c]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun U _ => insert j U) ?_ ?_ ?_ ?_
    · intro U hU
      have h := (Finset.mem_filter.mp hU).2
      exact Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 := (Finset.mem_filter.mp hU₁).2.1
      have h2 := (Finset.mem_filter.mp hU₂).2.1
      ext i; have hi := Finset.ext_iff.mp heq i
      by_cases hij : i = j
      · subst hij; simp [h1, h2]
      · simpa [Finset.mem_insert, hij] using hi
    · intro S hS
      have h := Finset.mem_filter.mp hS
      refine ⟨S.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩,
        Finset.insert_erase h.2⟩
    · intro U hU; rw [Finset.erase_insert (Finset.mem_filter.mp hU).2.1]
  simp_rw [ha_eq]
  rw [avg_linear_comb_sq]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
    (fun U : Finset (Fin n) => j ∉ U ∧ insert j U ∈ D)))]
  · refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
    · intro S hS
      have h := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S,
        by rw [Finset.insert_erase h.2]; exact h.1⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
    · intro U hU
      have h := (Finset.mem_filter.mp hU).2
      exact ⟨insert j U, Finset.mem_filter.mpr ⟨h.2, Finset.mem_insert_self j U⟩,
        Finset.erase_insert h.1⟩
    · intro S hS
      have h := Finset.mem_filter.mp hS
      have hcond : j ∉ S.erase j ∧ insert j (S.erase j) ∈ D :=
        ⟨Finset.notMem_erase j S, by rw [Finset.insert_erase h.2]; exact h.1⟩
      dsimp only [c]; rw [if_pos hcond, Finset.insert_erase h.2]
  · intro U _ hnot
    have : ¬ (j ∉ U ∧ insert j U ∈ D) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp only [c]; rw [if_neg this, zero_pow (by norm_num)]

private lemma outerField_l2_sum_le {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool) (r : ℕ) :
    ∑ j ∈ grpCoords blk grp g₀, avg (fun x => outerField blk grp g₀ f r j x ^ 2) ≤
      2 * shellCr r *
        ∑ S ∈ outerShellSets blk grp g₀ r,
          fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) := by
  set D := outerShellSets blk grp g₀ r
  set G := grpCoords blk grp g₀
  simp_rw [outerField_l2_at]
  have hswap :
      ∑ j ∈ G, ∑ S ∈ D.filter (fun S => j ∈ S),
        (routeAlpha blk grp g₀ r S j *
          Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
          fourier f S) ^ 2 =
      ∑ S ∈ D,
        (∑ j ∈ G, routeAlpha blk grp g₀ r S j ^ 2) *
          (Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) ^ 2 *
            fourier f S ^ 2) := by
    have h1 : ∀ j ∈ G,
        ∑ S ∈ D.filter (fun S => j ∈ S),
          (routeAlpha blk grp g₀ r S j *
            Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) *
            fourier f S) ^ 2 =
        ∑ S ∈ D,
          routeAlpha blk grp g₀ r S j ^ 2 *
            (Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) ^ 2 *
              fourier f S ^ 2) := by
      intro j _
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_).trans
        (Finset.sum_congr rfl fun _ _ => by ring)
      have hj : j ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
      rw [routeAlpha_eq_zero_of_notMem blk grp g₀ r S j hj]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hmem : isOuter blk grp g₀ S ∧ inShell (grpBlks grp g₀).card r (sBlk blk grp g₀ S) :=
    (mem_outerShellSets blk grp g₀ r S).mp hS
  set L := Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hmem.1.2.1))
  have hL_le : L ≤ shellCr r * (sBlk blk grp g₀ S : ℝ) := log_choose_le_shellCr_mul hmem.2
  have hs_pos : (0 : ℝ) < (sBlk blk grp g₀ S : ℝ) := by exact_mod_cast hmem.1.1
  have ha_sq := sum_routeAlpha_sq_le blk grp g₀ hmem.1 hmem.2
  have hcomb : (2 / (sBlk blk grp g₀ S : ℝ)) * L ^ 2 ≤ 2 * shellCr r * L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
    nlinarith
  calc (∑ j ∈ G, routeAlpha blk grp g₀ r S j ^ 2) * (L ^ 2 * fourier f S ^ 2)
      ≤ (2 / (sBlk blk grp g₀ S : ℝ)) * (L ^ 2 * fourier f S ^ 2) :=
        mul_le_mul_of_nonneg_right ha_sq (by positivity)
    _ = ((2 / (sBlk blk grp g₀ S : ℝ)) * L ^ 2) * fourier f S ^ 2 := by ring
    _ ≤ (2 * shellCr r * L) * fourier f S ^ 2 := mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
    _ = 2 * shellCr r * (fourier f S ^ 2 * L) := by ring

private lemma outerField_hodge_l2_le {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool) (r : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    avg (fun x => (∑ j ∈ grpCoords blk grp g₀,
        sgn (x j) * phiClip T (outerField blk grp g₀ f r j x)) ^ 2) ≤
      (shellCr r ^ 2 / 20) * (((grpBlks grp g₀).card : ℝ) / (2 : ℝ) ^ r) *
        ∑ S ∈ outerShellSets blk grp g₀ r,
          fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) := by
  set D := outerShellSets blk grp g₀ r
  set G := grpCoords blk grp g₀
  set m := (grpBlks grp g₀).card
  have hnp := nonprod_hodge_l2_bound G (outerField blk grp g₀ f r) T hT
    (fun i _ x c => outerField_indep blk grp g₀ f r i x c)
  have hderiv_l2 : ∀ i ∈ G, ∀ j ∈ G.erase i,
      avg (fun x => discDeriv j (outerField blk grp g₀ f r i) x ^ 2) =
      ∑ S ∈ D.filter (fun S => i ∈ S ∧ j ∈ S),
        (routeAlpha blk grp g₀ r S i *
          Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S) ^ 2 := by
    intro i _ j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    let c : Finset (Fin n) → ℝ := fun U =>
      if i ∉ U ∧ j ∉ U ∧ insert i (insert j U) ∈ D then
        routeAlpha blk grp g₀ r (insert i (insert j U)) i *
          Real.log (Nat.choose m (sBlk blk grp g₀ (insert i (insert j U))) : ℝ) *
          fourier f (insert i (insert j U))
      else 0
    have hd_eq : ∀ x, discDeriv j (outerField blk grp g₀ f r i) x =
        ∑ U : Finset (Fin n), c U * chi U x := by
      intro x
      unfold outerField
      rw [discDeriv_sum]
      have hterm : ∀ S ∈ D.filter (fun S => i ∈ S),
          discDeriv j (fun y =>
            routeAlpha blk grp g₀ r S i * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) *
              fourier f S * chi (S.erase i) y) x =
          if j ∈ S then
            routeAlpha blk grp g₀ r S i * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) *
              fourier f S * chi ((S.erase i).erase j) x
          else 0 := by
        intro S _
        rw [discDeriv_const_mul, discDeriv_chi]
        have hmem : j ∈ S.erase i ↔ j ∈ S := Finset.mem_erase.trans (and_iff_right hji)
        by_cases hjS : j ∈ S
        · rw [if_pos (hmem.mpr hjS), if_pos hjS]
        · rw [if_neg (fun h => hjS (hmem.mp h)), if_neg hjS, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
      dsimp only [c]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun U _ => insert i (insert j U)) ?_ ?_ ?_ ?_
      · intro U hU
        have h := (Finset.mem_filter.mp hU).2
        exact Finset.mem_filter.mpr ⟨h.2.2, Finset.mem_insert_self i _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self j U)⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 := (Finset.mem_filter.mp hU₁).2
        have h2 := (Finset.mem_filter.mp hU₂).2
        ext l; have hl := Finset.ext_iff.mp heq l
        by_cases hli : l = i
        · subst hli; simp [h1.1, h2.1]
        · by_cases hlj : l = j
          · subst hlj; simp [h1.2.1, h2.2.1]
          · simpa [Finset.mem_insert, hli, hlj] using hl
      · intro S hS
        obtain ⟨hSD, hiS, hjS⟩ := Finset.mem_filter.mp hS
        have hrec : insert i (insert j ((S.erase i).erase j)) = S := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hjS⟩), Finset.insert_erase hiS]
        refine ⟨(S.erase i).erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => Finset.notMem_erase i S (Finset.mem_of_mem_erase h),
          Finset.notMem_erase j _, by rw [hrec]; exact hSD⟩, hrec⟩
      · intro U hU
        have h := (Finset.mem_filter.mp hU).2
        have hiU : i ∉ insert j U := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hji.symm, h.1⟩
        rw [Finset.erase_insert hiU, Finset.erase_insert h.2.1]
    simp_rw [hd_eq]
    rw [avg_linear_comb_sq]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
      (fun U : Finset (Fin n) => i ∉ U ∧ j ∉ U ∧ insert i (insert j U) ∈ D)))]
    · refine Finset.sum_bij (fun S _ => (S.erase i).erase j) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSD, hiS, hjS⟩ := Finset.mem_filter.mp hS
        have hrec : insert i (insert j ((S.erase i).erase j)) = S := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hjS⟩), Finset.insert_erase hiS]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => Finset.notMem_erase i S (Finset.mem_of_mem_erase h),
          Finset.notMem_erase j _, by rw [hrec]; exact hSD⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        obtain ⟨_, hi₁, hj₁⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨_, hi₂, hj₂⟩ := Finset.mem_filter.mp hS₂
        have h1 : insert i (insert j ((S₁.erase i).erase j)) = S₁ := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hj₁⟩), Finset.insert_erase hi₁]
        have h2 : insert i (insert j ((S₂.erase i).erase j)) = S₂ := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hj₂⟩), Finset.insert_erase hi₂]
        rw [← h1, ← h2, heq]
      · intro U hU
        have h := (Finset.mem_filter.mp hU).2
        have hiU : i ∉ insert j U := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hji.symm, h.1⟩
        exact ⟨insert i (insert j U),
          Finset.mem_filter.mpr ⟨h.2.2, Finset.mem_insert_self i _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self j U)⟩,
          by rw [Finset.erase_insert hiU, Finset.erase_insert h.2.1]⟩
      · intro S hS
        obtain ⟨hSD, hiS, hjS⟩ := Finset.mem_filter.mp hS
        have hrec : insert i (insert j ((S.erase i).erase j)) = S := by
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, hjS⟩), Finset.insert_erase hiS]
        have hcond : i ∉ (S.erase i).erase j ∧ j ∉ (S.erase i).erase j ∧
            insert i (insert j ((S.erase i).erase j)) ∈ D :=
          ⟨fun h => Finset.notMem_erase i S (Finset.mem_of_mem_erase h),
            Finset.notMem_erase j _, by rw [hrec]; exact hSD⟩
        dsimp only [c]; rw [if_pos hcond, hrec]
    · intro U _ hnot
      have : ¬ (i ∉ U ∧ j ∉ U ∧ insert i (insert j U) ∈ D) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      dsimp only [c]; rw [if_neg this, zero_pow (by norm_num)]
  have hrhs_eq :
      (∑ i ∈ G, avg (fun x => outerField blk grp g₀ f r i x ^ 2)) +
      (∑ i ∈ G, ∑ j ∈ G.erase i, avg (fun x => discDeriv j (outerField blk grp g₀ f r i) x ^ 2)) =
      ∑ S ∈ D, (dTotGrp blk grp g₀ S : ℝ) *
        ((∑ i ∈ G, routeAlpha blk grp g₀ r S i ^ 2) *
          (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2)) := by
    have hcombine : ∀ i ∈ G,
        avg (fun x => outerField blk grp g₀ f r i x ^ 2) +
        ∑ j ∈ G.erase i, avg (fun x => discDeriv j (outerField blk grp g₀ f r i) x ^ 2) =
        ∑ S ∈ D, (dTotGrp blk grp g₀ S : ℝ) *
          (routeAlpha blk grp g₀ r S i ^ 2 *
            (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2)) := by
      intro i hi
      rw [outerField_l2_at, Finset.sum_congr rfl (hderiv_l2 i hi)]
      have hterm1 :
          ∑ S ∈ D.filter (fun S => i ∈ S),
            (routeAlpha blk grp g₀ r S i *
              Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S) ^ 2 =
          ∑ S ∈ D,
            routeAlpha blk grp g₀ r S i ^ 2 *
              (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_).trans
          (Finset.sum_congr rfl fun _ _ => by ring)
        have hiS : i ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨hS, h⟩)
        rw [routeAlpha_eq_zero_of_notMem blk grp g₀ r S i hiS]; ring
      have hterm2 :
          ∑ j ∈ G.erase i, ∑ S ∈ D.filter (fun S => i ∈ S ∧ j ∈ S),
            (routeAlpha blk grp g₀ r S i *
              Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S) ^ 2 =
          ∑ S ∈ D, (((G.erase i).filter (fun j => j ∈ S)).card : ℝ) *
            (routeAlpha blk grp g₀ r S i ^ 2 *
              (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2)) := by
        have hrew : ∀ j ∈ G.erase i,
            ∑ S ∈ D.filter (fun S => i ∈ S ∧ j ∈ S),
              (routeAlpha blk grp g₀ r S i *
                Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S) ^ 2 =
            ∑ S ∈ D, if j ∈ S then
              routeAlpha blk grp g₀ r S i ^ 2 *
                (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2)
              else 0 := by
          intro j _
          rw [← Finset.sum_filter]
          refine (Finset.sum_subset (fun S hS => ?_) fun S hS hnot => ?_).trans
            (Finset.sum_congr rfl fun _ _ => by ring)
          · obtain ⟨hSD, _, hjS⟩ := Finset.mem_filter.mp hS
            exact Finset.mem_filter.mpr ⟨hSD, hjS⟩
          · obtain ⟨hSD, hjS⟩ := Finset.mem_filter.mp hS
            have hiS : i ∉ S := fun h => hnot (Finset.mem_filter.mpr ⟨hSD, h, hjS⟩)
            rw [routeAlpha_eq_zero_of_notMem blk grp g₀ r S i hiS]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hterm1, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hiS : i ∈ S
      · have hcard : 1 + ((G.erase i).filter (fun j => j ∈ S)).card = dTotGrp blk grp g₀ S := by
          rw [dTotGrp_eq_card_inter]
          have hfilt : (G.erase i).filter (fun j => j ∈ S) = (S ∩ G).erase i := by
            ext j; simp [Finset.mem_erase, and_comm, and_left_comm]
          rw [hfilt, add_comm]
          exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hiS, hi⟩)
        have hcast : (1 : ℝ) + (((G.erase i).filter (fun j => j ∈ S)).card : ℝ) =
            (dTotGrp blk grp g₀ S : ℝ) := by exact_mod_cast hcard
        calc routeAlpha blk grp g₀ r S i ^ 2 *
              (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2) +
            (((G.erase i).filter (fun j => j ∈ S)).card : ℝ) *
              (routeAlpha blk grp g₀ r S i ^ 2 *
                (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2))
            = ((1 : ℝ) + (((G.erase i).filter (fun j => j ∈ S)).card : ℝ)) *
              (routeAlpha blk grp g₀ r S i ^ 2 *
                (Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ^ 2 * fourier f S ^ 2)) := by ring
          _ = _ := by rw [hcast]
      · rw [routeAlpha_eq_zero_of_notMem blk grp g₀ r S i hiS]; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hcombine, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine le_trans hnp ?_
  rw [hrhs_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hmem : isOuter blk grp g₀ S ∧ inShell m r (sBlk blk grp g₀ S) :=
    (mem_outerShellSets blk grp g₀ r S).mp hS
  set L := Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hmem.1.2.1))
  have hL_le : L ≤ shellCr r * (sBlk blk grp g₀ S : ℝ) := log_choose_le_shellCr_mul hmem.2
  have hs_pos : (0 : ℝ) < (sBlk blk grp g₀ S : ℝ) := by exact_mod_cast hmem.1.1
  have hs_le_m2r : (sBlk blk grp g₀ S : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
    rw [le_div_iff₀ (by positivity)]
    have : sBlk blk grp g₀ S * 2 ^ r ≤ m := by linarith [hmem.2.2.2.1]
    exact_mod_cast this
  have hd_le : (dTotGrp blk grp g₀ S : ℝ) ≤ (shellCr r / 40) * ((m : ℝ) / (2 : ℝ) ^ r) := by
    have h1 : (dTotGrp blk grp g₀ S : ℝ) ≤ (shellCr r / 40) * (sBlk blk grp g₀ S : ℝ) := by
      linarith [hmem.1.2.2.1]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hs_le_m2r (by linarith [shellCr_pos r]))
  have ha_sq := sum_routeAlpha_sq_le blk grp g₀ hmem.1 hmem.2
  have hcomb : (2 / (sBlk blk grp g₀ S : ℝ)) * L ^ 2 ≤ 2 * shellCr r * L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs_pos]
    nlinarith
  have hpart2 : (∑ i ∈ G, routeAlpha blk grp g₀ r S i ^ 2) * (L ^ 2 * fourier f S ^ 2) ≤
      2 * shellCr r * (fourier f S ^ 2 * L) := by
    calc (∑ i ∈ G, routeAlpha blk grp g₀ r S i ^ 2) * (L ^ 2 * fourier f S ^ 2)
        ≤ (2 / (sBlk blk grp g₀ S : ℝ)) * (L ^ 2 * fourier f S ^ 2) :=
          mul_le_mul_of_nonneg_right ha_sq (by positivity)
      _ = ((2 / (sBlk blk grp g₀ S : ℝ)) * L ^ 2) * fourier f S ^ 2 := by ring
      _ ≤ (2 * shellCr r * L) * fourier f S ^ 2 := mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
      _ = 2 * shellCr r * (fourier f S ^ 2 * L) := by ring
  calc (dTotGrp blk grp g₀ S : ℝ) *
        ((∑ i ∈ G, routeAlpha blk grp g₀ r S i ^ 2) * (L ^ 2 * fourier f S ^ 2))
      ≤ ((shellCr r / 40) * ((m : ℝ) / (2 : ℝ) ^ r)) * (2 * shellCr r * (fourier f S ^ 2 * L)) :=
        mul_le_mul hd_le hpart2
          (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg (div_nonneg (le_of_lt (shellCr_pos r)) (by norm_num))
            (div_nonneg (Nat.cast_nonneg m) (pow_nonneg (by norm_num) r)))
    _ = (shellCr r ^ 2 / 20) * ((m : ℝ) / (2 : ℝ) ^ r) * (fourier f S ^ 2 * L) := by ring

private lemma outerField_wreath_equiv {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x)
    (r : ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin M))
    (hgrp : ∀ b, grp (π b) = grp b) (hblk : ∀ j, blk (σ j) = π (blk j))
    (j j' : Fin n) (x x' : Fin n → Bool)
    (hσj : σ j = j') (hxx' : ∀ i, i ≠ j → x' (σ i) = x i) :
    outerField blk grp g₀ f r j x = outerField blk grp g₀ f r j' x' := by
  have hdeg_map : ∀ (S : Finset (Fin n)) (b : Fin M),
      degB blk (π b) (S.map σ.toEmbedding) = degB blk b S := by
    intro S b; unfold degB; symm
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hiS, rfl⟩, (hblk i).trans (congrArg π hib)⟩
    · intro _ _ _ _ h; exact σ.injective h
    · intro i' hi'; obtain ⟨hiM, hi'b⟩ := Finset.mem_filter.mp hi'
      rcases Finset.mem_map.mp hiM with ⟨i, hiS, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hiS, π.injective ((hblk i).symm.trans hi'b)⟩, rfl⟩
  have hact_card : ∀ S : Finset (Fin n), sBlk blk grp g₀ (S.map σ.toEmbedding) = sBlk blk grp g₀ S := by
    intro S; unfold sBlk activeBlks grpBlks; symm
    refine Finset.card_bij (fun b _ => π b) ?_ ?_ ?_
    · intro b hb; obtain ⟨hbG, hd1⟩ := Finset.mem_filter.mp hb
      have hgb := (Finset.mem_filter.mp hbG).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgrp b).trans hgb⟩,
        by rw [hdeg_map]; exact hd1⟩
    · intro _ _ _ _ h; exact π.injective h
    · intro b' hb'; obtain ⟨hb'G, hd1⟩ := Finset.mem_filter.mp hb'
      have hgb' := (Finset.mem_filter.mp hb'G).2
      refine ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
        π.apply_symm_apply b'⟩
      · have := hgrp (π.symm b'); simpa [hgb'] using this.symm
      · have h1 := hdeg_map S (π.symm b'); rw [π.apply_symm_apply] at h1; rw [← h1]; exact hd1
  have hdtot_map : ∀ S : Finset (Fin n), dTotGrp blk grp g₀ (S.map σ.toEmbedding) = dTotGrp blk grp g₀ S := by
    intro S; unfold dTotGrp grpBlks; symm
    refine Finset.sum_bij (fun b _ => π b) ?_ ?_ ?_ ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgrp b).trans (Finset.mem_filter.mp hb).2⟩
    · intro _ _ _ _ h; exact π.injective h
    · intro b' hb'
      refine ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply b'⟩
      have := hgrp (π.symm b'); simpa [(Finset.mem_filter.mp hb').2] using this.symm
    · intro b _; exact (hdeg_map S b).symm
  have hlinner_map : ∀ S : Finset (Fin n),
      lInnerGrp blk grp g₀ (S.map σ.toEmbedding) = lInnerGrp blk grp g₀ S := by
    intro S; unfold lInnerGrp grpBlks; symm
    refine Finset.sum_bij (fun b _ => π b) ?_ ?_ ?_ ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgrp b).trans (Finset.mem_filter.mp hb).2⟩
    · intro _ _ _ _ h; exact π.injective h
    · intro b' hb'
      refine ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply b'⟩
      have := hgrp (π.symm b'); simpa [(Finset.mem_filter.mp hb').2] using this.symm
    · intro b _
      rw [hdeg_map S b, heq_sz (π b) b (hgrp b)]
  have houter_map : ∀ S : Finset (Fin n),
      isOuter blk grp g₀ (S.map σ.toEmbedding) ↔ isOuter blk grp g₀ S := by
    intro S; unfold isOuter; rw [hact_card, hdtot_map, hlinner_map]
  have hlight_card : ∀ S : Finset (Fin n),
      (lightBlks blk grp g₀ r (S.map σ.toEmbedding)).card = (lightBlks blk grp g₀ r S).card := by
    intro S; unfold lightBlks activeBlks grpBlks; symm
    refine Finset.card_bij (fun b _ => π b) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbA, hle⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbG, hd1⟩ := Finset.mem_filter.mp hbA
      have hgb := (Finset.mem_filter.mp hbG).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hgrp b).trans hgb⟩, by rw [hdeg_map]; exact hd1⟩, by rw [hdeg_map]; exact hle⟩
    · intro _ _ _ _ h; exact π.injective h
    · intro b' hb'
      obtain ⟨hb'A, hle⟩ := Finset.mem_filter.mp hb'
      obtain ⟨hb'G, hd1⟩ := Finset.mem_filter.mp hb'A
      have hgb' := (Finset.mem_filter.mp hb'G).2
      refine ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ?_⟩, ?_⟩, ?_⟩, π.apply_symm_apply b'⟩
      · have := hgrp (π.symm b'); simpa [hgb'] using this.symm
      · have h1 := hdeg_map S (π.symm b'); rw [π.apply_symm_apply] at h1; rw [← h1]; exact hd1
      · have h1 := hdeg_map S (π.symm b'); rw [π.apply_symm_apply] at h1; rw [← h1]; exact hle
  have halpha_map : ∀ S : Finset (Fin n),
      routeAlpha blk grp g₀ r (S.map σ.toEmbedding) j' = routeAlpha blk grp g₀ r S j := by
    intro S; unfold routeAlpha
    have hmem1 : j' ∈ S.map σ.toEmbedding ↔ j ∈ S := by
      rw [← hσj]; simp
    have hmem2 : blk j' ∈ lightBlks blk grp g₀ r (S.map σ.toEmbedding) ↔
        blk j ∈ lightBlks blk grp g₀ r S := by
      rw [← hσj, hblk j]; unfold lightBlks activeBlks grpBlks
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgrp, hdeg_map]
    by_cases hcond : j ∈ S ∧ blk j ∈ lightBlks blk grp g₀ r S
    · rw [if_pos hcond, if_pos ⟨hmem1.mpr hcond.1, hmem2.mpr hcond.2⟩,
        hlight_card S, ← hσj, hblk j, hdeg_map S (blk j)]
    · rw [if_neg hcond, if_neg (fun h => hcond ⟨hmem1.mp h.1, hmem2.mp h.2⟩)]
  have hgrp_symm : ∀ b, grp (π.symm b) = grp b := fun b => by
    have := hgrp (π.symm b); simpa using this.symm
  have hblk_symm : ∀ i, blk (σ.symm i) = π.symm (blk i) := fun i => by
    have h := hblk (σ.symm i); rw [σ.apply_symm_apply] at h
    exact π.eq_symm_apply.mpr h.symm
  unfold outerField
  refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSD, hjS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hm, hsh⟩ := (mem_outerShellSets blk grp g₀ r S).mp hSD
    refine Finset.mem_filter.mpr ⟨(mem_outerShellSets blk grp g₀ r (S.map σ.toEmbedding)).mpr
      ⟨(houter_map S).mpr hm, by rw [hact_card]; exact hsh⟩, Finset.mem_map.mpr ⟨j, hjS, hσj⟩⟩
  · intro S₁ _ S₂ _ heq
    ext i; have hi := Finset.ext_iff.mp heq (σ i)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hi
    constructor
    · intro h; rcases hi.mp ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
    · intro h; rcases hi.mpr ⟨i, h, rfl⟩ with ⟨i', hi', hEq⟩; exact (σ.injective hEq) ▸ hi'
  · intro S' hS'
    obtain ⟨hS'D, hj'S'⟩ := Finset.mem_filter.mp hS'
    let S := S'.map σ.symm.toEmbedding
    have hSmap : S.map σ.toEmbedding = S' := by ext i; simp [S]
    obtain ⟨hm', hsh'⟩ := (mem_outerShellSets blk grp g₀ r S').mp hS'D
    refine ⟨S, Finset.mem_filter.mpr ⟨(mem_outerShellSets blk grp g₀ r S).mpr
      ⟨(houter_map S).mp (hSmap.symm ▸ hm'), by rw [← hact_card S, hSmap]; exact hsh'⟩,
      Finset.mem_map.mpr ⟨j', hj'S', by simp [← hσj]⟩⟩, hSmap⟩
  · intro S _
    have hf_eq : fourier f (S.map σ.toEmbedding) = fourier f S :=
      fourier_eq_of_perm_gen (hsym σ.symm ⟨π.symm, hgrp_symm, hblk_symm⟩) fun i => by simp
    have hchi_eq : chi (S.erase j) x = chi ((S.map σ.toEmbedding).erase j') x' := by
      unfold chi
      refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi; obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => hne (σ.injective (h.trans hσj.symm)),
          Finset.mem_map.mpr ⟨i, hiS, rfl⟩⟩
      · intro _ _ _ _ h; exact σ.injective h
      · intro i' hi'; obtain ⟨hne', hi'M⟩ := Finset.mem_erase.mp hi'
        rcases Finset.mem_map.mp hi'M with ⟨i, hiS, rfl⟩
        exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hne' (h ▸ hσj), hiS⟩, rfl⟩
      · intro i hi; rw [hxx' i (Finset.ne_of_mem_erase hi)]
    rw [halpha_map S, hact_card S, hf_eq, hchi_eq]

private lemma exists_wreath_perm_swap_coord {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ grpCoords blk grp g₀) (hj₂ : j₂ ∈ grpCoords blk grp g₀) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin M)),
      (∀ b, grp (π b) = grp b) ∧ (∀ j, blk (σ j) = π (blk j)) ∧ σ j₁ = j₂ := by
  set b₁ := blk j₁
  set b₂ := blk j₂
  have hgb₁ : grp b₁ = g₀ := (Finset.mem_filter.mp hj₁).2
  have hgb₂ : grp b₂ = g₀ := (Finset.mem_filter.mp hj₂).2
  by_cases hb : b₁ = b₂
  · refine ⟨Equiv.swap j₁ j₂, Equiv.refl (Fin M), fun _ => rfl, fun j => ?_, Equiv.swap_apply_left j₁ j₂⟩
    have hblk_eq : blk j₁ = blk j₂ := hb
    by_cases h1 : j = j₁
    · rw [h1, Equiv.swap_apply_left, Equiv.refl_apply]; exact hblk_eq.symm
    · by_cases h2 : j = j₂
      · rw [h2, Equiv.swap_apply_right, Equiv.refl_apply]; exact hblk_eq
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have hcard_rest :
        Fintype.card {i : Fin n // blk i = b₁ ∧ i ≠ j₁} =
        Fintype.card {i : Fin n // blk i = b₂ ∧ i ≠ j₂} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have h1 : (Finset.univ.filter (fun i : Fin n => blk i = b₁ ∧ i ≠ j₁)).card =
          (blockSet blk b₁).card - 1 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => blk i = b₁ ∧ i ≠ j₁) =
            (blockSet blk b₁).erase j₁ := by
          ext i; simp [blockSet, Finset.mem_erase, and_comm]
        have hj₁B : j₁ ∈ blockSet blk b₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [hfilt, Finset.card_erase_of_mem hj₁B]
      have h2 : (Finset.univ.filter (fun i : Fin n => blk i = b₂ ∧ i ≠ j₂)).card =
          (blockSet blk b₂).card - 1 := by
        have hfilt : Finset.univ.filter (fun i : Fin n => blk i = b₂ ∧ i ≠ j₂) =
            (blockSet blk b₂).erase j₂ := by
          ext i; simp [blockSet, Finset.mem_erase, and_comm]
        have hj₂B : j₂ ∈ blockSet blk b₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [hfilt, Finset.card_erase_of_mem hj₂B]
      rw [h1, h2, heq_sz b₁ b₂ (hgb₁.trans hgb₂.symm)]
    let φ := Fintype.equivOfCardEq hcard_rest
    let π := Equiv.swap b₁ b₂
    let fσ : Fin n → Fin n := fun i =>
      if h1 : i = j₁ then j₂
      else if h2 : i = j₂ then j₁
      else if hb1 : blk i = b₁ then (φ ⟨i, hb1, h1⟩).1
      else if hb2 : blk i = b₂ then (φ.symm ⟨i, hb2, h2⟩).1
      else i
    have hne12 : j₂ ≠ j₁ := fun h => hb (congrArg blk h).symm
    have hinv : Function.Involutive fσ := by
      intro i
      by_cases h1 : i = j₁
      · rw [h1]; dsimp only [fσ]; rw [dif_pos rfl, dif_neg hne12, dif_pos rfl]
      · by_cases h2 : i = j₂
        · rw [h2]; dsimp only [fσ]; rw [dif_neg hne12, dif_pos rfl, dif_pos rfl]
        · by_cases hb1 : blk i = b₁
          · have hφ := (φ ⟨i, hb1, h1⟩).2
            have hne1 : (φ ⟨i, hb1, h1⟩).1 ≠ j₁ := fun h => hb ((congrArg blk h).symm.trans hφ.1)
            have hnb1 : blk (φ ⟨i, hb1, h1⟩).1 ≠ b₁ := fun h => hb (h.symm.trans hφ.1)
            have hstep1 : fσ i = (φ ⟨i, hb1, h1⟩).1 := by
              dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_pos hb1]
            rw [hstep1]; dsimp only [fσ]
            rw [dif_neg hne1, dif_neg hφ.2, dif_neg hnb1, dif_pos hφ.1]
            exact congrArg Subtype.val (φ.symm_apply_apply ⟨i, hb1, h1⟩)
          · by_cases hb2 : blk i = b₂
            · have hφ := (φ.symm ⟨i, hb2, h2⟩).2
              have hne2 : (φ.symm ⟨i, hb2, h2⟩).1 ≠ j₂ := fun h => hb (hφ.1.symm.trans (congrArg blk h))
              have hstep1 : fσ i = (φ.symm ⟨i, hb2, h2⟩).1 := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_pos hb2]
              rw [hstep1]; dsimp only [fσ]
              rw [dif_neg hφ.2, dif_neg hne2, dif_pos hφ.1]
              exact congrArg Subtype.val (φ.apply_symm_apply ⟨i, hb2, h2⟩)
            · dsimp only [fσ]
              rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2,
                dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2]
    let σ : Equiv.Perm (Fin n) := hinv.toPerm fσ
    refine ⟨σ, π, ?_, ?_, by simp [σ, fσ]⟩
    · intro b
      by_cases h1 : b = b₁
      · subst h1; simp [π, hgb₁, hgb₂]
      · by_cases h2 : b = b₂
        · subst h2; simp [π, hgb₁, hgb₂]
        · simp [π, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro i
      show blk (fσ i) = π (blk i)
      by_cases h1 : i = j₁
      · rw [h1]; dsimp only [fσ]; rw [dif_pos rfl]
        change b₂ = π b₁; simp [π]
      · by_cases h2 : i = j₂
        · rw [h2]; dsimp only [fσ]; rw [dif_neg hne12, dif_pos rfl]
          change b₁ = π b₂; simp [π]
        · by_cases hb1 : blk i = b₁
          · have hstep1 : fσ i = (φ ⟨i, hb1, h1⟩).1 := by
              dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_pos hb1]
            rw [hstep1, (φ ⟨i, hb1, h1⟩).2.1, hb1]; simp [π]
          · by_cases hb2 : blk i = b₂
            · have hstep1 : fσ i = (φ.symm ⟨i, hb2, h2⟩).1 := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_pos hb2]
              rw [hstep1, (φ.symm ⟨i, hb2, h2⟩).2.1, hb2]; simp [π]
            · have hstep1 : fσ i = i := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2]
              rw [hstep1]; simp [π, Equiv.swap_apply_of_ne_of_ne hb1 hb2]

private lemma exists_wreath_stabilizer_coord {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (x : Fin n → Bool) {j₁ j₂ : Fin n}
    (hj₁ : j₁ ∈ grpCoords blk grp g₀) (hj₂ : j₂ ∈ grpCoords blk grp g₀)
    (hwt : ((blockSet blk (blk j₁)).filter (fun i => x i = true)).card =
           ((blockSet blk (blk j₂)).filter (fun i => x i = true)).card)
    (hbit : x j₁ = x j₂) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin M)),
      (∀ b, grp (π b) = grp b) ∧ (∀ j, blk (σ j) = π (blk j)) ∧
      σ j₁ = j₂ ∧ (∀ i, x (σ i) = x i) := by
  set b₁ := blk j₁
  set b₂ := blk j₂
  have hgb₁ : grp b₁ = g₀ := (Finset.mem_filter.mp hj₁).2
  have hgb₂ : grp b₂ = g₀ := (Finset.mem_filter.mp hj₂).2
  by_cases hb : b₁ = b₂
  · refine ⟨Equiv.swap j₁ j₂, Equiv.refl (Fin M), fun _ => rfl, fun j => ?_,
      Equiv.swap_apply_left j₁ j₂, fun i => ?_⟩
    · have hblk_eq : blk j₁ = blk j₂ := hb
      by_cases h1 : j = j₁
      · rw [h1, Equiv.swap_apply_left, Equiv.refl_apply]; exact hblk_eq.symm
      · by_cases h2 : j = j₂
        · rw [h2, Equiv.swap_apply_right, Equiv.refl_apply]; exact hblk_eq
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases h1 : i = j₁
      · rw [h1, Equiv.swap_apply_left]; exact hbit.symm
      · by_cases h2 : i = j₂
        · rw [h2, Equiv.swap_apply_right]; exact hbit
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have hfib_card : ∀ c : Bool,
        Fintype.card {i : Fin n // blk i = b₁ ∧ i ≠ j₁ ∧ x i = c} =
        Fintype.card {i : Fin n // blk i = b₂ ∧ i ≠ j₂ ∧ x i = c} := by
      intro c
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have htot : ∀ (b : Fin M) (j₀ : Fin n), blk j₀ = b →
          (Finset.univ.filter (fun i : Fin n => blk i = b ∧ i ≠ j₀ ∧ x i = c)).card =
          ((blockSet blk b).filter (fun i => x i = c)).card - if x j₀ = c then 1 else 0 := by
        intro b j₀ hjb
        have hfilt : Finset.univ.filter (fun i : Fin n => blk i = b ∧ i ≠ j₀ ∧ x i = c) =
            ((blockSet blk b).filter (fun i => x i = c)).erase j₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, blockSet]
          tauto
        rw [hfilt]
        by_cases hxc : x j₀ = c
        · rw [if_pos hxc]
          exact Finset.card_erase_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩, hxc⟩)
        · rw [if_neg hxc, Nat.sub_zero]
          have hnot : j₀ ∉ (blockSet blk b).filter (fun i => x i = c) := by simp [hxc]
          rw [Finset.erase_eq_of_notMem hnot]
      rw [htot b₁ j₁ rfl, htot b₂ j₂ rfl, hbit]
      cases c with
      | true => rw [hwt]
      | false =>
        have hcomp : ∀ b : Fin M,
            ((blockSet blk b).filter (fun i => x i = false)).card +
            ((blockSet blk b).filter (fun i => x i = true)).card = (blockSet blk b).card := by
          intro b
          have := card_filter_add_card_filter_not (blockSet blk b) (fun i => x i = false)
          have heq : (blockSet blk b).filter (fun i => ¬ x i = false) =
              (blockSet blk b).filter (fun i => x i = true) := by
            ext i; simp
          rwa [heq] at this
        have hc1 := hcomp b₁
        have hc2 := hcomp b₂
        have hsz := heq_sz b₁ b₂ (hgb₁.trans hgb₂.symm)
        omega
    let R₁ := {i : Fin n // blk i = b₁ ∧ i ≠ j₁}
    let R₂ := {i : Fin n // blk i = b₂ ∧ i ≠ j₂}
    have hfib_sub : ∀ c : Bool,
        Fintype.card {u : R₁ // x u.1 = c} = Fintype.card {v : R₂ // x v.1 = c} := by
      intro c
      have h1 : Fintype.card {u : R₁ // x u.1 = c} =
          Fintype.card {i : Fin n // blk i = b₁ ∧ i ≠ j₁ ∧ x i = c} :=
        Fintype.card_congr
          { toFun := fun u => ⟨u.1.1, u.1.2.1, u.1.2.2, u.2⟩
            invFun := fun i => ⟨⟨i.1, i.2.1, i.2.2.1⟩, i.2.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have h2 : Fintype.card {v : R₂ // x v.1 = c} =
          Fintype.card {i : Fin n // blk i = b₂ ∧ i ≠ j₂ ∧ x i = c} :=
        Fintype.card_congr
          { toFun := fun v => ⟨v.1.1, v.1.2.1, v.1.2.2, v.2⟩
            invFun := fun i => ⟨⟨i.1, i.2.1, i.2.2.1⟩, i.2.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, h2, hfib_card c]
    let eMid := Equiv.sigmaCongrRight fun c : Bool => Fintype.equivOfCardEq (hfib_sub c)
    let φ : R₁ ≃ R₂ :=
      ((Equiv.sigmaFiberEquiv (fun u : R₁ => x u.1)).symm.trans eMid).trans
        (Equiv.sigmaFiberEquiv (fun v : R₂ => x v.1))
    have hφ_x : ∀ u : R₁, x (φ u).1 = x u.1 := by
      intro u
      have hmem : x (φ u).1 = (eMid ((Equiv.sigmaFiberEquiv (fun u : R₁ => x u.1)).symm u)).1 :=
        (eMid ((Equiv.sigmaFiberEquiv (fun u : R₁ => x u.1)).symm u)).2.2
      have hfst : (eMid ((Equiv.sigmaFiberEquiv (fun u : R₁ => x u.1)).symm u)).1 = x u.1 := by
        simp [eMid, Equiv.sigmaFiberEquiv]
      exact hmem.trans hfst
    have hφ_symm_x : ∀ v : R₂, x (φ.symm v).1 = x v.1 := fun v => by
      have h := hφ_x (φ.symm v); simpa using h.symm
    let π := Equiv.swap b₁ b₂
    let fσ : Fin n → Fin n := fun i =>
      if h1 : i = j₁ then j₂
      else if h2 : i = j₂ then j₁
      else if hb1 : blk i = b₁ then (φ ⟨i, hb1, h1⟩).1
      else if hb2 : blk i = b₂ then (φ.symm ⟨i, hb2, h2⟩).1
      else i
    have hne12 : j₂ ≠ j₁ := fun h => hb (congrArg blk h).symm
    have hinv : Function.Involutive fσ := by
      intro i
      by_cases h1 : i = j₁
      · rw [h1]; dsimp only [fσ]; rw [dif_pos rfl, dif_neg hne12, dif_pos rfl]
      · by_cases h2 : i = j₂
        · rw [h2]; dsimp only [fσ]; rw [dif_neg hne12, dif_pos rfl, dif_pos rfl]
        · by_cases hb1 : blk i = b₁
          · have hφ := (φ ⟨i, hb1, h1⟩).2
            have hne1 : (φ ⟨i, hb1, h1⟩).1 ≠ j₁ := fun h => hb ((congrArg blk h).symm.trans hφ.1)
            have hnb1 : blk (φ ⟨i, hb1, h1⟩).1 ≠ b₁ := fun h => hb (h.symm.trans hφ.1)
            have hstep1 : fσ i = (φ ⟨i, hb1, h1⟩).1 := by
              dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_pos hb1]
            rw [hstep1]; dsimp only [fσ]
            rw [dif_neg hne1, dif_neg hφ.2, dif_neg hnb1, dif_pos hφ.1]
            exact congrArg Subtype.val (φ.symm_apply_apply ⟨i, hb1, h1⟩)
          · by_cases hb2 : blk i = b₂
            · have hφ := (φ.symm ⟨i, hb2, h2⟩).2
              have hne2 : (φ.symm ⟨i, hb2, h2⟩).1 ≠ j₂ := fun h => hb (hφ.1.symm.trans (congrArg blk h))
              have hstep1 : fσ i = (φ.symm ⟨i, hb2, h2⟩).1 := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_pos hb2]
              rw [hstep1]; dsimp only [fσ]
              rw [dif_neg hφ.2, dif_neg hne2, dif_pos hφ.1]
              exact congrArg Subtype.val (φ.apply_symm_apply ⟨i, hb2, h2⟩)
            · dsimp only [fσ]
              rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2,
                dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2]
    let σ : Equiv.Perm (Fin n) := hinv.toPerm fσ
    refine ⟨σ, π, ?_, ?_, by simp [σ, fσ], ?_⟩
    · intro b
      by_cases h1 : b = b₁
      · subst h1; simp [π, hgb₁, hgb₂]
      · by_cases h2 : b = b₂
        · subst h2; simp [π, hgb₁, hgb₂]
        · simp [π, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro i
      show blk (fσ i) = π (blk i)
      by_cases h1 : i = j₁
      · rw [h1]; dsimp only [fσ]; rw [dif_pos rfl]
        change b₂ = π b₁; simp [π]
      · by_cases h2 : i = j₂
        · rw [h2]; dsimp only [fσ]; rw [dif_neg hne12, dif_pos rfl]
          change b₁ = π b₂; simp [π]
        · by_cases hb1 : blk i = b₁
          · have hstep1 : fσ i = (φ ⟨i, hb1, h1⟩).1 := by
              dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_pos hb1]
            rw [hstep1, (φ ⟨i, hb1, h1⟩).2.1, hb1]; simp [π]
          · by_cases hb2 : blk i = b₂
            · have hstep1 : fσ i = (φ.symm ⟨i, hb2, h2⟩).1 := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_pos hb2]
              rw [hstep1, (φ.symm ⟨i, hb2, h2⟩).2.1, hb2]; simp [π]
            · have hstep1 : fσ i = i := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2]
              rw [hstep1]; simp [π, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    · intro i
      show x (fσ i) = x i
      by_cases h1 : i = j₁
      · rw [h1]; dsimp only [fσ]; rw [dif_pos rfl]; exact hbit.symm
      · by_cases h2 : i = j₂
        · rw [h2]; dsimp only [fσ]; rw [dif_neg hne12, dif_pos rfl]; exact hbit
        · by_cases hb1 : blk i = b₁
          · have hstep1 : fσ i = (φ ⟨i, hb1, h1⟩).1 := by
              dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_pos hb1]
            rw [hstep1]; exact hφ_x ⟨i, hb1, h1⟩
          · by_cases hb2 : blk i = b₂
            · have hstep1 : fσ i = (φ.symm ⟨i, hb2, h2⟩).1 := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_pos hb2]
              rw [hstep1]; exact hφ_symm_x ⟨i, hb2, h2⟩
            · have hstep1 : fσ i = i := by
                dsimp only [fσ]; rw [dif_neg h1, dif_neg h2, dif_neg hb1, dif_neg hb2]
              rw [hstep1]


private def wtBlk {n M : ℕ} (blk : Fin n → Fin M) (b : Fin M) (x : Fin n → Bool) : ℕ :=
  ((blockSet blk b).filter (fun i => x i = true)).card

private noncomputable def qw (w u : ℕ) (c : Bool) : ℝ :=
  ((if c = false then w - u else u) * Nat.choose w u : ℝ) / ((w : ℝ) * (2 : ℝ) ^ w)

private noncomputable def pw (w u : ℕ) : ℝ :=
  (Nat.choose w u : ℝ) / (2 : ℝ) ^ w

private noncomputable def isTyp (w r u : ℕ) (c : Bool) : Prop :=
  Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ qw w u c

private def cntWt {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k) (g₀ : Fin k)
    (u : ℕ) (x : Fin n → Bool) : ℕ :=
  ((grpBlks grp g₀).filter (fun b => wtBlk blk b x = u)).card

private noncomputable def isBadOuter {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (w r : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ u ∈ Finset.range (w + 1),
    Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
    (cntWt blk grp g₀ u x : ℝ) < ((grpBlks grp g₀).card : ℝ) * pw w u / 2

private lemma outer_term1_bound {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x)
    (hm_pos : 0 < (grpBlks grp g₀).card) (hw : 1 ≤ w)
    (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w)
    (r : ℕ) (T : ℝ) (hT : 0 < T) :
    let G := grpCoords blk grp g₀
    let a := outerField blk grp g₀ f r
    let g : (Fin n → Bool) → ℝ := fun x => ∑ j ∈ G, sgn (x j) * phiClip T (a j x)
    let W := ∑ S ∈ outerShellSets blk grp g₀ r,
      fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ)
    avg (fun x => |g x| *
        (by classical exact if (∃ j ∈ G, isTyp w r (wtBlk blk (blk j) x) (x j) ∧ T < |a j x|) ∧
          ¬ isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) ≤
      (shellCr r ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r / T) * W := by
  classical
  intro G a g W
  set m := (grpBlks grp g₀).card
  set cr := shellCr r
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hw_r_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hcr_pos : 0 < cr := shellCr_pos r
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun S hS => by
    have hmem := (mem_outerShellSets blk grp g₀ r S).mp hS
    exact mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hmem.1.2.1)))
  let ev : (Fin n → Bool) → ℝ := fun x =>
    if (∃ j ∈ G, isTyp w r (wtBlk blk (blk j) x) (x j) ∧ T < |a j x|) ∧
      ¬ isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0
  have hpt_count : ∀ x : Fin n → Bool,
      (((m : ℝ) / 8) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) * ev x ≤
      ∑ j ∈ G, if T < |a j x| then (1 : ℝ) else 0 := by
    intro x
    by_cases hev : (∃ j ∈ G, isTyp w r (wtBlk blk (blk j) x) (x j) ∧ T < |a j x|) ∧
        ¬ isBadOuter blk grp g₀ w r x
    · have hev1 : ev x = 1 := if_pos hev
      rw [hev1, mul_one]
      rcases hev.1 with ⟨j₁, hj₁G, htyp, hTj₁⟩
      set u := wtBlk blk (blk j₁) x
      set c := x j₁
      have hgb₁ : blk j₁ ∈ grpBlks grp g₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₁G).2⟩
      have hbw₁ : (blockSet blk (blk j₁)).card = w := hsz (blk j₁) hgb₁
      have hu_le : u ≤ w := by
        rw [← hbw₁]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have hqw_le_pw : qw w u c ≤ pw w u := by
        unfold qw pw
        have hcoef : ((if c = false then w - u else u : ℕ) : ℝ) ≤ (w : ℝ) := by
          cases c <;> simp only [↓reduceIte, Bool.true_eq_false] <;> exact_mod_cast (by omega : _ ≤ w)
        have hrew : ((if c = false then w - u else u) * Nat.choose w u : ℝ) / ((w : ℝ) * (2 : ℝ) ^ w) =
            (((if c = false then w - u else u : ℕ) : ℝ) / (w : ℝ)) * ((Nat.choose w u : ℝ) / (2 : ℝ) ^ w) := by
          push_cast; ring
        rw [hrew]
        have hdiv : ((if c = false then w - u else u : ℕ) : ℝ) / (w : ℝ) ≤ 1 :=
          (div_le_one hw_r_pos).mpr hcoef
        nlinarith [div_nonneg (Nat.cast_nonneg (Nat.choose w u)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) w)]
      have hpw_ge : Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u :=
        le_trans htyp hqw_le_pw
      have hcnt_ge : (m : ℝ) * pw w u / 2 ≤ (cntWt blk grp g₀ u x : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hev.2 ⟨u, Finset.mem_range.mpr (by omega), hpw_ge, hlt⟩
      let Orb := G.filter (fun j₂ => wtBlk blk (blk j₂) x = u ∧ x j₂ = c)
      have hOrb_sub : ∀ j₂ ∈ Orb, T < |a j₂ x| := by
        intro j₂ hj₂
        obtain ⟨hj₂G, hwt₂, hbit₂⟩ := Finset.mem_filter.mp hj₂
        obtain ⟨σ, π, hgrpπ, hblkσ, hσj, hfix⟩ :=
          exists_wreath_stabilizer_coord blk grp g₀ heq_sz x hj₁G hj₂G hwt₂.symm hbit₂.symm
        have ha_eq : a j₁ x = a j₂ x :=
          outerField_wreath_equiv blk grp g₀ f heq_sz hsym r σ π hgrpπ hblkσ j₁ j₂ x x hσj
            (fun i _ => hfix i)
        rwa [← ha_eq]
      have hOrb_card : Orb.card = cntWt blk grp g₀ u x * (if c = false then w - u else u) := by
        have hfib : Orb.card =
            ∑ b ∈ (grpBlks grp g₀).filter (fun b => wtBlk blk b x = u),
              (Orb.filter (fun j => blk j = b)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext j
            simp only [Finset.mem_biUnion, Finset.mem_filter, Orb, G, grpBlks, grpCoords,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hgj, hwt, hc⟩; exact ⟨blk j, ⟨hgj, hwt⟩, ⟨⟨hgj, hwt, hc⟩, rfl⟩⟩
            · rintro ⟨_, _, h, _⟩; exact h
          · intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hterm : ∀ b ∈ (grpBlks grp g₀).filter (fun b => wtBlk blk b x = u),
            (Orb.filter (fun j => blk j = b)).card = if c = false then w - u else u := by
          intro b hb
          obtain ⟨hbM, hwtb⟩ := Finset.mem_filter.mp hb
          have hbw : (blockSet blk b).card = w := hsz b hbM
          have hgb : grp b = g₀ := (Finset.mem_filter.mp hbM).2
          have hset : Orb.filter (fun j => blk j = b) = (blockSet blk b).filter (fun j => x j = c) := by
            ext j; simp only [Finset.mem_filter, Orb, G, grpCoords, blockSet, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, _, hxc⟩, hjb⟩; exact ⟨hjb, hxc⟩
            · rintro ⟨hjb, hxc⟩; exact ⟨⟨hjb.symm ▸ hgb, hjb.symm ▸ hwtb, hxc⟩, hjb⟩
          rw [hset]
          cases c with
          | true => exact hwtb
          | false =>
            have hcomp := card_filter_add_card_filter_not (blockSet blk b) (fun j => x j = false)
            have heq : (blockSet blk b).filter (fun j => ¬ x j = false) =
                (blockSet blk b).filter (fun j => x j = true) := by ext j; simp
            rw [heq] at hcomp
            have htrue : ((blockSet blk b).filter (fun j => x j = true)).card = u := hwtb
            simp only [↓reduceIte]
            omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; rfl
      have hOrb_ge : ((m : ℝ) / 8) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) ≤ (Orb.card : ℝ) := by
        have hcast : (Orb.card : ℝ) =
            (cntWt blk grp g₀ u x : ℝ) * ((if c = false then w - u else u : ℕ) : ℝ) := by
          rw [hOrb_card]; push_cast; rfl
        have hmc_nn : (0 : ℝ) ≤ ((if c = false then w - u else u : ℕ) : ℝ) := Nat.cast_nonneg _
        have hstep1 : ((m : ℝ) / 2) * (w : ℝ) * qw w u c ≤ (Orb.card : ℝ) := by
          rw [hcast]
          have heq : ((m : ℝ) / 2) * (w : ℝ) * qw w u c =
              ((m : ℝ) * pw w u / 2) * ((if c = false then w - u else u : ℕ) : ℝ) := by
            unfold qw pw; push_cast; field_simp [ne_of_gt hw_r_pos]
          rw [heq]
          exact mul_le_mul_of_nonneg_right hcnt_ge hmc_nn
        have hstep2 : ((m : ℝ) / 8) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) ≤
            ((m : ℝ) / 2) * (w : ℝ) * (Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1))) := by
          have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
          have hratio : (1 / 2 : ℝ) ≤ (w : ℝ) / ((w : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          have hrew : ((m : ℝ) / 2) * (w : ℝ) * (Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1))) =
              ((m : ℝ) / 4) * ((w : ℝ) / ((w : ℝ) + 1)) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) := by
            field_simp [show (w : ℝ) + 1 ≠ 0 by linarith]; ring
          rw [hrew]
          have h1 : ((m : ℝ) / 8) ≤ ((m : ℝ) / 4) * ((w : ℝ) / ((w : ℝ) + 1)) := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        exact le_trans hstep2 (le_trans (mul_le_mul_of_nonneg_left htyp
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _))) hstep1)
      have hOrb_le_sum : (Orb.card : ℝ) ≤ ∑ j ∈ G, if T < |a j x| then (1 : ℝ) else 0 := by
        calc (Orb.card : ℝ) = ∑ _j ∈ Orb, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ j ∈ Orb, if T < |a j x| then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun j hj => (if_pos (hOrb_sub j hj)).symm
          _ ≤ ∑ j ∈ G, if T < |a j x| then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                split_ifs <;> norm_num
      exact le_trans hOrb_ge hOrb_le_sum
    · have hev0 : ev x = 0 := if_neg hev
      rw [hev0, mul_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hev_avg_le :
      avg ev ≤ (16 * cr * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) / ((m : ℝ) * T ^ 2)) * W := by
    have h1 := avg_mono hpt_count
    rw [avg_const_mul, avg_sum] at h1
    have hmarkov : ∀ j ∈ G,
        avg (fun x => if T < |a j x| then (1 : ℝ) else 0) ≤ avg (fun x => a j x ^ 2) / T ^ 2 := by
      intro j _
      have hrew : avg (fun x => (1 / T ^ 2) * a j x ^ 2) = avg (fun x => a j x ^ 2) / T ^ 2 := by
        rw [avg_const_mul, one_div_mul_eq_div]
      rw [← hrew]; refine avg_mono fun x => ?_
      split_ifs with hlt
      · rw [one_div_mul_eq_div, one_le_div (by positivity)]
        exact sq_le_sq.mpr (by rw [abs_of_pos hT]; exact le_of_lt hlt)
      · positivity
    have hsum_m : ∑ j ∈ G, avg (fun x => if T < |a j x| then (1 : ℝ) else 0) ≤
        (2 * cr / T ^ 2) * W := by
      calc ∑ j ∈ G, avg (fun x => if T < |a j x| then (1 : ℝ) else 0)
          ≤ ∑ j ∈ G, avg (fun x => a j x ^ 2) / T ^ 2 := Finset.sum_le_sum hmarkov
        _ = (∑ j ∈ G, avg (fun x => a j x ^ 2)) / T ^ 2 := (Finset.sum_div _ _ _).symm
        _ ≤ (2 * cr * W) / T ^ 2 := div_le_div_of_nonneg_right (outerField_l2_sum_le blk grp g₀ f r) (by positivity)
        _ = (2 * cr / T ^ 2) * W := by ring
    have hcomb := le_trans h1 hsum_m
    have hpos_fac : 0 < ((m : ℝ) / 8) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) := by positivity
    rw [← le_div_iff₀' hpos_fac] at hcomb
    refine le_trans hcomb (le_of_eq ?_)
    have hexp_inv : (Real.exp (-(3 / 10 : ℝ) * (r : ℝ)))⁻¹ = Real.exp ((3 / 10 : ℝ) * (r : ℝ)) := by
      rw [← Real.exp_neg]; congr 1; ring
    have hne_exp : Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [← hexp_inv]
    field_simp [ne_of_gt hm_r_pos, ne_of_gt hT, hne_exp]
    ring
  have hg_l2 := outerField_hodge_l2_le blk grp g₀ f r T (le_of_lt hT)
  have hcs := avg_mul_le_sqrt (fun x => |g x|) ev
  have hev_sq : (fun x => ev x ^ 2) = ev := by
    funext x; dsimp only [ev]; split_ifs <;> norm_num
  have hg_abs_sq : (fun x => |g x| ^ 2) = fun x => g x ^ 2 := by funext x; exact sq_abs (g x)
  rw [hg_abs_sq, hev_sq] at hcs
  have hprod_le :
      ((cr ^ 2 / 20) * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
        ((16 * cr * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) / ((m : ℝ) * T ^ 2)) * W) ≤
      ((cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r / T) * W) ^ 2 := by
    have hcr3 : (cr ^ (3 / 2 : ℝ)) ^ 2 = cr ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hcr_pos)]
      norm_num
    have hexp2 : Real.exp ((3 / 20 : ℝ) * (r : ℝ)) ^ 2 = Real.exp ((3 / 10 : ℝ) * (r : ℝ)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : ((1 / Real.sqrt 2) ^ r) ^ 2 = 1 / (2 : ℝ) ^ r := by
      rw [← pow_mul, mul_comm r 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div_pow]
    have hrhs_eq :
        ((cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r / T) * W) ^ 2 =
        cr ^ 3 * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) * (1 / (2 : ℝ) ^ r) / T ^ 2 * W ^ 2 := by
      calc _ = (cr ^ (3 / 2 : ℝ)) ^ 2 * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) ^ 2 *
              ((1 / Real.sqrt 2) ^ r) ^ 2 / T ^ 2 * W ^ 2 := by ring
        _ = _ := by rw [hcr3, hexp2, hsq2]
    have hlhs_eq :
        ((cr ^ 2 / 20) * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
          ((16 * cr * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) / ((m : ℝ) * T ^ 2)) * W) =
        (4 / 5 : ℝ) * (cr ^ 3 * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) * (1 / (2 : ℝ) ^ r) / T ^ 2 * W ^ 2) := by
      field_simp [ne_of_gt hm_r_pos, ne_of_gt hT]; ring
    rw [hrhs_eq, hlhs_eq]
    have hnn : 0 ≤ cr ^ 3 * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) * (1 / (2 : ℝ) ^ r) / T ^ 2 * W ^ 2 := by
      positivity
    linarith
  calc avg (fun x => |g x| * ev x)
      ≤ Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg ev) := hcs
    _ ≤ Real.sqrt ((cr ^ 2 / 20) * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
          Real.sqrt ((16 * cr * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) / ((m : ℝ) * T ^ 2)) * W) :=
        mul_le_mul (Real.sqrt_le_sqrt hg_l2) (Real.sqrt_le_sqrt hev_avg_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (((cr ^ 2 / 20) * ((m : ℝ) / (2 : ℝ) ^ r) * W) *
          ((16 * cr * Real.exp ((3 / 10 : ℝ) * (r : ℝ)) / ((m : ℝ) * T ^ 2)) * W)) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (((cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) *
          (1 / Real.sqrt 2) ^ r / T) * W) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = (cr ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r / T) * W :=
        Real.sqrt_sq (by positivity)

private lemma outer_term2_bound {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x)
    (hm_pos : 0 < (grpBlks grp g₀).card) (hw : 1 ≤ w)
    (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w)
    (r : ℕ) (T : ℝ) (hT : 0 < T) :
    let G := grpCoords blk grp g₀
    let a := outerField blk grp g₀ f r
    let gRare : (Fin n → Bool) → ℝ := fun x =>
      ∑ j ∈ G, (by classical exact if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then sgn (x j) * phiClip T (a j x) else 0)
    let W := ∑ S ∈ outerShellSets blk grp g₀ r,
      fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ)
    avg (fun x => |gRare x|) ≤
      ((shellCr r / 2) * (3 : ℝ) ^ (Nat.floor (shellCr r / 20)) *
        Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) / T) * W := by
  classical
  intro G a gRare W
  set m := (grpBlks grp g₀).card
  set cr := shellCr r
  set D := outerShellSets blk grp g₀ r
  obtain ⟨b₀, hb₀M⟩ := Finset.card_pos.mp hm_pos
  have hbw₀ : (blockSet blk b₀).card = w := hsz b₀ hb₀M
  obtain ⟨j₀, hj₀B⟩ := Finset.card_pos.mp (by omega : 0 < (blockSet blk b₀).card)
  have hblk_j₀ : blk j₀ = b₀ := (Finset.mem_filter.mp hj₀B).2
  have hj₀G : j₀ ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hblk_j₀.symm ▸ (Finset.mem_filter.mp hb₀M).2⟩
  have hG_card : G.card = m * w := by
    have hfib : G.card = ∑ b ∈ grpBlks grp g₀, (G.filter (fun j => blk j = b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, G, grpCoords, grpBlks, Finset.mem_univ, true_and]
        constructor
        · intro h; exact ⟨blk j, h, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    have hterm : ∀ b ∈ grpBlks grp g₀, (G.filter (fun j => blk j = b)).card = w := by
      intro b hb
      have hset : G.filter (fun j => blk j = b) = blockSet blk b := by
        ext j; simp only [Finset.mem_filter, G, grpCoords, blockSet, Finset.mem_univ, true_and]
        have hgb : grp b = g₀ := (Finset.mem_filter.mp hb).2
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hgb, h⟩⟩
      rw [hset, hsz b hb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsym_j : ∀ j ∈ G,
      avg (fun x => a j x ^ 2) = avg (fun x => a j₀ x ^ 2) ∧
      avg (fun x => a j x ^ 2 * (if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then (1 : ℝ) else 0)) =
      avg (fun x => a j₀ x ^ 2 * (if ¬ isTyp w r (wtBlk blk b₀ x) (x j₀) then (1 : ℝ) else 0)) := by
    intro j hj
    obtain ⟨σ, π, hgrpπ, hblkσ, hσj⟩ := exists_wreath_perm_swap_coord blk grp g₀ heq_sz hj hj₀G
    have hπb : π (blk j) = b₀ := by rw [← hblkσ j, hσj, hblk_j₀]
    have hwtσ : ∀ x, wtBlk blk (blk j) (x ∘ σ) = wtBlk blk b₀ x := by
      intro x; unfold wtBlk
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi; obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hit⟩
        rw [hblkσ i, (Finset.mem_filter.mp hiB).2, hπb]
      · intro _ _ _ _ h; exact σ.injective h
      · intro i' hi'; obtain ⟨hi'B, hit⟩ := Finset.mem_filter.mp hi'
        refine ⟨σ.symm i', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
          σ.apply_symm_apply i'⟩
        · have h1 := hblkσ (σ.symm i'); rw [σ.apply_symm_apply, (Finset.mem_filter.mp hi'B).2, ← hπb] at h1
          exact π.injective h1.symm
        · simpa using hit
    let eSwap : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => x ∘ σ
        invFun := fun x => x ∘ σ.symm
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have ha_eq : ∀ x, a j (x ∘ σ) = a j₀ x := fun x =>
      outerField_wreath_equiv blk grp g₀ f heq_sz hsym r σ π hgrpπ hblkσ j j₀ (x ∘ σ) x hσj fun _ _ => rfl
    constructor
    · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
      exact Finset.sum_congr rfl fun x _ => by change a j (x ∘ σ) ^ 2 = a j₀ x ^ 2; rw [ha_eq x]
    · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
      exact Finset.sum_congr rfl fun x _ => by
        change a j (x ∘ σ) ^ 2 * (if ¬ isTyp w r (wtBlk blk (blk j) (x ∘ σ)) (x (σ j)) then (1 : ℝ) else 0) =
          a j₀ x ^ 2 * (if ¬ isTyp w r (wtBlk blk b₀ x) (x j₀) then (1 : ℝ) else 0)
        rw [ha_eq x, hwtσ x, hσj]
  have hmw_a0_le : ((m * w : ℕ) : ℝ) * avg (fun x => a j₀ x ^ 2) ≤ 2 * cr * W := by
    calc ((m * w : ℕ) : ℝ) * avg (fun x => a j₀ x ^ 2)
        = ∑ _j ∈ G, avg (fun x => a j₀ x ^ 2) := by rw [Finset.sum_const, hG_card, nsmul_eq_mul]
      _ = ∑ j ∈ G, avg (fun x => a j x ^ 2) := Finset.sum_congr rfl fun j hj => (hsym_j j hj).1.symm
      _ ≤ 2 * cr * W := outerField_l2_sum_le blk grp g₀ f r
  have hstep1 :
      avg (fun x => |gRare x|) ≤
      (((m * w : ℕ) : ℝ) / (4 * T)) *
        avg (fun x => a j₀ x ^ 2 * (if ¬ isTyp w r (wtBlk blk b₀ x) (x j₀) then (1 : ℝ) else 0)) := by
    have hpt : ∀ x, |gRare x| ≤
        ∑ j ∈ G, (1 / (4 * T)) *
          (a j x ^ 2 * (if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then (1 : ℝ) else 0)) := by
      intro x
      calc |gRare x|
          ≤ ∑ j ∈ G, |if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then sgn (x j) * phiClip T (a j x) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ G, (1 / (4 * T)) *
              (a j x ^ 2 * (if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hnot : ¬ isTyp w r (wtBlk blk (blk j) x) (x j)
            · rw [if_pos hnot, if_pos hnot, abs_mul, abs_sgn, one_mul, mul_one, one_div_mul_eq_div]
              exact abs_phiClip_le_sq_div hT (a j x)
            · rw [if_neg hnot, if_neg hnot]; simp
    calc avg (fun x => |gRare x|)
        ≤ avg (fun x => ∑ j ∈ G, (1 / (4 * T)) *
            (a j x ^ 2 * (if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then (1 : ℝ) else 0))) := avg_mono hpt
      _ = (1 / (4 * T)) * ∑ j ∈ G,
            avg (fun x => a j x ^ 2 * (if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then (1 : ℝ) else 0)) := by
          rw [avg_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => avg_const_mul _ _
      _ = (1 / (4 * T)) * ∑ _j ∈ G,
            avg (fun x => a j₀ x ^ 2 * (if ¬ isTyp w r (wtBlk blk b₀ x) (x j₀) then (1 : ℝ) else 0)) := by
          congr 1; exact Finset.sum_congr rfl fun j hj => (hsym_j j hj).2
      _ = (((m * w : ℕ) : ℝ) / (4 * T)) *
            avg (fun x => a j₀ x ^ 2 * (if ¬ isTyp w r (wtBlk blk b₀ x) (x j₀) then (1 : ℝ) else 0)) := by
          rw [Finset.sum_const, hG_card, nsmul_eq_mul]; ring
  -- Split cube into block B₀ and complement B₀c
  set B₀ := blockSet blk b₀
  let B₀c := Finset.univ \ B₀
  let n' := B₀c.card
  let eB : Fin w ≃ {i : Fin n // i ∈ B₀} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hbw₀])).symm
  let eBc : Fin n' ≃ {i : Fin n // i ∈ B₀c} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eSplit : Fin w ⊕ Fin n' ≃ Fin n :=
    { toFun := Sum.elim (fun p => (eB p : Fin n)) (fun q => (eBc q : Fin n))
      invFun := fun i =>
        if hi : i ∈ B₀ then Sum.inl (eB.symm ⟨i, hi⟩)
        else Sum.inr (eBc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl p => simp [(eB p).2]
        | inr q =>
          have hnot : (eBc q : Fin n) ∉ B₀ := (Finset.mem_sdiff.mp (eBc q).2).2
          simp [hnot]
      right_inv := fun i => by by_cases hi : i ∈ B₀ <;> simp [hi] }
  let eCube : ((Fin w → Bool) × (Fin n' → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun p i => Sum.elim p.1 p.2 (eSplit.symm i)
      invFun := fun x => (fun p => x (eSplit (Sum.inl p)), fun q => x (eSplit (Sum.inr q)))
      left_inv := fun ⟨y, z⟩ => by ext p <;> simp
      right_inv := fun x => by
        funext i; dsimp only
        cases hs : eSplit.symm i with
        | inl p => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply]
        | inr q => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply] }
  have hwn' : w + n' = n := by
    have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := B₀) (t := Finset.univ))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ B₀), Finset.card_univ, Fintype.card_fin, hbw₀] at h
    exact h.symm
  have havg_split : ∀ F : (Fin n → Bool) → ℝ,
      avg F = avg (fun z : Fin n' → Bool => avg (fun y : Fin w → Bool => F (eCube (y, z)))) := by
    intro F; unfold avg
    rw [← Equiv.sum_comp eCube F, Fintype.sum_prod_type_right, ← Finset.sum_div, div_div,
      ← pow_add, hwn']
  let q₀ : Fin w := eB.symm ⟨j₀, hj₀B⟩
  have hwt_cube : ∀ y z, wtBlk blk b₀ (eCube (y, z)) = wt y := by
    intro y z; unfold wtBlk wt; symm
    refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
    · intro p hp
      have heq : eCube (y, z) (eB p : Fin n) = y p := by
        change Sum.elim y z (eSplit.symm (eSplit (Sum.inl p))) = y p; simp
      exact Finset.mem_filter.mpr ⟨(eB p).2, heq.trans (Finset.mem_filter.mp hp).2⟩
    · intro _ _ _ _ h; exact eB.injective (Subtype.ext h)
    · intro i hi; obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
      refine ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have heq : eCube (y, z) i = y (eB.symm ⟨i, hiB⟩) := by
        have hiB' : i ∈ B₀ := hiB
        change Sum.elim y z (eSplit.symm i) = y (eB.symm ⟨i, hiB⟩); simp [eSplit, hiB']
      exact heq.symm.trans hit
  have hbit_cube : ∀ y z, eCube (y, z) j₀ = y q₀ := fun y z => by
    change Sum.elim y z (eSplit.symm j₀) = y q₀; simp [eSplit, hj₀B, q₀]
  have hsanov : avg (fun y : Fin w → Bool => if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0) ≤
      Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) := by
    unfold avg
    have hwt_mem : ∀ y : Fin w → Bool, wt y ∈ Finset.range (w + 1) := by
      intro y; rw [Finset.mem_range]
      have hle : wt y ≤ w := by
        calc wt y ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = w := by simp
      omega
    have hsplit :
        (∑ y : Fin w → Bool, if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ w =
        ∑ u ∈ Finset.range (w + 1), ∑ c : Bool,
          if ¬ isTyp w r u c then qw w u c else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (w + 1)) (g := wt) (fun y _ => hwt_mem y),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset Bool))
        (g := fun y : Fin w → Bool => y q₀) (fun _ _ => Finset.mem_univ _), Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfilt : (Finset.univ.filter (fun y : Fin w → Bool => wt y = u)).filter (fun y => y q₀ = c) =
          Finset.univ.filter (fun y : Fin w → Bool => wt y = u ∧ y q₀ = c) := by
        ext y; simp
      rw [hfilt]
      have hcongr : (∑ y ∈ Finset.univ.filter (fun y : Fin w → Bool => wt y = u ∧ y q₀ = c),
            if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0) =
          ∑ _y ∈ Finset.univ.filter (fun y : Fin w → Bool => wt y = u ∧ y q₀ = c),
            if ¬ isTyp w r u c then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun y hy => by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2; rw [h1, h2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_wt_and_bit_eq hw q₀ u c]
      by_cases hnot : ¬ isTyp w r u c
      · rw [if_pos hnot, if_pos hnot, mul_one]
        unfold qw; rw [div_div]
      · rw [if_neg hnot, if_neg hnot]; simp
    rw [hsplit]
    calc ∑ u ∈ Finset.range (w + 1), ∑ c : Bool, (if ¬ isTyp w r u c then qw w u c else 0)
        ≤ ∑ _u ∈ Finset.range (w + 1), ∑ _c : Bool,
            Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun c _ => ?_
          by_cases hnot : ¬ isTyp w r u c
          · rw [if_pos hnot]; exact le_of_lt (not_le.mp hnot)
          · rw [if_neg hnot]; positivity
      _ = Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Finset.card_range, nsmul_eq_mul]
          have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
          push_cast; field_simp [ne_of_gt hw1]
  have hslice_deg : ∀ (z : Fin n' → Bool) (U : Finset (Fin w)),
      Nat.floor (cr / 20) < U.card → fhat (fun y : Fin w → Bool => a j₀ (eCube (y, z))) U = 0 := by
    intro z U hU
    have hchi_split : ∀ (S : Finset (Fin n)) (y : Fin w → Bool),
        chi S (eCube (y, z)) =
          chi (Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S)) y *
          chi (Finset.univ.filter (fun q : Fin n' => (eBc q : Fin n) ∈ S)) z := by
      intro S y
      have hdisj : Disjoint (S ∩ B₀) (S ∩ B₀c) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
      have hun : (S ∩ B₀) ∪ (S ∩ B₀c) = S := by ext i; by_cases hi : i ∈ B₀ <;> simp [B₀c, hi]
      unfold chi; conv_lhs => rw [← hun]
      rw [Finset.prod_union hdisj]; congr 1
      · symm
        refine Finset.prod_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eB p).2⟩
        · intro _ _ _ _ h; exact eB.injective (Subtype.ext h)
        · intro i hi; obtain ⟨hiS, hiB⟩ := Finset.mem_inter.mp hi
          exact ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        · intro p _
          change sgn (y p) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inl p)))); simp
      · symm
        refine Finset.prod_bij (fun q _ => (eBc q : Fin n)) ?_ ?_ ?_ ?_
        · intro q hq; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hq).2, (eBc q).2⟩
        · intro _ _ _ _ h; exact eBc.injective (Subtype.ext h)
        · intro i hi; obtain ⟨hiS, hiBc⟩ := Finset.mem_inter.mp hi
          exact ⟨eBc.symm ⟨i, hiBc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        · intro q _
          change sgn (z q) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inr q)))); simp
    unfold fhat
    have hexp : (fun y : Fin w → Bool => a j₀ (eCube (y, z)) * chi U y) =
        fun y : Fin w → Bool =>
          ∑ S ∈ D.filter (fun S => j₀ ∈ S),
            (routeAlpha blk grp g₀ r S j₀ *
              Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S *
              chi (Finset.univ.filter (fun q : Fin n' => (eBc q : Fin n) ∈ S.erase j₀)) z) *
            (chi (Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S.erase j₀)) y * chi U y) := by
      funext y; dsimp only [a]; unfold outerField; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by rw [hchi_split (S.erase j₀) y]; ring
    rw [hexp, avg_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [avg_const_mul, avg_chi_mul]
    by_cases hlight : b₀ ∈ lightBlks blk grp g₀ r S
    · have hd_le : degB blk b₀ S ≤ Nat.floor (cr / 20) := (Finset.mem_filter.mp hlight).2
      have hcard_le : (Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S.erase j₀)).card ≤
          degB blk b₀ S := by
        have h1 : (Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S.erase j₀)).card ≤
            (Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S)).card :=
          Finset.card_le_card fun p hp =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).2⟩
        have h2 : (Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S)).card = degB blk b₀ S := by
          unfold degB
          refine Finset.card_bij (fun p _ => (eB p : Fin n)) ?_ ?_ ?_
          · intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
              (Finset.mem_filter.mp (eB p).2).2⟩
          · intro _ _ _ _ h; exact eB.injective (Subtype.ext h)
          · intro i hi; obtain ⟨hiS, hib⟩ := Finset.mem_filter.mp hi
            have hiB : i ∈ B₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib⟩
            exact ⟨eB.symm ⟨i, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        omega
      have hne : Finset.univ.filter (fun p : Fin w => (eB p : Fin n) ∈ S.erase j₀) ≠ U := by
        intro heq; rw [heq] at hcard_le; omega
      rw [if_neg hne, mul_zero]
    · have ha0 : routeAlpha blk grp g₀ r S j₀ = 0 := by
        unfold routeAlpha; rw [hblk_j₀]; simp [hlight]
      rw [ha0]; ring
  have hstep2 :
      avg (fun x => a j₀ x ^ 2 * (if ¬ isTyp w r (wtBlk blk b₀ x) (x j₀) then (1 : ℝ) else 0)) ≤
      ((3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ))) *
        avg (fun x => a j₀ x ^ 2) := by
    rw [havg_split, havg_split (fun x => a j₀ x ^ 2), ← avg_const_mul]
    refine avg_mono fun z => ?_
    have hrew : (fun y : Fin w → Bool =>
        a j₀ (eCube (y, z)) ^ 2 *
          (if ¬ isTyp w r (wtBlk blk b₀ (eCube (y, z))) (eCube (y, z) j₀) then (1 : ℝ) else 0)) =
        fun y : Fin w → Bool =>
          a j₀ (eCube (y, z)) ^ 2 * (if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0) := by
      funext y; rw [hwt_cube y z, hbit_cube y z]
    rw [hrew]
    have hcs := avg_mul_le_sqrt (fun y : Fin w → Bool => a j₀ (eCube (y, z)) ^ 2)
      (fun y : Fin w → Bool => if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0)
    have hpow4 : (fun y : Fin w → Bool => (a j₀ (eCube (y, z)) ^ 2) ^ 2) =
        fun y : Fin w → Bool => a j₀ (eCube (y, z)) ^ 4 := by funext y; ring
    have hind_sq : (fun y : Fin w → Bool => (if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0) ^ 2) =
        fun y : Fin w → Bool => if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0 := by
      funext y; split_ifs <;> norm_num
    rw [hpow4, hind_sq] at hcs
    have hbon := bonami_4_2_deg_le (fun y : Fin w → Bool => a j₀ (eCube (y, z))) (hslice_deg z)
    have hsq_sanov :
        Real.sqrt (avg (fun y : Fin w → Bool => if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0)) ≤
        Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hsanov
      have hexp : Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) = Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp, Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at h1
      exact h1
    calc avg (fun y : Fin w → Bool =>
          a j₀ (eCube (y, z)) ^ 2 * (if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0))
        ≤ Real.sqrt (avg (fun y : Fin w → Bool => a j₀ (eCube (y, z)) ^ 4)) *
          Real.sqrt (avg (fun y : Fin w → Bool => if ¬ isTyp w r (wt y) (y q₀) then (1 : ℝ) else 0)) := hcs
      _ ≤ ((3 : ℝ) ^ (Nat.floor (cr / 20)) * avg (fun y : Fin w → Bool => a j₀ (eCube (y, z)) ^ 2)) *
          Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) :=
          mul_le_mul hbon hsq_sanov (Real.sqrt_nonneg _)
            (mul_nonneg (by positivity) (avg_nonneg fun _ => sq_nonneg _))
      _ = ((3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ))) *
          avg (fun y : Fin w → Bool => a j₀ (eCube (y, z)) ^ 2) := by ring
  calc avg (fun x => |gRare x|)
      ≤ (((m * w : ℕ) : ℝ) / (4 * T)) *
          (((3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ))) *
            avg (fun x => a j₀ x ^ 2)) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = ((3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) / (4 * T)) *
          (((m * w : ℕ) : ℝ) * avg (fun x => a j₀ x ^ 2)) := by ring
    _ ≤ ((3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) / (4 * T)) *
          (2 * cr * W) :=
        mul_le_mul_of_nonneg_left hmw_a0_le (by positivity)
    _ = ((cr / 2) * (3 : ℝ) ^ (Nat.floor (cr / 20)) * Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) / T) * W := by ring

private lemma outer_margin_nonneg {r : ℕ} (hr56 : 56 ≤ r) :
    0 ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) /
        (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) - shellCr r * Real.log 3 / 40 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr56
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have he1_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog3_le : Real.log 3 ≤ 11 / 10 := by
    have hpow : (3 : ℝ) ^ 10 < Real.exp 11 := by
      have h1 : (2.718 : ℝ) ^ 11 < Real.exp 1 ^ 11 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at h1; norm_num at h1 ⊢; linarith
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
  have h2pow : (2 : ℝ) ^ (56 + j) = Real.exp (((56 + j : ℕ) : ℝ) * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hrew : (1 / 32 : ℝ) * (2 : ℝ) ^ (56 + j) * Real.exp (-(3 / 10 : ℝ) * ((56 + j : ℕ) : ℝ)) /
      (2 * Real.exp ((10 / 27 : ℝ) * shellCr (56 + j))) =
      (1 / 64 : ℝ) * Real.exp (((56 + j : ℕ) : ℝ) * (Real.log 2 - 3 / 10) -
        (10 / 27 : ℝ) * shellCr (56 + j)) := by
    rw [h2pow, mul_assoc (1 / 32 : ℝ), ← Real.exp_add, mul_div_mul_comm, ← Real.exp_sub]; congr 1
    · norm_num
    · congr 1; ring
  rw [hrew]
  have hexp_ge : 7 + (13 / 100 : ℝ) * (j : ℝ) ≤
      ((56 + j : ℕ) : ℝ) * (Real.log 2 - 3 / 10) - (10 / 27 : ℝ) * shellCr (56 + j) := by
    unfold shellCr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have he7 : (1088 : ℝ) ≤ Real.exp 7 := by
    have h7 : (2.718 : ℝ) ^ 7 < Real.exp 7 := by
      have := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 7 ≠ 0)
      rw [← Real.exp_nat_mul, mul_one] at this; exact this
    norm_num at h7 ⊢; linarith
  have hj_lin : 1 + (13 / 100 : ℝ) * (j : ℝ) ≤ Real.exp ((13 / 100 : ℝ) * (j : ℝ)) := by
    linarith [Real.add_one_le_exp ((13 / 100 : ℝ) * (j : ℝ))]
  have hterm_ge : (17 : ℝ) * (1 + (13 / 100 : ℝ) * (j : ℝ)) ≤
      (1 / 64 : ℝ) * Real.exp (((56 + j : ℕ) : ℝ) * (Real.log 2 - 3 / 10) -
        (10 / 27 : ℝ) * shellCr (56 + j)) :=
    calc (17 : ℝ) * (1 + (13 / 100 : ℝ) * (j : ℝ))
        = (1 / 64 : ℝ) * (1088 * (1 + (13 / 100 : ℝ) * (j : ℝ))) := by ring
      _ ≤ (1 / 64 : ℝ) * (Real.exp 7 * Real.exp ((13 / 100 : ℝ) * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul he7 hj_lin (by positivity) (by positivity)) (by norm_num)
      _ = (1 / 64 : ℝ) * Real.exp (7 + (13 / 100 : ℝ) * (j : ℝ)) := by rw [Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge) (by norm_num)
  have hbon_le : shellCr (56 + j) * Real.log 3 / 40 ≤ (12 / 10 : ℝ) + (2 / 100 : ℝ) * (j : ℝ) := by
    have h1 : shellCr (56 + j) * Real.log 3 ≤ shellCr (56 + j) * (11 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog3_le (le_of_lt (shellCr_pos (56 + j)))
    unfold shellCr at h1 ⊢; push_cast at h1 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma outer_grpCoords_card {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w) :
    (grpCoords blk grp g₀).card = (grpBlks grp g₀).card * w := by
  set G := grpCoords blk grp g₀
  have hfib : G.card = ∑ b ∈ grpBlks grp g₀, (G.filter (fun j => blk j = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, G, grpCoords, grpBlks, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨blk j, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib]
  have hterm : ∀ b ∈ grpBlks grp g₀, (G.filter (fun j => blk j = b)).card = w := by
    intro b hb
    have hset : G.filter (fun j => blk j = b) = blockSet blk b := by
      ext j; simp only [Finset.mem_filter, G, grpCoords, blockSet, Finset.mem_univ, true_and]
      have hgb : grp b = g₀ := (Finset.mem_filter.mp hb).2
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hgb, h⟩⟩
    rw [hset, hsz b hb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma outer_term3_slice_bound {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (hw : 1 ≤ w) (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w)
    (r : ℕ) (hD_ne : (outerShellSets blk grp g₀ r).Nonempty) (j₀ : Fin n) :
    let a := outerField blk grp g₀ f r
    let cr := shellCr r
    let wUp := 2 * Real.exp ((10 / 27 : ℝ) * cr)
    avg (fun x => a j₀ x ^ 2 * (by classical exact if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) ≤
      (Real.sqrt wUp *
        Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
          cr * Real.log 3 / 40))) *
      avg (fun x => a j₀ x ^ 2) := by
  classical
  intro a cr wUp
  set m := (grpBlks grp g₀).card
  set G := grpCoords blk grp g₀
  set D := outerShellSets blk grp g₀ r
  obtain ⟨S₀, hS₀⟩ := hD_ne
  have hS₀_mem := (mem_outerShellSets blk grp g₀ r S₀).mp hS₀
  have hr56 : 56 ≤ r := outer_r_ge_56 blk grp g₀ hS₀_mem.1 hS₀_mem.2
  have hw_le_wUp : (w : ℝ) + 1 ≤ wUp :=
    outer_width_le_wUp blk grp g₀ hw hsz hS₀_mem.1 hS₀_mem.2
  have hm2r : 2 ^ r ≤ m := by
    have h1 : 2 ^ r * 1 ≤ 2 ^ r * sBlk blk grp g₀ S₀ := Nat.mul_le_mul_left _ hS₀_mem.1.1
    exact le_trans (by simpa using h1) hS₀_mem.2.2.2.1
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos (by norm_num) r
  have hm2r_ge1 : (1 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
    rw [one_le_div h2r_pos]; exact_mod_cast hm2r
  have hwUp_pos : 0 < wUp := mul_pos (by norm_num) (Real.exp_pos _)
  have hG_card : G.card = m * w := outer_grpCoords_card blk grp g₀ hsz
  let Gc := Finset.univ \ G
  let n' := Gc.card
  let eM : Fin m ≃ {b : Fin M // b ∈ grpBlks grp g₀} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eW : (p : Fin m) → Fin w ≃ {j : Fin n // j ∈ blockSet blk (eM p).1} := fun p =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsz (eM p).1 (eM p).2])).symm
  let eProdG : (Fin m × Fin w) ≃ {j : Fin n // j ∈ G} :=
    { toFun := fun ⟨p, q⟩ => ⟨(eW p q).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp (eW p q).2).2).symm ▸ (Finset.mem_filter.mp (eM p).2).2⟩⟩
      invFun := fun ⟨j, hj⟩ =>
        let p := eM.symm ⟨blk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
        have hjb : j ∈ blockSet blk (eM p).1 := by
          have h1 : (eM p).1 = blk j := congrArg Subtype.val (eM.apply_symm_apply _)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩
        (p, (eW p).symm ⟨j, hjb⟩)
      left_inv := fun ⟨p, q⟩ => by
        have hblk_eq : blk (eW p q).1 = (eM p).1 := (Finset.mem_filter.mp (eW p q).2).2
        have hp_eq : eM.symm ⟨blk (eW p q).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hblk_eq.symm ▸ (Finset.mem_filter.mp (eM p).2).2⟩⟩ = p := by
          apply eM.injective; apply Subtype.ext; simp [hblk_eq]
        apply Prod.ext
        · exact hp_eq
        · dsimp only
          generalize_proofs h1 h2
          revert h2
          rw [hp_eq]
          intro h2
          exact (eW p).symm_apply_apply q
      right_inv := fun ⟨j, hj⟩ => by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val ((eW _).apply_symm_apply _) }
  let eG : Fin (m * w) ≃ {j : Fin n // j ∈ G} := finProdFinEquiv.symm.trans eProdG
  let eGc : Fin n' ≃ {j : Fin n // j ∈ Gc} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eSplit : Fin (m * w) ⊕ Fin n' ≃ Fin n :=
    { toFun := Sum.elim (fun p => (eG p : Fin n)) (fun q => (eGc q : Fin n))
      invFun := fun i =>
        if hi : i ∈ G then Sum.inl (eG.symm ⟨i, hi⟩)
        else Sum.inr (eGc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl p => simp [(eG p).2]
        | inr q =>
          have hnot : (eGc q : Fin n) ∉ G := (Finset.mem_sdiff.mp (eGc q).2).2
          simp [hnot]
      right_inv := fun i => by by_cases hi : i ∈ G <;> simp [hi] }
  let eCube : ((Fin (m * w) → Bool) × (Fin n' → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun p i => Sum.elim p.1 p.2 (eSplit.symm i)
      invFun := fun x => (fun p => x (eSplit (Sum.inl p)), fun q => x (eSplit (Sum.inr q)))
      left_inv := fun ⟨y, z⟩ => by ext p <;> simp
      right_inv := fun x => by
        funext i; dsimp only
        cases hs : eSplit.symm i with
        | inl p => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply]
        | inr q => dsimp only [Sum.elim]; rw [← hs, eSplit.apply_symm_apply] }
  have hmwn' : m * w + n' = n := by
    have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := G) (t := Finset.univ))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ, Fintype.card_fin, hG_card] at h
    exact h.symm
  have havg_split : ∀ F : (Fin n → Bool) → ℝ,
      avg F = avg (fun z : Fin n' → Bool => avg (fun y : Fin (m * w) → Bool => F (eCube (y, z)))) := by
    intro F; unfold avg
    rw [← Equiv.sum_comp eCube F, Fintype.sum_prod_type_right, ← Finset.sum_div, div_div,
      ← pow_add, hmwn']
  set Dglob := Nat.floor ((cr / 40) * ((m : ℝ) / (2 : ℝ) ^ r))
  have hslice_deg : ∀ (z : Fin n' → Bool) (U : Finset (Fin (m * w))),
      Dglob < U.card → fhat (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z))) U = 0 := by
    intro z U hU
    have hchi_split : ∀ (S : Finset (Fin n)) (y : Fin (m * w) → Bool),
        chi S (eCube (y, z)) =
          chi (Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S)) y *
          chi (Finset.univ.filter (fun q : Fin n' => (eGc q : Fin n) ∈ S)) z := by
      intro S y
      have hdisj : Disjoint (S ∩ G) (S ∩ Gc) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
      have hun : (S ∩ G) ∪ (S ∩ Gc) = S := by ext i; by_cases hi : i ∈ G <;> simp [Gc, hi]
      unfold chi; conv_lhs => rw [← hun]
      rw [Finset.prod_union hdisj]; congr 1
      · symm
        refine Finset.prod_bij (fun p _ => (eG p : Fin n)) ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eG p).2⟩
        · intro _ _ _ _ h; exact eG.injective (Subtype.ext h)
        · intro i hi; obtain ⟨hiS, hiG⟩ := Finset.mem_inter.mp hi
          exact ⟨eG.symm ⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        · intro p _
          change sgn (y p) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inl p)))); simp
      · symm
        refine Finset.prod_bij (fun q _ => (eGc q : Fin n)) ?_ ?_ ?_ ?_
        · intro q hq; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hq).2, (eGc q).2⟩
        · intro _ _ _ _ h; exact eGc.injective (Subtype.ext h)
        · intro i hi; obtain ⟨hiS, hiGc⟩ := Finset.mem_inter.mp hi
          exact ⟨eGc.symm ⟨i, hiGc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
        · intro q _
          change sgn (z q) = sgn (Sum.elim y z (eSplit.symm (eSplit (Sum.inr q)))); simp
    unfold fhat
    have hexp : (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z)) * chi U y) =
        fun y : Fin (m * w) → Bool =>
          ∑ S ∈ D.filter (fun S => j₀ ∈ S),
            (routeAlpha blk grp g₀ r S j₀ *
              Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S *
              chi (Finset.univ.filter (fun q : Fin n' => (eGc q : Fin n) ∈ S.erase j₀)) z) *
            (chi (Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S.erase j₀)) y * chi U y) := by
      funext y; dsimp only [a]; unfold outerField; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by rw [hchi_split (S.erase j₀) y]; ring
    rw [hexp, avg_sum]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [avg_const_mul, avg_chi_mul]
    have hSD := (Finset.mem_filter.mp hS).1
    have hmem := (mem_outerShellSets blk grp g₀ r S).mp hSD
    have hd_le_fl : dTotGrp blk grp g₀ S ≤ Dglob := by
      apply Nat.le_floor
      have hlog := log_choose_le_shellCr_mul hmem.2
      have h1 : (dTotGrp blk grp g₀ S : ℝ) ≤ (cr / 40) * (sBlk blk grp g₀ S : ℝ) := by
        linarith [hmem.1.2.2.1, hlog]
      have hs_le : (sBlk blk grp g₀ S : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ r := by
        rw [le_div_iff₀ h2r_pos]
        have : sBlk blk grp g₀ S * 2 ^ r ≤ m := by linarith [hmem.2.2.2.1]
        exact_mod_cast this
      exact le_trans h1 (mul_le_mul_of_nonneg_left hs_le (by linarith [shellCr_pos r]))
    have hcard_le : (Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S.erase j₀)).card ≤
        dTotGrp blk grp g₀ S := by
      rw [dTotGrp_eq_card_inter]
      have h1 : (Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S.erase j₀)).card ≤
          (Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S)).card :=
        Finset.card_le_card fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).2⟩
      have h2 : (Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S)).card = (S ∩ G).card := by
        refine Finset.card_bij (fun p _ => (eG p : Fin n)) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eG p).2⟩
        · intro _ _ _ _ h; exact eG.injective (Subtype.ext h)
        · intro i hi; obtain ⟨hiS, hiG⟩ := Finset.mem_inter.mp hi
          exact ⟨eG.symm ⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiS⟩, by simp⟩
      exact le_trans h1 (le_of_eq h2)
    have hne : Finset.univ.filter (fun p : Fin (m * w) => (eG p : Fin n) ∈ S.erase j₀) ≠ U := by
      intro heq; rw [heq] at hcard_le; omega
    rw [if_neg hne, mul_zero]
  let eMW : (Fin m → Fin w → Bool) ≃ (Fin (m * w) → Bool) :=
    { toFun := fun Y k => Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun y p q => y (finProdFinEquiv (p, q))
      left_inv := fun Y => by funext p q; simp
      right_inv := fun y => by funext k; exact congrArg y (finProdFinEquiv.apply_symm_apply k) }
  have heG_apply : ∀ p q, (eG (finProdFinEquiv (p, q)) : Fin n) = (eW p q).1 := fun p q => by
    dsimp only [eG]; rw [Equiv.trans_apply, finProdFinEquiv.symm_apply_apply]; rfl
  have heCube_apply : ∀ (Y : Fin m → Fin w → Bool) (z : Fin n' → Bool) (p : Fin m) (q : Fin w),
      eCube (eMW Y, z) (eW p q).1 = Y p q := fun Y z p q => by
    change Sum.elim (eMW Y) z (eSplit.symm (eW p q).1) = Y p q
    rw [← heG_apply p q]
    change Sum.elim (eMW Y) z (eSplit.symm (eSplit (Sum.inl (finProdFinEquiv (p, q))))) = Y p q
    rw [eSplit.symm_apply_apply]
    change Y (finProdFinEquiv.symm (finProdFinEquiv (p, q))).1
        (finProdFinEquiv.symm (finProdFinEquiv (p, q))).2 = Y p q
    rw [finProdFinEquiv.symm_apply_apply]
  have hwt_cube_blk : ∀ (Y : Fin m → Fin w → Bool) (z : Fin n' → Bool) (p : Fin m),
      wtBlk blk (eM p).1 (eCube (eMW Y, z)) = wt (Y p) := fun Y z p => by
    unfold wtBlk wt; symm
    refine Finset.card_bij (fun q _ => (eW p q).1) ?_ ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨(eW p q).2, (heCube_apply Y z p q).trans (Finset.mem_filter.mp hq).2⟩
    · intro _ _ _ _ h; exact (eW p).injective (Subtype.ext h)
    · intro j hj; obtain ⟨hjB, hjt⟩ := Finset.mem_filter.mp hj
      let q := (eW p).symm ⟨j, hjB⟩
      have hj_eq : (eW p q).1 = j := congrArg Subtype.val ((eW p).apply_symm_apply _)
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← heCube_apply Y z p q, hj_eq]; exact hjt⟩, hj_eq⟩
  have hcnt_cube : ∀ (Y : Fin m → Fin w → Bool) (z : Fin n' → Bool) (u : ℕ),
      cntWt blk grp g₀ u (eCube (eMW Y, z)) =
      (Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card := by
    intro Y z u; unfold cntWt; symm
    refine Finset.card_bij (fun p _ => (eM p).1) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(eM p).2, (hwt_cube_blk Y z p).trans (Finset.mem_filter.mp hp).2⟩
    · intro _ _ _ _ h; exact eM.injective (Subtype.ext h)
    · intro b hb; obtain ⟨hbM, hwtu⟩ := Finset.mem_filter.mp hb
      let p := eM.symm ⟨b, hbM⟩
      have hbp : (eM p).1 = b := congrArg Subtype.val (eM.apply_symm_apply _)
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← hwt_cube_blk Y z p, hbp]; exact hwtu⟩, hbp⟩
  have hchern_slice : ∀ z : Fin n' → Bool,
      avg (fun y : Fin (m * w) → Bool => if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0) ≤
      wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (16 * wUp)) := by
    intro z
    unfold avg
    rw [← Equiv.sum_comp eMW]
    have hpt : ∀ Y : Fin m → Fin w → Bool,
        (if isBadOuter blk grp g₀ w r (eCube (eMW Y, z)) then (1 : ℝ) else 0) ≤
        ∑ u ∈ Finset.range (w + 1),
          if Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
            ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
          then (1 : ℝ) else 0 := by
      intro Y
      by_cases hbad : isBadOuter blk grp g₀ w r (eCube (eMW Y, z))
      · rw [if_pos hbad]
        rcases hbad with ⟨u, hu, hpw, hlt⟩
        rw [hcnt_cube Y z u] at hlt
        have hle := Finset.single_le_sum
          (f := fun u : ℕ => if Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
            ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
            then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hu
        rw [if_pos ⟨hpw, hlt⟩] at hle
        exact hle
      · rw [if_neg hbad]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h2mw_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m * w) := pow_nonneg (by norm_num) (m * w)
    have hw1_pos : (0 : ℝ) < 2 * ((w : ℝ) + 1) := by have : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w; linarith
    calc (∑ Y : Fin m → Fin w → Bool,
            if isBadOuter blk grp g₀ w r (eCube (eMW Y, z)) then (1 : ℝ) else 0) / (2 : ℝ) ^ (m * w)
        ≤ (∑ Y : Fin m → Fin w → Bool, ∑ u ∈ Finset.range (w + 1),
            if Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
              ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
            then (1 : ℝ) else 0) / (2 : ℝ) ^ (m * w) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun Y _ => hpt Y) h2mw_nn
      _ = ∑ u ∈ Finset.range (w + 1),
            (∑ Y : Fin m → Fin w → Bool,
              if Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
                ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
              then (1 : ℝ) else 0) / (2 : ℝ) ^ (m * w) := by
          rw [Finset.sum_comm, Finset.sum_div]
      _ ≤ ∑ _u ∈ Finset.range (w + 1),
            Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (16 * wUp)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hpw : Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u
          · have hcongr :
                (∑ Y : Fin m → Fin w → Bool,
                  if Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
                    ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
                  then (1 : ℝ) else 0) =
                ∑ Y : Fin m → Fin w → Bool,
                  if ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
                  then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun Y _ => by simp only [hpw, true_and]
            rw [hcongr]
            have hch := chernoff_bin_lower_le m w u
            have hpw_ge : Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * wUp) ≤ pw w u :=
              le_trans (div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hw1_pos
                (by linarith)) hpw
            refine le_trans hch (Real.exp_le_exp.mpr ?_)
            have h1 : (m : ℝ) * (Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * wUp)) ≤ (m : ℝ) * pw w u :=
              mul_le_mul_of_nonneg_left hpw_ge (Nat.cast_nonneg m)
            have hrew : -((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (16 * wUp) =
                -((m : ℝ) * (Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * wUp))) / 8 := by ring
            unfold pw at h1; rw [hrew]; linarith
          · have h0 : (∑ Y : Fin m → Fin w → Bool,
                if Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / (2 * ((w : ℝ) + 1)) ≤ pw w u ∧
                  ((Finset.univ.filter (fun p : Fin m => wt (Y p) = u)).card : ℝ) < (m : ℝ) * pw w u / 2
                then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun Y _ => by simp only [hpw, false_and, ↓reduceIte]
            rw [h0, zero_div]
            exact le_of_lt (Real.exp_pos _)
      _ = ((w : ℝ) + 1) * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (16 * wUp)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (16 * wUp)) :=
          mul_le_mul_of_nonneg_right hw_le_wUp (le_of_lt (Real.exp_pos _))
  have hmargin_nn :
      0 ≤ (1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp - cr * Real.log 3 / 40 :=
    outer_margin_nonneg hr56
  rw [havg_split, havg_split (fun x => a j₀ x ^ 2), ← avg_const_mul]
  refine avg_mono fun z => ?_
  have hcs := avg_mul_le_sqrt (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z)) ^ 2)
    (fun y : Fin (m * w) → Bool => if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0)
  have hpow4 : (fun y : Fin (m * w) → Bool => (a j₀ (eCube (y, z)) ^ 2) ^ 2) =
      fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z)) ^ 4 := by funext y; ring
  have hind_sq : (fun y : Fin (m * w) → Bool =>
      (if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0) ^ 2) =
      fun y : Fin (m * w) → Bool => if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0 := by
    funext y; split_ifs <;> norm_num
  rw [hpow4, hind_sq] at hcs
  have hbon := bonami_4_2_deg_le (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z))) (hslice_deg z)
  have h3_le : (3 : ℝ) ^ Dglob ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * (cr * Real.log 3 / 40)) := by
    have hfl : (Dglob : ℝ) ≤ (cr / 40) * ((m : ℝ) / (2 : ℝ) ^ r) :=
      Nat.floor_le (mul_nonneg (div_nonneg (le_of_lt (shellCr_pos r)) (by norm_num))
        (div_nonneg (Nat.cast_nonneg m) (le_of_lt h2r_pos)))
    calc (3 : ℝ) ^ Dglob = Real.exp ((Dglob : ℝ) * Real.log 3) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num) Dglob)]
      _ ≤ Real.exp (((cr / 40) * ((m : ℝ) / (2 : ℝ) ^ r)) * Real.log 3) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfl (Real.log_nonneg (by norm_num)))
      _ = Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * (cr * Real.log 3 / 40)) := by congr 1; ring
  have hsq_ch :
      Real.sqrt (avg (fun y : Fin (m * w) → Bool =>
        if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0)) ≤
      Real.sqrt wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp)) := by
    have h1 := Real.sqrt_le_sqrt (hchern_slice z)
    have hexp : Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (16 * wUp)) =
        Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp, Real.sqrt_mul (le_of_lt hwUp_pos),
      Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at h1
    exact h1
  have hprod_exp :
      Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * (cr * Real.log 3 / 40)) *
        Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp)) ≤
      Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
        cr * Real.log 3 / 40)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hrew : ((m : ℝ) / (2 : ℝ) ^ r) * (cr * Real.log 3 / 40) +
          (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp)) =
        -(((m : ℝ) / (2 : ℝ) ^ r) *
          ((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
            cr * Real.log 3 / 40)) := by
      have h2ne : (2 : ℝ) ^ r ≠ 0 := ne_of_gt h2r_pos
      have hwne : wUp ≠ 0 := ne_of_gt hwUp_pos
      field_simp [h2ne, hwne]; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_right hm2r_ge1 hmargin_nn
    linarith
  have hcoef_le :
      (3 : ℝ) ^ Dglob *
        (Real.sqrt wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp))) ≤
      Real.sqrt wUp *
        Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
          cr * Real.log 3 / 40)) := by
    calc _ ≤ Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * (cr * Real.log 3 / 40)) *
            (Real.sqrt wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp))) :=
          mul_le_mul_of_nonneg_right h3_le (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _)))
      _ = Real.sqrt wUp * (Real.exp (((m : ℝ) / (2 : ℝ) ^ r) * (cr * Real.log 3 / 40)) *
            Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod_exp (Real.sqrt_nonneg _)
  calc avg (fun y : Fin (m * w) → Bool =>
        a j₀ (eCube (y, z)) ^ 2 * (if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0))
      ≤ Real.sqrt (avg (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z)) ^ 4)) *
        Real.sqrt (avg (fun y : Fin (m * w) → Bool =>
          if isBadOuter blk grp g₀ w r (eCube (y, z)) then (1 : ℝ) else 0)) := hcs
    _ ≤ ((3 : ℝ) ^ Dglob * avg (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z)) ^ 2)) *
        (Real.sqrt wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp))) :=
        mul_le_mul hbon hsq_ch (Real.sqrt_nonneg _)
          (mul_nonneg (pow_nonneg (by norm_num) Dglob) (avg_nonneg fun _ => sq_nonneg _))
    _ = ((3 : ℝ) ^ Dglob *
          (Real.sqrt wUp * Real.exp (-((m : ℝ) * Real.exp (-(3 / 10 : ℝ) * (r : ℝ))) / (32 * wUp)))) *
        avg (fun y : Fin (m * w) → Bool => a j₀ (eCube (y, z)) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef_le (avg_nonneg fun _ => sq_nonneg _)

private lemma outer_term3_bound {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x)
    (hm_pos : 0 < (grpBlks grp g₀).card) (hw : 1 ≤ w)
    (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w)
    (r : ℕ) (hD_ne : (outerShellSets blk grp g₀ r).Nonempty) (T : ℝ) (hT : 0 < T) :
    let G := grpCoords blk grp g₀
    let a := outerField blk grp g₀ f r
    let g : (Fin n → Bool) → ℝ := fun x => ∑ j ∈ G, sgn (x j) * phiClip T (a j x)
    let cr := shellCr r
    let wUp := 2 * Real.exp ((10 / 27 : ℝ) * cr)
    let W := ∑ S ∈ outerShellSets blk grp g₀ r,
      fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ)
    avg (fun x => |g x| * (by classical exact if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) ≤
      ((cr / 2) * Real.sqrt wUp *
        Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
          cr * Real.log 3 / 40)) / T) * W := by
  classical
  intro G a g cr wUp W
  set m := (grpBlks grp g₀).card
  obtain ⟨b₀, hb₀M⟩ := Finset.card_pos.mp hm_pos
  have hbw₀ : (blockSet blk b₀).card = w := hsz b₀ hb₀M
  obtain ⟨j₀, hj₀B⟩ := Finset.card_pos.mp (by omega : 0 < (blockSet blk b₀).card)
  have hj₀G : j₀ ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((Finset.mem_filter.mp hj₀B).2).symm ▸ (Finset.mem_filter.mp hb₀M).2⟩
  have hG_card : G.card = m * w := outer_grpCoords_card blk grp g₀ hsz
  have hsym_j : ∀ j ∈ G,
      avg (fun x => a j x ^ 2) = avg (fun x => a j₀ x ^ 2) ∧
      avg (fun x => a j x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) =
      avg (fun x => a j₀ x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
    intro j hj
    obtain ⟨σ, π, hgrpπ, hblkσ, hσj⟩ := exists_wreath_perm_swap_coord blk grp g₀ heq_sz hj hj₀G
    have hcntσ : ∀ u x, cntWt blk grp g₀ u (x ∘ σ) = cntWt blk grp g₀ u x := by
      intro u x; unfold cntWt
      have hwt_b : ∀ b : Fin M, wtBlk blk b (x ∘ σ) = wtBlk blk (π b) x := by
        intro b; unfold wtBlk
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; obtain ⟨hiB, hit⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hit⟩
          rw [hblkσ i, (Finset.mem_filter.mp hiB).2]
        · intro _ _ _ _ h; exact σ.injective h
        · intro i' hi'; obtain ⟨hi'B, hit⟩ := Finset.mem_filter.mp hi'
          refine ⟨σ.symm i', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
            σ.apply_symm_apply i'⟩
          · have h1 := hblkσ (σ.symm i'); rw [σ.apply_symm_apply, (Finset.mem_filter.mp hi'B).2] at h1
            exact π.injective h1.symm
          · simpa using hit
      refine Finset.card_bij (fun b _ => π b) ?_ ?_ ?_
      · intro b hb; obtain ⟨hbM, hwtu⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hgrpπ b).trans (Finset.mem_filter.mp hbM).2⟩, by rw [← hwt_b b, hwtu]⟩
      · intro _ _ _ _ h; exact π.injective h
      · intro b' hb'; obtain ⟨hb'M, hwtu⟩ := Finset.mem_filter.mp hb'
        refine ⟨π.symm b', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
          π.apply_symm_apply b'⟩
        · have := hgrpπ (π.symm b'); simpa [(Finset.mem_filter.mp hb'M).2] using this.symm
        · rw [hwt_b (π.symm b'), π.apply_symm_apply]; exact hwtu
    have hbadσ : ∀ x, isBadOuter blk grp g₀ w r (x ∘ σ) ↔ isBadOuter blk grp g₀ w r x := by
      intro x; unfold isBadOuter; simp_rw [hcntσ]
    let eSwap : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => x ∘ σ
        invFun := fun x => x ∘ σ.symm
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    have ha_eq : ∀ x, a j (x ∘ σ) = a j₀ x := fun x =>
      outerField_wreath_equiv blk grp g₀ f heq_sz hsym r σ π hgrpπ hblkσ j j₀ (x ∘ σ) x hσj fun _ _ => rfl
    constructor
    · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
      exact Finset.sum_congr rfl fun x _ => by change a j (x ∘ σ) ^ 2 = a j₀ x ^ 2; rw [ha_eq x]
    · unfold avg; rw [← Equiv.sum_comp eSwap]; congr 1
      exact Finset.sum_congr rfl fun x _ => by
        change a j (x ∘ σ) ^ 2 * (if isBadOuter blk grp g₀ w r (x ∘ σ) then (1 : ℝ) else 0) =
          a j₀ x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)
        rw [ha_eq x, hbadσ x]
  have hmw_a0_le : ((m * w : ℕ) : ℝ) * avg (fun x => a j₀ x ^ 2) ≤ 2 * cr * W := by
    calc ((m * w : ℕ) : ℝ) * avg (fun x => a j₀ x ^ 2)
        = ∑ _j ∈ G, avg (fun x => a j₀ x ^ 2) := by rw [Finset.sum_const, hG_card, nsmul_eq_mul]
      _ = ∑ j ∈ G, avg (fun x => a j x ^ 2) := Finset.sum_congr rfl fun j hj => (hsym_j j hj).1.symm
      _ ≤ 2 * cr * W := outerField_l2_sum_le blk grp g₀ f r
  have hstep1 :
      avg (fun x => |g x| * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) ≤
      (((m * w : ℕ) : ℝ) / (4 * T)) *
        avg (fun x => a j₀ x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
    have hpt : ∀ x, |g x| * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0) ≤
        ∑ j ∈ G, (1 / (4 * T)) *
          (a j x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
      intro x
      have hind_nn : (0 : ℝ) ≤ if isBadOuter blk grp g₀ w r x then 1 else 0 := by
        split_ifs <;> norm_num
      have hg_le : |g x| ≤ ∑ j ∈ G, a j x ^ 2 / (4 * T) :=
        calc |g x|
            ≤ ∑ j ∈ G, |sgn (x j) * phiClip T (a j x)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ G, |phiClip T (a j x)| :=
              Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_sgn, one_mul]
          _ ≤ ∑ j ∈ G, a j x ^ 2 / (4 * T) :=
              Finset.sum_le_sum fun j _ => abs_phiClip_le_sq_div hT (a j x)
      calc |g x| * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)
          ≤ (∑ j ∈ G, a j x ^ 2 / (4 * T)) * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_right hg_le hind_nn
        _ = ∑ j ∈ G, (1 / (4 * T)) *
              (a j x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    calc avg (fun x => |g x| * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0))
        ≤ avg (fun x => ∑ j ∈ G, (1 / (4 * T)) *
            (a j x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0))) := avg_mono hpt
      _ = (1 / (4 * T)) * ∑ j ∈ G,
            avg (fun x => a j x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
          rw [avg_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => avg_const_mul _ _
      _ = (1 / (4 * T)) * ∑ _j ∈ G,
            avg (fun x => a j₀ x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
          congr 1; exact Finset.sum_congr rfl fun j hj => (hsym_j j hj).2
      _ = (((m * w : ℕ) : ℝ) / (4 * T)) *
            avg (fun x => a j₀ x ^ 2 * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0)) := by
          rw [Finset.sum_const, hG_card, nsmul_eq_mul]; ring
  have hstep2 := outer_term3_slice_bound blk grp g₀ f hw hsz r hD_ne j₀
  calc avg (fun x => |g x| * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0))
      ≤ (((m * w : ℕ) : ℝ) / (4 * T)) *
          ((Real.sqrt wUp *
            Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
              cr * Real.log 3 / 40))) * avg (fun x => a j₀ x ^ 2)) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2
          (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (le_of_lt hT))))
    _ = (Real.sqrt wUp *
          Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
            cr * Real.log 3 / 40)) / (4 * T)) *
          (((m * w : ℕ) : ℝ) * avg (fun x => a j₀ x ^ 2)) := by ring
    _ ≤ (Real.sqrt wUp *
          Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
            cr * Real.log 3 / 40)) / (4 * T)) * (2 * cr * W) :=
        mul_le_mul_of_nonneg_left hmw_a0_le
          (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _)))
            (mul_nonneg (by norm_num) (le_of_lt hT)))
    _ = ((cr / 2) * Real.sqrt wUp *
          Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) / wUp -
            cr * Real.log 3 / 40)) / T) * W := by ring

private lemma outer_shell_l1_bound {n M k w : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x)
    (hm_pos : 0 < (grpBlks grp g₀).card) (hw : 1 ≤ w)
    (hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w)
    (r : ℕ) (T : ℝ) (hT : 0 < T) :
    let G := grpCoords blk grp g₀
    let a := outerField blk grp g₀ f r
    let g : (Fin n → Bool) → ℝ := fun x => ∑ j ∈ G, sgn (x j) * phiClip T (a j x)
    let W := ∑ S ∈ outerShellSets blk grp g₀ r,
      fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ)
    avg (fun x => |g x|) ≤ (outerMr r / T) * W := by
  classical
  intro G a g W
  by_cases hD_ne : (outerShellSets blk grp g₀ r).Nonempty
  · obtain ⟨S₀, hS₀⟩ := hD_ne
    have hS₀_mem := (mem_outerShellSets blk grp g₀ r S₀).mp hS₀
    have hr56 : 56 ≤ r := outer_r_ge_56 blk grp g₀ hS₀_mem.1 hS₀_mem.2
    let gRare : (Fin n → Bool) → ℝ := fun x =>
      ∑ j ∈ G, if ¬ isTyp w r (wtBlk blk (blk j) x) (x j) then sgn (x j) * phiClip T (a j x) else 0
    have hpt_split : ∀ x : Fin n → Bool,
        |g x| ≤
          |g x| * (if (∃ j ∈ G, isTyp w r (wtBlk blk (blk j) x) (x j) ∧ T < |a j x|) ∧
            ¬ isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0) +
          |gRare x| +
          |g x| * (if isBadOuter blk grp g₀ w r x then (1 : ℝ) else 0) := by
      intro x
      by_cases hbad : isBadOuter blk grp g₀ w r x
      · simp only [hbad, not_true_eq_false, and_false, ↓reduceIte, mul_zero, zero_add, mul_one]
        linarith [abs_nonneg (gRare x)]
      · by_cases htyp : ∃ j ∈ G, isTyp w r (wtBlk blk (blk j) x) (x j) ∧ T < |a j x|
        · simp only [hbad, htyp, not_false_eq_true, and_self, ↓reduceIte, mul_one, mul_zero, add_zero]
          linarith [abs_nonneg (gRare x)]
        · simp only [hbad, htyp, false_and, ↓reduceIte, mul_zero, zero_add, add_zero]
          push Not at htyp
          have hgeq : g x = gRare x := by
            dsimp only [g, gRare]
            refine Finset.sum_congr rfl fun j hj => ?_
            by_cases htj : isTyp w r (wtBlk blk (blk j) x) (x j)
            · rw [if_neg (not_not.mpr htj)]
              have hphi0 : phiClip T (a j x) = 0 := by
                by_contra hne
                exact not_lt.mpr (htyp j hj htj) (lt_abs_of_phiClip_ne_zero (le_of_lt hT) hne)
              rw [hphi0, mul_zero]
            · rw [if_pos htj]
          rw [hgeq]
    have h1 := outer_term1_bound blk grp g₀ f heq_sz hsym hm_pos hw hsz r T hT
    have h2 := outer_term2_bound blk grp g₀ f heq_sz hsym hm_pos hw hsz r T hT
    have h3 := outer_term3_bound blk grp g₀ f heq_sz hsym hm_pos hw hsz r ⟨S₀, hS₀⟩ T hT
    have hdec := outer_decay_bounds hr56
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun S hS => by
      have hmem := (mem_outerShellSets blk grp g₀ r S).mp hS
      exact mul_nonneg (sq_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.choose_pos (le_of_lt hmem.1.2.1)))
    have havg_le := avg_mono hpt_split
    rw [avg_add, avg_add] at havg_le
    have hsum_le :
        avg (fun x => |g x|) ≤
          ((shellCr r ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r +
            (shellCr r / 2) * (3 : ℝ) ^ (Nat.floor (shellCr r / 20)) *
              Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) +
            (shellCr r / 2) * Real.sqrt (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) *
              Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) /
                (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) -
                shellCr r * Real.log 3 / 40))) / T) * W := by
      have hcomb := add_le_add (add_le_add h1 h2) h3
      have halg :
          (shellCr r ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r / T) * W +
          ((shellCr r / 2) * (3 : ℝ) ^ (Nat.floor (shellCr r / 20)) *
            Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) / T) * W +
          ((shellCr r / 2) * Real.sqrt (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) *
            Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) /
              (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) -
              shellCr r * Real.log 3 / 40)) / T) * W =
          ((shellCr r ^ (3 / 2 : ℝ) * Real.exp ((3 / 20 : ℝ) * (r : ℝ)) * (1 / Real.sqrt 2) ^ r +
            (shellCr r / 2) * (3 : ℝ) ^ (Nat.floor (shellCr r / 20)) *
              Real.exp (-(3 / 20 : ℝ) * (r : ℝ)) +
            (shellCr r / 2) * Real.sqrt (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) *
              Real.exp (-((1 / 32 : ℝ) * (2 : ℝ) ^ r * Real.exp (-(3 / 10 : ℝ) * (r : ℝ)) /
                (2 * Real.exp ((10 / 27 : ℝ) * shellCr r)) -
                shellCr r * Real.log 3 / 40))) / T) * W := by ring
      rw [halg] at hcomb
      exact le_trans havg_le hcomb
    exact le_trans hsum_le (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hdec (le_of_lt hT)) hW_nn)
  · rw [Finset.not_nonempty_iff_eq_empty] at hD_ne
    have hW0 : W = 0 := by dsimp only [W]; rw [hD_ne]; simp
    have hg0 : ∀ x, g x = 0 := fun x => by
      dsimp only [g, a]
      refine Finset.sum_eq_zero fun j _ => ?_
      have ha0 : outerField blk grp g₀ f r j x = 0 := by
        unfold outerField; rw [hD_ne]; simp
      rw [ha0]; unfold phiClip clip
      rw [min_eq_right (le_of_lt hT), max_eq_right (by linarith : -T ≤ 0)]; ring
    have havg0 : avg (fun x => |g x|) = 0 := by
      have : (fun x => |g x|) = fun _ => (0 : ℝ) := funext fun x => by rw [hg0 x, abs_zero]
      rw [this, avg_const]
    rw [havg0, hW0, mul_zero]


private lemma wreath_group_blk_entropy_le {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (g₀ : Fin k) (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ → (blockSet blk b₁).card = (blockSet blk b₂).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x) :
    ∑ S : Finset (Fin n),
        fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp g₀).card (sBlk blk grp g₀ S) : ℝ) ≤
      (40 + 6 * Real.log 2) *
        (∑ S : Finset (Fin n), (dTotGrp blk grp g₀ S : ℝ) * fourier f S ^ 2) +
      3 * (∑ S : Finset (Fin n), fourier f S ^ 2 * lInnerGrp blk grp g₀ S) := by
  classical
  set m := (grpBlks grp g₀).card
  set G := grpCoords blk grp g₀
  set IG : ℝ := ∑ S : Finset (Fin n), (dTotGrp blk grp g₀ S : ℝ) * fourier f S ^ 2
  set WInG : ℝ := ∑ S : Finset (Fin n), fourier f S ^ 2 * lInnerGrp blk grp g₀ S
  have hIG_nn : 0 ≤ IG := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hWInG_nn : 0 ≤ WInG := Finset.sum_nonneg fun S _ =>
    mul_nonneg (sq_nonneg _) (lInnerGrp_nonneg blk grp g₀ S)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_le_m : ∀ S : Finset (Fin n), sBlk blk grp g₀ S ≤ m := fun S =>
    Finset.card_le_card fun b hb => (Finset.mem_filter.mp hb).1
  by_cases hm2 : 2 ≤ m
  · have hm_pos : 0 < m := by omega
    obtain ⟨b₀, hb₀M⟩ := Finset.card_pos.mp hm_pos
    set w := (blockSet blk b₀).card
    have hsz : ∀ b ∈ grpBlks grp g₀, (blockSet blk b).card = w := fun b hb =>
      heq_sz b b₀ ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hb₀M).2.symm)
    by_cases hw1 : 1 ≤ w
    · have hm_le_n : m ≤ n := by
        have hG_card : G.card = m * w := by
          have hfib : G.card = ∑ b ∈ grpBlks grp g₀, (G.filter (fun j => blk j = b)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext j
              simp only [Finset.mem_biUnion, Finset.mem_filter, G, grpCoords, grpBlks, Finset.mem_univ, true_and]
              exact ⟨fun h => ⟨blk j, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hfib]
          have hterm : ∀ b ∈ grpBlks grp g₀, (G.filter (fun j => blk j = b)).card = w := by
            intro b hb
            have hset : G.filter (fun j => blk j = b) = blockSet blk b := by
              ext j; simp only [Finset.mem_filter, G, grpCoords, blockSet, Finset.mem_univ, true_and]
              have hgb : grp b = g₀ := (Finset.mem_filter.mp hb).2
              exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hgb, h⟩⟩
            rw [hset, hsz b hb]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        have hGn : G.card ≤ n := by
          calc G.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        have h1 : m * 1 ≤ m * w := Nat.mul_le_mul_left m hw1
        omega
      -- Split into non-outer and outer subsets
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => isOuter blk grp g₀ S)]
      have hnonouter :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ isOuter blk grp g₀ S),
            fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ≤
          40 * IG + 3 * WInG := by
        have hpt : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ isOuter blk grp g₀ S),
            fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ≤
            40 * ((dTotGrp blk grp g₀ S : ℝ) * fourier f S ^ 2) +
              3 * (fourier f S ^ 2 * lInnerGrp blk grp g₀ S) := by
          intro S hS
          have hnot : ¬ isOuter blk grp g₀ S := (Finset.mem_filter.mp hS).2
          have hlog_le : Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ≤
              40 * (dTotGrp blk grp g₀ S : ℝ) + 3 * lInnerGrp blk grp g₀ S := by
            by_cases hs1 : 1 ≤ sBlk blk grp g₀ S
            · by_cases hsm : sBlk blk grp g₀ S < m
              · by_contra hgt
                push Not at hgt
                have hd_nn : 0 ≤ (dTotGrp blk grp g₀ S : ℝ) := Nat.cast_nonneg _
                have hl_nn : 0 ≤ lInnerGrp blk grp g₀ S := lInnerGrp_nonneg blk grp g₀ S
                exact hnot ⟨hs1, hsm, by linarith, by linarith⟩
              · have hseq : sBlk blk grp g₀ S = m := by have := hs_le_m S; omega
                rw [hseq, Nat.choose_self, Nat.cast_one, Real.log_one]
                have hl_nn := lInnerGrp_nonneg blk grp g₀ S
                have hd_nn : 0 ≤ (dTotGrp blk grp g₀ S : ℝ) := Nat.cast_nonneg _
                linarith
            · have hs0 : sBlk blk grp g₀ S = 0 := by omega
              rw [hs0, Nat.choose_zero_right, Nat.cast_one, Real.log_one]
              have hl_nn := lInnerGrp_nonneg blk grp g₀ S
              have hd_nn : 0 ≤ (dTotGrp blk grp g₀ S : ℝ) := Nat.cast_nonneg _
              linarith
          have hmul := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg (fourier f S))
          linarith
        calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ isOuter blk grp g₀ S),
              fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ)
            ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ isOuter blk grp g₀ S),
                (40 * ((dTotGrp blk grp g₀ S : ℝ) * fourier f S ^ 2) +
                  3 * (fourier f S ^ 2 * lInnerGrp blk grp g₀ S)) := Finset.sum_le_sum hpt
          _ ≤ ∑ S : Finset (Fin n),
                (40 * ((dTotGrp blk grp g₀ S : ℝ) * fourier f S ^ 2) +
                  3 * (fourier f S ^ 2 * lInnerGrp blk grp g₀ S)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ =>
                add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
                  (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (lInnerGrp_nonneg blk grp g₀ S)))
          _ = 40 * IG + 3 * WInG := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Outer shells
      have hdisj : Set.PairwiseDisjoint
          (↑((Finset.range (n + 1)).filter (fun r => 56 ≤ r)) : Set ℕ)
          (outerShellSets blk grp g₀) := by
        intro r₁ hr₁ r₂ hr₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h1 h2
        obtain ⟨hm1, hsh1⟩ := (mem_outerShellSets blk grp g₀ r₁ S).mp h1
        obtain ⟨_, hsh2⟩ := (mem_outerShellSets blk grp g₀ r₂ S).mp h2
        obtain ⟨_, _, _, huniq⟩ := exists_unique_shell hm_le_n hm1.1 hm1.2.1
        exact hne ((huniq r₁ (Finset.mem_filter.mp hr₁).1 hsh1).trans
          (huniq r₂ (Finset.mem_filter.mp hr₂).1 hsh2).symm)
      have hbiUnion_eq :
          ((Finset.range (n + 1)).filter (fun r => 56 ≤ r)).biUnion (outerShellSets blk grp g₀) =
          Finset.univ.filter (fun S : Finset (Fin n) => isOuter blk grp g₀ S) := by
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, _, hSD⟩
          exact ((mem_outerShellSets blk grp g₀ r S).mp hSD).1
        · intro hmS
          obtain ⟨r, hr_mem, hsh, _⟩ := exists_unique_shell hm_le_n hmS.1 hmS.2.1
          have hr56 := outer_r_ge_56 blk grp g₀ hmS hsh
          exact ⟨r, ⟨hr_mem, hr56⟩, (mem_outerShellSets blk grp g₀ r S).mpr ⟨hmS, hsh⟩⟩
      have hshell_bound : ∀ r ∈ (Finset.range (n + 1)).filter (fun r => 56 ≤ r),
          ∑ S ∈ outerShellSets blk grp g₀ r,
            fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ≤
          4 * outerMr r * IG := by
        intro r _
        set D := outerShellSets blk grp g₀ r
        set W : ℝ := ∑ S ∈ D, fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ)
        set T : ℝ := 2 * outerMr r
        have hT : 0 < T := by dsimp only [T]; linarith [outerMr_pos r]
        let a := outerField blk grp g₀ f r
        let g : (Fin n → Bool) → ℝ := fun x => ∑ j ∈ G, sgn (x j) * phiClip T (a j x)
        let coeff : Finset (Fin n) → ℝ := fun S =>
          if S ∈ D then Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) * fourier f S else 0
        let ψ : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), coeff S * chi S x
        have hψ_eq : ∀ x, ∑ j ∈ G, sgn (x j) * a j x = ψ x := fun x => by
          rw [outerField_reconstruct]
          dsimp only [ψ, coeff]
          rw [← Finset.sum_subset (Finset.subset_univ D) (fun S _ hnot => by
            rw [if_neg hnot, zero_mul])]
          exact Finset.sum_congr rfl fun S hS => by rw [if_pos hS]
        have hW_ip : W = avg (fun x => sgn (f x) * ψ x) := by
          have hcomm : (fun x => sgn (f x) * ψ x) = fun x => ψ x * sgn (f x) := by funext x; ring
          rw [hcomm, avg_linear_comb_mul]
          dsimp only [W]
          rw [← Finset.sum_subset (Finset.subset_univ D)]
          · refine Finset.sum_congr rfl fun S hS => ?_
            dsimp only [coeff]; rw [if_pos hS, ← fourier_eq_fhat_sgn]; ring
          · intro S _ hnot; dsimp only [coeff]; rw [if_neg hnot, zero_mul]
        have hW_decomp : W = avg (fun x => sgn (f x) * g x) +
            ∑ j ∈ G, avg (fun x => sgn (f x) * (sgn (x j) * clip T (a j x))) := by
          have hψ_split : ∀ x, ψ x = g x + ∑ j ∈ G, sgn (x j) * clip T (a j x) := fun x => by
            rw [← hψ_eq x]; dsimp only [g]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by unfold phiClip; ring
          rw [hW_ip]
          have hmul : (fun x => sgn (f x) * ψ x) =
              fun x => sgn (f x) * g x + ∑ j ∈ G, sgn (f x) * (sgn (x j) * clip T (a j x)) := by
            funext x; rw [hψ_split x, mul_add]; congr 1; exact Finset.mul_sum _ _ _
          rw [hmul, avg_add, avg_sum]
        have hclip_le : ∑ j ∈ G, avg (fun x => sgn (f x) * (sgn (x j) * clip T (a j x))) ≤ T * IG := by
          have h1 := sum_block_avg_sgn_mul_indep_le f G (fun j x => clip T (a j x)) T
            (fun j _ x c => by dsimp only [a]; rw [outerField_indep])
            (fun j _ x => abs_clip_le (le_of_lt hT) _)
          have hIG_eq : ∑ S : Finset (Fin n), ((S ∩ G).card : ℝ) * fourier f S ^ 2 = IG :=
            Finset.sum_congr rfl fun S _ => by rw [← dTotGrp_eq_card_inter]
          rwa [hIG_eq] at h1
        have hip_le : avg (fun x => sgn (f x) * g x) ≤ (1 / 2 : ℝ) * W := by
          have h1 : avg (fun x => sgn (f x) * g x) ≤ avg (fun x => |g x|) := by
            refine avg_mono fun x => ?_
            calc sgn (f x) * g x ≤ |sgn (f x) * g x| := le_abs_self _
              _ = |sgn (f x)| * |g x| := abs_mul _ _
              _ = |g x| := by rw [abs_sgn, one_mul]
          have h2 := outer_shell_l1_bound blk grp g₀ f heq_sz hsym hm_pos hw1 hsz r T hT
          have hratio : outerMr r / T = 1 / 2 := by
            dsimp only [T]; have hm_ne := ne_of_gt (outerMr_pos r); field_simp [hm_ne]
          rw [hratio] at h2
          exact le_trans h1 h2
        have h2T : 2 * T = 4 * outerMr r := by dsimp only [T]; ring
        have hW_le : W ≤ (1 / 2 : ℝ) * W + T * IG := by linarith
        rw [← h2T]; linarith
      have houter_le :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => isOuter blk grp g₀ S),
            fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) ≤
          (6 * Real.log 2) * IG := by
        rw [← hbiUnion_eq, Finset.sum_biUnion hdisj]
        calc ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 56 ≤ r),
              ∑ S ∈ outerShellSets blk grp g₀ r,
                fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ)
            ≤ ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 56 ≤ r), 4 * outerMr r * IG :=
              Finset.sum_le_sum hshell_bound
          _ = (4 * ∑ r ∈ (Finset.range (n + 1)).filter (fun r => 56 ≤ r), outerMr r) * IG := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (6 * Real.log 2) * IG := mul_le_mul_of_nonneg_right (sum_outerMr_le n) hIG_nn
      linarith
    · have hw0 : w = 0 := by omega
      have hzero :
          ∑ S : Finset (Fin n),
            fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun S _ => ?_
        have hs0 : sBlk blk grp g₀ S = 0 := by
          unfold sBlk; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro b hb
          obtain ⟨hbG, hd1⟩ := Finset.mem_filter.mp hb
          have hle : degB blk b S ≤ (blockSet blk b).card :=
            Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          have hbw := hsz b hbG
          omega
        rw [hs0, Nat.choose_zero_right, Nat.cast_one, Real.log_one, mul_zero]
      rw [hzero]; positivity
  · have hzero :
        ∑ S : Finset (Fin n),
          fourier f S ^ 2 * Real.log (Nat.choose m (sBlk blk grp g₀ S) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      have hle := hs_le_m S
      have hch1 : Nat.choose m (sBlk blk grp g₀ S) = 1 := by
        have hcases : sBlk blk grp g₀ S = 0 ∨ sBlk blk grp g₀ S = m := by omega
        rcases hcases with h0 | hm_eq
        · rw [h0, Nat.choose_zero_right]
        · rw [hm_eq, Nat.choose_self]
      rw [hch1, Nat.cast_one, Real.log_one, mul_zero]
    rw [hzero]; positivity

/-! ### Part 6: Final Assembly (`R13.H1` Conjuncts 1 & 2, Universal Constant `160`) -/

private lemma r13_h1_part1_tight :
    ∀ (n M k : ℕ) (blk : Fin n → Fin M) (grp : Fin M → Fin k) (f : (Fin n → Bool) → Bool),
      (∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
        (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
        (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card) →
      (∀ σ : Equiv.Perm (Fin n),
        (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
        ∀ x, f (x ∘ σ) = f x) →
      ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))).card : ℝ)
      ≤ 145 * totalInfluence f := by
  intro n M k blk grp f heq_sz hsym
  let O : (Fin k → Fin (n + 1) → Fin (M + 1)) → Finset (Finset (Fin n)) := fun h =>
    Finset.univ.filter (fun S : Finset (Fin n) =>
      ∀ i : Fin k, ∀ t : Fin (n + 1),
        (Finset.univ.filter (fun b : Fin M =>
          grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))
  let hist : Finset (Fin n) → (Fin k → Fin (n + 1) → Fin (M + 1)) := fun S i t =>
    ⟨(Finset.univ.filter (fun b : Fin M =>
        grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card, by
      have hle : (Finset.univ.filter (fun b : Fin M =>
          grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card ≤ M := by
        calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = M := by simp
      omega⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat_bound :
      ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ O h, fourier f S ^ 2) * Real.log ((O h).card : ℝ) ≤
      (∑ i : Fin k, ∑ S : Finset (Fin n),
        fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
      Real.log 2 * totalInfluence f +
      (∑ b : Fin M, ∑ S : Finset (Fin n),
        fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) := by
    have hpt_h : ∀ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ O h, fourier f S ^ 2) * Real.log ((O h).card : ℝ) ≤
        ∑ S ∈ O h,
          (fourier f S ^ 2 *
              (∑ i : Fin k, Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
            Real.log 2 * ((S.card : ℝ) * fourier f S ^ 2) +
            fourier f S ^ 2 *
              (∑ b : Fin M, Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ))) := by
      intro h
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S hS => ?_
      have hO_pos : (0 : ℝ) < ((O h).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨S, hS⟩
      have hcard := wreath_orbit_card_le blk grp heq_sz h hS
      have hch_i_pos : ∀ i : Fin k,
          (0 : ℝ) < (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ) := fun i => by
        exact_mod_cast Nat.choose_pos (Finset.card_le_card fun b hb => (Finset.mem_filter.mp hb).1)
      have hch_b_pos : ∀ b : Fin M,
          (0 : ℝ) < (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) := fun b => by
        exact_mod_cast Nat.choose_pos (Finset.card_le_card fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      have hprod_i_pos : (0 : ℝ) < ∏ i : Fin k, (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ) :=
        Finset.prod_pos fun i _ => hch_i_pos i
      have hprod_b_pos : (0 : ℝ) < ∏ b : Fin M, (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) :=
        Finset.prod_pos fun b _ => hch_b_pos b
      have hlog_le : Real.log ((O h).card : ℝ) ≤
          (∑ i : Fin k, Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
          (S.card : ℝ) * Real.log 2 +
          (∑ b : Fin M, Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) := by
        calc Real.log ((O h).card : ℝ)
            ≤ Real.log ((∏ i : Fin k, (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) *
                (2 : ℝ) ^ S.card *
                (∏ b : Fin M, (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ))) :=
              Real.log_le_log hO_pos hcard
          _ = Real.log (∏ i : Fin k, (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
              Real.log ((2 : ℝ) ^ S.card) +
              Real.log (∏ b : Fin M, (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) := by
              rw [Real.log_mul (ne_of_gt (mul_pos hprod_i_pos (by positivity))) (ne_of_gt hprod_b_pos),
                Real.log_mul (ne_of_gt hprod_i_pos) (by positivity)]
          _ = _ := by
              rw [Real.log_prod (fun i _ => ne_of_gt (hch_i_pos i)),
                Real.log_pow,
                Real.log_prod (fun b _ => ne_of_gt (hch_b_pos b))]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (sq_nonneg (fourier f S))
      linarith
    have hpart_univ :
        ∀ F : Finset (Fin n) → ℝ,
          ∑ h : Fin k → Fin (n + 1) → Fin (M + 1), ∑ S ∈ O h, F S = ∑ S : Finset (Fin n), F S := by
      intro F
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := hist) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, O, hist]
      constructor
      · intro hS; funext i t; exact Fin.ext (hS i t)
      · intro heq i t; exact congrArg Fin.val (congrFun (congrFun heq i) t)
    calc ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
          (∑ S ∈ O h, fourier f S ^ 2) * Real.log ((O h).card : ℝ)
        ≤ ∑ h : Fin k → Fin (n + 1) → Fin (M + 1), ∑ S ∈ O h,
            (fourier f S ^ 2 *
                (∑ i : Fin k, Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
              Real.log 2 * ((S.card : ℝ) * fourier f S ^ 2) +
              fourier f S ^ 2 *
                (∑ b : Fin M, Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ))) :=
          Finset.sum_le_sum fun h _ => hpt_h h
      _ = ∑ S : Finset (Fin n),
            (fourier f S ^ 2 *
                (∑ i : Fin k, Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
              Real.log 2 * ((S.card : ℝ) * fourier f S ^ 2) +
              fourier f S ^ 2 *
                (∑ b : Fin M, Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ))) :=
          hpart_univ _
      _ = (∑ i : Fin k, ∑ S : Finset (Fin n),
            fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)) +
          Real.log 2 * totalInfluence f +
          (∑ b : Fin M, ∑ S : Finset (Fin n),
            fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  -- Sum wreath_group_blk_entropy_le over all groups i : Fin k
  have hblk_sum :
      ∑ i : Fin k, ∑ S : Finset (Fin n),
        fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ) ≤
      (40 + 6 * Real.log 2) * totalInfluence f +
      3 * ∑ b : Fin M, ∑ S : Finset (Fin n),
        fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) := by
    have hsum_ig :
        ∑ i : Fin k, ∑ S : Finset (Fin n), (dTotGrp blk grp i S : ℝ) * fourier f S ^ 2 =
        totalInfluence f := by
      rw [Finset.sum_comm]; unfold totalInfluence
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hcard_sum : ∑ i : Fin k, dTotGrp blk grp i S = S.card := by
        have h1 : ∑ i : Fin k, dTotGrp blk grp i S = ∑ b : Fin M, degB blk b S := by
          unfold dTotGrp grpBlks
          exact Finset.sum_fiberwise_of_maps_to (g := grp) (fun _ _ => Finset.mem_univ _) _
        rw [h1]; unfold degB
        exact Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := Finset.univ) (g := blk) |>
          fun h => by simpa using h
      exact_mod_cast hcard_sum
    have hsum_win :
        ∑ i : Fin k, ∑ S : Finset (Fin n), fourier f S ^ 2 * lInnerGrp blk grp i S =
        ∑ b : Fin M, ∑ S : Finset (Fin n),
          fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) := by
      have h1 : ∀ i : Fin k,
          ∑ S : Finset (Fin n), fourier f S ^ 2 * lInnerGrp blk grp i S =
          ∑ b ∈ grpBlks grp i, ∑ S : Finset (Fin n),
            fourier f S ^ 2 * Real.log (Nat.choose (blockSet blk b).card (degB blk b S) : ℝ) := by
        intro i; unfold lInnerGrp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      unfold grpBlks
      exact Finset.sum_fiberwise_of_maps_to (g := grp) (fun _ _ => Finset.mem_univ _) _
    calc ∑ i : Fin k, ∑ S : Finset (Fin n),
          fourier f S ^ 2 * Real.log (Nat.choose (grpBlks grp i).card (sBlk blk grp i S) : ℝ)
        ≤ ∑ i : Fin k,
            ((40 + 6 * Real.log 2) *
              (∑ S : Finset (Fin n), (dTotGrp blk grp i S : ℝ) * fourier f S ^ 2) +
            3 * (∑ S : Finset (Fin n), fourier f S ^ 2 * lInnerGrp blk grp i S)) :=
          Finset.sum_le_sum fun i _ => wreath_group_blk_entropy_le blk grp i f heq_sz hsym
      _ = (40 + 6 * Real.log 2) *
            (∑ i : Fin k, ∑ S : Finset (Fin n), (dTotGrp blk grp i S : ℝ) * fourier f S ^ 2) +
          3 * (∑ i : Fin k, ∑ S : Finset (Fin n), fourier f S ^ 2 * lInnerGrp blk grp i S) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hsum_ig, hsum_win]
  have hblk_sym : ∀ σ : Equiv.Perm (Fin n), (∀ i, blk (σ i) = blk i) → ∀ x, f (x ∘ σ) = f x :=
    fun σ hσ => hsym σ ⟨Equiv.refl (Fin M), fun _ => rfl, hσ⟩
  have hinner := inner_entropy_nat_le_twenty blk f hblk_sym
  have hnat_tot :
      ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ O h, fourier f S ^ 2) * Real.log ((O h).card : ℝ) ≤
      (40 + 87 * Real.log 2) * totalInfluence f := by
    linarith
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  have hconst : 40 + 87 * Real.log 2 ≤ 145 * Real.log 2 := by linarith
  have hrew :
      ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ O h, fourier f S ^ 2) * Real.logb 2 ((O h).card : ℝ) =
      (∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ O h, fourier f S ^ 2) * Real.log ((O h).card : ℝ)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => by rw [Real.logb, mul_div_assoc]
  rw [hrew, div_le_iff₀ hlog2_pos]
  have hmul := mul_le_mul_of_nonneg_right hconst hI_nn
  linarith

private lemma r13_h1_part1 :
    ∀ (n M k : ℕ) (blk : Fin n → Fin M) (grp : Fin M → Fin k) (f : (Fin n → Bool) → Bool),
      (∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
        (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
        (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card) →
      (∀ σ : Equiv.Perm (Fin n),
        (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
        ∀ x, f (x ∘ σ) = f x) →
      ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))).card : ℝ)
      ≤ 160 * totalInfluence f := by
  intro n M k blk grp f heq_sz hsym
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h1 := r13_h1_part1_tight n M k blk grp f heq_sz hsym
  linarith

private lemma r13_h1_part2 :
    ∀ (n m : ℕ) (blk : Fin n → Fin m) (f : (Fin n → Bool) → Bool),
      (∀ b₁ b₂ : Fin m,
        (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
        (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card) →
      (∀ σ : Equiv.Perm (Fin n),
        (∃ π : Equiv.Perm (Fin m), ∀ j, blk (σ j) = π (blk j)) →
        ∀ x, f (x ∘ σ) = f x) →
      spectralEntropy f ≤ 160 * totalInfluence f := by
  intro n m blk f heq_sz hsym
  let grp : Fin m → Fin 1 := fun _ => 0
  have heq' : ∀ b₁ b₂ : Fin m, grp b₁ = grp b₂ →
      (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card :=
    fun b₁ b₂ _ => heq_sz b₁ b₂
  have hsym' : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin m), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x :=
    fun σ ⟨π, _, hπ⟩ => hsym σ ⟨π, hπ⟩
  have hdecomp := OMA.R_wpc_entropy_influence_conjecture_R13.wreath_orbit_entropy_eq
    blk grp f heq' hsym'
  have hbetween := between_hist_entropy_le_seven blk f
  have hwithin := r13_h1_part1_tight n m 1 blk grp f heq' hsym'
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [hdecomp]
  linarith

theorem r13_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R13.H1 :=
  ⟨r13_h1_part1, r13_h1_part2⟩

end OMA.FEIR13H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R13.H1 :=
  OMA.FEIR13H1.r13_h1_proof
