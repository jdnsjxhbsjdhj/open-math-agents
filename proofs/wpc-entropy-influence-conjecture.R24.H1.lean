import OMAReductions.R_wpc_entropy_influence_conjecture_R24

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R24.H1`
(Polynomial `Theorem M2-STAR`, Exact Constant-1 Generalized Blei, & Internal-Degree Cut-Set Closure)

We prove all four unconditional theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R24.H1`:

1. **Exact Constant-1 Generalized Blei Inequality (`thm1_gen_blei`)**:
   Via weighted AM-GM (`n`-way Hölder) and an elementary induction proof of Loomis–Whitney,
   for all `k, m : ℕ`, `t ∈ [1, 2]`, and `q = 2(k + 2)t / (t + 2(k + 1))`,
   `‖a‖_{ℓ_q} ≤ ∏_{s : Fin (k + 2)} ‖a‖_{ℓ_t^{(-s)}(ℓ_2^{(s)})}^{1 / (k + 2)}`.
2. **Polynomial `Theorem M2-STAR` (`thm2_m2star`)**:
   Using elementary Bonami `(4, 2)` Rademacher Khintchine `A_q = 3^{1/q - 1/2}` (zero Gamma
   functions!), exact Fubini induction on `N_{r,p}(F)`, pointwise `ℓ_p ≤ ℓ_1` contraction from
   `‖F‖_∞ ≤ 1`, multilinear Khintchine + one-coordinate Blei mixing, and Hölder interpolation,
   for every `k ≥ 1`, `m : ℕ`, `ε ∈ (0, 1/2]`, and rainbow `k`-linear form `F ∈ [-1, 1]`,
   `k · ∑ |a(idx)|^{2 - 2ε/k} ≤ 3^{ε (1 - 1/k)(1 + H_{k-1})} · E_{2 - 2ε}(F)`
   (pure polynomial growth `O_ε(k^{(log 3) ε})`, ZERO exponential base!).
3. **Logarithmic Rainbow Entropic Dirichlet Corollary (`thm3_log_rainbow`)**:
   Differentiating `Theorem M2-STAR` at `ε → 0⁺` gives
   `H_spec(F) ≤ J(F) + (1 - 1/k) · log 3 · (1 + H_{k-1}) · I(F)`.
4. **Internal-Degree / Super-Sparse Cut-Set Closure (`thm4_internal_deg`, `#172` Thm M2-1)**:
   Via a 15-line proof of the sharp Harper–Hart edge-isoperimetric inequality on the hypercube
   and Gibbs max-entropy over `2^n` subsets, every Boolean `f` with `d̄_in(A) ≤ (1 - α) n` satisfies
   `H_spec(f) + 3 Var(f) ≤ (2 log 2 + 3 + 2 log 2 / α) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR24H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 0: Weighted `n`-Way Hölder, Minkowski, and Coordinate Splitting Equivs -/

private lemma holder_weighted {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (w : κ → ℝ) (g : κ → ι → ℝ)
    (hw : ∀ s ∈ K, 0 ≤ w s) (hsum : ∑ s ∈ K, w s = 1)
    (hg : ∀ s ∈ K, ∀ i ∈ I, 0 ≤ g s i) :
    ∑ i ∈ I, ∏ s ∈ K, (g s i) ^ (w s) ≤ ∏ s ∈ K, (∑ i ∈ I, g s i) ^ (w s) := by
  let S : κ → ℝ := fun s => ∑ i ∈ I, g s i
  have hS_nn : ∀ s ∈ K, 0 ≤ S s := fun s hs => Finset.sum_nonneg fun i hi => hg s hs i hi
  by_cases hzero : ∃ s ∈ K, w s ≠ 0 ∧ S s = 0
  · obtain ⟨s₀, hs₀, hws₀, hSs₀⟩ := hzero
    have hg0 : ∀ i ∈ I, g s₀ i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hg s₀ hs₀ j hj).mp hSs₀ i hi
    have hlhs : ∑ i ∈ I, ∏ s ∈ K, (g s i) ^ (w s) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        Finset.prod_eq_zero hs₀ (by rw [hg0 i hi, Real.zero_rpow hws₀])
    have hrhs : ∏ s ∈ K, (S s) ^ (w s) = 0 :=
      Finset.prod_eq_zero hs₀ (by rw [hSs₀, Real.zero_rpow hws₀])
    rw [hlhs, hrhs]
  · push Not at hzero
    let z : κ → ι → ℝ := fun s i => if w s = 0 then 1 else g s i / S s
    have hz_nn : ∀ s ∈ K, ∀ i ∈ I, 0 ≤ z s i := fun s hs i hi => by
      dsimp [z]; split_ifs
      · exact zero_le_one
      · exact div_nonneg (hg s hs i hi) (hS_nn s hs)
    have hpt : ∀ i ∈ I, ∏ s ∈ K, (z s i) ^ (w s) ≤ ∑ s ∈ K, w s * z s i := fun i hi =>
      Real.geom_mean_le_arith_mean_weighted K w (fun s => z s i) hw hsum fun s hs => hz_nn s hs i hi
    have hsum_le : ∑ i ∈ I, ∏ s ∈ K, (z s i) ^ (w s) ≤ 1 := by
      calc ∑ i ∈ I, ∏ s ∈ K, (z s i) ^ (w s)
          ≤ ∑ i ∈ I, ∑ s ∈ K, w s * z s i := Finset.sum_le_sum hpt
        _ = ∑ s ∈ K, ∑ i ∈ I, w s * z s i := Finset.sum_comm
        _ = ∑ s ∈ K, w s := by
            refine Finset.sum_congr rfl fun s hs => ?_
            by_cases hws : w s = 0
            · simp [hws]
            · have hSpos : 0 < S s := lt_of_le_of_ne (hS_nn s hs) (Ne.symm (hzero s hs hws))
              dsimp [z]; simp only [if_neg hws]
              rw [← Finset.mul_sum, ← Finset.sum_div]
              exact by rw [div_self hSpos.ne', mul_one]
        _ = 1 := hsum
    have hprod_nn : 0 ≤ ∏ s ∈ K, (S s) ^ (w s) :=
      Finset.prod_nonneg fun s hs => Real.rpow_nonneg (hS_nn s hs) _
    have hmul := mul_le_mul_of_nonneg_left hsum_le hprod_nn
    rw [mul_one, Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    refine Finset.sum_le_sum fun i hi => le_of_eq ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    by_cases hws : w s = 0
    · simp [hws, z]
    · have hSpos : 0 < S s := lt_of_le_of_ne (hS_nn s hs) (Ne.symm (hzero s hs hws))
      dsimp [z]; rw [if_neg hws, ← Real.mul_rpow (hS_nn s hs) (div_nonneg (hg s hs i hi) hSpos.le),
        mul_div_cancel₀ _ hSpos.ne']

private lemma holder_two {ι : Type*} (I : Finset ι) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) :
    ∑ i ∈ I, (a i) ^ θ * (b i) ^ (1 - θ) ≤ (∑ i ∈ I, a i) ^ θ * (∑ i ∈ I, b i) ^ (1 - θ) := by
  have h := holder_weighted I (Finset.univ : Finset Bool)
    (fun c => if c then 1 - θ else θ) (fun c i => if c then b i else a i)
    (fun c _ => by cases c <;> simp <;> linarith)
    (by simp)
    (fun c _ i hi => by cases c <;> simp [ha i hi, hb i hi])
  simpa [Fintype.prod_bool, mul_comm] using h

private lemma minkowski_two {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (a b : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) :
    (∑ i ∈ I, (a i + b i) ^ r) ^ (1 / r) ≤
      (∑ i ∈ I, a i ^ r) ^ (1 / r) + (∑ i ∈ I, b i ^ r) ^ (1 / r) := by
  have hrpos : 0 < r := by linarith
  rcases hr.eq_or_lt with rfl | hr1
  · simp [Finset.sum_add_distrib]
  · set S := ∑ i ∈ I, (a i + b i) ^ r
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi =>
      Real.rpow_nonneg (add_nonneg (ha i hi) (hb i hi)) r
    rcases hS_nn.eq_or_lt with hS0 | hSpos
    · rw [← hS0, Real.zero_rpow (by positivity)]
      exact add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) r) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) r) _)
    · have hθ0 : 0 ≤ 1 / r := by positivity
      have hθ1 : 1 / r ≤ 1 := by rw [div_le_one hrpos]; linarith
      have h1m : 1 - 1 / r = (r - 1) / r := by field_simp
      have hsplit : S = (∑ i ∈ I, a i * (a i + b i) ^ (r - 1)) +
          ∑ i ∈ I, b i * (a i + b i) ^ (r - 1) := by
        dsimp [S]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← add_mul, ← Real.rpow_one_add' (add_nonneg (ha i hi) (hb i hi)) (by linarith)]
        ring_nf
      have hterm : ∀ (c : ι → ℝ), (∀ i ∈ I, 0 ≤ c i) →
          ∑ i ∈ I, c i * (a i + b i) ^ (r - 1) ≤
            (∑ i ∈ I, c i ^ r) ^ (1 / r) * S ^ ((r - 1) / r) := by
        intro c hc
        have hh := holder_two I hθ0 hθ1 (fun i => c i ^ r) (fun i => (a i + b i) ^ r)
          (fun i hi => Real.rpow_nonneg (hc i hi) r)
          (fun i hi => Real.rpow_nonneg (add_nonneg (ha i hi) (hb i hi)) r)
        rw [h1m] at hh
        refine le_trans (le_of_eq ?_) hh
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Real.rpow_mul (hc i hi), mul_one_div_cancel hrpos.ne', Real.rpow_one,
          ← Real.rpow_mul (add_nonneg (ha i hi) (hb i hi)), mul_div_cancel₀ _ hrpos.ne']
      have hle : S ≤ ((∑ i ∈ I, a i ^ r) ^ (1 / r) + (∑ i ∈ I, b i ^ r) ^ (1 / r)) *
          S ^ ((r - 1) / r) := by
        calc S = (∑ i ∈ I, a i * (a i + b i) ^ (r - 1)) + ∑ i ∈ I, b i * (a i + b i) ^ (r - 1) := hsplit
          _ ≤ (∑ i ∈ I, a i ^ r) ^ (1 / r) * S ^ ((r - 1) / r) +
              (∑ i ∈ I, b i ^ r) ^ (1 / r) * S ^ ((r - 1) / r) := add_le_add (hterm a ha) (hterm b hb)
          _ = _ := by ring
      have hS_fac : S = S ^ (1 / r) * S ^ ((r - 1) / r) := by
        rw [← Real.rpow_add hSpos, show 1 / r + (r - 1) / r = 1 by field_simp; ring, Real.rpow_one]
      have hSr_pos : 0 < S ^ ((r - 1) / r) := Real.rpow_pos_of_pos hSpos _
      conv_lhs at hle => rw [hS_fac]
      exact le_of_mul_le_mul_right hle hSr_pos

private lemma minkowski_rpow {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (K : Finset κ)
    {r : ℝ} (hr : 1 ≤ r) (u : ι → κ → ℝ) (hu : ∀ i ∈ I, ∀ j ∈ K, 0 ≤ u i j) :
    (∑ i ∈ I, (∑ j ∈ K, u i j) ^ r) ^ (1 / r) ≤
      ∑ j ∈ K, (∑ i ∈ I, u i j ^ r) ^ (1 / r) := by
  have hrpos : 0 < r := by linarith
  induction K using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hrpos.ne', Finset.sum_const_zero,
      Real.zero_rpow (show (1 : ℝ) / r ≠ 0 by positivity), le_rfl]
  | @insert j₀ K hj₀ ih =>
    have hu' : ∀ i ∈ I, ∀ j ∈ K, 0 ≤ u i j := fun i hi j hj =>
      hu i hi j (Finset.mem_insert_of_mem hj)
    have hstep : ∑ i ∈ I, (∑ j ∈ insert j₀ K, u i j) ^ r =
        ∑ i ∈ I, (u i j₀ + ∑ j ∈ K, u i j) ^ r :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.sum_insert hj₀]
    rw [hstep, Finset.sum_insert hj₀]
    refine (minkowski_two I hr (fun i => u i j₀) (fun i => ∑ j ∈ K, u i j)
      (fun i hi => hu i hi j₀ (Finset.mem_insert_self j₀ K))
      (fun i hi => Finset.sum_nonneg fun j hj => hu' i hi j hj)).trans ?_
    exact add_le_add le_rfl (ih hu')

private def insertEquiv {k : ℕ} {α : Type*} (s : Fin (k + 1)) :
    (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p := s.insertNth p.1 p.2
  invFun f := (f s, s.removeNth f)
  left_inv p := by
    ext
    · simp
    · simp [Fin.removeNth]
  right_inv f := by
    ext i
    refine Fin.succAboveCases s ?_ ?_ i
    · simp
    · intro j; simp [Fin.removeNth]

private lemma removeNth_zero_cons {k : ℕ} {α : Type*} (j : α) (y : Fin (k + 1) → α) :
    (0 : Fin (k + 2)).removeNth (Fin.cons j y : Fin (k + 2) → α) = y := by
  ext i; simp [Fin.removeNth]

private lemma removeNth_succ_cons {k : ℕ} {α : Type*} (r : Fin (k + 1)) (j : α)
    (y : Fin (k + 1) → α) :
    r.succ.removeNth (Fin.cons j y : Fin (k + 2) → α) =
      (Fin.cons j (r.removeNth y) : Fin (k + 1) → α) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.removeNth]
  · intro l
    have hval : r.succ.succAbove l.succ = (r.succAbove l).succ := by
      ext
      by_cases h2 : l.castSucc < r
      · have h1 : l.succ.castSucc < r.succ := by
          change (l.succ.castSucc : ℕ) < (r.succ : ℕ)
          have h2' : (l.castSucc : ℕ) < (r : ℕ) := h2
          simp only [Fin.val_castSucc, Fin.val_succ] at h2' ⊢; omega
        simp only [Fin.succAbove, h1, h2, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
      · have h1 : ¬ l.succ.castSucc < r.succ := by
          intro hc
          apply h2
          change (l.castSucc : ℕ) < (r : ℕ)
          have hc' : (l.succ.castSucc : ℕ) < (r.succ : ℕ) := hc
          simp only [Fin.val_castSucc, Fin.val_succ] at hc' ⊢; omega
        simp only [Fin.succAbove, h1, h2, ↓reduceIte]
    simp only [Fin.removeNth, hval, Fin.cons_succ]

/-! ### Part 1: Loomis–Whitney & Exact Constant-1 Generalized Blei (`thm1_gen_blei`) -/

private lemma loomis_whitney : ∀ (k m : ℕ) (f : Fin (k + 2) → (Fin (k + 1) → Fin m) → ℝ),
    (∀ s y, 0 ≤ f s y) →
    ∑ idx : Fin (k + 2) → Fin m, ∏ s : Fin (k + 2), (f s (s.removeNth idx)) ^ (1 / (k + 1 : ℝ)) ≤
      ∏ s : Fin (k + 2), (∑ y : Fin (k + 1) → Fin m, f s y) ^ (1 / (k + 1 : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro m f _
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 => Fin m)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    have h0 : ∀ j (y : Fin 1 → Fin m),
        (0 : Fin 2).removeNth (Fin.cons j y : Fin 2 → Fin m) = y := fun j y =>
      removeNth_zero_cons j y
    have h1 : ∀ j (y : Fin 1 → Fin m),
        (1 : Fin 2).removeNth (Fin.cons j y : Fin 2 → Fin m) = fun _ => j := fun j y => by
      ext i; fin_cases i; simp [Fin.removeNth]
    have hprod2 : ∀ j (y : Fin 1 → Fin m),
        ∏ s : Fin 2, f s (s.removeNth (Fin.cons j y : Fin 2 → Fin m)) =
        f 0 y * f 1 (fun _ => j) := fun j y => by
      rw [Fin.prod_univ_two, h0 j y, h1 j y]
    simp_rw [hprod2]
    rw [Finset.sum_comm]
    have hfac : ∑ y : Fin 1 → Fin m, ∑ j : Fin m, f 0 y * f 1 (fun _ => j) =
        (∑ y : Fin 1 → Fin m, f 0 y) * ∑ j : Fin m, f 1 (fun _ => j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have heq1 : ∑ j : Fin m, f 1 (fun _ : Fin 1 => j) = ∑ y : Fin 1 → Fin m, f 1 y := by
      let e : Fin m ≃ (Fin 1 → Fin m) :=
        { toFun := fun j _ => j, invFun := fun y => y 0,
          left_inv := fun _ => rfl, right_inv := fun y => funext fun i => by fin_cases i; rfl }
      exact Equiv.sum_comp e (f 1)
    rw [hfac, heq1, Fin.prod_univ_two]
  | succ k ih =>
    intro m f hf
    have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 3) => Fin m)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_comm]
    let g : Fin (k + 2) → (Fin (k + 1) → Fin m) → ℝ :=
      fun r z => ∑ j : Fin m, f r.succ (Fin.cons j z : Fin (k + 2) → Fin m)
    have hg_nn : ∀ r z, 0 ≤ g r z := fun r z => Finset.sum_nonneg fun j _ => hf _ _
    have hinner : ∀ y : Fin (k + 2) → Fin m,
        ∑ j : Fin m, ∏ s : Fin (k + 3),
          (f s (s.removeNth (Fin.cons j y : Fin (k + 3) → Fin m))) ^ (1 / (k + 2 : ℝ)) ≤
        (f 0 y) ^ (1 / (k + 2 : ℝ)) *
          (∏ r : Fin (k + 2), (g r (r.removeNth y)) ^ (1 / (k + 1 : ℝ))) ^ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by
      intro y
      have hsplit : ∀ j : Fin m,
          ∏ s : Fin (k + 3),
            (f s (s.removeNth (Fin.cons j y : Fin (k + 3) → Fin m))) ^ (1 / (k + 2 : ℝ)) =
          (f 0 y) ^ (1 / (k + 2 : ℝ)) *
            ∏ r : Fin (k + 2),
              (f r.succ (Fin.cons j (r.removeNth y) : Fin (k + 2) → Fin m)) ^ (1 / (k + 2 : ℝ)) := by
        intro j; rw [Fin.prod_univ_succ, removeNth_zero_cons]
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        rw [removeNth_succ_cons]
      simp_rw [hsplit, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hf 0 y) _)
      have hhw := holder_weighted (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin (k + 2)))
        (fun _ => 1 / (k + 2 : ℝ))
        (fun r j => f r.succ (Fin.cons j (r.removeNth y) : Fin (k + 2) → Fin m))
        (fun _ _ => by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp)
        (fun r _ j _ => hf _ _)
      refine hhw.trans (le_of_eq ?_)
      rw [← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (hg_nn r (r.removeNth y)) _)]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Real.rpow_mul (hg_nn r (r.removeNth y))]
      have hexp : 1 / (k + 1 : ℝ) * ((k + 1 : ℝ) / (k + 2 : ℝ)) = 1 / (k + 2 : ℝ) := by field_simp
      rw [hexp]
    have hstep1 : ∑ y : Fin (k + 2) → Fin m, ∑ j : Fin m,
        ∏ s : Fin (k + 3),
          (f s (s.removeNth (Fin.cons j y : Fin (k + 3) → Fin m))) ^ (1 / (k + 2 : ℝ)) ≤
        (∑ y : Fin (k + 2) → Fin m, f 0 y) ^ (1 / (k + 2 : ℝ)) *
          (∑ y : Fin (k + 2) → Fin m,
            ∏ r : Fin (k + 2), (g r (r.removeNth y)) ^ (1 / (k + 1 : ℝ))) ^ ((k + 1 : ℝ) / (k + 2 : ℝ)) := by
      refine (Finset.sum_le_sum fun y _ => hinner y).trans ?_
      have h2 := holder_two (Finset.univ : Finset (Fin (k + 2) → Fin m))
        (show 0 ≤ 1 / (k + 2 : ℝ) by positivity)
        (show 1 / (k + 2 : ℝ) ≤ 1 by rw [div_le_one hk2]; linarith)
        (fun y => f 0 y)
        (fun y => ∏ r : Fin (k + 2), (g r (r.removeNth y)) ^ (1 / (k + 1 : ℝ)))
        (fun y _ => hf 0 y)
        (fun y _ => Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hg_nn r _) _)
      have h1m : 1 - 1 / (k + 2 : ℝ) = (k + 1 : ℝ) / (k + 2 : ℝ) := by field_simp; ring
      rwa [h1m] at h2
    have hih := ih m g hg_nn
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hg_nn r _) _)
      hih (show 0 ≤ (k + 1 : ℝ) / (k + 2 : ℝ) by positivity)
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    refine hstep1.trans ?_
    have hnorm : (∑ y : Fin (k + 2) → Fin m, f 0 y) ^ (1 / (k + 2 : ℝ)) *
        (∏ r : Fin (k + 2), (∑ z : Fin (k + 1) → Fin m, g r z) ^ (1 / (k + 1 : ℝ))) ^
          ((k + 1 : ℝ) / (k + 2 : ℝ)) =
        ∏ s : Fin (k + 3), (∑ y : Fin (k + 2) → Fin m, f s y) ^ (1 / (k + 2 : ℝ)) := by
      conv_rhs => rw [Fin.prod_univ_succ]
      refine congrArg ((∑ y : Fin (k + 2) → Fin m, f 0 y) ^ (1 / (k + 2 : ℝ)) * ·) ?_
      rw [← Real.finsetProd_rpow _ _ (fun r _ =>
        Real.rpow_nonneg (Finset.sum_nonneg fun z _ => hg_nn r z) _)]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Real.rpow_mul (Finset.sum_nonneg fun z _ => hg_nn r z),
        show 1 / (k + 1 : ℝ) * ((k + 1 : ℝ) / (k + 2 : ℝ)) = 1 / (k + 2 : ℝ) by field_simp]
      congr 1; dsimp [g]; rw [Finset.sum_comm]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 2) => Fin m)), Fintype.sum_prod_type]
      rfl
    have hmul := mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg (Finset.sum_nonneg (s := Finset.univ) fun y _ => hf 0 y) (1 / (k + 2 : ℝ)))
    rw [hnorm] at hmul
    exact hmul

private theorem thm1_gen_blei (k m : ℕ) (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (a : (Fin (k + 2) → Fin m) → ℝ) :
    let q := 2 * (k + 2 : ℝ) * t / (t + 2 * (k + 1 : ℝ))
    (∑ idx : Fin (k + 2) → Fin m, |a idx| ^ q) ^ (1 / q) ≤
      ∏ s : Fin (k + 2),
        (∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2)) ^
          (1 / ((k + 2 : ℝ) * t)) := by
  intro q
  have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have htpos : 0 < t := by linarith
  have hden : 0 < t + 2 * (k + 1 : ℝ) := by positivity
  have hqpos : 0 < q := by dsimp [q]; positivity
  rcases ht2.eq_or_lt with rfl | ht_lt2
  · have hq2 : q = 2 := by dsimp [q]; field_simp; ring
    rw [hq2]
    have hfac : ∀ s : Fin (k + 2),
        ∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ ((2 : ℝ) / 2) =
        ∑ idx : Fin (k + 2) → Fin m, |a idx| ^ (2 : ℝ) := by
      intro s
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
      rw [← Equiv.sum_comp (insertEquiv s), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [insertEquiv]; rw [Real.rpow_two, sq_abs]
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have hexp : 1 / ((k + 2 : ℝ) * 2) * ((k + 2 : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
    rw [hexp]
  · set u := t / (t + 2 * (k + 1 : ℝ))
    set v := (2 - t) * (k + 1 : ℝ) / (t + 2 * (k + 1 : ℝ))
    have hu_pos : 0 < u := div_pos htpos hden
    have hv_pos : 0 < v := div_pos (mul_pos (by linarith) hk1) hden
    have hkuv : (k + 2 : ℝ) * u + v = 1 := by dsimp [u, v]; field_simp; ring
    have h2ku : 2 * (k + 2 : ℝ) * u = q := by dsimp [u, q]; field_simp
    have huv_rel : (2 - t) * u = t * v / (k + 1 : ℝ) := by dsimp [u, v]; field_simp
    have huv_exp : u + v / (k + 1 : ℝ) = q / ((k + 2 : ℝ) * t) := by
      dsimp [u, v, q]; field_simp; ring
    let A : Fin (k + 2) → (Fin (k + 1) → Fin m) → ℝ :=
      fun s y => (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (1 / 2 : ℝ)
    have hA_nn : ∀ s y, 0 ≤ A s y := fun s y =>
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hAt : ∀ s y, A s y ^ t = (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2) := fun s y => by
      dsimp [A]; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring_nf
    let w : Option (Fin (k + 2)) → ℝ := fun o => match o with | some _ => u | none => v
    let g : Option (Fin (k + 2)) → (Fin (k + 2) → Fin m) → ℝ := fun o idx =>
      match o with
      | some s => if a idx = 0 then 0 else a idx ^ 2 * A s (s.removeNth idx) ^ (t - 2)
      | none => ∏ s : Fin (k + 2), (A s (s.removeNth idx) ^ t) ^ (1 / (k + 1 : ℝ))
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin (k + 2)))), 0 ≤ w o := fun o _ => by
      cases o <;> simp [w, hu_pos.le, hv_pos.le]
    have hw_sum : ∑ o : Option (Fin (k + 2)), w o = 1 := by
      rw [Fintype.sum_option]; simp [w, Finset.sum_const, nsmul_eq_mul, add_comm, hkuv]
    have hg_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin (k + 2)))),
        ∀ idx ∈ (Finset.univ : Finset (Fin (k + 2) → Fin m)), 0 ≤ g o idx := fun o _ idx _ => by
      cases o with
      | none => exact Finset.prod_nonneg fun s _ => Real.rpow_nonneg (Real.rpow_nonneg (hA_nn s _) _) _
      | some s =>
        dsimp [g]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hA_nn s _) _)
    have hpt : ∀ idx : Fin (k + 2) → Fin m,
        |a idx| ^ q ≤ ∏ o : Option (Fin (k + 2)), (g o idx) ^ (w o) := by
      intro idx
      by_cases ha : a idx = 0
      · rw [ha, abs_zero, Real.zero_rpow hqpos.ne']
        exact Finset.prod_nonneg fun o _ => Real.rpow_nonneg (hg_nn o (Finset.mem_univ _) idx (Finset.mem_univ _)) _
      · rw [Fintype.prod_option]
        dsimp [w, g]; simp only [if_neg ha]
        have hApos : ∀ s : Fin (k + 2), 0 < A s (s.removeNth idx) := fun s => by
          dsimp [A]; refine Real.rpow_pos_of_pos ?_ _
          have hle : a idx ^ 2 ≤ ∑ j : Fin m, a (s.insertNth j (s.removeNth idx)) ^ 2 := by
            have := Finset.single_le_sum (f := fun j : Fin m => a (s.insertNth j (s.removeNth idx)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ (idx s))
            have hinv : s.insertNth (idx s) (s.removeNth idx) = idx := (insertEquiv s).right_inv idx
            rwa [hinv] at this
          have hpos : 0 < a idx ^ 2 := sq_pos_of_ne_zero ha
          linarith
        have hnone : (∏ s : Fin (k + 2), (A s (s.removeNth idx) ^ t) ^ (1 / (k + 1 : ℝ))) ^ v =
            ∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((2 - t) * u) := by
          rw [← Real.finsetProd_rpow _ _ (fun s _ => Real.rpow_nonneg (Real.rpow_nonneg (hA_nn s _) _) _)]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [← Real.rpow_mul (hA_nn s _), ← Real.rpow_mul (hA_nn s _), huv_rel]; ring_nf
        have hsome : ∏ s : Fin (k + 2), (a idx ^ 2 * A s (s.removeNth idx) ^ (t - 2)) ^ u =
            (|a idx| ^ q) * ∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((t - 2) * u) := by
          have hfac : ∀ s : Fin (k + 2),
              (a idx ^ 2 * A s (s.removeNth idx) ^ (t - 2)) ^ u =
              |a idx| ^ (2 * u) * A s (s.removeNth idx) ^ ((t - 2) * u) := fun s => by
            rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hA_nn s _) _),
              ← sq_abs (a idx), ← Real.rpow_two |a idx|, ← Real.rpow_mul (abs_nonneg _),
              ← Real.rpow_mul (hA_nn s _)]
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; congr 1; push_cast; linarith
        rw [hnone, hsome]
        have hcancel : (∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((2 - t) * u)) *
            (∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((t - 2) * u)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun s _ => ?_
          rw [← Real.rpow_add (hApos s), show (2 - t) * u + (t - 2) * u = 0 by ring, Real.rpow_zero]
        have hr : (∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((2 - t) * u)) *
            (|a idx| ^ q * ∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((t - 2) * u)) =
            |a idx| ^ q * ((∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((2 - t) * u)) *
              (∏ s : Fin (k + 2), A s (s.removeNth idx) ^ ((t - 2) * u))) := by ring
        rw [hr, hcancel, mul_one]
    have hhw := holder_weighted (Finset.univ : Finset (Fin (k + 2) → Fin m))
      (Finset.univ : Finset (Option (Fin (k + 2)))) w g hw_nn hw_sum hg_nn
    have hsum_some : ∀ s : Fin (k + 2),
        ∑ idx : Fin (k + 2) → Fin m, g (some s) idx = ∑ y : Fin (k + 1) → Fin m, A s y ^ t := by
      intro s
      rw [← Equiv.sum_comp (insertEquiv s), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp [g, insertEquiv]
      have hrem : ∀ j : Fin m, s.removeNth (s.insertNth j y : Fin (k + 2) → Fin m) = y := fun j => by
        ext i; simp [Fin.removeNth]
      simp_rw [hrem]
      by_cases hAy : A s y = 0
      · have hsq0 : ∑ j : Fin m, a (s.insertNth j y) ^ 2 = 0 := by
          have := hAy; dsimp [A] at this
          have hnn := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
            sq_nonneg (a (s.insertNth j y))
          rcases hnn.eq_or_lt with h0 | hpos
          · exact h0.symm
          · exact absurd this (Real.rpow_pos_of_pos hpos _).ne'
        have hall0 : ∀ j : Fin m, a (s.insertNth j y) = 0 := fun j =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).mp hsq0 j (Finset.mem_univ j))
        simp [hall0, hAy, Real.zero_rpow htpos.ne']
      · have hApos : 0 < A s y := lt_of_le_of_ne (hA_nn s y) (Ne.symm hAy)
        have hite : ∀ j : Fin m,
            (if a (s.insertNth j y) = 0 then (0 : ℝ) else a (s.insertNth j y) ^ 2 * A s y ^ (t - 2)) =
            a (s.insertNth j y) ^ 2 * A s y ^ (t - 2) := fun j => by
          by_cases h0 : a (s.insertNth j y) = 0 <;> simp [h0]
        simp_rw [hite, ← Finset.sum_mul]
        have hA2 : ∑ j : Fin m, a (s.insertNth j y) ^ 2 = A s y ^ (2 : ℝ) := by
          dsimp [A]; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          norm_num
        rw [hA2, ← Real.rpow_add hApos]; ring_nf
    have hsum_none : ∑ idx : Fin (k + 2) → Fin m, g none idx ≤
        ∏ s : Fin (k + 2), (∑ y : Fin (k + 1) → Fin m, A s y ^ t) ^ (1 / (k + 1 : ℝ)) :=
      loomis_whitney k m (fun s y => A s y ^ t) (fun s y => Real.rpow_nonneg (hA_nn s y) _)
    have hq_bound : ∑ idx : Fin (k + 2) → Fin m, |a idx| ^ q ≤
        ∏ s : Fin (k + 2), (∑ y : Fin (k + 1) → Fin m, A s y ^ t) ^ (q / ((k + 2 : ℝ) * t)) := by
      refine (Finset.sum_le_sum fun idx _ => hpt idx).trans (hhw.trans ?_)
      rw [Fintype.prod_option]
      dsimp [w]
      have hnone_pow : (∑ idx, g none idx) ^ v ≤
          ∏ s : Fin (k + 2), (∑ y : Fin (k + 1) → Fin m, A s y ^ t) ^ (v / (k + 1 : ℝ)) := by
        have h1 := Real.rpow_le_rpow
          (Finset.sum_nonneg fun idx _ => hg_nn none (Finset.mem_univ _) idx (Finset.mem_univ _))
          hsum_none hv_pos.le
        refine h1.trans (le_of_eq ?_)
        rw [← Real.finsetProd_rpow _ _ (fun s _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hA_nn s y) _) _)]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [← Real.rpow_mul (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hA_nn s y) _)]
        ring_nf
      have hsome_nn : 0 ≤ ∏ s : Fin (k + 2), (∑ idx, g (some s) idx) ^ u :=
        Finset.prod_nonneg fun s _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun idx _ =>
            hg_nn (some s) (Finset.mem_univ _) idx (Finset.mem_univ _)) _
      calc (∑ idx, g none idx) ^ v * ∏ s, (∑ idx, g (some s) idx) ^ u
          ≤ (∏ s, (∑ y, A s y ^ t) ^ (v / (k + 1 : ℝ))) *
              ∏ s, (∑ y, A s y ^ t) ^ u := by
            simp_rw [hsum_some] at hsome_nn ⊢
            exact mul_le_mul_of_nonneg_right hnone_pow hsome_nn
        _ = ∏ s, (∑ y, A s y ^ t) ^ (q / ((k + 2 : ℝ) * t)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun s _ => ?_
            have hS_nn : 0 ≤ ∑ y : Fin (k + 1) → Fin m, A s y ^ t :=
              Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hA_nn s y) _
            rcases hS_nn.eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow hu_pos.ne', mul_zero,
                Real.zero_rpow (by positivity)]
            · rw [← Real.rpow_add hpos, add_comm (v / (k + 1 : ℝ)) u, huv_exp]
    have hfinal := Real.rpow_le_rpow
      (Finset.sum_nonneg fun idx _ => Real.rpow_nonneg (abs_nonneg _) _)
      hq_bound (show 0 ≤ 1 / q by positivity)
    refine hfinal.trans (le_of_eq ?_)
    rw [← Real.finsetProd_rpow _ _ (fun s _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hA_nn s y) _) _)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hA_nn s y) _),
      show q / ((k + 2 : ℝ) * t) * (1 / q) = 1 / ((k + 2 : ℝ) * t) by field_simp]
    simp_rw [hAt]

/-! ### Part 2: Elementary Bonami `(4, 2)` Khintchine & Multilinear Bounds -/

private noncomputable def avgB {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ y, g y

private lemma avgB_add {m : ℕ} (g h : (Fin m → Bool) → ℝ) :
    avgB (fun y => g y + h y) = avgB g + avgB h := by
  simp only [avgB, Finset.sum_add_distrib, mul_add]

private lemma avgB_const_mul {m : ℕ} (c : ℝ) (g : (Fin m → Bool) → ℝ) :
    avgB (fun y => c * g y) = c * avgB g := by
  simp only [avgB, ← Finset.mul_sum]; ring

private lemma avgB_const {m : ℕ} (c : ℝ) : avgB (fun _ : Fin m → Bool => c) = c := by
  simp only [avgB, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  field_simp

private lemma avgB_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    avgB g = (avgB (fun y : Fin m → Bool => g (Fin.cons false y)) +
      avgB (fun y : Fin m → Bool => g (Fin.cons true y))) / 2 := by
  unfold avgB
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  field_simp; ring

private lemma linear_second_moment : ∀ (m : ℕ) (c : Fin m → ℝ),
    avgB (fun y : Fin m → Bool => (∑ j, c j * sgn (y j)) ^ 2) = ∑ j, c j ^ 2 := by
  intro m
  induction m with
  | zero => intro c; simp [avgB_const]
  | succ m ih =>
    intro c
    let c' : Fin m → ℝ := fun j => c j.succ
    rw [avgB_cons]
    have hsplit : ∀ b (y : Fin m → Bool),
        ∑ j : Fin (m + 1), c j * sgn (Fin.cons b y j) =
        c 0 * sgn b + ∑ j : Fin m, c' j * sgn (y j) := fun b y => by
      rw [Fin.sum_univ_succ]; simp [c']
    simp_rw [hsplit]
    have hpair : ∀ y : Fin m → Bool,
        ((c 0 * sgn false + ∑ j, c' j * sgn (y j)) ^ 2 +
         (c 0 * sgn true + ∑ j, c' j * sgn (y j)) ^ 2) / 2 =
        c 0 ^ 2 + (∑ j, c' j * sgn (y j)) ^ 2 := fun y => by simp [sgn]; ring
    have hcomb : (avgB (fun y => (c 0 * sgn false + ∑ j, c' j * sgn (y j)) ^ 2) +
        avgB (fun y => (c 0 * sgn true + ∑ j, c' j * sgn (y j)) ^ 2)) / 2 =
        c 0 ^ 2 + avgB (fun y => (∑ j, c' j * sgn (y j)) ^ 2) := by
      rw [← avgB_add, show ∀ r : ℝ, r / 2 = (1 / 2) * r from fun _ => by ring, ← avgB_const_mul]
      calc avgB (fun y => 1 / 2 * ((c 0 * sgn false + ∑ j, c' j * sgn (y j)) ^ 2 +
            (c 0 * sgn true + ∑ j, c' j * sgn (y j)) ^ 2))
          = avgB (fun y => c 0 ^ 2 + (∑ j, c' j * sgn (y j)) ^ 2) :=
            congrArg avgB (funext fun y => by linarith [hpair y])
        _ = _ := by rw [avgB_add, avgB_const]
    rw [hcomb, ih c', Fin.sum_univ_succ]

private lemma linear_fourth_moment : ∀ (m : ℕ) (c : Fin m → ℝ),
    avgB (fun y : Fin m → Bool => (∑ j, c j * sgn (y j)) ^ 4) ≤ 3 * (∑ j, c j ^ 2) ^ 2 := by
  intro m
  induction m with
  | zero => intro c; simp [avgB_const]
  | succ m ih =>
    intro c
    let c' : Fin m → ℝ := fun j => c j.succ
    rw [avgB_cons]
    have hsplit : ∀ b (y : Fin m → Bool),
        ∑ j : Fin (m + 1), c j * sgn (Fin.cons b y j) =
        c 0 * sgn b + ∑ j : Fin m, c' j * sgn (y j) := fun b y => by
      rw [Fin.sum_univ_succ]; simp [c']
    simp_rw [hsplit]
    have hpair : ∀ y : Fin m → Bool,
        ((c 0 * sgn false + ∑ j, c' j * sgn (y j)) ^ 4 +
         (c 0 * sgn true + ∑ j, c' j * sgn (y j)) ^ 4) / 2 =
        (∑ j, c' j * sgn (y j)) ^ 4 + 6 * c 0 ^ 2 * (∑ j, c' j * sgn (y j)) ^ 2 + c 0 ^ 4 := fun y => by
      simp [sgn]; ring
    have hcomb : (avgB (fun y => (c 0 * sgn false + ∑ j, c' j * sgn (y j)) ^ 4) +
        avgB (fun y => (c 0 * sgn true + ∑ j, c' j * sgn (y j)) ^ 4)) / 2 =
        avgB (fun y => (∑ j, c' j * sgn (y j)) ^ 4) +
          6 * c 0 ^ 2 * avgB (fun y => (∑ j, c' j * sgn (y j)) ^ 2) + c 0 ^ 4 := by
      rw [← avgB_add, show ∀ r : ℝ, r / 2 = (1 / 2) * r from fun _ => by ring, ← avgB_const_mul]
      calc avgB (fun y => 1 / 2 * ((c 0 * sgn false + ∑ j, c' j * sgn (y j)) ^ 4 +
            (c 0 * sgn true + ∑ j, c' j * sgn (y j)) ^ 4))
          = avgB (fun y => (∑ j, c' j * sgn (y j)) ^ 4 +
              6 * c 0 ^ 2 * (∑ j, c' j * sgn (y j)) ^ 2 + c 0 ^ 4) :=
            congrArg avgB (funext fun y => by linarith [hpair y])
        _ = _ := by rw [avgB_add, avgB_add, avgB_const_mul, avgB_const]
    rw [hcomb, linear_second_moment m c', Fin.sum_univ_succ]
    have hih := ih c'
    have h4 : 0 ≤ c 0 ^ 4 := by positivity
    nlinarith [show c 0 ^ 4 = (c 0 ^ 2) ^ 2 by ring]

private lemma khintchine_deg1 {m : ℕ} {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (c : Fin m → ℝ) :
    (∑ j : Fin m, c j ^ 2) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ (1 / q - 1 / 2) * (avgB (fun y : Fin m → Bool => |∑ j, c j * sgn (y j)| ^ q)) ^ (1 / q) := by
  have hqpos : 0 < q := by linarith
  set S2 := ∑ j : Fin m, c j ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS2_nn.eq_or_lt with h0 | hS2_pos
  · rw [← h0, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _)
  · set θ := 2 / (4 - q)
    have h4mq : 0 < 4 - q := by linarith
    have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ1 : θ ≤ 1 := by dsimp [θ]; rw [div_le_one h4mq]; linarith
    have h1m : 1 - θ = (2 - q) / (4 - q) := by dsimp [θ]; field_simp; ring
    let L : (Fin m → Bool) → ℝ := fun y => ∑ j, c j * sgn (y j)
    have h2m : avgB (fun y => L y ^ 2) = S2 := linear_second_moment m c
    have h4m : avgB (fun y => L y ^ 4) ≤ 3 * S2 ^ 2 := linear_fourth_moment m c
    have h2_eq : S2 = (1 / (2 : ℝ) ^ m) * ∑ y : Fin m → Bool, (|L y| ^ q) ^ θ * (|L y| ^ (4 : ℝ)) ^ (1 - θ) := by
      rw [← h2m]; unfold avgB; congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        ← sq_abs (L y), ← Real.rpow_two |L y|]
      by_cases hLy : L y = 0
      · simp [hLy, Real.zero_rpow (show q * θ ≠ 0 by positivity)]
      · rw [← Real.rpow_add (abs_pos.mpr hLy)]
        congr 1; rw [h1m]; dsimp [θ]; field_simp; ring
    have hhol := holder_two (Finset.univ : Finset (Fin m → Bool)) hθ0 hθ1
      (fun y => |L y| ^ q) (fun y => |L y| ^ (4 : ℝ))
      (fun y _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun y _ => Real.rpow_nonneg (abs_nonneg _) _)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have havgLq_nn : 0 ≤ avgB (fun y => |L y| ^ q) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    have havg_hol : S2 ≤ avgB (fun y => |L y| ^ q) ^ θ * avgB (fun y => L y ^ 4) ^ (1 - θ) := by
      rw [h2_eq]
      have hscale : (1 / (2 : ℝ) ^ m) = (1 / (2 : ℝ) ^ m) ^ θ * (1 / (2 : ℝ) ^ m) ^ (1 - θ) := by
        rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      calc (1 / (2 : ℝ) ^ m) * ∑ y, (|L y| ^ q) ^ θ * (|L y| ^ (4 : ℝ)) ^ (1 - θ)
          ≤ (1 / (2 : ℝ) ^ m) * ((∑ y, |L y| ^ q) ^ θ * (∑ y, |L y| ^ (4 : ℝ)) ^ (1 - θ)) :=
            mul_le_mul_of_nonneg_left hhol (by positivity)
        _ = ((1 / (2 : ℝ) ^ m) ^ θ * (∑ y, |L y| ^ q) ^ θ) *
              ((1 / (2 : ℝ) ^ m) ^ (1 - θ) * (∑ y, |L y| ^ (4 : ℝ)) ^ (1 - θ)) := by
            (conv_lhs => rw [hscale]); ring
        _ = avgB (fun y => |L y| ^ q) ^ θ * avgB (fun y => L y ^ 4) ^ (1 - θ) := by
            unfold avgB
            rw [← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
            congr 2; congr 1; refine Finset.sum_congr rfl fun y _ => ?_
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show |L y| ^ 4 = (|L y| ^ 2) ^ 2 by ring, sq_abs]; ring
    have h4pow := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity))
      h4m (by linarith : 0 ≤ 1 - θ)
    have hstep : S2 ≤ avgB (fun y => |L y| ^ q) ^ θ * ((3 : ℝ) ^ (1 - θ) * S2 ^ (2 * (1 - θ))) := by
      refine havg_hol.trans ?_
      refine (mul_le_mul_of_nonneg_left h4pow (Real.rpow_nonneg havgLq_nn _)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two S2, ← Real.rpow_mul hS2_nn]
    have hS2_div : S2 ^ (1 - 2 * (1 - θ)) ≤ (3 : ℝ) ^ (1 - θ) * avgB (fun y => |L y| ^ q) ^ θ := by
      have hfac : S2 = S2 ^ (1 - 2 * (1 - θ)) * S2 ^ (2 * (1 - θ)) := by
        rw [← Real.rpow_add hS2_pos, sub_add_cancel, Real.rpow_one]
      have hpos : 0 < S2 ^ (2 * (1 - θ)) := Real.rpow_pos_of_pos hS2_pos _
      conv_lhs at hstep => rw [hfac]
      exact le_of_mul_le_mul_right (by linarith) hpos
    have hexp_pos : 0 < 1 / (q * θ) := by positivity
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hS2_nn _) hS2_div hexp_pos.le
    rw [← Real.rpow_mul hS2_nn, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg havgLq_nn _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul havgLq_nn] at hr
    have he1 : (1 - 2 * (1 - θ)) * (1 / (q * θ)) = 1 / 2 := by
      rw [h1m]; dsimp [θ]; field_simp; ring
    have he2 : (1 - θ) * (1 / (q * θ)) = 1 / q - 1 / 2 := by
      rw [h1m]; dsimp [θ]; field_simp
    have he3 : θ * (1 / (q * θ)) = 1 / q := by dsimp [θ]; field_simp
    rw [he1, he2, he3] at hr
    exact hr

/-! ### Part 3: Rainbow Forms, Derivative-Coupled `L²(ℓ_p)` BH, & `Theorem M2-STAR` -/

private noncomputable def avKM {k m : ℕ} (g : (Fin k → Fin m → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (k * m)) * ∑ x, g x

private lemma avKM_nonneg {k m : ℕ} {g : (Fin k → Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avKM g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)

private lemma avgB_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ avgB g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)

private noncomputable def evalF {k m : ℕ} (a : (Fin k → Fin m) → ℝ)
    (x : Fin k → Fin m → Bool) : ℝ :=
  ∑ idx : Fin k → Fin m, a idx * ∏ r : Fin k, sgn (x r (idx r))

private noncomputable def derivF {k m : ℕ} (a : (Fin k → Fin m) → ℝ)
    (r : Fin k) (j : Fin m) (x : Fin k → Fin m → Bool) : ℝ :=
  (evalF a (Function.update x r (Function.update (x r) j false)) -
   evalF a (Function.update x r (Function.update (x r) j true))) / 2

private lemma avKM_insert {k m : ℕ} (s : Fin (k + 1)) (g : (Fin (k + 1) → Fin m → Bool) → ℝ) :
    avKM g = avgB (fun y : Fin m → Bool => avKM (fun z : Fin k → Fin m → Bool => g (s.insertNth y z))) := by
  unfold avKM avgB
  rw [← Equiv.sum_comp (insertEquiv s), Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have h1 : (k + 1) * m = m + k * m := by ring
  rw [h1, pow_add]; field_simp

private lemma derivF_eq_sum {k m : ℕ} (a : (Fin k → Fin m) → ℝ) (r : Fin k) (j : Fin m)
    (x : Fin k → Fin m → Bool) :
    derivF a r j x = ∑ idx : Fin k → Fin m,
      if idx r = j then a idx * ∏ s ∈ Finset.univ.erase r, sgn (x s (idx s)) else 0 := by
  unfold derivF evalF
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hprod : ∀ b : Bool,
      ∏ s : Fin k, sgn (Function.update x r (Function.update (x r) j b) s (idx s)) =
      sgn (Function.update (x r) j b (idx r)) *
        ∏ s ∈ Finset.univ.erase r, sgn (x s (idx s)) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [hprod false, hprod true]
  by_cases hj : idx r = j
  · rw [if_pos hj, hj, Function.update_self, Function.update_self]; simp [sgn]
  · rw [if_neg hj, Function.update_of_ne hj, Function.update_of_ne hj]; ring

private lemma derivF_indep_block {k m : ℕ} (a : (Fin k → Fin m) → ℝ) (r : Fin k) (j : Fin m)
    (x : Fin k → Fin m → Bool) (y : Fin m → Bool) :
    derivF a r j (Function.update x r y) = derivF a r j x := by
  simp_rw [derivF_eq_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  split_ifs
  · congr 1; refine Finset.prod_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  · rfl

private lemma evalF_update_eq {k m : ℕ} (a : (Fin k → Fin m) → ℝ) (r : Fin k)
    (x : Fin k → Fin m → Bool) (y : Fin m → Bool) :
    evalF a (Function.update x r y) = ∑ j : Fin m, derivF a r j x * sgn (y j) := by
  unfold evalF
  have hpart : ∀ idx : Fin k → Fin m,
      a idx * ∏ s : Fin k, sgn (Function.update x r y s (idx s)) =
      ∑ j : Fin m, (if idx r = j then a idx * ∏ s ∈ Finset.univ.erase r, sgn (x s (idx s)) else 0) *
        sgn (y j) := by
    intro idx
    rw [Finset.sum_eq_single (idx r)]
    · rw [if_pos rfl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
      have hrest : ∏ s ∈ Finset.univ.erase r, sgn (Function.update x r y s (idx s)) =
          ∏ s ∈ Finset.univ.erase r, sgn (x s (idx s)) :=
        Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      rw [hrest]; ring
    · intro j _ hj; rw [if_neg hj.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivF_eq_sum, Finset.sum_mul]

private lemma sum_abs_derivF_le {k m : ℕ} {a : (Fin k → Fin m) → ℝ}
    (hF : ∀ x, |evalF a x| ≤ 1) (r : Fin k) (x : Fin k → Fin m → Bool) :
    ∑ j : Fin m, |derivF a r j x| ≤ 1 := by
  let y : Fin m → Bool := fun j => decide (derivF a r j x < 0)
  have hterm : ∀ j : Fin m, |derivF a r j x| = derivF a r j x * sgn (y j) := fun j => by
    dsimp [y]; by_cases h : derivF a r j x < 0
    · rw [decide_eq_true h, abs_of_neg h]; norm_num [sgn]
    · push Not at h; rw [decide_eq_false (not_lt.mpr h), abs_of_nonneg h]; norm_num [sgn]
  simp_rw [hterm, ← evalF_update_eq a r x y]
  exact (le_abs_self _).trans (hF _)

private lemma khintchine_multi : ∀ (k m : ℕ) {p : ℝ}, 1 ≤ p → p ≤ 2 →
    ∀ a : (Fin k → Fin m) → ℝ,
    (∑ idx : Fin k → Fin m, a idx ^ 2) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ ((k : ℝ) * (1 / p - 1 / 2)) *
        (avKM (fun x : Fin k → Fin m → Bool => |evalF a x| ^ p)) ^ (1 / p) := by
  intro k
  induction k with
  | zero =>
    intro m p hp1 hp2 a
    have hidx : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
      ext idx; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim idx Fin.elim0
    have hx : (Finset.univ : Finset (Fin 0 → Fin m → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avKM evalF
    rw [hidx, hx]
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, div_one]
    have hppos : 0 < p := by linarith
    rw [← sq_abs, ← Real.rpow_two |a Fin.elim0|, ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _)]
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2 : p * (1 / p) = 1 := by field_simp
    rw [h1, h2]
  | succ k ih =>
    intro m p hp1 hp2 a
    have hppos : 0 < p := by linarith
    let b : Fin m → (Fin k → Fin m) → ℝ := fun j y => a (Fin.cons j y)
    have hsum_a : ∑ idx : Fin (k + 1) → Fin m, a idx ^ 2 =
        ∑ j : Fin m, ∑ y : Fin k → Fin m, b j y ^ 2 := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)), Fintype.sum_prod_type]
      rfl
    have heval : ∀ (y : Fin m → Bool) (z : Fin k → Fin m → Bool),
        evalF a (Fin.cons y z) = ∑ j : Fin m, evalF (b j) z * sgn (y j) := by
      intro y z; unfold evalF
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      dsimp [b]; ring
    have hih_sq : ∀ j : Fin m, ∑ y : Fin k → Fin m, b j y ^ 2 ≤
        (3 : ℝ) ^ (2 * (k : ℝ) * (1 / p - 1 / 2)) *
          (avKM (fun z : Fin k → Fin m → Bool => |evalF (b j) z| ^ p)) ^ (2 / p) := by
      intro j
      have hav_nn : 0 ≤ avKM (fun z : Fin k → Fin m → Bool => |evalF (b j) z| ^ p) :=
        avKM_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
      have h := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        (ih m hp1 hp2 (b j)) (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hav_nn _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hav_nn] at h
      simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using h
    have hstep1 : (∑ idx : Fin (k + 1) → Fin m, a idx ^ 2) ^ (1 / 2 : ℝ) ≤
        (3 : ℝ) ^ ((k : ℝ) * (1 / p - 1 / 2)) *
          (∑ j : Fin m, (avKM (fun z : Fin k → Fin m → Bool => |evalF (b j) z| ^ p)) ^ (2 / p)) ^
            (1 / 2 : ℝ) := by
      rw [hsum_a]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hih_sq j
      rw [← Finset.mul_sum] at hs
      have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine hr.trans (le_of_eq ?_)
      have hsum_nn : 0 ≤ ∑ j : Fin m, (avKM (fun z : Fin k → Fin m → Bool => |evalF (b j) z| ^ p)) ^ (2 / p) :=
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (avKM_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hsum_nn, ← Real.rpow_mul (by norm_num)]
      congr 1; congr 1; ring
    have hmink : (∑ j : Fin m, (avKM (fun z : Fin k → Fin m → Bool => |evalF (b j) z| ^ p)) ^ (2 / p)) ^
        (1 / 2 : ℝ) ≤
        (avKM (fun z : Fin k → Fin m → Bool => (∑ j : Fin m, evalF (b j) z ^ 2) ^ (p / 2))) ^ (1 / p) := by
      have hr1 : 1 ≤ 2 / p := by rw [one_le_div hppos]; exact hp2
      have hm := minkowski_rpow (Finset.univ : Finset (Fin m))
        (Finset.univ : Finset (Fin k → Fin m → Bool)) hr1
        (fun j z => (1 / (2 : ℝ) ^ (k * m)) * |evalF (b j) z| ^ p)
        (fun j _ z _ => mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)) _) _)
        hm (show 0 ≤ 1 / p by positivity)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)) _),
        show 1 / (2 / p) * (1 / p) = 1 / 2 by field_simp] at hpow
      have hlhs : ∀ j : Fin m,
          ∑ z : Fin k → Fin m → Bool, (1 / (2 : ℝ) ^ (k * m)) * |evalF (b j) z| ^ p =
          avKM (fun z => |evalF (b j) z| ^ p) := fun j => by unfold avKM; rw [Finset.mul_sum]
      have hrhs : ∑ z : Fin k → Fin m → Bool,
          (∑ j : Fin m, ((1 / (2 : ℝ) ^ (k * m)) * |evalF (b j) z| ^ p) ^ (2 / p)) ^ (1 / (2 / p)) =
          avKM (fun z => (∑ j : Fin m, evalF (b j) z ^ 2) ^ (p / 2)) := by
        unfold avKM; rw [Finset.mul_sum]
        have hc_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k * m) := by positivity
        refine Finset.sum_congr rfl fun z _ => ?_
        have hfac : ∀ j : Fin m,
            ((1 / (2 : ℝ) ^ (k * m)) * |evalF (b j) z| ^ p) ^ (2 / p) =
            (1 / (2 : ℝ) ^ (k * m)) ^ (2 / p) * evalF (b j) z ^ 2 := fun j => by
          rw [Real.mul_rpow hc_nn (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), show p * (2 / p) = 2 by field_simp,
            Real.rpow_two, sq_abs]
        simp_rw [hfac, ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg hc_nn _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ← Real.rpow_mul hc_nn, mul_one_div_cancel (by positivity : (2 : ℝ) / p ≠ 0),
          Real.rpow_one, show 1 / (2 / p) = p / 2 by field_simp]
      simp_rw [hlhs] at hpow; rw [hrhs] at hpow; exact hpow
    have hkhin_z : ∀ z : Fin k → Fin m → Bool,
        (∑ j : Fin m, evalF (b j) z ^ 2) ^ (p / 2) ≤
          (3 : ℝ) ^ (p * (1 / p - 1 / 2)) * avgB (fun y : Fin m → Bool => |evalF a (Fin.cons y z)| ^ p) := by
      intro z
      have hk1 := khintchine_deg1 hp1 hp2 (fun j => evalF (b j) z)
      have havg_nn : 0 ≤ avgB (fun y : Fin m → Bool => |∑ j : Fin m, evalF (b j) z * sgn (y j)| ^ p) :=
        avgB_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) hk1 hppos.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        show (1 / 2 : ℝ) * p = p / 2 by ring,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg havg_nn _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul havg_nn,
        one_div_mul_cancel hppos.ne', Real.rpow_one] at hpow
      simp_rw [← heval] at hpow
      simpa [mul_comm] using hpow
    have hstep2 : (avKM (fun z : Fin k → Fin m → Bool => (∑ j : Fin m, evalF (b j) z ^ 2) ^ (p / 2))) ^
        (1 / p) ≤
        (3 : ℝ) ^ (1 / p - 1 / 2) * (avKM (fun x : Fin (k + 1) → Fin m → Bool => |evalF a x| ^ p)) ^ (1 / p) := by
      have havg : avKM (fun z => (∑ j, evalF (b j) z ^ 2) ^ (p / 2)) ≤
          (3 : ℝ) ^ (p * (1 / p - 1 / 2)) * avKM (fun x : Fin (k + 1) → Fin m → Bool => |evalF a x| ^ p) := by
        have hfub : avKM (fun x : Fin (k + 1) → Fin m → Bool => |evalF a x| ^ p) =
            avKM (fun z : Fin k → Fin m → Bool => avgB (fun y : Fin m → Bool => |evalF a (Fin.cons y z)| ^ p)) := by
          rw [avKM_insert 0]
          unfold avgB avKM
          simp_rw [← Finset.mul_sum]
          rw [← mul_assoc, ← mul_assoc, Finset.sum_comm]
          congr 1; · ring
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Fin.insertNth_zero]; simp only [cast_eq]
        rw [hfub]
        unfold avKM; rw [← mul_assoc, mul_comm ((3 : ℝ) ^ _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => hkhin_z z
      have hr := Real.rpow_le_rpow
        (avKM_nonneg fun _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        havg (show 0 ≤ 1 / p by positivity)
      refine hr.trans (le_of_eq ?_)
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (avKM_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (by norm_num),
        show p * (1 / p - 1 / 2) * (1 / p) = 1 / p - 1 / 2 by field_simp]
    calc (∑ idx : Fin (k + 1) → Fin m, a idx ^ 2) ^ (1 / 2 : ℝ)
        ≤ (3 : ℝ) ^ ((k : ℝ) * (1 / p - 1 / 2)) *
            (∑ j : Fin m, (avKM (fun z => |evalF (b j) z| ^ p)) ^ (2 / p)) ^ (1 / 2 : ℝ) := hstep1
      _ ≤ (3 : ℝ) ^ ((k : ℝ) * (1 / p - 1 / 2)) *
            ((3 : ℝ) ^ (1 / p - 1 / 2) * (avKM (fun x => |evalF a x| ^ p)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left (hmink.trans hstep2) (Real.rpow_nonneg (by norm_num) _)
      _ = (3 : ℝ) ^ ((k + 1 : ℕ) * (1 / p - 1 / 2)) * (avKM (fun x => |evalF a x| ^ p)) ^ (1 / p) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 2; push_cast; ring

private noncomputable def rho (k : ℕ) (p : ℝ) : ℝ :=
  2 * (k : ℝ) * p / (2 + ((k : ℝ) - 1) * p)

private lemma rho_inv {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 ≤ p) :
    1 / rho k p = 1 / 2 + (1 / (k : ℝ)) * (1 / p - 1 / 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hppos : 0 < p := by linarith
  have hden : 0 < 2 + ((k : ℝ) - 1) * p := by
    have : 0 ≤ ((k : ℝ) - 1) * p := mul_nonneg (by linarith) hppos.le
    linarith
  unfold rho; field_simp; ring

private lemma rho_bounds {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    p ≤ rho k p ∧ rho k p ≤ 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hppos : 0 < p := by linarith
  have hden : 0 < 2 + ((k : ℝ) - 1) * p := by nlinarith
  have hprod : 0 ≤ ((k : ℝ) - 1) * (2 - p) := mul_nonneg (by linarith) (by linarith)
  unfold rho
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

private lemma blei_one_coord {k m : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (a : (Fin k → Fin m) → ℝ) :
    (∑ idx : Fin k → Fin m, |a idx| ^ rho k p) ^ (1 / rho k p) ≤
      ∏ r : Fin k,
        (∑ j : Fin m, (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j),
          a idx ^ 2) ^ (p / 2)) ^ (1 / ((k : ℝ) * p)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hppos : 0 < p := by linarith
  have hqbd := rho_bounds hk hp1 hp2
  set q := rho k p
  have hqpos : 0 < q := by linarith
  let S : Fin k → Fin m → ℝ := fun r j =>
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j), a idx ^ 2) ^ (1 / 2 : ℝ)
  have hS_nn : ∀ r j, 0 ≤ S r j := fun r j =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hSp : ∀ r j, S r j ^ p =
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j), a idx ^ 2) ^ (p / 2) := fun r j => by
    dsimp [S]; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring_nf
  rcases hp2.eq_or_lt with rfl | hp_lt2
  · have hq2 : q = 2 := by
      have h1 := rho_inv hk (by norm_num : (1 : ℝ) ≤ 2)
      have h2 : 1 / q = 1 / 2 := by dsimp [q]; rw [h1]; ring
      field_simp at h2; linarith
    rw [hq2]
    have hfac : ∀ r : Fin k,
        ∑ j : Fin m, (∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j),
          a idx ^ 2) ^ ((2 : ℝ) / 2) = ∑ idx : Fin k → Fin m, |a idx| ^ (2 : ℝ) := by
      intro r
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin k → Fin m => idx r)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun idx _ => ?_
      rw [Real.rpow_two, sq_abs]
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    have hexp : 1 / ((k : ℝ) * 2) * (k : ℝ) = 1 / 2 := by field_simp
    rw [hexp]
  · set u := q / (2 * (k : ℝ))
    set v := 1 - q / 2
    have hq_lt2 : q < 2 := by
      have hinv := rho_inv hk hp1
      have hlt : 1 / 2 < 1 / q := by
        dsimp [q]; rw [hinv]
        have : 0 < 1 / p - 1 / 2 := by rw [sub_pos, div_lt_div_iff₀ (by norm_num) hppos]; linarith
        nlinarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
      rw [div_lt_div_iff₀ (by norm_num) hqpos] at hlt; linarith
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hv_pos : 0 < v := by dsimp [v]; linarith
    have hkuv : (k : ℝ) * u + v = 1 := by dsimp [u, v]; field_simp; ring
    have h2ku : 2 * (k : ℝ) * u = q := by dsimp [u]; field_simp
    have huv_rel : (2 - p) * u = p * v := by
      have hinv := rho_inv hk hp1
      dsimp [u, v]
      have h1 : 1 / q - 1 / 2 = (2 - p) / (2 * (k : ℝ) * p) := by
        dsimp [q]; rw [hinv]; field_simp; ring
      have h2 : 1 - q / 2 = q * (2 - p) / (2 * (k : ℝ) * p) := by
        calc 1 - q / 2 = q * (1 / q - 1 / 2) := by field_simp
          _ = q * ((2 - p) / (2 * (k : ℝ) * p)) := by rw [h1]
          _ = _ := by ring
      rw [h2]; field_simp
    have huv_exp : u + v = q / ((k : ℝ) * p) := by
      have hinv := rho_inv hk hp1
      dsimp [u, v]
      have h1 : 1 / (2 * (k : ℝ)) + (1 / q - 1 / 2) = 1 / ((k : ℝ) * p) := by
        dsimp [q]; rw [hinv]; field_simp; ring
      calc q / (2 * (k : ℝ)) + (1 - q / 2)
          = q * (1 / (2 * (k : ℝ)) + (1 / q - 1 / 2)) := by field_simp
        _ = q * (1 / ((k : ℝ) * p)) := by rw [h1]
        _ = _ := by ring
    let w : Option (Fin k) → ℝ := fun o => match o with | some _ => u | none => v
    let g : Option (Fin k) → (Fin k → Fin m) → ℝ := fun o idx =>
      match o with
      | some r => if a idx = 0 then 0 else a idx ^ 2 * S r (idx r) ^ (p - 2)
      | none => ∏ r : Fin k, S r (idx r) ^ p
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))), 0 ≤ w o := fun o _ => by
      cases o <;> simp [w, hu_pos.le, hv_pos.le]
    have hw_sum : ∑ o : Option (Fin k), w o = 1 := by
      rw [Fintype.sum_option]; simp [w, Finset.sum_const, nsmul_eq_mul, add_comm, hkuv]
    have hg_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin k))),
        ∀ idx ∈ (Finset.univ : Finset (Fin k → Fin m)), 0 ≤ g o idx := fun o _ idx _ => by
      cases o with
      | none => exact Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hS_nn r _) _
      | some r => dsimp [g]; split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hS_nn r _) _)]
    have hpt : ∀ idx : Fin k → Fin m,
        |a idx| ^ q ≤ ∏ o : Option (Fin k), (g o idx) ^ (w o) := by
      intro idx
      by_cases ha : a idx = 0
      · rw [ha, abs_zero, Real.zero_rpow hqpos.ne']
        exact Finset.prod_nonneg fun o _ =>
          Real.rpow_nonneg (hg_nn o (Finset.mem_univ _) idx (Finset.mem_univ _)) _
      · rw [Fintype.prod_option]; dsimp [w, g]; simp only [if_neg ha]
        have hSpos : ∀ r : Fin k, 0 < S r (idx r) := fun r => by
          dsimp [S]; refine Real.rpow_pos_of_pos ?_ _
          have hle := Finset.single_le_sum
            (s := Finset.univ.filter (fun id' : Fin k → Fin m => id' r = idx r))
            (f := fun id' : Fin k → Fin m => a id' ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, rfl⟩)
          have : 0 < a idx ^ 2 := sq_pos_of_ne_zero ha
          linarith
        have hnone : (∏ r : Fin k, S r (idx r) ^ p) ^ v =
            ∏ r : Fin k, S r (idx r) ^ ((2 - p) * u) := by
          rw [← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (hS_nn r _) _)]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Real.rpow_mul (hS_nn r _), huv_rel]
        have hsome : ∏ r : Fin k, (a idx ^ 2 * S r (idx r) ^ (p - 2)) ^ u =
            |a idx| ^ q * ∏ r : Fin k, S r (idx r) ^ ((p - 2) * u) := by
          have hfac : ∀ r : Fin k,
              (a idx ^ 2 * S r (idx r) ^ (p - 2)) ^ u =
              |a idx| ^ (2 * u) * S r (idx r) ^ ((p - 2) * u) := fun r => by
            rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hS_nn r _) _),
              ← sq_abs (a idx), ← Real.rpow_two |a idx|, ← Real.rpow_mul (abs_nonneg _),
              ← Real.rpow_mul (hS_nn r _)]
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; congr 1; linarith
        rw [hnone, hsome]
        have hcancel : (∏ r : Fin k, S r (idx r) ^ ((2 - p) * u)) *
            (∏ r : Fin k, S r (idx r) ^ ((p - 2) * u)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun r _ => ?_
          rw [← Real.rpow_add (hSpos r), show (2 - p) * u + (p - 2) * u = 0 by ring, Real.rpow_zero]
        have hr : (∏ r : Fin k, S r (idx r) ^ ((2 - p) * u)) *
            (|a idx| ^ q * ∏ r : Fin k, S r (idx r) ^ ((p - 2) * u)) =
            |a idx| ^ q * ((∏ r : Fin k, S r (idx r) ^ ((2 - p) * u)) *
              (∏ r : Fin k, S r (idx r) ^ ((p - 2) * u))) := by ring
        rw [hr, hcancel, mul_one]
    have hhw := holder_weighted (Finset.univ : Finset (Fin k → Fin m))
      (Finset.univ : Finset (Option (Fin k))) w g hw_nn hw_sum hg_nn
    have hsum_some : ∀ r : Fin k,
        ∑ idx : Fin k → Fin m, g (some r) idx = ∑ j : Fin m, S r j ^ p := by
      intro r
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin k → Fin m => idx r)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [g]
      by_cases hSrj : S r j = 0
      · have hsq0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j), a idx ^ 2 = 0 := by
          have := hSrj; dsimp [S] at this
          have hnn := Finset.sum_nonneg (s := Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j))
            fun idx _ => sq_nonneg (a idx)
          rcases hnn.eq_or_lt with h0 | hpos
          · exact h0.symm
          · exact absurd this (Real.rpow_pos_of_pos hpos _).ne'
        have hall0 : ∀ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j), a idx = 0 :=
          fun idx hidx => sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq0 idx hidx)
        rw [Finset.sum_eq_zero fun idx hidx => by simp [hall0 idx hidx], hSrj, Real.zero_rpow hppos.ne']
      · have hSpos : 0 < S r j := lt_of_le_of_ne (hS_nn r j) (Ne.symm hSrj)
        have hite : ∀ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j),
            (if a idx = 0 then (0 : ℝ) else a idx ^ 2 * S r (idx r) ^ (p - 2)) =
            a idx ^ 2 * S r j ^ (p - 2) := fun idx hidx => by
          rw [(Finset.mem_filter.mp hidx).2]; by_cases h0 : a idx = 0 <;> simp [h0]
        rw [Finset.sum_congr rfl hite, ← Finset.sum_mul]
        have hS2 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin m => idx r = j), a idx ^ 2 =
            S r j ^ (2 : ℝ) := by
          dsimp [S]; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; norm_num
        rw [hS2, ← Real.rpow_add hSpos]; ring_nf
    have hsum_none : ∑ idx : Fin k → Fin m, g none idx = ∏ r : Fin k, ∑ j : Fin m, S r j ^ p :=
      (Fintype.prod_sum (fun r j => S r j ^ p)).symm
    have hq_bound : ∑ idx : Fin k → Fin m, |a idx| ^ q ≤
        ∏ r : Fin k, (∑ j : Fin m, S r j ^ p) ^ (q / ((k : ℝ) * p)) := by
      refine (Finset.sum_le_sum fun idx _ => hpt idx).trans (hhw.trans (le_of_eq ?_))
      rw [Fintype.prod_option]; dsimp [w]
      simp_rw [hsum_some, hsum_none]
      rw [← Real.finsetProd_rpow _ _ (fun r _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hS_nn r j) _),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hSr_nn : 0 ≤ ∑ j : Fin m, S r j ^ p :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hS_nn r j) _
      rcases hSr_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hv_pos.ne', Real.zero_rpow hu_pos.ne', mul_zero,
          Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_add hpos, add_comm v u, huv_exp]
    have hfinal := Real.rpow_le_rpow
      (Finset.sum_nonneg fun idx _ => Real.rpow_nonneg (abs_nonneg _) _)
      hq_bound (show 0 ≤ 1 / q by positivity)
    refine hfinal.trans (le_of_eq ?_)
    rw [← Real.finsetProd_rpow _ _ (fun r _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hS_nn r j) _) _)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hS_nn r j) _),
      show q / ((k : ℝ) * p) * (1 / q) = 1 / ((k : ℝ) * p) by field_simp]
    simp_rw [hSp]

private noncomputable def Nrp {k m : ℕ} (p : ℝ) (a : (Fin k → Fin m) → ℝ) (r : Fin k) : ℝ :=
  (avKM (fun x : Fin k → Fin m → Bool => (∑ j : Fin m, |derivF a r j x| ^ p) ^ (2 / p))) ^ (1 / 2 : ℝ)

private lemma Nrp_nonneg {k m : ℕ} (p : ℝ) (a : (Fin k → Fin m) → ℝ) (r : Fin k) :
    0 ≤ Nrp p a r :=
  Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)) _

private lemma m2star_norm_N : ∀ (k m : ℕ) {p : ℝ}, 1 ≤ p → p ≤ 2 →
    ∀ a : (Fin (k + 1) → Fin m) → ℝ,
    (∑ idx : Fin (k + 1) → Fin m, |a idx| ^ rho (k + 1) p) ^ (1 / rho (k + 1) p) ≤
      (3 : ℝ) ^ ((1 / p - 1 / 2) * ∑ r ∈ Finset.Ico 1 (k + 1), (1 / (r : ℝ))) *
        ∏ r : Fin (k + 1), Nrp p a r ^ (1 / (k + 1 : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro m p hp1 hp2 a
    have hppos : 0 < p := by linarith
    have hrho1 : rho (0 + 1) p = p := by unfold rho; push_cast; field_simp; ring
    have hico : Finset.Ico 1 (0 + 1) = ∅ := by simp
    have h01 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [hrho1, hico, Finset.sum_empty, mul_zero, Real.rpow_zero, one_mul,
      Fin.prod_univ_one, h01, div_one, Real.rpow_one]
    unfold Nrp avKM
    have hconst : ∀ (x : Fin 1 → Fin m → Bool),
        (∑ j : Fin m, |derivF a 0 j x| ^ p) ^ (2 / p) =
        (∑ idx : Fin 1 → Fin m, |a idx| ^ p) ^ (2 / p) := by
      intro x; congr 1
      have hdj : ∀ j : Fin m, derivF a 0 j x = a (fun _ => j) := fun j => by
        rw [derivF_eq_sum, Finset.sum_eq_single (fun _ => j)]
        · simp [Finset.univ_unique]
        · intro idx _ hne
          have h0 : idx 0 ≠ j := fun h => hne (funext fun i => by fin_cases i; exact h)
          rw [if_neg h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdj]
      let e : Fin m ≃ (Fin 1 → Fin m) :=
        { toFun := fun j _ => j, invFun := fun idx => idx 0,
          left_inv := fun _ => rfl, right_inv := fun idx => funext fun i => by fin_cases i; rfl }
      exact Equiv.sum_comp e (fun idx => |a idx| ^ p)
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, mul_comm m 1, ← mul_assoc, one_div_mul_cancel (by positivity : (2 : ℝ) ^ (1 * m) ≠ 0),
      one_mul, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      show (2 / p) * (1 / 2) = 1 / p by field_simp]
  | succ k ih =>
    intro m p hp1 hp2 a
    set t := rho (k + 1) p
    set q := rho (k + 2) p
    have htbd := rho_bounds (Nat.succ_le_succ (Nat.zero_le k)) hp1 hp2
    have ht1 : 1 ≤ t := le_trans hp1 htbd.1
    have ht2 : t ≤ 2 := htbd.2
    have htpos : 0 < t := by linarith
    have hq_eq : q = 2 * (k + 2 : ℝ) * t / (t + 2 * (k + 1 : ℝ)) := by
      have h1 := rho_inv (Nat.succ_le_succ (Nat.zero_le k)) hp1
      have h2 := rho_inv (Nat.succ_le_succ (Nat.zero_le (k + 1))) hp1
      have hinv : 1 / q = 1 / 2 + ((k + 1 : ℝ) / (k + 2 : ℝ)) * (1 / t - 1 / 2) := by
        dsimp [q, t]; rw [h2, h1]; push_cast; field_simp; ring
      have hqpos : 0 < q := by linarith [(rho_bounds (Nat.succ_le_succ (Nat.zero_le (k + 1))) hp1 hp2).1]
      have hden : 0 < t + 2 * (k + 1 : ℝ) := by positivity
      have hinv2 : 1 / q = (t + 2 * (k + 1 : ℝ)) / (2 * (k + 2 : ℝ) * t) := by
        rw [hinv]; field_simp; ring
      field_simp at hinv2 ⊢; linarith
    have hblei := thm1_gen_blei k m t ht1 ht2 a
    rw [← hq_eq] at hblei
    set Hk := ∑ r ∈ Finset.Ico 1 (k + 1), (1 / (r : ℝ))
    have hBs : ∀ s : Fin (k + 2),
        (∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2)) ^ (1 / t) ≤
        (3 : ℝ) ^ ((1 / t - 1 / 2) + (1 / p - 1 / 2) * Hk) *
          ∏ r : Fin (k + 1), Nrp p a (s.succAbove r) ^ (1 / (k + 1 : ℝ)) := by
      intro s
      let by_ : (Fin m → Bool) → (Fin (k + 1) → Fin m) → ℝ :=
        fun u y => ∑ j : Fin m, a (s.insertNth j y) * sgn (u j)
      have hkhin_y : ∀ y : Fin (k + 1) → Fin m,
          (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2) ≤
          (3 : ℝ) ^ (t * (1 / t - 1 / 2)) * avgB (fun u : Fin m → Bool => |by_ u y| ^ t) := by
        intro y
        have hk1 := khintchine_deg1 ht1 ht2 (fun j => a (s.insertNth j y))
        have havg_nn : 0 ≤ avgB (fun u : Fin m → Bool => |∑ j : Fin m, a (s.insertNth j y) * sgn (u j)| ^ t) :=
          avgB_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
        have hpow := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) hk1 htpos.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          show (1 / 2 : ℝ) * t = t / 2 by ring,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg havg_nn _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul havg_nn,
          one_div_mul_cancel htpos.ne', Real.rpow_one] at hpow
        simpa [by_, mul_comm] using hpow
      have hderiv_rel : ∀ (u : Fin m → Bool) (r : Fin (k + 1)) (j : Fin m)
          (z : Fin (k + 1) → Fin m → Bool),
          derivF (by_ u) r j z = derivF a (s.succAbove r) j (s.insertNth u z) := by
        intro u r j z
        rw [derivF_eq_sum, derivF_eq_sum]
        symm
        rw [← Equiv.sum_comp (insertEquiv s), Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [insertEquiv, by_]
        have hcond' : ∀ l : Fin m,
            (s.insertNth l y : Fin (k + 2) → Fin m) (s.succAbove r) = y r := fun l =>
          Fin.insertNth_apply_succAbove (α := fun _ => Fin m) s l y r
        simp_rw [hcond']
        by_cases hyr : y r = j
        · rw [if_pos hyr]; simp only [if_pos hyr]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hprod : ∏ s' ∈ Finset.univ.erase (s.succAbove r),
              sgn ((s.insertNth u z : Fin (k + 2) → Fin m → Bool) s'
                ((s.insertNth l y : Fin (k + 2) → Fin m) s')) =
              sgn (u l) * ∏ r' ∈ Finset.univ.erase r, sgn (z r' (y r')) := by
            have hs_mem : s ∈ Finset.univ.erase (s.succAbove r) :=
              Finset.mem_erase.mpr ⟨(Fin.succAbove_ne s r).symm, Finset.mem_univ s⟩
            rw [← Finset.mul_prod_erase _ _ hs_mem, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            congr 1
            symm
            refine Finset.prod_bij (fun r' _ => s.succAbove r') ?_ ?_ ?_ ?_
            · intro r' hr'
              rw [Finset.mem_erase] at hr' ⊢
              exact ⟨Fin.succAbove_ne s r', Finset.mem_erase.mpr ⟨fun h => hr'.1 (Fin.succAbove_right_injective h), Finset.mem_univ _⟩⟩
            · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
            · intro s' hs'
              rw [Finset.mem_erase] at hs'
              have hs'ne := hs'.1
              have hs'ner := (Finset.mem_erase.mp hs'.2).1
              obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hs'ne
              exact ⟨r', Finset.mem_erase.mpr ⟨fun h => hs'ner (congrArg s.succAbove h), Finset.mem_univ _⟩, rfl⟩
            · intro r' _
              rw [Fin.insertNth_apply_succAbove (α := fun _ => Fin m → Bool),
                Fin.insertNth_apply_succAbove (α := fun _ => Fin m)]
          rw [hprod]; ring
        · rw [if_neg hyr]; simp [hyr]
      have hN_fub : ∀ r : Fin (k + 1),
          avgB (fun u : Fin m → Bool => Nrp p (by_ u) r ^ 2) = Nrp p a (s.succAbove r) ^ 2 := by
        intro r
        have hsq : ∀ u : Fin m → Bool, Nrp p (by_ u) r ^ 2 =
            avKM (fun z : Fin (k + 1) → Fin m → Bool =>
              (∑ j : Fin m, |derivF a (s.succAbove r) j (s.insertNth u z)| ^ p) ^ (2 / p)) := by
          intro u; unfold Nrp
          rw [← Real.rpow_two, ← Real.rpow_mul (avKM_nonneg fun _ =>
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _),
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
          congr 1; ext z; congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hderiv_rel]
        simp_rw [hsq]
        rw [← avKM_insert s (fun x => (∑ j : Fin m, |derivF a (s.succAbove r) j x| ^ p) ^ (2 / p))]
        unfold Nrp
        rw [← Real.rpow_two, ← Real.rpow_mul (avKM_nonneg fun _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _),
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
      have hih_u : ∀ u : Fin m → Bool,
          ∑ y : Fin (k + 1) → Fin m, |by_ u y| ^ t ≤
          (3 : ℝ) ^ (t * (1 / p - 1 / 2) * Hk) *
            ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (t / (2 * (k + 1 : ℝ))) := by
        intro u
        have h := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
          (ih m hp1 hp2 (by_ u)) htpos.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel htpos.ne', Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
            (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (Nrp_nonneg _ _ _) _),
          ← Real.rpow_mul (by norm_num),
          ← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (Nrp_nonneg _ _ _) _)] at h
        refine h.trans (le_of_eq ?_)
        congr 1
        · congr 1; dsimp [Hk]; ring
        · refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Real.rpow_mul (Nrp_nonneg _ _ _), ← Real.rpow_two (Nrp p (by_ u) r),
            ← Real.rpow_mul (Nrp_nonneg _ _ _)]
          congr 1; field_simp
      have havg_prod : avgB (fun u : Fin m → Bool =>
            ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (t / (2 * (k + 1 : ℝ)))) ≤
          ∏ r : Fin (k + 1), (Nrp p a (s.succAbove r) ^ 2) ^ (t / (2 * (k + 1 : ℝ))) := by
        have hstep_c : ∀ u : Fin m → Bool,
            ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (t / (2 * (k + 1 : ℝ))) =
            (∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ^ (t / 2) := fun u => by
          rw [← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (sq_nonneg _) _)]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Real.rpow_mul (sq_nonneg _)]; congr 1; field_simp
        simp_rw [hstep_c]
        have hconc : avgB (fun u : Fin m → Bool =>
              (∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ^ (t / 2)) ≤
            (avgB (fun u : Fin m → Bool =>
              ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ)))) ^ (t / 2) := by
          have h2 := holder_two (Finset.univ : Finset (Fin m → Bool))
            (show 0 ≤ t / 2 by positivity) (show t / 2 ≤ 1 by linarith)
            (fun u => (1 / (2 : ℝ) ^ m) * ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ)))
            (fun _ => 1 / (2 : ℝ) ^ m)
            (fun u _ => mul_nonneg (by positivity)
              (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (sq_nonneg _) _))
            (fun _ _ => by positivity)
          have hlhs : avgB (fun u : Fin m → Bool =>
              (∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ^ (t / 2)) =
              ∑ u : Fin m → Bool,
                ((1 / (2 : ℝ) ^ m) * ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ^ (t / 2) *
                (1 / (2 : ℝ) ^ m) ^ (1 - t / 2) := by
            unfold avgB; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (sq_nonneg _) _)]
            have h1 : (1 / (2 : ℝ) ^ m) ^ (t / 2) * (1 / (2 : ℝ) ^ m) ^ (1 - t / 2) = 1 / (2 : ℝ) ^ m := by
              rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
            calc (1 / (2 : ℝ) ^ m) * (∏ r, (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ^ (t / 2)
                = ((1 / (2 : ℝ) ^ m) ^ (t / 2) * (1 / (2 : ℝ) ^ m) ^ (1 - t / 2)) *
                    (∏ r, (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ^ (t / 2) := by rw [h1]
              _ = _ := by ring
          have hrhs1 : ∑ u : Fin m → Bool,
              (1 / (2 : ℝ) ^ m) * ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ)) =
              avgB (fun u => ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) := by
            unfold avgB; rw [Finset.mul_sum]
          have hrhs2 : ∑ _u : Fin m → Bool, (1 / (2 : ℝ) ^ m) = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              mul_one_div_cancel (by positivity)]
          rw [hlhs]; rw [hrhs1, hrhs2, Real.one_rpow, mul_one] at h2; exact h2
        have hhw_u : avgB (fun u : Fin m → Bool =>
              ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) ≤
            ∏ r : Fin (k + 1), (avgB (fun u : Fin m → Bool => Nrp p (by_ u) r ^ 2)) ^ (1 / (k + 1 : ℝ)) := by
          have hh := holder_weighted (Finset.univ : Finset (Fin m → Bool))
            (Finset.univ : Finset (Fin (k + 1))) (fun _ => 1 / (k + 1 : ℝ))
            (fun r u => (1 / (2 : ℝ) ^ m) * Nrp p (by_ u) r ^ 2)
            (fun _ _ => by positivity)
            (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp)
            (fun r _ u _ => mul_nonneg (by positivity) (sq_nonneg _))
          have hl : ∑ u : Fin m → Bool,
              ∏ r : Fin (k + 1), ((1 / (2 : ℝ) ^ m) * Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ)) =
              avgB (fun u => ∏ r : Fin (k + 1), (Nrp p (by_ u) r ^ 2) ^ (1 / (k + 1 : ℝ))) := by
            unfold avgB; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m) (sq_nonneg _)]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m)]
            have h1 : (1 / (k + 1 : ℝ)) * ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
            rw [h1, Real.rpow_one]
          have hr : ∀ r : Fin (k + 1),
              ∑ u : Fin m → Bool, (1 / (2 : ℝ) ^ m) * Nrp p (by_ u) r ^ 2 =
              avgB (fun u => Nrp p (by_ u) r ^ 2) := fun r => by unfold avgB; rw [Finset.mul_sum]
          rw [hl] at hh; simp_rw [hr] at hh; exact hh
        refine hconc.trans ?_
        have hpow := Real.rpow_le_rpow
          (avgB_nonneg fun _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _)
          hhw_u (by positivity : 0 ≤ t / 2)
        refine hpow.trans (le_of_eq ?_)
        simp_rw [hN_fub]
        rw [← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (sq_nonneg _) _)]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← Real.rpow_mul (sq_nonneg _)]; congr 1; field_simp
      have htot : ∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2) ≤
          (3 : ℝ) ^ (t * ((1 / t - 1 / 2) + (1 / p - 1 / 2) * Hk)) *
            ∏ r : Fin (k + 1), (Nrp p a (s.succAbove r) ^ 2) ^ (t / (2 * (k + 1 : ℝ))) := by
        calc ∑ y, (∑ j, a (s.insertNth j y) ^ 2) ^ (t / 2)
            ≤ ∑ y, (3 : ℝ) ^ (t * (1 / t - 1 / 2)) * avgB (fun u => |by_ u y| ^ t) :=
              Finset.sum_le_sum fun y _ => hkhin_y y
          _ = (3 : ℝ) ^ (t * (1 / t - 1 / 2)) * avgB (fun u => ∑ y, |by_ u y| ^ t) := by
              rw [← Finset.mul_sum]; congr 1; unfold avgB; rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (3 : ℝ) ^ (t * (1 / t - 1 / 2)) *
                ((3 : ℝ) ^ (t * (1 / p - 1 / 2) * Hk) *
                  avgB (fun u => ∏ r, (Nrp p (by_ u) r ^ 2) ^ (t / (2 * (k + 1 : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
              unfold avgB; rw [← mul_assoc, mul_comm ((3 : ℝ) ^ _), mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun u _ => hih_u u
          _ ≤ (3 : ℝ) ^ (t * (1 / t - 1 / 2)) *
                ((3 : ℝ) ^ (t * (1 / p - 1 / 2) * Hk) *
                  ∏ r, (Nrp p a (s.succAbove r) ^ 2) ^ (t / (2 * (k + 1 : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left havg_prod (Real.rpow_nonneg (by norm_num) _))
                (Real.rpow_nonneg (by norm_num) _)
          _ = _ := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
              congr 2; ring
      have hr := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        htot (show 0 ≤ 1 / t by positivity)
      refine hr.trans (le_of_eq ?_)
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (sq_nonneg _) _),
        ← Real.rpow_mul (by norm_num), mul_assoc,
        show ((1 / t - 1 / 2) + (1 / p - 1 / 2) * Hk) * (1 / t) =
          (1 / t - 1 / 2 + (1 / p - 1 / 2) * Hk) / t by ring]
      have h1 : t * ((1 / t - 1 / 2 + (1 / p - 1 / 2) * Hk) / t) =
          1 / t - 1 / 2 + (1 / p - 1 / 2) * Hk := mul_div_cancel₀ _ htpos.ne'
      rw [h1]; congr 1
      rw [← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (sq_nonneg _) _)]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Real.rpow_mul (sq_nonneg _), ← Real.rpow_two (Nrp p a (s.succAbove r)),
        ← Real.rpow_mul (Nrp_nonneg _ _ _)]
      congr 1; field_simp
    have hprod_le : ∏ s : Fin (k + 2),
          (∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2)) ^
            (1 / ((k + 2 : ℝ) * t)) ≤
        (3 : ℝ) ^ ((1 / p - 1 / 2) * ∑ r ∈ Finset.Ico 1 (k + 2), (1 / (r : ℝ))) *
          ∏ r : Fin (k + 2), Nrp p a r ^ (1 / (k + 2 : ℝ)) := by
      have hfac : ∀ s : Fin (k + 2),
          (∑ y : Fin (k + 1) → Fin m, (∑ j : Fin m, a (s.insertNth j y) ^ 2) ^ (t / 2)) ^
            (1 / ((k + 2 : ℝ) * t)) ≤
          ((3 : ℝ) ^ ((1 / t - 1 / 2) + (1 / p - 1 / 2) * Hk)) ^ (1 / (k + 2 : ℝ)) *
            ∏ r : Fin (k + 1), Nrp p a (s.succAbove r) ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
        intro s
        have hp_s := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _)
          (hBs s) (by positivity : (0 : ℝ) ≤ 1 / (k + 2 : ℝ))
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
          show (1 / t) * (1 / (k + 2 : ℝ)) = 1 / ((k + 2 : ℝ) * t) by field_simp,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
            (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (Nrp_nonneg _ _ _) _),
          ← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (Nrp_nonneg _ _ _) _)] at hp_s
        refine hp_s.trans (le_of_eq ?_); congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← Real.rpow_mul (Nrp_nonneg _ _ _)]; congr 1; field_simp
      refine (Finset.prod_le_prod (fun s _ =>
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _)
        fun s _ => hfac s).trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib]
      have hconst_prod : ∏ _s : Fin (k + 2),
          ((3 : ℝ) ^ ((1 / t - 1 / 2) + (1 / p - 1 / 2) * Hk)) ^ (1 / (k + 2 : ℝ)) =
          (3 : ℝ) ^ ((1 / p - 1 / 2) * ∑ r ∈ Finset.Ico 1 (k + 2), (1 / (r : ℝ))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
          show (1 / (k + 2 : ℝ)) * ((k + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]
        congr 1
        have hIco : ∑ r ∈ Finset.Ico 1 (k + 2), (1 / (r : ℝ)) = Hk + 1 / (k + 1 : ℝ) := by
          dsimp [Hk]
          rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k))]; push_cast; rfl
        have ht_inv : 1 / t - 1 / 2 = (1 / (k + 1 : ℝ)) * (1 / p - 1 / 2) := by
          have := rho_inv (Nat.succ_le_succ (Nat.zero_le k)) hp1
          dsimp [t]; rw [this]; push_cast; ring
        rw [hIco, ht_inv]; ring
      have hN_prod : ∏ s : Fin (k + 2),
          ∏ r : Fin (k + 1), Nrp p a (s.succAbove r) ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) =
          ∏ r : Fin (k + 2), Nrp p a r ^ (1 / (k + 2 : ℝ)) := by
        have hrew : ∀ s : Fin (k + 2),
            ∏ r : Fin (k + 1), Nrp p a (s.succAbove r) ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) =
            ∏ u ∈ Finset.univ.erase s, Nrp p a u ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := by
          intro s
          refine Finset.prod_bij (fun r _ => s.succAbove r) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne s r, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
          · intro u hu
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hu).1
            exact ⟨r, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        simp_rw [hrew]
        have hite : ∀ s : Fin (k + 2),
            ∏ u ∈ Finset.univ.erase s, Nrp p a u ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) =
            ∏ u : Fin (k + 2), if u = s then 1 else Nrp p a u ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := fun s => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), if_pos rfl, one_mul]
          refine Finset.prod_congr rfl fun u hu => by rw [if_neg (Finset.ne_of_mem_erase hu)]
        simp_rw [hite]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), if_pos rfl, one_mul]
        have hne : ∀ s ∈ Finset.univ.erase u,
            (if u = s then (1 : ℝ) else Nrp p a u ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ)))) =
            Nrp p a u ^ (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) := fun s hs =>
          if_neg (Finset.ne_of_mem_erase hs).symm
        rw [Finset.prod_congr rfl hne, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin, show k + 2 - 1 = k + 1 by omega, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nrp_nonneg _ _ _)]
        congr 1; push_cast; field_simp
      rw [hconst_prod, hN_prod]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hblei.trans hprod_le

private theorem thm2_m2star (k m : ℕ) (hk : 1 ≤ k) (a : (Fin k → Fin m) → ℝ)
    (hF : ∀ x, |evalF a x| ≤ 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (k : ℝ) * ∑ idx : Fin k → Fin m, |a idx| ^ (2 - 2 * ε / (k : ℝ)) ≤
      (3 : ℝ) ^ (ε * (1 - 1 / (k : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ)))) *
        ∑ r : Fin k, ∑ j : Fin m, avKM (fun x => |derivF a r j x| ^ (2 - 2 * ε)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  set p := 2 - 2 * ε
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  have hppos : 0 < p := by linarith
  set q := rho (k' + 1) p
  have hqbd := rho_bounds hk hp1 hp2
  have hqpos : 0 < q := by linarith
  have hkpos : (0 : ℝ) < (k' + 1 : ℝ) := by positivity
  set Hk := ∑ r ∈ Finset.Ico 1 (k' + 1), (1 / (r : ℝ))
  let Epr : Fin (k' + 1) → ℝ := fun r =>
    ∑ j : Fin m, avKM (fun x => |derivF a r j x| ^ p)
  set Ep := ∑ r : Fin (k' + 1), Epr r
  have hEpr_nn : ∀ r, 0 ≤ Epr r := fun r =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hEp_nn : 0 ≤ Ep := Finset.sum_nonneg fun r _ => hEpr_nn r
  -- Pointwise ℓ_p ≤ ℓ_1 contraction: N_{r,p}² ≤ E_p^{(r)}
  have hN_le : ∀ r : Fin (k' + 1), Nrp p a r ≤ (Epr r) ^ (1 / 2 : ℝ) := by
    intro r; unfold Nrp
    refine Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _))
      ?_ (by norm_num)
    have hpt : ∀ x : Fin (k' + 1) → Fin m → Bool,
        (∑ j : Fin m, |derivF a r j x| ^ p) ^ (2 / p) ≤ ∑ j : Fin m, |derivF a r j x| ^ p := by
      intro x
      set Sx := ∑ j : Fin m, |derivF a r j x| ^ p
      have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
      have hSx_le1 : Sx ≤ 1 := by
        calc Sx ≤ ∑ j : Fin m, |derivF a r j x| := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hdj1 : |derivF a r j x| ≤ 1 := by
                have hle := Finset.single_le_sum (f := fun l : Fin m => |derivF a r l x|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
                linarith [sum_abs_derivF_le hF r x]
              calc |derivF a r j x| ^ p ≤ |derivF a r j x| ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hdj1 zero_le_one hp1
                _ = |derivF a r j x| := Real.rpow_one _
          _ ≤ 1 := sum_abs_derivF_le hF r x
      calc Sx ^ (2 / p) ≤ Sx ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hSx_nn hSx_le1 zero_le_one
              ((one_le_div hppos).mpr hp2)
        _ = Sx := Real.rpow_one _
    have hsum_x : avKM (fun x => (∑ j, |derivF a r j x| ^ p) ^ (2 / p)) ≤
        avKM (fun x => ∑ j, |derivF a r j x| ^ p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
    refine hsum_x.trans (le_of_eq ?_)
    dsimp [Epr]; unfold avKM; rw [Finset.sum_comm, Finset.mul_sum]
  -- Bound A: ‖a‖_q ≤ 3^{(1/p - 1/2) Hk} (Ep / k)^{1/2}
  have hBoundA : (∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ q) ^ (1 / q) ≤
      (3 : ℝ) ^ ((1 / p - 1 / 2) * Hk) * (Ep / (k' + 1 : ℝ)) ^ (1 / 2 : ℝ) := by
    refine (m2star_norm_N k' m hp1 hp2 a).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    have hprod1 : ∏ r : Fin (k' + 1), Nrp p a r ^ (1 / (k' + 1 : ℝ)) ≤
        (∏ r : Fin (k' + 1), Epr r ^ (1 / (k' + 1 : ℝ))) ^ (1 / 2 : ℝ) := by
      rw [← Real.finsetProd_rpow _ _ (fun r _ => Real.rpow_nonneg (hEpr_nn r) _)]
      refine Finset.prod_le_prod (fun r _ => Real.rpow_nonneg (Nrp_nonneg _ _ _) _) fun r _ => ?_
      rw [← Real.rpow_mul (hEpr_nn r), mul_comm, Real.rpow_mul (hEpr_nn r)]
      exact Real.rpow_le_rpow (Nrp_nonneg _ _ _) (hN_le r) (by positivity)
    have hamgm : ∏ r : Fin (k' + 1), Epr r ^ (1 / (k' + 1 : ℝ)) ≤ Ep / (k' + 1 : ℝ) := by
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (k' + 1)))
        (fun _ => 1 / (k' + 1 : ℝ)) Epr (fun _ _ => by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun r _ => hEpr_nn r)
      refine h.trans (le_of_eq ?_)
      rw [← Finset.mul_sum]; dsimp [Ep]; ring
    exact hprod1.trans (Real.rpow_le_rpow
      (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hEpr_nn r) _) hamgm (by norm_num))
  -- Bound B: ‖a‖_q ≤ 3^{k' (1/p - 1/2)} (Ep / k)^{1/p}
  have hBoundB : (∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ q) ^ (1 / q) ≤
      (3 : ℝ) ^ ((k' : ℝ) * (1 / p - 1 / 2)) * (Ep / (k' + 1 : ℝ)) ^ (1 / p) := by
    have hB_r : ∀ r : Fin (k' + 1),
        (∑ j : Fin m, (∑ idx ∈ Finset.univ.filter (fun idx : Fin (k' + 1) → Fin m => idx r = j),
          a idx ^ 2) ^ (p / 2)) ^ (1 / p) ≤
        (3 : ℝ) ^ ((k' : ℝ) * (1 / p - 1 / 2)) * (Epr r) ^ (1 / p) := by
      intro r
      have hterm_j : ∀ j : Fin m,
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin (k' + 1) → Fin m => idx r = j),
            a idx ^ 2) ^ (p / 2) ≤
          (3 : ℝ) ^ (p * (k' : ℝ) * (1 / p - 1 / 2)) * avKM (fun x => |derivF a r j x| ^ p) := by
        intro j
        let b : (Fin k' → Fin m) → ℝ := fun y => a (r.insertNth j y)
        have hsum_eq : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k' + 1) → Fin m => idx r = j),
            a idx ^ 2 = ∑ y : Fin k' → Fin m, b y ^ 2 := by
          symm; refine Finset.sum_bij (fun y _ => r.insertNth j y) ?_ ?_ ?_ ?_
          · intro y _; simp
          · intro y₁ _ y₂ _ heq
            have := congrArg (r.removeNth) heq
            simpa [Fin.removeNth] using this
          · intro idx hidx
            have hidxr := (Finset.mem_filter.mp hidx).2
            refine ⟨r.removeNth idx, Finset.mem_univ _, ?_⟩
            rw [← hidxr]; exact (insertEquiv r).right_inv idx
          · intro _ _; rfl
        have hderiv_eq : ∀ (u : Fin m → Bool) (z : Fin k' → Fin m → Bool),
            derivF a r j (r.insertNth u z) = evalF b z := by
          intro u z; rw [derivF_eq_sum]; unfold evalF
          rw [← Equiv.sum_comp (insertEquiv r), Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [insertEquiv, b]; simp only [Fin.insertNth_apply_same, ite_true]
            congr 1; symm
            refine Finset.prod_bij (fun s _ => r.succAbove s) ?_ ?_ ?_ ?_
            · intro s _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
            · intro s' hs'
              obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hs').1
              exact ⟨s, Finset.mem_univ _, rfl⟩
            · intro s _; simp
          · intro l _ hl
            refine Finset.sum_eq_zero fun y _ => ?_
            dsimp [insertEquiv]; simp [hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hav_eq : avKM (fun x => |derivF a r j x| ^ p) = avKM (fun z => |evalF b z| ^ p) := by
          rw [avKM_insert r]; simp_rw [hderiv_eq]; exact avgB_const _
        rw [hsum_eq, hav_eq]
        have hav_nn : 0 ≤ avKM (fun z => |evalF b z| ^ p) :=
          avKM_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
        have hkm := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
          (khintchine_multi k' m hp1 hp2 b) hppos.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          show (1 / 2 : ℝ) * p = p / 2 by ring,
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hav_nn _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hav_nn,
          one_div_mul_cancel hppos.ne', Real.rpow_one] at hkm
        simpa [mul_assoc, mul_comm, mul_left_comm] using hkm
      have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_j j
      rw [← Finset.mul_sum] at hsum_j
      have hr := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        hsum_j (show 0 ≤ 1 / p by positivity)
      refine hr.trans (le_of_eq ?_)
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (hEpr_nn r),
        ← Real.rpow_mul (by norm_num)]
      congr 1; congr 1; field_simp
    refine (blei_one_coord hk hp1 hp2 a).trans ?_
    have hfac : ∀ r : Fin (k' + 1),
        (∑ j : Fin m, (∑ idx ∈ Finset.univ.filter (fun idx : Fin (k' + 1) → Fin m => idx r = j),
          a idx ^ 2) ^ (p / 2)) ^ (1 / ((k' + 1 : ℝ) * p)) ≤
        ((3 : ℝ) ^ ((k' : ℝ) * (1 / p - 1 / 2))) ^ (1 / (k' + 1 : ℝ)) *
          (Epr r ^ (1 / (k' + 1 : ℝ))) ^ (1 / p) := by
      intro r
      have hr := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _)
        (hB_r r) (by positivity : (0 : ℝ) ≤ 1 / (k' + 1 : ℝ))
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _),
        show (1 / p) * (1 / (k' + 1 : ℝ)) = 1 / ((k' + 1 : ℝ) * p) by field_simp,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hEpr_nn r) _),
        ← Real.rpow_mul (hEpr_nn r), mul_comm (1 / p), Real.rpow_mul (hEpr_nn r)] at hr
      exact hr
    have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (k' + 1))))
      (fun r _ => Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) _)
      (fun r _ => hfac r)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
      show (1 / (k' + 1 : ℝ)) * ((k' + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one,
      Real.finsetProd_rpow (Finset.univ : Finset (Fin (k' + 1))) (fun r => Epr r ^ (1 / (k' + 1 : ℝ)))
        (fun r _ => Real.rpow_nonneg (hEpr_nn r) _)] at hprod
    have hamgm : ∏ r : Fin (k' + 1), Epr r ^ (1 / (k' + 1 : ℝ)) ≤ Ep / (k' + 1 : ℝ) := by
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (k' + 1)))
        (fun _ => 1 / (k' + 1 : ℝ)) Epr (fun _ _ => by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun r _ => hEpr_nn r)
      refine h.trans (le_of_eq ?_); rw [← Finset.mul_sum]; dsimp [Ep]; ring
    simpa [Nat.cast_succ] using hprod.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hEpr_nn r) _) hamgm
        (show 0 ≤ 1 / p by positivity))
      (Real.rpow_nonneg (by norm_num) _))
  -- Mix Bound A (weight 1 - 1/k) and Bound B (weight 1/k)
  set Nq := (∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ q) ^ (1 / q)
  have hNq_nn : 0 ≤ Nq := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hMix : Nq ≤ (3 : ℝ) ^ ((1 - 1 / (k' + 1 : ℝ)) * (1 / p - 1 / 2) * (1 + Hk)) *
      (Ep / (k' + 1 : ℝ)) ^ (1 / q) := by
    have hEp_div_nn : 0 ≤ Ep / (k' + 1 : ℝ) := div_nonneg hEp_nn hkpos.le
    have hA' := Real.rpow_le_rpow hNq_nn hBoundA (show 0 ≤ 1 - 1 / (k' + 1 : ℝ) by
      rw [sub_nonneg, div_le_one hkpos]; linarith)
    conv_rhs at hA' =>
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hEp_div_nn _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hEp_div_nn]
    have hB' := Real.rpow_le_rpow hNq_nn hBoundB (show 0 ≤ 1 / (k' + 1 : ℝ) by positivity)
    conv_rhs at hB' =>
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hEp_div_nn _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hEp_div_nn]
    have hprod := mul_le_mul hA' hB' (Real.rpow_nonneg hNq_nn _)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hEp_div_nn _))
    have hlhs : Nq ^ (1 - 1 / (k' + 1 : ℝ)) * Nq ^ (1 / (k' + 1 : ℝ)) = Nq := by
      rcases hNq_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (show (1 : ℝ) / (k' + 1 : ℝ) ≠ 0 by positivity), mul_zero]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    rw [hlhs] at hprod
    refine hprod.trans (le_of_eq ?_)
    have h3 : (3 : ℝ) ^ ((1 / p - 1 / 2) * Hk * (1 - 1 / (k' + 1 : ℝ))) *
        (3 : ℝ) ^ ((k' : ℝ) * (1 / p - 1 / 2) * (1 / (k' + 1 : ℝ))) =
        (3 : ℝ) ^ ((1 - 1 / (k' + 1 : ℝ)) * (1 / p - 1 / 2) * (1 + Hk)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; field_simp; ring
    have hE : (Ep / (k' + 1 : ℝ)) ^ (1 / 2 * (1 - 1 / (k' + 1 : ℝ))) *
        (Ep / (k' + 1 : ℝ)) ^ (1 / p * (1 / (k' + 1 : ℝ))) =
        (Ep / (k' + 1 : ℝ)) ^ (1 / q) := by
      have hinv := rho_inv hk hp1
      have hexp : 1 / 2 * (1 - 1 / (k' + 1 : ℝ)) + 1 / p * (1 / (k' + 1 : ℝ)) = 1 / q := by
        dsimp [q]; rw [hinv]; push_cast; ring
      rcases (div_nonneg hEp_nn hkpos.le).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (show 1 / p * (1 / (k' + 1 : ℝ)) ≠ 0 by positivity), mul_zero,
          Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_add hpos, hexp]
    calc (3 : ℝ) ^ ((1 / p - 1 / 2) * Hk * (1 - 1 / (k' + 1 : ℝ))) *
          (Ep / (k' + 1 : ℝ)) ^ (1 / 2 * (1 - 1 / (k' + 1 : ℝ))) *
          ((3 : ℝ) ^ ((k' : ℝ) * (1 / p - 1 / 2) * (1 / (k' + 1 : ℝ))) *
            (Ep / (k' + 1 : ℝ)) ^ (1 / p * (1 / (k' + 1 : ℝ))))
        = ((3 : ℝ) ^ ((1 / p - 1 / 2) * Hk * (1 - 1 / (k' + 1 : ℝ))) *
            (3 : ℝ) ^ ((k' : ℝ) * (1 / p - 1 / 2) * (1 / (k' + 1 : ℝ)))) *
          ((Ep / (k' + 1 : ℝ)) ^ (1 / 2 * (1 - 1 / (k' + 1 : ℝ))) *
            (Ep / (k' + 1 : ℝ)) ^ (1 / p * (1 / (k' + 1 : ℝ)))) := by ring
      _ = _ := by rw [h3, hE]
  -- W_k = ∑ a² ≤ Ep / k
  set Wk := ∑ idx : Fin (k' + 1) → Fin m, a idx ^ 2
  have hWk_nn : 0 ≤ Wk := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWk_le : Wk ≤ Ep / (k' + 1 : ℝ) := by
    have hE2_eq : ∀ r : Fin (k' + 1),
        ∑ j : Fin m, avKM (fun x => derivF a r j x ^ 2) = Wk := by
      intro r
      have hterm : ∀ j : Fin m,
          avKM (fun x => derivF a r j x ^ 2) =
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k' + 1) → Fin m => idx r = j), a idx ^ 2 := by
        intro j
        let b : (Fin k' → Fin m) → ℝ := fun y => a (r.insertNth j y)
        have hderiv_eq : ∀ (u : Fin m → Bool) (z : Fin k' → Fin m → Bool),
            derivF a r j (r.insertNth u z) = evalF b z := by
          intro u z; rw [derivF_eq_sum]; unfold evalF
          rw [← Equiv.sum_comp (insertEquiv r), Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [insertEquiv, b]; simp only [Fin.insertNth_apply_same, ite_true]
            congr 1; symm
            refine Finset.prod_bij (fun s _ => r.succAbove s) ?_ ?_ ?_ ?_
            · intro s _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
            · intro s' hs'
              obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hs').1
              exact ⟨s, Finset.mem_univ _, rfl⟩
            · intro s _; simp
          · intro l _ hl; exact Finset.sum_eq_zero fun y _ => by dsimp [insertEquiv]; simp [hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hav_eq : avKM (fun x => derivF a r j x ^ 2) = avKM (fun z => evalF b z ^ 2) := by
          rw [avKM_insert r]; simp_rw [hderiv_eq]; exact avgB_const _
        have hparseval_km : ∀ (d : ℕ) (c : (Fin d → Fin m) → ℝ),
            avKM (fun z => evalF c z ^ 2) = ∑ y : Fin d → Fin m, c y ^ 2 := by
          intro d
          induction d with
          | zero =>
            intro c
            have hidx : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
              ext idx; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Subsingleton.elim idx Fin.elim0
            have hx : (Finset.univ : Finset (Fin 0 → Fin m → Bool)) = {Fin.elim0} := by
              ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Subsingleton.elim x Fin.elim0
            unfold avKM evalF; rw [hidx, hx]; simp
          | succ d ihd =>
            intro c
            rw [avKM_insert 0]
            have heval : ∀ (u : Fin m → Bool) (z : Fin d → Fin m → Bool),
                evalF c ((0 : Fin (d + 1)).insertNth u z) =
                ∑ l : Fin m, evalF (fun y => c (Fin.cons l y)) z * sgn (u l) := by
              intro u z; rw [Fin.insertNth_zero]; unfold evalF
              rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m)), Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cast_eq]
              ring
            simp_rw [heval]
            have hcomm : avgB (fun u => avKM (fun z => (∑ l, evalF (fun y => c (Fin.cons l y)) z * sgn (u l)) ^ 2)) =
                avKM (fun z => avgB (fun u => (∑ l, evalF (fun y => c (Fin.cons l y)) z * sgn (u l)) ^ 2)) := by
              unfold avgB avKM; simp_rw [← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc, Finset.sum_comm]
              congr 1; ring
            rw [hcomm]; simp_rw [linear_second_moment]
            have hsum : avKM (fun z => ∑ l : Fin m, evalF (fun y => c (Fin.cons l y)) z ^ 2) =
                ∑ l : Fin m, avKM (fun z => evalF (fun y => c (Fin.cons l y)) z ^ 2) := by
              unfold avKM; rw [Finset.sum_comm, Finset.mul_sum]
            rw [hsum]; simp_rw [ihd]
            rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m)), Fintype.sum_prod_type]; rfl
        rw [hav_eq, hparseval_km]
        refine Finset.sum_bij (fun y _ => r.insertNth j y) ?_ ?_ ?_ ?_
        · intro y _; simp
        · intro y₁ _ y₂ _ heq; have := congrArg r.removeNth heq; simpa [Fin.removeNth] using this
        · intro idx hidx
          refine ⟨r.removeNth idx, Finset.mem_univ _, ?_⟩
          rw [← (Finset.mem_filter.mp hidx).2]; exact (insertEquiv r).right_inv idx
        · intro _ _; rfl
      simp_rw [hterm]
      exact Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin (k' + 1) → Fin m => idx r)
        (fun _ _ => Finset.mem_univ _) (fun idx => a idx ^ 2)
    have hE2_le : ∀ r : Fin (k' + 1), Wk ≤ Epr r := by
      intro r; rw [← hE2_eq r]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      have hdj1 : |derivF a r j x| ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun l : Fin m => |derivF a r l x|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith [sum_abs_derivF_le hF r x]
      rw [← sq_abs, ← Real.rpow_two |derivF a r j x|]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hdj1 hppos.le hp2
    have hsum_le : (k' + 1 : ℝ) * Wk ≤ Ep := by
      have := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hE2_le r
      simpa [Finset.sum_const, nsmul_eq_mul, Ep] using this
    rw [le_div_iff₀ hkpos]; linarith
  -- Hölder interpolation from q and 2 to p_k = 2 - 2ε / k with θ = p / q
  set θ := p / q
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by dsimp [θ]; rw [div_le_one hqpos]; exact hqbd.1
  have h1me : 1 - ε ≠ 0 := by linarith
  have h1m : 1 - θ = ε * (1 - 1 / (k' + 1 : ℝ)) := by
    have hinv := rho_inv hk hp1
    dsimp [θ, p]
    have hqinv : p * (1 / q) = 1 - ε * (1 - 1 / (k' + 1 : ℝ)) := by
      dsimp [q]; rw [hinv]; push_cast; dsimp [p]; field_simp [h1me]; ring
    have : p / q = p * (1 / q) := by ring
    dsimp [p] at this hqinv; linarith
  have hpk_eq : θ * q + (1 - θ) * 2 = 2 - 2 * ε / (k' + 1 : ℝ) := by
    rw [h1m]; dsimp [θ]; rw [div_mul_cancel₀ _ hqpos.ne']; dsimp [p]; ring
  have hinterp : ∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ (2 - 2 * ε / (k' + 1 : ℝ)) ≤
      Nq ^ p * Wk ^ (1 - θ) := by
    have hhol := holder_two (Finset.univ : Finset (Fin (k' + 1) → Fin m)) hθ0 hθ1
      (fun idx => |a idx| ^ q) (fun idx => |a idx| ^ (2 : ℝ))
      (fun idx _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun idx _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hlhs : ∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ (2 - 2 * ε / (k' + 1 : ℝ)) =
        ∑ idx : Fin (k' + 1) → Fin m, (|a idx| ^ q) ^ θ * (|a idx| ^ (2 : ℝ)) ^ (1 - θ) := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
      by_cases ha : a idx = 0
      · have hpk_pos : 0 < 2 - 2 * ε / (k' + 1 : ℝ) := by
          have : 2 * ε / (k' + 1 : ℝ) ≤ 1 := by rw [div_le_one hkpos]; linarith
          linarith
        rw [ha, abs_zero, Real.zero_rpow hpk_pos.ne',
          Real.zero_rpow (show q * θ ≠ 0 by dsimp [θ]; positivity), zero_mul]
      · rw [← Real.rpow_add (abs_pos.mpr ha), mul_comm q θ, mul_comm (2 : ℝ) (1 - θ), hpk_eq]
    have hNq_p : (∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ q) ^ θ = Nq ^ p := by
      dsimp [Nq, θ]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; ring
    have hWk_eq : ∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ (2 : ℝ) = Wk :=
      Finset.sum_congr rfl fun idx _ => by rw [Real.rpow_two, sq_abs]
    rw [← hlhs, hNq_p, hWk_eq] at hhol; exact hhol
  have hNqp : Nq ^ p ≤ (3 : ℝ) ^ (ε * (1 - 1 / (k' + 1 : ℝ)) * (1 + Hk)) *
      (Ep / (k' + 1 : ℝ)) ^ θ := by
    have hp := Real.rpow_le_rpow hNq_nn hMix hppos.le
    refine hp.trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (div_nonneg hEp_nn hkpos.le) _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (div_nonneg hEp_nn hkpos.le)]
    congr 1
    · congr 1; dsimp [p]; field_simp [h1me]; ring
    · congr 1; dsimp [θ]; ring
  have hWk_pow : Wk ^ (1 - θ) ≤ (Ep / (k' + 1 : ℝ)) ^ (1 - θ) :=
    Real.rpow_le_rpow hWk_nn hWk_le (by linarith)
  have hcomb : ∑ idx : Fin (k' + 1) → Fin m, |a idx| ^ (2 - 2 * ε / (k' + 1 : ℝ)) ≤
      (3 : ℝ) ^ (ε * (1 - 1 / (k' + 1 : ℝ)) * (1 + Hk)) * (Ep / (k' + 1 : ℝ)) := by
    refine hinterp.trans ?_
    calc Nq ^ p * Wk ^ (1 - θ)
        ≤ ((3 : ℝ) ^ (ε * (1 - 1 / (k' + 1 : ℝ)) * (1 + Hk)) * (Ep / (k' + 1 : ℝ)) ^ θ) *
            (Ep / (k' + 1 : ℝ)) ^ (1 - θ) :=
          mul_le_mul hNqp hWk_pow (Real.rpow_nonneg hWk_nn _)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (div_nonneg hEp_nn hkpos.le) _))
      _ = (3 : ℝ) ^ (ε * (1 - 1 / (k' + 1 : ℝ)) * (1 + Hk)) * (Ep / (k' + 1 : ℝ)) := by
          rw [mul_assoc]; congr 1
          rcases (div_nonneg hEp_nn hkpos.le).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by dsimp [θ]; positivity), zero_mul]
          · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hcomb hkpos.le
  have hrhs_eq : (k' + 1 : ℝ) * ((3 : ℝ) ^ (ε * (1 - 1 / (k' + 1 : ℝ)) * (1 + Hk)) * (Ep / (k' + 1 : ℝ))) =
      (3 : ℝ) ^ (ε * (1 - 1 / (k' + 1 : ℝ)) * (1 + Hk)) * Ep := by
    field_simp
  rw [hrhs_eq] at hmul
  simpa [Nat.cast_add, Nat.cast_one, p, Hk, Ep, Epr] using hmul

private lemma hasDerivAt_abs_rpow_linear (c α : ℝ) :
    HasDerivAt (fun ε : ℝ => |c| ^ (2 - 2 * α * ε)) (α * Real.negMulLog (c ^ 2)) 0 := by
  by_cases hc : c = 0
  · subst hc
    have hev : (fun ε : ℝ => |(0 : ℝ)| ^ (2 - 2 * α * ε)) =ᶠ[nhds 0] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {ε : ℝ | 0 < 2 - 2 * α * ε} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
      filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 2 - 2 * α * 0)] with ε hε
      simp [Real.zero_rpow (ne_of_gt hε)]
    simpa [Real.negMulLog_zero] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have hlin : HasDerivAt (fun ε : ℝ => Real.log |c| * (2 - 2 * α * ε)) (Real.log |c| * -(2 * α)) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_sub
        ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * α))).const_mul (Real.log |c|)
      rwa [mul_one, zero_sub] at h
    have hd := hlin.exp
    have heq : (fun ε : ℝ => Real.exp (Real.log |c| * (2 - 2 * α * ε))) =
        (fun ε : ℝ => |c| ^ (2 - 2 * α * ε)) :=
      funext fun ε => (Real.rpow_def_of_pos hpos _).symm
    have hval : Real.exp (Real.log |c| * (2 - 2 * α * 0)) * (Real.log |c| * -(2 * α)) =
        α * Real.negMulLog (c ^ 2) := by
      rw [← Real.rpow_def_of_pos hpos]
      simp only [mul_zero, sub_zero, Real.rpow_two, sq_abs]
      unfold Real.negMulLog
      rw [← sq_abs c, Real.log_pow]; push_cast; ring
    rw [heq, hval] at hd; exact hd

private theorem thm3_log_rainbow (k m : ℕ) (hk : 1 ≤ k) (a : (Fin k → Fin m) → ℝ)
    (hF : ∀ x, |evalF a x| ≤ 1) :
    ∑ idx : Fin k → Fin m, Real.negMulLog (a idx ^ 2) ≤
      (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => Real.negMulLog (derivF a r j x ^ 2))) +
      ((1 - 1 / (k : ℝ)) * Real.log 3 * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ)))) *
        (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => derivF a r j x ^ 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set B := (1 - 1 / (k : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ)))
  let LHS : ℝ → ℝ := fun ε => (k : ℝ) * ∑ idx : Fin k → Fin m, |a idx| ^ (2 - 2 * (1 / (k : ℝ)) * ε)
  let Efun : ℝ → ℝ := fun ε => ∑ r : Fin k, ∑ j : Fin m, avKM (fun x => |derivF a r j x| ^ (2 - 2 * 1 * ε))
  let G : ℝ → ℝ := fun ε => (3 : ℝ) ^ (ε * B) * Efun ε - LHS ε
  have hG_nn : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 ≤ G ε := fun ε hε0 hε1 => by
    dsimp [G, Efun, LHS, B]
    have h := thm2_m2star k m hk a hF ε hε0 hε1
    have hl : (∑ idx : Fin k → Fin m, |a idx| ^ (2 - 2 * (1 / (k : ℝ)) * ε)) =
        ∑ idx : Fin k → Fin m, |a idx| ^ (2 - 2 * ε / (k : ℝ)) :=
      Finset.sum_congr rfl fun idx _ => by ring_nf
    have hr : (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => |derivF a r j x| ^ (2 - 2 * 1 * ε))) =
        ∑ r : Fin k, ∑ j : Fin m, avKM (fun x => |derivF a r j x| ^ (2 - 2 * ε)) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by simp
    have h3 : (3 : ℝ) ^ (ε * ((1 - 1 / (k : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ))))) =
        (3 : ℝ) ^ (ε * (1 - 1 / (k : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ)))) := by ring_nf
    rw [hl, hr, h3]; linarith
  have hE0 : Efun 0 = ∑ r : Fin k, ∑ j : Fin m, avKM (fun x => derivF a r j x ^ 2) := by
    dsimp [Efun]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext x; simp [sq_abs]
  have hG0 : G 0 = 0 := by
    dsimp [G, LHS]; rw [zero_mul, Real.rpow_zero, one_mul, hE0]
    -- Both sides equal k * ∑ a²
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    have hE2_r : ∀ r : Fin (k' + 1),
        ∑ j : Fin m, avKM (fun x => derivF a r j x ^ 2) = ∑ idx : Fin (k' + 1) → Fin m, a idx ^ 2 := by
      intro r
      have hterm : ∀ j : Fin m,
          avKM (fun x => derivF a r j x ^ 2) =
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k' + 1) → Fin m => idx r = j), a idx ^ 2 := by
        intro j
        let b : (Fin k' → Fin m) → ℝ := fun y => a (r.insertNth j y)
        have hderiv_eq : ∀ (u : Fin m → Bool) (z : Fin k' → Fin m → Bool),
            derivF a r j (r.insertNth u z) = evalF b z := by
          intro u z; rw [derivF_eq_sum]; unfold evalF
          rw [← Equiv.sum_comp (insertEquiv r), Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [insertEquiv, b]; simp only [Fin.insertNth_apply_same, ite_true]
            congr 1; symm
            refine Finset.prod_bij (fun s _ => r.succAbove s) ?_ ?_ ?_ ?_
            · intro s _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
            · intro s' hs'
              obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hs').1
              exact ⟨s, Finset.mem_univ _, rfl⟩
            · intro s _; simp
          · intro l _ hl; exact Finset.sum_eq_zero fun y _ => by dsimp [insertEquiv]; simp [hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hav_eq : avKM (fun x => derivF a r j x ^ 2) = avKM (fun z => evalF b z ^ 2) := by
          rw [avKM_insert r]; simp_rw [hderiv_eq]; exact avgB_const _
        have hparseval_km : ∀ (d : ℕ) (c : (Fin d → Fin m) → ℝ),
            avKM (fun z => evalF c z ^ 2) = ∑ y : Fin d → Fin m, c y ^ 2 := by
          intro d
          induction d with
          | zero =>
            intro c
            have hidx : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
              ext idx; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Subsingleton.elim idx Fin.elim0
            have hx : (Finset.univ : Finset (Fin 0 → Fin m → Bool)) = {Fin.elim0} := by
              ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Subsingleton.elim x Fin.elim0
            unfold avKM evalF; rw [hidx, hx]; simp
          | succ d ihd =>
            intro c
            rw [avKM_insert 0]
            have heval : ∀ (u : Fin m → Bool) (z : Fin d → Fin m → Bool),
                evalF c ((0 : Fin (d + 1)).insertNth u z) =
                ∑ l : Fin m, evalF (fun y => c (Fin.cons l y)) z * sgn (u l) := by
              intro u z; rw [Fin.insertNth_zero]; unfold evalF
              rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m)), Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cast_eq]
              ring
            simp_rw [heval]
            have hcomm : avgB (fun u => avKM (fun z => (∑ l, evalF (fun y => c (Fin.cons l y)) z * sgn (u l)) ^ 2)) =
                avKM (fun z => avgB (fun u => (∑ l, evalF (fun y => c (Fin.cons l y)) z * sgn (u l)) ^ 2)) := by
              unfold avgB avKM; simp_rw [← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc, Finset.sum_comm]
              congr 1; ring
            rw [hcomm]; simp_rw [linear_second_moment]
            have hsum : avKM (fun z => ∑ l : Fin m, evalF (fun y => c (Fin.cons l y)) z ^ 2) =
                ∑ l : Fin m, avKM (fun z => evalF (fun y => c (Fin.cons l y)) z ^ 2) := by
              unfold avKM; rw [Finset.sum_comm, Finset.mul_sum]
            rw [hsum]; simp_rw [ihd]
            rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin m)), Fintype.sum_prod_type]; rfl
        rw [hav_eq, hparseval_km]
        refine Finset.sum_bij (fun y _ => r.insertNth j y) ?_ ?_ ?_ ?_
        · intro y _; simp
        · intro y₁ _ y₂ _ heq; have := congrArg r.removeNth heq; simpa [Fin.removeNth] using this
        · intro idx hidx
          refine ⟨r.removeNth idx, Finset.mem_univ _, ?_⟩
          rw [← (Finset.mem_filter.mp hidx).2]; exact (insertEquiv r).right_inv idx
        · intro _ _; rfl
      simp_rw [hterm]
      exact Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin (k' + 1) → Fin m => idx r)
        (fun _ _ => Finset.mem_univ _) (fun idx => a idx ^ 2)
    simp_rw [hE2_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [sq_abs]
  have hd_LHS : HasDerivAt LHS (∑ idx : Fin k → Fin m, Real.negMulLog (a idx ^ 2)) 0 := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k → Fin m)))
      fun idx _ => hasDerivAt_abs_rpow_linear (a idx) (1 / (k : ℝ))
    have hm := hs.const_mul (k : ℝ)
    have heq : (k : ℝ) * ∑ idx : Fin k → Fin m, (1 / (k : ℝ)) * Real.negMulLog (a idx ^ 2) =
        ∑ idx : Fin k → Fin m, Real.negMulLog (a idx ^ 2) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hkpos.ne', one_mul]
    rwa [heq] at hm
  have hd_E : HasDerivAt Efun (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => Real.negMulLog (derivF a r j x ^ 2))) 0 := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun j _ => ?_
    unfold avKM
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k → Fin m → Bool)))
      fun x _ => hasDerivAt_abs_rpow_linear (derivF a r j x) 1
    simpa [one_mul] using hs.const_mul (1 / (2 : ℝ) ^ (k * m))
  have hd_3 : HasDerivAt (fun ε : ℝ => (3 : ℝ) ^ (ε * B)) (B * Real.log 3) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ => Real.log 3 * (ε * B)) (Real.log 3 * B) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const B).const_mul (Real.log 3)
      rwa [one_mul] at h
    have hd := hlin.exp
    have heq : (fun ε : ℝ => Real.exp (Real.log 3 * (ε * B))) = (fun ε : ℝ => (3 : ℝ) ^ (ε * B)) :=
      funext fun ε => (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3) _).symm
    have hval : Real.exp (Real.log 3 * (0 * B)) * (Real.log 3 * B) = B * Real.log 3 := by
      simp [mul_comm]
    rw [heq, hval] at hd; exact hd
  have hd_G : HasDerivAt G
      ((B * Real.log 3) * Efun 0 +
        (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => Real.negMulLog (derivF a r j x ^ 2))) -
        ∑ idx : Fin k → Fin m, Real.negMulLog (a idx ^ 2)) 0 := by
    have hmul := hd_3.fun_mul hd_E
    have hval : (B * Real.log 3) * Efun 0 + (3 : ℝ) ^ ((0 : ℝ) * B) *
        (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => Real.negMulLog (derivF a r j x ^ 2))) =
        (B * Real.log 3) * Efun 0 +
        (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => Real.negMulLog (derivF a r j x ^ 2))) := by
      simp
    rw [hval] at hmul
    exact hmul.fun_sub hd_LHS
  have htend := hd_G.tendsto_slope_zero_right
  have hev_nn : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ ε⁻¹ • (G (0 + ε) - G 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [smul_eq_mul, zero_add, hG0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hε.1.le) (hG_nn ε hε.1 hε.2.le)
  have hderiv_nn : 0 ≤ (B * Real.log 3) * Efun 0 +
      (∑ r : Fin k, ∑ j : Fin m, avKM (fun x => Real.negMulLog (derivF a r j x ^ 2))) -
      ∑ idx : Fin k → Fin m, Real.negMulLog (a idx ^ 2) :=
    ge_of_tendsto htend hev_nn
  rw [hE0] at hderiv_nn
  dsimp [B] at hderiv_nn
  have hconst_eq : ((1 - 1 / (k : ℝ)) * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ)))) * Real.log 3 =
      (1 - 1 / (k : ℝ)) * Real.log 3 * (1 + ∑ r ∈ Finset.Ico 1 k, (1 / (r : ℝ))) := by ring
  rw [hconst_eq] at hderiv_nn
  linarith

/-! ### Part 4: Sharp Harper–Hart & Internal-Degree Cut-Set Closure (`thm4_internal_deg`, `#172` Thm M2-1) -/

private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a + b) * Real.log (2 / (a + b)) - a * Real.log (1 / a) - b * Real.log (1 / b) ≤
      Real.log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0
    simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0)
    let h : ℝ → ℝ := fun x =>
      2 * x * Real.log 2 - (a + x) * Real.log (a + x) + a * Real.log a + x * Real.log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * Real.log (2 / (a + b)) - a * Real.log (1 / a) - b * Real.log (1 / b) -
          Real.log 2 * (a - b) = h b := by
        dsimp [h]
        have habpos : 0 < a + b := by linarith
        rw [Real.log_div (by norm_num) habpos.ne', one_div, one_div, Real.log_inv, Real.log_inv]
        ring
      linarith
    have hh0 : h 0 = 0 := by simp [h]
    have hha : h a = 0 := by
      dsimp [h]; rw [show a + a = 2 * a by ring, Real.log_mul (by norm_num) hapos.ne']; ring
    have hcont : ContinuousOn h (Set.Icc 0 a) := by
      have h1 : ContinuousOn (fun x => 2 * x * Real.log 2) (Set.Icc 0 a) :=
        (continuousOn_const.mul continuousOn_id).mul continuousOn_const
      have h2 : ContinuousOn (fun x => (a + x) * Real.log (a + x)) (Set.Icc 0 a) :=
        Real.continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id)
          (fun _ _ => Set.mem_univ _)
      have h3 : ContinuousOn (fun x => x * Real.log x) (Set.Icc 0 a) :=
        Real.continuous_mul_log.continuousOn
      exact ((h1.sub h2).add continuousOn_const).add h3
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt h (Real.log (4 * x / (a + x))) x := by
      intro x hx
      have hxpos : 0 < x := hx.1
      have haxpos : 0 < a + x := by linarith
      have hd1 : HasDerivAt (fun t => 2 * t * Real.log 2) (2 * Real.log 2) x := by
        have h := ((hasDerivAt_id' x).const_mul 2).mul_const (Real.log 2)
        rwa [mul_one] at h
      have hd2 : HasDerivAt (fun t => (a + t) * Real.log (a + t)) (Real.log (a + x) + 1) x := by
        have ha_add : HasDerivAt (fun t => a + t) 1 x := by
          have h := (hasDerivAt_const x a).fun_add (hasDerivAt_id' x)
          rwa [zero_add] at h
        have h := ha_add.fun_mul (ha_add.log haxpos.ne')
        have hv : 1 * Real.log (a + x) + (a + x) * (1 / (a + x)) = Real.log (a + x) + 1 := by
          field_simp [haxpos.ne']
        rwa [hv] at h
      have hd3 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
        have h := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hxpos.ne')
        have hv : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by field_simp [hxpos.ne']
        rwa [hv] at h
      have htot := ((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * Real.log a))).fun_add hd3
      have hval : 2 * Real.log 2 - (Real.log (a + x) + 1) + 0 + (Real.log x + 1) =
          Real.log (4 * x / (a + x)) := by
        rw [Real.log_div (by positivity) haxpos.ne', Real.log_mul (by norm_num) hxpos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rwa [hval] at htot
    -- `h'(x) = log(4x / (a+x))` is ≤ 0 on (0, a/3] and ≥ 0 on [a/3, a), so h ≤ max(h 0, h a) = 0
    have hanti : AntitoneOn h (Set.Icc 0 (a / 3)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (a / 3))
        (hcont.mono (Set.Icc_subset_Icc_right (by linarith))) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
        refine Real.log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1])) ?_
        rw [div_le_one (by linarith [hx.1])]; linarith [hx.2]
    have hmono : MonotoneOn h (Set.Icc (a / 3) a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (a / 3) a)
        (hcont.mono (Set.Icc_subset_Icc_left (by linarith))) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hderiv x ⟨by linarith [hx.1], hx.2⟩).deriv]
        refine Real.log_nonneg ?_
        rw [one_le_div (by linarith [hx.1])]; linarith [hx.1]
    rcases le_total b (a / 3) with hle | hge
    · rw [← hh0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨hb0, hle⟩ hb0
    · rw [← hha]; exact hmono ⟨hge, hba⟩ ⟨by linarith, le_rfl⟩ hba

private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let p := avgB (fun x => if f x then (1 : ℝ) else 0)
    2 * Real.negMulLog p ≤ Real.log 2 *
      ∑ i : Fin n, avgB (fun x =>
        ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro f; dsimp
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avgB; rw [hfun]; simp only [Finset.sum_singleton, pow_zero, div_one, one_mul,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [Real.negMulLog]
  | succ n ih =>
    intro f
    let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    set p0 := avgB (fun y => if f0 y then (1 : ℝ) else 0)
    set p1 := avgB (fun y => if f1 y then (1 : ℝ) else 0)
    have hp0_nn : 0 ≤ p0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)
    have hp1_nn : 0 ≤ p1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)
    have hp_eq : avgB (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avgB_cons _
    have hdir_split : ∑ i : Fin (n + 1), avgB (fun x =>
          ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) ^ 2) =
        avgB (fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2) +
        ((∑ j : Fin n, avgB (fun y =>
          ((sgn (f0 (Function.update y j false)) - sgn (f0 (Function.update y j true))) / 2) ^ 2)) +
         (∑ j : Fin n, avgB (fun y =>
          ((sgn (f1 (Function.update y j false)) - sgn (f1 (Function.update y j true))) / 2) ^ 2))) / 2 := by
      rw [Fin.sum_univ_succ]; congr 1
      · rw [avgB_cons]
        have hpt : ∀ b (y : Fin n → Bool),
            ((sgn (f (Function.update (Fin.cons b y : Fin (n + 1) → Bool) 0 false)) -
              sgn (f (Function.update (Fin.cons b y : Fin (n + 1) → Bool) 0 true))) / 2) ^ 2 =
            ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2 := fun b y => by
          have hf : Function.update (Fin.cons b y : Fin (n + 1) → Bool) 0 false =
              (Fin.cons false y : Fin (n + 1) → Bool) := by
            ext k; refine Fin.cases ?_ ?_ k <;> simp
          have ht : Function.update (Fin.cons b y : Fin (n + 1) → Bool) 0 true =
              (Fin.cons true y : Fin (n + 1) → Bool) := by
            ext k; refine Fin.cases ?_ ?_ k <;> simp
          rw [hf, ht]
        simp_rw [hpt]; ring
      · have hsucc : ∀ j : Fin n,
            avgB (fun x => ((sgn (f (Function.update x j.succ false)) -
              sgn (f (Function.update x j.succ true))) / 2) ^ 2) =
            (avgB (fun y => ((sgn (f0 (Function.update y j false)) -
              sgn (f0 (Function.update y j true))) / 2) ^ 2) +
             avgB (fun y => ((sgn (f1 (Function.update y j false)) -
              sgn (f1 (Function.update y j true))) / 2) ^ 2)) / 2 := fun j => by
          rw [avgB_cons]
          have hupd : ∀ b c (y : Fin n → Bool),
              Function.update (Fin.cons b y : Fin (n + 1) → Bool) j.succ c =
                (Fin.cons b (Function.update y j c) : Fin (n + 1) → Bool) := fun b c y => by
            ext k; refine Fin.cases ?_ ?_ k
            · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
            · intro l; by_cases hl : l = j <;> simp [hl]
          simp_rw [hupd]; rfl
        simp_rw [hsucc, ← Finset.sum_div, Finset.sum_add_distrib]
    have hdiff_le : |p0 - p1| ≤ avgB (fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2) := by
      have hsub : p0 - p1 = avgB (fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0)) := by
        dsimp [p0, p1]; unfold avgB; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub]; unfold avgB
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => le_of_eq ?_)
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
      · rw [abs_of_nonneg (by linarith)]
        linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]
        linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have ih0 := ih f0
    have ih1 := ih f1
    rw [hp_eq, hdir_split]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlog2
    linarith

private lemma dirE_bool_eq_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∑ i : Fin n, avgB (fun x =>
      ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) ^ 2)) =
    totalInfluence f := by
  have hpars : ∀ g : (Fin n → Bool) → ℝ,
      ∑ S : Finset (Fin n), ((1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ i ∈ S, sgn (x i)) ^ 2 =
      avgB (fun x => g x ^ 2) := by
    intro g
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsum : ∀ x y : Fin n → Bool,
        ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
          if x = y then (2 : ℝ) ^ n else 0 := by
      intro x y
      have h1 : ∀ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
          ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := fun S => by
        rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
        exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
      have hpow : ∀ (A : Finset (Fin n)) (a b : Fin n → ℝ),
          ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
        intro A a b; induction A using Finset.induction with
        | empty => simp
        | @insert j A hj ihA =>
          rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
          · have h1' : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) =
                b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
              rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
            have h2' : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) =
                a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
              congr 1; refine Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
            rw [h1', h2', ihA]; ring
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1' : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
            have h2' : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
            have := congrArg (fun T => T.erase j) heq
            simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
          · rw [Finset.disjoint_left]; intro S hS him
            rw [Finset.mem_image] at him; rcases him with ⟨T, _, rfl⟩
            exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
      simp_rw [h1]
      rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
        ext S; simp, hpow]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl]
        have h2' : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by cases x i <;> norm_num [sgn]
        simp [h2']
      · rw [if_neg hxy]
        have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]
    calc ∑ S : Finset (Fin n), ((1 / (2 : ℝ) ^ n) * ∑ x, g x * ∏ i ∈ S, sgn (x i)) ^ 2
        = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
            ∑ x, ∑ y, g x * g y * ((∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
            ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
          congr 1; refine Finset.sum_congr rfl fun x _ => by simp [hsum]
      _ = avgB (fun x => g x ^ 2) := by
          unfold avgB
          have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
          rw [h]; field_simp
  have hstep : ∀ i : Fin n,
      avgB (fun x => ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) ^ 2) =
      ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0 := by
    intro i; rw [← hpars]
    have hfdi : ∀ S : Finset (Fin n),
        (1 / (2 : ℝ) ^ n) * ∑ x,
          ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) *
            ∏ j ∈ S, sgn (x j) =
        if i ∈ S then 0 else fourier f (insert i S) := by
      intro S
      have hinv : Function.Involutive (fun x : Fin n → Bool => Function.update x i (!(x i))) := by
        intro x; ext j; by_cases hj : j = i <;> simp [hj]
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        have hswap : ∀ x : Fin n → Bool,
            ((sgn (f (Function.update (Function.update x i (!(x i))) i false)) -
              sgn (f (Function.update (Function.update x i (!(x i))) i true))) / 2) *
              ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) =
            -(((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) *
              ∏ j ∈ S, sgn (x j)) := by
          intro x; simp only [Function.update_idem]
          rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
          have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
              ∏ j ∈ S.erase i, sgn (x j) :=
            Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hrest, Function.update_self]; cases x i <;> simp [sgn]
        have hs := (Equiv.sum_comp hinv.toPerm (fun x : Fin n → Bool =>
          ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) *
            ∏ j ∈ S, sgn (x j))).symm
        simp only [Function.Involutive.coe_toPerm] at hs
        have hs2 : ∑ x : Fin n → Bool,
            ((sgn (f (Function.update (Function.update x i (!(x i))) i false)) -
              sgn (f (Function.update (Function.update x i (!(x i))) i true))) / 2) *
              ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) =
            -(∑ x : Fin n → Bool,
              ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) *
                ∏ j ∈ S, sgn (x j)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => hswap x
        have h0 : ∑ x : Fin n → Bool,
            ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) *
              ∏ j ∈ S, sgn (x j) = 0 := by linarith
        rw [h0, mul_zero]
      · rw [if_neg hi]; unfold S_wpc_entropy_influence_conjecture.fourier; congr 1
        have hpair : ∀ x : Fin n → Bool,
            sgn (f x) * ∏ j ∈ insert i S, sgn (x j) +
            sgn (f (Function.update x i (!(x i)))) * ∏ j ∈ insert i S, sgn (Function.update x i (!(x i)) j) =
            (sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) *
              ∏ j ∈ S, sgn (x j) := by
          intro x; rw [Finset.prod_insert hi, Finset.prod_insert hi, Function.update_self]
          have hrest : ∏ j ∈ S, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ S, sgn (x j) :=
            Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
          rw [hrest]; cases hxi : x i
          · have hxf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
            rw [hxf]; simp only [Bool.not_false]
            rw [show sgn false = 1 by rfl, show sgn true = -1 by rfl]; ring
          · have hxt : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
            rw [hxt]; simp only [Bool.not_true]
            rw [show sgn false = 1 by rfl, show sgn true = -1 by rfl]; ring
        have hs := (Equiv.sum_comp hinv.toPerm (fun x : Fin n → Bool =>
          sgn (f x) * ∏ j ∈ insert i S, sgn (x j))).symm
        simp only [Function.Involutive.coe_toPerm] at hs
        have h2sum : 2 * ∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ insert i S, sgn (x j) =
            ∑ x : Fin n → Bool,
              (sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) *
                ∏ j ∈ S, sgn (x j) := by
          calc 2 * ∑ x, sgn (f x) * ∏ j ∈ insert i S, sgn (x j)
              = (∑ x, sgn (f x) * ∏ j ∈ insert i S, sgn (x j)) +
                (∑ x, sgn (f (Function.update x i (!(x i)))) *
                  ∏ j ∈ insert i S, sgn (Function.update x i (!(x i)) j)) := by
                rw [two_mul]; exact congrArg (_ + ·) hs
            _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => hpair x
        have hdiv : ∑ x : Fin n → Bool,
            ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) *
              ∏ j ∈ S, sgn (x j) =
            (∑ x : Fin n → Bool,
              (sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) *
                ∏ j ∈ S, sgn (x j)) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [hdiv, ← h2sum]; ring
    simp_rw [hfdi]
    have hsq : ∀ S : Finset (Fin n),
        (if i ∈ S then (0 : ℝ) else fourier f (insert i S)) ^ 2 =
        if i ∉ S then fourier f (insert i S) ^ 2 else 0 := fun S => by by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hsq]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∉ S) (s := Finset.univ)]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
    refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have := congrArg (fun T => T.erase i) heq
      simpa [Finset.erase_insert hS₁, Finset.erase_insert hS₂] using this
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨T.erase i, by simp, Finset.insert_erase hT⟩
    · intro _ _; rfl
  simp_rw [hstep]; rw [Finset.sum_comm]; unfold totalInfluence
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private theorem thm4_internal_deg (n : ℕ) (α : ℝ) (f : (Fin n → Bool) → Bool) (hα : 0 < α)
    (hdin : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x = true),
        ((Finset.univ.filter (fun i : Fin n =>
          Function.update x i (!(x i)) ∈ Finset.univ.filter (fun y : Fin n → Bool => f y = true))).card : ℝ)) ≤
      (1 - α) * (n : ℝ) * ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ)) :
    (∑ S : Finset (Fin n), if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) +
      3 * (1 - fourier f ∅ ^ 2) ≤
      (2 * Real.log 2 + 3 + 2 * Real.log 2 / α) * totalInfluence f := by
  let A := Finset.univ.filter fun x : Fin n → Bool => f x = true
  set p := avgB (fun x => if f x then (1 : ℝ) else 0)
  have hp_card : p = (A.card : ℝ) / (2 : ℝ) ^ n := by
    dsimp [p, A]; unfold avgB
    rw [Finset.sum_boole, one_div, inv_mul_eq_div]
  have hp0 : 0 ≤ p := by rw [hp_card]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [← avgB_const (m := n) 1]; unfold avgB
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num) (by positivity)
  have hfh0 : fourier f ∅ = 1 - 2 * p := by
    unfold S_wpc_entropy_influence_conjecture.fourier; simp only [Finset.prod_empty, mul_one]
    have hpt : ∀ x : Fin n → Bool, sgn (f x) = 1 - 2 * (if f x then (1 : ℝ) else 0) := fun x => by
      cases f x <;> norm_num [sgn]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    have h1 : (1 / (2 : ℝ) ^ n) * ∑ _x : Fin n → Bool, (1 : ℝ) = 1 := avgB_const 1
    rw [h1]; dsimp [p]; unfold avgB; ring
  set V := 1 - fourier f ∅ ^ 2
  have hV_eq : V = 4 * p * (1 - p) := by dsimp [V]; rw [hfh0]; ring
  have hV_nn : 0 ≤ V := by rw [hV_eq]; nlinarith
  -- Parseval for f: ∑_{S ≠ ∅} fourier f S ^ 2 = V
  have hpars_V : ∑ S : Finset (Fin n), (if S = ∅ then 0 else fourier f S ^ 2) = V := by
    have h1 : ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
      have hsum : ∀ x y : Fin n → Bool,
          ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
            if x = y then (2 : ℝ) ^ n else 0 := by
        intro x y
        have h1' : ∀ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
            ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := fun S => by
          rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
          exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
        have hpow : ∀ (B : Finset (Fin n)) (a b : Fin n → ℝ),
            ∑ S ∈ B.powerset, ∏ i ∈ B, (if i ∈ S then a i else b i) = ∏ i ∈ B, (a i + b i) := by
          intro B a b; induction B using Finset.induction with
          | empty => simp
          | @insert j B hj ihB =>
            rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
            · have ha : ∑ S ∈ B.powerset, ∏ i ∈ insert j B, (if i ∈ S then a i else b i) =
                  b j * ∑ S ∈ B.powerset, ∏ i ∈ B, (if i ∈ S then a i else b i) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
                rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
              have hb : ∑ S ∈ B.powerset, ∏ i ∈ insert j B, (if i ∈ insert j S then a i else b i) =
                  a j * ∑ S ∈ B.powerset, ∏ i ∈ B, (if i ∈ S then a i else b i) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
                congr 1; refine Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
              rw [ha, hb, ihB]; ring
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1'' : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
              have h2'' : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
              have := congrArg (fun T => T.erase j) heq
              simpa [Finset.erase_insert h1'', Finset.erase_insert h2''] using this
            · rw [Finset.disjoint_left]; intro S hS him
              rw [Finset.mem_image] at him; rcases him with ⟨T, _, rfl⟩
              exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
        simp_rw [h1']
        rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
          ext S; simp, hpow]
        by_cases hxy : x = y
        · subst hxy; rw [if_pos rfl]
          have h2' : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by cases x i <;> norm_num [sgn]
          simp [h2']
        · rw [if_neg hxy]
          have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
          obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc ∑ S : Finset (Fin n), fourier f S ^ 2
          = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ S : Finset (Fin n),
              ∑ x, ∑ y, sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) := by
            unfold S_wpc_entropy_influence_conjecture.fourier; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
            rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x, ∑ y, sgn (f x) * sgn (f y) *
              ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = (1 / (2 : ℝ) ^ n) ^ 2 * ∑ x : Fin n → Bool, (2 : ℝ) ^ n := by
            congr 1; refine Finset.sum_congr rfl fun x _ => ?_
            simp [hsum, show sgn (f x) * sgn (f x) = 1 by cases f x <;> norm_num [sgn]]
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
    dsimp [V]; rw [← h1]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), add_sub_cancel_left]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl
  -- Poincaré: V ≤ totalInfluence f
  have hpoinc : V ≤ totalInfluence f := by
    rw [← hpars_V]; unfold totalInfluence
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S = ∅
    · simp [hS]
    · rw [if_neg hS]
      have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      nlinarith [sq_nonneg (fourier f S)]
  -- Internal degree gives 2 * p * α * n ≤ totalInfluence f, hence n * V ≤ (2 / α) * totalInfluence f
  have hI_eq_out : totalInfluence f =
      (2 / (2 : ℝ) ^ n) * ∑ x ∈ A, ((n : ℝ) -
        ((Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∈ A).card : ℝ)) := by
    rw [← dirE_bool_eq_totalInfluence]
    have hpt : ∀ (i : Fin n) (x : Fin n → Bool),
        ((sgn (f (Function.update x i false)) - sgn (f (Function.update x i true))) / 2) ^ 2 =
        if f x ≠ f (Function.update x i (!(x i))) then (1 : ℝ) else 0 := by
      intro i x
      cases hxi : x i
      · have hxf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
        rw [hxf]; simp only [Bool.not_false]
        cases f x <;> cases f (Function.update x i true) <;> norm_num [sgn]
      · have hxt : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
        rw [hxt]; simp only [Bool.not_true]
        cases f x <;> cases f (Function.update x i false) <;> norm_num [sgn]
    simp_rw [hpt]; unfold avgB
    rw [← Finset.mul_sum]
    have hpair : ∑ i : Fin n, ∑ x : Fin n → Bool,
        (if f x ≠ f (Function.update x i (!(x i))) then (1 : ℝ) else 0) =
        2 * ∑ i : Fin n, ∑ x ∈ A, (if Function.update x i (!(x i)) ∉ A then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hinv : Function.Involutive (fun x : Fin n → Bool => Function.update x i (!(x i))) := by
        intro x; ext j; by_cases hj : j = i <;> simp [hj]
      have hsplit : ∑ x : Fin n → Bool, (if f x ≠ f (Function.update x i (!(x i))) then (1 : ℝ) else 0) =
          (∑ x ∈ A, if Function.update x i (!(x i)) ∉ A then (1 : ℝ) else 0) +
          (∑ x ∈ Finset.univ.filter (fun y : Fin n → Bool => f y = false),
            if Function.update x i (!(x i)) ∈ A then (1 : ℝ) else 0) := by
        have hun : Finset.univ = A ∪ Finset.univ.filter (fun y : Fin n → Bool => f y = false) := by
          ext x; dsimp [A]; simp
        have hdis : Disjoint A (Finset.univ.filter (fun y : Fin n → Bool => f y = false)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; dsimp [A] at h1
          rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
        conv_lhs => rw [hun]
        rw [Finset.sum_union hdis]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          dsimp [A] at hx ⊢; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [hx]; cases f (Function.update x i (!(x i))) <;> simp
        · refine Finset.sum_congr rfl fun x hx => ?_
          dsimp [A] at hx ⊢; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [hx]; cases f (Function.update x i (!(x i))) <;> simp
      have hsym : ∑ x ∈ Finset.univ.filter (fun y : Fin n → Bool => f y = false),
            (if Function.update x i (!(x i)) ∈ A then (1 : ℝ) else 0) =
          ∑ x ∈ A, if Function.update x i (!(x i)) ∉ A then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ => Function.update x i (!(x i))) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨hx.2, ?_⟩
          have hxx : Function.update (Function.update x i (!(x i))) i (!(Function.update x i (!(x i)) i)) = x :=
            hinv x
          rw [hxx]; dsimp [A]; simp [hx.1]
        · intro x₁ _ x₂ _ heq; exact hinv.injective heq
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have hyy : Function.update (Function.update y i (!(y i))) i (!(Function.update y i (!(y i)) i)) = y :=
            hinv y
          refine ⟨Function.update y i (!(y i)), ⟨?_, by rw [hyy]; exact hy.1⟩, hyy⟩
          dsimp [A] at hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          cases hfy : f (Function.update y i (!(y i))) <;> simp_all
        · intro _ _; rfl
      rw [hsplit, hsym, two_mul]
    rw [hpair, Finset.sum_comm, ← mul_assoc, show 1 / (2 : ℝ) ^ n * 2 = 2 / (2 : ℝ) ^ n by ring]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    have hcomp : ((Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∉ A).card : ℝ) +
        ((Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∈ A).card : ℝ) = (n : ℝ) := by
      have hc : (Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∉ A).card +
          (Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∈ A).card = n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hu : (Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∉ A) ∪
            (Finset.univ.filter fun i : Fin n => Function.update x i (!(x i)) ∈ A) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact (em _).symm
        rw [hu, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hc
    rw [Finset.sum_boole]; linarith
  have hnV_le : (n : ℝ) * V ≤ (2 / α) * totalInfluence f := by
    have hI_lb : 2 * p * α * (n : ℝ) ≤ totalInfluence f := by
      rw [hI_eq_out, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2pos : 0 ≤ 2 / (2 : ℝ) ^ n := by positivity
      have hsub : α * (n : ℝ) * (A.card : ℝ) ≤
          (A.card : ℝ) * (n : ℝ) - ∑ x ∈ A, ((Finset.univ.filter fun i : Fin n =>
            Function.update x i (!(x i)) ∈ A).card : ℝ) := by linarith
      calc 2 * p * α * (n : ℝ) = (2 / (2 : ℝ) ^ n) * (α * (n : ℝ) * (A.card : ℝ)) := by
            rw [hp_card]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsub h2pos
    have hV_le_4p : V ≤ 4 * p := by rw [hV_eq]; nlinarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    have h1 : (n : ℝ) * V * α ≤ (n : ℝ) * (4 * p) * α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le_4p hn_nn) hα.le
    linarith
  -- Harper–Hart gives negMulLog V ≤ 2 * log 2 * totalInfluence f
  have hV_harper : Real.negMulLog V ≤ (2 * Real.log 2) * totalInfluence f := by
    have hharper_f : 2 * Real.negMulLog p ≤ Real.log 2 * totalInfluence f := by
      rw [← dirE_bool_eq_totalInfluence]; exact harper_cube n f
    have hharper_not : 2 * Real.negMulLog (1 - p) ≤ Real.log 2 * totalInfluence f := by
      have hnot := harper_cube n (fun x => !f x)
      have hpnot : avgB (fun x => if !f x then (1 : ℝ) else 0) = 1 - p := by
        have hpt : ∀ x : Fin n → Bool, (if !f x then (1 : ℝ) else 0) = 1 - (if f x then 1 else 0) :=
          fun x => by cases f x <;> norm_num
        simp_rw [hpt]; dsimp [p]; unfold avgB
        rw [Finset.sum_sub_distrib, mul_sub]; rw [show (1 / (2 : ℝ) ^ n) * ∑ _x : Fin n → Bool, (1 : ℝ) = 1 from avgB_const 1]
      have hInot : (∑ i : Fin n, avgB (fun x =>
            ((sgn (!f (Function.update x i false)) - sgn (!f (Function.update x i true))) / 2) ^ 2)) =
          totalInfluence f := by
        rw [← dirE_bool_eq_totalInfluence]
        refine Finset.sum_congr rfl fun i _ => congrArg avgB (funext fun x => ?_)
        cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> norm_num [sgn]
      rw [hpnot, hInot] at hnot; exact hnot
    have hhalf_case : ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
        Real.negMulLog (4 * q * (1 - q)) ≤ 4 * Real.negMulLog q := by
      intro q hq0 hq12
      rcases hq0.eq_or_lt with rfl | hqpos
      · simp
      · unfold Real.negMulLog
        have h1mq : 1 / 2 ≤ 1 - q := by linarith
        have h4ge1 : 1 ≤ 4 * (1 - q) := by linarith
        have hlog4 : 0 ≤ Real.log (4 * (1 - q)) := Real.log_nonneg h4ge1
        have hlogq : Real.log q ≤ 0 := Real.log_nonpos hqpos.le (by linarith)
        rw [show 4 * q * (1 - q) = q * (4 * (1 - q)) by ring,
          Real.log_mul hqpos.ne' (by linarith)]
        have ha : 0 ≤ q * (4 * (1 - q)) * Real.log (4 * (1 - q)) :=
          mul_nonneg (by nlinarith) hlog4
        have hb : 4 * q ^ 2 * Real.log q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogq
        linarith
    rcases le_total p (1 / 2) with hp12 | hp12
    · rw [hV_eq]; linarith [hhalf_case p hp0 hp12]
    · rw [hV_eq, show 4 * p * (1 - p) = 4 * (1 - p) * (1 - (1 - p)) by ring]
      linarith [hhalf_case (1 - p) (by linarith) (by linarith)]
  -- Case split V = 0 vs V > 0
  rcases hV_nn.eq_or_lt with hV0 | hVpos
  · have hfh_ne0 : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
      intro S hS
      have hsum : ∑ T : Finset (Fin n), (if T = ∅ then 0 else fourier f T ^ 2) = 0 := by
        rw [hpars_V, ← hV0]
      have hT := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => by
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]).mp hsum S (Finset.mem_univ S)
      rw [if_neg hS] at hT; exact sq_eq_zero_iff.mp hT
    have hH0 : ∑ S : Finset (Fin n), (if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) = 0 :=
      Finset.sum_eq_zero fun S _ => by by_cases hS : S = ∅ <;> simp [hS, hfh_ne0]
    have hI_nn : 0 ≤ totalInfluence f :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hC_nn : 0 ≤ 2 * Real.log 2 + 3 + 2 * Real.log 2 / α := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    rw [hH0, ← hV0]; nlinarith
  · -- Max-entropy over 2^n subsets: ∑_{S ≠ ∅} negMulLog(p_S) ≤ n log 2
    let pS : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else fourier f S ^ 2 / V
    have hpS_nn : ∀ S, 0 ≤ pS S := fun S => by
      dsimp [pS]; split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) hVpos.le]
    have hpS_sum : ∑ S : Finset (Fin n), pS S = 1 := by
      have h1 : ∑ S : Finset (Fin n), pS S =
          (∑ S : Finset (Fin n), if S = ∅ then 0 else fourier f S ^ 2) / V := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun S _ => by dsimp [pS]; split_ifs <;> simp
      rw [h1, hpars_V, div_self hVpos.ne']
    have hmaxent : ∑ S : Finset (Fin n), Real.negMulLog (pS S) ≤ (n : ℝ) * Real.log 2 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hpt : ∀ S : Finset (Fin n),
          Real.negMulLog (pS S) ≤ 1 / (2 : ℝ) ^ n - pS S + pS S * ((n : ℝ) * Real.log 2) := by
        intro S
        rcases (hpS_nn S).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr h2pos) hpos)
          have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
          have hr2 : pS S * (1 / (2 : ℝ) ^ n / pS S - 1) = 1 / (2 : ℝ) ^ n - pS S := by field_simp
          rw [hr2, Real.log_div (one_div_pos.mpr h2pos).ne' hpos.ne', one_div, Real.log_inv,
            Real.log_pow, mul_sub, mul_neg] at hmul
          unfold Real.negMulLog; rw [one_div]; linarith
      calc ∑ S : Finset (Fin n), Real.negMulLog (pS S)
          ≤ ∑ S : Finset (Fin n), (1 / (2 : ℝ) ^ n - pS S + pS S * ((n : ℝ) * Real.log 2)) :=
            Finset.sum_le_sum fun S _ => hpt S
        _ = (∑ _S : Finset (Fin n), 1 / (2 : ℝ) ^ n) - (∑ S, pS S) +
              (∑ S, pS S) * ((n : ℝ) * Real.log 2) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (n : ℝ) * Real.log 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel h2pos.ne', hpS_sum]
            ring
    have hH_decomp : ∑ S : Finset (Fin n), (if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) =
        Real.negMulLog V + V * ∑ S : Finset (Fin n), Real.negMulLog (pS S) := by
      rw [Finset.mul_sum]
      have hterm : ∀ S : Finset (Fin n),
          V * Real.negMulLog (pS S) =
          (if S = ∅ then 0 else Real.negMulLog (fourier f S ^ 2)) +
            (if S = ∅ then 0 else fourier f S ^ 2) * Real.log V := by
        intro S; dsimp [pS]
        by_cases hS : S = ∅
        · simp [hS]
        · rw [if_neg hS, if_neg hS, if_neg hS]
          rcases (sq_nonneg (fourier f S)).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          · unfold Real.negMulLog
            rw [Real.log_div hpos.ne' hVpos.ne']
            field_simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hpars_V]
      unfold Real.negMulLog; ring
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have h2nd : V * ∑ S : Finset (Fin n), Real.negMulLog (pS S) ≤
        (2 * Real.log 2 / α) * totalInfluence f := by
      calc V * ∑ S : Finset (Fin n), Real.negMulLog (pS S)
          ≤ V * ((n : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hmaxent hVpos.le
        _ = Real.log 2 * ((n : ℝ) * V) := by ring
        _ ≤ Real.log 2 * ((2 / α) * totalInfluence f) := mul_le_mul_of_nonneg_left hnV_le hlog2
        _ = (2 * Real.log 2 / α) * totalInfluence f := by ring
    rw [hH_decomp]; linarith

/-! ### Part 5: Assembly of `OMA.solution` -/

theorem r24_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R24.H1 := by
  refine ⟨thm1_gen_blei, ?_, thm4_internal_deg⟩
  intro k m hk a av F D Hk hF
  exact ⟨thm2_m2star k m hk a hF, thm3_log_rainbow k m hk a hF⟩

end OMA.FEIR24H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R24.H1 :=
  OMA.FEIR24H1.r24_h1_proof
