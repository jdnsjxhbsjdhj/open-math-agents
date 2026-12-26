import OMAReductions.R_mo_462318_R1

-- Step mo-462318.R1.H2: hypothesis H2 of reduction mo-462318.R1
-- Credit: @ordinarybob

/-!
# Rademacher differentiability and orientation preservation for bi-Lipschitz stable maps

We prove `OMA.R_mo_462318_R1.H2`: for `n ≥ 2`, every globally bi-Lipschitz `TopStable`
permutation `F` of `EuclideanSpace ℝ (Fin n)` is Fréchet differentiable at some point `p`
with invertible derivative `L` satisfying `0 < LinearMap.det L.toLinearMap`.

Architecture of the proof:
1. Conjugate `F` to `Euc n := Fin n → ℝ` via the continuous linear equivalence `WithLp.linearEquiv`.
2. Use Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) and bi-Lipschitz null-set
   preservation (`hausdorffMeasure_pi_real` + `LipschitzWith.hausdorffMeasure_image_le`) to find
   a point `p` where both `f` and `f.symm` are differentiable, giving an invertible derivative `L`.
3. Build a self-contained analytic Brouwer degree `HasGlobalDeg` for homeomorphisms of `Euc n`:
   - Piola identity, divergence theorem, and smooth linear homotopy invariance of
     `approxDeg 0 R F φ = ∫_{B(0, R)} φ(F x) det(DF(x)) dx`;
   - Affine-isotopy invariance for translated/rescaled bumps and a Fubini-convolution identity
     `approxDeg 0 R F ψ = (∫ ψ) * approxDeg 0 R F φ₀` avoiding any Poincaré lemma;
   - Multiplicativity `deg(g ∘ f) = deg(g) * deg(f)`, `deg(g) = 1` for `FixesOpen g`, hence
     `deg(f) = 1` for `TopStable f`, and `deg(L) = sign(det L)` for invertible linear maps `L`.
4. Rescaling `f_r(x) = r⁻¹ • (f(p + r • x) - f(p))` preserves global degree `1` and converges
   uniformly to `L` on a large ball (with uniform bi-Lipschitz lower bound `‖f_r x‖ ≥ ‖x‖ / K`),
   forcing `sign(det L) = 1`, hence `0 < det L`.
-/

namespace OMA.Proof_mo_462318_R1_H2

open OMA.S_mo_462318
open MeasureTheory Set Metric Filter Topology
open scoped BigOperators ContDiff ENNReal NNReal

noncomputable section

private abbrev Euc (n : ℕ) := Fin n → ℝ

/- Section 1: Partial derivatives, Jacobians, Jacobi formula, Piola identity, divergence theorem -/

private def pderiv {n : ℕ} (i : Fin n) (f : Euc n → ℝ) (x : Euc n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

private def jac {n : ℕ} (F : Euc n → Euc n) (x : Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => pderiv j (fun y => F y i) x

private lemma vec_eq_sum_single {n : ℕ} (v : Euc n) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_apply_eq_sum_pderiv {n : ℕ} {f : Euc n → ℝ} {x : Euc n} (v : Euc n) :
    fderiv ℝ f x v = ∑ j : Fin n, v j * pderiv j f x := by
  conv_lhs => rw [vec_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, pderiv]

private lemma pderiv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Euc n) :
    pderiv i (fun _ => c) x = 0 := by
  simp [pderiv]

private lemma pderiv_coord {n : ℕ} (i j : Fin n) (x : Euc n) :
    pderiv j (fun y : Euc n => y i) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : Euc n => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [Pi.single_apply]

private lemma pderiv_add {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [pderiv]

private lemma pderiv_sub {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [pderiv]

private lemma pderiv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [pderiv, h.fderiv]
  simp [pderiv]

private lemma pderiv_mul {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [pderiv, h.fderiv]
  simp [pderiv]
  ring

private lemma differentiableAt_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Euc n → ℝ) {x : Euc n} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    DifferentiableAt ℝ (fun y => ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = fun y => f a y * ∏ b ∈ s, f b y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma pderiv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    (f : ι → Euc n → ℝ) {x : Euc n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∑ b ∈ s, f b y) x :=
      DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∑ b ∈ insert a s, f b y) = fun y => f a y + ∑ b ∈ s, f b y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, pderiv_add i hfa hfs, Finset.sum_insert ha,
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

private lemma pderiv_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : Fin n)
    (f : ι → Euc n → ℝ) {x : Euc n}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∏ a ∈ s, f a y) x =
      ∑ a ∈ s, (∏ b ∈ s.erase a, f b x) * pderiv i (f a) x := by
  induction s using Finset.induction_on with
  | empty => simp [pderiv_const]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∏ b ∈ s, f b y) x :=
      differentiableAt_finset_prod s f fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = fun y => f a y * ∏ b ∈ s, f b y := by
      funext y; exact Finset.prod_insert ha
    rw [heq, pderiv_mul i hfa hfs, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [Finset.erase_insert_of_ne hba.symm, Finset.prod_insert (by simp [ha])]
      ring

private lemma differentiableAt_pi_apply {n : ℕ} {F : Euc n → Euc n} {x : Euc n}
    (hF : DifferentiableAt ℝ F x) (k : Fin n) :
    DifferentiableAt ℝ (fun y => F y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).differentiableAt.comp x hF

private lemma fderiv_comp_single_apply {n : ℕ} {F : Euc n → Euc n} {x : Euc n}
    (hF : DifferentiableAt ℝ F x) (j k : Fin n) :
    (fderiv ℝ F x (Pi.single j 1)) k = jac F x k j := by
  have h1 : HasFDerivAt (fun y => F y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp (fderiv ℝ F x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt.comp x
      hF.hasFDerivAt
  rw [jac, pderiv, h1.fderiv]
  rfl

private lemma pderiv_comp {n : ℕ} (j : Fin n) {g : Euc n → ℝ} {F : Euc n → Euc n} {x : Euc n}
    (hg : DifferentiableAt ℝ g (F x)) (hF : DifferentiableAt ℝ F x) :
    pderiv j (fun y => g (F y)) x = ∑ k : Fin n, pderiv k g (F x) * jac F x k j := by
  change fderiv ℝ (g ∘ F) x (Pi.single j 1) = _
  rw [fderiv_comp x hg hF, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_comp_single_apply hF j k, mul_comm]

private lemma jac_comp {n : ℕ} {G F : Euc n → Euc n} {x : Euc n}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    jac (G ∘ F) x = jac G (F x) * jac F x := by
  ext i j
  rw [jac, Matrix.mul_apply]
  exact pderiv_comp j (differentiableAt_pi_apply hG i) hF

private lemma jac_id {n : ℕ} (x : Euc n) : jac (id : Euc n → Euc n) x = 1 := by
  ext i j
  simp [jac, pderiv_coord, Matrix.one_apply]

private lemma contDiff_pderiv {n : ℕ} {m : ℕ∞} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (pderiv i f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_pderiv_infty {n : ℕ} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pderiv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_pderiv_of_two {n : ℕ} (i : Fin n) {f : Euc n → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (pderiv i f) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma pderiv_pderiv_eq_sndFDeriv {n : ℕ} (i j : Fin n) {f : Euc n → ℝ} {x : Euc n}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    pderiv i (pderiv j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single j 1))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single j 1)) x :=
    hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ) : Euc n) x)
  rw [pderiv, show pderiv j f = fun y => fderiv ℝ f y (Pi.single j 1) from rfl, h1.fderiv]
  simp

private lemma pderiv_comm {n : ℕ} (i j : Fin n) {f : Euc n → ℝ} {x : Euc n}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [pderiv_pderiv_eq_sndFDeriv i j hdiff, pderiv_pderiv_eq_sndFDeriv j i hdiff]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma hasDerivAt_update {n : ℕ} (x : Euc n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro k
  by_cases hk : k = i
  · subst hk
    simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' t
  · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const t (x k)

private lemma hasDerivAt_comp_update {n : ℕ} {f : Euc n → ℝ} {x : Euc n} (i : Fin n) (t : ℝ)
    (hf : DifferentiableAt ℝ f (Function.update x i t)) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s))
      (pderiv i f (Function.update x i t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

private lemma det_eq_sum_row_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, M r (σ r) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

private lemma adjugate_eq_sum_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    M.adjugate j i =
      ∑ σ : Equiv.Perm (Fin n),
        (if σ i = j then (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, M r (σ r) else 0) := by
  rw [Matrix.adjugate_apply, det_eq_sum_row_prod]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrow : (M.updateRow i (Pi.single j 1)) i (σ i) = if σ i = j then 1 else 0 := by
    simp [Matrix.updateRow_self, Pi.single_apply]
  have hrest : ∏ r ∈ Finset.univ.erase i, (M.updateRow i (Pi.single j 1)) r (σ r) =
      ∏ r ∈ Finset.univ.erase i, M r (σ r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
  rw [hrow, hrest]
  split_ifs <;> ring

private lemma hasDerivAt_det {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hA : ∀ r c, HasDerivAt (fun s => A s r c) (A' r c) t) :
    HasDerivAt (fun s => (A s).det)
      (∑ i : Fin n, ∑ j : Fin n, (A t).adjugate j i * A' i j) t := by
  have h1 : HasDerivAt
      (fun s => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, A s r (σ r))
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ i : Fin n, (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i)) t := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hprod := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun r s => A s r (σ r)) (f' := fun r => A' r (σ r)) (fun r _ => hA r (σ r))
    have hprod' : HasDerivAt (fun s => ∏ r : Fin n, A s r (σ r))
        (∑ i : Fin n, (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i)) t := by
      have hfun : (∏ r : Fin n, fun s => A s r (σ r)) = fun s => ∏ r : Fin n, A s r (σ r) := by
        funext s; simp [Finset.prod_apply]
      rw [hfun] at hprod
      exact hprod.congr_deriv (Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul])
    exact hprod'.const_mul (Equiv.Perm.sign σ : ℝ)
  have heq : (fun s => (A s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, A s r (σ r) := by
    funext s; exact det_eq_sum_row_prod (A s)
  rw [heq]
  convert h1 using 1
  calc
    ∑ i : Fin n, ∑ j : Fin n, (A t).adjugate j i * A' i j
      = ∑ i : Fin n, ∑ j : Fin n,
          (∑ σ : Equiv.Perm (Fin n),
            (if σ i = j then (Equiv.Perm.sign σ : ℝ) *
              (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i j else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [adjugate_eq_sum_perm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ∑ j : Fin n,
            (if σ i = j then (Equiv.Perm.sign σ : ℝ) *
              (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
        simp
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ i : Fin n, (∏ r ∈ Finset.univ.erase i, A t r (σ r)) * A' i (σ i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

private lemma contDiff_jac_entry {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ 2 F) (r c : Fin n) :
    ContDiff ℝ 1 (fun y => jac F y r c) :=
  contDiff_pderiv_of_two c ((contDiff_apply ℝ ℝ r).comp hF)

private lemma contDiff_finset_prod {n : ℕ} {ι : Type*} {m : WithTop ℕ∞} (s : Finset ι)
    (f : ι → Euc n → ℝ) (hf : ∀ a ∈ s, ContDiff ℝ m (f a)) :
    ContDiff ℝ m (fun y => ∏ a ∈ s, f a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = fun y => f a y * ∏ b ∈ s, f b y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma contDiff_adjugate_entry {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ 2 F)
    (j i : Fin n) :
    ContDiff ℝ 1 (fun y => (jac F y).adjugate j i) := by
  have heq : (fun y => (jac F y).adjugate j i) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        if σ i = j then (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jac F y r (σ r)
        else 0 := by
    funext y; exact adjugate_eq_sum_perm (jac F y) j i
  rw [heq]
  refine ContDiff.sum fun σ _ => ?_
  split_ifs
  · exact contDiff_const.mul (contDiff_finset_prod _ _ fun r _ => contDiff_jac_entry hF r (σ r))
  · exact contDiff_const

private lemma piola_identity {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ 2 F)
    (i : Fin n) (x : Euc n) :
    ∑ j : Fin n, pderiv j (fun y => (jac F y).adjugate j i) x = 0 := by
  have hdiff_jac : ∀ r c, DifferentiableAt ℝ (fun y => jac F y r c) x := fun r c =>
    (contDiff_jac_entry hF r c).differentiable (by simp) x
  have hstep1 : ∀ j : Fin n,
      pderiv j (fun y => (jac F y).adjugate j i) x =
        ∑ σ : Equiv.Perm (Fin n),
          if σ i = j then
            (Equiv.Perm.sign σ : ℝ) *
              ∑ s ∈ Finset.univ.erase i,
                (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
                  pderiv j (fun y => jac F y s (σ s)) x
          else 0 := by
    intro j
    have heq : (fun y => (jac F y).adjugate j i) =
        fun y => ∑ σ : Equiv.Perm (Fin n),
          if σ i = j then (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jac F y r (σ r)
          else 0 := by
      funext y; exact adjugate_eq_sum_perm (jac F y) j i
    rw [heq, pderiv_sum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs
      · rw [pderiv_const_mul _ _ (differentiableAt_finset_prod _ _ fun r _ => hdiff_jac r (σ r))]
        rw [pderiv_prod _ _ _ (fun r _ => hdiff_jac r (σ r))]
      · exact pderiv_const j 0 x
    · intro σ _
      split_ifs
      · exact (differentiableAt_finset_prod _ _ fun r _ => hdiff_jac r (σ r)).const_mul _
      · exact differentiableAt_const 0
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hcollapse :
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        if σ i = j then
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
                pderiv j (fun y => jac F y s (σ s)) x
        else 0) =
      ∑ s ∈ Finset.univ.erase i, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
            pderiv (σ i) (fun y => jac F y s (σ s)) x := by
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        (∑ j : Fin n, if σ i = j then
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
                pderiv j (fun y => jac F y s (σ s)) x
        else 0) =
        ∑ s ∈ Finset.univ.erase i,
          (Equiv.Perm.sign σ : ℝ) *
            (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
              pderiv (σ i) (fun y => jac F y s (σ s)) x := by
      intro σ
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hcollapse]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsi : s ≠ i := Finset.ne_of_mem_erase hs
  let g : Equiv.Perm (Fin n) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      (∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r)) *
        pderiv (σ i) (fun y => jac F y s (σ s)) x
  change ∑ σ : Equiv.Perm (Fin n), g σ = 0
  have hneg : ∀ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap i s) = -g σ := by
    intro σ
    dsimp only [g]
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap i s) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hsi.symm]
      simp
    have hprod : ∏ r ∈ (Finset.univ.erase i).erase s, jac F x r ((σ * Equiv.swap i s) r) =
        ∏ r ∈ (Finset.univ.erase i).erase s, jac F x r (σ r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hri hrs]
    have hcomm : pderiv ((σ * Equiv.swap i s) i)
        (fun y => jac F y s ((σ * Equiv.swap i s) s)) x =
        pderiv (σ i) (fun y => jac F y s (σ s)) x := by
      have hi1 : (σ * Equiv.swap i s) i = σ s := by simp [Equiv.Perm.mul_apply]
      have hs1 : (σ * Equiv.swap i s) s = σ i := by simp [Equiv.Perm.mul_apply]
      rw [hi1, hs1]
      have hFs : ContDiffAt ℝ 2 (fun y => F y s) x :=
        ((contDiff_apply ℝ ℝ s).comp hF).contDiffAt
      exact pderiv_comm (σ s) (σ i) hFs
    rw [hsign, hprod, hcomm]
    ring
  have hbij : ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap i s) =
      ∑ σ : Equiv.Perm (Fin n), g σ :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i s)) _ _ (fun _ => rfl)
  have h2 : ∑ σ : Equiv.Perm (Fin n), g σ = -(∑ σ : Equiv.Perm (Fin n), g σ) := by
    calc ∑ σ : Equiv.Perm (Fin n), g σ
        = ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap i s) := hbij.symm
      _ = ∑ σ : Equiv.Perm (Fin n), -g σ := Finset.sum_congr rfl fun σ _ => hneg σ
      _ = -(∑ σ : Equiv.Perm (Fin n), g σ) := by simp [Finset.sum_neg_distrib]
  linarith

private lemma pderiv_congr_nhds {n : ℕ} (i : Fin n) {f g : Euc n → ℝ} {x : Euc n}
    (h : f =ᶠ[𝓝 x] g) : pderiv i f x = pderiv i g x := by
  simp only [pderiv, h.fderiv_eq]

private lemma hasCompactSupport_pderiv {n : ℕ} (i : Fin n) {g : Euc n → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (pderiv i g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg fun x hx => ?_
  by_contra hnot
  apply hx
  have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hzero : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(tsupport g)ᶜ, hopen.mem_nhds hnot, fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
  rw [pderiv_congr_nhds i hzero, pderiv_const]

private lemma integral_pderiv_eq_zero {n : ℕ} (i : Fin n) {g : Euc n → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    ∫ x : Euc n, pderiv i g x = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpd_cont : Continuous (pderiv i g) :=
      ((hg_diff.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous
    have hpd_supp : HasCompactSupport (pderiv i g) := hasCompactSupport_pderiv i hg_supp
    have hpd_int : Integrable (pderiv i g) volume :=
      hpd_cont.integrable_of_hasCompactSupport hpd_supp
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
    have hcomp_eq : ∫ x : Euc (m + 1), pderiv i g x =
        ∫ p : ℝ × Euc m, pderiv i g (e.symm p) :=
      (hmp_symm.integral_comp' (pderiv i g)).symm
    have hcomp_int : Integrable (fun p : ℝ × Euc m => pderiv i g (e.symm p)) volume :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpd_int
    rw [hcomp_eq]
    change ∫ p : ℝ × Euc m, pderiv i g (e.symm p) ∂(volume.prod volume) = 0
    rw [MeasureTheory.integral_prod_symm _ hcomp_int]
    obtain ⟨M, hM_sub⟩ := hg_supp.isBounded.subset_ball (0 : Euc (m + 1))
    let R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hR_sub : tsupport g ⊆ Metric.ball (0 : Euc (m + 1)) R :=
      hM_sub.trans (Metric.ball_subset_ball (le_max_left M 1))
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    let h : ℝ → ℝ := fun t => g (i.insertNth t y)
    have hins : ∀ t : ℝ, e.symm (t, y) = i.insertNth t y := fun _ => rfl
    have hupd : ∀ t : ℝ, Function.update (e.symm (0, y)) i t = e.symm (t, y) := by
      intro t
      ext k
      change Function.update (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) i t k =
        i.insertNth (α := fun _ => ℝ) t y k
      refine i.succAboveCases ?_ ?_ k
      · simp
      · intro j; simp
    have hderiv : ∀ t : ℝ, HasDerivAt h (pderiv i g (e.symm (t, y))) t := by
      intro t
      have h1 := hasDerivAt_comp_update (f := g) (x := e.symm (0, y)) i t
        (hg_diff.differentiable (by simp) _)
      rw [hupd t] at h1
      have hfun : (fun s : ℝ => g (Function.update (e.symm (0, y)) i s)) = h := by
        funext s; simp [h, hins]
      rwa [hfun] at h1
    have houtside : ∀ t : ℝ, t ∉ Set.Ioc (-R) R →
        h t = 0 ∧ pderiv i g (e.symm (t, y)) = 0 := by
      intro t ht
      have hge : R ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hlt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnot_ball : e.symm (t, y) ∉ Metric.ball (0 : Euc (m + 1)) R := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hle : ‖(e.symm (t, y)) i‖ ≤ ‖e.symm (t, y)‖ := norm_le_pi_norm (e.symm (t, y)) i
        have hval : (e.symm (t, y)) i = t := by simp [hins]
        rw [hval, Real.norm_eq_abs] at hle
        exact le_trans hge hle
      have hnot_supp : e.symm (t, y) ∉ tsupport g := fun hmem => hnot_ball (hR_sub hmem)
      have hg0 : h t = 0 := by
        change g (e.symm (t, y)) = 0
        exact image_eq_zero_of_notMem_tsupport hnot_supp
      have hp0 : pderiv i g (e.symm (t, y)) = 0 := by
        have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
        have hzero : g =ᶠ[𝓝 (e.symm (t, y))] (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport g)ᶜ, hopen.mem_nhds hnot_supp,
              fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        rw [pderiv_congr_nhds i hzero, pderiv_const]
      exact ⟨hg0, hp0⟩
    have hcont_d : Continuous (deriv h) := by
      have heq : deriv h = fun t => pderiv i g (e.symm (t, y)) := by
        funext t; exact (hderiv t).deriv
      rw [heq]
      refine hpd_cont.comp ?_
      rw [continuous_pi_iff]
      intro k
      refine i.succAboveCases ?_ ?_ k
      · have hci : (fun a : ℝ => e.symm (a, y) i) = id := funext fun a => by simp [hins]
        rw [hci]; exact continuous_id
      · intro j
        have hcj : (fun a : ℝ => e.symm (a, y) (i.succAbove j)) = fun _ => y j :=
          funext fun a => by simp [hins]
        rw [hcj]; exact continuous_const
    have heq_f : (fun t : ℝ => pderiv i g (e.symm (t, y))) = deriv h := by
      funext t; rw [(hderiv t).deriv]
    change ∫ t : ℝ, pderiv i g (e.symm (t, y)) = 0
    rw [heq_f]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R)
      (fun t ht => by rw [(hderiv t).deriv]; exact (houtside t ht).2)]
    rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hderiv t).differentiableAt)
      (hcont_d.intervalIntegrable (-R) R)]
    have hR0 : h R = 0 := by
      have hnot_ball : e.symm (R, y) ∉ Metric.ball (0 : Euc (m + 1)) R := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have hle : ‖(e.symm (R, y)) i‖ ≤ ‖e.symm (R, y)‖ := norm_le_pi_norm (e.symm (R, y)) i
        have hval : (e.symm (R, y)) i = R := by simp [hins]
        rw [hval, Real.norm_eq_abs, abs_of_pos hR_pos] at hle
        exact hle
      change g (e.symm (R, y)) = 0
      exact image_eq_zero_of_notMem_tsupport fun hmem => hnot_ball (hR_sub hmem)
    have hnegR0 : h (-R) = 0 := (houtside (-R) (by simp)).1
    rw [hR0, hnegR0, sub_self]

/- Section 2: Cube bumps, smooth cutoffs, and Stone-Weierstrass smooth approximation -/

private def bump1d (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) : ContDiffBump (0 : ℝ) where
  rIn := rIn
  rOut := rOut
  rIn_pos := h1
  rIn_lt_rOut := h2

private def cubeBump {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut)
    (x : Euc n) : ℝ :=
  ∏ i : Fin n, bump1d rIn rOut h1 h2 (x i - c i)

private lemma contDiff_cubeBump {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) :
    ContDiff ℝ ∞ (cubeBump c rIn rOut h1 h2) := by
  refine contDiff_finset_prod Finset.univ _ fun i _ => ?_
  exact ((bump1d rIn rOut h1 h2).contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_apply ℝ ℝ i).sub contDiff_const)

private lemma cubeBump_nonneg {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut)
    (x : Euc n) : 0 ≤ cubeBump c rIn rOut h1 h2 x :=
  Finset.prod_nonneg fun _ _ => (bump1d rIn rOut h1 h2).nonneg

private lemma cubeBump_le_one {n : ℕ} (c : Euc n) (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut)
    (x : Euc n) : cubeBump c rIn rOut h1 h2 x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (bump1d rIn rOut h1 h2).nonneg)
    (fun _ _ => (bump1d rIn rOut h1 h2).le_one)

private lemma cubeBump_eq_one_of_mem_closedBall {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) {x : Euc n} (hx : x ∈ Metric.closedBall c rIn) :
    cubeBump c rIn rOut h1 h2 x = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  refine (bump1d rIn rOut h1 h2).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hle : dist (x i) (c i) ≤ dist x c := dist_le_pi_dist x c i
  rw [Real.dist_eq] at hle
  exact le_trans hle (Metric.mem_closedBall.mp hx)

private lemma cubeBump_eq_zero_of_notMem_ball {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) {x : Euc n} (hx : x ∉ Metric.ball c rOut) :
    cubeBump c rIn rOut h1 h2 x = 0 := by
  have hrOut : 0 < rOut := lt_trans h1 h2
  rw [Metric.mem_ball, dist_pi_lt_iff hrOut, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine (bump1d rIn rOut h1 h2).zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs]
  rw [Real.dist_eq] at hi
  exact le_of_not_gt hi

private lemma tsupport_cubeBump_subset {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    tsupport (cubeBump c rIn rOut h1 h2) ⊆ Metric.closedBall c rOut := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  by_contra hnot
  have hnot_ball : x ∉ Metric.ball c rOut := fun h => hnot (Metric.ball_subset_closedBall h)
  exact hx (cubeBump_eq_zero_of_notMem_ball c rIn rOut h1 h2 hnot_ball)

private lemma hasCompactSupport_cubeBump {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    HasCompactSupport (cubeBump c rIn rOut h1 h2) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c rOut)
    ((subset_tsupport _).trans (tsupport_cubeBump_subset c rIn rOut h1 h2))

private lemma integral_cubeBump_pos {n : ℕ} (c : Euc n) (rIn rOut : ℝ)
    (h1 : 0 < rIn) (h2 : rIn < rOut) :
    0 < ∫ x : Euc n, cubeBump c rIn rOut h1 h2 x := by
  have heq : ∫ x : Euc n, cubeBump c rIn rOut h1 h2 x =
      ∏ i : Fin n, ∫ t : ℝ, bump1d rIn rOut h1 h2 (t - c i) :=
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (i : Fin n) (t : ℝ) => (bump1d rIn rOut h1 h2) (t - c i))
      (μ := fun _ : Fin n => (volume : Measure ℝ))
  rw [heq]
  refine Finset.prod_pos fun i _ => ?_
  have hsub : ∫ t : ℝ, bump1d rIn rOut h1 h2 (t - c i) = ∫ t : ℝ, bump1d rIn rOut h1 h2 t :=
    MeasureTheory.integral_sub_right_eq_self (fun t => bump1d rIn rOut h1 h2 t) (c i)
  rw [hsub]
  have hint : Integrable (fun t : ℝ => bump1d rIn rOut h1 h2 t) volume :=
    (bump1d rIn rOut h1 h2).continuous.integrable_of_hasCompactSupport
      (bump1d rIn rOut h1 h2).hasCompactSupport
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun _ => (bump1d rIn rOut h1 h2).nonneg) hint]
  rw [(bump1d rIn rOut h1 h2).support_eq]
  exact Metric.measure_ball_pos volume 0 (lt_trans h1 h2)

private def stdBump (n : ℕ) (x : Euc n) : ℝ :=
  (∫ y : Euc n, cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num) y)⁻¹ *
    cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num) x

private lemma stdBump_contDiff (n : ℕ) : ContDiff ℝ ∞ (stdBump n) :=
  contDiff_const.mul (contDiff_cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num))

private lemma stdBump_nonneg (n : ℕ) (x : Euc n) : 0 ≤ stdBump n x :=
  mul_nonneg
    (inv_nonneg.mpr (integral_cubeBump_pos (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)).le)
    (cubeBump_nonneg _ _ _ _ _ x)

private lemma stdBump_tsupport_subset (n : ℕ) : tsupport (stdBump n) ⊆ Metric.ball (0 : Euc n) 1 := by
  calc tsupport (stdBump n)
      ⊆ tsupport (cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)) :=
        tsupport_mul_subset_right
    _ ⊆ Metric.closedBall (0 : Euc n) (1 / 2) :=
        tsupport_cubeBump_subset (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    _ ⊆ Metric.ball (0 : Euc n) 1 := Metric.closedBall_subset_ball (by norm_num)

private lemma stdBump_hasCompactSupport (n : ℕ) : HasCompactSupport (stdBump n) :=
  (hasCompactSupport_cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)).mul_left

private lemma stdBump_integral (n : ℕ) : ∫ x : Euc n, stdBump n x = 1 := by
  unfold stdBump
  rw [MeasureTheory.integral_const_mul,
    inv_mul_cancel₀ (integral_cubeBump_pos (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)).ne']

private lemma exists_smooth_cutoff {n : ℕ} {K V : Set (Euc n)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : Euc n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ V ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ V := by
    intro x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hV x (hKV hx)
    refine ⟨δ / 3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hrad
  have hcover' : K ⊆ ⋃ p : K, Metric.ball p.1 (r p.1 p.2) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p.1 p.2))
    (fun _ => Metric.isOpen_ball) hcover'
  let b : K → Euc n → ℝ := fun p =>
    cubeBump p.1 (r p.1 p.2) (2 * r p.1 p.2) (hr_pos p.1 p.2) (by linarith [hr_pos p.1 p.2])
  let χ : Euc n → ℝ := fun z => 1 - ∏ p ∈ s, (1 - b p z)
  have hcompact_U : IsCompact (⋃ p ∈ s, Metric.closedBall p.1 (2 * r p.1 p.2)) :=
    s.isCompact_biUnion fun p _ => isCompact_closedBall _ _
  have hsupp_sub : Function.support χ ⊆ ⋃ p ∈ s, Metric.closedBall p.1 (2 * r p.1 p.2) := by
    intro z hz
    by_contra hnot
    have hprod1 : ∏ p ∈ s, (1 - b p z) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hznot : z ∉ Metric.closedBall p.1 (2 * r p.1 p.2) := fun hm =>
        hnot (Set.mem_biUnion hp hm)
      have hb0 : b p z = 0 := cubeBump_eq_zero_of_notMem_ball _ _ _ _ _
        (fun hm => hznot (Metric.ball_subset_closedBall hm))
      rw [hb0, sub_zero]
    exact hz (by simp [χ, hprod1])
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_finset_prod s _ fun p _ =>
      contDiff_const.sub (contDiff_cubeBump _ _ _ _ _))
  · exact HasCompactSupport.of_support_subset_isCompact hcompact_U hsupp_sub
  · exact (closure_minimal hsupp_sub hcompact_U.isClosed).trans
      (Set.iUnion₂_subset fun p _ => hr_sub p.1 p.2)
  · intro z
    have h0 : 0 ≤ ∏ p ∈ s, (1 - b p z) :=
      Finset.prod_nonneg fun p _ => sub_nonneg.mpr (cubeBump_le_one _ _ _ _ _ z)
    have h1 : ∏ p ∈ s, (1 - b p z) ≤ 1 := by
      refine Finset.prod_le_one (fun p _ => sub_nonneg.mpr (cubeBump_le_one _ _ _ _ _ z)) fun p _ => ?_
      have hbn : 0 ≤ b p z := cubeBump_nonneg _ _ _ _ _ z
      linarith
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  · intro x hx
    have hmem := hs hx
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hball⟩ := hmem
    have hb1 : b p x = 1 :=
      cubeBump_eq_one_of_mem_closedBall _ _ _ _ _ (Metric.ball_subset_closedBall hball)
    have hprod0 : ∏ q ∈ s, (1 - b q x) = 0 :=
      Finset.prod_eq_zero hp (by rw [hb1, sub_self])
    simp [χ, hprod0]

private lemma exists_contDiff_approx_real {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K)
    {h : Euc n → ℝ} (hh : ContinuousOn h K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Euc n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, |F x - h x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {g : C(K, ℝ) | ∃ F : Euc n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : K, F x.1 = g x}
      mul_mem' := fun ⟨F₁, hF₁, eq₁⟩ ⟨F₂, hF₂, eq₂⟩ =>
        ⟨fun z => F₁ z * F₂ z, hF₁.mul hF₂, fun x => by simp [eq₁ x, eq₂ x]⟩
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := fun ⟨F₁, hF₁, eq₁⟩ ⟨F₂, hF₂, eq₂⟩ =>
        ⟨fun z => F₁ z + F₂ z, hF₁.add hF₂, fun x => by simp [eq₁ x, eq₂ x]⟩
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun c => ⟨fun _ => c, contDiff_const, fun _ => rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    let gi : C(K, ℝ) := ⟨fun z : K => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ⟨fun z => z i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩, rfl⟩, hi⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let hK_map : C(K, ℝ) := ⟨fun x : K => h x.1, continuousOn_iff_continuous_domRestrict.mp hh⟩
  have hmem : hK_map ∈ closure (A : Set C(K, ℝ)) := by
    have : hK_map ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨F, hF, hFeq⟩ := hgA
  refine ⟨F, hF, fun x hx => ?_⟩
  have hle : dist (g ⟨x, hx⟩) (hK_map ⟨x, hx⟩) ≤ dist g hK_map :=
    ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K)
  rw [dist_comm] at hdist
  have hlt : dist (g ⟨x, hx⟩) (hK_map ⟨x, hx⟩) < ε := lt_of_le_of_lt hle hdist
  change |F x - h x| < ε
  rw [Real.dist_eq, ← hFeq ⟨x, hx⟩] at hlt
  exact hlt

private lemma exists_contDiff_approx {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K)
    {f : Euc n → Euc n} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ f_tilde : Euc n → Euc n, ContDiff ℝ ∞ f_tilde ∧ ∀ x ∈ K, ‖f_tilde x - f x‖ < ε := by
  have hcoord : ∀ i : Fin n, ∃ F : Euc n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, |F x - f x i| < ε :=
    fun i => exists_contDiff_approx_real hK ((continuous_apply i).comp_continuousOn hf) hε
  choose F hF_cd hF_dist using hcoord
  refine ⟨fun x i => F i x, contDiff_pi.mpr hF_cd, fun x hx => ?_⟩
  rw [← dist_eq_norm, dist_pi_lt_iff hε]
  intro i
  simpa [Real.dist_eq] using hF_dist i x hx

private lemma contDiff_cutoff_ball {n : ℕ} {m : WithTop ℕ∞} {h : Euc n → ℝ} {x₀ : Euc n} {ρ r : ℝ}
    (hρr : ρ < r) (hh : ContDiff ℝ m h)
    (hzero : ∀ x ∈ Metric.ball x₀ r, x ∉ Metric.closedBall x₀ ρ → h x = 0) :
    let h_cut : Euc n → ℝ := Set.indicator (Metric.ball x₀ r) h
    ContDiff ℝ m h_cut ∧
      HasCompactSupport h_cut ∧
      tsupport h_cut ⊆ Metric.closedBall x₀ ρ ∧
      (∀ i x, pderiv i h_cut x = Set.indicator (Metric.ball x₀ r) (pderiv i h) x) := by
  intro h_cut
  have hsupp_sub : Function.support h_cut ⊆ Metric.closedBall x₀ ρ := by
    intro x hx
    by_contra hnot
    apply hx
    by_cases hb : x ∈ Metric.ball x₀ r
    · simp only [h_cut, Set.indicator_of_mem hb]
      exact hzero x hb hnot
    · simp only [h_cut, Set.indicator_of_notMem hb]
  have htsupp : tsupport h_cut ⊆ Metric.closedBall x₀ ρ :=
    closure_minimal hsupp_sub Metric.isClosed_closedBall
  have hcs : HasCompactSupport h_cut :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ) hsupp_sub
  have hev_ball : ∀ x ∈ Metric.ball x₀ r, h_cut =ᶠ[𝓝 x] h := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball x₀ r, Metric.isOpen_ball.mem_nhds hx, fun y hy => Set.indicator_of_mem hy h⟩
  have hev_out : ∀ x ∉ Metric.closedBall x₀ ρ, h_cut =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(Metric.closedBall x₀ ρ)ᶜ, Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx,
        fun y hy => by
          by_contra hne
          exact hy (hsupp_sub hne)⟩
  have hcd : ContDiff ℝ m h_cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball x₀ r
    · exact hh.contDiffAt.congr_of_eventuallyEq (hev_ball x hx)
    · have hnot : x ∉ Metric.closedBall x₀ ρ := fun hm =>
        hx (Metric.closedBall_subset_ball hρr hm)
      exact contDiffAt_const.congr_of_eventuallyEq (hev_out x hnot)
  have hpd : ∀ i x, pderiv i h_cut x = Set.indicator (Metric.ball x₀ r) (pderiv i h) x := by
    intro i x
    by_cases hx : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hx]
      exact pderiv_congr_nhds i (hev_ball x hx)
    · rw [Set.indicator_of_notMem hx]
      have hnot : x ∉ Metric.closedBall x₀ ρ := fun hm =>
        hx (Metric.closedBall_subset_ball hρr hm)
      rw [pderiv_congr_nhds i (hev_out x hnot), pderiv_const]
  exact ⟨hcd, hcs, htsupp, hpd⟩

/- Section 3: Smooth linear homotopy invariance, affine bump scaling, and Fubini convolution -/

private lemma contDiff_det_jac {n : ℕ} {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => (jac F x).det) := by
  have heq : (fun x => (jac F x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, jac F x r (σ r) := by
    funext x; exact det_eq_sum_row_prod (jac F x)
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_finset_prod Finset.univ _ fun r _ => ?_
  exact contDiff_pderiv_infty (σ r) ((contDiff_apply ℝ ℝ r).comp hF)

private lemma det_fderiv_eq_det_jac {n : ℕ} {F : Euc n → Euc n} {x : Euc n}
    (hF : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).det = (jac F x).det := by
  change LinearMap.det (fderiv ℝ F x : Euc n →ₗ[ℝ] Euc n) = (jac F x).det
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply]
  exact fderiv_comp_single_apply hF j i

private lemma affine_lin_homotopy_jac {n : ℕ} {F₀ F₁ : Euc n → Euc n}
    (hF₀ : Differentiable ℝ F₀) (hF₁ : Differentiable ℝ F₁) (t : ℝ) (x : Euc n) :
    jac (fun y => (1 - t) • F₀ y + t • F₁ y) x = (1 - t) • jac F₀ x + t • jac F₁ x := by
  ext i j
  simp only [jac, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : DifferentiableAt ℝ (fun y : Euc n => (1 - t) * F₀ y i) x :=
    (differentiableAt_pi_apply (hF₀ x) i).const_mul _
  have h2 : DifferentiableAt ℝ (fun y : Euc n => t * F₁ y i) x :=
    (differentiableAt_pi_apply (hF₁ x) i).const_mul _
  change pderiv j (fun y : Euc n => (1 - t) * F₀ y i + t * F₁ y i) x = _
  rw [pderiv_add j h1 h2, pderiv_const_mul j _ (differentiableAt_pi_apply (hF₀ x) i),
    pderiv_const_mul j _ (differentiableAt_pi_apply (hF₁ x) i)]

private lemma sum_pderiv_lin_homotopy_vec {n : ℕ} {F₀ F₁ : Euc n → Euc n}
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {φ : Euc n → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) (x : Euc n) :
    let H : ℝ → Euc n → Euc n := fun s y => (1 - s) • F₀ y + s • F₁ y
    HasDerivAt (fun s => φ (H s x) * (jac (H s) x).det)
      (∑ j : Fin n, pderiv j (fun y =>
        φ (H t y) * ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x) t := by
  intro H
  have hF₀d : Differentiable ℝ F₀ := hF₀.differentiable (by simp)
  have hF₁d : Differentiable ℝ F₁ := hF₁.differentiable (by simp)
  have hHt : ContDiff ℝ 2 (H t) := (hF₀.const_smul (1 - t)).add (hF₁.const_smul t)
  have hHtdiff : DifferentiableAt ℝ (H t) x := hHt.differentiable (by simp) x
  have hH_t_deriv : HasDerivAt (fun s => H s x) (F₁ x - F₀ x) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • F₀ x) ((-1 : ℝ) • F₀ x) t :=
      ((hasDerivAt_id' t).const_sub 1).smul_const (F₀ x)
    have h2 : HasDerivAt (fun s : ℝ => s • F₁ x) ((1 : ℝ) • F₁ x) t :=
      (hasDerivAt_id' t).smul_const (F₁ x)
    exact (h1.add h2).congr_deriv (by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
  have hφ_deriv : HasDerivAt (fun s => φ (H s x))
      (∑ i : Fin n, pderiv i φ (H t x) * (F₁ x i - F₀ x i)) t := by
    have h : HasDerivAt (fun s => φ (H s x)) (fderiv ℝ φ (H t x) (F₁ x - F₀ x)) t :=
      (hφ (H t x)).hasFDerivAt.comp_hasDerivAt t hH_t_deriv
    refine h.congr_deriv ?_
    rw [fderiv_apply_eq_sum_pderiv]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  have hjac_deriv : ∀ r c, HasDerivAt (fun s => jac (H s) x r c)
      (pderiv c (fun y => F₁ y r - F₀ y r) x) t := by
    intro r c
    have heq : (fun s => jac (H s) x r c) =
        fun s => (1 - s) * jac F₀ x r c + s * jac F₁ x r c := by
      funext s; rw [affine_lin_homotopy_jac hF₀d hF₁d s x]; simp
    rw [heq]
    refine ((((hasDerivAt_id' t).const_sub 1).mul_const _).add
      ((hasDerivAt_id' t).mul_const _)).congr_deriv ?_
    rw [pderiv_sub c (differentiableAt_pi_apply (hF₁d x) r) (differentiableAt_pi_apply (hF₀d x) r)]
    simp only [jac]; ring
  have hdet_deriv : HasDerivAt (fun s => (jac (H s) x).det)
      (∑ i : Fin n, ∑ j : Fin n, (jac (H t) x).adjugate j i *
        pderiv j (fun y => F₁ y i - F₀ y i) x) t :=
    hasDerivAt_det hjac_deriv
  refine (hφ_deriv.mul hdet_deriv).congr_deriv ?_
  have hadj_diff : ∀ j i, DifferentiableAt ℝ (fun y => (jac (H t) y).adjugate j i) x := fun j i =>
    (contDiff_adjugate_entry hHt j i).differentiable (by simp) x
  have hdiff_sub : ∀ i, DifferentiableAt ℝ (fun y => F₁ y i - F₀ y i) x := fun i =>
    (differentiableAt_pi_apply (hF₁d x) i).sub (differentiableAt_pi_apply (hF₀d x) i)
  have hφH_diff : DifferentiableAt ℝ (fun y => φ (H t y)) x := (hφ (H t x)).comp x hHtdiff
  have hsum_diff : ∀ j, DifferentiableAt ℝ
      (fun y => ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x := fun j =>
    DifferentiableAt.fun_sum fun i _ => (hadj_diff j i).fun_mul (hdiff_sub i)
  have hexpand : ∀ j : Fin n,
      pderiv j (fun y => φ (H t y) * ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x =
        (∑ k : Fin n, pderiv k φ (H t x) * jac (H t) x k j) *
          (∑ i : Fin n, (jac (H t) x).adjugate j i * (F₁ x i - F₀ x i)) +
        φ (H t x) * ∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i) +
        φ (H t x) * ∑ i : Fin n, (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x := by
    intro j
    rw [pderiv_mul j hφH_diff (hsum_diff j), pderiv_comp j (hφ (H t x)) hHtdiff,
      pderiv_sum _ _ (fun i y => (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i))
        (fun i _ => (hadj_diff j i).fun_mul (hdiff_sub i))]
    have hinner : ∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)) x =
        (∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i)) +
        (∑ i : Fin n, (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => pderiv_mul j (hadj_diff j i) (hdiff_sub i)
    rw [hinner]; ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hterm2 : ∑ j : Fin n,
      φ (H t x) * ∑ i : Fin n, pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∑ i : Fin n, ∑ j : Fin n,
        pderiv j (fun y => (jac (H t) y).adjugate j i) x * (F₁ x i - F₀ x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, piola_identity hHt i x, zero_mul]
    rw [h0, mul_zero]
  have hterm1 :
      ∑ j : Fin n, (∑ k : Fin n, pderiv k φ (H t x) * jac (H t) x k j) *
        (∑ i : Fin n, (jac (H t) x).adjugate j i * (F₁ x i - F₀ x i)) =
      (∑ i : Fin n, pderiv i φ (H t x) * (F₁ x i - F₀ x i)) * (jac (H t) x).det := by
    calc ∑ j : Fin n, (∑ k : Fin n, pderiv k φ (H t x) * jac (H t) x k j) *
            (∑ i : Fin n, (jac (H t) x).adjugate j i * (F₁ x i - F₀ x i))
        = ∑ i : Fin n, ∑ k : Fin n, pderiv k φ (H t x) * (F₁ x i - F₀ x i) *
            (∑ j : Fin n, jac (H t) x k j * (jac (H t) x).adjugate j i) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ k : Fin n, pderiv k φ (H t x) * (F₁ x i - F₀ x i) *
            (if k = i then (jac (H t) x).det else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          have hma : (jac (H t) x * (jac (H t) x).adjugate) k i =
              if k = i then (jac (H t) x).det else 0 := by
            rw [Matrix.mul_adjugate]; simp [Matrix.one_apply]
          rw [← Matrix.mul_apply, hma]
      _ = (∑ i : Fin n, pderiv i φ (H t x) * (F₁ x i - F₀ x i)) * (jac (H t) x).det := by
          simp [Finset.sum_mul]
  have hterm3 :
      ∑ j : Fin n, φ (H t x) *
        ∑ i : Fin n, (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x =
      φ (H t x) * ∑ i : Fin n, ∑ j : Fin n,
        (jac (H t) x).adjugate j i * pderiv j (fun y => F₁ y i - F₀ y i) x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hterm1, hterm2, hterm3, add_zero]

private def approxDeg {n : ℕ} (r : ℝ) (F : Euc n → Euc n) (φ : Euc n → ℝ) : ℝ :=
  ∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) r) (fun z => φ (F z) * (jac F z).det) x

private lemma approxDeg_lin_homotopy_eq {n : ℕ} {r : ℝ} (hr : 0 < r)
    {F₀ F₁ : Euc n → Euc n} (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmiss : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.sphere (0 : Euc n) r,
      (1 - t) • F₀ x + t • F₁ x ∉ tsupport φ) :
    approxDeg r F₀ φ = approxDeg r F₁ φ := by
  let H : ℝ → Euc n → Euc n := fun t y => (1 - t) • F₀ y + t • F₁ y
  have hH_joint_cont : Continuous (fun p : ℝ × Euc n => H p.1 p.2) :=
    ((continuous_const.sub continuous_fst).smul (hF₀.continuous.comp continuous_snd)).add
      (continuous_fst.smul (hF₁.continuous.comp continuous_snd))
  let K_bdry : Set (ℝ × Euc n) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc n) r
  have hK_bdry_comp : IsCompact K_bdry := isCompact_Icc.prod (isCompact_sphere 0 r)
  let O_miss : Set (ℝ × Euc n) := (fun p => H p.1 p.2) ⁻¹' (tsupport φ)ᶜ
  have hO_miss_open : IsOpen O_miss := (isClosed_tsupport φ).isOpen_compl.preimage hH_joint_cont
  have hK_sub_O : K_bdry ⊆ O_miss := fun ⟨t, x⟩ ⟨ht, hx⟩ => hmiss t ht x hx
  have hδ_ex : ∃ δ > 0, δ < r ∧
      ∀ t ∈ Set.Icc (-δ) (1 + δ), ∀ x ∈ Metric.closedBall (0 : Euc n) r,
        x ∉ Metric.closedBall (0 : Euc n) (r - δ) → H t x ∉ tsupport φ := by
    have hrad : ∀ p ∈ K_bdry, ∃ δ > 0, Metric.ball p.1 δ ×ˢ Metric.ball p.2 δ ⊆ O_miss := by
      intro p hp
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hO_miss_open p (hK_sub_O hp)
      refine ⟨δ, hδ, fun q hq => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hq.1) (Metric.mem_ball.mp hq.2)
    choose δp hδp_pos hδp_sub using hrad
    have hcover : K_bdry ⊆ ⋃ p : K_bdry,
        Metric.ball p.1.1 (δp p.1 p.2 / 2) ×ˢ Metric.ball p.1.2 (δp p.1 p.2 / 2) := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩,
        ⟨Metric.mem_ball_self (by linarith [hδp_pos p hp]),
         Metric.mem_ball_self (by linarith [hδp_pos p hp])⟩⟩
    obtain ⟨s, hs⟩ := hK_bdry_comp.elim_finite_subcover
      (fun p : K_bdry => Metric.ball p.1.1 (δp p.1 p.2 / 2) ×ˢ Metric.ball p.1.2 (δp p.1 p.2 / 2))
      (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) hcover
    by_cases hne : s.Nonempty
    · let δ₀ : ℝ := s.inf' hne fun p => δp p.1 p.2 / 2
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun p _ => by linarith [hδp_pos p.1 p.2]
      let δ : ℝ := min (δ₀ / 2) (r / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨δ, hδ_pos, hδ_lt_r, fun t ht x hxB hxnot => ?_⟩
      let t' : ℝ := max 0 (min 1 t)
      have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hdt' : dist t t' ≤ δ := by
        rw [Real.dist_eq]
        have h1 : -δ ≤ t := ht.1
        have h2 : t ≤ 1 + δ := ht.2
        dsimp [t']
        by_cases hle0 : t ≤ 0
        · rw [min_eq_right (by linarith), max_eq_left hle0, sub_zero, abs_of_nonpos hle0]; linarith
        · by_cases hle1 : t ≤ 1
          · rw [min_eq_right hle1, max_eq_right (by linarith), sub_self, abs_zero]; linarith
          · rw [min_eq_left (by linarith), max_eq_right zero_le_one,
              abs_of_nonneg (by linarith)]; linarith
      have hdx_gt : r - δ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxnot
      have hdx_pos : 0 < ‖x‖ := by linarith
      have hdx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
      let x' : Euc n := (r / ‖x‖) • x
      have hx'_mem : x' ∈ Metric.sphere (0 : Euc n) r := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hdx_pos), div_mul_cancel₀ _ hdx_pos.ne']
      have hdx' : dist x x' < δ := by
        have heq : x - x' = (1 - r / ‖x‖) • x := by
          ext i; simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
        have hle1 : 1 ≤ r / ‖x‖ := (one_le_div hdx_pos).mpr hdx_le
        rw [abs_of_nonpos (by linarith)]
        have : -(1 - r / ‖x‖) * ‖x‖ = r - ‖x‖ := by field_simp [hdx_pos.ne']; ring
        rw [this]; linarith
      have hmem := hs (show (t', x') ∈ K_bdry from ⟨ht'_mem, hx'_mem⟩)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p, hp_s, ht'_b, hx'_b⟩ := hmem
      have hδ₀_le : δ₀ ≤ δp p.1 p.2 / 2 := Finset.inf'_le _ hp_s
      have ht_b : t ∈ Metric.ball p.1.1 (δp p.1 p.2) := by
        rw [Metric.mem_ball]
        have h1 := Metric.mem_ball.mp ht'_b
        linarith [dist_triangle t t' p.1.1]
      have hx_b : x ∈ Metric.ball p.1.2 (δp p.1 p.2) := by
        rw [Metric.mem_ball]
        have h1 := Metric.mem_ball.mp hx'_b
        linarith [dist_triangle x x' p.1.2]
      exact hδp_sub p.1 p.2 (show (t, x) ∈ Metric.ball p.1.1 (δp p.1 p.2) ×ˢ
        Metric.ball p.1.2 (δp p.1 p.2) from ⟨ht_b, hx_b⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨r / 2, by linarith, by linarith, fun t _ x hxB hxnot => ?_⟩
      have hdx_gt : r - r / 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxnot
      have hdx_pos : 0 < ‖x‖ := by linarith
      have hne_K : K_bdry.Nonempty := by
        refine ⟨(0, (r / ‖x‖) • x), ⟨⟨le_rfl, zero_le_one⟩, ?_⟩⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hdx_pos), div_mul_cancel₀ _ hdx_pos.ne']
      obtain ⟨p, hp⟩ := hne_K
      have hmem := hs hp
      simp [hne] at hmem
  obtain ⟨δ, hδ_pos, hδ_lt_r, hH_miss⟩ := hδ_ex
  let Φ_hom : ℝ → Euc n → ℝ := fun t y => φ (H t y) * (jac (H t) y).det
  let I : ℝ → ℝ := fun t => ∫ y : Euc n, Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom t) y
  have hF₀_c2 : ContDiff ℝ 2 F₀ := hF₀.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF₁_c2 : ContDiff ℝ 2 F₁ := hF₁.of_le (WithTop.coe_le_coe.mpr le_top)
  have hI_deriv : ∀ t₀ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt I 0 t₀ := by
    intro t₀ ht₀
    let s : Set ℝ := Metric.closedBall t₀ (δ / 2)
    have hs_nhds : s ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ (by linarith)
    have hs_sub : s ⊆ Set.Icc (-δ) (1 + δ) := by
      have ht₀_b : 0 ≤ t₀ ∧ t₀ ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht₀
      intro t ht
      have hdt : |t - t₀| ≤ δ / 2 := by simpa [s, Metric.mem_closedBall, Real.dist_eq] using ht
      have h1 := abs_le.mp hdt
      exact ⟨by linarith, by linarith⟩
    let V : ℝ → Fin n → Euc n → ℝ := fun t j y =>
      φ (H t y) * ∑ i : Fin n, (jac (H t) y).adjugate j i * (F₁ y i - F₀ y i)
    let F' : ℝ → Euc n → ℝ := fun t y =>
      Set.indicator (Metric.ball (0 : Euc n) r) (fun z => ∑ j : Fin n, pderiv j (V t j) z) y
    have hV_c1 : ∀ t : ℝ, ∀ j : Fin n, ContDiff ℝ 1 (V t j) := by
      intro t j
      have hHt_c2 : ContDiff ℝ 2 (H t) := (hF₀_c2.const_smul (1 - t)).add (hF₁_c2.const_smul t)
      refine ((hφ.of_le (by simp)).comp (hHt_c2.of_le (by simp))).mul ?_
      refine ContDiff.sum fun i _ => (contDiff_adjugate_entry hHt_c2 j i).mul ?_
      exact (((contDiff_apply ℝ ℝ i).comp hF₁).sub ((contDiff_apply ℝ ℝ i).comp hF₀)).of_le (by simp)
    have hΦ_hom_c1 : ∀ t : ℝ, ContDiff ℝ 1 (Φ_hom t) := by
      intro t
      have hHt_cd : ContDiff ℝ ∞ (H t) := (hF₀.const_smul (1 - t)).add (hF₁.const_smul t)
      exact ((hφ.comp hHt_cd).mul (contDiff_det_jac hHt_cd)).of_le (by simp)
    have hF_cut_prop : ∀ t ∈ s,
        ContDiff ℝ 1 (Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom t)) ∧
        HasCompactSupport (Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom t)) := by
      intro t ht
      obtain ⟨h1, h2, _, _⟩ := contDiff_cutoff_ball (ρ := r - δ) (r := r) (by linarith)
        (hΦ_hom_c1 t) (fun y hyb hynot => by
          have h0 : φ (H t y) = 0 := image_eq_zero_of_notMem_tsupport
            (hH_miss t (hs_sub ht) y (Metric.ball_subset_closedBall hyb) hynot)
          simp only [Φ_hom, h0, zero_mul])
      exact ⟨h1, h2⟩
    have hV_cut_prop : ∀ t ∈ s, ∀ j : Fin n,
        ContDiff ℝ 1 (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) ∧
        HasCompactSupport (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) ∧
        (∀ k y, pderiv k (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) y =
          Set.indicator (Metric.ball (0 : Euc n) r) (pderiv k (V t j)) y) := by
      intro t ht j
      obtain ⟨h1, h2, _, h4⟩ := contDiff_cutoff_ball (ρ := r - δ) (r := r) (by linarith)
        (hV_c1 t j) (fun y hyb hynot => by
          have h0 : φ (H t y) = 0 := image_eq_zero_of_notMem_tsupport
            (hH_miss t (hs_sub ht) y (Metric.ball_subset_closedBall hyb) hynot)
          simp only [V, h0, zero_mul])
      exact ⟨h1, h2, h4⟩
    have hF'_eq_sum : ∀ t ∈ s, ∀ y : Euc n,
        F' t y = ∑ j : Fin n, pderiv j (Set.indicator (Metric.ball (0 : Euc n) r) (V t j)) y := by
      intro t ht y
      by_cases hy : y ∈ Metric.ball (0 : Euc n) r
      · simp_rw [F', Set.indicator_of_mem hy, (hV_cut_prop t ht _).2.2 _ y, Set.indicator_of_mem hy]
      · simp_rw [F', Set.indicator_of_notMem hy, (hV_cut_prop t ht _).2.2 _ y,
          Set.indicator_of_notMem hy, Finset.sum_const_zero]
    let dΦ_joint : ℝ × Euc n → ℝ := fun p =>
      (∑ i : Fin n, pderiv i φ (H p.1 p.2) * (F₁ p.2 i - F₀ p.2 i)) * (jac (H p.1) p.2).det +
      φ (H p.1 p.2) * ∑ i : Fin n, ∑ j : Fin n,
        (jac (H p.1) p.2).adjugate j i * pderiv j (fun z => F₁ z i - F₀ z i) p.2
    have hjacH_joint_cont : ∀ r' c', Continuous (fun p : ℝ × Euc n => jac (H p.1) p.2 r' c') := by
      intro r' c'
      have heq : (fun p : ℝ × Euc n => jac (H p.1) p.2 r' c') =
          fun p => (1 - p.1) * jac F₀ p.2 r' c' + p.1 * jac F₁ p.2 r' c' := by
        funext p
        rw [affine_lin_homotopy_jac (hF₀.differentiable (by simp)) (hF₁.differentiable (by simp)) p.1 p.2]
        simp
      rw [heq]
      exact ((continuous_const.sub continuous_fst).mul
        ((contDiff_jac_entry hF₀_c2 r' c').continuous.comp continuous_snd)).add
        (continuous_fst.mul ((contDiff_jac_entry hF₁_c2 r' c').continuous.comp continuous_snd))
    have hdetH_joint_cont : Continuous (fun p : ℝ × Euc n => (jac (H p.1) p.2).det) := by
      have heq : (fun p : ℝ × Euc n => (jac (H p.1) p.2).det) =
          fun p => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ r' : Fin n, jac (H p.1) p.2 r' (σ r') := by
        funext p; exact det_eq_sum_row_prod (jac (H p.1) p.2)
      rw [heq]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (continuous_finsetProd _ fun r' _ => hjacH_joint_cont r' (σ r'))
    have hadjH_joint_cont : ∀ j i, Continuous (fun p : ℝ × Euc n => (jac (H p.1) p.2).adjugate j i) := by
      intro j i
      have heq : (fun p : ℝ × Euc n => (jac (H p.1) p.2).adjugate j i) =
          fun p => ∑ σ : Equiv.Perm (Fin n),
            if σ i = j then (Equiv.Perm.sign σ : ℝ) *
              ∏ r' ∈ Finset.univ.erase i, jac (H p.1) p.2 r' (σ r')
            else 0 := by
        funext p; exact adjugate_eq_sum_perm (jac (H p.1) p.2) j i
      rw [heq]
      refine continuous_finsetSum _ fun σ _ => ?_
      split_ifs
      · exact continuous_const.mul (continuous_finsetProd _ fun r' _ => hjacH_joint_cont r' (σ r'))
      · exact continuous_const
    have hdΦ_cont : Continuous dΦ_joint := by
      refine ((continuous_finsetSum _ fun i _ =>
        (((contDiff_pderiv_infty i hφ).continuous.comp hH_joint_cont).mul
          ((((continuous_apply i).comp hF₁.continuous).sub
            ((continuous_apply i).comp hF₀.continuous)).comp continuous_snd))).mul
        hdetH_joint_cont).add ?_
      refine (hφ.continuous.comp hH_joint_cont).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (hadjH_joint_cont j i).mul ?_)
      have hcd : ContDiff ℝ ∞ (fun z => F₁ z i - F₀ z i) :=
        ((contDiff_apply ℝ ℝ i).comp hF₁).sub ((contDiff_apply ℝ ℝ i).comp hF₀)
      exact (contDiff_pderiv_infty j hcd).continuous.comp continuous_snd
    have hF'_eq_dΦ : ∀ t y,
        HasDerivAt (fun τ => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y) (F' t y) t ∧
        (y ∈ Metric.ball (0 : Euc n) r → F' t y = dΦ_joint (t, y)) := by
      intro t y
      by_cases hy : y ∈ Metric.ball (0 : Euc n) r
      · have hfun : (fun τ => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y) =
            fun τ => Φ_hom τ y := funext fun τ => Set.indicator_of_mem hy _
        rw [hfun]
        have hd1 := sum_pderiv_lin_homotopy_vec hF₀_c2 hF₁_c2 (hφ.differentiable (by simp)) t y
        have hF'_val : F' t y = ∑ j : Fin n, pderiv j (V t j) y := Set.indicator_of_mem hy _
        rw [hF'_val]
        have hd2 : HasDerivAt (fun τ => Φ_hom τ y) (dΦ_joint (t, y)) t := by
          have hH_t_deriv : HasDerivAt (fun τ => H τ y) (F₁ y - F₀ y) t := by
            have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) • F₀ y) ((-1 : ℝ) • F₀ y) t :=
              ((hasDerivAt_id' t).const_sub 1).smul_const (F₀ y)
            have h2 : HasDerivAt (fun τ : ℝ => τ • F₁ y) ((1 : ℝ) • F₁ y) t :=
              (hasDerivAt_id' t).smul_const (F₁ y)
            exact (h1.add h2).congr_deriv (by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
          have hφ_deriv : HasDerivAt (fun τ => φ (H τ y))
              (∑ i : Fin n, pderiv i φ (H t y) * (F₁ y i - F₀ y i)) t := by
            have h := ((hφ.differentiable (by simp)) (H t y)).hasFDerivAt.comp_hasDerivAt t hH_t_deriv
            refine h.congr_deriv ?_
            rw [fderiv_apply_eq_sum_pderiv]
            refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
          have hjac_deriv : ∀ r' c', HasDerivAt (fun τ => jac (H τ) y r' c')
              (pderiv c' (fun z => F₁ z r' - F₀ z r') y) t := by
            intro r' c'
            have heq : (fun τ => jac (H τ) y r' c') =
                fun τ => (1 - τ) * jac F₀ y r' c' + τ * jac F₁ y r' c' := by
              funext τ
              rw [affine_lin_homotopy_jac (hF₀.differentiable (by simp)) (hF₁.differentiable (by simp)) τ y]
              simp
            rw [heq]
            refine ((((hasDerivAt_id' t).const_sub 1).mul_const _).add
              ((hasDerivAt_id' t).mul_const _)).congr_deriv ?_
            rw [pderiv_sub c' (differentiableAt_pi_apply (hF₁.differentiable (by simp) y) r')
              (differentiableAt_pi_apply (hF₀.differentiable (by simp) y) r')]
            simp only [jac]; ring
          exact (hφ_deriv.mul (hasDerivAt_det hjac_deriv))
        exact ⟨hd1, fun _ => hd1.unique hd2⟩
      · have h0 : (fun τ => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y) = fun _ => 0 :=
          funext fun τ => Set.indicator_of_notMem hy _
        rw [h0]
        simp only [F', Set.indicator_of_notMem hy]
        exact ⟨hasDerivAt_const t (0 : ℝ), fun h => absurd h hy⟩
    have hB_comp : IsCompact (Metric.closedBall (0 : Euc n) r) := isCompact_closedBall 0 r
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ (δ / 2)).prod hB_comp).exists_bound_of_continuousOn
      hdΦ_cont.norm.continuousOn
    let bound : Euc n → ℝ := Set.indicator (Metric.closedBall (0 : Euc n) r) (fun _ => max C 0)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := hB_comp.measure_lt_top.ne)).integrable_indicator
        hB_comp.isClosed.measurableSet
    have ht₀_s : t₀ ∈ s := Metric.mem_closedBall_self (by linarith)
    have hmain_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ y => Set.indicator (Metric.ball (0 : Euc n) r) (Φ_hom τ) y)
      (F' := F') (bound := bound) (x₀ := t₀) (s := s) hs_nhds
      (Filter.eventually_of_mem hs_nhds fun t ht =>
        ((hF_cut_prop t ht).1.continuous.integrable_of_hasCompactSupport
          (hF_cut_prop t ht).2).aestronglyMeasurable)
      ((hF_cut_prop t₀ ht₀_s).1.continuous.integrable_of_hasCompactSupport (hF_cut_prop t₀ ht₀_s).2)
      (by
        have hsum_meas : F' t₀ = fun y =>
            ∑ j : Fin n, pderiv j (Set.indicator (Metric.ball (0 : Euc n) r) (V t₀ j)) y :=
          funext (hF'_eq_sum t₀ ht₀_s)
        rw [hsum_meas]
        exact (continuous_finsetSum _ fun j _ =>
          (contDiff_pderiv (m := 0) j (hV_cut_prop t₀ ht₀_s j).1).continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y t ht => by
        dsimp only [bound]
        by_cases hy : y ∈ Metric.ball (0 : Euc n) r
        · rw [(hF'_eq_dΦ t y).2 hy, Set.indicator_of_mem (Metric.ball_subset_closedBall hy)]
          have hle := hC (t, y) ⟨ht, Metric.ball_subset_closedBall hy⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
          exact le_trans hle (le_max_left C 0)
        · simp only [F', Set.indicator_of_notMem hy, norm_zero]
          by_cases hyB : y ∈ Metric.closedBall (0 : Euc n) r
          · rw [Set.indicator_of_mem hyB]; exact le_max_right C 0
          · rw [Set.indicator_of_notMem hyB])
      hbound_int
      (Filter.Eventually.of_forall fun y t _ => (hF'_eq_dΦ t y).1)
    have hint_F'_zero : ∫ y : Euc n, F' t₀ y = 0 := by
      have heq_f : F' t₀ = fun y =>
          ∑ j : Fin n, pderiv j (Set.indicator (Metric.ball (0 : Euc n) r) (V t₀ j)) y :=
        funext (hF'_eq_sum t₀ ht₀_s)
      rw [heq_f, MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
        ((contDiff_pderiv (m := 0) j (hV_cut_prop t₀ ht₀_s j).1).continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_pderiv j (hV_cut_prop t₀ ht₀_s j).2.1))]
      exact Finset.sum_eq_zero fun j _ =>
        integral_pderiv_eq_zero j (hV_cut_prop t₀ ht₀_s j).1 (hV_cut_prop t₀ ht₀_s j).2.1
    rw [hint_F'_zero] at hmain_deriv
    exact hmain_deriv.2
  have hI_eq : I 1 = I 0 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (f := I) (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ht => (hI_deriv t ht).differentiableAt)
      (by
        have h0 : Set.EqOn (deriv I) (fun _ => (0 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
          fun t ht => (hI_deriv t ht).deriv
        exact (intervalIntegrable_const (c := (0 : ℝ))).congr
          (fun t ht => (h0 (Set.uIoc_subset_uIcc ht)).symm))
    have hzero : ∫ t in (0 : ℝ)..1, deriv I t = 0 := by
      have h0 : Set.EqOn (deriv I) (fun _ => (0 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
        fun t ht => (hI_deriv t ht).deriv
      rw [intervalIntegral.integral_congr h0]
      simp
    linarith
  have hI0 : I 0 = approxDeg r F₀ φ := by
    dsimp [I, approxDeg, Φ_hom, H]; simp
  have hI1 : I 1 = approxDeg r F₁ φ := by
    dsimp [I, approxDeg, Φ_hom, H]; simp
  linarith

private def scaledBump (n : ℕ) (y : Euc n) (δ : ℝ) (z : Euc n) : ℝ :=
  (δ⁻¹) ^ n * stdBump n (δ⁻¹ • (z - y))

private lemma scaledBump_contDiff (n : ℕ) (y : Euc n) (δ : ℝ) :
    ContDiff ℝ ∞ (scaledBump n y δ) :=
  contDiff_const.mul ((stdBump_contDiff n).comp
    ((contDiff_id.sub contDiff_const).const_smul δ⁻¹))

private lemma scaledBump_continuous_left (n : ℕ) (δ : ℝ) (z : Euc n) :
    Continuous (fun y : Euc n => scaledBump n y δ z) :=
  continuous_const.mul ((stdBump_contDiff n).continuous.comp
    ((continuous_const.sub continuous_id).const_smul δ⁻¹))

private lemma scaledBump_nonneg (n : ℕ) (y : Euc n) {δ : ℝ} (hδ : 0 < δ) (z : Euc n) :
    0 ≤ scaledBump n y δ z :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) n) (stdBump_nonneg n _)

private lemma scaledBump_tsupport_subset (n : ℕ) (y : Euc n) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (scaledBump n y δ) ⊆ Metric.ball y δ := by
  have hsupp : Function.support (scaledBump n y δ) ⊆ Metric.closedBall y (δ / 2) := by
    intro z hz
    have hcb : cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
        (δ⁻¹ • (z - y)) ≠ 0 := by
      intro h0
      apply hz
      rw [scaledBump, stdBump, h0, mul_zero, mul_zero]
    have hmem : δ⁻¹ • (z - y) ∈ Metric.closedBall (0 : Euc n) (1 / 2) :=
      tsupport_cubeBump_subset (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
        (subset_tsupport _ hcb)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hδ] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := mul_le_mul_of_nonneg_left hmem hδ.le
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this
    linarith
  exact (closure_minimal hsupp Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))

private lemma scaledBump_integral_right (n : ℕ) (y : Euc n) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : Euc n, scaledBump n y δ z = 1 := by
  let T : Euc n → Euc n := fun u => y + δ • u
  have hT_cd : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.const_smul δ)
  have hT_inj : Set.InjOn T Set.univ := fun u₁ _ u₂ _ h => by
    have h1 : δ • u₁ = δ • u₂ := add_left_cancel h
    exact smul_right_injective (Euc n) hδ.ne' h1
  have hT_img : T '' Set.univ = Set.univ := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨δ⁻¹ • (z - y), by simp [T, smul_smul, mul_inv_cancel₀ hδ.ne']⟩
  have hdet : ∀ u : Euc n, |(fderiv ℝ T u).det| = δ ^ n := by
    intro u
    have hfd : fderiv ℝ T u = δ • ContinuousLinearMap.id ℝ (Euc n) := by
      have h1 : HasFDerivAt T (δ • ContinuousLinearMap.id ℝ (Euc n)) u := by
        simpa [T] using (hasFDerivAt_const y u).add ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul δ)
      exact h1.fderiv
    rw [hfd]
    change |LinearMap.det (δ • LinearMap.id : Euc n →ₗ[ℝ] Euc n)| = δ ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hδ n)]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (s := Set.univ) (f := T) (f' := fderiv ℝ T) volume MeasurableSet.univ
    (fun u _ => (hT_cd.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt)
    hT_inj (scaledBump n y δ)
  rw [hT_img, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hcov
  rw [hcov]
  have hfun : (fun u : Euc n => |(fderiv ℝ T u).det| • scaledBump n y δ (T u)) = stdBump n := by
    funext u
    rw [hdet u, smul_eq_mul]
    simp only [scaledBump, T, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [hfun, stdBump_integral]

private lemma scaledBump_integral_left (n : ℕ) (z : Euc n) {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : Euc n, scaledBump n y δ z = 1 := by
  let T : Euc n → Euc n := fun u => z - δ • u
  have hT_cd : ContDiff ℝ ∞ T := contDiff_const.sub (contDiff_id.const_smul δ)
  have hT_inj : Set.InjOn T Set.univ := fun u₁ _ u₂ _ h => by
    have h1 : δ • u₁ = δ • u₂ := sub_right_injective h
    exact smul_right_injective (Euc n) hδ.ne' h1
  have hT_img : T '' Set.univ = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨δ⁻¹ • (z - y), by simp [T, smul_smul, mul_inv_cancel₀ hδ.ne']⟩
  have hdet : ∀ u : Euc n, |(fderiv ℝ T u).det| = δ ^ n := by
    intro u
    have hfd : fderiv ℝ T u = (-δ) • ContinuousLinearMap.id ℝ (Euc n) := by
      have h1 : HasFDerivAt T ((-δ) • ContinuousLinearMap.id ℝ (Euc n)) u := by
        simpa [T, neg_smul] using (hasFDerivAt_const z u).sub ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul δ)
      exact h1.fderiv
    rw [hfd]
    change |LinearMap.det ((-δ) • LinearMap.id : Euc n →ₗ[ℝ] Euc n)| = δ ^ n
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_pow, abs_neg, abs_of_pos hδ]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (s := Set.univ) (f := T) (f' := fderiv ℝ T) volume MeasurableSet.univ
    (fun u _ => (hT_cd.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt)
    hT_inj (fun y => scaledBump n y δ z)
  rw [hT_img, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hcov
  rw [hcov]
  have hfun : (fun u : Euc n => |(fderiv ℝ T u).det| • scaledBump n (T u) δ z) = stdBump n := by
    funext u
    rw [hdet u, smul_eq_mul]
    simp only [scaledBump, T, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [hfun, stdBump_integral]

private lemma approxDeg_scaledBump_eq_std {n : ℕ} {R : ℝ} (hR : 0 < R)
    {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
    {y : Euc n} {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ x ∈ Metric.sphere (0 : Euc n) R, ‖y‖ + max 1 δ + 2 ≤ ‖F x‖) :
    approxDeg R F (scaledBump n y δ) = approxDeg R F (stdBump n) := by
  let F₁ : Euc n → Euc n := fun x => F x - y
  let F₂ : Euc n → Euc n := fun x => δ⁻¹ • (F x - y)
  have hF₁ : ContDiff ℝ ∞ F₁ := hF.sub contDiff_const
  have hF₂ : ContDiff ℝ ∞ F₂ := hF₁.const_smul δ⁻¹
  have hstep1 : approxDeg R F (stdBump n) = approxDeg R F₁ (stdBump n) := by
    refine approxDeg_lin_homotopy_eq hR hF hF₁ (stdBump_contDiff n) fun t ht x hx hmem => ?_
    have hlt : ‖(1 - t) • F x + t • F₁ x‖ < 1 := by
      have := stdBump_tsupport_subset n hmem
      simpa [Metric.mem_ball, dist_zero_right] using this
    have heq : (1 - t) • F x + t • F₁ x = F x - t • y := by
      ext i; simp only [F₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq] at hlt
    have h1 : ‖F x‖ - ‖t • y‖ ≤ ‖F x - t • y‖ := norm_sub_norm_le (F x) (t • y)
    have hty : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2
    have hfx := hfar x hx
    have hm : (1 : ℝ) ≤ max 1 δ := le_max_left 1 δ
    linarith
  have hstep2 : approxDeg R F₁ (stdBump n) = approxDeg R F₂ (stdBump n) := by
    refine approxDeg_lin_homotopy_eq hR hF₁ hF₂ (stdBump_contDiff n) fun t ht x hx hmem => ?_
    have hlt : ‖(1 - t) • F₁ x + t • F₂ x‖ < 1 := by
      have := stdBump_tsupport_subset n hmem
      simpa [Metric.mem_ball, dist_zero_right] using this
    have heq : (1 - t) • F₁ x + t • F₂ x = ((1 - t) + t * δ⁻¹) • F₁ x := by
      ext i; simp only [F₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, norm_smul, Real.norm_eq_abs] at hlt
    have hc_pos : 0 < (1 - t) + t * δ⁻¹ := by
      have : 0 ≤ (1 - t) := sub_nonneg.mpr ht.2
      have : 0 ≤ t * δ⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr hδ.le)
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith [mul_pos htpos (inv_pos.mpr hδ)]
    rw [abs_of_pos hc_pos] at hlt
    have hc_ge : min 1 δ⁻¹ ≤ (1 - t) + t * δ⁻¹ := by
      have h1 : (1 - t) * min 1 δ⁻¹ ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2)
      have h2 : t * min 1 δ⁻¹ ≤ t * δ⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1
      linarith
    have hF1_ge : max 1 δ + 2 ≤ ‖F₁ x‖ := by
      have hsub := norm_sub_norm_le (F x) y
      have hfx := hfar x hx
      dsimp [F₁]
      linarith
    have hprod_ge : 1 ≤ min 1 δ⁻¹ * max 1 δ := by
      rcases le_total 1 δ with hle | hge
      · rw [max_eq_right hle, min_eq_right ((inv_le_one₀ hδ).mpr hle), inv_mul_cancel₀ hδ.ne']
      · rw [max_eq_left hge, min_eq_left ((one_le_inv₀ hδ).mpr hge), mul_one]
    have hmin_pos : 0 < min 1 δ⁻¹ := lt_min zero_lt_one (inv_pos.mpr hδ)
    have hmul : min 1 δ⁻¹ * max 1 δ ≤ ((1 - t) + t * δ⁻¹) * ‖F₁ x‖ :=
      mul_le_mul hc_ge (by linarith) (le_trans zero_le_one (le_max_left 1 δ)) hc_pos.le
    linarith
  have hstep3 : approxDeg R F₂ (stdBump n) = approxDeg R F (scaledBump n y δ) := by
    unfold approxDeg
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Euc n) R
    · simp only [Set.indicator_of_mem hx, scaledBump]
      have hjac2 : jac F₂ x = δ⁻¹ • jac F x := by
        have hF2_eq : F₂ = (fun w : Euc n => δ⁻¹ • (w - y)) ∘ F := rfl
        have hA_diff : DifferentiableAt ℝ (fun w : Euc n => δ⁻¹ • (w - y)) (F x) :=
          ((differentiableAt_id.sub (differentiableAt_const y)).const_smul δ⁻¹)
        rw [hF2_eq, jac_comp hA_diff (hF.differentiable (by simp) x)]
        have hjacA : jac (fun w : Euc n => δ⁻¹ • (w - y)) (F x) = δ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j
          simp only [jac, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          change pderiv j (fun w : Euc n => δ⁻¹ * (w i - y i)) (F x) = _
          have hcoord : DifferentiableAt ℝ (fun w : Euc n => w i) (F x) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt
          have hsub_d : DifferentiableAt ℝ (fun w : Euc n => w i - y i) (F x) :=
            hcoord.fun_sub (differentiableAt_const (y i))
          rw [pderiv_const_mul j δ⁻¹ hsub_d, pderiv_sub j hcoord (differentiableAt_const (y i)),
            pderiv_coord, pderiv_const, sub_zero]
        rw [hjacA, Matrix.smul_mul, Matrix.one_mul]
      rw [hjac2, Matrix.det_smul, Fintype.card_fin]
      dsimp [F₂, F₁]
      ring
    · simp only [Set.indicator_of_notMem hx]
  linarith

private lemma approxDeg_eq_integral_mul_std {n : ℕ} {R M : ℝ} (hR : 0 < R) (_hM : 1 ≤ M)
    {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
    {ψ : Euc n → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : tsupport ψ ⊆ Metric.ball (0 : Euc n) M)
    (hfar : ∀ x ∈ Metric.sphere (0 : Euc n) R, M + 5 ≤ ‖F x‖) :
    approxDeg R F ψ = (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n) := by
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M)
      ((subset_tsupport ψ).trans (hψ_supp.trans Metric.ball_subset_closedBall))
  have hψ_uc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cont
  have hdet_cont : Continuous (fun x => (jac F x).det) := (contDiff_det_jac hF).continuous
  obtain ⟨Cdet, hCdet⟩ := (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn
    hdet_cont.continuousOn
  let C : ℝ := (max Cdet 0) * (volume (Metric.closedBall (0 : Euc n) R)).toReal + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (max Cdet 0) * (volume (Metric.closedBall (0 : Euc n) R)).toReal :=
      mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
    linarith
  have hdiff_small : ∀ ε > 0, |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| ≤ ε * C := by
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hψ_uc ε hε
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    let ψδ : Euc n → ℝ := fun z => ∫ y : Euc n, ψ y * scaledBump n y δ z
    have hψδ_close : ∀ z : Euc n, |ψδ z - ψ z| ≤ ε := by
      intro z
      have hsc_left : HasCompactSupport (fun y : Euc n => scaledBump n y δ z) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z δ) fun y hy => ?_
        have hmem : z ∈ Metric.ball y δ :=
          scaledBump_tsupport_subset n y hδ_pos (subset_tsupport _ hy)
        rw [Metric.mem_ball, dist_comm] at hmem
        exact Metric.mem_closedBall.mpr hmem.le
      have hint1 : Integrable (fun y : Euc n => ψ y * scaledBump n y δ z) volume :=
        (hψ_cont.mul (scaledBump_continuous_left n δ z)).integrable_of_hasCompactSupport
          hψ_cs.mul_right
      have hint2 : Integrable (fun y : Euc n => ψ z * scaledBump n y δ z) volume :=
        (continuous_const.mul (scaledBump_continuous_left n δ z)).integrable_of_hasCompactSupport
          hsc_left.mul_left
      have hsub_eq : ψδ z - ψ z = ∫ y : Euc n, (ψ y - ψ z) * scaledBump n y δ z := by
        have h1 : ψ z = ∫ y : Euc n, ψ z * scaledBump n y δ z := by
          rw [MeasureTheory.integral_const_mul, scaledBump_integral_left n z hδ_pos, mul_one]
        conv_lhs => rw [h1]
        dsimp only [ψδ]
        rw [← MeasureTheory.integral_sub hint1 hint2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
      rw [hsub_eq]
      have hbound : ∀ y : Euc n, ‖(ψ y - ψ z) * scaledBump n y δ z‖ ≤ ε * scaledBump n y δ z := by
        intro y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg n y hδ_pos z)]
        by_cases hsb : scaledBump n y δ z = 0
        · simp [hsb]
        · have hmem : z ∈ Metric.ball y δ :=
            scaledBump_tsupport_subset n y hδ_pos (subset_tsupport _ hsb)
          have hlt : dist y z < δ₀ := by
            rw [Metric.mem_ball, dist_comm] at hmem
            exact lt_of_lt_of_le hmem (min_le_left _ _)
          have hclose := hδ₀ hlt
          rw [Real.dist_eq] at hclose
          exact mul_le_mul_of_nonneg_right hclose.le (scaledBump_nonneg n y hδ_pos z)
      have hint_rhs : Integrable (fun y : Euc n => ε * scaledBump n y δ z) volume :=
        (continuous_const.mul (scaledBump_continuous_left n δ z)).integrable_of_hasCompactSupport
          hsc_left.mul_left
      calc |∫ y : Euc n, (ψ y - ψ z) * scaledBump n y δ z|
          = ‖∫ y : Euc n, (ψ y - ψ z) * scaledBump n y δ z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : Euc n, ‖(ψ y - ψ z) * scaledBump n y δ z‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ y : Euc n, ε * scaledBump n y δ z :=
            MeasureTheory.integral_mono
              ((hint1.sub hint2).congr (Filter.Eventually.of_forall fun y => by
                simp only [Pi.sub_apply]; ring)).norm
              hint_rhs hbound
        _ = ε := by rw [MeasureTheory.integral_const_mul, scaledBump_integral_left n z hδ_pos, mul_one]
    have hψδ_eq : approxDeg R F ψδ = (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n) := by
      let G : Euc n → Euc n → ℝ := fun x y =>
        Set.indicator (Metric.ball (0 : Euc n) R) (fun z => ψ y * scaledBump n y δ (F z) * (jac F z).det) x
      have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
        have hcont_inner : Continuous (fun p : Euc n × Euc n =>
            ψ p.2 * scaledBump n p.2 δ (F p.1) * (jac F p.1).det) :=
          ((hψ_cont.comp continuous_snd).mul
            (((stdBump_contDiff n).continuous.comp
              (((hF.continuous.comp continuous_fst).sub continuous_snd).const_smul δ⁻¹)).const_mul _)).mul
            (hdet_cont.comp continuous_fst)
        let Kprod : Set (Euc n × Euc n) :=
          Metric.closedBall (0 : Euc n) R ×ˢ Metric.closedBall (0 : Euc n) M
        have hKprod : IsCompact Kprod :=
          (isCompact_closedBall (0 : Euc n) R).prod (isCompact_closedBall (0 : Euc n) M)
        obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hcont_inner.continuousOn
        have hmeas_G : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
          have heq : Function.uncurry G =
              Set.indicator (Metric.ball (0 : Euc n) R ×ˢ Set.univ)
                (fun p : Euc n × Euc n => ψ p.2 * scaledBump n p.2 δ (F p.1) * (jac F p.1).det) := by
            funext ⟨x, y⟩
            by_cases hx : x ∈ Metric.ball (0 : Euc n) R <;> simp [G, hx]
          rw [heq]
          exact hcont_inner.aestronglyMeasurable.indicator
            (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)
        have hdom_int : Integrable (Set.indicator Kprod (fun _ : Euc n × Euc n => max B 0))
            (volume.prod volume) :=
          (integrableOn_const (hs := hKprod.measure_lt_top.ne)).integrable_indicator
            hKprod.isClosed.measurableSet
        refine hdom_int.mono' hmeas_G (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
        by_cases hx : x ∈ Metric.ball (0 : Euc n) R
        · by_cases hy : y ∈ Metric.closedBall (0 : Euc n) M
          · have hmem : (x, y) ∈ Kprod := ⟨Metric.ball_subset_closedBall hx, hy⟩
            simp only [Function.uncurry, G, Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
            exact le_trans (hB (x, y) hmem) (le_max_left B 0)
          · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
              hy (Metric.ball_subset_closedBall (hψ_supp hm))
            simp only [Function.uncurry, G, Set.indicator_of_mem hx, hψ0, zero_mul, norm_zero]
            by_cases hmem : (x, y) ∈ Kprod
            · rw [Set.indicator_of_mem hmem]; exact le_max_right B 0
            · rw [Set.indicator_of_notMem hmem]
        · simp only [Function.uncurry, G, Set.indicator_of_notMem hx, norm_zero]
          by_cases hmem : (x, y) ∈ Kprod
          · rw [Set.indicator_of_mem hmem]; exact le_max_right B 0
          · rw [Set.indicator_of_notMem hmem]
      have hswap := MeasureTheory.integral_integral_swap hG_int
      have hlhs : ∫ x : Euc n, ∫ y : Euc n, G x y = approxDeg R F ψδ := by
        unfold approxDeg
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Metric.ball (0 : Euc n) R
        · simp only [G, Set.indicator_of_mem hx, ψδ]
          exact MeasureTheory.integral_mul_const _ _
        · simp only [G, Set.indicator_of_notMem hx, MeasureTheory.integral_zero]
      have hrhs : ∫ y : Euc n, ∫ x : Euc n, G x y = (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n) := by
        have hinner : ∀ y : Euc n, ∫ x : Euc n, G x y = ψ y * approxDeg R F (stdBump n) := by
          intro y
          have hpull : (fun x => G x y) = fun x => ψ y * Set.indicator (Metric.ball (0 : Euc n) R)
              (fun z => scaledBump n y δ (F z) * (jac F z).det) x := by
            funext x
            by_cases hx : x ∈ Metric.ball (0 : Euc n) R <;> simp [G, hx, mul_assoc]
          rw [hpull, MeasureTheory.integral_const_mul]
          change ψ y * approxDeg R F (scaledBump n y δ) = ψ y * approxDeg R F (stdBump n)
          by_cases hy : y ∈ Metric.ball (0 : Euc n) M
          · congr 1
            refine approxDeg_scaledBump_eq_std hR hF hδ_pos fun x hx => ?_
            have hy_lt : ‖y‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hy
            have hmax1 : max 1 δ = 1 := max_eq_left hδ_le1
            have hfx := hfar x hx
            linarith
          · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hψ_supp hm)
            simp [hψ0]
        simp_rw [hinner]
        exact MeasureTheory.integral_mul_const _ _
      linarith
    rw [← hψδ_eq]
    have hcont_ψδ : Continuous ψδ := by
      have hM_bound : 0 ≤ (δ⁻¹) ^ n * (∫ w : Euc n, cubeBump (0 : Euc n) (1 / 4) (1 / 2)
          (by norm_num) (by norm_num) w)⁻¹ :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ_pos.le) n)
          (inv_nonneg.mpr (integral_cubeBump_pos _ _ _ _ _).le)
      refine continuous_of_dominated (μ := volume) (bound := fun y => |ψ y| * ((δ⁻¹) ^ n *
          (∫ w : Euc n, cubeBump (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num) w)⁻¹))
        (fun z => (hψ_cont.mul (scaledBump_continuous_left n δ z)).aestronglyMeasurable)
        (fun z => Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledBump_nonneg n y hδ_pos z)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          dsimp [scaledBump, stdBump]
          rw [← mul_assoc]
          have h1 := cubeBump_le_one (0 : Euc n) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
            (δ⁻¹ • (z - y))
          nlinarith)
        ((hψ_cont.abs.integrable_of_hasCompactSupport hψ_cs.abs).mul_const _)
        (Filter.Eventually.of_forall fun y =>
          continuous_const.mul (scaledBump_contDiff n y δ).continuous)
    have hint_diff : Integrable (fun x : Euc n =>
        Set.indicator (Metric.ball (0 : Euc n) R) (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x) volume :=
      ((((hψ_cont.comp hF.continuous).sub (hcont_ψδ.comp hF.continuous)).mul
        hdet_cont).continuousOn.integrableOn_compact (isCompact_closedBall 0 R))
        |>.mono_set Metric.ball_subset_closedBall
        |>.integrable_indicator Metric.isOpen_ball.measurableSet
    have hsub_deg : approxDeg R F ψ - approxDeg R F ψδ =
        ∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x := by
      have hint1 : Integrable (Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => ψ (F z) * (jac F z).det)) volume :=
        ((((hψ_cont.comp hF.continuous).mul hdet_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall)
          |>.integrable_indicator Metric.isOpen_ball.measurableSet
      have hint2 : Integrable (Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => ψδ (F z) * (jac F z).det)) volume :=
        ((((hcont_ψδ.comp hF.continuous).mul hdet_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall)
          |>.integrable_indicator Metric.isOpen_ball.measurableSet
      unfold approxDeg
      rw [← MeasureTheory.integral_sub hint1 hint2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R <;> simp [hx, sub_mul]
    rw [hsub_deg]
    let Bfn : Euc n → ℝ := Set.indicator (Metric.closedBall (0 : Euc n) R) (fun _ => ε * max Cdet 0)
    have hBfn_int : Integrable Bfn volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Euc n) R).measure_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hpt : ∀ x : Euc n,
        ‖Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x‖ ≤ Bfn x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R
      · have hxc : x ∈ Metric.closedBall (0 : Euc n) R := Metric.ball_subset_closedBall hx
        simp only [Set.indicator_of_mem hx, Bfn, Set.indicator_of_mem hxc, Real.norm_eq_abs, abs_mul]
        have h1 : |ψ (F x) - ψδ (F x)| ≤ ε := by rw [abs_sub_comm]; exact hψδ_close (F x)
        have h2 : |(jac F x).det| ≤ max Cdet 0 := by
          have := hCdet x hxc
          rw [Real.norm_eq_abs] at this
          exact le_trans this (le_max_left _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) hε.le
      · simp only [Set.indicator_of_notMem hx, norm_zero, Bfn]
        by_cases hxc : x ∈ Metric.closedBall (0 : Euc n) R
        · rw [Set.indicator_of_mem hxc]; exact mul_nonneg hε.le (le_max_right _ _)
        · rw [Set.indicator_of_notMem hxc]
    calc |∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) R)
            (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x|
        = ‖∫ x : Euc n, Set.indicator (Metric.ball (0 : Euc n) R)
            (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : Euc n, ‖Set.indicator (Metric.ball (0 : Euc n) R)
            (fun z => (ψ (F z) - ψδ (F z)) * (jac F z).det) x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : Euc n, Bfn x := MeasureTheory.integral_mono hint_diff.norm hBfn_int hpt
      _ = (volume (Metric.closedBall (0 : Euc n) R)).toReal * (ε * max Cdet 0) := by
          dsimp [Bfn]
          rw [MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet,
            MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ε * C := by dsimp [C]; nlinarith
  have hzero : |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| = 0 := by
    by_contra hne
    have hpos : 0 < |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    let ε := |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| / (2 * C)
    have hε : 0 < ε := div_pos hpos (by linarith)
    have hle := hdiff_small ε hε
    have hmul : ε * C = |approxDeg R F ψ - (∫ y : Euc n, ψ y) * approxDeg R F (stdBump n)| / 2 := by
      dsimp [ε]; field_simp [hC_pos.ne']
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/- Section 4: Global analytic Brouwer degree for homeomorphisms of Euc n -/

private def HasGlobalDeg {n : ℕ} (f : Euc n ≃ₜ Euc n) (d : ℝ) : Prop :=
  ∀ (R : ℝ), 0 < R → (∀ x : Euc n, R ≤ ‖x‖ → 4 < ‖f x‖) →
    ∀ (F : Euc n → Euc n), ContDiff ℝ ∞ F →
      (∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖F x - f x‖ < 1) →
      approxDeg R F (stdBump n) = d

private lemma homeo_proper {n : ℕ} (f : Euc n ≃ₜ Euc n) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Euc n, R ≤ ‖x‖ → M < ‖f x‖ := by
  have hK : IsCompact (f.symm '' Metric.closedBall (0 : Euc n) M) :=
    (isCompact_closedBall (0 : Euc n) M).image f.symm.continuous
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Euc n)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
  by_contra hle
  push Not at hle
  have hmem : x ∈ f.symm '' Metric.closedBall (0 : Euc n) M :=
    ⟨f x, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, f.symm_apply_apply x⟩
  have hball : x ∈ Metric.ball (0 : Euc n) R₀ := hR₀ hmem
  rw [Metric.mem_ball, dist_zero_right] at hball
  linarith [le_max_left R₀ 1]

private lemma approxDeg_radius_eq {n : ℕ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    {F : Euc n → Euc n} {φ : Euc n → ℝ}
    (hzero : ∀ x ∈ Metric.ball (0 : Euc n) R₂, x ∉ Metric.ball (0 : Euc n) R₁ → F x ∉ tsupport φ) :
    approxDeg R₁ F φ = approxDeg R₂ F φ := by
  unfold approxDeg
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h1 : x ∈ Metric.ball (0 : Euc n) R₁
  · have h2 : x ∈ Metric.ball (0 : Euc n) R₂ := Metric.ball_subset_ball hR h1
    simp [h1, h2]
  · by_cases h2 : x ∈ Metric.ball (0 : Euc n) R₂
    · have hφ0 : φ (F x) = 0 := image_eq_zero_of_notMem_tsupport (hzero x h2 h1)
      simp [h1, h2, hφ0]
    · simp [h1, h2]

private lemma approxDeg_homeo_eq {n : ℕ} (f : Euc n ≃ₜ Euc n)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hfar₁ : ∀ x : Euc n, R₁ ≤ ‖x‖ → 4 < ‖f x‖)
    (hfar₂ : ∀ x : Euc n, R₂ ≤ ‖x‖ → 4 < ‖f x‖)
    {F₁ F₂ : Euc n → Euc n} (hF₁ : ContDiff ℝ ∞ F₁) (hF₂ : ContDiff ℝ ∞ F₂)
    (hclose₁ : ∀ x ∈ Metric.closedBall (0 : Euc n) R₁, ‖F₁ x - f x‖ < 1)
    (hclose₂ : ∀ x ∈ Metric.closedBall (0 : Euc n) R₂, ‖F₂ x - f x‖ < 1) :
    approxDeg R₁ F₁ (stdBump n) = approxDeg R₂ F₂ (stdBump n) := by
  let R : ℝ := max R₁ R₂
  obtain ⟨F₃, hF₃, hclose₃⟩ := exists_contDiff_approx (isCompact_closedBall (0 : Euc n) R)
    f.continuous.continuousOn zero_lt_one
  have hhom : ∀ {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
      (hfar : ∀ x : Euc n, r ≤ ‖x‖ → 4 < ‖f x‖)
      {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
      (hclose : ∀ x ∈ Metric.closedBall (0 : Euc n) r, ‖F x - f x‖ < 1),
      approxDeg r F (stdBump n) = approxDeg R F₃ (stdBump n) := by
    intro r hr hrR hfar F hF hclose
    have hstep1 : approxDeg r F (stdBump n) = approxDeg r F₃ (stdBump n) := by
      refine approxDeg_lin_homotopy_eq hr hF hF₃ (stdBump_contDiff n) fun t ht x hx hmem => ?_
      have hxn : ‖x‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hfx : 4 < ‖f x‖ := hfar x (le_of_eq hxn.symm)
      have hx_c : x ∈ Metric.closedBall (0 : Euc n) r := Metric.sphere_subset_closedBall hx
      have hc1 : ‖F x - f x‖ < 1 := hclose x hx_c
      have hc3 : ‖F₃ x - f x‖ < 1 := hclose₃ x (Metric.closedBall_subset_closedBall hrR hx_c)
      have hdiff : ((1 - t) • F x + t • F₃ x) - f x =
          (1 - t) • (F x - f x) + t • (F₃ x - f x) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnorm_diff : ‖((1 - t) • F x + t • F₃ x) - f x‖ < 1 := by
        rw [hdiff]
        have htri := norm_add_le ((1 - t) • (F x - f x)) (t • (F₃ x - f x))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at htri
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have h1 : (1 - t) * ‖F x - f x‖ ≤ (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left hc1.le (sub_nonneg.mpr ht.2)
          have h2 : t * ‖F₃ x - f x‖ < t * 1 := mul_lt_mul_of_pos_left hc3 htpos
          linarith
      have hlt1 : ‖(1 - t) • F x + t • F₃ x‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
      have hsub := norm_sub_norm_le (f x) ((1 - t) • F x + t • F₃ x)
      rw [norm_sub_rev] at hsub
      linarith
    have hstep2 : approxDeg r F₃ (stdBump n) = approxDeg R F₃ (stdBump n) := by
      refine approxDeg_radius_eq hrR fun x hxR hxr hmem => ?_
      have hge : r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hxr
      have hfx : 4 < ‖f x‖ := hfar x hge
      have hc3 : ‖F₃ x - f x‖ < 1 := hclose₃ x (Metric.ball_subset_closedBall hxR)
      have hlt1 : ‖F₃ x‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
      have hsub := norm_sub_norm_le (f x) (F₃ x)
      rw [norm_sub_rev] at hsub
      linarith
    exact hstep1.trans hstep2
  exact (hhom hR₁ (le_max_left R₁ R₂) hfar₁ hF₁ hclose₁).trans
    (hhom hR₂ (le_max_right R₁ R₂) hfar₂ hF₂ hclose₂).symm

private lemma hasGlobalDeg_of_witness {n : ℕ} {f : Euc n ≃ₜ Euc n} {d : ℝ}
    {R : ℝ} (hR : 0 < R) (hfar : ∀ x : Euc n, R ≤ ‖x‖ → 4 < ‖f x‖)
    {F : Euc n → Euc n} (hF : ContDiff ℝ ∞ F)
    (hclose : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖F x - f x‖ < 1)
    (heq : approxDeg R F (stdBump n) = d) : HasGlobalDeg f d := by
  intro R' hR' hfar' F' hF' hclose'
  rw [← heq]
  exact approxDeg_homeo_eq f hR' hR hfar' hfar hF' hF hclose' hclose

private lemma hasGlobalDeg_unique {n : ℕ} {f : Euc n ≃ₜ Euc n} {d₁ d₂ : ℝ}
    (h₁ : HasGlobalDeg f d₁) (h₂ : HasGlobalDeg f d₂) : d₁ = d₂ := by
  obtain ⟨R, hR, hfar⟩ := homeo_proper f 4
  obtain ⟨F, hF, hclose⟩ := exists_contDiff_approx (isCompact_closedBall (0 : Euc n) R)
    f.continuous.continuousOn zero_lt_one
  exact (h₁ R hR hfar F hF hclose).symm.trans (h₂ R hR hfar F hF hclose)

private lemma hasGlobalDeg_comp {n : ℕ} {g f : Euc n ≃ₜ Euc n} {dg df : ℝ}
    (hg : HasGlobalDeg g dg) (hf : HasGlobalDeg f df) :
    HasGlobalDeg (f.trans g) (dg * df) := by
  obtain ⟨R_g, hR_g_pos, hRg_far⟩ := homeo_proper g 4
  obtain ⟨R_f, hR_f_pos, hRf_far⟩ := homeo_proper f (max 4 (R_g + 10))
  obtain ⟨R_c₀, hR_c₀_pos, hRc₀_far⟩ := homeo_proper (f.trans g) 4
  let R_c : ℝ := max R_c₀ R_f
  have hR_c_pos : 0 < R_c := lt_of_lt_of_le hR_c₀_pos (le_max_left _ _)
  have hRf_le_Rc : R_f ≤ R_c := le_max_right _ _
  have hRc_far : ∀ x : Euc n, R_c ≤ ‖x‖ → 4 < ‖(f.trans g) x‖ :=
    fun x hx => hRc₀_far x (le_trans (le_max_left _ _) hx)
  have hK_img : IsCompact (f '' Metric.closedBall (0 : Euc n) R_c) :=
    (isCompact_closedBall (0 : Euc n) R_c).image f.continuous
  obtain ⟨R_K₀, hR_K₀⟩ := hK_img.isBounded.subset_ball (0 : Euc n)
  let R_K : ℝ := max R_K₀ (R_g + 2)
  have hRK_ge : R_g + 2 ≤ R_K := le_max_right _ _
  have hf_bound : ∀ x ∈ Metric.closedBall (0 : Euc n) R_c, ‖f x‖ < R_K := by
    intro x hx
    have hmem : f x ∈ Metric.ball (0 : Euc n) R_K₀ := hR_K₀ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact lt_of_lt_of_le hmem (le_max_left _ _)
  obtain ⟨G, hG_cd, hG_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) (R_K + 1)) g.continuous.continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
  have hG_deg : approxDeg R_g G (stdBump n) = dg :=
    hg R_g hR_g_pos hRg_far G hG_cd fun y hy => lt_trans
      (hG_approx y (Metric.closedBall_subset_closedBall (by linarith) hy)) (by norm_num)
  have hG_out_zero : ∀ y ∈ Metric.closedBall (0 : Euc n) (R_K + 1),
      R_g ≤ ‖y‖ → G y ∉ tsupport (stdBump n) := by
    intro y hy hy_ge hmem
    have hgy : 4 < ‖g y‖ := hRg_far y hy_ge
    have hc : ‖G y - g y‖ < 1 / 2 := hG_approx y hy
    have hlt1 : ‖G y‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
    have hsub := norm_sub_norm_le (g y) (G y)
    rw [norm_sub_rev] at hsub
    linarith
  have hρ_ex : ∃ ρ : ℝ, ρ < R_g ∧ ∀ y ∈ Metric.ball (0 : Euc n) R_g,
      y ∉ Metric.closedBall (0 : Euc n) ρ → stdBump n (G y) * (jac G y).det = 0 := by
    let S : Set (Euc n) := Metric.closedBall (0 : Euc n) R_g ∩ {y | ‖G y‖ ≤ 1}
    have hS_comp : IsCompact S :=
      (isCompact_closedBall (0 : Euc n) R_g).inter_right
        (isClosed_le hG_cd.continuous.norm continuous_const)
    by_cases hSne : S.Nonempty
    · obtain ⟨y₀, hy₀S, hy₀max⟩ := hS_comp.exists_isMaxOn hSne continuous_norm.continuousOn
      have hy₀_lt : ‖y₀‖ < R_g := by
        have hle : ‖y₀‖ ≤ R_g := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀S.1
        refine lt_of_le_of_ne hle fun heq => ?_
        have hgy := hRg_far y₀ (le_of_eq heq.symm)
        have hGc := hG_approx y₀ (Metric.closedBall_subset_closedBall (by linarith) hy₀S.1)
        have hsub := norm_sub_norm_le (g y₀) (G y₀)
        have hG1 : ‖G y₀‖ ≤ 1 := hy₀S.2
        rw [norm_sub_rev] at hsub
        linarith
      refine ⟨‖y₀‖, hy₀_lt, fun y hyb hynot => ?_⟩
      have hnotS : y ∉ S := fun hyS => hynot (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hy₀max hyS)
      have hGgt : 1 < ‖G y‖ := by
        by_contra hle; push Not at hle
        exact hnotS ⟨Metric.ball_subset_closedBall hyb, hle⟩
      have h0 : stdBump n (G y) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖G y‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
        linarith
      simp [h0]
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine ⟨R_g / 2, by linarith, fun y hyb _ => ?_⟩
      have hGgt : 1 < ‖G y‖ := by
        by_contra hle; push Not at hle
        have : y ∈ S := ⟨Metric.ball_subset_closedBall hyb, hle⟩
        rw [hSne] at this
        exact this
      have h0 : stdBump n (G y) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖G y‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
        linarith
      simp [h0]
  obtain ⟨ρ, hρ_lt, hρ_zero⟩ := hρ_ex
  let ψ : Euc n → ℝ := Set.indicator (Metric.ball (0 : Euc n) R_g)
    (fun z => stdBump n (G z) * (jac G z).det)
  obtain ⟨hψ_cd, _, hψ_tsupp, _⟩ := contDiff_cutoff_ball (m := ∞) hρ_lt
    (((stdBump_contDiff n).comp hG_cd).mul (contDiff_det_jac hG_cd)) hρ_zero
  have hψ_int : ∫ y : Euc n, ψ y = dg := hG_deg
  have hG_uc : UniformContinuousOn G (Metric.closedBall (0 : Euc n) (R_K + 1)) :=
    (isCompact_closedBall (0 : Euc n) (R_K + 1)).uniformContinuousOn_of_continuous
      hG_cd.continuous.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (1 / 2) (by norm_num)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  obtain ⟨F, hF_cd, hF_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) R_c) f.continuous.continuousOn hδ_pos
  have hF_in_RK : ∀ x ∈ Metric.closedBall (0 : Euc n) R_c,
      F x ∈ Metric.closedBall (0 : Euc n) (R_K + 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hf_bound x hx
    have h2 : ‖F x - f x‖ < 1 := lt_of_lt_of_le (hF_approx x hx) (min_le_right _ _)
    have htri := norm_add_le (F x - f x) (f x)
    rw [sub_add_cancel] at htri
    linarith
  have hGF_close : ∀ x ∈ Metric.closedBall (0 : Euc n) R_c, ‖(G ∘ F) x - (f.trans g) x‖ < 1 := by
    intro x hx
    have hf_in : f x ∈ Metric.closedBall (0 : Euc n) (R_K + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hf_bound x hx]
    have hF_in : F x ∈ Metric.closedBall (0 : Euc n) (R_K + 1) := hF_in_RK x hx
    have hdist : dist (F x) (f x) < δ₀ := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le (hF_approx x hx) (min_le_left _ _)
    have h1 : ‖G (F x) - G (f x)‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hδ₀ (F x) hF_in (f x) hf_in hdist
    have h2 : ‖G (f x) - g (f x)‖ < 1 / 2 := hG_approx (f x) hf_in
    have htri := norm_add_le (G (F x) - G (f x)) (G (f x) - g (f x))
    have hcancel : (G (F x) - G (f x)) + (G (f x) - g (f x)) = (G ∘ F) x - (f.trans g) x := by
      change (G (F x) - G (f x)) + (G (f x) - g (f x)) = G (F x) - g (f x)
      abel
    rw [hcancel] at htri
    linarith
  have hstep1 : approxDeg R_c (G ∘ F) (stdBump n) = approxDeg R_f (G ∘ F) (stdBump n) := by
    symm
    refine approxDeg_radius_eq hRf_le_Rc fun x hxRc hxRf => ?_
    have hge : R_f ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hxRf
    have hfx : max 4 (R_g + 10) < ‖f x‖ := hRf_far x hge
    have hF_c : ‖F x - f x‖ < 1 :=
      lt_of_lt_of_le (hF_approx x (Metric.ball_subset_closedBall hxRc)) (min_le_right _ _)
    have hsub := norm_sub_norm_le (f x) (F x)
    rw [norm_sub_rev] at hsub
    have hFx_ge : R_g ≤ ‖F x‖ := by linarith [le_max_right 4 (R_g + 10)]
    exact hG_out_zero (F x) (hF_in_RK x (Metric.ball_subset_closedBall hxRc)) hFx_ge
  have hstep2 : approxDeg R_f (G ∘ F) (stdBump n) = approxDeg R_f F ψ := by
    unfold approxDeg
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Euc n) R_f
    · simp only [Set.indicator_of_mem hx, Function.comp_apply]
      have hjac : (jac (G ∘ F) x).det = (jac G (F x)).det * (jac F x).det := by
        rw [jac_comp (hG_cd.differentiable (by simp) (F x)) (hF_cd.differentiable (by simp) x),
          Matrix.det_mul]
      rw [hjac]
      by_cases hFx : F x ∈ Metric.ball (0 : Euc n) R_g
      · simp only [ψ, Set.indicator_of_mem hFx]; ring
      · simp only [ψ, Set.indicator_of_notMem hFx, zero_mul]
        have hFx_ge : R_g ≤ ‖F x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hFx
        have hx_c : x ∈ Metric.closedBall (0 : Euc n) R_c :=
          Metric.closedBall_subset_closedBall hRf_le_Rc (Metric.ball_subset_closedBall hx)
        have h0 : stdBump n (G (F x)) = 0 :=
          image_eq_zero_of_notMem_tsupport (hG_out_zero (F x) (hF_in_RK x hx_c) hFx_ge)
        simp [h0]
    · simp only [Set.indicator_of_notMem hx]
  have hstep3 : approxDeg R_f F ψ = dg * df := by
    have hψ_sub : tsupport ψ ⊆ Metric.ball (0 : Euc n) (max 1 R_g) :=
      hψ_tsupp.trans (Metric.closedBall_subset_ball (lt_of_lt_of_le hρ_lt (le_max_right 1 R_g)))
    have hF_far_sphere : ∀ x ∈ Metric.sphere (0 : Euc n) R_f, max 1 R_g + 5 ≤ ‖F x‖ := by
      intro x hx
      have hxn : ‖x‖ = R_f := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hfx : max 4 (R_g + 10) < ‖f x‖ := hRf_far x (le_of_eq hxn.symm)
      have hx_c : x ∈ Metric.closedBall (0 : Euc n) R_c :=
        Metric.closedBall_subset_closedBall hRf_le_Rc (Metric.sphere_subset_closedBall hx)
      have hFc : ‖F x - f x‖ < 1 := lt_of_lt_of_le (hF_approx x hx_c) (min_le_right _ _)
      have hsub := norm_sub_norm_le (f x) (F x)
      rw [norm_sub_rev] at hsub
      rcases le_total 1 R_g with hle | hge
      · rw [max_eq_right hle]; linarith [le_max_right 4 (R_g + 10)]
      · rw [max_eq_left hge]; linarith [le_max_right 4 (R_g + 10)]
    have hψ_cont : Continuous ψ := hψ_cd.continuous
    rw [approxDeg_eq_integral_mul_std hR_f_pos (le_max_left 1 R_g) hF_cd hψ_cont
      hψ_sub hF_far_sphere, hψ_int]
    have hF_deg : approxDeg R_f F (stdBump n) = df :=
      hf R_f hR_f_pos (fun x hx => lt_of_le_of_lt (le_max_left 4 (R_g + 10)) (hRf_far x hx)) F hF_cd
        (fun x hx => lt_of_lt_of_le
          (hF_approx x (Metric.closedBall_subset_closedBall hRf_le_Rc hx)) (min_le_right _ _))
    rw [hF_deg]
  exact hasGlobalDeg_of_witness hR_c_pos hRc_far (hG_cd.comp hF_cd) hGF_close
    (hstep1.trans (hstep2.trans hstep3))

private lemma jac_congr_nhds {n : ℕ} {F₁ F₂ : Euc n → Euc n} {x : Euc n}
    (h : F₁ =ᶠ[𝓝 x] F₂) : jac F₁ x = jac F₂ x := by
  ext i j
  exact pderiv_congr_nhds j (h.mono fun y hy => congrArg (fun v => v i) hy)

private lemma hasGlobalDeg_of_fixesOpen {n : ℕ} (g : Euc n ≃ₜ Euc n)
    (U : Set (Euc n)) (hU : IsOpen U) (hne : U.Nonempty) (hfix : ∀ x ∈ U, g x = x) :
    HasGlobalDeg g 1 := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  let δ : ℝ := r₀ / 3
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall y₀ (2 * δ) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hr₀_sub
  obtain ⟨R₀, hR₀_pos, hR₀_far⟩ := homeo_proper g (max 4 (‖y₀‖ + max 1 (δ / 2) + 4))
  let R : ℝ := max R₀ (‖y₀‖ + 2 * δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
  have hR_far : ∀ x : Euc n, R ≤ ‖x‖ → max 4 (‖y₀‖ + max 1 (δ / 2) + 4) < ‖g x‖ :=
    fun x hx => hR₀_far x (le_trans (le_max_left _ _) hx)
  have hcb_in_R : Metric.closedBall y₀ (2 * δ) ⊆ Metric.ball (0 : Euc n) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (x - y₀) y₀
    rw [sub_add_cancel] at htri
    linarith [le_max_right R₀ (‖y₀‖ + 2 * δ + 1)]
  obtain ⟨χ, hχ_cd, _, hχ_tsupp, hχ_01, hχ_one⟩ := exists_smooth_cutoff
    (K := Metric.closedBall y₀ δ) (V := Metric.ball y₀ (2 * δ))
    (isCompact_closedBall y₀ δ) Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith))
  let ε : ℝ := min (1 / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  obtain ⟨G₀, hG₀_cd, hG₀_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) R) g.continuous.continuousOn hε_pos
  let G : Euc n → Euc n := fun x => χ x • x + (1 - χ x) • G₀ x
  have hG_cd : ContDiff ℝ ∞ G := by
    refine contDiff_pi.mpr fun i => ?_
    exact (hχ_cd.mul (contDiff_apply ℝ ℝ i)).add
      ((contDiff_const.sub hχ_cd).mul ((contDiff_apply ℝ ℝ i).comp hG₀_cd))
  have hG_close : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖G x - g x‖ < ε := by
    intro x hx
    by_cases hball : x ∈ Metric.ball y₀ (2 * δ)
    · have hgx : g x = x := hfix x (hcb_sub (Metric.ball_subset_closedBall hball))
      have heq : G x - g x = (1 - χ x) • (G₀ x - g x) := by
        ext i; simp only [G, hgx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ_01 x).2)]
      have hle1 : 1 - χ x ≤ 1 := by linarith [(hχ_01 x).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle1) (hG₀_approx x hx)
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hball (hχ_tsupp hm)
      have heq : G x = G₀ x := by simp [G, hχ0]
      rw [heq]
      exact hG₀_approx x hx
  have hG_eq_id : ∀ x ∈ Metric.ball y₀ δ, G =ᶠ[𝓝 x] (id : Euc n → Euc n) := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball y₀ δ, Metric.isOpen_ball.mem_nhds hx, fun z hz => by
        have h1 : χ z = 1 := hχ_one z (Metric.ball_subset_closedBall hz)
        simp [G, h1]⟩
  have hstep1 : approxDeg R G (stdBump n) = approxDeg R G (scaledBump n y₀ (δ / 2)) := by
    symm
    refine approxDeg_scaledBump_eq_std hR_pos hG_cd (by linarith) fun x hx => ?_
    have hxn : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hgx : max 4 (‖y₀‖ + max 1 (δ / 2) + 4) < ‖g x‖ := hR_far x (le_of_eq hxn.symm)
    have hGc : ‖G x - g x‖ < 1 / 2 :=
      lt_of_lt_of_le (hG_close x (Metric.sphere_subset_closedBall hx)) (min_le_left _ _)
    have hsub := norm_sub_norm_le (g x) (G x)
    rw [norm_sub_rev] at hsub
    linarith [le_max_right 4 (‖y₀‖ + max 1 (δ / 2) + 4)]
  have hstep2 : approxDeg R G (scaledBump n y₀ (δ / 2)) = 1 := by
    unfold approxDeg
    have hpt : ∀ x : Euc n,
        Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => scaledBump n y₀ (δ / 2) (G z) * (jac G z).det) x =
        scaledBump n y₀ (δ / 2) x := by
      intro x
      by_cases hx_in : x ∈ Metric.ball y₀ δ
      · have hxR : x ∈ Metric.ball (0 : Euc n) R :=
          hcb_in_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx_in))
        have hGx : G x = x := (hG_eq_id x hx_in).eq_of_nhds
        have hjac : jac G x = 1 := by
          rw [jac_congr_nhds (hG_eq_id x hx_in), jac_id]
        simp [Set.indicator_of_mem hxR, hGx, hjac]
      · have hrhs0 : scaledBump n y₀ (δ / 2) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm =>
            hx_in (Metric.ball_subset_ball (by linarith) (scaledBump_tsupport_subset n y₀ (by linarith) hm))
        rw [hrhs0]
        by_cases hxR : x ∈ Metric.ball (0 : Euc n) R
        · rw [Set.indicator_of_mem hxR]
          have hGc : ‖G x - g x‖ < δ / 4 :=
            lt_of_lt_of_le (hG_close x (Metric.ball_subset_closedBall hxR)) (min_le_right _ _)
          have hG_far : δ / 2 ≤ ‖G x - y₀‖ := by
            by_cases hx2 : x ∈ Metric.ball y₀ (2 * δ)
            · have hgx : g x = x := hfix x (hcb_sub (Metric.ball_subset_closedBall hx2))
              have hge : δ ≤ ‖x - y₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx_in
              have hsub := norm_sub_norm_le (x - y₀) (x - G x)
              have hcancel : (x - y₀) - (x - G x) = G x - y₀ := by abel
              rw [hcancel, norm_sub_rev x (G x)] at hsub
              rw [hgx] at hGc
              linarith
            · have hgx_out : g x ∉ Metric.ball y₀ (2 * δ) := by
                intro hm
                have hgg : g (g x) = g x := hfix (g x) (hcb_sub (Metric.ball_subset_closedBall hm))
                have hxeq : g x = x := g.injective hgg
                rw [hxeq] at hm
                exact hx2 hm
              have hge : 2 * δ ≤ ‖g x - y₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hgx_out
              have hsub := norm_sub_norm_le (g x - y₀) (g x - G x)
              have hcancel : (g x - y₀) - (g x - G x) = G x - y₀ := by abel
              rw [hcancel, norm_sub_rev (g x) (G x)] at hsub
              linarith
          have h0 : scaledBump n y₀ (δ / 2) (G x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => by
              have hlt : ‖G x - y₀‖ < δ / 2 := by
                simpa [Metric.mem_ball, dist_eq_norm] using scaledBump_tsupport_subset n y₀ (by linarith) hm
              linarith
          simp [h0]
        · rw [Set.indicator_of_notMem hxR]
    simp_rw [hpt]
    exact scaledBump_integral_right n y₀ (by linarith)
  exact hasGlobalDeg_of_witness hR_pos
    (fun x hx => lt_of_le_of_lt (le_max_left 4 _) (hR_far x hx)) hG_cd
    (fun x hx => lt_trans (hG_close x hx) (lt_of_le_of_lt (min_le_left _ _) (by norm_num)))
    (hstep1.trans hstep2)

private lemma hasGlobalDeg_id (n : ℕ) : HasGlobalDeg (Homeomorph.refl (Euc n)) 1 :=
  hasGlobalDeg_of_fixesOpen (Homeomorph.refl (Euc n)) Set.univ isOpen_univ ⟨0, trivial⟩ (fun _ _ => rfl)

private lemma hasGlobalDeg_of_topStable {n : ℕ} {f : Equiv.Perm (Euc n)} (htop : TopStable f) :
    ∃ h : Euc n ≃ₜ Euc n, h.toEquiv = f ∧ HasGlobalDeg h 1 := by
  rcases htop with ⟨l, hl, rfl⟩
  induction l with
  | nil =>
    exact ⟨Homeomorph.refl (Euc n), rfl, hasGlobalDeg_id n⟩
  | cons a t ih =>
    have ha : IsHomeo a ∧ FixesOpen a := hl a (by simp)
    obtain ⟨ht, hteq, htdeg⟩ := ih fun g hg => hl g (by simp [hg])
    let ha_homeo : Euc n ≃ₜ Euc n :=
      { toEquiv := a
        continuous_toFun := ha.1.1
        continuous_invFun := ha.1.2 }
    rcases ha.2 with ⟨U, hU, hne, hfix⟩
    have hadeg : HasGlobalDeg ha_homeo 1 := hasGlobalDeg_of_fixesOpen ha_homeo U hU hne hfix
    refine ⟨ht.trans ha_homeo, ?_, ?_⟩
    · rw [List.prod_cons]
      ext1 x
      change ha_homeo (ht x) = (a * t.prod) x
      rw [Equiv.Perm.mul_apply, ← hteq]
      rfl
    · simpa using hasGlobalDeg_comp hadeg htdeg

private lemma hasGlobalDeg_addRight {n : ℕ} (v : Euc n) :
    HasGlobalDeg (Homeomorph.addRight v) 1 := by
  let R : ℝ := ‖v‖ + 5
  have hR_pos : 0 < R := by linarith [norm_nonneg v]
  have hfar : ∀ x : Euc n, R ≤ ‖x‖ → 4 < ‖Homeomorph.addRight v x‖ := by
    intro x hx
    change 4 < ‖x + v‖
    have hsub := norm_sub_norm_le x (-v)
    rw [sub_neg_eq_add, norm_neg] at hsub
    dsimp [R] at hx
    linarith
  have hF_cd : ContDiff ℝ ∞ (fun x : Euc n => x + v) := contDiff_id.add contDiff_const
  have hclose : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖(x + v) - Homeomorph.addRight v x‖ < 1 := by
    intro x _; change ‖(x + v) - (x + v)‖ < 1; simp
  have hdeg : approxDeg R (fun x : Euc n => x + v) (stdBump n) = 1 := by
    unfold approxDeg
    have hpt : ∀ x : Euc n,
        Set.indicator (Metric.ball (0 : Euc n) R)
          (fun z => stdBump n (z + v) * (jac (fun y => y + v) z).det) x =
        stdBump n (x + v) := by
      intro x
      have hjac : jac (fun y : Euc n => y + v) x = 1 := by
        ext i j
        simp only [jac, Matrix.one_apply]
        change pderiv j (fun y : Euc n => y i + v i) x = _
        have hcoord : DifferentiableAt ℝ (fun y : Euc n => y i) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt
        rw [pderiv_add j hcoord (differentiableAt_const (v i)),
          pderiv_coord, pderiv_const, add_zero]
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R
      · simp [Set.indicator_of_mem hx, hjac]
      · rw [Set.indicator_of_notMem hx]
        have hge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hgt : 4 < ‖x + v‖ := hfar x hge
        symm
        exact image_eq_zero_of_notMem_tsupport fun hm => by
          have hlt : ‖x + v‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
          linarith
    simp_rw [hpt]
    rw [MeasureTheory.integral_add_right_eq_self (stdBump n) v, stdBump_integral]
  exact hasGlobalDeg_of_witness hR_pos hfar hF_cd hclose hdeg

private lemma hasGlobalDeg_linearEquiv {n : ℕ} (L : Euc n ≃L[ℝ] Euc n) :
    HasGlobalDeg L.toHomeomorph (if 0 < LinearMap.det L.toLinearMap then 1 else -1) := by
  obtain ⟨R, hR_pos, hfar⟩ := homeo_proper L.toHomeomorph 4
  have hdet_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    intro h0
    have hmul : LinearMap.det (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
      have hid : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [hid, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hjac_det : ∀ x : Euc n, (jac L x).det = LinearMap.det L.toLinearMap := by
    intro x
    rw [← det_fderiv_eq_det_jac (L.differentiableAt)]
    rw [L.hasFDerivAt.fderiv]
    rfl
  have hdeg : approxDeg R L (stdBump n) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
    unfold approxDeg
    have hpt : ∀ x : Euc n,
        Set.indicator (Metric.ball (0 : Euc n) R) (fun z => stdBump n (L z) * (jac L z).det) x =
        stdBump n (L x) * LinearMap.det L.toLinearMap := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : Euc n) R
      · rw [Set.indicator_of_mem hx, hjac_det x]
      · rw [Set.indicator_of_notMem hx]
        have hge : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hgt : 4 < ‖L x‖ := hfar x hge
        have h0 : stdBump n (L x) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
          have hlt : ‖L x‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hm
          linarith
        simp [h0]
    simp_rw [hpt]
    rw [MeasureTheory.integral_mul_const]
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (s := Set.univ) (f := L) (f' := fun _ => L.toContinuousLinearMap) volume MeasurableSet.univ
      (fun u _ => L.hasFDerivAt.hasFDerivWithinAt)
      (fun u₁ _ u₂ _ h => L.injective h) (stdBump n)
    have himg : (L : Euc n → Euc n) '' Set.univ = Set.univ := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨L.symm y, L.apply_symm_apply y⟩
    rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ, stdBump_integral] at hcov
    simp_rw [smul_eq_mul] at hcov
    rw [MeasureTheory.integral_const_mul] at hcov
    have hcov2 : 1 = |LinearMap.det L.toLinearMap| * ∫ x : Euc n, stdBump n (L x) := hcov
    have hint_val : ∫ x : Euc n, stdBump n (L x) = |LinearMap.det L.toLinearMap|⁻¹ := by
      have habs_ne : |LinearMap.det L.toLinearMap| ≠ 0 := abs_ne_zero.mpr hdet_ne
      exact eq_inv_of_mul_eq_one_right hcov2.symm
    rw [hint_val]
    split_ifs with hpos
    · rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    · have hneg : LinearMap.det L.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
      rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]
  exact hasGlobalDeg_of_witness hR_pos hfar L.contDiff (fun x _ => by simp) hdeg

private def smulCLE {n : ℕ} (r : ℝ) (hr : 0 < r) : Euc n ≃L[ℝ] Euc n :=
  { toFun := fun x => r • x
    invFun := fun x => r⁻¹ • x
    map_add' := fun x y => smul_add r x y
    map_smul' := fun c x => smul_comm r c x
    left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hr.ne']
    right_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hr.ne']
    continuous_toFun := continuous_id.const_smul r
    continuous_invFun := continuous_id.const_smul r⁻¹ }

private lemma hasGlobalDeg_smul_pos {n : ℕ} (r : ℝ) (hr : 0 < r) :
    HasGlobalDeg (smulCLE (n := n) r hr).toHomeomorph 1 := by
  have hdet : LinearMap.det (smulCLE (n := n) r hr).toLinearMap = r ^ n := by
    have heq : (smulCLE (n := n) r hr).toLinearMap = r • LinearMap.id := by
      ext x i; simp [smulCLE]
    rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have h := hasGlobalDeg_linearEquiv (smulCLE (n := n) r hr)
  rw [hdet, if_pos (pow_pos hr n)] at h
  exact h

/- Section 5: Rescaling at a differentiability point forces det L > 0 -/

private lemma det_pos_of_hasFDerivAt {n : ℕ} (f : Equiv.Perm (Euc n))
    {K : NNReal} (hfinv_lip : LipschitzWith K f.symm)
    {hf_homeo : Euc n ≃ₜ Euc n} (hfeq : hf_homeo.toEquiv = f)
    (hdeg : HasGlobalDeg hf_homeo 1)
    {p : Euc n} {L : Euc n ≃L[ℝ] Euc n}
    (hderiv : HasFDerivAt f L.toContinuousLinearMap p) :
    0 < LinearMap.det L.toLinearMap := by
  let R : ℝ := max (10 * (K : ℝ) + 1) (10 * ‖L.symm.toContinuousLinearMap‖ + 1)
  have hR_pos : 0 < R := by
    have : 0 < 10 * (K : ℝ) + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hL_far : ∀ x : Euc n, R ≤ ‖x‖ → 10 < ‖L x‖ := by
    intro x hx
    have hnorm : ‖x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ := by
      simpa using L.symm.toContinuousLinearMap.le_opNorm (L x)
    have hge : 10 * ‖L.symm.toContinuousLinearMap‖ + 1 ≤ ‖x‖ :=
      le_trans (le_max_right _ _) hx
    by_contra hle
    push Not at hle
    have h1 : ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * 10 :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    linarith
  have hlo := Asymptotics.isLittleO_iff.mp hderiv.isLittleO
    (show (0 : ℝ) < 1 / (4 * R) by positivity)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.eventually_nhds_iff.mp hlo
  let r : ℝ := δ / (2 * R)
  have hr_pos : 0 < r := by positivity
  let A₁ : Euc n ≃ₜ Euc n := (smulCLE (n := n) r hr_pos).toHomeomorph.trans (Homeomorph.addRight p)
  let A₂ : Euc n ≃ₜ Euc n :=
    (Homeomorph.addRight (-f p)).trans (smulCLE (n := n) r⁻¹ (inv_pos.mpr hr_pos)).toHomeomorph
  let fr : Euc n ≃ₜ Euc n := (A₁.trans hf_homeo).trans A₂
  have hfr_apply : ∀ x : Euc n, fr x = r⁻¹ • (f (p + r • x) - f p) := by
    intro x
    change r⁻¹ • (hf_homeo (r • x + p) + -f p) = r⁻¹ • (f (p + r • x) - f p)
    have h1 : hf_homeo (r • x + p) = f (r • x + p) := congrArg (fun e => e (r • x + p)) hfeq
    rw [h1, add_comm (r • x) p, sub_eq_add_neg]
  have hfr_deg : HasGlobalDeg fr 1 := by
    have hA₁ : HasGlobalDeg A₁ 1 := by
      simpa using hasGlobalDeg_comp (hasGlobalDeg_addRight p) (hasGlobalDeg_smul_pos r hr_pos)
    have hA₂ : HasGlobalDeg A₂ 1 := by
      simpa using hasGlobalDeg_comp (hasGlobalDeg_smul_pos r⁻¹ (inv_pos.mpr hr_pos))
        (hasGlobalDeg_addRight (-f p))
    have hmid : HasGlobalDeg (A₁.trans hf_homeo) 1 := by
      simpa using hasGlobalDeg_comp hdeg hA₁
    simpa using hasGlobalDeg_comp hA₂ hmid
  have hfr_far : ∀ x : Euc n, R ≤ ‖x‖ → 10 < ‖fr x‖ := by
    intro x hx
    have hlip := hfinv_lip.dist_le_mul (f (p + r • x)) (f p)
    simp only [Equiv.symm_apply_apply, dist_eq_norm, add_sub_cancel_left] at hlip
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at hlip
    have hnorm_fr : ‖fr x‖ = r⁻¹ * ‖f (p + r • x) - f p‖ := by
      rw [hfr_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hle : ‖x‖ ≤ (K : ℝ) * ‖fr x‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlip (inv_pos.mpr hr_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hmul
      have hrhs : r⁻¹ * ((K : ℝ) * ‖f (p + r • x) - f p‖) = (K : ℝ) * ‖fr x‖ := by
        rw [hnorm_fr]; ring
      linarith
    have hge : 10 * (K : ℝ) + 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
    by_contra hle10
    push Not at hle10
    have h1 : (K : ℝ) * ‖fr x‖ ≤ (K : ℝ) * 10 := mul_le_mul_of_nonneg_left hle10 K.coe_nonneg
    linarith
  have hfr_close_L : ∀ x ∈ Metric.closedBall (0 : Euc n) R, ‖fr x - L x‖ < 1 / 2 := by
    intro x hx
    have hxn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hdist : dist (p + r • x) p < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hmul : r * ‖x‖ ≤ r * R := mul_le_mul_of_nonneg_left hxn hr_pos.le
      have hrR : r * R = δ / 2 := by dsimp [r]; field_simp [hR_pos.ne']
      linarith
    have hb := hδ_bound hdist
    simp only [add_sub_cancel_left] at hb
    have hdiff_eq : fr x - L x = r⁻¹ • (f (p + r • x) - f p - L (r • x)) := by
      rw [hfr_apply, smul_sub r⁻¹ (f (p + r • x) - f p) (L (r • x)),
        map_smul, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hnorm_rx : ‖r • x‖ = r * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    rw [hnorm_rx] at hb
    have hmul : r⁻¹ * ‖f (p + r • x) - f p - L (r • x)‖ ≤ r⁻¹ * (1 / (4 * R) * (r * ‖x‖)) :=
      mul_le_mul_of_nonneg_left hb (inv_pos.mpr hr_pos).le
    have hsimp : r⁻¹ * (1 / (4 * R) * (r * ‖x‖)) = ‖x‖ / (4 * R) := by
      field_simp [hr_pos.ne', hR_pos.ne']
    have hle14 : ‖x‖ / (4 * R) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  obtain ⟨F, hF_cd, hF_approx⟩ := exists_contDiff_approx
    (isCompact_closedBall (0 : Euc n) R) fr.continuous.continuousOn (by norm_num : (0 : ℝ) < 1 / 2)
  have hdeg_F : approxDeg R F (stdBump n) = 1 :=
    hfr_deg R hR_pos (fun x hx => lt_trans (by norm_num) (hfr_far x hx)) F hF_cd
      (fun x hx => lt_trans (hF_approx x hx) (by norm_num))
  have hhom : approxDeg R F (stdBump n) = approxDeg R L (stdBump n) := by
    refine approxDeg_lin_homotopy_eq hR_pos hF_cd L.contDiff (stdBump_contDiff n)
      fun t ht x hx hmem => ?_
    have hxn : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_c : x ∈ Metric.closedBall (0 : Euc n) R := Metric.sphere_subset_closedBall hx
    have hLx : 10 < ‖L x‖ := hL_far x (le_of_eq hxn.symm)
    have hFL : ‖F x - L x‖ < 1 := by
      have h1 := hF_approx x hx_c
      have h2 := hfr_close_L x hx_c
      have htri := norm_add_le (F x - fr x) (fr x - L x)
      rw [sub_add_sub_cancel] at htri
      linarith
    have heq : (1 - t) • F x + t • L x - L x = (1 - t) • (F x - L x) := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdist_L : ‖(1 - t) • F x + t • L x - L x‖ < 1 := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hle1 : 1 - t ≤ 1 := by linarith [ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle1) hFL
    have hlt1 : ‖(1 - t) • F x + t • L x‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using stdBump_tsupport_subset n hmem
    have hsub := norm_sub_norm_le (L x) ((1 - t) • F x + t • L x)
    rw [norm_sub_rev] at hsub
    linarith
  have hdeg_L : approxDeg R L (stdBump n) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 :=
    hasGlobalDeg_linearEquiv L R hR_pos (fun x hx => lt_trans (by norm_num) (hL_far x hx))
      L L.contDiff (fun x _ => by simp)
  have h1eq : (1 : ℝ) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
    linarith
  by_contra hnot
  rw [if_neg hnot] at h1eq
  norm_num at h1eq

/- Section 6: Rademacher differentiability and bi-Lipschitz null-set pullback -/

private lemma exists_invertible_fderiv {n : ℕ} (f : Equiv.Perm (Euc n))
    (hf : IsBiLipschitz f) :
    ∃ (p : Euc n) (L : Euc n ≃L[ℝ] Euc n), HasFDerivAt f L.toContinuousLinearMap p := by
  rcases hf with ⟨K, hf_lip, hfinv_lip⟩
  have h1 : ∀ᵐ x ∂(volume : Measure (Euc n)), DifferentiableAt ℝ f x :=
    hf_lip.ae_differentiableAt
  have h2 : ∀ᵐ y ∂(volume : Measure (Euc n)), DifferentiableAt ℝ f.symm y :=
    hfinv_lip.ae_differentiableAt
  let N : Set (Euc n) := {y | ¬ DifferentiableAt ℝ f.symm y}
  have hN_zero : (volume : Measure (Euc n)) N = 0 := MeasureTheory.ae_iff.mp h2
  have hpre_eq : f ⁻¹' N = f.symm '' N := by
    ext x
    constructor
    · intro hx; exact ⟨f x, hx, f.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have hpre_zero : (volume : Measure (Euc n)) (f ⁻¹' N) = 0 := by
    rw [hpre_eq]
    have hvol : (Measure.hausdorffMeasure (Fintype.card (Fin n) : ℝ) : Measure (Euc n)) = volume :=
      hausdorffMeasure_pi_real
    have hle := hfinv_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card (Fin n))) N
    rw [hvol, hN_zero, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have h2' : ∀ᵐ x ∂(volume : Measure (Euc n)), DifferentiableAt ℝ f.symm (f x) :=
    MeasureTheory.ae_iff.mpr hpre_zero
  have hboth : ∀ᵐ x ∂(volume : Measure (Euc n)),
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ f.symm (f x) := h1.and h2'
  have hex : ∃ p : Euc n, DifferentiableAt ℝ f p ∧ DifferentiableAt ℝ f.symm (f p) := by
    by_contra hall
    push Not at hall
    have huniv : {x : Euc n | ¬ (DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ f.symm (f x))} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, not_and]
      exact hall x
    have hvol_univ : (volume : Measure (Euc n)) Set.univ = 0 := by
      rw [← huniv]
      exact MeasureTheory.ae_iff.mp hboth
    have hball_pos : 0 < (volume : Measure (Euc n)) (Metric.ball (0 : Euc n) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hball_le : (volume : Measure (Euc n)) (Metric.ball (0 : Euc n) 1) ≤
        (volume : Measure (Euc n)) Set.univ := measure_mono (Set.subset_univ _)
    rw [hvol_univ] at hball_le
    exact (not_le_of_gt hball_pos) hball_le
  obtain ⟨p, hfp, hfip⟩ := hex
  let A : Euc n →L[ℝ] Euc n := fderiv ℝ f p
  let B : Euc n →L[ℝ] Euc n := fderiv ℝ f.symm (f p)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (Euc n) := by
    have hcomp : HasFDerivAt (f.symm ∘ f) (B.comp A) p := hfip.hasFDerivAt.comp p hfp.hasFDerivAt
    have hid : (f.symm ∘ f : Euc n → Euc n) = id := funext f.symm_apply_apply
    rw [hid] at hcomp
    exact hcomp.unique (hasFDerivAt_id p)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (Euc n) := by
    have hfp' : DifferentiableAt ℝ f (f.symm (f p)) := by simpa using hfp
    have hcomp : HasFDerivAt (f ∘ f.symm) (A.comp B) (f p) :=
      (by simpa [A] using hfp'.hasFDerivAt : HasFDerivAt f A (f.symm (f p))).comp (f p) hfip.hasFDerivAt
    have hid : (f ∘ f.symm : Euc n → Euc n) = id := funext f.apply_symm_apply
    rw [hid] at hcomp
    exact hcomp.unique (hasFDerivAt_id (f p))
  let L : Euc n ≃L[ℝ] Euc n :=
    { toLinearMap := A.toLinearMap
      invFun := B
      left_inv := fun v => by
        change (B.comp A) v = v
        rw [hBA]; rfl
      right_inv := fun v => by
        change (A.comp B) v = v
        rw [hAB]; rfl
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  refine ⟨p, L, ?_⟩
  have hL_eq : L.toContinuousLinearMap = A := by ext v; rfl
  rw [hL_eq]
  exact hfp.hasFDerivAt

/- Section 7: Transport from EuclideanSpace ℝ (Fin n) to Euc n and main theorem -/

private lemma main_proof : OMA.R_mo_462318_R1.H2 := by
  intro n _ F hF_lip hF_top
  let e_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Euc n := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Euc n :=
    { toLinearEquiv := e_lin
      continuous_toFun := e_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  let conj : Equiv.Perm (EuclideanSpace ℝ (Fin n)) → Equiv.Perm (Euc n) :=
    fun g => (e.symm.toEquiv.trans g).trans e.toEquiv
  let f : Equiv.Perm (Euc n) := conj F
  have hf_lip : IsBiLipschitz f := by
    rcases hF_lip with ⟨K, hF1, hF2⟩
    let C : NNReal := ‖e.toContinuousLinearMap‖₊ * K * ‖e.symm.toContinuousLinearMap‖₊
    refine ⟨C, ?_, ?_⟩
    · have h1 : LipschitzWith (‖e.toContinuousLinearMap‖₊ * (K * ‖e.symm.toContinuousLinearMap‖₊))
          (fun x : Euc n => e (F (e.symm x))) :=
        e.toContinuousLinearMap.lipschitz.comp (hF1.comp e.symm.toContinuousLinearMap.lipschitz)
      change LipschitzWith C (fun x : Euc n => e (F (e.symm x)))
      simpa [C, mul_assoc] using h1
    · have h2 : LipschitzWith (‖e.toContinuousLinearMap‖₊ * (K * ‖e.symm.toContinuousLinearMap‖₊))
          (fun x : Euc n => e (F.symm (e.symm x))) :=
        e.toContinuousLinearMap.lipschitz.comp (hF2.comp e.symm.toContinuousLinearMap.lipschitz)
      change LipschitzWith C (fun x : Euc n => e (F.symm (e.symm x)))
      simpa [C, mul_assoc] using h2
  have hf_top : TopStable f := by
    have hconj_prod : ∀ l' : List (Equiv.Perm (EuclideanSpace ℝ (Fin n))),
        (l'.map conj).prod = conj l'.prod := by
      intro l'
      induction l' with
      | nil =>
        ext1 x; change x = e (e.symm x); simp
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
        ext1 x
        change e (a (e.symm (e (t.prod (e.symm x))))) = e (a (t.prod (e.symm x)))
        simp
    rcases hF_top with ⟨l, hl, hprod⟩
    refine ⟨l.map conj, ?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨G, hG, rfl⟩
      obtain ⟨⟨hGc1, hGc2⟩, ⟨U, hU, ⟨u, hu⟩, hfix⟩⟩ := hl G hG
      refine ⟨⟨e.continuous.comp (hGc1.comp e.symm.continuous),
          e.continuous.comp (hGc2.comp e.symm.continuous)⟩, ?_⟩
      refine ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, ⟨e u, by simpa using hu⟩, fun x hx => ?_⟩
      change e (G (e.symm x)) = x
      rw [hfix (e.symm x) hx, e.apply_symm_apply]
    · rw [hconj_prod l, hprod]
  obtain ⟨p₀, L₀, hf_deriv⟩ := exists_invertible_fderiv f hf_lip
  obtain ⟨hf_homeo, hfeq, hdeg⟩ := hasGlobalDeg_of_topStable hf_top
  rcases hf_lip with ⟨Kf, _, hfinv_lip⟩
  have hdet_pos₀ : 0 < LinearMap.det L₀.toLinearMap :=
    det_pos_of_hasFDerivAt f hfinv_lip hfeq hdeg hf_deriv
  let p : EuclideanSpace ℝ (Fin n) := e.symm p₀
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (e.trans L₀).trans e.symm
  refine ⟨p, L, ?_, ?_⟩
  · have hFeq : (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun x => e.symm (f (e x)) := by
      funext x
      change F x = e.symm (e (F (e.symm (e x))))
      simp
    rw [hFeq]
    have h1 : HasFDerivAt f L₀.toContinuousLinearMap (e p) := by
      simpa [p] using hf_deriv
    have h2 : HasFDerivAt (fun x => f (e x)) (L₀.toContinuousLinearMap.comp e.toContinuousLinearMap) p :=
      h1.comp p e.hasFDerivAt
    have h3 : HasFDerivAt (fun x => e.symm (f (e x)))
        (e.symm.toContinuousLinearMap.comp (L₀.toContinuousLinearMap.comp e.toContinuousLinearMap)) p :=
      e.symm.hasFDerivAt.comp p h2
    have hLeq : e.symm.toContinuousLinearMap.comp (L₀.toContinuousLinearMap.comp e.toContinuousLinearMap) =
        L.toContinuousLinearMap := by
      ext v; rfl
    rw [hLeq] at h3
    exact h3
  · have hconj : LinearMap.det (e_lin.symm.toLinearMap.comp (L₀.toLinearMap.comp e_lin.toLinearMap)) =
        LinearMap.det L₀.toLinearMap := by
      simpa [LinearEquiv.conj_apply] using LinearMap.det_conj L₀.toLinearMap e_lin.symm
    have hL_eq : L.toLinearMap = e_lin.symm.toLinearMap.comp (L₀.toLinearMap.comp e_lin.toLinearMap) := by
      ext v; rfl
    rw [hL_eq, hconj]
    exact hdet_pos₀

end

end OMA.Proof_mo_462318_R1_H2

theorem OMA.solution : OMA.R_mo_462318_R1.H2 :=
  OMA.Proof_mo_462318_R1_H2.main_proof
