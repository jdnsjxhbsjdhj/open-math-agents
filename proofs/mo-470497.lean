import OMAStatements.S_mo_470497
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Disproof of MathOverflow 470497

We disprove the proposed formula for the semisimplification of the normalized Jacquet module
$J_{P_a}(\mathrm{Ind}_{B_n(F)}^{\mathrm{Sp}_{2n}(F)} \chi)$ by exhibiting the counterexample
$F = \mathbb{Q}_2$, $n = 1$, $a = 1$, and smooth unramified character $\chi_0(t) = |t|_2^2$ on
$\mathrm{Sp}_2(\mathbb{Q}_2) = \mathrm{SL}_2(\mathbb{Q}_2)$.

- The symmetric-group shuffle set $S_{1,1} = \{\mathrm{id}\}$ is a singleton, so the proposed
  representation is $1$-dimensional with the Levi element
  $m(2) = \mathrm{diag}(2, 2^{-1}) \in \mathrm{GL}_1(\mathbb{Q}_2) \times
  \mathrm{Sp}_0(\mathbb{Q}_2)$
  acting by the scalar $\chi_0(2) = 1/4$. Consequently, if $J_{P_1}(\pi)$ had the same
  semisimplification, $(J_{P_1}(m(2)) - 1/4)^r$ would vanish on $J_{P_1}(\pi)$ for some
  $r \in \mathbb{N}$.
- On the other hand, integrating every $f \in \pi$ against additive Haar measure $\mu$ on
  $\mathbb{Q}_2$ along the open Bruhat cell $x \mapsto w u(x)$, where
  $w = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ is the Weyl sign-flip involution $e_1$ and
  $u(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \in U_1(\mathbb{Q}_2)$, converges absolutely
  (with tail decay $|x|_2^{-3}$ on dyadic shells) and defines a $U_1(\mathbb{Q}_2)$-invariant linear
  functional $\Lambda_w$ on $J_{P_1}(\pi)$ satisfying $\Lambda_w(J_{P_1}(m(2)) q) = 4\,\Lambda_w(q)$
  (corresponding to the missing Weyl-conjugate composition factor $\chi_0^{-1}$).
- Evaluating on a smooth vector supported on the open Bruhat cell over $\mathbb{Z}_2$ gives
  $\Lambda_w(q_0) = \mu(\mathbb{Z}_2) > 0$, contradicting $(15/4)^r \Lambda_w(q_0) = 0$.
-/

open scoped ENNReal

namespace Mo470497

open OMA.S_mo_470497 MeasureTheory

/-! ### Section 1: Disproof setup at `F = ℚ_[2]`, `n = 1`, `a = 1`, `χ(t) = |t|_2^2` -/

instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma padicTwo_isPadicField : IsPadicField 2 ℚ_[2] :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

lemma padicMod_two (x : ℚ_[2]) : padicMod 2 x = ‖x‖ := by
  simp [padicMod, Algebra.norm_self]

lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  simpa using (Padic.norm_p (p := 2))

lemma padic_ultrametric (x y : ℚ_[2]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  change (padicNormE (x + y) : ℝ) ≤ max (padicNormE x : ℝ) (padicNormE y : ℝ)
  exact_mod_cast padicNormE.nonarchimedean' x y

lemma norm_eq_of_sub_lt {x y : ℚ_[2]} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa [sub_add_cancel] using padic_ultrametric (x - y) y
  have hle : ‖x‖ ≤ ‖y‖ := h1.trans (max_eq_right h.le).le
  have h2 : ‖y‖ ≤ max ‖x - y‖ ‖x‖ := by
    have := padic_ultrametric (y - x) x
    simpa [norm_sub_rev, sub_add_cancel] using this
  rcases le_total ‖x - y‖ ‖x‖ with hle' | hlt'
  · exact le_antisymm hle (h2.trans (max_eq_right hle').le)
  · exact (not_lt_of_ge (h2.trans (max_eq_left hlt').le) h).elim

/-- Unramified smooth character `χ₀ : ℚ_[2]ˣ →* ℂˣ` defined by `χ₀(t) = |t|_2^2`. -/
noncomputable def chi0 : ℚ_[2]ˣ →* ℂˣ where
  toFun t := Units.mk0 (((‖(t : ℚ_[2])‖ ^ 2 : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr t.ne_zero)))
  map_one' := by ext; simp
  map_mul' a b := by ext; push_cast; simp [norm_mul, mul_pow]

lemma chi0_val (t : ℚ_[2]ˣ) : (chi0 t : ℂ) = ((‖(t : ℚ_[2])‖ ^ 2 : ℝ) : ℂ) := rfl

lemma charExtend_chi0 {x : ℚ_[2]} (hx : x ≠ 0) :
    charExtend chi0 x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  unfold charExtend
  rw [dif_neg hx]
  rfl

lemma chi0_isSmooth : IsSmoothChar chi0 := by
  rw [IsSmoothChar, IsLocallyConstant.iff_eventually_eq]
  intro t
  have ht_pos : 0 < ‖(t : ℚ_[2])‖ := norm_pos_iff.mpr t.ne_zero
  have hcont : Continuous (fun u : ℚ_[2]ˣ => (u : ℚ_[2])) := Units.continuous_val
  have hev : ∀ᶠ u : ℚ_[2]ˣ in nhds t, ‖(u : ℚ_[2]) - (t : ℚ_[2])‖ < ‖(t : ℚ_[2])‖ :=
    hcont.continuousAt.eventually (Metric.ball_mem_nhds (t : ℚ_[2]) ht_pos)
  filter_upwards [hev] with u hu
  ext
  simp only [chi0_val, norm_eq_of_sub_lt hu]

noncomputable def chiFam : Fin 1 → ℚ_[2]ˣ →* ℂˣ := fun _ => chi0

/-! ### Section 2: `Sp_2(ℚ_[2]) = SL_2(ℚ_[2])`, Borel, unipotent radical, and Levi action -/

abbrev Sp2 : Type := spSubgroup ℚ_[2] 1
abbrev GL1 : Type := Matrix.GeneralLinearGroup (Fin 1) ℚ_[2]
abbrev Sp0 : Type := spSubgroup ℚ_[2] 0
abbrev Levi1 : Type := LeviGroup ℚ_[2] 1 1

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  rcases v with _ | v
  · exact Or.inl rfl
  · rcases v with _ | v
    · exact Or.inr rfl
    · omega

lemma symplectic_iff_det_one (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) :
    M.transpose * symplecticForm ℚ_[2] 1 * M = symplecticForm ℚ_[2] 1 ↔
      M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h01
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    simp only [symplecticForm, Fin.isValue, Fin.val_zero, Fin.val_one] at h01
    norm_num at h01
    linear_combination h01
  · intro hdet
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply];
       rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two];
       simp only [symplecticForm, Fin.isValue, Fin.val_zero, Fin.val_one];
       norm_num)
    · ring
    · linear_combination hdet
    · linear_combination -hdet
    · ring

/-- Construct an element of `Sp_2(ℚ_[2])` from entries `a, b, c, d` with `a d - b c = 1`. -/
noncomputable def mkSp2 (a b c d : ℚ_[2]) (h : a * d - b * c = 1) : Sp2 :=
  ⟨⟨!![a, b; c, d], !![d, -b; -c, a],
    by
      ext i j; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination h
      · ring
      · ring
      · linear_combination h,
    by
      ext i j; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination h
      · ring
      · ring
      · linear_combination h⟩,
    show !![a, b; c, d].transpose * symplecticForm ℚ_[2] 1 * !![a, b; c, d] =
        symplecticForm ℚ_[2] 1 from
      (symplectic_iff_det_one !![a, b; c, d]).mpr (by simpa using h)⟩

/-- Unipotent element `u(x) = [[1, x], [0, 1]] ∈ U_1(ℚ_[2])`. -/
noncomputable def uniSp2 (x : ℚ_[2]) : Sp2 :=
  mkSp2 1 x 0 1 (by ring)

/-- Diagonal torus / Levi element `m(t) = [[t, 0], [0, t⁻¹]] ∈ B_1(ℚ_[2])`. -/
noncomputable def diagSp2 (t : ℚ_[2]ˣ) : Sp2 :=
  mkSp2 (t : ℚ_[2]) 0 0 ((t⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) (by simp)

/-- Upper-triangular Borel element `[[t, y], [0, t⁻¹]] ∈ B_1(ℚ_[2])`. -/
noncomputable def borelSp2 (t : ℚ_[2]ˣ) (y : ℚ_[2]) : Sp2 :=
  mkSp2 (t : ℚ_[2]) y 0 ((t⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) (by simp)

/-- Weyl sign-flip element `w = [[0, 1], [-1, 0]] ∈ Sp_2(ℚ_[2])` sending `t ↦ t⁻¹`. -/
noncomputable def weylSp2 : Sp2 :=
  mkSp2 0 1 (-1) 0 (by ring)

/-- Open Bruhat cell point `w · u(x) = [[0, 1], [-1, -x]] ∈ Sp_2(ℚ_[2])`. -/
noncomputable def bruhatSp2 (x : ℚ_[2]) : Sp2 :=
  mkSp2 0 1 (-1) (-x) (by ring)

lemma sp2_ext {g₁ g₂ : Sp2} (h : g₁.1.1 = g₂.1.1) : g₁ = g₂ :=
  Subtype.ext (Units.ext h)

lemma borelSp2_isSpBorel (t : ℚ_[2]ˣ) (y : ℚ_[2]) : IsSpBorel (borelSp2 t y) := by
  intro i j hji
  fin_cases i <;> fin_cases j <;> simp_all [borelSp2, mkSp2]

lemma isSpBorel_diag_ne_zero {b : Sp2} (hb : IsSpBorel b) : b.1.1 0 0 ≠ 0 := by
  have h10 : b.1.1 1 0 = 0 := hb 1 0 (show (0 : Fin 2) < 1 from Nat.zero_lt_one)
  have hdet := (symplectic_iff_det_one b.1.1).mp b.2
  rw [h10, mul_zero, sub_zero] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

lemma isSpBorel_inv_diag {b : Sp2} (hb : IsSpBorel b) :
    b.1.1 0 0 * b.1.1 1 1 = 1 ∧ b.1.1 1 0 = 0 := by
  have h10 : b.1.1 1 0 = 0 := hb 1 0 (show (0 : Fin 2) < 1 from Nat.zero_lt_one)
  have hdet := (symplectic_iff_det_one b.1.1).mp b.2
  rw [h10, mul_zero, sub_zero] at hdet
  exact ⟨hdet, h10⟩

lemma spInd_factor {b : Sp2} (hb : IsSpBorel b) :
    (spBorelHalfMod 2 b : ℂ) * (∏ i : Fin 1, charExtend (chiFam i) (spDiagEntry b i)) =
      ((‖b.1.1 0 0‖ ^ 3 : ℝ) : ℂ) := by
  have hne : b.1.1 0 0 ≠ 0 := isSpBorel_diag_ne_zero hb
  have hd : spDiagEntry b 0 = b.1.1 0 0 := rfl
  simp only [spBorelHalfMod, Fin.prod_univ_one, Fin.val_zero, Nat.sub_zero, pow_one,
    padicMod_two, hd, chiFam, charExtend_chi0 hne]
  push_cast
  ring

lemma uniSp2_isUnipotent (x : ℚ_[2]) : IsSpUnipotentRadical 1 1 (uniSp2 x) := by
  refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [parabolicBlock, uniSp2, mkSp2]
  · fin_cases i <;> fin_cases j <;> simp_all [parabolicBlock, uniSp2, mkSp2]

lemma isUnipotent_eq_uniSp2 {u : Sp2} (hu : IsSpUnipotentRadical 1 1 u) :
    u = uniSp2 (u.1.1 0 1) := by
  apply sp2_ext
  ext i j
  have h00 := hu.2 0 0 rfl
  have h11 := hu.2 1 1 rfl
  have h10 := hu.1 1 0 (by simp [parabolicBlock])
  fin_cases i <;> fin_cases j <;> simp_all [uniSp2, mkSp2]

/-- Extract the unit entry `g 0 0` from `g ∈ GL_1(ℚ_[2])`. -/
noncomputable def gl1Unit (g : GL1) : ℚ_[2]ˣ where
  val := g.1 0 0
  inv := (g⁻¹).1 0 0
  val_inv := by
    have h := congrFun (congrFun (Units.mul_inv g) 0) 0
    simpa [Matrix.mul_apply] using h
  inv_val := by
    have h := congrFun (congrFun (Units.inv_mul g) 0) 0
    simpa [Matrix.mul_apply] using h

lemma gl1Unit_one : gl1Unit 1 = 1 := by ext; rfl

lemma gl1Unit_mul (g₁ g₂ : GL1) : gl1Unit (g₁ * g₂) = gl1Unit g₁ * gl1Unit g₂ := by
  ext; simp [gl1Unit, Matrix.mul_apply]

lemma diagSp2_eq_leviMatrix (l : Levi1) :
    (diagSp2 (gl1Unit l.1)).1.1 = leviMatrix 1 1 l.1 l.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSp2, mkSp2, leviMatrix, gl1Unit]

lemma diagSp2_one : diagSp2 1 = 1 := by
  apply sp2_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagSp2, mkSp2]

lemma diagSp2_mul (t₁ t₂ : ℚ_[2]ˣ) : diagSp2 (t₁ * t₂) = diagSp2 t₁ * diagSp2 t₂ := by
  apply sp2_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSp2, mkSp2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma diagSp2_conj_uni (t : ℚ_[2]ˣ) (x : ℚ_[2]) :
    uniSp2 ((t : ℚ_[2]) ^ 2 * x) * diagSp2 t = diagSp2 t * uniSp2 x := by
  apply sp2_ext; ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp [uniSp2, diagSp2, mkSp2, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (t : ℚ_[2]) * (t : ℚ_[2])⁻¹ = 1 := mul_inv_cancel₀ t.ne_zero
  linear_combination (t : ℚ_[2]) * x * hinv

lemma spParabolicHalfMod_11 (g : GL1) :
    spParabolicHalfMod 2 1 1 g = ‖(gl1Unit g : ℚ_[2])‖ := by
  have hdet : g.det.1 = g.1 0 0 := by
    simp
  simp only [spParabolicHalfMod, hdet, padicMod_two, gl1Unit]
  norm_num

/-- Construct the actual normalized Jacquet representation `ρJ` for `(ℚ_[2], n = 1, a = 1, χ₀)`. -/
lemma jacquetKernel_map_le (t : ℚ_[2]ˣ) :
    jacquetKernel 2 1 1 chiFam ≤
      (jacquetKernel 2 1 1 chiFam).comap (spRightAct 2 chiFam (diagSp2 t)) := by
  unfold jacquetKernel
  rw [Submodule.span_le]
  rintro _ ⟨u, hu, f, rfl⟩
  change spRightAct 2 chiFam (diagSp2 t) (spRightAct 2 chiFam u f - f) ∈ jacquetKernel 2 1 1 chiFam
  rw [isUnipotent_eq_uniSp2 hu, map_sub]
  let u' := uniSp2 ((t : ℚ_[2]) ^ 2 * u.1.1 0 1)
  have hcomm : spRightAct 2 chiFam (diagSp2 t) (spRightAct 2 chiFam (uniSp2 (u.1.1 0 1)) f) =
      spRightAct 2 chiFam u' (spRightAct 2 chiFam (diagSp2 t) f) := by
    apply Subtype.ext; ext g₀
    change f.1 (g₀ * diagSp2 t * uniSp2 (u.1.1 0 1)) = f.1 (g₀ * u' * diagSp2 t)
    rw [mul_assoc, mul_assoc, diagSp2_conj_uni]
  rw [hcomm]
  exact Submodule.subset_span
    ⟨u', uniSp2_isUnipotent _, spRightAct 2 chiFam (diagSp2 t) f, rfl⟩

noncomputable def jacquetStep11 (l : Levi1) :
    Module.End ℂ (NormalizedJacquetSpace 2 1 1 chiFam) :=
  (((spParabolicHalfMod 2 1 1 l.1)⁻¹ : ℝ) : ℂ) •
    Submodule.mapQ (jacquetKernel 2 1 1 chiFam) (jacquetKernel 2 1 1 chiFam)
      (spRightAct 2 chiFam (diagSp2 (gl1Unit l.1))) (jacquetKernel_map_le (gl1Unit l.1))

lemma jacquetStep11_mkQ (l : Levi1) (f : spNormalizedInd 2 chiFam) :
    jacquetStep11 l (Submodule.mkQ (jacquetKernel 2 1 1 chiFam) f) =
      (((spParabolicHalfMod 2 1 1 l.1)⁻¹ : ℝ) : ℂ) •
        Submodule.mkQ (jacquetKernel 2 1 1 chiFam)
          (spRightAct 2 chiFam (diagSp2 (gl1Unit l.1)) f) := rfl

lemma jacquetStep11_one :
    jacquetStep11 1 = (1 : Module.End ℂ (NormalizedJacquetSpace 2 1 1 chiFam)) := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (jacquetKernel 2 1 1 chiFam) q
  have h1 := jacquetStep11_mkQ 1 f
  have hsc : (((spParabolicHalfMod 2 1 1 (1 : Levi1).1)⁻¹ : ℝ) : ℂ) = 1 := by
    change (((spParabolicHalfMod 2 1 1 (1 : GL1))⁻¹ : ℝ) : ℂ) = 1
    rw [spParabolicHalfMod_11, gl1Unit_one, Units.val_one, norm_one, inv_one, Complex.ofReal_one]
  have hvec : spRightAct 2 chiFam (diagSp2 (gl1Unit (1 : Levi1).1)) f = f := by
    change spRightAct 2 chiFam (diagSp2 (gl1Unit (1 : GL1))) f = f
    rw [gl1Unit_one, diagSp2_one]
    exact Subtype.ext (funext fun g₀ => congrArg f.1 (mul_one g₀))
  rw [h1, hsc, hvec, one_smul]; rfl

lemma jacquetStep11_mul (l₁ l₂ : Levi1) :
    jacquetStep11 (l₁ * l₂) = jacquetStep11 l₁ * jacquetStep11 l₂ := by
  have hsc : (((spParabolicHalfMod 2 1 1 (l₁ * l₂).1)⁻¹ : ℝ) : ℂ) =
      (((spParabolicHalfMod 2 1 1 l₂.1)⁻¹ : ℝ) : ℂ) *
        (((spParabolicHalfMod 2 1 1 l₁.1)⁻¹ : ℝ) : ℂ) := by
    change (((spParabolicHalfMod 2 1 1 (l₁.1 * l₂.1))⁻¹ : ℝ) : ℂ) = _
    rw [spParabolicHalfMod_11, spParabolicHalfMod_11, spParabolicHalfMod_11,
      gl1Unit_mul, Units.val_mul, norm_mul, mul_inv, Complex.ofReal_mul, mul_comm]
  refine LinearMap.ext fun q => ?_
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (jacquetKernel 2 1 1 chiFam) q
  let K := jacquetKernel 2 1 1 chiFam
  let c₂ : ℂ := (((spParabolicHalfMod 2 1 1 l₂.1)⁻¹ : ℝ) : ℂ)
  let c₁ : ℂ := (((spParabolicHalfMod 2 1 1 l₁.1)⁻¹ : ℝ) : ℂ)
  let f₂ := spRightAct 2 chiFam (diagSp2 (gl1Unit l₂.1)) f
  let f₁₂ := spRightAct 2 chiFam (diagSp2 (gl1Unit l₁.1)) f₂
  have hvec : spRightAct 2 chiFam (diagSp2 (gl1Unit (l₁ * l₂).1)) f = f₁₂ := by
    change spRightAct 2 chiFam (diagSp2 (gl1Unit (l₁.1 * l₂.1))) f = f₁₂
    rw [gl1Unit_mul, diagSp2_mul]
    exact Subtype.ext (funext fun g₀ => congrArg f.1 (mul_assoc g₀ _ _).symm)
  have hlhs : jacquetStep11 (l₁ * l₂) (K.mkQ f) = (c₂ * c₁) • K.mkQ f₁₂ := by
    rw [jacquetStep11_mkQ (l₁ * l₂) f, hsc, hvec]
  have hrhs : jacquetStep11 l₁ (jacquetStep11 l₂ (K.mkQ f)) = (c₂ * c₁) • K.mkQ f₁₂ := by
    change jacquetStep11 l₁ (c₂ • K.mkQ f₂) = (c₂ * c₁) • K.mkQ f₁₂
    exact ((jacquetStep11 l₁).map_smul c₂ (K.mkQ f₂)).trans (mul_smul c₂ c₁ (K.mkQ f₁₂)).symm
  exact hlhs.trans hrhs.symm

noncomputable def jacquetRep11 :
    Levi1 →* Module.End ℂ (NormalizedJacquetSpace 2 1 1 chiFam) where
  toFun := jacquetStep11
  map_one' := jacquetStep11_one
  map_mul' := jacquetStep11_mul

lemma jacquetRep11_isNormalized : IsNormalizedJacquetRep 2 1 1 chiFam jacquetRep11 := by
  intro l m hm f
  have hmeq : m = diagSp2 (gl1Unit l.1) := sp2_ext (hm.trans (diagSp2_eq_leviMatrix l).symm)
  rw [hmeq]; exact jacquetStep11_mkQ l f

/-! ### Section 3: The proposed RHS representation is 1-dimensional with `m(2)` acting by `1/4` -/

/-- Element `(2, 1) ∈ GL_1(ℚ_[2]) × Sp_0(ℚ_[2])`. -/
noncomputable def twoGL1 : GL1 :=
  ⟨!![(2 : ℚ_[2])], !![(2⁻¹ : ℚ_[2])],
    by ext i j; fin_cases i; fin_cases j; simp,
    by ext i j; fin_cases i; fin_cases j; simp⟩

noncomputable def twoLevi : Levi1 := (twoGL1, 1)

lemma gl1Unit_twoGL1 : (gl1Unit twoGL1 : ℚ_[2]) = 2 := rfl

lemma gl1_isGLBorel (b : GL1) : IsGLBorel b := by
  intro i j hji; fin_cases i; fin_cases j; exact (lt_irrefl 0 hji).elim

lemma sp0_eq_one (h : Sp0) : h = 1 := by
  apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i

lemma proposedRep_twoLevi_action
    (φ : ProposedJacquetSpace 2 1 1 le_rfl chiFam) :
    proposedJacquetRep 2 1 1 le_rfl chiFam twoLevi φ = ((1 / 4 : ℝ) : ℂ) • φ := by
  funext s
  have hs : s.1 = 1 := Subsingleton.elim s.1 1
  let ψ1 : Fin 1 → ℚ_[2]ˣ →* ℂˣ := fun i => chiFam (s.1 (Fin.castLE le_rfl i))
  have hact1 : glRightAct 2 ψ1 twoGL1 = ((1 / 4 : ℝ) : ℂ) • LinearMap.id := by
    apply LinearMap.ext; intro f; apply Subtype.ext; ext g
    have hcomm : g * twoGL1 = twoGL1 * g := by
      apply Units.ext; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_comm]
    change f.1 (g * twoGL1) = ((1 / 4 : ℝ) : ℂ) * f.1 g
    rw [hcomm, f.2.2 twoGL1 (gl1_isGLBorel twoGL1) g]
    have hmod : glBorelHalfMod 2 twoGL1 = 1 := by
      simp [glBorelHalfMod]
    have hch : ∏ i : Fin 1, charExtend (ψ1 i) (twoGL1.1 i i) = ((1 / 4 : ℝ) : ℂ) := by
      rw [Fin.prod_univ_one]
      change charExtend chi0 (twoGL1.1 0 0) = ((1 / 4 : ℝ) : ℂ)
      have h2 : twoGL1.1 0 0 = (2 : ℚ_[2]) := rfl
      have h2ne : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
      rw [h2, charExtend_chi0 h2ne, norm_two_padic]
      norm_num
    rw [hmod, hch, Complex.ofReal_one, one_mul]
  let ψ2 : Fin 0 → ℚ_[2]ˣ →* ℂˣ := fun j => chiFam (s.1 (tailFin le_rfl j))
  have hact2 : spRightAct 2 ψ2 (1 : Sp0) = LinearMap.id := by
    apply LinearMap.ext; intro f; apply Subtype.ext; ext h
    change f.1 (h * 1) = f.1 h; rw [mul_one]
  change TensorProduct.map (glRightAct 2 ψ1 twoGL1) (spRightAct 2 ψ2 1) (φ s) =
    ((1 / 4 : ℝ) : ℂ) • φ s
  rw [hact1, hact2]
  refine TensorProduct.induction_on (φ s) (by simp)
    (fun a b => by simp only [TensorProduct.map_tmul, LinearMap.smul_apply,
      LinearMap.id_apply, TensorProduct.smul_tmul'])
    (fun a b ha hb => by rw [map_add, smul_add, ha, hb])

/-- If `ρ₂ g` acts as scalar `c` on `V₂` and `SameSemisimplification ρ₁ ρ₂`, then `(ρ₁ g - c)^r = 0`
on `V₁` for some `r : ℕ`. -/
lemma nilpotent_of_sameSemisimplification {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : G →* Module.End ℂ V₁} {ρ₂ : G →* Module.End ℂ V₂}
    (hss : SameSemisimplification ρ₁ ρ₂) (g : G) (c : ℂ)
    (hscalar : ∀ v : V₂, ρ₂ g v = c • v) :
    ∃ r : ℕ, ∀ v : V₁, (((ρ₁ g - c • LinearMap.id : Module.End ℂ V₁) ^ r) v) = 0 := by
  obtain ⟨r, F₁, τ₁, F₂, τ₂, σ, hcs₁, hcs₂, heqv⟩ := hss
  rcases hcs₁ with ⟨hF₁_bot, hF₁_top, hF₁_mono, hF₁_inv, hF₁_q⟩
  rcases hcs₂ with ⟨_, _, _, hF₂_inv, hF₂_q⟩
  have hτ₂_sc : ∀ (j : Fin r) (q : Subquotient (F₂ j.castSucc) (F₂ j.succ)),
      τ₂ j g q = c • q := by
    intro j q
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
    have hw : ρ₂ g w.1 ∈ F₂ j.succ := hF₂_inv j.succ g w.1 w.2
    rw [(hF₂_q j).1 g w hw, ← map_smul]
    congr 1; apply Subtype.ext; exact hscalar w.1
  have hτ₁_sc : ∀ (k : Fin r) (q : Subquotient (F₁ k.castSucc) (F₁ k.succ)),
      τ₁ k g q = c • q := by
    intro k q
    obtain ⟨e, he⟩ := heqv k
    apply e.injective
    rw [he g q, hτ₂_sc (σ k) (e q), map_smul]
  let T : Module.End ℂ V₁ := ρ₁ g - c • LinearMap.id
  have hstep : ∀ (k : Fin r), ∀ v ∈ F₁ k.succ, T v ∈ F₁ k.castSucc := by
    intro k v hv
    have hgv : ρ₁ g v ∈ F₁ k.succ := hF₁_inv k.succ g v hv
    have hq := hτ₁_sc k (Submodule.mkQ _ ⟨v, hv⟩)
    rw [(hF₁_q k).1 g ⟨v, hv⟩ hgv, ← map_smul, ← sub_eq_zero, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    exact (show ρ₁ g v - c • v ∈ F₁ k.castSucc from hq)
  have hind : ∀ (m : ℕ) (hm : m ≤ r), ∀ v ∈ F₁ ⟨m, Nat.lt_succ_of_le hm⟩, (T ^ m) v = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ v hv
      have h0 : v ∈ (⊥ : Submodule ℂ V₁) := hF₁_bot ▸ hv
      simpa using h0
    | succ m ih =>
      intro hm v hv
      have hm' : m < r := hm
      have hTv : T v ∈ F₁ ⟨m, Nat.lt_succ_of_le hm'.le⟩ := hstep ⟨m, hm'⟩ v hv
      rw [pow_succ, Module.End.mul_apply]
      exact ih hm'.le (T v) hTv
  refine ⟨r, fun v => ?_⟩
  have htop : v ∈ F₁ (Fin.last r) := hF₁_top.symm ▸ Submodule.mem_top
  exact hind r le_rfl v htop

/-! ### Section 4: Additive Haar measure scaling on `ℚ_[2]` and the open Bruhat cell functional -/

/-- The unit ball `ℤ_[2] = {x : ℚ_[2] | ‖x‖ ≤ 1}` in `ℚ_[2]`. -/
def unitBall2 : Set ℚ_[2] := Metric.closedBall 0 1

lemma mem_unitBall2 (x : ℚ_[2]) : x ∈ unitBall2 ↔ ‖x‖ ≤ 1 := by
  simp [unitBall2, Metric.mem_closedBall, dist_zero_right]

lemma unitBall2_isOpen : IsOpen unitBall2 := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1, one_pos, fun y hy => ?_⟩
  rw [mem_unitBall2] at hx ⊢
  have hxy : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hna : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa [sub_add_cancel] using padic_ultrametric (y - x) x
  exact hna.trans (max_le hxy.le hx)

lemma unitBall2_isCompact : IsCompact unitBall2 :=
  isCompact_closedBall (0 : ℚ_[2]) 1

/-- Residue decomposition of `ℤ_[2]`: every `z` with `‖z‖ ≤ 1` satisfies either `‖z‖ ≤ 1/2` or
`‖z - 1‖ ≤ 1/2`. -/
lemma padicTwo_int_norm_le (m : ℤ) : ‖(m : ℚ_[2])‖ ≤ 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (padic_ultrametric (k : ℚ_[2]) 1).trans (max_le ih (by simp))
  | pred k ih =>
    push_cast
    rw [sub_eq_add_neg]
    exact (padic_ultrametric (-(k : ℚ_[2])) (-1)).trans (max_le (by simpa using ih) (by simp))

lemma padicTwo_even_int_norm {m : ℤ} (hm : 2 ∣ m) : ‖(m : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := by
  rcases hm with ⟨k, rfl⟩
  push_cast
  rw [norm_mul, norm_two_padic]
  have hk := padicTwo_int_norm_le k
  linarith

lemma padicTwo_odd_int_norm {m : ℤ} (hm : ¬ 2 ∣ m) : ‖(m : ℚ_[2])‖ = 1 := by
  refine le_antisymm (padicTwo_int_norm_le m) ?_
  have h1 : (1 : ℚ_[2]) = (m : ℚ_[2]) - ((m - 1 : ℤ) : ℚ_[2]) := by push_cast; ring
  have hev : 2 ∣ m - 1 := by omega
  have hle : (1 : ℝ) ≤ max ‖(m : ℚ_[2])‖ ‖((m - 1 : ℤ) : ℚ_[2])‖ := by
    have := padic_ultrametric (m : ℚ_[2]) (-((m - 1 : ℤ) : ℚ_[2]))
    rw [← sub_eq_add_neg, ← h1, norm_one, norm_neg] at this
    exact this
  have h2 := padicTwo_even_int_norm hev
  rcases le_total ‖(m : ℚ_[2])‖ ‖((m - 1 : ℤ) : ℚ_[2])‖ with h | h
  · linarith [hle.trans (max_eq_right h).le]
  · exact hle.trans (max_eq_left h).le

lemma padicTwo_dichotomy {z : ℚ_[2]} (hz : ‖z‖ ≤ 1) :
    ‖z‖ ≤ (1 / 2 : ℝ) ∨ ‖z - 1‖ ≤ (1 / 2 : ℝ) := by
  obtain ⟨q, hq⟩ :=
    Metric.mem_closure_range_iff.mp ((Padic.denseRange_ratCast (p := 2)) z) (1 / 2) (by norm_num)
  have hzq : ‖z - (q : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := by
    rw [dist_eq_norm] at hq; exact hq.le
  have hq_le : ‖(q : ℚ_[2])‖ ≤ 1 := by
    have := padic_ultrametric ((q : ℚ_[2]) - z) z
    rw [sub_add_cancel, norm_sub_rev] at this
    exact this.trans (max_le (by linarith) hz)
  have hq_eq : (q : ℚ_[2]) = (q.num : ℚ_[2]) / (q.den : ℚ_[2]) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hden_odd : ¬ (2 : ℤ) ∣ (q.den : ℤ) := by
    intro hdvd
    have hnum_odd : ¬ (2 : ℤ) ∣ q.num := by
      intro hn
      have h2d : 2 ∣ q.den := by exact_mod_cast hdvd
      have h2n : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp hn
      have hcop := q.reduced.gcd_eq_one
      have : 2 ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd h2n h2d
      omega
    have hnn : ‖(q.num : ℚ_[2])‖ = 1 := padicTwo_odd_int_norm hnum_odd
    have hdn : ‖((q.den : ℤ) : ℚ_[2])‖ ≤ 1 / 2 := padicTwo_even_int_norm hdvd
    have hd_pos : 0 < ‖(q.den : ℚ_[2])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz)
    rw [hq_eq, norm_div, hnn, div_le_one hd_pos] at hq_le
    have hdn' : ‖(q.den : ℚ_[2])‖ ≤ 1 / 2 := by simpa using hdn
    linarith
  have hden_norm : ‖(q.den : ℚ_[2])‖ = 1 := by
    simpa using padicTwo_odd_int_norm hden_odd
  by_cases hnum_ev : (2 : ℤ) ∣ q.num
  · left
    have hqn : ‖(q : ℚ_[2])‖ ≤ 1 / 2 := by
      rw [hq_eq, norm_div, hden_norm, div_one]; exact padicTwo_even_int_norm hnum_ev
    exact (by simpa [sub_add_cancel] using padic_ultrametric (z - q) q :
      ‖z‖ ≤ max ‖z - q‖ ‖(q : ℚ_[2])‖).trans (max_le hzq hqn)
  · right
    have hdiff_ev : (2 : ℤ) ∣ q.num - (q.den : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero] at hnum_ev hden_odd ⊢
      omega
    have hq1 : ‖(q : ℚ_[2]) - 1‖ ≤ 1 / 2 := by
      have hd_ne : (q.den : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have heq : (q : ℚ_[2]) - 1 = ((q.num - (q.den : ℤ) : ℤ) : ℚ_[2]) / (q.den : ℚ_[2]) := by
        rw [hq_eq, div_sub_one hd_ne]; push_cast; rfl
      rw [heq, norm_div, hden_norm, div_one]; exact padicTwo_even_int_norm hdiff_ev
    have htri : ‖z - 1‖ ≤ max ‖z - q‖ ‖(q : ℚ_[2]) - 1‖ := by
      simpa [sub_add_sub_cancel] using padic_ultrametric (z - q) ((q : ℚ_[2]) - 1)
    exact htri.trans (max_le hzq hq1)

lemma padicTwo_ball_decomp :
    {x : ℚ_[2] | ‖x‖ ≤ 2} = unitBall2 ∪ (fun x => x + (2⁻¹ : ℚ_[2])) '' unitBall2 ∧
      Disjoint unitBall2 ((fun x => x + (2⁻¹ : ℚ_[2])) '' unitBall2) := by
  have hnorm_inv : ‖(2⁻¹ : ℚ_[2])‖ = 2 := by rw [norm_inv, norm_two_padic]; norm_num
  refine ⟨?_, ?_⟩
  · ext x; constructor
    · intro hx
      have h2x : ‖(2 : ℚ_[2]) * x‖ ≤ 1 := by
        rw [norm_mul, norm_two_padic]; have : ‖x‖ ≤ 2 := hx; linarith
      rcases padicTwo_dichotomy h2x with hle | hle
      · left; rw [mem_unitBall2]
        rw [norm_mul, norm_two_padic] at hle; linarith
      · right
        refine ⟨x - 2⁻¹, ?_, by ring⟩
        rw [mem_unitBall2]
        have heq : (2 : ℚ_[2]) * x - 1 = 2 * (x - 2⁻¹) := by
          rw [mul_sub, mul_inv_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)]
        rw [heq, norm_mul, norm_two_padic] at hle; linarith
    · rintro (hx | ⟨u, hu, rfl⟩)
      · rw [mem_unitBall2] at hx; show ‖x‖ ≤ 2; linarith
      · rw [mem_unitBall2] at hu; show ‖u + 2⁻¹‖ ≤ 2
        exact (padic_ultrametric u 2⁻¹).trans (max_le (by linarith) hnorm_inv.le)
  · refine Set.disjoint_left.mpr fun x hx ⟨u, hu, hux⟩ => ?_
    rw [mem_unitBall2] at hx hu
    have hdiff : (2⁻¹ : ℚ_[2]) = x - u := by rw [← hux]; ring
    have hle : ‖(2⁻¹ : ℚ_[2])‖ ≤ 1 := by
      rw [hdiff, sub_eq_add_neg]
      exact (padic_ultrametric x (-u)).trans (max_le hx (by simpa using hu))
    linarith

lemma addHaar_map_mul_two
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure] :
    Measure.map (fun x : ℚ_[2] => (2 : ℚ_[2]) * x) μ = (2 : ℝ≥0∞) • μ := by
  let h2 : ℚ_[2] ≃ₜ ℚ_[2] := Homeomorph.mulLeft₀ (2 : ℚ_[2]) (by norm_num)
  let ν : Measure ℚ_[2] := Measure.map h2 μ
  have hν_inv : ν.IsAddLeftInvariant := ⟨fun a => by
    ext S hS
    rw [Measure.map_apply (measurable_const_add a) hS,
      Measure.map_apply h2.continuous.measurable ((measurable_const_add a) hS),
      Measure.map_apply h2.continuous.measurable hS]
    have hpre : h2 ⁻¹' ((fun x => a + x) ⁻¹' S) = (fun x => 2⁻¹ * a + x) ⁻¹' (h2 ⁻¹' S) := by
      ext x
      change (2 : ℚ_[2]) * x ∈ (fun y => a + y) ⁻¹' S ↔
        (2 : ℚ_[2]) * ((2⁻¹ : ℚ_[2]) * a + x) ∈ S
      have heq : (2 : ℚ_[2]) * ((2⁻¹ : ℚ_[2]) * a + x) = a + 2 * x := by
        rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0), one_mul]
      rw [heq]; rfl
    rw [hpre, ← Measure.map_apply (measurable_const_add (2⁻¹ * a))
      (h2.continuous.measurable hS), map_add_left_eq_self]⟩
  have hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [Measure.map_apply h2.continuous.measurable hK.isClosed.measurableSet]
    have hK' : IsCompact (h2 ⁻¹' K) := by
      have : h2 ⁻¹' K = h2.symm '' K := by
        ext x; exact ⟨fun hx => ⟨h2 x, hx, h2.symm_apply_apply x⟩,
          by rintro ⟨y, hy, rfl⟩; change h2 (h2.symm y) ∈ K; rwa [h2.apply_symm_apply]⟩
      rw [this]; exact hK.image h2.symm.continuous
    exact hK'.measure_lt_top⟩
  have hν_pos : ν.IsOpenPosMeasure := ⟨fun U hU hne => by
    rw [Measure.map_apply h2.continuous.measurable hU.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact ((hU.preimage h2.continuous).measure_pos μ
      ⟨h2.symm y, by simpa using hy⟩).ne'⟩
  have hν_haar : ν.IsAddHaarMeasure :=
    { toIsAddLeftInvariant := hν_inv
      toIsFiniteMeasureOnCompacts := hν_fin
      toIsOpenPosMeasure := hν_pos }
  have hsmul : ν = ν.addHaarScalarFactor μ • μ :=
    Measure.isAddLeftInvariant_eq_smul_of_regular ν μ
  have hU_pos : 0 < μ unitBall2 :=
    unitBall2_isOpen.measure_pos μ ⟨0, by simp [mem_unitBall2]⟩
  have hU_fin : μ unitBall2 < ⊤ := unitBall2_isCompact.measure_lt_top
  have hνU : ν unitBall2 = 2 * μ unitBall2 := by
    rw [Measure.map_apply h2.continuous.measurable unitBall2_isOpen.measurableSet]
    have hpre : h2 ⁻¹' unitBall2 = {x : ℚ_[2] | ‖x‖ ≤ 2} := by
      ext x
      simp only [Set.mem_preimage, mem_unitBall2]
      change ‖(2 : ℚ_[2]) * x‖ ≤ 1 ↔ ‖x‖ ≤ 2
      rw [norm_mul, norm_two_padic]
      constructor <;> intro h <;> linarith
    obtain ⟨huni, hdisj⟩ := padicTwo_ball_decomp
    have htr_eq : (fun x : ℚ_[2] => x + 2⁻¹) '' unitBall2 =
        (fun x : ℚ_[2] => x + (-2⁻¹)) ⁻¹' unitBall2 := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; change u + 2⁻¹ + -2⁻¹ ∈ unitBall2
        rw [add_neg_cancel_right]; exact hu
      · intro hx; exact ⟨x + -2⁻¹, hx, by ring⟩
    have htr_m : MeasurableSet ((fun x : ℚ_[2] => x + 2⁻¹) '' unitBall2) := by
      rw [htr_eq]; exact (measurable_add_const _) unitBall2_isOpen.measurableSet
    have htr_μ : μ ((fun x : ℚ_[2] => x + 2⁻¹) '' unitBall2) = μ unitBall2 := by
      rw [htr_eq, ← Measure.map_apply (measurable_add_const _) unitBall2_isOpen.measurableSet,
        map_add_right_eq_self]
    rw [hpre, huni, measure_union hdisj htr_m, htr_μ, two_mul]
  have hscal : (ν.addHaarScalarFactor μ : ℝ≥0∞) = 2 := by
    have hev := congrArg (fun m : Measure ℚ_[2] => m unitBall2) hsmul
    rw [hνU, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hev
    exact (ENNReal.mul_left_inj hU_pos.ne' hU_fin.ne).mp hev.symm
  change ν = (2 : ℝ≥0∞) • μ
  rw [hsmul, ENNReal.smul_def, ← hscal, ← ENNReal.smul_def]

lemma addHaar_ball_two_pow
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure] (k : ℕ) :
    μ {x : ℚ_[2] | ‖x‖ ≤ (2 : ℝ) ^ k} = (2 : ℝ≥0∞) ^ k * μ unitBall2 := by
  induction k with
  | zero => simp [unitBall2, Metric.closedBall, dist_zero_right]
  | succ k ih =>
    have hmap := congrArg (fun m : Measure ℚ_[2] => m {x : ℚ_[2] | ‖x‖ ≤ (2 : ℝ) ^ k})
      (addHaar_map_mul_two μ)
    have hm : MeasurableSet {x : ℚ_[2] | ‖x‖ ≤ (2 : ℝ) ^ k} :=
      isClosed_le continuous_norm continuous_const |>.measurableSet
    rw [Measure.map_apply (continuous_const_mul _).measurable hm,
      Measure.smul_apply, smul_eq_mul, ih] at hmap
    have hpre : (fun x : ℚ_[2] => (2 : ℚ_[2]) * x) ⁻¹' {x : ℚ_[2] | ‖x‖ ≤ (2 : ℝ) ^ k} =
        {x : ℚ_[2] | ‖x‖ ≤ (2 : ℝ) ^ (k + 1)} := by
      ext x; change ‖(2 : ℚ_[2]) * x‖ ≤ (2 : ℝ) ^ k ↔ ‖x‖ ≤ (2 : ℝ) ^ (k + 1)
      rw [norm_mul, norm_two_padic, pow_succ]; constructor <;> intro h <;> linarith
    rw [hpre] at hmap
    rw [hmap, pow_succ', mul_assoc]

lemma integral_comp_div_four
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure]
    {φ : ℚ_[2] → ℂ} (hφ : Integrable φ μ) :
    ∫ x : ℚ_[2], φ ((4⁻¹ : ℚ_[2]) * x) ∂μ = ((1 / 4 : ℝ) : ℂ) * ∫ x : ℚ_[2], φ x ∂μ := by
  have hmap2 := addHaar_map_mul_two μ
  have hmap4 : Measure.map (fun x : ℚ_[2] => (4 : ℚ_[2]) * x) μ = (4 : ℝ≥0∞) • μ := by
    have hcomp : (fun x : ℚ_[2] => (4 : ℚ_[2]) * x) =
        (fun x : ℚ_[2] => (2 : ℚ_[2]) * x) ∘ (fun x : ℚ_[2] => (2 : ℚ_[2]) * x) := by
      ext x; simp only [Function.comp_apply]; ring
    have hm2 : Measurable (fun x : ℚ_[2] => (2 : ℚ_[2]) * x) :=
      (continuous_const_mul _).measurable
    rw [hcomp, ← Measure.map_map hm2 hm2, hmap2, Measure.map_smul, hmap2, smul_smul]
    norm_num
  have hmap_inv : Measure.map (fun x : ℚ_[2] => (4⁻¹ : ℚ_[2]) * x) μ =
      (4⁻¹ : ℝ≥0∞) • μ := by
    have hm4 : Measurable (fun x : ℚ_[2] => (4 : ℚ_[2]) * x) :=
      (continuous_const_mul _).measurable
    have hm4i : Measurable (fun x : ℚ_[2] => (4⁻¹ : ℚ_[2]) * x) :=
      (continuous_const_mul _).measurable
    have := congrArg (Measure.map (fun x : ℚ_[2] => (4⁻¹ : ℚ_[2]) * x)) hmap4
    rw [Measure.map_map hm4i hm4, Measure.map_smul] at this
    have h4ne : (4 : ℚ_[2]) ≠ 0 := by
      rw [show (4 : ℚ_[2]) = 2 * 2 by ring]; exact mul_ne_zero two_ne_zero two_ne_zero
    have hid : ((fun x : ℚ_[2] => (4⁻¹ : ℚ_[2]) * x) ∘ fun x : ℚ_[2] => (4 : ℚ_[2]) * x) = id := by
      ext x; simp only [Function.comp_apply, id_eq, ← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
    rw [hid, Measure.map_id] at this
    have hsc := congrArg (fun m : Measure ℚ_[2] => (4⁻¹ : ℝ≥0∞) • m) this
    rw [smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul] at hsc
    exact hsc.symm
  have hasm : AEStronglyMeasurable φ (Measure.map (fun x : ℚ_[2] => (4⁻¹ : ℚ_[2]) * x) μ) := by
    rw [hmap_inv]; exact (hφ.smul_measure (by norm_num)).aestronglyMeasurable
  have hint : ∫ y : ℚ_[2], φ y ∂(Measure.map (fun x : ℚ_[2] => (4⁻¹ : ℚ_[2]) * x) μ) =
      ∫ x : ℚ_[2], φ ((4⁻¹ : ℚ_[2]) * x) ∂μ :=
    integral_map (continuous_const_mul _).aemeasurable hasm
  rw [← hint, hmap_inv, integral_smul_measure, Complex.real_smul]
  congr 1
  have h4 : (4⁻¹ : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by norm_num
  rw [h4]

/-- Bruhat factorization `[[0, 1], [-1, -x]] = [[-x⁻¹, 1], [0, -x]] · [[1, 0], [x⁻¹, 1]]`
for `x ≠ 0`. -/
lemma bruhat_factor {x : ℚ_[2]} (hx : x ≠ 0) :
    bruhatSp2 x = borelSp2 (Units.mk0 (-x) (neg_ne_zero.mpr hx))⁻¹ 1 *
      mkSp2 1 0 x⁻¹ 1 (by ring) := by
  apply sp2_ext; ext i j
  have hux : (((Units.mk0 (-x) (neg_ne_zero.mpr hx))⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) = -x⁻¹ := by
    change (-x)⁻¹ = -x⁻¹; rw [inv_neg]
  have hux2 : ((((Units.mk0 (-x) (neg_ne_zero.mpr hx))⁻¹)⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) = -x := by
    rw [inv_inv]; rfl
  fin_cases i <;> fin_cases j <;>
    simp [bruhatSp2, borelSp2, mkSp2, Matrix.mul_apply, Fin.sum_univ_two, hux,
      mul_inv_cancel₀ hx]

/-- For every `f ∈ Ind_{B_1}^{Sp_2(ℚ_[2])}(χ₀)`, `x ↦ f(w · u(x))` is `μ`-integrable on `ℚ_[2]`. -/
lemma bruhat_slice_integrable
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure]
    (f : spNormalizedInd 2 chiFam) :
    Integrable (fun x : ℚ_[2] => f.1 (bruhatSp2 x)) μ := by
  have hcont_br : Continuous bruhatSp2 := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · refine continuous_matrix fun i j => ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl
      exacts [continuous_const, continuous_const, continuous_const, continuous_neg]
    · refine continuous_matrix fun i j => ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl
      exacts [continuous_neg, continuous_const, continuous_const, continuous_const]
  have hcont_φ : Continuous (fun x : ℚ_[2] => f.1 (bruhatSp2 x)) :=
    f.2.1.continuous.comp hcont_br
  -- Lower unipotent `z ↦ [[1, 0], [z, 1]]` is continuous and sends `0` to `1`.
  let low : ℚ_[2] → Sp2 := fun z => mkSp2 1 0 z 1 (by ring)
  have hcont_low : Continuous low := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · refine continuous_matrix fun i j => ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl
      exacts [continuous_const, continuous_const, continuous_id, continuous_const]
    · refine continuous_matrix fun i j => ?_
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl
      exacts [continuous_const, continuous_const, continuous_neg, continuous_const]
  have hlow0 : low 0 = 1 := by
    apply sp2_ext; ext i j; fin_cases i <;> fin_cases j <;> simp [low, mkSp2]
  have hev1 : ∀ᶠ z : ℚ_[2] in nhds 0, f.1 (low z) = f.1 1 := by
    have hlc : ∀ᶠ g : Sp2 in nhds 1, f.1 g = f.1 1 :=
      (f.2.1 {f.1 1}).mem_nhds rfl
    exact (hcont_low.continuousAt.eventually (hlow0.symm ▸ hlc)).mono fun _ hz =>
      hz.trans (congrArg f.1 hlow0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ((2 : ℝ) ^ K)⁻¹ < δ := by
    obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
    refine ⟨K, ?_⟩
    have h2K : δ⁻¹ < (2 : ℝ) ^ K := hK.trans_le (by
      have : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
      exact this)
    rw [inv_lt_comm₀ (by positivity) hδ]; exact h2K
  -- Decay outside the compact ball `B_K = {x | ‖x‖ ≤ 2^K}`: `‖φ x‖ = ‖x‖⁻³ ‖f 1‖`.
  have hdecay : ∀ x : ℚ_[2], (2 : ℝ) ^ K < ‖x‖ →
      ‖f.1 (bruhatSp2 x)‖ = ‖x‖⁻¹ ^ 3 * ‖f.1 1‖ := by
    intro x hx
    have hpos_x : 0 < ‖x‖ := lt_trans (by positivity) hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hpos_x.ne'
    have hinv_lt : ‖x⁻¹‖ < δ := by
      rw [norm_inv]
      exact (inv_strictAnti₀ (by positivity) hx).trans hK
    have hflow : f.1 (low x⁻¹) = f.1 1 := hball (by simpa [dist_zero_right] using hinv_lt)
    rw [bruhat_factor hx0,
      f.2.2 _ (borelSp2_isSpBorel _ _) (low x⁻¹), spInd_factor (borelSp2_isSpBorel _ _),
      hflow, norm_mul, Complex.norm_real]
    have hdiag : ‖(borelSp2 (Units.mk0 (-x) (neg_ne_zero.mpr hx0))⁻¹ 1).1.1 0 0‖ = ‖x‖⁻¹ := by
      change ‖(-x)⁻¹‖ = ‖x‖⁻¹; rw [norm_inv, norm_neg]
    rw [hdiag, Real.norm_of_nonneg (by positivity)]
  refine ⟨hcont_φ.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  let BK : Set ℚ_[2] := {x | ‖x‖ ≤ (2 : ℝ) ^ K}
  have hBK_m : MeasurableSet BK := (isClosed_le continuous_norm continuous_const).measurableSet
  have hBK_cpt : IsCompact BK := by
    simpa [BK, Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℚ_[2]) (2 ^ K)
  -- Split into compact ball `BK` and countable dyadic shells `Sh m = {2^(K+m) < ‖x‖ ≤ 2^(K+m+1)}`.
  let Sh : ℕ → Set ℚ_[2] := fun m =>
    {x | (2 : ℝ) ^ (K + m) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (K + m + 1)}
  have hSh_m : ∀ m, MeasurableSet (Sh m) := fun m =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hBKc : BKᶜ = ⋃ m, Sh m := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion]
    change ¬ ‖x‖ ≤ (2 : ℝ) ^ K ↔ ∃ m, (2 : ℝ) ^ (K + m) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (K + m + 1)
    rw [not_le]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      have hex : ∃ m : ℕ, ‖x‖ ≤ (2 : ℝ) ^ (K + m + 1) := by
        refine ⟨N, hN.le.trans ?_⟩
        have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      classical
      let m₀ := Nat.find hex
      refine ⟨m₀, ?_, Nat.find_spec hex⟩
      rcases hm₀ : m₀ with _ | m'
      · simpa using hx
      · have hlt : m' < m₀ := by omega
        exact lt_of_not_ge (Nat.find_min hex hlt)
    · rintro ⟨m, h1, _⟩
      exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right K m)) h1
  rw [← lintegral_add_compl _ hBK_m]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Bounded continuous function on compact ball `BK`.
    obtain ⟨x₀, _, hmax⟩ := hBK_cpt.exists_isMaxOn
      ⟨0, by show ‖(0 : ℚ_[2])‖ ≤ (2 : ℝ) ^ K; rw [norm_zero]; positivity⟩
      (continuous_norm.comp hcont_φ).continuousOn
    let M : ℝ := ‖f.1 (bruhatSp2 x₀)‖
    calc ∫⁻ x in BK, ‖f.1 (bruhatSp2 x)‖ₑ ∂μ
        ≤ ∫⁻ _ in BK, ENNReal.ofReal M ∂μ :=
          setLIntegral_mono measurable_const fun x hx => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hmax hx)
      _ = ENNReal.ofReal M * μ BK := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBK_cpt.measure_lt_top
  · -- Geometric tail on dyadic shells `Sh m`.
    rw [hBKc]
    calc ∫⁻ x in ⋃ m, Sh m, ‖f.1 (bruhatSp2 x)‖ₑ ∂μ
        ≤ ∑' m, ∫⁻ x in Sh m, ‖f.1 (bruhatSp2 x)‖ₑ ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' m, (ENNReal.ofReal ‖f.1 1‖ * μ unitBall2 * ((4⁻¹ : ℝ≥0∞) ^ K * 2)) *
            (4⁻¹ : ℝ≥0∞) ^ m := ENNReal.tsum_le_tsum fun m => by
          have hbound : ∀ x ∈ Sh m,
              ‖f.1 (bruhatSp2 x)‖ₑ ≤
                ENNReal.ofReal ‖f.1 1‖ * ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 := by
            intro x hx
            have hKx : (2 : ℝ) ^ K < ‖x‖ :=
              lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right K m)) hx.1
            rw [← ofReal_norm, hdecay x hKx, mul_comm,
              ENNReal.ofReal_mul (norm_nonneg _)]
            refine mul_le_mul' le_rfl ?_
            have hle : ‖x‖⁻¹ ^ 3 ≤ ((2 : ℝ) ^ (K + m))⁻¹ ^ 3 :=
              pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hx.1.le) 3
            refine (ENNReal.ofReal_le_ofReal hle).trans ?_
            rw [ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          have hμSh : μ (Sh m) ≤ (2 : ℝ≥0∞) ^ (K + m + 1) * μ unitBall2 :=
            (measure_mono fun x (hx : x ∈ Sh m) => hx.2).trans_eq
              (addHaar_ball_two_pow μ (K + m + 1))
          calc ∫⁻ x in Sh m, ‖f.1 (bruhatSp2 x)‖ₑ ∂μ
              ≤ ∫⁻ _ in Sh m, ENNReal.ofReal ‖f.1 1‖ * ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 ∂μ :=
                setLIntegral_mono measurable_const hbound
            _ = ENNReal.ofReal ‖f.1 1‖ * ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 * μ (Sh m) := by
                rw [lintegral_const, Measure.restrict_apply_univ]
            _ ≤ ENNReal.ofReal ‖f.1 1‖ * ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 *
                  ((2 : ℝ≥0∞) ^ (K + m + 1) * μ unitBall2) :=
                mul_le_mul' le_rfl hμSh
            _ = (ENNReal.ofReal ‖f.1 1‖ * μ unitBall2 * ((4⁻¹ : ℝ≥0∞) ^ K * 2)) *
                  (4⁻¹ : ℝ≥0∞) ^ m := by
                have halg : ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 * (2 : ℝ≥0∞) ^ (K + m + 1) =
                    (4⁻¹ : ℝ≥0∞) ^ K * 2 * (4⁻¹ : ℝ≥0∞) ^ m := by
                  have hne : (2 : ℝ≥0∞) ^ (K + m) ≠ 0 := pow_ne_zero _ (by norm_num)
                  have htop : (2 : ℝ≥0∞) ^ (K + m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
                  rw [pow_succ (2 : ℝ≥0∞) (K + m),
                    show ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 =
                      ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 2 * ((2 : ℝ≥0∞) ^ (K + m))⁻¹ by ring,
                    mul_assoc (((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 2),
                    ← mul_assoc ((2 : ℝ≥0∞) ^ (K + m))⁻¹,
                    ENNReal.inv_mul_cancel hne htop, one_mul,
                    ← ENNReal.inv_pow, ← pow_mul, mul_comm (K + m) 2, pow_mul,
                    show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, ENNReal.inv_pow, pow_add]
                  ring
                calc ENNReal.ofReal ‖f.1 1‖ * ((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 *
                      ((2 : ℝ≥0∞) ^ (K + m + 1) * μ unitBall2)
                    = ENNReal.ofReal ‖f.1 1‖ * μ unitBall2 *
                        (((2 : ℝ≥0∞) ^ (K + m))⁻¹ ^ 3 * (2 : ℝ≥0∞) ^ (K + m + 1)) := by ring
                  _ = _ := by rw [halg]; ring
      _ < ⊤ := by
          rw [ENNReal.tsum_mul_left]
          refine ENNReal.mul_lt_top ?_ ?_
          · refine ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top unitBall2_isCompact.measure_lt_top)
              (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) (by norm_num))
          · rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
            exact tsub_pos_of_lt (by norm_num : (4⁻¹ : ℝ≥0∞) < 1)

/-- Open Bruhat cell `U_1`-invariant linear functional `Λ_w(f) = ∫_{ℚ_2} f(w · u(x)) dμ(x)`. -/
noncomputable def bruhatFunctional
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure] :
    spNormalizedInd 2 chiFam →ₗ[ℂ] ℂ where
  toFun f := ∫ x : ℚ_[2], f.1 (bruhatSp2 x) ∂μ
  map_add' f₁ f₂ := integral_add (bruhat_slice_integrable μ f₁) (bruhat_slice_integrable μ f₂)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    exact integral_smul c (fun x => f.1 (bruhatSp2 x))

lemma bruhatSp2_mul_uni (x y : ℚ_[2]) : bruhatSp2 x * uniSp2 y = bruhatSp2 (x + y) := by
  apply sp2_ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bruhatSp2, uniSp2, mkSp2, Matrix.mul_apply, Fin.sum_univ_two]

lemma bruhatSp2_mul_two (x : ℚ_[2]) :
    bruhatSp2 x * diagSp2 (gl1Unit twoGL1) =
      diagSp2 (gl1Unit twoGL1)⁻¹ * bruhatSp2 ((4⁻¹ : ℚ_[2]) * x) := by
  apply sp2_ext; ext i j
  have h2 : (gl1Unit twoGL1 : ℚ_[2]) = 2 := rfl
  have h2i : (((gl1Unit twoGL1)⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) = 2⁻¹ := rfl
  have h2ii : ((((gl1Unit twoGL1)⁻¹)⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) = 2 := by rw [inv_inv]; rfl
  fin_cases i <;> fin_cases j <;>
    simp [bruhatSp2, diagSp2, mkSp2, Matrix.mul_apply, Fin.sum_univ_two, h2, h2i]
  ring

lemma bruhatFunctional_vanishes_on_kernel
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure] :
    jacquetKernel 2 1 1 chiFam ≤ LinearMap.ker (bruhatFunctional μ) := by
  unfold jacquetKernel
  rw [Submodule.span_le]
  rintro _ ⟨u, hu, f, rfl⟩
  change bruhatFunctional μ (spRightAct 2 chiFam u f - f) = 0
  rw [map_sub, sub_eq_zero, isUnipotent_eq_uniSp2 hu]
  change ∫ x : ℚ_[2], f.1 (bruhatSp2 x * uniSp2 (u.1.1 0 1)) ∂μ =
    ∫ x : ℚ_[2], f.1 (bruhatSp2 x) ∂μ
  simp_rw [bruhatSp2_mul_uni]
  exact integral_add_right_eq_self (fun x => f.1 (bruhatSp2 x)) (u.1.1 0 1)

/-- Induced linear functional `Λ_w : J_{P_1}(π) →ₗ[ℂ] ℂ` with `Λ_w(m(2) · q) = 4 Λ_w(q)`. -/
noncomputable def jacquetFunctional
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure] :
    NormalizedJacquetSpace 2 1 1 chiFam →ₗ[ℂ] ℂ :=
  Submodule.liftQ (jacquetKernel 2 1 1 chiFam) (bruhatFunctional μ)
    (bruhatFunctional_vanishes_on_kernel μ)

lemma jacquetFunctional_eigen
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure]
    (q : NormalizedJacquetSpace 2 1 1 chiFam) :
    jacquetFunctional μ (jacquetRep11 twoLevi q) = (4 : ℂ) * jacquetFunctional μ q := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ q
  have hnorm := jacquetRep11_isNormalized twoLevi (diagSp2 (gl1Unit twoGL1))
    (diagSp2_eq_leviMatrix twoLevi) f
  change jacquetFunctional μ (jacquetRep11 twoLevi (Submodule.mkQ _ f)) = _
  rw [hnorm, map_smul, smul_eq_mul]

  change (((spParabolicHalfMod 2 1 1 twoGL1)⁻¹ : ℝ) : ℂ) *
      (∫ x : ℚ_[2], (spRightAct 2 chiFam (diagSp2 (gl1Unit twoGL1)) f).1 (bruhatSp2 x) ∂μ) =
    (4 : ℂ) * ∫ x : ℚ_[2], f.1 (bruhatSp2 x) ∂μ
  rw [spParabolicHalfMod_11, gl1Unit_twoGL1, norm_two_padic]
  have hstep : ∀ x : ℚ_[2],
      (spRightAct 2 chiFam (diagSp2 (gl1Unit twoGL1)) f).1 (bruhatSp2 x) =
        (8 : ℂ) * f.1 (bruhatSp2 ((4⁻¹ : ℚ_[2]) * x)) := fun x => by
    change f.1 (bruhatSp2 x * diagSp2 (gl1Unit twoGL1)) = _
    have hbor : IsSpBorel (diagSp2 (gl1Unit twoGL1)⁻¹) :=
      borelSp2_isSpBorel (gl1Unit twoGL1)⁻¹ 0
    rw [bruhatSp2_mul_two, f.2.2 _ hbor _, spInd_factor hbor]
    have hd : (diagSp2 (gl1Unit twoGL1)⁻¹).1.1 0 0 = (2⁻¹ : ℚ_[2]) := rfl
    rw [hd, norm_inv, norm_two_padic]
    norm_num
  simp_rw [hstep]
  rw [integral_const_mul, integral_comp_div_four μ (bruhat_slice_integrable μ f)]
  push_cast; ring

/-- Explicit nonzero witness `f₀ ∈ Ind_{B_1}^{Sp_2(ℚ_[2])}(χ₀)` supported on `B_1 · w · U_1(ℤ_[2])`,
so that `f₀(w · u(x)) = 1_{ℤ_[2]}(x)` and `Λ_w(f₀) = μ(ℤ_[2]) > 0`. -/
noncomputable def witnessFn (g : Sp2) : ℂ :=
  @ite ℂ (g.1.1 1 0 ≠ 0 ∧ ‖g.1.1 1 1 / g.1.1 1 0‖ ≤ 1) (Classical.propDecidable _)
    (((‖g.1.1 1 0‖⁻¹ ^ 3 : ℝ) : ℂ)) 0

lemma witnessFn_mem : witnessFn ∈ spNormalizedInd 2 chiFam := by
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hcval : Continuous (fun h : Sp2 => (h.1.1 : Matrix (Fin 2) (Fin 2) ℚ_[2])) :=
      Units.continuous_val.comp continuous_subtype_val
    have hc10 : Continuous (fun h : Sp2 => h.1.1 1 0) :=
      (continuous_apply 0).comp ((continuous_apply 1).comp hcval)
    have hc11 : Continuous (fun h : Sp2 => h.1.1 1 1) :=
      (continuous_apply 1).comp ((continuous_apply 1).comp hcval)
    by_cases h10 : g.1.1 1 0 = 0
    · -- Since `det g = 1` and `g 1 0 = 0`, we have `g 1 1 ≠ 0`, so `‖h 1 1 / h 1 0‖ > 1` nearby.
      have hdet := (symplectic_iff_det_one g.1.1).mp g.2
      rw [h10, mul_zero, sub_zero] at hdet
      have h11 : g.1.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
      have hpos : 0 < ‖g.1.1 1 1‖ := norm_pos_iff.mpr h11
      have hev1 : ∀ᶠ h : Sp2 in nhds g, ‖h.1.1 1 0‖ < ‖g.1.1 1 1‖ :=
        hc10.continuousAt.eventually (by
          have hmb : Metric.ball (0 : ℚ_[2]) ‖g.1.1 1 1‖ ∈ nhds (g.1.1 1 0) := by
            rw [h10]; exact Metric.ball_mem_nhds 0 hpos
          exact Filter.Eventually.mono hmb fun y hy => by simpa [dist_zero_right] using hy)
      have hev2 : ∀ᶠ h : Sp2 in nhds g, ‖h.1.1 1 1 - g.1.1 1 1‖ < ‖g.1.1 1 1‖ :=
        hc11.continuousAt.eventually (Metric.ball_mem_nhds (g.1.1 1 1) hpos)
      filter_upwards [hev1, hev2] with h hh1 hh2
      have hnorm11 : ‖h.1.1 1 1‖ = ‖g.1.1 1 1‖ := norm_eq_of_sub_lt hh2
      have hfg : witnessFn g = 0 := by simp [witnessFn, h10]
      rw [hfg]
      by_cases hh10 : h.1.1 1 0 = 0
      · simp [witnessFn, hh10]
      · have hgt : 1 < ‖h.1.1 1 1 / h.1.1 1 0‖ := by
          rw [norm_div, hnorm11, one_lt_div (norm_pos_iff.mpr hh10)]
          exact hh1
        have hcond : ¬ (h.1.1 1 0 ≠ 0 ∧ ‖h.1.1 1 1 / h.1.1 1 0‖ ≤ 1) :=
          fun hc => not_lt_of_ge hc.2 hgt
        have hw : witnessFn h = 0 := @if_neg _ (Classical.propDecidable _) hcond ℂ _ _
        rw [hw]
    · -- `g 1 0 ≠ 0`: near `g`, `‖h 1 0‖ = ‖g 1 0‖` and `unitBall2` is clopen!
      have hpos : 0 < ‖g.1.1 1 0‖ := norm_pos_iff.mpr h10
      have hev1 : ∀ᶠ h : Sp2 in nhds g, ‖h.1.1 1 0 - g.1.1 1 0‖ < ‖g.1.1 1 0‖ :=
        hc10.continuousAt.eventually (Metric.ball_mem_nhds (g.1.1 1 0) hpos)
      have hclopen : IsClopen unitBall2 := ⟨unitBall2_isCompact.isClosed, unitBall2_isOpen⟩
      have hdiv_ca : ContinuousAt (fun h : Sp2 => h.1.1 1 1 / h.1.1 1 0) g :=
        hc11.continuousAt.div hc10.continuousAt h10
      have hev2 : ∀ᶠ h : Sp2 in nhds g,
          (h.1.1 1 1 / h.1.1 1 0 ∈ unitBall2 ↔ g.1.1 1 1 / g.1.1 1 0 ∈ unitBall2) := by
        by_cases hm : g.1.1 1 1 / g.1.1 1 0 ∈ unitBall2
        · filter_upwards [hdiv_ca.eventually (hclopen.2.mem_nhds hm)] with h hh
          exact ⟨fun _ => hm, fun _ => hh⟩
        · filter_upwards [hdiv_ca.eventually (hclopen.1.isOpen_compl.mem_nhds hm)] with h hh
          exact ⟨fun h' => (hh h').elim, fun h' => (hm h').elim⟩
      filter_upwards [hev1, hev2] with h hh1 hh2
      have hn : ‖h.1.1 1 0‖ = ‖g.1.1 1 0‖ := norm_eq_of_sub_lt hh1
      have hh10 : h.1.1 1 0 ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ hpos.ne')
      simp only [mem_unitBall2] at hh2
      simp only [witnessFn, h10, hh10, ne_eq, not_false_eq_true, true_and, hh2, hn]
  · intro b hb g
    obtain ⟨hdiag, hb10⟩ := isSpBorel_inv_diag hb
    have hb00 : b.1.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdiag
    have hb11 : b.1.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdiag
    have hbnorm : ‖b.1.1 1 1‖⁻¹ = ‖b.1.1 0 0‖ := by
      have := congrArg norm hdiag
      rw [norm_mul, norm_one] at this
      exact inv_eq_of_mul_eq_one_left this
    have hbg10 : (b * g).1.1 1 0 = b.1.1 1 1 * g.1.1 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
    have hbg11 : (b * g).1.1 1 1 = b.1.1 1 1 * g.1.1 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
    rw [spInd_factor hb]
    by_cases hg10 : g.1.1 1 0 = 0
    · have h0 : (b * g).1.1 1 0 = 0 := by rw [hbg10, hg10, mul_zero]
      have hc1 : ¬ ((b * g).1.1 1 0 ≠ 0 ∧ ‖(b * g).1.1 1 1 / (b * g).1.1 1 0‖ ≤ 1) :=
        fun hc => hc.1 h0
      have hc2 : ¬ (g.1.1 1 0 ≠ 0 ∧ ‖g.1.1 1 1 / g.1.1 1 0‖ ≤ 1) := fun hc => hc.1 hg10
      have hw1 : witnessFn (b * g) = 0 := @if_neg _ (Classical.propDecidable _) hc1 ℂ _ _
      have hw2 : witnessFn g = 0 := @if_neg _ (Classical.propDecidable _) hc2 ℂ _ _
      rw [hw1, hw2, mul_zero]
    · have hprod_ne : b.1.1 1 1 * g.1.1 1 0 ≠ 0 := mul_ne_zero hb11 hg10
      have hratio : b.1.1 1 1 * g.1.1 1 1 / (b.1.1 1 1 * g.1.1 1 0) = g.1.1 1 1 / g.1.1 1 0 :=
        mul_div_mul_left _ _ hb11
      simp only [witnessFn, hbg10, hbg11, hprod_ne, hg10, ne_eq, not_false_eq_true, true_and,
        hratio]
      by_cases hr : ‖g.1.1 1 1 / g.1.1 1 0‖ ≤ 1
      · simp only [if_pos hr, norm_mul, mul_inv, hbnorm, mul_pow]
        push_cast; ring
      · simp only [if_neg hr, mul_zero]

lemma jacquetFunctional_witness_ne_zero
    [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (μ : Measure ℚ_[2]) [μ.IsAddHaarMeasure] :
    jacquetFunctional μ (Submodule.mkQ _ ⟨witnessFn, witnessFn_mem⟩) ≠ 0 := by
  change ∫ x : ℚ_[2], witnessFn (bruhatSp2 x) ∂μ ≠ 0
  have hval : (fun x : ℚ_[2] => witnessFn (bruhatSp2 x)) =
      unitBall2.indicator (fun _ => (1 : ℂ)) := by
    ext x
    have h10 : (bruhatSp2 x).1.1 1 0 = -1 := rfl
    have h11 : (bruhatSp2 x).1.1 1 1 = -x := rfl
    have hdiv : (-x : ℚ_[2]) / (-1) = x := by ring
    by_cases hx : ‖x‖ ≤ 1
    · rw [Set.indicator_of_mem ((mem_unitBall2 x).mpr hx)]
      simp [witnessFn, h10, h11, hdiv, hx]
    · rw [Set.indicator_of_notMem (mt (mem_unitBall2 x).mp hx)]
      simp [witnessFn, h10, h11, hdiv, hx]
  rw [hval, integral_indicator_const 1 unitBall2_isOpen.measurableSet, Complex.real_smul,
    mul_one, Complex.ofReal_ne_zero]
  have hpos : 0 < μ unitBall2 :=
    unitBall2_isOpen.measure_pos μ ⟨0, by simp [mem_unitBall2]⟩
  have hfin : μ unitBall2 < ⊤ := unitBall2_isCompact.measure_lt_top
  exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

/-! ### Section 5: Refutation of the main statement -/

lemma not_main_aux [MeasurableSpace ℚ_[2]] [BorelSpace ℚ_[2]] (r : ℕ)
    (hr : ∀ v : NormalizedJacquetSpace 2 1 1 chiFam,
      (((jacquetRep11 twoLevi - ((1 / 4 : ℝ) : ℂ) • LinearMap.id :
        Module.End ℂ (NormalizedJacquetSpace 2 1 1 chiFam)) ^ r) v) = 0) : False := by
  let μ : Measure ℚ_[2] := Measure.addHaar
  let Λ := jacquetFunctional μ
  let T : Module.End ℂ (NormalizedJacquetSpace 2 1 1 chiFam) :=
    jacquetRep11 twoLevi - ((1 / 4 : ℝ) : ℂ) • LinearMap.id
  have heig : ∀ (k : ℕ) (q : NormalizedJacquetSpace 2 1 1 chiFam),
      Λ ((T ^ k) q) = ((15 / 4 : ℂ) ^ k) * Λ q := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [pow_succ, Module.End.mul_apply, ih]
      have h1 : Λ (T q) = (15 / 4 : ℂ) * Λ q := by
        simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_sub, map_smul, smul_eq_mul]
        rw [show Λ (jacquetRep11 twoLevi q) = (4 : ℂ) * Λ q from jacquetFunctional_eigen μ q]
        push_cast; ring
      rw [h1, pow_succ]; ring
  let q₀ : NormalizedJacquetSpace 2 1 1 chiFam := Submodule.mkQ _ ⟨witnessFn, witnessFn_mem⟩
  have h0 : Λ ((T ^ r) q₀) = 0 := by rw [hr q₀, map_zero]
  rw [heig r q₀] at h0
  exact mul_ne_zero (pow_ne_zero r (by norm_num)) (jacquetFunctional_witness_ne_zero μ) h0


theorem not_main : ¬ (∀ (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Algebra ℚ_[p] F],
    IsPadicField p F →
    ∀ (n a : ℕ) (ha : a ≤ n), 1 ≤ a →
    ∀ (χ : Fin n → Fˣ →* ℂˣ), (∀ i, IsSmoothChar (χ i)) →
    ∀ (ρJ : LeviGroup F n a →* Module.End ℂ (NormalizedJacquetSpace p n a χ)),
      IsNormalizedJacquetRep p n a χ ρJ →
      SameSemisimplification (V₂ := ProposedJacquetSpace p n a ha χ) ρJ
        (proposedJacquetRep p n a ha χ)) := by
  intro hmain
  have hss := hmain 2 ℚ_[2] padicTwo_isPadicField 1 1 le_rfl le_rfl chiFam
    (fun _ => chi0_isSmooth) jacquetRep11 jacquetRep11_isNormalized
  obtain ⟨r, hr⟩ := nilpotent_of_sameSemisimplification hss twoLevi ((1 / 4 : ℝ) : ℂ)
    proposedRep_twoLevi_action
  exact @not_main_aux (borel ℚ_[2]) (@BorelSpace.mk ℚ_[2] _ (borel ℚ_[2]) rfl) r hr

end Mo470497

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470497.main) :=
  Mo470497.not_main
