import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Question on the geometric lemma in $p$-adic classical groups

Source: https://mathoverflow.net/questions/470497

Let $F$ be a $p$-adic field, $\mathrm{Sp}_{2n}$ the split symplectic group over $F$ with Borel
subgroup $B_n$, and $\mathbb{B}_a$ the Borel subgroup of $\mathrm{GL}_a$. For a smooth character
$\chi = \chi_1 \otimes \cdots \otimes \chi_n$ of $B_n(F)$, let
$\pi = \mathrm{Ind}_{B_n(F)}^{\mathrm{Sp}_{2n}(F)} \chi$ be the normalized parabolically induced
representation. For $1 \le a \le n$, let $P_a$ be the standard maximal parabolic subgroup of
$\mathrm{Sp}_{2n}$ with Levi subgroup $\mathrm{GL}_a(F) \times \mathrm{Sp}_{2(n-a)}(F)$, let
$J_{P_a}$ be the normalized Jacquet functor, and let
$S_{n,a} = \{s \in S_n \mid s^{-1}(1) < \cdots < s^{-1}(a),\, s^{-1}(a+1) < \cdots < s^{-1}(n)\}$.
Does $J_{P_a}(\pi)$ equal
$\bigoplus_{s \in S_{n,a}} \mathrm{Ind}_{\mathbb{B}_a(F)}^{\mathrm{GL}_a(F)}(\chi_{s(1)} \otimes
\cdots \otimes \chi_{s(a)}) \boxtimes \mathrm{Ind}_{B_{n-a}(F)}^{\mathrm{Sp}_{2(n-a)}(F)}(
\chi_{s(a+1)} \otimes \cdots \otimes \chi_{s(n)})$ up to semisimplification?
-/

namespace OMA.S_mo_470497

/-- A field `F` with a `ℚ_[p]`-algebra structure and topology is a `p`-adic field if it is a
finite-dimensional Hausdorff locally compact topological field extension of `ℚ_[p]`. -/
def IsPadicField (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [TopologicalSpace F]
    [Algebra ℚ_[p] F] : Prop :=
  IsTopologicalRing F ∧ T2Space F ∧ LocallyCompactSpace F ∧
    ContinuousSMul ℚ_[p] F ∧ FiniteDimensional ℚ_[p] F

/-- The canonical normalized absolute value `|x|_F = |N_{F/ℚ_p}(x)|_p` (the additive Haar scaling
module) on a `p`-adic field `F`. -/
noncomputable def padicMod (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ_[p] F]
    (x : F) : ℝ :=
  ‖Algebra.norm ℚ_[p] x‖

/-- A multiplicative character `χ : Fˣ →* ℂˣ` of a `p`-adic field is smooth if it is locally
constant. -/
def IsSmoothChar {F : Type*} [Field F] [TopologicalSpace F] (χ : Fˣ →* ℂˣ) : Prop :=
  IsLocallyConstant χ

/-- Zero-extension of a multiplicative character `χ : Fˣ →* ℂˣ` to `F → ℂ`. -/
noncomputable def charExtend {F : Type*} [Field F] (χ : Fˣ →* ℂˣ) (x : F) : ℂ :=
  @dite ℂ (x = 0) (Classical.propDecidable (x = 0)) (fun _ => 0)
    (fun hx => (χ (Units.mk0 x hx) : ℂ))

/-- Standard split skew-symmetric matrix `J_n` on `F^{2n}` with anti-diagonal `+1` in the first
`n` rows and `-1` in the last `n` rows, so upper-triangular symplectic matrices form a Borel
subgroup `B_n(F)`. -/
def symplecticForm (F : Type*) [Ring F] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  fun i j => if i.1 + j.1 + 1 = 2 * n then (if i.1 < n then 1 else -1) else 0

/-- The symplectic group `Sp_{2n}(F) = {g ∈ GL_{2n}(F) | gᵀ J_n g = J_n}`. -/
def spSubgroup (F : Type*) [CommRing F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * n)) F) where
  carrier := {g | g.1.transpose * symplecticForm F n * g.1 = symplecticForm F n}
  one_mem' :=
    (congrArg (· * (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F))
      ((congrArg (· * symplecticForm F n)
        (Matrix.transpose_one (n := Fin (2 * n)) (α := F))).trans
        (Matrix.one_mul _))).trans (Matrix.mul_one _)
  mul_mem' {a b} ha hb :=
    show (a.1 * b.1).transpose * symplecticForm F n * (a.1 * b.1) = symplecticForm F n from
      (congrArg (fun M => M * symplecticForm F n * (a.1 * b.1))
        (Matrix.transpose_mul a.1 b.1)).trans
      ((congrArg (· * (a.1 * b.1))
          (Matrix.mul_assoc b.1.transpose a.1.transpose (symplecticForm F n))).trans
        ((Matrix.mul_assoc b.1.transpose (a.1.transpose * symplecticForm F n)
          (a.1 * b.1)).trans
        ((congrArg (b.1.transpose * ·)
          ((Matrix.mul_assoc (a.1.transpose * symplecticForm F n) a.1 b.1).symm.trans
            (congrArg (· * b.1) ha))).trans
        ((Matrix.mul_assoc b.1.transpose (symplecticForm F n) b.1).symm.trans hb))))
  inv_mem' {a} ha :=
    let ai := (a⁻¹).1
    have hmul : a.1 * ai = 1 := Units.mul_inv a
    have h1 : ai.transpose * (a.1.transpose * symplecticForm F n * a.1) * ai =
        symplecticForm F n :=
      (congrArg (fun M => M * ai)
        ((Matrix.mul_assoc ai.transpose (a.1.transpose * symplecticForm F n) a.1).symm.trans
          (congrArg (· * a.1)
            ((Matrix.mul_assoc ai.transpose a.1.transpose (symplecticForm F n)).symm.trans
              (congrArg (· * symplecticForm F n)
                ((Matrix.transpose_mul a.1 ai).symm.trans
                  (congrArg Matrix.transpose hmul))))))).trans
      ((Matrix.mul_assoc _ a.1 ai).trans
        ((congrArg (_ * ·) hmul).trans
          ((Matrix.mul_one _).trans
            ((congrArg (· * symplecticForm F n)
              (Matrix.transpose_one (n := Fin (2 * n)) (α := F))).trans
              (Matrix.one_mul _)))))
    (congrArg (fun M => ai.transpose * M * ai) ha.symm).trans h1

/-- The standard upper-triangular Borel subgroup `B_n(F)` of `Sp_{2n}(F)`, whose diagonal torus
consists of `diag(t_1, ..., t_n, t_n⁻¹, ..., t_1⁻¹)`. -/
def IsSpBorel {F : Type*} [CommRing F] {n : ℕ} (b : spSubgroup F n) : Prop :=
  ∀ i j : Fin (2 * n), j < i → b.1.1 i j = 0

/-- The standard upper-triangular Borel subgroup `𝔹_a(F)` of `GL_a(F)`. -/
def IsGLBorel {F : Type*} [CommRing F] {a : ℕ}
    (b : Matrix.GeneralLinearGroup (Fin a) F) : Prop :=
  ∀ i j : Fin a, j < i → b.1 i j = 0

/-- Three-block index `(a, 2(n - a), a)` defining the standard maximal parabolic subgroup
`P_a(F)` of `Sp_{2n}(F)` with Levi `GL_a(F) × Sp_{2(n - a)}(F)`. -/
def parabolicBlock (n a : ℕ) (i : Fin (2 * n)) : Fin 3 :=
  if i.1 < a then 0 else if i.1 < 2 * n - a then 1 else 2

/-- Membership in the standard maximal parabolic subgroup `P_a(F)` of `Sp_{2n}(F)`. -/
def IsSpParabolic {F : Type*} [CommRing F] (n a : ℕ) (g : spSubgroup F n) : Prop :=
  ∀ i j : Fin (2 * n), parabolicBlock n a j < parabolicBlock n a i → g.1.1 i j = 0

/-- Membership in the unipotent radical `U_a(F)` of `P_a(F)`. -/
def IsSpUnipotentRadical {F : Type*} [CommRing F] (n a : ℕ) (u : spSubgroup F n) : Prop :=
  IsSpParabolic n a u ∧
    ∀ i j : Fin (2 * n), parabolicBlock n a i = parabolicBlock n a j →
      u.1.1 i j = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F) i j

/-- The Levi subgroup `M_a(F) ≅ GL_a(F) × Sp_{2(n - a)}(F)` of `P_a(F)`. -/
abbrev LeviGroup (F : Type*) [CommRing F] (n a : ℕ) : Type _ :=
  Matrix.GeneralLinearGroup (Fin a) F × spSubgroup F (n - a)

/-- Standard block-diagonal embedding `(g, h) ↦ diag(g, h, w_a (g⁻¹)ᵀ w_a)` of
`GL_a(F) × Sp_{2(n - a)}(F)` as the Levi subgroup of `P_a(F)` in `Sp_{2n}(F)`. -/
def leviMatrix {F : Type*} [CommRing F] (n a : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin a) F) (h : spSubgroup F (n - a)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  fun i j =>
    if hi : i.1 < a then
      if hj : j.1 < a then g.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if hi1 : i.1 - a < 2 * (n - a) then
      if ¬ j.1 < a then
        if hj1 : j.1 - a < 2 * (n - a) then h.1.1 ⟨i.1 - a, hi1⟩ ⟨j.1 - a, hj1⟩ else 0
      else 0
    else if hi2 : 2 * n - 1 - i.1 < a then
      if ¬ j.1 < a ∧ ¬ j.1 - a < 2 * (n - a) then
        if hj2 : 2 * n - 1 - j.1 < a then
          (g⁻¹).1 ⟨2 * n - 1 - j.1, hj2⟩ ⟨2 * n - 1 - i.1, hi2⟩
        else 0
      else 0
    else 0

/-- The `i`-th torus coordinate `t_{i+1}` of an element `b ∈ B_n(F)` (`0 ≤ i < n`). -/
def spDiagEntry {F : Type*} [CommRing F] {n : ℕ} (b : spSubgroup F n) (i : Fin n) : F :=
  let idx : Fin (2 * n) :=
    ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n Nat.zero_lt_two)⟩
  b.1.1 idx idx

/-- Square root `δ_{B_n}(b)^{1/2} = ∏_{i=1}^n |t_i|_F^{n + 1 - i}` of the modular character of
the Borel subgroup `B_n(F)` of `Sp_{2n}(F)`. -/
noncomputable def spBorelHalfMod (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (b : spSubgroup F n) : ℝ :=
  ∏ i : Fin n, padicMod p (spDiagEntry b i) ^ (n - i.1)

/-- Square root `δ_{𝔹_a}(b)^{1/2} = ∏_{i=1}^a |t_i|_F^{(a + 1 - 2i)/2}` of the modular character
of the Borel subgroup `𝔹_a(F)` of `GL_a(F)`. -/
noncomputable def glBorelHalfMod (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ_[p] F]
    {a : ℕ} (b : Matrix.GeneralLinearGroup (Fin a) F) : ℝ :=
  ∏ i : Fin a, padicMod p (b.1 i i) ^ (((a : ℝ) - 1 - 2 * (i.1 : ℝ)) / 2)

/-- Square root `δ_{P_a}(g, h)^{1/2} = |det g|_F^{(2n - a + 1)/2}` of the modular character of
the maximal parabolic subgroup `P_a(F)` of `Sp_{2n}(F)`. -/
noncomputable def spParabolicHalfMod (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra ℚ_[p] F] (n a : ℕ) (g : Matrix.GeneralLinearGroup (Fin a) F) : ℝ :=
  padicMod p g.det.1 ^ (((2 * n - a + 1 : ℕ) : ℝ) / 2)

/-- Space of the normalized parabolically induced representation
`π = Ind_{B_n(F)}^{Sp_{2n}(F)}(χ_1 ⊗ ⋯ ⊗ χ_n)` (locally constant functions transforming on the
left by `δ_{B_n}^{1/2} χ`; smoothness equals local constancy by compactness of `B_n \ Sp_{2n}`). -/
noncomputable def spNormalizedInd (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [Algebra ℚ_[p] F] {n : ℕ} (χ : Fin n → Fˣ →* ℂˣ) :
    Submodule ℂ (spSubgroup F n → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ b : spSubgroup F n, IsSpBorel b → ∀ g : spSubgroup F n,
      f (b * g) = (spBorelHalfMod p b : ℂ) *
        (∏ i : Fin n, charExtend (χ i) (spDiagEntry b i)) * f g}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ => (mul_zero _).symm⟩
  add_mem' h₁ h₂ :=
    ⟨h₁.1.add h₂.1, fun b hb g =>
      ((congrArg₂ (· + ·) (h₁.2 b hb g) (h₂.2 b hb g)).trans (mul_add _ _ _).symm)⟩
  smul_mem' c {f} hf :=
    ⟨hf.1.comp (c * ·), fun b hb g =>
      (congrArg (c * ·) (hf.2 b hb g)).trans (mul_left_comm c _ (f g))⟩

/-- Space of the normalized parabolically induced representation
`Ind_{𝔹_a(F)}^{GL_a(F)}(ψ_1 ⊗ ⋯ ⊗ ψ_a)`. -/
noncomputable def glNormalizedInd (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [Algebra ℚ_[p] F] {a : ℕ} (ψ : Fin a → Fˣ →* ℂˣ) :
    Submodule ℂ (Matrix.GeneralLinearGroup (Fin a) F → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ b : Matrix.GeneralLinearGroup (Fin a) F, IsGLBorel b →
      ∀ g : Matrix.GeneralLinearGroup (Fin a) F,
        f (b * g) = (glBorelHalfMod p b : ℂ) *
          (∏ i : Fin a, charExtend (ψ i) (b.1 i i)) * f g}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ => (mul_zero _).symm⟩
  add_mem' h₁ h₂ :=
    ⟨h₁.1.add h₂.1, fun b hb g =>
      ((congrArg₂ (· + ·) (h₁.2 b hb g) (h₂.2 b hb g)).trans (mul_add _ _ _).symm)⟩
  smul_mem' c {f} hf :=
    ⟨hf.1.comp (c * ·), fun b hb g =>
      (congrArg (c * ·) (hf.2 b hb g)).trans (mul_left_comm c _ (f g))⟩

/-- Right-translation action `(x · f)(g) = f(g x)` of `Sp_{2n}(F)` on `spNormalizedInd p χ`. -/
noncomputable def spRightAct (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [Algebra ℚ_[p] F] {n : ℕ} (χ : Fin n → Fˣ →* ℂˣ)
    (x : spSubgroup F n) : Module.End ℂ (spNormalizedInd p χ) where
  toFun f := ⟨fun g => f.1 (g * x),
    f.2.1.comp_continuous (continuous_mul_const x),
    fun b hb g => (congrArg f.1 (mul_assoc b g x)).trans (f.2.2 b hb (g * x))⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Right-translation action `(x · f)(g) = f(g x)` of `GL_a(F)` on `glNormalizedInd p ψ`. -/
noncomputable def glRightAct (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [Algebra ℚ_[p] F] {a : ℕ} (ψ : Fin a → Fˣ →* ℂˣ)
    (x : Matrix.GeneralLinearGroup (Fin a) F) : Module.End ℂ (glNormalizedInd p ψ) where
  toFun f := ⟨fun g => f.1 (g * x),
    f.2.1.comp_continuous (continuous_mul_const x),
    fun b hb g => (congrArg f.1 (mul_assoc b g x)).trans (f.2.2 b hb (g * x))⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The `U_a(F)`-coinvariant kernel `span_ℂ {u · f - f | u ∈ U_a(F), f ∈ π}`. -/
noncomputable def jacquetKernel (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [Algebra ℚ_[p] F] (n a : ℕ)
    (χ : Fin n → Fˣ →* ℂˣ) : Submodule ℂ (spNormalizedInd p χ) :=
  Submodule.span ℂ {v | ∃ (u : spSubgroup F n), IsSpUnipotentRadical n a u ∧
    ∃ f : spNormalizedInd p χ, spRightAct p χ u f - f = v}

/-- Underlying complex vector space `π_{U_a(F)}` of the normalized Jacquet module `J_{P_a}(π)`. -/
abbrev NormalizedJacquetSpace (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [Algebra ℚ_[p] F] (n a : ℕ)
    (χ : Fin n → Fˣ →* ℂˣ) : Type _ :=
  spNormalizedInd p χ ⧸ jacquetKernel p n a χ

/-- Predicate asserting that `ρJ` is the normalized Jacquet representation `J_{P_a}(π)` of
`M_a(F) = GL_a(F) × Sp_{2(n - a)}(F)`, acting via `δ_{P_a}(m)^{-1/2} π(m)` on `π_{U_a(F)}`. -/
def IsNormalizedJacquetRep (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [Algebra ℚ_[p] F] (n a : ℕ)
    (χ : Fin n → Fˣ →* ℂˣ)
    (ρJ : LeviGroup F n a →* Module.End ℂ (NormalizedJacquetSpace p n a χ)) : Prop :=
  ∀ (l : LeviGroup F n a) (m : spSubgroup F n), m.1.1 = leviMatrix n a l.1 l.2 →
    ∀ f : spNormalizedInd p χ,
      ρJ l (Submodule.mkQ (jacquetKernel p n a χ) f) =
        (((spParabolicHalfMod p n a l.1)⁻¹ : ℝ) : ℂ) •
          Submodule.mkQ (jacquetKernel p n a χ) (spRightAct p χ m f)

/-- Tail index `a + j ∈ Fin n` for `j : Fin (n - a)` when `a ≤ n`. -/
def tailFin {n a : ℕ} (ha : a ≤ n) (j : Fin (n - a)) : Fin n :=
  ⟨a + j.1, (Nat.add_lt_add_left j.2 a).trans_eq (Nat.add_sub_of_le ha)⟩

/-- The shuffle subset `S_{n, a} = {s ∈ S_n | s⁻¹(1) < ⋯ < s⁻¹(a), s⁻¹(a+1) < ⋯ < s⁻¹(n)}`. -/
def shuffleSet (n a : ℕ) (ha : a ≤ n) : Set (Equiv.Perm (Fin n)) :=
  {s | StrictMono (fun i : Fin a => s.symm (Fin.castLE ha i)) ∧
       StrictMono (fun j : Fin (n - a) => s.symm (tailFin ha j))}

/-- Underlying space of the proposed direct sum
`⨁_{s ∈ S_{n,a}} Ind_{𝔹_a}^{GL_a}(χ_{s(1)} ⊗ ⋯ ⊗ χ_{s(a)}) ⊠
  Ind_{B_{n-a}}^{Sp_{2(n-a)}}(χ_{s(a+1)} ⊗ ⋯ ⊗ χ_{s(n)})`. -/
abbrev ProposedJacquetSpace (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [Algebra ℚ_[p] F] (n a : ℕ) (ha : a ≤ n)
    (χ : Fin n → Fˣ →* ℂˣ) : Type _ :=
  (s : shuffleSet n a ha) →
    TensorProduct ℂ
      (glNormalizedInd p (fun i : Fin a => χ (s.1 (Fin.castLE ha i))))
      (spNormalizedInd p (fun j : Fin (n - a) => χ (s.1 (tailFin ha j))))

/-- The `GL_a(F) × Sp_{2(n - a)}(F)`-representation on `ProposedJacquetSpace`. -/
noncomputable def proposedJacquetRep (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] [Algebra ℚ_[p] F] (n a : ℕ) (ha : a ≤ n)
    (χ : Fin n → Fˣ →* ℂˣ) :
    LeviGroup F n a →* Module.End ℂ (ProposedJacquetSpace p n a ha χ) where
  toFun l :=
    { toFun := fun φ s =>
        TensorProduct.map
          (glRightAct p (fun i : Fin a => χ (s.1 (Fin.castLE ha i))) l.1)
          (spRightAct p (fun j : Fin (n - a) => χ (s.1 (tailFin ha j))) l.2)
          (φ s)
      map_add' := fun φ₁ φ₂ => funext fun s => map_add _ (φ₁ s) (φ₂ s)
      map_smul' := fun c φ => funext fun s => map_smul _ c (φ s) }
  map_one' := LinearMap.ext fun φ => funext fun s =>
    let e1 : glRightAct p (fun i : Fin a => χ (s.1 (Fin.castLE ha i))) 1 = LinearMap.id :=
      LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
    let e2 : spRightAct p (fun j : Fin (n - a) => χ (s.1 (tailFin ha j))) 1 = LinearMap.id :=
      LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
    (congrArg (fun T => T (φ s))
      ((congrArg₂ TensorProduct.map e1 e2).trans TensorProduct.map_id))
  map_mul' l₁ l₂ := LinearMap.ext fun φ => funext fun s =>
    let e1 : glRightAct p (fun i : Fin a => χ (s.1 (Fin.castLE ha i))) (l₁.1 * l₂.1) =
        (glRightAct p _ l₁.1).comp (glRightAct p _ l₂.1) :=
      LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g l₁.1 l₂.1).symm)
    let e2 : spRightAct p (fun j : Fin (n - a) => χ (s.1 (tailFin ha j))) (l₁.2 * l₂.2) =
        (spRightAct p _ l₁.2).comp (spRightAct p _ l₂.2) :=
      LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g l₁.2 l₂.2).symm)
    congrArg (fun T => T (φ s))
      ((congrArg₂ TensorProduct.map e1 e2).trans (TensorProduct.map_comp _ _ _ _))

/-- A `ℂ`-submodule `W ≤ V` is `G`-invariant under `ρ : G →* End_ℂ(V)`. -/
def IsInvariantSubmodule {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∀ (g : G), ∀ w ∈ W, ρ g w ∈ W

/-- A complex `G`-representation `ρ` is irreducible (simple) if `V ≠ 0` and its only
`G`-invariant submodules are `0` and `V`. -/
def IsSimpleRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, IsInvariantSubmodule ρ W → W = ⊥ ∨ W = ⊤

/-- Two complex `G`-representations `ρ₁` and `ρ₂` are isomorphic if there is a `G`-equivariant
`ℂ`-linear equivalence between them. -/
def AreEquivReps {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : G →* Module.End ℂ V₁) (ρ₂ : G →* Module.End ℂ V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[ℂ] V₂, ∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)

/-- Subquotient `W / (U ∩ W)` of two submodules `U, W ≤ V`. -/
abbrev Subquotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U W : Submodule ℂ V) : Type _ :=
  W ⧸ U.comap W.subtype

/-- Predicate that `τ` is the induced `G`-representation on the subquotient `W / U`. -/
def IsInducedSubquotientRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (U W : Submodule ℂ V)
    (τ : G →* Module.End ℂ (Subquotient U W)) : Prop :=
  ∀ (g : G) (w : W) (hw : ρ g w.1 ∈ W),
    τ g (Submodule.mkQ (U.comap W.subtype) w) =
      Submodule.mkQ (U.comap W.subtype) ⟨ρ g w.1, hw⟩

/-- A finite composition series `0 = F_0 ⊂ F_1 ⊂ ⋯ ⊂ F_r = V` of `(V, ρ)` with irreducible
successive quotients `(F_{k+1} / F_k, τ_k)`. -/
def IsCompositionSeries {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (r : ℕ) (F : Fin (r + 1) → Submodule ℂ V)
    (τ : (k : Fin r) → G →* Module.End ℂ (Subquotient (F k.castSucc) (F k.succ))) : Prop :=
  F 0 = ⊥ ∧ F (Fin.last r) = ⊤ ∧ Monotone F ∧
    (∀ k : Fin (r + 1), IsInvariantSubmodule ρ (F k)) ∧
    ∀ k : Fin r,
      IsInducedSubquotientRep ρ (F k.castSucc) (F k.succ) (τ k) ∧ IsSimpleRep (τ k)

/-- Two finite-length complex `G`-representations `ρ₁` and `ρ₂` agree up to semisimplification
if they possess finite composition series of equal length whose irreducible subquotients are
isomorphic up to permutation. -/
def SameSemisimplification {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : G →* Module.End ℂ V₁) (ρ₂ : G →* Module.End ℂ V₂) : Prop :=
  ∃ (r : ℕ)
    (F₁ : Fin (r + 1) → Submodule ℂ V₁)
    (τ₁ : (k : Fin r) → G →* Module.End ℂ (Subquotient (F₁ k.castSucc) (F₁ k.succ)))
    (F₂ : Fin (r + 1) → Submodule ℂ V₂)
    (τ₂ : (k : Fin r) → G →* Module.End ℂ (Subquotient (F₂ k.castSucc) (F₂ k.succ)))
    (σ : Equiv.Perm (Fin r)),
    IsCompositionSeries ρ₁ r F₁ τ₁ ∧
      IsCompositionSeries ρ₂ r F₂ τ₂ ∧
      ∀ k : Fin r, AreEquivReps (τ₁ k) (τ₂ (σ k))


/-- Does the normalized Jacquet module `J_{P_a}(Ind_{B_n(F)}^{Sp_{2n}(F)}(χ_1 ⊗ ⋯ ⊗ χ_n))` equal
`⨁_{s ∈ S_{n,a}} Ind_{𝔹_a}^{GL_a}(χ_{s(1)} ⊗ ⋯ ⊗ χ_{s(a)}) ⊠
  Ind_{B_{n-a}}^{Sp_{2(n-a)}}(χ_{s(a+1)} ⊗ ⋯ ⊗ χ_{s(n)})` up to semisimplification? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Algebra ℚ_[p] F],
      IsPadicField p F →
      ∀ (n a : ℕ) (ha : a ≤ n), 1 ≤ a →
      ∀ (χ : Fin n → Fˣ →* ℂˣ), (∀ i, IsSmoothChar (χ i)) →
      ∀ (ρJ : LeviGroup F n a →* Module.End ℂ (NormalizedJacquetSpace p n a χ)),
        IsNormalizedJacquetRep p n a χ ρJ →
        SameSemisimplification (V₂ := ProposedJacquetSpace p n a ha χ) ρJ
          (proposedJacquetRep p n a ha χ) := by
  sorry

end OMA.S_mo_470497
