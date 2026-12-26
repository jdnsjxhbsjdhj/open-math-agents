import Mathlib

/-!
# Intersections on Blow up

Source: https://mathoverflow.net/questions/143976

Let `X` be a smooth variety over `ℂ`. Blowing up a subvariety `Y ⊂ X` of codimension `≥ 2`
gives `π : X' → X`. Assuming `X'` is smooth and `E` is the only exceptional divisor, let
`C ⊂ E` be a curve not contracted by `π` (so `π(C)` is still a curve). What can we say
about the intersection number `C · E`?

We formalize the complete answer in four clauses over `ℂ`:
1. **No universal sign or bound**: on the smooth blow-up `X' = Bl_Y ℙ³_ℂ` of a smooth line
   `Y ⊂ ℙ³_ℂ` (codimension `2`), with unique smooth irreducible exceptional divisor `E`,
   every integer `k : ℤ` is attained as the Cartier intersection number `C · E = k` by a
   smoothly embedded rational curve `C ⊂ E` with `π(C) = Y` (not contracted).
2. **Exact Cartier intersection formula**: for every projective blow-up
   `X' = Bl_Y X ⊂ ℙⁿ_ℂ × ℙᵐ_ℂ` along a center cut out in degree `d ≥ 1` (`m ≥ 1`) and every
   algebraic rational curve `γ : ℙ¹_ℂ → X'` of bidegree `(deg1, deg2)`, the intersection
   number `γ · E` (sum of orders of vanishing of any nonzero rational section of
   `γ^* O_{X'}(E)`) is well-defined and equals `d * deg1 - deg2`.
3. **Contrast with contracted curves**: for any such blow-up, every nonconstant algebraic
   rational curve `γ : ℙ¹_ℂ → E` contracted by `π` (`π ∘ γ` constant) satisfies `γ · E < 0`.
4. **Sharp normal-bundle characterization**: for any codimension `r = m + 1 ≥ 2` smooth
   rational center `Y ≅ ℙ¹_ℂ` with split normal bundle `N_{Y/X} ≅ ⨁_j O_{ℙ¹}(a_j)`
   (`a_0 ≥ a_1 ≥ ... ≥ a_m`) and any degree `df ≥ 1` cover `f : ℙ¹_ℂ → Y`, a lift
   `γ : ℙ¹_ℂ → E = ℙ_sub(N_{Y/X})` of `f` with `C · E = k` exists if and only if
   `k = df * a_0 ∨ k ≤ df * a_1` (establishing the sharp upper bound `k ≤ df * a_0`,
   negativity when `a_0 < 0`, and the exact forbidden gap `(df * a_1, df * a_0)` when
   `a_0 > a_1`).
-/

namespace OMA.S_mo_143976

/-- Complex projective `n`-space `ℙⁿ(ℂ)`. -/
abbrev ProjSpace (n : ℕ) : Type :=
  Projectivization ℂ (Fin (n + 1) → ℂ)

/-- Standard affine chart `U_i = {x_i ≠ 0} ⊂ ℙⁿ(ℂ)`. -/
def InChart {n : ℕ} (i : Fin (n + 1)) (x : ProjSpace n) : Prop :=
  x.rep i ≠ 0

/-- Homogeneous coordinate ratio `x_k / x_i` on the chart `U_i`. -/
noncomputable def chartCoord {n : ℕ} (i : Fin (n + 1)) (x : ProjSpace n) (k : Fin (n + 1)) : ℂ :=
  x.rep k / x.rep i

/-- Affine coordinates of `x ∈ U_i ⊂ ℙⁿ(ℂ)` in `ℂⁿ`. -/
noncomputable def affineCoords {n : ℕ} (i : Fin (n + 1)) (x : ProjSpace n) : Fin n → ℂ :=
  fun k => chartCoord i x (i.succAbove k)

/-- Dehomogenization of a polynomial in `n + 1` variables on chart `U_i` (`x_i = 1`). -/
noncomputable def dehomog {n : ℕ} (i : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (Fin.insertNth i (1 : MvPolynomial (Fin n) ℂ) MvPolynomial.X) f

/-- Projective zero locus of a finite family of homogeneous polynomials. -/
def ProjZeroSet {n k : ℕ} (F : Fin k → MvPolynomial (Fin (n + 1)) ℂ) : Set (ProjSpace n) :=
  { x | ∀ r, MvPolynomial.eval x.rep (F r) = 0 }

/-- Jacobian matrix of `F` on standard affine chart `U_i` at `x`. -/
noncomputable def projJacobian {n k : ℕ} (i : Fin (n + 1))
    (F : Fin k → MvPolynomial (Fin (n + 1)) ℂ) (x : ProjSpace n) : Matrix (Fin k) (Fin n) ℂ :=
  Matrix.of (fun r c =>
    MvPolynomial.eval (affineCoords i x) (MvPolynomial.pderiv c (dehomog i (F r))))

/-- A projective zero locus in `ℙⁿ(ℂ)` is smooth of dimension `dimV` via the Jacobian criterion. -/
def IsSmoothProjVariety {n k : ℕ} (dimV : ℕ)
    (F : Fin k → MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  (∀ r, ∃ d, (F r).IsHomogeneous d) ∧ dimV ≤ n ∧
    ∀ x ∈ ProjZeroSet F, ∀ i : Fin (n + 1), InChart i x →
      (projJacobian i F x).rank = n - dimV

/-- Center subvariety `Y ⊂ X ⊂ ℙⁿ(ℂ)` cut out inside `X` by `g : Fin (m + 1) → ℂ[x₀,...,xₙ]`. -/
def CenterSet {n k m : ℕ} (FX : Fin k → MvPolynomial (Fin (n + 1)) ℂ)
    (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ) : Set (ProjSpace n) :=
  { x ∈ ProjZeroSet FX | ∀ j, MvPolynomial.eval x.rep (g j) = 0 }

/-- Blow-up incidence locus `X' = Bl_Y X ⊂ ℙⁿ(ℂ) × ℙᵐ(ℂ)`. -/
def BlowupSet {n k m : ℕ} (FX : Fin k → MvPolynomial (Fin (n + 1)) ℂ)
    (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ) : Set (ProjSpace n × ProjSpace m) :=
  { p | p.1 ∈ ProjZeroSet FX ∧
    ∀ j₁ j₂ : Fin (m + 1),
      MvPolynomial.eval p.1.rep (g j₁) * p.2.rep j₂ =
      MvPolynomial.eval p.1.rep (g j₂) * p.2.rep j₁ }

/-- Exceptional divisor `E = π⁻¹(Y) ⊂ X'`. -/
def ExceptionalSet {n k m : ℕ} (FX : Fin k → MvPolynomial (Fin (n + 1)) ℂ)
    (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ) : Set (ProjSpace n × ProjSpace m) :=
  { p ∈ BlowupSet FX g | p.1 ∈ CenterSet FX g }

/-- Dehomogenization of a bihomogeneous polynomial on chart `U_i × U_j`. -/
noncomputable def biprojDehomog {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (f : MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) ℂ) : MvPolynomial (Fin n ⊕ Fin m) ℂ :=
  MvPolynomial.aeval
    (Sum.elim
      (Fin.insertNth i (1 : MvPolynomial (Fin n ⊕ Fin m) ℂ) (fun c => MvPolynomial.X (Sum.inl c)))
      (Fin.insertNth j (1 : MvPolynomial (Fin n ⊕ Fin m) ℂ) (fun c => MvPolynomial.X (Sum.inr c))))
    f

/-- Defining bihomogeneous equations of `BlowupSet FX g` in `ℙⁿ(ℂ) × ℙᵐ(ℂ)`. -/
noncomputable def blowupEqs {n k m : ℕ} (FX : Fin k → MvPolynomial (Fin (n + 1)) ℂ)
    (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ) :
    Fin k ⊕ (Fin (m + 1) × Fin (m + 1)) → MvPolynomial (Fin (n + 1) ⊕ Fin (m + 1)) ℂ :=
  Sum.elim
    (fun r => MvPolynomial.rename Sum.inl (FX r))
    (fun jj =>
      MvPolynomial.rename Sum.inl (g jj.1) * MvPolynomial.X (Sum.inr jj.2) -
      MvPolynomial.rename Sum.inl (g jj.2) * MvPolynomial.X (Sum.inr jj.1))

/-- Jacobian matrix of `blowupEqs FX g` on affine chart `U_i × U_j` at `p`. -/
noncomputable def blowupJacobian {n k m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (FX : Fin k → MvPolynomial (Fin (n + 1)) ℂ)
    (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (p : ProjSpace n × ProjSpace m) :
    Matrix (Fin k ⊕ (Fin (m + 1) × Fin (m + 1))) (Fin n ⊕ Fin m) ℂ :=
  Matrix.of (fun r c =>
    MvPolynomial.eval (Sum.elim (affineCoords i p.1) (affineCoords j p.2))
      (MvPolynomial.pderiv c (biprojDehomog i j (blowupEqs FX g r))))

/-- Smoothness of the blow-up `X' = Bl_Y X ⊂ ℙⁿ(ℂ) × ℙᵐ(ℂ)` of dimension `dimX`. -/
def IsSmoothBlowup {n k m : ℕ} (dimX d : ℕ)
    (FX : Fin k → MvPolynomial (Fin (n + 1)) ℂ)
    (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  1 ≤ d ∧ 1 ≤ m ∧ (∀ j, (g j).IsHomogeneous d) ∧ dimX ≤ n + m ∧
    (∀ p ∈ BlowupSet FX g, ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      InChart i p.1 → InChart j p.2 →
      (blowupJacobian i j FX g p).rank = n + m - dimX) ∧
    (∀ x ∈ ProjZeroSet FX, x ∉ CenterSet FX g →
      ∃! y : ProjSpace m, (x, y) ∈ BlowupSet FX g) ∧
    (∀ p ∈ ExceptionalSet FX g, ∃ (γ : ℂ → ProjSpace n × ProjSpace m),
      (∀ t ≠ 0, γ t ∈ BlowupSet FX g ∧ γ t ∉ ExceptionalSet FX g) ∧
      γ 0 = p ∧
      ∀ (i : Fin (n + 1)) (j : Fin (m + 1)), InChart i p.1 → InChart j p.2 →
        (∀ r, ContinuousAt (fun t => chartCoord i (γ t).1 r) 0) ∧
        (∀ s, ContinuousAt (fun t => chartCoord j (γ t).2 s) 0))

/-- Affine restriction of a binary form to `u = 1` (`v = X`). -/
noncomputable def aff0 (f : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![1, Polynomial.X] f

/-- Affine restriction of a binary form to `v = 1` (`u = X`). -/
noncomputable def aff1 (f : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, 1] f

/-- Order of vanishing of a homogeneous binary form `f` at `p ∈ ℙ¹(ℂ)`. -/
noncomputable def homogOrd (f : MvPolynomial (Fin 2) ℂ) (p : ProjSpace 1) : ℕ :=
  open scoped Classical in
  if p.rep 0 ≠ 0 then
    (aff0 f).rootMultiplicity (p.rep 1 / p.rep 0)
  else
    (aff1 f).rootMultiplicity 0

/-- An algebraic morphism `γ : ℙ¹(ℂ) → ℙⁿ(ℂ) × ℙᵐ(ℂ)` of bidegree `(deg1, deg2)`. -/
structure Proj1Morphism (n m : ℕ) where
  deg1 : ℕ
  deg2 : ℕ
  P : Fin (n + 1) → MvPolynomial (Fin 2) ℂ
  Q : Fin (m + 1) → MvPolynomial (Fin 2) ℂ
  hP_hom : ∀ i, (P i).IsHomogeneous deg1
  hQ_hom : ∀ j, (Q j).IsHomogeneous deg2
  hP_nw : ∀ p : ProjSpace 1, ∃ i, MvPolynomial.eval p.rep (P i) ≠ 0
  hQ_nw : ∀ p : ProjSpace 1, ∃ j, MvPolynomial.eval p.rep (Q j) ≠ 0

/-- Evaluation of a `Proj1Morphism` at a point `p ∈ ℙ¹(ℂ)`. -/
noncomputable def Proj1Morphism.eval {n m : ℕ} (γ : Proj1Morphism n m)
    (p : ProjSpace 1) : ProjSpace n × ProjSpace m :=
  (Projectivization.mk ℂ (fun i => MvPolynomial.eval p.rep (γ.P i))
      (fun h => let ⟨i, hi⟩ := γ.hP_nw p; hi (congrFun h i)),
   Projectivization.mk ℂ (fun j => MvPolynomial.eval p.rep (γ.Q j))
      (fun h => let ⟨j, hj⟩ := γ.hQ_nw p; hj (congrFun h j)))

/-- Smooth immersion condition for `γ : ℙ¹(ℂ) → ℙⁿ(ℂ) × ℙᵐ(ℂ)` via nonvanishing Wronskian. -/
def Proj1Morphism.IsSmoothImmersion {n m : ℕ} (γ : Proj1Morphism n m) : Prop :=
  (∀ t : ℂ, ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
    (aff0 (γ.P i)).eval t ≠ 0 → (aff0 (γ.Q j)).eval t ≠ 0 →
      (∃ r : Fin (n + 1),
        (Polynomial.derivative (aff0 (γ.P r)) * aff0 (γ.P i) -
         aff0 (γ.P r) * Polynomial.derivative (aff0 (γ.P i))).eval t ≠ 0) ∨
      (∃ s : Fin (m + 1),
        (Polynomial.derivative (aff0 (γ.Q s)) * aff0 (γ.Q j) -
         aff0 (γ.Q s) * Polynomial.derivative (aff0 (γ.Q j))).eval t ≠ 0)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
    (aff1 (γ.P i)).eval 0 ≠ 0 → (aff1 (γ.Q j)).eval 0 ≠ 0 →
      (∃ r : Fin (n + 1),
        (Polynomial.derivative (aff1 (γ.P r)) * aff1 (γ.P i) -
         aff1 (γ.P r) * Polynomial.derivative (aff1 (γ.P i))).eval 0 ≠ 0) ∨
      (∃ s : Fin (m + 1),
        (Polynomial.derivative (aff1 (γ.Q s)) * aff1 (γ.Q j) -
         aff1 (γ.Q s) * Polynomial.derivative (aff1 (γ.Q j))).eval 0 ≠ 0))

/-- A smooth algebraic embedding `ℙ¹(ℂ) ↪ ℙⁿ(ℂ) × ℙᵐ(ℂ)`. -/
def Proj1Morphism.IsSmoothEmbedding {n m : ℕ} (γ : Proj1Morphism n m) : Prop :=
  Function.Injective γ.eval ∧ γ.IsSmoothImmersion

/-- Nonzero rational section of `γ^* O_{X'}(E)` defined by the canonical Cartier cocycle
    `f_{i,j} / f_{i',j'} = (y_j / y_{j'}) * (x_{i'} / x_i)^d` where `f_{i,j} = g_j(x) / x_i^d`. -/
structure RationalSection {n m : ℕ} (γ : Proj1Morphism n m) (d : ℕ) where
  degS : Fin (n + 1) → Fin (m + 1) → ℕ
  num : Fin (n + 1) → Fin (m + 1) → MvPolynomial (Fin 2) ℂ
  den : Fin (n + 1) → Fin (m + 1) → MvPolynomial (Fin 2) ℂ
  hnum_hom : ∀ i j, (num i j).IsHomogeneous (degS i j)
  hden_hom : ∀ i j, (den i j).IsHomogeneous (degS i j)
  hnum_ne : ∀ i j, γ.P i ≠ 0 → γ.Q j ≠ 0 → num i j ≠ 0
  hden_ne : ∀ i j, γ.P i ≠ 0 → γ.Q j ≠ 0 → den i j ≠ 0
  htrans : ∀ i j i' j', γ.P i ≠ 0 → γ.Q j ≠ 0 → γ.P i' ≠ 0 → γ.Q j' ≠ 0 →
    num i j * den i' j' * (γ.P i) ^ d * γ.Q j' =
    num i' j' * den i j * (γ.P i') ^ d * γ.Q j

/-- Order of vanishing of a rational section of `γ^* O_{X'}(E)` at `p ∈ ℙ¹(ℂ)`, evaluated in a
    chart `(i, j)` containing `γ(p)`. -/
noncomputable def sectionOrd {n m : ℕ} (γ : Proj1Morphism n m) (d : ℕ)
    (s : RationalSection γ d) (p : ProjSpace 1) : ℤ :=
  open scoped Classical in
  let i := Classical.choose (γ.hP_nw p)
  let j := Classical.choose (γ.hQ_nw p)
  (homogOrd (s.num i j) p : ℤ) - (homogOrd (s.den i j) p : ℤ)

/-- Cartier intersection number `γ · E = k`, defined as the sum of orders of vanishing over
    `ℙ¹(ℂ)` of every nonzero rational section of `γ^* O_{X'}(E)`. -/
def HasIntersectionNumber {n m : ℕ} (γ : Proj1Morphism n m) (d : ℕ) (k : ℤ) : Prop :=
  Nonempty (RationalSection γ d) ∧
    ∀ s : RationalSection γ d, ∑ᶠ p : ProjSpace 1, sectionOrd γ d s p = k

/-- Existence of a lift `γ : ℙ¹(ℂ) → ℙ_sub(⨁_j O_{ℙ¹}(a_j))` of a degree-`df` cover
    `f : ℙ¹(ℂ) → Y ≅ ℙ¹(ℂ)` with tautological intersection number `C · E = k`, represented
    by a nowhere-vanishing line subbundle inclusion `O_{ℙ¹}(k) ↪ ⨁_j O_{ℙ¹}(df * a_j)`. -/
def HasNormalBundleLift (m : ℕ) (a : Fin (m + 1) → ℤ) (df : ℕ) (k : ℤ) : Prop :=
  ∃ h : Fin (m + 1) → MvPolynomial (Fin 2) ℂ,
    (∀ j : Fin (m + 1),
      if k ≤ (df : ℤ) * a j then
        (h j).IsHomogeneous (((df : ℤ) * a j - k).toNat)
      else
        h j = 0) ∧
    (∀ p : ProjSpace 1, ∃ j : Fin (m + 1), MvPolynomial.eval p.rep (h j) ≠ 0)

theorem main :
    -- (1) No universal sign or bound: every integer `k : ℤ` occurs as `C · E` for a smoothly
    -- embedded non-contracted curve `C ⊂ E` in a smooth blow-up `Bl_Y X → X` (codim `Y ≥ 2`).
    (∃ (n kX kY m dimX dimY d : ℕ)
      (FX : Fin kX → MvPolynomial (Fin (n + 1)) ℂ)
      (FY : Fin kY → MvPolynomial (Fin (n + 1)) ℂ)
      (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ),
      IsSmoothProjVariety dimX FX ∧
      IsSmoothProjVariety dimY FY ∧
      CenterSet FX g = ProjZeroSet FY ∧
      dimY + 2 ≤ dimX ∧
      IsSmoothBlowup dimX d FX g ∧
      ∀ k : ℤ, ∃ γ : Proj1Morphism n m,
        (∀ p, γ.eval p ∈ ExceptionalSet FX g) ∧
        γ.IsSmoothEmbedding ∧
        Set.range (fun p => (γ.eval p).1) = CenterSet FX g ∧
        (∃ p₁ p₂ : ProjSpace 1, (γ.eval p₁).1 ≠ (γ.eval p₂).1) ∧
        HasIntersectionNumber γ d k) ∧
    -- (2) Well-definedness and exact Cartier intersection formula for any projective blow-up.
    (∀ (n m d : ℕ) (γ : Proj1Morphism n m),
      1 ≤ d → 1 ≤ m →
      HasIntersectionNumber γ d ((d : ℤ) * (γ.deg1 : ℤ) - (γ.deg2 : ℤ))) ∧
    -- (3) Strict negativity for contracted curves in any projective blow-up.
    (∀ (n m d : ℕ) (γ : Proj1Morphism n m),
      1 ≤ d → 1 ≤ m →
      (∀ p₁ p₂ : ProjSpace 1, (γ.eval p₁).1 = (γ.eval p₂).1) →
      (∃ p₁ p₂ : ProjSpace 1, γ.eval p₁ ≠ γ.eval p₂) →
      ∃ k : ℤ, k < 0 ∧ HasIntersectionNumber γ d k) ∧
    -- (4) Exact necessary and sufficient normal-bundle characterization for split normal
    -- bundles `N_{Y/X} ≅ ⨁_j O_{ℙ¹}(a_j)` (`a_0 ≥ a_1 ≥ ... ≥ a_m`, codim `m + 1 ≥ 2`).
    (∀ (m : ℕ) (hm : 1 ≤ m) (a : Fin (m + 1) → ℤ), Antitone a →
      ∀ (df : ℕ), 1 ≤ df → ∀ k : ℤ,
        HasNormalBundleLift m a df k ↔
          (k = (df : ℤ) * a 0 ∨ k ≤ (df : ℤ) * a ⟨1, Nat.succ_lt_succ hm⟩)) := by
  sorry

end OMA.S_mo_143976
