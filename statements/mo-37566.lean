import Mathlib

/-!
# Cohomology of Zariski neighborhoods

Source: https://mathoverflow.net/questions/37566

Formalizes MathOverflow question 37566 (algori, Sep 03 2010):
Do there exist smooth compact (=complete) connected complex algebraic varieties `X ⊂ Y` and a
Zariski neighborhood `U` of `X` in `Y` such that the image of `H*(U, ℤ)` in `H*(X, ℤ)` under the
restriction map is different from the image of `H*(Y, ℤ)`?

Conventions:
* Complex projective space `CP N` is `(ℂ^(N + 1) \ {0}) / ℂˣ` equipped with its standard analytic
  (Euclidean quotient) topology. Every smooth projective complex algebraic variety is a smooth
  compact (=complete) complex algebraic variety; for an existential question, exhibiting smooth
  projective connected varieties `X ⊆ Y ⊆ CP N` establishes an affirmative answer in full
  generality.
* Zariski-closed subsets of `CP N` are common zero loci of sets of homogeneous polynomials in
  `MvPolynomial (Fin (N + 1)) ℂ`. A Zariski open subset `U` of `Y` has the form `U = Y \ D` for a
  Zariski-closed subset `D ⊆ CP N`.
* Smoothness of complex dimension `d` is given by the exact local complete intersection and full
  Jacobian rank criterion on standard affine charts `Z_k = 1`: every `p ∈ V` lies in an affine
  chart `k` at a point `a : Fin N → ℂ` with a Zariski-open neighborhood `h ≠ 0` on which `V` is
  cut out set-theoretically by `N - d` polynomials whose `(N - d) × N` Jacobian matrix at `a` has
  rank `N - d`.
* Integral singular cohomology `H^n(S, ℤ)` is defined directly from continuous singular simplices
  `C(stdSimplex ℝ (Fin (n + 1)), S)` and the standard alternating face-map coboundary `δ`.
-/

namespace OMA.S_mo_37566

/-- Projective scaling equivalence relation on `ℂ^(N + 1) \ {0}`. -/
def cpSetoid (N : ℕ) : Setoid { z : Fin (N + 1) → ℂ // z ≠ 0 } where
  r z w := ∃ c : ℂ, c ≠ 0 ∧ ∀ i, w.1 i = c * z.1 i
  iseqv :=
    ⟨fun z => ⟨1, one_ne_zero, fun i => (one_mul (z.1 i)).symm⟩,
     fun ⟨c, hc, h⟩ =>
       ⟨c⁻¹, inv_ne_zero hc, fun i => ((inv_mul_eq_iff_eq_mul₀ hc).mpr (h i)).symm⟩,
     fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
       ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁,
        fun i => (h₂ i).trans ((congrArg (c₂ * ·) (h₁ i)).trans (mul_assoc c₂ c₁ _).symm)⟩⟩

/-- Complex projective `N`-space `ℂℙ^N` with its analytic (Euclidean quotient) topology. -/
abbrev CP (N : ℕ) : Type := Quotient (cpSetoid N)

/-- Standard `k`-th affine chart `ℂ^N ↪ ℂℙ^N` inserting `1` at coordinate `k`. -/
def affineChart {N : ℕ} (k : Fin (N + 1)) (w : Fin N → ℂ) : CP N :=
  Quotient.mk (cpSetoid N)
    ⟨Fin.insertNth (α := fun _ => ℂ) k 1 w,
     fun h =>
       one_ne_zero
         ((Fin.insertNth_apply_same (α := fun _ => ℂ) k (1 : ℂ) w).symm.trans (congrFun h k))⟩

/-- A subset of `ℂℙ^N` is Zariski-closed if it is the common zero locus of a set of homogeneous
polynomials in `ℂ[Z_0, ..., Z_N]`. -/
def IsZariskiClosed {N : ℕ} (S : Set (CP N)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ I, ∃ d : ℕ, f.IsHomogeneous d) ∧
    S = { p : CP N | ∀ f ∈ I, ∀ (z : Fin (N + 1) → ℂ) (hz : z ≠ 0),
          Quotient.mk (cpSetoid N) ⟨z, hz⟩ = p → MvPolynomial.eval z f = 0 }

/-- A Zariski-open subset `U` of `Y ⊆ ℂℙ^N` is the complement in `Y` of a Zariski-closed set. -/
def IsZariskiOpenIn {N : ℕ} (U Y : Set (CP N)) : Prop :=
  U ⊆ Y ∧ ∃ D : Set (CP N), IsZariskiClosed D ∧ U = Y \ D

/-- The `(m × N)` complex Jacobian matrix of `g : Fin m → ℂ[w_1, ..., w_N]` at `a : Fin N → ℂ`. -/
noncomputable def jacobianMatrix {N m : ℕ} (g : Fin m → MvPolynomial (Fin N) ℂ) (a : Fin N → ℂ) :
    Matrix (Fin m) (Fin N) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval a (MvPolynomial.pderiv j (g i))

/-- Smooth, compact, connected complex projective algebraic variety of complex dimension `d`
in `ℂℙ^N`. -/
def IsSmoothProjectiveVariety {N : ℕ} (V : Set (CP N)) (d : ℕ) : Prop :=
  d ≤ N ∧
  IsZariskiClosed V ∧
  IsCompact V ∧
  IsConnected V ∧
  ∀ p ∈ V, ∃ (k : Fin (N + 1)) (a : Fin N → ℂ) (h : MvPolynomial (Fin N) ℂ)
      (g : Fin (N - d) → MvPolynomial (Fin N) ℂ),
    affineChart k a = p ∧
    MvPolynomial.eval a h ≠ 0 ∧
    (∀ w : Fin N → ℂ, MvPolynomial.eval w h ≠ 0 →
      (affineChart k w ∈ V ↔ ∀ i, MvPolynomial.eval w (g i) = 0)) ∧
    (jacobianMatrix g a).rank = N - d

/-- Continuous singular `n`-simplices in a topological space `S`. -/
abbrev SingularSimplex (S : Type*) [TopologicalSpace S] (n : ℕ) : Type _ :=
  C(stdSimplex ℝ (Fin (n + 1)), S)

/-- Integral singular `n`-cochains on a topological space `S`. -/
abbrev SingularCochain (S : Type*) [TopologicalSpace S] (n : ℕ) : Type _ :=
  SingularSimplex S n → ℤ

/-- The `i`-th face map `Δ^n → Δ^(n + 1)` omitting vertex `i`. -/
noncomputable def faceMap (n : ℕ) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map (S := ℝ) i.succAbove, stdSimplex.continuous_map (S := ℝ) i.succAbove⟩

/-- The singular coboundary operator `δ^n : C^n(S, ℤ) → C^(n + 1)(S, ℤ)`. -/
noncomputable def coboundary {S : Type*} [TopologicalSpace S] (n : ℕ)
    (c : SingularCochain S n) : SingularCochain S (n + 1) :=
  fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * c (σ.comp (faceMap n i))

/-- A singular `n`-cochain is a cocycle if its coboundary vanishes. -/
def IsCocycle {S : Type*} [TopologicalSpace S] (n : ℕ) (c : SingularCochain S n) : Prop :=
  coboundary n c = 0

/-- Cohomologous relation on singular `n`-cocycles. -/
def cohomSetoid (S : Type*) [TopologicalSpace S] :
    (n : ℕ) → Setoid { c : SingularCochain S n // IsCocycle n c }
  | 0 =>
    { r := fun c₁ c₂ => c₁.1 - c₂.1 = 0
      iseqv :=
        ⟨fun c => sub_self c.1,
         fun {c₁ c₂} h => (neg_sub c₁.1 c₂.1).symm.trans (neg_eq_zero.mpr h),
         fun {c₁ c₂ c₃} h₁ h₂ =>
           (sub_add_sub_cancel c₁.1 c₂.1 c₃.1).symm.trans
             ((congrArg₂ HAdd.hAdd h₁ h₂).trans (add_zero 0))⟩ }
  | m + 1 =>
    { r := fun c₁ c₂ => ∃ b : SingularCochain S m, coboundary m b = c₁.1 - c₂.1
      iseqv :=
        ⟨fun c =>
           ⟨0,
            (funext fun _ =>
              (Finset.sum_congr rfl fun (_ : Fin (m + 2)) _ => mul_zero _).trans
                Finset.sum_const_zero).trans (sub_self c.1).symm⟩,
         fun {c₁ c₂} ⟨b, hb⟩ =>
           ⟨-b,
            ((funext fun σ =>
              (Finset.sum_congr rfl fun (i : Fin (m + 2)) _ =>
                mul_neg ((-1 : ℤ) ^ (i : ℕ)) (b (σ.comp (faceMap m i)))).trans
                (Finset.sum_neg_distrib
                  (fun i : Fin (m + 2) => (-1 : ℤ) ^ (i : ℕ) * b (σ.comp (faceMap m i))))).trans
              (congrArg Neg.neg hb)).trans (neg_sub c₁.1 c₂.1)⟩,
         fun {c₁ c₂ c₃} ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ =>
           ⟨b₁ + b₂,
            ((funext fun _ =>
              (Finset.sum_congr rfl fun (_ : Fin (m + 2)) _ => mul_add _ _ _).trans
                Finset.sum_add_distrib).trans (congrArg₂ HAdd.hAdd hb₁ hb₂)).trans
              (sub_add_sub_cancel c₁.1 c₂.1 c₃.1)⟩⟩ }

/-- The `n`-th integral singular cohomology group `H^n(S, ℤ)`. -/
def SingularCohomology (S : Type*) [TopologicalSpace S] (n : ℕ) : Type _ :=
  Quotient (cohomSetoid S n)

/-- Pullback of singular `n`-cochains along a continuous map. -/
def cochainPullback {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (f : C(S₁, S₂)) (n : ℕ) (c : SingularCochain S₂ n) : SingularCochain S₁ n :=
  fun σ => c (f.comp σ)

/-- The restriction map `f* : H^n(S₂, ℤ) → H^n(S₁, ℤ)` induced by a continuous map `f : S₁ → S₂`. -/
def cohomologyPullback {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (f : C(S₁, S₂)) : (n : ℕ) → SingularCohomology S₂ n → SingularCohomology S₁ n
  | 0 =>
    Quotient.lift
      (fun c =>
        Quotient.mk (cohomSetoid S₁ 0)
          ⟨cochainPullback f 0 c.1,
           funext fun σ =>
             ((Finset.sum_congr rfl fun (i : Fin 2) _ =>
               congrArg (fun x => (-1 : ℤ) ^ (i : ℕ) * c.1 x)
                 (ContinuousMap.comp_assoc f σ (faceMap 0 i)).symm).trans
               (congrFun c.2 (f.comp σ)))⟩)
      (fun _ _ (h : _ = 0) => Quotient.sound (funext fun σ => congrFun h (f.comp σ)))
  | m + 1 =>
    Quotient.lift
      (fun c =>
        Quotient.mk (cohomSetoid S₁ (m + 1))
          ⟨cochainPullback f (m + 1) c.1,
           funext fun σ =>
             ((Finset.sum_congr rfl fun (i : Fin (m + 3)) _ =>
               congrArg (fun x => (-1 : ℤ) ^ (i : ℕ) * c.1 x)
                 (ContinuousMap.comp_assoc f σ (faceMap (m + 1) i)).symm).trans
               (congrFun c.2 (f.comp σ)))⟩)
      (fun _ _ (h : ∃ b, coboundary m b = _) =>
        match h with
        | ⟨b, hb⟩ =>
          Quotient.sound
            ⟨cochainPullback f m b,
             funext fun σ =>
               ((Finset.sum_congr rfl fun (i : Fin (m + 2)) _ =>
                 congrArg (fun x => (-1 : ℤ) ^ (i : ℕ) * b x)
                   (ContinuousMap.comp_assoc f σ (faceMap m i)).symm).trans
                 (congrFun hb (f.comp σ)))⟩)

/-- The continuous inclusion map of subspaces `A ⊆ B` in `ℂℙ^N`. -/
def subspaceInclusion {N : ℕ} {A B : Set (CP N)} (hAB : A ⊆ B) : C(A, B) :=
  ⟨Set.inclusion hAB, continuous_inclusion hAB⟩

/-- MathOverflow 37566: There exist smooth compact connected complex algebraic varieties `X ⊂ Y`
and a Zariski open neighborhood `U` of `X` in `Y` such that the image of `H*(U, ℤ)` in `H*(X, ℤ)`
under restriction differs from the image of `H*(Y, ℤ)` in `H*(X, ℤ)`. -/
theorem main :
    ∃ (N dX dY : ℕ) (X Y U : Set (CP N)) (hXY : X ⊆ Y) (hXU : X ⊆ U),
      IsSmoothProjectiveVariety X dX ∧
      IsSmoothProjectiveVariety Y dY ∧
      IsZariskiOpenIn U Y ∧
      ∃ n : ℕ,
        Set.range (cohomologyPullback (subspaceInclusion hXU) n) ≠
        Set.range (cohomologyPullback (subspaceInclusion hXY) n) := by
  sorry

end OMA.S_mo_37566
