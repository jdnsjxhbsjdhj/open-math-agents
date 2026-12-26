import Mathlib

/-!
# Chow's Moving Lemma (Parts 1 & 2) and Roberts's Algebraic Family Property

Source: https://mathoverflow.net/questions/116603
- Question: Discusses the two parts of Chow's moving lemma (as stated in J. Roberts, Appendix 2):
  (1) Given cycles $W, W'$ on $X$, there exists $W'' \sim_{\mathrm{rat}} W'$ such that
  $W \cdot W''$ is defined (proper intersection);
  (2) Well-definedness of the intersection product on the Chow group (via the "Moreover"
  algebraic $\mathbb{P}^1$-family $\{Z(t)\}$ meeting $W$ properly for almost all $t$).

Conventions & Scope:
- Part 1 (Abstract Chow Group Intersection Product — Exact Sufficiency & Necessity of Part 2):
  For an abelian group of cycles $Z$, rational-equivalence subgroup $R \le Z$ (Chow group
  $\mathrm{CH} = Z / R$), a proper-intersection relation $\mathrm{Proper} : Z \to Z \to \mathrm{Prop}$
  closed under sums/negatives in each argument, and a biadditive partial intersection product
  $\mathrm{inter} : \forall W_1\,W_2, \mathrm{Proper}\ W_1\ W_2 \to Z$:
  1. Assuming **Moving Lemma Part 1** (simultaneous moving: given $W_1, W_2, W'$, there exists
     $W'' \sim_{\mathrm{rat}} W'$ proper with both $W_1$ and $W_2$) AND **Moving Lemma Part 2**
     (proper intersection with a rationally trivial cycle is rationally trivial in both slots),
     there exists a **unique** biadditive intersection product $\cap : (Z/R) \times (Z/R) \to (Z/R)$
     extending $\mathrm{inter}$ on all proper pairs.
  2. Conversely (**indispensability of Part 2**): any map $\cap : (Z/R) \times (Z/R) \to (Z/R)$
     extending $\mathrm{inter}$ and annihilating $0$ in each slot forces Moving Lemma Part 2 to hold.
- Part 2 (Affine Translation Moving Lemma & Roberts's "Almost All $t$" Family for
  $\dim U_1 + \dim U_2 < n$):
  For any field $K$, $n : \mathbb{N}$, subspaces $U_1, U_2 \le K^n$ with
  $\dim U_1 + \dim U_2 < n$, and basepoints $a_1, a_2 \in K^n$:
  1. There exists $v \in K^n$ such that the $\mathbb{A}^1$-family
     $Z(t) = \{a_2 + t v + u \mid u \in U_2\}$ ($Z(0) = a_2 + U_2$) intersects $a_1 + U_1$
     non-emptily for **at most one** $t \in K$ (hence intersects properly/disjointly for all
     $t \in K$ except at most one).
  2. When $K$ is infinite, there exists $t \in K$ with $(a_1 + U_1) \cap Z(t) = \emptyset$.
- Part 3 (Transversal Moving Lemma & Roberts's Polynomial $\mathbb{A}^1$-Family for
  $\dim U_1 + \dim U_2 \ge n$):
  For any field $K$, $n : \mathbb{N}$, and subspaces $U_1, U_2 \le K^n$ with
  $\dim U_1 + \dim U_2 \ge n$:
  1. There exists $g \in \operatorname{GL}_n(K)$ (`IsUnit g.det`) such that $U_1$ and
     $g(U_2)$ intersect properly: $U_1 \sqcup g(U_2) = \top$ and
     $\dim(U_1 \sqcap g(U_2)) = \dim U_1 + \dim U_2 - n$.
  2. **Moreover (Roberts's "almost all $t$" algebraic family)**: for the linear $\mathbb{A}^1$-family
     $G(t) = (1 - t) I + t g$ ($G(0) = I$, $G(1) = g$), the set of bad parameters
     $\{t \in K \mid \neg \operatorname{IsUnit}(G(t).\det) \ \vee \ U_1 \sqcup G(t)(U_2) \ne \top\}$
     is **finite**, and for every good $t$, $G(t)$ is invertible, $U_1 \sqcup G(t)(U_2) = \top$,
     and $\dim(U_1 \sqcap G(t)(U_2)) = \dim U_1 + \dim U_2 - n$.
- Part 4 (Principal Hypersurface Moving in $\mathbb{C}[X_0, \dots, X_{n-1}]$):
  For any polynomial $f \in \mathbb{C}[X_0, \dots, X_{n-1}]$ and any $t \in \mathbb{C} \setminus \{0\}$,
  the translated hypersurface $f - t$ in the $\mathbb{A}^1$-family $\{f - t\}_{t \in \mathbb{C}}$
  is comaximal with $f$ (`Ideal.span {f, f - C t} = ⊤`), giving empty (proper) intersection
  for all $t \ne 0$.
- Not formalized: Chow's moving lemma for arbitrary singular/nonlinear projective cycles or
  Fulton's deformation to the normal cone.
-/

namespace OMA.S_mo_116603

/-! ### Part 1 Definitions: Abstract Cycle & Proper Intersection Structure -/

/-- An abstract cycle group $Z$ with rational-equivalence subgroup $R$, a proper-intersection
relation, and a biadditive partial intersection product. -/
structure CycleInterData (Z : Type) [AddCommGroup Z] where
  R : AddSubgroup Z
  Proper : Z → Z → Prop
  proper_zero_left : ∀ W, Proper 0 W
  proper_zero_right : ∀ W, Proper W 0
  proper_add_left : ∀ {W₁ W₂ W}, Proper W₁ W → Proper W₂ W → Proper (W₁ + W₂) W
  proper_neg_left : ∀ {W₁ W}, Proper W₁ W → Proper (-W₁) W
  proper_add_right : ∀ {W W₁ W₂}, Proper W W₁ → Proper W W₂ → Proper W (W₁ + W₂)
  proper_neg_right : ∀ {W W₁}, Proper W W₁ → Proper W (-W₁)
  inter : ∀ W₁ W₂, Proper W₁ W₂ → Z
  inter_add_left : ∀ {W₁ W₂ W} (h₁ : Proper W₁ W) (h₂ : Proper W₂ W),
    inter (W₁ + W₂) W (proper_add_left h₁ h₂) = inter W₁ W h₁ + inter W₂ W h₂
  inter_neg_left : ∀ {W₁ W} (h : Proper W₁ W),
    inter (-W₁) W (proper_neg_left h) = -(inter W₁ W h)
  inter_add_right : ∀ {W W₁ W₂} (h₁ : Proper W W₁) (h₂ : Proper W W₂),
    inter W (W₁ + W₂) (proper_add_right h₁ h₂) = inter W W₁ h₁ + inter W W₂ h₂
  inter_neg_right : ∀ {W W₁} (h : Proper W W₁),
    inter W (-W₁) (proper_neg_right h) = -(inter W W₁ h)

/-- Moving Lemma Part 1 (simultaneous moving of a cycle against any pair of cycles). -/
def MovingPart1 {Z : Type} [AddCommGroup Z] (D : CycleInterData Z) : Prop :=
  ∀ W₁ W₂ W' : Z, ∃ W'' : Z, W'' - W' ∈ D.R ∧ D.Proper W₁ W'' ∧ D.Proper W₂ W''

/-- Moving Lemma Part 2 (proper intersection preserves rational equivalence in both slots). -/
def MovingPart2 {Z : Type} [AddCommGroup Z] (D : CycleInterData Z) : Prop :=
  (∀ W X : Z, ∀ h : D.Proper W X, X ∈ D.R → D.inter W X h ∈ D.R) ∧
  (∀ X W : Z, ∀ h : D.Proper X W, X ∈ D.R → D.inter X W h ∈ D.R)

/-! ### Part 2 & 3 Definitions: Affine Subspaces & Linear Family -/

/-- The affine subspace $a + U \subseteq K^n$. -/
def affineSubspace {K : Type} [Field K] {n : ℕ} (a : Fin n → K)
    (U : Submodule K (Fin n → K)) : Set (Fin n → K) :=
  {x | ∃ u ∈ U, x = a + u}

/-- Linear $\mathbb{A}^1$-family of $n \times n$ matrices $G(t) = (1 - t) I + t g$. -/
def linFamily {K : Type} [Field K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (t : K) :
    Matrix (Fin n) (Fin n) K :=
  (1 - t) • (1 : Matrix (Fin n) (Fin n) K) + t • g

/-- Main theorem for MO 116603 (Chow's moving lemma, Parts 1 & 2, and Roberts's $\mathbb{A}^1$-family):
1. Abstract Chow-group intersection product: Moving Lemma Part 1 + Part 2 yields a unique
   biadditive product on $Z / R$ extending `inter`, and conversely any product on $Z / R$
   extending `inter` and annihilating $0$ forces Part 2 to hold.
2. Affine translation moving ($\dim U_1 + \dim U_2 < n$): there exists $v \in K^n$ such that
   $(a_1 + U_1) \cap ((a_2 + t v) + U_2)$ is nonempty for at most one $t \in K$ (and is empty
   for some $t \in K$ whenever $K$ is infinite).
3. Transversal linear moving & Roberts's "almost all $t$" family ($\dim U_1 + \dim U_2 \ge n$):
   there exists $g \in \operatorname{GL}_n(K)$ such that $U_1 \sqcup g(U_2) = \top$ and
   $\dim(U_1 \sqcap g(U_2)) = \dim U_1 + \dim U_2 - n$; moreover, for $G(t) = (1 - t) I + t g$,
   the set of bad $t \in K$ is finite, and every good $t \in K$ gives an invertible $G(t)$ with
   $U_1 \sqcup G(t)(U_2) = \top$ and $\dim(U_1 \sqcap G(t)(U_2)) = \dim U_1 + \dim U_2 - n$.
4. Hypersurface moving in $\mathbb{C}[X_0, \dots, X_{n-1}]$: for every $f$ and every $t \ne 0$,
   $\mathrm{Ideal.span}\{f, f - C(t)\} = \top$. -/
theorem main :
    -- Part 1: Abstract Chow-group well-definedness ⇔ Moving Lemma Part 2
    ((∀ (Z : Type) [AddCommGroup Z] (D : CycleInterData Z),
        MovingPart1 D → MovingPart2 D →
        ∃! cap : (Z ⧸ D.R) → (Z ⧸ D.R) → (Z ⧸ D.R),
          (∀ x₁ x₂ y, cap (x₁ + x₂) y = cap x₁ y + cap x₂ y) ∧
          (∀ x y₁ y₂, cap x (y₁ + y₂) = cap x y₁ + cap x y₂) ∧
          (∀ W₁ W₂ (h : D.Proper W₁ W₂),
            cap (QuotientAddGroup.mk W₁) (QuotientAddGroup.mk W₂) =
              QuotientAddGroup.mk (D.inter W₁ W₂ h))) ∧
     (∀ (Z : Type) [AddCommGroup Z] (D : CycleInterData Z)
        (cap : (Z ⧸ D.R) → (Z ⧸ D.R) → (Z ⧸ D.R)),
        (∀ x, cap x 0 = 0) →
        (∀ y, cap 0 y = 0) →
        (∀ W₁ W₂ (h : D.Proper W₁ W₂),
          cap (QuotientAddGroup.mk W₁) (QuotientAddGroup.mk W₂) =
            QuotientAddGroup.mk (D.inter W₁ W₂ h)) →
        MovingPart2 D)) ∧
    -- Part 2: Affine translation moving for dim U₁ + dim U₂ < n
    (∀ (K : Type) [Field K] (n : ℕ) (U₁ U₂ : Submodule K (Fin n → K)) (a₁ a₂ : Fin n → K),
      Module.finrank K U₁ + Module.finrank K U₂ < n →
      ∃ v : Fin n → K,
        (∀ t₁ t₂ : K,
          (affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t₁ • v) U₂).Nonempty →
          (affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t₂ • v) U₂).Nonempty →
          t₁ = t₂) ∧
        (Infinite K → ∃ t : K, affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t • v) U₂ = ∅)) ∧
    -- Part 3: Transversal moving & Roberts's finite-exceptional-set A¹-family for dim U₁ + dim U₂ ≥ n
    (∀ (K : Type) [Field K] (n : ℕ) (U₁ U₂ : Submodule K (Fin n → K)),
      n ≤ Module.finrank K U₁ + Module.finrank K U₂ →
      ∃ g : Matrix (Fin n) (Fin n) K,
        IsUnit g.det ∧
        U₁ ⊔ U₂.map (Matrix.mulVecLin g) = ⊤ ∧
        Module.finrank K ↥(U₁ ⊓ U₂.map (Matrix.mulVecLin g)) =
          Module.finrank K U₁ + Module.finrank K U₂ - n ∧
        Set.Finite {t : K | ¬ IsUnit (linFamily g t).det ∨
          U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) ≠ ⊤} ∧
        (∀ t : K, IsUnit (linFamily g t).det →
          U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) = ⊤ →
          Module.finrank K ↥(U₁ ⊓ U₂.map (Matrix.mulVecLin (linFamily g t))) =
            Module.finrank K U₁ + Module.finrank K U₂ - n)) ∧
    -- Part 4: Principal hypersurface moving in ℂ[X₀, ..., X_{n-1}]
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ) (t : ℂ), t ≠ 0 →
      Ideal.span ({f, f - MvPolynomial.C t} : Set (MvPolynomial (Fin n) ℂ)) = ⊤) := by
  sorry

end OMA.S_mo_116603
