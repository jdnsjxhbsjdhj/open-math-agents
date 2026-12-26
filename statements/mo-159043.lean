import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# MathOverflow 159043: Lifting Lie algebra cohomology class to Hochschild cochain

Source: https://mathoverflow.net/questions/159043

Let `L` be a Lie algebra over a field `K` and `I` a Lie ideal of `L`, so that the universal
enveloping algebra `N = U(I)` carries the canonical adjoint-derivation `L`-module structure
extending `a . iota(b) = iota([a, b])` for `a in L`, `b in I` (and satisfying
`b . x = iota(b) * x - x * iota(b)` for `b in I`, `x in N`).

For any `n : Nat`, consider the total cochain space
`bigoplus_{p + q = n} Hom_K(Lambda^p L, Hom_K(N^{otimes q}, N))` equipped with the total
Chevalley-Eilenberg and Hochschild differential `d_CE + (-1)^p d_H`, together with the restriction
compatibility condition along `I -> L` and `iota : I -> N`:
`c_{p+1, q}(a_0, ..., a_{p-1}, b)(x_0, ..., x_{q-1}) =`
`  sum_{k=0}^q (-1)^k c_{p, q+1}(a_0, ..., a_{p-1})(x_0, ..., x_{k-1}, iota(b), x_k, ..., x_{q-1})`
for `a_i in L`, `b in I`, `x_j in N` (for `n = 2`, a triple `(phi, rho, m)` with `m` a Hochschild
`2`-cocycle, `phi(a, b) = rho(a, iota(b))` for `a in L`, `b in I`, and
`rho(b, x) = m(iota(b), x) - m(x, iota(b))` for `b in I`, `x in N`).

Does every cohomology class in `H^n(L, N)` (equivalently, every Chevalley-Eilenberg `n`-cocycle
`phi in Hom_K(Lambda^n L, N)`) lift to such a compatible total `n`-cocycle?
-/

namespace OMA.S_mo_159043

/-- Upper-triangular `2 x 2` block endomorphism `(u, v) |-> (x * u, x * v + y * u)` of `N x N`. -/
def derivBlockEnd {K N : Type} [CommRing K] [Ring N] [Algebra K N] (x y : N) :
    (N × N) →ₗ[K] (N × N) where
  toFun p := (x * p.1, x * p.2 + y * p.1)
  map_add' p q :=
    Prod.ext (mul_add x p.1 q.1)
      ((congrArg₂ (· + ·) (mul_add x p.2 q.2) (mul_add y p.1 q.1)).trans
        (add_add_add_comm _ _ _ _))
  map_smul' r p :=
    Prod.ext (mul_smul_comm r x p.1)
      ((congrArg₂ (· + ·) (mul_smul_comm r x p.2) (mul_smul_comm r y p.1)).trans
        (smul_add r _ _).symm)

/-- Algebra homomorphism `U(I) -> End_K(U(I) x U(I))` extending the derivation block
`b |-> ((u, v) |-> (iota(b) * u, iota(b) * v + iota([a, b]) * u))` for `a : L`. -/
noncomputable def adjointBlockAlgHom {K : Type} [CommRing K] {L : Type} [LieRing L]
    [LieAlgebra K L] (I : LieIdeal K L) (a : L) :
    UniversalEnvelopingAlgebra K I →ₐ[K]
      Module.End K (UniversalEnvelopingAlgebra K I × UniversalEnvelopingAlgebra K I) :=
  UniversalEnvelopingAlgebra.lift K
    (@LieHom.mk K I _ _ _ _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
      (LinearMap.mk (AddHom.mk (fun b =>
    derivBlockEnd (UniversalEnvelopingAlgebra.ι K b)
      (UniversalEnvelopingAlgebra.ι K ⟨⁅a, (b : L)⁆, I.lie_mem b.2⟩)
        ) (fun b₁ b₂ =>
    let ι := UniversalEnvelopingAlgebra.ι K (L := I)
    let d : I → I := fun x => ⟨⁅a, (x : L)⁆, I.lie_mem x.2⟩
    have hd : ι (d (b₁ + b₂)) = ι (d b₁) + ι (d b₂) :=
      (congrArg ι (Subtype.ext (lie_add a (b₁ : L) (b₂ : L)))).trans (ι.map_add _ _)
    LinearMap.ext fun p => Prod.ext
      ((congrArg (· * p.1) (ι.map_add b₁ b₂)).trans (add_mul _ _ p.1))
      ((congrArg₂ (· + ·)
          ((congrArg (· * p.2) (ι.map_add b₁ b₂)).trans (add_mul _ _ p.2))
          ((congrArg (· * p.1) hd).trans (add_mul _ _ p.1))).trans
        (add_add_add_comm _ _ _ _))
        )) (fun r b =>
    let ι := UniversalEnvelopingAlgebra.ι K (L := I)
    let d : I → I := fun x => ⟨⁅a, (x : L)⁆, I.lie_mem x.2⟩
    have hd : ι (d (r • b)) = r • ι (d b) :=
      (congrArg ι (Subtype.ext (lie_smul r a (b : L)))).trans (ι.map_smul r _)
    LinearMap.ext fun p => Prod.ext
      ((congrArg (· * p.1) (ι.map_smul r b)).trans (smul_mul_assoc r _ p.1))
      ((congrArg₂ (· + ·)
          ((congrArg (· * p.2) (ι.map_smul r b)).trans (smul_mul_assoc r _ p.2))
          ((congrArg (· * p.1) hd).trans (smul_mul_assoc r _ p.1))).trans
        (smul_add r _ _).symm)
        ))
      fun {b₁ b₂} =>
    let ι := UniversalEnvelopingAlgebra.ι K (L := I)
    let d : I → I := fun x => ⟨⁅a, (x : L)⁆, I.lie_mem x.2⟩
    have hc : ∀ x y : I, ι ⁅x, y⁆ = ι x * ι y - ι y * ι x :=
      fun x y => @LieHom.map_lie K I _ _ _ _
        LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra ι x y
    have hd_lie : ι (d ⁅b₁, b₂⁆) =
        (ι b₁ * ι (d b₂) + ι (d b₁) * ι b₂) - (ι b₂ * ι (d b₁) + ι (d b₂) * ι b₁) :=
      calc ι (d ⁅b₁, b₂⁆)
          = ι ⁅d b₁, b₂⁆ + ι ⁅b₁, d b₂⁆ :=
              (congrArg ι (Subtype.ext (leibniz_lie a (b₁ : L) (b₂ : L)))).trans (ι.map_add _ _)
        _ = (ι (d b₁) * ι b₂ - ι b₂ * ι (d b₁)) + (ι b₁ * ι (d b₂) - ι (d b₂) * ι b₁) :=
              congrArg₂ (· + ·) (hc (d b₁) b₂) (hc b₁ (d b₂))
        _ = (ι b₁ * ι (d b₂) + ι (d b₁) * ι b₂) - (ι b₂ * ι (d b₁) + ι (d b₂) * ι b₁) :=
              (sub_add_sub_comm _ _ _ _).trans (congrArg₂ (· - ·) (add_comm _ _) rfl)
    have hmul : ∀ x₁ x₂ z : UniversalEnvelopingAlgebra K I,
        (x₁ * x₂ - x₂ * x₁) * z = x₁ * (x₂ * z) - x₂ * (x₁ * z) :=
      fun x₁ x₂ z => (sub_mul (x₁ * x₂) (x₂ * x₁) z).trans
        (congrArg₂ (· - ·) (mul_assoc x₁ x₂ z) (mul_assoc x₂ x₁ z))
    LinearMap.ext fun p => Prod.ext
      ((congrArg (· * p.1) (hc b₁ b₂)).trans (hmul _ _ p.1))
      (calc ι ⁅b₁, b₂⁆ * p.2 + ι (d ⁅b₁, b₂⁆) * p.1
          = (ι b₁ * (ι b₂ * p.2) - ι b₂ * (ι b₁ * p.2)) +
              ((ι b₁ * (ι (d b₂) * p.1) + ι (d b₁) * (ι b₂ * p.1)) -
                (ι b₂ * (ι (d b₁) * p.1) + ι (d b₂) * (ι b₁ * p.1))) :=
              congrArg₂ (· + ·)
                ((congrArg (· * p.2) (hc b₁ b₂)).trans (hmul _ _ p.2))
                ((congrArg (· * p.1) hd_lie).trans ((sub_mul _ _ p.1).trans
                  (congrArg₂ (· - ·)
                    ((add_mul _ _ p.1).trans
                      (congrArg₂ (· + ·) (mul_assoc _ _ p.1) (mul_assoc _ _ p.1)))
                    ((add_mul _ _ p.1).trans
                      (congrArg₂ (· + ·) (mul_assoc _ _ p.1) (mul_assoc _ _ p.1))))))
        _ = (ι b₁ * (ι b₂ * p.2 + ι (d b₂) * p.1) + ι (d b₁) * (ι b₂ * p.1)) -
              (ι b₂ * (ι b₁ * p.2 + ι (d b₁) * p.1) + ι (d b₂) * (ι b₁ * p.1)) :=
              (sub_add_sub_comm _ _ _ _).trans (congrArg₂ (· - ·)
                ((add_assoc _ _ _).symm.trans
                  (congrArg (· + _) (mul_add (ι b₁) _ _).symm))
                ((add_assoc _ _ _).symm.trans
                  (congrArg (· + _) (mul_add (ι b₂) _ _).symm))))
)

/-- The canonical left `L`-module action `a . x` on `N = U(I)` by `K`-algebra derivations,
characterized by `a . iota(b) = iota([a, b])` for all `a : L` and `b : I`. -/
noncomputable def envelopingAct {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (a : L) :
    UniversalEnvelopingAlgebra K I →ₗ[K] UniversalEnvelopingAlgebra K I :=
  let F := (adjointBlockAlgHom I a).toLinearMap
  { toFun := fun x => ((F x) (1, 0)).2
    map_add' := fun x y => congrArg (fun g => (g (1, 0)).2) (F.map_add x y)
    map_smul' := fun r x => congrArg (fun g => (g (1, 0)).2) (F.map_smul r x) }

/-- Space of Hochschild `q`-cochains `Hom_K(N^{otimes q}, N)` of a `K`-algebra `N` with
coefficients in the standard `N`-bimodule `N`. -/
abbrev HochschildCochain (K N : Type) [CommRing K] [Ring N] [Algebra K N] (q : ℕ) : Type :=
  MultilinearMap K (fun _ : Fin q => N) N

/-- Contract adjacent entries `i` and `i + 1` of a `(q + 1)`-tuple in `N` by multiplication. -/
def contractAdj {N : Type} [Mul N] {q : ℕ} (i : Fin q) (x : Fin (q + 1) → N) (j : Fin q) : N :=
  if j.1 < i.1 then x j.castSucc
  else if j.1 = i.1 then x i.castSucc * x i.succ
  else x j.succ

/-- Standard Hochschild coboundary `(d_H f)(x_0, ..., x_q)` of a Hochschild `q`-cochain `f`:
`x_0 * f(x_1, ..., x_q) + sum_{i=0}^{q-1} (-1)^{i+1} f(x_0, ..., x_i * x_{i+1}, ..., x_q)`
`+ (-1)^{q+1} f(x_0, ..., x_{q-1}) * x_q`. -/
def hochschildDiffEval {K N : Type} [CommRing K] [Ring N] [Algebra K N] {q : ℕ}
    (f : HochschildCochain K N q) (x : Fin (q + 1) → N) : N :=
  x 0 * f (Fin.tail x) +
    (∑ i : Fin q, ((-1 : ℤ) ^ (i.1 + 1)) • f (contractAdj i x)) +
    ((-1 : ℤ) ^ (q + 1)) • (f (Fin.init x) * x (Fin.last q))

/-- Induced `L`-module action on `q`-cochains `(Fin q -> N) -> N`:
`(a . f)(x_0, ..., x_{q-1}) = a . f(x) - sum_{i=0}^{q-1} f(x_0, ..., a . x_i, ..., x_{q-1})`. -/
noncomputable def hochschildActEval {K : Type} [CommRing K] {L : Type} [LieRing L]
    [LieAlgebra K L] (I : LieIdeal K L) {q : ℕ} (a : L)
    (f : (Fin q → UniversalEnvelopingAlgebra K I) → UniversalEnvelopingAlgebra K I)
    (x : Fin q → UniversalEnvelopingAlgebra K I) : UniversalEnvelopingAlgebra K I :=
  envelopingAct I a (f x) -
    ∑ i : Fin q, f (Function.update x i (envelopingAct I a (x i)))

/-- Given `i < j` in `Fin (k + 2)`, delete both `a i` and `a j` and prepend `[a i, a j]`. -/
def insertBracket {L : Type} [Bracket L L] {k : ℕ} (i j : Fin (k + 2)) (hij : i < j)
    (a : Fin (k + 2) → L) : Fin (k + 1) → L :=
  let i' : Fin (k + 1) := ⟨i.1, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)⟩
  Fin.cons ⁅a i, a j⁆ (i'.removeNth (j.removeNth a))

/-- Standard Chevalley-Eilenberg coboundary `(d_CE phi)(a_0, ..., a_p)` for an alternating
`p`-cochain `phi : Lambda^p L -> M` with action `act : L -> M -> M`:
`sum_{i=0}^p (-1)^i act(a_i, phi(a_{hat i}))`
`+ sum_{0 <= i < j <= p} (-1)^{i+j} phi([a_i, a_j], a_{hat i, hat j})`. -/
def ceDiffEval {L M : Type} [Bracket L L] [AddCommGroup M] (act : L → M → M) :
    (p : ℕ) → ((Fin p → L) → M) → (Fin (p + 1) → L) → M
  | 0, φ, a => act (a 0) (φ Fin.elim0)
  | k + 1, φ, a =>
      (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) • act (a i) (φ (i.removeNth a))) +
      (∑ i : Fin (k + 2), ∑ j : {j : Fin (k + 2) // i < j},
        ((-1 : ℤ) ^ (i.1 + j.1.1)) • φ (insertBracket i j.1 j.2 a))

/-- A Chevalley-Eilenberg `n`-cochain `phi in Hom_K(Lambda^n L, U(I))` is a Lie algebra
`n`-cocycle if `d_CE phi = 0`. -/
def IsLieCocycle {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ)
    (φ : AlternatingMap K L (UniversalEnvelopingAlgebra K I) (Fin n)) : Prop :=
  ∀ a : Fin (n + 1) → L, ceDiffEval (fun x u => envelopingAct I x u) n φ a = 0

/-- A degree-`n` cochain in `bigoplus_{p + q = n} Hom_K(Lambda^p L, Hom_K(N^{otimes q}, N))`
where `N = U(I)`. -/
def TotalCochain (K : Type) [CommRing K] (L : Type) [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) : Type :=
  (p : Fin (n + 1)) →
    AlternatingMap K L (HochschildCochain K (UniversalEnvelopingAlgebra K I) (n - p.1)) (Fin p.1)

/-- The total cocycle condition `(d_CE + (-1)^p d_H)(c) = 0` in every bidegree `(p, n + 1 - p)`
with `0 <= p <= n + 1`. -/
def IsTotalCocycle {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) : Prop :=
  (∀ x : Fin (n + 1) → UniversalEnvelopingAlgebra K I,
    hochschildDiffEval (c ⟨0, Nat.zero_lt_succ n⟩ Fin.elim0) x = 0) ∧
  (∀ (p : ℕ) (hp : p < n) (a : Fin (p + 1) → L)
      (x : Fin (n - (p + 1) + 1) → UniversalEnvelopingAlgebra K I),
    ceDiffEval (fun y g => hochschildActEval I y g) p
      (fun b z => c ⟨p, Nat.lt_succ_of_lt hp⟩ b z) a
      (x ∘ Fin.cast ((Nat.sub_succ' n p).symm ▸ Nat.sub_add_cancel (Nat.sub_pos_of_lt hp)).symm) +
    ((-1 : ℤ) ^ (p + 1)) •
      hochschildDiffEval (c ⟨p + 1, Nat.succ_lt_succ hp⟩ a) x = 0) ∧
  (∀ a : Fin (n + 1) → L,
    ceDiffEval (fun y u => envelopingAct I y u) n
      (fun b => c ⟨n, Nat.lt_succ_self n⟩ b
        (Fin.elim0 ∘ Fin.cast (Nat.sub_self n))) a = 0)

/-- The restriction compatibility condition induced by `I -> L` and `iota : I -> U(I)`:
for every `p + 1 <= n` (with `q = n - (p + 1)`), `a : Fin p -> L`, `b : I`, and `x : Fin q -> N`,
`c_{p+1, q}(a_0, ..., a_{p-1}, b)(x_0, ..., x_{q-1}) =`
`  sum_{k=0}^q (-1)^k c_{p, q+1}(a_0, ..., a_{p-1})(x_0, ..., x_{k-1}, iota(b), x_k, ..., x_{q-1})`.
For `n = 2`, this asserts `phi(a, b) = rho(a, iota(b))` for `a in L`, `b in I`, and
`rho(b, x) = m(iota(b), x) - m(x, iota(b))` for `b in I`, `x in N`. -/
def IsCompatible {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) : Prop :=
  ∀ (p : ℕ) (hp : p + 1 ≤ n) (a : Fin p → L) (b : I)
    (x : Fin (n - (p + 1)) → UniversalEnvelopingAlgebra K I),
    c ⟨p + 1, Nat.lt_succ_of_le hp⟩ (Fin.snoc a (b : L)) x =
      ∑ k : Fin (n - (p + 1) + 1),
        ((-1 : ℤ) ^ k.1) •
          c ⟨p, Nat.lt_succ_of_lt hp⟩ a
            (k.insertNth (UniversalEnvelopingAlgebra.ι K b) x ∘
              Fin.cast ((Nat.sub_succ' n p).symm ▸
                Nat.sub_add_cancel (Nat.sub_pos_of_lt hp)).symm)

/-- Evaluation of the top bidegree `(n, 0)` component of a total `n`-cochain `c` as a
Chevalley-Eilenberg `n`-cochain `Lambda^n L -> U(I)`. -/
def topComponentEval {K : Type} [CommRing K] {L : Type} [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (n : ℕ) (c : TotalCochain K L I n) (a : Fin n → L) :
    UniversalEnvelopingAlgebra K I :=
  c ⟨n, Nat.lt_succ_self n⟩ a (Fin.elim0 ∘ Fin.cast (Nat.sub_self n))

/-- Every Lie algebra cohomology class in `H^n(L, U(I))` (and in fact every Chevalley-Eilenberg
`n`-cocycle `phi in Hom_K(Lambda^n L, U(I))`) lifts to a restriction-compatible total `n`-cocycle
in `bigoplus_{p + q = n} Hom_K(Lambda^p L, Hom_K(U(I)^{otimes q}, U(I)))`. -/
theorem main :
    ∀ (K : Type) [Field K] (L : Type) [LieRing L] [LieAlgebra K L]
      (I : LieIdeal K L) (n : ℕ)
      (φ : AlternatingMap K L (UniversalEnvelopingAlgebra K I) (Fin n)),
      IsLieCocycle I n φ →
      ∃ c : TotalCochain K L I n,
        IsTotalCocycle I n c ∧ IsCompatible I n c ∧
          ∀ a : Fin n → L, topComponentEval I n c a = φ a := by
  sorry

end OMA.S_mo_159043
