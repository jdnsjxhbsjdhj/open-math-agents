import Mathlib

/-!
# An algebraic model of the critical group in the Blakers-Massey theorem

Source: https://mathoverflow.net/questions/132057

For a space X = A ∪ B with C = A ∩ B connected and the pairs (A, C), (B, C) 1-connected, the
critical triad group of X is the first possibly nonzero one, π₃(X; A, B). The post recalls that
Brown and Loday determine it, also when C is not simply connected, by a van Kampen theorem whose
algebraic side is a colimit of crossed squares. It asks how far the geometric connectivity proofs
can be given an algebraic model that also yields the critical group (Question 1), and for a direct
verification of the universal property of the proposed colimit (Question 2).

main carries out the algebraic side directly from generators and relations. The data are the
crossed modules M → P and N → P, standing for π₂(A, C) → π₁(C) and π₂(B, C) → π₁(C). Let T be
the group with generators m ⊗ n and the relations
  m m' ⊗ n = (ᵐm' ⊗ ᵐn) (m ⊗ n),   m ⊗ n n' = (m ⊗ n) (ⁿm ⊗ ⁿn').
Then

1. T, with the diagonal action of P, is a crossed square over M → P ← N with h (m, n) = m ⊗ n;
2. it is the colimit: for every crossed square L' over M' → P' ← N' and all morphisms of crossed
   modules (M, P) → (M', P') and (N, P) → (N', P') with the same map P → P', there is exactly one
   morphism of crossed squares from T extending them;
3. connectivity: if M or N is trivial then T is trivial;
4. if P is trivial, that is when C is simply connected, T is the usual tensor product of the
   abelian groups M and N, which is the classical answer of Blakers and Massey.

Conventions: a crossed square is taken in the sense of Loday, with the axioms listed below.

Scope: only the algebraic side, for squares (triads), is treated. The van Kampen theorem that
identifies the crossed square of the triad with this colimit is not proved, nor are the
n-cube versions.
-/

namespace OMA.S_mo_132057

universe u

/-- A crossed module M → P. -/
structure CrossedModule (M P : Type u) [Group M] [Group P] [MulDistribMulAction P M] where
  bd : M →* P
  equivariant : ∀ (p : P) (m : M), bd (p • m) = p * bd m * p⁻¹
  peiffer : ∀ m m' : M, bd m • m' = m * m' * m⁻¹

/-- A crossed square with corner L over the crossed modules X : M → P and Y : N → P. -/
structure CrossedSquare {M N P : Type u} [Group M] [Group N] [Group P] [MulDistribMulAction P M]
    [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P)
    (L : Type u) [Group L] [MulDistribMulAction P L] where
  lam : L →* M
  lam' : L →* N
  h : M → N → L
  lam_smul : ∀ (p : P) (l : L), lam (p • l) = p • lam l
  lam'_smul : ∀ (p : P) (l : L), lam' (p • l) = p • lam' l
  comm : ∀ l : L, X.bd (lam l) = Y.bd (lam' l)
  peiffer : ∀ l l' : L, X.bd (lam l) • l' = l * l' * l⁻¹
  lam_h : ∀ m n, lam (h m n) = m * (Y.bd n • m)⁻¹
  lam'_h : ∀ m n, lam' (h m n) = (X.bd m • n) * n⁻¹
  h_lam : ∀ l n, h (lam l) n = l * (Y.bd n • l)⁻¹
  h_lam' : ∀ m l, h m (lam' l) = (X.bd m • l) * l⁻¹
  h_mul_left : ∀ m m' n, h (m * m') n = (X.bd m • h m' n) * h m n
  h_mul_right : ∀ m n n', h m (n * n') = h m n * (Y.bd n • h m n')
  h_smul : ∀ (p : P) m n, h (p • m) (p • n) = p • h m n

section tensor

variable {M N P : Type u} [Group M] [Group N] [Group P] [MulDistribMulAction P M]
  [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P)

/-- The defining relations of the tensor product. -/
def rels : Set (FreeGroup (M × N)) :=
  {r | (∃ m m' n, r = FreeGroup.of (m * m', n) *
      (FreeGroup.of (X.bd m • m', X.bd m • n) * FreeGroup.of (m, n))⁻¹) ∨
    ∃ m n n', r = FreeGroup.of (m, n * n') *
      (FreeGroup.of (m, n) * FreeGroup.of (Y.bd n • m, Y.bd n • n'))⁻¹}

/-- The nonabelian tensor product of the crossed modules. -/
abbrev Tensor : Type u := PresentedGroup (rels X Y)

/-- The generator m ⊗ n. -/
def ten (m : M) (n : N) : Tensor X Y := PresentedGroup.of (m, n)

end tensor

theorem main :
    (∀ (M N P : Type u) [Group M] [Group N] [Group P] [MulDistribMulAction P M]
      [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P),
      (∃ (_ : MulDistribMulAction P (Tensor X Y)) (T : CrossedSquare X Y (Tensor X Y)),
        T.h = ten X Y ∧ (∀ (p : P) m n, p • ten X Y m n = ten X Y (p • m) (p • n)) ∧
        ∀ (M' N' P' L' : Type u) [Group M'] [Group N'] [Group P'] [Group L']
          [MulDistribMulAction P' M'] [MulDistribMulAction P' N'] [MulDistribMulAction P' L']
          (X' : CrossedModule M' P') (Y' : CrossedModule N' P') (S : CrossedSquare X' Y' L')
          (α : M →* M') (β : N →* N') (γ : P →* P'),
          (∀ m, X'.bd (α m) = γ (X.bd m)) → (∀ n, Y'.bd (β n) = γ (Y.bd n)) →
          (∀ (p : P) m, α (p • m) = γ p • α m) → (∀ (p : P) n, β (p • n) = γ p • β n) →
          ∃! φ : Tensor X Y →* L',
            (∀ t, S.lam (φ t) = α (T.lam t)) ∧ (∀ t, S.lam' (φ t) = β (T.lam' t)) ∧
            (∀ (p : P) t, φ (p • t) = γ p • φ t) ∧
            ∀ m n, φ (T.h m n) = S.h (α m) (β n)) ∧
      ((Subsingleton M ∨ Subsingleton N) → Subsingleton (Tensor X Y))) ∧
    (∀ (M N P : Type u) [CommGroup M] [CommGroup N] [Group P] [MulDistribMulAction P M]
      [MulDistribMulAction P N] (X : CrossedModule M P) (Y : CrossedModule N P),
      Subsingleton P →
      ∃ e : Additive (Tensor X Y) ≃+ TensorProduct ℤ (Additive M) (Additive N),
        ∀ m n, e (Additive.ofMul (ten X Y m n)) =
          TensorProduct.tmul ℤ (Additive.ofMul m) (Additive.ofMul n)) := by
  sorry

end OMA.S_mo_132057
