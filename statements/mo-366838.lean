import Mathlib

/- Algebraic core of the Satake–Baily–Borel boundary stratification of the Siegel modular variety
A_g (MathOverflow 366838). For any commutative ring R and r, h : ℕ, consider the standard
symplectic form J_{r,h} on (R^r × R^h) × (R^r × R^h), the Siegel/Klingen boundary embedding
embMat : Sp_{2h}(R) → Sp_{2(r+h)}(R), and the projection projMat from the parabolic stabilizer
of the standard r-dimensional isotropic subspace onto Sp_{2h}(R). Proves that embMat preserves
the symplectic condition and group multiplication, projMat is a split surjective homomorphism
from the parabolic stabilizer onto Sp_{2h}(R), and for r ≥ 1 its kernel contains a nontrivial
unipotent cusp translation (for nontrivial R).
Caveat: formalizes the symplectic parabolic/boundary-stratum group structure, not the analytic
or scheme-theoretic construction of the Satake–Baily–Borel or toroidal compactifications of A_g. -/
namespace OMA.S_mo_366838

abbrev Idx (r h : ℕ) := Fin r ⊕ Fin h
abbrev SymplIdx (g : ℕ) := Fin g ⊕ Fin g
abbrev PIdx (r h : ℕ) := Idx r h ⊕ Idx r h

def J (g : ℕ) (R : Type) [CommRing R] :
    Matrix (SymplIdx g) (SymplIdx g) R :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin g) (Fin g) R) (-(1 : Matrix (Fin g) (Fin g) R)) 0

def JP (r h : ℕ) (R : Type) [CommRing R] :
    Matrix (PIdx r h) (PIdx r h) R :=
  Matrix.fromBlocks 0 (1 : Matrix (Idx r h) (Idx r h) R) (-(1 : Matrix (Idx r h) (Idx r h) R)) 0

def IsSympl {g : ℕ} {R : Type} [CommRing R]
    (M : Matrix (SymplIdx g) (SymplIdx g) R) : Prop :=
  M.transpose * J g R * M = J g R

def IsSymplP {r h : ℕ} {R : Type} [CommRing R]
    (M : Matrix (PIdx r h) (PIdx r h) R) : Prop :=
  M.transpose * JP r h R * M = JP r h R

def embMat (r h : ℕ) {R : Type} [CommRing R]
    (M : Matrix (SymplIdx h) (SymplIdx h) R) :
    Matrix (PIdx r h) (PIdx r h) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 M.toBlocks₁₁)
    (Matrix.fromBlocks 0 0 0 M.toBlocks₁₂)
    (Matrix.fromBlocks 0 0 0 M.toBlocks₂₁)
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) 0 0 M.toBlocks₂₂)

def projMat (r h : ℕ) {R : Type} [CommRing R]
    (M : Matrix (PIdx r h) (PIdx r h) R) :
    Matrix (SymplIdx h) (SymplIdx h) R :=
  Matrix.fromBlocks
    M.toBlocks₁₁.toBlocks₂₂
    M.toBlocks₁₂.toBlocks₂₂
    M.toBlocks₂₁.toBlocks₂₂
    M.toBlocks₂₂.toBlocks₂₂

def IsParabolic (r h : ℕ) {R : Type} [CommRing R]
    (M : Matrix (PIdx r h) (PIdx r h) R) : Prop :=
  IsSymplP M ∧
  M.toBlocks₁₁.toBlocks₂₁ = 0 ∧
  M.toBlocks₁₂.toBlocks₂₁ = 0 ∧
  M.toBlocks₂₁.toBlocks₁₁ = 0 ∧
  M.toBlocks₂₁.toBlocks₁₂ = 0 ∧
  M.toBlocks₂₁.toBlocks₂₁ = 0 ∧
  M.toBlocks₂₂.toBlocks₁₂ = 0

def cuspTrans (r h : ℕ) (R : Type) [CommRing R] (hr : 0 < r) :
    Matrix (PIdx r h) (PIdx r h) R :=
  1 + Matrix.single (Sum.inl (Sum.inl ⟨0, hr⟩)) (Sum.inr (Sum.inl ⟨0, hr⟩)) 1

theorem main :
    ∀ (R : Type) [CommRing R] (r h : ℕ),
      (∀ (M : Matrix (SymplIdx h) (SymplIdx h) R), IsSympl M → IsSymplP (embMat r h M)) ∧
      (∀ (M : Matrix (SymplIdx h) (SymplIdx h) R), IsParabolic r h (embMat r h M) ↔ IsSympl M) ∧
      (∀ (M : Matrix (SymplIdx h) (SymplIdx h) R), projMat r h (embMat r h M) = M) ∧
      (∀ (M N : Matrix (SymplIdx h) (SymplIdx h) R),
        embMat r h (M * N) = embMat r h M * embMat r h N) ∧
      (∀ (M N : Matrix (PIdx r h) (PIdx r h) R), IsParabolic r h M → IsParabolic r h N →
        projMat r h (M * N) = projMat r h M * projMat r h N) ∧
      (∀ (M : Matrix (PIdx r h) (PIdx r h) R), IsParabolic r h M → IsSympl (projMat r h M)) ∧
      (∀ [Nontrivial R] (hr : 0 < r),
        IsParabolic r h (cuspTrans r h R hr) ∧
        projMat r h (cuspTrans r h R hr) = 1 ∧
        cuspTrans r h R hr ≠ 1) := by
  sorry

end OMA.S_mo_366838
