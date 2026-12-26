import Mathlib

/- The Littlewood-Richardson identity of the question, for every skew shape and every weight:
|SStd(nu/lam, mu)| = sum over eta of |Latt(nu/lam, eta)| * |SStd(eta, mu)|.

A skew diagram is the difference of two Young diagrams; a cell is (row, column). Entries are
taken in Fin r. The reading word runs through the rows from top to bottom and each row from
right to left, as in the question; a tableau is lattice when in every initial segment of that
word the letter i occurs at least as often as the letter i + 1. -/
namespace OMA.S_mo_222439

def shape {r : ℕ} (η : Fin r → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun i : Fin r => (Finset.range (η i)).image fun j => (i.val, j)

def IsSemistandard {r : ℕ} {D : Finset (ℕ × ℕ)} (T : D → Fin r) : Prop :=
  (∀ x y : D, x.1.1 = y.1.1 → x.1.2 < y.1.2 → T x ≤ T y) ∧
  (∀ x y : D, x.1.2 = y.1.2 → x.1.1 < y.1.1 → T x < T y)

/-- `x` is read no later than `y`. -/
def ReadLE (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ y.2 ≤ x.2)

open Classical in
noncomputable def SStd {r : ℕ} (D : Finset (ℕ × ℕ)) (μ : Fin r → ℕ) : Finset (D → Fin r) :=
  Finset.univ.filter fun T =>
    IsSemistandard T ∧ ∀ c, (Finset.univ.filter fun x => T x = c).card = μ c

open Classical in
noncomputable def Latt {r : ℕ} (D : Finset (ℕ × ℕ)) (η : Fin r → ℕ) : Finset (D → Fin r) :=
  (SStd D η).filter fun T =>
    ∀ p : D, ∀ a b : Fin r, b.val = a.val + 1 →
      (Finset.univ.filter fun x : D => ReadLE x.1 p.1 ∧ T x = b).card ≤
        (Finset.univ.filter fun x : D => ReadLE x.1 p.1 ∧ T x = a).card

theorem main : ∀ (r : ℕ) (lam ν : YoungDiagram), lam ≤ ν → ∀ μ : Fin r → ℕ,
    (SStd (ν.cells \ lam.cells) μ).card =
      ∑ η ∈ Fintype.piFinset
          (fun _ : Fin r => Finset.range ((ν.cells \ lam.cells).card + 1)),
        (Latt (ν.cells \ lam.cells) η).card * (SStd (shape η) μ).card := by
  sorry

end OMA.S_mo_222439
