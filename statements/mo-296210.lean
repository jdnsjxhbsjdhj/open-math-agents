import Mathlib

/-!
# Short permutation words and transposition cosets

Source: https://mathoverflow.net/questions/296210 (CC BY-SA).
Formalization: @manolosake.

For any generator alphabet (include inverses when they are allowed), compile
two tables of actual words at chosen depths. Match the inverse-prefix action
on the target against the suffix action on the start. This detects every
word within the sum of the depths and the matching entries reconstruct one.
The regular action searches for a specific permutation. The action on left
cosets searches for any representative in the prescribed coset. Sorting or
indexing the tables by their action values avoids trying every pair.

As a limit on uniform guarantees, the usual adjacent transpositions generate
S₆₀, yet swapping the two extreme letters needs exactly 117 letters. The proof
tracks the two letters through every generator and supplies an attaining word.
-/

namespace OMA.S_mo_296210

def words {G : Type*} (A : List G) : ℕ → List (List G)
  | 0 => [[]]
  | k+1 =>
    let W := words A k
    W ++ A.flatMap (fun a => W.map (List.cons a))

def leftTable {G X : Type*} [Group G] [MulAction G X] (A : List G) (y : X) (a : ℕ) :=
  (words A a).map fun w => (w.prod⁻¹ • y, w)

def rightTable {G X : Type*} [Group G] [MulAction G X] (A : List G) (x : X) (b : ℕ) :=
  (words A b).map fun w => (w.prod • x, w)

/-- The actual adjacent transposition on the indicated two letters. -/
def adjacent {n : ℕ} (i : Fin n) : Equiv.Perm (Fin (n+1)) := Equiv.swap i.castSucc i.succ

def score {n : ℕ} (a b : Fin n) : ℤ :=
  (a.val : ℤ) - (b.val : ℤ) - (if b < a then 1 else 0)

theorem main :
    (∀ {G : Type} (A : List G) (k : ℕ) (w : List G),
      w ∈ words A k ↔ w.length ≤ k ∧ ∀ g ∈ w, g ∈ A) ∧
    (∀ {G X : Type} [Group G] [MulAction G X] (A : List G) (a b : ℕ) (x y : X),
      (leftTable A y a).length = (A.length+1)^a ∧
      (rightTable A x b).length = (A.length+1)^b ∧
      ((∃ w ∈ words A (a+b), w.prod • x = y) ↔
        ∃ z : X, ∃ u v : List G, (z,u) ∈ leftTable A y a ∧ (z,v) ∈ rightTable A x b) ∧
      ∀ z (u v : List G), (z,u) ∈ leftTable A y a → (z,v) ∈ rightTable A x b →
        u++v ∈ words A (a+b) ∧ (u++v).prod • x = y) ∧
    (∀ {n : ℕ} (w : List (Fin n)) (a b : Fin (n+1)), a ≠ b →
      score ((w.map adjacent).prod a) ((w.map adjacent).prod b) - score a b ≤ (w.length : ℤ)) ∧
    Subgroup.closure (Set.range (adjacent (n:=59))) = ⊤ ∧
    IsLeast {k : ℕ | ∃ w : List (Fin 59), w.length = k ∧
      (w.map adjacent).prod = Equiv.swap (0 : Fin 60) 59} 117 := by
  sorry

end OMA.S_mo_296210
