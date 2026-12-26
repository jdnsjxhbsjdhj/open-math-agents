import Mathlib

/- Ordinators of the ordered real field. Formulas of the language with 0, 1, addition, multiplication, equality, order and one unary predicate U, with de Bruijn variables. A formula defines, from a set A of reals interpreting U, the set of reals x satisfying it when all free variables take the value x. -/
namespace OMA.S_mo_453264

inductive Term where
  | var (n : ℕ)
  | zero
  | one
  | add (s t : Term)
  | mul (s t : Term)

inductive Form where
  | eq (s t : Term)
  | lt (s t : Term)
  | mem (t : Term)
  | neg (p : Form)
  | conj (p q : Form)
  | ex (p : Form)

noncomputable def Term.val (e : ℕ → ℝ) : Term → ℝ
  | .var n => e n
  | .zero => 0
  | .one => 1
  | .add s t => s.val e + t.val e
  | .mul s t => s.val e * t.val e

def cons (x : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => e n

def Sat (A : Set ℝ) : Form → (ℕ → ℝ) → Prop
  | .eq s t, e => s.val e = t.val e
  | .lt s t, e => s.val e < t.val e
  | .mem t, e => t.val e ∈ A
  | .neg p, e => ¬ Sat A p e
  | .conj p q, e => Sat A p e ∧ Sat A q e
  | .ex p, e => ∃ x : ℝ, Sat A p (cons x e)

def defines (p : Form) (A : Set ℝ) : Set ℝ := {x | Sat A p (fun _ => x)}

/- The set A, with the usual order of the reals, has order type a. -/
def HasType (A : Set ℝ) (a : Ordinal.{0}) : Prop := Nonempty (a.ToType ≃o A)

/- F is an ordinator, witnessed uniformly on every well ordered set of reals. -/
def Ordinator (F : Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∃ p : Form, ∀ (a : Ordinal.{0}) (A : Set ℝ), HasType A a → HasType (defines p A) (F a)

theorem main :
    (∀ a : Ordinal.{0}, a < Ordinal.omega 1 → ∃ A : Set ℝ, HasType A a) ∧
    Ordinator (fun a => a) ∧
    (∀ m : ℕ, Ordinator (fun _ => (m : Ordinal.{0}))) ∧
    (∀ F G, Ordinator F → Ordinator G → Ordinator (fun a => F a + G a)) ∧
    (∀ F G, Ordinator F → Ordinator G → Ordinator (fun a => F a * G a)) ∧
    (∀ F G, Ordinator F → Ordinator G → Ordinator (fun a => F (G a))) ∧
    (∀ n : ℕ, Ordinator (fun a => a ^ n)) ∧
    (∃ E : Ordinal.{0} → Ordinal.{0} → Ordinal.{0},
      (∀ o < Ordinal.omega0 ^ Ordinal.omega0, Ordinator (E o)) ∧
      (∀ o o' : Ordinal.{0}, o < o' → o' < Ordinal.omega0 ^ Ordinal.omega0 →
        ∀ a : Ordinal.{0}, Ordinal.omega0 ≤ a → E o a < E o' a)) := by
  sorry

end OMA.S_mo_453264
