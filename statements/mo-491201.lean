import Mathlib

/-!
# Relative consistency by interpretations needs only a feasible proof translation

Source: https://mathoverflow.net/questions/491201
Credit: @Kay0k1

The post asks which fragments of set theory or arithmetic suffice to prove that Con(ZF) implies Con(ZF + ¬CH),
and what is the right way to think about the mathematics that such a proof requires.

Such results are obtained from an interpretation: formulas `dom`, `memF`, `eqF` which define in the
theory `T` a domain, a membership relation and an equality relation, so that `T` proves the
translation of each axiom of `S`. The theorem says that every derivation of size `n` in `S`
is translated into a derivation in `T` whose size has an explicit bound, which is polynomial in `n`
if the translated axioms have proofs of polynomial size. So Con(T) → Con(S) is proved by a finite
manipulation of derivations, without any set theory in the metatheory.
-/

namespace OMA.S_mo_491201

/-- Formulas of set theory. Bound variables are given by de Bruijn indices: `all` binds the
variable `0`. Equality is a relation symbol whose axioms belong to the theories. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | bot : Fm
  | imp (φ ψ : Fm) : Fm
  | all (φ : Fm) : Fm

/-- The renaming `σ` below a quantifier. -/
def up (σ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => σ n + 1

/-- Renaming of the free variables. -/
def ren (σ : ℕ → ℕ) : Fm → Fm
  | .mem i j => .mem (σ i) (σ j)
  | .eq i j => .eq (σ i) (σ j)
  | .bot => .bot
  | .imp φ ψ => .imp (ren σ φ) (ren σ ψ)
  | .all φ => .all (ren (up σ) φ)

/-- The renaming that replaces the variable `0` by `k` and removes one quantifier. -/
def inst (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n + 1 => n

/-- A sentence is a formula without free variables. -/
def Sentence (φ : Fm) : Prop := ∀ σ, ren σ φ = φ

/-- The number of symbols of a formula, where an atomic formula counts as one symbol. -/
def len : Fm → ℕ
  | .mem _ _ => 1
  | .eq _ _ => 1
  | .bot => 1
  | .imp φ ψ => len φ + len ψ + 1
  | .all φ => len φ + 1

/-- `Pf T n Γ φ` means that there is a derivation of `φ` from `T` and the assumptions `Γ`, in classical
natural deduction, of size `n`. The size is the sum of the lengths of the conclusions of all steps. -/
inductive Pf (T : Set Fm) : ℕ → List Fm → Fm → Prop
  | ax {Γ φ} : φ ∈ T → Pf T (len φ) Γ φ
  | hyp {Γ φ} : φ ∈ Γ → Pf T (len φ) Γ φ
  | impI {n Γ φ ψ} : Pf T n (φ :: Γ) ψ → Pf T (n + len (.imp φ ψ)) Γ (.imp φ ψ)
  | impE {m n Γ φ ψ} : Pf T m Γ (.imp φ ψ) → Pf T n Γ φ → Pf T (m + n + len ψ) Γ ψ
  | raa {n Γ φ} : Pf T n (.imp φ .bot :: Γ) .bot → Pf T (n + len φ) Γ φ
  | allI {n Γ φ} : Pf T n (Γ.map (ren Nat.succ)) φ → Pf T (n + len (.all φ)) Γ (.all φ)
  | allE {n Γ φ} (k : ℕ) : Pf T n Γ (.all φ) → Pf T (n + len φ) Γ (ren (inst k) φ)

/-- `T` is consistent. -/
def Con (T : Set Fm) : Prop := ∀ n, ¬ Pf T n [] .bot

/-- Formulas defining a domain (in the variable `0`), and a membership and an equality relation (in the
variables `0` and `1`). -/
structure Interp where
  dom : Fm
  memF : Fm
  eqF : Fm

/-- The renaming that puts `i` for the variable `0` and `j` for the others. -/
def two (i j : ℕ) : ℕ → ℕ := fun n => if n = 0 then i else j

/-- The translation of a formula: atomic formulas are replaced by their definitions, and quantifiers
are restricted to the domain. -/
def Interp.tr (I : Interp) : Fm → Fm
  | .mem i j => ren (two i j) I.memF
  | .eq i j => ren (two i j) I.eqF
  | .bot => .bot
  | .imp φ ψ => .imp (I.tr φ) (I.tr ψ)
  | .all φ => .all (.imp (ren (fun _ => 0) I.dom) (I.tr φ))

def Interp.size (I : Interp) : ℕ := len I.dom + len I.memF + len I.eqF + 2

theorem main : ∀ (S T : Set Fm) (I : Interp) (p : ℕ → ℕ) (d : ℕ), (∀ φ ∈ S, Sentence φ) →
    Monotone p → (∀ φ ∈ S, ∃ m ≤ p (len φ), Pf T m [] (I.tr φ)) →
    Pf T d [] (I.tr (.imp (.all .bot) .bot)) →
    (∀ n φ, Sentence φ → Pf S n [] φ →
      ∃ m ≤ n * (6 * I.size + p n) + d + 3 * I.size, Pf T m [] (I.tr φ)) ∧
    (∀ n, Pf S n [] .bot → ∃ m ≤ n * (6 * I.size + p n) + d + 3 * I.size, Pf T m [] .bot) ∧
    (Con T → Con S) := by
  sorry

end OMA.S_mo_491201
