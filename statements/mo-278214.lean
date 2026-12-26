import Mathlib

/-!
# A normal form theorem for primitive recursion on the ordinals, proved without sets

Source: https://mathoverflow.net/questions/278214
Credit: @Kay0k1

The post asks if the following statement can be proved entirely at the level of primitive recursive functions and relations on the ordinals,
without the detour through the constructible hierarchy: there is a primitive recursive relation T on the ordinals such that
f_e(x) = y if and only if T(e, x, y, z) for some z, where f_e is a standard numbering of the primitive recursive functions of one
variable, and moreover such a z exists below each primitive recursively closed ordinal above x.

main is this statement, and its proof answers the question positively: only functions on ordinals occur in it.

* PR is the class of primitive recursive functions on the ordinals (Jensen and Karp): it contains the constants 0, the projections, the
  successor and the case distinction, and it is closed under composition and under the recursion
  F(z, x) = G(sup of F(u, x) for u < z, z, x), written recF.
* The numbering is given by terms.  A term has variables numbered from 0, bound in the style of de Bruijn: vz is the variable 0, sh t is
  the term t with all variables shifted by one, cas a b c d is `a if c < d, otherwise b', and prec g z is the value at z of the
  function defined by recursion from g.  num c is the natural number of the term c, and fn c is the function of one
  variable defined by c.
* Item 1: the functions fn c are exactly the primitive recursive functions of one variable.  Item 2: different terms have different numbers.  Item 3 is the theorem.
* A relation is primitive recursive if its characteristic function T is; it holds where T is not 0.

The post has `the smallest closed ordinal at least x'.  This is read as `above x', so that x itself, which occurs in the computation
of f_e(x), is below the closed ordinal.
-/

namespace OMA.S_mo_278214

/-- The function F with F(z) = G(sup of F(u) for u < z, z). -/
noncomputable def recF (G : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (z : Ordinal.{0}) : Ordinal.{0} :=
  G (⨆ u : Set.Iio z, recF G u.1) z
termination_by z
decreasing_by exact u.2

open Classical in
/-- The primitive recursive functions on the ordinals. -/
inductive PR : {n : ℕ} → ((Fin n → Ordinal.{0}) → Ordinal.{0}) → Prop
  | zero (n : ℕ) : PR (fun _ : Fin n → Ordinal.{0} => 0)
  | proj {n : ℕ} (i : Fin n) : PR (fun v : Fin n → Ordinal.{0} => v i)
  | succ : PR (fun v : Fin 1 → Ordinal.{0} => v 0 + 1)
  | cond : PR (fun v : Fin 4 → Ordinal.{0} => if v 2 < v 3 then v 0 else v 1)
  | comp {m n : ℕ} {f : (Fin m → Ordinal.{0}) → Ordinal.{0}} {g : Fin m → (Fin n → Ordinal.{0}) → Ordinal.{0}} :
      PR f → (∀ i, PR (g i)) → PR (fun v => f fun i => g i v)
  | recu {n : ℕ} {g : (Fin (n + 2) → Ordinal.{0}) → Ordinal.{0}} :
      PR g → PR (fun v : Fin (n + 1) → Ordinal.{0} =>
        recF (fun s u => g (Matrix.vecCons s (Matrix.vecCons u (Matrix.vecTail v)))) (v 0))

/-- a is closed under all primitive recursive functions. -/
def Closed (a : Ordinal.{0}) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Ordinal.{0}) → Ordinal.{0}), PR f → ∀ v, (∀ i, v i < a) → f v < a

/-- Terms for primitive recursive functions. -/
inductive Tm : Type
  | vz : Tm
  | sh (t : Tm) : Tm
  | zero : Tm
  | succ (t : Tm) : Tm
  | cas (a b c d : Tm) : Tm
  | prec (g z : Tm) : Tm

/-- The assignment v shifted by one, with the value a for the variable 0. -/
def cons (a : Ordinal.{0}) (v : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => a
  | n + 1 => v n

open Classical in
/-- The value of a term. -/
noncomputable def eval : Tm → (ℕ → Ordinal.{0}) → Ordinal.{0}
  | .vz, v => v 0
  | .sh t, v => eval t fun n => v (n + 1)
  | .zero, _ => 0
  | .succ t, v => eval t v + 1
  | .cas a b c d, v => if eval c v < eval d v then eval a v else eval b v
  | .prec g z, v => recF (fun s u => eval g (cons s (cons u v))) (eval z v)

/-- An injective pairing function on the natural numbers. -/
def npair (a b : ℕ) : ℕ := 3 ^ (a + 1) * (3 * b + 1)

/-- The number of a term. -/
def num : Tm → ℕ
  | .vz => npair 0 0
  | .sh t => npair 1 (num t)
  | .zero => npair 2 0
  | .succ t => npair 3 (num t)
  | .cas a b c d => npair 4 (npair (num a) (npair (num b) (npair (num c) (num d))))
  | .prec g z => npair 5 (npair (num g) (num z))

/-- The function of one variable defined by a term. -/
noncomputable def fn (c : Tm) (x : Ordinal.{0}) : Ordinal.{0} := eval c (cons x fun _ => 0)

theorem main :
    -- the numbering gives exactly the primitive recursive functions of one variable
    (∀ f : Ordinal.{0} → Ordinal.{0}, PR (fun v : Fin 1 → Ordinal.{0} => f (v 0)) ↔ ∃ c, fn c = f) ∧
    Function.Injective num ∧
    -- the normal form theorem
    ∃ T : (Fin 4 → Ordinal.{0}) → Ordinal.{0}, PR T ∧ ∀ c x y,
      (fn c x = y ↔ ∃ z, T ![(num c : Ordinal.{0}), x, y, z] ≠ 0) ∧
      ∀ a, Closed a → x < a → fn c x = y → ∃ z < a, T ![(num c : Ordinal.{0}), x, y, z] ≠ 0 := by
  sorry

end OMA.S_mo_278214
