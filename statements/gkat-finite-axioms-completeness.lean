import Mathlib

namespace OMA.S_gkat_finite_axioms_completeness

/-- An atom over primitive tests `T` is a truth assignment `T → Bool`. -/
abbrev Atom (T : Type) := T → Bool

/-- Boolean test expressions over primitive tests `T`. -/
inductive BExp (T : Type) where
  | ff : BExp T
  | tt : BExp T
  | var : T → BExp T
  | neg : BExp T → BExp T
  | and : BExp T → BExp T → BExp T
  | or : BExp T → BExp T → BExp T
  deriving DecidableEq

/-- Evaluation of a Boolean expression at an atom. -/
def evalB {T : Type} : BExp T → Atom T → Bool
  | .ff, _ => false
  | .tt, _ => true
  | .var t, α => α t
  | .neg b, α => !(evalB b α)
  | .and b₁ b₂, α => evalB b₁ α && evalB b₂ α
  | .or b₁ b₂, α => evalB b₁ α || evalB b₂ α

/-- Semantic Boolean equivalence of tests. -/
def BEquiv {T : Type} (b₁ b₂ : BExp T) : Prop :=
  ∀ α : Atom T, evalB b₁ α = evalB b₂ α

/-- Guarded Kleene Algebra with Tests (GKAT) expressions over primitive tests `T` and actions `A`. -/
inductive GExp (T A : Type) where
  | test : BExp T → GExp T A
  | act : A → GExp T A
  | seq : GExp T A → GExp T A → GExp T A
  | ite : BExp T → GExp T A → GExp T A → GExp T A
  | loop : BExp T → GExp T A → GExp T A

/-- A guarded string `α₀ p₁ α₁ … pₙ αₙ` represented as `(List (Atom T × A)) × Atom T`. -/
abbrev GuardedString (T A : Type) := List (Atom T × A) × Atom T

/-- The initial atom `α₀` of a guarded string. -/
def firstAtom {T A : Type} : GuardedString T A → Atom T
  | ([], α) => α
  | ((α, _) :: _, _) => α

/-- The final atom `αₙ` of a guarded string. -/
def lastAtom {T A : Type} (gs : GuardedString T A) : Atom T := gs.2

/-- Coalescing product of two guarded string languages. -/
def langSeq {T A : Type} (X Y : Set (GuardedString T A)) : Set (GuardedString T A) :=
  { gs | ∃ x ∈ X, ∃ y ∈ Y, lastAtom x = firstAtom y ∧ gs = (x.1 ++ y.1, y.2) }

/-- Iterated coalescing power `X^n` starting from the identity language `{([], α)}`. -/
def langPow {T A : Type} (X : Set (GuardedString T A)) : ℕ → Set (GuardedString T A)
  | 0 => { gs | gs.1 = [] }
  | n + 1 => langSeq X (langPow X n)

/-- Guarded-string language of a Boolean test. -/
def langTest {T A : Type} (b : BExp T) : Set (GuardedString T A) :=
  { gs | gs.1 = [] ∧ evalB b gs.2 = true }

/-- Guarded-string language semantics `L(e)` of Smolka et al. (POPL 2020, §2). -/
def L {T A : Type} : GExp T A → Set (GuardedString T A)
  | .test b => langTest b
  | .act p => { gs | ∃ α β, gs = ([(α, p)], β) }
  | .seq e f => langSeq (L e) (L f)
  | .ite b e f =>
      { gs | (evalB b (firstAtom gs) = true ∧ gs ∈ L e) ∨
             (evalB b (firstAtom gs) = false ∧ gs ∈ L f) }
  | .loop b e =>
      langSeq
        (⋃ n : ℕ, langPow (langSeq (langTest b) (L e)) n)
        (langTest (.neg b))

/-- The "can skip" (immediate termination) test `E(e)` of Smolka et al. (POPL 2020). -/
def E {T A : Type} : GExp T A → BExp T
  | .test b => b
  | .act _ => .ff
  | .seq e f => .and (E e) (E f)
  | .ite b e f => .or (.and b (E e)) (.and (.neg b) (E f))
  | .loop b _ => .neg b

/-- Predicate characterizing loop-free GKAT expressions. -/
def IsLoopFree {T A : Type} : GExp T A → Prop
  | .test _ => True
  | .act _ => True
  | .seq e f => IsLoopFree e ∧ IsLoopFree f
  | .ite _ e f => IsLoopFree e ∧ IsLoopFree f
  | .loop _ _ => False

/-- The finite GKAT axiom system of Smolka et al. (POPL 2020): Boolean algebra on tests,
guarded union axioms U1–U5, sequencing axioms S1–S7, and loop axioms W1–W3. -/
inductive Deriv {T A : Type} : GExp T A → GExp T A → Prop where
  | refl (e) : Deriv e e
  | symm {e f} : Deriv e f → Deriv f e
  | trans {e f g} : Deriv e f → Deriv f g → Deriv e g
  | seq_congr {e₁ e₂ f₁ f₂} : Deriv e₁ e₂ → Deriv f₁ f₂ → Deriv (.seq e₁ f₁) (.seq e₂ f₂)
  | ite_congr {b₁ b₂ e₁ e₂ f₁ f₂} :
      BEquiv b₁ b₂ → Deriv e₁ e₂ → Deriv f₁ f₂ → Deriv (.ite b₁ e₁ f₁) (.ite b₂ e₂ f₂)
  | loop_congr {b₁ b₂ e₁ e₂} :
      BEquiv b₁ b₂ → Deriv e₁ e₂ → Deriv (.loop b₁ e₁) (.loop b₂ e₂)
  | ba_test {b₁ b₂} : BEquiv b₁ b₂ → Deriv (.test b₁) (.test b₂)
  -- Guarded union axioms U1–U5
  | u1_idem (b e) : Deriv (.ite b e e) e
  | u2_comm (b e f) : Deriv (.ite b e f) (.ite (.neg b) f e)
  | u3_assoc (b c e f g) :
      Deriv (.ite c (.ite b e f) g) (.ite (.and b c) e (.ite c f g))
  | u4_guard (b e f) : Deriv (.ite b e f) (.ite b (.seq (.test b) e) f)
  | u5_rdist (b e f g) : Deriv (.seq (.ite b e f) g) (.ite b (.seq e g) (.seq f g))
  -- Sequencing axioms S1–S7
  | s1_assoc (e f g) : Deriv (.seq (.seq e f) g) (.seq e (.seq f g))
  | s2_zero_l (e) : Deriv (.seq (.test .ff) e) (.test .ff)
  | s3_zero_r (e) : Deriv (.seq e (.test .ff)) (.test .ff)
  | s4_one_l (e) : Deriv (.seq (.test .tt) e) e
  | s5_one_r (e) : Deriv (.seq e (.test .tt)) e
  | s6_test_and (b c) : Deriv (.seq (.test b) (.test c)) (.test (.and b c))
  | s7_test_or (b c) : Deriv (.ite b (.test b) (.test c)) (.test (.or b c))
  -- Loop axioms W1–W3
  | w1_unroll (b e) : Deriv (.loop b e) (.ite b (.seq e (.loop b e)) (.test .tt))
  | w2_tight (b c e) :
      Deriv (.loop b (.ite c e (.test .tt))) (.loop b (.seq (.test c) e))
  | w3_unique {b e f g} :
      Deriv g (.ite b (.seq e g) f) →
      Deriv (.test (E e)) (.test .ff) →
      Deriv g (.seq (.loop b e) f)

/-- Soundness of the full finite GKAT axiom system (BA, U1–U5, S1–S7, W1–W3) with respect
to guarded-string language semantics, and completeness for the loop-free GKAT fragment
over any finite set of primitive tests `T` and arbitrary action alphabet `A`. -/
theorem main :
    (∀ {T A : Type} (e f : GExp T A), Deriv e f → L e = L f) ∧
    (∀ {T A : Type} [Fintype T] (e f : GExp T A),
      IsLoopFree e → IsLoopFree f → L e = L f → Deriv e f) := by
  sorry

end OMA.S_gkat_finite_axioms_completeness
