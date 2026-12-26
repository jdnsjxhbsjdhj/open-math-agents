import Mathlib

/-!
# Simple type theory: conservativity over first order theories and the role of infinity

Source: https://mathoverflow.net/questions/306772

The post asks which metatheory proves cut elimination for simple type theory (STT) in the sense of
Takeuti: logic of all finite orders with full comprehension and without an axiom of infinity. It proposes
a weak base theory plus Con(STT), and wants to derive from it that adding all higher types to a first
order theory is conservative.

Below, `Ty` are the types of Takeuti: individuals and relations between objects of given types.
Formulas are typed, with de Bruijn variables; the non-logical symbols of a theory are the variables of its
context. `Prf` is a natural deduction calculus with modus ponens (that is, with cut), classical logic,
quantifiers over all types and full comprehension. `Dom D` is the full type structure over `D`.
-/

namespace OMA.S_mo_306772

mutual
/-- Types: individuals, and relations with arguments of the listed types. -/
inductive Ty : Type
  | i : Ty
  | rel : Tys → Ty
/-- Lists of types, also used as contexts. -/
inductive Tys : Type
  | nil : Tys
  | cons : Ty → Tys → Tys
end

/-- Variables of type `t` in a context. -/
inductive Var : Tys → Ty → Type
  | zero {t : Ty} {Γ : Tys} : Var (.cons t Γ) t
  | succ {s t : Ty} {Γ : Tys} : Var Γ t → Var (.cons s Γ) t

/-- Lists of variables of the given types. -/
inductive Args (Γ : Tys) : Tys → Type
  | nil : Args Γ .nil
  | cons {t : Ty} {ts : Tys} : Var Γ t → Args Γ ts → Args Γ (.cons t ts)

/-- Formulas of all finite orders. -/
inductive Fml : Tys → Type
  | app {Γ ts : Tys} : Var Γ (.rel ts) → Args Γ ts → Fml Γ
  | bot {Γ : Tys} : Fml Γ
  | imp {Γ : Tys} : Fml Γ → Fml Γ → Fml Γ
  | all {Γ : Tys} (t : Ty) : Fml (.cons t Γ) → Fml Γ

/-! ### Renaming and substitution of variables -/

def Ren (Γ Δ : Tys) : Type := ∀ t, Var Γ t → Var Δ t

def Ren.lift {Γ Δ : Tys} (r : Ren Γ Δ) (s : Ty) : Ren (.cons s Γ) (.cons s Δ)
  | _, .zero => .zero
  | _, .succ x => .succ (r _ x)

def up (Γ : Tys) (s : Ty) : Ren Γ (.cons s Γ) := fun _ x => .succ x

def point {Γ : Tys} {s : Ty} (y : Var Γ s) : Ren (.cons s Γ) Γ
  | _, .zero => y
  | _, .succ x => x

def Args.ren {Γ Δ : Tys} (r : Ren Γ Δ) : {ts : Tys} → Args Γ ts → Args Δ ts
  | _, .nil => .nil
  | _, .cons x a => .cons (r _ x) (a.ren r)

def Fml.ren : {Γ Δ : Tys} → Ren Γ Δ → Fml Γ → Fml Δ
  | _, _, r, .app R a => .app (r _ R) (a.ren r)
  | _, _, _, .bot => .bot
  | _, _, r, .imp φ ψ => .imp (φ.ren r) (ψ.ren r)
  | _, _, r, .all t φ => .all t (φ.ren (r.lift t))

/-! ### Defined connectives and the comprehension axiom -/

def Fml.neg {Γ : Tys} (φ : Fml Γ) : Fml Γ := .imp φ .bot
def Fml.and {Γ : Tys} (φ ψ : Fml Γ) : Fml Γ := (Fml.imp φ ψ.neg).neg
def Fml.iff {Γ : Tys} (φ ψ : Fml Γ) : Fml Γ := (Fml.imp φ ψ).and (.imp ψ φ)
def Fml.ex {Γ : Tys} (t : Ty) (φ : Fml (.cons t Γ)) : Fml Γ := (Fml.all t φ.neg).neg

/-- The context `Γ` extended by variables of the types `ts`. -/
def extend : Tys → Tys → Tys
  | .nil, Γ => Γ
  | .cons t ts, Γ => .cons t (extend ts Γ)

def alls {Γ : Tys} : (ts : Tys) → Fml (extend ts Γ) → Fml Γ
  | .nil, φ => φ
  | .cons t ts, φ => alls ts (.all t φ)

def upN {Γ : Tys} : (ts : Tys) → Ren Γ (extend ts Γ)
  | .nil => fun _ x => x
  | .cons _ ts => fun _ x => .succ (upN ts _ x)

def liftN {Γ Δ : Tys} (r : Ren Γ Δ) : (ts : Tys) → Ren (extend ts Γ) (extend ts Δ)
  | .nil => r
  | .cons t ts => (liftN r ts).lift t

/-- The new variables of `extend ts Γ`. -/
def vars {Γ : Tys} : (ts : Tys) → Args (extend ts Γ) ts
  | .nil => .nil
  | .cons t ts => .cons .zero ((vars ts).ren (up _ t))

/-- Comprehension: there is a relation `R` with `R xs ↔ φ xs` for all `xs`. -/
def comprehension {Γ : Tys} (ts : Tys) (φ : Fml (extend ts Γ)) : Fml Γ :=
  .ex (.rel ts) (alls ts (.iff (.app (upN ts _ .zero) (vars ts)) (φ.ren (liftN (up _ _) ts))))

/-- Derivability in STT from a set of formulas, with cut and full comprehension. -/
inductive Prf : {Γ : Tys} → Set (Fml Γ) → Fml Γ → Prop
  | hyp {Γ : Tys} {H : Set (Fml Γ)} {φ : Fml Γ} : φ ∈ H → Prf H φ
  | impI {Γ : Tys} {H : Set (Fml Γ)} {φ ψ : Fml Γ} : Prf (insert φ H) ψ → Prf H (.imp φ ψ)
  | impE {Γ : Tys} {H : Set (Fml Γ)} {φ ψ : Fml Γ} : Prf H (.imp φ ψ) → Prf H φ → Prf H ψ
  | dne {Γ : Tys} {H : Set (Fml Γ)} {φ : Fml Γ} : Prf H φ.neg.neg → Prf H φ
  | allI {Γ : Tys} {H : Set (Fml Γ)} {t : Ty} {φ : Fml (.cons t Γ)} :
      Prf (Fml.ren (up Γ t) '' H) φ → Prf H (.all t φ)
  | allE {Γ : Tys} {H : Set (Fml Γ)} {t : Ty} {φ : Fml (.cons t Γ)} (y : Var Γ t) :
      Prf H (.all t φ) → Prf H (φ.ren (point y))
  /-- there is at least one individual -/
  | nonempty {Γ : Tys} {H : Set (Fml Γ)} {φ : Fml Γ} :
      Prf (Fml.ren (up Γ .i) '' H) (φ.ren (up Γ .i)) → Prf H φ
  | comp {Γ : Tys} {H : Set (Fml Γ)} (ts : Tys) (φ : Fml (extend ts Γ)) :
      Prf H (comprehension ts φ)

/-! ### The full type structure over a set of individuals -/

mutual
def Dom (D : Type) : Ty → Type
  | .i => D
  | .rel ts => Doms D ts → Prop
def Doms (D : Type) : Tys → Type
  | .nil => Unit
  | .cons t ts => Dom D t × Doms D ts
end

def Env (D : Type) (Γ : Tys) : Type := ∀ t, Var Γ t → Dom D t

def Env.push {D : Type} {Γ : Tys} {s : Ty} (ρ : Env D Γ) (d : Dom D s) : Env D (.cons s Γ)
  | _, .zero => d
  | _, .succ x => ρ _ x

def Args.val {D : Type} {Γ : Tys} (ρ : Env D Γ) : {ts : Tys} → Args Γ ts → Doms D ts
  | _, .nil => ()
  | _, .cons x a => (ρ _ x, a.val ρ)

def Fml.Holds {D : Type} : {Γ : Tys} → Fml Γ → Env D Γ → Prop
  | _, .app (ts := ts) R a, ρ => (show Doms D ts → Prop from ρ _ R) (a.val ρ)
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => φ.Holds ρ → ψ.Holds ρ
  | _, .all _ φ, ρ => ∀ d, φ.Holds (ρ.push d)

/-- First order formulas: only individuals are quantified. -/
def Fml.FirstOrder : {Γ : Tys} → Fml Γ → Prop
  | _, .app _ _ => True
  | _, .bot => True
  | _, .imp φ ψ => φ.FirstOrder ∧ ψ.FirstOrder
  | _, .all t φ => t = .i ∧ φ.FirstOrder

/-- The signature with one binary relation between individuals. -/
def binary : Tys := .cons (.rel (.cons .i (.cons .i .nil))) .nil

theorem main :
    -- Conservativity, semantic form: what STT derives from `T` holds in every structure (a set of
    -- individuals and an interpretation of the symbols of `T`) that satisfies `T`.
    (∀ {Γ : Tys} (T : Set (Fml Γ)) (φ : Fml Γ), Prf T φ →
      ∀ (D : Type) [Nonempty D] (ρ : Env D Γ), (∀ ψ ∈ T, ψ.Holds ρ) → φ.Holds ρ) ∧
    -- Pure STT is consistent, and the full structure over one individual, a model of it, is finite
    -- at every type.
    (¬ Prf (∅ : Set (Fml .nil)) .bot ∧ ∀ t, Finite (Dom Unit t)) ∧
    -- There is a first order axiom that holds only over infinite domains, and STT with this axiom is
    -- consistent.
    (∃ A : Fml binary, A.FirstOrder ∧
      (∀ (D : Type) [Nonempty D] (ρ : Env D binary), A.Holds ρ → Infinite D) ∧
      ¬ Prf {A} .bot) := by
  sorry

end OMA.S_mo_306772
