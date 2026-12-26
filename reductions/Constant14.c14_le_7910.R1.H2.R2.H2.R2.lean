import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2

/-!
At stage n the program tests each 7910-state table. A table passes if it halts
within n steps or the verifier finds a derivation of nonhalting with fuel at most n.
The program uses Scott numerals and lists. Its verifier searches backward through
the given context. The program assembles each halting sentence from its table.

The stage loop starts at zero. The head reduction traces below show that reaching
a successful stage takes more reductions than its index. A binary interpreter
cannot halt before that. If every halting status were settled, the interpreter
would therefore have halted at a time strictly before its own first halt.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R2

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory Constant14

private abbrev Context := Sequent ℒₛₑₜ

private def negPremise (a : SetTheorySentence) : Proposition ℒₛₑₜ := Rewriting.emb (∼a)

private def Closed (C : Context → Prop) : Prop :=
  (∀ Γ, (⊤ : Proposition ℒₛₑₜ) ∈ Γ → C Γ) ∧
  (∀ Γ k (r : Language.Set.Rel k) (v : Fin k → Semiterm ℒₛₑₜ ℕ 0),
    Semiformula.rel r v ∈ Γ → Semiformula.nrel r v ∈ Γ → C Γ) ∧
  (∀ Γ φ ψ, φ ⋎ ψ ∈ Γ → C (Γ + ⦃φ, ψ⦄) → C Γ) ∧
  (∀ Γ φ ψ, φ ⋏ ψ ∈ Γ → C (Γ + ⦃φ⦄) → C (Γ + ⦃ψ⦄) → C Γ) ∧
  (∀ Γ (φ : Semiproposition ℒₛₑₜ 1),
    (∀¹ φ) ∈ Γ → C (Γ⁺ + ⦃φ.free⦄) → C Γ) ∧
  (∀ Γ (φ : Semiproposition ℒₛₑₜ 1) (t : Semiterm ℒₛₑₜ ℕ 0),
    (∃¹ φ) ∈ Γ → C (Γ + ⦃φ/[t]⦄) → C Γ) ∧
  (∀ Γ φ, C (Γ + ⦃φ⦄) → C (Γ + ⦃∼φ⦄) → C Γ) ∧
  (∀ Γ (a : SetTheorySentence), a ∈ 𝗭𝗙𝗖 → C (Γ + ⦃negPremise a⦄) → C Γ)

private def search (Γ : Context) : Prop := ∀ C : Context → Prop, Closed C → C Γ

private abbrev Term := FreeMagma ℕ

private def decodeRow (row : List ℕ) : Term :=
  (row.foldr (fun token stack => match token, stack with
    | 0, f :: a :: rest => .mul f a :: rest
    | 0, _ => []
    | n + 1, _ => .of n :: stack) []).headD (.of 1)

/-- The search program as prefix terms. Zero encodes application.
A positive token is one plus its combinator or definition index. -/
private def program : List Term := [
  (.mul (.of 3) (.of 7)),
  (.mul (.mul (.of 0) (.mul (.mul (.of 0) (.of 9)) (.mul (.of 1) (.of 1)))) (.mul (.mul (.of 4) (.of 3)) (.of 8))),
  (.mul (.mul (.of 0) (.mul (.of 1) (.of 0))) (.of 1)),
  (.mul (.mul (.of 0) (.mul (.mul (.of 0) (.mul (.of 1) (.mul (.mul (.of 0) (.mul (.of 1) (.of 0))) (.of 1)))) (.of 0))) (.mul (.of 1) (.of 1))),
  (.mul (.mul (.of 0) (.of 1)) (.of 1)),
  (.of 1),
  (.mul (.mul (.of 4) (.of 1)) (.mul (.of 5) (.of 6))),
  (.mul (.mul (.of 5) (.mul (.mul (.of 4) (.of 35)) (.mul (.mul (.of 0) (.mul (.mul (.of 4) (.of 0)) (.mul (.mul (.of 4) (.mul (.of 4) (.of 29))) (.mul (.mul (.of 5) (.mul (.mul (.of 4) (.of 5)) (.mul (.mul (.of 5) (.mul (.mul (.of 4) (.of 5)) (.mul (.mul (.of 5) (.mul (.mul (.of 4) (.of 5)) (.mul (.mul (.of 5) (.mul (.mul (.of 4) (.of 5)) (.of 167))) (.of 7)))) (.of 11)))) (.of 7)))) (.of 11))))) (.mul (.mul (.of 4) (.mul (.of 5) (.mul (.mul (.of 4) (.of 34)) (.mul (.mul (.of 4) (.mul (.of 5) (.of 104))) (.mul (.mul (.of 4) (.of 75)) (.mul (.mul (.of 4) (.of 43)) (.of 160))))))) (.mul (.mul (.of 4) (.of 36)) (.of 8)))))) (.mul (.of 164) (.of 26))),
] ++ ([
  -- F
  [0, 2, 7 ],
  -- Nil
  [2 ],
  -- Co
  [0, 0, 5, 0, 5, 2, 0, 0, 5, 6, 0, 6, 7 ],
  -- P
  [0, 0, 5, 6, 0, 6, 7 ],
  -- not
  [0, 0, 6, 0, 0, 6, 7, 11, 2 ],
  -- v0
  [8 ],
  -- v1
  [0, 9, 16 ],
  -- v2
  [0, 9, 17 ],
  -- v3
  [0, 9, 18 ],
  -- v4
  [0, 9, 19 ],
  -- v5
  [0, 9, 20 ],
  -- v6
  [0, 9, 21 ],
  -- v7
  [0, 9, 22 ],
  -- add
  [0, 0, 6, 1, 0, 0, 5, 0, 5, 9, 0, 6, 24 ],
  -- mul
  [0, 0, 6, 0, 0, 5, 5, 0, 0, 6, 7, 8, 0, 0, 1, 0, 0, 5, 5, 24, 0, 6, 25 ],
  -- ten
  [0, 0, 24, 21, 21 ],
  -- N
  [0, 0, 25, 26, 0, 0, 25, 23, 0, 0, 24, 0, 0, 25, 26, 26, 0, 0, 24, 26, 19 ],
  -- eqn
  [0, 0, 6, 0, 0, 5, 1, 0, 0, 6, 5, 0, 0, 6, 0, 0, 6, 7, 2, 0, 2, 11, 0, 0, 6, 0, 0, 5,
   5, 0, 0, 6, 7, 11, 28 ],
  -- lt
  [0, 0, 5, 0, 6, 0, 0, 6, 7, 11, 0, 0, 6, 0, 0, 5, 5, 0, 0, 6, 7, 2, 0, 6, 29 ],
  -- or
  [0, 0, 6, 7, 2 ],
  -- and
  [0, 0, 6, 6, 11 ],
  -- app
  [0, 0, 6, 1, 0, 0, 5, 0, 6, 0, 0, 5, 5, 13, 0, 6, 32 ],
  -- map
  [0, 0, 5, 0, 6, 0, 0, 6, 7, 12, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 5, 13, 33 ],
  -- bind
  [0, 0, 6, 0, 0, 5, 5, 0, 0, 6, 7, 12, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 5, 32,
   0, 6, 34 ],
  -- any
  [0, 0, 5, 0, 6, 0, 0, 6, 7, 11, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 5, 30, 35 ],
  -- all
  [0, 0, 5, 0, 6, 0, 0, 6, 7, 2, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 5, 31, 36 ],
  -- upto
  [0, 0, 6, 0, 0, 6, 7, 12, 0, 0, 1, 13, 37 ],
  -- nth
  [0, 0, 6, 0, 0, 5, 5, 1, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0, 5, 5, 0, 6, 0, 0, 5, 6,
   38 ],
  -- len
  [0, 0, 6, 0, 0, 6, 7, 8, 0, 2, 0, 0, 5, 9, 39 ],
  -- At
  [0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 2, 0, 0, 5, 0,
   5, 0, 5, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 6, 0, 6,
   7 ],
  -- Cn
  [0, 0, 5, 2, 0, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 2, 0, 6, 7 ],
  -- Bi
  [0, 0, 5, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 0, 5, 0, 5, 2, 0, 0,
   5, 0, 5, 6, 0, 0, 5, 6, 0, 6, 7 ],
  -- Qu
  [0, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 2, 0, 0, 5, 6, 0, 6, 7 ],
  -- neg
  [0, 0, 6, 0, 0, 6, 0, 0, 6, 0, 0, 6, 7, 0, 0, 5, 40, 15, 0, 0, 5, 41, 15, 0, 0, 6, 0, 0,
   5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 42, 15, 44, 44, 0, 0, 6, 0, 0, 5,
   5, 0, 0, 5, 43, 15, 44 ],
  -- fal
  [0, 43, 2 ],
  -- fex
  [0, 43, 11 ],
  -- fand
  [0, 42, 2 ],
  -- for
  [0, 42, 11 ],
  -- top
  [0, 41, 2 ],
  -- imp
  [0, 0, 5, 48, 44 ],
  -- iff
  [0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 47, 50, 0, 6, 50 ],
  -- bv
  [0, 14, 2 ],
  -- fvv
  [0, 14, 11 ],
  -- teqt
  [0, 0, 6, 5, 0, 0, 6, 0, 0, 5, 5, 5, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0, 5, 0, 5,
   5, 0, 0, 5, 0, 5, 31, 0, 0, 6, 1, 15, 28 ],
  -- beq
  [0, 0, 6, 1, 15 ],
  -- feq
  [0, 0, 6, 0, 0, 5, 1, 0, 0, 6, 0, 0, 5, 1, 0, 0, 6, 0, 0, 5, 1, 0, 0, 6, 5, 0, 0, 6,
   0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 6,
   0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5,
   0, 5, 6, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0,
   5, 0, 5, 0, 5, 6, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 5, 0, 0, 6, 0, 0, 5,
   5, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 5, 0, 0, 5,
   0, 5, 5, 0, 0, 5, 0, 5, 31, 55, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0, 5,
   0, 5, 5, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 31, 55, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0,
   0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 31, 54, 54, 0, 2, 11, 0, 2, 0, 2, 0, 2, 11, 0, 2, 0, 2, 11,
   0, 0, 6, 0, 0, 5, 6, 0, 0, 6, 0, 0, 5, 6, 0, 0, 6, 0, 0, 5, 5, 0, 0, 6, 7, 0, 2, 0,
   2, 0, 2, 0, 2, 11, 55, 0, 2, 0, 2, 0, 2, 11, 0, 2, 0, 2, 11, 0, 0, 6, 0, 0, 5, 6, 0, 0,
   5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 0,
   0, 6, 0, 0, 6, 7, 0, 2, 0, 2, 0, 2, 0, 2, 11, 0, 2, 11, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5,
   5, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 31, 55, 0, 0, 6, 0,
   0, 5, 5, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 31, 56, 56, 0, 2, 0, 2, 11, 0, 0,
   6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 6, 0, 0, 6, 0, 0, 6, 7, 0, 2, 0, 2, 0, 2, 0, 2, 11,
   0, 2, 11, 0, 2, 0, 2, 0, 2, 11, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0,
   0, 5, 0, 5, 31, 55, 56 ],
  -- rw
  [0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0,
   6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 6, 7, 0, 0, 1, 0, 0, 5, 1, 0, 0,
   5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0,
   5, 0, 5, 0, 5, 5, 0, 5, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 40, 7, 41, 0, 0, 1, 0, 0,
   5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 5, 0, 0,
   5, 0, 5, 0, 6, 0, 0, 5, 5, 42, 57, 57, 0, 0, 5, 0, 5, 0, 6, 0, 0, 5, 5, 43, 0, 0, 6, 0,
   0, 5, 5, 57, 9 ],
  -- shiftg
  [0, 2, 0, 0, 1, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 6, 7, 0, 0, 5, 53, 9 ],
  -- shift
  [0, 0, 57, 58, 8 ],
  -- free
  [0, 0, 57, 0, 0, 5, 0, 1, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0,
   5, 1, 0, 0, 5, 0, 5, 0, 6, 5, 0, 0, 5, 6, 0, 0, 6, 0, 0, 5, 6, 0, 6, 28, 0, 53, 8, 0,
   0, 5, 53, 9, 8 ],
  -- sub
  [0, 0, 6, 0, 0, 5, 57, 0, 0, 5, 0, 5, 0, 1, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 1,
   0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 6, 5,
   0, 0, 5, 0, 5, 6, 0, 6, 0, 0, 5, 6, 0, 6, 28, 7, 8 ],
  -- wfg
  [0, 0, 5, 0, 6, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 6, 5, 0, 6, 29,
   2 ],
  -- wf
  [0, 0, 1, 0, 0, 5, 6, 0, 0, 1, 0, 0, 5, 6, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 6, 7, 0,
   0, 5, 2, 0, 0, 5, 2, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 31, 62, 62,
   0, 2, 2, 0, 0, 5, 2, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 31, 63, 63,
   0, 0, 5, 2, 0, 0, 5, 63, 9 ],
  -- max
  [0, 0, 1, 0, 0, 5, 6, 0, 0, 6, 0, 0, 5, 1, 29, 7, 7 ],
  -- sup
  [0, 0, 6, 0, 0, 6, 0, 0, 6, 0, 0, 6, 7, 0, 2, 0, 2, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 64,
   0, 0, 6, 7, 0, 0, 6, 0, 0, 5, 5, 0, 0, 6, 7, 8, 9, 0, 0, 6, 7, 0, 0, 6, 0, 0, 5, 5,
   0, 0, 6, 7, 8, 9, 0, 2, 8, 0, 2, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 64, 65, 65, 0, 2, 65 ],
  -- itr
  [0, 0, 6, 0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 5, 5, 0, 0, 5, 6, 0, 6, 66 ],
  -- ucl
  [0, 0, 1, 0, 0, 6, 0, 0, 5, 66, 65, 45, 0, 0, 57, 0, 0, 5, 0, 1, 7, 0, 0, 5, 0, 6, 0, 0,
   5, 6, 0, 0, 5, 0, 5, 5, 0, 6, 7, 0, 0, 5, 0, 5, 52, 24, 8 ],
  -- at
  [0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 6, 0, 0, 5, 5, 0, 40, 2, 52, 52 ],
  -- E
  [0, 68, 2 ],
  -- M
  [0, 68, 11 ],
  -- nM
  [0, 0, 5, 0, 5, 44, 70 ],
  -- ball
  [0, 0, 5, 0, 5, 45, 0, 0, 5, 50, 0, 0, 5, 0, 70, 8, 9 ],
  -- bex
  [0, 0, 5, 0, 5, 46, 0, 0, 5, 47, 0, 0, 5, 0, 70, 8, 9 ],
  -- ren
  [0, 0, 6, 0, 0, 5, 57, 0, 0, 5, 0, 5, 0, 1, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 1,
   0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 6, 5,
   0, 0, 5, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 1, 0, 0, 5, 6, 0, 6, 29, 0, 0, 5, 0, 5, 0,
   5, 52, 0, 0, 5, 0, 1, 0, 0, 5, 5, 24, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 6,
   0, 0, 5, 5, 0, 0, 5, 5, 38, 0, 6, 75, 8, 7, 8 ],
  -- sbn
  [0, 0, 1, 0, 0, 5, 6, 0, 6, 7, 0, 0, 6, 0, 0, 5, 5, 0, 0, 6, 7, 8, 0, 6, 75 ],
  -- l1
  [0, 0, 6, 13, 12 ],
  -- l2
  [0, 0, 6, 0, 0, 5, 5, 13, 76 ],
  -- l3
  [0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 13, 77 ],
  -- exu
  [0, 0, 5, 46, 0, 0, 1, 47, 0, 0, 5, 45, 0, 0, 6, 0, 0, 5, 50, 80, 0, 0, 69, 8, 17 ],
  -- f'
  [115 ],
  -- emp
  [0, 45, 0, 0, 71, 8, 17 ],
  -- ne
  [0, 46, 0, 0, 70, 8, 17 ],
  -- subs
  [0, 0, 72, 8, 0, 0, 70, 8, 18 ],
  -- suc
  [0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 48, 0, 0, 69, 8, 18, 0, 0, 70, 8, 18 ],
  -- Aref
  [0, 45, 0, 0, 69, 8, 8 ],
  -- Asym
  [0, 45, 0, 45, 0, 0, 50, 0, 0, 69, 17, 8, 0, 0, 69, 8, 17 ],
  -- Atra
  [0, 45, 0, 45, 0, 45, 0, 0, 50, 0, 0, 69, 18, 17, 0, 0, 50, 0, 0, 69, 17, 8, 0, 0, 69, 18, 8 ],
  -- Arel
  [0, 0, 5, 45, 0, 0, 5, 45, 0, 0, 5, 45, 0, 0, 5, 45, 0, 0, 5, 0, 50, 0, 0, 47, 0, 0, 69, 8,
   18, 0, 0, 47, 0, 0, 69, 17, 19, 49, 0, 0, 1, 0, 0, 5, 50, 0, 0, 6, 0, 0, 6, 68, 8, 17, 0, 0,
   6, 0, 0, 6, 68, 18, 19 ],
  -- Aemp
  [0, 46, 0, 45, 0, 0, 71, 8, 17 ],
  -- Aext
  [0, 45, 0, 45, 0, 0, 51, 0, 0, 69, 17, 8, 0, 45, 0, 0, 51, 0, 0, 70, 8, 18, 0, 0, 70, 8, 17 ],
  -- Apai
  [0, 45, 0, 45, 0, 46, 0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 48, 0, 0, 69, 8, 19, 0, 0, 69, 8,
   18 ],
  -- Auni
  [0, 45, 0, 46, 0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 73, 18, 0, 0, 70, 17, 8 ],
  -- Apow
  [0, 45, 0, 46, 0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 74, 0, 0, 77, 8, 18, 83 ],
  -- Ainf
  [0, 46, 0, 0, 47, 0, 45, 0, 0, 50, 0, 0, 74, 0, 76, 8, 81, 0, 0, 70, 8, 17, 0, 0, 72, 8, 0, 45,
   0, 0, 50, 0, 0, 74, 0, 0, 77, 8, 17, 84, 0, 0, 70, 8, 18 ],
  -- Afou
  [0, 45, 0, 0, 50, 0, 0, 74, 0, 76, 8, 82, 0, 0, 73, 8, 0, 0, 72, 17, 0, 0, 71, 8, 17 ],
  -- Asep
  [0, 0, 5, 67, 0, 0, 5, 45, 0, 0, 5, 46, 0, 0, 5, 45, 0, 0, 5, 0, 51, 0, 0, 70, 8, 17, 0, 0,
   5, 0, 47, 0, 0, 70, 8, 18, 0, 74, 0, 76, 8 ],
  -- Arep
  [0, 0, 5, 67, 0, 0, 1, 0, 0, 5, 50, 0, 0, 5, 45, 0, 0, 5, 79, 0, 74, 0, 0, 77, 17, 8, 0, 0,
   5, 45, 0, 0, 5, 46, 0, 0, 5, 45, 0, 0, 5, 0, 51, 0, 0, 70, 8, 17, 0, 0, 5, 0, 73, 18, 0, 74,
   0, 0, 77, 8, 17 ],
  -- Acho
  [0, 45, 0, 0, 50, 0, 0, 47, 0, 0, 72, 8, 0, 0, 74, 0, 76, 8, 82, 0, 0, 72, 8, 0, 0, 72, 17, 0,
   0, 50, 0, 46, 0, 0, 47, 0, 0, 70, 8, 18, 0, 0, 70, 8, 17, 0, 0, 69, 17, 8, 0, 46, 0, 0, 72, 17,
   0, 79, 0, 0, 47, 0, 0, 70, 8, 18, 0, 0, 70, 8, 17 ],
  -- axs
  [0, 0, 13, 85, 0, 0, 13, 86, 0, 0, 13, 87, 0, 0, 13, 0, 88, 2, 0, 0, 13, 0, 88, 11, 0, 0, 13, 89,
   0, 0, 13, 90, 0, 0, 13, 91, 0, 0, 13, 92, 0, 0, 13, 93, 0, 0, 13, 94, 0, 0, 13, 95, 0, 0, 13, 98,
   12 ],
  -- tms
  [0, 0, 6, 0, 0, 5, 34, 37, 0, 0, 1, 0, 0, 5, 77, 52, 53 ],
  -- bools
  [0, 0, 77, 2, 11 ],
  -- fms
  [0, 0, 1, 0, 0, 6, 7, 12, 0, 0, 5, 0, 5, 0, 32, 0, 0, 33, 41, 101, 0, 0, 6, 0, 0, 5, 5, 0,
   0, 5, 32, 0, 0, 5, 0, 34, 101, 0, 0, 5, 0, 5, 0, 34, 101, 0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 5,
   0, 0, 5, 34, 100, 0, 0, 5, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 33,
   40, 100, 0, 0, 1, 0, 0, 5, 32, 0, 0, 5, 0, 34, 101, 0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 34, 102, 0,
   0, 5, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 33, 42, 102, 0, 0, 5, 0, 34, 101, 0, 0, 5, 0, 6, 0,
   0, 5, 33, 43, 102 ],
  -- pvForm
  [0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 1, 0, 0, 5, 6, 0, 0,
   6, 0, 0, 5, 6, 0, 0, 5, 0, 1, 7, 0, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5, 2, 0, 0, 5, 0, 5,
   2, 0, 0, 5, 0, 5, 2, 0, 6, 0, 0, 5, 35, 0, 0, 5, 56, 44, 7, 0, 0, 1, 0, 0, 5, 1, 0, 0,
   5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0,
   6, 0, 0, 5, 5, 5, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 5, 0,
   0, 5, 0, 5, 0, 5, 31, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0, 6, 13, 0, 0, 6, 0, 0, 5,
   5, 0, 0, 5, 5, 105, 0, 6, 13, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0, 0, 5,
   0, 6, 0, 0, 5, 5, 13, 0, 6, 13, 0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0,
   0, 5, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 6, 5, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0,
   0, 5, 0, 6, 0, 0, 5, 13, 60, 0, 33, 59, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0, 5, 0, 5,
   6, 0, 0, 5, 0, 5, 0, 5, 35, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0, 6, 0,
   0, 5, 6, 0, 0, 5, 0, 5, 13, 0, 6, 61, 0, 0, 5, 0, 33, 53, 37 ],
  -- pvCandidate
  [0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 30, 0, 0, 5, 0, 5, 0, 1,
   0, 0, 5, 31, 0, 63, 8, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 31,
   0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0, 6, 13, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0,
   6, 0, 0, 5, 13, 44, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 30, 0,
   0, 5, 0, 5, 0, 1, 0, 0, 5, 31, 0, 63, 17, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 105, 0, 6, 0,
   0, 5, 13, 0, 0, 5, 44, 96, 0, 0, 5, 0, 5, 0, 1, 0, 0, 5, 31, 0, 63, 18, 0, 0, 6, 0, 0, 5,
   5, 0, 0, 5, 5, 105, 0, 6, 0, 0, 5, 13, 0, 0, 5, 44, 97 ],
  -- pv
  [0, 0, 1, 0, 0, 5, 5, 0, 0, 6, 7, 11, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 1, 0, 0, 5,
   0, 5, 0, 5, 30, 0, 0, 6, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 35, 0, 0,
   5, 6, 0, 6, 103, 7, 0, 0, 5, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 30, 0, 0, 6, 0, 0, 5, 6,
   0, 0, 5, 0, 5, 35, 0, 0, 5, 0, 6, 0, 0, 5, 5, 105, 0, 6, 0, 0, 5, 13, 44, 99, 0, 0, 5, 0,
   6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 35, 0, 6, 104, 102 ],
  -- conj
  [0, 0, 6, 0, 0, 6, 7, 49, 0, 0, 6, 0, 0, 5, 5, 47, 106 ],
  -- renf
  [0, 0, 6, 0, 0, 5, 57, 0, 0, 5, 0, 5, 0, 1, 7, 0, 0, 5, 0, 5, 0, 5, 2, 0, 0, 5, 0, 1,
   0, 0, 5, 6, 0, 0, 5, 0, 5, 1, 0, 0, 5, 6, 0, 6, 29, 0, 0, 5, 0, 5, 0, 5, 52, 0, 0, 5,
   0, 1, 0, 0, 5, 5, 24, 0, 0, 6, 0, 0, 5, 5, 5, 0, 6, 75, 8 ],
  -- psis
  [0, 0, 5, 0, 5, 0, 5, 0, 6, 0, 0, 6, 7, 12, 0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 1, 0, 0, 5,
   0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 0, 5, 13, 0, 0, 5, 0, 5, 107, 0, 6, 0,
   0, 5, 6, 0, 6, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 108, 9 ],
  -- NF
  [0, 0, 5, 0, 1, 0, 0, 6, 0, 0, 5, 66, 39, 45, 0, 6, 0, 0, 5, 50, 0, 0, 5, 106, 0, 0, 1, 0,
   0, 6, 0, 0, 6, 0, 0, 5, 108, 0, 0, 5, 0, 6, 24, 39, 8, 8, 7 ],
  -- NG
  [0, 0, 5, 0, 1, 0, 0, 6, 0, 0, 5, 66, 39, 45, 0, 0, 5, 0, 1, 0, 0, 5, 50, 0, 0, 5, 106, 0,
   0, 1, 0, 0, 6, 0, 0, 6, 0, 0, 5, 108, 0, 0, 5, 0, 5, 9, 0, 0, 5, 0, 6, 24, 39, 8, 8, 7,
   0, 6, 0, 0, 5, 107, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 6, 7, 39, 7 ],
  -- G0
  [0, 0, 6, 110, 12 ],
  -- G1
  [0, 0, 6, 0, 0, 5, 5, 110, 76 ],
  -- G2
  [0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 110, 77 ],
  -- V
  [0, 69, 8 ],
  -- lift
  [0, 0, 57, 0, 0, 5, 0, 1, 7, 0, 0, 6, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0,
   5, 6, 0, 0, 5, 0, 5, 0, 6, 5, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 1, 0, 0, 5, 6, 0,
   0, 5, 0, 6, 29, 9, 0, 0, 5, 52, 9, 7, 8 ],
  -- fE
  [0, 0, 5, 0, 5, 45, 0, 0, 6, 0, 0, 5, 5, 50, 0, 0, 5, 45, 0, 0, 6, 0, 0, 5, 50, 115, 0, 0,
   69, 17, 8 ],
  -- fM
  [0, 0, 5, 0, 5, 45, 0, 0, 6, 0, 0, 5, 5, 50, 0, 0, 5, 45, 0, 0, 6, 0, 0, 5, 50, 115, 0, 0,
   70, 17, 8 ],
  -- fN
  [0, 0, 5, 0, 5, 45, 0, 0, 6, 0, 0, 5, 5, 50, 0, 0, 5, 45, 0, 0, 6, 0, 0, 5, 50, 115, 0, 44,
   0, 0, 69, 17, 8 ],
  -- fnM
  [0, 0, 5, 0, 5, 45, 0, 0, 6, 0, 0, 5, 5, 50, 0, 0, 5, 45, 0, 0, 6, 0, 0, 5, 50, 115, 0, 0,
   71, 17, 8 ],
  -- fB
  [0, 0, 5, 0, 5, 45, 0, 0, 6, 0, 0, 5, 5, 50, 0, 72, 8 ],
  -- fX
  [0, 0, 5, 0, 5, 45, 0, 0, 6, 0, 0, 5, 5, 50, 0, 73, 8 ],
  -- dbl
  [0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 48, 0, 0, 69, 8, 18, 0, 0, 69, 8, 19 ],
  -- sng
  [0, 0, 74, 0, 0, 0, 78, 8, 17, 17, 122 ],
  -- sU
  [0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 73, 18, 0, 0, 70, 17, 8 ],
  -- un
  [0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 0, 78, 8, 18, 19, 122, 0, 0, 74, 0, 0, 77, 17, 8, 124 ],
  -- ins
  [0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 77, 8, 18, 123, 0, 0, 74, 0, 0, 0, 78, 17, 8, 19, 125 ],
  -- sI
  [0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 47, 0, 0, 74, 0, 76, 18, 82, 0, 0, 72, 18, 0, 0, 70, 17,
   8 ],
  -- kp
  [0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 77, 8, 18, 123, 0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 0, 78, 8, 19,
   20, 122, 0, 0, 74, 0, 0, 0, 78, 18, 17, 8, 122 ],
  -- p1
  [0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 77, 8, 18, 127, 0, 0, 74, 0, 0, 77, 17, 8, 124 ],
  -- p2
  [0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 77, 8, 18, 124, 0, 45, 0, 0, 50, 0, 0, 74, 0, 0, 77, 8, 19, 127,
   0, 45, 0, 0, 50, 0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 47, 0, 0, 70, 8, 19, 0, 0, 50, 0, 0,
   70, 8, 18, 0, 0, 69, 19, 18, 0, 0, 74, 0, 0, 77, 19, 8, 124 ],
  -- prod
  [0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 0, 73, 18, 0, 0, 73, 20, 0, 0, 74, 0, 0, 0, 78, 18, 17, 8,
   128 ],
  -- ind
  [0, 0, 47, 0, 45, 0, 0, 50, 0, 0, 74, 0, 76, 8, 81, 0, 0, 70, 8, 17, 0, 0, 72, 8, 0, 45, 0, 0,
   50, 0, 0, 74, 0, 0, 77, 8, 17, 84, 0, 0, 70, 8, 18 ],
  -- om
  [0, 45, 0, 0, 51, 0, 0, 70, 8, 17, 0, 45, 0, 0, 50, 0, 0, 74, 0, 76, 8, 132, 0, 0, 70, 17, 8 ],
  -- rng
  [0, 45, 0, 0, 51, 0, 0, 117, 0, 114, 17, 0, 114, 18, 0, 46, 0, 0, 117, 0, 0, 0, 113, 128, 0, 114, 17, 0,
   114, 18, 0, 114, 20 ],
  -- fun
  [0, 45, 0, 0, 51, 0, 0, 117, 0, 114, 17, 0, 114, 18, 0, 0, 47, 0, 0, 109, 83, 0, 0, 77, 0, 114, 17, 0,
   0, 0, 113, 131, 0, 114, 20, 0, 114, 19, 0, 0, 120, 0, 114, 20, 0, 79, 0, 0, 117, 0, 0, 0, 113, 128, 0, 114,
   18, 0, 114, 17, 0, 114, 20 ],
  -- isf
  [0, 46, 0, 46, 0, 0, 117, 0, 114, 19, 0, 0, 0, 113, 135, 0, 114, 17, 0, 114, 18 ],
  -- val
  [0, 45, 0, 0, 51, 0, 0, 117, 0, 114, 17, 0, 114, 18, 0, 0, 47, 0, 0, 117, 0, 114, 17, 0, 0, 112, 124, 0,
   0, 112, 134, 0, 114, 19, 0, 46, 0, 0, 47, 0, 0, 117, 0, 114, 18, 0, 114, 17, 0, 0, 117, 0, 0, 0, 113, 128,
   0, 114, 21, 0, 114, 17, 0, 114, 20 ],
  -- orb
  [0, 0, 47, 0, 0, 109, 136, 0, 76, 0, 114, 18, 0, 45, 0, 0, 51, 0, 0, 117, 0, 114, 17, 0, 114, 18, 0, 45,
   0, 0, 50, 0, 0, 47, 0, 0, 117, 0, 114, 21, 0, 114, 17, 0, 0, 120, 0, 114, 17, 0, 0, 117, 0, 0, 0, 113,
   137, 0, 114, 22, 0, 114, 17, 0, 114, 19, 0, 0, 117, 0, 114, 18, 0, 114, 17 ],
  -- num
  [0, 0, 6, 0, 0, 6, 7, 81, 0, 0, 5, 0, 112, 84, 139 ],
  -- n0
  [0, 111, 81 ],
  -- n1
  [0, 111, 0, 139, 17 ],
  -- n2
  [0, 111, 0, 139, 18 ],
  -- int
  [0, 0, 116, 0, 114, 17, 0, 0, 0, 113, 131, 142, 0, 111, 133 ],
  -- int0
  [0, 0, 116, 0, 114, 17, 0, 0, 0, 113, 128, 140, 140 ],
  -- Z
  [0, 111, 143 ],
  -- cfg
  [0, 0, 5, 0, 116, 0, 114, 17, 0, 0, 6, 0, 0, 5, 0, 113, 131, 0, 0, 5, 111, 139, 0, 0, 0, 113, 131, 145,
   0, 0, 0, 113, 135, 142, 145 ],
  -- iS
  [0, 0, 48, 0, 0, 47, 0, 0, 117, 0, 114, 18, 145, 0, 0, 48, 0, 0, 47, 0, 0, 116, 0, 0, 112, 129, 0, 114,
   18, 140, 0, 0, 116, 0, 114, 17, 0, 0, 0, 113, 128, 140, 0, 0, 112, 84, 0, 0, 112, 130, 0, 114, 18, 0, 0, 47,
   0, 0, 116, 0, 0, 112, 129, 0, 114, 18, 141, 0, 0, 48, 0, 0, 47, 0, 0, 116, 0, 0, 112, 130, 0, 114, 18, 140,
   0, 0, 116, 0, 114, 17, 0, 111, 144, 0, 0, 121, 0, 111, 133, 0, 0, 47, 0, 0, 116, 0, 0, 112, 130, 0, 114, 20,
   0, 0, 112, 84, 0, 114, 17, 0, 0, 116, 0, 114, 19, 0, 0, 0, 113, 128, 141, 0, 114, 17, 0, 0, 47, 0, 0, 119,
   0, 114, 18, 145, 0, 0, 116, 0, 114, 17, 0, 111, 144 ],
  -- iP
  [0, 0, 48, 0, 0, 47, 0, 0, 117, 0, 114, 18, 145, 0, 0, 47, 0, 0, 117, 0, 114, 17, 145, 0, 0, 109, 147, 0,
   0, 77, 0, 114, 18, 0, 114, 17, 0, 0, 47, 0, 0, 119, 0, 114, 18, 145, 0, 0, 116, 0, 114, 17, 0, 111, 144 ],
  -- sP
  [0, 113, 128 ],
  -- sT
  [0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 149, 149 ],
  -- fin
  [0, 0, 6, 0, 0, 6, 7, 81, 0, 0, 6, 0, 0, 5, 5, 0, 113, 126, 151 ],
  -- te
  [0, 0, 5, 0, 5, 0, 6, 7, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 5, 0,
   0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 149, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 149, 139, 139, 0, 0, 6, 0,
   0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 150, 139, 139, 139 ],
  -- enum
  [0, 0, 5, 0, 6, 0, 0, 6, 7, 12, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5,
   13, 14, 0, 0, 5, 153, 9 ],
  -- tbl
  [0, 0, 5, 151, 0, 0, 6, 0, 0, 5, 32, 0, 0, 6, 0, 0, 5, 34, 0, 153, 8, 0, 0, 6, 7, 0, 0, 5,
   0, 6, 7, 0, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 77, 0, 0, 6, 152, 8, 0,
   0, 6, 152, 17, 0, 0, 77, 0, 0, 0, 152, 27, 8, 0, 0, 0, 163, 27, 8, 17, 0, 0, 0, 152, 27, 17, 0, 0,
   0, 163, 27, 17, 17 ],
  -- p12
  [0, 0, 5, 0, 112, 129, 0, 112, 130 ],
  -- p22
  [0, 0, 5, 0, 112, 130, 0, 112, 130 ],
  -- nxt
  [0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 47, 0, 0, 5, 0, 117, 0, 114, 18, 0, 0, 5, 111, 146, 0, 0, 6, 0,
   0, 5, 5, 0, 0, 5, 47, 0, 0, 5, 0, 117, 0, 114, 17, 0, 0, 5, 111, 146, 0, 0, 5, 46, 0, 0, 6, 0,
   0, 5, 47, 0, 0, 5, 0, 116, 0, 114, 17, 0, 0, 6, 0, 0, 5, 0, 113, 137, 111, 0, 0, 0, 113, 128, 0, 0,
   112, 129, 0, 114, 19, 0, 0, 0, 113, 137, 0, 156, 0, 114, 19, 0, 155, 0, 114, 19, 0, 0, 47, 0, 0, 116, 0, 0,
   112, 129, 0, 114, 18, 0, 0, 112, 129, 0, 114, 17, 0, 0, 47, 0, 0, 48, 0, 0, 47, 0, 0, 116, 0, 156, 0, 114,
   17, 140, 0, 0, 109, 148, 0, 0, 77, 0, 155, 0, 114, 18, 0, 155, 0, 114, 19, 0, 0, 48, 0, 0, 47, 0, 0, 116,
   0, 156, 0, 114, 17, 141, 0, 0, 116, 0, 155, 0, 114, 18, 0, 155, 0, 114, 19, 0, 0, 47, 0, 0, 116, 0, 156, 0,
   114, 17, 142, 0, 0, 109, 147, 0, 0, 77, 0, 155, 0, 114, 18, 0, 155, 0, 114, 19, 0, 0, 47, 0, 0, 116, 0, 0,
   0, 113, 137, 0, 156, 0, 114, 18, 0, 155, 0, 114, 19, 0, 155, 0, 114, 17, 0, 0, 120, 145, 0, 0, 50, 0, 0, 118,
   0, 114, 17, 0, 155, 0, 114, 21, 0, 0, 116, 0, 0, 0, 113, 137, 0, 156, 0, 114, 20, 0, 114, 17, 0, 0, 0, 113,
   137, 0, 156, 0, 114, 21, 0, 114, 17 ],
  -- stp
  [0, 0, 5, 0, 5, 45, 0, 0, 5, 0, 5, 0, 51, 0, 0, 117, 0, 114, 17, 0, 114, 18, 0, 0, 1, 0, 0, 5,
   5, 0, 0, 5, 121, 0, 0, 5, 111, 146, 0, 0, 1, 0, 0, 5, 5, 0, 0, 5, 121, 0, 0, 5, 111, 146, 0, 0,
   5, 0, 5, 0, 47, 0, 0, 116, 0, 114, 21, 0, 0, 0, 113, 128, 0, 114, 19, 0, 114, 17, 0, 0, 6, 0, 0, 5,
   6, 0, 0, 5, 0, 5, 109, 157, 0, 0, 77, 0, 114, 17, 0, 114, 19 ],
  -- etp
  [0, 0, 47, 0, 0, 117, 0, 114, 17, 0, 0, 0, 113, 135, 142, 145, 0, 0, 120, 145, 0, 0, 116, 0, 0, 0, 113, 137,
   0, 114, 19, 0, 114, 17, 140 ],
  -- ini
  [0, 0, 116, 0, 114, 17, 0, 0, 0, 113, 128, 140, 0, 0, 0, 113, 128, 0, 111, 144, 0, 111, 159 ],
  -- halt
  [0, 0, 5, 0, 121, 145, 0, 0, 5, 0, 121, 0, 0, 0, 113, 135, 142, 145, 0, 0, 5, 0, 117, 0, 0, 0, 113, 128,
   0, 111, 0, 139, 27, 0, 0, 0, 113, 128, 0, 114, 19, 0, 114, 17, 0, 0, 6, 0, 0, 5, 0, 113, 138, 0, 0, 5,
   111, 0, 0, 5, 0, 158, 0, 9, 27, 154, 0, 111, 160 ],
  -- outs
  [0, 0, 6, 0, 0, 5, 13, 0, 0, 6, 0, 163, 27, 17, 0, 0, 34, 0, 37, 0, 9, 27, 0, 0, 5, 0, 34, 0,
   0, 77, 8, 17, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0, 5, 77, 0, 0, 6, 0, 0, 5, 6, 163, 8, 0, 0,
   6, 0, 0, 5, 6, 163, 18 ],
  -- P3
  [0, 0, 5, 0, 5, 6, 0, 0, 5, 6, 0, 6, 7 ],
  -- rows
  [0, 0, 34, 0, 162, 8, 0, 0, 6, 0, 0, 5, 33, 14, 0, 162, 17 ],
  -- seqs
  [0, 0, 6, 0, 0, 6, 7, 0, 76, 12, 0, 0, 6, 0, 0, 5, 34, 165, 0, 0, 6, 0, 0, 5, 33, 0, 6, 13,
   164 ],
  -- hd
  [0, 0, 6, 0, 0, 6, 7, 8, 2 ],
  -- tl
  [0, 0, 6, 0, 0, 6, 7, 12, 0, 2, 7 ],
  -- sim
  [0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5,
   0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 1, 0, 0, 5, 5, 0, 0,
   5, 5, 0, 0, 5, 5, 0, 0, 6, 29, 27, 0, 0, 5, 0, 1, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0,
   5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 5, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 6,
   0, 0, 5, 6, 38, 8, 0, 0, 6, 0, 0, 5, 6, 0, 5, 5, 2, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5,
   0, 5, 0, 1, 0, 0, 6, 0, 0, 6, 28, 17, 2, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5,
   0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 5, 5, 0, 0, 6, 7, 11, 0, 0, 1, 0, 0, 5, 1, 0, 0, 5, 0,
   5, 1, 0, 0, 5, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 0,
   5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0,
   5, 0, 6, 5, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5,
   0, 5, 5, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 6, 0, 0, 5, 1, 0, 0, 5, 0, 5, 6, 0, 0, 5, 0,
   5, 0, 5, 6, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0, 5, 0, 5, 6, 0, 0, 5, 6, 0, 6, 168,
   167, 166, 0, 6, 13, 0, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 2, 0, 0, 6, 0, 0, 5, 6, 0, 0,
   5, 0, 5, 1, 0, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0,
   5, 0, 5, 0, 5, 6, 0, 0, 6, 0, 0, 5, 6, 0, 0, 5, 0, 5, 5, 0, 0, 5, 0, 5, 6, 0, 0, 5,
   0, 5, 0, 5, 6, 0, 0, 5, 0, 5, 0, 5, 0, 5, 6, 0, 0, 6, 0, 0, 5, 5, 0, 0, 5, 6, 0, 0,
   5, 0, 5, 5, 0, 0, 5, 0, 5, 6, 0, 0, 5, 6, 0, 6, 168, 0, 6, 13, 166, 167, 2 ],
] : List (List ℕ)).map decodeRow

private def entry : Term := .of 2

private def loopRef : Term := .of 3

private def stageRef : Term := .of 9

private def zeroRef : Term := .of 7

private def succRef : Term := .of 8

private def identityRef : Term := .of 6

private def pairRef : Term := .of 13

private def tripleRef : Term := .of 162

private def nilRef : Term := .of 11

private def consRef : Term := .of 12

private def oneRef : Term := .of 75

private def haltsRef : Term := .of 160

private def negRef : Term := .of 43

private def checkerRef : Term := .of 104

private def step (D : List Term) : List Term → Option (List Term)
  | .mul f a :: r => some (f :: a :: r)
  | .of 0 :: x :: y :: z :: r => some (x :: z :: .mul y z :: r)
  | .of 1 :: x :: _ :: r => some (x :: r)
  | .of (i + 2) :: r => (D[i]?).map (· :: r)
  | _ => none

private def tick (D : List Term) : Option (List Term) → Option (List Term) :=
  (Option.bind · (step D))

private def run (D : List Term) (c : List Term) (n : ℕ) : Option (List Term) :=
  (tick D)^[n] (some c)

private def stopped (t : ℕ) : Prop := run program [entry] (t + 1) = none

private abbrev TM := BusyBeaver.Machine (Fin 2) (Fin 7910)

private def natCode : ℕ → Term
  | 0 => zeroRef
  | n + 1 => .mul succRef (natCode n)

private def tableCode (M : TM) : Term :=
  (List.ofFn fun q : Fin 7910 =>
    let out : Fin 2 → Term := fun b : Fin 2 =>
      let (q', w, d) := transitionCode M q b
      .mul (.mul (.mul tripleRef (natCode q')) (natCode w)) (natCode d)
    FreeMagma.mul (.mul pairRef (out 0)) (out 1)).foldr
      (fun row rest => .mul (.mul consRef row) rest) nilRef

private def checked (s : ℕ) (M : TM) : Prop :=
  ∃ t, run program [checkerRef, natCode s,
    .mul oneRef (.mul negRef (.mul haltsRef (tableCode M)))] t = some [.of 1]

private def ready (s : ℕ) : Prop :=
  ∀ M : TM, M.HaltsAfter (Machine.init []) s ∨ ∃ r ≤ s, checked r M

/-- Interpretation of small combinator programs by binary machines. -/
def H1 : Prop :=
  ∀ D : List Term, D.length ≤ 200 → (D.map FreeMagma.length).sum ≤ 4400 →
    ∃ A : TM,
      ((∃ n, run D [entry] (n + 1) = none) → A.IsHalting) ∧
        ∀ n, A.HaltsAfter (Machine.init []) n → run D [entry] (n + 1) = none

/-- Backward derivation search with weakening built into its rules is equivalent to provability. -/
def H2 : Prop :=
  ∀ σ : SetTheorySentence, search ⦃Rewriting.emb σ⦄ ↔ Entailment.Provable 𝗭𝗙𝗖 σ

/-- The code builds each machine's nonhalting sentence and searches for a derivation. -/
def H3 : Prop :=
  ∀ M : TM, (∃ s, checked s M) ↔ search ⦃Rewriting.emb (∼Constant14.halts M)⦄

/-- The stage routine exhausts the machine tables and returns the corresponding Boolean. -/
def H4 : Prop :=
  ∀ s, (ready s → ∃ t, run program [stageRef, natCode s] t = some [.of 1]) ∧
    (¬ ready s → ∃ t, run program [stageRef, natCode s] t = some [.of 1, identityRef])

section

private theorem definitions_small : program.length ≤ 200 := by decide +kernel

private def termCount (D : List Term) : ℕ := (D.map FreeMagma.length).sum

private theorem termCount_split (D : List Term) (k : ℕ) :
    termCount D = termCount (D.take k) + termCount (D.drop k) := by
  conv_lhs => rw [← List.take_append_drop k D]
  simp [termCount]

private theorem part0_count : termCount (program.take 42) = 380 := by
  decide +kernel

private theorem part1_count : termCount ((program.drop 42).take 42) = 796 := by
  decide +kernel

private theorem part2_count : termCount ((program.drop 84).take 42) = 1037 := by
  decide +kernel

private theorem part3_count : termCount (program.drop 126) = 1090 := by
  decide +kernel

private theorem terms_small : (program.map FreeMagma.length).sum ≤ 4400 := by
  change termCount program ≤ 4400
  rw [termCount_split program 42, part0_count,
    termCount_split (program.drop 42) 42, part1_count,
    termCount_split (program.drop 42 |>.drop 42) 42]
  simp only [List.drop_drop] at *
  rw [part2_count, part3_count]
  decide

private theorem tick_none (D : List Term) (n : ℕ) : (tick D)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem run_comp {D : List Term} {c c' : List Term} {m n : ℕ}
    (h : run D c m = some c') : run D c (m + n) = run D c' n := by
  unfold run at h ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h]

private theorem no_run_after_stop {D : List Term} {c : List Term} {a b : ℕ}
    (h : run D c a = none) (hab : a ≤ b) : run D c b = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  unfold run at h ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h, tick_none]

private theorem step_append {D c c' : List Term} (h : step D c = some c') (tail : List Term) :
    step D (c ++ tail) = some (c' ++ tail) := by
  unfold step at h
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · cases h
    rfl
  · rename_i i r
    simp only [List.cons_append, step]
    rcases hLookup : D[i]? with _ | f
    · simp [hLookup] at h
    · simp only [hLookup, Option.map_some, Option.some.injEq] at h
      exact congrArg (fun c => some (c ++ tail)) h
  · contradiction

private theorem run_append {D c c' : List Term} {n : ℕ}
    (h : run D c n = some c') (tail : List Term) :
    run D (c ++ tail) n = some (c' ++ tail) := by
  induction n generalizing c with
  | zero =>
    change some c = some c' at h
    cases h
    rfl
  | succ n ih =>
    unfold run at h ⊢
    rw [Function.iterate_succ_apply] at h ⊢
    change (tick D)^[n] (step D c) = some c' at h
    change (tick D)^[n] (step D (c ++ tail)) = _
    rcases hs : step D c with _ | c₀
    · rw [hs, tick_none] at h
      contradiction
    · rw [hs] at h
      rw [step_append hs]
      exact ih h

private def acceptArg (s : ℕ) : Term := .mul (.mul (.of 1) (.of 1)) (natCode s)
private def repeatArg (s : ℕ) : Term :=
  .mul (.mul (.mul (.of 4) loopRef) succRef) (natCode s)

private def loopCfg (s : ℕ) : List Term := [loopRef, natCode s]

private theorem enter_loop : run program [entry] 2 = some (loopCfg 0) := rfl

private theorem start_stage (s : ℕ) :
    run program (loopCfg s) 7 =
      some ([stageRef, natCode s] ++ [acceptArg s, repeatArg s]) := rfl

private theorem take_accept (s : ℕ) :
    run program [.of 1, acceptArg s, repeatArg s] 5 = none := rfl

private theorem take_repeat (s : ℕ) :
    run program [.of 1, identityRef, acceptArg s, repeatArg s] 18 =
      some (loopCfg (s + 1)) := rfl

private theorem repeat_stage (scan : H4) {s : ℕ} (bad : ¬ready s) :
    ∃ t > 0, run program (loopCfg s) t = some (loopCfg (s + 1)) := by
  obtain ⟨t, ht⟩ := (scan s).2 bad
  have h := run_append ht [acceptArg s, repeatArg s]
  refine ⟨7 + t + 18, by omega, ?_⟩
  rw [run_comp ((run_comp (start_stage s)).trans h)]
  exact take_repeat s

private theorem accept_stage (scan : H4) {s : ℕ} (good : ready s) :
    ∃ t > 0, run program (loopCfg s) t = none := by
  obtain ⟨t, ht⟩ := (scan s).1 good
  have h := run_append ht [acceptArg s, repeatArg s]
  refine ⟨7 + t + 5, by omega, ?_⟩
  rw [run_comp ((run_comp (start_stage s)).trans h)]
  exact take_accept s

private theorem reach_stage (scan : H4) (s : ℕ) (bad : ∀ j < s, ¬ ready j) :
    ∃ t ≥ s + 2, run program [entry] t = some (loopCfg s) := by
  induction s with
  | zero => exact ⟨2, le_rfl, enter_loop⟩
  | succ s ih =>
    obtain ⟨t, hst, ht⟩ := ih (fun j hj => bad j (by omega))
    obtain ⟨k, hk, hk'⟩ := repeat_stage scan (bad s (by omega))
    exact ⟨t + k, by omega, (run_comp ht).trans hk'⟩

private theorem stops_of_ready (scan : H4) (h : ∃ s, ready s) : ∃ t, stopped t := by
  classical
  obtain ⟨t, _, ht⟩ := reach_stage scan (Nat.find h) (fun j hj hgood => Nat.find_min h hj hgood)
  obtain ⟨k, hk, hk'⟩ := accept_stage scan (Nat.find_spec h)
  refine ⟨t + k - 1, ?_⟩
  have e : t + k - 1 + 1 = t + k := by omega
  exact e ▸ (run_comp ht).trans hk'

private theorem ready_before_stop (scan : H4) {t : ℕ} (h : stopped t) :
    ∃ s < t, ready s := by
  by_contra! bad
  obtain ⟨k, hk, hk'⟩ := reach_stage scan t bad
  have hn := no_run_after_stop h (show t + 1 ≤ k by omega)
  rw [hn] at hk'
  contradiction

private theorem tm_finite : Finite TM := by
  let _ : Finite Dir := Finite.of_injective
    (fun d : Dir => match d with | .left => false | .right => true)
    (by intro a b h; cases a <;> cases b <;> simp_all)
  let _ : Finite (BusyBeaver.Stmt (Fin 2)) := Finite.of_injective
    (fun s => (s.symbol, s.dir)) (by intro a b h; cases a; cases b; simpa using h)
  exact inferInstanceAs (Finite (Fin 7910 → Fin 2 →
    Option (Option (Fin 7910) × BusyBeaver.Stmt (Fin 2))))

private theorem uniform_ready (check : H3) (correct : H2)
    (h : ∀ M : TM, M.IsHalting ∨ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)) :
    ∃ s, ready s := by
  classical
  have hex (M : TM) : ∃ k, M.HaltsAfter (Machine.init []) k ∨ checked k M := by
    rcases h M with hM | hM
    · obtain ⟨n, hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := (check M).mpr ((correct _).mpr hM)
      exact ⟨n, Or.inr hn⟩
  choose bound hb using hex
  let _ := tm_finite
  obtain ⟨s, hs⟩ := Finite.exists_le bound
  refine ⟨s, fun M => ?_⟩
  rcases hb M with hM | hM
  · exact Or.inl (Machine.multiStep_eq_none_mono hM (Nat.succ_le_succ (hs M)))
  · exact Or.inr ⟨bound M, hs M, hM⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_le_7910_R1_H2_R2.H2 := by
  classical
  intro interpreter correct check scan
  by_contra missing
  have hne (M : TM) :
      ¬ (M.IsHalting ↔ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)) :=
    fun hM => missing ⟨M, hM⟩
  have casesM (M : TM) : M.IsHalting ∨ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) := by
    by_contra! hfalse
    exact hne M ⟨fun hM => (hfalse.1 hM).elim, fun hM => (hfalse.2 hM).elim⟩
  obtain ⟨A, hA, hA'⟩ := interpreter program definitions_small terms_small
  have haltsA := hA (stops_of_ready scan (uniform_ready check correct casesM))
  have ht := (Machine.isHalting_iff_exists_haltsAt A).mp haltsA
  obtain ⟨s, hs, hready⟩ := ready_before_stop scan (hA' _ (Nat.find_spec ht))
  rcases hready A with hfast | ⟨r, _, hr⟩
  · exact Nat.find_min ht hs hfast
  · have hpr := (correct _).mp ((check A).mp ⟨r, hr⟩)
    exact hne A ⟨fun _ => hpr, fun _ => haltsA⟩

end OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R2
