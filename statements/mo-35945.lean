import Mathlib

/-!
# EXP not equal to ZPP gives a subexponential simulation of BPP or NP

Source: https://mathoverflow.net/questions/35945
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post proposes a case analysis deriving, from EXP different from ZPP, an infinitely-often
subexponential simulation (in the Impagliazzo-Wigderson sense) of BPP or of NP, and asks whether
the argument is a proof. Scope: complexity classes are not in Mathlib, so the classes are arbitrary
sets of languages and Sim is an arbitrary predicate on classes; the cited theorems enter as
explicit hypotheses, in this order: ZPP inside EXP, BPP inside PH (Sipser-Lautemann),
Impagliazzo-Wigderson (EXP different from BPP gives Sim BPP), Ko (EXP = BPP gives NP = RP),
the collapse NP = ZPP gives PH = ZPP, and Kabanets (RP different from ZPP gives Sim RP).
The theorem certifies that the argument of the post is logically valid from exactly these
ingredients; it does not reprove the cited theorems.
-/

namespace OMA.S_mo_35945

theorem main :
    ∀ (Lang : Type) (ZPP RP BPP NP PH EXP : Set Lang) (Sim : Set Lang → Prop),
      ZPP ⊆ EXP → BPP ⊆ PH →
      (EXP ≠ BPP → Sim BPP) →
      (EXP = BPP → NP = RP) →
      (NP = ZPP → PH = ZPP) →
      (RP ≠ ZPP → Sim RP) →
      EXP ≠ ZPP → Sim BPP ∨ Sim NP := by
  sorry

end OMA.S_mo_35945
