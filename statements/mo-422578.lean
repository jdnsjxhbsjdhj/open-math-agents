import Mathlib.Logic.ExistsUnique

/-!
# Can one collect all good classes in SC?

Source: https://mathoverflow.net/questions/422578 (Alec Rhea, including the
author's follow-up on the category of all good classes, CC BY-SA)
Credit: @PianothShaveck

A positive sufficiency result, in the sense requested. Even the whole object
range of that category, and its typed arrows, can be accommodated in a single
transitive domain closed under powerclasses. The object range itself is not
good. The result also supplies the same arrow construction on every transitive
range in that domain. No claim that all of ZMC/S is dispensable for all uses.

All variables of type C range over classes. V is the class of sets. Use the
internal inductive meaning of finite iteration: the least class containing V
and closed under taking the next powerclass. In particular we do not take a
union over the external standard numerals in a possibly nonstandard model.

We give a finite fragment of SC sufficient for this theorem, writing out
the schema instances to avoid impredicative second-order comprehension.
The predicates passed to Set Existence use only membership, equality and
quantification over classes, with the displayed set parameters and no V.
Minimization on a set abbreviates separation followed by set regularity.
See F. A. Muller, Sets, Classes and Categories, §§4.2–4.4, and A. Lévy and
R. Vaught, Principles of partial reflection in the set theories of Zermelo
and Ackermann (1961), especially pp. 1055–61.
-/

namespace OMA.S_mo_422578

universe u
variable {C : Type u} [Membership C C]

def Incl (a b : C) := ∀ z, z ∈ a → z ∈ b
def Flat (a : C) := ∀ z, z ∈ a → Incl z a
def Extends (P : C → Prop) (a : C) := ∀ z, z ∈ a ↔ P z
def PowCls (x : C) := Extends (fun z => Incl z x)
def Box (b : C) := Flat b ∧ ∀ z, z ∈ b → ∃ p, p ∈ b ∧ PowCls z p
def Hull (a z : C) := ∀ b : C, Box b → a ∈ b → z ∈ b

/-- Each level is a union of powerclasses of earlier levels. No well-order
on proper classes, and no global class well-foundedness, are assumed. -/
def Levels (h : C) := ∀ y, y ∈ h →
  Flat y ∧ (∀ t, t ∈ y → ∀ z, Incl z t → z ∈ y) ∧
  ∀ t, t ∈ y → ∃ w, w ∈ h ∧ w ∈ y ∧ Incl t w

def Level (y : C) := ∃ h : C, Levels h ∧ y ∈ h
def Low (s y : C) := Level y ∧ ∃ a, a ∈ s ∧ a ∉ y
def Wide (y : C) := Level y ∧ ∃ b d : C, Box b ∧ Box d ∧ y ∈ b ∧ b ∈ d
def Bad (y : C) := Level y ∧ ∃ x : C, Level x ∧ y ∉ x ∧ ¬Incl x y

def Iter (v y : C) := ∀ a : C, v ∈ a →
  (∀ t, t ∈ a → ∀ p, PowCls t p → p ∈ a) → y ∈ a
def Good (v z : C) := ∃ y, Iter v y ∧ z ∈ y

def Two (x y : C) := Extends (fun z => z = x ∨ z = y)
def Op (x y q : C) := ∃ s t, Two x x s ∧ Two x y t ∧ Two s t q
def At (f x y : C) := ∃ q, q ∈ f ∧ Op x y q
def Maps (x y f : C) :=
  (∀ q, q ∈ f → ∃ u v, u ∈ x ∧ v ∈ y ∧ Op u v q) ∧
  (∀ u, u ∈ x → ∃! v, v ∈ y ∧ At f u v)

def Arr (c t : C) :=
  ∃ x y f p, x ∈ c ∧ y ∈ c ∧ Maps x y f ∧ Op x y p ∧ Op p f t
def IdGraph (x q : C) := ∃ u, u ∈ x ∧ Op u u q
def CompGraph (f g q : C) := ∃ u v w, At f u v ∧ At g v w ∧ Op u w q

/-- The arrow range with source and target tags, together with the graph
existence assertions for identities and ordinary relational composition. -/
def HasArrows (d c : C) :=
  (∃ a, a ∈ d ∧ Extends (Arr c) a ∧
    ∀ x y f, x ∈ c → y ∈ c → Maps x y f →
      ∃ p t, Op x y p ∧ Op p f t ∧ t ∈ a) ∧
  (∀ x, x ∈ c → ∃ f, f ∈ d ∧ Maps x x f ∧ Extends (IdGraph x) f) ∧
  (∀ x y z f g, x ∈ c → y ∈ c → z ∈ c → Maps x y f → Maps y z g →
    ∃ k, k ∈ d ∧ Maps x z k ∧ Extends (CompGraph f g) k)

def Save (V : C) (P : C → Prop) :=
  (∀ x, P x → x ∈ V) → ∃ a, a ∈ V ∧ Extends P a
def Sep (P : C → Prop) := ∀ b : C, ∃ a : C, ∀ x, x ∈ a ↔ x ∈ b ∧ P x
def Least (V : C) (P : C → Prop) :=
  ∀ b, b ∈ V → (∃ x, x ∈ b ∧ P x) →
    ∃ x, x ∈ b ∧ P x ∧ ∀ y, y ∈ x → y ∈ b → ¬P y

/-- Only instances of the source axioms. In particular small power sets,
small transitive closures and set induction are not additional premises. -/
structure SC (V : C) : Prop where
  ext : ∀ a b : C, (∀ x, x ∈ a ↔ x ∈ b) → a = b
  trans : Flat V
  complete : ∀ a, a ∈ V → ∀ z, Incl z a → z ∈ V
  savePow : ∀ a, a ∈ V → Save V (fun z => Incl z a)
  saveHull : ∀ a, a ∈ V → Save V (Hull a)
  saveInsert : ∀ a b, a ∈ V → b ∈ V → Save V (fun z => z = a ∨ z ∈ b)
  saveLow : ∀ s, s ∈ V → Save V (Low s)
  saveJoin : ∀ b, b ∈ V → Save V (fun t => ∃ z, z ∈ b ∧ Incl t z)
  saveWide : Save V Wide
  minBad : Least V Bad
  minCover : ∀ t, Least V (fun x => Level x ∧ t ∈ x)
  minUnranked : Least V (fun t => ¬∃ x, x ∈ V ∧ Level x ∧ t ∈ x)
  minSelf : Least V (fun x => x ∈ x)
  sepFlat : Sep (Flat (C := C))
  sepGood : Sep (Good V)
  sepRussell : Sep (fun x : C => x ∉ x)
  sepTwo : ∀ x y : C, Sep (fun z => z = x ∨ z = y)
  sepArr : ∀ c : C, Sep (Arr c)
  sepId : ∀ x : C, Sep (IdGraph x)
  sepComp : ∀ f g : C, Sep (CompGraph f g)

theorem main : ∀ {C : Type u} [Membership C C] (V : C), SC V →
    ∃ G D : C, Extends (Good V) G ∧ Flat G ∧ V ∈ G ∧ G ∉ G ∧
      Box D ∧ G ∈ D ∧ ∀ c, c ∈ D → Flat c → HasArrows D c := by
  sorry

end OMA.S_mo_422578
