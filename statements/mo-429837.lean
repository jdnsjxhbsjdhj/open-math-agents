import Mathlib

/-!
# Counting countable models: reduction to complete theories for omega_1 + 2^omega

Source: https://mathoverflow.net/questions/429837
Credit: @Kay0k1

For a first-order theory T in a countable language, [T] is the set of isomorphism types of models of T
with domain a nonempty subset of ω. Under determinacy the post asks whether ω₁ + 2^ω can be the
cardinality of [T] when the Vaught conjecture holds. It notes that for the cardinality ω₁ one may
take T complete. The theorem gives the corresponding reduction for ω₁ + 2^ω.

* `Iso T` is [T], and `Th m` is the complete theory of the type m.
* `Comp T` is the set of complete satisfiable theories containing T.
* `Om` is the well-ordered set ω₁.

The theorem, for every T in a countable language:
1. the theories Th m for m in [T] are exactly the members of `Comp T`, and for T' in `Comp T` the
   types m with Th m = T' are exactly the image of [T'] in [T];
2. `Comp T` is countable, or there is a continuous injection of the Cantor space into it;
3. if [T] has size ℵ₁ < 2^ℵ₀ then [T'] has size ℵ₁ for some T' in `Comp T`;
4. let e be a bijection from [T] to ω₁ + 2^ω. Assume that only countably many theories occur on the
   ω₁ part, and that for each T' in `Comp T` the set of reals c such that e⁻¹(c) is a model of T'
   is countable or contains a continuous injective image of the Cantor space. (Under determinacy
   both hold for every e: there is no injection of ω₁ into the reals, and all sets of reals have the
   perfect set property.) Then for some complete T' ⊇ T the part of ω₁ coming from T' is the range of
   a strictly increasing j : ω₁ → ω₁, and either only countably many reals come from T' and [T'] is in
   bijection with ω₁, or a continuous injective image of the Cantor space comes from T'.
-/

namespace OMA.S_mo_429837

open FirstOrder Cardinal

variable {L : FirstOrder.Language.{0, 0}}

/-- Models of T with domain a nonempty subset of ω. -/
structure CModel (T : L.Theory) where
  dom : Set ℕ
  str : L.Structure dom
  ne : Nonempty dom
  mod : dom ⊨ T

/-- Isomorphism of such models. -/
def isoSetoid (T : L.Theory) : Setoid (CModel T) where
  r A B := Nonempty (@FirstOrder.Language.Equiv L A.dom B.dom A.str B.str)
  iseqv := by
    refine ⟨fun A => ?_, ?_, ?_⟩
    · letI := A.str
      exact ⟨FirstOrder.Language.Equiv.refl L A.dom⟩
    · rintro A B ⟨f⟩
      letI := A.str
      letI := B.str
      exact ⟨f.symm⟩
    · rintro A B C ⟨f⟩ ⟨g⟩
      letI := A.str
      letI := B.str
      letI := C.str
      exact ⟨g.comp f⟩

/-- The set [T] of isomorphism types. -/
def Iso (T : L.Theory) : Type := Quotient (isoSetoid T)

/-- The isomorphism type m is the type of a structure that satisfies φ. -/
def Sat {T : L.Theory} (m : Iso T) (φ : L.Sentence) : Prop :=
  ∃ A : CModel T, Quotient.mk (isoSetoid T) A = m ∧ @FirstOrder.Language.Sentence.Realize L A.dom A.str φ

/-- The complete theory of an isomorphism type. -/
def Th {T : L.Theory} (m : Iso T) : L.Theory := {φ | Sat m φ}

/-- The complete satisfiable theories containing T. -/
def Comp (T : L.Theory) : Set L.Theory := {S | T ⊆ S ∧ S.IsMaximal}

/-- m and m' are types of the same structure. -/
def Same {T T' : L.Theory} (m : Iso T) (m' : Iso T') : Prop :=
  ∃ (A : CModel T) (B : CModel T'), Quotient.mk (isoSetoid T) A = m ∧
    Quotient.mk (isoSetoid T') B = m' ∧ Nonempty (@FirstOrder.Language.Equiv L A.dom B.dom A.str B.str)

/-- The well-ordered set ω₁. -/
abbrev Om : Type := (Ordinal.omega 1).ToType

theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}), L.card ≤ ℵ₀ → ∀ T : L.Theory,
      (Set.range (Th (T := T)) = Comp T ∧
        ∀ T' ∈ Comp T, ∀ m : Iso T, Th m = T' ↔ ∃ m' : Iso T', Same m m') ∧
      ((Comp T).Countable ∨ ∃ f : (ℕ → Bool) → L.Theory, Function.Injective f ∧
        (∀ x, f x ∈ Comp T) ∧ ∀ φ, IsClopen {x | φ ∈ f x}) ∧
      (#(Iso T) = ℵ₁ → (ℵ₁ : Cardinal.{0}) < 𝔠 → ∃ T' ∈ Comp T, #(Iso T') = ℵ₁) ∧
      ∀ e : Iso T ≃ Om ⊕ (ℕ → Bool),
        (Set.range fun α : Om => Th (e.symm (Sum.inl α))).Countable →
        (∀ T' ∈ Comp T, {c | Th (e.symm (Sum.inr c)) = T'}.Countable ∨
          ∃ g : (ℕ → Bool) → (ℕ → Bool), Continuous g ∧ Function.Injective g ∧
            ∀ x, Th (e.symm (Sum.inr (g x))) = T') →
        ∃ T' ∈ Comp T, ∃ j : Om → Om, StrictMono j ∧
          (∀ α, Th (e.symm (Sum.inl α)) = T' ↔ α ∈ Set.range j) ∧
          (({c | Th (e.symm (Sum.inr c)) = T'}.Countable ∧ Nonempty (Iso T' ≃ Om)) ∨
            ∃ g : (ℕ → Bool) → (ℕ → Bool), Continuous g ∧ Function.Injective g ∧
              ∀ x, Th (e.symm (Sum.inr (g x))) = T') := by
  sorry

end OMA.S_mo_429837
