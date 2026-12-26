import Mathlib

/-!
# Normal n-Ramsey cardinals are (n+1)-ineffable, in a combinatorial form

Source: https://mathoverflow.net/questions/404425
Credit: @Kay0k1

The post compares two hierarchies of large cardinals on a regular uncountable cardinal κ:
Friedman's n-subtle, n-weakly ineffable and n-ineffable cardinals, and the normal n-Ramsey
cardinals of Nielsen and Welch, defined by a game with n+1 rounds.

* `Regressive`, `Homog`, `Subtle`, `WeaklyIneffable`, `Ineffable` are Friedman's notions as quoted
  in the post, for subsets of size n of κ (coded by finite sets) and values in the power set of κ.
* `WinII r U` says that player II wins the r-round continuation of the following game from the
  position U. In each round player I plays a κ-sequence of subsets of κ, and player II answers with
  a larger family of subsets of κ which decides every member of the sequence and which is normal:
  every diagonal intersection of members of the family (with an arbitrary index sequence) is
  stationary. This replaces the κ-model played by I by an arbitrary list of κ many of its sets, and
  the M-ultrafilter played by II by its set of members. A normal n-Ramsey cardinal in the sense of
  the post satisfies `WinII (n+1) ∅`, so the hypothesis below is implied by the original one.

The theorem, for every regular uncountable κ:
1. if player II wins the (n+1)-round game then κ is m-ineffable for all m from 1 to n+1;
2. m-ineffable implies m-weakly ineffable, which implies m-subtle;
3. each of the three hierarchies is decreasing in m.
-/

namespace OMA.S_mo_404425

open Cardinal

/-- f assigns to every n-element set a a subset of min a. -/
def Regressive {α : Type} [LinearOrder α] (n : ℕ) (f : Finset α → Set α) : Prop :=
  ∀ a : Finset α, a.card = n → ∀ ξ ∈ f a, ∀ b ∈ a, ξ < b

/-- A is f-homogeneous: f B₁ is the part of f B₂ below min B₁ whenever min B₁ ≤ min B₂. -/
def Homog {α : Type} [LinearOrder α] (n : ℕ) (f : Finset α → Set α) (A : Set α) : Prop :=
  ∀ B₁ B₂ : Finset α, B₁.card = n → B₂.card = n → (B₁ : Set α) ⊆ A → (B₂ : Set α) ⊆ A →
    B₁.min ≤ B₂.min → f B₁ = f B₂ ∩ {ξ | ∀ b ∈ B₁, ξ < b}

/-- Closed unbounded subsets. -/
def Club {α : Type} [LinearOrder α] (C : Set α) : Prop :=
  (∀ x, ∃ c ∈ C, x < c) ∧
  ∀ x, (∃ y, y < x) → (∀ y < x, ∃ c ∈ C, y < c ∧ c < x) → x ∈ C

def Stationary {α : Type} [LinearOrder α] (S : Set α) : Prop :=
  ∀ C : Set α, Club C → (S ∩ C).Nonempty

def Subtle (α : Type) [LinearOrder α] (n : ℕ) : Prop :=
  ∀ f : Finset α → Set α, Regressive n f → ∃ A : Finset α, A.card = n + 1 ∧ Homog n f A

def WeaklyIneffable (α : Type) [LinearOrder α] (n : ℕ) : Prop :=
  ∀ f : Finset α → Set α, Regressive n f → ∃ A : Set α, #A = #α ∧ Homog n f A

def Ineffable (α : Type) [LinearOrder α] (n : ℕ) : Prop :=
  ∀ f : Finset α → Set α, Regressive n f → ∃ A : Set α, Stationary A ∧ Homog n f A

/-- Diagonal intersection. -/
def Diag {α : Type} [LinearOrder α] (S : α → Set α) : Set α := {β | ∀ ξ < β, β ∈ S ξ}

/-- Every diagonal intersection of members of U is stationary. -/
def NormalFamily {α : Type} [LinearOrder α] (U : Set (Set α)) : Prop :=
  ∀ S : α → Set α, (∀ ξ, S ξ ∈ U) → Stationary (Diag S)

/-- Player II wins the r-round continuation of the normal Ramsey game from the position U. -/
def WinII {α : Type} [LinearOrder α] : ℕ → Set (Set α) → Prop
  | 0, _ => True
  | r + 1, U => ∀ A : α → Set α, ∃ U' : Set (Set α), U ⊆ U' ∧ NormalFamily U' ∧
      (∀ ξ, A ξ ∈ U' ∨ (A ξ)ᶜ ∈ U') ∧ WinII r U'

theorem main : ∀ κ : Cardinal.{0}, κ.IsRegular → ℵ₀ < κ →
    (∀ n : ℕ, WinII (α := κ.ord.ToType) (n + 1) ∅ →
      ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → Ineffable κ.ord.ToType m) ∧
    (∀ m : ℕ, 1 ≤ m →
      (Ineffable κ.ord.ToType m → WeaklyIneffable κ.ord.ToType m) ∧
      (WeaklyIneffable κ.ord.ToType m → Subtle κ.ord.ToType m)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (Ineffable κ.ord.ToType (m + 1) → Ineffable κ.ord.ToType m) ∧
      (WeaklyIneffable κ.ord.ToType (m + 1) → WeaklyIneffable κ.ord.ToType m) ∧
      (Subtle κ.ord.ToType (m + 1) → Subtle κ.ord.ToType m)) := by
  sorry

end OMA.S_mo_404425
