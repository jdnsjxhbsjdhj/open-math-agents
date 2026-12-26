import Mathlib

/-!
# Weak square is not visible on proper initial segments

Source: https://mathoverflow.net/questions/296913

Let δ be Woodin and j : V → M ⊆ V[G] the embedding of the stationary tower forcing,
with j(κ⁺) = δ and M closed under sequences of length less than δ in V[G]. The question asks
whether failure of the weak square principle □(κ, λ) passes from V to V[G].
By elementarity it fails in M, and δ is the successor of κ in V[G].

`main` proves in ZFC, for infinite κ and λ ≥ 1, what this closure of M can and cannot see:

1. a sequence of length κ⁺ witnesses □(κ, λ) exactly when all of its proper initial
   segments are partial witnesses, and
2. for every β < κ⁺ there is a partial witness of length β, whether or not
   □(κ, λ) holds.

So a witness in V[G] would have all of its proper initial segments in M, and M has partial
witnesses of every length below δ although □(κ, λ) fails there: closure below δ
together with elementarity does not by itself settle the question. Whether □(κ, λ) fails in
V[G] is not decided here.

Order types: a set of ordinals has order type at most κ exactly when it has a
strictly increasing map into κ, and this form is used below.
-/

namespace OMA.S_mo_296913

open Cardinal

universe u

/-- `γ` is a limit point of the set of ordinals `C`. -/
def LimPt (C : Set Ordinal.{u}) (γ : Ordinal.{u}) : Prop :=
  γ ≠ 0 ∧ ∀ b < γ, ∃ x ∈ C, b < x ∧ x < γ

/-- `C` is a closed unbounded subset of the ordinal `α`. -/
def ClubIn (C : Set Ordinal.{u}) (α : Ordinal.{u}) : Prop :=
  C ⊆ Set.Iio α ∧ (∀ b < α, ∃ x ∈ C, b < x) ∧ ∀ γ < α, LimPt C γ → γ ∈ C

/-- `C` has order type at most `κ`. -/
def OtpLE (C : Set Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ f : Ordinal.{u} → Ordinal.{u}, StrictMonoOn f C ∧ ∀ x ∈ C, f x < κ.ord

/-- `S` satisfies the requirements of □(κ, λ) at all limit ordinals below `β`: `S α` is a
nonempty family of at most `lam` clubs of `α` of order type at most `κ`, and
`C ∩ γ` belongs to `S γ` whenever `C` is in `S α` and `γ < α` is a limit point of `C`. -/
def SquareBelow (κ lam : Cardinal.{u}) (β : Ordinal.{u})
    (S : Ordinal.{u} → Set (Set Ordinal.{u})) : Prop :=
  ∀ α < β, Order.IsSuccLimit α →
    (S α).Nonempty ∧ #(S α) ≤ lift.{u + 1} lam ∧
    ∀ C ∈ S α, ClubIn C α ∧ OtpLE C κ ∧
      ∀ γ < α, LimPt C γ → C ∩ Set.Iio γ ∈ S γ

/-- `S` is a □(κ, λ) sequence. -/
def SquareSeq (κ lam : Cardinal.{u}) (S : Ordinal.{u} → Set (Set Ordinal.{u})) : Prop :=
  SquareBelow κ lam (Order.succ κ).ord S

theorem main : ∀ κ lam : Cardinal.{u}, ℵ₀ ≤ κ → 1 ≤ lam →
    (∀ S, SquareSeq κ lam S ↔ ∀ β < (Order.succ κ).ord, SquareBelow κ lam β S) ∧
    ∀ β < (Order.succ κ).ord, ∃ S, SquareBelow κ lam β S := by
  sorry

end OMA.S_mo_296913
