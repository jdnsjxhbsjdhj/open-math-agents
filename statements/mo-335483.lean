import Mathlib

/-!
# Uniformization of constant colorings of ladder systems at successors of singulars

Source: https://mathoverflow.net/questions/335483
Credit: @Kay0k1

Let S be a stationary set of ordinals below the successor of a singular cardinal lam, all of
cofinality cf(lam). Shelah proved from GCH that some coloring of some ladder system on S is not
uniformized. The post asks whether it is consistent with GCH that all constant colorings of all
ladder systems on S are uniformized. The consistency question is not settled here. The theorem
locates the problem from both sides, in ZFC and for every infinite cardinal lam.

1. If the weak diamond of Devlin and Shelah holds on S, then every ladder system on S (not only
   some) has a constant 2-coloring that is not uniformized.
2. Diamond on S implies the weak diamond on S. So in a model as in the post both principles fail
   on S, although GCH gives diamond on all stationary sets of the other cofinalities.
3. For one ladder system, uniformization of the constant colorings with 2 colors implies
   uniformization of the constant colorings with 2^theta colors, for all theta below cf(lam).
4. If S does not reflect, then the restriction of any ladder system to a proper initial segment
   of lam^+ can be made disjoint by removing bounded parts. So all its colorings, constant or not,
   are uniformized, and a failure can only appear at the full length lam^+.
-/

namespace OMA.S_mo_335483

open Cardinal Set

/-- `C` is closed and unbounded in the ordinal `δ`. -/
def ClubIn (δ : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  C ⊆ Iio δ ∧ (∀ β < δ, ∃ γ ∈ C, β ≤ γ) ∧
    ∀ ε < δ, ε ≠ 0 → (∀ β < ε, ∃ γ ∈ C, β < γ ∧ γ < ε) → ε ∈ C

/-- `S` is stationary in the ordinal `δ`. -/
def StatIn (δ : Ordinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∀ C, ClubIn δ C → ∃ α ∈ S, α ∈ C

/-- The set of ordinals below `lam⁺` of cofinality `cf(lam)`. -/
def CofSet (lam : Cardinal.{0}) : Set Ordinal.{0} :=
  {α | α < (Order.succ lam).ord ∧ α.cof = lam.ord.cof}

/-- The set `A` has fewer than `cf(lam)` elements. -/
def Small (lam : Cardinal.{0}) (A : Set Ordinal.{0}) : Prop :=
  #A < Cardinal.lift.{1, 0} lam.ord.cof

/-- A ladder system on `S`: for `α` in `S` the ladder `c α` is a cofinal subset of `α` all of whose
proper initial segments have size below `cf(lam)`. As `α` has cofinality `cf(lam)`, this says that
the order type of `c α` is `cf(lam)`. -/
def LadderSystem (lam : Cardinal.{0}) (S : Set Ordinal.{0}) (c : Ordinal.{0} → Set Ordinal.{0}) :
    Prop :=
  ∀ α ∈ S, c α ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ c α, β ≤ γ) ∧ ∀ β < α, Small lam (c α ∩ Iio β)

/-- `F` uniformizes the coloring `f` of the ladder system `c` on `S`: for `α` in `S` the functions
`F` and `f α` agree on `c α` outside a set of size below `cf(lam)`. -/
def Uniformizes {X : Type} (lam : Cardinal.{0}) (S : Set Ordinal.{0})
    (c : Ordinal.{0} → Set Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0} → X) (F : Ordinal.{0} → X) :
    Prop :=
  ∀ α ∈ S, Small lam {β ∈ c α | F β ≠ f α β}

/-- Every constant coloring of `c` with colors in `X` is uniformized. The color of the ladder at
`α` is `g α`. -/
def ConstUnif (X : Type) (lam : Cardinal.{0}) (S : Set Ordinal.{0})
    (c : Ordinal.{0} → Set Ordinal.{0}) : Prop :=
  ∀ g : Ordinal.{0} → X, ∃ F, Uniformizes lam S c (fun α _ => g α) F

/-- The weak diamond on `S`. The value `P α h` depends only on the restriction of `h` to `α`. -/
def WeakDiamond (lam : Cardinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∀ P : Ordinal.{0} → (Ordinal.{0} → Bool) → Bool,
    (∀ α h h', (∀ β < α, h β = h' β) → P α h = P α h') →
    ∃ g : Ordinal.{0} → Bool, ∀ F : Ordinal.{0} → Bool,
      StatIn (Order.succ lam).ord {α ∈ S | P α F = g α}

/-- Diamond on `S`, for guessing functions with two values. -/
def Diamond (lam : Cardinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∃ h : Ordinal.{0} → Ordinal.{0} → Bool, ∀ F : Ordinal.{0} → Bool,
    StatIn (Order.succ lam).ord {α ∈ S | ∀ β < α, F β = h α β}

/-- `S` does not reflect: every limit ordinal below `lam⁺` has a club disjoint from `S`. -/
def NonReflecting (lam : Cardinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∀ δ < (Order.succ lam).ord, Order.IsSuccLimit δ → ∃ C, ClubIn δ C ∧ Disjoint C S

theorem main : ∀ lam : Cardinal.{0}, ℵ₀ ≤ lam → ∀ S : Set Ordinal.{0}, S ⊆ CofSet lam →
    (WeakDiamond lam S → ∀ c, LadderSystem lam S c →
      ∃ g : Ordinal.{0} → Bool, ∀ F : Ordinal.{0} → Bool,
        StatIn (Order.succ lam).ord {α ∈ S | ¬ Small lam {β ∈ c α | F β ≠ g α}}) ∧
    (Diamond lam S → WeakDiamond lam S) ∧
    (StatIn (Order.succ lam).ord S → (∃ c, LadderSystem lam S c) ∧
      ((∀ c, LadderSystem lam S c → ConstUnif Bool lam S c) →
        ¬ WeakDiamond lam S ∧ ¬ Diamond lam S)) ∧
    (∀ c, LadderSystem lam S c → ConstUnif Bool lam S c →
      ∀ Θ : Type, #Θ < lam.ord.cof → ConstUnif (Θ → Bool) lam S c) ∧
    (NonReflecting lam S → ∀ c, LadderSystem lam S c → ∀ δ < (Order.succ lam).ord,
      (∃ d : Ordinal.{0} → Ordinal.{0}, (∀ α ∈ S, α < δ → d α < α) ∧
        ∀ α ∈ S, ∀ β ∈ S, α < δ → β < δ → α ≠ β → Disjoint (c α \ Iio (d α)) (c β \ Iio (d β))) ∧
      ∀ (X : Type) (f : Ordinal.{0} → Ordinal.{0} → X), Nonempty X →
        ∃ F, Uniformizes lam {α ∈ S | α < δ} c f F) := by
  sorry

end OMA.S_mo_335483
