import Mathlib

/-!
# Random reals are never Cohen generic

Source: https://mathoverflow.net/questions/370185

The post asks whether the filter of finite restrictions of a fair coin-flip sequence f is generic with positive
probability over a countable transitive model M, for the poset of finite partial functions from naturals to bits.
The answer is no. The sets D k below are explicit arithmetical dense sets, hence belong to every transitive model of ZFC.
Models are represented only through the family of dense sets that genericity must meet.
The statement also records the contrast with Baire category: for countably many dense sets the generic sequences are comeager.
-/

namespace OMA.S_mo_370185

open MeasureTheory

def Cond : Type := {p : ℕ → Option Bool // {n | p n ≠ none}.Finite}

def Extends (q p : Cond) : Prop := ∀ n b, p.1 n = some b → q.1 n = some b

def IsDenseSet (E : Set Cond) : Prop := ∀ p, ∃ q ∈ E, Extends q p

def filterOf (f : ℕ → Bool) : Set Cond := {p | ∀ n b, p.1 n = some b → f n = b}

def D (k : ℕ) : Set Cond := {p | ∃ n, ∀ i, n ≤ i → i ≤ 2 * n + k → p.1 i = some false}

def Generic (F : Set (Set Cond)) (f : ℕ → Bool) : Prop :=
  ∀ E ∈ F, IsDenseSet E → (E ∩ filterOf f).Nonempty

noncomputable def fairCoin : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

theorem main :
    (∀ k, IsDenseSet (D k)) ∧
    (∀ k, fairCoin {f | (D k ∩ filterOf f).Nonempty} ≤ (2⁻¹ : ENNReal) ^ k) ∧
    (∀ F : Set (Set Cond), (∀ k, D k ∈ F) → fairCoin {f | Generic F f} = 0) ∧
    (∀ F : Set (Set Cond), F.Countable →
      {f | Generic F f} ∈ residual (ℕ → Bool) ∧ Dense {f | Generic F f}) := by
  sorry

end OMA.S_mo_370185
