import Mathlib

namespace OMA.S_mo_27153

/- Universal highest weight module of a rank one generalised Weyl algebra: basis v_n, h v_n = w n v_n, x v_n = v_(n+1), y v_0 = 0, y v_(n+1) = c (n+1) v_n. -/
variable {K : Type} [Field K]

noncomputable def hOp (w : ℕ → K) : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n => Finsupp.single n (w n)

noncomputable def xOp : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n => Finsupp.single (n + 1) 1

noncomputable def yOp (c : ℕ → K) : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n => if n = 0 then 0 else Finsupp.single (n - 1) (c n)

def IsSub (w c : ℕ → K) (S : Submodule K (ℕ →₀ K)) : Prop :=
  (∀ v ∈ S, hOp w v ∈ S) ∧ (∀ v ∈ S, xOp v ∈ S) ∧ (∀ v ∈ S, yOp c v ∈ S)

theorem main :
    ∀ (K : Type) [Field K] (w c : ℕ → K), Function.Injective w →
      ∀ S : Submodule K (ℕ →₀ K), IsSub w c S ↔
        S = ⊥ ∨ ∃ k, (k = 0 ∨ c k = 0) ∧ S = Finsupp.supported K K (Set.Ici k) := by
  sorry

end OMA.S_mo_27153
