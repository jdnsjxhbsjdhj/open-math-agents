import OMAReductions.R_mo_496608_R2
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section
open FirstOrder Language Ring Field FreeCommRing

instance (K : Type) [Field K] : CompatibleRing K := compatibleRingOfRing K

/-- The sentence saying that some `m` points of `K^n` have pairwise coordinate-difference
products whose squares are `1`, i.e. products equal to `±1`. -/
noncomputable def unitDiffSentence (n m : ℕ) : ring.Sentence :=
  ((Formula.iInf fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦
    (termOfFreeCommRing ((∏ k : Fin n, (of (q.1.1, k) - of (q.1.2, k))) ^ 2)).equal 1).relabel
      Sum.inr).iExs (Fin m × Fin n)

theorem realize_unitDiffSentence (K : Type) [Field K] (n m : ℕ) :
    (∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → ∏ k, (x i k - x j k) = 1 ∨ ∏ k, (x i k - x j k) = -1) ↔
      K ⊨ unitDiffSentence n m := by
  simp [unitDiffSentence, Sentence.Realize, (Equiv.curry _ _ K).exists_congr_left]

/-- A sentence modelled by `ACF 0` holds in all algebraically closed fields of characteristic
zero or of sufficiently large positive characteristic. -/
theorem unitDiff_transfer {φ} (h : Theory.ACF 0 ⊨ᵇ φ) :
    ∃ B, ∀ (K : Type) [Field K] [IsAlgClosed K], ringChar K = 0 ∨ B < ringChar K → K ⊨ φ := by
  obtain ⟨B, hB⟩ := ((finite_ACF_prime_not_realize_of_ACF_zero_realize φ h).image (·.1)).bddAbove
  refine ⟨B, fun K _ _ hK ↦ ?_⟩
  have hp := CharP.char_is_prime_or_zero K (ringChar K)
  rw [(ACF_isComplete hp).realize_sentence_iff]
  obtain hp | hp := hp
  · by_contra hb
    have : ringChar K ≤ B := hB ⟨⟨_, hp⟩, hb, rfl⟩
    have := hp.pos
    omega
  · rwa [hp]

-- Apply Mathlib’s completeness and characteristic-transfer theorems for ACF.
theorem OMA.solution : OMA.R_mo_496608_R2.H2 := fun n m ↦ by
  obtain h | h := (ACF_isComplete (.inr rfl)).2 (unitDiffSentence n m) <;>
    exact (unitDiff_transfer h).imp fun B hB K _ _ hK ↦ by
      rw [realize_unitDiffSentence, realize_unitDiffSentence]
      simp_all

end
