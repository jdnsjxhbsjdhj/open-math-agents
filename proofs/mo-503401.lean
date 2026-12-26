import OMAStatements.S_mo_503401

/-!
# The one-vertex quiver model of the Mukai flop: two stability chambers over the rank one nilpotents

Source: https://mathoverflow.net/questions/503401
Credit: @Kay0k1

The post asks for a simplest framed doubled quiver for which two choices of the stability
parameter give two different smooth Nakajima quiver varieties resolving the same singularity. The
standard answer is one vertex with V of dimension 1 and W of dimension n: the data are a covector
i and a vector j, the moment map is the pairing of i and j, the group scales (i, j) to
(t i, t^-1 j), and the two chambers impose i nonzero or j nonzero, giving the cotangent bundle of
projective space and of the dual projective space. Main proves the algebra of this model: on the
zero level of the moment map the invariant matrix j i is square zero with trace zero; it is
invariant under the scaling; over the zero matrix the first chamber forces j = 0 and the second
forces i = 0 (the two different exceptional projective spaces); and away from the zero matrix both
stability conditions hold and the fibre is a single orbit of the scaling group, so the two
quotients agree there.
Scope: the explicit orbit and fibre computation only. The quotient varieties, their smoothness and
the statement that the two resolutions are not isomorphic over the base are not formalized.
Partial fit, flagged.
-/

open OMA.S_mo_503401

theorem OMA.nz503401 {K : Type} [Field K] {n : ℕ} (i j : Fin n → K) (h : inv i j ≠ 0) :
    ∃ a b, j a ≠ 0 ∧ i b ≠ 0 := by
  by_contra hc
  apply h
  ext a b
  simp only [inv, Matrix.of_apply, Matrix.zero_apply]
  by_contra hab
  exact hc ⟨a, b, left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩

theorem OMA.solution : type_of% @OMA.S_mo_503401.main := by
  intro K _ n i j i' j'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    constructor
    · ext a b
      simp only [inv, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      have : ∀ k, j a * i k * (j k * i b) = (j a * i b) * (i k * j k) := fun k => by ring
      rw [Finset.sum_congr rfl (fun k _ => this k), ← Finset.mul_sum, h, mul_zero]
    · simp only [Matrix.trace, Matrix.diag, inv, Matrix.of_apply]
      rw [← h]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  · intro t ht
    ext a b
    simp only [inv, Matrix.of_apply]
    field_simp
  · intro h hi
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hi
    funext a
    have := congrFun (congrFun h a) b
    simp only [inv, Matrix.of_apply, Matrix.zero_apply] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 hb
  · intro h hj
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hj
    funext b
    have := congrFun (congrFun h a) b
    simp only [inv, Matrix.of_apply, Matrix.zero_apply] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 ha
    · exact h1
  · intro h
    obtain ⟨a, b, ha, hb⟩ := OMA.nz503401 i j h
    exact ⟨fun e => hb (by rw [e]; rfl), fun e => ha (by rw [e]; rfl)⟩
  · intro h he
    obtain ⟨a, b, ha, hb⟩ := OMA.nz503401 i j h
    have E : ∀ a b, j' a * i' b = j a * i b := by
      intro a b
      have := congrFun (congrFun he a) b
      simpa only [inv, Matrix.of_apply] using this
    have hab : j' a * i' b ≠ 0 := by rw [E]; exact mul_ne_zero ha hb
    have ha' : j' a ≠ 0 := left_ne_zero_of_mul hab
    refine ⟨j a / j' a, div_ne_zero ha ha', ?_, ?_⟩
    · intro b'
      have := E a b'
      field_simp
      linear_combination this
    · intro a'
      have e1 := E a' b
      have e2 := E a b
      have hb' : i' b ≠ 0 := right_ne_zero_of_mul hab
      rw [inv_div]
      field_simp
      have : (j' a' * j a - j a' * j' a) * (i' b * i b) = 0 := by
        linear_combination (j a * i b) * e1 - (j a' * i b) * e2
      rcases mul_eq_zero.mp this with h1 | h1
      · linear_combination h1
      · exact absurd h1 (mul_ne_zero hb' hb)
