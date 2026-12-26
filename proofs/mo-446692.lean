import OMAStatements.S_mo_446692
import Mathlib

open OMA.S_mo_446692

private lemma graph_const {V : Type*} {C : V → Type*} {A : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (f : (Σ i : V, C i) → A)
    (hcomp : ∀ (i : V) (x y : C i), f ⟨i, x⟩ = f ⟨i, y⟩)
    (hadj : ∀ i j : V, G.Adj i j → ∃ (x : C i) (y : C j), f ⟨i, x⟩ = f ⟨j, y⟩) :
    ∀ p q : Σ i : V, C i, f p = f q := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  have hwalk : G.Reachable i j := hconn i j
  obtain ⟨w⟩ := hwalk
  induction w with
  | nil => exact hcomp _ x y
  | @cons u v z huv _ ih =>
    obtain ⟨a, b, hab⟩ := hadj u v huv
    exact (hcomp u x a).trans (hab.trans (ih b y))

theorem OMA.solution : type_of% @OMA.S_mo_446692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V C A G hconn f hcomp hadj
    exact graph_const G hconn f hcomp hadj
  · intro V C A G htree f hcomp hadj
    exact graph_const G htree.connected f hcomp hadj
  · intro n
    refine { preconnected := ?_, nonempty := ⟨⟨0, Nat.zero_lt_succ n⟩⟩ }
    intro i j
    have hto0 : ∀ k : Fin (n + 1), (pathGraph n).Reachable ⟨0, Nat.zero_lt_succ n⟩ k := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        have hstep : (pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    exact (hto0 i).symm.trans (hto0 j)
  · intro k _ f g hcoeff
    refine ⟨g.coeff 0, ?_⟩
    ext n
    rw [hcoeff n, Polynomial.coeff_C]
  · intro k _ f g d hfd hgd heq
    have hfg : ∀ i : ℕ, i ≤ 2 * d →
        (if d ≤ i then f.coeff (i - d) else 0) =
          (if i ≤ d then g.coeff (d - i) else 0) := by
      intro i hi
      have h := heq i hi
      have hl : (f * Polynomial.X ^ d).coeff i = if d ≤ i then f.coeff (i - d) else 0 := by
        rw [Polynomial.coeff_mul_X_pow']
      have hr : (∑ j ∈ Finset.range (d + 1),
            Polynomial.C (g.coeff j) * Polynomial.X ^ (d - j)).coeff i =
          if i ≤ d then g.coeff (d - i) else 0 := by
        rw [Polynomial.finsetSum_coeff]
        by_cases hid : i ≤ d
        · rw [if_pos hid]
          rw [Finset.sum_eq_single (d - i)]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
          · intro j hj hne
            rw [Finset.mem_range] at hj
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · intro hnot
            exfalso; apply hnot
            rw [Finset.mem_range]; omega
        · rw [if_neg hid]
          apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      rwa [hl, hr] at h
    refine ⟨f.coeff 0, ?_, ?_⟩
    · ext n
      rw [Polynomial.coeff_C]
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hnd : n ≤ d
        · have h := hfg (d + n) (by omega)
          rw [if_pos (by omega), if_neg (by omega)] at h
          simpa using h
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · ext n
      rw [Polynomial.coeff_C]
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte]
        have h := hfg d (by omega)
        simp only [le_refl, ↓reduceIte, Nat.sub_self] at h
        exact h.symm
      · simp only [h0, ↓reduceIte]
        by_cases hnd : n ≤ d
        · have h := hfg (d - n) (by omega)
          rw [if_neg (by omega), if_pos (by omega)] at h
          have : d - (d - n) = n := by omega
          rw [this] at h
          exact h.symm
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k _ p q hunit hdeg
    have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hq_ne : q ≠ 0 := hunit.ne_zero
    have hp_deg : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq_ne ⊢
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg]
    have hqc : q.coeff 0 ≠ 0 := fun h => hq_ne (by simp [h])
    refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
    rw [← map_mul, div_mul_cancel₀ _ hqc]
  · intro X A _ _ _ U hU f₁ f₂ hf₁ hf₂ heq
    exact Continuous.ext_on hU hf₁ hf₂ heq
