import OMAReductions.R_oeis_a354732_R1
import Mathlib

section
open OMA.S_oeis_a354732

theorem L_bp (m x y z : ℕ) : badPairs [m, x, y, z] =
    (if 1 < m.gcd x then 1 else 0) + (if 1 < m.gcd y then 1 else 0) + (if 1 < m.gcd z then 1 else 0) +
    (if 1 < x.gcd y then 1 else 0) + (if 1 < x.gcd z then 1 else 0) + (if 1 < y.gcd z then 1 else 0) := by
  simp only [badPairs, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp
  omega

/-- The invariant of the first `k` terms: positive, distinct, and at most one non-coprime pair among
the three newest. -/
def P (l : List ℕ) : Prop :=
  (∀ v ∈ l, 0 < v) ∧ l.Nodup ∧ (3 ≤ l.length → badPairs (1 :: l.take 3) ≤ 1)

/-- Under the invariant the greedy choice exists: a large prime times a small witness. -/
theorem L_ne (l : List ℕ) : P l →
    «next» l ∈ {m | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length → badPairs (m :: l.take 3) = 1)} := by
  rintro ⟨h0, hn, ht⟩
  apply Nat.sInf_mem
  obtain ⟨Q, hQ, hp⟩ := Nat.exists_infinite_primes (l.sum + 1)
  have hl : ∀ m ≥ Q, m ∉ l := fun m h h' => by have := List.le_sum_of_mem h'; omega
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  iterate 3 exact ⟨Q, hp.pos, hl Q le_rfl, by simp⟩
  obtain ⟨c, hc, h⟩ : ∃ c > 0, badPairs [c, x, y, z] = 1 := by
    simp [L_bp] at h0 hn ht
    split_ifs at ht <;> try omega
    iterate 3 exact ⟨1, one_pos, by simp [L_bp, *]⟩
    by_cases hx : 1 < x
    · exact ⟨x, by omega, by simp [L_bp, *]⟩
    · exact ⟨y, by omega, by simp [L_bp, *, Nat.gcd_comm y x]; omega⟩
  exact ⟨Q * c, mul_pos hp.pos hc, hl _ (Nat.le_mul_of_pos_right Q hc), fun _ => by
    simpa [L_bp, fun v hv => (Nat.coprime_of_lt_prime (h0 v hv).ne'
      (not_le.1 fun h' => hl v h' hv) hp).gcd_mul_left_cancel c] using h⟩

theorem OMA.solution : OMA.R_oeis_a354732_R1.H2 := by
  have h1 : «next» [] = 1 := IsLeast.csInf_eq ⟨by simp, fun m h => h.1⟩
  have H : ∀ k, P (terms k) := by
    intro k
    induction k with
    | zero => simp [P, terms]
    | succ k ih =>
      obtain ⟨h0, hm, h2⟩ := L_ne _ ih
      refine ⟨List.forall_mem_cons.2 ⟨h0, ih.1⟩, ih.2.1.cons hm, fun h => ?_⟩
      rcases k with _ | _ | _ | k <;> simp [terms, L_bp, ite_le_one, h1] at h h2 ⊢
      omega
  have M : ∀ k i, 0 < i → i ≤ k → a i ∈ terms k := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro i h1 h2
      rcases h2.eq_or_lt with rfl | h2
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (ih i h1 (by omega))]
  have F : ∀ k, a (k + 1) ∉ terms k := fun k => (L_ne _ (H k)).2.1
  intro i hi j hj e
  by_contra h
  rcases lt_or_gt_of_ne h with h | h <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  exacts [F (i + m) (e ▸ M _ i hi (by omega)), F (j + m) (e ▸ M _ j hj (by omega))]

end
