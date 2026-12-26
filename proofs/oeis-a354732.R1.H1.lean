import OMAReductions.R_oeis_a354732_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a354732_R1.H1 := by
  open OMA.S_oeis_a354732 in
  have hbp : ∀ m x y z r, badPairs (m :: x :: y :: z :: r) = (if 1 < m.gcd x then 1 else 0) +
      (if 1 < m.gcd y then 1 else 0) + (if 1 < m.gcd z then 1 else 0) +
      (if 1 < x.gcd y then 1 else 0) + (if 1 < x.gcd z then 1 else 0) +
      (if 1 < y.gcd z then 1 else 0) := by
    intro m x y z r
    simp only [badPairs, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp
    omega
  have hne : ∀ l : List ℕ, (∀ v ∈ l, 0 < v) ∧ l.Nodup ∧ (3 ≤ l.length → badPairs (1 :: l) ≤ 1) →
      «next» l ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length → badPairs (m :: l.take 3) = 1)} := by
    rintro l ⟨h0, hd, h3⟩
    apply Nat.sInf_mem
    obtain ⟨Q, hQ, hp⟩ := Nat.exists_infinite_primes (l.sum + 1)
    have hq : ∀ v ∈ l, ∀ c, (c * Q).gcd v = c.gcd v := fun v hv c =>
      Nat.Coprime.gcd_mul_right_cancel c
        (Nat.coprime_of_lt_prime (h0 v hv).ne' (by linarith [List.le_sum_of_mem hv]) hp)
    suffices ∃ c, 0 < c ∧ (3 ≤ l.length → badPairs (c * Q :: l.take 3) = 1) by
      obtain ⟨c, h1, h2⟩ := this
      exact ⟨c * Q, Nat.mul_pos h1 hp.pos,
        fun h => by linarith [List.le_sum_of_mem h, Nat.le_mul_of_pos_left Q h1], h2⟩
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
    iterate 3 exact ⟨1, one_pos, by simp⟩
    suffices ∃ c, 0 < c ∧ badPairs (c :: x :: y :: z :: r) = 1 by
      obtain ⟨c, h1, h2⟩ := this
      exact ⟨c, h1, fun _ => by simpa [hbp, hq] using h2⟩
    simp at h0 hd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h3 (by simp)) with h | h
    · simp [hbp, -Nat.not_lt, -not_lt] at h
      rcases Nat.lt_or_ge 1 x with hx | hx
      · exact ⟨x, by omega, by simp [hbp, hx, h]⟩
      · obtain rfl : x = 1 := by omega
        exact ⟨y, by omega, by simp [hbp, h, (by omega : 1 < y)]⟩
    · exact ⟨1, one_pos, h⟩
  have h1 : «next» [] = 1 := le_antisymm (Nat.sInf_le (by simp)) (hne [] (by simp)).1
  have key : ∀ k, (∀ v ∈ terms k, 0 < v) ∧ (terms k).Nodup ∧
      (3 ≤ (terms k).length → badPairs (1 :: terms k) ≤ 1) := by
    intro k
    induction k with
    | zero => simp [terms]
    | succ k ih =>
      obtain ⟨hm1, hm2, hm3⟩ := hne _ ih
      refine ⟨List.forall_mem_cons.2 ⟨hm1, ih.1⟩, ih.2.1.cons hm2, fun h => ?_⟩
      rcases k with _ | _ | _ | k <;> simp [terms, hbp, h1, ite_le_one] at h hm3 ⊢ <;> omega
  rintro (_ | k) h
  · cases h
  · exact (hne _ (key k)).1
