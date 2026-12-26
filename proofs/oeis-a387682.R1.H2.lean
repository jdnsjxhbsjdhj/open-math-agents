import OMAReductions.R_oeis_a387682_R1

-- Step oeis-a387682.R1.H2: hypothesis H2 of reduction oeis-a387682.R1
-- Credit: @survexman
-- H2 := Set.InjOn a {n : ℕ | 1 ≤ n}
-- Proof: every greedy set is nonempty ((sum+1)*u*v, resp. a prime above the sum), so each new
-- term is positive and unused; the term lists stay duplicate-free and extend each other.

namespace OMA.P_oeis_a387682_R1_H2

open OMA.S_oeis_a387682

def Inv (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧ 1 ∈ l ∧ 2 ≤ l.getD 0 0 ∧ 2 ≤ l.getD 1 0

lemma le_sum {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum :=
  List.le_sum_of_mem h

lemma next_spec (l : List ℕ) (h : Inv l) : 0 < next l ∧ next l ∉ l := by
  obtain ⟨_, hpos, _, h0, h1⟩ := h
  set u := l.getD 0 0 with hu
  set v := l.getD 1 0 with hv
  unfold next
  rw [← hu, ← hv]
  split_ifs with hlt
  · have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m u ∧ 1 < Nat.gcd m v} : Set ℕ).Nonempty := by
      refine ⟨(l.sum + 1) * (u * v), ?_, ?_, ?_, ?_⟩
      · positivity
      · intro hm
        have := le_sum hm
        have : l.sum + 1 ≤ (l.sum + 1) * (u * v) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
        omega
      · rw [Nat.gcd_eq_right ((dvd_mul_right u v).mul_left _)]; omega
      · rw [Nat.gcd_eq_right ((dvd_mul_left v u).mul_left _)]; omega
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1⟩
  · have hne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m u = 1 ∧ Nat.gcd m v = 1} : Set ℕ).Nonempty := by
      obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (l.sum + u + v + 1)
      have cop : ∀ w, 0 < w → w < p → Nat.gcd p w = 1 := by
        intro w hw hwp
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr
          (fun hd => by have := Nat.le_of_dvd hw hd; omega)
      refine ⟨p, hp.pos, ?_, cop u (by omega) (by omega), cop v (by omega) (by omega)⟩
      intro hm
      have := le_sum hm
      omega
    have hm := Nat.sInf_mem hne
    exact ⟨hm.1, hm.2.1⟩

lemma inv_terms : ∀ k, Inv (terms k) ∧ (terms k).length = k + 3 := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩
  | succ k ih =>
    obtain ⟨hI, hlen⟩ := ih
    obtain ⟨hp, hn⟩ := next_spec _ hI
    obtain ⟨hnd, hpos, h1, h0, _⟩ := hI
    rw [terms]
    refine ⟨⟨List.nodup_cons.2 ⟨hn, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact hpos x hx
    · show 2 ≤ next (terms k)
      have : next (terms k) ≠ 1 := fun h => hn (h ▸ h1)
      omega
    · exact h0
    · simp [hlen]

lemma rev_prefix (n : ℕ) : ∀ d, ∃ t, (terms (n + d)).reverse = (terms n).reverse ++ t := by
  intro d
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [next (terms (n + d))], ?_⟩
    rw [show n + (d + 1) = (n + d) + 1 by omega, terms, List.reverse_cons, ht,
      List.append_assoc]

lemma a_eq (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    a n = (terms m).reverse[n - 1]'(by
      rw [List.length_reverse, (inv_terms m).2]; omega) := by
  obtain ⟨t, ht⟩ := rev_prefix n (m - n)
  rw [show n + (m - n) = m by omega] at ht
  have hl : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, (inv_terms n).2]; omega
  unfold a
  rw [if_neg (by omega), List.getD_eq_getElem _ _ hl]
  simp only [ht]
  rw [List.getElem_append_left hl]

end OMA.P_oeis_a387682_R1_H2

open OMA.S_oeis_a387682 OMA.P_oeis_a387682_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a387682_R1.H2 := by
  unfold OMA.R_oeis_a387682_R1.H2
  have key : ∀ n m, 1 ≤ n → n ≤ m → a n = a m → n = m := by
    intro n m hn hnm h
    rw [a_eq n m hn hnm, a_eq m m (by omega) le_rfl] at h
    have hnd : (terms m).reverse.Nodup := List.nodup_reverse.2 (inv_terms m).1.1
    have := (List.Nodup.getElem_inj_iff hnd).1 h
    omega
  intro n hn m hm h
  rcases le_total n m with hnm | hmn
  · exact key n m hn hnm h
  · exact (key m n hm hmn h.symm).symm
