import OMAReductions.R_oeis_a236968_R1

/-!
Prime patterns for A236968(i). Restrict the second summand to d*p.
The base systems have d=2 for odd n and d=3 for even n.
Every prime admits a local witness in {1,2,3,4}. Backup systems
and three certified exceptions account for small failures of the base
patterns. Local admissibility alone does not prove a prime tuple exists.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a236968_R1_H2_R2

open Finset

/-- Odd n. Use m=2p or m=4p. The respective last forms are
n-1-p and n-2-2p. -/
def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n%2 = 1 → n ≠ 3927 →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ ¬ l ∣ t ∧
      ¬ (12*t ≡ 6*n-1 [MOD l]) ∧ ¬ (12*t ≡ 6*n+1 [MOD l]) ∧
      ¬ (t ≡ n-1 [MOD l])) →
    ∃ d p : ℕ, (d = 2 ∨ d = 4) ∧ p.Prime ∧ ¬ p ∣ d ∧ d*p < n ∧
      (6*(n-d*p)-1).Prime ∧ (6*(n-d*p)+1).Prime ∧ (n - (d/2)*(p+1)).Prime

/-- Even n. The Goldbach condition p + (n+1-d-p) = n+1-d
is coupled to two further affine forms, with d in {3,5,7}. -/
def H2 : Prop :=
  ∀ n : ℕ, 1001 < n → n%2 = 0 → n ≠ 1114 → n ≠ 2568 →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ ¬ l ∣ t ∧
      ¬ (18*t ≡ 6*n-1 [MOD l]) ∧ ¬ (18*t ≡ 6*n+1 [MOD l]) ∧
      ¬ (t ≡ n-2 [MOD l])) →
    ∃ d p : ℕ, (d = 3 ∨ d = 5 ∨ d = 7) ∧ p.Prime ∧ ¬ p ∣ d ∧ d*p < n ∧
      (6*(n-d*p)-1).Prime ∧ (6*(n-d*p)+1).Prime ∧ (n+1-d-p).Prime

/-- For a unit slope at most one test value hits any given residue. -/
theorem oneBad {l a : ℕ} (hl : 5 ≤ l) (ha : Nat.Coprime l a) (b : ℕ) :
    ((Icc 1 4).filter (fun t : ℕ => a*t ≡ b [MOD l])).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hy,h'⟩ := mem_filter.mp hy
  have eq := (h.trans h'.symm).cancel_left_of_coprime ha
  exact eq.eq_of_lt_of_lt ((mem_Icc.mp hx).2.trans_lt (show 4 < l from hl)) ((mem_Icc.mp hy).2.trans_lt (show 4 < l from hl))

theorem avoid {l a : ℕ} (hl : 5 ≤ l) (ha : Nat.Coprime l a) (b c e : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ ¬ l ∣ t ∧
      ¬ (a*t ≡ b [MOD l]) ∧ ¬ (a*t ≡ c [MOD l]) ∧ ¬ (t ≡ e [MOD l]) := by
  let T : Finset ℕ := Icc 1 4
  let B := T.filter fun t => a*t ≡ b [MOD l]
  let C := T.filter fun t => a*t ≡ c [MOD l]
  let E := T.filter fun t => 1*t ≡ e [MOD l]
  have small : (B ∪ C ∪ E).card < T.card := by
    have hb : B.card ≤ 1 := oneBad hl ha b
    have hc : C.card ≤ 1 := oneBad hl ha c
    have he : E.card ≤ 1 := oneBad hl (Nat.coprime_one_right l) e
    have h := card_union_le B C
    have h' := card_union_le (B ∪ C) E
    have ht : T.card = 4 := by decide
    omega
  obtain ⟨t,ht,no⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  simp only [mem_union, B, C, E, mem_filter, ht, true_and, one_mul, not_or] at no
  exact ⟨t,lo,hi,fun d => by have := Nat.le_of_dvd lo d; omega,no.1.1,no.1.2,no.2⟩

theorem localForms (n a e : ℕ) (ha : a = 12 ∨ a = 18) (he : e%2 = 0) (hn : 1001 < n)
    (l : ℕ) (hl : l.Prime) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ ¬ l ∣ t ∧
      ¬ (a*t ≡ 6*n-1 [MOD l]) ∧ ¬ (a*t ≡ 6*n+1 [MOD l]) ∧ ¬ (t ≡ e [MOD l]) := by
  by_cases big : 5 ≤ l
  · have co : Nat.Coprime l a := by
      rw [hl.coprime_iff_not_dvd]
      intro h
      have h2 : ¬ l ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
      have h3 : ¬ l ∣ 3 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
      rcases ha with h12 | h18
      · rw [show a = 2*2*3 by omega, hl.dvd_mul, hl.dvd_mul] at h
        tauto
      · rw [show a = 2*3*3 by omega, hl.dvd_mul, hl.dvd_mul] at h
        tauto
    exact avoid big co _ _ _
  have cases : l = 2 ∨ l = 3 := by
    have := hl.two_le
    interval_cases l <;> first | omega | exact False.elim ((by decide : ¬ Nat.Prime 4) hl)
  rcases cases with rfl | rfl
  · refine ⟨1, by decide, by decide, by decide, ?_⟩
    unfold Nat.ModEq
    omega
  · by_cases h : 1%3 = e%3
    · refine ⟨2, by decide, by decide, by decide, ?_⟩
      unfold Nat.ModEq
      rcases ha with rfl | rfl <;> omega
    · refine ⟨1, by decide, by decide, by decide, ?_⟩
      unfold Nat.ModEq
      omega

theorem transfer (n d p v : ℕ) (hd : 0 < d) (hp : p.Prime) (cop : ¬ p ∣ d)
    (small : d*p < n) (minus : (6*(n-d*p)-1).Prime) (plus : (6*(n-d*p)+1).Prime)
    (tot : Nat.totient d = v) (last : (n-d*p+v*(p-1)).Prime) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=n ∧
      (6*k-1).Prime ∧ (6*k+1).Prime ∧ (k+m.totient).Prime := by
  refine ⟨n-d*p,d*p,by omega,Nat.mul_pos hd hp.pos,by omega,minus,plus,?_⟩
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr cop).symm, tot, Nat.totient_prime hp]
  exact last

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a236968_R1.H2 := by
  intro odd_case even_case n _ hn
  by_cases h : n = 3927
  · subst n
    apply transfer 3927 8 163 4 <;> first | (norm_num; done) | decide
  by_cases h' : n = 1114
  · subst n
    apply transfer 1114 11 71 10 <;> first | (norm_num; done) | decide
  by_cases h'' : n = 2568
  · subst n
    apply transfer 2568 11 181 10 <;> first | (norm_num; done) | decide
  by_cases parity : n%2 = 1
  · obtain ⟨d,p,hd,hp,cop,small,minus,plus,last⟩ :=
      odd_case n hn parity h (localForms n 12 (n-1) (by decide) (by omega) hn)
    have := hp.two_le
    apply transfer n d p (d/2) (by omega) hp cop small minus plus
    · rcases hd with rfl | rfl <;> decide
    · rw [show n-d*p+d/2*(p-1) = n-d/2*(p+1) by
        rcases hd with rfl | rfl <;> norm_num <;> omega]
      exact last
  · obtain ⟨d,p,hd,hp,cop,small,minus,plus,last⟩ :=
      even_case n hn (by omega) h' h'' (localForms n 18 (n-2) (by decide) (by omega) hn)
    have := hp.two_le
    apply transfer n d p (d-1) (by omega) hp cop small minus plus
    · exact Nat.totient_prime (by rcases hd with rfl | rfl | rfl <;> decide)
    · rw [show n-d*p+(d-1)*(p-1) = n+1-d-p by
        rcases hd with rfl | rfl | rfl <;> norm_num <;> omega]
      exact last

end OMA.R_oeis_a236968_R1_H2_R2
