import OMAReductions.R_oeis_a066426_R2_H1_R1_H2_R1

-- Reduction oeis-a066426.R2.H1.R1.H2.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A066426
-- Related work on Lehmer completions: https://github.com/anaxia-research/eLhmr
-- The split at 300 and the mod-three lemma used below are in the parent chain.
-- The prime-removal argument is adapted from our opposite-sign case, PR 373494.
-- For each proper prefix m the last prime is forced, with a defect >= 5.
-- Every prime l > 3 dividing the endpoint totient Q must satisfy
-- 40*l*l + 12*l <= Q, or l = 29 mod 64 and Q = 26*l*l + 14*l.
-- Both remaining tests depend only on m.

namespace OMA.R_oeis_a066426_R2_H1_R1_H2_R1_H2_R1

open Finset

/-- Exclude the shift 3 on a proper prefix with one forced completion. -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → 6 ≤ m.primeFactors.card → ¬ 2 ∣ m → ¬ 3 ∣ m →
    let h := 2*m.totient-m
    5 ≤ h → (¬ 3 ∣ h) → h ∣ m-1 →
    let q := (m-1)/h+1
    (∀ r ∈ m.primeFactors, r < q) → q.Prime → 128 ∣ h*q+1 →
    let Q := m.totient*(q-1)
    3 ∣ Q → (∀ l : ℕ, l.Prime → 3 < l → l ∣ Q →
      (l % 64 = 29 ∧ Q = 26*l*l+14*l) ∨ 40*l*l+12*l ≤ Q) →
      ¬ (Q-1).Prime

/-- Exclude the shift 15 on a proper prefix with one forced completion. -/
def H2 : Prop :=
  ∀ m : ℕ, Squarefree m → 6 ≤ m.primeFactors.card → ¬ 2 ∣ m → ¬ 3 ∣ m → ¬ 5 ∣ m →
    let h := 2*m.totient-m
    5 ≤ h → (¬ 3 ∣ h) → h ∣ m-1 →
    let q := (m-1)/h+1
    (∀ r ∈ m.primeFactors, r < q) → q.Prime → 128 ∣ h*q+1 →
    let Q := m.totient*(q-1)
    3 ∣ Q → (¬ 7 ∣ Q) → (∀ l : ℕ, l.Prime → 3 < l → l ∣ Q →
      (l % 64 = 29 ∧ Q = 26*l*l+14*l) ∨ 40*l*l+12*l ≤ Q) →
      ¬ (Q-7).Prime

lemma peel {n p : ℕ} (sq : Squarefree n) (hp : p ∈ n.primeFactors) :
    ∃ m : ℕ, n = m*p ∧ Squarefree m ∧ m.primeFactors = n.primeFactors.erase p ∧
      n.totient = m.totient * (p-1) := by
  have pr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨c,_,sm⟩ := Nat.squarefree_mul_iff.mp sq
  have hn : p ∉ m.primeFactors := fun h =>
    (pr.coprime_iff_not_dvd.mp c) (Nat.dvd_of_mem_primeFactors h)
  refine ⟨m, mul_comm _ _, sm, ?_, ?_⟩
  · rw [c.primeFactors_mul, pr.primeFactors, Finset.singleton_union, Finset.erase_insert hn]
  · rw [Nat.totient_mul c, Nat.totient_prime pr, mul_comm]

lemma gap_bound (m q T : ℕ) (hq : 5 ≤ q) (hm : 1 < m) (hne : q ≠ m)
    (ht : T % 3 = 0 ∨ T % 3 = 1) (e : 2*T*(q-1)+1 = m*q) :
    let h := 2*T-m
    5 ≤ h ∧ h*(q-1) = m-1 ∧ h*q+1 = 2*T ∧ ¬ 3 ∣ h := by
  intro h
  have step (x : ℕ) : x*(q-1)+x = x*q := by
    rw [← Nat.mul_succ, show (q-1).succ = q by omega]
  have hmT : m < 2*T := by
    by_contra hn
    have hmul := Nat.mul_le_mul_right (q-1) (show 2*T ≤ m by omega)
    have := step m
    omega
  have splitT : 2*T = m+h := by unfold h; omega
  have hqT : h*q+1 = 2*T := by
    have hmul : 2*T*q = m*q+h*q := by rw [splitT, Nat.add_mul]
    have := step (2*T)
    omega
  have hg : h*(q-1) = m-1 := by
    have := step h
    omega
  have hc : ¬ 3 ∣ h := by
    intro hd
    have : 3 ∣ h*q := hd.mul_right q
    omega
  have ho : ¬ 2 ∣ h := by
    intro hd
    have : 2 ∣ h*q := hd.mul_right q
    omega
  have hu : h ≠ 1 := by
    intro he
    rw [he, one_mul] at hg
    omega
  exact ⟨by omega, hg, hqT, hc⟩

lemma two_power {m : ℕ} (sq : Squarefree m) (hm : ¬ 2 ∣ m)
    (hc : 6 ≤ m.primeFactors.card) : 128 ∣ 2*m.totient := by
  have hh : 64 ∣ m.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
    have a : (∏ _p ∈ m.primeFactors, (2:ℕ)) ∣ ∏ p ∈ m.primeFactors, (p-1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp2 : ¬ 2 ∣ p := fun d => hm (d.trans (Nat.dvd_of_mem_primeFactors hp))
      omega
    rw [Finset.prod_const] at a
    exact (show 2^6 ∣ 2^m.primeFactors.card from pow_dvd_pow 2 hc).trans a
  omega

-- All the displayed restrictions apply after deleting any one prime.
lemma remove_one {o q : ℕ} (sq : Squarefree o) (hc : 7 ≤ o.primeFactors.card)
    (h3 : o % 3 = 1) (he : 2 * o.totient + 1 = o) (hq : q ∈ o.primeFactors) :
    ∃ m : ℕ, o=m*q ∧ Squarefree m ∧ m.primeFactors=o.primeFactors.erase q ∧
      6 ≤ m.primeFactors.card ∧ 1 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧
      o.totient=m.totient*(q-1) ∧
      let h := 2*m.totient-m
      5 ≤ h ∧ h*(q-1)=m-1 ∧ h*q+1=2*m.totient ∧ ¬ 3 ∣ h ∧ 128 ∣ h*q+1 := by
  obtain ⟨m,eo,sm,em,et⟩ := peel sq hq
  have dm : m ∣ o := by rw [eo]; exact dvd_mul_right _ _
  have dq := Nat.dvd_of_mem_primeFactors hq
  have n2 : ¬ 2 ∣ o := by omega
  have n3 : ¬ 3 ∣ o := by omega
  have m2 : ¬ 2 ∣ m := fun e => n2 (e.trans dm)
  have m3 : ¬ 3 ∣ m := fun e => n3 (e.trans dm)
  have cc : 6 ≤ m.primeFactors.card := by rw [em,card_erase_of_mem hq]; omega
  have hm : 1 < m := by
    have hm0 := sm.ne_zero
    by_contra! h
    have : m = 1 := by omega
    simp [this] at cc
  have pr := Nat.prime_of_mem_primeFactors hq
  have hq5 : 5 ≤ q := by
    have := pr.two_le
    have q2 : ¬ 2 ∣ q := fun e => n2 (e.trans dq)
    have q3 : ¬ 3 ∣ q := fun e => n3 (e.trans dq)
    omega
  have hne : q ≠ m := by
    intro e
    have hh : q ∈ m.primeFactors := by rw [← e, pr.primeFactors]; simp
    rw [em] at hh
    exact (notMem_erase _ _) hh
  have g : 2*m.totient*(q-1)+1=m*q := by rw [mul_assoc, ← et, he, eo]
  obtain ⟨a,b,c,d⟩ := gap_bound m q m.totient hq5 hm hne
    (OMA.R_oeis_a066426_R2_H1_R1.squarefree_totient_mod_three sm m3) g
  exact ⟨m,eo,sm,em,cc,hm,m2,m3,et,a,b,c,d,by rw [c]; exact two_power sm m2 cc⟩

lemma tight {q m h : ℕ} (hq : q % 3 = 2) (hq4 : q % 4 = 3)
    (hm : (m*q)%3 = 1) (hh : 5 ≤ h) (e : h*(q-1) = m-1)
    (he : 4 ∣ h*q+1) : h = 13 ∨ 25 ≤ h := by
  rw [Nat.mul_mod, hq] at hm
  have hm3 : m % 3 = 2 := by omega
  have hq3 : (q-1) % 3 = 1 := by omega
  have hh3 : h % 3 = 1 := by
    have t : (m-1) % 3 = 1 := by omega
    rw [← e, Nat.mul_mod, hq3, Nat.mul_one, Nat.mod_mod] at t
    exact t
  have t : (h*q) % 4 = 3 := by omega
  rw [Nat.mul_mod, hq4] at t
  have hh4 : h % 4 = 1 := by omega
  by_cases hn : 25 ≤ h
  · exact Or.inr hn
  have hs : h / 4 = 1 ∨ h / 4 = 2 ∨ h / 4 = 3 ∨ h / 4 = 4 ∨ h / 4 = 5 := by omega
  rcases hs with hs | hs | hs | hs | hs <;> omega

-- A large prime divisor of q-1 occurs with at least the factor 2.
-- The critical case q=2*l+1 forces the defect into 1 mod 12.
lemma factor_bound {o q l : ℕ} (sq : Squarefree o) (hc : 7 ≤ o.primeFactors.card)
    (h3 : o % 3 = 1) (he : 2 * o.totient + 1 = o) (hq : q ∈ o.primeFactors)
    (hl : l.Prime) (hl3 : 3 < l) (hd : l ∣ q-1) :
    (l % 64 = 29 ∧ o.totient = 26*l*l+14*l) ∨ 40*l*l+12*l ≤ o.totient := by
  obtain ⟨m,eo,_,_,_,_,_,_,et,hh,eg,et',_,hp⟩ := remove_one sq hc h3 he hq
  let h := 2*m.totient-m
  have pq := Nat.prime_of_mem_primeFactors hq
  have hq1 := pq.one_lt
  have q2 : ¬ 2 ∣ q := by
    intro ht
    have := ht.trans (Nat.dvd_of_mem_primeFactors hq)
    omega
  have q3 : ¬ 3 ∣ q := by
    intro ht
    have := ht.trans (Nat.dvd_of_mem_primeFactors hq)
    omega
  have co : Nat.Coprime 2 l :=
    (Nat.coprime_primes Nat.prime_two hl).mpr (by omega)
  have d2 : 2*l ∣ q-1 := co.mul_dvd_of_dvd_of_dvd (by omega) hd
  have hcases : q = 2*l+1 ∨ 4*l ≤ q-1 := by
    obtain ⟨k,hk⟩ := d2
    by_cases h1 : k ≤ 1
    · rcases (show k=0 ∨ k=1 by omega) with rfl | rfl <;> simp at hk <;> omega
    · have h2 := Nat.mul_le_mul_left (2*l) (show 2 ≤ k by omega)
      omega
  have id : (h*q+1)*(q-1) = 2*o.totient := by
    rw [et', mul_assoc, ← et]
  rcases hcases with hq' | hq'
  · have hl2 : ¬ 2 ∣ l := Nat.prime_two.coprime_iff_not_dvd.mp co
    have hl' : ¬ 3 ∣ l := by
      intro a
      rcases (Nat.dvd_prime hl).mp a with a | a <;> omega
    have hsplit : h = 13 ∨ 25 ≤ h := tight (q:=q) (m:=m) (h:=h) (by omega) (by omega)
      (by rw [← eo]; exact h3) hh eg ((show 4 ∣ 128 from ⟨32,rfl⟩).trans hp)
    rcases hsplit with e | e
    · left
      have hd' : 128 ∣ 13*(2*l+1)+1 := by
        rw [← hq', ← e]
        exact hp
      have h64 : 64 ∣ l+35 := by
        obtain ⟨k,hk⟩ := hd'
        exact ⟨5*k-l,by omega⟩
      have eq : 2*o.totient = 2*(26*l*l+14*l) := by
        rw [← id,e,hq',Nat.add_sub_cancel]
        ring
      exact ⟨by omega,by omega⟩
    · right
      have low : 2*(40*l*l+12*l) ≤ (h*q+1)*(q-1) := by
        calc
          _ ≤ (25*(2*l+1)+1)*(2*l) := by nlinarith
          _ ≤ _ := Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.mul_le_mul e hq'.ge) _) (by omega)
      rw [id] at low
      omega
  · right
    have low : 2*(40*l*l+12*l) ≤ (h*q+1)*(q-1) := by
      calc
        _ = (5*(4*l+1)+1)*(4*l) := by ring
        _ ≤ _ := Nat.mul_le_mul
          (Nat.add_le_add_right (Nat.mul_le_mul hh (show 4*l+1 ≤ q by omega)) _) hq'
    rw [id] at low
    omega

lemma smooth {o : ℕ} (sq : Squarefree o) (hc : 7 ≤ o.primeFactors.card)
    (h3 : o % 3 = 1) (he : 2 * o.totient + 1 = o) :
    ∀ l : ℕ, l.Prime → 3 < l → l ∣ o.totient → (l % 64 = 29 ∧ o.totient = 26*l*l+14*l) ∨ 40*l*l+12*l ≤ o.totient := by
  intro l hl hl3 hd
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul,
    hl.prime.dvd_finsetProd_iff (fun q : ℕ => q - 1)] at hd
  obtain ⟨q, hq, hdiv⟩ := hd
  exact factor_bound sq hc h3 he hq hl hl3 hdiv

theorem main : H1 → H2 → OMA.R_oeis_a066426_R2_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ o ho sq _ h3 ht hc hs he
  have hl := smooth sq hc h3 he
  have hne : o.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := o.primeFactors.max' hne
  have hq : q ∈ o.primeFactors := Finset.max'_mem _ hne
  have pr := Nat.prime_of_mem_primeFactors hq
  obtain ⟨m,eo,sm,em,cc,_,m2,m3,et,hh,eg,_,hn,hp⟩ := remove_one sq hc h3 he hq
  have lt : ∀ r ∈ m.primeFactors, r < q := by
    intro r hr
    rw [em] at hr
    exact Finset.lt_max'_of_mem_erase_max' _ hne hr
  let h := 2*m.totient-m
  have hd : h ∣ m-1 := ⟨q-1,eg.symm⟩
  have eq : (m-1)/h+1 = q := by
    rw [← eg,Nat.mul_div_cancel_left _ (show 0<h by omega)]
    have := pr.one_lt
    omega
  rcases hs with hs | hs
  · have step := h₁ m sm cc m2 m3 hh hn hd
    dsimp only at step
    rw [eq,← et] at step
    apply step lt pr hp ht hl
    rwa [show o.totient-1=(o-3)/2 by omega]
  · have m5 : ¬ 5 ∣ m := by
      intro hd
      have do' : 5 ∣ o := by rw [eo]; exact dvd_mul_of_dvd_left hd _
      have d : 5 ∣ (o-15)/2 := by omega
      rcases (Nat.dvd_prime hs).mp d with d | d <;> omega
    have h7 : ¬ 7 ∣ o.totient := by
      intro hd
      have d : 7 ∣ (o-15)/2 := by omega
      rcases (Nat.dvd_prime hs).mp d with d | d <;> omega
    have step := h₂ m sm cc m2 m3 m5 hh hn hd
    dsimp only at step
    rw [eq,← et] at step
    apply step lt pr hp ht h7 hl
    rwa [show o.totient-7=(o-15)/2 by omega]

end OMA.R_oeis_a066426_R2_H1_R1_H2_R1_H2_R1
