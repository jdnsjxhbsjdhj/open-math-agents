import OMAReductions.R_oeis_a297475_R1_H1_R1

/-!
The upstream reduction by ordinarybob and contributors bounds a fiber by its
odd endpoint and twice that endpoint. Replacing a prime p=1+2^j occurring
exactly once by 3*2^j would exceed the upper endpoint if 3 were absent.
Consequently every prime-power contribution to the endpoint's totient has an
odd prime factor. Euler's product then supplies the two-point bound.
-/
namespace RushOddFactors
open OMA.S_oeis_a297475 OMA.R_oeis_a297475_R1_H1_R1 Finset

private abbrev ThreeOdd (k : ℕ) : Prop :=
  (∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧ a*b*c ∣ k)

private theorem no_replacement {k u p b j : ℕ} (hk : InSeq k)
    (hu : u = sInf (S k)) (hp : p.Prime) (hp3 : 3 < p) (hub : u = p*b)
    (hpb : ¬p ∣ b) (h3 : ¬3 ∣ u) (hj : p-1 = 2^j) : False := by
  obtain ⟨hm,ho,hmax,_⟩ := Rush.endpoints hk
  rw [← hu] at hm ho hmax
  have hb : 0 < b := by exact Nat.pos_of_mul_pos_left (hub ▸ hm.1)
  have nod2 : ¬2 ∣ b := fun h => ho.not_two_dvd_nat (hub ▸ dvd_mul_of_dvd_right h p)
  have nod3 : ¬3 ∣ b := fun h => h3 (hub ▸ dvd_mul_of_dvd_right h p)
  have posj : 0 < j := by
    cases j with
    | zero => simp only [pow_zero] at hj; omega
    | succ j => omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posj)
  have phi : (3*2^(i+1)*b).totient = k := by
    rw [Nat.totient_mul (((Nat.prime_three.coprime_iff_not_dvd.mpr nod3).mul_left
      ((Nat.prime_two.coprime_iff_not_dvd.mpr nod2).pow_left _)))]
    rw [Nat.totient_mul ((show Nat.Coprime 3 2 by decide).pow_right _),
      Nat.totient_prime_pow_succ Nat.prime_two]
    have h := hm.2
    rw [hub, Nat.totient_mul_of_prime_of_not_dvd hp hpb, hj] at h
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, show Nat.totient 3=2 by decide] using h
  have mem : 3*2^(i+1)*b ∈ S k := ⟨by positivity,phi⟩
  have le := le_csSup (Rush.finite_fiber k).bddAbove mem
  rw [hmax,hub,← hj] at le
  have hp' : p-1+1=p := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right (show 2*p < 3*(p-1) by omega) hb]

private abbrev contribution (u p : ℕ) := p^(u.factorization p-1)*(p-1)

private theorem odd_contribution {k u p : ℕ} (hk : InSeq k) (hu : u = sInf (S k))
    (h3 : ¬3 ∣ u) (hmem : p ∈ u.primeFactors) :
    ∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ contribution u p := by
  obtain ⟨hm,ho,_,_⟩ := Rush.endpoints hk
  rw [← hu] at hm ho
  obtain ⟨hp,hdiv,hn⟩ := Nat.mem_primeFactors.mp hmem
  have ne2 : p ≠ 2 := fun eq => ho.not_two_dvd_nat (eq ▸ hdiv)
  have ne3 : p ≠ 3 := fun eq => h3 (eq ▸ hdiv)
  have gt : 3 < p := by have := hp.two_le; omega
  have posv := hp.factorization_pos_of_dvd hn hdiv
  by_cases repeated : 2 ≤ u.factorization p
  · exact ⟨p,hp,hp.odd_of_ne_two ne2,dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _⟩
  by_contra! no
  have unique : ∀ {l : ℕ}, l.Prime → l ∣ p-1 → l=2 := by
    intro l prime divides
    by_contra ne
    exact no l prime (prime.odd_of_ne_two ne) (dvd_mul_of_dvd_right divides _)
  have hj := Nat.eq_prime_pow_of_unique_prime_dvd (show p-1 ≠ 0 by omega) unique
  obtain ⟨b,hb⟩ := hdiv
  have clean : ¬p ∣ b := by
    intro hh
    have hs : p^2 ∣ u := by rw [hb,pow_two]; exact Nat.mul_dvd_mul_left p hh
    exact repeated ((hp.pow_dvd_iff_le_factorization hn).mp hs)
  exact no_replacement hk hu hp gt hb clean h3 hj

private theorem thin_support {k u : ℕ} (hk : InSeq k) (hu : u = sInf (S k))
    (h3 : ¬3 ∣ u) (thin : ¬ThreeOdd k) : u.primeFactors.card ≤ 2 := by
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨a,ha,oa,da⟩ := odd_contribution hk hu h3 hp
  obtain ⟨b,hb,ob,db⟩ := odd_contribution hk hu h3 hq
  obtain ⟨c,hc,oc,dc⟩ := odd_contribution hk hu h3 hr
  apply thin
  refine ⟨a,b,c,ha,hb,hc,oa,ob,oc,?_⟩
  have hm := (Rush.endpoints hk).1
  rw [← hu] at hm
  have all : k = ∏ x ∈ u.primeFactors, contribution u x :=
    hm.2.symm.trans (Nat.totient_eq_prod_factorization hm.1.ne')
  rw [all]
  have sub : ({p,q,r} : Finset ℕ) ⊆ u.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have D := Finset.prod_dvd_prod_of_subset {p,q,r} u.primeFactors (contribution u) sub
  simp [pq,pr,qr] at D
  exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul da db) dc).trans (by simpa [mul_assoc] using D)

private theorem two_density {u : ℕ} (ho : Odd u) (h3 : ¬3 ∣ u)
    (thin : u.primeFactors.card ≤ 2) : 2*u < 3*u.totient := by
  have pos : 0 < u := by rw [Nat.odd_iff] at ho; omega
  have least {p : ℕ} (h : p ∈ u.primeFactors) : 5 ≤ p ∧ Odd p := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    have n2 : p ≠ 2 := fun eq => ho.not_two_dvd_nat (eq ▸ hd)
    have n3 : p ≠ 3 := fun eq => h3 (eq ▸ hd)
    have odd := hp.odd_of_ne_two n2
    exact ⟨by have := hp.two_le; rw [Nat.odd_iff] at odd; omega,odd⟩
  have pair {a b : ℕ} (ha : 5 ≤ a) (hb : 7 ≤ b) : 2*(a*b) < 3*((a-1)*(b-1)) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [show ∀ x : ℕ, 5+x-1=4+x by omega,show ∀ y : ℕ, 7+y-1=6+y by omega]
    nlinarith
  have bound : 2 * (∏ p ∈ u.primeFactors, p) < 3 * ∏ p ∈ u.primeFactors, (p-1) := by
    rcases (show u.primeFactors.card=0 ∨ u.primeFactors.card=1 ∨ u.primeFactors.card=2 by omega) with h|h|h
    · simp [Finset.card_eq_zero.mp h]
    · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h
      have ⟨lp,_⟩ := least (p:=p) (by simp [hp])
      simp [hp]; omega
    · obtain ⟨p,q,ne,s⟩ := Finset.card_eq_two.mp h
      have ⟨lp,op⟩ := least (p:=p) (by simp [s])
      have ⟨lq,oq⟩ := least (p:=q) (by simp [s])
      simp only [s,Finset.prod_pair ne]
      rw [Nat.odd_iff] at op oq
      by_cases c : p<q
      · exact pair lp (by omega)
      · simpa [mul_comm] using pair lq (show 7 ≤ p by omega)
  have formula := Nat.totient_mul_prod_primeFactors u
  by_contra! fail
  have B := Nat.mul_le_mul_right (∏ p ∈ u.primeFactors,p) fail
  nlinarith [Nat.mul_lt_mul_of_pos_left bound pos]
end RushOddFactors

theorem OMA.solution : OMA.R_oeis_a297475_R1_H1_R1.H1 := by
  intro k hk missing thin
  have h := RushOddFactors.thin_support hk rfl missing thin
  have bound := RushOddFactors.two_density (Rush.endpoints hk).2.1 missing h
  rw [(Rush.endpoints hk).1.2] at bound
  exact Rush.two_below_threshold hk bound
