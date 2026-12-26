import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1_H2_R1

/-- A finite one-shift or two-shift check. Zero denotes an omitted summand. -/
def H1 : Prop :=
  ∀ n : Fin 1024, Odd n.val → 1 < n.val →
    ∃ i j : Fin 10, Nat.Prime (n.val - (if i.val = 0 then 0 else 2^i.val) -
      (if j.val = 0 then 0 else 2^j.val))

/-- Sieve only up to the cube root of the input. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1024 ≤ n → (∀ p ∈ ([3,5,7,13,17,19] : List ℕ), ¬p∣n) →
    ∃ (r : ℕ) (m : Multiset ℕ), m.card ≤ 2 ∧ r + (m.map (2 ^ ·)).sum = n ∧
      n < r.minFac ^ 3 ∧ 1 < r

/-- Escape a balanced semiprime by raising the sieve level past its smaller factor.
The new remainder is allowed to be composite. -/
def H3 : Prop :=
  ∀ (p q : ℕ) (m : Multiset ℕ), p.Prime → q.Prime → p ≤ q → m.card ≤ 2 →
    let n := p*q + (m.map (2 ^ ·)).sum
    Odd n → 1024 ≤ n → (∀ d ∈ ([3,5,7,13,17,19] : List ℕ), ¬d∣n) →
    n < p^3 →
    ∃ (s : ℕ) (t : Multiset ℕ), t.card ≤ 2 ∧ s + (t.map (2 ^ ·)).sum = n ∧
      p < s.minFac ∧ 1 < s

theorem main : H1 → H2 → H3 → OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H2 := by
  intro small sieve improve n hn low good
  by_cases h : n < 1024
  · obtain ⟨i,j,hp⟩ := small ⟨n,h⟩ hn low
    let term := fun a : ℕ => if a = 0 then 0 else 2^a
    change Nat.Prime (n - term i.val - term j.val) at hp
    have encode (a : ℕ) : ∃ m : Multiset ℕ, m.card ≤ 1 ∧ (m.map (2 ^ ·)).sum = term a := by
      by_cases ha : a = 0
      · exact ⟨0, by simp, by simp [term, ha]⟩
      · exact ⟨{a}, by simp, by simp [term, ha]⟩
    obtain ⟨u,hu,eu⟩ := encode i.val
    obtain ⟨v,hv,ev⟩ := encode j.val
    refine ⟨_,u+v,hp,by rw [Multiset.card_add]; omega,?_⟩
    rw [Multiset.map_add, Multiset.sum_add, eu, ev]
    have := hp.two_le
    omega
  have big := Nat.le_of_not_gt h
  obtain ⟨r,m,hm,he,hr,hr1⟩ := sieve n hn big good
  classical
  let S := (Finset.range (n+1)).filter (fun x => 1 < x ∧
    ∃ t : Multiset ℕ, t.card ≤ 2 ∧ x + (t.map (2 ^ ·)).sum = n)
  have mem (x : ℕ) (t : Multiset ℕ) (ht : t.card ≤ 2)
      (eq : x + (t.map (2 ^ ·)).sum = n) (hx : 1 < x) : x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hx,t,ht,eq⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S Nat.minFac ⟨r,mem r m hm he hr1⟩
  obtain ⟨hx1,t,ht,eq⟩ := (Finset.mem_filter.mp hx).2
  by_cases prime : x.Prime
  · exact ⟨x,t,prime,ht,eq⟩
  have cube : n < x.minFac ^ 3 :=
    hr.trans_le (Nat.pow_le_pow_left (hmax r (mem r m hm he hr1)) 3)
  have pp := Nat.minFac_prime (show x ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  have q1 : 1 < q := by
    have := (Nat.not_prime_iff_minFac_lt hx1).mp prime
    by_contra! bad
    have := Nat.mul_le_mul_left x.minFac bad
    omega
  have pq := Nat.minFac_le_of_dvd q1 (show q ∣ x from ⟨x.minFac, hq.trans (Nat.mul_comm _ _)⟩)
  have qp : q.Prime := by
    by_contra bad
    have le := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      (dvd_trans (Nat.minFac_dvd q) (show q ∣ x from ⟨x.minFac, hq.trans (Nat.mul_comm _ _)⟩))
    have sqle := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) bad)
    have bound := Nat.mul_le_mul_left x.minFac sqle
    rw [← hq, ← pow_succ'] at bound
    exact cube.not_ge (bound.trans (show x ≤ n by omega))
  have step := improve x.minFac q t pp qp pq ht
  dsimp only at step
  rw [← hq, eq] at step
  obtain ⟨s,u,hu,es,gt,hs⟩ := step hn big good cube
  exact False.elim (gt.not_ge (hmax s (mem s u hu es hs)))

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1_H2_R1
