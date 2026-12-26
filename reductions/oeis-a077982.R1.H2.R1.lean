import OMAReductions.R_oeis_a077982_R1
import Mathlib

/-!
# Economy of parts at two adjacent integers
Credit: @Zihanbubu. Source: https://oeis.org/A077982.
Statement by @Dugongue, parent by @eltociear.

Only test the binary Goldbach condition at even m when m+1 is
composite and neither m nor m+1 is a product of two primes.
For the other inputs the adjacent product supplies a single cheap
part, possibly with a unit part added. Equal primes are allowed:
H1 is submultiplicativity without a coprimality requirement.
-/

namespace OMA.R_oeis_a077982_R1_H2_R1
open Filter Finset OMA.S_oeis_a077982
open scoped Topology

def H1 : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v →
    (u*v).divisors.card ≤ u.divisors.card * v.divisors.card

def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ¬ (m+1).Prime →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p*q = m ∨ p*q = m+1)) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = m

theorem main : H1 → H2 → OMA.R_oeis_a077982_R1.H2 := by
  intro mul cover n odd
  have bound (s : Multiset ℕ) (pos : ∀ i ∈ s, 0 < i) (eq : s.sum = n)
      (cost : (s.map (fun k => k.divisors.card)).sum ≤ 5) : a n ≤ 5 := by
    let P : Nat.Partition n := ⟨s,fun {i} hi => pos i hi,eq⟩
    apply le_trans _ cost
    apply Nat.sInf_le
    exact ⟨P,rfl⟩
  have two (p : ℕ) (hp : p.Prime) : p.divisors.card = 2 := by
    rw [hp.divisors, card_pair hp.ne_one.symm]
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 1 := ⟨n-1,by rcases odd with ⟨k,h⟩; omega⟩
  have ev : Even m := by
    rcases odd with ⟨k,h⟩
    exact ⟨k,by omega⟩
  by_cases pr : (m+1).Prime
  · exact bound {m+1} (by simp) (by simp) (by simp [two _ pr])
  by_cases prod : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p*q = m ∨ p*q = m+1)
  · obtain ⟨p,q,hp,hq,h⟩ := prod
    have hh := mul p q hp.pos hq.pos
    rw [two _ hp,two _ hq] at hh
    have pos := Nat.mul_pos hp.pos hq.pos
    rcases h with e|e
    · refine bound {p*q,1} ?_ ?_ ?_
      · simp [pos]
      · simp [e]
      · simp
        omega
    · refine bound {p*q} ?_ ?_ ?_
      · simp [pos]
      · simpa using e
      · simpa using (show (p*q).divisors.card ≤ 5 by omega)
  by_cases hm : 4 ≤ m
  · obtain ⟨p,q,hp,hq,e⟩ := cover m hm ev pr prod
    refine bound {p,q,1} ?_ ?_ ?_
    · simp [hp.pos,hq.pos]
    · simp [← add_assoc,e]
    · simp [two _ hp,two _ hq]
  rcases ev with ⟨j,hj⟩
  have hm0 : m = 0 := by
    by_contra h
    have : m = 2 := by omega
    rw [this] at pr
    exact pr (by decide)
  exact bound {1} (by simp) (by simp [hm0]) (by simp)

end OMA.R_oeis_a077982_R1_H2_R1
