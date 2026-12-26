import OMAReductions.R_oeis_a072296_R1_H1_R1_H1_R1
import Mathlib

/-! A bit-sieve certificate and a covering obstruction. A counterexample
above the finite range would have to cover the 55 primes from 5 through
269 by the residues m modulo at least ten different small primes. -/
namespace OMA.R_oeis_a072296_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 210 < m → m ≤ 4000000 → m%6=0 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q ≤ 269 ∧ q+r=m

def H2 : Prop :=
  ∀ (m : ℕ) (Q : Finset ℕ), (∀ l ∈ Q, l.Prime ∧ 5 ≤ l) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 269 → ∃ l ∈ Q, q%l=m%l) →
    10 ≤ Q.card

def H3 : Prop :=
  ∀ m : ℕ, 4000000 < m → m%6=0 → ¬(m/2).Prime → ¬(m-3).Prime →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 269 → ¬(m-q).Prime) →
    (∃ Q : Finset ℕ, 10 ≤ Q.card ∧
      (∀ l ∈ Q, l.Prime ∧ 5 ≤ l ∧ l^2 < m ∧
        ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ≤ 269 ∧ l=(m-q).minFac) ∧
      ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 269 → ∃ l ∈ Q, q%l=m%l) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 269 < q ∧ q+r=m

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a072296_R1_H1_R1_H1_R1.H2 := by
  intro small obstruction tail m lo rem half three _ _
  by_cases cap : m ≤ 4000000
  · obtain ⟨q,r,hq,hr,_,_,e⟩ := small m lo cap rem
    exact ⟨q,r,hq,hr,e⟩
  by_contra fail
  have bad (q : ℕ) (p : q.Prime) (_ : 5 ≤ q) (u : q ≤ 269) : ¬(m-q).Prime :=
    fun h => fail ⟨q,m-q,p,h,by omega⟩
  let P := (Finset.range 270).filter (fun q => q.Prime ∧ 5 ≤ q)
  let Q := P.image (fun q => (m-q).minFac)
  have cond (l : ℕ) (hl : l ∈ Q) :
      l.Prime ∧ 5 ≤ l ∧ l^2 < m ∧ ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ≤ 269 ∧ l=(m-q).minFac := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨a,p,low⟩ := Finset.mem_filter.mp hq
    have u := Finset.mem_range.mp a
    have pl := Nat.minFac_prime (by omega : m-q ≠ 1)
    have dvd := Nat.minFac_dvd (m-q)
    have ll : 5 ≤ (m-q).minFac := by
      by_contra! h
      have z := pl.two_le
      have cases : (m-q).minFac=2 ∨ (m-q).minFac=3 ∨ (m-q).minFac=4 := by omega
      rcases cases with eq|eq|eq
      · rw [eq] at dvd
        have := p.odd_of_ne_two (by omega)
        rw [Nat.odd_iff] at this
        omega
      · rw [eq] at dvd
        have := p.eq_one_or_self_of_dvd 3 (by omega)
        omega
      · rw [eq] at pl
        exact (by decide : ¬Nat.Prime 4) pl
    exact ⟨pl,ll,(Nat.minFac_sq_le_self (by omega) (bad q p low (by omega))).trans_lt
      (by omega),q,p,low,by omega,rfl⟩
  have cover (q : ℕ) (p : q.Prime) (l : 5 ≤ q) (u : q ≤ 269) :
      ∃ t ∈ Q, q%t=m%t := by
    have hq : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,l⟩
    exact ⟨_,Finset.mem_image_of_mem (fun z => (m-z).minFac) hq,
      (Nat.modEq_iff_dvd' (show q ≤ m by omega)).mpr (Nat.minFac_dvd _)⟩
  have count := obstruction m Q (fun l h => ⟨(cond l h).1,(cond l h).2.1⟩) cover
  obtain ⟨q,r,p,t,_,e⟩ := tail m (by omega) rem half three bad ⟨Q,count,cond,cover⟩
  exact fail ⟨q,r,p,t,e⟩

end OMA.R_oeis_a072296_R1_H1_R1_H1_R1_H2_R1

