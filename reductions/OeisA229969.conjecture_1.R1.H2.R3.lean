import OMAReductions.R_OeisA229969_conjecture_1_R1

-- Reduction OeisA229969.conjecture_1.R1.H2.R3 of step OeisA229969.conjecture_1.R1.H2
-- Credit: @erubboli

/-!
A fixed-row sieve for Sun's six forms (OEIS A229969).
Use the rows x = 4,6,10,15,21. Each of them is locally admissible for
the remaining five forms, at every n and every prime modulus. For a large
prime there are at most four forbidden linear roots and two quadratic
roots, even when x vanishes in the residue field.

On these rows, retain the four linear primality tests in y and z and
sieve the remaining quadratic m = 2yz−1 at the cube root. The surviving
quadratics have one or two prime factors with multiplicity. A one-sided
parity estimate allowing a bias of 2/3 towards semiprimes suffices.
The lower bound on the sifted pool and the parity estimate are unproved.
-/

namespace OMA.R_OeisA229969_conjecture_1_R1_H2_R3

open Finset

/-- A lower bound on the four-linear-prime pool with one rough quadratic.
Only required under the local admissibility tests proved below. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n →
    (∀ x ∈ ({4,6,10,15,21} : Finset ℕ), ∀ p : ℕ, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∃ y : ZMod p, let z := (n:ZMod p)-x-y
        2*y ≠ 1 ∧ 2*z ≠ 1 ∧ 2*x*y ≠ 1 ∧ 2*x*z ≠ 1 ∧ 2*y*z ≠ 1) →
    let T := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
      let x := a.1
      let y := a.2
      let z := n-x-y
      let m := 2*y*z-1
      x ≤ y ∧ y ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
        (2*x*y-1).Prime ∧ (2*x*z-1).Prime ∧ m < m.minFac^3
    Real.log n ≤ 2*(T.card:ℝ)

/-- A signed parity bound; no individual row has to pass it alone. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n →
    let T := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
      let x := a.1
      let y := a.2
      let z := n-x-y
      let m := 2*y*z-1
      x ≤ y ∧ y ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
        (2*x*y-1).Prime ∧ (2*x*z-1).Prime ∧ m < m.minFac^3
    3 * (∑ a ∈ T, (-1:ℤ)^((2*a.2*(n-a.1-a.2)-1).primeFactorsList.length)) ≤ 2*(T.card:ℤ)

lemma large_field (p : ℕ) [Fact p.Prime] (hp : 6 < p) (x s : ZMod p) :
    ∃ y : ZMod p, let z := s-y
      2*y ≠ 1 ∧ 2*z ≠ 1 ∧ 2*x*y ≠ 1 ∧ 2*x*z ≠ 1 ∧ 2*y*z ≠ 1 := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  let R := (univ : Finset (ZMod p)).filter fun y => 2*y*(s-y)=1
  have hr : R.card ≤ 2 := by
    rcases R.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    have he := (mem_filter.mp ha).2
    have hsub : R ⊆ {a,s-a} := by
      intro y hy
      have eq : 2*(y-a)*(s-a-y)=0 := by linear_combination (mem_filter.mp hy).2 - he
      rcases mul_eq_zero.mp eq with h|h
      · rw [sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)]; simp
      · rw [← sub_eq_zero.mp h]; simp
    exact (card_le_card hsub).trans (by grind)
  let A : Finset (ZMod p) := {(2:ZMod p)⁻¹,s-(2:ZMod p)⁻¹,(2*x)⁻¹,s-(2*x)⁻¹}
  have hA : A.card ≤ 4 := by unfold A; grind
  have hlt : (A ∪ R).card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hm : y ∉ A := fun h => hy (mem_union_left _ h)
  have hq : y ∉ R := fun h => hy (mem_union_right _ h)
  simp only [A,mem_insert,mem_singleton,not_or] at hm
  have inv (a b : ZMod p) (h : a*b=1) : b = a⁻¹ := by
    have hn : a ≠ 0 := by intro he; rw [he,zero_mul] at h; exact zero_ne_one h
    calc
      b = a⁻¹ * (a*b) := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
      _ = _ := by rw [h,mul_one]
  refine ⟨y,fun h => hm.1 (inv _ _ h),?_,fun h => hm.2.2.1 (inv _ _ h),?_,?_⟩
  · intro h; exact hm.2.1 (by linear_combination -(inv _ _ h))
  · intro h; exact hm.2.2.2 (by linear_combination -(inv _ _ h))
  · exact fun h => hq (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma local_row (x : ℕ) (hx : x ∈ ({4,6,10,15,21} : Finset ℕ)) (p : ℕ) [Fact p.Prime]
    (s : ZMod p) : ∃ y : ZMod p, let z := s-y
      2*y ≠ 1 ∧ 2*z ≠ 1 ∧ 2*x*y ≠ 1 ∧ 2*x*z ≠ 1 ∧ 2*y*z ≠ 1 := by
  by_cases h : 6 < p
  · exact large_field p h x s
  have small : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hpr : p.Prime := Fact.out
    interval_cases p <;> first | omega | norm_num at hpr
  simp only [mem_insert,mem_singleton] at hx
  rcases small with rfl|rfl|rfl <;> rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    revert s <;> decide +kernel +revert

-- Adapted from the author's cube-root argument in PR #365706.
lemma semiprime {m : ℕ} (hm : 1 < m) (hr : m < m.minFac^3) (hn : ¬m.Prime) :
    m.primeFactorsList.length = 2 := by
  have hp := Nat.minFac_prime hm.ne'
  let q := m / m.minFac
  have he : m.minFac * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq : 1 < q := hp.one_lt.trans_le (Nat.minFac_le_div (by omega) hn)
  have hqp : q.Prime := by
    by_contra hno
    have hd : q.minFac ∣ m := (Nat.minFac_dvd q).trans ⟨m.minFac,by rw [mul_comm,he]⟩
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le hd
    have hs : m.minFac^2 ≤ q := (Nat.pow_le_pow_left hle 2).trans
      (Nat.minFac_sq_le_self (by omega) hno)
    exact hr.not_ge (by rw [pow_succ']; exact (Nat.mul_le_mul_left _ hs).trans_eq he)
  have len := (Nat.perm_primeFactorsList_mul hp.ne_zero hqp.ne_zero).length_eq
  rwa [he,Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hqp] at len

lemma counted {x y n : ℕ} (hx : x ∈ ({4,6,10,15,21}:Finset ℕ))
    (hxy : x ≤ y) (hyz : y ≤ n-x-y) (hy : (2*y-1).Prime) (hz : (2*(n-x-y)-1).Prime)
    (ha : (2*x*y-1).Prime) (hb : (2*x*(n-x-y)-1).Prime) (hc : (2*y*(n-x-y)-1).Prime) :
    0 < OeisA229969.a n := by
  have hx' : 4 ≤ x ∧ (2*x-1).Prime := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
  unfold OeisA229969.a
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x,mem_Icc.mpr (by omega),?_⟩
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y,mem_Icc.mpr (by omega),?_⟩
  simp [hx'.2,hy,hz,ha,hb,hc]

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_1_R1.H2 := by
  intro h₁ h₂ n hn
  have localTest : ∀ x ∈ ({4,6,10,15,21} : Finset ℕ), ∀ p : ℕ, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∃ y : ZMod p, let z := (n:ZMod p)-x-y
        2*y ≠ 1 ∧ 2*z ≠ 1 ∧ 2*x*y ≠ 1 ∧ 2*x*z ≠ 1 ∧ 2*y*z ≠ 1 := by
    intro x hx p hp
    have : Fact p.Prime := ⟨hp⟩
    exact local_row x hx p (n-x)
  let T := (({4,6,10,15,21} : Finset ℕ) ×ˢ Icc 1 n).filter fun a =>
    let x := a.1
    let y := a.2
    let z := n-x-y
    let m := 2*y*z-1
    x ≤ y ∧ y ≤ z ∧ (2*y-1).Prime ∧ (2*z-1).Prime ∧
      (2*x*y-1).Prime ∧ (2*x*z-1).Prime ∧ m < m.minFac^3
  have hsize : Real.log n ≤ 2*(T.card:ℝ) := h₁ n hn localTest
  have hne : T.card ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,mul_zero] at hsize
    exact (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).not_ge hsize
  have hpar : 3 * (∑ a ∈ T, (-1:ℤ)^((2*a.2*(n-a.1-a.2)-1).primeFactorsList.length)) ≤
      2*(T.card:ℤ) := h₂ n hn
  by_contra hno
  have one : ∀ a ∈ T, (-1:ℤ)^((2*a.2*(n-a.1-a.2)-1).primeFactorsList.length) = 1 := by
    rintro ⟨x,y⟩ h
    obtain ⟨hmem,hxy,hyz,hy,hz,ha,hb,hr⟩ := mem_filter.mp h
    have hx := (mem_product.mp hmem).1
    have hnq : ¬ (2*y*(n-x-y)-1).Prime := fun h => hno (counted hx hxy hyz hy hz ha hb h)
    have hy' : 2 ≤ y := by have := hy.two_le; omega
    have hg := Nat.mul_le_mul (show 4 ≤ 2*y by omega) (show 2 ≤ n-x-y by omega)
    have hlen := semiprime (by omega : 1 < 2*y*(n-x-y)-1) hr hnq
    simp [hlen]
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one] at hpar
  omega

end OMA.R_OeisA229969_conjecture_1_R1_H2_R3
