import OMAStatements.S_oeis_a334113
import Mathlib

-- Reduction oeis-a334113.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A334113
-- Source: https://oeis.org/A334113/b334113.txt

/-!
# A finite list and an arithmetic tail criterion for A334113

Two triangular numbers sum to u precisely when 4u+1 is a sum of two
squares. The sum of two squares theorem turns the tail into a search
for a fourth-power shift after which every prime congruent to 3 modulo
4 occurs to even order. The finite count also asks for the largest gap,
so that the conditional conclusion gives the sharp endpoint as well.
-/
namespace OMA.R_oeis_a334113_R1
open OMA.S_oeis_a334113

private theorem twice (y : ℕ) : 2*(y*(y+1)/2)=y*(y+1) := by
  apply Nat.mul_div_cancel'
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one y with e|e
  · rw [e,zero_mul];rfl
  rw [e,show (y+1)%2=0 by omega]

private theorem identity (y z : ℕ) (h : z ≤ y) :
    4*(y*(y+1)/2+z*(z+1)/2)+1=(y+z+1)^2+(y-z)^2 := by
  have r : (y-z)^2+2*y*z=y^2+z^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left];ring
  nlinarith only [r,twice y,twice z]

theorem triangles (u : ℕ) :
    (∃ y z : ℕ, u=y*(y+1)/2+z*(z+1)/2) ↔ ∃ a b : ℕ, 4*u+1=a^2+b^2 := by
  constructor
  · rintro ⟨y,z,rfl⟩
    rcases le_total z y with l|l
    · exact ⟨_,_,identity y z l⟩
    rw [Nat.add_comm (y*(y+1)/2)]
    exact ⟨_,_,identity z y l⟩
  · have make (a b : ℕ) (eq : 4*u+1=a^2+b^2) (bd : b ≤ a) :
        ∃ y z : ℕ, u=y*(y+1)/2+z*(z+1)/2 := by
      have parity (v : ℕ) : v^2%2=v%2 := by
        rw [pow_two,Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one v with h|h <;> rw [h]
      have := parity a
      have := parity b
      let z := (a-b)/2
      have ab : (z+b)+z+1=a := by unfold z;omega
      have id := identity (z+b) z (by omega)
      rw [ab, Nat.add_sub_cancel_left] at id
      exact ⟨z+b,z,by omega⟩
    rintro ⟨a,b,e⟩
    rcases le_total b a with h|h
    · exact make a b e h
    exact make b a (e.trans (Nat.add_comm _ _)) h

theorem shift_iff (n : ℕ) : IsRepresentable n ↔
    ∃ x : ℕ, 4*x^4 ≤ n ∧
      ∀ p ∈ (4*(n-4*x^4)+1).primeFactors, p%4=3 → Even (padicValNat p (4*(n-4*x^4)+1)) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨x,by omega,Nat.eq_sq_add_sq_iff.mp ((triangles _).mp ⟨y,z,by omega⟩)⟩
  · rintro ⟨x,h,e⟩
    obtain ⟨y,z,q⟩ := (triangles _).mpr (Nat.eq_sq_add_sq_iff.mpr e)
    exact ⟨x,y,z,by omega⟩

/-- Confirm the count and largest entry in the finite prefix. -/
def H1 : Prop :=
  let D := {n : ℕ | 0 < n ∧ n < 33554432 ∧ ¬ IsRepresentable n}
  D.ncard=602 ∧ IsGreatest D 31737789

/-- Tail criterion on the exponents of primes in one residue class. -/
def H2 : Prop :=
  ∀ n : ℕ, 33554432 ≤ n →
    ∃ x : ℕ, 4*x^4 ≤ n ∧
      ∀ p ∈ (4*(n-4*x^4)+1).primeFactors, p%4=3 → Even (padicValNat p (4*(n-4*x^4)+1))

theorem split_iff (pre : H1) :
    H2 ↔ {n : ℕ | 0 < n ∧ ¬ IsRepresentable n}.ncard=602 ∧
      IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 31737789 := by
  constructor
  · intro h
    have eq : {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} =
        {n : ℕ | 0 < n ∧ n < 33554432 ∧ ¬ IsRepresentable n} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨a,b⟩ => ⟨a,?_,b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩
      exact lt_of_not_ge fun ge => b ((shift_iff n).mpr (h n ge))
    rw [eq]
    exact pre
  · rintro ⟨_,_,bound⟩ n hn
    apply (shift_iff n).mp
    by_contra miss
    have le := bound (show n ∈ {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} from ⟨by omega,miss⟩)
    omega

/-- Given the prefix, even the numerical cardinality alone forces the tail. -/
theorem reverse (pre : H1)
    (h : {n : ℕ | 0 < n ∧ ¬ IsRepresentable n}.ncard=602) : H2 := by
  let D := {n : ℕ | 0 < n ∧ n < 33554432 ∧ ¬ IsRepresentable n}
  let S := {n : ℕ | 0 < n ∧ ¬ IsRepresentable n}
  have sub : D ⊆ S := fun _ ⟨a,_,b⟩ => ⟨a,b⟩
  have count : D.ncard=602 := pre.1
  have eq : D = S := Set.eq_of_subset_of_ncard_le sub
    (by rw [count];exact h.le) (Set.finite_of_ncard_pos (by rw [show S.ncard=602 from h];decide))
  have endpt : IsGreatest S 31737789 := by rw [←eq];exact pre.2
  exact (split_iff pre).mpr ⟨h,endpt⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334113.main :=
  fun prefix_ok h => ((split_iff prefix_ok).mp h).1

end OMA.R_oeis_a334113_R1
