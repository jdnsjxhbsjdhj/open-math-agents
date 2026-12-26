import OMAStatements.S_oeis_a069136
import Mathlib

-- Reduction oeis-a069136.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A069136 (N. J. A. Sloane, OEIS Foundation, CC BY-SA 4.0)

/-!
# Five cubes from six classes of cubic translates

Use bands I = [(6m)^3,(6(m+1))^3). Let E be the four-cube exceptional
set up to the upper endpoint, using nonnegative bases. For each residue
r modulo 6 independently select one base 6j+r below 6m. Count the points
in I common to all six translates of E by these cubes, then sum over
the m^6 choices. A missed five-cube value contributes the full m^6.

H1 is the integer-power weakening of Kawada and Wooley, Relations between
exceptional sets for additive problems, Theorem 1.4, for positive cubes.
https://www.math.purdue.edu/~twooley/publ/excsetfinal.pdf#page=3
It implies |E|^14 ≤ D m^37 with D = (A+1) 12^37.

H2 is a proposed mixed moment estimate for the four-cube exceptional set.
The product identity below lets one compute it without enumerating sextuples.
The scale m^(-10) is the band size O(m^2) times six factors at density
scale |E|/m^2. It is a hypothesis, not a consequence of the size bound.
At these exponents six is the first integer r with 2 + 9r/14 < r.
The transfer gives m times the seventh power of the number of exceptions
in a band bounded by B^7 D^3.
-/

namespace OMA.R_oeis_a069136_R1

open Classical

/-- Four positive cubes. The classical bound with exponent 37/42 minus
a positive saving implies this after enlarging the constant. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ X : ℕ, 1 ≤ X →
    ((Finset.Icc 1 X).filter fun t =>
      ¬ ∃ x : Fin 4 → ℕ, (∀ i, 0 < x i) ∧ t = ∑ i, x i ^ 3).card ^ 42 ≤ A * X^37

/-- A sixfold intersection estimate. The shifts have pairwise distinct
bases because they come from six different residue classes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, 1 ≤ m →
    let X := (6*(m+1))^3
    let I := Finset.Ico ((6*m)^3) X
    let E := (Finset.Icc 1 X).filter fun t => ¬ ∃ x : Fin 4 → ℕ, t = ∑ i, x i ^ 3
    m^10 * (∑ f : Fin 6 → Fin m,
      (I.filter fun n => ∀ r : Fin 6, n - (6*(f r).val + r.val)^3 ∈ E).card) ≤
      B * (max E.card (m^2))^6

/-- Double-count the mixed moment. At each target one may instead multiply
the six counts of shifts hitting E. This holds for any finite I and E. -/
theorem mixed_identity (m : ℕ) (I E : Finset ℕ) :
    (∑ f : Fin 6 → Fin m,
      (I.filter fun n => ∀ r : Fin 6, n - (6*(f r).val + r.val)^3 ∈ E).card) =
    ∑ n ∈ I, ∏ r : Fin 6,
      ((Finset.univ : Finset (Fin m)).filter fun j => n - (6*j.val + r.val)^3 ∈ E).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro f _
  by_cases h : ∀ r : Fin 6, n - (6*(f r).val + r.val)^3 ∈ E
  · rw [if_pos h]
    exact (Finset.prod_eq_one fun r _ => if_pos (h r)).symm
  · rw [if_neg h]
    obtain ⟨r, hr⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)).symm

/-- Every allowed shift of a missing value is a genuine positive
four-cube exception. In particular natural subtraction is exact. -/
theorem all_shifts {m n : ℕ} (lo : (6*m)^3 ≤ n)
    (miss : ¬ ∃ x : Fin 5 → ℕ, n = ∑ i, x i ^ 3)
    (u : ℕ) (hu : u < 6*m) :
    0 < n-u^3 ∧ ¬ ∃ y : Fin 4 → ℕ, n-u^3 = ∑ i, y i ^ 3 := by
  have lt : u^3 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hu (by decide)) lo
  refine ⟨by omega, ?_⟩
  rintro ⟨y,hy⟩
  apply miss
  refine ⟨Fin.cons u y, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

/-- For m ≥ 2, testing only the shifts below the lower cube endpoint
is complete: any five-term representation has at least one such base. -/
theorem missing_iff {m n : ℕ} (hm : 2 ≤ m)
    (lo : (6*m)^3 ≤ n) (hi : n < (6*(m+1))^3) :
    (¬ ∃ x : Fin 5 → ℕ, n = ∑ i, x i ^ 3) ↔
    ∀ u < 6*m, ¬ ∃ y : Fin 4 → ℕ, n-u^3 = ∑ i, y i ^ 3 := by
  constructor
  · exact fun h u hu => (all_shifts lo h u hu).2
  rintro h ⟨x,hx⟩
  have small : ∃ i, x i < 6*m := by
    by_contra bad
    have lower : 5*(6*m)^3 ≤ n := by
      rw [hx]
      have e : ∀ i, 6*m ≤ x i := fun i => Nat.le_of_not_gt (fun lt => bad ⟨i,lt⟩)
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Nat.pow_le_pow_left (e i) 3))
    have upper : (6*(m+1))^3 ≤ 5*(6*m)^3 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
    omega
  obtain ⟨i,hi'⟩ := small
  let σ := Equiv.swap (0 : Fin 5) i
  let y : Fin 4 → ℕ := fun j => x (σ j.succ)
  have e : n = x i ^ 3 + ∑ j, y j ^ 3 := by
    calc
      _ = ∑ j, x (σ j) ^ 3 := hx.trans (Equiv.sum_comp σ (fun j => x j ^ 3)).symm
      _ = _ := by rw [Fin.sum_univ_succ]; simp [σ,y]
  exact h (x i) hi' ⟨y, by omega⟩

/-- Unconditional lower bound for sixfold incidences from the entire
exceptional set of the current band. -/
theorem band_lower (m : ℕ) :
    let X := (6*(m+1))^3
    let I := Finset.Ico ((6*m)^3) X
    let E := (Finset.Icc 1 X).filter fun t => ¬ ∃ x : Fin 4 → ℕ, t = ∑ i, x i ^ 3
    let F := I.filter fun n => ¬ ∃ x : Fin 5 → ℕ, n = ∑ i, x i ^ 3
    m^6 * F.card ≤ ∑ f : Fin 6 → Fin m,
      (I.filter fun n => ∀ r : Fin 6, n - (6*(f r).val + r.val)^3 ∈ E).card := by
  intro X I E F
  calc
    _ = ∑ _f : Fin 6 → Fin m, F.card := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun f _ => Finset.card_le_card ?_
      intro n hn
      obtain ⟨band,miss⟩ := Finset.mem_filter.mp hn
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp band
      refine Finset.mem_filter.mpr ⟨band, ?_⟩
      intro r
      have lt : 6*(f r).val + r.val < 6*m := by omega
      obtain ⟨positive,notFour⟩ := all_shifts lo miss _ lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨positive, by omega⟩, notFour⟩

/-- Rescale a positive four-cube bound to a cubic band, allowing zeros
and adding the baseline m² to the maximum. -/
private theorem rescale {m A e p : ℕ} (hm : 1 ≤ m) (less : e ≤ p)
    (size : p^42 ≤ A * ((6*(m+1))^3)^37) :
    (max e (m^2))^14 ≤ ((A+1)*12^37)*m^37 := by
  rcases le_total e (m^2) with low | high
  · rw [max_eq_right low]
    calc
      _ = m^28 := by ring
      _ ≤ m^37 := Nat.pow_le_pow_right hm (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by decide))
  rw [max_eq_left high]
  have ac : A ≤ (A+1)^3 := (Nat.le_succ A).trans (Nat.le_self_pow (by decide) _)
  have estimate : (e^14)^3 ≤ (((A+1)*12^37)*m^37)^3 := by
    calc
      _ = e^42 := by ring
      _ ≤ p^42 := Nat.pow_le_pow_left less _
      _ ≤ _ := size
      _ ≤ (A+1)^3 * ((12*m)^3)^37 :=
        Nat.mul_le_mul ac (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
      _ = _ := by ring
  by_contra bad
  exact (Nat.pow_lt_pow_left (Nat.lt_of_not_ge bad) (by decide : 3 ≠ 0)).not_ge estimate

/-- Quantitative transfer for a single band. Write s for the number of
misses, J for the incidence count and M for max(|E|,m²). The gap between
16·7 and 37·3 leaves one power of m after cancellation. -/
theorem transfer {m s J M B D : ℕ} (hm : 1 ≤ m)
    (lower : m^6*s ≤ J) (upper : m^10*J ≤ B*M^6) (size : M^14 ≤ D*m^37) :
    m*s^7 ≤ B^7*D^3 := by
  have combined : m^16*s ≤ B*M^6 := by
    calc
      _ = m^10*(m^6*s) := by ring
      _ ≤ m^10*J := Nat.mul_le_mul_left _ lower
      _ ≤ _ := upper
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 111) hm)
  calc
    _ = (m^16*s)^7 := by ring
    _ ≤ (B*M^6)^7 := Nat.pow_le_pow_left combined _
    _ = B^7*(M^14)^3 := by ring
    _ ≤ B^7*(D*m^37)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = _ := by ring

/-- The band containing n, including the initial band with m = 0. -/
private theorem locate (n : ℕ) :
    ∃ m : ℕ, (6*m)^3 ≤ n ∧ n < (6*(m+1))^3 := by
  have ex : ∃ m : ℕ, n < (6*(m+1))^3 :=
    ⟨n, lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) _)⟩
  let m := Nat.find ex
  refine ⟨m, ?_, Nat.find_spec ex⟩
  by_cases z : m=0
  · simp [z]
  have prev := Nat.find_min ex (show m-1 < Nat.find ex by change m-1 < m; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at prev
  exact Nat.le_of_not_gt prev

/-- The cutoff depends only on the two constants. The first band
requires no hypothesis or separate numerical verification. -/
theorem cutoff (A B : ℕ)
    (four : ∀ X : ℕ, 1 ≤ X →
      ((Finset.Icc 1 X).filter fun t =>
        ¬ ∃ x : Fin 4 → ℕ, (∀ i, 0 < x i) ∧ t = ∑ i, x i ^ 3).card ^ 42 ≤ A * X^37)
    (mixed : ∀ m : ℕ, 1 ≤ m →
      let X := (6*(m+1))^3
      let I := Finset.Ico ((6*m)^3) X
      let E := (Finset.Icc 1 X).filter fun t => ¬ ∃ x : Fin 4 → ℕ, t = ∑ i, x i ^ 3
      m^10 * (∑ f : Fin 6 → Fin m,
        (I.filter fun n => ∀ r : Fin 6, n - (6*(f r).val + r.val)^3 ∈ E).card) ≤
        B * (max E.card (m^2))^6)
    (n : ℕ) (miss : ¬ ∃ x : Fin 5 → ℕ, n = ∑ i, x i ^ 3) :
    n < (6 * (B^7 * ((A+1)*12^37)^3 + 1))^3 := by
  obtain ⟨m,lo,hi⟩ := locate n
  suffices m ≤ B^7 * ((A+1)*12^37)^3 from
    lt_of_lt_of_le hi (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (Nat.succ_le_succ this)) 3)
  by_cases hz : m = 0
  · exact hz ▸ Nat.zero_le _
  have hm : 1 ≤ m := by omega
  let X := (6*(m+1))^3
  let I := Finset.Ico ((6*m)^3) X
  let E := (Finset.Icc 1 X).filter fun t => ¬ ∃ x : Fin 4 → ℕ, t = ∑ i, x i ^ 3
  let P := (Finset.Icc 1 X).filter fun t =>
    ¬ ∃ x : Fin 4 → ℕ, (∀ i, 0 < x i) ∧ t = ∑ i, x i ^ 3
  let F := I.filter fun t => ¬ ∃ x : Fin 5 → ℕ, t = ∑ i, x i ^ 3
  have less : E.card ≤ P.card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨inRange,bad⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨inRange, ?_⟩
    rintro ⟨x,_,eq⟩
    exact bad ⟨x,eq⟩
  have size := rescale hm less (four X (Nat.one_le_pow 3 _ (by omega)))
  have positive : 0 < F.card :=
    Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,miss⟩⟩
  have bound : m * F.card^7 ≤ B^7 * ((A+1)*12^37)^3 :=
    transfer hm (band_lower m) (mixed m hm) size
  exact (Nat.le_mul_of_pos_right m (Nat.pow_pos positive)).trans bound

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069136.main := by
  rintro ⟨A, four⟩ ⟨B, mixed⟩
  refine (Set.finite_lt_nat ((6 * (B^7 * ((A+1)*12^37)^3 + 1))^3)).subset ?_
  exact fun n hn => cutoff A B four mixed n hn

end OMA.R_oeis_a069136_R1
