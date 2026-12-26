import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
namespace OddWeirdSubproblems

open Finset

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

/-- A certified interval of core subset sums excludes all supported prime extensions. -/
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

/-- A proper-divisor interval may be shifted by the core before adjoining the prime. -/
theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

/-- Verify that each next divisor touches the current interval, then extend. -/
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

/-- Multiplying by any prime propagates the proper-divisor gap bound,
including when the prime already divides the core. -/
theorem GapUpTo.mul_prime {u q g : ℕ} (hg : GapUpTo u g) (hu : 0 < u) (hq : q.Prime) :
    GapUpTo (u * q) (max (q * g) (2 * u - ∑ d ∈ u.divisors, d)) := by
  let G := max (q * g) (2 * u - ∑ d ∈ u.divisors, d)
  have hle : q * g ≤ G := le_max_left _ _
  have hult : u < u * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hu
  have hsub : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right u q), hlt.trans hult⟩
  have hsum (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx, hlt⟩
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  rcases (Nat.dvd_prime hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have hal := Nat.le_of_dvd hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have hsumu : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem fun d hd => (Nat.mem_properDivisors.mp hd).2
      have hs := hsum u
      rw [hsumu] at hs
      omega
    · have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne hal h⟩
      exact (hg a hap).trans (Nat.add_le_add ((Nat.le_mul_of_pos_left g hq.pos).trans hle) (hsum a))
  · subst b
    have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp hdlt⟩
    rw [mul_comm a q]
    have hscaled : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hylt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyu⟩ := Nat.mem_properDivisors.mp hy
      refine Finset.mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
      rw [mul_comm u q]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyu hq.pos⟩
    have hsumScaled := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hscaled
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hsumScaled
    exact (Nat.mul_le_mul_left q (hg a hap)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add hle hsumScaled)

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

private theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (fun x => decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, htail⟩
    by_cases h : w < d
    · have hmem : d ∈ ds := (List.mem_cons.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, Nat.add_assoc] using ih htail hmem
    · exact ((Nat.le_of_not_gt h).trans hw).trans (Nat.le_add_right _ _)

/-- A gap certificate in any order, including prime-power layers, bounds
the gap after sorting the same proper divisors. -/
theorem PrefixGapBound.gapUpTo {ds : List ℕ} {n g : ℕ} (hg : PrefixGapBound g ds)
    (hnd : ds.Nodup) (hds : ds.toFinset = n.properDivisors) : GapUpTo n g := by
  intro d hd
  rw [← hds, sum_filtered_toFinset_eq_listSum hnd]
  exact le_gap_add_sum_smaller_of_prefixGapBound hg (List.mem_toFinset.mp (hds.symm ▸ hd))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

/-- Read the full layers in exponent order, then the final proper-divisor layer. -/
def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

/-- The maximum of the first and last full layer bounds and the final proper
layer bound. Here `s` is the sum of all divisors of the cofactor `u`. -/
def layeredGapBound (u p s g : ℕ) : ℕ → ℕ
  | 0 => g
  | e + 1 =>
    let f := max g (2 * u - s)
    max (max f (p ^ e * f - s * ((p ^ e - 1) / (p - 1))))
      (p ^ (e + 1) * g - s * ((p ^ (e + 1) - 1) / (p - 1)))

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (hfull : ∀ b ∈ full, ¬ p ∣ b) (hprev : (primeLayers p full e).Nodup) (htail : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hprev, htail.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' hd' heq
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hd'
  have hpow : p ^ (j + 1) ∣ p ^ e * b' :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  rw [← heq, pow_succ] at hpow
  exact hfull b hb ((Nat.mul_dvd_mul_iff_left (pow_pos hp j)).mp hpow)

/-- The layered list enumerates the proper divisors exactly once. -/
theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have hu' : u ∉ ds := fun h => Nat.self_notMem_properDivisors (hds ▸ List.mem_toFinset.mpr h)
  have hfull : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← hds]
    ext d
    simp [full]
  have hfullNd : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd, by simp, ?_⟩
    intro b hb c hc hbc
    rw [List.mem_singleton.mp hc] at hbc
    exact hu' (hbc ▸ hb)
  have hfullDvd (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    Nat.dvd_of_mem_divisors (hfull ▸ List.mem_toFinset.mpr hb)
  have hfresh (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := fun hd => hpu (hd.trans (hfullDvd b hb))
  have hprev (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos hfresh ih hfullNd
  refine ⟨nodup_append_primeLayer hp.pos hfresh (hprev e) hnd, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hbu := hfullDvd b hb
      refine ⟨?_, ?_⟩
      · simpa only [mul_comm u (p ^ e)] using mul_dvd_mul (pow_dvd_pow p hj.le) hbu
      · calc
          _ ≤ p ^ j * u := Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hbu)
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := mul_comm _ _
    · obtain ⟨hbu, hlt⟩ := Nat.mem_properDivisors.mp (hds ▸ List.mem_toFinset.mpr hb)
      rw [mul_comm u (p ^ e)]
      exact ⟨mul_dvd_mul_left _ hbu, Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos e)⟩
  · rintro ⟨hdiv, hlt⟩
    obtain ⟨b, q, hbu, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases hje : j = e
    · subst j
      have hbu' : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hbu, (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp hlt⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (hds.symm ▸ hbu'), mul_comm _ _⟩
    · have hbu' : b ∈ u.divisors := Nat.mem_divisors.mpr ⟨hbu, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (hfull.symm ▸ hbu'), mul_comm _ _⟩

private theorem prefixGapBound_mono {G H : ℕ} {ds : List ℕ}
    (h : PrefixGapBound G ds) (hGH : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := h
    exact ⟨hd.trans hGH, ih htail (Nat.add_le_add_right hGH d)⟩

private theorem prefixGapBound_append {G : ℕ} {xs ys : List ℕ}
    (hx : PrefixGapBound G xs) (hy : PrefixGapBound (G + xs.sum) ys) :
    PrefixGapBound G (xs ++ ys) := by
  induction xs generalizing G with
  | nil => simpa using hy
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := hx
    refine ⟨hd, ih htail ?_⟩
    simpa only [List.sum_cons, add_assoc] using hy

private theorem sum_scaledList (v : ℕ) (ds : List ℕ) : (ds.map (v * ·)).sum = v * ds.sum := by
  simpa only [List.map_id, id_eq] using List.sum_map_mul_left ds id v

private theorem sum_primeLayers (p : ℕ) (full : List ℕ) (e : ℕ) :
    (primeLayers p full e).sum = full.sum * ∑ j ∈ range e, p ^ j := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    rw [primeLayers, List.sum_append, ih, sum_scaledList, sum_range_succ, Nat.mul_add,
      mul_comm (p ^ e) full.sum]

private theorem prefixGapBound_primeLayers {p H f : ℕ} {full : List ℕ} {e : ℕ}
    (hfull : PrefixGapBound f full)
    (hbound : ∀ j < e, p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H) :
    PrefixGapBound H (primeLayers p full e) := by
  induction e with
  | zero => trivial
  | succ e ih =>
    rw [primeLayers]
    refine prefixGapBound_append (ih (fun j hj => hbound j (hj.trans (Nat.lt_succ_self _)))) ?_
    have hb := hbound e (Nat.lt_succ_self _)
    exact prefixGapBound_mono (hfull.scale (p ^ e)) (by rw [sum_primeLayers]; omega)

/-- Within the full layers the difference is monotone in one direction,
according to which of `s` and `(p - 1) * f` is greater. -/
private theorem layerGap_le_endpoints {p s f e j : ℕ} (hp : 1 ≤ p) (hj : j ≤ e) :
    p ^ j * f - s * (∑ i ∈ range j, p ^ i) ≤
      max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) := by
  let F (i : ℕ) := p ^ i * f - s * (∑ k ∈ range i, p ^ k)
  change F j ≤ max f (F e)
  have hF0 : F 0 = f := by simp [F]
  have hF (i : ℕ) : F (i + 1) =
      (p ^ i * f + p ^ i * ((p - 1) * f)) -
        (s * (∑ k ∈ range i, p ^ k) + p ^ i * s) := by
    have hpf : f + (p - 1) * f = p * f := by
      calc
        _ = (1 + (p - 1)) * f := by rw [Nat.add_mul, one_mul]
        _ = _ := by rw [show 1 + (p - 1) = p by omega]
    dsimp only [F]
    rw [sum_range_succ, Nat.mul_add, mul_comm s (p ^ i), ← Nat.mul_add, hpf,
      pow_succ, mul_assoc]
  by_cases h : s ≤ (p - 1) * f
  · have hm : Monotone F := monotone_nat_of_le_succ fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) h
      rw [hF i]
      unfold F
      omega
    exact (hm hj).trans (le_max_right _ _)
  · have hm : Antitone F := antitone_nat_of_succ_le fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) (Nat.le_of_not_ge h)
      rw [hF i]
      unfold F
      omega
    have hh := hm (Nat.zero_le j)
    rw [hF0] at hh
    exact hh.trans (le_max_left _ _)

/-- The layered enumeration is duplicate-free, contains exactly the proper
divisors of `u * p ^ e`, and has the endpoint bound computed by `layeredGapBound`. -/
theorem layeredGapBound_sound {u p e g : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors)
    (hgap : PrefixGapBound g ds) :
    let ws := primePowerProperDivisorList u p e ds
    ws.Nodup ∧ ws.toFinset = (u * p ^ e).properDivisors ∧
      PrefixGapBound (layeredGapBound u p (∑ d ∈ u.divisors, d) g e) ws := by
  obtain ⟨hn, hd⟩ := primePowerProperDivisorList_spec (e := e) hu hp hpu hnd hds
  refine ⟨hn, hd, ?_⟩
  cases e with
  | zero => simpa [layeredGapBound, primePowerProperDivisorList, primeLayers] using hgap
  | succ e =>
    let full := ds ++ [u]
    let s := ∑ d ∈ u.divisors, d
    let f := max g (2 * u - s)
    let H := layeredGapBound u p s g (e + 1)
    have hT : ds.sum = ∑ d ∈ u.properDivisors, d := by
      rw [← hds, sum_toFinset_of_nodup hnd]
    have hs : s = ds.sum + u := by
      rw [hT]
      exact Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hfullsum : full.sum = s := by simp [full, hs]
    have hfull : PrefixGapBound f full := by
      apply prefixGapBound_append (prefixGapBound_mono hgap (le_max_left g (2 * u - s)))
      refine ⟨?_, trivial⟩
      have hf : 2 * u - s ≤ f := le_max_right _ _
      omega
    have hends : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have hproperEnd : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [hfullsum]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans hends
    change PrefixGapBound H (primeLayers p full (e + 1) ++ ds.map (p ^ (e + 1) * ·))
    apply prefixGapBound_append (prefixGapBound_primeLayers hfull hb)
    exact prefixGapBound_mono (hgap.scale (p ^ (e + 1))) (by rw [sum_primeLayers, hfullsum]; omega)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replay_closes {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replay witness fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replay] at h
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        have hb := Option.bind_eq_some_iff.mp hs
        obtain ⟨j, _, hj⟩ := hb
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

def replayWithCuts (witness : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayWithCuts witness cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayWithCuts witness cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replayWithCuts_closes {witness : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayWithCuts witness cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replayWithCuts] at h
  | succ fuel ih =>
    rw [replayWithCuts] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def growPrefix (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, d :: ds =>
    if a + d ≤ b + 1 then d :: growPrefix a (b + d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

def bitWitness : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, x =>
    if (subsetBits ws).testBit x then bitWitness ws x
    else w :: bitWitness ws (x - w)

def peelGrowth (a : ℕ) : List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, x => ([], x)
  | w :: ws, b, x =>
    if b - w < x then
      let (ds, y) := peelGrowth a ws (b - w) (x - w)
      (w :: ds, y)
    else peelGrowth a ws (b - w) x

/-- Recover an actual subset from the bitset and translated central interval.
Every proposed subset is checked independently by `witnessOk`. -/
def intervalWitness (ds : List ℕ) (x : ℕ) : Option (List ℕ) :=
  let short := smallPrefix 1024 ds
  let bits := subsetBits short
  if bits.testBit x then some (bitWitness short x)
  else
    let a := effectiveLow bits short.sum
    let b := short.sum - a
    if b < a then none
    else
      let extra := growPrefix a b (ds.drop short.length)
      let high := b + extra.sum
      if a ≤ x && x ≤ high then
        let (ws, y) := peelGrowth a extra.reverse high x
        if bits.testBit y then some (ws ++ bitWitness short y) else none
      else none

def cofactorWitness (fs : Coordinates) (p i target : ℕ) : Option (List ℕ) :=
  let rest := fs.eraseIdx i
  let ds := sortedDivisors rest
  let shifts := [0, p] ++ rest.map (fun t => p * t.1)
  shifts.findSome? (fun w =>
    if w ≤ target then
      (intervalWitness ds (target - w)).map (fun chosen =>
        if w = 0 then chosen else w :: chosen)
    else none)

def hintedWitness (fs : Coordinates) (i h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[i]?
  let scaled := p * h
  if target < scaled then none
  else
    let ds := sortedDivisors (fs.eraseIdx i)
    let chosen ← intervalWitness ds (target - scaled)
    pure (if scaled = 0 then chosen else scaled :: chosen)

def hintedWitnessOk (fs : Coordinates) (i h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match hintedWitness fs i h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem hintedWitnessOk_closes {b : Box} {i h : ℕ}
    (hok : hintedWitnessOk b.minimum i h = true) : b.Closed := by
  unfold hintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

def suggestedWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  fs.zipIdx.reverse.findSome? (fun ((p, _), i) => cofactorWitness fs p i target)

def automaticWitnessOk (fs : Coordinates) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match suggestedWitness fs (s - 2 * n) with
  | none => false
  | some ds => witnessOk n s (sortDivisors 30 ds)

theorem automaticWitnessOk_closes {b : Box} (h : automaticWitnessOk b.minimum = true) :
    b.Closed := by
  change (match suggestedWitness b.minimum (divisorSum b.minimum - 2 * number b.minimum) with
    | none => false
    | some ds => witnessOk (number b.minimum) (divisorSum b.minimum) (sortDivisors 30 ds)) = true at h
  split at h
  · contradiction
  · exact witnessOk_closes h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Compute only divisors that could take part in a small subset sum. -/
def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

def largestDivisorSearch : Coordinates → ℕ → ℕ
  | [], B => if B = 0 then 0 else 1
  | (p, e) :: fs, B =>
    if B = 0 then 0
    else if p ^ e * number fs ≤ B then p ^ e * number fs
    else if fs.isEmpty then p ^ cappedExponent p B e
    else
      let lo := cappedExponent p (B / number fs) e
      let hi := cappedExponent p B e
      (List.range (hi + 1 - lo)).foldl (fun best j =>
        let w := p ^ (lo + j)
        max best (w * largestDivisorSearch fs (B / w))) 0

/-- Select a large divisor without forming and sorting the divisor list.
Higher primes lead the exponent search, and a whole feasible tail returns
its product immediately. The returned weights are verified by the caller. -/
def largestDivisorUpTo (fs : Coordinates) (B : ℕ) : ℕ :=
  largestDivisorSearch fs.reverse B

/-- Suggest a small witness by subtracting descending divisors until the
remainder can be represented in the short, computed bitset. -/
def greedyWitness (fs : Coordinates) (seed : List ℕ) (bits : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, cap, target =>
    if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
    else
      let d := largestDivisorUpTo fs (min cap target)
      if d ≤ seed.sum then none
      else
        (greedyWitness fs seed bits fuel (d - 1) (target - d)).map (d :: ·)

def sparseHintedWitness (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let rest := fs.eraseIdx slot
  let shift := h * p
  if target < shift then none else
    let ds := sortDivisors 20 (divisorsAtMost rest 1024)
    let seed := smallPrefix 1024 ds
    let target := target - shift
    let chosen ← greedyWitness rest seed (subsetBits seed) 64 (number rest) target
    pure (if shift = 0 then chosen else shift :: chosen)

def sparseHintedWitnessOk (fs : Coordinates) (slot h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match sparseHintedWitness fs slot h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem sparseHintedWitnessOk_closes {b : Box} {slot h : ℕ}
    (hok : sparseHintedWitnessOk b.minimum slot h = true) : b.Closed := by
  unfold sparseHintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

/-- Suggest only those adjoining weights needed by a specified interval
endpoint. The additional strict lower bound keeps them above the seed. -/
def sparseGrowth (fs : Coordinates) (low seedMax target : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, hi, previous =>
    if target ≤ hi then some [] else
      let bound := hi + 1 - low
      let value := largestDivisorUpTo fs (min (number fs - 1) bound)
      if value ≤ seedMax || value ≤ previous then none
      else (sparseGrowth fs low seedMax target fuel (hi + value) value).map (value :: ·)

def sparseIntervalWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  let ds := sortDivisors 20 (divisorsAtMost fs 1024)
  let seed := smallPrefix 1024 ds
  let bits := subsetBits seed
  if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
  else
    let low := effectiveLow bits seed.sum
    let high := seed.sum - low
    if target < low || high < low then none else do
      let growth ← sparseGrowth fs low (seed.getLast?.getD 0) target 64 high 0
      let (large, rest) := peelGrowth low growth.reverse (high + growth.sum) target
      if bits.testBit rest then some (large ++ bitWitness seed rest) else none

def sparseWitnessHint (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let shift := p * h
  if target < shift then none else
    let ds ← sparseIntervalWitness (fs.eraseIdx slot) (target - shift)
    pure (if shift = 0 then ds else shift :: ds)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Return the largest weight at most the cap and the unexamined tail. -/
def takeLargestWeight (cap : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], best => (best, [])
  | d :: ds, best =>
    if d ≤ cap then takeLargestWeight cap ds d else (best, d :: ds)

def scanGrowth (low target : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, high, ds =>
    if target ≤ high then some []
    else
      let (d, rest) := takeLargestWeight (high + 1 - low) ds 0
      if d = 0 then none
      else (scanGrowth low target fuel (high + d) rest).map (d :: ·)

/-- Reuse the sorted divisor list across all growth steps of one interval.
The caller checks the resulting weights and overlap inequalities. -/
def sortedGrowth (fs : Coordinates) (low seedMax target high : ℕ) : Option (List ℕ) :=
  if target ≤ high then some [] else
    let ds := (sortedDivisors fs).dropWhile (· ≤ seedMax)
    scanGrowth low target 96 high (ds.takeWhile (· < number fs))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def coordinateGap : Coordinates → ℕ
  | [] => 0
  | (p, e) :: xs => layeredGapBound (number xs) p (divisorSum xs) (coordinateGap xs) e

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem coordinateGap_sound {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∃ ds : List ℕ, ds.Nodup ∧ ds.toFinset = (number fs).properDivisors ∧
      PrefixGapBound (coordinateGap fs) ds := by
  induction fs with
  | nil => exact ⟨[], by simp [number, PrefixGapBound]⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have htail : PrimeCoordinates xs :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have hp := hv.1 (p, e) (by simp)
    have hf := hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp htail.1
      (fun x hx => Nat.ne_of_lt ((List.pairwise_cons.mp hv.2).1 x hx)))
    obtain ⟨ds, hn, hd, hg⟩ := ih htail
    refine ⟨primePowerProperDivisorList (number xs) p e ds, ?_⟩
    simpa only [coordinateGap, number_cons, mul_comm (p ^ e), ← divisorSum_eq htail] using
      layeredGapBound_sound (e := e) (number_pos htail.1) hp hf hn hd hg

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

private theorem properSum_coordinatePower {rest : Coordinates} {p : ℕ}
    (hv : PrimeCoordinates rest) (hp : p.Prime) (hf : ¬ p ∣ number rest) (e : ℕ) :
    ∑ d ∈ (number rest * p ^ e).properDivisors, d =
      divisorSum rest * powerSum p e - number rest * p ^ e := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest * p ^ e)
  rw [((hp.coprime_iff_not_dvd.mpr hf).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, ← powerSum_eq_sum, ← divisorSum_eq hv] at hs
  omega

def liftCoverOk (fs : Coordinates) (p e a : ℕ) (data : CentralCoverData) : Bool :=
  let rest := fs.erase (p, e)
  let u := number rest
  let s := divisorSum rest
  let m := u * p ^ a
  let T := s * powerSum p a - m
  let v := p ^ (a + 1)
  data.ok m T &&
    decide (a ≤ e ∧ 0 < data.low ∧
      v * coordinateGap rest + 2 * data.low ≤ T + 1 ∧
      m + 2 * data.low ≤ T + v * (s - u) + 1)

/-- A small central certificate at one exponent verifies the interval for
the original core. The cofactor gap bound is evaluated arithmetically. -/
theorem liftCoverOk_sound {fs : Coordinates} {p e a : ℕ} {data : CentralCoverData}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) (h : liftCoverOk fs p e a data = true) :
    Covered (number fs).properDivisors data.low (divisorSum fs - number fs - data.low) := by
  obtain ⟨hrest, hp, hf, hnum⟩ := erase_coordinate hv hm
  let rest := fs.erase (p, e)
  obtain ⟨ds, hd, hds, hgap⟩ := coordinateGap_sound hrest
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsum := properSum_coordinatePower hrest hp hf a
  have hcover := CentralCoverData.sound hsum h.1
  have hcofactor : ∑ d ∈ (number rest).properDivisors, d = divisorSum rest - number rest := by
    have ht := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest)
    rw [← divisorSum_eq hrest] at ht
    dsimp [rest] at ht ⊢
    omega
  have hraised := cover_raise_coprime_prime_power_add (a := a)
    (number_pos hrest.1) hp hf h.2.2.1 hd hds hgap
    (by rw [hsum]; exact hcover) (by rw [hsum]; exact h.2.2.2.1)
    (by rw [hsum, hcofactor]; exact h.2.2.2.2) (e - a)
  rw [Nat.add_sub_of_le h.2.1, ← hnum] at hraised
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hT
  rw [show divisorSum fs - number fs = ∑ d ∈ (number fs).properDivisors, d by omega]
  exact hraised

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

/-- The two initial rational budget tests, cleared of denominators. -/
def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

/-- Follow the actual prime-power tail of a primitive abundant completion.
Every unfinished prefix is deficient, which supplies the fresh-prime bound
at each step. The two division-free budget inequalities remain valid as the
prefix grows. -/
theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover


end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems
end

section
/-! Integer budgets for switching between two orders of adjacent divisor layers. -/

namespace OddWeirdSubproblems

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A jump covers every possible head prime in the skipped interval. -/
theorem close_jump_next {ss : List Slot} {p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).Closed)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem forall₂_append_singleton {ss : List Slot} {s : Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits (ss ++ [s]) xs) :
    ∃ as x, xs = as ++ [x] ∧ List.Forall₂ Slot.Fits ss as ∧ s.Fits x := by
  induction ss generalizing xs with
  | nil =>
    simp only [List.nil_append, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
    obtain ⟨x, _, hx, rfl, rfl⟩ := h
    exact ⟨[], x, rfl, .nil, hx⟩
  | cons t ss ih =>
    simp only [List.cons_append, List.forall₂_cons_left_iff] at h
    obtain ⟨x, xs, hx, hxs, rfl⟩ := h
    obtain ⟨as, y, rfl, ht, hy⟩ := ih hxs
    exact ⟨x :: as, y, rfl, .cons hx ht, hy⟩

/-- When the fresh prime is small, the minimum with exponent one is already
nondeficient. A pseudoperfect certificate for that minimum closes the entire
box, including all greater exponents of the fresh or old primes. -/
theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_empty_of_composites {ss : List Slot} {r lo hi : ℕ}
    (h : ((List.range (hi - lo)).all (fun i => decide ((lo + i).minFac ≠ lo + i))) = true) :
    HeadRangeClosed ss r lo hi := by
  intro q hlo hhi hp _
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have hbad := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hbad
  exact (hbad hp.minFac_eq).elim

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem headRange_nondeficient_prefix {ss : List Slot} {r lo hi m s : ℕ}
    (hr : 0 < r) (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hcut : (2 * m - s) * (hi - 1) ≤ s) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi _ _
  apply close_nondeficient_squarefree_prefix hr
  rw [hm, hs, Nat.mul_add, Nat.mul_one]
  have hq : q ≤ hi - 1 := by omega
  have h₁ := (Nat.mul_le_mul_left (2 * m - s) hq).trans hcut
  have h₂ := Nat.mul_le_mul_right q (show 2 * m ≤ 2 * m - s + s by omega)
  rw [Nat.add_mul] at h₂
  omega

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem sigma_after_head (ss : List Slot) (q : ℕ) :
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = divisorSum (ss.map Slot.minimum) * (1 + q) := by
  rw [List.map_append, divisorSum_append]
  simp [divisorSum, powerSum, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add] 
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def zeroRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits &&& (2 ^ mid - 1) = 0 then zeroRun fuel bits mid
    else zeroRun fuel bits lo

def bitRunsAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, bits, offset =>
    if bits = 0 then []
    else
      let first := zeroRun 11 bits 0
      let start := bits >>> first
      let mask := 2 ^ (1025 - (offset + first)) - 1
      let missing := mask ^^^ (start &&& mask)
      let count := if missing = 0 then 1025 - (offset + first) else zeroRun 11 missing 0
      let low := offset + first
      let next := low + count
      if count = 0 then []
      else (low, next - 1) :: bitRunsAux fuel (start >>> count) next

def bitRuns (bits size : ℕ) : List (ℕ × ℕ) :=
  bitRunsAux size (bits &&& (2 ^ size - 1)) 0 |>.map (fun (a, b) => (a, min b (size - 1)))

def makeCoverage (fs : Coordinates) : CoreCoverage :=
  let proper := (sortedDivisors fs).dropLast
  let small := smallPrefix 1024 proper
  let bits := subsetBits small
  let a := effectiveLow bits small.sum
  let b := small.sum - a
  let growing := if a ≤ b then growPrefix a b (proper.drop small.length) else []
  ⟨proper, small, growing, a, b, if a ≤ b then [⟨0, a, b + growing.sum⟩] else []⟩

def IntervalSource.endpoints (c : CoreCoverage) (t : IntervalSource) : ℕ × ℕ :=
  if t.kind = 2 then (c.proper.sum - t.high, c.proper.sum - t.low)
  else (t.low, t.high)

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

theorem intervalSource_ok_covers {n : ℕ} {c : CoreCoverage} {t : IntervalSource}
    (h : t.ok n c = true) :
    Covered n.properDivisors (t.endpoints c).1 (t.endpoints c).2 := by
  unfold IntervalSource.ok at h
  by_cases h0 : t.kind = 0
  · simp only [if_pos h0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false]
    have hcv := cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2
    intro x hx hy
    exact hcv x (h.2.1.trans hx) (hy.trans h.2.2)
  by_cases h1 : t.kind = 1
  · simp only [if_neg h0, if_pos h1, Bool.and_eq_true] at h
    simpa only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false] using
      (cover_of_validated_bits h.1 h.2)
  by_cases h2 : t.kind = 2
  · simp only [if_neg h0, if_neg h1, if_pos h2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, if_pos h2]
    apply cover_reflected_bits h.1.1.1.1 _ (tightlySorted_nodup h.1.1.1.2) h.1.2 h.2.1 h.2.2
    intro x hx
    apply List.mem_toFinset.mpr
    have hx' := List.mem_toFinset.mp hx
    rw [h.1.1.2] at hx'
    exact List.mem_of_mem_take hx'
  · simp [h0, h1, h2] at h

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

def sweepIntervalOk (n s first stop : ℕ) (c : CoreCoverage) (a : SweepInterval) : Bool :=
  let (low, high) := a.source.endpoints c
  let slope := 2 * n - s + a.multiple
  a.source.ok n c &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ low + a.shift + slope * (stop - 1) ≤ s)

theorem sweepIntervalOk_closes {ss : List Slot} {first stop : ℕ}
    {c : CoreCoverage} {a : SweepInterval}
    (h : sweepIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop c a = true) : HeadRangeClosed ss 0 first stop := by
  dsimp [sweepIntervalOk] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (intervalSource_ok_covers h.1) h.2.2.2.2.1 h.2.2.2.2.2

def bestSweepFrom (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) (sources : List IntervalSource) : Option SweepInterval :=
  ([0, 1] ++ ss.map Slot.prime).foldl (fun best h =>
    sources.foldl (fun best source =>
      let (lo, hi) := IntervalSource.endpoints c source
      let slope := 2 * n - s + h
      [0, n].foldl (fun best shift =>
        let endAt := min stop ((s - (lo + shift)) / slope + 1)
        if first < endAt && lo + shift ≤ s && s ≤ hi + shift + slope * first &&
          (best.map SweepInterval.remainUntil).getD first < endAt
        then some ⟨source, h, shift, endAt⟩
        else best) best) best) none

def bestSweepInterval (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) : Option SweepInterval :=
  (bestSweepFrom n s first stop ss c c.central).orElse (fun _ =>
    let runs := bitRuns (subsetBits c.small) (c.small.sum + 1)
    let sources := runs.map (fun (l, h) => ⟨1, l, h⟩) ++
      runs.map (fun (l, h) => ⟨2, l, h⟩)
    bestSweepFrom n s first stop ss c sources)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def minimumAutoOk (fallback : ℕ → List ℕ) (b : Box) : Bool :=
  minimumOk fallback b || automaticWitnessOk b.minimum

theorem minimumAutoOk_closes {fallback : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumAutoOk fallback b = true) : b.Closed := by
  rcases Bool.or_eq_true_iff.mp h with hm | hw
  · exact minimumOk_closes hnondef hm
  · exact automaticWitnessOk_closes hw

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

def sweepStep (fallback : ℕ → List ℕ) (ss : List Slot)
    (c : CoreCoverage) (first stop : ℕ) : Option ℕ :=
  let fs := ss.map Slot.minimum
  let n := number fs
  let s := divisorSum fs
  match bestSweepInterval n s first stop ss c with
  | some a =>
    if sweepIntervalOk n s first a.remainUntil c a then some a.remainUntil else none
  | none =>
    if first % 2 = 0 || first.minFac ≠ first then some (first + 1)
    else
      let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
      if 2 * number b.minimum ≤ divisorSum b.minimum && minimumAutoOk fallback b
      then some (first + 1)
      else none

theorem sweepStep_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {first stop next : ℕ}
    (h : sweepStep fallback ss c first stop = some next) :
    HeadRangeClosed ss 0 first next := by
  unfold sweepStep at h
  dsimp only at h
  split at h
  · next a ha =>
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      exact sweepIntervalOk_closes ‹_›
    · contradiction
  · split at h
    · next hc =>
      have eq := Option.some.inj h
      rw [← eq]
      apply headRange_single
      intro hp ho
      have hc' : first % 2 = 0 ∨ first.minFac ≠ first := by simpa using hc
      rcases hc' with he | hn
      · obtain ⟨k, hk⟩ := ho
        omega
      · exact (hn hp.minFac_eq).elim
    · split at h
      · next hb =>
        have eq := Option.some.inj h
        rw [← eq]
        apply headRange_single
        intro _ _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact minimumAutoOk_closes hb.1 hb.2
      · contradiction

def sweepReplay (fallback : ℕ → List ℕ) (ss : List Slot) (c : CoreCoverage)
    (stop : ℕ) : ℕ → ℕ → Bool
  | 0, first => decide (stop ≤ first)
  | fuel + 1, first =>
    if stop ≤ first then true
    else match sweepStep fallback ss c first stop with
    | none => false
    | some next => decide (first < next) && sweepReplay fallback ss c stop fuel next

theorem sweepReplay_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {fuel first stop : ℕ}
    (h : sweepReplay fallback ss c stop fuel first = true) :
    HeadRangeClosed ss 0 first stop := by
  induction fuel generalizing first with
  | zero =>
    simp only [sweepReplay, decide_eq_true_eq] at h
    intro q hqlo hqhi
    omega
  | succ fuel ih =>
    rw [sweepReplay] at h
    split at h
    · intro q hqlo hqhi
      omega
    split at h
    · contradiction
    · next next hstep =>
      exact headRange_join (sweepStep_sound hstep) (ih (Bool.and_eq_true_iff.mp h).2)

def closeSweepOk (fallback : ℕ → List ℕ) (ss : List Slot) (fuel first stop : ℕ) : Bool :=
  let fs := ss.map Slot.minimum
  let c := makeCoverage fs
  match bestDeletionBound ss stop with
  | some (i, jump) =>
    if first < jump then
      let ds := decrement fs i
      let z := number ds
      let t := divisorSum ds
      decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (jump - 1) ≤ t) &&
        sweepReplay fallback ss c stop fuel jump
    else sweepReplay fallback ss c stop fuel first
  | none => sweepReplay fallback ss c stop fuel first

theorem closeSweepOk_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {fuel first stop : ℕ} (h : closeSweepOk fallback ss fuel first stop = true) :
    HeadRangeClosed ss 0 first stop := by
  unfold closeSweepOk at h
  dsimp only at h
  split at h
  · next i jump heq =>
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact headRange_join (headRange_decrement_nondeficient h.1.1 rfl rfl h.1.2.1 h.1.2.2)
        (sweepReplay_sound h.2)
    · exact sweepReplay_sound h
  · exact sweepReplay_sound h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

theorem sweep_threshold_closes {ss : List Slot} {p r : ℕ} {fallback : ℕ → List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      closeSweepOk fallback ss 5000 p (nextThreshold b) = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact closeSweepOk_sound (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def wideReplay (fallback : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumAutoOk fallback b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then closeSweepOk fallback b.slots 5000 b.next (nextThreshold b) else true) &&
      wideReplay fallback cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        wideReplay fallback cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          wideReplay fallback cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem wideReplay_closes {fallback : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : wideReplay fallback cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [wideReplay] at h
  | succ fuel ih =>
    rw [wideReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumAutoOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply sweep_threshold_closes (fallback := fallback) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

def literalSweepOk (ss : List Slot) (stop : ℕ) : ℕ → List SweepAction → Bool
  | first, [] => decide (stop ≤ first)
  | first, a :: acts =>
    sweepActionOk ss first a && literalSweepOk ss stop (a.stop first) acts

theorem literalSweepOk_closes {ss : List Slot} {first stop : ℕ} {acts : List SweepAction}
    (h : literalSweepOk ss stop first acts = true) : HeadRangeClosed ss 0 first stop := by
  induction acts generalizing first with
  | nil =>
    simp only [literalSweepOk, decide_eq_true_eq] at h
    intro q hlo hhi
    omega
  | cons a acts ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    exact headRange_join (sweepActionOk_closes ha) (ih ht)

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

theorem literal_threshold_closes {ss : List Slot} {p r : ℕ} {acts : List SweepAction}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      literalSweepOk ss (nextThreshold b) p acts = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact literalSweepOk_closes (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

def literalReplay (inputs : LiteralInputs) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk (fun _ => inputs.point b) b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then literalSweepOk b.slots (nextThreshold b) b.next (inputs.sweep b) else true) &&
      literalReplay inputs cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        literalReplay inputs cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if mayBeOddPrime b.next then
          literalReplay inputs cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem literalReplay_closes {inputs : LiteralInputs} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : literalReplay inputs cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [literalReplay] at h
  | succ fuel ih =>
    rw [literalReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply literal_threshold_closes (acts := inputs.sweep ⟨ss, p, r + 1⟩) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Recover a short interval proof using a selected shift and endpoint. The
arithmetic checker subsequently verifies every generated divisor and sum. -/
def recoverInterval (fs : Coordinates) (first h shift : ℕ) : Option LiteralInterval :=
  let n := number fs
  let s := divisorSum fs
  let d := 2 * n - s
  let candidates := sortDivisors 20 (divisorsAtMost fs (min 1024 (n - 1)))
  let seed := smallPrefix 1024 candidates
  let lo := effectiveLow (subsetBits seed) seed.sum
  let hi := seed.sum - lo
  let goal := s - (shift + (d + h) * first)
  (sparseGrowth fs lo (seed.getLast?.getD 0) goal 96 hi 0).map (fun ds =>
    ⟨seed, ds, lo, hi, h, shift⟩)

theorem recoverInterval_closes {ss : List Slot} {first stop h shift : ℕ}
    (hcheck : match recoverInterval (ss.map Slot.minimum) first h shift with
      | none => false
      | some cert => sweepActionOk ss first (.interval stop cert)) :
    HeadRangeClosed ss 0 first stop := by
  split at hcheck
  · contradiction
  · exact sweepActionOk_closes (by simpa using hcheck)

def packedIndexWitness (fs : Coordinates) (slot h : ℕ) : List ℕ :=
  let n := number fs
  let s := divisorSum fs
  (sparseHintedWitness fs slot h (s - 2 * n)).getD [] |> sortDivisors 30

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Read a bounded base-128 natural number from a byte list. -/
def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

/-- Read a backward copy with the overlap semantics used by LZ compressors. -/
def copyFromBuffer : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, buf => some buf
  | n + 1, distance, buf => do
    if distance = 0 || buf.size < distance then none else
      let byte ← buf[buf.size - distance]?
      copyFromBuffer n distance (buf.push byte)

/-- Token 0 is followed by a run of literal bytes, token 1 by a backward
distance and copy length. The checker validates the resulting mathematical
certificates regardless of how this byte stream was produced. -/
def expandTokens : ℕ → List ℕ → Array ℕ → Option (Array ℕ)
  | 0, [], buf => some buf
  | 0, _, _ => none
  | _ + 1, [], buf => some buf
  | fuel + 1, token :: rest, buf =>
    if token = 0 then do
      let (n, bytes) ← readVarNat 64 rest
      if bytes.length < n then none else
        expandTokens fuel (bytes.drop n) (buf ++ (bytes.take n).toArray)
    else if token = 1 then do
      let (distance, rest) ← readVarNat 64 rest
      let (n, tail) ← readVarNat 64 rest
      let buf ← copyFromBuffer n distance buf
      expandTokens fuel tail buf
    else none

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

/-- Use one packed natural for the backward-copy window. The replay checks
the values obtained from the decoder before using them as certificates. -/
def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

def decodeSweep : ℕ → List ℕ → Option (List SweepAction × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (action, rest) ← decodeSweepAction bs
    let (actions, rest) ← decodeSweep n rest
    pure (action :: actions, rest)

def decodeWitnessRows : ℕ → ℕ → List ℕ → Option (List (ℕ × List ℕ) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (ds, rest) ← readLengthPrefixed rest
    let (rows, rest) ← decodeWitnessRows count value rest
    pure ((value, ds) :: rows, rest)

def decodeSweepRows :
    ℕ → ℕ → List ℕ → Option (List ((ℕ × ℕ) × List SweepAction) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (first, rest) ← readVarNat 64 rest
    let (size, rest) ← readVarNat 64 rest
    let (acts, rest) ← decodeSweep size rest
    let (rows, rest) ← decodeSweepRows count value rest
    pure (((value, first), acts) :: rows, rest)

/-- The typed checker receives the decoded data and verifies every rule. A
missing row gives an empty payload and can pass only when that payload itself
justifies the requested closure. -/
def unpackedInputs (raw : List ℕ) : Option LiteralInputs := do
  let (pointCount, rest) ← readVarNat 64 raw
  let (points, rest) ← decodeWitnessRows pointCount 0 rest
  let (sweepCount, rest) ← readVarNat 64 rest
  let (sweeps, []) ← decodeSweepRows sweepCount 0 rest | none
  pure ⟨fun b => (points.lookup (number b.minimum)).getD [],
    fun b => (sweeps.lookup (number b.minimum, b.next)).getD []⟩

def packedInputs (count value : ℕ) : Option LiteralInputs := do
  let data ← expandTokens count (bytesFromNat count value) #[]
  unpackedInputs data.toList

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Decode the factor and shift hint for a sparse point witness. -/
def decodePoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  pure (packedIndexWitness fs i h, rest)

/-- The old rules close a minimum without using a payload when the number
is perfect, an extension is required, or a deletion is nondeficient. -/
def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

def decodeStreamAction (b : Box) (first top : ℕ) (bs : List ℕ) :
    Option (SweepAction × List ℕ) := do
  let (tag, rest) ← readVarNat 64 bs
  if tag = 0 then
    let (gap, rest) ← readVarNat 64 rest
    pure (.composite (first + gap), rest)
  else if tag = 1 then
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) rest
    pure (.point ds, rest)
  else
    let selector := (tag - 2) / 2
    let useCore := selector % 2
    let j := selector / 2
    let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
    let n := number b.minimum
    let s := divisorSum b.minimum
    let shift := if useCore = 0 then 0 else n
    let candidates := sortDivisors 20 (divisorsAtMost b.minimum (min 1024 (n - 1)))
    let seed := smallPrefix 1024 candidates
    let lo := effectiveLow (subsetBits seed) seed.sum
    let hi := seed.sum - lo
    let slope := 2 * n - s + h
    let stop := min top ((s - shift - lo) / slope + 1)
    if (tag - 2) % 2 = 0 then
      let goal := s - (shift + slope * first)
      let ds ← sortedGrowth b.minimum lo (seed.getLast?.getD 0) goal hi
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)
    else
      let (ds, rest) ← decodeRankDivisors b.minimum rest
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

def streamReplay (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else do
      let (closed, data) ← prune.verify b data
      if closed then some data
      else if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
      else if b.upperNum ≤ 2 * b.upperDen then some data
      else if 0 < b.remaining && b.next < nextThreshold b then
        (if b.remaining = 1 then consumeWholeSweep readSweep b (nextThreshold b) data else some data).bind
          (streamReplay readPoint readSweep prune cut fuel {b with next := nextThreshold b})
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
      | some (i, s) => do
        if s.fixed then none else
          let data ← streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with fixed := true}} data
          streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
      | none =>
        match b.remaining with
        | 0 => none
        | r + 1 => do
          let data ← streamReplay readPoint readSweep prune cut fuel ⟨b.slots, b.next + 2, r + 1⟩ data
          if mayBeOddPrime b.next then
            streamReplay readPoint readSweep prune cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
          else some data

theorem stream_threshold_closes {readSweep : SweepVerifier} {ss : List Slot} {p r : ℕ} {data : List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 → ∃ tail,
      let b : Box := ⟨ss, p, 1⟩
      consumeWholeSweep readSweep b (nextThreshold b) data = some tail)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero =>
    obtain ⟨tail, h⟩ := hcheck rfl
    exact consumeWholeSweep_closes h q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

theorem streamReplay_closes
    {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : streamReplay readPoint readSweep prune cut fuel b data = some tail) :
    b.Closed := by
  induction fuel generalizing b data tail with
  | zero => simp [streamReplay] at h
  | succ fuel ih =>
    rw [streamReplay] at h
    split at h
    · exact hcut b ‹_›
    obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
    cases closed
    · simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact consumeMinimum_closes ‹_› h
      next hnondef =>
        split at h
        · exact close_of_upperNum_le hlo ‹_›
        split at h
        next hguard =>
          obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => exact (Nat.lt_irrefl 0 hr).elim
          | succ r =>
            have hnd : divisorSum (ss.map Slot.minimum) <
                2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
            have hs : ∃ mid,
                (if r + 1 = 1 then consumeWholeSweep readSweep ⟨ss, p, r + 1⟩
                  (nextThreshold ⟨ss, p, r + 1⟩) input else some input) = some mid ∧
                streamReplay readPoint readSweep prune cut fuel ⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ mid = some tail :=
              Option.bind_eq_some_iff.mp h
            obtain ⟨mid, hmid, hend⟩ := hs
            apply stream_threshold_closes (readSweep := readSweep) (data := input) hnd _
              (ih (hlo.trans hnext) (nextThreshold_odd _) hend)
            intro heq
            subst r
            exact ⟨mid, by simpa using hmid⟩
        next =>
          split at h
          next i s hs =>
            have hi : b.slots[i]? = some s := by
              obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
              cases hg : b.slots[j]? <;> simp_all
            split at h
            · contradiction
            · have hf : s.fixed = false := by simp_all
              obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
              exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
          next =>
            rcases b with ⟨ss, p, r⟩
            cases r with
            | zero => contradiction
            | succ r =>
              obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
              have hodd' : Odd (p + 2) := by
                obtain ⟨k, hk⟩ := hodd
                exact ⟨k + 1, by dsimp at hk; omega⟩
              have hlo' : 1 < p + 2 := by dsimp at hlo; omega
              apply close_split_next hodd (ih hlo' hodd' hskip)
              intro hp
              exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
    · exact prune.sound hprune

theorem checkUnpackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : streamReplay readPoint readSweep prune cut fuel b (bytesFromNat count value) = some []) : b.Closed :=
  streamReplay_closes hcut hlo hodd h

def checkPacked (readPoint : PointReplay) (readSweep : SweepVerifier)
    (cut : Box → Bool) (fuel : ℕ) (b : Box) (count value : ℕ) (prune : BranchPruning := .none) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some raw => match streamReplay readPoint readSweep prune cut fuel b raw with
    | some [] => true
    | _ => false

theorem checkPackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep cut fuel b count value prune = true) : b.Closed := by
  unfold checkPacked at h
  split at h
  · contradiction
  · split at h
    · exact streamReplay_closes hcut hlo hodd ‹_›
    · contradiction

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

theorem checkPackedCuts {readPoint : PointReplay} {readSweep : SweepVerifier}
    {b : Box} {cuts : List Box} (prune : BranchPruning) (hcuts : ClosedCuts cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep (fun q => cuts.any (boxEqual q)) fuel b count value prune = true) :
    b.Closed := by
  apply checkPackedBlock (readSweep := readSweep) (prune := prune) _ hlo hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  have hqc := (boxEqual_iff_eq q c).mp he
  subst c
  exact hcuts.closedOfMem hc

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

def centralCoverFromGrowth (fs : Coordinates) (growth : List ℕ) : CentralCoverData :=
  let ds := divisorsAtMost fs (min 1024 (number fs - 1))
  let seed := smallPrefix 1024 (sortDivisors 20 ds)
  let low := effectiveLow (subsetBits seed) seed.sum
  ⟨seed, growth, low, seed.sum - low⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

def liftedSweepStep (b : Box) (first stop h shift p e a : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  liftCoverOk fs p e a data &&
    decide (s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧
      (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem liftedSweepStep_closes {b : Box} {first stop h shift p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : liftedSweepStep b first stop h shift p e a data = true) :
    HeadRangeClosed b.slots 0 first stop := by
  simp only [liftedSweepStep, Bool.and_eq_true, decide_eq_true_eq] at hok
  apply headRange_of_valid_core
  intro hv
  exact headRange_squarefree rfl rfl hok.2.1 hok.2.2.1 hok.2.2.2.1
    (liftCoverOk_sound hv hmem hok.1) hok.2.2.2.2.1 hok.2.2.2.2.2

def readCentralCover (guided : Bool) (fs : Coordinates) (input : List ℕ) :
    Option (CentralCoverData × List ℕ) :=
  if guided then do
    let (growth, tail) ← decodeRankDivisors fs input
    pure (centralCoverFromGrowth fs growth, tail)
  else some (buildCentralCover fs, input)

private def certifiedLiftedAction (b : Box) (first top selector : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (slot, rest) ← readVarNat 64 data
  let (gap, rest) ← readVarNat 64 rest
  let (p, e) ← b.minimum[slot / 8]?
  let base := (p, slot % 8) :: b.minimum.erase (p, e)
  let (cert, rest) ← readCentralCover (decide (32 ≤ selector)) base rest
  let j := (selector % 32) / 2
  let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
  let shift := (selector % 2) * number b.minimum
  let stop := min top (first + gap)
  if liftedSweepStep b first stop h shift p e (slot % 8) cert then some (stop, rest) else none

private theorem certifiedLiftedAction_sound {b : Box} {first top selector stop : ℕ} {data tail : List ℕ}
    (hc : certifiedLiftedAction b first top selector data = some (stop, tail)) :
    HeadRangeClosed b.slots 0 first stop := by
  unfold certifiedLiftedAction at hc
  obtain ⟨⟨slot, rest⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨gap, rest'⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨p, e⟩, hslot, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨cert, rest''⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  have hm := List.mem_of_getElem? hslot
  generalize hok : liftedSweepStep b first (min top (first + gap)) _ _ p e (slot % 8) cert = ok at hc
  cases ok
  · contradiction
  · have he : min top (first + gap) = stop := by simpa using congrArg (Option.map Prod.fst) hc
    exact he ▸ liftedSweepStep_closes hm hok

def liftedSweep : SweepVerifier where
  run b first top data := do
    let (tag, rest) ← readVarNat 64 data
    if tag < 32 then (SweepVerifier.ofActions decodeStreamAction).run b first top data
    else certifiedLiftedAction b first top (tag - 32) rest
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact (SweepVerifier.ofActions decodeStreamAction).sound h
    · exact certifiedLiftedAction_sound h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

/-- In particular, the fixed modulus persists at each intermediate prefix
formed by adjoining the first \(j\) coordinates of the fresh tail. -/
theorem paletteModulus_dvd_take {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) (j : ℕ) :
    paletteModulus b ∣ 2 * number (xs ++ ys.take j) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys.take j) :=
  paletteModulus_dvd_append hmatch.1 (ys.take j)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

/-- Central coverage, low subset sums, and the arithmetic budgets exclude
every weird completion of the box. -/
theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

def paletteBudgetsOk : Box → ℕ → CentralCoverData → Bool :=
  paletteBudgetsOkWith false

theorem paletteBudgetsOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOk b G data = true) : b.Closed :=
  paletteBudgetsOkWith_closes hdata hok

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

def paletteWithOk (b : Box) (G : ℕ) (data : CentralCoverData) : Bool :=
  data.ok (number b.minimum) (divisorSum b.minimum - number b.minimum) && paletteBudgetsOk b G data

theorem paletteWithOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hok : paletteWithOk b G data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  exact ⟨CentralCoverData.sound (properSum_of_validCoordinates hv) hdata, CentralCoverData.seed_sound hdata⟩

def paletteLiftOk (b : Box) (G p e a : ℕ) (data : CentralCoverData) : Bool :=
  liftCoverOk b.minimum p e a data && paletteBudgetsOk b G data

theorem paletteLiftOk_closes {b : Box} {G p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : paletteLiftOk b G p e a data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  have hc := liftCoverOk_sound hv hmem hdata
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at hdata
  obtain ⟨_, _, _, heq⟩ := erase_coordinate hv hmem
  obtain ⟨hsnd, hsub⟩ := CentralCoverData.seed_sound hdata.1
  have hdiv : number (b.minimum.erase (p, e)) * p ^ a ∣ number b.minimum := by
    rw [heq]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p hdata.2.1)
  exact ⟨hc, hsnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdiv)⟩

def paletteOk (b : Box) (G : ℕ) : Bool := paletteWithOk b G (buildCentralCover b.minimum)

theorem paletteOk_closes {b : Box} {G : ℕ} (h : paletteOk b G = true) : b.Closed :=
  paletteWithOk_closes h

end OddWeirdSubproblems
end

section
/-! Build a central interval from a short prefix of a box's known factors. -/

namespace OddWeirdSubproblems

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data


theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

def prefixPaletteOk : Box → ℕ → ℕ → Bool := prefixPaletteOkWith false

theorem prefixPaletteOk_closes {b : Box} {G k : ℕ} (hok : prefixPaletteOk b G k = true) :
    b.Closed := prefixPaletteOkWith_closes hok

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open scoped BigOperators

/-- The prime factorization of `n` as an increasing list of prime and exponent pairs. -/
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/
theorem exists_primeCoordinates {n : ℕ} (hn : n ≠ 0) :
    ∃ xs : List (ℕ × ℕ),
      xs.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 ∧ (Odd n → Odd x.1)) ∧
      xs.length = n.primeFactors.card ∧
      (xs.map (fun x => x.1 ^ x.2)).prod = n ∧
      (xs.map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
        ArithmeticFunction.sigma 1 n := by
  refine ⟨primeCoordinates n, primeCoordinates_pairwise n, ?_,
    primeCoordinates_length n, primeCoordinates_prod hn, primeCoordinates_sigma hn⟩
  intro x hx
  exact ⟨(primeCoordinates_prime_pos hx).1, (primeCoordinates_prime_pos hx).2,
    fun ho => primeCoordinates_odd ho hx⟩

/-- The first two coordinates in the branch with exact valuation one at three
and a factor of five. All remaining coordinates start at seven. -/
theorem primeCoordinates_three_one_five {n : ℕ} (hodd : Odd n)
    (hthree : n.factorization 3 = 1) (hfive : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hthree]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn⟩
  have h5' : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have htail (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨hp5, hp'⟩ := Finset.mem_erase.mp hp
    have ⟨hp3, hp''⟩ := Finset.mem_erase.mp hp'
    have hp1 := (Nat.prime_of_mem_primeFactors hp'').one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp'')
    omega
  have h3bound : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (htail p hp)
  have h5bound : ∀ p ∈ tail, 5 ≤ p := fun p hp => (by decide : 5 ≤ 7).trans (htail p hp)
  have hn3 : 3 ∉ insert 5 tail := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · contradiction
    · have := htail 3 h
      omega
  have hn5 : 5 ∉ tail := by
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have hfac : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase h5',
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_,
    Nat.Prime.factorization_pos_of_dvd (by decide) hn hfive, ?_⟩
  · rw [primeCoordinates, hfac, Finset.sort_insert (· ≤ ·) h3bound hn3,
      Finset.sort_insert (· ≤ ·) h5bound hn5]
    simp [hthree]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The product of the least possible distinct odd primes after the slots. -/
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

/-- A root with no fixed coordinates covers every odd integer of the given
support, and the lower product bound rules out sufficiently long supports. -/
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (hsize : B ≤ tailMinimum 3 (k + 1))
    (hroots : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
    {n : ℕ} (hn : n < B) (ho : Odd n) (hw : n.Weird)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨ys, horder, hprime, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hlocal (x : ℕ × ℕ) (hx : x ∈ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 :=
    ⟨(hprime x hx).1, (hprime x hx).2.2 ho, (hprime x hx).2.1⟩
  have ht : TailFits 3 ys := by
    apply tailFits_of_sorted (by decide : 2 < 3) _ hlocal horder
    intro x hx
    have hp := ((hlocal x hx).1.one_lt)
    obtain ⟨a, ha⟩ := (hlocal x hx).2.1
    omega
  have heq : number ys = n := hprod
  have hlength : ys.length ≤ k := by
    by_contra! hl
    have hmono : ∀ s t : ℕ, s ≤ t → ∀ p : ℕ, 0 < p →
        tailMinimum p s ≤ tailMinimum p t := by
      intro s t h
      induction h with
      | refl => intros; rfl
      | @step t h ih =>
        intro p hp
        exact (ih p hp).trans (by
          rw [tailMinimum]
          exact (tailMinimum_mono (show p ≤ p + 2 by omega) t).trans
            (Nat.le_mul_of_pos_left _ hp))
    have hh := hsize.trans ((hmono _ _ (by omega) 3 (by decide)).trans
      (tailMinimum_le_number ht))
    omega
  exact hroots ys.length hlength [] ys ⟨.nil, ht, rfl⟩
    ⟨fun x hx => (hprime x hx).1, horder⟩ (heq.symm ▸ hn)
    (heq.symm ▸ hw) (heq.symm ▸ hproper)

def replayBelow (B : ℕ) (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ number b.minimum * tailMinimum b.next b.remaining then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayBelow B witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayBelow B witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayBelow B witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayBelow B witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

theorem replayBelow_closes {B : ℕ} {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayBelow B witness fuel b = true) :
    b.ClosedBelow B := by
  induction fuel generalizing b with
  | zero => simp [replayBelow] at h
  | succ fuel ih =>
    rw [replayBelow] at h
    split at h
    · exact closeBelow_of_minimum_ge ‹_›
    split at h
    · exact closedBelow_of_closed (minimumOk_closes ‹_› h) B
    split at h
    · exact closedBelow_of_closed (close_of_upperNum_le hlo ‹_›) B
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

def gapOk (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun j => decide ((lo + j).minFac ≠ lo + j))

def floorSteps : List ℕ → Bool
  | p :: q :: ps => gapOk (p + 2) q && floorSteps (q :: ps)
  | _ => true

theorem no_prime_of_gapOk {lo hi q : ℕ} (h : gapOk lo hi = true)
    (hlo : lo ≤ q) (hhi : q < hi) (hp : q.Prime) : False := by
  simp only [gapOk, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hn
  exact hn hp.minFac_eq

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, hx⟩ := ht
    have hq : q ≤ r := Nat.le_of_not_gt fun hlt => no_prime_of_gapOk h hlo hlt hprime
    exact ⟨hq, hpos, hprime, hodd, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (hsteps : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨ht.1, trivial⟩
  | cons r ps ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, _, _, _, _, ht⟩ := ht
      obtain ⟨hg, hnext⟩ := Bool.and_eq_true_iff.mp hsteps
      refine ⟨hpq, ih hnext ?_⟩
      exact tailFits_gap hg (tailFits_weaken (by omega : p + 2 ≤ q + 2) ht)

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

private def roughFloors : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Fang's two starting primes are sufficient below 10^21. The bound uses
the smallest possible ordered support and the limiting prime-power indices. -/
theorem smallOddAbundant_has_three_or_five {n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (ha : n.Abundant) : 3 ∣ n ∨ 5 ∣ n := by
  by_contra! h
  obtain ⟨xs, horder, hcoord, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hnumber : number xs = n := hprod
  have ht : TailFits 7 xs := by
    apply tailFits_of_sorted (by decide : 2 < 7) _ _ horder
    · intro x hx
      have hprime := (hcoord x hx).1
      have ho' := (hcoord x hx).2.2 ho
      have hd : x.1 ∣ n := by
        have hpow : x.1 ^ x.2 ∣ number xs := by
          apply List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have he := (hcoord x hx).2.1
        exact (dvd_pow_self _ he.ne').trans (hnumber ▸ hpow)
      have h3 : x.1 ≠ 3 := fun eq => h.1 (eq ▸ hd)
      have h5 : x.1 ≠ 5 := fun eq => h.2 (eq ▸ hd)
      have hp := hprime.one_lt
      obtain ⟨k, hk⟩ := ho'
      omega
    · intro x hx
      obtain ⟨hp, he, hodd⟩ := hcoord x hx
      exact ⟨hp, hodd ho, he⟩
  have hlen : xs.length ≤ roughFloors.length := by
    by_contra! hl
    have hr : RankFloor (roughFloors ++ [61]) xs :=
      rankFloor_of_steps (by decide +kernel) ht
    have hb := number_ge_floor_product hr (by simp; omega) (fun x hx =>
      ⟨(hcoord x hx).1, (hcoord x hx).2.1⟩)
    have hh : 10 ^ 21 ≤ (roughFloors ++ [61]).prod := by decide +kernel
    rw [hnumber] at hb
    omega
  have hr : RankFloor roughFloors xs := rankFloor_of_steps (by decide +kernel) ht
  have hbound := floorIndex_upper hr hlen (by
    intro p hp
    simp only [roughFloors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hrat : (roughFloors.map limitingIndex).prod < 2 := by decide +kernel
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hcoord x hx).1, horder⟩,
    hnumber, ← Nat.abundancyIndex] at hbound
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (hbound.trans hrat.le)

theorem support_lt_of_floor_product {p B n : ℕ} {ps : List ℕ}
    (hn : n < B) (ho : Odd n) (hp : 2 < p)
    (hfloor : ∀ q ∈ n.primeFactors, p ≤ q)
    (hsteps : floorSteps (p :: ps) = true)
    (hprod : B ≤ (p :: ps).prod) :
    n.primeFactors.card < (p :: ps).length := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits p xs := by
    apply tailFits_of_sorted hp _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨q, e⟩ := x
    exact hfloor q (mem_primeCoordinates.mp hx).1
  have hr := rankFloor_of_steps hsteps ht
  have hlen : xs.length = n.primeFactors.card := primeCoordinates_length n
  have heq : number xs = n := primeCoordinates_prod ho.pos.ne'
  by_contra! hc
  have h := number_ge_floor_product hr (by omega) (fun x hx =>
    ⟨(hlocal x hx).1, (hlocal x hx).2.2⟩)
  omega

private def floorTo61 : List ℕ := 5 :: roughFloors ++ [61]

theorem oddBelow10Pow21_primeFactors_card_le_sixteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) : n.primeFactors.card ≤ 16 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 3 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hmin := hprime.one_lt
    omega
  have h := support_lt_of_floor_product (ps := floorTo61) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h17 : n.primeFactors.card < 17 := by simpa [floorTo61, roughFloors] using h
  omega

theorem coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n) : n.primeFactors.card ≤ 15 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hd
    have hmin := hprime.one_lt
    have hneq : q ≠ 3 := fun heq => h3 (heq ▸ hd)
    omega
  have h := support_lt_of_floor_product (ps := roughFloors ++ [61]) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h16 : n.primeFactors.card < 16 := by simpa [roughFloors] using h
  omega

theorem coprimeThree_oddAbundant_primeFactors_card_ge_seven {n : ℕ} (ho : Odd n)
    (ha : n.Abundant) (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hc
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17, 19] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 6 := by
    have h := primeCoordinates_length n
    change xs.length = n.primeFactors.card at h
    omega
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  have hlt : ([5, 7, 11, 13, 17, 19].map limitingIndex).prod < 2 := by decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (h.trans hlt.le)

/-- Exact ranked bound using the five smallest permitted prime divisors. -/
theorem oddCoprimeThreeAtMostFive_abundancyIndex_le {n : ℕ} (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hc : n.primeFactors.card ≤ 5) :
    n.abundancyIndex ≤ (5 / 4) * (7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 5 := (primeCoordinates_length n).symm ▸ hc
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  exact h.trans (by decide +kernel)

end OddWeirdSubproblems
end

section
/-! Certified dynamic lower bounds for the distinct primes in a tail. -/

namespace OddWeirdSubproblems

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems
end

section
/-! Propagate a divisor interval using the size bound on each fresh prime. -/

namespace OddWeirdSubproblems

open Finset

/-- The next prime is at most the supplied ceiling, since its suffix
contains as many prime factors at least that large as there are floors. -/
def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

/-- A checked table of suffix ceilings verifies the existing interval-lift
inequalities even when the new prime exponents are larger than one. -/
theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩


end OddWeirdSubproblems
end

section
/-! Exclude a small abundance excess by restricting the cofactor to one residue class. -/

namespace OddWeirdSubproblems

/-- If a fixed divisor-sum factor divides both values of the abundance
equation, the two cofactors agree modulo that factor divided by its gcd
with the coefficient. The first member of this class at or above the
cofactor floor gives a lower bound. -/
theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

/-- The bound rejects a hole when its first available residue exceeds
the cofactor ceiling. -/
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)


end OddWeirdSubproblems
end

section
/-! Bounded divisor palettes with certified exclusion of missing low excesses. -/

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

/-- The interval hypotheses for the core and every tail position, together
with one certified cofactor residue for each missing low excess. -/
def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega


end OddWeirdSubproblems
end

section
namespace Rank12ParentReplay
open OddWeirdSubproblems

inductive Tree where
  | size | ratio | primitive
  | palette (k gap : Nat) (ceilings residues : List Nat)
  | exponent (index : Nat) (fixed raised : Tree)
  | prime (taken skipped : Tree)
  | composite (skipped : Tree)
  | cut (index : Nat)

def check (cuts : List Box) : Tree → Box → Bool
  | .size, b => decide (10^21 ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod)
  | .ratio, b => decide (rankedUpperNum b ≤ 2 * rankedUpperDen b)
  | .primitive, b => decide (0 < b.remaining ∧ 2 * number b.minimum ≤ divisorSum b.minimum)
  | .palette k g cs rs, b => cofactorPaletteOk (10^21) b g k cs rs
  | .exponent i fixed raised, b =>
    match b.slots[i]? with
    | none => false
    | some s => !s.fixed &&
      check cuts fixed {b with slots := b.slots.set i {s with fixed := true}} &&
      check cuts raised {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
  | .prime taken skipped, ⟨ss,p,r+1⟩ =>
    check cuts taken ⟨ss ++ [⟨p,1,false⟩],p+2,r⟩ && check cuts skipped ⟨ss,p+2,r+1⟩
  | .composite skipped, ⟨ss,p,r+1⟩ =>
    decide (¬ Nat.Prime p) && check cuts skipped ⟨ss,p+2,r+1⟩
  | .prime .., ⟨_,_,0⟩ | .composite .., ⟨_,_,0⟩ => false
  | .cut i, b =>
    match cuts[i]? with
    | some c => boxEqual b c
    | none => false

theorem sound {cuts : List Box} (closed : ∀ c ∈ cuts, c.ClosedBelow (10^21))
    (t : Tree) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : check cuts t b = true) : b.ClosedBelow (10^21) := by
  induction t generalizing b with
  | size => exact closeBelow_of_ranked_minimum_ge ho (of_decide_eq_true ok)
  | ratio => exact closedBelow_of_closed (close_of_ranked_upper hp ho (of_decide_eq_true ok)) _
  | primitive =>
    obtain ⟨hr,h⟩ := of_decide_eq_true ok
    exact closedBelow_of_closed (close_minimum_with_tail hr h) _
  | palette k g cs rs => exact cofactorPaletteOk_closes ok
  | exponent i fixed raised ihf ihr =>
    simp only [check] at ok
    split at ok
    next => contradiction
    next s hs =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨hf,h₁⟩,h₂⟩ := ok
      apply closeBelow_split_slot hs (by simpa using hf)
      · exact ihf _ hp ho h₁
      · exact ihr _ hp ho h₂
  | prime taken skipped iht ihs =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ihs _ hp' ho' h₂) (fun _ => iht _ hp' ho' h₁)
  | composite skipped ih =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨hn,h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)
  | cut i =>
    simp only [check] at ok
    split at ok
    next c h =>
      have heq := (boxEqual_iff_eq b c).mp ok
      subst c
      exact closed b (List.mem_of_getElem? h)
    next => contradiction

end Rank12ParentReplay
end

namespace RankTwelveExport
open OddWeirdSubproblems
abbrev RawBox := List (ℕ × ℕ × Bool) × ℕ × ℕ
def decode (b : RawBox) : Box :=
  ⟨b.1.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), b.2.1, b.2.2⟩
def fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
def closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
theorem tail_iff (ys : Coordinates) (p : ℕ) :
    (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) p ↔ TailFits p ys := by
  induction ys generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    simp only [List.foldr_cons, TailFits, ih]
theorem fitsBox_iff (b : RawBox) (xs ys : Coordinates) :
    fitsBox b xs ys ↔ (decode b).Matches xs ys := by
  simp only [fitsBox, decode, Box.Matches, List.forall₂_map_left_iff, Slot.Fits, tail_iff]
theorem closed_iff (b : RawBox) :
    closed b ↔ (decode b).ClosedBelow (10^21) := by
  unfold closed Box.ClosedBelow
  simp only [fitsBox_iff, PrimeCoordinates, number]
end RankTwelveExport

open OddWeirdSubproblems Rank12ParentReplay RankTwelveExport

namespace RankTwelveCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1252 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨53,1,true⟩,⟨59,1,true⟩],295,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [595, 823, 2166] [266972801]) (.composite (.prime (.palette 4 4 [592, 815, 2098] [894404197]) (.prime (.palette 4 4 [591, 807, 1971] [402239819]) (.composite (.prime (.palette 4 4 [588, 785, 1831] [261774511]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [580, 761, 1672] [485331257]) (.composite (.composite (.prime (.palette 4 4 [577, 744, 1586] [1016431811]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [571, 731, 1514] [895848841]) (.prime (.palette 4 4 [570, 724, 1464] [387099983]) (.composite (.prime (.palette 4 4 [568, 714, 1392] [576666259]) (.composite (.composite (.prime (.palette 4 4 [565, 701, 1317] [985454293]) (.composite (.composite (.composite (.prime (.palette 4 4 [560, 687, 1248] [613140221]) (.composite (.composite (.prime (.palette 4 4 [557, 676, 1195] [343015559]) (.composite (.composite (.prime (.palette 4 4 [554, 667, 1146] [413079593]) (.composite (.prime (.palette 4 4 [552, 659, 1094] [726265549]) (.composite (.composite (.prime (.palette 4 4 [550, 647, 1045] [491775703]) (.composite (.composite (.composite (.prime (.palette 4 4 [546, 637, 994] [780447551]) (.composite (.prime (.palette 4 4 [544, 628, 942] [731889667]) (.composite (.composite (.composite (.prime (.palette 4 4 [540, 614, 897] [610140203]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [536, 605, 851] [364937380273]) .size) (.prime (.palette 4 4 [535, 597, 824] [299052407]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [531, 589, 790] [154599997]) (.prime (.palette 4 4 [530, 583, 768] [356843939]) (.composite (.composite (.prime (.palette 4 4 [528, 577, 741] [486974693]) (.composite (.prime (.palette 4 4 [526, 570, 712] [770915689]) (.composite (.composite (.prime (.palette 4 4 [524, 561, 684] [692337523]) (.composite (.composite (.composite (.prime (.palette 4 4 [521, 554, 663] [771895451]) (.composite (.prime (.palette 4 4 [519, 550, 649] [754114687]) (.prime (.palette 4 4 [519, 547, 625] [764099549]) (.composite (.prime (.palette 4 4 [517, 538, 594] [882279841]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [513, 526, 565] [98574253]) (.composite (.composite (.composite (.prime (.palette 4 4 [510, 520, 542] [755819861]) (.composite (.prime (.palette 4 4 [509, 514, 525] [549867097]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1253 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨53,1,true⟩,⟨59,1,true⟩],97,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨53,1,true⟩,⟨59,1,true⟩],295,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1252,(by simp)⟩) (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [778, 1843, 22820] [108722549851]) (.palette 4 4 [151, 157, 166] [778677443])) (.prime (.palette 4 4 [775, 1768, 20705] [699918713]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [757, 1696, 18331] [48324212263]) .size) (.prime (.exponent 8 (.palette 4 4 [754, 1652, 16756] []) .size) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [744, 1590, 15151] [130058719631]) .size) (.composite (.composite (.prime (.palette 4 4 [735, 1542, 13750] [565517489]) (.composite (.prime (.palette 4 4 [729, 1497, 12520] [992538901]) (.composite (.composite (.prime (.palette 4 4 [720, 1446, 11552] [775005919]) (.composite (.composite (.prime (.palette 4 4 [712, 1413, 10463] [691940353]) (.prime (.palette 4 4 [709, 1368, 9704] [543152327]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [697, 1325, 8916] [498664717]) (.prime (.palette 4 4 [694, 1305, 8558] [890596979]) (.composite (.prime (.exponent 8 (.palette 4 4 [690, 1285, 7828] [195307935511]) .size) (.prime (.palette 4 4 [687, 1241, 6915] [904825013]) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [674, 1173, 6062] []) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [662, 1130, 5585] [518754989]) (.composite (.prime (.palette 4 4 [658, 1116, 5346] [496109041]) (.prime (.exponent 8 (.palette 4 4 [656, 1101, 5077] [187177176503]) .size) (.composite (.prime (.exponent 8 (.palette 4 4 [652, 1078, 4824] []) .size) (.composite (.composite (.prime (.palette 4 4 [647, 1060, 4478] [697806973]) (.prime (.palette 4 4 [645, 1034, 4165] [959143907]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [636, 1001, 3816] [615591337]) (.composite (.composite (.prime (.palette 4 4 [631, 978, 3561] [326865331]) (.composite (.composite (.prime (.palette 4 4 [626, 956, 3377] [859484149]) (.composite (.composite (.prime (.palette 4 4 [622, 942, 3206] [920087743]) (.prime (.palette 4 4 [620, 928, 3069] [981170717]) (.composite (.composite (.prime (.palette 4 4 [616, 912, 2939] [358600871]) (.composite (.prime (.palette 4 4 [613, 902, 2779] [517140907]) (.prime (.palette 4 4 [611, 883, 2543] [343776329]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [604, 848, 2314] [771482359]) (.cut 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1264 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨67,1,true⟩],141,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [700, 1508, 14500] [467697137]) (.prime (.palette 4 4 [697, 1469, 13255] [470024323]) (.composite (.composite (.prime (.palette 4 4 [688, 1414, 11985] [911047369]) (.composite (.composite (.prime (.palette 4 4 [679, 1371, 10876] [719622391]) (.composite (.prime (.palette 4 4 [674, 1331, 9904] [948958259]) (.composite (.composite (.prime (.palette 4 4 [666, 1286, 9138] [678025721]) (.composite (.composite (.prime (.palette 4 4 [658, 1257, 8277] [1115687]) (.prime (.palette 4 4 [656, 1217, 7676] [761807953]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [644, 1178, 7053] [1153101563]) (.prime (.palette 4 4 [642, 1160, 6769] [294398341]) (.composite (.prime (.palette 4 4 [638, 1143, 6192] [804446849]) (.prime (.palette 4 4 [636, 1104, 5470] [1249004947]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [623, 1043, 4795] [909634183]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [612, 1005, 4418] [479838811]) (.composite (.prime (.palette 4 4 [608, 992, 4228] [834181559]) (.prime (.palette 4 4 [607, 979, 4016] [810038497]) (.composite (.prime (.exponent 8 (.palette 4 4 [603, 959, 3816] []) .size) (.composite (.composite (.prime (.palette 4 4 [598, 943, 3542] [980741387]) (.prime (.palette 4 4 [596, 920, 3294] [1154142613]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [588, 891, 3019] [61946599103]) .size) (.composite (.composite (.prime (.palette 4 4 [584, 870, 2817] [1127352389]) (.composite (.composite (.prime (.palette 4 4 [579, 850, 2671] [719997011]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [575, 838, 2536] [77261324057]) .size) (.prime (.palette 4 4 [573, 826, 2428] [242902123]) (.composite (.composite (.prime (.palette 4 4 [569, 811, 2325] [994854769]) (.composite (.prime (.palette 4 4 [566, 802, 2198] [1241716493]) (.prime (.palette 4 4 [565, 785, 2012] [291713311]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [559, 754, 1831] [738505121]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [550, 732, 1714] [646145959]) (.composite (.prime (.palette 4 4 [548, 725, 1659] [629560163]) (.prime (.palette 4 4 [546, 718, 1559] [1053100141]) (.composite (.prime (.exponent 8 (.palette 4 4 [544, 698, 1448] [163521572009]) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [536, 677, 1323] [245522863]) (.composite (.composite (.prime (.palette 4 4 [533, 661, 1255] [1123200949]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1265 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨71,1,true⟩],117,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [724, 1704, 21206] [1211422343]) (.composite (.prime (.palette 4 4 [717, 1641, 19376] [519187411]) (.composite (.composite (.prime (.palette 4 4 [706, 1593, 17035] [963874033]) (.prime (.palette 4 4 [703, 1527, 15455] [469701899]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [687, 1465, 13683] [849669589]) (.prime (.palette 4 4 [684, 1427, 12508] [1181294831]) (.composite (.composite (.prime (.palette 4 4 [675, 1374, 11310] [684878093]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [666, 1332, 10264] [38274517427]) .size) (.composite (.prime (.palette 4 4 [661, 1293, 9346] [1019165023]) (.composite (.composite (.prime (.palette 4 4 [653, 1249, 8623] [401017597]) (.composite (.composite (.prime (.palette 4 4 [646, 1221, 7810] [684431779]) (.prime (.exponent 8 (.palette 4 4 [643, 1182, 7244] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [632, 1145, 6656] [118693283911]) .size) (.prime (.palette 4 4 [630, 1127, 6388] [818332217]) (.composite (.prime (.palette 4 4 [626, 1110, 5843] [774051493]) (.prime (.palette 4 4 [623, 1072, 5162] [1135993919]) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [611, 1013, 4525] [259060489091]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [600, 977, 4169] [92667385127]) .size) (.composite (.prime (.palette 4 4 [597, 964, 3990] [245599603]) (.prime (.exponent 8 (.palette 4 4 [595, 951, 3790] [154068369029]) .size) (.composite (.prime (.palette 4 4 [591, 931, 3601] [315294097]) (.composite (.composite (.prime (.palette 4 4 [586, 916, 3343] [352985239]) (.prime (.palette 4 4 [585, 893, 3109] [802335881]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [577, 865, 2849] [944074651]) (.composite (.composite (.prime (.palette 4 4 [572, 845, 2658] [1309045753]) (.composite (.composite (.prime (.palette 4 4 [568, 826, 2521] [636789247]) (.composite (.composite (.prime (.palette 4 4 [564, 814, 2393] [658040989]) (.prime (.palette 4 4 [562, 802, 2291] [1231364471]) (.composite (.composite (.prime (.palette 4 4 [558, 788, 2194] [560336213]) (.composite (.prime (.palette 4 4 [556, 779, 2074] [702670561]) (.prime (.palette 4 4 [554, 763, 1898] [779550587]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [548, 733, 1727] [1041253957]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [539, 711, 1617] [851751203]) (.composite (.prime (.palette 4 4 [537, 704, 1566] [744414031]) (.prime (.palette 4 4 [536, 697, 1471] [391416257]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1266 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],115,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [718, 1680, 20625] [144549041641]) (.palette 4 4 [142, 149, 162] [79656343])) (.composite (.prime (.palette 4 4 [710, 1618, 18845] [699901277]) (.composite (.composite (.prime (.palette 4 4 [700, 1571, 16568] [1231429151]) (.prime (.palette 4 4 [696, 1506, 15032] [679767973]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [680, 1445, 13308] [840907643]) (.prime (.palette 4 4 [677, 1408, 12165] [533008897]) (.composite (.composite (.prime (.palette 4 4 [669, 1355, 11000] [1038881731]) (.composite (.composite (.prime (.palette 4 4 [660, 1314, 9982] [742909309]) (.composite (.prime (.palette 4 4 [655, 1275, 9090] [498712721]) (.composite (.composite (.prime (.palette 4 4 [647, 1232, 8387] [821383379]) (.composite (.composite (.prime (.palette 4 4 [640, 1204, 7596] [512218253]) (.prime (.exponent 8 (.palette 4 4 [638, 1166, 7045] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [626, 1129, 6473] [553353257]) (.prime (.palette 4 4 [624, 1111, 6213] [670965079]) (.composite (.prime (.palette 4 4 [620, 1095, 5683] [529391531]) (.prime (.palette 4 4 [618, 1058, 5020] [1079985073]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [606, 999, 4401] [228798637]) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [595, 963, 4055] [151446978889]) .size) (.composite (.prime (.exponent 8 (.palette 4 4 [591, 950, 3881] []) .size) (.prime (.palette 4 4 [589, 938, 3686] [706131403]) (.composite (.prime (.palette 4 4 [586, 918, 3502] [1108702079]) (.composite (.composite (.prime (.palette 4 4 [581, 903, 3251] [582839513]) (.prime (.palette 4 4 [579, 881, 3024] [810424327]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [572, 853, 2771] [867401237]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [567, 833, 2585] []) .size) (.composite (.composite (.prime (.palette 4 4 [563, 815, 2452] [1062101489]) (.composite (.composite (.prime (.palette 4 4 [559, 803, 2328] [346049843]) (.prime (.palette 4 4 [557, 791, 2228] [271153657]) (.composite (.composite (.prime (.palette 4 4 [553, 777, 2134] [255169531]) (.composite (.prime (.palette 4 4 [551, 768, 2017] [919315247]) (.prime (.exponent 8 (.palette 4 4 [549, 752, 1846] [43511868469]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [543, 722, 1680] [1139747339]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [535, 701, 1573] [1206367501]) (.composite (.prime (.palette 4 4 [532, 694, 1523] [754089377]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1267 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨79,1,true⟩],85,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [787, 2243, 49821] [74645341481]) (.palette 4 4 [176, 237, 559] [617582929])) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [765, 2105, 43049] [131978409697]) (.palette 4 4 [166, 213, 443] [1266960001])) (.composite (.prime (.exponent 8 (.palette 4 4 [754, 2043, 39026] [54714760109]) (.palette 4 4 [162, 203, 386] [1501021609])) (.prime (.palette 4 4 [749, 1985, 36162] [651783703]) (.composite (.prime (.palette 4 4 [740, 1929, 32962] [1292393987]) (.prime (.palette 4 4 [735, 1878, 27771] [615905701]) (.composite (.prime (.palette 4 4 [727, 1739, 23107] [848650193]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [699, 1615, 19059] [57531618367]) (.palette 4 4 [139, 143, 150] [345721921])) (.composite (.prime (.palette 4 4 [692, 1555, 17413] [916943339]) (.composite (.composite (.prime (.palette 4 4 [681, 1510, 15310] [379524857]) (.prime (.palette 4 4 [678, 1448, 13890] [646344931]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [663, 1389, 12298] [1304025341]) (.prime (.palette 4 4 [660, 1353, 11241] [574928359]) (.composite (.composite (.prime (.palette 4 4 [651, 1302, 10164] [446888437]) (.composite (.composite (.prime (.palette 4 4 [643, 1263, 9224] [801943243]) (.composite (.prime (.palette 4 4 [638, 1226, 8400] [1471687127]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [630, 1184, 7750] [128814220133]) .size) (.composite (.composite (.prime (.palette 4 4 [623, 1157, 7020] [298931771]) (.prime (.exponent 8 (.palette 4 4 [621, 1120, 6510] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [610, 1085, 5981] [288076799]) (.prime (.palette 4 4 [608, 1068, 5741] [959670913]) (.composite (.prime (.palette 4 4 [604, 1052, 5251] [486789197]) (.prime (.palette 4 4 [602, 1017, 4639] [405822391]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [590, 960, 4067] [1171969819]) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [579, 926, 3747] [128784111583]) .size) (.composite (.prime (.palette 4 4 [576, 914, 3586] [849277067]) (.prime (.palette 4 4 [574, 902, 3406] [1278175021]) (.composite (.prime (.palette 4 4 [571, 883, 3236] [346603673]) (.composite (.composite (.prime (.palette 4 4 [566, 868, 3004] [591271631]) (.prime (.palette 4 4 [564, 847, 2794] [1271066449]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [557, 820, 2560] [520783859]) (.composite (.composite (.prime (.palette 4 4 [552, 801, 2389] [708905537]) (.composite (.composite (.prime (.palette 4 4 [548, 783, 2265] [928737143]) (.composite (.composite (.prime (.palette 4 4 [544, 771, 2151] [1195040261]) (.prime (.palette 4 4 [543, 760, 2059] [627592879]) (.composite (.composite (.prime (.palette 4 4 [539, 747, 1972] [1264366717]) (.composite (.prime (.palette 4 4 [536, 739, 1864] [842307689]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1268 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],111,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 7 (.palette 4 4 [417, 620, 1351, 13324] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.exponent 8 (.palette 4 4 [590, 1227, 10832] [55773419003]) .size) (.composite (.composite (.prime (.palette 4 4 [582, 1191, 9523] [2181479849]) (.prime (.palette 4 4 [579, 1142, 8640] [2306925427]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [566, 1095, 7650] [2103328877]) (.prime (.palette 4 4 [563, 1067, 6992] [808220983]) (.composite (.composite (.prime (.palette 4 4 [556, 1027, 6322] [2366427109]) (.composite (.composite (.prime (.palette 4 4 [549, 996, 5738] [1462009051]) (.composite (.prime (.palette 4 4 [544, 967, 5225] [2021665319]) (.composite (.composite (.prime (.palette 4 4 [538, 934, 4821] [2231574101]) (.composite (.composite (.prime (.palette 4 4 [532, 913, 4366] [221710667]) (.prime (.palette 4 4 [530, 884, 4050] [1236321613]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [521, 856, 3721] [803822543]) (.prime (.palette 4 4 [519, 843, 3571] [1874819761]) (.composite (.prime (.palette 4 4 [515, 830, 3266] [1726092989]) (.prime (.palette 4 4 [513, 802, 2885] [1380103687]) .ratio)))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [576, 1172, 9232] [869095453]) (.prime (.palette 4 4 [573, 1124, 8376] [1233971759]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [560, 1079, 7416] [815865649]) (.prime (.palette 4 4 [557, 1051, 6779] [1350959171]) (.composite (.composite (.prime (.palette 4 4 [550, 1011, 6129] [1172048393]) (.composite (.composite (.prime (.palette 4 4 [543, 981, 5562] [577221047]) (.composite (.prime (.palette 4 4 [539, 952, 5065] [1625378803]) (.composite (.composite (.prime (.palette 4 4 [533, 919, 4673] [1886659897]) (.composite (.composite (.prime (.palette 4 4 [526, 899, 4233] [1572233959]) (.prime (.palette 4 4 [525, 870, 3926] [2341494161]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [515, 843, 3607] [701850811]) (.prime (.palette 4 4 [513, 830, 3462] [1781748677]) (.composite (.prime (.palette 4 4 [510, 817, 3167] [819951553]) (.prime (.palette 4 4 [508, 789, 2797] [1640161619]) .ratio)))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [564, 1099, 8009] [1306730597]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [551, 1055, 7091] [675709627]) (.prime (.palette 4 4 [549, 1027, 6482] [1427710913]) (.composite (.composite (.prime (.palette 4 4 [542, 989, 5861] [2421053699]) (.composite (.composite (.prime (.palette 4 4 [535, 959, 5319] [457461821]) (.composite (.prime (.palette 4 4 [531, 931, 4843] [618516049]) (.composite (.composite (.prime (.palette 4 4 [525, 899, 4469] [1185772051]) (.composite (.composite (.prime (.palette 4 4 [519, 879, 4048] [1948425037]) (.prime (.palette 4 4 [517, 851, 3754] [498535643]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [508, 824, 3449] [1894373353]) (.prime (.palette 4 4 [506, 811, 3310] [1279387031]) (.composite (.prime (.palette 4 4 [502, 799, 3028] [2154822379]) .ratio)))))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [549, 1047, 6989] [1843874201]) (.prime (.palette 4 4 [546, 1020, 6389] [1731727099]) (.composite (.composite (.prime (.palette 4 4 [539, 982, 5777] [1800542257]) (.composite (.composite (.prime (.palette 4 4 [533, 952, 5242] [433998223]) (.composite (.prime (.palette 4 4 [528, 924, 4774] [915387947]) (.composite (.composite (.prime (.palette 4 4 [522, 892, 4404] [944895713]) (.composite (.composite (.prime (.palette 4 4 [516, 872, 3989] [913223231]) (.prime (.palette 4 4 [514, 845, 3700] [800673529]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [505, 818, 3399] [1563250739]) (.prime (.palette 4 4 [503, 805, 3263] [929340493]) (.composite (.prime (.palette 4 4 [500, 793, 2984] [1744258217]) .ratio))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [534, 985, 5960] [1170991589]) (.composite (.composite (.prime (.palette 4 4 [527, 948, 5389] [2030230127]) (.composite (.composite (.prime (.palette 4 4 [520, 919, 4890] [562355153]) (.composite (.prime (.palette 4 4 [516, 892, 4453] [2775515317]) (.composite (.composite (.prime (.palette 4 4 [510, 862, 4109] [759556543]) (.composite (.composite (.prime (.palette 4 4 [504, 843, 3722] [2684593441]) (.prime (.palette 4 4 [502, 816, 3452] [1964900519]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [494, 790, 3171] [361024429]) (.prime (.palette 4 4 [492, 778, 3044] [2063341523]) .ratio)))))))))))))))))))))) .size) (.prime (.exponent 7 (.palette 4 4 [388, 525, 942, 5318] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [511, 896, 4641] [1292328361]) (.composite (.prime (.palette 4 4 [507, 869, 4226] [2084944109]) (.composite (.composite (.prime (.palette 4 4 [501, 840, 3899] [1373172071]) (.composite (.composite (.prime (.palette 4 4 [496, 821, 3532] [1477474937]) (.prime (.palette 4 4 [494, 795, 3276] [2700064783]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [485, 770, 3010] [2777856293]) (.prime (.palette 4 4 [483, 758, 2889] [2764562011]) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [501, 853, 4071] [1684292051]) (.composite (.composite (.prime (.palette 4 4 [495, 824, 3756] [657168089]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [489, 806, 3402] [536978441543]) .size) (.prime (.exponent 8 (.palette 4 4 [488, 780, 3155] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [479, 755, 2899] [790217627]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [491, 814, 3666] [2318935261]) (.composite (.composite (.prime (.palette 4 4 [486, 796, 3320] [731552707]) (.prime (.palette 4 4 [484, 770, 3079] [2690678933]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [475, 746, 2829] [1700922343]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [480, 782, 3205] [1187910313]) (.prime (.palette 4 4 [478, 757, 2973] [1720534367]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [470, 733, 2731] [2630329237]) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [473, 744, 2873] [3091324289]) .ratio) .size) .ratio))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1269 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],99,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],111,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1268,(by simp)⟩) (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 4 4 [690, 1755, 28285] []) (.palette 4 4 [147, 173, 274] [600835859])) (.composite (.prime (.exponent 8 (.palette 4 4 [682, 1706, 25782] [199070063593]) (.palette 4 4 [143, 165, 240] [868309499])) (.prime (.palette 4 4 [678, 1660, 21721] [1264169999]) (.composite (.prime (.palette 4 4 [669, 1538, 18074] [963199507]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [644, 1429, 14907] [29171672093]) .size) (.composite (.prime (.palette 4 4 [637, 1375, 13620] [359352481]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [628, 1335, 11975] [42624835723]) .size) (.prime (.palette 4 4 [625, 1280, 10865] [908009609]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [610, 1228, 9619] [743434519]) (.prime (.palette 4 4 [608, 1197, 8793] [324538901]) (.composite (.composite (.prime (.palette 4 4 [600, 1152, 7950] [1738270463]) (.composite (.composite (.prime (.palette 4 4 [592, 1117, 7215] [490113857]) (.composite (.prime (.palette 4 4 [588, 1084, 6570] [1865343973]) (.composite (.composite (.prime (.palette 4 4 [581, 1047, 6062] [1354361167]) (.composite (.composite (.prime (.palette 4 4 [574, 1024, 5490] [1848125329]) (.prime (.palette 4 4 [572, 991, 5092] [505357751]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [562, 960, 4678] [701225821]) (.prime (.palette 4 4 [560, 945, 4490] [653955107]) (.composite (.prime (.palette 4 4 [556, 930, 4107] [1463705863]) (.prime (.palette 4 4 [554, 899, 3628] [420849029]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [544, 849, 3181] [909194801]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [534, 819, 2931] [834302717]) (.composite (.prime (.exponent 8 (.palette 4 4 [530, 808, 2805] []) .size) (.prime (.palette 4 4 [529, 798, 2664] [964161959]) (.composite (.prime (.palette 4 4 [526, 781, 2531] [1693180267]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [135, 148, 174, 280] [176524525351]) .size)) (.prime (.exponent 7 (.palette 4 4 [427, 677, 1690, 25281] []) (.exponent 7 (.palette 4 4 [134, 144, 166, 245] [16460155519]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [665, 1613, 20503] [1666546817]) (.composite (.prime (.palette 4 4 [657, 1494, 17060] [1553295421]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [632, 1388, 14071] [319964819]) (.composite (.prime (.palette 4 4 [625, 1336, 12856] [1917105103]) (.composite (.composite (.prime (.palette 4 4 [616, 1297, 11303] [1117089349]) (.prime (.palette 4 4 [613, 1244, 10255] [1292157287]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [599, 1193, 9079] [958540537]) (.prime (.palette 4 4 [596, 1163, 8300] [1866204443]) (.composite (.composite (.prime (.palette 4 4 [588, 1119, 7504] [1638675089]) (.composite (.composite (.prime (.palette 4 4 [581, 1085, 6810] [1540740911]) (.composite (.prime (.palette 4 4 [576, 1053, 6201] [243326539]) (.composite (.composite (.prime (.palette 4 4 [570, 1017, 5722] [1959662401]) (.composite (.composite (.prime (.palette 4 4 [563, 994, 5182] [1460108767]) (.prime (.palette 4 4 [561, 963, 4807] [822948953]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [551, 932, 4416] [886864723]) (.prime (.palette 4 4 [549, 918, 4239] [1587159341]) (.composite (.prime (.palette 4 4 [546, 904, 3877] [1430440969]) (.prime (.exponent 8 (.palette 4 4 [544, 873, 3425] [200429114027]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [533, 825, 3002] [289445183]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [523, 795, 2766] [1584429491]) (.composite (.prime (.palette 4 4 [520, 785, 2648] [1124353519]) (.prime (.palette 4 4 [519, 775, 2515] [382714217]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [131, 140, 156, 191] []) .size)) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [653, 1481, 16747] [1648057883]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [628, 1375, 13813] [64586006677]) .size) (.composite (.prime (.palette 4 4 [621, 1324, 12621] [1103807609]) (.composite (.composite (.prime (.palette 4 4 [612, 1285, 11096] [964301267]) (.prime (.palette 4 4 [609, 1232, 10067] [1055254561]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [595, 1182, 8913] [495468671]) (.prime (.palette 4 4 [592, 1152, 8147] [626759629]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [585, 1109, 7367] [147944708647]) .size) (.composite (.composite (.prime (.palette 4 4 [578, 1075, 6685] [1346846233]) (.composite (.prime (.palette 4 4 [573, 1043, 6088] [1327051037]) (.composite (.composite (.prime (.palette 4 4 [566, 1008, 5617] [1942802423]) (.composite (.composite (.prime (.palette 4 4 [560, 985, 5087] [865959401]) (.prime (.palette 4 4 [558, 954, 4718] [1442915359]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [548, 924, 4335] [1825101269]) (.prime (.palette 4 4 [546, 909, 4161] [1514981803]) (.composite (.prime (.palette 4 4 [542, 896, 3806] [786836207]) (.prime (.palette 4 4 [540, 865, 3362] [1092735421]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [530, 818, 2947] [389342089]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [520, 788, 2716] [2011257973]) (.composite (.prime (.palette 4 4 [517, 778, 2599] [1178028377]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [130, 136, 141, 153] [86756912311]) .size)) (.cut 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1270 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],85,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],99,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1269,(by simp)⟩) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [735, 1983, 38212] [973845767]) (.composite (.prime (.palette 4 4 [725, 1925, 34641] [1205078299]) (.prime (.palette 4 4 [720, 1870, 32099] [1082468033]) (.composite (.prime (.palette 4 4 [711, 1818, 29258] [1646847157]) (.prime (.palette 4 4 [707, 1769, 24650] [1069757411]) (.composite (.prime (.palette 4 4 [698, 1639, 20510] [1197680023]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [672, 1522, 16917] [1307038937]) (.composite (.prime (.palette 4 4 [665, 1465, 15457] [682089229]) (.composite (.composite (.prime (.palette 4 4 [655, 1422, 13589] [677079727]) (.prime (.exponent 8 (.palette 4 4 [652, 1364, 12329] [187495574741]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [637, 1309, 10916] [15573400651]) .size) (.prime (.palette 4 4 [634, 1275, 9978] [1099297649]) (.composite (.composite (.prime (.palette 4 4 [626, 1227, 9022] [1089829907]) (.composite (.composite (.prime (.palette 4 4 [618, 1190, 8188] [673564973]) (.composite (.prime (.palette 4 4 [613, 1155, 7456] [698224897]) (.composite (.composite (.prime (.palette 4 4 [606, 1115, 6879] [1284374563]) (.composite (.composite (.prime (.palette 4 4 [599, 1090, 6231] [679960381]) (.prime (.palette 4 4 [597, 1056, 5779] [1509891179]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [586, 1022, 5309] [1261419289]) (.prime (.exponent 8 (.palette 4 4 [584, 1007, 5096] [187505789543]) .size) (.composite (.prime (.exponent 8 (.palette 4 4 [580, 991, 4661] [223155545467]) .size) (.prime (.palette 4 4 [578, 958, 4118] [1553044001]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [567, 905, 3610] [221686109]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [557, 872, 3326] [362502713]) (.composite (.prime (.palette 4 4 [553, 861, 3183] [896310637]) (.prime (.exponent 8 (.palette 4 4 [552, 850, 3023] [221497887131]) .size) (.composite (.prime (.palette 4 4 [549, 832, 2873] [990181903]) (.composite (.composite (.prime (.palette 4 4 [544, 818, 2667] [637527241]) (.prime (.palette 4 4 [542, 798, 2480] [1642799639]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [535, 773, 2272] [213498949]) (.composite (.composite (.prime (.palette 4 4 [531, 755, 2120] [1507389607]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [144, 164, 210, 429] [115910776831]) .size)) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [704, 1844, 31784] [1251225923]) (.prime (.palette 4 4 [700, 1791, 29451] [848827321]) (.composite (.prime (.palette 4 4 [691, 1741, 26845] [1579695629]) (.prime (.palette 4 4 [687, 1694, 22617] [376757707]) (.composite (.prime (.palette 4 4 [679, 1570, 18819] [363421151]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [653, 1458, 15522] [1622972689]) (.composite (.prime (.palette 4 4 [646, 1404, 14182] [1092094373]) (.composite (.composite (.prime (.palette 4 4 [636, 1363, 12469] [1450361399]) (.prime (.palette 4 4 [633, 1307, 11313] [428860717]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [619, 1253, 10016] [823253747]) (.prime (.palette 4 4 [616, 1221, 9155] [247401193]) (.composite (.composite (.prime (.palette 4 4 [608, 1175, 8278] [840365179]) (.composite (.composite (.prime (.palette 4 4 [600, 1140, 7512] [695658181]) (.composite (.prime (.palette 4 4 [596, 1106, 6841] [623471609]) (.composite (.composite (.prime (.palette 4 4 [589, 1068, 6312] [687605771]) (.composite (.composite (.prime (.palette 4 4 [582, 1044, 5717] [322665557]) (.prime (.palette 4 4 [580, 1011, 5302] [349837843]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [570, 979, 4871] [1710263633]) (.prime (.palette 4 4 [568, 964, 4676] [577915951]) (.composite (.prime (.palette 4 4 [564, 949, 4277] [1827621539]) (.prime (.palette 4 4 [562, 917, 3778] [271598617]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [551, 867, 3312] [1539364213]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [541, 836, 3052] [1123881841]) (.composite (.prime (.palette 4 4 [538, 824, 2921] [303454469]) (.prime (.palette 4 4 [536, 814, 2774] [1491250627]) (.composite (.prime (.palette 4 4 [533, 797, 2636] [550336151]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [528, 783, 2447] [267096390017]) .size) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [138, 153, 187, 327] [119278289359]) .size)) (.cut 0)))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1271 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],77,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨79,1,true⟩],85,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],85,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1267,(List.forall_mem_cons.mpr ⟨node1270,(by simp)⟩)⟩) (.composite (.prime (.exponent 7 (.composite (.prime (.exponent 8 (.palette 4 4 [805, 2425, 60626] [112106496923]) (.palette 4 4 [184, 266, 730] [420464281])) (.cut 0))) (.exponent 7 (.palette 4 4 [153, 187, 272, 767] []) .size)) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [774, 2188, 47420] [545779933]) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [752, 2054, 40975] [11398373621]) (.palette 4 4 [163, 208, 422] [412481813])) (.composite (.prime (.palette 4 4 [742, 1993, 37145] [606841777]) (.prime (.palette 4 4 [737, 1936, 34419] [841982819]) (.composite (.prime (.palette 4 4 [728, 1882, 31373] [661948351]) (.prime (.exponent 8 (.palette 4 4 [723, 1832, 26432] [19272629513]) (.palette 4 4 [151, 175, 242] [935142797])) (.composite (.prime (.palette 4 4 [715, 1697, 21993] [1203549349]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [687, 1576, 18140] [795515051]) (.composite (.prime (.palette 4 4 [680, 1517, 16574] [1062444487]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [670, 1473, 14572] [135120408301]) .size) (.prime (.palette 4 4 [667, 1412, 13221] [1184269343]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [652, 1355, 11705] [213275802433]) .size) (.prime (.palette 4 4 [649, 1320, 10700] [1374383987]) (.composite (.composite (.prime (.palette 4 4 [640, 1271, 9674] [1119366041]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [633, 1232, 8780] [128761072679]) .size) (.composite (.prime (.palette 4 4 [627, 1196, 7995] [1271261731]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [620, 1155, 7376] [203535133129]) .size) (.composite (.composite (.prime (.palette 4 4 [613, 1129, 6681] [1203798103]) (.prime (.palette 4 4 [611, 1093, 6197] [338624417]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [600, 1059, 5693] [836883307]) (.prime (.palette 4 4 [598, 1042, 5464] [943516949]) (.composite (.prime (.palette 4 4 [594, 1026, 4998] [1376218321]) (.prime (.exponent 8 (.palette 4 4 [592, 992, 4415] [202024350083]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [580, 937, 3871] [742490807]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [570, 903, 3566] [959149259]) (.composite (.prime (.palette 4 4 [566, 891, 3413] [1047285991]) (.prime (.palette 4 4 [565, 880, 3242] [829898033]) (.composite (.prime (.palette 4 4 [561, 861, 3080] [863406349]) (.composite (.composite (.prime (.palette 4 4 [557, 847, 2859] [821778043]) (.prime (.palette 4 4 [555, 826, 2659] [1296448037]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [548, 800, 2437] [383512687]) (.composite (.composite (.prime (.palette 4 4 [543, 782, 2274] [597223381]) (.composite (.composite (.prime (.palette 4 4 [539, 764, 2156] [577554499]) (.composite (.composite (.prime (.palette 4 4 [535, 753, 2047] [836495593]) (.prime (.palette 4 4 [534, 742, 1960] [1299569627]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [149, 177, 240, 571] []) .size)) (.cut 1))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1272 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨71,1,true⟩],75,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.palette 4 4 [813, 2547, 72937] [1038560335]) (.composite (.prime (.palette 4 4 [800, 2400, 59403] [1081530875]) (.composite (.composite (.prime (.palette 4 4 [782, 2220, 48816] [505465673]) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [759, 2084, 42181] [102123580417]) (.palette 4 4 [165, 211, 434] [272781217])) (.composite (.prime (.palette 4 4 [749, 2022, 38238] [873494093]) (.prime (.palette 4 4 [744, 1965, 35432] [661639159]) (.composite (.prime (.exponent 8 (.palette 4 4 [735, 1910, 32296] [66747124067]) (.palette 4 4 [154, 184, 301] [147568873])) (.prime (.palette 4 4 [730, 1858, 27210] [568552261]) (.composite (.prime (.exponent 8 (.palette 4 4 [722, 1722, 22640] []) (.palette 4 4 [149, 162, 200] [1162398337])) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [694, 1599, 18674] [512287519]) (.composite (.prime (.palette 4 4 [687, 1540, 17062] [1156743755]) (.composite (.composite (.prime (.palette 4 4 [677, 1495, 15001] [790488857]) (.prime (.palette 4 4 [674, 1433, 13610] [1480771]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [658, 1375, 12049] [675007901]) (.prime (.palette 4 4 [655, 1339, 11014] [666067399]) (.composite (.composite (.prime (.palette 4 4 [647, 1289, 9959] [807814549]) (.composite (.composite (.prime (.palette 4 4 [639, 1250, 9038] [721238827]) (.composite (.prime (.palette 4 4 [634, 1213, 8230] [1129300919]) (.composite (.composite (.prime (.palette 4 4 [626, 1172, 7594] [331443461]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [619, 1146, 6878] [160705855643]) .size) (.prime (.palette 4 4 [617, 1109, 6379] [1263764605]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [606, 1074, 5861] [494238431]) (.prime (.palette 4 4 [604, 1058, 5625] [1321202593]) (.composite (.prime (.palette 4 4 [600, 1041, 5145] [682983149]) (.prime (.palette 4 4 [598, 1006, 4545] [334696855]) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [586, 951, 3985] [1647590779]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [575, 916, 3671] [637975231]) (.composite (.prime (.palette 4 4 [572, 904, 3514] [1490646251]) (.prime (.palette 4 4 [570, 893, 3337] [365023693]) (.composite (.prime (.palette 4 4 [567, 874, 3171] [1061250233]) (.composite (.composite (.prime (.palette 4 4 [562, 859, 2944] [369133487]) (.prime (.exponent 8 (.palette 4 4 [561, 838, 2737] [63439528561]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [553, 812, 2508] [367529173331]) .size) (.composite (.composite (.prime (.palette 4 4 [549, 793, 2341] [733825889]) (.composite (.composite (.prime (.palette 4 4 [544, 775, 2220] [1439257943]) (.composite (.composite (.prime (.palette 4 4 [540, 764, 2107] [414071717]) (.prime (.palette 4 4 [539, 753, 2017] [513579919]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1273 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨73,1,true⟩],75,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.palette 4 4 [806, 2512, 70939] [1203420321]) (.composite (.prime (.palette 4 4 [793, 2367, 57775] [1068939701]) (.composite (.composite (.prime (.palette 4 4 [774, 2189, 47478] [1514005831]) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [752, 2055, 41025] [25734852623]) (.palette 4 4 [163, 208, 422] [265307759])) (.composite (.prime (.palette 4 4 [742, 1994, 37191] [642734723]) (.prime (.palette 4 4 [737, 1938, 34461] [738112377]) (.composite (.prime (.palette 4 4 [728, 1884, 31411] [1214816461]) (.prime (.exponent 8 (.palette 4 4 [724, 1833, 26465] [127326803211]) (.palette 4 4 [151, 175, 242] [61567063])) (.composite (.prime (.palette 4 4 [715, 1698, 22020] [1346938911]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [688, 1577, 18163] [1073492689]) (.composite (.prime (.exponent 8 (.palette 4 4 [681, 1518, 16595] [27051415141]) .size) (.composite (.composite (.prime (.palette 4 4 [671, 1474, 14590] [960382583]) (.prime (.palette 4 4 [667, 1413, 13237] [1197752301]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [652, 1356, 11719] [1341044787]) (.prime (.palette 4 4 [649, 1321, 10713] [629604009]) (.composite (.composite (.prime (.palette 4 4 [641, 1271, 9686] [1080647611]) (.composite (.composite (.prime (.palette 4 4 [633, 1233, 8790] [1440066437]) (.composite (.prime (.palette 4 4 [628, 1197, 8005] [483752889]) (.composite (.composite (.prime (.palette 4 4 [620, 1156, 7385] [1393520459]) (.composite (.composite (.prime (.palette 4 4 [613, 1130, 6689] [593181973]) (.prime (.palette 4 4 [611, 1094, 6204] [1551134547]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [600, 1059, 5700] [614078225]) (.prime (.palette 4 4 [598, 1043, 5471] [1117545071]) (.composite (.prime (.exponent 8 (.palette 4 4 [594, 1027, 5004] [23837236195]) .size) (.prime (.exponent 8 (.palette 4 4 [592, 992, 4421] [190644915161]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [581, 937, 3875] [322702901]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [570, 904, 3571] [1344394545]) (.composite (.prime (.exponent 8 (.palette 4 4 [567, 892, 3417] []) .size) (.prime (.palette 4 4 [565, 880, 3246] [595343107]) (.composite (.prime (.palette 4 4 [562, 862, 3084] [905257687]) (.composite (.composite (.prime (.palette 4 4 [557, 847, 2863] [1081743169]) (.prime (.palette 4 4 [555, 827, 2662] [1066180767]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [548, 801, 2440] [688588765]) (.composite (.composite (.prime (.palette 4 4 [544, 782, 2276] [1073907375]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [539, 764, 2159] [234913367065]) .size) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [535, 753, 2050] [117494418091]) .size) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1274 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],105,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [637, 1514, 18055] [1445186857]) (.composite (.prime (.palette 4 4 [629, 1402, 15023] [1680997445]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [605, 1302, 12391] [2042833675]) (.composite (.prime (.exponent 8 (.palette 4 4 [599, 1254, 11321] [104283953063]) .size) (.composite (.composite (.prime (.palette 4 4 [590, 1217, 9954] [1166727053]) (.prime (.palette 4 4 [587, 1167, 9031] [383414527]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [574, 1120, 7995] [1616845409]) (.prime (.palette 4 4 [571, 1091, 7309] [1978913491]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [564, 1050, 6608] [139062984121]) .size) (.composite (.composite (.prime (.palette 4 4 [557, 1018, 5997] [2174267911]) (.composite (.prime (.palette 4 4 [553, 988, 5461] [208171907]) (.composite (.composite (.prime (.palette 4 4 [546, 955, 5039] [883773929]) (.composite (.composite (.prime (.palette 4 4 [540, 933, 4564] [1539963959]) (.prime (.palette 4 4 [538, 903, 4233] [1062259393]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [528, 875, 3889] [667090379]) (.prime (.palette 4 4 [526, 861, 3732] [1800295093]) (.composite (.prime (.palette 4 4 [523, 848, 3414] [1434529265]) .ratio))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [127, 134, 146, 168] []) .size)) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [626, 1389, 14747] [1627329491]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [602, 1290, 12164] [221933149]) (.composite (.prime (.palette 4 4 [595, 1242, 11114] [2196107233]) (.composite (.composite (.prime (.palette 4 4 [587, 1206, 9771] [515692619]) (.prime (.palette 4 4 [584, 1157, 8865] [355523017]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [570, 1110, 7849] [1376647127]) (.prime (.palette 4 4 [568, 1081, 7174] [858464853]) (.composite (.composite (.prime (.palette 4 4 [561, 1040, 6487] [825657279]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [554, 1009, 5887] [294905232001]) .size) (.composite (.prime (.exponent 8 (.palette 4 4 [549, 979, 5361] [254898542629]) .size) (.composite (.composite (.prime (.palette 4 4 [543, 946, 4946] [217468431]) (.composite (.composite (.prime (.palette 4 4 [537, 925, 4480] [1106385617]) (.prime (.palette 4 4 [535, 895, 4155] [1459108983]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [525, 867, 3817] [246379933]) (.prime (.palette 4 4 [523, 853, 3664] [1686197731]) (.composite (.prime (.palette 4 4 [520, 840, 3351] [502332359]) .ratio)))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [404, 594, 1267, 11733] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [566, 1151, 9538] [1428895411]) (.composite (.composite (.prime (.palette 4 4 [557, 1117, 8386] [2588618897]) (.prime (.palette 4 4 [555, 1071, 7608] [1563900651]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [542, 1028, 6736] [777253877]) (.prime (.palette 4 4 [540, 1001, 6157] [167020879]) (.composite (.composite (.prime (.palette 4 4 [533, 964, 5568] [1874184749]) (.composite (.composite (.prime (.palette 4 4 [526, 934, 5053] [188407955]) (.composite (.prime (.palette 4 4 [522, 907, 4601] [792106943]) (.composite (.composite (.prime (.palette 4 4 [516, 876, 4245] [1066127901]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [510, 857, 3845] [362442249859]) .size) (.prime (.palette 4 4 [508, 829, 3566] [2672176085]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [499, 803, 3276] [2129837991]) .ratio)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [552, 1100, 8130] [2532497189]) (.prime (.palette 4 4 [549, 1055, 7376] [601963783]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [536, 1012, 6530] [2157540185]) (.prime (.palette 4 4 [534, 986, 5969] [1510277179]) (.composite (.composite (.prime (.palette 4 4 [527, 949, 5397] [2714770417]) (.composite (.composite (.prime (.palette 4 4 [521, 920, 4898] [548066767]) (.composite (.prime (.palette 4 4 [516, 893, 4460] [568843115]) (.composite (.composite (.prime (.palette 4 4 [510, 863, 4115] [843665057]) (.composite (.composite (.prime (.palette 4 4 [505, 843, 3727] [1511263871]) (.prime (.palette 4 4 [503, 816, 3457] [1134829753]) .ratio))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [541, 1032, 7053] [987000493]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [529, 990, 6244] [940622195]) (.prime (.palette 4 4 [526, 964, 5708] [2358982249]) (.composite (.composite (.prime (.palette 4 4 [519, 928, 5161] [2589300475]) (.composite (.composite (.prime (.palette 4 4 [513, 900, 4684] [2149000261]) (.composite (.prime (.palette 4 4 [509, 873, 4265] [1565855609]) (.composite (.composite (.prime (.palette 4 4 [503, 844, 3935] [519299723]) (.composite (.composite (.prime (.palette 4 4 [497, 825, 3564] [1328607701]) (.prime (.palette 4 4 [495, 798, 3306] [1330278547]) .ratio)))))))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [526, 983, 6155] [1223021057]) (.prime (.palette 4 4 [524, 957, 5626] [829020083]) (.composite (.composite (.prime (.palette 4 4 [517, 921, 5087] [2824524889]) (.composite (.composite (.prime (.palette 4 4 [510, 893, 4616] [1302180711]) (.composite (.prime (.palette 4 4 [506, 867, 4204] [1306949219]) (.composite (.composite (.prime (.palette 4 4 [500, 837, 3878] [133502601]) (.composite (.composite (.prime (.palette 4 4 [495, 819, 3513] [2259315607]) (.prime (.palette 4 4 [493, 793, 3258] [1603984993]) .ratio))))))))))))))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [512, 924, 5248] [1861547053]) (.composite (.composite (.prime (.palette 4 4 [505, 890, 4745] [1073239879]) (.composite (.composite (.prime (.palette 4 4 [499, 863, 4306] [500857081]) (.composite (.prime (.palette 4 4 [495, 837, 3921] [2068464509]) (.composite (.composite (.prime (.palette 4 4 [489, 809, 3618] [3075257111]) (.composite (.composite (.prime (.palette 4 4 [483, 791, 3277] [1174970057]) .ratio))))))))))))))) .size) (.prime (.exponent 7 (.palette 4 4 [376, 503, 884, 4683] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [490, 840, 4087] [938692753]) (.composite (.prime (.palette 4 4 [486, 816, 3722] [2478604405]) (.composite (.composite (.prime (.palette 4 4 [480, 788, 3434] [923607295]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [480, 801, 3585] [2193426507]) (.composite (.composite (.prime (.palette 4 4 [474, 773, 3307] [1446433089]) .ratio))))) .size) (.composite (.prime (.exponent 7 .ratio .size) .ratio)))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1275 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],85,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],105,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1274,(by simp)⟩) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [704, 1861, 33650] [1086342559]) (.composite (.prime (.palette 4 4 [695, 1806, 30505] [1425536723]) (.prime (.exponent 8 (.palette 4 4 [690, 1755, 28266] []) (.palette 4 4 [147, 172, 274] [1652121007])) (.composite (.prime (.exponent 8 (.palette 4 4 [682, 1706, 25764] [100561438589]) (.palette 4 4 [143, 164, 240] [1787670967])) (.prime (.palette 4 4 [677, 1660, 21707] [470914267]) (.composite (.prime (.palette 4 4 [669, 1538, 18061] [949605551]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [644, 1428, 14897] [556154689]) (.composite (.prime (.palette 4 4 [637, 1375, 13611] [332892053]) (.composite (.composite (.prime (.palette 4 4 [628, 1335, 11967] [318312839]) (.prime (.palette 4 4 [625, 1280, 10857] [1688478877]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [610, 1228, 9612] [1575158147]) (.prime (.palette 4 4 [608, 1196, 8787] [1273074073]) (.composite (.composite (.prime (.palette 4 4 [600, 1151, 7945] [683474059]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [592, 1116, 7210] [40671460021]) .size) (.composite (.prime (.palette 4 4 [588, 1084, 6566] [1243567529]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [581, 1047, 6058] [220116249371]) .size) (.composite (.composite (.prime (.palette 4 4 [574, 1023, 5487] [1656228677]) (.prime (.palette 4 4 [572, 991, 5089] [656832163]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [562, 959, 4675] [1400586113]) (.prime (.palette 4 4 [560, 945, 4487] [1106043391]) (.composite (.prime (.palette 4 4 [556, 930, 4105] [583889459]) (.prime (.palette 4 4 [554, 899, 3626] [1247286217]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [543, 849, 3179] [993393253]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [533, 819, 2929] [1641040801]) (.composite (.prime (.palette 4 4 [530, 808, 2803] [863852789]) (.prime (.palette 4 4 [529, 797, 2662] [898452307]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [139, 157, 197, 378] [115495631703]) .size)) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [675, 1730, 27989] [516872507]) (.prime (.palette 4 4 [671, 1681, 25935] [649675041]) (.composite (.prime (.exponent 8 (.palette 4 4 [662, 1634, 23639] [96756916885]) (.palette 4 4 [139, 158, 220] [452487423])) (.prime (.palette 4 4 [658, 1590, 19917] [575348483]) (.composite (.prime (.palette 4 4 [650, 1473, 16572] [945577015]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [626, 1368, 13669] [543451193]) (.composite (.prime (.palette 4 4 [619, 1317, 12489] [1280928237]) (.composite (.composite (.prime (.palette 4 4 [610, 1279, 10980] [1194146383]) (.prime (.palette 4 4 [607, 1226, 9962] [1086240437]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [593, 1176, 8820] [350363243]) (.prime (.palette 4 4 [590, 1146, 8062] [2029924305]) (.composite (.composite (.prime (.palette 4 4 [583, 1103, 7290] [586864947]) (.composite (.composite (.prime (.palette 4 4 [576, 1069, 6615] [1983636493]) (.composite (.prime (.palette 4 4 [571, 1038, 6024] [513966945]) (.composite (.composite (.prime (.palette 4 4 [564, 1003, 5558] [897057603]) (.composite (.composite (.prime (.palette 4 4 [558, 980, 5034] [1841553437]) (.prime (.palette 4 4 [556, 949, 4669] [1345112715]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [546, 919, 4290] [559425145]) (.prime (.palette 4 4 [544, 905, 4117] [1021898503]) (.composite (.prime (.palette 4 4 [540, 891, 3766] [286333339]) (.prime (.palette 4 4 [538, 861, 3327] [283455617]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [528, 813, 2916] [1661875773]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [133, 147, 175, 288] [116134778279]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [662, 1647, 24907] [1086853357]) (.composite (.prime (.exponent 8 (.palette 4 4 [653, 1601, 22703] [133608204497]) (.palette 4 4 [137, 154, 212] [962452147])) (.prime (.palette 4 4 [649, 1558, 19128] [1869939175]) (.composite (.prime (.exponent 8 (.palette 4 4 [642, 1443, 15915] []) (.palette 4 4 [132, 135, 140] [1976524987])) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [617, 1341, 13127] [709215013]) (.composite (.prime (.exponent 8 (.palette 4 4 [611, 1291, 11994] [4528311881]) .size) (.composite (.composite (.prime (.palette 4 4 [602, 1253, 10545] [721317827]) (.prime (.palette 4 4 [599, 1201, 9567] [1371928177]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [585, 1153, 8470] [1837753391]) (.prime (.palette 4 4 [583, 1123, 7743] [335723485]) (.composite (.composite (.prime (.palette 4 4 [575, 1081, 7001] [699097687]) (.composite (.composite (.prime (.palette 4 4 [568, 1048, 6353] [1639647721]) (.composite (.prime (.palette 4 4 [563, 1017, 5785] [2111241773]) (.composite (.composite (.prime (.palette 4 4 [557, 982, 5338] [2164468007]) (.composite (.composite (.prime (.palette 4 4 [550, 961, 4835] [246545081]) (.prime (.palette 4 4 [548, 930, 4484] [316336591]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [539, 900, 4120] [2040659045]) (.prime (.palette 4 4 [537, 887, 3954] [829389595]) (.composite (.prime (.palette 4 4 [533, 873, 3617] [301748639]) (.prime (.palette 4 4 [531, 844, 3195] [1474941133]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [131, 142, 163, 246] [154864972991]) .size)) (.prime (.exponent 7 (.palette 4 4 [413, 649, 1586, 22262] []) (.exponent 7 (.palette 4 4 [129, 138, 156, 216] [99620213207]) .size)) (.cut 0))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1276 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨71,1,true⟩],103,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 7 (.palette 4 4 [407, 637, 1540, 21008] []) (.exponent 7 (.palette 4 4 [128, 135, 151, 203] [111330077203]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [625, 1471, 17038] [1068241133]) (.composite (.prime (.palette 4 4 [617, 1362, 14177] [726579193]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [594, 1265, 11693] [2384467607]) (.composite (.prime (.palette 4 4 [588, 1218, 10683] [1656414499]) (.composite (.composite (.prime (.palette 4 4 [579, 1183, 9393] [1440659809]) (.prime (.palette 4 4 [576, 1134, 8522] [1384643291]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [563, 1088, 7545] [1176496645]) (.prime (.palette 4 4 [560, 1060, 6897] [641181311]) (.composite (.composite (.prime (.palette 4 4 [553, 1020, 6236] [866612669]) (.composite (.composite (.prime (.palette 4 4 [546, 989, 5659] [1286091011]) (.composite (.prime (.palette 4 4 [542, 960, 5153] [1710538735]) (.composite (.composite (.prime (.palette 4 4 [536, 927, 4755] [2388377773]) (.composite (.composite (.prime (.palette 4 4 [530, 906, 4306] [2445330931]) (.prime (.palette 4 4 [528, 878, 3994] [1564682213]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [518, 850, 3670] [1675365463]) (.prime (.palette 4 4 [516, 837, 3522] [1480103465]) .ratio))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [125, 131, 142, 159] []) .size)) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [614, 1350, 13916] [237833087]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [590, 1254, 11478] [486974833]) (.composite (.prime (.palette 4 4 [584, 1207, 10487] [2131019141]) (.composite (.composite (.prime (.palette 4 4 [575, 1172, 9220] [396730583]) (.prime (.palette 4 4 [573, 1123, 8366] [2295899149]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [559, 1078, 7406] [1672407059]) (.prime (.palette 4 4 [557, 1050, 6770] [2262325321]) (.composite (.composite (.prime (.palette 4 4 [550, 1011, 6121] [1539458203]) (.composite (.composite (.prime (.palette 4 4 [543, 980, 5555] [2157072037]) (.composite (.prime (.palette 4 4 [539, 951, 5059] [1372487513]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [532, 919, 4667] [114929012267]) .size) (.composite (.composite (.prime (.palette 4 4 [526, 898, 4227] [485055029]) (.prime (.palette 4 4 [524, 869, 3921] [1169724211]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [515, 842, 3602] [1370042801]) (.prime (.palette 4 4 [513, 829, 3457] [2197108687]) .ratio)))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [398, 583, 1231, 11072] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [555, 1118, 9001] [741135839]) (.composite (.composite (.prime (.palette 4 4 [547, 1085, 7914] [1642200821]) (.prime (.palette 4 4 [544, 1041, 7180] [1534927351]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [532, 999, 6357] [203610088553]) .size) (.prime (.palette 4 4 [529, 973, 5811] [1913429611]) (.composite (.composite (.prime (.palette 4 4 [522, 936, 5254] [581372545]) (.composite (.composite (.prime (.palette 4 4 [516, 908, 4768] [2129208127]) (.composite (.prime (.palette 4 4 [512, 881, 4342] [1782322331]) (.composite (.composite (.prime (.palette 4 4 [506, 851, 4006] [1888522289]) (.composite (.composite (.prime (.palette 4 4 [500, 832, 3628] [2231176943]) .ratio)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [541, 1069, 7672] [344743483993]) .size) (.prime (.palette 4 4 [539, 1025, 6961] [2749319171]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [526, 983, 6162] [2444096989]) (.prime (.palette 4 4 [524, 958, 5633] [1657390727]) (.composite (.composite (.prime (.palette 4 4 [517, 922, 5093] [1269482453]) (.composite (.composite (.prime (.palette 4 4 [511, 894, 4622] [395226347]) (.composite (.prime (.palette 4 4 [507, 868, 4209] [2019120247]) (.composite (.composite (.prime (.palette 4 4 [501, 838, 3883] [2728785733]) (.composite (.composite (.prime (.palette 4 4 [495, 819, 3517] [1749794395]) .ratio)))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [531, 1002, 6656] [1225642241]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [518, 961, 5893] [1606083487]) (.prime (.palette 4 4 [516, 937, 5386] [2996029229]) (.composite (.composite (.prime (.palette 4 4 [509, 901, 4870] [1504284743]) (.composite (.composite (.prime (.palette 4 4 [503, 874, 4420] [468418553]) (.composite (.prime (.palette 4 4 [499, 848, 4025] [2934163069]) (.composite (.composite (.prime (.palette 4 4 [493, 819, 3713] [2633145367]) .ratio)))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [516, 954, 5808] [256095269]) (.prime (.exponent 8 (.palette 4 4 [514, 930, 5309] []) .size) (.composite (.composite (.prime (.palette 4 4 [507, 895, 4800] [1943993053]) (.composite (.composite (.prime (.palette 4 4 [501, 868, 4356] [3062178787]) (.composite (.prime (.palette 4 4 [497, 842, 3967] [2589059663]) (.composite (.composite (.prime (.palette 4 4 [491, 813, 3660] [1121020877]) .ratio))))))))))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [502, 898, 4953] [1117002881]) (.composite (.composite (.prime (.palette 4 4 [495, 864, 4478] [2918454083]) (.composite (.composite (.prime (.palette 4 4 [489, 838, 4064] [3249866237]) (.composite (.prime (.palette 4 4 [485, 813, 3701] [1866642193]) .ratio))))))))) .size) (.prime (.exponent 7 (.palette 4 4 [370, 493, 859, 4419] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [481, 816, 3857] [240099061]) (.composite (.prime (.palette 4 4 [477, 792, 3512] [2296853225]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [471, 778, 3383] [2929496279]) .ratio)) .size) .ratio))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1277 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨71,1,true⟩],81,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨71,1,true⟩],103,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1276,(by simp)⟩) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [728, 1994, 39405] [1452057625]) (.composite (.composite (.composite (.prime (.palette 4 4 [707, 1872, 34049] [821014097]) (.composite (.prime (.palette 4 4 [698, 1817, 30867] [920701021]) (.prime (.palette 4 4 [693, 1765, 28602] [1125055271]) (.composite (.prime (.palette 4 4 [684, 1716, 26070] [1100824147]) (.prime (.palette 4 4 [680, 1670, 21965] [1203124949]) (.composite (.prime (.palette 4 4 [672, 1547, 18276] [1734471745]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [646, 1437, 15074] [1287936719]) (.composite (.prime (.palette 4 4 [640, 1383, 13773] [1787367355]) (.composite (.composite (.prime (.palette 4 4 [630, 1343, 12109] [1138233577]) (.prime (.palette 4 4 [627, 1288, 10986] [1808003891]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [613, 1235, 9727] [1148979373]) (.prime (.palette 4 4 [610, 1203, 8891] [931642871]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [602, 1158, 8039] [278685019685]) .size) (.composite (.composite (.prime (.palette 4 4 [595, 1123, 7296] [1612009115]) (.composite (.prime (.palette 4 4 [590, 1090, 6643] [796695271]) (.composite (.composite (.prime (.palette 4 4 [583, 1053, 6130] [1463699605]) (.composite (.composite (.prime (.palette 4 4 [576, 1029, 5552] [1904830219]) (.prime (.palette 4 4 [574, 996, 5149] [1262003597]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [564, 965, 4731] [1335746191]) (.prime (.palette 4 4 [562, 950, 4541] [887035889]) (.composite (.prime (.palette 4 4 [558, 936, 4153] [888390397]) (.prime (.palette 4 4 [556, 904, 3669] [1703804615]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [546, 854, 3216] [1570744811]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [536, 823, 2964] [810472559]) (.composite (.prime (.palette 4 4 [532, 813, 2836] [1031476315]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [142, 166, 218, 474] []) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [691, 1808, 31754] [1437726203]) (.composite (.prime (.palette 4 4 [682, 1755, 28786] [1745017471]) (.prime (.palette 4 4 [677, 1705, 26673] [1393659437]) (.composite (.prime (.palette 4 4 [669, 1657, 24313] [711247633]) (.prime (.palette 4 4 [664, 1612, 20484] [1973191079]) (.composite (.prime (.palette 4 4 [656, 1494, 17044] [510706507]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [631, 1387, 14058] [1484324453]) (.composite (.prime (.palette 4 4 [625, 1336, 12844] [1017772681]) (.composite (.composite (.prime (.palette 4 4 [616, 1297, 11293] [1167130243]) (.prime (.palette 4 4 [613, 1243, 10246] [1076821169]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [599, 1193, 9071] [1772668399]) (.prime (.palette 4 4 [596, 1162, 8292] [476927261]) (.composite (.composite (.prime (.palette 4 4 [588, 1118, 7497] [224386583]) (.composite (.composite (.prime (.palette 4 4 [581, 1084, 6804] [1720720937]) (.composite (.prime (.palette 4 4 [576, 1053, 6196] [1165511533]) (.composite (.composite (.prime (.palette 4 4 [570, 1017, 5716] [510785767]) (.composite (.composite (.prime (.palette 4 4 [563, 994, 5178] [790520569]) (.prime (.palette 4 4 [561, 962, 4802] [544666511]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [551, 932, 4412] [976258981]) (.prime (.palette 4 4 [549, 918, 4235] [1315590107]) (.composite (.prime (.palette 4 4 [545, 904, 3873] [811659103]) (.prime (.palette 4 4 [544, 873, 3422] [1717536269]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [533, 825, 2999] [1493938841]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [137, 154, 191, 356] [159093909907]) .size)) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [662, 1681, 26412] [1269605255]) (.prime (.palette 4 4 [658, 1633, 24473] [2152399813]) (.composite (.prime (.exponent 8 (.palette 4 4 [650, 1587, 22308] [89237135753]) (.palette 4 4 [136, 153, 208] [1104368347])) (.prime (.palette 4 4 [646, 1544, 18795] [1013090671]) (.composite (.prime (.exponent 8 (.palette 4 4 [638, 1431, 15638] []) (.palette 4 4 [132, 134, 138] [474677923])) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [614, 1329, 12898] [361339453]) (.composite (.prime (.palette 4 4 [607, 1279, 11785] [1811259713]) (.composite (.composite (.prime (.palette 4 4 [598, 1242, 10361] [2203005803]) (.prime (.palette 4 4 [595, 1191, 9400] [1819085353]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [582, 1143, 8323] [307987319]) (.prime (.palette 4 4 [579, 1113, 7608] [289170229]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [572, 1071, 6879] [189267530335]) .size) (.composite (.composite (.prime (.palette 4 4 [565, 1039, 6243] [854951905]) (.composite (.prime (.palette 4 4 [560, 1008, 5685] [2127075077]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [553, 974, 5245] [235952473775]) .size) (.composite (.composite (.prime (.palette 4 4 [547, 952, 4751] [1213666865]) (.prime (.palette 4 4 [545, 922, 4406] [1335501847]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [535, 893, 4048] [648059261]) (.prime (.palette 4 4 [534, 879, 3885] [260833795]) (.composite (.prime (.palette 4 4 [530, 865, 3554] [1215738215]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [131, 144, 170, 272] [151823406883]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [649, 1600, 23504] [920503361]) (.composite (.prime (.palette 4 4 [641, 1555, 21424] [1232445493]) (.prime (.palette 4 4 [637, 1514, 18050] [1974828131]) (.composite (.prime (.palette 4 4 [629, 1402, 15019] [2273881111]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [605, 1302, 12388] [2296788569]) (.composite (.prime (.palette 4 4 [599, 1254, 11318] [1271872141]) (.composite (.composite (.prime (.palette 4 4 [590, 1217, 9951] [1655747887]) (.prime (.palette 4 4 [587, 1167, 9028] [765417557]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [574, 1120, 7993] [791773387]) (.prime (.palette 4 4 [571, 1091, 7306] [2161826033]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [564, 1050, 6606] [336015936659]) .size) (.composite (.composite (.prime (.palette 4 4 [557, 1018, 5995] [1135859885]) (.composite (.prime (.palette 4 4 [552, 988, 5459] [886738561]) (.composite (.composite (.prime (.palette 4 4 [546, 954, 5037] [1190701219]) (.composite (.composite (.prime (.palette 4 4 [540, 933, 4562] [633194173]) (.prime (.palette 4 4 [538, 903, 4231] [1931481323]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [528, 875, 3888] [1963752601]) (.prime (.palette 4 4 [526, 861, 3731] [815286503]) (.composite (.prime (.palette 4 4 [523, 848, 3413] [422490619]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [129, 139, 159, 232] [126917887387]) .size)) (.cut 0)))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1278 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],99,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [643, 1578, 22860] [1566006223]) (.composite (.prime (.palette 4 4 [635, 1534, 20837] [1017999131]) (.prime (.palette 4 4 [631, 1493, 17556] [759078349]) (.composite (.prime (.palette 4 4 [624, 1383, 14607] [1490622809]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [600, 1284, 12048] [1026386743]) (.composite (.prime (.palette 4 4 [594, 1237, 11008] [1540217411]) (.composite (.composite (.prime (.palette 4 4 [585, 1200, 9678] [1524892097]) (.prime (.palette 4 4 [582, 1151, 8781] [2153756923]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [569, 1104, 7774] [1769553893]) (.prime (.palette 4 4 [566, 1076, 7106] [1541165599]) (.composite (.composite (.prime (.palette 4 4 [559, 1035, 6425] [1573245085]) (.composite (.composite (.prime (.palette 4 4 [552, 1004, 5831] [1544543779]) (.composite (.prime (.palette 4 4 [547, 974, 5310] [281621903]) (.composite (.composite (.prime (.palette 4 4 [541, 941, 4899] [822277517]) (.composite (.composite (.prime (.palette 4 4 [535, 920, 4437] [1100599571]) (.prime (.palette 4 4 [533, 891, 4115] [667562437]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [523, 863, 3781] [1978697975]) (.prime (.palette 4 4 [522, 849, 3629] [2155547017]) .ratio)))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [128, 138, 157, 226] [51506907157]) .size)) (.prime (.exponent 7 (.palette 4 4 [405, 631, 1519, 20433] []) (.exponent 7 (.palette 4 4 [127, 134, 149, 198] [16821062429]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [619, 1450, 16571] [682486243]) (.composite (.prime (.palette 4 4 [612, 1343, 13788] [702940055]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [588, 1248, 11373] [2471253721]) (.composite (.prime (.palette 4 4 [582, 1201, 10391] [375457037]) (.composite (.composite (.prime (.palette 4 4 [574, 1166, 9135] [1150154927]) (.prime (.palette 4 4 [571, 1118, 8288] [2366711509]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [558, 1073, 7338] [2377040459]) (.prime (.palette 4 4 [555, 1045, 6708] [1778001265]) (.composite (.composite (.prime (.palette 4 4 [548, 1006, 6065] [1533448723]) (.composite (.composite (.prime (.palette 4 4 [541, 975, 5504] [2281124653]) (.composite (.prime (.palette 4 4 [537, 947, 5012] [2392515329]) (.composite (.composite (.prime (.palette 4 4 [531, 914, 4624] [1581037091]) (.composite (.composite (.prime (.palette 4 4 [525, 894, 4188] [1866000701]) (.prime (.palette 4 4 [523, 865, 3885] [355295851]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [513, 838, 3569] [1577205017]) .ratio)))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [124, 130, 140, 154] []) .size)) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [608, 1331, 13535] [2020151409]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [585, 1236, 11164] [2343259551]) (.composite (.prime (.palette 4 4 [579, 1190, 10200] [1370218187]) (.composite (.composite (.prime (.palette 4 4 [570, 1155, 8968] [223326361]) (.prime (.palette 4 4 [567, 1108, 8136] [1106659523]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [554, 1063, 7203] [1187458333]) (.prime (.palette 4 4 [552, 1036, 6585] [1596778567]) (.composite (.composite (.prime (.palette 4 4 [545, 997, 5954] [2059024661]) (.composite (.composite (.prime (.palette 4 4 [538, 966, 5403] [1920231339]) (.composite (.prime (.palette 4 4 [534, 938, 4920] [2366173751]) (.composite (.composite (.prime (.palette 4 4 [527, 906, 4539] [1022724229]) (.composite (.composite (.prime (.palette 4 4 [521, 886, 4112] [1375687963]) (.prime (.palette 4 4 [519, 857, 3813] [2353361917]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [510, 830, 3504] [1907557727]) .ratio))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [395, 578, 1214, 10769] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [550, 1103, 8754] [2686250001]) (.composite (.composite (.prime (.palette 4 4 [542, 1070, 7697] [2895690843]) (.prime (.palette 4 4 [539, 1026, 6983] [231997817]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [527, 985, 6182] [2622381607]) (.prime (.palette 4 4 [524, 959, 5651] [826866757]) (.composite (.composite (.prime (.palette 4 4 [518, 923, 5110] [1841805711]) (.composite (.composite (.prime (.palette 4 4 [511, 895, 4637] [2268853425]) (.composite (.prime (.palette 4 4 [507, 869, 4223] [1606297877]) (.composite (.composite (.prime (.palette 4 4 [501, 839, 3896] [134598367]) (.composite (.composite (.prime (.palette 4 4 [495, 821, 3529] [764281857]) .ratio)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [536, 1054, 7462] [2008401719]) (.prime (.palette 4 4 [534, 1011, 6770] [2178976813]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [521, 970, 5994] [564728819]) (.prime (.palette 4 4 [519, 945, 5479] [1332536809]) (.composite (.composite (.prime (.palette 4 4 [512, 909, 4954] [1654441339]) (.composite (.composite (.prime (.palette 4 4 [506, 881, 4496] [629626309]) (.composite (.prime (.palette 4 4 [502, 856, 4094] [1776744185]) (.composite (.composite (.prime (.palette 4 4 [496, 826, 3777] [1109657867]) .ratio))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [526, 988, 6473] [1150327567]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [514, 948, 5731] [403028561]) (.prime (.palette 4 4 [511, 924, 5239] [1122899875]) (.composite (.composite (.prime (.palette 4 4 [505, 889, 4737] [1408219177]) (.composite (.composite (.prime (.palette 4 4 [498, 862, 4299] [1237826455]) (.composite (.prime (.palette 4 4 [494, 837, 3914] [2654637395]) (.composite (.composite (.prime (.palette 4 4 [489, 808, 3612] [1520003417]) .ratio)))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [511, 941, 5649] [1663244843]) (.prime (.palette 4 4 [509, 917, 5163] [2355296017]) (.composite (.composite (.prime (.palette 4 4 [502, 883, 4669] [1079009011]) (.composite (.composite (.prime (.palette 4 4 [496, 856, 4237] [1420160589]) (.composite (.prime (.palette 4 4 [492, 831, 3858] [1581801121]) .ratio)))))))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [497, 886, 4817] [3481651087]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [491, 852, 4355] [164655330541]) .size) (.composite (.composite (.prime (.palette 4 4 [485, 826, 3952] [1013138899]) (.composite (.prime (.palette 4 4 [481, 802, 3599] [2288589311]) .ratio))))))))) .size) (.prime (.exponent 7 (.palette 4 4 [368, 489, 847, 4298] []) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [476, 805, 3751] [2490293339]) .ratio))) .size) .ratio)))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1279 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],81,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],99,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1278,(by simp)⟩) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [721, 1967, 38326] [1549457783]) (.composite (.composite (.composite (.prime (.palette 4 4 [701, 1846, 33116] [1098289855]) (.composite (.prime (.palette 4 4 [691, 1792, 30021] [1695345011]) (.prime (.palette 4 4 [687, 1741, 27818] [996244297]) (.composite (.prime (.palette 4 4 [678, 1692, 25356] [720812765]) (.prime (.palette 4 4 [674, 1647, 21363] [437796475]) (.composite (.prime (.palette 4 4 [666, 1525, 17775] [717238223]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [640, 1417, 14661] [1363703329]) (.composite (.prime (.palette 4 4 [634, 1364, 13395] [828202997]) (.composite (.composite (.prime (.palette 4 4 [624, 1324, 11777] [834861479]) (.prime (.palette 4 4 [621, 1270, 10685] [300995581]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [607, 1218, 9460] [1596550691]) (.prime (.palette 4 4 [604, 1187, 8648] [432874873]) (.composite (.composite (.prime (.palette 4 4 [597, 1142, 7819] [1814888491]) (.composite (.composite (.prime (.palette 4 4 [589, 1107, 7096] [244649749]) (.composite (.prime (.exponent 8 (.palette 4 4 [584, 1075, 6461] [221608302473]) .size) (.composite (.composite (.prime (.palette 4 4 [578, 1038, 5962] [1613040827]) (.composite (.composite (.prime (.palette 4 4 [571, 1015, 5400] [529448357]) (.prime (.palette 4 4 [569, 983, 5008] [707731267]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [559, 952, 4601] [1604726369]) (.prime (.palette 4 4 [557, 937, 4416] [318358303]) (.composite (.prime (.palette 4 4 [553, 923, 4039] [1078171859]) (.prime (.exponent 8 (.palette 4 4 [551, 892, 3568] [331383026089]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [541, 842, 3128] [145106315461]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [531, 812, 2882] [1954682497]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [141, 165, 215, 461] []) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [684, 1783, 30884] [619879861]) (.composite (.prime (.palette 4 4 [675, 1730, 27997] [928084337]) (.prime (.palette 4 4 [671, 1681, 25943] [339050659]) (.composite (.prime (.exponent 8 (.palette 4 4 [662, 1634, 23647] [12674237951]) (.palette 4 4 [139, 158, 221] [884057533])) (.prime (.palette 4 4 [658, 1590, 19923] [1476631753]) (.composite (.prime (.palette 4 4 [650, 1473, 16577] [439166309]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [626, 1368, 13673] [1002714091]) (.composite (.prime (.palette 4 4 [619, 1317, 12492] [1565370887]) (.composite (.composite (.prime (.palette 4 4 [610, 1279, 10983] [745536941]) (.prime (.palette 4 4 [607, 1226, 9965] [2094852703]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [593, 1176, 8822] [1517239553]) (.prime (.palette 4 4 [590, 1146, 8065] [1580607667]) (.composite (.composite (.prime (.palette 4 4 [583, 1103, 7292] [1640613721]) (.composite (.composite (.prime (.palette 4 4 [576, 1069, 6617] [948781159]) (.composite (.prime (.palette 4 4 [571, 1038, 6026] [1856821091]) (.composite (.composite (.prime (.palette 4 4 [564, 1003, 5560] [1197480329]) (.composite (.composite (.prime (.palette 4 4 [558, 980, 5036] [1086933143]) (.prime (.palette 4 4 [556, 949, 4670] [1980115297]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [546, 919, 4291] [248823467]) (.prime (.palette 4 4 [544, 905, 4119] [877486549]) (.composite (.prime (.palette 4 4 [540, 891, 3767] [1829956241]) (.prime (.palette 4 4 [539, 861, 3328] [1896007363]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [136, 153, 189, 347] [157711721373]) .size)) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [656, 1657, 25688] [517576937]) (.prime (.palette 4 4 [652, 1610, 23803] [1084884107]) (.composite (.prime (.palette 4 4 [644, 1565, 21696] [1172583175]) (.prime (.palette 4 4 [640, 1523, 18280] [647459201]) (.composite (.prime (.exponent 8 (.palette 4 4 [632, 1411, 15210] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [608, 1311, 12545] [1618261395]) (.composite (.prime (.palette 4 4 [602, 1262, 11462] [486346447]) (.composite (.composite (.prime (.palette 4 4 [593, 1225, 10077] [1984296773]) (.prime (.palette 4 4 [590, 1175, 9143] [688723047]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [576, 1127, 8095] [2208249849]) (.prime (.palette 4 4 [574, 1098, 7399] [1785175067]) (.composite (.composite (.prime (.palette 4 4 [566, 1057, 6690] [609761169]) (.composite (.composite (.prime (.palette 4 4 [559, 1024, 6072] [1162629679]) (.composite (.prime (.palette 4 4 [555, 994, 5529] [1764795723]) (.composite (.composite (.prime (.palette 4 4 [548, 960, 5101] [1174751297]) (.composite (.composite (.prime (.palette 4 4 [542, 939, 4620] [304818399]) (.prime (.palette 4 4 [540, 909, 4285] [642638169]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [530, 880, 3937] [1555016275]) (.prime (.palette 4 4 [529, 867, 3779] [898953773]) (.composite (.prime (.palette 4 4 [525, 854, 3456] [787818761]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [131, 142, 168, 264] [98785316621]) .size)) (.cut 0)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1280 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨79,1,true⟩],99,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [626, 1517, 21124] [2557137097]) (.composite (.prime (.palette 4 4 [618, 1475, 19255] [2172915293]) (.prime (.palette 4 4 [615, 1435, 16222] [1660825339]) (.composite (.prime (.exponent 8 (.palette 4 4 [607, 1329, 13498] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [584, 1235, 11133] [513527713]) (.composite (.prime (.palette 4 4 [578, 1189, 10172] [537139061]) (.composite (.composite (.prime (.palette 4 4 [570, 1154, 8943] [1227459623]) (.prime (.palette 4 4 [567, 1106, 8114] [987617149]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [554, 1062, 7184] [213162659]) (.prime (.palette 4 4 [551, 1034, 6567] [1301136121]) (.composite (.composite (.prime (.palette 4 4 [544, 995, 5937] [923564203]) (.composite (.composite (.prime (.palette 4 4 [537, 965, 5388] [447477397]) (.composite (.prime (.palette 4 4 [533, 937, 4907] [1376816393]) (.composite (.composite (.prime (.palette 4 4 [527, 905, 4527] [213343547]) (.composite (.composite (.prime (.palette 4 4 [521, 885, 4100] [1054473509]) (.prime (.exponent 8 (.palette 4 4 [519, 856, 3803] []) .size) .ratio)))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [125, 134, 150, 209] [186129944051]) .size)) (.prime (.exponent 7 (.palette 4 4 [397, 614, 1460, 18881] []) (.exponent 7 (.palette 4 4 [124, 131, 143, 183] [100398301739]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [603, 1394, 15313] [2546766037]) (.composite (.prime (.palette 4 4 [596, 1291, 12741] [2143120961]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [573, 1199, 10509] [1756675279]) (.composite (.prime (.palette 4 4 [567, 1155, 9602] [2285476283]) (.composite (.composite (.prime (.palette 4 4 [559, 1121, 8442] [1946697449]) (.prime (.palette 4 4 [556, 1075, 7659] [585600307]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [543, 1031, 6781] [2009378477]) (.prime (.palette 4 4 [541, 1005, 6198] [755617783]) (.composite (.composite (.prime (.palette 4 4 [534, 967, 5604] [240755749]) (.composite (.composite (.prime (.palette 4 4 [527, 938, 5086] [900602011]) (.composite (.prime (.palette 4 4 [523, 910, 4631] [1009568999]) (.composite (.composite (.prime (.palette 4 4 [517, 879, 4273] [1273831061]) (.composite (.composite (.prime (.palette 4 4 [511, 859, 3870] [2159759627]) .ratio)))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [122, 127, 134, 143] []) .size)) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [592, 1280, 12507] [730193143]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [569, 1188, 10316] [911946617]) (.composite (.prime (.palette 4 4 [564, 1144, 9425] [1922246189]) (.composite (.composite (.prime (.palette 4 4 [555, 1111, 8287] [1291073807]) (.prime (.palette 4 4 [553, 1065, 7518] [2210958581]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [540, 1022, 6656] [2416488491]) (.prime (.palette 4 4 [538, 995, 6085] [1355176209]) (.composite (.composite (.prime (.palette 4 4 [531, 958, 5502] [649299187]) (.composite (.composite (.prime (.palette 4 4 [524, 929, 4993] [1647036493]) (.composite (.prime (.exponent 8 (.palette 4 4 [520, 902, 4546] [358128214177]) .size) (.composite (.composite (.prime (.palette 4 4 [514, 871, 4195] [2706932483]) (.composite (.composite (.prime (.palette 4 4 [508, 851, 3799] [2631702621]) .ratio))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [388, 563, 1167, 9951] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [536, 1060, 8089] [690612823]) (.composite (.composite (.prime (.palette 4 4 [528, 1029, 7112] [1721189149]) (.prime (.exponent 8 (.palette 4 4 [525, 987, 6453] [423126209327]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [513, 947, 5713] [2991461937]) (.prime (.palette 4 4 [511, 922, 5222] [2545464643]) (.composite (.composite (.prime (.palette 4 4 [504, 888, 4722] [3065309449]) (.composite (.composite (.prime (.palette 4 4 [498, 861, 4285] [1030558391]) (.composite (.prime (.palette 4 4 [494, 835, 3902] [232314099]) .ratio)))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [522, 1013, 6895] [1197134753]) (.prime (.palette 4 4 [520, 971, 6256] [2449827739]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [508, 932, 5538] [430142789]) (.prime (.palette 4 4 [506, 908, 5063] [2674213951]) (.composite (.composite (.prime (.palette 4 4 [499, 874, 4578] [938565373]) (.composite (.composite (.prime (.palette 4 4 [493, 847, 4154] [3192485827]) (.composite (.prime (.palette 4 4 [489, 822, 3783] [2278398383]) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [512, 950, 5982] [303768457]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [500, 911, 5296] [2620245527]) (.prime (.palette 4 4 [498, 888, 4841] [625514773]) (.composite (.composite (.prime (.palette 4 4 [492, 855, 4377] [1466547199]) (.composite (.composite (.prime (.palette 4 4 [485, 829, 3972] [2523362881]) .ratio))))))))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [498, 905, 5220] [2528451021]) (.prime (.palette 4 4 [496, 881, 4771] [3126581079]) (.composite (.composite (.prime (.palette 4 4 [489, 848, 4314] [1747132997]) (.composite (.composite (.prime (.palette 4 4 [483, 823, 3915] [815977083]) .ratio)))))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [484, 851, 4451] [3341781769]) (.composite (.composite (.prime (.palette 4 4 [478, 819, 4024] [3672091867]) .ratio)))) .size) (.prime (.exponent 7 (.palette 4 4 [360, 476, 814, 3971] []) .size) .ratio))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1281 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨83,1,true⟩],91,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [629, 1554, 22593] [1568666027]) (.prime (.palette 4 4 [625, 1510, 20935] [429104497]) (.composite (.prime (.palette 4 4 [617, 1468, 19082] [291740453]) (.prime (.palette 4 4 [613, 1428, 16077] [1501173235]) (.composite (.prime (.palette 4 4 [606, 1323, 13377] [437082983]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [582, 1229, 11034] [1247521801]) (.composite (.prime (.palette 4 4 [576, 1183, 10081] [575217149]) (.composite (.composite (.prime (.palette 4 4 [568, 1149, 8863] [284709119]) (.prime (.palette 4 4 [565, 1101, 8041] [2297887045]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [552, 1057, 7119] [889075163]) (.prime (.palette 4 4 [550, 1029, 6508] [2115273505]) (.composite (.composite (.prime (.palette 4 4 [543, 991, 5884] [2398248739]) (.composite (.composite (.prime (.palette 4 4 [536, 961, 5340] [637501981]) (.composite (.prime (.palette 4 4 [532, 933, 4863] [1041994673]) (.composite (.composite (.prime (.palette 4 4 [525, 901, 4486] [180440627]) (.composite (.composite (.prime (.palette 4 4 [519, 881, 4064] [1726374701]) (.prime (.palette 4 4 [517, 852, 3769] [1406069755]) .ratio)))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [126, 136, 157, 232] [242585167831]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [616, 1480, 20106] [1806005501]) (.composite (.prime (.palette 4 4 [608, 1439, 18327] [2319354913]) (.prime (.palette 4 4 [605, 1400, 15440] [2103257111]) (.composite (.prime (.palette 4 4 [597, 1297, 12847] [1861407739]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [575, 1204, 10597] [1039157429]) (.composite (.prime (.palette 4 4 [569, 1160, 9682] [2018203417]) (.composite (.composite (.prime (.palette 4 4 [560, 1126, 8512] [1160553139]) (.prime (.palette 4 4 [558, 1079, 7723] [910564289]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [545, 1036, 6837] [1212174559]) (.prime (.palette 4 4 [542, 1009, 6250] [1732995821]) (.composite (.composite (.prime (.palette 4 4 [535, 971, 5651] [1821674375]) (.composite (.composite (.prime (.palette 4 4 [529, 941, 5128] [2566960313]) (.composite (.prime (.palette 4 4 [524, 914, 4670] [1809679933]) (.composite (.composite (.prime (.palette 4 4 [518, 883, 4309] [1372033879]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [512, 863, 3903] [351354160777]) .size) .ratio))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [124, 132, 147, 199] [230717582959]) .size)) (.prime (.exponent 7 (.palette 4 4 [392, 604, 1425, 17971] []) (.exponent 7 (.palette 4 4 [123, 129, 140, 174] [130406191879]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [593, 1360, 14575] [2090793977]) (.composite (.prime (.palette 4 4 [586, 1260, 12127] [2675121109]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [564, 1170, 10002] [1433990267]) (.composite (.prime (.palette 4 4 [558, 1127, 9139] [909691351]) (.composite (.composite (.prime (.palette 4 4 [550, 1094, 8035] [1183124893]) (.prime (.palette 4 4 [547, 1049, 7290] [219217583]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [534, 1006, 6454] [2144000689]) (.prime (.palette 4 4 [532, 980, 5900] [2267192003]) (.composite (.composite (.prime (.palette 4 4 [525, 943, 5334] [795490697]) (.composite (.composite (.prime (.palette 4 4 [519, 915, 4841] [169386551]) (.composite (.prime (.palette 4 4 [514, 888, 4408] [1758712435]) (.composite (.composite (.prime (.palette 4 4 [508, 858, 4067] [2441968825]) .ratio))))))))))))))))))))))))))))))))) (.palette 4 4 [120, 125, 131, 136] [11925583])) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [582, 1248, 11904] [2119510979]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [560, 1159, 9819] [2367743341]) (.composite (.prime (.exponent 8 (.palette 4 4 [554, 1116, 8971] [279902906417]) .size) (.composite (.composite (.prime (.palette 4 4 [546, 1084, 7887] [876070331]) (.prime (.palette 4 4 [544, 1039, 7156] [444152473]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [531, 997, 6335] [276952504583]) .size) (.prime (.palette 4 4 [529, 971, 5791] [2396702437]) (.composite (.composite (.prime (.palette 4 4 [522, 935, 5236] [1748250991]) (.composite (.composite (.prime (.palette 4 4 [515, 906, 4752] [2005714129]) (.composite (.prime (.palette 4 4 [511, 880, 4327] [1730817461]) (.composite (.composite (.prime (.palette 4 4 [505, 850, 3993] [929599679]) .ratio)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [383, 553, 1139, 9471] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [527, 1034, 7700] [937489571]) (.composite (.composite (.prime (.palette 4 4 [519, 1004, 6769] [1317224417]) (.prime (.palette 4 4 [517, 963, 6142] [420002395]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [505, 923, 5437] [2644957829]) (.prime (.palette 4 4 [502, 900, 4970] [948064255]) (.composite (.composite (.prime (.palette 4 4 [496, 866, 4494] [263852605]) (.composite (.composite (.prime (.palette 4 4 [490, 840, 4078] [420574339]) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [514, 988, 6563] [1641028789]) (.prime (.palette 4 4 [511, 948, 5954] [2598608183]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [499, 909, 5271] [2518085929]) (.prime (.palette 4 4 [497, 886, 4819] [3133196459]) (.composite (.composite (.prime (.palette 4 4 [491, 853, 4357] [1766095169]) (.composite (.composite (.prime (.palette 4 4 [485, 827, 3954] [885818495]) .ratio)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 4 4 [504, 927, 5693] [446101724861]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [492, 889, 5041] [2638699363]) (.prime (.palette 4 4 [490, 866, 4608] [2046871865]) (.composite (.composite (.prime (.palette 4 4 [484, 834, 4166] [3552148331]) .ratio)))))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [490, 883, 4968] [3576968273]) (.prime (.palette 4 4 [488, 860, 4541] [3701532067]) (.composite (.composite (.prime (.palette 4 4 [481, 828, 4106] [654287401]) .ratio))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [476, 831, 4236] [880270397]) (.composite (.composite (.prime (.palette 4 4 [470, 799, 3831] [1504734071]) .ratio)))) .size) .ratio)))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1282 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],99,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [373, 566, 1291, 14768] []) (.palette 4 4 [117, 120, 127, 143] [30163297])) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [556, 1233, 11977] [2598401951]) (.composite (.prime (.palette 4 4 [549, 1142, 9966] [415658851]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [528, 1061, 8220] [506623949]) (.composite (.prime (.palette 4 4 [522, 1021, 7510] [172892689]) (.composite (.composite (.prime (.palette 4 4 [515, 991, 6603] [773967451]) (.prime (.palette 4 4 [512, 951, 5990] [1687660409]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [500, 912, 5304] [1737619495]) (.prime (.palette 4 4 [498, 888, 4848] [1553541701]) (.composite (.composite (.prime (.palette 4 4 [492, 855, 4384] [918799247]) .ratio))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [545, 1132, 9783] [1383166277]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [525, 1051, 8069] [1174963723]) (.composite (.prime (.palette 4 4 [519, 1012, 7372] [2192592551]) (.composite (.composite (.prime (.palette 4 4 [512, 982, 6482] [2923123853]) (.prime (.palette 4 4 [509, 942, 5881] [2244607999]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [497, 904, 5206] [2022714209]) (.prime (.palette 4 4 [495, 880, 4759] [1503786451]) (.composite (.composite (.prime (.palette 4 4 [489, 847, 4303] [2392975033]) .ratio)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [364, 518, 1032, 7783] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [493, 937, 6327] [3394073957]) (.composite (.composite (.prime (.palette 4 4 [486, 910, 5563] [1051294583]) (.prime (.palette 4 4 [484, 873, 5047] [2369255149]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [473, 837, 4468] [2458968371]) .ratio))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [481, 896, 5393] [3950346115]) (.prime (.palette 4 4 [479, 859, 4893] [441366449]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [468, 824, 4332] [1893722863]) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [472, 840, 4679] [4390920251]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [461, 806, 4142] [1444470949]) .ratio)))))) .size) .ratio)))))))))))))))))) (.exponent 6 (.prime (.palette 4 4 [117, 121, 128, 146] [634380283]) .size) .size)) (.prime (.exponent 6 (.palette 4 4 [287, 368, 552, 1221, 11744] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [535, 1099, 9234] [1500146411]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [515, 1021, 7616] [1688809669]) (.composite (.prime (.palette 4 4 [509, 983, 6959] [3725186153]) (.composite (.composite (.prime (.palette 4 4 [502, 954, 6118] [1839032099]) (.prime (.palette 4 4 [499, 915, 5551] [3052538257]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [488, 878, 4914] [584467727]) (.prime (.palette 4 4 [486, 855, 4492] [2785138813]) .ratio))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [359, 508, 1003, 7347] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [484, 911, 5972] [3181114571]) (.composite (.composite (.prime (.palette 4 4 [477, 884, 5251] [1768809113]) (.prime (.palette 4 4 [475, 848, 4764] [3531263683]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [464, 813, 4218] [2065278749]) .ratio))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [472, 870, 5091] [918105037]) (.prime (.palette 4 4 [470, 835, 4619] [1390099391]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [463, 816, 4416] [3214830485]) .ratio) .size) .ratio))))))))))))))) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 4 [358, 505, 994, 7212] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [481, 902, 5863] [1833862813]) (.composite (.composite (.prime (.palette 4 4 [474, 876, 5155] [3665974239]) (.prime (.palette 4 4 [472, 840, 4677] [1856107237]) .ratio)))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [469, 862, 4997] [1371812363]) (.prime (.palette 4 4 [467, 827, 4534] [1450912009]) .ratio)))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [460, 809, 4335] [647417347]) .ratio) .size) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 4 [282, 344, 475, 886, 5655] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [446, 799, 4289] [3870661073]) .ratio))) .size) .ratio)) .size) .ratio))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1283 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨89,1,false⟩],91,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [614, 1501, 21070] [506488793]) (.prime (.exponent 8 (.palette 4 4 [610, 1458, 19524] []) (.palette 4 4 [130, 143, 189] [675285997])) (.composite (.prime (.palette 4 4 [602, 1418, 17796] [2557906199]) (.prime (.palette 4 4 [599, 1379, 14993] [1770871537]) (.composite (.prime (.palette 4 4 [592, 1278, 12475] [2126680301]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [569, 1187, 10290] [1388460259]) (.composite (.prime (.palette 4 4 [563, 1143, 9401] [2620151903]) (.composite (.composite (.prime (.palette 4 4 [555, 1109, 8266] [1388636789]) (.prime (.palette 4 4 [552, 1064, 7499] [1388669047]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [539, 1021, 6639] [1202122217]) (.prime (.palette 4 4 [537, 994, 6069] [1830978283]) (.composite (.composite (.prime (.palette 4 4 [530, 957, 5488] [254957569]) (.composite (.composite (.prime (.palette 4 4 [524, 928, 4980] [825816511]) (.composite (.prime (.palette 4 4 [519, 901, 4535] [2121957659]) (.composite (.composite (.prime (.palette 4 4 [513, 870, 4184] [247457201]) (.composite (.composite (.prime (.exponent 8 .ratio .size) .ratio))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [124, 133, 152, 217] [38643831229]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [602, 1429, 18750] [2595132767]) (.composite (.prime (.palette 4 4 [594, 1389, 17091] [2525177323]) (.prime (.palette 4 4 [591, 1352, 14399] [274166909]) (.composite (.prime (.palette 4 4 [584, 1252, 11981] [1853032777]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [561, 1163, 9882] [2834238023]) (.composite (.prime (.palette 4 4 [556, 1120, 9029] [2504579731]) (.composite (.composite (.prime (.palette 4 4 [547, 1087, 7938] [344934193]) (.prime (.palette 4 4 [545, 1042, 7202] [298312139]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [532, 1000, 6376] [2726664469]) (.prime (.palette 4 4 [530, 974, 5829] [2134498991]) (.composite (.composite (.prime (.palette 4 4 [523, 938, 5270] [577614413]) (.composite (.composite (.prime (.palette 4 4 [517, 909, 4783] [769503347]) (.composite (.prime (.palette 4 4 [512, 882, 4355] [1149825823]) (.composite (.composite (.prime (.palette 4 4 [506, 852, 4018] [507457597]) .ratio)))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [122, 129, 142, 185] [71017948741]) .size)) (.prime (.exponent 7 (.palette 4 4 [385, 591, 1376, 16759] []) (.exponent 7 (.palette 4 4 [121, 126, 135, 162] [243251365069]) .size)) (.composite (.prime (.exponent 7 (.prime (.exponent 8 (.palette 4 4 [579, 1313, 13592] [331249197107]) .size) (.composite (.prime (.palette 4 4 [573, 1217, 11309] [1351199911]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [551, 1130, 9328] [1853992649]) (.composite (.prime (.palette 4 4 [545, 1088, 8523] [2499430333]) (.composite (.composite (.prime (.palette 4 4 [537, 1056, 7493] [487945279]) (.prime (.palette 4 4 [534, 1013, 6798] [2509961477]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [522, 972, 6019] [1806568987]) (.prime (.palette 4 4 [520, 947, 5502] [1214183393]) (.composite (.composite (.prime (.palette 4 4 [513, 911, 4975] [1304464739]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [507, 883, 4514] [453744280541]) .size) (.composite (.prime (.palette 4 4 [503, 857, 4111] [620573809]) .ratio)))))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [569, 1205, 11102] [3080565473]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [547, 1120, 9157] [1019978287]) (.composite (.prime (.palette 4 4 [542, 1078, 8366] [2871796379]) (.composite (.composite (.prime (.palette 4 4 [534, 1046, 7356] [2814397577]) (.prime (.palette 4 4 [531, 1003, 6674] [1179017491]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [519, 963, 5908] [492177101]) (.prime (.palette 4 4 [517, 938, 5401] [485658199]) (.composite (.composite (.prime (.palette 4 4 [510, 903, 4883] [2813855557]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [504, 875, 4432] [465320684923]) .size) (.composite (.prime (.palette 4 4 [499, 849, 4035] [2364907847]) .ratio))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [376, 541, 1100, 8833] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [515, 999, 7180] [844350593]) (.composite (.composite (.prime (.palette 4 4 [507, 969, 6313] [3432906539]) (.prime (.palette 4 4 [505, 930, 5728] [2808455017]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [493, 892, 5071] [400963127]) (.prime (.palette 4 4 [491, 869, 4635] [2440896373]) (.composite (.composite (.prime (.palette 4 4 [485, 836, 4191] [1051653919]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [502, 954, 6120] [1979459143]) (.prime (.palette 4 4 [499, 915, 5553] [1519684829]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [488, 878, 4916] [2926494019]) (.prime (.palette 4 4 [486, 855, 4494] [1920001241]) (.composite (.composite (.prime (.palette 4 4 [480, 823, 4063] [987473483]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [492, 895, 5309] [1673167007]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [481, 859, 4701] [3059388097]) (.prime (.palette 4 4 [479, 836, 4297] [3719287283]) .ratio))))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [478, 852, 4633] [418625531]) (.prime (.palette 4 4 [476, 830, 4235] [597303169]) .ratio)))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [465, 802, 3951] [1206838559]) .ratio) .size) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.composite (.prime (.palette 4 4 [127, 137, 159, 236] [2440372709]) (.composite (.prime (.palette 4 4 [126, 134, 151, 210] [1518199777]) (.prime (.palette 4 4 [125, 132, 145, 188] [1537780467]) (.composite (.prime (.palette 4 4 [124, 129, 139, 152] [677446799]) .size))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1284 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],81,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨83,1,true⟩],91,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨89,1,false⟩],91,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],99,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1281,(List.forall_mem_cons.mpr ⟨node1283,(List.forall_mem_cons.mpr ⟨node1282,(by simp)⟩)⟩)⟩) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [656, 1672, 27163] [831784271]) (.composite (.prime (.palette 4 4 [647, 1623, 24624] [1554284227]) (.prime (.exponent 8 (.palette 4 4 [643, 1577, 22817] []) (.palette 4 4 [137, 155, 221] [511492703])) (.composite (.prime (.palette 4 4 [635, 1533, 20798] [2180208781]) (.prime (.palette 4 4 [631, 1491, 17522] [1265209163]) (.composite (.prime (.exponent 8 (.palette 4 4 [623, 1382, 14580] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [599, 1283, 12025] [1536476561]) (.composite (.prime (.palette 4 4 [593, 1235, 10987] [1999196197]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [584, 1199, 9660] [159819159991]) .size) (.prime (.palette 4 4 [582, 1150, 8764] [1249447853]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [568, 1103, 7759] [1725677683]) (.prime (.palette 4 4 [566, 1075, 7093] [1134363497]) (.composite (.composite (.prime (.palette 4 4 [558, 1034, 6413] [1652932091]) (.composite (.composite (.prime (.palette 4 4 [551, 1003, 5820] [1870019909]) (.composite (.prime (.palette 4 4 [547, 974, 5300] [2039393401]) (.composite (.composite (.prime (.palette 4 4 [541, 940, 4890] [921196939]) (.composite (.composite (.prime (.palette 4 4 [534, 919, 4429] [1423137493]) (.prime (.exponent 8 (.palette 4 4 [533, 890, 4108] []) .size) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [523, 862, 3774] [1483528657]) (.prime (.palette 4 4 [521, 849, 3622] [2036449199]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [132, 146, 177, 305] [49518097543]) .size)) (.cut 0)))) (.exponent 6 (.palette 4 4 [124, 134, 150, 183, 327] []) .size)) (.composite (.composite (.prime (.cut 1) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [585, 1369, 17204] [1856431975]) (.composite (.prime (.palette 4 4 [578, 1331, 15681] [726325139]) (.prime (.palette 4 4 [574, 1295, 13212] [1349314453]) (.composite (.prime (.palette 4 4 [567, 1200, 10993] [408762881]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [545, 1114, 9067] [1952443663]) (.composite (.prime (.palette 4 4 [540, 1073, 8284] [1796562683]) (.composite (.composite (.prime (.palette 4 4 [532, 1041, 7283] [199082153]) (.prime (.palette 4 4 [529, 998, 6608] [876647539]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [517, 958, 5850] [1283305325]) (.prime (.palette 4 4 [515, 933, 5348] [368530999]) (.composite (.composite (.prime (.palette 4 4 [508, 898, 4835] [254043877]) (.composite (.composite (.prime (.palette 4 4 [502, 871, 4388] [2855790043]) (.composite (.prime (.palette 4 4 [498, 845, 3996] [257709863]) .ratio))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [119, 125, 136, 170] [40772920093]) .size)) (.prime (.exponent 7 (.palette 4 4 [377, 574, 1318, 15377] []) (.exponent 7 (.palette 4 4 [118, 122, 129, 149] [218382452069]) .size)) (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [563, 1258, 12471] [3032831899]) (.composite (.prime (.palette 4 4 [556, 1165, 10377] [1389354095]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [535, 1082, 8559] [2839540609]) (.composite (.prime (.palette 4 4 [530, 1042, 7820] [3084099797]) (.composite (.composite (.prime (.palette 4 4 [522, 1012, 6875] [1243426631]) (.prime (.palette 4 4 [519, 970, 6238] [761821]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [507, 931, 5522] [1972211267]) (.prime (.palette 4 4 [505, 907, 5048] [243874777]) (.composite (.composite (.prime (.palette 4 4 [499, 873, 4564] [872409931]) (.composite (.composite (.prime (.palette 4 4 [492, 846, 4142] [3011091445]) .ratio)))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [553, 1155, 10186] [1433050841]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [532, 1072, 8402] [1890811319]) (.composite (.prime (.palette 4 4 [526, 1032, 7676] [3026943683]) (.composite (.composite (.prime (.palette 4 4 [518, 1002, 6749] [1380541249]) (.prime (.palette 4 4 [516, 961, 6123] [1752035707]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [504, 922, 5421] [1999542117]) (.prime (.palette 4 4 [502, 898, 4955] [1815445663]) (.composite (.composite (.prime (.palette 4 4 [495, 865, 4481] [2482355229]) .ratio)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [368, 525, 1053, 8104] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [500, 956, 6588] [2328757113]) (.composite (.composite (.prime (.palette 4 4 [493, 929, 5792] [1389307603]) (.prime (.palette 4 4 [490, 890, 5255] [2934751009]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [479, 854, 4653] [666716543]) (.prime (.palette 4 4 [477, 832, 4253] [2098913997]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [488, 914, 5615] [556951823]) (.prime (.palette 4 4 [485, 877, 5095] [1135975669]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [474, 841, 4511] [3086000171]) (.prime (.palette 4 4 [472, 819, 4123] [3882723601]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [478, 857, 4872] [647641255]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [467, 822, 4313] [3237821369]) .ratio)))))) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [465, 816, 4251] [269388067]) .ratio))))) .size) .ratio))))))))))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 4 [120, 127, 139, 177] [2969732113]) (.prime (.palette 4 4 [120, 124, 133, 158] [30079619]) .size))) .size)) (.cut 2)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1285 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],75,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨79,1,true⟩],99,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],81,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1280,(List.forall_mem_cons.mpr ⟨node1284,(by simp)⟩)⟩) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [702, 1891, 35415] [494799713]) (.composite (.composite (.composite (.prime (.palette 4 4 [682, 1775, 30601] [1939780441]) (.composite (.prime (.palette 4 4 [673, 1722, 27741] [1506220997]) (.prime (.palette 4 4 [669, 1673, 25705] [1641590239]) (.composite (.prime (.palette 4 4 [660, 1627, 23430] [688871531]) (.prime (.palette 4 4 [656, 1583, 19740] [831786493]) (.composite (.prime (.palette 4 4 [648, 1466, 16425] [858610889]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [624, 1362, 13548] [513633991]) (.composite (.prime (.palette 4 4 [617, 1311, 12378] [578844947]) (.composite (.composite (.prime (.palette 4 4 [608, 1273, 10883] [1017603761]) (.prime (.palette 4 4 [605, 1221, 9874] [240575563]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [591, 1171, 8742] [565814933]) (.prime (.palette 4 4 [589, 1141, 7991] [375852847]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [581, 1098, 7225] []) .size) (.composite (.composite (.prime (.palette 4 4 [574, 1065, 6557] [413196019]) (.composite (.prime (.palette 4 4 [569, 1033, 5971] [1177463711]) (.composite (.composite (.prime (.palette 4 4 [563, 998, 5509] [1259137469]) (.composite (.composite (.prime (.palette 4 4 [556, 976, 4990] [1489261283]) (.prime (.palette 4 4 [554, 945, 4628] [1144937077]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [544, 915, 4252] [1007317127]) (.prime (.palette 4 4 [542, 901, 4081] [711358969]) (.composite (.prime (.palette 4 4 [539, 887, 3733] [524778341]) (.prime (.palette 4 4 [537, 857, 3297] [828366463]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [138, 161, 207, 426] []) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 4 [667, 1714, 28538] [1812410707]) (.composite (.prime (.palette 4 4 [658, 1663, 25871] [346661879]) (.prime (.palette 4 4 [653, 1616, 23972] [1376131093]) (.composite (.prime (.palette 4 4 [645, 1571, 21851] [1409577497]) (.prime (.palette 4 4 [641, 1529, 18410] [842049631]) (.composite (.prime (.palette 4 4 [634, 1416, 15318] [571093283]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [609, 1315, 12634] [1831294477]) (.composite (.prime (.palette 4 4 [603, 1266, 11544] [2104733009]) (.composite (.composite (.prime (.palette 4 4 [594, 1229, 10149] [2029130267]) (.prime (.palette 4 4 [591, 1179, 9208] [300901561]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [578, 1131, 8152] [966525671]) (.prime (.exponent 8 (.palette 4 4 [575, 1102, 7452] []) .size) (.composite (.composite (.prime (.palette 4 4 [568, 1060, 6738] [483360847]) (.composite (.composite (.prime (.palette 4 4 [561, 1028, 6115] [1552219633]) (.composite (.prime (.palette 4 4 [556, 998, 5568] [1800593237]) (.composite (.composite (.prime (.palette 4 4 [550, 964, 5137] [556792223]) (.composite (.composite (.prime (.palette 4 4 [543, 942, 4653] [2009723201]) (.prime (.palette 4 4 [541, 912, 4316] [193441159]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [532, 883, 3965] [1883457869]) (.prime (.palette 4 4 [530, 870, 3806] [840305203]) (.composite (.prime (.palette 4 4 [526, 857, 3481] [1249742807]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [134, 149, 181, 320] [178035785131]) .size)) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [639, 1593, 23737] [2108197183]) (.prime (.palette 4 4 [635, 1548, 21995] [1299052141]) (.composite (.prime (.palette 4 4 [627, 1505, 20049] [279907409]) (.prime (.palette 4 4 [623, 1464, 16891] [1658561127]) (.composite (.prime (.exponent 8 (.palette 4 4 [616, 1356, 14054] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [592, 1260, 11592] [625224869]) (.composite (.prime (.palette 4 4 [586, 1213, 10591] [870389193]) (.composite (.composite (.prime (.palette 4 4 [577, 1177, 9312] [1012757059]) (.prime (.palette 4 4 [574, 1129, 8448] [1087130097]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [561, 1083, 7480] [1146929327]) (.prime (.palette 4 4 [559, 1055, 6837] [951609693]) (.composite (.composite (.prime (.palette 4 4 [552, 1016, 6182] [1214483159]) (.composite (.composite (.prime (.palette 4 4 [545, 985, 5610] [699515241]) (.composite (.prime (.palette 4 4 [540, 956, 5109] [2296660909]) (.composite (.composite (.prime (.palette 4 4 [534, 923, 4714] [873474471]) (.composite (.composite (.prime (.palette 4 4 [528, 903, 4269] [1438190137]) (.prime (.palette 4 4 [526, 874, 3960] [1012463183]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [517, 846, 3638] [1011238373]) .ratio))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [128, 139, 161, 244] [160436338619]) .size)) (.cut 0)))))))))) (.exponent 6 (.palette 4 4 [126, 140, 163, 212, 448] []) .size)) (.cut 1)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1286 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨71,1,false⟩],73,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨71,1,true⟩],81,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1277,(by simp)⟩) (.exponent 6 (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [790, 2440, 66943] [889740613]) (.composite (.prime (.exponent 8 (.palette 4 4 [777, 2299, 54520] [23562746153]) (.palette 4 4 [178, 252, 656] [1660608787])) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [759, 2127, 44804] [144776239427]) (.palette 4 4 [170, 225, 503] [153981691])) (.composite (.composite (.composite (.prime (.palette 4 4 [738, 1996, 38714] [759281707]) (.composite (.prime (.palette 4 4 [728, 1937, 35096] [695935727]) (.prime (.exponent 8 (.palette 4 4 [723, 1882, 32520] []) (.palette 4 4 [154, 185, 315] [1175736187])) (.composite (.prime (.palette 4 4 [714, 1830, 29642] [1426444193]) (.prime (.palette 4 4 [710, 1780, 24974] [768190615]) (.composite (.prime (.palette 4 4 [701, 1649, 20780] [1083028091]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [675, 1532, 17139] [659313205]) (.composite (.prime (.palette 4 4 [668, 1475, 15660] [1678212761]) (.composite (.composite (.prime (.palette 4 4 [658, 1432, 13768] [1224475955]) (.prime (.palette 4 4 [655, 1373, 12491] [880447297]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [640, 1317, 11059] [1227361631]) (.prime (.palette 4 4 [637, 1283, 10109] [821606509]) (.composite (.composite (.prime (.palette 4 4 [628, 1235, 9141] [1293259783]) (.composite (.composite (.prime (.palette 4 4 [621, 1197, 8295] [266275897]) (.composite (.prime (.palette 4 4 [616, 1162, 7554] [1085008829]) (.composite (.composite (.prime (.palette 4 4 [608, 1123, 6969] [785118167]) (.composite (.composite (.prime (.palette 4 4 [602, 1098, 6312] [599209481]) (.prime (.palette 4 4 [599, 1063, 5855] [369771775]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [589, 1029, 5379] [1027854197]) (.prime (.palette 4 4 [587, 1013, 5163] [869187595]) (.composite (.prime (.palette 4 4 [583, 998, 4722] [885659087]) (.prime (.palette 4 4 [581, 964, 4172] [471433309]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [569, 911, 3657] [1487908777]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [559, 878, 3370] [955714069]) (.composite (.prime (.palette 4 4 [556, 866, 3225] [1160953721]) (.prime (.palette 4 4 [554, 855, 3063] [1517715823]) (.composite (.prime (.palette 4 4 [551, 837, 2910] [1138269971]) (.composite (.composite (.prime (.palette 4 4 [546, 823, 2702] [1644050021]) (.prime (.palette 4 4 [545, 803, 2512] [207985915]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [537, 778, 2302] [1391383793]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [152, 189, 285, 917] [71499901939]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [757, 2210, 50379] [483779327]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [740, 2044, 41401] [65483436149]) (.palette 4 4 [165, 216, 465] [1327713661])) (.composite (.composite (.composite (.prime (.palette 4 4 [719, 1919, 35773] [1593846733]) (.composite (.prime (.palette 4 4 [709, 1862, 32430] [1278910121]) (.prime (.exponent 8 (.palette 4 4 [705, 1809, 30050] []) (.palette 4 4 [150, 178, 291] [1537729789])) (.composite (.prime (.palette 4 4 [696, 1759, 27390] [1427910983]) (.prime (.palette 4 4 [691, 1711, 23077] [435048769]) (.composite (.prime (.palette 4 4 [683, 1586, 19201] [1400322557]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [657, 1473, 15838] [1675088083]) (.composite (.prime (.palette 4 4 [650, 1418, 14470] [680942351]) (.composite (.composite (.prime (.palette 4 4 [641, 1376, 12722] [1168270853]) (.prime (.palette 4 4 [638, 1320, 11542] [1138391719]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [623, 1266, 10219] [623065529]) (.prime (.palette 4 4 [620, 1233, 9341] [422319451]) (.composite (.composite (.prime (.palette 4 4 [612, 1187, 8446] [695456593]) (.composite (.composite (.prime (.palette 4 4 [605, 1151, 7665] [1148527]) (.composite (.prime (.palette 4 4 [600, 1117, 6980] [1393529483]) (.composite (.composite (.prime (.palette 4 4 [593, 1079, 6440] [1702230017]) (.composite (.composite (.prime (.palette 4 4 [586, 1055, 5833] [1310257439]) (.prime (.palette 4 4 [584, 1021, 5410] [472763161]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [573, 989, 4970] [409965971]) (.prime (.palette 4 4 [571, 974, 4771] [490432237]) (.composite (.prime (.palette 4 4 [567, 959, 4364] [434366153]) (.prime (.palette 4 4 [566, 927, 3855] [1808469739]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [555, 875, 3379] [1438716031]) (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [545, 844, 3114] [149048253427]) .size) (.composite (.prime (.palette 4 4 [541, 833, 2980] [240911663]) (.prime (.palette 4 4 [540, 822, 2830] [1143170089]) (.composite (.prime (.palette 4 4 [537, 805, 2689] [1528979237]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [146, 176, 248, 637] []) .size)) (.cut 0))))) (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [153, 190, 289, 942] [98485247453]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [150, 182, 262, 709] [63244152171]) .size) (.composite (.prime (.palette 4 4 [148, 175, 236, 555] [530067271]) (.composite (.composite (.prime (.palette 4 4 [145, 166, 214, 447] [766118797]) (.composite (.composite (.composite (.prime (.palette 4 4 [142, 160, 199, 372] [1384547877]) (.composite (.prime (.palette 4 4 [141, 156, 189, 331] [1553242913]) (.prime (.palette 4 4 [140, 153, 182, 295] [458454195]) (.composite (.prime (.palette 4 4 [139, 151, 174, 239] [592025935]) (.prime (.palette 4 4 [138, 148, 160, 196] [196506361]) (.composite (.prime (.palette 4 4 [137, 140, 146, 155] [275175125]) .size))))))))))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1287 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩],69,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨71,1,true⟩],75,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨73,1,true⟩],75,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],85,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1272,(List.forall_mem_cons.mpr ⟨node1273,(List.forall_mem_cons.mpr ⟨node1275,(by simp)⟩)⟩)⟩) (.exponent 6 (.composite (.prime (.exponent 7 (.prime (.palette 4 4 [835, 2716, 88924] [1187380057]) (.cut 0)) (.exponent 7 (.palette 4 4 [156, 201, 322, 1252] [25663973911]) .size)) (.prime (.exponent 7 (.cut 1) (.exponent 7 (.palette 4 4 [154, 192, 294, 971] [66612393527]) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [772, 2275, 53387] [652752211]) (.composite (.composite (.prime (.palette 4 4 [754, 2105, 43872] [628024337]) (.composite (.composite (.composite (.prime (.palette 4 4 [733, 1976, 37909] [1212995209]) (.composite (.prime (.palette 4 4 [723, 1917, 34366] [1063031093]) (.prime (.exponent 8 (.palette 4 4 [718, 1863, 31844] []) (.palette 4 4 [153, 183, 309] [1584344057])) (.composite (.prime (.palette 4 4 [709, 1811, 29026] [714793979]) (.prime (.palette 4 4 [705, 1762, 24455] [1095195117]) (.composite (.prime (.palette 4 4 [696, 1632, 20348] [1208261881]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [670, 1516, 16783] [1196654999]) (.composite (.prime (.palette 4 4 [663, 1459, 15334] [950560803]) (.composite (.composite (.prime (.palette 4 4 [653, 1417, 13482] [608364129]) (.prime (.palette 4 4 [650, 1359, 12232] [1475992027]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [635, 1303, 10829] [398158597]) (.prime (.palette 4 4 [632, 1270, 9899] [1654118783]) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [624, 1222, 8951] []) .size) (.composite (.composite (.prime (.palette 4 4 [616, 1185, 8123] [1058674691]) (.composite (.prime (.palette 4 4 [611, 1150, 7397] [1012769519]) (.composite (.composite (.prime (.palette 4 4 [604, 1111, 6824] [680118701]) (.composite (.composite (.prime (.palette 4 4 [597, 1086, 6181] [245162227]) (.prime (.palette 4 4 [595, 1051, 5733] [1654851813]) (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [585, 1018, 5267] [128694105943]) .size) (.prime (.exponent 8 (.palette 4 4 [583, 1003, 5055] [202497125161]) .size) (.composite (.prime (.palette 4 4 [579, 987, 4624] [275017429]) (.prime (.palette 4 4 [577, 954, 4085] [1660358607]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [565, 901, 3581] [842233043]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [555, 869, 3299] [358360631]) (.composite (.prime (.palette 4 4 [552, 857, 3158] [253788099]) (.prime (.palette 4 4 [550, 846, 2999] [1337952437]) (.composite (.prime (.palette 4 4 [547, 828, 2850] [1403347201]) (.composite (.composite (.prime (.palette 4 4 [542, 814, 2646] [987640487]) (.prime (.palette 4 4 [541, 795, 2460] [1399478393]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [148, 180, 256, 675] []) .size)) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [742, 2053, 41758] [1412214245]) (.composite (.composite (.composite (.prime (.palette 4 4 [721, 1927, 36082] [1667190205]) (.composite (.prime (.palette 4 4 [711, 1870, 32710] [477443033]) (.prime (.exponent 8 (.palette 4 4 [707, 1817, 30309] []) (.palette 4 4 [150, 179, 294] [438241261])) (.composite (.prime (.palette 4 4 [698, 1766, 27627] [753729815]) (.prime (.palette 4 4 [693, 1719, 23276] [1301841649]) (.composite (.prime (.palette 4 4 [685, 1592, 19367] [681823469]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [659, 1479, 15974] [450624739]) (.composite (.prime (.palette 4 4 [652, 1424, 14595] [918187103]) (.composite (.composite (.prime (.palette 4 4 [642, 1382, 12832] [983172725]) (.prime (.palette 4 4 [639, 1325, 11642] [1681857655]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [625, 1272, 10307] [1302985193]) (.prime (.palette 4 4 [622, 1239, 9422] [259696363]) (.composite (.composite (.prime (.palette 4 4 [614, 1192, 8519] [353043457]) (.composite (.composite (.prime (.palette 4 4 [606, 1156, 7731] [306891199]) (.composite (.prime (.palette 4 4 [601, 1122, 7040] [1356719387]) (.composite (.composite (.prime (.palette 4 4 [594, 1084, 6496] [643207601]) (.composite (.composite (.prime (.palette 4 4 [588, 1060, 5883] [571325807]) (.prime (.palette 4 4 [585, 1026, 5457] [1391123785]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [575, 993, 5013] [686343587]) (.prime (.palette 4 4 [573, 978, 4812] [1071271645]) (.composite (.prime (.palette 4 4 [569, 963, 4401] [519123449]) (.prime (.palette 4 4 [567, 931, 3888] [559170427]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [556, 879, 3408] [1620233935]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [546, 848, 3140] [313183747]) (.composite (.prime (.exponent 8 (.palette 4 4 [543, 836, 3006] []) .size) (.prime (.palette 4 4 [541, 826, 2855] [1437811033]) (.composite (.prime (.palette 4 4 [538, 808, 2713] [771384725]) (.composite (.composite (.prime (.palette 4 4 [534, 795, 2518] [1264585523]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [144, 170, 225, 503] []) .size)) (.cut 2))))))))) (.exponent 6 (.palette 4 4 [135, 158, 205, 331, 1327] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1288 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨67,1,true⟩],141,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨71,1,true⟩],117,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],115,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],77,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1264,(List.forall_mem_cons.mpr ⟨node1265,(List.forall_mem_cons.mpr ⟨node1266,(List.forall_mem_cons.mpr ⟨node1271,(by simp)⟩)⟩)⟩)⟩) (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [487, 943, 3439, 162010] []) (.exponent 7 (.palette 4 4 [174, 239, 440, 2655] []) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.palette 4 4 [831, 2435, 58745] [826373837]) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [808, 2286, 50760] [41245968229]) (.palette 4 4 [175, 232, 523] [995652997])) (.composite (.prime (.exponent 8 (.palette 4 4 [797, 2218, 46016] [78573181793]) (.palette 4 4 [171, 220, 455] [1236613453])) (.prime (.palette 4 4 [792, 2155, 42639] [1188792691]) (.composite (.prime (.exponent 8 (.palette 4 4 [782, 2095, 38865] [91629196559]) (.palette 4 4 [164, 202, 363] [243013357])) (.prime (.exponent 8 (.palette 4 4 [777, 2039, 32745] [122672769337]) (.palette 4 4 [162, 195, 300] [369886333])) (.composite (.prime (.exponent 8 (.palette 4 4 [768, 1889, 27245] []) (.palette 4 4 [158, 177, 241] [59674597])) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [738, 1754, 22472] [102975918139]) (.palette 4 4 [146, 155, 176] [1094537797])) (.composite (.prime (.exponent 8 (.palette 4 4 [731, 1689, 20532] [61875945623]) (.palette 4 4 [143, 147, 156] [1258167133])) (.composite (.composite (.prime (.palette 4 4 [720, 1640, 18052] [414736349]) (.prime (.exponent 8 (.palette 4 4 [716, 1572, 16378] [110823560047]) .size) (.cut 0))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [166, 220, 384, 1867] []) .size)) (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 8 (.palette 4 4 [835, 2558, 67457] [102349825027]) (.palette 4 4 [191, 280, 812] [84039569])) (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [815, 2366, 55435] [80753278369]) (.palette 4 4 [182, 250, 622] [800177801])) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [792, 2221, 47900] [75385475993]) (.palette 4 4 [172, 225, 493] [482197049])) (.composite (.prime (.palette 4 4 [782, 2155, 43423] [565481221]) (.prime (.exponent 8 (.palette 4 4 [777, 2094, 40236] []) (.palette 4 4 [165, 206, 390] [1112176649])) (.composite (.prime (.palette 4 4 [767, 2035, 36676] [495571243]) (.prime (.palette 4 4 [762, 1980, 30900] [736476989]) (.composite (.prime (.palette 4 4 [753, 1835, 25710] [1035958537]) (.composite (.cut 1))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [161, 210, 343, 1422] [66096957631]) .size)) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 4 [841, 2677, 80558] [1089692473]) (.composite (.prime (.palette 4 4 [827, 2522, 65609] [1003434029]) (.composite (.composite (.prime (.palette 4 4 [808, 2333, 53916] [888584303]) (.composite (.composite (.composite (.prime (.exponent 8 (.palette 4 4 [785, 2190, 46588] [106447167991]) (.palette 4 4 [170, 222, 480] [1198448983])) (.composite (.prime (.palette 4 4 [774, 2125, 42234] [699821387]) (.prime (.palette 4 4 [769, 2065, 39134] [618254929]) (.composite (.prime (.palette 4 4 [760, 2007, 35671] [582055301]) (.prime (.palette 4 4 [755, 1953, 30053] [1123803283]) (.composite (.prime (.exponent 8 (.palette 4 4 [746, 1809, 25006] []) (.palette 4 4 [154, 170, 221] [1378897783])) (.cut 2))))))))))))))))))))) (.exponent 7 (.palette 4 4 [159, 201, 313, 1103] [77724116959]) .size)) (.composite (.cut 3))))))))) (.exponent 6 (.prime (.exponent 7 (.palette 4 4 [175, 242, 447, 2745] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [171, 230, 409, 2120] [24954933375]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [169, 223, 376, 1711] [15117944923]) .size) (.prime (.palette 4 4 [168, 216, 348, 1365] [873754965]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [164, 207, 315, 1027] [69681628851]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [162, 198, 284, 803] [61856265775]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [159, 188, 258, 647] [60848364421]) .size) (.composite (.composite (.composite (.prime (.palette 4 4 [156, 181, 240, 538] [680595037]) (.composite (.prime (.palette 4 4 [154, 177, 228, 479] [576238585]) (.prime (.exponent 7 (.palette 4 4 [154, 174, 220, 428] []) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [152, 170, 210, 347] [90817101559]) .size) (.prime (.palette 4 4 [151, 167, 192, 283] [1005257233]) (.composite (.prime (.palette 4 4 [150, 159, 175, 225] [534811533]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [146, 151, 159, 183] [80138307]) (.composite (.prime (.palette 4 4 [145, 147, 152, 156] [759708479]) .size)))))))))))))))))))))))))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node1289 (cut1263 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨53,1,true⟩],61,5⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨53,1,true⟩,⟨59,1,true⟩],97,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨53,1,true⟩],61,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩],69,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨71,1,false⟩],73,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],81,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],75,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node1253,(List.forall_mem_cons.mpr ⟨cut1263,(List.forall_mem_cons.mpr ⟨node1288,(List.forall_mem_cons.mpr ⟨node1287,(List.forall_mem_cons.mpr ⟨node1286,(List.forall_mem_cons.mpr ⟨node1279,(List.forall_mem_cons.mpr ⟨node1285,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.cut 0))))))))))))))))))) (.exponent 7 (.palette 4 4 [182, 262, 518, 3782] [16080133609]) .size)) (.cut 1)))) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [186, 271, 546, 4210] [39543070279]) .size) (.prime (.exponent 7 (.palette 4 4 [185, 260, 498, 3402] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [181, 247, 455, 2627] [30131470559]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [178, 240, 419, 2121] [60788131387]) .size) (.prime (.exponent 7 (.palette 4 4 [177, 232, 388, 1692] [18649977205]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [173, 222, 351, 1273] [31132361619]) .size) (.composite (.prime (.palette 4 4 [171, 213, 317, 996] [19031183]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [168, 202, 287, 802] [43563092389]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [165, 194, 267, 667] [58979117949]) .size) (.composite (.prime (.exponent 7 (.palette 4 4 [163, 190, 254, 594] [37314447001]) .size) (.prime (.palette 4 4 [162, 187, 244, 531] [865703067]) (.composite (.prime (.exponent 7 (.palette 4 4 [161, 183, 233, 430] [45804487255]) .size) (.prime (.palette 4 4 [160, 180, 214, 351] [776629169]) (.composite (.prime (.exponent 7 (.palette 4 4 [158, 171, 195, 279] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [154, 163, 177, 227] [360826659]) (.composite (.prime (.palette 4 4 [153, 158, 169, 193] [570381215]) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [151, 155, 159, 168] [2318380597]) .size) .size)))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [69, 72, 75, 79] [4889275403]) .size))) .size))) (.composite (.composite (.prime (.cut 2) (.prime (.exponent 6 (.palette 4 4 [319, 471, 886, 3091, 120995] []) (.exponent 6 (.palette 4 4 [140, 168, 225, 395, 1983] []) .size)) (.composite (.composite (.prime (.cut 3) (.composite (.prime (.cut 4) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 4 [750, 2180, 48999] [572141809]) (.composite (.composite (.prime (.palette 4 4 [733, 2016, 40266] [953148123]) (.composite (.composite (.composite (.prime (.palette 4 4 [712, 1893, 34793] [701299971]) (.composite (.prime (.palette 4 4 [703, 1837, 31542] [1745733607]) (.prime (.exponent 8 (.palette 4 4 [698, 1784, 29226] []) (.palette 4 4 [149, 175, 283] [926684883])) (.composite (.prime (.palette 4 4 [689, 1735, 26640] [1019651881]) (.prime (.exponent 8 (.palette 4 4 [685, 1688, 22445] [190659288783]) (.palette 4 4 [143, 161, 205] [1749167787])) (.composite (.prime (.palette 4 4 [677, 1564, 18675] [370676179]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [651, 1452, 15404] [1741181021]) (.composite (.prime (.exponent 8 (.palette 4 4 [644, 1398, 14074] [160835107297]) .size) (.composite (.composite (.prime (.palette 4 4 [635, 1357, 12373] [523798091]) (.prime (.palette 4 4 [632, 1302, 11226] [543126473]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [617, 1249, 9939] [769826263]) (.prime (.exponent 8 (.palette 4 4 [614, 1216, 9085] []) .size) (.composite (.composite (.prime (.palette 4 4 [606, 1171, 8215] [1349008831]) (.composite (.composite (.prime (.palette 4 4 [599, 1135, 7455] [1860633729]) (.composite (.prime (.palette 4 4 [594, 1102, 6789] [1849608741]) (.composite (.composite (.prime (.palette 4 4 [587, 1064, 6264] [1558815759]) (.composite (.composite (.prime (.palette 4 4 [581, 1040, 5673] [1516995793]) (.prime (.palette 4 4 [578, 1007, 5262] [1778754167]) (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [568, 975, 4834] [1157748637]) (.prime (.exponent 8 (.palette 4 4 [566, 960, 4640] [235338789859]) .size) (.composite (.prime (.palette 4 4 [562, 946, 4244] [980320711]) (.prime (.exponent 8 (.palette 4 4 [560, 914, 3749] [214863680453]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [550, 863, 3287] [862182257]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 4 [539, 832, 3028] [866023229]) (.composite (.prime (.exponent 8 (.palette 4 4 [536, 821, 2898] []) .size) (.prime (.palette 4 4 [535, 811, 2753] [468277863]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 4 [145, 174, 245, 620] []) .size)) (.cut 5)))) (.exponent 6 (.composite (.composite (.prime (.palette 4 4 [148, 179, 255, 671] [583533323]) (.composite (.prime (.exponent 7 (.palette 4 4 [146, 172, 230, 525] [135073731943]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [143, 163, 208, 423] [48078556909]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 4 [140, 157, 194, 351] [136484068997]) .size) (.composite (.prime (.palette 4 4 [139, 154, 184, 313] [827609089]) (.prime (.palette 4 4 [138, 151, 177, 279] [1291323731]) (.composite (.prime (.palette 4 4 [137, 148, 169, 227] [494536303]) (.prime (.palette 4 4 [136, 145, 155, 185] [78988505]) (.composite (.prime (.palette 4 4 [135, 138, 142, 147] [226994485]) .size)))))))))))))))))))) .size)) (.cut 6)))))))))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro cut1263
  apply (RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,1,true),(43,1,true)],49,6)).mpr
  exact RankTwelveCertificate.node1289 ((RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(31,1,true),(43,1,true),(53,1,true)],61,5)).mp cut1263)
