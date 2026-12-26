import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
theorem node2430 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,true⟩],63,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) .primitive) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [261, 384, 797, 6564] [9642609769]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [258, 369, 720, 5134] [55232571677]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [254, 350, 652, 4137] [14345470655]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [248, 335, 606, 3441] [13928597959]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [246, 329, 577, 3062] []) .size) (.prime (.exponent 7 (.palette 5 6 [245, 323, 556, 2737] [21072251905]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [242, 317, 531, 2220] [51378178805]) .size) (.prime (.exponent 7 (.palette 5 6 [241, 311, 487, 1813] [18418625443]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [239, 295, 444, 1442] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [232, 281, 403, 1172] []) (.composite (.prime (.exponent 7 (.palette 5 6 [230, 274, 385, 999] [20972228429]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [228, 269, 361, 867] []) .size) (.prime (.exponent 7 (.palette 5 6 [227, 261, 344, 756] [7670168341]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [223, 254, 324, 645] [9174504971]) .size) (.prime (.exponent 7 (.palette 5 6 [222, 250, 310, 575] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [220, 243, 294, 502] [54527414227]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [218, 238, 280, 440] []) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [217, 234, 268, 396] [2526856769]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [215, 228, 257, 347] [22263875555]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 225, 245, 311] [26263146365]) .size) (.prime (.exponent 7 (.palette 5 6 [212, 220, 235, 282] [101981756971]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [210, 216, 226, 257] [703716953]) (.prime (.palette 5 6 [209, 213, 221, 232] [31643431]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2431 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],85,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [204, 259, 411, 1585] [11427361783]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 254, 392, 1410] []) .size) (.prime (.exponent 7 (.palette 5 6 [201, 249, 377, 1261] [24921690193]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [199, 244, 360, 1022] [33332317061]) .size) (.prime (.exponent 7 (.palette 5 6 [199, 240, 330, 835] [28295322259]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [197, 228, 301, 664] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [191, 217, 274, 540] []) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 212, 261, 460] [33096305501]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 207, 245, 399] []) .size) (.prime (.exponent 7 (.palette 5 6 [187, 202, 233, 348] [19241960869]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [184, 196, 220, 297] [3672540539]) .size) (.prime (.exponent 7 (.palette 5 6 [183, 193, 210, 265] []) .size) (.composite (.composite (.prime (.palette 5 6 [181, 188, 200, 231] [355028419]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [180, 184, 190, 203] [31279795069]) .size) .size))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [198, 247, 375, 1294] []) .size) (.prime (.palette 5 6 [197, 242, 361, 1157] [1916235977]) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 237, 345, 938] [161285135965]) .size) (.prime (.palette 5 6 [194, 233, 316, 766] [143888123]) (.composite (.prime (.exponent 7 (.palette 5 6 [193, 222, 289, 609] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [187, 211, 262, 495] []) (.composite (.prime (.palette 5 6 [186, 206, 250, 422] [198526837]) (.composite (.composite (.prime (.palette 5 6 [184, 202, 235, 366] [189832231]) (.prime (.palette 5 6 [183, 196, 224, 319] [1390237565]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [180, 191, 210, 272] [1490926243]) (.prime (.palette 5 6 [179, 187, 201, 243] [1607910137]) (.composite (.composite (.prime (.palette 5 6 [177, 183, 191, 212] [336607403]) (.composite (.composite (.prime (.palette 5 6 [176, 179, 182, 186] [1337538197]) .size))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [172, 195, 239, 354, 1111] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [192, 233, 335, 883] [140888824507]) .size) (.prime (.exponent 7 (.palette 5 6 [191, 229, 307, 721] [28751273261]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 217, 280, 574] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [184, 207, 254, 466] []) (.composite (.prime (.palette 5 6 [183, 201, 243, 397] [272869603]) (.composite (.composite (.prime (.palette 5 6 [181, 198, 228, 345] [2148099745]) (.prime (.palette 5 6 [180, 192, 217, 301] [2117191835]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [177, 187, 204, 256] [19330117]) (.prime (.palette 5 6 [176, 184, 195, 229] [294768959]) (.composite (.composite (.prime (.palette 5 6 [175, 179, 186, 200] [1120847357]) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [190, 226, 301, 694] [37570044433]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [188, 214, 275, 552] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [182, 204, 249, 449] []) (.composite (.prime (.palette 5 6 [181, 199, 238, 383] [2202479423]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [179, 195, 224, 332] []) .size) (.prime (.palette 5 6 [178, 190, 213, 290] [1077196375]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [175, 184, 200, 247] [2012761097]) (.prime (.palette 5 6 [175, 181, 191, 220] [223105867]) (.composite (.composite (.prime (.palette 5 6 [173, 177, 182, 192] [1316008225]) .size))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [187, 213, 272, 542] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [182, 203, 247, 441] []) (.composite (.prime (.exponent 7 (.palette 5 6 [180, 198, 236, 376] [57180274057]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [178, 194, 221, 326] []) .size) (.prime (.exponent 7 (.palette 5 6 [178, 188, 211, 284] [4779276209]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [175, 183, 198, 242] [125344495]) (.prime (.exponent 7 (.palette 5 6 [174, 180, 190, 216] []) .size) (.composite (.composite (.prime (.palette 5 6 [172, 176, 180, 189] [68770583]) .size)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [168, 180, 200, 243, 425] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [164, 173, 188, 219, 322] []) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [170, 182, 202, 271] [1404629357]) (.prime (.palette 5 6 [170, 177, 192, 236] [2504800159]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [167, 172, 181, 201] [1254176705]) (.prime (.palette 5 6 [166, 169, 173, 180] [22052083]) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [161, 168, 175, 188, 226] []) .size) (.prime (.exponent 6 (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [164, 169, 176, 190] [321094825]) .size))))) .size) .size)))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2432 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],73,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],85,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2431,(by simp)⟩) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [226, 316, 598, 3687] [23174981705]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [223, 304, 539, 2883] [70293676669]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [220, 289, 489, 2323] [12898593247]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [215, 277, 454, 1932] [70723786727]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [213, 271, 433, 1720] []) .size) (.prime (.exponent 7 (.palette 5 6 [212, 266, 416, 1537] [152062217441]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [210, 261, 397, 1246] [47183470933]) .size) (.prime (.exponent 7 (.palette 5 6 [209, 256, 365, 1018] [13278034499]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 244, 333, 810] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [201, 232, 302, 658] []) (.composite (.prime (.palette 5 6 [199, 226, 289, 561] [194532013]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [197, 222, 271, 487] []) .size) (.prime (.exponent 7 (.palette 5 6 [196, 215, 258, 425] [40089644405]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [193, 210, 243, 362] [1478930347]) (.prime (.palette 5 6 [192, 206, 232, 323] [519802769]) (.composite (.composite (.prime (.palette 5 6 [190, 201, 220, 282] [390707315]) (.composite (.composite (.prime (.palette 5 6 [189, 197, 210, 247] [261551309]) (.composite (.prime (.palette 5 6 [188, 193, 200, 222] [441995041]) (.composite (.composite (.prime (.palette 5 6 [186, 188, 192, 194] [1039457923]) .size)))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [219, 296, 518, 2664] [21138209227]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [215, 281, 470, 2147] [28575830329]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [270, 437, 1786] [20622768925]) (.prime (.palette 5 6 [268, 424, 1655] [29843959655]) (.composite (.prime (.palette 5 6 [264, 412, 1508] [30580686739]) (.prime (.palette 5 6 [263, 401, 1271] [28201172885]) (.composite (.prime (.palette 5 6 [260, 372, 1057] [1477095937]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [250, 345, 872] []) (.composite (.prime (.palette 5 6 [247, 332, 796] [24725948155]) (.composite (.composite (.prime (.palette 5 6 [243, 323, 700] [29430085801]) (.prime (.palette 5 6 [242, 309, 635] [25917095027]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [237, 297, 562] [16196257645]) (.prime (.palette 5 6 [236, 289, 514] [1980456503]) (.composite (.composite (.prime (.palette 5 6 [233, 278, 465] [19579158245]) (.composite (.composite (.prime (.palette 5 6 [230, 270, 422] [10549218779]) (.composite (.prime (.palette 5 6 [228, 262, 384] [12670263079]) (.composite (.composite (.prime (.palette 5 6 [225, 253, 354] [16049823061]) (.composite (.composite (.prime (.palette 5 6 [223, 247, 321] [6653487691]) (.prime (.palette 5 6 [222, 239, 297] [16983026765]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [218, 232, 273] [18861131983]) (.prime (.palette 5 6 [217, 228, 262] [10792226225]) (.palette 5 6 [211, 216, 225, 240] [1740477041]))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [209, 264, 416, 1589] []) .size) (.prime (.exponent 7 (.palette 5 6 [208, 259, 400, 1420] [2005628423]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [206, 254, 382, 1152] [15489636019]) .size) (.prime (.exponent 7 (.palette 5 6 [205, 250, 351, 941] [13220026229]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [203, 237, 320, 748] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [197, 226, 290, 608] []) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 220, 278, 518] [13207643419]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [193, 216, 260, 450] []) .size) (.prime (.exponent 7 (.palette 5 6 [192, 210, 248, 392] [36387760019]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [189, 204, 233, 334] [28538703949]) .size) (.prime (.exponent 7 (.palette 5 6 [189, 201, 223, 298] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 196, 212, 260] []) .size) (.composite (.composite (.prime (.palette 5 6 [185, 192, 202, 228] [223019003]) (.composite (.prime (.palette 5 6 [184, 188, 193, 206] [5737927]) .size)))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 277, 458, 2043] [4207900205]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [208, 265, 426, 1700] [162549427141]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [206, 260, 406, 1512] []) .size) (.prime (.exponent 7 (.palette 5 6 [205, 255, 390, 1352] [131260039699]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [203, 250, 373, 1096] [177359980079]) .size) (.prime (.exponent 7 (.palette 5 6 [202, 246, 342, 895] [29737670425]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [200, 233, 312, 712] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [194, 222, 283, 579] []) (.composite (.prime (.exponent 7 (.palette 5 6 [193, 217, 271, 493] [183448561847]) .size) (.composite (.composite (.prime (.palette 5 6 [191, 212, 254, 428] [72600893]) (.prime (.palette 5 6 [190, 206, 242, 373] [313456783]) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 201, 227, 318] [39712632017]) .size) (.prime (.palette 5 6 [186, 197, 217, 284] [311985955]) (.composite (.composite (.prime (.palette 5 6 [184, 192, 207, 248] [1562519209]) (.composite (.composite (.prime (.palette 5 6 [183, 188, 197, 217] [593014039]) (.composite (.prime (.palette 5 6 [182, 185, 188, 196] [949703891]) .size)))))))))))))))))))))))))))))))))))))))))) .size) (.cut 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2433 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [255, 398, 943, 12190] []) (.palette 5 6 [91, 101, 120, 199] [7818469])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [249, 378, 862, 9412] []) (.palette 5 6 [87, 93, 105, 140] [23770597])) (.composite (.prime (.exponent 7 (.palette 5 6 [245, 367, 794, 7598] [16426011275]) (.palette 5 6 [84, 88, 94, 107] [188623261])) (.prime (.exponent 7 (.palette 5 6 [243, 355, 734, 6061] [11688546853]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [239, 340, 665, 4561] [6083760739]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [236, 326, 600, 3568] [4547822495]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [232, 310, 544, 2875] [5996717909]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [227, 297, 505, 2391] [16188066733]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [224, 291, 481, 2128] []) .size) (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [286, 463, 1902] [1496672129]) (.prime (.palette 5 6 [284, 451, 1602] [24625981879]) (.composite (.prime (.palette 5 6 [280, 417, 1333] [16308578075]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [270, 388, 1099] []) (.composite (.prime (.palette 5 6 [267, 373, 1005] [10254276473]) (.composite (.composite (.prime (.palette 5 6 [263, 362, 883] [1744683731]) (.prime (.palette 5 6 [262, 347, 801] [23283282721]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [256, 333, 709] [8133203327]) (.prime (.palette 5 6 [255, 325, 648] [2975909581]) (.composite (.composite (.prime (.palette 5 6 [251, 312, 586] [10565740327]) (.composite (.composite (.prime (.palette 5 6 [248, 303, 532] [14532030745]) (.composite (.prime (.palette 5 6 [246, 294, 484] [11192586269]) (.composite (.composite (.prime (.palette 5 6 [243, 284, 447] [21443022071]) (.composite (.composite (.prime (.palette 5 6 [241, 278, 405] [15730139369]) (.prime (.palette 5 6 [240, 269, 375] [25288939807]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [235, 260, 345] [4692860117]) (.prime (.palette 5 6 [235, 256, 331] [19765871275]) (.composite (.prime (.palette 5 6 [233, 252, 303] [11223175151]) (.prime (.palette 5 6 [232, 244, 267] [1993855165]) (.palette 5 6 [223, 228, 230, 234] [2388411115]))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [280, 442, 1542] [18299432483]) (.composite (.prime (.palette 5 6 [277, 410, 1283] [6295201495]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [266, 380, 1058] []) (.composite (.prime (.palette 5 6 [264, 366, 967] [12725130445]) (.composite (.composite (.prime (.palette 5 6 [260, 355, 850] [3598007791]) (.prime (.palette 5 6 [258, 341, 771] [15135636629]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [253, 327, 683] [14303069323]) (.prime (.palette 5 6 [251, 319, 624] [23335450673]) (.composite (.composite (.prime (.palette 5 6 [248, 307, 564] [24356657747]) (.composite (.composite (.prime (.palette 5 6 [245, 297, 512] [8384355053]) (.composite (.prime (.palette 5 6 [243, 289, 466] [4423123393]) (.composite (.composite (.prime (.palette 5 6 [240, 279, 430] [10424920675]) (.composite (.composite (.prime (.palette 5 6 [238, 272, 389] [12363513085]) (.prime (.palette 5 6 [237, 264, 361] [309755051]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [232, 255, 332] [11586747865]) (.palette 5 6 [221, 232, 251, 318] [1457988839]))))))))))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.palette 5 6 [220, 275, 406, 1260] [7331760289]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [218, 262, 370, 1002] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [212, 249, 336, 815] []) (.composite (.prime (.exponent 7 (.palette 5 6 [210, 243, 321, 694] [26734670255]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [208, 238, 301, 602] []) .size) (.prime (.exponent 7 (.palette 5 6 [207, 231, 287, 525] [3530428999]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [204, 225, 270, 448] [34784863769]) .size) (.prime (.exponent 7 (.palette 5 6 [203, 221, 258, 400] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 216, 245, 349] [3702145201]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [211, 234, 306] [39978672473]) (.composite (.composite (.prime (.palette 5 6 [209, 226, 282] [28526359595]) (.palette 5 6 [199, 206, 221, 256] [1155612943])))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [198, 207, 223, 275] [6075202475]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [196, 202, 214, 241] [559806305]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 199, 204, 216] [21412969919]) .size) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [84, 92, 102, 122, 206] [21179507159]) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2434 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],73,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2433,(List.forall_mem_cons.mpr ⟨node2432,(by simp)⟩)⟩) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [264, 430, 1091, 16790] [13246821881]) (.palette 5 6 [95, 110, 142, 284] [166675291])) (.prime (.exponent 7 (.palette 5 6 [262, 412, 995, 13570] []) (.palette 5 6 [93, 104, 127, 222] [361688203])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [255, 392, 909, 10478] []) (.palette 5 6 [89, 96, 111, 156] [1028174731])) (.composite (.prime (.exponent 7 (.palette 5 6 [252, 381, 837, 8458] [79075236101]) (.palette 5 6 [86, 92, 99, 119] [825314899])) (.prime (.exponent 7 (.palette 5 6 [250, 368, 774, 6747] [39662117707]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [245, 352, 701, 5078] [5169747373]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [242, 338, 633, 3972] [56951410097]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [238, 321, 574, 3200] [17064787739]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [233, 308, 533, 2662] [16384546627]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [230, 302, 508, 2369] []) .size) (.prime (.exponent 7 (.palette 5 6 [229, 296, 489, 2117] [29943554725]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [227, 291, 467, 1717] [49791135209]) .size) (.prime (.exponent 7 (.palette 5 6 [226, 285, 428, 1402] [15874961935]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [224, 271, 391, 1116] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [218, 258, 355, 907] []) (.composite (.prime (.exponent 7 (.palette 5 6 [216, 252, 339, 773] [84855458465]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 247, 318, 670] []) .size) (.prime (.exponent 7 (.palette 5 6 [213, 240, 303, 585] [26902721161]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [209, 233, 285, 499] [12392027927]) .size) (.prime (.exponent 7 (.palette 5 6 [208, 229, 272, 445] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [206, 223, 259, 388] [26354517247]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [204, 219, 247, 341] [138187230529]) .size) (.composite (.prime (.palette 5 6 [203, 215, 235, 307] [824233445]) (.composite (.composite (.prime (.palette 5 6 [201, 210, 226, 268] [966625103]) (.composite (.composite (.prime (.palette 5 6 [200, 207, 215, 240] [654576017]) (.prime (.palette 5 6 [199, 202, 207, 218] [641057719]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [88, 97, 114, 149, 316] [9535168823]) .size)) (.composite (.composite (.prime (.cut 0) (.prime (.exponent 6 (.palette 5 6 [190, 247, 374, 848, 9104] []) (.exponent 6 (.palette 5 6 [83, 88, 95, 108, 149] [58797961415]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [186, 237, 352, 745, 6691] []) (.exponent 6 (.palette 5 6 [80, 83, 86, 91, 99] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [232, 333, 669, 5037] [86917218241]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [228, 319, 606, 3790] [17874222631]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [225, 307, 547, 2965] [16939711667]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [221, 291, 496, 2389] [9662014769]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [216, 279, 461, 1987] [118487084713]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [214, 274, 439, 1768] []) .size) (.prime (.exponent 7 (.palette 5 6 [213, 269, 422, 1580] [99008075791]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [211, 263, 403, 1282] [14671206491]) .size) (.prime (.exponent 7 (.palette 5 6 [210, 259, 370, 1047] [7972665997]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [208, 246, 337, 833] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [202, 234, 306, 677] []) (.composite (.prime (.exponent 7 (.palette 5 6 [201, 228, 293, 577] [28796402051]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [198, 224, 275, 500] []) .size) (.prime (.exponent 7 (.palette 5 6 [198, 218, 261, 437] [14698457659]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 212, 246, 372] [5404776101]) .size) (.prime (.palette 5 6 [194, 208, 235, 332] [240089695]) (.composite (.composite (.prime (.palette 5 6 [192, 203, 224, 290] [327530845]) (.composite (.composite (.prime (.palette 5 6 [190, 199, 213, 254] [241026403]) (.composite (.prime (.palette 5 6 [189, 195, 203, 229] [989151695]) (.composite (.composite (.prime (.palette 5 6 [187, 190, 195, 200] [1191584333]) .size))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.cut 1))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2435 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 7 (.palette 5 6 [265, 408, 930, 10425] [33403108507]) (.palette 5 6 [91, 98, 110, 146] [470466317])) (.prime (.exponent 7 (.palette 5 6 [263, 394, 860, 8317] [47218082069]) (.palette 5 6 [90, 94, 100, 113] [75395693])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 5 6 [258, 269, 289, 351] [2985491699]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [255, 363, 703, 4895] [35542862191]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [251, 344, 637, 3945] [8086949701]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [245, 330, 592, 3281] [77908853789]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [243, 324, 564, 2920] []) .size) (.prime (.exponent 7 (.palette 5 6 [242, 317, 543, 2610] [89696159483]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [239, 312, 518, 2116] [31209252919]) .size) (.prime (.exponent 7 (.palette 5 6 [238, 306, 475, 1729] [9154432721]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [236, 291, 434, 1375] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [229, 277, 394, 1118] []) (.composite (.prime (.exponent 7 (.palette 5 6 [228, 270, 376, 953] [21160893055]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [225, 264, 353, 826] []) .size) (.prime (.exponent 7 (.palette 5 6 [224, 257, 336, 721] [15434798999]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [220, 250, 316, 615] [16626152137]) .size) (.prime (.exponent 7 (.palette 5 6 [220, 246, 302, 549] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 240, 287, 479] [84659046881]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [215, 235, 274, 420] [145896934367]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [214, 230, 261, 378] [19530081211]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [212, 225, 251, 330] [117391475089]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 221, 239, 296] [13435709839]) .size) (.prime (.exponent 7 (.palette 5 6 [210, 217, 230, 269] [109365619241]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [207, 212, 220, 245] [108395914051]) .size) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 5 6 [103, 116, 141, 242] [38860496209]) (.prime (.palette 5 6 [103, 112, 131, 193] [5562993599]) (.composite (.composite (.prime (.palette 5 6 [101, 107, 118, 145] [17256325721]) (.palette 5 6 [96, 99, 103, 107, 113] [7285533047]))))))))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2436 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,true⟩],75,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [204, 270, 451, 2014] [2386125197]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 5 6 [256, 408, 1623] [30379646447]) (.composite (.prime (.palette 5 6 [253, 396, 1471] [7099131619]) (.prime (.palette 5 6 [251, 385, 1363] [5414950553]) (.composite (.prime (.palette 5 6 [248, 374, 1243] [22702714477]) (.prime (.palette 5 6 [246, 364, 1047] [28131009131]) (.composite (.prime (.palette 5 6 [243, 337, 871] [37001652223]) (.palette 5 6 [201, 234, 313, 718] [286553999]))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [196, 245, 380, 1350] [7660967959]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [194, 241, 361, 1201] []) .size) (.prime (.exponent 7 (.palette 5 6 [193, 236, 348, 1074] [33313377073]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [192, 232, 332, 871] [45563995109]) .size) (.prime (.exponent 7 (.palette 5 6 [191, 227, 305, 711] [30513588019]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [189, 216, 278, 566] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [184, 206, 252, 460] []) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 201, 241, 392] [8968847549]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [180, 197, 226, 340] []) .size) (.prime (.exponent 7 (.palette 5 6 [179, 191, 215, 296] [60244826629]) .size) .ratio)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [198, 252, 398, 1545] [14592866875]) .size) (.composite (.composite (.composite (.prime (.palette 5 6 [194, 241, 370, 1285] [1536264035]) (.composite (.prime (.palette 5 6 [192, 237, 353, 1143] [1475421895]) (.prime (.exponent 7 (.palette 5 6 [191, 232, 339, 1022] [84095095685]) .size) (.composite (.prime (.palette 5 6 [189, 228, 324, 829] [111934537]) (.prime (.exponent 7 (.palette 5 6 [188, 224, 297, 677] [14472402095]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [187, 213, 271, 538] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [181, 202, 246, 438] []) (.composite (.prime (.palette 5 6 [180, 197, 235, 373] [1332576769]) (.composite (.composite (.prime (.palette 5 6 [178, 193, 221, 323] [1036857259]) .ratio))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [191, 236, 358, 1198] [3938104001]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [189, 231, 340, 1066] []) .size) (.prime (.exponent 7 (.palette 5 6 [188, 227, 328, 953] [13672888631]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [186, 223, 313, 773] [11654619043]) .size) (.prime (.exponent 7 (.palette 5 6 [185, 219, 287, 631] [7468095749]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [183, 208, 262, 502] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [178, 198, 238, 408] []) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 193, 227, 348] [42574520971]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [175, 189, 213, 302] []) .size) .ratio)))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [185, 225, 326, 978] [2423835557]) (.prime (.palette 5 6 [184, 220, 314, 874] [1876896895]) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 216, 300, 709] [225280114571]) .size) (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [212, 275, 579] [15832094765]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [204, 255, 478] []) (.composite (.prime (.palette 5 6 [202, 246, 436] [20938101791]) (.composite (.composite (.prime (.palette 5 6 [199, 239, 383] [9142174133]) (.prime (.palette 5 6 [198, 229, 348] [432712759]) .ratio))))))))))))))) .size) (.composite (.prime (.palette 5 6 [180, 202, 251, 461] [2238379817]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [174, 192, 228, 374] []) (.composite (.prime (.exponent 7 (.palette 5 6 [173, 187, 218, 319] [195674225459]) .size) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [162, 182, 217, 308, 840] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [179, 212, 291, 668] [2046741533]) (.prime (.exponent 7 (.palette 5 6 [178, 208, 267, 545] [61344644923]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 198, 243, 434] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [172, 188, 221, 353] []) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [177, 205, 262, 525] [2639315831]) (.composite (.prime (.palette 5 6 [175, 195, 239, 418] [1805906395]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [170, 186, 217, 339] []) .ratio)))))))))) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [174, 194, 237, 410] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [169, 185, 215, 333] []) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [159, 168, 182, 211, 321] []) .size) .ratio)))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2437 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,true⟩],61,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,true⟩],75,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2436,(by simp)⟩) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [230, 341, 737, 6883] []) (.palette 5 6 [80, 83, 90, 102] [1468924741])) (.composite (.prime (.exponent 7 (.palette 5 6 [227, 331, 679, 5556] [58199137067]) .size) (.prime (.exponent 7 (.palette 5 6 [225, 319, 628, 4432] [63837958021]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [221, 306, 568, 3336] [3174166531]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [218, 294, 513, 2609] [15579619775]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 279, 465, 2102] [26318149301]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 268, 432, 1749] [115027938829]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 262, 411, 1556] []) .size) (.prime (.exponent 7 (.palette 5 6 [206, 257, 396, 1391] [65018122123]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [204, 252, 378, 1128] [47846986247]) .size) (.prime (.exponent 7 (.palette 5 6 [204, 248, 347, 921] [6767394433]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 236, 316, 733] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [196, 224, 287, 596] []) (.composite (.prime (.exponent 7 (.palette 5 6 [194, 219, 275, 508] [45362861519]) .size) (.composite (.composite (.prime (.palette 5 6 [192, 214, 257, 440] [228592709]) (.prime (.exponent 7 (.palette 5 6 [191, 208, 245, 384] [47636211559]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [188, 203, 231, 327] [175664633]) (.prime (.palette 5 6 [188, 199, 221, 292] [207398683]) (.composite (.composite (.prime (.palette 5 6 [186, 194, 210, 255] [756376465]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [79, 82, 86, 94, 112] [86372074225]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [176, 221, 321, 648, 5059] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [217, 304, 582, 3808] [85395713351]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [212, 291, 527, 2866] [13033694225]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [210, 280, 475, 2241] [162562964965]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [206, 265, 431, 1806] [7721642839]) .size) (.composite (.composite (.composite (.prime (.palette 5 6 [202, 254, 400, 1502] [1809934751]) (.composite (.prime (.exponent 7 (.palette 5 6 [200, 249, 381, 1337] []) .size) (.prime (.exponent 7 (.palette 5 6 [199, 245, 367, 1195] [155661365609]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [197, 240, 350, 969] [36565346173]) .size) (.prime (.palette 5 6 [196, 236, 322, 791] [1720266971]) (.composite (.prime (.exponent 7 (.palette 5 6 [194, 224, 293, 629] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [189, 213, 266, 512] []) (.composite (.prime (.palette 5 6 [187, 208, 255, 436] [1856904085]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [185, 204, 239, 378] []) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [198, 227, 330] [23949801961]) (.prime (.palette 5 6 [197, 221, 302] [34707818219]) (.composite (.composite (.prime (.palette 5 6 [195, 213, 273] [20954100737]) .ratio))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [181, 193, 214, 281] [229593475]) .ratio))))))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [211, 288, 520, 2787] [11476609279]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [208, 277, 469, 2180] [84291161195]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 5 6 [263, 425, 1757] [10267561145]) (.composite (.prime (.palette 5 6 [259, 412, 1592] [9496254373]) (.prime (.palette 5 6 [258, 401, 1475] [1087297919]) (.composite (.prime (.palette 5 6 [254, 389, 1345] [27895956619]) (.prime (.palette 5 6 [253, 379, 1133] [8461375709]) (.composite (.prime (.palette 5 6 [250, 351, 943] [1642966057]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [240, 326, 777] []) (.composite (.prime (.palette 5 6 [238, 314, 710] [8165014579]) (.composite (.composite (.prime (.palette 5 6 [234, 305, 624] [19098904849]) (.prime (.palette 5 6 [233, 292, 566] [29953115243]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [228, 280, 501] [18302316661]) (.prime (.palette 5 6 [227, 273, 458] [5132205263]) (.composite (.composite (.prime (.palette 5 6 [224, 263, 414] [15962132141]) (.composite (.composite (.prime (.palette 5 6 [221, 255, 376] [12437068307]) (.composite (.prime (.palette 5 6 [219, 247, 342] [34194108223]) (.composite (.composite (.prime (.palette 5 6 [217, 239, 316] [17040668317]) (.composite (.composite (.prime (.palette 5 6 [214, 233, 286] [35399752195]) (.prime (.palette 5 6 [213, 226, 265] [19543333973]) .ratio)))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [200, 252, 395, 1461] [83052597841]) .size) (.composite (.prime (.palette 5 6 [198, 247, 376, 1300] [82840925]) (.prime (.exponent 7 (.palette 5 6 [197, 242, 362, 1162] [72215021863]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 238, 346, 942] [51845339219]) .size) (.prime (.palette 5 6 [195, 233, 317, 770] [57988309]) (.composite (.prime (.exponent 7 (.palette 5 6 [193, 222, 289, 612] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [187, 211, 263, 498] []) (.composite (.prime (.palette 5 6 [186, 206, 251, 424] [282548411]) (.composite (.composite (.prime (.palette 5 6 [184, 202, 235, 368] [1450104041]) (.prime (.palette 5 6 [183, 196, 224, 321] [1664773939]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [180, 191, 211, 274] [124818605]) .ratio)))))))))))))))))))))))))))))))))))))) .size) (.cut 0)))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2438 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,true⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,true⟩],61,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2437,(by simp)⟩) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [246, 392, 949, 12695] [11701568719]) (.palette 5 6 [88, 100, 123, 215] [552645245])) (.prime (.exponent 7 (.palette 5 6 [244, 376, 865, 10260] [14500094681]) (.palette 5 6 [87, 95, 110, 168] [1437145037])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [238, 357, 791, 7922] []) (.palette 5 6 [83, 88, 96, 118] [73299917])) (.composite (.prime (.exponent 7 (.palette 5 6 [235, 347, 728, 6395] [21080408611]) (.palette 5 6 [81, 83, 86, 90] [233815109])) (.prime (.exponent 7 (.palette 5 6 [233, 335, 673, 5102] [71311845389]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [229, 321, 610, 3839] [21667427003]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [226, 308, 550, 3003] [86035231447]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [222, 293, 499, 2420] [14401025725]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 280, 464, 2013] [115211266517]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [215, 275, 441, 1791] []) .size) (.prime (.exponent 7 (.palette 5 6 [214, 270, 425, 1601] [37610188163]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [212, 265, 406, 1298] [67239987295]) .size) (.prime (.exponent 7 (.palette 5 6 [211, 260, 372, 1060] [24936964457]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [209, 247, 340, 843] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [203, 235, 308, 686] []) (.composite (.prime (.exponent 7 (.palette 5 6 [201, 229, 295, 584] [166943802727]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [199, 225, 276, 507] []) .size) (.prime (.exponent 7 (.palette 5 6 [198, 218, 263, 442] [34228857023]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [195, 212, 248, 377] [8120930977]) .size) (.prime (.exponent 7 (.palette 5 6 [194, 209, 237, 336] []) .size) (.composite (.composite (.prime (.palette 5 6 [192, 204, 225, 293] [830895353]) (.composite (.composite (.prime (.palette 5 6 [191, 199, 214, 257] [305637575]) (.composite (.prime (.palette 5 6 [189, 195, 205, 232] [432434755]) (.composite (.composite (.prime (.palette 5 6 [188, 191, 196, 203] [892146985]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [83, 91, 104, 130, 239] [43896255745]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 5 6 [337, 658, 4467] [9678679117]) (.composite (.composite (.prime (.palette 5 6 [330, 608, 3670] [5327723983]) (.composite (.composite (.composite (.prime (.palette 5 6 [320, 571, 3171] [11887278167]) (.composite (.prime (.palette 5 6 [316, 554, 2875] [18545642539]) (.prime (.palette 5 6 [314, 538, 2664] [5402506481]) (.composite (.prime (.palette 5 6 [310, 523, 2428] [6738688165]) (.prime (.palette 5 6 [308, 509, 2046] [15108352115]) (.composite (.prime (.palette 5 6 [304, 472, 1702] [13481188327]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [293, 438, 1404] []) (.composite (.prime (.palette 5 6 [290, 422, 1283] [13670375293]) (.composite (.composite (.prime (.palette 5 6 [285, 409, 1128] [6164056447]) (.prime (.palette 5 6 [284, 393, 1023] [15103664837]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [277, 377, 906] [10085916763]) (.prime (.palette 5 6 [276, 367, 828] [15810774689]) (.composite (.composite (.prime (.palette 5 6 [273, 353, 748] [16778975651]) (.composite (.composite (.prime (.palette 5 6 [269, 342, 679] [2151725981]) (.composite (.prime (.palette 5 6 [267, 332, 618] [1114669873]) (.palette 5 6 [237, 264, 321, 571] [995719415])))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 5 6 [85, 92, 105, 151] [157753667])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [232, 344, 749, 7117] []) (.palette 5 6 [81, 84, 91, 106] [82717763])) (.composite (.prime (.exponent 7 (.palette 5 6 [228, 335, 690, 5745] [10838042317]) .size) (.prime (.exponent 7 (.palette 5 6 [227, 323, 638, 4583] [24522897923]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [222, 309, 578, 3449] [21803554229]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [220, 297, 522, 2697] [26973358681]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [216, 282, 473, 2174] [25691803219]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [211, 271, 439, 1808] [15034578107]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [209, 265, 418, 1609] []) .size) (.prime (.exponent 7 (.palette 5 6 [208, 260, 403, 1438] [32908075373]) .size) (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [255, 384, 1166] [11838314485]) (.composite (.prime (.palette 5 6 [252, 356, 970] [11419259105]) (.palette 5 6 [206, 243, 331, 800] [269947729])))) .size) (.prime (.exponent 7 (.palette 5 6 [205, 251, 353, 952] [36320463719]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [203, 238, 322, 758] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [198, 227, 292, 616] []) (.composite (.prime (.exponent 7 (.palette 5 6 [196, 221, 279, 525] [31558245577]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 217, 262, 455] []) .size) (.prime (.exponent 7 (.palette 5 6 [193, 211, 249, 397] [37361809649]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [190, 205, 235, 339] [30578536879]) .size) (.prime (.exponent 7 (.palette 5 6 [189, 201, 224, 302] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 196, 213, 264] [47310512087]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [186, 192, 203, 231] []) .size) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [80, 85, 93, 106, 156] [58545438433]) .size)) (.cut 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2439 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],63,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [174, 219, 316, 632, 4823] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [214, 299, 568, 3631] [55156222621]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 286, 514, 2732] [17754193579]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 275, 464, 2137] [132592642439]) .size) (.composite (.composite (.prime (.palette 5 6 [204, 261, 421, 1722] [1885854797]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [199, 250, 391, 1432] [84556652773]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [197, 245, 372, 1275] []) .size) (.prime (.palette 5 6 [196, 241, 358, 1139] [1548526579]) (.composite (.prime (.exponent 7 (.palette 5 6 [194, 236, 342, 924] [136301564303]) .size) (.prime (.exponent 7 (.palette 5 6 [194, 232, 314, 754] [12829448377]) .size) (.composite (.prime (.palette 5 6 [192, 220, 286, 600] [27168149]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [186, 210, 260, 488] []) (.composite (.prime (.exponent 7 (.palette 5 6 [185, 205, 249, 416] [271627434263]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [183, 201, 233, 361] []) .size) (.prime (.palette 5 6 [182, 195, 222, 315] [1552607215]) .ratio)))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [208, 284, 507, 2658] [22436020229]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [206, 273, 458, 2079] [81893401321]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [202, 259, 415, 1675] [14519874691]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [198, 248, 386, 1393] [22117938539]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [196, 243, 367, 1240] []) .size) (.prime (.palette 5 6 [195, 239, 353, 1108] [1578323261]) (.composite (.prime (.palette 5 6 [193, 234, 337, 898] [16764769]) (.prime (.palette 5 6 [192, 230, 310, 734] [1845439703]) (.composite (.prime (.palette 5 6 [191, 218, 282, 584] [2102609851]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [185, 208, 256, 474] []) (.composite (.prime (.exponent 7 (.palette 5 6 [184, 203, 245, 404] [255909413977]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [182, 199, 230, 351] []) .size) (.prime (.palette 5 6 [181, 193, 219, 306] [28327169]) .ratio))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [202, 266, 440, 1921] [25775021887]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [198, 252, 399, 1548] [27568244533]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 242, 371, 1287] [43795991693]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [192, 237, 353, 1145] []) .size) (.prime (.exponent 7 (.palette 5 6 [191, 232, 340, 1024] [44349709067]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [189, 228, 324, 830] [22384802695]) .size) (.prime (.exponent 7 (.palette 5 6 [188, 224, 298, 678] [39603741953]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [187, 213, 271, 539] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [181, 202, 246, 438] []) (.composite (.prime (.exponent 7 (.palette 5 6 [180, 197, 236, 374] [43927917391]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [178, 193, 221, 324] []) .size) .ratio))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [196, 248, 389, 1473] [1881244121]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [192, 238, 362, 1225] [176173139473]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 233, 344, 1090] []) .size) (.prime (.palette 5 6 [189, 228, 331, 974] [1483793767]) (.composite (.prime (.palette 5 6 [187, 224, 316, 790] [1542031763]) (.prime (.palette 5 6 [186, 220, 290, 645] [1915571605]) (.composite (.prime (.exponent 7 (.palette 5 6 [184, 209, 265, 513] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [179, 199, 240, 417] []) (.composite (.prime (.palette 5 6 [178, 194, 230, 356] [1872497915]) .ratio)))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 232, 349, 1143] [30709318459]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [186, 228, 332, 1017] []) .size) (.prime (.exponent 7 (.palette 5 6 [186, 223, 320, 909] [4094404333]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [184, 219, 306, 737] [45460612817]) .size) (.prime (.exponent 7 (.palette 5 6 [183, 215, 280, 602] [50835765223]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [181, 204, 256, 479] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [176, 195, 232, 389] []) (.composite (.prime (.exponent 7 (.palette 5 6 [175, 190, 222, 332] [17166453833]) .size) .ratio))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [182, 221, 318, 933] [1257771463]) (.prime (.exponent 7 (.palette 5 6 [182, 217, 307, 834] [289807165061]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [180, 213, 293, 676] [170724262729]) .size) (.prime (.palette 5 6 [179, 209, 269, 552] [175755695]) (.composite (.prime (.palette 5 6 [177, 199, 245, 439] [2380345651]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [172, 189, 222, 357] []) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [161, 180, 214, 300, 801] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [177, 209, 284, 637] [196499471983]) .size) (.prime (.exponent 7 (.palette 5 6 [176, 205, 261, 520] [6715141337]) .size) (.composite (.prime (.palette 5 6 [175, 195, 238, 414] [25477429]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [175, 202, 256, 500] [1183775149]) (.composite (.prime (.palette 5 6 [173, 192, 233, 398] [3107606969]) .ratio))) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [172, 191, 231, 391] []) .size) .ratio)) .size) .ratio)))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2440 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],55,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],63,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2439,(by simp)⟩) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [235, 357, 800, 8788] [3956709421]) (.palette 5 6 [84, 90, 102, 144] [287111857])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [229, 339, 732, 6786] []) (.palette 5 6 [80, 83, 89, 101] [324334513])) (.composite (.prime (.exponent 7 (.palette 5 6 [226, 329, 674, 5477] [3693188351]) .size) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [318, 623, 4370] [8809524415]) (.composite (.prime (.palette 5 6 [313, 587, 3559] [12723915563]) (.composite (.composite (.prime (.palette 5 6 [306, 543, 2924] [10709999705]) (.composite (.composite (.composite (.prime (.palette 5 6 [297, 510, 2527] [21230014609]) (.composite (.prime (.palette 5 6 [293, 495, 2291] [778042781]) (.prime (.palette 5 6 [291, 481, 2122] [3260387047]) (.composite (.prime (.palette 5 6 [287, 467, 1935] [17803447571]) (.prime (.palette 5 6 [286, 455, 1630] [25500702229]) (.composite (.prime (.palette 5 6 [282, 421, 1356] [5703583361]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [271, 391, 1118] []) (.composite (.prime (.palette 5 6 [269, 376, 1022] [12185372795]) (.composite (.composite (.prime (.exponent 8 (.palette 5 6 [265, 365, 898] []) .size) (.prime (.palette 5 6 [263, 350, 815] [13334686195]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [257, 336, 721] [19690732013]) (.prime (.palette 5 6 [256, 327, 659] [17385655735]) (.composite (.composite (.prime (.palette 5 6 [253, 315, 596] [9839721829]) (.composite (.composite (.prime (.palette 5 6 [250, 306, 541] [20997977947]) (.composite (.prime (.palette 5 6 [248, 297, 493] [9096482471]) (.composite (.composite (.prime (.palette 5 6 [245, 286, 454] [2833308629]) (.composite (.composite (.prime (.palette 5 6 [242, 280, 412] [22713766859]) (.prime (.palette 5 6 [241, 271, 382] [23741867725]) (.palette 5 6 [224, 237, 263, 351] [1411057393]))))))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [220, 305, 564, 3288] [21553754743]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [217, 293, 509, 2572] [26428718915]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 278, 462, 2072] [3860214113]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [209, 266, 429, 1724] [7061033305]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 261, 408, 1534] []) .size) (.prime (.exponent 7 (.palette 5 6 [206, 256, 393, 1371] [32218218463]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [204, 251, 375, 1112] [3035398763]) .size) (.prime (.exponent 7 (.palette 5 6 [203, 247, 344, 908] [30993273853]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [201, 234, 314, 722] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [195, 223, 285, 587] []) (.composite (.prime (.exponent 7 (.palette 5 6 [194, 218, 273, 500] [14229324563]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [191, 213, 256, 434] []) .size) (.prime (.exponent 7 (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [207, 243, 379] [26461662047]) (.prime (.palette 5 6 [207, 237, 346] [43837407853]) (.composite (.composite (.prime (.palette 5 6 [204, 228, 313] [10234348039]) (.palette 5 6 [191, 201, 221, 284] [796077643])))))))))) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 202, 229, 323] [14274100373]) .size) (.prime (.exponent 7 (.palette 5 6 [187, 198, 219, 288] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [185, 193, 208, 251] [2901223885]) .size) .ratio))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [79, 84, 91, 104, 148] [28280748443]) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [227, 335, 720, 6563] []) (.palette 5 6 [79, 82, 87, 97] [280458407])) (.composite (.prime (.exponent 7 (.palette 5 6 [224, 326, 663, 5298] [87068877097]) .size) (.prime (.exponent 7 (.palette 5 6 [222, 314, 613, 4226] [11415331175]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [218, 301, 555, 3180] [12230699249]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [215, 289, 501, 2488] [134463609925]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [212, 275, 454, 2004] [6981886327]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [207, 263, 422, 1667] [103910008511]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [205, 258, 402, 1484] []) .size) (.prime (.palette 5 6 [204, 253, 387, 1326] [51944777]) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 249, 369, 1075] [72277181149]) .size) (.prime (.exponent 7 (.palette 5 6 [201, 244, 339, 878] [12884917883]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [199, 232, 309, 699] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [194, 221, 281, 568] []) (.composite (.prime (.exponent 7 (.palette 5 6 [192, 215, 268, 484] [96381972469]) .size) (.composite (.composite (.prime (.palette 5 6 [190, 211, 251, 420] [1664655271]) (.prime (.palette 5 6 [189, 205, 239, 366] [1731150845]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [186, 200, 225, 312] [530117155]) (.prime (.palette 5 6 [185, 196, 215, 279] [1629258617]) .ratio))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [78, 81, 85, 92, 107] [101237038283]) .size)) (.cut 0))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2441 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [257, 421, 1106, 18286] [21935125049]) (.palette 5 6 [95, 112, 152, 345] [1017283189])) (.composite (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [314, 487, 1737] []) (.composite (.prime (.palette 5 6 [311, 469, 1587] [7403040349]) (.composite (.composite (.prime (.palette 5 6 [306, 456, 1395] [6835233055]) (.prime (.palette 5 6 [305, 437, 1266] [14779621541]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [298, 419, 1121] [12107934331]) (.prime (.palette 5 6 [297, 408, 1025] [16367611649]) (.composite (.composite (.prime (.palette 5 6 [293, 393, 926] [7664954051]) (.composite (.composite (.prime (.palette 5 6 [289, 381, 841] [12910579325]) (.composite (.prime (.palette 5 6 [287, 370, 765] [12501429649]) (.composite (.composite (.prime (.palette 5 6 [283, 357, 706] [10524669907]) (.composite (.composite (.prime (.palette 5 6 [280, 349, 640] [10265103757]) (.prime (.palette 5 6 [279, 338, 593] [15959399579]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [274, 327, 545] [3767084329]) (.prime (.palette 5 6 [273, 322, 523] [16263919703]) (.composite (.prime (.palette 5 6 [271, 317, 478] [12715130539]) (.palette 5 6 [250, 271, 307, 423] [2028927383])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 5 6 [90, 103, 128, 231] [81523285])) (.prime (.exponent 7 (.palette 5 6 [248, 385, 897, 11032] [37066155217]) (.palette 5 6 [89, 97, 114, 180] [767204389])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [243, 366, 820, 8518] []) (.palette 5 6 [84, 90, 100, 127] [185259301])) (.composite (.prime (.exponent 7 (.palette 5 6 [239, 355, 755, 6876] [69603772235]) (.palette 5 6 [82, 85, 89, 96] [901998301])) (.prime (.exponent 7 (.palette 5 6 [237, 343, 698, 5485] [75658707301]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [329, 632, 4128] [548404721]) (.composite (.composite (.prime (.palette 5 6 [321, 585, 3392] [5260915163]) (.composite (.composite (.composite (.prime (.palette 5 6 [312, 549, 2931] [19964548099]) (.composite (.prime (.palette 5 6 [308, 533, 2657] [4415582951]) (.prime (.palette 5 6 [306, 518, 2462] [20745527269]) (.composite (.prime (.palette 5 6 [302, 503, 2244] [20593757225]) (.prime (.palette 5 6 [300, 490, 1891] [7765414351]) (.composite (.prime (.palette 5 6 [296, 454, 1573] [9853106387]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [285, 421, 1297] []) (.composite (.prime (.palette 5 6 [282, 405, 1185] [3064723169]) (.composite (.composite (.prime (.palette 5 6 [278, 394, 1042] [19819169099]) (.prime (.palette 5 6 [277, 377, 945] [9770678473]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [270, 362, 837] [18969557207]) (.prime (.palette 5 6 [269, 353, 765] [13561582933]) (.composite (.composite (.prime (.palette 5 6 [266, 339, 692] [2415485119]) (.composite (.composite (.prime (.palette 5 6 [262, 329, 628] [13655089537]) (.composite (.prime (.palette 5 6 [260, 319, 572] [16658496293]) (.palette 5 6 [233, 257, 309, 527] [1022448931]))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [230, 316, 571, 3229] [82257223007]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 5 6 [300, 517, 2602] [7753678517]) (.composite (.prime (.palette 5 6 [296, 502, 2358] [21323800177]) (.prime (.palette 5 6 [294, 488, 2185] [13133895587]) (.composite (.prime (.palette 5 6 [290, 474, 1992] [14280288511]) (.prime (.palette 5 6 [288, 461, 1678] [3455771081]) (.composite (.prime (.palette 5 6 [285, 427, 1396] [16401430117]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [274, 397, 1152] []) (.composite (.prime (.palette 5 6 [271, 382, 1052] [11281937671]) (.composite (.composite (.prime (.palette 5 6 [267, 371, 925] [9874388653]) (.prime (.palette 5 6 [266, 356, 839] [21796416863]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [260, 341, 743] [22181313025]) (.prime (.palette 5 6 [259, 332, 679] [17412222899]) (.composite (.composite (.prime (.palette 5 6 [255, 320, 614] [5268741209]) (.composite (.composite (.prime (.palette 5 6 [252, 310, 557] [20276169575]) (.composite (.prime (.palette 5 6 [250, 301, 507] [8849903203]) (.composite (.composite (.prime (.palette 5 6 [247, 291, 468] [19538157193]) (.composite (.composite (.prime (.palette 5 6 [244, 284, 424] [16366412695]) (.palette 5 6 [226, 243, 275, 393] [1251279509])))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [221, 287, 481, 2164] [5964565741]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [219, 282, 458, 1926] []) .size) (.prime (.exponent 7 (.palette 5 6 [218, 276, 441, 1721] [70442866603]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [216, 271, 421, 1396] [119633854631]) .size) (.prime (.exponent 7 (.palette 5 6 [215, 266, 386, 1140] [29468983009]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [213, 253, 352, 907] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [207, 241, 320, 737] []) (.composite (.prime (.exponent 7 (.palette 5 6 [205, 235, 306, 628] [53008772975]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [203, 230, 286, 545] []) .size) (.prime (.exponent 7 (.palette 5 6 [202, 224, 273, 475] [9904276999]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [199, 218, 257, 405] [21912463961]) .size) (.prime (.palette 5 6 [198, 214, 245, 362] [700675387]) (.composite (.composite (.prime (.palette 5 6 [196, 209, 233, 316] [328493809]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 204, 222, 277] [122106500815]) .size) (.composite (.prime (.palette 5 6 [193, 200, 212, 249] [633544811]) (.composite (.composite (.prime (.palette 5 6 [191, 196, 204, 218] [804470177]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [86, 98, 116, 161, 389] [25768963523]) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2442 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨47,1,true⟩],73,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [204, 275, 485, 2431] [1752045529]) (.composite (.prime (.exponent 7 (.palette 5 6 [201, 265, 438, 1902] [17107497293]) .size) (.composite (.composite (.prime (.palette 5 6 [198, 251, 397, 1532] [2238350543]) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [241, 369, 1274] [97580931851]) (.prime (.palette 5 6 [239, 358, 1181] [89011148689]) (.composite (.prime (.palette 5 6 [236, 348, 1076] [179923925957]) (.prime (.palette 5 6 [235, 339, 907] [8420538451]) (.composite (.prime (.palette 5 6 [232, 314, 754] [91274554439]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [223, 292, 622] []) (.composite (.prime (.palette 5 6 [221, 281, 568] [5256972701]) (.composite (.composite (.prime (.palette 5 6 [217, 272, 500] [192381703391]) (.prime (.palette 5 6 [216, 261, 453] [225885965797]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [211, 251, 401] [23078970683]) (.prime (.palette 5 6 [211, 244, 367] [224629650241]) .ratio))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [192, 236, 351, 1134] []) .size) (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [232, 338, 1014] [222752166419]) (.prime (.palette 5 6 [230, 329, 854] [236514982165]) (.palette 5 6 [191, 227, 305, 710] [254004721])))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [189, 227, 323, 822] [63362778533]) .size) (.prime (.exponent 7 (.palette 5 6 [188, 223, 296, 671] [7663224691]) .size) (.composite (.prime (.palette 5 6 [186, 212, 270, 534] [2321710823]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [181, 202, 245, 434] []) (.composite (.prime (.palette 5 6 [180, 197, 234, 370] [128308349]) .ratio))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [197, 258, 421, 1757] [9423857531]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 245, 381, 1416] [9811156937]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [190, 235, 355, 1178] [45427956865]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [188, 230, 338, 1048] []) .size) (.prime (.exponent 7 (.palette 5 6 [187, 225, 325, 937] [34514918263]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [185, 221, 310, 759] [1696221923]) .size) (.prime (.exponent 7 (.palette 5 6 [184, 217, 285, 620] [33570602437]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [183, 206, 260, 493] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [177, 197, 236, 401] []) .ratio)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [192, 241, 372, 1348] [11586236413]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 231, 346, 1121] [22343485205]) .size) (.composite (.prime (.palette 5 6 [186, 226, 329, 997] [2324882257]) (.prime (.palette 5 6 [185, 222, 317, 891] [1686977603]) (.composite (.prime (.exponent 7 (.palette 5 6 [183, 218, 303, 723] [159680669215]) .size) (.prime (.palette 5 6 [182, 214, 278, 590] [2105541545]) (.composite (.prime (.palette 5 6 [180, 203, 253, 470] [1185315013]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [175, 193, 230, 382] []) .ratio)))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [184, 225, 334, 1045] [1211484263]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 221, 318, 930] []) .size) (.prime (.exponent 7 (.palette 5 6 [181, 217, 306, 831] [43709274209]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [180, 213, 292, 674] [31570535125]) .size) (.prime (.exponent 7 (.palette 5 6 [179, 209, 268, 551] [35969825987]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 198, 245, 438] []) .size) .ratio)))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [178, 215, 305, 853] []) .size) (.prime (.exponent 7 (.palette 5 6 [178, 211, 293, 763] [217172744281]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [176, 207, 280, 618] [139589544749]) .size) (.prime (.palette 5 6 [175, 203, 257, 505] [1500618667]) (.composite (.prime (.palette 5 6 [174, 193, 234, 402] [1474906175]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [158, 176, 208, 287, 732] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [173, 202, 272, 582] [2231240555]) (.prime (.palette 5 6 [172, 199, 249, 476] [1225434877]) (.composite (.prime (.exponent 7 (.palette 5 6 [171, 189, 227, 378] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [171, 196, 245, 458] [14129808929]) .size) .ratio) .size) .ratio)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2443 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨47,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [229, 346, 766, 8040] [3369844385]) (.exponent 7 (.palette 5 6 [82, 88, 98, 131] [293559065141]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [224, 329, 700, 6208] []) (.palette 5 6 [78, 81, 85, 92] [370692917])) (.composite (.prime (.exponent 7 (.palette 5 6 [221, 320, 644, 5011] [24195630139]) .size) (.prime (.exponent 7 (.palette 5 6 [219, 309, 596, 3998] [14078210933]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [296, 540, 3008] [16099819969]) (.composite (.composite (.prime (.palette 5 6 [289, 499, 2472] [3765666763]) (.composite (.composite (.composite (.prime (.palette 5 6 [281, 469, 2136] [22846137971]) (.composite (.prime (.palette 5 6 [277, 455, 1936] [23443201687]) (.prime (.palette 5 6 [275, 442, 1794] [5315607029]) (.composite (.prime (.palette 5 6 [272, 429, 1635] [16174521721]) (.prime (.palette 5 6 [270, 418, 1378] [1683085823]) (.composite (.prime (.palette 5 6 [267, 387, 1146] [9409262659]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [257, 359, 945] []) (.composite (.prime (.palette 5 6 [254, 346, 864] [23864147377]) (.composite (.composite (.prime (.palette 5 6 [250, 336, 759] [21711790651]) (.prime (.palette 5 6 [249, 322, 689] [28820098073]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [243, 309, 610] [26885863303]) (.prime (.palette 5 6 [242, 301, 557] [2822232677]) (.composite (.composite (.prime (.palette 5 6 [239, 290, 504] [29767011311]) (.composite (.composite (.prime (.palette 5 6 [236, 281, 457] [13037193809]) (.composite (.prime (.palette 5 6 [234, 273, 416] [23624661301]) (.composite (.composite (.prime (.palette 5 6 [231, 263, 384] [6496658239]) (.composite (.composite (.prime (.palette 5 6 [229, 257, 348] [2380766113]) (.prime (.exponent 8 (.palette 5 6 [228, 249, 323] [3943895572007]) .size) (.palette 5 6 [215, 224, 241, 296] [1430770067])))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [284, 487, 2353] [30431135015]) (.composite (.composite (.composite (.prime (.palette 5 6 [276, 457, 2033] [16755863791]) (.composite (.prime (.palette 5 6 [272, 444, 1843] [22715473379]) (.prime (.palette 5 6 [271, 431, 1708] [6192524185]) (.composite (.prime (.exponent 8 (.palette 5 6 [267, 419, 1557] [2612074059629]) .size) (.prime (.palette 5 6 [266, 408, 1311] [22801740139]) (.composite (.prime (.palette 5 6 [262, 378, 1091] [23685987071]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [252, 351, 900] []) (.composite (.prime (.palette 5 6 [250, 338, 822] [6814242821]) (.composite (.composite (.prime (.palette 5 6 [246, 328, 723] [13026212951]) (.prime (.palette 5 6 [245, 314, 656] [12609616525]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [239, 302, 580] [4280738195]) (.prime (.palette 5 6 [238, 294, 531] [1059687625]) (.composite (.composite (.prime (.palette 5 6 [235, 283, 480] [23946297883]) (.palette 5 6 [212, 232, 274, 435] [740444815])))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [209, 270, 441, 1896] [32033696677]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [204, 259, 410, 1577] [15685090685]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 253, 391, 1403] []) .size) (.prime (.exponent 7 (.palette 5 6 [201, 249, 376, 1254] [19476669083]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [199, 244, 359, 1017] [23327561815]) .size) (.prime (.exponent 7 (.palette 5 6 [198, 240, 329, 831] [30574388657]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [197, 228, 300, 661] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [191, 217, 273, 537] []) (.composite (.prime (.exponent 7 (.palette 5 6 [189, 211, 261, 458] [1302841759]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 207, 245, 397] []) .size) (.prime (.exponent 7 (.palette 5 6 [187, 201, 233, 346] [16636738487]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [183, 196, 219, 295] [351380137]) .size) .ratio))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [77, 82, 89, 99, 136] [48095449159]) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2444 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨53,1,true⟩],61,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [216, 313, 648, 5325] []) .size) (.composite (.prime (.palette 5 6 [212, 304, 597, 4298] [2102144183]) (.prime (.exponent 7 (.palette 5 6 [211, 293, 552, 3429] [95889804985]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [207, 281, 500, 2580] [33138914287]) .size) (.composite (.prime (.palette 5 6 [204, 270, 451, 2018] [1904447003]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 256, 409, 1626] [39074365097]) .size) (.composite (.composite (.composite (.prime (.palette 5 6 [196, 246, 380, 1353] [38906977]) (.composite (.prime (.palette 5 6 [195, 241, 362, 1204] [1543216685]) (.prime (.palette 5 6 [194, 236, 348, 1076] [122241175]) (.composite (.prime (.palette 5 6 [192, 232, 332, 872] [1621482371]) (.prime (.exponent 7 (.palette 5 6 [191, 228, 305, 712] [38173628197]) .size) (.composite (.prime (.palette 5 6 [189, 216, 278, 567] [228461393]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [184, 206, 253, 461] []) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 201, 241, 393] [185755044971]) .size) .ratio))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [75, 77, 79, 83, 87] [91346253781]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [167, 208, 294, 569, 3913] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [203, 279, 512, 2946] [143893944515]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [199, 267, 463, 2217] [31547950325]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [197, 257, 418, 1734] [114036212377]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [193, 244, 379, 1397] [44224477459]) .size) (.composite (.composite (.composite (.prime (.palette 5 6 [189, 233, 352, 1162] [1389405563]) (.composite (.prime (.exponent 7 (.palette 5 6 [187, 229, 335, 1034] []) .size) (.prime (.palette 5 6 [186, 224, 323, 924] [1805505197]) (.composite (.prime (.exponent 7 (.palette 5 6 [185, 220, 308, 749] [108266037649]) .size) (.prime (.exponent 7 (.palette 5 6 [184, 216, 283, 612] [30990424871]) .size) (.composite (.prime (.palette 5 6 [182, 206, 258, 487] [1962861259]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [177, 196, 234, 396] []) .ratio)))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [198, 265, 457, 2156] [2276216155]) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 254, 412, 1686] [69839293175]) .size) (.composite (.composite (.prime (.palette 5 6 [192, 241, 374, 1359] [1902221597]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 231, 347, 1130] [45330466357]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [186, 227, 331, 1006] []) .size) (.prime (.palette 5 6 [185, 222, 318, 899] [2486557219]) (.composite (.prime (.exponent 7 (.palette 5 6 [183, 218, 304, 729] [29980525439]) .size) (.prime (.palette 5 6 [182, 214, 279, 595] [2035912777]) (.composite (.prime (.palette 5 6 [181, 204, 254, 473] [1777591013]) .ratio)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [192, 248, 396, 1558] [43517136353]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 235, 359, 1256] [42078972203]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [225, 334, 1044] [37539278039]) (.prime (.palette 5 6 [224, 324, 968] [15702902965]) (.composite (.prime (.palette 5 6 [221, 315, 882] [12510956345]) (.prime (.palette 5 6 [220, 307, 743] [36829802047]) (.composite (.prime (.exponent 8 (.palette 5 6 [217, 284, 618] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [209, 264, 510] []) (.composite (.prime (.palette 5 6 [207, 254, 466] [16176389489]) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 221, 318, 929] []) .size) (.prime (.exponent 7 (.palette 5 6 [181, 217, 306, 830] [52187331733]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [180, 213, 292, 673] [59975622809]) .size) (.prime (.exponent 7 (.palette 5 6 [179, 209, 268, 550] [24129557983]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 198, 244, 437] []) .size) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [186, 231, 350, 1195] [2724174343]) (.composite (.composite (.composite (.prime (.palette 5 6 [182, 222, 326, 994] [2653436111]) (.composite (.prime (.palette 5 6 [180, 217, 310, 884] [1986559555]) (.prime (.exponent 7 (.palette 5 6 [179, 213, 298, 790] [12965614265]) .size) (.composite (.prime (.palette 5 6 [177, 209, 285, 641] [5201677]) (.prime (.palette 5 6 [177, 205, 261, 523] [1128414923]) (.composite (.prime (.palette 5 6 [175, 195, 238, 416] [137065183]) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [179, 217, 315, 927] [27237829733]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 212, 299, 825] []) .size) (.prime (.exponent 7 (.palette 5 6 [176, 208, 288, 737] [13088578163]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [174, 204, 275, 598] [11044306447]) .size) (.prime (.exponent 7 (.palette 5 6 [174, 201, 253, 488] [17287963193]) .size) .ratio)))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [173, 206, 287, 757] []) .size) (.prime (.exponent 7 (.palette 5 6 [172, 202, 276, 676] [292858634203]) .size) (.composite (.prime (.palette 5 6 [171, 198, 264, 548] [2369933207]) (.prime (.exponent 7 (.palette 5 6 [170, 195, 242, 448] [17765093233]) .size) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [154, 171, 200, 271, 649] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [168, 195, 256, 516] [2040658097]) .ratio)) .size) .ratio)))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2445 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],63,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [138, 158, 192, 258, 455, 2330] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [184, 240, 395, 1609] [2625498865]) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 231, 356, 1259] [253411231301]) .size) (.composite (.composite (.prime (.palette 5 6 [178, 219, 323, 1014] [1975779191]) (.composite (.composite (.composite (.prime (.palette 5 6 [175, 210, 300, 843] [1378875583]) (.composite (.prime (.palette 5 6 [173, 206, 286, 751] [1879955315]) (.prime (.palette 5 6 [172, 202, 275, 671] [1979675977]) (.composite (.prime (.palette 5 6 [170, 198, 262, 544] [1086093533]) .ratio))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [178, 225, 342, 1163] [42130697027]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [175, 213, 310, 937] [32132115809]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [171, 204, 288, 779] [12624348505]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [169, 200, 275, 694] []) .size) (.prime (.exponent 7 (.palette 5 6 [169, 196, 264, 620] [42845080543]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [167, 193, 252, 503] [74189459051]) .size) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [173, 210, 303, 892] [2902806901]) (.composite (.composite (.composite (.prime (.palette 5 6 [169, 201, 281, 742] [1349813453]) (.composite (.prime (.palette 5 6 [167, 197, 268, 660] [1651170217]) (.prime (.palette 5 6 [167, 193, 258, 590] [3397392587]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [166, 196, 272, 692] [71857642319]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [164, 192, 259, 616] []) .size) (.prime (.exponent 7 (.palette 5 6 [164, 189, 249, 550] [23518406201]) .size) .ratio))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [161, 187, 248, 565] [4033188779]) .ratio)) .size) .ratio))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [177, 222, 338, 1131] [55764278509]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [174, 211, 306, 911] [11277800623]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [170, 202, 284, 758] [57728883767]) .size) (.composite (.prime (.palette 5 6 [168, 198, 271, 675] [120697483]) (.prime (.exponent 7 (.palette 5 6 [167, 195, 261, 603] [66853295633]) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [172, 208, 298, 867] [3056610779]) (.composite (.composite (.composite (.prime (.palette 5 6 [168, 199, 277, 721] [1581013507]) (.composite (.prime (.palette 5 6 [166, 195, 264, 642] [1396842215]) (.prime (.palette 5 6 [165, 191, 254, 574] [3475525093]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 5 6 [165, 195, 268, 673] [35842465]) (.composite (.prime (.palette 5 6 [163, 191, 255, 599] [859273325]) (.prime (.palette 5 6 [162, 187, 245, 535] [731905879]) .ratio))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [160, 185, 244, 549] [2798450437]) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [168, 202, 287, 802] [12134953373]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [165, 194, 267, 667] [11097643957]) .size) (.composite (.prime (.palette 5 6 [163, 190, 254, 593] [767125361]) (.prime (.exponent 7 (.palette 5 6 [162, 186, 244, 530] [25880154787]) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 5 6 [162, 189, 258, 622] [775959367]) (.composite (.prime (.palette 5 6 [160, 186, 245, 553] [13070939]) .ratio)))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [157, 180, 235, 507] []) .size) .ratio)) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 5 6 [160, 186, 251, 592] [841935443]) (.composite (.prime (.palette 5 6 [158, 183, 239, 526] [769167607]) .ratio)))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))))))) .size) .ratio))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2446 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨59,1,false⟩],61,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 302, 614, 4783] []) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 293, 566, 3861] [29385028217]) .size) (.prime (.exponent 7 (.palette 5 6 [205, 283, 523, 3080] [2585642263]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 271, 474, 2318] [25119661249]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [199, 260, 427, 1813] [5944861781]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [195, 247, 387, 1461] [36221488679]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [191, 237, 360, 1215] [34779373039]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [189, 232, 343, 1081] []) .size) (.prime (.exponent 7 (.palette 5 6 [188, 228, 330, 966] [8918371993]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [187, 224, 315, 784] [32352970349]) .size) (.prime (.exponent 7 (.palette 5 6 [186, 220, 289, 640] [3241590379]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [184, 209, 264, 509] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [179, 199, 239, 414] []) .ratio))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [164, 202, 284, 540, 3515] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [198, 269, 485, 2646] [8331270701]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 258, 439, 1991] [45385300379]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [191, 248, 396, 1557] [1611790135]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [188, 235, 359, 1255] [44759771869]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [184, 225, 334, 1044] [24777423605]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [182, 221, 318, 929] []) .size) (.prime (.exponent 7 (.palette 5 6 [181, 217, 306, 830] [43999725923]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [180, 213, 292, 673] [29574809023]) .size) (.prime (.exponent 7 (.palette 5 6 [179, 209, 268, 550] [37277576969]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 198, 244, 437] []) .size) .ratio))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [193, 255, 433, 1937] [46739264533]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 245, 391, 1515] [18622140473]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [187, 233, 354, 1221] [46611392243]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [183, 223, 329, 1015] [12559220827]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [181, 219, 313, 903] []) .size) (.prime (.exponent 7 (.palette 5 6 [180, 215, 302, 807] [37301625037]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [178, 211, 288, 655] [5528226353]) .size) (.prime (.exponent 7 (.palette 5 6 [178, 207, 264, 535] [28994384263]) .size) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [186, 239, 376, 1400] [21004800623]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [183, 227, 340, 1128] [21506150981]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [179, 217, 316, 938] [38497971997]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [177, 213, 301, 835] []) .size) (.prime (.exponent 7 (.palette 5 6 [177, 209, 290, 746] [17245283323]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [175, 205, 277, 605] [62437779767]) .size) (.prime (.exponent 7 (.palette 5 6 [174, 201, 254, 494] [43711170001]) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [181, 223, 332, 1073] [4775485993]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [177, 214, 309, 893] [44254460897]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [175, 210, 294, 794] []) .size) (.prime (.exponent 7 (.palette 5 6 [174, 206, 283, 710] [36212818199]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [173, 202, 270, 576] [64034196739]) .size) (.prime (.exponent 7 (.palette 5 6 [172, 198, 248, 470] [36411273893]) .size) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [174, 209, 298, 833] [2854753067]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [172, 205, 284, 741] []) .size) (.prime (.exponent 7 (.palette 5 6 [171, 201, 273, 662] [55374260093]) .size) (.composite (.prime (.palette 5 6 [170, 197, 261, 537] [169097377]) .ratio))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [169, 199, 272, 680] [116194679]) (.prime (.palette 5 6 [168, 195, 262, 607] [83870869]) (.composite (.prime (.exponent 7 (.palette 5 6 [166, 191, 250, 493] [21911430809]) .size) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [151, 166, 193, 256, 583] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 .ratio .size) .ratio)) .size) .ratio)))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2447 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨53,1,false⟩],55,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨53,1,true⟩],61,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2444,(by simp)⟩) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.composite (.composite (.prime (.palette 5 6 [333, 721, 7130] [15008359505]) (.composite (.prime (.palette 5 6 [326, 691, 6047] [16025535925]) (.prime (.palette 5 6 [323, 655, 5172] [15224143259]) (.composite (.composite (.prime (.palette 5 6 [315, 614, 4242] [1009991645]) (.composite (.prime (.palette 5 6 [310, 578, 3455] [7653636001]) (.composite (.composite (.prime (.palette 5 6 [303, 535, 2839] [2679695467]) (.composite (.composite (.composite (.prime (.palette 5 6 [294, 502, 2453] [822570515]) (.composite (.prime (.palette 5 6 [290, 487, 2224] [15455668663]) (.prime (.palette 5 6 [288, 473, 2061] [12330738005]) (.composite (.prime (.palette 5 6 [284, 460, 1878] [15083399257]) (.prime (.palette 5 6 [283, 448, 1582] [15291971615]) (.composite (.prime (.exponent 8 (.palette 5 6 [279, 415, 1317] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [269, 385, 1086] []) (.composite (.prime (.palette 5 6 [266, 371, 992] [8079857041]) (.composite (.composite (.prime (.palette 5 6 [262, 360, 872] [5988364507]) (.palette 5 6 [223, 261, 345, 791] [437561651]))))))))))))))))))))))))))))))))))))))) (.palette 5 6 [79, 84, 92, 116] [300913199])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [217, 316, 659, 5505] []) .size) (.composite (.prime (.exponent 7 (.prime (.palette 5 6 [307, 607, 4444] [22309363993]) (.composite (.composite (.prime (.palette 5 6 [299, 569, 3645] [29169032335]) (.composite (.prime (.palette 5 6 [294, 536, 2968] [17030913851]) (.composite (.composite (.prime (.palette 5 6 [288, 496, 2439] [22095152393]) (.composite (.composite (.composite (.prime (.palette 5 6 [279, 465, 2108] [30089586625]) (.composite (.prime (.palette 5 6 [276, 452, 1911] [29202046733]) (.prime (.palette 5 6 [274, 439, 1770] [12829275703]) (.composite (.prime (.palette 5 6 [270, 427, 1614] [2876265635]) (.prime (.palette 5 6 [269, 415, 1359] [1132656133]) (.composite (.prime (.palette 5 6 [266, 385, 1131] [20120679089]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [255, 357, 933] []) (.composite (.prime (.palette 5 6 [253, 344, 852] [15714648971]) (.composite (.composite (.prime (.palette 5 6 [249, 334, 749] [13232733401]) (.prime (.palette 5 6 [248, 320, 680] [446229379]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [242, 307, 602] [28246954589]) (.palette 5 6 [214, 241, 299, 550] [592248865])))))))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.palette 5 6 [213, 296, 561, 3545] [4608481775]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [209, 284, 508, 2668] [19800488873]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [206, 273, 459, 2087] [16358474077]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [202, 259, 416, 1681] [32914949503]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [198, 248, 386, 1398] [23726208647]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [196, 243, 368, 1244] []) .size) (.prime (.exponent 7 (.palette 5 6 [195, 239, 354, 1112] [23503849793]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [193, 234, 338, 902] [4555546933]) .size) (.prime (.exponent 7 (.palette 5 6 [192, 230, 310, 737] [12158991203]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [191, 219, 283, 586] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [185, 208, 257, 476] []) (.composite (.prime (.exponent 7 (.palette 5 6 [184, 203, 246, 406] [4815180685]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [182, 199, 230, 352] []) .size) .ratio))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [76, 80, 85, 93, 120] [97281834373]) .size)) (.cut 0)))) (.exponent 5 (.composite (.composite (.prime (.palette 5 6 [77, 82, 88, 99, 134] [1080450859]) (.prime (.palette 5 6 [77, 80, 83, 89, 100] [1075926365]) .size)))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2448 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨47,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨47,1,true⟩],73,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2443,(List.forall_mem_cons.mpr ⟨node2442,(by simp)⟩)⟩) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [238, 374, 886, 11074] [13094260873]) (.palette 5 6 [85, 96, 115, 187] [945025547])) (.prime (.exponent 7 (.palette 5 6 [236, 359, 808, 8950] [82714950671]) (.palette 5 6 [84, 91, 103, 146] [69121595])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [230, 341, 738, 6911] []) (.palette 5 6 [80, 84, 90, 103] [545027387])) (.composite (.prime (.exponent 7 (.palette 5 6 [227, 331, 680, 5579] [47799011413]) .size) (.prime (.exponent 7 (.palette 5 6 [225, 320, 629, 4450] [111242557691]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [221, 306, 570, 3349] [9606449021]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [218, 294, 514, 2619] [100594895809]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [214, 280, 466, 2111] [24326484427]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 268, 433, 1756] [26225751155]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [208, 263, 412, 1562] []) .size) (.prime (.exponent 7 (.palette 5 6 [207, 258, 397, 1396] [168275135477]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [205, 253, 379, 1132] [108652681081]) .size) (.prime (.exponent 7 (.palette 5 6 [204, 248, 348, 925] [7275589631]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [202, 236, 317, 736] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [196, 225, 288, 598] []) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 219, 275, 510] [191761516465]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [192, 215, 258, 442] []) .size) (.prime (.exponent 7 (.palette 5 6 [192, 209, 246, 386] [38754747929]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [188, 203, 231, 329] [294565255]) (.prime (.palette 5 6 [188, 199, 221, 293] [1285174373]) (.composite (.composite (.prime (.palette 5 6 [186, 194, 210, 256] [475204079]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [81, 88, 99, 121, 208] [69814549927]) .size)) (.composite (.composite (.prime (.cut 0) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [222, 325, 688, 6005] []) (.palette 5 6 [77, 80, 84, 89] [801998467])) (.composite (.prime (.exponent 7 (.palette 5 6 [219, 316, 634, 4847] [39889074317]) .size) (.prime (.exponent 7 (.palette 5 6 [217, 305, 586, 3867] [85765819459]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 292, 531, 2910] [29698950517]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [211, 281, 479, 2276] [134400531737]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [207, 267, 434, 1834] [23896349843]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [203, 256, 404, 1525] [156006490363]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [200, 251, 384, 1357] []) .size) (.prime (.exponent 7 (.palette 5 6 [199, 246, 370, 1213] [65388895021]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [198, 241, 353, 984] [92388931601]) .size) (.prime (.exponent 7 (.palette 5 6 [197, 237, 324, 803] [18972440743]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [195, 225, 296, 639] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [189, 214, 268, 519] []) (.composite (.prime (.palette 5 6 [188, 209, 256, 443] [1427977097]) (.composite (.composite (.prime (.palette 5 6 [186, 205, 240, 384] [1408342403]) (.prime (.palette 5 6 [185, 199, 229, 335] [1472652721]) .ratio))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [76, 79, 82, 88, 98] [104915175991]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [171, 214, 307, 605, 4413] []) .size) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 5 6 [209, 290, 543, 3322] [88376004305]) .size) (.composite (.composite (.prime (.palette 5 6 [205, 278, 492, 2500] [2171717015]) (.composite (.prime (.palette 5 6 [203, 267, 444, 1955] [38457571]) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 5 6 [254, 402, 1575] [12675532513]) (.composite (.prime (.palette 5 6 [250, 390, 1428] [8524008365]) (.prime (.palette 5 6 [249, 379, 1323] [28239928855]) (.composite (.prime (.palette 5 6 [245, 369, 1206] [29863579139]) (.prime (.palette 5 6 [244, 359, 1016] [17667656101]) (.composite (.prime (.palette 5 6 [241, 332, 845] [19579334609]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [232, 309, 697] []) (.composite (.prime (.palette 5 6 [229, 297, 637] [14075290091]) (.composite (.composite (.prime (.palette 5 6 [226, 288, 560] [35879888633]) (.prime (.palette 5 6 [225, 277, 508] [34479694051]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [220, 265, 450] [14299015421]) (.prime (.palette 5 6 [219, 259, 411] [15737005543]) (.composite (.composite (.prime (.palette 5 6 [216, 249, 372] [2614086133]) (.composite (.composite (.prime (.palette 5 6 [213, 241, 337] [12568354507]) .ratio))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.palette 5 6 [195, 243, 374, 1310] [1839088697]) (.composite (.prime (.exponent 7 (.palette 5 6 [193, 238, 356, 1166] []) .size) (.prime (.palette 5 6 [192, 234, 343, 1042] [1400600063]) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 229, 327, 845] [77645881099]) .size) (.prime (.palette 5 6 [189, 225, 300, 690] [175405661]) (.composite (.prime (.palette 5 6 [188, 214, 274, 549] [1941127081]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [182, 204, 249, 446] []) (.composite (.prime (.palette 5 6 [181, 199, 238, 380] [1274923699]) .ratio)))))))))))))))))))))))))))))) .size) (.cut 1))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [83, 90, 103, 129, 235] [76587461725]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [81, 87, 96, 111, 171] [6087345715]) .size) (.prime (.palette 5 6 [81, 85, 90, 100, 127] []) (.composite (.composite (.prime (.palette 5 6 [79, 81, 85, 88, 93] [969223211]) .size)))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2449 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],55,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2441,(List.forall_mem_cons.mpr ⟨node2440,(by simp)⟩)⟩) (.exponent 5 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [243, 386, 927, 12105] [5065537781]) (.palette 5 6 [87, 99, 120, 205] [669148303])) (.prime (.exponent 7 (.palette 5 6 [241, 370, 845, 9783] [17824017091]) (.palette 5 6 [86, 94, 108, 160] [240909055])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [235, 351, 772, 7554] []) (.palette 5 6 [82, 86, 94, 112] [767699455])) (.composite (.prime (.exponent 7 (.palette 5 6 [232, 341, 711, 6098] [56293383761]) .size) (.prime (.exponent 7 (.palette 5 6 [230, 329, 658, 4864] [105193848511]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [226, 316, 595, 3661] [17802261337]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [223, 303, 537, 2863] [33001773773]) .size) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 5 6 [288, 487, 2307] [23522229167]) (.composite (.prime (.palette 5 6 [284, 473, 2091] [10881769891]) (.prime (.palette 5 6 [282, 459, 1938] [1375902425]) (.composite (.prime (.palette 5 6 [279, 446, 1766] [22639641517]) (.prime (.palette 5 6 [277, 434, 1488] [4658348843]) (.composite (.prime (.palette 5 6 [274, 402, 1238] [19444114879]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [263, 374, 1021] []) (.composite (.prime (.palette 5 6 [260, 360, 933] [8174821957]) (.composite (.composite (.prime (.palette 5 6 [257, 349, 820] [3089699095]) (.prime (.palette 5 6 [255, 335, 744] [12363414221]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [250, 321, 659] [17013892435]) (.prime (.palette 5 6 [248, 313, 602] [565587977]) (.composite (.composite (.prime (.palette 5 6 [245, 301, 544] [19016454107]) (.composite (.composite (.prime (.palette 5 6 [242, 292, 494] [10543034213]) (.palette 5 6 [219, 240, 283, 450] [932536655])))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 5 6 [276, 453, 1919] [10629369227]) (.prime (.exponent 8 (.palette 5 6 [274, 440, 1778] [11804079298321]) .size) (.composite (.prime (.palette 5 6 [271, 428, 1621] [118919078213]) (.prime (.palette 5 6 [269, 416, 1365] [98453629651]) (.composite (.prime (.palette 5 6 [266, 385, 1136] [131597670599]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [256, 358, 937] []) (.composite (.prime (.palette 5 6 [253, 345, 856] [97132376861]) (.composite (.composite (.prime (.palette 5 6 [249, 334, 752] [19026007391]) (.palette 5 6 [214, 248, 321, 683] [468587479]))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [212, 271, 431, 1708] []) .size) (.prime (.exponent 7 (.palette 5 6 [211, 265, 415, 1526] [16084114801]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [209, 260, 396, 1238] [128403559205]) .size) (.prime (.exponent 7 (.palette 5 6 [208, 256, 363, 1011] [7879631347]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [206, 243, 332, 804] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [200, 231, 301, 654] []) (.composite (.prime (.palette 5 6 [199, 226, 288, 557] [167853053]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [197, 221, 270, 483] []) .size) (.prime (.exponent 7 (.palette 5 6 [196, 215, 257, 422] [24117596485]) .size) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [193, 209, 242, 359] [11094491]) (.prime (.palette 5 6 [192, 206, 231, 321] [280294177]) (.composite (.composite (.prime (.palette 5 6 [190, 200, 220, 280] [1475175715]) (.composite (.composite (.prime (.palette 5 6 [188, 196, 209, 245] [1324906525]) (.composite (.prime (.palette 5 6 [187, 192, 200, 221] [1424309681]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [82, 90, 102, 127, 228] [47377787003]) .size)) (.cut 1)))))) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [100, 120, 168, 425] [49738162475]) (.composite (.composite (.prime (.palette 5 6 [97, 114, 150, 317] [17303897669]) (.prime (.palette 5 6 [97, 109, 136, 256] [25562746099]) (.composite (.composite (.prime (.palette 5 6 [94, 104, 125, 198] [35773653901]) (.composite (.prime (.palette 5 6 [93, 101, 115, 159] [43026426209]) (.palette 5 6 [88, 92, 98, 106, 127] [3956813287]))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 95, 110, 141, 281] [56981794405]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [84, 91, 101, 122, 204] [5686866091]) .size) (.prime (.exponent 6 (.palette 5 6 [84, 88, 95, 109, 152] [34921042589]) .size) (.composite (.composite (.prime (.palette 5 6 [82, 85, 90, 96, 112] [115681571]) .size)))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2450 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,false⟩],43,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,true⟩],49,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2438,(by simp)⟩) (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [274, 475, 1350, 29882] [48296582405]) (.palette 5 6 [104, 131, 196, 635] [872268043])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [266, 440, 1185, 20962] [5915916191]) (.exponent 7 (.palette 5 6 [98, 117, 162, 395] [3441985390339]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [259, 420, 1054, 15647] [13975296017]) (.palette 5 6 [93, 108, 137, 265] [1123590691])) (.prime (.exponent 7 (.palette 5 6 [257, 403, 960, 12646] [31188636487]) (.palette 5 6 [92, 102, 123, 207] [1129593811])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [251, 383, 878, 9765] []) (.palette 5 6 [87, 94, 107, 145] [1072937683])) (.composite (.prime (.exponent 7 (.palette 5 6 [247, 372, 808, 7882] [61170914621]) (.palette 5 6 [85, 89, 95, 111] [1135739995])) (.prime (.exponent 7 (.palette 5 6 [246, 359, 748, 6288] [34028386963]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [241, 344, 677, 4732] [14195044261]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [238, 331, 611, 3701] [71148573449]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [234, 314, 554, 2982] [21731911139]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [229, 301, 515, 2481] [80371418059]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [226, 295, 490, 2208] []) .size) (.prime (.exponent 7 (.palette 5 6 [225, 289, 472, 1973] [74579234269]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [223, 284, 450, 1600] [13982626433]) .size) (.prime (.exponent 7 (.palette 5 6 [222, 279, 413, 1307] [5242902199]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [220, 265, 377, 1040] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [214, 252, 342, 845] []) (.composite (.prime (.exponent 7 (.palette 5 6 [212, 246, 327, 720] [13761376889]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [210, 241, 307, 625] []) .size) (.prime (.exponent 7 (.palette 5 6 [209, 234, 292, 545] [33906480673]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [205, 228, 275, 465] [5533842047]) .size) (.prime (.exponent 7 (.palette 5 6 [205, 224, 263, 415] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [203, 218, 250, 362] [107994105895]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 214, 238, 317] []) .size) (.composite (.prime (.palette 5 6 [200, 210, 227, 286] [908546333]) (.composite (.composite (.prime (.palette 5 6 [198, 205, 218, 250] [1193509367]) (.composite (.composite (.prime (.palette 5 6 [196, 202, 208, 224] [840841193]) (.prime (.palette 5 6 [196, 197, 200, 203] [838272031]) .size))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [90, 107, 135, 205, 694] [45572257729]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [260, 427, 1133, 19178] [16595388763]) (.palette 5 6 [96, 113, 155, 361] [413291855])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [253, 408, 1008, 14316] [13153026325]) (.exponent 7 (.palette 5 6 [91, 104, 131, 242] [1172044771055]) .size)) (.prime (.exponent 7 (.palette 5 6 [251, 391, 919, 11570] [43270745507]) (.palette 5 6 [90, 99, 117, 189] [861666143])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [245, 372, 840, 8934] []) (.palette 5 6 [85, 91, 102, 133] [75597407])) (.composite (.prime (.exponent 7 (.palette 5 6 [242, 361, 773, 7212] [55795440625]) (.palette 5 6 [83, 87, 91, 101] [916708871])) (.prime (.exponent 7 (.palette 5 6 [240, 348, 715, 5753] [94521257759]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [236, 334, 648, 4329] [18559606265]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [233, 321, 584, 3386] [35639280109]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [229, 305, 530, 2729] [14714506159]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [224, 292, 492, 2270] [23024442167]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [221, 286, 469, 2020] []) .size) (.prime (.exponent 7 (.palette 5 6 [220, 281, 451, 1805] [79490326289]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [218, 275, 431, 1464] [15588354373]) .size) (.prime (.exponent 7 (.palette 5 6 [217, 270, 395, 1196] [12355546835]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [215, 257, 361, 951] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [209, 245, 327, 773] []) (.composite (.prime (.exponent 7 (.palette 5 6 [207, 239, 313, 659] [98326182685]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [205, 234, 293, 572] []) .size) (.prime (.palette 5 6 [204, 227, 279, 499] [503028581]) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [201, 221, 263, 425] [14240806843]) .size) (.prime (.palette 5 6 [200, 217, 251, 379] [542161601]) (.composite (.composite (.prime (.palette 5 6 [198, 212, 239, 331] [665159171]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [196, 208, 228, 290] []) .size) (.composite (.prime (.palette 5 6 [195, 203, 217, 261] [593538385]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [194, 199, 209, 228] [224336846611]) .size) (.composite (.composite (.prime (.palette 5 6 [192, 196, 199, 205] [435109453]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [87, 99, 118, 165, 408] [33332155993]) .size)) (.cut 0)))) (.exponent 5 (.prime (.exponent 6 (.palette 5 6 [91, 108, 137, 210, 728] [39429043187]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [90, 103, 124, 177, 467] [21592085503]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [88, 97, 113, 148, 309] [16964575021]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [86, 93, 105, 128, 224] [9356031331]) .size) (.prime (.exponent 6 (.palette 5 6 [85, 91, 98, 115, 167] [55428193445]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [84, 87, 93, 101, 123] []) .size) .size))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2451 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨41,1,true⟩],63,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],49,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2430,(List.forall_mem_cons.mpr ⟨node2435,(List.forall_mem_cons.mpr ⟨node2434,(by simp)⟩)⟩)⟩) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [210, 316, 615, 2229, 93763] []) (.exponent 6 (.palette 5 6 [102, 128, 184, 366, 2534] [14156240279]) (.exponent 6 (.palette 5 6 [49, 52, 55, 60, 68] []) .size))) (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.cut 0))))))))))) (.exponent 6 (.palette 5 6 [98, 120, 164, 290, 1434] [32150907407]) .size)) (.prime (.cut 1) (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime (.exponent 7 (.palette 5 6 [269, 429, 1056, 15303] []) (.palette 5 6 [96, 109, 135, 250] [171184873])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [263, 408, 966, 11816] []) (.palette 5 6 [92, 100, 118, 176] [142798825])) (.composite (.prime (.exponent 7 (.palette 5 6 [259, 396, 889, 9538] [31076675399]) (.palette 5 6 [89, 95, 105, 134] [451942657])) (.prime (.exponent 7 (.palette 5 6 [258, 383, 822, 7609] [66020854057]) (.palette 5 6 [88, 91, 96, 104] [142492129])) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [253, 367, 745, 5726] [7550997247]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [249, 352, 672, 4479] [44566912619]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [245, 334, 609, 3609] [11497501721]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [240, 321, 566, 3002] [13468335697]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [238, 314, 539, 2671] []) .size) (.prime (.exponent 7 (.palette 5 6 [236, 308, 519, 2388] [42157386535]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [234, 302, 495, 1936] [43076464211]) .size) (.prime (.exponent 7 (.palette 5 6 [233, 297, 455, 1581] [17014016725]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [231, 282, 415, 1258] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [224, 269, 377, 1023] []) (.composite (.prime (.exponent 7 (.palette 5 6 [223, 262, 360, 872] [87522738107]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [220, 257, 338, 756] []) .size) (.prime (.exponent 7 (.palette 5 6 [219, 250, 321, 660] [13167321907]) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [215, 243, 302, 563] [7519180973]) .size) (.prime (.exponent 7 (.palette 5 6 [215, 239, 289, 502] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [213, 233, 275, 438] [158476205605]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [211, 228, 262, 384] [139949325979]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [209, 223, 250, 346] [9433664231]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [208, 218, 240, 302] [142030755989]) .size) (.composite (.composite (.prime (.palette 5 6 [206, 215, 228, 271] [824203019]) (.prime (.palette 5 6 [205, 210, 220, 246] [144651661]) (.composite (.composite (.composite (.composite (.prime (.palette 5 6 [202, 206, 211, 224] [89427599]) .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 5 6 [92, 106, 130, 190, 539] [7559184671]) .size)) (.cut 2))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [105, 134, 196, 400, 3024] []) (.palette 5 6 [51, 54, 58, 65, 81] [558912329])) (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 5 6 [110, 122, 143, 211] [12293944183]) (.composite (.prime (.palette 5 6 [109, 117, 129, 165] [9054920771]) (.composite (.composite (.prime (.palette 5 6 [107, 111, 117, 133] [26646901985]) (.palette 5 6 [103, 105, 106, 108, 111] [10195237177]))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 5 6 [102, 124, 166, 278, 1274] [26718785123]) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [100, 118, 149, 234, 818] [24834319663]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [98, 111, 137, 196, 541] [17804288701]) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [108, 126, 169, 393] [2159710543]) (.composite (.composite (.prime (.palette 5 6 [105, 120, 154, 303] [6181588273]) (.composite (.prime (.palette 5 6 [104, 117, 142, 245] [5059867925]) (.prime (.palette 5 6 [103, 113, 131, 195] [2771895355]) (.composite (.composite (.prime (.palette 5 6 [101, 108, 119, 147] [2958592573]) (.palette 5 6 [96, 100, 104, 107, 115] [6220533715]))))))))))) .size) (.prime (.exponent 6 (.palette 5 6 [95, 104, 119, 152, 293] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [93, 100, 112, 133, 215] []) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [92, 98, 106, 120, 162] [39643475671]) .size) (.prime (.exponent 6 (.palette 5 6 [92, 96, 100, 107, 118] [39327535385]) .size) .size))))))))))))))))))))) (.exponent 5 (.palette 5 6 [50, 53, 56, 62, 71, 97] [4747225151]) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node2453 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],25,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨41,1,false⟩],43,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨47,1,false⟩],49,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨53,1,false⟩],55,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩,⟨59,1,false⟩],61,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],63,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node2451,(List.forall_mem_cons.mpr ⟨node2450,(List.forall_mem_cons.mpr ⟨node2449,(List.forall_mem_cons.mpr ⟨node2448,(List.forall_mem_cons.mpr ⟨node2447,(List.forall_mem_cons.mpr ⟨node2446,(List.forall_mem_cons.mpr ⟨node2445,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.composite (.composite (.prime (.palette 6 6 [159, 220, 345, 702, 2837, 171361] []) (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.palette 5 6 [152, 198, 291, 536, 1704, 49265] []) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 5 6 [96, 118, 160, 280, 1331] [24801694753]) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime (.palette 5 6 [110, 136, 205, 627] [29335786831]) (.composite (.composite (.prime (.palette 5 6 [107, 130, 182, 468] [17371855969]) (.prime (.palette 5 6 [107, 125, 166, 378] [22815798647]) (.composite (.composite (.prime (.palette 5 6 [104, 119, 152, 292] []) (.composite (.prime (.palette 5 6 [103, 115, 139, 236] [4102691149]) (.prime (.palette 5 6 [102, 111, 129, 188] [27998570627]) (.composite (.composite (.prime (.palette 5 6 [100, 106, 117, 141] [12973917749]) (.palette 5 6 [95, 99, 102, 105, 110] [5983348571]))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [94, 108, 132, 196, 574] [44340307975]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [91, 102, 121, 164, 380] [44249392069]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [89, 98, 112, 141, 276] [5930785867]) .size) (.prime (.exponent 6 (.palette 5 6 [89, 95, 105, 127, 206] [21407909885]) .size) (.composite (.composite (.prime (.palette 5 6 [87, 92, 99, 112, 151] []) (.composite (.prime (.palette 5 6 [86, 90, 94, 100, 114] [414201967]) .size))))))))))))))))) .size)) (.composite (.prime (.cut 1) (.prime (.cut 2) (.composite (.prime (.cut 3) (.composite (.composite (.prime (.cut 4) (.composite (.composite (.prime (.cut 5) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 5 6 [163, 200, 281, 531, 3400] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 5 6 [196, 266, 477, 2559] [2452186315]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [192, 255, 432, 1926] [14803004461]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [190, 245, 390, 1506] [217621075505]) .size) (.composite (.composite (.prime (.palette 5 6 [187, 232, 353, 1214] [2572717211]) (.composite (.composite (.composite (.prime (.palette 5 6 [183, 223, 328, 1010] [2905907395]) (.composite (.prime (.palette 5 6 [181, 218, 313, 898] [2383442087]) (.prime (.palette 5 6 [180, 214, 301, 803] [2223027493]) (.composite (.prime (.exponent 7 (.palette 5 6 [178, 210, 287, 651] [280214483561]) .size) (.prime (.exponent 7 (.palette 5 6 [177, 206, 264, 532] [44432392591]) .size) .ratio))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [191, 252, 426, 1873] [28389909155]) .size) (.composite (.prime (.palette 5 6 [189, 243, 384, 1465] [1292096479]) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [185, 230, 348, 1181] [12506755861]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [181, 221, 324, 982] [60988073837]) .size) (.composite (.prime (.palette 5 6 [180, 216, 308, 874] [1480517833]) (.prime (.exponent 7 (.palette 5 6 [179, 212, 297, 781] [100368838955]) .size) (.composite (.prime (.palette 5 6 [177, 208, 283, 633] [2216163367]) (.prime (.palette 5 6 [176, 204, 260, 517] [3006855521]) .ratio)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 5 6 [185, 236, 369, 1354] [23710448185]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [182, 224, 335, 1091] [4544306419]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [178, 215, 311, 907] [29620260443]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [176, 211, 296, 807] []) .size) (.prime (.exponent 7 (.palette 5 6 [175, 207, 285, 722] [34603360973]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [173, 203, 272, 585] [48715637809]) .size) (.prime (.exponent 7 (.palette 5 6 [173, 199, 250, 478] [29475025799]) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 5 6 [179, 221, 327, 1038] [2053220207]) (.composite (.composite (.composite (.prime (.palette 5 6 [176, 211, 304, 863] [1919230711]) (.composite (.prime (.exponent 7 (.palette 5 6 [174, 207, 289, 768] []) .size) (.prime (.palette 5 6 [173, 203, 278, 687] [142974289]) (.composite (.prime (.palette 5 6 [171, 199, 266, 557] [1451461253]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 5 6 [173, 207, 293, 805] [19819836445]) .size) (.composite (.prime (.exponent 7 (.palette 5 6 [171, 202, 279, 717] []) .size) (.prime (.exponent 7 (.palette 5 6 [170, 199, 269, 640] [72308340475]) .size) (.composite (.prime (.palette 5 6 [168, 195, 256, 519] [189585719]) .ratio))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 5 6 [167, 197, 267, 657] [1028358385]) (.prime (.palette 5 6 [166, 193, 257, 588] [3998863907]) (.composite (.prime (.palette 5 6 [165, 189, 246, 476] [110827903]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 5 6 [150, 165, 190, 252, 564] []) .size) .ratio)))))))))))))))))))) .size) (.cut 6)))))))))))))))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  apply (RankTwelveExport.closed_iff ([(3,1,true),(5,1,true),(17,1,true),(19,2,true),(23,1,true)],25,7)).mpr
  exact RankTwelveCertificate.node2453
