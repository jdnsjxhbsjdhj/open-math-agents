import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open scoped BigOperators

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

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

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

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

namespace OddWeirdSubproblems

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

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

namespace OddWeirdSubproblems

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

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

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

end OddWeirdSubproblems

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

end OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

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

def chooseWideSlot (b : Box) : Option ℕ :=
  b.slots.findIdx? (fun s => !s.fixed)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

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

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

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

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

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

namespace OddWeirdSubproblems

open Finset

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

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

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

namespace OddWeirdSubproblems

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

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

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

end OddWeirdSubproblems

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

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

end OddWeirdSubproblems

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

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def threeTailHeadOk (B : ℕ) (ss : List Slot) (p : ℕ) (hint : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let b : Box := ⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩
  !mayBeOddPrime p ||
    decide (B ≤ number b.minimum * (tailPrimeFloor b.next 2).prod) ||
    decide (2 * number (ss.map Slot.minimum) * p ≤ divisorSum (ss.map Slot.minimum) * (1 + p)) ||
    exponentCapOk B b ||
    twoTailBandOk B b hint.1 hint.2.1 hint.2.2.1 hint.2.2.2

private theorem threeTailHeadOk_closes {B p : ℕ} {ss : List Slot} {hint : ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (ho : Odd p)
    (h : threeTailHeadOk B ss p hint = true) :
    (⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩ : Box).ClosedBelow B := by
  have hp2 : 1 < p + 2 := by omega
  have ho2 : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hsize | hmin) | hcap) | hband
  · exact closeBelow_of_ranked_minimum_ge ho2 hsize
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) hmin) B
  · exact exponentCapOk_closes hp2 ho2 hcap
  · exact twoTailBandOk_closes hp2 ho2 hband

def threeTailHeadsOk (B : ℕ) (b : Box) (hints : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let start := twoTailStart b
  let stop := start + 2 * hints.length
  decide (b.remaining = 3 ∧ divisorSum b.minimum < 2 * number b.minimum ∧
    B ≤ number b.minimum * tailMinimum stop 3) &&
  hints.zipIdx.all (fun ⟨hint, i⟩ => threeTailHeadOk B b.slots (start + 2 * i) hint)

theorem threeTailHeadsOk_closes {B : ℕ} {b : Box} {hints : List (ℕ × ℕ × ℕ × ℕ)}
    (hodd : Odd b.next) (hok : threeTailHeadsOk B b hints = true) : b.ClosedBelow B := by
  simp only [threeTailHeadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hr, hdef, hsize⟩, hheads⟩ := hok
  rcases b with ⟨ss, next, r⟩
  change r = 3 at hr
  subst r
  let b : Box := ⟨ss, next, 3⟩
  let start := twoTailStart b
  have hbase : Odd (max next (nextThreshold b)) := by
    rcases le_total next (nextThreshold b) with h | h
    · simpa only [max_eq_right h] using nextThreshold_odd b
    · simpa only [max_eq_left h] using hodd
  have hstart : Odd start := firstAllowedOdd_odd hbase 32
  apply closeBelow_jump_next (stop := start)
  swap
  · intro p hlo hhi hp hop
    have hlt : p < nextThreshold b := by
      by_contra! h
      exact hhi.not_ge (firstAllowedOdd_le_prime hbase hop hp (max_le hlo h) 32)
    have hbound := threshold_odd_product_le hop hlt hdef
    have hmul := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by decide)
    let u := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    change (2 * u - s) * p ≤ s at hbound
    change ((2 * u - s) + s) * p = (2 * u) * p at hmul
    change 2 * u * p ≤ s * (1 + p)
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply closeBelow_jump_next (stop := start + 2 * hints.length)
  · exact closeBelow_of_minimum_ge hsize
  · intro p hlo hhi hp hop
    let i := (p - start) / 2
    have hi : start + 2 * i = p := by
      obtain ⟨a, ha⟩ := hstart
      obtain ⟨c, hc⟩ := hop
      change start = 2 * a + 1 at ha
      dsimp [i]
      omega
    have hil : i < hints.length := by omega
    have hmem : (hints[i], i) ∈ hints.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hil, ?_⟩
      simp [List.getElem_zipIdx]
    have hhead := hheads _ hmem
    change threeTailHeadOk B ss (start + 2 * i) hints[i] = true at hhead
    rw [hi] at hhead
    exact threeTailHeadOk_closes hp hop hhead

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readThreeTailHints : ℕ → List ℕ → Option ((List (ℕ × ℕ × ℕ × ℕ)) × List ℕ)
  | 0, rest => some ([], rest)
  | count + 1, source => do
    let (H, rest) ← readVarNat 64 source
    let (hint, rest) ←
      if H = 0 then some ((0, 0, 0, 0), rest)
      else do
        let (Q, rest) ← readVarNat 64 rest
        let (G, rest) ← readVarNat 64 rest
        let (k, rest) ← readVarNat 64 rest
        some ((H, Q, G, k), rest)
    let (hints, rest) ← readThreeTailHints count rest
    some (hint :: hints, rest)

private def readThreeTailHeadPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 131 :: 0 :: rest => do
    let (count, rest) ← readVarNat 64 rest
    let (hints, rest) ← readThreeTailHints count rest
    if Odd b.next ∧ threeTailHeadsOk B b hints = true then some (true, rest) else none
  | _ => (twoTailPruning B).verify b data

def threeTailHeadPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readThreeTailHeadPruning B
  sound := by
    intro b data tail h
    unfold readThreeTailHeadPruning at h
    split at h
    · obtain ⟨⟨count, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨hints, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact threeTailHeadsOk_closes hok.1 hok.2
      · contradiction
    · exact (twoTailPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def maxIncrement (s : Slot) (room : ℕ) : ℕ :=
  if s.fixed then 0 else Nat.log s.prime room

private def sharedExponentBudgetAux (done : Coordinates) (room : ℕ) : List Slot → Bool
  | [] => capNonabundant done
  | s :: ss =>
    capNonabundant (done ++ (s :: ss).map (exponentCapSlot room)) ||
      (List.range (maxIncrement s room + 1)).all fun e =>
        sharedExponentBudgetAux (done ++ [(s.prime, s.exponent + e)])
          (room / s.prime ^ e) ss

def sharedExponentBudgetOk (B : ℕ) (b : Box) : Bool :=
  sharedExponentBudgetAux [] (exponentBudget B b) (exponentCapSlots b)

private theorem indexProduct_append (as bs : Coordinates) :
    indexProduct (as ++ bs) = indexProduct as * indexProduct bs := by
  simp [indexProduct, List.prod_append]

private theorem indexProduct_le_two {cs : Coordinates} (h : capNonabundant cs = true) :
    indexProduct cs ≤ 2 := by
  have hsum : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true h : divisorSum cs ≤ 2 * number cs)
  unfold indexProduct
  rw [coordinate_index_eq]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  by_cases hz : (number cs : ℚ) = 0 <;> simp [hz]

private theorem sharedExponentBudgetAux_sound {ss : List Slot} {xs : Coordinates}
    (hf : List.Forall₂ NumericalFit ss xs) {done : Coordinates} {room : ℕ}
    (hc : exponentCost ss xs ≤ room)
    (hok : sharedExponentBudgetAux done room ss = true) :
    indexProduct (done ++ xs) ≤ 2 := by
  induction hf generalizing done room with
  | nil => exact indexProduct_le_two (by simpa [sharedExponentBudgetAux] using hok)
  | @cons s x ss xs hx hf ih =>
    rw [sharedExponentBudgetAux, Bool.or_eq_true] at hok
    rcases hok with hcap | hsplit
    · rw [indexProduct_append]
      refine (mul_le_mul_of_nonneg_left (indexProduct_cap (.cons hx hf) hc)
        (coordinate_prod_nonneg done)).trans ?_
      change indexProduct done * indexProduct ((s :: ss).map (exponentCapSlot room)) ≤ 2
      rw [← indexProduct_append]
      exact indexProduct_le_two hcap
    · let e := x.2 - s.exponent
      have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
      have hpow : 0 < s.prime ^ e := pow_pos hp _
      have htailPos := (cost_pos_and_bound hf).2.1
      change s.prime ^ e * exponentCost ss xs ≤ room at hc
      have hcharge : exponentCost ss xs ≤ room / s.prime ^ e :=
        (Nat.le_div_iff_mul_le hpow).2 (by rw [Nat.mul_comm]; exact hc)
      have he : e ≤ maxIncrement s room := by
        cases hfix : s.fixed
        · simpa [maxIncrement, hfix] using
            Nat.le_log_of_pow_le hx.1 ((Nat.le_mul_of_pos_right _ htailPos).trans hc)
        · simp [maxIncrement, hfix, e, hx.2.2.2 hfix]
      have hbranch := List.all_eq_true.mp hsplit e
        (List.mem_range.mpr (Nat.lt_succ_of_le he))
      let y := (s.prime, s.exponent + e)
      have hhead : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (Nat.add_sub_of_le hx.2.2.1).ge
      have hbound : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, List.singleton_append] using ih hcharge hbranch
      have hmono : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply mul_le_mul_of_nonneg_left _ (coordinate_prod_nonneg done)
        exact mul_le_mul_of_nonneg_right hhead (coordinate_prod_nonneg xs)
      exact hmono.trans hbound

theorem sharedExponentBudgetOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next)
    (hodd : Odd b.next) (hok : sharedExponentBudgetOk B b = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have hf := numericalFit_of_matches hnext hodd hmatch
  have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ exponentBudget B b := by
    obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
    unfold exponentBudget
    rw [← exponentCapSlots_minimum_eq]
    apply (Nat.le_div_iff_mul_le hpos).2
    rw [Nat.mul_comm]
    exact hbound.trans (by omega)
  have h := sharedExponentBudgetAux_sound hf hcost hok
  change indexProduct (xs ++ ys) ≤ 2 at h
  unfold indexProduct at h
  rw [coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readSharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 132 :: 0 :: tail =>
    if 1 < b.next ∧ Odd b.next ∧ sharedExponentBudgetOk B b = true then
      some (true, tail)
    else none
  | _ => fallback.verify b data

def sharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readSharedExponentPruning fallback
  sound := by
    intro b data tail h
    unfold readSharedExponentPruning at h
    split at h
    · split at h
      · rename_i hok
        exact sharedExponentBudgetOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

open scoped BigOperators

namespace OddWeirdSubproblems

theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def exponentOneCoordinates (qs : List ℕ) : Coordinates :=
  qs.map fun q => (q, 1)

private theorem number_exponentOneCoordinates (qs : List ℕ) :
    number (exponentOneCoordinates qs) = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [show exponentOneCoordinates (q :: qs) = (q, 1) :: exponentOneCoordinates qs from rfl]
    rw [number_cons, pow_one, ih, List.prod_cons]

private theorem divisorSum_exponentOneCoordinates (qs : List ℕ) :
    divisorSum (exponentOneCoordinates qs) = (qs.map (· + 1)).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change powerSum q 1 * divisorSum (exponentOneCoordinates qs) = _
    rw [ih, List.map_cons, List.prod_cons]
    have hs : powerSum q 1 = q + 1 := by simp [powerSum, Nat.add_comm]
    rw [hs]

theorem not_deficient_of_tail_mean {fs : Coordinates} {qs : List ℕ} {z : ℕ}
    (hv : PrimeCoordinates (fs ++ qs.map fun q => (q, 1))) (hz : 0 < z)
    (hprod : qs.prod ≤ z ^ qs.length)
    (hlower : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map fun q => (q, 1))).Deficient := by
  have hi := (Nat.mul_le_mul_right qs.prod hlower).trans
    (by simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_left (divisorSum fs) (fang_multiplicative_mean hprod))
  have hsum : 2 * (number fs * qs.prod) ≤ divisorSum fs * (qs.map (· + 1)).prod := by
    have hc : 2 * (number fs * qs.prod) * z ^ qs.length ≤
        divisorSum fs * (qs.map (· + 1)).prod * z ^ qs.length := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    exact le_of_mul_le_mul_right hc (pow_pos hz _)
  rw [deficient_iff_divisorSum_lt hv, not_lt, number_append, divisorSum_append]
  change 2 * (number fs * number (exponentOneCoordinates qs)) ≤
    divisorSum fs * divisorSum (exponentOneCoordinates qs)
  simpa only [number_exponentOneCoordinates, divisorSum_exponentOneCoordinates] using hsum

private theorem primeCoordinates_of_primes_eq {xs ys : Coordinates}
    (heq : xs.map Prod.fst = ys.map Prod.fst) (hv : PrimeCoordinates ys) :
    PrimeCoordinates xs := by
  have hprime (cs : Coordinates) :
      (∀ x ∈ cs, Nat.Prime x.1) ↔ ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by simp
  have hordered (cs : Coordinates) :
      cs.Pairwise (fun x y => x.1 < y.1) ↔ (cs.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  exact ⟨(hprime xs).mpr (heq.symm ▸ (hprime ys).mp hv.1),
    (hordered xs).mpr (heq.symm ▸ (hordered ys).mp hv.2)⟩

private theorem number_exponentOne_dvd {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    number (exponentOneCoordinates (ys.map Prod.fst)) ∣ number ys := by
  induction ys generalizing p with
  | nil => simp [exponentOneCoordinates]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, _, he, ht⟩ := h
    change q ^ 1 * number (exponentOneCoordinates (ys.map Prod.fst)) ∣
      q ^ e * number ys
    exact Nat.mul_dvd_mul (pow_dvd_pow _ he) (ih ht)

def oldDecrementTailMeanOk (B : ℕ) (b : Box) (i z : ℕ) : Bool :=
  let m := number b.minimum
  let ds := decrement b.minimum i
  let k := b.remaining
  decide (0 < z ∧ number ds < m ∧ B ≤ m * (z ^ k + 1) ∧
    2 * number ds * z ^ k ≤ divisorSum ds * (z + 1) ^ k)

theorem oldDecrementTailMeanOk_closes {B : ℕ} {b : Box} {i z : ℕ}
    (hok : oldDecrementTailMeanOk B b i z = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  unfold oldDecrementTailMeanOk at hok
  obtain ⟨hz, hdec, hB, hsum⟩ := of_decide_eq_true hok
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have hymap : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have hminmap : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes hmatch.1
  have hv' : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, hminmap, hymap]
  have hxs : number b.minimum ∣ number xs := minimum_dvd hmatch.1
  have hys : number ys' ∣ number ys := number_exponentOne_dvd hmatch.2.1
  have hxsle := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) hxs
  have hyspos : 0 < number ys := number_pos (fun p hp => hv.1 p (List.mem_append_right _ hp))
  have hysle := Nat.le_of_dvd hyspos hys
  have hys'pos : 0 < number ys' :=
    number_pos (fun p hp => hv'.1 p (List.mem_append_right _ hp))
  have hbound : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using hmatch.2.2
    rw [hq]
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hxsle ((Nat.succ_le_of_lt hlarge).trans hysle))
  have hdvd : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Nat.mul_dvd_mul ((decrement_dvd _ _).trans hxs) hys
  have hlt : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Nat.mul_lt_mul_of_pos_right hdec hys'pos).trans_le (Nat.mul_le_mul hxsle hysle)
  have hnondef := not_deficient_of_tail_mean hv' hz hbound (by
    simpa only [qs, List.length_map, hmatch.2.2] using hsum)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 133 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (z, tail) ← readVarNat 64 tail
    if oldDecrementTailMeanOk B b i z then some (true, tail) else none
  | _ => fallback.verify b data

def tailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readTailMeanPruning fallback
  sound := by
    intro b data tail h
    unfold readTailMeanPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact oldDecrementTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem prod_le_power {ps : List ℕ} {z : ℕ} (h : ∀ p ∈ ps, p ≤ z) :
    ps.prod ≤ z ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem tailExponentPositive {ys : Coordinates} {p : ℕ} (ht : TailFits p ys) :
    ∀ y ∈ ys, 0 < y.2 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨q, e⟩ := y
      obtain ⟨_, _, _, _, he, ht⟩ := ht
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact ih ht x hx

theorem dropLastTailMean_closes {B z : ℕ} {b : Box}
    (hr : 0 < b.remaining) (hz : 0 < z)
    (hB : B ≤ number b.minimum * (z ^ b.remaining + 1))
    (hsum : 2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize _ hproper
  have hne : ys ≠ [] := by
    intro h
    rw [h] at hmatch
    have := hmatch.2.2
    simp at this
    omega
  let zs := ys.dropLast
  let last := ys.getLast hne
  have hsplit : zs ++ [last] = ys := List.dropLast_concat_getLast hne
  have hlast : last ∈ ys := by
    rw [← hsplit]
    simp
  have hp : last.1.Prime := hv.1 last (List.mem_append_right _ hlast)
  have he := tailExponentPositive hmatch.2.1 last hlast
  have hsub {y : ℕ × ℕ} (hy : y ∈ zs) : y ∈ ys := List.dropLast_subset _ hy
  have hvz : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, hsplit]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map fun y => (⟨y.1, 1, false⟩ : Slot)
  have hfits : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map fun y => ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨hvz.1 y (List.mem_append_right xs hy), rfl,
      tailExponentPositive hmatch.2.1 y (hsub hy), by simp⟩
  have hbases : slots.map Slot.minimum = ps.map (fun q => (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have hproduct : number (slots.map Slot.minimum) = ps.prod := by
    rw [hbases]
    simp [number, List.map_map, Function.comp_def]
  have hvalid : PrimeCoordinates (b.minimum ++ ps.map (fun q => (q, 1))) := by
    rw [← hbases]
    simpa only [Box.minimum, List.map_append] using minimum_valid (List.rel_append hmatch.1 hfits) hvz
  have hminDvd := minimum_dvd hmatch.1
  have hbaseDvd : ps.prod ∣ number zs := hproduct ▸ minimum_dvd hfits
  have hxsPos : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have hzsPos : 0 < number zs :=
    number_pos fun y hy => hvz.1 y (List.mem_append_right xs hy)
  have hminLe := Nat.le_of_dvd hxsPos hminDvd
  have hbaseLe := Nat.le_of_dvd hzsPos hbaseDvd
  have hpLe : last.1 ≤ last.1 ^ last.2 := by
    simpa using Nat.pow_le_pow_right hp.pos he
  have hfullBase : ps.prod * last.1 ≤ number ys := by
    rw [← hsplit, number_append]
    exact Nat.mul_le_mul hbaseLe (by simpa [number] using hpLe)
  have hroom : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hminLe ((Nat.succ_le_of_lt hlarge).trans hfullBase))
  have hlen : ps.length = b.remaining - 1 := by
    simp [ps, zs, hmatch.2.2]
  have hprefixRoom : ps.prod ≤ z ^ ps.length := by
    by_contra! hlarge
    have hzlast : z < last.1 := by
      by_contra! hlz
      apply hlarge.not_ge
      apply prod_le_power
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hnext := (List.pairwise_append.mp hv.2).2.1.rel_dropLast_getLast hy
      exact hnext.le.trans hlz
    have hpow : z ^ b.remaining = z ^ ps.length * z := by
      have hr' : b.remaining = ps.length + 1 := by omega
      rw [hr', pow_succ]
    rw [hpow] at hroom
    exact hroom.not_gt ((Nat.mul_lt_mul_of_pos_right hlarge hz).trans_le
      (Nat.mul_le_mul_left _ hzlast.le))
  have hnondef := not_deficient_of_tail_mean hvalid hz hprefixRoom (by simpa only [hlen] using hsum)
  have hdvd : number (b.minimum ++ ps.map (fun q => (q, 1))) ∣ number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append, ← hsplit, number_append]
    exact Nat.mul_dvd_mul hminDvd (dvd_mul_of_dvd_left hbaseDvd _)
  have htailLt : number zs < number ys := by
    rw [← hsplit, number_append]
    have hpPow : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using hpLe)
    simpa using Nat.mul_lt_mul_of_pos_left hpPow hzsPos
  have hlt : number (b.minimum ++ ps.map (fun q => (q, 1))) < number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append]
    exact (Nat.mul_le_mul hminLe hbaseLe).trans_lt
      (Nat.mul_lt_mul_of_pos_left htailLt hxsPos)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

def dropLastTailMeanOk (B : ℕ) (b : Box) (z : ℕ) : Bool :=
  decide (0 < b.remaining ∧ 0 < z ∧ B ≤ number b.minimum * (z ^ b.remaining + 1) ∧
    2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1))

theorem dropLastTailMeanOk_closes {B z : ℕ} {b : Box}
    (hok : dropLastTailMeanOk B b z = true) : b.ClosedBelow B := by
  obtain ⟨hr, hz, hB, hsum⟩ := of_decide_eq_true hok
  exact dropLastTailMean_closes hr hz hB hsum

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readDropLastTailMean {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 134 :: 0 :: tail => do
    let (z, tail) ← readVarNat 64 tail
    if dropLastTailMeanOk B b z then some (true, tail) else none
  | _ => fallback.verify b data

def dropLastTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readDropLastTailMean fallback
  sound := by
    intro b data tail h
    unfold readDropLastTailMean at h
    split at h
    · obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact dropLastTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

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

namespace OddWeirdSubproblems

private def readBoundedTailPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 136 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    if boundedTailPaletteOk B b G k ceilings then some (true, tail) else none
  | _ => fallback.verify b data

def boundedTailPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readBoundedTailPalette fallback
  sound := by
    intro b data tail h
    unfold readBoundedTailPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact boundedTailPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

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

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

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

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkCofactorPaletteBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (hcuts : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (cofactorPalettePruning (boundedTailPalettePruning
        (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback)))))
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem pseudoperfect_of_fangSpecifiedPrefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.ClosedBelow ⟨ss, next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfits : ∀ s ∈ ss, Slot.Fits s (s.prime, n.factorization s.prime)) (hnext : 2 < next)
    (hcard : n.primeFactors.card = ss.length + remaining)
    (hsorted : (ss.map Slot.prime).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := ss.map (fun s => (s.prime, n.factorization s.prime))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    simp only [primeCoordinates, hsort, List.map_append, List.map_map, Function.comp_def, xs, ys]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hslots : List.Forall₂ Slot.Fits ss xs := by
    change List.Forall₂ Slot.Fits ss (ss.map fun s => (s.prime, n.factorization s.prime))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact hfits
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ss.length := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hslots, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

end OddWeirdSubproblems

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1
-- Credit: @willdannemann-code
-- Certificate generated with a replay generator for the OddWeirdSubproblems interpreter
-- (library reused from the accepted proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H4).

namespace OddWeirdSubproblems

def closesDef (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

def tupleSlot (t : ℕ × ℕ × Bool) : Slot := ⟨t.1, t.2.1, t.2.2⟩

theorem tailFits_iff_foldr (ys : Coordinates) (p : ℕ) :
    TailFits p ys ↔ ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) p := by
  induction ys generalizing p with
  | nil => simp [TailFits]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [TailFits, List.foldr_cons]
    rw [ih]

theorem forall₂_tupleSlot (slots : List (ℕ × ℕ × Bool)) (xs : Coordinates) :
    List.Forall₂ Slot.Fits (slots.map tupleSlot) xs ↔ List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs := by
  rw [List.forall₂_map_left_iff]
  rfl

theorem closes_of_closedBelow {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (h : (⟨slots.map tupleSlot, next, remaining⟩ : Box).ClosedBelow bound) :
    closesDef slots next remaining bound := by
  intro xs ys ⟨hf, ht, hl⟩ hv n hlt hw hp
  exact h xs ys ⟨(forall₂_tupleSlot slots xs).mpr hf, (tailFits_iff_foldr ys next).mpr ht, hl⟩ hv hlt hw hp

theorem closedBelow_of_closes {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (h : closesDef slots next remaining bound) :
    (⟨slots.map tupleSlot, next, remaining⟩ : Box).ClosedBelow bound := by
  intro xs ys ⟨hf, ht, hl⟩ hv hlt hw hp
  exact h xs ys ⟨(forall₂_tupleSlot slots xs).mp hf, (tailFits_iff_foldr ys next).mp ht, hl⟩ hv hlt hw hp

end OddWeirdSubproblems

open OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  have hc1 : (⟨[⟨3,5,true⟩,⟨7,1,false⟩],21,7⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 5, true), (7, 1, false)]) c1
  have hc2 : (⟨[⟨3,5,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,5⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 5, true), (7, 1, false), (19, 1, false), (23, 1, false)]) c2
  have hc3 : (⟨[⟨3,5,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 5, true), (7, 1, false), (19, 1, false), (29, 1, false)]) c3
  have hc4 : (⟨[⟨3,5,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 5, true), (7, 1, false), (19, 1, false), (31, 1, false)]) c4
  have hc5 : (⟨[⟨3,5,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 5, true), (7, 1, false), (19, 1, false), (43, 1, false)]) c5
  have blk0 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 610 0xc88979a8af1b0b9df1d91abfbb083aa834facc1a1d9f8cd01ec99aabad38705e1b2fea7af13f6fffa8307040089000fa8ded7e68ff0a8ed24ffafc5c6ab96b964e0aaaaacbf8702abf589f590a507a8a8e9f0dd07040089118ebbdef90137e3e5afffbce5a90186dba2dbe1e08502eef0b2fcd0fb08c48d8bea81070400891ae2f28fa3015089df9adb88c4cb01addcdddeeab9c103a3c7e79cc9bd08f6d196b2c307040089000000000000000000000000000004070000000000000006d19780a1ff811082ecd7cadd2bd1a5a2930181f1fdd90395c1b10afadd0704008900000407040700000000000006f3ad8f8fe7016993efa69fbb82a701fdfaedb3a7e0cb05b3d1a79c8a95108ae98cc7cf070400890002c7f0aeb6bfa38f0697edc788b89310ecc5ccb7cd3293bda7f707040089000000840000000000000008b3ec86b2f88314a6a1f7a6b737a49093e901a4c7e8cb0481e09307040089000009fac59ae5df010180f5eff58e98e7af02b7adcad4e5f3b306cff9b5c6a0ad13dc9090c29707040089000392be818787b1d707cc84ece7febb14d7a0a2f2a53dc898cfff07040089000001909bbbc70103bbe9dae492e8e508aff0e7a9b4d116e795a1c7ef0704008930e29edca3010ae2ebdab6e3bf1a82848fc3830704008943c0eddcd9010dbabdafedd1ab1d98f3e5d3e10704008900000000000000000000040704070600040706000000000000000000001ecde6e9a0e749f5eed58b01c9a8bdd504d7a28f0704008900000084000ee3ca85f4d1a72087e1dd8c954db6fcf6c101d2efcbff07040089000000840000000000000000000000000000000004df00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨29,2,true⟩],37,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 499 0x8a0e9cfa7ed011398e6e5fece8fbacd2eadb4d28b9199997e9f89f5abf8a702f7e5b8a7dc8509959aacd6bd0704008914f1a2c9990145fecdefcfc7e48901a983f199d3bbe503ccaba19d819b0adaa7bc9ae1070400890bc396bed1c30164bcf48fae82ddeb01d9fdd0c484b1a1048eb988c3da9d0b99dce3bde30704008900000000000000000001e5d9b1ecdfcc9504aadf90c5b6c10be6e58f8bff23919e8f8d6dd8938507040089000001e1c2e7aa98b9011bc2c1aac6ad93a2a942bb98fa8ac1c98501b580c3fae3b7fb049ae6e58b9f8107040089040700002ac0de94fb010299d3a195f9b0d905a89b98c8a9f50ebcbf94cd8b0704008925f9acf487010380f0ebd7e0d78906c2ffd3f6e59b0fe0ccb9e4ef0704008900000000000000000006c4a6e88881f10fe3e093bcad2afcccd5d37ff5f0890704008900000407000393e49683d5cef106ec80afe59fd310c3d0cce3c72d81dbc0d9070400890000040704070600040706000000000000000000000000000000040700018eda93b4ec9799ed02b5cca1b889898705ebd9fed2a4ab0ff4a68cd2b50704008927a098f8c90103bbebbea7ddcef707c2f48581cb851295c1a6d5f107040089000000000000000000000009e9f598d5f99f15a984e0f4fd33bef0f689018c9dd1b703a1b7b507040089000000000000000003f000
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x26e189ff0135df9de9d1e7a6930192aef7ada8a9cd03b3d98cfafdf707040089058daf8b81d70101a7e3ffdbf4d39b03c8f7e9b8f9c50ad097a585df07040089000000048b968e8df9e30b90e7e587fd2191a689870704008900003ab5b4fd014c9de4c9b8b1f58f01b88dfcc78d829303f5b3d5f88dcd070400890001e2f5d89a998abd04a4848a93e5c90bd4c1c9f9f707040089000021a4c4c4bb0105c0d2958c80c70da5e3b5adeb070400891bbccad4a10106f0a6c0efedd30ef5e788b3d90704008920d1b1f4af0107f1a3edcabacb10c5eadbb9c7070400890c83fa98f90108f8ecea839793118b96ccbbc1070400890407229edff083010ba58e82f0c5bb13e5f281c5a3070400890000000000000000000000000000000000000000000000000407040706000407060007b492adf9bf0103edb8e5d1ebf5a9088bb69083eefd11c6abd4d6b707040089040706000407060004bdab8d80df0105b3c99ccc979ee10aa99b9693b9db15d4b0d08797070400890407060004070600000000000000000000000000000000000000039000
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],37,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk2 (.nil))
      400 470 0x1d9e7c498e7f3010c83dd9af1d8e6d3d720e1a6d9c8d9aac961c2b1daff8ceb02b0b9b495eab30704008901a4e1dffc9f0129cecfc4f7de89ab71aac5c6d0fdb502d1aea2b1c1af089d9cf7ebd707040089000000018ffabce7a383ef038886dee5c1b1098f859799a31cbbb8e1ab07040089000000001ae5bbcdf6e30117a7d69dd8aff0d9bb38a5ed9ed382908f0199a8b9ebfda99103c8b0fcc7b0c3070400890407000004f2afd1b90101eec086afaf888b04c0808fb1989f0ca0d7bcfb81070400891bb7fda0dd0102c5f69987e3df9b05c38ba2ebffb10dabd7ccf3ed070400890bd8e082a70103a4f5e0ebe9add106f39efbbcbdc50efc97e4e98f070400890000000000000000000000000005c4b0cbc2c3d30daee6edf7c724b39aecd96cada39b07040089000005e1a2f4b8910172f3a6a987b9938101f9a3aea0d5ca8304da83a4ebf0b70ce7c7cbe9e9070400890002d682dbbba0d69305e681c6b6e5990e8083df9cb52690b5e2cb0704008900000a82c1d5faa9010386e9c6c8a7e4d706cff2819cf0a50fffde9b8e910704008904070600040706006fe6ccd10104b9879dfa829cd709aa8afde6edc3149ec7c795a90704008904070600000000000000000000000084000000000000000003d300
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨29,4,false⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 448 0x58ac2dcbec5f7e88f0debd0f994c6d1912999d992aba8c30180d09cc5decb03bcfda7f88f0eadaaca81070400890005ecbf83daa3e6eef50ff6b9a2cd82988b2fb3f7eff78fb10193ffe6d0fa8903ffffa89ef5070400890007b1f6a4cab3cbf8e71490918f99cdefb93bf4beeede8bbb01bb84d3efc883070400890193cdedad8f0119c3b5eafe818ffb45c2c0f58898e501cef8ca9583bf05868886e0e707040089000008dc89c9b30124aed7c58ef4d0eb57e9c08cadd5ff01ef9793a9e9a105c7fdbcc0f30704008902b399db8101349aa7b1988dc59171a19aef86deb30291c490caffa705e8f897b0f907040089000000000000000000000000000be5a9ececc2ff90fd1cbd95aff7cda2894dc7a1d9d8e5b701e6eef696f3b505d0e0c59eed0704008905eec0ef89012af7a18dc9ddcdf967d7c8dadffa95029aafec92b0eb06c8c6fdb9d107040089108ff8b3f3013dd0f7d2e1f6f2bb0185dafd8895c59102c2f6a4b0dacd06efb9fbcbb30704008900000000000000000185ab97e6950114db81cccfb884b6cf2cf7acd89091b78d6cc286bf8cb3d902a7c49cc9e5e706efdcf8e4c5070400890084000000000000000000000000000003bd00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 466 0x39b9ae0b0e5011aca9fe7f7a2bdb6c139d5938f84f698df018ba29682c182eb02fba3efdba0d908e982ccc597070400890052fdd2d69d95b68901b483c98780aeb703b2e4b2ecd7e309a08bfceee11bc4df97af070400890000005bca9dd9b1bcf5d701c6d7a49d85afc103dfeaf9a6df850a9ae4cfe6df0704008903a9aff68101029cd9ef87abe5f104e9d4a9ac90ef0bd3da91debb07040089079eb3d8930102efd7d7d5d7b08f0683c4caecb9b30d89ebc9b795070400890000000000000000000008b2b0c1c7d501018db1cdf2d194d9b902a8d7a7d395a9a50583d38eb6cccb0c92bcd392a707040089000380d8a4cef1f88b06a79bf0c0e8df0dd7a0a3e7d92185b89cbd07040089000000000000000000000006a7ddb2f1d9d90dd8aeb5ffa721888fc1935a85e3b1028c859f07040089000000018de688b1badeda8d02a9c5b189adcf890585c1f5a7e9b70c96fdb186e30704008900000000000393998f9090acd306ce86c5c1a8c70eabc08bfa9122d0f493955ea8cccf07040089000015a8a7c1a30103dffac7c3cdd0df07ef8fee9cc6c31188f998acc5070400890000000000000009e7818f84e5a514c9bb808a812cd1a2db9f6be68bab0704008900000000000000000000000003cf00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨37,1,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 466 0x1d8e7b98eebb10111d4b2abfee6e3cdb32ad38889d1d1c9ef74939e94e6c09502d9dffac3efcb07040089003790eac6fed7e0cb018592f5a1e4d6a702eacee084eedd08b7b4eba3a307040089000014f8d99be30101b4d2b2abe7bbe303b4a2e1b78adf09a492b4f5a50704008917f7e6edaf0101f6eec7e4a6f1930497c8e7d5a2b50a8db9c0b3a90704008910fef3edbd0102bee9befbd48295059d81849088b10babb491d0af0704008908cdcd9893010391bac4b6b586e705fefba58e95890cc9aee2edb50704008900000000000000000000000000000000000498d4e9c0d8bb0a908bd3aad71bc9e3e8ad528ba09307040089000004070002838ecce8f2e6bb04b292d49bfdad0acdd1a4e0c11cf1b1e6e3070400890000040704070600040706000e96b3c4a48b0103af84c0d086ef870788bbe890f38b0faa9dfbf99d07040089040706000407060003a3e5f682ab0104dc8dd4818a8cdf09828ed0a0d0b112f5dfdefafd0704008904070600040706000000000000000000000000000000000192f2b091b8d689bf02b49e95a2c0aea3059cdbbdaaa7e50ccf81948f9907040089040700000008c0b8f8cdb39f11ebf9cadb8326db81a2855dbee8b9070400890000000000000000000003cf00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 459 0x2ff8c09ef8db0118e297f286e5b9bf9535ddd8db9df6909b0181e2a3c497fbb702e1b4c08bb3cd0704008906a0fbcafac90149dcea8dcbb5b4cb019ff98fb5aca5dd0382a4c29bb3b1089c81b4a9f30704008900000001dbbaa5c7eaf2ed03dc8dd3d4a0a308fdebebed9f18bbbe9ae507040089000003edc5f1afa10101fad3effa90a9d1049fe5d8ece08f0aa1a8a8d8db07040089040706000407060005ccede9cb890102ecfdecd4e5a1d105fdeef2d9e59d0cfdc599b1b3070400890407060004070600109dbdf9f9e90103ffc5dbd58cc3d907d1a3e0e5b8af1082d7cfa6d30704008904070600040706000407040706000407060000000000000000000000000000000000007cb4fcdf9190b7f9028588abc3b6e9e504b6b0bbdc868b0ad7ede795e70704008913dac78ebf0102e0b5cdc0f0caab05e3c09cabe7ff0cc4abefb1b9070400890cbaceccf10103bbe1cf8288e9e106cfe4c2f2e1870df2fae6cd8b070400890407000000000000000000000000000799f0e29681990f8eb895ac8520e4dfe8eb4f97c5c707040089000005bacc85d90104b1b48e9cf8a2c908b0c4fec2dfff11cac9b5c6e3070400890000000004070500040705000000000000000000000003c800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 560 0x7bdfad50130f1b492f7dbb5c976889daba8aeed02c1c4dae5cff707040089000191c29dafe2c3e702dfb88cfd83d307bd8df2a8f10704008900000893d6e7a30103c3d7abfbd4c108c2edc1908507040089088ca1edd90104b4a7acd9b6ad09c8a1a6b2e3070400890df0b7edf701058781c6c7e2e50acdd58bd5c10704008903829bc0c50102ddf9d5cfe2f5e1059cc7fbbae587070400890407070005dc90fa8f0106d3df95da92c30bffc4e883e90704008901c2f3b2ab01079ebacd95b4d50cd8bcd69afd0704008903aee19b8501088686b7dae9bd0d84f8cda6c70704008904070ea4bbffbf010aa3849ae38be10ee3a4a0e0b9070400890be3aed9b5010bfeaadcc8b8f70fe8d8868397070400890782ff8c8d010dc9fad0d18bb3119ac7e2b1bf07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000040704070407060004070600058080a0ea870102bcbb8f85a6b1b3059886c5aacca70ba0d3cee9b107040089040706000407060006fee288d7a70103bbc5f7e5c79eab06cfafd1e0caf50df28beac0910704008904070600040706000407040706000407060003a7baa9e0da9d0102fa899f81e49ca8850596f5f3e087b3ad09ab9086e1baaf07040089040700000dedc5c3d3010b8bd5afa7efed13b9a3dbdcd50704008910efebbedd010caab2efb6bf9513fdb3d1d9ef0704008900000000000000000084000000000000000000000000000000000000000004ad00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩],37,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk7 (.cons blk8 (.nil)))
      400 540 0x5ef0a5b4ab9b0107dbefa6f4d1c7e0d11582af908cd0c0d33ec8c4ebbab78501c3aaa1ebc98d0704008905b4b8998ee7011ad9beebe5a0c7c548db9ae6f5e69f01d8b9979dc3e905a3de9ce8d1070400890000005cae98c398caa901fbc4cdd7d5fb05ece187fefd12a1cb8fc50704008900001aed8ec70122bbaeb4d5b5f2ed5dedf69d86cbf70297b2b0a6ecf10704008902d3bc94fcdf016bcbd494c1b0b502a581e599f3af06e89d92bb990704008900000002cfbf89c7f3bd0791d7ad8da7159fe6a1810704008900000000000000000190f5dee9bf8b010efab3b9a4c99eb8d5248fbb85c2cbb8c962afc6f6c2fbdb02a4e9eaf8d09d07040089002ed8d590d4d5c9dd70e29af0d8c7b102b38e9897d5f3079298b096e50704008900000e8babddb1010198f9ed84fc9ca502f1b2adfdc1d907ee80fd9ccb07040089098784f9db014ce99ba2e797e1cf01a6d589a2a5a4a90392c1b0f9bacd07040089040706000dd4b0c8af01028dfba6a1d0d49b04b6bdbdb3d7af09ccfcd9e9c90704008903bafa89810102d3f8a8adf6fcf10589b880d7dfb70ad2e0c4cafb0704008917beaba2d7010398cee089e9b3ed05e0d4a498f5ef0affacbdc0e107040089168bb1a2a90103e7c3cfcec0d2a106d6ec86aafbe90c8590a8a29307040089000000000000000000000000000000000000000000000003c6c2d2fcdcad08c9daf6a3c117adc193e345c380b5070400890000000000000000049900
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk5 (.cons blk6 (.cons blk9 (.nil))))
      400 447 0x2eae1f3baf50104a5899ac0a5f1abf70bd7ac91dad6eb8d22e3a193fc88b36cc8cec4cb8b02f7cae2dbf707040089040707c9abbbb3011adbfe9df78deaed40c3cbb7b0c88101afde99d897a3048b8fbdcaf5070400890987ecd9810126adf392d8f48393539bfe92eeb8b501c8fdc6b2b1a904a3ad899efb0704008907dda596c5013698d1a1fac4a9d971dbc7f3a8fec501f6da95bdb8ab04d3e8a0c7870704008904070000000000000000000000000000000000000000004990b2a6b9bab701c7949194a4cd04d0ebc7f4f30ebae8e3cb3282eab707040089000000000000638fc6b2c5010ca9b6d2d1c3b6f3b71de1d1a0f7cea8e3518796bebaede101f1a49f9c94af05f1a38d96a70704008911c6b1eed1012cf4dbe5e98082936cbbd8eed4c3cf02a7b2f4deb2b506efa9b4e6ab0704008908f9eca9ab0140bd82e3fefce885018bf0ee95d6dceb02d1e9f6dfe9c70798859fffbd07040089005b8bbab9fcddbed701bf91dfb09adb9b039ed69d82cfcd07e9bcf6b1e107040089000000000000000000000000000193bdcde98482bf02e4979a90fdcb07ca83a3e1f916c7c2a8f746b6d8af07040089000000000000000000000000000003bc00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨29,2,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 432 0x40702ace89f9aad011f8ea187db98baf74b91c3e2a9c2a301ccd0b5eb8ca104e19091afef0704008900000061819795d88dcf01eaa4d4f8809b04fe87a0c1a90eebaab7870704008900001f91d9a3939f010fde90c9fddbf593c12291d1c39bcbdfdf52b98af6ee8deb01e0c4a8d485d907040089002eebb2a0c0d1d9af65cefa85b7cfc901f5b582c2a0ed059caeacfdf70704008900000b94b090c9010191c596b095a7f902bbdfeb8fc68705fac887c4f3070400890dcecc83ab0101bbfcb3afc0d3a7038ab7b391ecab06d7dbfe90fd0704008906d4ec85c50101ecd9a1a888da8503c499aad0af9307b4eff4dd870704008902b4808bb301029cc284f9f0bed10480f7879080eb07d3f6c6f6b5070400890407000000000000000000000000000000000000000001a3efe7efdd0148a8c9e3d9e6aa810197dfd1afd1b58d02c99bb4f08383069b8ad49cff070400890001c4e1dddf89a9c3039cf0dffe86f706ffdef58fa110f3a6b7e5070400890000038e84aad9c50173d2e2b8a08083b301dcf7f5b09ec8cd03cfcdbbc5dfc907ede4e792f70704008904070500008400000000000000000000000003ad00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨29,2,true⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 442 0x18a0a0e2f2d30102d5c69f82fac38a8f07f8da8385e9dfb918e68cc7f99ba155e4d4fcadd507040089000b8295e1c586efe520e5dbc9868ebb66b18883a2d302e298b7b89f07040089000002d7d5a7cb011cac8692c0d88cc73bbcfa8187decb0181849eb283dd0704008901938ec2e8d70161f4f7bba5fa8301cdbacecea1b703bddecfb6e10704008900000000089fcdc9e3011e89b38b81d9f397419f9ec7cfd081019dc983e28dc5070400890407060000000b85c9aab9014e95e69dbecd8d01bce4f9a7e9a1048292f5fa830704008908ead1eddd016aeacdb0acd49d01e7e2f8928eb304afe0baa6ef070400890aa7f695a7010189fe93cec9bcd302a1c5c8d0f8c704f494e0ea910704008906eae2af890101ade1a4d9ec86f902cbfae8c0d48f05b8c987adb30704008909df87fa8f0101d0eeecacf79c9502f8c6849ec38705cfafe9c3e907040089040702e8f1f2d50102a5ac84b1f1e4e503dba5a991d29f06c1b1d4b3f70704008907d39ef7fb0102d6d3dba48196c10490b789d7f5b706d898b6caad0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000003b700
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,2,true⟩,⟨29,2,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk11 (.cons blk12 (.nil)))
      400 459 0x11e889e8b5010296dfdfe49cf9ded706bde1bdeee88591149ebce9dd89b94681d2b6b48d02a18af5af87070400890009ceaac7d9acd69b1cceb1a5e69fdd59a9e4e9c2a502b582dce68909fbfade8b07040089000069bb93bceab10105d9b182f6b3cfd4b70fc2b3e7a4c0aacd2e9982b3ba86f301909c93fea5cb070400890013db95cec9fa89d335d7cdf6d782f1019fe782e1a3df03f2f3ca96d707040089000004ac9699c10147cbcc91f4aeff01c2fc9695c58504c4b092ae9b070400890a8a9bfffb015caad982b993db01deffa1ede0f704dfa6ecc68d07040089048be682c7017e97f1f0a0fe8b0291e1b1d0ea9d059594a0f5f1070400890684e289a50101a2fda3bf8587fd02d5febdf1b2b905e5f8afbdc70704008905b69781eb0101cd9da380fab0bf03888a89c8c1d106b6dcbe859d07040089040705b8bbb39afd0101f6d8b8d3b3edb303bcdec5d7a1f906d1d3989d8f0704008900000407058dc7bfaf0102dabade879df3a304b1acf7fee18107d8a4db94c90704008907a688c1c1010394d983bbe8fdd704f08df5f6bc8907f39bb5acbb0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000003c800
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨23,4,true⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 636 0x2aea3d4c083f7e48706b79d848afd8cfd1392c4c7d99e833be2b9f8e7db01cee2b79487070400890002fde3afb3fdddec99088fddcdae9ffa8b189781e6a4bbad4bbebde7f4f50704008901b6c7cba3df010aa6e0ecc08287ed1c87c0f998c6f753c2ffebddf10284e0e3b49907040089000025f3edc7a28b0104dac4d39d918de5d50baf97a798bcd1c91efb86a3f6b2db5c94fdedf59d07040089000ed6e3a3a1a4eedd23b9b5e687f8b160c59db3f4f3029fb0a7f3e507040089000006cd9cbeb1011589a0d8a288a6e32ddbd68dcc89a56eb4abdd9ad902acd88a93cb0704008905dde3b1b5011de2d096f2b391893ebc88e2b399b50187c3b3c8bafb02c7a7ced39707040089059c9d87af012a9cf4c6a9cca29d50d5e6a6ea9b9b01a9a3a08eaaaf02ef9ef5b2c90704008900000000000000000000000000000000000000000004e1cfd289bf91918f0bc0a5e399abe5db1fa9d3e883d3e95d9fdbdcaec702a38edce4ff0704008908cdd8e6990111aaa89ea8b4eccb29edb88fa0b2a771febc9ed2dd02d3a88ccfa3070400890599e7e0a30118f0d5dadcd39aad35fd8ec6ff9ee30182ae94d4c1df02e38394eea507040089040700239390b6e9abbbef49e0e5cfaef09301a081dcbbafb50382b9a5aca90704008900000000000000000000000000001cfde1bae50108aee9cbe2f182c881129392d1f99eb59f2beaceea91bdab77affce7ee9902e3acc9edd707040089001a8ae68fb0dd95c938cbbf96c2d4f70188d5dc99b4a302f49abcbaa108d3fbb9ef070400890000000d82d1aae7a7c7d9e31ba999f0f487bc973ba393a2c19b81018f93d7cc8cc50385eee6b19f070400890084000000000000000000000000000004f900
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩],23,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk3 (.cons blk4 (.cons blk10 (.cons blk13 (.cons blk14 (.nil))))))))
      400 568 0x9b6f0c78501178fb5d68fc3fdb3d344e9b7cae3e8908501d6eecfefd9fa8d05e7a89b9e8dd117fd95c384c369ead6969707040089000180d5e7f1cbfcbfa902ff82b59fc4b18709abe28a91a3bf20a8da9c929b0185b8cb9db904ccfe978507040089000062fedfac9d0101afad83f7a2a7d1ff0489fd8ed78fe7890cddcba4bbd9f12c85bfa0dfe501b5edb2cdaf0704008900068484dde5d1abe311fa9485abc8b53886dde4fbbd01c1f4d99bc106a0d5bad3070400890000000000000000001f918d83dfb5b95cd6d0bae3b702a1aac68eef07e8f7c28b20a4f1c9018ec1d50704008900000001bae2fed4d8d304abfcfeff850dc7ddd18d2ef4d8d101c1d9c30704008900000000000000000007c091b3a9c916aa8a8fe745dae49f01f193fb07e3d922a50704008900000063819198e5de97028dd288d9a88906a2d3c6c5ab13c9ebeef343dcee970297d1f907040089000003e9d09bd0bd0106d7a3d7c9bebcad8d1299a2c5d38480f33695d1fefa91e901a98ebeb4f78104c98592dd8d07040089040713dd8891cb0129d29ef580849e9364c984cfd9b8870291f2bdce949906afa890d9db0704008902eedbe289013be49593c8f4a9890181d9a7b0fbbb9b02b99ddcd9a2ef06d587b5d2b1070400890000000000000000000000000071f4bf808797cd02b69cc9c49eb3079bbaa2aaa916c2fddbc14df5c7cd07040089000000000000000000000000000f83cc8493df28f6dcd7c179eaabd302fcacdb0aa3df2ab1070400890000000000000000000004b500
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 481 0xcd5bcb2e5bf15f6f8c2db950202a297d1b3dfd0a5e204e0f4dfa3928d8e0aa983e4b29a9418f6b4ce9db00704008902e5dee2a5efd90102d4d1b1fe9793c8e805cae3b8d08f818c0c8ed9f4abd2ae070400890407060015f9fc98a301088b9181899ba0ca0fb9c8cebbd0d020b5d38fd594070400890000000000000000000066ffb3d701a5d4b59d02079fd5f09bcfdd8e0f9acba48fffaa20ff8dd0c5a8070400890407060001b9f0dcf77fcff0fd020a9495848390ecf613b3f2d7f6d9b428dc8e8485c80704008916caa784ed01168383e6c5b0cc2a89cdf9b2a658a4f9cca20704008900000000000000000000000005a6cbb6b4c1810103b0e0d491f4cce7a0078c89e2f5a990a40fb28897d7bcf6070400891bc985eef90113dc8b93c68ec829b0b8fcf9ec59e2cbf0ce07040089040706000407060002fcc2b4b0bac10105efcef4b884ad8b980b9bf6a39cdcafea17c58b88eed0b6070400891af6e2d1d9011bd1cbe9ac8fe034e6b1aad8826ee5c3ecae070400890407060004070600000000000000000000005bc198cf71e68bc5020ceceac59dba80fe18c6aef193fc8c33c1e8d6ae800704008910e6c8aab5011beeab8ee8f3e4359da6b787ae6fd8e1b6ca07040089000000000000040705000407050000000000000003de00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨41,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 477 0x386e1c3cead01018fc5cf86b29fdc9702b7b5b496c5fb8105f08d87d5ecc51080a3c8d19f070400890003aba4918898b4d1079efe8fa9d18f11bee0f2a5db2fd18593e90704008900000ccaf8b3c3e50103e8849092b5b1e508a2e488fede8b13fd87b58de7070400890407060004070600129a82afa8ed0105c6d0e3a5e7b1e50bd394c1d5d0c119a387cfc6df0704008904070600040706000ae2b4fdc6cd0107e3fecdccabb4cd0eeee4c097c9ab1f98ddb0d2ff07040089040706000407060035deaf9f9be10104cdeebfcbd2a8a6af08a7b596d9bfd59d0fefcce0edec9b07040089040700003fd4f2f2e90114a3e48ed7d0c724c7dc93a1c545ecae91d3070400890000000000000000000000000000000000000001f29e8bdfcefeafed03fca5fba2ef97e908cedfb0a8f7d714e79df2a4830704008931afa1f9fb0105ae95b7c1898cf70b9fe9e9fe86bb18b3d8c9ddad070400892599b483b50106e081fda383c3b50cf2d482b7baa31b87d689a6d7070400890407000000000000000000000000000e82f4d898b88d1db6afce85893feb8eabb7019a9680e30704008900002da7eca1cf01089ef79cd194cafd0fdfb28cd6a3bb218582a797cf47d6e8e6a90704008904070500040705000000000000000000000003da00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk16 (.cons blk17 (.nil)))
      400 527 0x485f39488b5010182adc5c2b2aec9cf029ae792bdccdca905ab80acd192cd0ec48bebf897070400890001b894fbc8fcb2d1bd0382b8cad1e3b9f906c6b0ff9bdc870fe8e380c2f307040089040700000000000000000000000383a9ae8bc389c706c8a5d4e78d910fedb1f3ba952b96ecd5cf0180c481f90704008900000000001dba97a0a2f73ff3b0a3a1019aa9fbe503a4a5ff09e38907040089000002d1fd8280ab0101dea1dad6fae788e603d2b1dfed83e4e207f3e9e1a78ed0138bd3f9befc070400890000000001fbf3dcda970fbe8897f0dd0201f395c5ff97bfe7ca03fea0cfdcdba39608d2ff97a28bac14f1bf9dcfe8070400890496c3eef50105b09cbde6a091cc0ba491e6b2f1c018bd8689c58a070400890ca6efde9b0106e2ccb9f2dad9f20cf7cbafc885881b9282f0b2ac07040089000000000000000000000eecabb89bef17e196d9e1a5020384edbac8bfa3939c05e6f1cbcbb9eb960c96eca0db96d21ab5f3c4e6a0070400890407050000000000000000000000148ddce2890105f0f5dfd4f8ebf80cabf2f0cdc2dc1ae3c9c09d9e070400890baa8ecac70107b488a5d587d1e60e939d9c8283841dd8ce8ccfd80704008900840000000000000000040705000407050017b1e6eedf0109afb2be88ded2ee11f3b0d881b4dc25c8929db39007040089000000000407050004070500000000000000000000000000000000000000048c00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨37,2,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x40704968699a8ef01b28288b8a50256fa9ce8fcda83d801bcd2f6f7a288d203c7cd8ea9d9b609d8e58987a00704008901e5bbc2c6eb017aecddd3efb88ea60281e494a1a6d8a204afa0f1b0b1900ac6d4a0a7bc0704008904070000000000000000000000000000040704000005d4ebc884e8890dd6c7b2e7ad259fbcffb76eefc7b107050089040704070000040704070600040706000390ade2f88f0104c5fee2c6d9c9f609c59cf2bc9cb214d9b896dbc0070400890407060004070600069ff7f9e9af0106afd9e897ff979e0c96adbfb3c8ec19c5fef8b9e007040089040706000407060004a8ae86a3a98b0103e38bdecba3f1b09006e6f6c1fb8cb4ee0cffedf0d2aadc0704008904070000040710bc87e2850112d09399e998d220d4b6daeeda0704008907efa8decb0114dadbf9b5db9a21c6eaed9e9c07040089000000000000000000000000040700000000000000000000000000000000000000000407040705000407050002ca87d6bf0106ff9df289eaf3ce0daea68092e4fc1c84e8f5e8b00704008904072a88a7f7e90108b48b82caa8fada0f93fe9df293d41cfa9f81d9fe070400890000000000000000040705000407050000000000000000000000000000000407040003cd00
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 583 0x4070004c4b6c6adebb09009c1f8e1a3aad414d2a8d9c68631edb99e9a07040089000069cacdc10105a98890ffcff1c20b958efbe683ee189cbac0d2b407040089040706001ed4b493e6a10107bac997f7b1b08a0e9fd4b5aecb901df2d980e1d407040089040706000407060004076ae1a9b1010c92bb8ba1e8f7e215a5d0e7f594ea26b1e89cd8c40704008919d4dfa4d3011798aed9cee1d828d4e6f6c7b049a7a7c3ce0704008900003d91b589010f92ee9bd9ccf98218c5b987cedfb42b84a4f6c7ac070400890407060000000000000000000000000000000000000000000021ccefaae3f046c0e3a9b40198fb96a602f1b5ba0704008900001cf5ceaef3a90103b1b3ade2dffbd99806bbfee2f487c9ea0dc9b68aa5f2b61db9a9b2c58c0704008971f0da890109b7d7bca8f6b9f212839bd2e1a58825e9afc2d2ac07040089040706000407040706000407060001aade8299010faeceefa584b68a1af8a88ce480d230c8d6dbc69c070400895dd0b4e38b011dabb3af9ded9033b8e88cd7a85cdf9b9c9607040089000000000000000000000000040705000407050017a6be92d8e901069dd18f9aa3be8acc0b9dfeb4d3b6fad215bb99cfc9b5a82d84cef8e7cc07040089000dc2bae5efd5f6ee18afd9e2f6b2a02ec883b1c3c261daa4bdee0704008900000407040706000407060001c885fcf90112fb99c9c98fe4ea219ff4ddf7b9b23bf8d0d2e7bc07040089008400000000000000000000003fcbe3fbeca672d2c4b9a801db82f79a03cbcba60704008900000000000000000000000004c400
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 452 0x13a3e7b584be9b0108a8bea9a483e5bba00ecabfd8958bf4b81aa4fa83f3c686070400892d8b9490c891010ff1d2decc8f86c21bedeca0cdadca329cc8c999e4070400890000040700003eacc5e901218d8a98a7acd43a85b397aacc070400890407070001a9daedc90125ebb6f385a4ca3da7caaf86ec0704008961afa3bcdf014484fccbfb920704008947c1b1facb0147b2e8acc8d6070400894cc7cdefb9014cb7c9fdbcfc070400890000000000000000000000000000018ccfa1b9012ebadb8885b6de47d2eac0eafc0704008974bbadd297014ba087dae0987486a1bd9a0704008900000000000000000000000000000ea7d9acea90eb010bd2fee38c8ec582c812efe48bbfafee8e218bf290d388b60704008957a8bfc5fb0125edf4e8b3c9d83dabcdbcccfe6bc799b0a60704008904070600040706000799c0a9a0bfab010ee4f7c8bd9ba6c7ca16e79cd0f789dbe024f9f0e99a85f60704008907cacc8ecfc30119f78efed684869227fed1dc8390f840e5bede81de0704008900000407000001a2f186930132bf9e819aebb44defb2f3fe8e070400892795f8e5dd0151e4d7b9a9e27e90bceae8070400890000000000000000000000000000000003c100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk21 (.nil))
      400 698 0x40703a0d5e4df0109beada480af9814cac3eed392070400890ab7f182d1010af0abaadfaaa016e9d0b88fa407040089040702c9cdb4f9010ea8f6a09181b219e8b6c4dfbc0704008904c1b1fafd010fc9db9be7afb01ba7e9cb87c8070400891ba9c78cd30111a8d2b5e38d881c87c38e9bce070400891381fd93e50113d385d5edfbca1ea6cfd7d7e00704008926eef0a4c901168df7f3adfb841fe682ddffec0704008907bcb4fba30119e5f0ccf4c49e22858fa7bbfe0704008923e5e4f38b011d9c8bd28dd7c22583f5b48c960704008929d8c3d9cf011f8095c78091dc26c3a8bab4a20704008906bab59c9d0120eaa2d3fbc49a27a381fdc8a807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000040706000407060009cbb6e2d78efb0102a3ebdeba91eecaf004e4b1e7e2f59cb40ab0c9ad88bfa607040089279ce5bdb9010de1dec1fed7981cf0e1cdcefc070400890fb4a3acdf010fceb3aea9b1901de9ebd6cb920704008931baed88a101128f98bdfaaeda20d589f1bfd40704008901e6b1a5c50113dad08ffaffa822c79e83b880070400893bf8d3cb8b0115f4d8dfd4a1c023c0a88cb4960704008904e3f6faed0118ee9ecbbfb9b226abc6a7a8d807040089309a98e0f1011bfcd3f1e884dc289ddab9a184070400890bfbbcfadb0120d1e3b7e4b3e62b88f8d495c607040089000000000000000000000000000000000000000000000000000000000407060004070600049ec1e497cfbb0103faf38f87b0b6fde807c8b3e7a38e98da0ff087febd8ae60704008919d3f1fbc30112d1e5efd5fbb023cdf88ed3f24adc99b5de0704008904070600040706000c81a5c4f7a29b0105a1afafac87b1ec8209bdfba1898f8fec128f9b9eda82860704008904070407060004070600000000000000000000000000000005b700
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0xbdfcd9ecf0107a285a4b18ac80fe1dbde8fa20704008911c7f39ee10108aaaf918dd4d011bdd082a9940704008910fe99b6f70109b9d09699b9881286f6e3dcba0704008906dec0a1c3010895e1c4b9cbefaa0aada99ddbffde0704008909d8fdd08689010fccfebda0baf013e2eb87f6ac070400890000000007daecf4cd010bf6fda2cf87e014f5b8cadcf8070400891c8cd7ad83010da1dcec9e8ab815bedfac909e0704008912e9e5aab5010f86a49d8bb0da179ad3d0aa90070400890edfe6cfd90110f7bc86a6d8f418ada19390dc070400891cfb89e5d30113e0f99ef7aeee1a8995b7aace0704008919e68eeabb0116b0cca08acdd21caeb0bcf7e607040089069582c1bf0117dfa5b1e584cc1dc0fdffdeb20704008923fceba9ed011992ccdd99efaa1e8aa4e191d807040089219ce5f9d1011acbcda8cdc1d01f9cf2a3f8a40704008924e0c79be7011c899c8ddbc7da1fe69985abca07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨41,2,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk23 (.nil))
      400 490 0x1bcd86b30150caed81bcd79ecc01c2cfabbff7fe88049283d387ffee070400890001efeff3aeb1f0fe04c3a8e8dcdbb20ca9dc8ceee40704008900000d9fc6e1950105e8b3eafdd2940e85e7b9f5b0070400890000000000000798acda8da90102e6a0f2baa4cfd206899e92ac81a00ed58cb5fb8c07040089040706000407060001e9a2aef7d1010489d88a8ddc87d208c6d8a5ffb4be12c6f5e5faa407040089040706000407060065c7acb10105db99fac39bdd9a0af4f6aeeda7c016f3a09f95c40704008904070600040704070600040706000191a1c2d1d9ab0104efa3eed1bfde9db008c4effdce8385c80fb2a0b5b0dbf607040089040700001c94a6cbe50112a48a9fce9588208793dc9fe007040089288fcf88eb0114a9ddc4c199a020f7bb9990b6070400891ff6cab38d011787f896dcf2d223c8b1cfe2b80704008935becade910119f9c1b39099bc25a980c9c3e4070400890000000000000000000000000000000002f48fb8c899010bcd99c7feeb979212e6b391e7b7a420fbb8ada09c0704008904070600040706005cfff3f9010df7d79e8ad2abb815bedeb7d2dcfa22e8f28fd0bc0704008925d4a4b0810118b6ad86cee39025d5aeac90c23d83e9eff4070400890000000000000000000000000000000000000000000000000000000003e700
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk20 (.cons blk22 (.cons blk24 (.nil))))
      400 430 0x407099ddbf884b90145e2e290f18cc3a401a8c0d2b7a2868003caf491c28af60ad686ae97fc0704008900000001d9e9b2f2b4acbc048e889aa7d0b80b98d7dadbbe21a8deb1d407040089000000000010c8b0c080ac2880f590e86cfaa98e02c4aac40704008900000d89a4e982a90173c5aaf992f7a6e401fad5aba38498b604ddb18f93b38a0cf0da98f68c070400891da5a4d18d0102e7acadb1f3c1c6068bccd9e5e0bc0edae790b4b8070400891d82e6b9b70103d08fcdd2cae2dc07cdf2cae5f99010c0eddf81fa0704008920f4e4c4f90104c8b8ad9cd7d3e208dcc5b9def5d812a6f4adcfbc070400891ac582f99f0105bec1f3c5f5e0be09f2c0dcf6ebd012f3cbf2bed2070400892199ccfbe10106c699f3f9efac920bbddce28de69a14d9d2c18c94070400890882b797850107dad0ecb2c8f38e0cbecbf3d6e5e815f381caeac0070400890df0f2f1cb010980bcf8b9a9e4aa0df1a880d8b48016bfd98fd9d60704008900000000000000000000000000000000000000000000000000000007ffe4f5f5ebec11ad8ceca6ce29f495aec27290e5d40704008900000000000000000000000003ab00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,3,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 569 0xde9e8ab9da301149bf0bb8bc1dbf0862beeb0ddbdee83fc69f7a194beb9f802a0bfac81a9fe07040089003c97a0ba9ce6d7ac0182c892abf0b18e02bba9b3c5df8206dae0b59d940704008900000af9e4efa50101bafadee1bd9b9e0395cdc4f482c407d3c9e0b0a00704008914b3ee92ff0101f1bcadbcc0c6e403fad8f09a9eb808cba2b8ecf20704008909e5a688b10102b08989d698a99a04c4f4d7a0ebc009c2fb91a9c4070400891289af8ca70102edc0aba09ce5d60592f7cc9684f809eaee84938a070400890fc1f2c0d90103b48ccde0c48cca05fcd59db0a3920ae2c6dccfdc07040089079ff8eddd010481a9b3ddf385a606bfdbb1e5f4d00bb2acc2a2e8070400890584f0c5f30104d7cdfba2ffaaa2079cd9b1e2d8a80bda9fb58cae0704008900000000000000000000000000000000000000000000000000000196e6ffcbf9015cf5d88de0bdf9a601c2fd9fd9db9fa203a780c4e3969007fdcc9598bc070400890001fce988ecdccdb00492c198eed0f408fef7df94e615dbcf89fa07040089000036dfd5d7a1010194ccba899eb39dc0029bf1cad2cd97a204d3d9adb5dcce0a8caeaa90d407040089040705005c97b9f8810101dcd7efcf8caee2f4038deddeee92d7ea05f88afbf4e8b00cbaf7c587f4070400890003debeede1b7eae606ded0efac86e80cf081d4dbda1b829089e6070400890000000299fca8cb87d0faa003eeb594a8b7bbb806fbabc6f0c7860da6edfa84e407040089040705000000000000000000000000000000000004b600
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.cons blk26 (.nil)))
      400 459 0x4070006918fd690efa6a9a610da9aabf7bcddb031dcf291d4e1aa019b9ef0e98bd207040089040705000487bfe4af011e97f7abf9f0cc9a48f3e1b7b7a0de01c6c6949f90f804cf83b9a4820704008905cbb9ebd5012babaceb96a29ba85e82f6fc84f5c201e389bedbeee604eab58a8ff0070400890a92feb9e9013d9dbbae8ea8f1d60180bde9d6a29f920296df8a91f7e005a198abe7cc0704008904070073f1a0e69db5ade001d0f5d2c8c3ba9e038f90c284e9ec06c5c290eee0070400890000000000000000000000000000000000000000000000000407000ce6faaff8a987cffc1ef69df1aed4d5f8549befacc8cdfe01fad8f590c994070400893ae4dced890127fccbada3c089d460c585d7cebef00286f59d8cc886068ed1869fac070400890000007cd2a28ab1ebec02ad8387b8bea806b3e7d2f3ce1388aeca84070400890000000000000000000000000002d5a48cada9aa07a1b9ba93ec15ceddd0de43bdcce601e9b9aa07040089000006b8d88589e9012480a0a0bba0bc9862869183fdfbde02a3eec4c7b2b4078f97c3a6cc07040089040705000003aeecd0f693a00995b082c1d61ba4eb9c9c5598bbf4070400890407050004070500000000000000000003c800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 529 0x7bf0a5faf6aff8950283f89da5ceb6b104b3f7e8e2faaf0ad1faddd1fb0704008906ae9fd7d30102dedfb882ab9dcf05dffee8fab4f30cbcdcf2f1d50704008915dcad8ddd0103b9d6aef1aeb39d06cbe5fa86b69b0deacbb8e1af07040089040704070f85fcb8d90105e9d08ca6c4bad909b88d8f88fbeb10c6a8c4c0e3070400890584cae5f70106e6faf2b8baf4c50abf95b6d3fea31180a2dbe6810704008900000000000000000000000000000000000000000000000795f594bbceb50f868f8389d120d2d9808f4eebf8db0704008900000bb3adbba50104aee684e1abfda508abc6e0fceaf311c08e9783e70704008903b6b5879301059fd8ab8195d6f109baf7cbde86cb1289b6cfddd507040089040714ae8ce0c10107afaaeddfe286810bf8b8bd94d7c314f880eb9efb07040089000000000000000000000000000004070500040705000002f1aaf8edc6cffd870599ec88e0c5d18509f887e2efec9314ed9effde87070400892bb0db99a70106a1a1c6ec9faad10ba4c3d9eeb4eb15c7d99cb2b52d9eebbdd1070400890000000dc9a5d2ecce8f18bc82fc8fbd2edfc8c4fb628bd78f07040089000003f7f1fbe6a30103e7f2f4c0c6c98dd906d7befbcfefbbe10c86a5e68acadb1782bcdfd785070400890007ffe3aac2e9cbc50e838ece88baed19a4a1c6b6ef30a6daebe10704008900000407000000000000000000000000000000000000048e00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨43,1,true⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 440 0xbc1e885e9b50103fd8f8189abd6f507ccd29593e0e30ff8fa86cf9707040089040706000407060002e7baad8de3e90102adc2f5eb9d868fc7049fcbc9cfddeac5088ec092b194d3070400890407000004071ccaaeb8c7010bcfddeaadade914b0d0ae9af10704008913dd8a98a9010cf68ae9dfffb114f884ca90930704008913d0a4ebff010ed4dfc6afcfa716cea19deff9070400891ffee8f2eb0110bfdbdccbf8c517dd89d5dabd070400890ab1dba69901139ff085b5998319b3a6a9baa3070400891e83f9d2d10115e6ee86e991cf1bd0f7998fab070400890000000000000000000000000000000000000000000000000000000004070dcfa3d3a4bd01088a8eeedeffa88d0d8bc3eac2b5f716f9f597da8f0704008904070600040706000ae3c0a29eadb50105c4a6bbada5cfe0c308c4a8e7efbed2ed0de9ead0e6ef97070400890407000016feeaafab0111b9e98887f3f31af4f6ec85fd0704008922cbd6cd870113d1bec1bda4991c9ef3e5aeb10704008900000000000000000000040700002abecdd9d101159aaff3f5fa831ebfe8ed98ab0704008900000000000000000000000000000000000000000000000003b500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk28 (.cons blk29 (.nil)))
      400 581 0x28bff4a5c2ef010ef28083fcb5abc7e123fb95e7e4839ea561f8a5ceb18bbf02a3c5abbfd3c9070400890407000014bc8e929d01019899d0e29ab6f102efc9fd82f4f507e9888dd6ef0704008903f0fb91d10101d080f3e7e9efc103c3a2c0d6b3df08c1edf391eb0704008916e08dc3c301028cd4e2a08baeff04b3e084dcc1e309c786cbaaa5070400890bafbbd1ed0102d2a8bad799c6ed0586aaf3f6ea8b0acc9fa3c2df07040089040702c5f692958b010396d5c5f4fdb4d905dd9381d2f2a30af8d296a09d070400890000040714a18e83a90104bb938bf4a1cee9079db3ffecfddb0cd6d0d3f3d307040089029797a8a701059b948cf9acc7950884ef98cc8d930d8383c6d191070400890fa1d8bbf10106abd4b5e6fa95c5098faaa7febfbd0e889c9ee9cb0704008900000000000000000000000000000000000000000000000000000000000000000003c4c492b7c79908c4f4a2edfd17a0b79ae7459c89c107040089000049e3999c80ff0118d4aea18988ecb4a135bfd9c19ec2f5ff018199ebbfaf938b02dfef9ccac4b90704008908a890d3e3950149b3d6afecc9baef019f9feb8eeddc890380ccf1e58bad0897b6959bb70704008900000001dabfe6aab6e4d903da83f3d9f0a708f8ea848e9318adeaa6b107040089000006b6cdc99e8d0101f9b8ba8fdee6cd049d94c1acffc30a9af9feb7bf0704008904070600040706000681d5ddb7d50102eb9e8dc790c6cd05fa99b3c3b5c90cf5cad1b4f707040089040706000407060000000000000000000000000000000000000004c200
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],79,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 455 0x7a381b1cefcff0105e4e1bca3d1d4d79f08a9aed9c8e9f8a70ceafcb9f882f907040089040700001e9df29385010fc889e08493bf16b1818a8ec70704008903acb0f6b7011294a6e5a7baa117fb8fc7d5810704008906d184ccff0114c8e596fc9e951a88cdc4b2f90704008917919fb4b30115e9ace9dce9f71b8facc2e1f5070400890aa2f1938901178e92f5d0c2cd1bd2dc81f9b30704008917b9f0bc9d0118b8979fa2b58b1cd9bb80a8af070400890f8caba2bb0119e6ba8287b4bd1d9ceabfbfed07040089000000000000000000000000000000000000000000000000000004070407060004070600199bc896ada1010fdea8b497de929f13f8e5f3c7f3bb1aa8d1d7eadb07040089040706000407060006f58cf69bd0f1010f81d8a69ab08898cd12d48fa4a5dfe2af17d2c3c3c5b18b07040089040700000dcca6a5dd011ad5d3dcd5a48d21929affcaef070400890bd88bc5a7011c9f85d1b6a19721e4c4f9aa910704008909d5ce97d3011deeea94d595b9238998ece8d507040089000000000000000000000000209cafe6bcf90116de91f8f5a8f8af1b99a582a5bbd921e6a1c9d7c3070400890407060000000000000000000000000000000000000003c400
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk31 (.nil))
      400 426 0x99cf2f1c1b90102f5d8d4d2fedca905c9f5e6bf839f0bda87fceb830704008904070600040706000407040706000407060004070be5e1bacbe10105f78ae68397f2e109cdf4aa95aee310ecc6dbbc9b07040089040706000407060005bcccacabbdb9010487f6c2d9adb1ffff06a1e890bfe3a6c10a939284868f83070400890407000003c4cca6a7010ce7acdbdaa9ef13e093ce9991070400891df8808bb3010eb4cea08bc7bd14dcf6a5c2f507040089078bb4d0b10110e89fe8d9deab16988aa8c1cb07040089089ee4bcc9010eb7efa0a8f0e2b712a5eda7d8c7f30704008916bcf9ead3a9011385f3efe3dcd71891cfd795930704008900001bb9d2a3d501149acac3b4d6c5198eb2aebef70704008905e8ad8a8f0115b397acaecddf19cce3da93e90704008914a8adadd10112f5ea8cba83ddd7169bfde28084ab07040089040707001ff1c4838d0117f280d99daeef1b87f7dd92bf0704008906938cdc99011be8d5da87ecd11c84dab4bca307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x9d98bdbe30110d9c4d6ba8baf10eaaf85bfc5070400890aefcd8acd0113a99ae79aea8912f0c98bf6ff070400890db8c1bb910114ead5d0a7aef313bbbea086eb070400890e9edd99db01168bd0b88ba48b14abedfe9ecd070400890e84c09df9011882d49c94f2f714d1a8c8a6c30704008904f78381a7011a88efb0929d8b168ccdbace91070400890c84faf7c5011bbbb3edddcdf316b28884d687070400890e8fbaf08f011dd0ed82f1f4a717a2b7e2ede9070400890cc6cdecb1011fc0c585eeacd11892e7c185cb0704008905f0b0c1950121b6d69f8e83b318dddcd595b7070400890dd8e58adf0123e89babe8a2a719ce8cb3ad99070400890b9be8fb810125baab84e6caaf1abebc91c4fb0704008901ed9be6c70127fb8e92d7e5c31ae3f6dbccf1070400890d8083918d012acb88d0bcdbff1c9f9bcdf4bf070400890accf095f3012bf5d8d2f2c6e11cc4d697fcb5070400890799e99397012da39e91c790cb1d8fcbac8ca10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk32 (.cons blk33 (.nil)))
      400 414 0x19cb8adc3bfcb015faad286cdd8a9af019abbaf898aebb5028eebcda39bdd070400890407000000000f94ffb3b501068c86a190b1bf0ad7e0f299970704008906f88b9b9b0106e3a3fa98bad70afd9bbca18d0704008909c4f9e7dd0107d887e292f3e90bedcb9ab8ef070400890cafa4e3bb0105ce9ba1b7e5f5f50888f7dfc696ed0704008904070700019ab6f8eb010a8bfcf9d592dd0da8f08ce0bd0704008912f7f2b493010bb7bdabe995a10ebedab58095070400890cddb48bb7010c90df83ebf5cb0f89cfc99081070400890bc7d6d2d5010cecadbe8585b90faf8a9397f70704008905e6a6e8d9010dcaf1b4bcf4af0ff9ffa7a7e30704008903b6c6889f010eabe28d8b92e9109fb9f1afd90704008900000000000000000000000000000000000000000000000000000000000000000000000000000000040706d29289f9f10101b789caf5e787a1038d96fbbebeff07bf9cf2d88b07040089040706000407060006f38de7d6d901028acdbcd9a8ffa104afb7c6daf3ad09bdd7fd99e3070400890407060004070600000000000000000000000000039b00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk30 (.cons blk34 (.nil)))
      400 660 0x40705d5eafb89010aef9e81f0c4889120adacd8f8d3bf65818bc4c0b702ddb7d4f0b3070400890004dc98a48b98acdf9d0cedb9fae5a4adc726a28be4cba1e177bbcdb0d589070400890407050007879be4bf01179dc4b499a2d6d1388daeefc98dd50198e5e1d8da8f03c6eabacfb90704008908c9e184850121ad86ee84baeabf48add6bce990f901aedfe8ffc8dd03dbf4cefc8707040089088b9fed99012f8fc1a4f0b6a1cd62f0a4a3b5acc901d6c1d9c6a9f7048688f7d5a3070400890407005997c6eaa6b7cff701a0e493c39fb79502b395a79b9bc30584c5f1e0f70704008902b0afb0c2e3016e9c8284c5e8aa9901c1a1abf2f6f4a102dcb4f3998e9b0599d0868dc50704008900000000000000000000000000000000000000000000000000000000002cedced9a299bd0185c3a8e383c303a0eea1d19b0ba28edfc72ec2c58d0704008900000892db99a6cf010381e8d497b8a4afbb08fcbdbf87a1cbbd1c81bffd87888560f3f28ac8e9070400890182868ec7d1010cb986b3a785819925868d8ce8a6d773d4ceaea08f03908ffaaaab0704008900000033b1a7e8c687fb0198fafcbd94fd03ddc4ccb5c50cf48288a90704008900001d9cb9b4e4f9a10105b4b1c8eac78791fd108d87d2ece8ad8332a2c3cabadedb070400890040de888dbbd3b501c0d9bee9c9ab04d9ccbae2c307040089040706000407060003d9a3f3ea810102a68380e9a4819703c5b7c3cabac905ded6dda5fb07040089040706000407060000000000000000000000000001abbeca98ffff0107d7bca398d398a4cd14f6b1e2c8ca86973ea4f0b7a2bbd101c2baf7fddbf907040089005bf9c7a0e1f58501fab5a1b0b0df05e9b6ade3a9129796fc9107040089040705000407050000000000000000000000059100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 449 0x8eedfeec4cb0102b8fc88cac2adb2d104a4e2a7cca7999907ddaa82f0a9e30ee287d7d2dd07040089000590dbdab3b3a19d08ffc0aea5c385109bf9b8b5971efdfef79907040089000005ca94f0bfecd9010385a989b28bb3a0d105aad2c588f6979909ced7c183bbe307040089040700000887bf9fd7010bb5c0fbbbe5d91482d2acd3e1070400892486acbf99010cd8f6e6b9c0a114c8e5e0a9a30704008904070682f689bb01109ac09acd83f517a7c6e2d4ed0704008902e39a9f890112f4badf9de09318fa80fdd5b307040089018799acc10115b5d8829eaa9f1b92ceccabbb07040089118eb0d38d0116dcf0bccad1bd1c9ef5b3d6bf070400890000000000000000000000000000000000000000000000000000000003c385fca79301079fdaffe6a3e2b70bdf9099cccdad14cbcfa0ce9507040089040706000407060004dc888bae829b0104fbb5f8f1e29c9ba107d3f6d4d2f5c5d70cb3ddb6c2a68d0704008904070000040719b4eda2e90111cedc8efdf2eb19aadf8bbdd3070400891f9af1be830114c6dcf5abd5c51b8fbccbd5a50704008900840000000000000000000000000000040700840000000000000000000000000000000003be00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk36 (.nil))
      400 520 0x1ecf4ecb7c0d3e2ef03ab8e92e7d5f4dd06affcbaee96db0db09a92cbef0704008909ece7b2db010493ccb5b7bfca8907beafd08dc1f30ea6f5dde88d0704008901a2a9eee50104faa4bcfcfaddcd08d895f096dcb50fd58597e0e70704008919fea4b6990105eaceb8e3e08e9909b9d9eaca90ab10c98fbeb1a30704008912cfe5fcf70106e88ef89d98ca850ac0f9deb6a2e3118394d1d9c10704008904070a95819db5010a9592f5fcc892af0db4fda0fa92cf13a5aeb2a2d707040089000000000000000000000000000000000000000000000008dab4849dacb70fd98989b6d51dfe9ce6833ef5fdb707040089000001fff9c7cab50103e7b9f6cea08bbdc70695e5fac19bd89d0ae8ecd1c6c28513c0d0bcbe9707040089040700000bfe9dcaf2ed0107f7f6d4cdbcecbd0cee87c6d3b3c716c69ee3aadf0704008904070600040706000db3ebc3f38ae50105b7ebf1be8fcb9fd308b18dda98eeb39d0dcadaa0dc90e70704008904070000040727baa4c4970113a59addc5e2891bdf9cb09fa10704008902f0abecfd0116c0fd88c499af1dd9d9e8f9cf070400890000000000000000000000000000040700000000000000000000000029aeb7a48f0109e7b2d293c7b2cd0f908489bec5fb18c0eea687a907040089040700000000000004070500040705000407000004070000000000000000000000000000000000000000048500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk37 (.nil))
      400 619 0x4fba95fac28594ed01a6dcd885a3e0e902e9dab8bfc2d706e9c78da3830704008908c4d19ffb0101e0f0d3be93c3f703d7f0cabb89bb07ffdec6b6ad0704008906d7d0d0b501029b98a7f9cad8b5049d82c0ee81a308efa0c4f9d707040089040701c796bfbd01039695cda0b2d4a505c897ed93fdcd0a83f8c2fe8f0704008909d28a81d10103de8d8f99df9fd10686d2e9d29bf30acea4c280ab070400890489fae6bf0104aebcbcadf7f89d06dda18eb7b5eb0af3bac1c1b90704008904070ac9f9c5cd0106c19cb084e1e09708cbc193ebf2b70cada8bf86ff0704008905c2a7a0cf0107f49fe1fbacffa50a82ecd8d5adc90d9ceabdcaa9070400890986c4afd7010991a2ccf395dd8f0bad89b985979d0eb1c2bbcee10704008900000000000000000000000000000000000000000000000000000000000000000000000000000004cce0b5a79d8d09d3b5aace8914f89cf6b732c8ffe30704008900001689e7a8bd0102e6a6ece3c1aafd05acc2ca8ac3bb0b9cafb0b7cf0704008915ad9498bb0103aed988c68be9a90688bbcec188d30bcbb2ebfaad070400890ad3b4f4c5010481f2d7d6eaebed078589fbf6f8d50cd8bd9ec2c70704008910fba2e5f90104dcf3f9a7c28db907d48cf0a68d8b0db6c495c8830704008913c2fdb4d70105c2cbc6c4d6bea508c1d79b85d5c30de5c7d18ae107040089040703a3bfced501089e99bfeaf9aa8f0aef8deda7c2af0fd0d8fad8b70704008901b3bef9a7010a80d9c5b6e6a2ed0cd788a5a5e1f110dde3ada0d107040089000000000000000000000000000000000000000000000000000000000407050004070500000000000000000004e800
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨43,1,true⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 537 0x3b8c690d393cd0103c6948f8cda8f8e8b05bcb1c4818afd8508eee6f7f4e5ff070400890407000004070dc9c4a98f010ccba0a3a6a591128da79d98e9070400890eb69adcad010a9bbfeaf1e1faff0dbdadfbf2bf9f07040089040707001aa4d3aafd0110d1bf96c2a683158ae1e7a7cf0704008915f78581990111d3aebaccf1f915f7e0a187a30704008915c0c4a59b0112d8d4a8e2cceb16ae9fbdf78d070400890bc9a9f4d70113e298bef4f5d5179b9df7d6e10704008917d2ffe7b10114ef939f92adbb17d1dd94c6cb07040089018aae8dad0118a69cf2d7fed518bedbcea69f070400890000000000000000000000000000000000000000000000000000000000000000000004070407040706000407060017b0fde1ebd5010ddfc29acf9383ab11b5f1878fb2d716fec3afd4f70704008904070600040706000bbea58b8991e5010d8ece88c8fdb895e110a68586f684a2fb14d3d8e482c9e707040089040700001c9c9f8ac10117a5e8c3ba83a11cf9c7bed9bb070400890692dcca930118d5ddc5feb8c31dc1bcbbe695070400891ad1d7faaf011a8b9ddbfdd69d1ed1a6b5ffc90704008900000000000000000000000006fb84a6f78d0113ee83e6a3f3f4fb17e0f7b1b0f7bd1dc382fbc0bf070400890407060004070600040723c0daa6d9011bd5bf839feeaf20bee8c5c9e307040089000000000000000000000000000000000000000000000000000000000000049600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨43,1,true⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk39 (.nil))
      400 415 0x48fa1acc5cc9f010296a0de94f5c0ebdb03e7f3a1cd80f1d306efcc98c2dbd907040089040700000283b1d0b1010894aee1b5a7930ea79bd1b1cb0704008912eaaeeddf0109899384ba998b0ed9adb69a990704008904071384a79aad010bcab8b697f6d710d486aea59f07040089199eefdeef010dc1d7a1a48aa911eabbdcdf890704008907a6a0a1f7010fa7a1a2b19cfd13b382f081c1070400890781a0a0cb01109edff8b1cdcf1497a6b9d2dd0704008915c7ee8ed1011199b281bbd1f514c9b89ebbab0704008914ffaea585011297f797d2ddc315addbe88cc70704008914aff8bf93011399cfe0f3bce515dfedccf59507040089109ff9c5870116adcd85aff0c316c49196c6b107040089158fbed5e90119eef781abc18519a38dd8a2d30704008918cb89e4dd011bf1f3dda588971a87b1a1f3ef070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd494d3ea950105978881b0d8c4a508b2aa92b89adf0edbe0d8b8b7070400890407060004070600000000000000039c00
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0x3ed9b9ae10108ded2e4eedad9c706bbd5d5dd819b070400892fe0e8ece30110d89692d993a90cacc2d9a6c5070400890000000002f5c2d4cf0107b9cebffe8be10d888bb2e9a907040089129af9fda10108a49ffbff91e90db5efdfcadb0704008904070bc19ff6d3010ac9d0c989c89d0f9ae5bfb1d5070400890affc6e091010cabb286e68acb10a492c5d5eb0704008911c7ea9189010dfd83aea093f711dba3f8dbb30704008901add88ab5010eea91b696a9a512b6ecd29e97070400890f96c8d6af010fda8fda94d6ff12e4d0feffc90704008916f4d9f3fb0110cdd5f0b0c5b113c099d8c2ad07040089028ee0ebed0111c48ca2d4cc8f13edfe85a3df0704008966a3d9f90114b4fd9887e2b114c9c6dee6c307040089049ad9c7970117cfa3a7d8d7ef178a859890a1070400890bc9d6bca30119bbe0aed1f6dd17e5cdf1d38507040089109889c8e1011b80bfc09ec0e518eefaf7f79b0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨41,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0x99db58dab0101ac9ef4edc9f8a702e9b6affaf5ab06908dea9bfd070400890ce5f2eac50101d8f3f09cfae985039eb1b7eaf49306e5c488868707040089040704a3e9eab1f3010284ddc7fff7edd103d686b68ad9eb078280e7a9b507040089000003c6fea3cd0102b78d9dd9d296f504a1bfc3edeb9d07d7b78593bf0704008905d296ece10102ee99fabab7c4e104d1abd6cebce30890b0c3da9b07040089040703bc82adebaf0103abe1d9d8fcf7ed0593d7b8cbc3db08aceda2fdc9070400890000040706e4a0e2dd0104fe9bc6ca81b4c706ca9794c7a2e709bb9cffaeaf0704008903c4deb0f8f3d701049b9fc3a19fa1d9bd05abb3adf9fcc4810785e7b3b3b6e1070400890407060003fd8fab870106ffd08feb98d6bf08d981b2dff6ed0b82c69aa5f10704008904fed4fb9b0107db91eb9582e6b1099cf0a0bfb6df0bbbbfd8eccd0704008904bb9b99810108a8f4e3bdfacb8909e2c582f5b0e50bd7fcb88ffb07040089008400000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.cons blk40 (.cons blk41 (.cons blk42 (.nil)))))
      400 526 0x18abbd8d59ef70109c6b5d3f08e948f991788a0fda4bf95fd3ee898b9fbf2e701bafdcbe291c107040089001de8aaa480d19c814880e68ec0a9c501c48d88bda49f04c7dfb9fde907040089000007ccd4c9f50161c8e2b7a5dda901ebd1c78aafcd0581de8deb97070400890bd594928701318183c78197f1cb6aa9a3f5968cdd0280e3d993deb10704008904070600000000000000000000000002a29ea5f4e49105bcf9bc95950ef4fbeacf2cb2c0f907040089000021e8d0a1c887010fe8b294a789e287d922a7f3a9f0fda9a752eeedbc8c839301e1d6e0ccc1b10704008903a2a9b487ad012f8a8bf5fa95b7976691c7b691dc8101f6d5f08ee9c5059fe4b6e49f07040089000000018c91d785db8bd102b083d2c4e68f05dea0fa86db0fcfd782e907040089000039d6b4a1cdc6c50115c7ebafaa87f6acc52ee3b99adfcbe2ab70fc9ff3a889870704008901f9e9f1a2e501019ff59184bcf6e502daf7ce96dd8b06c5f0c8f0e707040089040706000407060004ce86a9abed0101e8f0c4dea286e503e8d587ebc9c108a493d4a1df07040089040706000407060005eb9cbe9fcd0102c6b5eafd91b1cd04efce81ef88ab0a9cc7affdff07040089040706000407060002b0f39ea28ce10101c1a9b5afe397f9af02dcc3baaebbea9d0599ebedcbb39b070400890407000000000000000000000000000000000000000000000000000000000000048b00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 709 0xbf6e890f0c9bf010cf3dcade2f7eeb6ab0f93d1b9a393e6cf1290a881c396b9070400890407000007b1dbabad0114a6f5d6badbbb17ebf8c9ac9f070400890884eba2ab0115b7db8fba9dcd18a3f5f8cafd0704008918f5a3d7bf0118fadce6b1b6bb1993f0d788b9070400890b959792b1011cf0b1bcc4efed1c9bdea1dfcb0704008904c1b0c8c5011f91c2a19f92ef1d8bd9809d870704008903a2edd697012182898a92dda71eb3d18df9a10704008917df9ac1cd0123f3a2ad9cfde31eebcebd97ff070400891b90a1c6d30126fb9287e9d2a72183c1a9b1d5070400891383848c89012985fbf2dad5ef21bbbed8d0b3070400891aeaecbbdb012ca4cee4aaedd322e3b6e6accd070400890000000000000000000000000000000000000000000000000000000000000000000000000bb7858ad9910112a1ce9eb3c4d1c714d7f4f8c3b89718a5bcffb8eb07040089040706000407098cc7c79d011ab19b8ba39fc51acbe6f295af0704008909a499e2b3011ec3c391eca6eb1dea8582e3f50704008902c6cdf5ef0120f595ddd0b8811ee0b299e8890704008917e69a81a50122f3bb8e86aae92091f5fcaea70704008914ed839b870125f9dfcfd5effd20cd8cc7f0b10704008917a6a385d901299880889cb1e922f4fdc1bae30704008914cbf5adbb012bb288d3f5998123b0948cfced070400890000000000000000000000000000000000000000000000000000079bda8da7e9011bbdf89b85e0b7ef1aedb08ae5b0a11b88b8c3a8d3070400890407060004070f85b88dbd0126a09092e4a7b723debde6c98f070400890ff5f292bf0128c7d199e193af25ace4c7cdb9070400891facd9a085012c8d97b780c6cb25f1c6e7f9c7070400890000000000000000000000000b88f7aedfc1012a9697ecedfa969d26eafef8c0b5c324a4b788f0bb0704008904070600000000000000000000000000000000000000000005c200
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩],97,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk44 (.nil))
      400 417 0x6eca4baf6bda90109d085a8e7c083b0e50bfb8aaba0f7aad70f94b0cb8ccb9307040089040700000e8ea5a5b501118c9482d8d8a5159fa1ca9797070400891acfdfbbaf01128da0e4eec7ff15d485dd92c9070400890cc8c6f4fb011392bbb8cf80b116bdce8389ad0704008909b0a8deed01149afea5ba9d8f16f2b29684df07040089128ad4b8f90117c49ec1bfcdb117dbfabbfbc307040089129aafb497011b9d9fe79db8ef1acdb7c0dba1070400890f988c95a3011dadeee4ededdd1bb6ffe6d285070400890cc7eda3e1011f90d7869f8fe51cd5ac9fc49b070400890dddfae0db0121ece58ae48bc91d8a90b2bfcd0704008916f4f0c9850124dea487b6f2e51f928591a8c7070400890407040707000f9ee7d8bd0129e0ead5d39cd920e595dd968f0704008905b992b583012cb2cbaae4f0872283c29688a5070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fbbdd384f1010ec9e3ae83edb0d711b7fab9bab8d115d5d8e59d8b070400890407060004070600000000000000039e00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩,⟨73,1,true⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 408 0x8cf95da910111eaa5adf8a98911fca1cfc7eb070400890babfed5ff0114d0d991ffdcf714949cbcc9f90704008907cbb5bfab01169fa0f3a8d99514e49b80a5fd07040089040704070700058df0e9a30119d2f08180c2e116849887de850704008903d6c3dabd011beaec85ebf4dd17cc94b1848f0704008912a3b09da7011da9bc8cd6869517f493d2f2910704008904e480c8b5011fd1da9af4d8f118ec91b8bc970704008905fce3898b0121d1cff09a97cf19e48f9e869d0704008905bbe5bd970123d8b6cd91eed51ab48de1e2a107040089049cb1d3a501269ed494e382f11bac8bc7aca707040089108cc1affb0127ff819cc3b6891ca489acf6ad070400890f9fd1a09d012ad5c0edc7eb851ccc88cee4af0704008902ef87f5bf012dbc9bb987e8f91e9484f88ab90704008903d6f787c1012ef2b2bbf6bbff1ebc8499f8bb070400891199f1918d0130abd89fceb79d1f8c82ddd4bf07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩,⟨67,1,true⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0x7e4cba5810114bbcdb6f7b483138fc1e6dafb0704008911d3d6f2ab0115d9dcf2dd8c9b13fdf3f7bafd0704008905bae8bae90117ccb2dec7d0c714a2d9fd85d3070400890ffdd3b0b70119cdfe85b9959b15dad898fb81070400890d86e4caf5011afdafabbbc38315ffbe9ec5d707040089109e9fd29f011d8df68c9d87f716edf0afa5d9070400890bd19ac2a1011ef9b181c7c1c117dca2c085db0704008910bf83bac50120eb96bbd3d0c318a5eecb9b87070400890aedaa82ef012397a9e0cd95f71994a0dbfb89070400890b9c8da6f10124e5df93dceeff1a82d2ecdb8b0704008904b384c1d70127a0edf2c6b4d31aa7b8f2a5e1070400890cede7ebbd0129eaf28cb6facf1bdfb78e9b8f0704008902e2f0cbc3012b92c0efbbddd11c849d93e5e5070400890ea1f3a4a7012cbcfecf91c0db1ccde99efb91070400890fffb995e5012fd0f8d99f92d11cf2cfa4c5e70704008903b5dddc910135acaae7849fe91ecfb3c685eb070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk45 (.cons blk46 (.cons blk47 (.nil))))
      400 645 0x184cde8c1acab010282accdc893d9e6d1038eb5af9199e0e70585c4d2ecf0fd0704008904070000000004071290d3e7910108bfddf39f98c30c9cb0e0daeb070400890ba088dfbb0109f594f7fdd18d0d8ae2f1baed070400890ef7f285e3010b9dd28d9394910e9dfb87e5c5070400890c90c998c7010bf5aaa0a0f5db0ee7c792faf1070400890fd98bb485010ccfa9e3c297a90f8cad98c5c70704008912cc92d9c9010dac98a3b4b8ff0fd5f9a3daf3070400890c8c8ee8af010e8bae93ba9ad90ffadfa9a5c90704008905b2cef3b30110b3e78986bfff10c4abb4baf50704008908cf948cfd0112fdc7bcd8a5f912c5f5dbc5cf0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000004a79180a9990103e6d0d7e2a6b0990694bbb8aaceab0ae6c1d2ffa307040089040706000407060001d7e996b981b10102cda89df3ffb185a7048283b8f599a1f906c0eda3c190cb0704008904070000040711cd81fadb01099ea38696c6d50da4acd3d5cd0704008909c9c4c0e9010ae3bc95b182b30e9caab99fd30704008909cfc9f0a1010c9acb96859fbf0fbca7c0d7db0704008907eae2d7ed010cf9f2cdc5d69d108ca684b3df070400890de58cc5d7010ddbdb96fea18710b4a5a6a1e1070400890debf8d3c3010ec0d2c1a094891184a3e9fde5070400890c8ce3ffe5010fa88afdba9b9711aca38bebe707040089000000000000000000000000000000000000000000000000000000000000000004070407040706000407060006cfa7d4fed9010a8bb3bcdce089c70ce4d0b8d790c310efd6ade1e307040089040706000407060000000000000000000000000000000000000000000000058200
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x786a1dd95010189b0939bd697a728ce8b8099b70704008909c6d8dccb01018bf693daf5cdbf28e68c94d6dd0704008903c1c7bbfd01018f92d09198e09129ae8fd28ecf0704008908e5aebee1010192b39d80dbbcdb29de91fb899b0704008906e8fcbb9b01019782a2c6e0cce52aa695b8c18d070400891ef2b38f978301019b85abf7c5d8e92b869a8ab6a50704008904072685f7c286b501019f8eb5ed9793e12bce9dc7ee97070400890407040720f0a9ffcded0101aff6a0e5a9b2b12deeabbdcddf07040089040711b8bedfb6f90101b8d2d89bf9f9e92efeb2b8bdc30704008904070407040725b5ebcfe4f10101d08df683b190e7319ec0ae9d8b0704008931e8f6d8b2d70101d9d0e1d498848f32f6cae6c4e1070400890286f5f5d3e90101e087bad2c5cf9f33becea3fcd3070400890407040704072adae5e2abe10101f29ffdcff8f0db35dedc99dc9b070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨215, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk49 (.nil))
      400 405 0x79ce3c0eb015698cc839efdcb1fe5d4bdd8bd0704008903bc8fb58101599fbf94b281d720dddaa48afb0704008902a7c49797015ae4d196ffb3c120f5dbb8c8a1070400890aa8b397bb015db0e9fcc2d0bf21a5dde1c2ed0704008907a0ab98ed016189d9e7e287c521ede19efadf0704008907fdddbad50164ecd9f1f6a79b22cde5f0eff70704008904918db68f016891cefc9085cf2395e9aea7e90704008901df9ea8a1016af5e8d6b3c39923ddecebdfdb0704008901a0b595a5016dde92e9f6cadb248def94daa70704008901f5a5a5df0171deb4c8e2ca8d24d5f2d292990704008906e2db948701759dfad7fba3a125b5f7a487b10704008953f1a3ab0178e2e1c78bbbc525e5f9cd81fd070400890abbe0e593017e978c9fa09dab26c5fe9ef7950704008903cbfad6e9010181ef83a5c291d727be8485a9d30704008906bffd98ff010185cadbc1f1e5cb27d68599e6f9070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.nil))
      400 427 0x78de2b5d5012ac7b185e8c7a716cd9bd29cf70704008905dfcbd58b012cd8bfbdb382cb16e59ce6da9d07040089079fe7bba1012fd2a2bce6cedb17dda2cd8cdb0704008902e19fe3db0131f4d19fd386bf18a5a68ac4cd0704008906d29ec98d01349de0aca0dcfb18eda9c7fcbf07040089018ea2f7870135e7faaeba80b319b5ad85b4b10704008908fdfffef50137b4b4fe838e9b19cdae99f1d70704008906d3efe4af0139b8fa88daaeb11a95b1d7a9c9070400890499b8b093013ad7b9fcd087d31ac5b480a4950704008904cc9bfec1013d97ead8c399df1addb594e1bb0704008902969bebff0142adfcb5b0f9c71bd5bafb93f9070400890a90f0ebb90146b4fdfec48ce91cfdc38ac1830704008904cdf1e6fd0147e4aedaecf2e71dadc5b3bbcf070400890be4f0c5b30149959fe096c8c91dc5c6c7f8f50704008908cc87aff7014daf83bbfae8c71df5c8f0f3c10704008906ec9bb1b101529d82a1d5f59b1f9dd180a0cb07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a800
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨31,1,true⟩],41,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk48 (.cons blk51 (.nil)))
      400 413 0x2d1e39695b9010ebdfd8992d0c4cd079bb0ec939ecd03d6f1d29783070400890407060004070600000054a8b9fe81b3010498adebb293b6efc902aeb8a6808afa9f01adccc1b7dcf507040089040700000000040766cb74cd008204b4eececd011f89dea9b0f19912ed84b8d2ff0704008904aad9bdd90122e6f6eee1b4f113fd8bb3c2e3070400890bb3ef8f850125b6a7c8a3dec1158d92aeb2c70704008902bea4bba90126b6b680a3edd715bd94d7ad930704008901c8ecb5bf0127b884e1a4ecd115d595ebeab90704008905c3e8caa3012993d88ee8dfbf16859894e58507040089000000000000000000000000000000000000000000000000000000000000040701bfe5e88ea90175acc6f0bfa8d901fecafbb2fca704e6eccbea9307040089040706000407060004c581cdd0d10101aaf2f696e9e0d902e6cdbd9d81c50689feef91ab07040089040706000407060004c6a0dda5b10101efc6cc96f7aea103c9d3a4d282c707c0a8bc8ccb070400890407060004070600040704070600040706000000000000000000000000000000000000000000039a00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨29,2,true⟩],89,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x281e8ef8792cf010293c69afad8ddd8e502dd9af0ded4c98903cce88bc495e907040089040706000785c19eff0103c9d58ccd83fed704b8dfe7f2af9505d0e592eff90704008905f0a4ecb30103f8b7b0dfc3fcb904dbb7bdf3bcf705edf2f796f507040089040703dfa4a4b6890104a096d8d4c2bfd104ff84ab86bdcd05fcb9e9aab307040089000001adc0cad592d70103f2e4d4cbffde96e504b4ffceeabcef950597bde4e5c6a1070400890407060005a7c5bfbb0105c3ebb1c1e1b9b705c9b4e6a889bd06a88ebfe4ed0704008902f8bbb0cf0106d2938cff9abaad06bed787e7e38b06c59ca48be907040089040701c3bacdb3e1010884d7e58ca9aef507c18de8dddddd07ab8cc3949b070400890000028ab1d6f50108e5aba1fd80abb1088ca4949eb1ff07c89aa7bb970704008904f7a98da70109ff8cead8ac8ffb08cae9c2dee5b707f3eefdf5d10704008906c3a9a7bd010b81c1c3f29ae69909aae8dbbad5b30882b5f0898f0704008904070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,2,true⟩,⟨29,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk53 (.nil))
      400 418 0x2be1b7dac7a70101f1e9c5d58bae8c850592cb81e7ddc9df0fa8b8cceaaea92fe8b3e9cf91070400890008abae9495b8f3c116daedaee0c3e343ccfb9190b501d3869083bd07040089000000008306ee9babdd0131ec80d3c9bff178b0a89bf9f502c7eb88e1ef0704008905e3b4d6bf011984dea8affda38336a8d38ffffa85018397a6f8e0b9070400890407060005c8e297d70124bb9eddb0a391834cc1c6e3b584b701a5ff83edafe1070400890407060005f1b4e0ad016ee9a88bcfb3ed01d3dca6b0f98b03bca299fddf07040089040701aef6de8c8b0103d1f3fdeea1929103c79ea38591d703cae98c919d070400890000000004070486b5cea90101bb8ed18799c7e902af968bb7b4db0493cbc6f2d30704008905f0f2b1a70101dac98af4b1c89502d189b19ae89304a292b9869107040089040704c5cda2c50102c68ee6d6e6b89f03aeaba4c384bf04eaf4f3e7c7070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a28799a7838903b9ac8eb99b0aa1e2c8dd2085c3a5070400890000039f00
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,4,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x4c3a1d9c7a3e0dac109e8dabbe4b3c4df17db88afe3feeb40c9daf1e4d9070400893c83aadeb5010dbab6d3acf2bfcf1d98e59ae5dea946c0d9eecccd01c081f4de970704008900004dbad594ca870106feb5e9ea90bbb8c70ed4e8c6fe95facb1fe7debef197dd4ce9d0f19db107040089001381cfd784c2bbbd27f2cf88bbebf956c6e1e2d28701d184a1a0f307040089000013d99380c9df010b96bab9a8e0949ead15ace882c2b1fccb2ce6b6ccd0c79f6198e58c9b9907040089040705001c938b92feff0110ccc3cbf0da84eef91df691a5d2b2c6833995a2f9cba1bd77faa3c8c9f9070400890023feb69cd2e0888740f0c4f4c5ee857bf9b1c08b9302848ba6e98707040089000000159ac6d386bf88c9cd2597e1c9dde5e8b54384fdb7b3f4e7018089c1e48f89070400890180b0fff8f3012cbcfad4eda5a3c94dfe969a85e2d1018ccc83fcbceb028cccbd8ab50704008900007a9580b58d0139b6c7b0dbd0c0ef5d85e1eabcfbf501a392eff6a89d02a68fffeebf070400890407000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,4,true⟩,⟨31,1,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x739995fef5010da8eadbbeae95ed1bf9adc8aef5e93cd185c8b1d7070400895b97ef9e9b0110e2fcc3d0c5f8cf2085d6fdb0e781439ee6e3b68d070400892db1a4d5ad011494e5869899e98324acd8b6b6b9a945b8dcc1e29f070400892fe8ca89d3011887babdb0e2fedf2a97cc9ebcfcb74c86bddce6d50704008910c1f5a0ff011ca8f3d69bc58bf32df1a1bfc4f6b150baa999bef90704008931ecd9c6f101218aa5b4e0eb85e73381ff8bfb8fb952d49ef7eb8b0704008913afb7e7b3f701289fcd9ec18bf6b739f1868c9eaaff59a28092efc107040089040704075c93a7efa3d90145a1fbdd86a9c9d55689f39df1bee76d8ba3e3fce307040089040714bef2fbb6df0152adedfdf0e297cb60dbb7969684ef73d984ff819907040089040745c8e887ccfd016b90a3fce28184f56bfca09cfeffff7aa6e69a85cf0704008904077cee98ebc0c701019bd7c893a2a793870191baba88d4afdf018e9089eb92f10704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,4,false⟩],25,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk55 (.cons blk56 (.nil)))
      400 443 0xeeca6a3c5b7010bb7cfb489faf4a2ab23d9acfd8fbe93c37bbfbe98d19fcf03fdf5cf9fc38511cad6cc8fc1070400890407000003bbf4bcaf0101988fe9cfedf099dd039ea5d3b3adfb8709d19fdabfcaa11e8a91e8c9c90704008900059dee98da9980f90ea0a6d3cfc1ab2ab6bdbdb18d0184b9d8f4d5070400890000000001a1b5b0a701018899e4bca5be9c930395b7f5bfb189c509f1e0c38dd7cd229ae9ccbd91070400893f87de81850104d0b89ac0b594c10de3c58ab6e8cf2b81d7d5d0c7070400892091d0c9910105ecd88d909fc08f0ff6fdc793ddf52fb5c392a8eb070400891192e4b8ab0107c5d587f8c6d1ab129c95f1af9c8731cfb8f0d4fd070400894db6b9b297010aa7ea9d8ffde3db16afae86e3e18d3683a4adada1070400890000000000000000000000000000000000000001f3dfea8dcdd0a78d0597e9dfcdf48bd70fb88599d08c9130998d8eb8b907040089040705000ef9b0b8e7b7010380def3c5e2a0e69907a197f59eeaf0fd13e2c6ca9887e73aece6f7d0c1070400890009afd9ad9384f38116d1b193d784c53dd2dfdeb99f01b7c0debce90704008900000000000000000000000000000000000003b800
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,2,true⟩],23,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x46f392f882af01ddac95d4a705fdddfee318d9def16d839d070400890001828f8e89faeb0383aa809dcd09b99c8d9520d79fb90186f8db070400890001d1f3f681fabe04bbd49ba3980da5d6fae229c0c7ca018fcabe0704008979c181c7970108cb8debdc9496f3a814deb9ca98c486f438bd91f5d0b6c201a88fa6bab6e0048cee9ab39807040089040704070400040704000004b2ece4e9ca8109c58cc79b9f178588cbab3edfc09901bae3d70704008904070407000000000000000004070000088fbff9910102ce92beb1b1cd9005bd93f49c8bd40bf193a9d986070400890294c4deff0103a4e0b3bfe0b98e06a3e9ebf7f1bc0d96dbffeef007040089040700000000000000000000040705000407050002bfe78ff1f1d50101f5c0a0ccf3b0d7c403d582b2e8f1b8ce07d895e8c580ea0704008904070600000000000407050004070500000000000000000000000287b682ecdf0101cdc4a895bed1b69c0388d4d4b0d98c9606b7f8fed9cbd20dfbc5b3b5a007040089040705000000000004070400040704000000000000000000000000000000000000000000000003a200
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 448 0x2edc8f2b3df03aaa5aecbf5020e81f68286bde8e3f41db4a5e6f6c2e2883fe6cdd6cf9de2019a8b908ffe8603a3d285e4d0070400890cf586c7a7d5011085bcd9b3b8a3de8021d4f6fcd2e18e84498497e7af9a9601b0b0e091e5ea07040089040705000407000000000000000000002b91ebd5b0e90111c282ef80dca3dd9c24e0c994ffb585d04fdec3ce8bdfba01c0c9dd9fcefe070400890189b8d1bac701e7c2c3dced022fd9e7e8ae8bc99a648c98e5bd85a601d993f985afdc048cb9eaaed807040089000001e7e7c7910137f7f0fbfaefedd075b082848eb69401fed2bce8b0c6070400890407060033999283bbf1014eb2f7fcca8a9aa80195e39ccdc3829a02baa49287b2a60704008904070600040701dbc6f0b3bd0101cca9af829f929e02f0addde3cbf005bfdd8cf9b207040089000000000000000000000000000003bc82e9979f019480f8b2b5024ca4868e9e93c1cc0191ddda80b9cda602b1e6999883a20597b6d5829007040089040705000000000000000000000004070000000001828ec4d2db015384ad91c5fbc1f8019ed0f4e6a6928a02ccef83e39fd605d293cbb8ec070400890407050000000000000000000000000003bd00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩],37,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.nil))
      400 452 0x1088a088cfe098a126e684ff8bbce569d4c488b4ff02bac38990890705008904075bbbf4a9ff0117888b8fc6f9f5a83284c3c2a4e3c278ebc4efe4e602c98cadf9f00704008900000407040705001ffb96839fbd011393adcee1cc9ba9c624cb988cf5d6b0a44ce382a7d9c5f801a6c7d0f8ebb20704008904070500040700000000000000000000000000000000000004070400040704000008cafc9ba4b987a68f12d09abfc49ca9e92cfe8aedfbda8d7ac1cbefc8d702ecd88bc391070400890009bc93de95bff6f8a914c5e186efdd919731cf8ecfb287c3018790d3b28b8107040089019ed9d5d4bd011c949edcfbb5a2873d8baf91a3ced10193c4c1c4a5d50391e694c28f0704008900000db587b8c7df010ecfbfd490a397c8bf1ed789e2f1f1d9a342c7e1918ef8e501a0e082debc99070400890027e48786ae93ddc553bcfbf495a7a101b58cf9a59eff03b5b096b88b07040089000001c681e3d3f6f70117b0e8bd8eb6a1bcb52cd5cf9ee493cda35dddd09f82b5d701cbacdffdefc107040089040705000000000000000000000000000053c9aea6dab0bf01b5a7eafb82f903b5f18eb2dd09a8c4b2871bddefa107040089000000000000000003c100
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩,⟨31,1,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 625 0x29f181c5c6eb0107cfd5e1eef8d092fe10c4dacde881ade427f886a69896c06ce296cce2b6070400890016d89fb1bcb4d894319cde909af6c676f0efb39cda02c3e1d89ebc07040089000005a7e8fb9d0146bdc5a7d6e5d60198f49499aaec02f1a4cde1a80704008901b0f8f0ab0125dc95dbf3d697a04f939ef18e80a401abdbd2988cf6070400890407060004a6c9e8cb0134ef9eb2f79a9ef86580ba89b5f18a01d3f8c7bfead6070400890407060007ecbb82cf010189e5aaeb8a99ce01f8b4f1a499c003dacaa4eba2070400890499a082b10101a4b486fcb1a0e202a0a394fef5ea0487dab7efc40704008901a6ef8dcda1c3016bb1c3cce6e08de001adff9e91c0b3f602b18af7bcbfde0704008904070600040703bcacda8ebb0101e286b7ff9389fa02dccde49dc3f004b4eacaf3e60704008900000000000000000000000000000000000000000000000000000000000ceec6e18db1f381d81aff87f1c3fbcbbc3ac7dd85beebbe018db6f1cebbf20704008901ffe584fbd101238491f5a2d1ee9e49c1abf1f0c6fa019fbdbed6c298038194c0b6a4070400890000005fa8defc97fbb801c881c7a4889c03b1f6ae95de0897fc85920704008900000293e1dbfeb90138839184a6dbc0c86b8489cef3fefa01e0cbd9b6ae8603e79ff1ddfc0704008904070500040705004688c6919901539a94adcae5ea9c019680a4d9b28e82029ec992c3ceb804d9aaa2d79c070400890001b4b3d194f3dbde02c59dfebef6b004edabf5bcf20a97e6d2de070400890000006aa7df98f5ddbba801bab493d0c2948002d087beb781fe058282ebe78c07040089040705000000000000000000000000000000000004ee00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩,⟨29,2,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x50fcabebc701039bd7b393a1dcd3c907e2a0aea08494ed1593e0a6e7c9f73efca4cfe6f107040089000a83d980dfd3ccb1189c9fb4c2e4b541fb9cacffaf01c4ada7df990704008900000004ebe8accf909bbaf10ac0d7c4cc9abfef19afc4f5aeb1bb458cae899489070400897ef7cbfea5010eb2ff889cf4a9df1f9eadd9b89ad94bb8b4b3e3bd01cdbaa79da707040089000045b3f6d69ad70107bd80e788c4f6c0d70fd892bcff84859b2284d3bcddadcd5299dcf5d7e1070400890014abf2bbb9db94ad2ad7f4b19ad6a95ccdf3e8cb9701dfd4a699c30704008900006cbfe9c8c3af010bfabf9ad7b3cf8c9d16ebf6eca588e99b2ff7bab79590af67fee98984c9070400890407050015f7d6d9c2cf0111e184d7cd8d89a2a92081ef9aa9d387d33d94e1e9d98fad0180abc989eda9070400890026c0b39a8f9edd9745b580af8b9ff50184ceaadde3e30296a2a38e97070400890000018be49fa583012fcaea969693cdf953b7e7e0defa810196b5df8dfabb029fafa2cca507040089040700000000000000000000000000000000000000000000039800
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩],29,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk60 (.cons blk61 (.cons blk62 (.nil))))
      400 503 0x45bdd0f6ff011cead4f9f3acf38ae955ea94d98185d3c7028bfaa1b1fd81ff079efdb8d9eedb1df3c3f2b0f907040089007fa1e3cdf1d2e9f502faeac0a9abcceb099ed8fdf1ba831ffbbe9ba48f0183fdf0aec5070400890000028ce8b9f7010191e0e6d7f1fbb3e303b1f0c3c491e0b50acac6aa9fd3bd24ce819293c1070400897bded3e7e90104d8c9f191f983f10dfbe1f1c4a6df2bcda89de1d70196ecaaa8d3070400890000000284e9f6d7b5abc0fd05c6abb09499b7e710c2bfd0ebe0c133c9add6f5e90704008904070500000000000000000000000013a8fd8d9b989d39c1b5f1dfe301b3c5ffd3bb04ed91a4e71484d7ed07040089000026f2eba1b10101eac2e8a4baa980c404fed9af89b4cef20eed9eeeadeff02eafcabfc7a801a0b5f3f0c4070400890007c8a3fe8ef28d8214cd82d7bbcf943da9dea88ad601bfbabfb59e0596ab9d820704008900000009c697e091c1a9e81a80c0d7c2e08e4db48df8cfc401f1d4d0fedc0704008904070500040705000004e9f4a9b083d6d9e40bd4a7b684f392c01fe0949baba6b65ec1fad7aabc0704008901c896da87e1010f89838680e4befc24b2e390f5e8f8638fdcfaaafe02a7888ee094070400890000002efefedeafe0d471bee2b199f002b58aa1dd86079886deac0704008900000000000000000000000000000000000003f400
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩,⟨23,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 454 0x38dc0f4d5d29d9da906deb1dab3a5b09710a2dff2bd8ac32ca895bff881070400894af4a8ddbd01099dfde3e4b38d871484a6c9a5dfd130b183e692d50183e28fe58f0704008900002186fbf1a1df0104e5e4b5d0bcedafbf0a87f8be95fdcca315ea96dfeaa1e534dc99fae19907040089000d8685f8f3d8aac51bb0ae868bf8a13bb2d6f181ff018fb997ef8b07040089000029d3e8abbbf70107d5d2e795a59dfdb50ed3b1a6c3b5f8a31edf9e818dbcd742d9bacc94c1070400890407050019b8e3de8097010bb1fc81c6dc9ad8a114c4b9db91c38a9b279dc2a8b0e1c552a8faaefba1070400890018d99890b5a7d3ff2cc385d1f0aacd5587dcf69bab01b2beb08cff070400890000000ec6f0f891b8fa8ed519c2b69fe6bda4fd2e80e1e6b3abdf57f296c5c5b10704008901b2dd9db7ab011ec2ebf5d4a594f135c2adb9a1e9b960bdf7e5b7c301b8a9f491fd0704008900000407198dfeddd50127b4b7869cd094a73feda0bdf7a5bd6ffb97d2a5a501c9ecc0a0f707040089000004077499d0d3c7013d85c6b8bc93a7bd57e5bbccf3a2f50187b288d1cab301dbaf8caff107040089000000000000000000000000000000000000000000000000000003c300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,3,true⟩,⟨23,1,false⟩],25,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk64 (.nil))
      400 409 0xa9cc4d3a7cf0107ecd9c8fcc1e0b68318c0cfea87ecbfdb54e382eef58c8702de849cad88cd0c88fcc896a907040089002bd7aabfcdac99d90188afeee8f4cbc103d7e3ee8a88f50f9bffb6809f439686a3a307040089000001fbe6acc7010186f7e9b3feb8f0c902c5f18ad28added06f7c1cba3d0f714d1f2eefbf1070400890004d2979bc08dfad50b9b80c2b5b2c91ec48ca7a1db5af1b3c29d070400890000000002edb2c8ff0176dc918a9398b7cd02c3a99bb9cce39707c2b99993d2d117bcdb939af9070400892d87f180e10103e997e0ff9bedc70ab4a082dabbbd1efde2a5e9c360dcf7c79b07040089000000000001a7a1dda4ff98f89503c7c3acaea3f7cf0acbfe8783e7f92189a8e0efe107040089040705001bfacaa1b4cf01028882b48cec90ebc104fdd0d797e3ab850dc8c39bdedadf28b198bae1a9070400890006b7a1ed84a88ee90fc4a1ba85cb8d2aa6ebb9a7d77df6cbe09107040089000000000000000000000000000000000000000ac3bec4b7cfe920eee5c994d171d99dd3c503d5bae1cf10988c93070400890000039600
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,4,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 475 0x3bbfaec9f7af01049781ced9aa9af4f10988daa49cf5cdef15f39b9ff8c7bb3bd2a48ade89070400890005f3eec4f8c498ae8b0cb289c3839bd6df1af0fce682d1d940f6a3de9ebd0704008902e6bfd8d5010885f0f6d3e19fa5d70fafc4d1becafcd920a0ccf09ecdc545fcfbb2b5ab01a8fff4f08707040089000000000000000cb3f58b8ab9cbd91af4fbecd3b5a740fff5fcdf9301b182c1a5b1048ef8cb9f0704008900000fe3fff7a7010698d3e4a18c8ccecc0cffa39be98ef2c01c98bb868fb88a448ae391998e01b9b5eda6c807040089528aadefd3fd1bae8fa59bff02078aac99eadefa95d80eedebb8a7a9efbc209e838fed97be4decdebeb7f2070400892eccd6c1f30113a282dbe3d3979e28b6cd85eaa3fa57daa0d2899801d3e8bbc1a407040089000057cebda4f8c54095fbfec1d7020ba9afe3f0e6eb8d8e15d0f9ecd5cc8dbc2db2a1a0f0baf062bda7cdeb9a07040089040705000000000000000000000001d6a5f3ebef01e7e8ae9b85020ac08380ae8da082e01487d7f1b3e3e9822a8bf7af81d1ae5ba989bce2f401dcc69bdb900704008901838694db99010ca9d5eae799a2bad217c687a9d4b7f5a831b4ca9089a7cc6b998fbaddee0704008904070500000000000000000000000000000003d800
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,4,true⟩,⟨31,1,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 531 0x3af8dc090e7fcd4e607a7a3e6a091a69c11d2e4f9ae9b983087cc8eccde070400897ffebaf38f010abb93ecb39d8dcc16d9a4c6a5afee36e8c4f9bae2070400890bc7b5ccdd010dc1d1a5eaadbece1cadb2fdc5feea3dc1f9b9cbe80704008907ebafe1b301118285c899d79ba020c184f381a6c2449badf9dcee0704008956a7f992d50114ba8ab1b8d4a8b424eff5f0c9a6aa46b994e4b7f00704008943b0fde4ab0118b3e385bfe8f0b02ae5a6d3a4c0c84d92c9a4c8f60704008974b79bccb7011cdcf9ac92abb4a42ec5cb8bc9baf251ce96f9fefa070400894688d8d2b90121c782cacfd9fef833dfd2d193cbba53ebfde4d9fc0704008900000000000000000000000000000000000000000000000000003be3c6d0de8b010599cffb99f1cca8a40af4dc9ff3969df817d6969e93f3b2399693f1f19607040089000e9389d2bde4ab921dd8a5838e9dfe40b4d9809ee4019bc7dbe3c007040089000007bee1fb9a830108a8bdcf8dcfc584c20ff1d1b5d988d5f821aba6d3a5f4dc48a9f087939e0704008904070500289fead7c8a3010cacf490ede0a3ebfe16a28b86fa92c4902ac4f8bb91bc9259a1b9d082fe07040089001ae3dbe5c1e7b0e430a3c5f7f4eafa5c9dd9d5e6e001c1c4cf85e4070400890000000fe3f78dd4d782e0e21bd5e5f1b0c4b5ea31f19aeb86afc45fa6ce8280ce070400890407050000000000000000000000000000000000049000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,4,true⟩],23,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk66 (.cons blk67 (.nil)))
      400 483 0x6bdfcf9bbfde2cd87149f92c9a2a4dfbf4683fb87ec9e9b02a194be9891b909fca5ba9b850704008928fdb3ada501248a9cfb8c8a9cd570d1f0a2d1b5dd0385d687edb8e10cc8fc8ff5b337bdd4b4c70704008900000001c882d6f0f08fb704f0baa89bdaef10f0a3d79e8b45d7ee95c902b3cab5d50704008900000012f286ceffa3a6fc9b389df5f786e391dd01afc7c7cb8be4a504dfabb9b0e08913cbdcd8a48b070400893d9bfd8d8d0153afefd8ecfeb7af01f897b7d2f487990686e8b0ecfd8114f8b8d5fcb556bbd19cdf0704008900000002ef8ba6fce2c6d308c4dd97dec9851ad3b8e38b8d5c99e08ad102fcd9e7c307040089000000018fddd0ca96a594b00387b897aee2eac6098d9baae1c6ec1cb5ded9e5c462a8cec4b0070400890001b5b5f0b898f4d4a203ee8ac880c3ebf40bbee0f78ac0f623efd0fa81be070400890407050006e6fcc7c9bb01029eac81b2b786e69e05b3c6889998a3d20edbaebcb9dac42be6a5909ce6070400890006fceec78dcabea610ecace88dbdba2df0cebc99dc0188c9a292ae07040089000000000000000000000000109ea9bee70102a1f4b59090b094b805bc94a9ae9987c40ef2e8afa3f7f22cac8d80eaf0018ab8c1caa80704008904070400000000000000000000000000000003e000
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨19,1,false⟩],21,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk18 (.cons blk19 (.cons blk27 (.cons blk35 (.cons blk43 (.cons blk52 (.cons blk54 (.cons blk57 (.cons blk58 (.cons blk63 (.cons blk65 (.cons blk68 (.nil)))))))))))))
      400 552 0x31000085001dd8b3a5bda1c8815cd8d59abc91a902c0d5aa9da6bd0aac85bef0d72dd486cabb070400890036bed7c2c4aeb8d501a299ecdaf2998b03fab1bdc4aca30dd7e9b999af38c1ab91a5070400890057f3c3abeea9b8ec01efb2ba8ffbb7ca05c8cedfd0a1f811b0dffeeaf03c90b7a8ec07040089040704071c83c0938f0102ddebc7ed9ca0dfa405de8bd5dce5a0f80cb8cdb1a6ccb21e86a594869651eb80b6c0070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb2f1b8f7c681308981b1dfa901a6a68bdcbd05aed2fad717d6dcbb07040089000000003ad4def193970101f7b3d5beb2f082c305e0bac5f5a3acd511fb97c7c5c5dd3e91f7c788e10704008924bce88e890107fdc4c59688aa9117e0ece2dfb9bf4a95b19eb6b70280c9fdaeb30704008900000020f9d5f48d9f83628af6e5c29502b29befdf9d08a3acc4a107040089000000008304070600000000000000000078eea18ee2870104f6dbd7e9b69bf6e50db5d9829f8e9aff27f991f4e8c2897cdafccdbcf107040089003afc8289cce6dd01a0cca6aabe8703de86ec93a10bd4baeac907040089040705000407050000000000000000000000000000000003dafc8fcf910bcaeac3b92889e68d01a5bd8705daab0704008900000006e7d1bef9a514a2d1eafb3fa4ab9301daf6df0787f50704008900000407040000000000000000000000000000000000000004a500
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x40749938789a153c684db8b0202d9e09999bcc4d0f205d5c1bb95fcf6de0ca5feead6dd841dd9ab88f0e050f0c9dc9607040089000000000000040700000002bbc5f3d3a0bdb7a905acc9c6eaedc1fb0cf5a7fd97e6cf2396d1d29ad107040089458bdad7a30107aa9ef8c2c7bc8b0ff3c0facfa88126b3f8d3cdfd68cc8cd6830704008900000407000aadbffac3e7968d15ddb0968c97b12f929688f19371ed8c9f87070400890000000000000000040704000407040004070407040705000000000000000fd5e2dca1f70104c7cd8ff498c6d7ea09c8cdf39bd798b614e0e3ca9dd78c3290afa4e4c807040089040700000407040706000407060000000000000000000000000000000000000000000003eb8393fdb0ecdba10886acb2a8d5dbd511bbaa89af81bf2a96c3e6a98372eeb0bcdd0704008918c586c9fbaf0104b1dcd8fee0959bcd099ad9cbc2d08af113fd96fce593d3309fea9a87c707040089000bf8acb3c9c5f8b3198782f8e7fbcf36adcdfdb68d0183a3a496d907040089000000000000000000000407030004070300000000000000039a00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 446 0x32a6f8a587017cbafeacc4d6bbdf02accaeb8dafc2a306b2cec4afa7bd1384e6e6a7c73bb7caa6af070400890407000022d0c884ff0103f69dc1b3dfae8f09bcf7c9b6f79319e7a7d8a8cd4ce98dfaf707040089040705000407050004070005f48fa4afbac2f70ce8b2c1f1e7851ef9dacd81f154a5aabecf07040089000001a4f7e2ad0106dfc1cecc8292eb0ed1b187e680a123acb2eecd9d070400890407060001ddcebbf50109e9b294b7bdaaeb14cebb8bb3aee72cdc8fb0ccd5070400890407060047fbdbd5010de2a9d2bbdba1931aa6eaa78ce9c13798e9c7c6f5070400890407060001c7c3bfa501118e8acaecf8e8a91eeca8dbd6b7bf3af7878ce0a5070400890407060001ddd4d1a50116b5e6b5f3e8a08b27a7fd9dd28af346efde94fea5070400895b93a8c6af012ae88cc1a0b7e94b88f8909ce10187ab9487c707040089000000000000000000000000000000000000000000000003acd58fecfbeeb6b30783bf9afbde91cf0f9fb8eec9988d24e8f681b0d907040089040700000018e8a9faad94d334898ab38cef70fbeb95ed0290e9efb9070400890000040704070500040705000000000000000000000000000000000003bb00
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk71 (.nil))
      400 549 0xca7c1e3d50113fbb1faedaa98a191309bc18e91d9e8ad0183a7c1d4e6d6c30386efd5a98ae909c4a4b689c120fdc398ad0704008904070407028cd790e10101cde1c2e681d8b88803afe1cfa7f2e1ac07a8daa5c7af8e11d69dd8a5823090fcb794070400890000000000000000000000000002d4abab96ddf9d106b5f9c8f0eeed11bec09898833487b98fa901a2c2fa8104b29eed07040089000000028b9fe9a5acbb90fb04c3e5cab2d3b8d10af8a0e6b1f08d1de5bbafadf30704008919b6bfd99101069ad1ede8b1da810dbbfbad94af8320c3c4bce1b758cafec8e90704008900000ca8f8defefb01039cceb3d0c1e6d5d906e1e7d5a0c6f6ed0ed6af80c6d08723b8b7c7afab070400890008e2d3c1be88b3e712b3ddb3b0b39327f6de94ac9960b6f4a7b507040089000004070407050000000000000000000000040704000407040036adced8a901038bbb9bc6b1bbb5e006bde9afa8d780e40e88a5d7bc86b621fbf0dfa98a5cc184e08c0704008900099994b59dc4aaba13a68dbb9ebfc629eeefd2fabc658e97a6b80293aee5be0704008900000003eea69df7b3e1b4e8088d9be2bdd9dd8c11ca9defd8a6ae2abac3a8a7a20704008933e9a4b781010ac292fbc0f7858e1688da93f9c7aa2ff096849da873d08ec8f4070400890000001cced2df95bac83c85c6e795ec0182a1df84ce02baccd4c2070400890000040704070500040705000000000000000000000000000000000000000000000004a200
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨29,2,true⟩],37,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 586 0x597c4e7c391011ac8e0c6c2e7d082b94095929e9ef7ecd501aedfdac282c6ab048896f8cdba910cd7fcd9a6e9070400890407000003ce86e1e799016b98a0a38481ea890282efda82bee9e505c181f594b39b10b2d38cb0e107040089040705000001a1b0aae0cbccfae102de8ddef6b7c5a306cdc5b4f9e6d711fee0b987c90704008931d0adabbb0103dfec928393c2b3089182bce6a5f913d294bbf29535bf89b8eb07040089000004070005a5f7b0a1f0b1a50b8ec684e0a2a9188e9a8ed2fb3a9dbcd3cf0704008900000407040705001b85c0f9a2d10104cfe0b4defdcbb1a908aae9a7999aa6bf0ff68dfad2c5a521b4d885c6a907040089000a8384a8c8d7b4fb128989caf89bdd22c3818f95af48b8d6a3fb07040089000000000000000000000000000000000000000000000cbbcc95f8970101a9cd8affd7baf4c702eff9d6e38e81f506f8d1aaf6cda112f48ec3f19f0704008901f7d0f8dd0101e584ebcf92c5ecb103e0cda788d9a3a50892d5a2edfeaf13d691c88eb335c9f3f5ad070400890000040704000001fba5d0a8e2a1d999048fa78b94bfc0ad08f7fe82c294c715caeaa7f1eb3ae4a6fcf507040089039edbe7d8a701029fa8f382f39192e504daf3999d95a1e90a9bfea184d9bb18d6f4c6908f0704008900068de09abfd9f09b0ce8b2e5e1ffd71be6e9ee91a54392f3cb9107040089000004070407050000000000000000000000040700000000000987a7f7cd84d3f311a6e784fc9fe124a7baeafa954ee2cff4ff01be9ebec307040089000000000000000000000000000004c700
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 496 0x188d4c09dd0cff8a302a8bdeae7aac9c905cc84b78abba50f9e86cf99db070400892d92f2d0b70103a8bebffbbf97f90798f69ea5f9eb11b08f87faff07040089159afa9dd50104a4a293d9b186cb08febb89edf5c713bff5a8f4f5070400892ab494ebbb0105b2b4a583c3f9ed0aa6fed299ecdf15cfdbc9eeeb07040089139acc968d0106bdf2cce7dce7a10bd8938e8aa98716aaa8aa97bd07040089040728cbfeb59f01098dc697aaade6910ee0bdeedba88f19efa88be2d707040089269781a6d1010ad1bca6c5838d8510b3cf8edb83971ac9f4ec8ba9070400890cb6bcea97010cf8adacc9d191d512ce9689bab89d1cd9db8d859f0704008900000000000000000000000000000000000000000000000000000000000008efb5c7e4d30101d380be8e8596929103bae1c5bcf7fc8507c0c8e2d4bccf128feec59bd3070400890004be8ec68486f2af09b4d9a3dec4fb14b5caaf94d131a885dc8d0704008900000407040705001091b6dbe3ab0103f593f49189a5aafb0787bef79cfcf5dd0dbe89b5f6b3af1ca5f6b299fb070400890008becdade2cfd6d10fa6f9b7bcced71d9ebc86d1ad3dad86b3d1070400890000000580aa9080d39da8ff08e2e2b4cea59cc70fe892e2ba9bb11e9b83b0d0cb07040089040705000000000000000000000000000000000003ed00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],37,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk74 (.nil))
      400 456 0xbd6e9f48ecf0110cff8f9c0d5d3ecbb2da3a0c5bb81e4a50186e2fed1dfa5ff03a4e0dfd3bfa707040089040700000592d1999f0101d0e3f5dff5f1f304b8cc84e1e9ed0d9cc7c6ded70704008921c4b8dbe501028da3d2dfe59e97058aaacf8bc8fb0deb8fa6afe50704008904bec6eab90102f082a8a587f9e7069eb4e08afdd50f889ee5d281070400890a96a8f8fb0103dbabb3e9dba4f507e5b7b48bfeb910f3f684c5ab0704008902f0d5fff50104d6caccb6d8a1b308f7c7e9f284a112dfcda3b8d50704008923dfd9c7c30105cfc2d3abacc5bf0a919580ce92f913ae958389e30704008904070ce5f9a2d10107f2c6c1faacf8cf0ce5accabaf2f116b6fbe19fa90704008921e7979fbf01099cb69392c2cb9b0e9cb4d585b6e91785c3c0f0b7070400891980dabcd9010b9c8db2d5c5dccb1091b4ac8ddd8318f19adfe3e10704008911ef89f3cd010de190bf87fea7951293fbafcb99b51a8eaa9f85fd07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000de38dc8ed83015ae2d0b2e2a8ff9b01db9c8acf91d6ef04d582f9c1deb10df197d4f0a307040089040705000407050000000000000003c500
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x18f5b980b7010bf1fbc290efb3fbf014ecd3a8c7d4f08825cb8bb1d7ddb647e7aae2def40196d6ddf9880704008919ec87fdf285010cddf0b5cbcd96c6be16a9ef99cad9dde628a09bb3c3fbe84cf384cbc2da070400894292bbbefb168693eaa9021bc5e5e9879ade9a30a69bdee4a7e25789b3e8968c070400890183f3acd7c7019db09b8bed0220b690ebb6cdcdb634c4a1e1f482c05c8ebedb81d80704008900000000000000000000040774d793fccf26f2b1a9c50222bda8b18cfcb9b037eed88edfc6a661fa98dfff8e01b0cc88c88007040089000000000000000000000ac389d6d2b3010d9491f7b7cae1b5a0178981d1b5d09eb829cbdef2aacc864fbaddb49be407040089040700000f849f8bfea2d10110afc280f3caa6b3a01cdaaa8c8da5acb833e09299b6ce86070400890407000039bcd88ad9013bdcd9c1dba3f868dcb3dff7d001bce5d7f1ae0704008900001ffb9b8bd1bb012781a9ccf195e7e23f9ab9d7a794d46ee9ffb8d2cc0704008904070600040706000000000000000000000000840000000000840000039100
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 538 0x2285d6a99f0111fbc2ccd8e5e1d420b1ceccfc838a3deffda9fc900704008929bdaccbe10115b7d897b8e184d025caed84a4b2e843e18af0a4d6070400891cd0e2f78501199dc7e285e6d9c428f0daadb8b1d247d793f4bfda070400891a85b8a1cb011dbcb7ada596ed982db9dd89d9dc9a49d298b6cd9c070400890ad799a0b8ad0123edc0e0d0a69ce833c8d1d080b6f04fc3a5fcf5e20704008900000000000000000000000000000000040705000407050005ebc0a6a88f010ac9d2edb1bfbfa08c12c5c2b082cfe2c421b782bdaacb9a3feeebf3a1c0070400890407000026dd9e8f011991a3ca8587aee62c89a0c9dba3ce4fba9388bfc0070400893382ace1ed012fffd3de80a2845494b7d2b4fc0197dcdd8da20704008900002c90c6b7011facf3dcfaf49b8632e5f5eaefd2f05988d0af8f8807040089040706000407208ad9f7cf0141ff98d592f0ec65e2ffbdf4f601a4f38483800704008900000000000000000000000000000a9bcc96a6f10110bca5ecde838b87f61ad7fcc2808580802ee5d3a8aa939854ae9f9bd1a6070400890407000065f9b6c90122aab9aaecc2b3e037d08f8ffaadf661c4cbcee9de0704008904070600040723c8998db10148a2aa80c9fbfa6fb9c8bec9f001b4c9ea8de607040089000000000000000000000591ae9df2c3012ab69eae8cabb5d041b6abde9ca4826a80c6eec4b407040089000004070500000000000000000000000000049700
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 550 0x2bd6ec9bc5c337c4da9eccc10209dbbdea84e6b3eeb01184ada4f1cfcec81edae3d6aacaf63ad5c688a3b40704008919918080f70114b1a0a3e2abedf423df90a2d4e1ec40b88ef4c9b27b8dcc9fc807040089000072b483c30180a9cec102178ba0d6a9a29ef228bde8d19cc2fa48fdef8ee9b40704008926dfc5dc893cea89d483022c8ba7928ccc884da78ea39ee0018baf89c19e070400890000028dcdf7cb028e9fed99021ce68cb7d3beac922ed4b4c6dd92a451e89681a39c07040089040706002e9ae2eb01c3e490f90222caf487d486c2b835ab84dc8089fa56b5c3cc93bc070400892784d79f834193cbe581023ccfa3f7a592905dbe8fa8c5c20197bc92aaf4070400890000040722c9b288b57ca1bc82e70249dff292c2b8e06a88bcceb4a801a3c99b94ca070400890000000000000000000000000000000000004ede95e38dbd35ad9e92a4bf020f90dda0f49a8fc4c218c1fee5f6cdfbf42afe9db9ddffec4dbfc1dbbbb207040089040700000296f8e9b55cfdcde7021fc4cbf9c2b0aed4338ca6e6f5a2c259cbf6f1e9ca070400890407060011ace9dcb6950125efeb99d0e8b6ae3ab497b8bef8ec5ed1a7ccf9aa07040089018df0e2e1fd01a1d5b3b5ff0242b1889998aed666aff3fbd5a401a5efd2c9f20704008900000084000000000000000070adfb92df25b9feb0f50225f0c3f9e8d3f8843ab5a0a7e8aafe5ed385aed7f801a5fae88bd007040089040705000000000000000000000004a300
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 486 0x4ffc91f5011187df8fdda7dad61ee0f1e6a2e7f83ae19ca2f48a0704008922e1ecd58b0124f0becf84dc9242be96dfcedc0704008917a3d8889701288ecace869fd046ab8dabf5e80704008911b6f2e2d9012cccdbead3eba848a1c8d289ae070400894b80eccf0132cd9bbab894aa4e84fac4c48007040089038db0b7fb0138f897d4dac4a451f1f190eb8c0704008927bcabe2c90142b7cfc5bfd5fe57d5a383a5de070400892891dee481014ba097e682c6a25faf909bf3f60704008924effa88cd014febc9bdede8fc639c86e89b820704008914fcb4d3f70154c6bda28180fa6592c28eaec8070400890000000000000000000000000000000000000000000000000000000000000000000009c2b8ffc29ae7010bd9efbae3ccb0d4ae14c2b3d3e39ebcd624fef6aebbf5f80704008904070000228b93869f012ad8b7daa981964aedbceda2fe0186f9d2d5900704008900002ceef6ad011bf1a1f783edd5fc2d978ebbffe29a4f9ca0b18be2070400890407060051c0c58d0121beccacaabb9be633d2d3e7eb8fd453d6f7cbf1c20704008924a0cda4b5013ad9ad96d488ce5ac2ede295cc0192d5d2a0ca070400890000040711ecb9fb81014998a4c3cfb8fe69a1becd8ef6070400890000000000000000000000000000000000000000000003e300
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 656 0x791c68ff1a1d30109b3d7c99cbd8984a210bec8f2aeb6bdaa1ddcfc99f2ac8407040089040700000bc3e6eabd0123a692a897bfea3df29ccdbcb20704008922cba5959301279fae8dd4ecf23fcb8ee0d5c40704008917c19abfa5012cc3d0d083b7b844d5e59aa0fa070400890889ceb68901328da28df9f8e64887c9c0d39e07040089168f91fbe3013abaea9bd1a7b44d929ffa9ed40704008905b0d1afcb01429bfbc085cfa053f5e8c7839c0704008910c6d7cc8f0146a0eeec8690ee57a7ccedb5c00704008923a8dbbbdd014ab3b4d5c1e9a85980bf80ced2070400891e97ccd581014ed6e8889befba5cb2a3a780f60704008903e2929db7015387edf8b18cb85e8b95ba9a880704008900000000000000000000000000000000000000000000000000000000000000000000000044f9c7d10116b4a2f3a689d0f824a7a9fbcfc1de3fd4decfff86070400890407060031f985b1011af4de88b0f7b3fa29c0aeaeedb1f0439fafcaa5e60704008912fd81e9b70130b2ebbcfbcfc24ad1beb5f6880704008921d085fd830136babc8ef5d9cc4ea8f8fd80f407040089228a9cc2a1013fc4f8dec4cbb653ec90e7d1960704008924a1d5b6990147fcabd5fa9efa5b9b85f5e6ee0704008925cff9a185014cae91f0ffc9e45ef2c0bcf1da070400892098ba909f0150eee2efce959260de9de0b7900704008911b3feefab0155c1dc99d3a1c864b5d8a7c1fc070400890000000000000000000000000000000000000000000000000000000004072baebb90af0139b1cea5a1bab252c4bce9aeca7fa499f8e007040089000004070407060010c0e7f28191013bbb94e9dbc3dad24badea9e8780e663b8c2a582c607040089040706000000000000000000000000000000000000000000058d00
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk80 (.nil))
      400 408 0xac3fa90c2a9010b848793e6c3c8d01589d4adbc9dd22c9cd4d782be07040089040706000407060002c6c8d6f1cbad0106c4a5a38afa83918e0be3d783e1a2a68016c0abffc5a4e2070400890407000001c5d0dec7011dd0e9a3dde9f635b5e1edbed8070400891ada8a96c301209dc8e8d8fcfc38c1eff398b40704008915abb3f9ed0123eaf2b2eda7f43a87f6f685a2070400891280e1c9db0128d4b5e38b9fae3eda8bfecbec070400896bb086f7012de0888cfe988041e69a84a5c80704008918dcc7a39d0135b0dbd8de83b246b8af8cec9207040089118dbdf7b5013cbbcbaa90ffc64cd0cb989fca0704008904afdceef1014093cbe78cd7f84fdcd99df9a6070400890aedbae5a30143f886bbb5bdbe51a2e0a0e694070400890eeff8bfff0147ebf3f6e4bdac54aeeea6bff007040089219bffe5c9014bec9bc9c0caae55f4f5a9acde0704008917fb8cc6e50158a882abd7c0ac598183af86ba070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk78 (.cons blk79 (.cons blk81 (.nil))))
      400 458 0x3a6c5e5a3e10102bbd8b9fdea96eee40596b7c181dee6b80b9d92bacdc4f21b8eebafacd607040089438e8ab5f349d5dfc4d10206fdc5cef7fae4d20ed2fd8cbad5be1fe3dfd5cda40704008949a9f7c5fd18b8d2c1ff0208e59d9be5d481fc10e5d8a5e8b5b6239ee9c4edf20704008904074482a0968516d68adcd7020ccdeed9d0c3dccc168de59692bb8427edcc83eeda070400893e82a78bb92ea9a5dd93020eebd798a4c489b01885fbb995f6a62a94fda3af8e070400891ddffca7d723c8c2919d0211ab82b8aa9ccdf41ade8d8286c1ce2ba8d5f38fa8070400890deda1d88104cf8b9dab02158bd6c7f2a9bd841eaad78ce591ec2ee3dfe2aff60704008903f58df19534cdb683870219eed7eec7d7edb22290deeaa79692318b9181f0aa07040089040700000000000000000000000000000000000000000000000000000000000000000000040704070600040706000000000000000000040704070500040705000584ace7b4a50107ada69eb8f8f386fa0da0fed0909085b419aa819989e59e3592f3e989fa070400895d9ec2dd8747a99588ad020ffa8fa09fa9ba981ce1c8c8c6f2a636f9b8be98c473a6d9939807040089000000000000000000000000000003c700
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk76 (.cons blk77 (.cons blk82 (.nil))))
      400 646 0x487b3d6e389010288a5a7e3ccf2e2fc04aaca8c8ff9beb009b393ddc7bdda16d9ddc4fc9e0704008902bda388a72af085a88d0202e8b395ba8d98ea8805b0c397e5b9d7ba0ba4e381d4f0c618beb6a1fdbc3b91f6fdb8070400890000000004d8fed5a9ed0102a191b792d6b699e804dedb918bf4a68c0aa4a0eac0f1ae18eaf18da6a207040089040705000407040705000bd9c3d7af950105aee4a896c9e8e4aa09d692cc84d2cd8412bdb4dbe2d58e26e3beadd7aa0704008904070500040717eaabbb91010eb0a9e7abe4e6fa199aeff0e8eac22db9bba3ddac56e9fae6c607040089000004071aecd289ef0112c894e6d286e9d01e89fe87c2c28634ded4a29cee5f8a99dca007040089000043828adc9d010cdecea8fefdd7d7ce13d2d6edbdd4aacc1feab59df8fbca37e8979a9a92070400890407050000000000000000000000000000000000000000000000000000000000040703eef7a1cb0104f3deae9f8685a2e608ebd8fed19b8ee810f285db80b3da23b8dff5c1e64cf2b89d9c07040089000000000407040705000583fbb1c78d21f790d080af0206b18499daffa9ecc20bc0fafa8980cbac15fe81e99ae0c62e90e8c5d7c207040089218fc188ff010debbfbbabe093f018f9d7afbed38e2fd5aec7cfbc6482eea4f00704008900000407040769cc8787d772bdb3c59d02168ae386cbe793d823e48bb6b6e2fe3edeebda96a6718e91bfa80704008900002ac9eeb88bd50e98cfbdaec7020f93eac898de94e78617afc6a29cf2afb425ef88c4b5a5e242b2fbd6d2ea0704008904070500000000000000000000000000000000000000000004070407050004070500000000000000000004070407040004070400000000000000000000000000058300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨41,2,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x20be88bab49f0104f1f3928aaff6f6d908e8b0f790f3a0a310ebdbc8ecda9d23abbbf9b1d907040089000acd8ac2e5bed4a7138ec986eb9fe524c285ead6b34ccfead5a707040089000000069fdce2f380dac8ad0afaa0f5a6caf19513e081d3bcc68725ddd1be84e90704008927ecd4a3f1010dc1c6fab492a0a917d8d2aae5f9b12adba6bb908b0704008907a5ada7d5010ff3ecaac0e9c7e519e2cb88f5ff9f2d97e9a9f8f7070400890df2cfe6fb0112ca88c59d92cdc11cd3b0d28b82b72eb68ae1adad07040089118480d9fd0116cd93b9aad1f7b120c0f881f5b5893290ef87cacf070400892d90f2a4c1011bdbf7cc9ad7faf324c9e7dba9e89334cdb1f6b3bb07040089000000000000000000000000000000000000000004071ea6befaed0110f5c3abaab5f78f1bb4d9d4e591d530889efc8ffd56d3aee8df07040089000034d88a89a9b7010bce88d6a4feaaa8dd11f3e2998fb3b3ab1d819f8d948bf932eef293c8810704008904070500040713efddc4cf011a9aa1c8b8ebcbd525d88de0ffe2cd3a8fcb98d5fb5e9681f7a9070400890000000000000000000000000000000003a700
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨67,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 446 0x33cba8f3d1cb010b8e83bdb6df9cfaa6128085d1daa8efd01fc7fbedf9c5e838f3a99af9d6070400890407000001d095a39301179383e5c3fa9fb025c0edebe680a641e1f8dae98e070400890407060001b6ca94b3011be6c5c9f8cdb9e22aefeff6d49ae845bbdfbd81ee0704008970c7b2d18b0130dda2e383c6ea4b92f6b2f7c079e18bfe9607040089000004074cc3bad4bf013cdff6ddb0feda57afadd18bb20704008922ff98c0b50146f0e091dbf9f05dc4a590e4900704008910e7e8bb8d0150a4f4ada0b8ac65e099e5dab80704008949c9a7aae9015597d29981bac269ee949095cc070400896fb7a2c48b015a9af5baa1ee946bf591a5b396070400891382e5dd87015fb2d0f38184de70838bcfeeaa0704008966e9aaf4810164daf1e19fcce4728a88e58bf40704008900000000000000000000000000000000000000000000000000000407040706003ea4e4a0ffd3013db6ddc4a1a694fa4decd386d5a4ee66dd9d8ce0ce070400890407060004070407060014cbbeb9c3db0158dfc1dfe4f8feaa6a94f9dbedfed80183f79edbe4c607040089040706000000000000000000000000000000000000000000000000000000000003bb00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,2,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0x1e7e1e5cdd495bb8003e6a9c4b5ebaf84089f89eb9bed9613f48e8cccea070400892bc283ca8501058fe1b9cdfde5f60ae08385bce8b217a9a2e6ffc0070400892bead2dd8b0106b9e983abe49bb80ca9d7f78cfaca19eec799b2960704008904072e8efabbc30109a0bdd0c3b2b7c8109cf389d8aea01da0a2b1f5de070400890da88e8ad2d3d9010685d8f994f9ca8ed209e5cab8fcd6e7e4119687e5d3ccdc07040089040706001aff9cf7c1010cdcd59b80ef89d013cfd6d7f580821fe5c6e4a8b40704008936d99484a7010fbdbe97a7e088a016a1e3bfdd8fe822aaeb96db8a070400890fd3a2e1b30112fdfd8eabbe83d61986c8dce8f1b62483d8e2fcee070400891be6b8e2b10117888fd494e6e2c81d9da6ed998ca426c8fd95afc4070400890407040724acd8e1b88f011fd6d9988a9aacf42599bda4bfd3d82cbffce0a5e2070400890407289a97d68d8d01299a8ecf9ed4dffe29c3d2a1c094e82f85a192d8b807040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk85 (.cons blk86 (.nil)))
      400 420 0xdb5afcbf4a2e01c93d596f1e43d8a8fc9b60193c1c08a070400890000040704070500040705000005b38eb6d29cf8c4fe09ddf9c7bbf3a39012cca997e8f1922782e381dbfe0704008952a593c991010bdbacca9ebae3e4158f86ba8f9ffa28ac84d88de054d481b8e40704008900000019b2f5bf83bfb62de4e7d2fd9857bce2d5ea01b7c6eeb6070400890000000efbe1feecb5f1d01a9f93a2e6b7e82fa7f7bcf7d65ab1c5d7d40704008904070500040705006bd68cb2f9011be88786f7e2dfa02af29aa6ba9ff245bfc2f5b2c479edd0c1bc070400890407050004070500040704077cdcecf8cf0140b7b3929aefa85cd5b6edcdb0018ef4a9b5a207040089000004070407060053cebd9ce8f10142e1cac4ee9ed28854ce85e09285e46fd398df99840704008904070600040704070600000000000000000000000000000000000000040704070407060018baf8f7b1f701488cb7c5bb978f965bafb8b9cee6da78c994b1d1ba07040089040706000000000000000000000004070407050000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨79,1,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x1dc984adf10137cac0a995f9ca4589a9b4b484070400894987dad2a3013aeea0edc9a88c46b4f8d39cfe0704008931f7ee90ff013e9fafd9aec286498c9790eef20704008926ce93ccc90141dba1b08cd1dc4ab7e6afd7ec070400892c9980d1e5014cc1f5e8bcc3864d8f84eda9e0070400890ecac8d0eb0158c3f0d3d7dcbc56c0afc588b60704008924e592b187015fbaa2c0f2e4e25997ce82daaa070400891bc4ac9aad01659bdef0ac8f8a5d9abbdf9598070400892788dcf9df016e87cae4d3f9fe5ec68afdfe920704008912a4e0f5810177b8fbadb4fe8a65a097988af4070400892189b1d2b3017deafcd1ac9de266cbe6b6f3ee070400894ec0f4d1d9010187e29594d4cfce6aced493aedc0704008913f6f8fde7010190acacf8f2f0b46ed1c1efe9ca0704008911f193bfe3010199948a9db9c4a271a8e0adbbbe070400892abed086890101a48bfe97f0d1ce75abce89f6ac0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],79,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk88 (.nil))
      400 485 0x53fcfedb0117f1b1d5ec8ea0f422ad929cc598dc34fd91a7b1c6070400892aa5bedff70127d1c2f5c9bca23980e09f83ba0704008923c2b6f69d012e9fde8acaa6883d83cdfbbea80704008908a5e2b2b50134b1c2cfdbc0e442b28af6e2900704008900000000000000000000000000000407040706000cdfd1d28eab01288ba9c1edc4a0c232e788a0e2a1964385aec2fef6070400890407060004070407060012abf1a2b6f30139f5c687d59cfef245a4c5ba9be4b0568d8cff83ae070400890407060004073fd0a8e3cd014f95d0e7a5e1be5cfc85d2c68a6f9bc8c5f80704008900000407040706000407568ab2b8f70168ebb48ee2ccac69d58997faba070400895ec5f5d7f90179a6c9fab3aece76c380f7ccbc0704008905c5e1d1ad010182e586cfa0cdc07a99a392f698070400894e8196c98f01018ad7bbf387f4b87fdad6bbf4e2070400893daca2a6f5010196e6a1c8d2e9940181c5e7c9c9d00704008900000000000000000000000000000000000000002e99c8e6bddb016d9aa3cd9bce95fa6ada958df1f8a06bc5dae8dac607040089040706000407018bc989f285010195d3e4ced5d992018be9b09cd3da0188cfc1d7c00704008900000000000000000000000000000000000000000000000000000000000000000000000003e200
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],107,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x48cd93efa90139d1bfcec4da9843d7bde4b98c070400890fdc8cd4cf013cecc388f4f2b244f6b386d9a2070400892df1a39ed30146ece9adcec19847b49dcb99ce0704008934f3edd5dd0151fcf8b2abe5d2508cd2bafae80704008943a88d8ce10158b1dba4b6b69c52cabcffbb94070400891a87e2bfcb015ddccca38094b456a79ce69bd6070400894fd9f0a8c90165f4d383ede3e057c69288bbec070400894087b79ad7016ecd8d8182bdb45de0dcb3dcda0704008902e5b9d5d50174c2c796baa59c5effd1d5fcf0070400892cabab82bf017ddbd380ab879062dcb1bcddb2070400890686f6c281010185d4c5c5a5f39a66b991a3bdf40704008931f3bad1a501018de8e5abc5e2dc68f6fbe7fea00704008935a7809f8f010197f9898f8ed5906cd3dbcedee20704008930e7f492d101019ef4c482d2d09870b0bbb5bfa40704008910948ec3f70101a9c5b9d2f7caec71cfb0d7dfba070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk89 (.cons blk90 (.nil)))
      400 428 0x185e2a19b0103d2a4f7e4f68d8807f3cdfb99eee2138b90e8ab8607040089040706000407040706000407060068eee8b30107b7ee8addd5a2a00e9abda5d993c21de7e9c4cdee070400890407060048c0ede301099ef7c892e2a49a10d4cec4e2de941fea9fcbfdbe07040089040706005acfabe3010c8e98f2efb2ede8159e938de6b2c026a4a9d4afbe070400893edacdf4e90117909fcdb6e8da28c6c8f9dea2498dd2ebcc0704008900004ff2adeb010f8dceeea9849fc818bcf9a5e4c18e2af5b1cec3b6070400890407060071eaf98b011292a0ade49cfeea1bfda78dc5dfc02daacfc89696070400891be985fced0120cf88bf9983b232a6d484f6d8070400890af5ab8af10124d9efc187aadc34e4bec9b7840704008934e8b488db012ae9b882c1f5e638c19eb097c6070400892ad18ca5830130c1878c9099ea3dbcf3b9989e0704008926c682fee70133bbe1d092adf43ffaddfdd8ca0704008940b9b7dae50136c0b8cbda83824199d39ff8e007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨41,2,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x21d5d3858d0105f8a5e3aefce49c0adad690f1c48214baccd5e0b80704008901a99ba9f301078b99f8c4b88cf80cb6db89da98d016b3e1bec8ae0704008927e184ea9f0108abf288d3b4938c0dc2a0c1eeeb8a17d9efaf8dd20704008905f2cc81d10109dfb5a8bf99be800f83dd82a6ee9218acf6a7b0a4070400890788f9a797010bedd4848faad2d01186d99bbfe1981aa68b90989a070400891df2988de3010ec59682c2a7f7a61397fdb1c189861bcc9980ddbe0704008918ffca9ac10111d58dccaf9587f816b1c7dcfdd6941dc5ade9c5b40704008909a483ecb90114b3f4afac89cbae19adef87f197802091c9cacffc07040089040713faa29ac7ff0118a1d0afd0eaece41cbefcf4ffe788228adeb3b7f20704008904070ed7e9f788dd011fc7d1a39c9e8ece1fe7b8dbf896982483f39c9fe8070400890407108a8eddefe7012deed4eaa597d3a02aecffebdbddf829efb1d6d7ca07040089040704070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨31,2,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x46d9e1e5f701088097d7ea9d92c3ba15e5a2c6ac98f3dc40eef8daaaa0ae01cac1b18493b605bcc9fcd3ba07040089040710d9caefc10131e1bdb3edc7a99c7896f2beb8f29802c7a5ebc5a5de07cea39fb0b40704008905b18898bb0147b8fb8988c3bbae019afff5a79980f402f6aba2c6c19007fbbcd399e6070400890064f9b5c9c6c1d4a001d3e9e5f6d581a403cbc793aefff608d5efbaecca0704008904070001bf8bfdc1b08df5f602d8c0eef2a0d2d8059294e19d92aa0ae587f1e4f607040089040701b7fabcb8e30102b0f8e0e9dcf8968e03ee8af99eabd2e806e2abdf8cefc00c99edc18abe070400890407049a89ae81a10103d8accdb5f8b0bce805a7aac9fa94d6f00897d2d08fd5e20da1b9dcc6d4070400890abe84d4d0c70104f2a6ca89f2b8a3a006babae9d5d189c009a4ceece9f3880ea985f882ea0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188b48080b58efa02f3bed1db809c08d1ea8b85ee1afcabfcf65da79efa070400890000039700
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk83 (.cons blk84 (.cons blk87 (.cons blk91 (.cons blk92 (.cons blk93 (.nil)))))))
      400 585 0x16af84d2d4b9010eafcab49cb089aa882791f69beb9e93ee74c1a1b28fcae402ebdebcc587fc070400890407040705000407050004aab2cf829189011bedc4b3d7a3dd85d443a38d86bd86caf001b79bc1bff7fc8604a1b193acbbac0704008916f6a9bacb01029cbdc9cdd2bec405af869c83fca00ecf8e9ba8d60704008914889f8db7010384e8d1a5ddccf406cbc4d0f4c8e60ff59c8bedfa0704008929fcf0c4d50103f69ed1a0bdb5c6089df0c5e3d0c211eeb0f4d5f00704008923c4b6b4bb0104f8bf93bbf3b2e809b8ac9dc6bfda13e7c5ddbde6070400890000000000000000000000000000040705000407050004a0d0d584d3010189a994e08af890d602a9f5c0c5cdfbec05cfc081a88ea80fa7bed5a3ce07040089000398e1b28595c99c06f6e6e89cc8de10dddba9cc922dc8e09a8407040089000000000000000000000000000000000000000004cc87c5b3b505b5c4dfd2e70216ffb8d3b6e59190fa37c4d8c29ef1eabe01979febcfd1b39803c29da5c9aae20afdcbebf7ca07040089040704070400040704000001aad3d4c9c4b6c4a102f29dd1c29fa5ff06fe92b8e6838b13838ee9d4b90704008925e389b0950103fbb7d8b48695ef08ccf0929ebd8914e2dc8f88ad38c8e2aeb70704008900000dd49c80eca7010287c08ea2a3b88fe704a8f5defebde2eb09afc784a88cbd16d184f4d791070400890005ccfacfb2caef9d0be0b7edf8ead919bfeeaba2a73dcac4b89307040089000004070407050000000000000000000000000004070400040704000000000000000000000004c600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 717 0x398e9cde0f4db84d505ccec838aaeeafd0a8caba7e7b5df13a4f8f9f3b107040089040713e988fcfd010890b4fad4cdfccd0d95ddf48df9b7178be7a581cf070400891290e986d30109bfa8a6d39bfac90ed29c9ce1bf8f17dcdb8cc9d50704008925b4d69be5010bc6cadfdbf2cdb910cec0adcef9d119cfb6c3a1e7070400891ec8cbb0c9010e959f9a86aac9eb12d8ddfae4dd8b1af19e92b1f3070400891fe68a9da301119aee87f6b0fbf115e7df90b0d2a51ce3f9c98a85070400892098f5f38b0113f0ccf2a680dac318da9cb9c4adc91fa7c8e7aa9d0704008902aad2b7cf0115f4cdfec0dfc0dd1a9b85fbe8fbe320c9b0b6baa907040089079aedca829d0117d1c9ebcb9dfb951be0fca58c82a1219aa49e82af07040089040714a5a188ccf7011edfbe9d8a94dea31efebcd9e3f8d1238cffd4dac10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000040710c0f6dae7ef0105f7ddbad1aecaea850993d0f38cf382e30eeaabcad8f9c11a80ccb5e989070400890407050004071fb6e5e889010ddff08483abedbd13e3879e9ed8f51ebfa8bafcb30704008902eb81c8bd0110ee98f4a2e48ca7169ff6d29692c71ffff2c5a48f0704008925ffd9b49f0114bdf5d2fbc4829519faea819cc6f922a0e1d4dfd9070400890407040706a9cecb8da1011c918ecbde87bca92184eab1819f8527c2e4f8eadb0704008900000000000000000000000000000000000000000000000004070da1fafa8b01129ad5e1b180edc51883c2fdeeeda522c79cdedd9d0704008906a6fcc9f901168fb9b8be8dc5a71c84afb9d2c1a324ff95dacac307040089040704071dfadaa2f4c7011eb0f0fbe7bc9cf323d6e1b6fbedb72ad785a69ef1070400890000000000000000000000000000000000000000040704070500040700000000000000000000000000000000000000000000000005ca00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨43,1,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0xee2e6e381010491aba6c58f8a8f07baa6b3b9f3bd0e9f91fb90fb070400890407088bccafdb0105e7c08be1d29bbf09b4d4b3bbafa510c0a3e380cd070400890adbdadfd50106e4bf91d1bf81a30abbaebd90978d10fa8dde96f70704008906c2bfccb30108a0d2e9a0dcddb30befd684d7aadb12a7cbcfd9f507040089159ddaafaf010a8fe8d2dbd4a6910dadf8f7daccf1139b9fc686c907040089068fb8c485010ca6a2d7aed4b2bb0fcb8ee78ee3a714c8ddb7c9c70704008909a587f1dd010e9ac2bdb381caf911d3f495cfc6a316b085a4a2ef070400890df5e09cf9010fd4acc7f99590af12dddce4b683d917a3d99acfc30704008919bc9990bb0110f2a2dbaeffd9b713eb97939c978b17ddc395e5ed0704008904071393e1e391910115fcc99bc3d0d5991692dbf7bb8bdb198b8187a8eb07040089040701cf81fbdfc3011ff7b7a9f1f285c31deaf58c85c0bb1d93badbf1e50704008904070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk95 (.cons blk96 (.nil)))
      400 408 0x3acc2ffa0cf0139f7b0d29ef7a9c1018bf4ebe8b7b18502fd85829cb4df08eea0e5efa907040089040705000407050003a18d9c9f95a5011da6e48ee79ba6cedf3fc9a590f7e4b9d90199c4a9b092e6bd03a2919ca18aa70704008900579ceb97dad5f3a901bd9e82c990d29703c982bbabe4c309dcd2fbbe810704008900001cd38febd301028ed9deb6a79b8704cba4a7fca9d10b8aac9cf4d5070400890884dbfce90102ddd5e0cbefffb105ddddf4d3d5fd0cb7ea8eb7d30704008913e6dc94e70103b8adf096d68feb06c9a487fdbbb50de5a7fffad107040089000000000000000000000000000006baaaa9d6df010186d88999979b91bf029acff1dcdad6a304e593a4a49fe50bc8e8c4a799070400890002eebcf1c8b3f4c50680ffe1db8aa10d84aaf097ff1fbd97ed8b07040089000004070407050008b8d9c6c5970102bffaf2f5a0d99ea104c0ea97a4c2949b08ce80acbe8fc51288b38bc1a1070400890005b5dfb896c099ff09e2d990c5b4cd12d5b1f5c9ab2795e6d2ff07040089000000000000000000000000000000000000039500
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],101,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0xbbca08ecd010bbeebce9ee3c5bb0ddfc1aa9488fd118ac9ddb2ff0704008914a1e885f7010cb2ddfb9c9698a30ec7a987a6faa711b582bafdc10704008908e7c890e3010dcbc397efdabaf90fb2b7dbcde9e91289f3f692c50704008907edb6e8c501108ffb9abfa3a4bd10a09bb5f598b712b4acd3dd8707040089040701baea91fc9f0117b7c8f3f2d580ff15f2c29fd5d29715b2ab9dfbd9070400890407040704070407040709b1a1c29d95012be7aa9cafa1b9bb21c9eadadcf8d11aaefe99d9b7070400891bccda87a4ab01309feef7b28ce88b23d9b6d9e8b2ef1baea8b2b8fd070400890407040704070407040710b69fbab1a1014dafc6d490848ebd31e28fee89839f20aafbae96db0704008904070afba9e28997015fdca88ef8eefeb536f8dbf3f5829f21aaa5c6f6a10704008904eba894c8fb016d909ae8db95eaa13dc4acb8e583e723a8f9f8b5ad0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,true⟩,⟨29,2,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk97 (.cons blk98 (.nil)))
      400 432 0x1fed8fe5c7010487efae9abae1bae10c8bc2c887a8fbaf25dfa48cd5a5a70182c9cff4bbe3049b938c81f1070400890011f6cbe4a6a4cecd35aeb4f7faf2f301a6cc9bf3b1cb04c0aaa2a0b712cbd7e89d070400890000006d949fa5f8bac3fd01bfb3a3cba5cfe502d987db99e2b705939c8de0f90704008900000ca8ae8e930102c38dc2d095988704e9a3b0facae90a8fa2b09695070400891486ff87f5010384b2e6f69be09b05bc9ad899d0d10ab9db8de0d707040089040710cfc9ba970104a1c7c1eaaab08b06f3f8ddd9d3990c8df6e1d5a1070400890a9ff4f0d90104fda3d8fb8185df07d6e5a884d1e10cb8afbf9fe3070400890dc994cecf010687adc4f9a3bdaf08db8f9487cbb70db7d9d7ffa90704008910858ee1fb0107b6eef8bf9ae3d509e6e0a0a997b50e8ccb9394ad0704008910b588d0c90109839b8ca9c1ac970bb883f6a2eed30f8bf5abf3f3070400891388e28281010ab6bbc4e6aceb9d0cfaaed381d6df10b5d8a29dfb07040089000000000000000000000000000000000000000000000000000000000000000000000000040704070500040705000000000000000000000003ad00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,2,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0x7ecb8d8bbd0102b0e68ac5c8dbd9b204a5bf9fd0acc7bc0899e3e8aec1f6119ae8c3f4b2070400890407050004070bd3b3e9f30106ca9cebfcc897820bc4e3d5efba8a14e6aea3e9a407040089068a9bb69f0107dfb0c5d1c9d9be0cc6a4c3bba1b81680c08689900704008907828de9d101098683d18283a29a0df9f081c8c2d016cdc8f799860704008902f597c597010b80edef80bdf88a0fea9cc9ada3e218b4e3cac8e80704008909f280dbe3010dbfdbc8dbe5b68c11e7efcc94ebac19cef5ace8d407040089000000000000000000000000000000000000000004070aa3d8f2e10108bdd3d9c4e2eda80ddf84afede7ae188caadeb7d60704008907c9f1c1af0109f49387e8f5e8cc0fa3d9c58fa69618e0dd9dade00704008904b2a4a5e9010c86e9de8d9eaadc11aaf2d6b8b7841addf4da8ffe07040089008400000000000000000000000004c4e4f7850105d3d7afb7c690e0b608dc8599ac83a4c40e90a2aca6f6d218e2d4e2dcda0704008904070500040709ef91f2a3010d8ce5cd99feddae12ebc8e3c3caa61d8785e9d79407040089000000000000000000000000000000000000000003ab00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,2,true⟩],29,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk100 (.nil))
      400 424 0x33ffcfc6bad8db019ae48ac8e79d03e39cadbde50d87d7dbc935f6b8cb070400890053f1f78a95bece01e4bbdce7f98805a88b8bacb210cb99a09a39b18ece07040089040704070400040704000001e18481d8bcd89103e89a888183cf099b87b2de9b198b86c3a94ad6bd8707040089040702f9c6c6f0d5010180a8ccc9c1adfc80028da0ddc49c848404c892f8bd9c960b82e2f09fea0704008904070500040704070500000000000000000000000000040704070407268db4f3ad0103a5f5f3f18ecfa1f205abcf9eccab90c409aed6ab90afbc10f0fee6fee20704008904070000000000000000000000000000000000000407040004070407040001d0cfeaf6eb0103fe99dad6c2edfed806feccd1ebeffcb00ccce68e91e6ce1889959cf5fc070400890781e49f98d5010592dfa38e91e495fa08abaac98bc8c7bc0ecfbeafc08ef41aadf9bacbea0704008900000000000004070400040704070cf5b48aa7010beee8c081fdb3d6139ceefeb3e8a021daf8fbb9b8070400890000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,3,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 559 0x14f8b199850110d6fd9dd1e1bbde8622fffa98b687a3824bf79ccf82a5b001b7b0ebe0d2dc03f3b684e3da0704008907f8efe2d90af091f0f30233ebc2f79890e5ac6ce3dc97bd90a001ebffb2a5f5aa04b9f9da89ae07040089040762afb4af95016290898ffeeed3aa01b0f3c1909ae68402d1fb9ee7c88e05c595bec6aa070400895bf49ae6a31ed1b3cce10279a2d8ceb790c79001d4d1efc591e1a802ffacebabc29605dcafb9fb94070400890481a09d9add03c2eaf6fe9f02019ccabdd5ff969ee201fdd9f2c0e6add403bcecc3c2a3cc06a1fdac99d207040089040703bedca3859f03c5abe9bcb50201f2c4cfe0c0d08fd402dce8b996a6a5bc0499f7b7e4d9e606e7cb9eb890070400890000000000000000000000000000000000000000000000000000040704075785f3abef010184828b84c4efa1ec01e7bdc2d8ced6a403a1a8ccfbd9ba069da1d096a00704008901d58b8ef9910101aaba9babb7ff9d9602949783e59586e003e4a1aefce3f806e984a29ac6070400890407000000000000000000000000000000000000040702c59980cf930101a4a0a2a6ee8bb28002a080bc9385b59804879bf1ec9fa607dff892e7c4070400890ec8ecf1ed0101d489b4abe2ba98b202d7ceb7d2a1928404dabff1aca4fc08be99849da20704008900000000000018dcc3a88b089eebe2d90201db81a396beeed7cc02e2ed80a4b8beca04ee9aa789c59208e1dcbf9ddc07040089000000000000000000000000000000000000000004ac00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,3,true⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 427 0x382facf8cef84acd2089debf2d488a1c418c182d5a6f1e64cc1d090c7ae0288d8d3bcd20704008904070407050050c8b2a9e5b101068286c384c0e3d2ac0ec3dfba8686dae827c8ebb9a8ff8e75e4ddceacc40704008904070500000987b4e1fdc2d6a4c413d3aaf0e2e0f5d62fbae2ddd1c3aa0181a087b899ec070400890286c499e6c3011af7c3d59898fae63ab7b1968db89c018d8fb5c6a5980380a9fee2de07040089000007998bbd8f0126879ebdddbea5a84fedced3af97cc01ad9fdaaeadee03a2b4b680e207040089040704070500004885a6e1f7dc93ee0181f0a985a5ada001f88ff2daacc20488d3dbdaee07040089040701c7c99fb6ab0172fba4d5d4dba3c601baa2bed3daa2b002c6ce8192e2c804cce8ca96f607040089040704e28ab7d8b90101b289d490e0de9cb002808df1e799c0f8038afb99f5c1ba04fff89d83fc070400897d9690ccef0101ec8ef7afeddecca802b7c9e7b5f58cc803c08e8dc6acd005b387eff182070400890407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨19,1,false⟩],21,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk94 (.cons blk99 (.cons blk101 (.cons blk102 (.cons blk103 (.nil))))))
      400 492 0x440000850011b99ef8b4b8de8da936bc899790ff969101bcb7ccddeed785068a86cdacee8f1aea94a9a2d30704008900618ab98199f5f6a302af8ae0e7d485fb0898c0f1c0c5a721e9a8e9a7ad0195a4dbf48907040089000000049a9ffefce0d9b90d90b1f6c785a12db59ef0cfd501bbc387e1bf06bbd8c5c307040089000000000181928fd5e70101e0b7f79689ccacc1059c8bd9e8b4b0cf10a5dfecd8d8c738afc8909e8301e8e1a5d7d1070400890007dc9dc491b4d1ad16fddaf1c2db9347dff084dfeb01f89b9fa1d70880f0befd07040089000004070407040001dec1e3b0ef010adbcfa3fb819792f7179fdbdd9a86f3a13892d1baba8be50198f48eee95ff03c79597b38907040089040704000000000000000000000000000000000000000000001ca987f7f1909f58b5a292af9702b1efd0889309eefaa9c12bc6b6ad0704008900000000000000004b000085000693a5fce9f9b8d11399f3b7d490f942b781c0c5cd0292a59aedc709bad4e4eb07040089000000229ce1989789bb6aecc293a5d302f1d1adbf9f0bf69eafb534d0bfb10704008900000001bddffeaecfe104d0b1f4d3891081acd59d428de9f702a3e4db0704008900000002dcaebbe3b7b5088cfeb4f5ab19a5b6aec357bfdecf02e9a4850704008900000000000000000000000003e900
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x19ffbf89b810106e7f3b4d0c7ac8ec910b9dce28feb8ca52ce6ded7be98db0185aeed99a1a103a0aeafb8f90704008904070000028efba1ffc9011bbea29ba8eead9942b0f9a2cac4b501b4e4cfdbbacb049a93dbb6f107040089040705000407050004070029b0eafdcdf6caf159e3b8aef0d3d301d8e8f4e7c7c704cebeb39cd90704008900000580f58be5010180caf6cfbab3e30296fbc0a1c48905a1dcfe9be5070400890de0a398bf0101a689b0e081c8a902dcbdd3b4bdfd05f483cad3b7070400890dab9daaf10101d18fcce794bbdf038fc28d80a78506c6aa978b890704008907b6d9e9e70101fbafa4b3c6829b03c59692e0c4bd06e1e1db9dcf070400890583dbc3990102abf59cbe97e78f048df0ce80a9d707b488a7d5a10704008900000000000000000000000000000000000000000017baf6e4a2b6b0bd95319d9cf689a4bbd96ae6bab49ce98b0281f7b8c4959f07040089040700000001adeb92b685f0f502ece2f6b2bab90697afc8b9ab0ef79eacbf070400890000040704070500008400000000000000000000000000000000039800
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk105 (.nil))
      400 479 0x4070407028ab7cff4d7010ba1ba9d8c88f2e18617d0d8cdeb94e28233a285d4a0f2b07be7faac8bdc02d198b1fada07040089000000000000000000000012d0a3c6e0ad98db2cfea0ddcbdc8f7ac287b88a8102ecd9bceba308f2c9a4eb1ee2ec8f070400890000000ed0948fecf4d39a8d1fddd0c58ce9c5e74cd19befab868b01d0dabbc7dcd50704008903ea91e7d289012db9f68e8986f6b762cdf7c7dfc9c501ee9394d6aab10704008901baa4e9c9eb013ada8182ac85b4e57b978cd0baebe9028b9ecb9097bb0704008904070407000000000000000000000000000000000edbd68983013db8c4c98fc0db810180f6d0f7ee96b50297daa98ac5df05a3c1fde4a307040089040700000000000000000000040704000407040002f8cadcc0cf0115d2b2ce9ce8a4f0ee2db5a4fa96d8de8a62c3f0dbc0b5c801edfaf0e98894058887ecb9a2070400890040b6c4e5c7b3bee40187989aec97f6b802a5a5ab86f4f205c4a9ef9cd60f8987e88007040089000015c7f7d0b70149d69a9093bab8b0019acbfc88db97f402cfb1eab9f9e606a9ffcbfafa070400890001c8ba84bcb5dac603a4cfe7e7d9c20790c581e0f0119bef909c07040089000004070407050000000000000000000000008400000000000000000000000003dc00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨29,2,true⟩],37,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 503 0x40741f5b19ee0d30105eef1feb3a1a3a4870e95bcacb896b3ab26cae8b7d4f3b572edcbdba3af07040089040705000008eabf9b89a497f7bf1394ccb2878fcbdd2ea3a0abcdc9e97e83b4d689d7070400897ed7c6e5dd011aa1b8f3c59dddf538fcd087d7a49f0189ccb0b998e302f6ddd098fd070400890000040700258d8ea1b0968ab34dedacceb6f5cf01a8f3decf848d0397f5daecd907040089000004070407050000469c86a9ccaffeed7ecbe7acabf8db01f1ecc3c3c2d903fbbdfae7ed07040089000000000000000000000000000000000000000002b5c1e0a0a30108eb85f69392e8c0cd1395e5e6a599d1a72ea692eafbd3cb7e8ba5d7879502f7aac6becf0704008904070400000de0b694ebc499f8ab1cee80abddb98aa73ece8de185a79501979ae9d785c1039be781ecff07040089018cc2e49ac3c9010fdce1aeeff8a9e0a320ffbfdc88a2a0ff47caebeee4b09d01acf190caaca907040089002ae4b4bdfe86c3ed59e3bdef97989101c2e2d6bfa7b303d6b1f7c4a707040089000004070000000000000000000066d5b1e6e70117a8ff9a8ac690a0b72cc6d6ae8185fccd5dbea2a9fdfff101cae8dbeaa2d303e9e9cabac707040089003fb9c094e5d2ac95799bda8cfdb49701feadc5badb8304a7e9a885e90ab4da8ec507040089000000000000000000000000000003f400
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨29,1,false⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk107 (.nil))
      400 438 0x295f9fee3d1afc29105f4fda089f3b2af11cdaab5e7f29d36fae59bc19501be90c9b291069186bfbf070400890002bf9a9bde8df9fae706e5a9b8bc9b8db9149be0c8ebe5bb3f8eebf6928301daacb78ae707040089040701c18d8fb691010aefd1e5a980d7d51dcdffb7abcbab5891ecb9c991029395b09de90704008900002292b1a482a50104fbef9bcdc289bbed0bffd7bbb6b0bdb920d6a4d5cac88761a1ccb4aba507040089040705000007bdab9982f3c1b9a5109cf7dfc0efe0af2797ffb1c3a8b36adccacafbad070400893cd2e8eddf01169ecc81e2d4ebff309fd4d1f8e19d74c2e6fdb9a902bdab85b29707040089000050b3b6c6d195010bc691a2c7ebe288a7189dd4c090baa1d334c983a0e98fd97efb9dccecf507040089001fb5e884e2a5d0f941f79badd6d38d018f84e6dee0e702d9b9be958b070400890000040704070500003bbbfbf4a4c5b2e76b9afe848fb39101cce985e5bdeb03ade4e8bde70704008904070000000000000000000000000000000000000000000000000000000000000000002a98cbc3e6a8a172f3fedc869f02d685f69ded08abed83e51cee98a17795af07040089000003b300
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩],23,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk106 (.cons blk108 (.nil)))
      400 491 0x3fcf81a7f7010fd999acd1e9d19a8d2edcef96dede95b30191effdb7b1908b03f8d2fac9fcf710a3dad4fbdd47ed87abf9070400890057adc585ece5b9a3028484cac6ffb0f506abe8ebf0affd15f8baa296815acc99f093038fef9ea70704008900000003e688f1ecf782fd0ba6f3e1e5808323a5958ef9db7a8af9be8703f88c96cd11b0fca9070400890000001586a388e1c3b33ed495859fa501c3cec7f7ad05a4dbf1f115ea98a360acf7070400890000040703d9b5e6bcb702ecfaa68a9d0212f69497a7fee9adac27dac7dcfdf0f8a05692c995d4adaa01d0869afce1ae04b6ccea92a807040089000000000000040700000011a2c0d991d4a5a59725bbd68fbe96a9e55abe80a5b391d101f6b6bcdafaef0704008959cc819b850133acd9adf88ceadd6fb3b4ecabcdd7028d85e9f2aabb05dcdc9086a50704008900000048c5caf89991988b01989cc0f5f5e58702ca9fbcc9cbb5069dc9cca0e1070400890000000000000407040004070400040700000000040702ace6a98d0101f69dfe9aed86940484d88d83f1a808e0f9db97c20704008900000000000000000000000000000000000000000053d2d1a7a2e1d59501afc2b0f3fdb3d902fce4d088d18b0797d19add9f07040089000000000000040703000000000000000000000000000000000003e800
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x407019bc7bad3890160f9e1d388c7cb9e01aee4c3eff2caf002cdf5c6b98eb205bcd798829e07040089040702c7e7bed4d10598b89cc9db02019adaa3baabadd2f601fad4d9ed8dc58003b7c28de2b0980698af88cca60704008904070000000000000000000000000000000000000407040705000185a2a98ec50179d4fb968abe8a9a01dbab99c6bac89403a38499f1cbbe06efa48cad9a07040089040705000407040702c8c9c5dceb0102d09da9e5bc9eea04cdc6dae8a3b208a6edb9adbc07040089000002c9d5f6f701038be2d1aad990c605819fe89ea5b008e4b0e2cdc80704008904bfbb99f90103cea68797acfec205c8f8b08bab88098392b79dce07040089008400000000000000000000000004070296a0da890103b1b39fde89dea005be9bf98bbbb609cfa4dd8b9e07040089058dd0b3870103faa09dfba694a4068cdcf28895de09f0fccad19807040089000000000000000001f6fa8bf8cd0102a0edf893aad685fe03bdbc86b3b3f6dc05d1e2f5a7c5ba09f1c9bfd58207040089040705000000000000000000000000000000000000000000039c00
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 623 0xdb3fc8bc1029ea1e6e38b026fe1c399e192cbb601c9be9f81af91980380f6f4c7b1ea06a7dc91fab607040089040730c3bfd0d70101fad28ae3fea1cc03c3ee8feaabd206dfa0dbb0a8070400890000040739ca9998a90102ab879ae5afe0e8048cafdae88dc007b1acc5fcbe0704008900000bddb3cafbab0101c3aba1dbc1ceb0b202bcbfcef78dfa8404aafa88d2ccfc070400890407060003fea5f8e301039b989f8fff90f004fa8fe5fcf3e20883b8b0c8d40704008902f2fbcfd50103f4a097cbd0efc005cfbb9dcec98808d5c49b94ea0704008900000000000000000000000000000000000001a397c9a2d101018ee6b7c1f2a48eba01fab1edcedbd68203c3b482f4d5ec06deb1dbc4860704008908daf89fef07eb99c0e50202b4ec9f80c38186049dc4e7bae3ee07d0a5c1dda00704008909f1cdf38b089db687990202ebc581e48e9fd204cd83a1d686e40888e7f4f3dc0704008907b1b886e507b2d9b8b70203a8d383ebb489be058ef0cff8f59c08a5898ebefa070400890ca191f5e30dfa93bea1020484d084f6bbbdee05e781bf969ee608f9ecdba0d40704008900000000000000000000000000000000040707ead5c3f502ce9cc1a702038e8dd6e3acd394058584abb1968208eb82acc18a070400890687f7eddb07b7a8bdc90203d183b1fdd2f3a805cd938decf9ca0989fba8a1ec070400890fbbcc899d0ac8c4c6df0204b5dfccf6fba8f806add4a3eda08009e6e69bc4920704008900000000000000000000000005b595b5b6e904fdf9efc2c3020289ad978a96a388aa03999c84dff18080059784f5efcdd6098acba18bbe070400890407050000000000000000000000000004ec00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x1ffcfacb99d70111a3bdd9f7cdd5b88a24a0bea9ea98bdd64ed3bfcff3b2ec01bdf9faa1c9a80704008903c3c49db39902ca8ffbfcd3022f86d28bf7bfc5cc62ddd69d9eb5c001d699a9dbd18a0485a7b6ee8e07040089000001ffaa9faf0137918b96b586edd673d8a89e9fcb9201fafec1ccbbe00704008904070600039589bab50101a7c7b0d1ddebe402c08e8cd7afae059fdab7feca0704008904077eb6a491830101c9b4d7dca8968802eb8dedbc87b605b5d9c1ecf4070400890000040701ad9293d7fd0101f0a981c2bc9fb403a5b18ef887ac05f7d6dfb7f20704008900007496e5c8e2e701019cfcd1a2c382af9601feab93f0d2d4e003bdfb81c5c1f8070400890407060002c0d8b2ff0102cab7c2ebc1bd9c03fdcaea94eb8606b9d3fd82f00704008903bceff5990103928187cad199ac04c295d4a0c6d406fbd19acdee0704008904070407060001eaf8c6d2bda70103a0c5aaf7b8b7b38c048ff2be81e9de9805b8cd96b9eab8070400890407060000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk110 (.cons blk111 (.cons blk112 (.nil))))
      400 478 0x38db0d3d6a10297d7cdb4cb020deb89a0c1ea8590b21d84accccfb0ac9e3efecb87eda5c401988ff489a7a0039ea5efedd6070400890db7efa0a3fb010fe9baddb5faadf896219a92a8e0b7a7d24884d390e989a001adfcdec0e38c0704008904070500040704070500040713989edd870164dbf6a2f3b4b58401b0cd829dd1affc02beb0dac7baa204e09ff5cd98070400890188b7cfa3b901018285ccf98cb0f6be01d2da8ba0c7f4b802f1ba8299c490059a879f80ee07040089040700000000000000000000000000000000000000000000000004070407050000000000000000000000000004070407040001c09196dfe706da99829ced0201bb899888f6c6dfe402c8828ad2a484dc04cfad9c99dfc208e9dff8def80704008905f18699ff9908e282caadf30201f1c4c2f095e2dcde0387accbf9e5da9805ae99cba7fbf009d58bf0ab8e07040089000000000000040704b7ade29f0103a2b0ca94a7f89605ddccb4f0e1fe0aaac5a09e900704008906aeb09cbb0103ecbbbffeb9e3a2069df5bbf781940af78babdb8c0704008900000000000000000000040705baded48501049ba3facea0ffc406e9e2e29aabd20bfc8beee9da0704008900000000000000000000000000000084000000000000000000000000000003db00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],67,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 519 0x4070a86a2f5d30102a49cfbf395b1f003d9bdc2a2a5e606be9b9ae2ce0704008907838bc4dd0102d5acee84d990b4048eb5e19ba58e06d4f7c193e80704008908919ea1eb01039fa5af8ee4f7c404d5a385f5d0ac07998cb4a7b6070400890a82b1d1c70103fda4c4a5d6daf205a085fddff3d207c6c58189ea0704008906d8a9888d0104eadb93bd98f28c06908e918ab198088ad9f49db80704008904d6ddf5a50105cad8a7a080af9a06f894a1eecdb408e5cb8de2a00704008909fea5a3a1010693dbb69ab293e007aea7fdeda9fa099383dac4d40704008900840000000000000000000000000000000000000000000000000000000005ccd3d8f4ff0101c2eaf3eed98a8fae02acbbffe5a89bec03e6eaf7c7e6aa06d5d0c5aef20704008904070500040704070482ede6bef90103c3ae93d5bf8be6058992f5ba9e9e07e98c9af5bc07040089000005adcdceed0104a9c290cc9cdbf005dab4fa988690089abde3c0d80704008901fba9ecaf0105a0b984cea5d3be06d49ad4b5cce208e4c890b1c207040089040704070600000000000000000000000000000000000000040702bce1c8db0104d5dfdcf2e2dcee0694e3f6d098ce08eeb6c5f7c60704008908dabcfae90105d696f5dfb2b4f00798a797e0e8ac09beb6acc5cc0704008900840000000000000000000004070407050000000000000000000000000000000000048400
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],71,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x5a6fd9cab0101bed9d8e7f69e8802b4fdf18ebace049de3def0f60704008906dda7f9850101dee19d9099f8ac02d7c49ab4dfb604acce8dd0c007040089040704a6b0e2968301028f829cf3fca6bc0385e3c7e398e404d98d99ef9e07040089000004070407060007889fa7b5010393e3cef8e5ecc403ffdc83ddc2f005a3a183cd900704008902d9e1ea8d0103d2b5fffcf5a8e204c3d0e3b1cdac05decabecbb807040089038fec95e90104828acc8584f0f804e6fd8fcccdc205fc9f9c8acc070400890588b5ed8b0104aacb8ea9a9ab80058ba181c6eb94068b89caea960704008902cbdd9a870104dffdfbce9ad1ae05b0d8a8aba3de06a8dea8a9aa07040089040717f5f7c7810105d1b08dda8af78205d78794eef9e406b7c8d788f4070400890000069689f6bd0106e2b3efd987d1b406cec89793ccde06d59db4c88807040089040702e0f9d2c793010898acb3d3e7f0cc07d3bd8dd8cac407bd85fbe58e070400890000008400000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk114 (.cons blk115 (.nil)))
      400 525 0x11f0d085b0d50107c1fad4cbd3a2d5a810a6faf6b7d383c227b09ab1ad84e66b9ec2b4d9f0070400890016afb79ab2c7f59230c498a7f499e0759b8395c1cc02bf9ba6caea07040089000002a6c28bcd0119c2afaa87e0ac8637aeaea2ebf7fc0185da9dd1ddf8070400890407060001d5948f95012594f3b08be3a4864dfdd8f5d9e18201a99799edffb0070400890407060003bfcbdef501348bebacbfb180ae63c2c7acf1b99c01d0ea8b9d91d007040089040706000495e59ef1010187e2e8fce086d801f4e2eaa981e603d3cff59384070400890407018498accc8f0101a280dfe9a29dc4029c88a9e2d4bc04808f81b1e2070400890000000000000000000000000000000000000000000000000000000cd7c5d5eaaef79dce1acee483ebe4c9ea39defdf2d1fce8018bb9f68b9ab40704008902c59783c0ef0122c5bdcff396b68848bdeeb6acb7ac019da09fa5d18e02fbe3cdff82070400890000005dfebca2f6b3ee01c59ca292dd8a03abef9cc2c80889ac81940704008900000407040705000407050004daec8c8da70152879ba4e5908f8a0193f7afb28ceca4029acf84c8e4ee04d184a2e28a070400890001b1f5a4fce2acc802c0e088fbfcf604e4e3bd89b40a85e9f5c80704008900000068eca6abf8a8c7fe01b7ebbdfcb1d3a602cbb6fac59aa804f996ec829a0704008904070500000000000000000000000000000000000000048a00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk113 (.cons blk116 (.nil)))
      400 523 0x5d8c84f58f0101e7b8c0c1a9baa8e204f6a7c083cdbfb40ed4a29decfbb62de1cee3b7fe019ea897b8e2070400890007bbc892f7a4edb414aab1b6a498823cc2d1d19ba001bcf8d083d8058dd1ddb40704008900000407040705000407050050bee98adf010eede9ecc2c1c2aa23f18bdacec2ae61dcec9281a802a2f3d0e59207040089040705000407050000000000000000000000040704070400040704000009abbafda3b5af83fb14a1c5b0aa8ffded30f7d3839aef810185a2b9a1a0a3070400890198e99c97a3011be2d78aafcca9ed3c9fecd39fd5a30191c0ebeaee9f038ca2fce9e50704008900007c888ba6dec1010eb5f09883edeb98851ea1a8a1d1c4f3e141d38fe0ebbcbf019ec6aaf18fcb0704008900279eb7eafc9fe0ef52aaf0fbdef99301b2d0828cbab503afb2e0eba9070400890000040704070500004aa2d5d2e584a8f50185f2e4a98af0a701ffe6e091adc90498e28ceff5070400890297d7e7a4e5015be58783a5a6c2e301a0f98ac8b3b09b02a293fdb580d104aaa9fef0d70704008902ead1fed3cb0176c283b7cddebfcd01c083a4acddc6b702d0d9f68be6cf04df81d4f2fd0704008904073dcb998b890101b7c9b78d9cd4c6d702888287abbbf59f03979491beb4a10593d9aaf5a3070400890000000000000000000000000000000000000000000000000000040704000407040000000000000000000000048800
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨29,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 438 0x4e38394f69294bcf30aadcebab4b089d51981bdbdaee5c9448ef6b4dedb0704008901bac0e2809b010e98f29e9dc388951ee5dde6bbdb9b4aafd485fab701cac5efe4cd0704008900002d9be9f1c5990107afc1969fdf9ab0ad0fbbe9a498d2a2a921c79ad2edef975185aacfadc3070400890014879bcbc6c4de872a8af8ec968e8b5ba6f6fe9a9d01dcc184e5f107040089000004070407050075eb94b9cce90111c1aff5a1c1fbf2bb1fc8e4e79de38cb13ca7dbaabcd9f77ec6df8fd7bb070400890025fbe789d4f09add44b9abb3d6a7ff0182e28aa9b4910292b2c3e9dd0704008900000016aff1e9ce86a1f2c7279dceccbbd9f1df46dd86be91beed01878fb0d8928b0704008901aeede5c5bd012ef6988dd0d2addb52a3b384cea3d30194aa97c099d9029bb08eaaaf0704008900000407040702c6debff391015dece39cf4a1faaf0186fce6b7fad0b701d093dedfc6a902d1a1cdae9b0704008902e58a95d2a7017cb89a99ceadc18701a49ad4dbedffa701ec958b8cdeef02ec9aacf0910704008904070407000000000000000000000000000000000000000000000000000000000000000000000000000003b300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x5ddbf3ec83910156eb9182cde8ca9965fcd186caf8b579feaedbceeb07040089040728c7f89aa4d30170fa929af8a1f7cf71ebfe9991b3a50180faa98093d50704008904070da295b3b6a90101a49490ab8bc7879d0199afe2b5abbfc50195ee97ede29307040089040704070407040704070cb7aff2c7830102b2efd3f79fe9fac101eb9ac7ffb6a4db01b8d9fba4baa50704008901b5dfeed2d7bd0102d1fea5dff2b6a8f101fa898cb29df4ad01bfd5f5c8ff8f070400890407040704070407040737e5d5a1c09701049dfefedcc9d08dcf02dccf8dfcc1aefd01e2c1d8ffd7a107040089040701d6adf8b5f101059ec49beff9b9d5970380f0d0a4daaffd01e9bdd3a49c8b070400892fb18dfefded0105fcb899a1c2d9d88b03af86a897b4eaf501f7b5c7eda5df0704008909f39db6d70106b5dd99efe6e8c9d103cba79ed5fbfe850282ff80f8d3b30194d4b0e0e10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk118 (.cons blk119 (.nil)))
      400 431 0x16dbf4d2f6f1011cb9e9e7f280ec8d9b54d8e4d382ffc4dd0288b4b3fcf9dfa50792dbacf1ff891dc0f0f7a58b07040089007dca9cc8ce83b3ff02f5e8ececfd8d89098f85e3b88ff11fc5ac99dde501829eaa8faf070400890000000492fc97c8dc97afaf07f6b282ffbbc9a110d0c7b2ad85ad2489f1d5afe3070400894ac0a6b9950111d7adc2ada298d521e482f3a6dc8346f1adfaabb70704008925aceff8a30115a0dcb8e3cd89e126a8fbb28a8cdb499ad6dbed850704008904070ae588f2f1011dedd2f2cbaef0f130b084d8b9a6d354e9a2c3b58b070400891d91e6e19f0122f0939ae2d6e0bd35e4bcbbe5a4cb5792cba4f6d9070400893788d9e5f8f9012ab7b1a996e0eded3d83b78ed1d0a55e8ec5c9bbc307040089040704070407040700000000000000000000000000000000000000000000000000000000000000000000000000000407040705000e98a6eb9aa9010395e9d68283d5ebbb07d48dd9b2e4d1d714ed9d91b5f1ad3e89cde6bb930704008904070500000000000000000000000000001388b0a6e2f3f738e0b0c3e4f101b19784e39904e4f99aed13e2f0a707040089000003ac00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,2,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0xca8b591dce9ded31adc82bc9392f540c3d5d4f1e901afdeb5c6bb048b9090bd07040089040716a8f7dc80d3010782f1c2bda9d4a6de0ede9895fecae9ba1ffc8986be81d84d9adea7e7e4070400890407050004070407050025a6f4f19deb0110d7969ec5ecff949c1e89a9f2c7ec948239b9f89496d0b878c79bce819c070400890407050004071cd3afe8ef012cd9c0b8dbd7a3fc4eb09ceabb87b4018da6a1f9cfaa028df8eedaf00704008900000dc6b5ffa10139dbbab580a6cfa65dc1c6abe08ad001a3fbda8388e802a7ccfe9ed6070400890407429281a8db0159b2def3f1879cf00180c8fcfeb2b5b801c6a3b7bfeafa02c1a18de2bc07040089000000000000000000000000000000000000000000000000000039f88fb3cf010ab6bbd1e4da86ef8a13f5b6dba5d2a09029e5cf91b3dad45ad5f9e4d68601dafdbbee9a070400890407040004070407040004072db6baebb70150dce8cbff9b80880182e5e3e688b8ce01e5abb9c0fef6039dbac081d80704008900000000000000000000000000000000000000000000039100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,3,true⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 601 0x1596def7979bf48eac39d6b980bf9dda8a01abd7d3ae8fc9b80497fef4d1c6b00ebe9ee9feac0704008925ce90e0eb015c9ce58e859df4ba01fb959bc49992dc05ebd3fecdfdae129e92d9a8b60704008904070491ace7c7e50101bcd6b582b1babc980399aa8f9d85aa9207dcc8dedea4f61584a2d993e00704008900028acbdfd291b985e604afb3f6edb3a5e209bdd08eefc1d016f382d985fc0704008904070003f8d4e7f8d4fbebd0078de89cdef8ddae0dca93c4a4989c1cbfa2d8dcd00704008904071dd3e484d5bd0106a5aba392bc9c99b80a98ed809df6d19e11effadf8c92c6209ce2d8c1880704008908e58ac6f70107c7a0a8f99dbcbca80bd3d5a881f2ecca12f0f0a6f4beec218de7fe8ba43bd7fffcba070400890000000000000000000000000000000000000000000000000000000000000407040735f4ae84f14bcb83b3fb0202dbb6e4cd91f5c98205d983dfd8b6b1ae0cadcfdccf82f41debe2acfb9051a2e2ffe6070400890407040708c4bbaff1d901079ce788e0e8f2d5c20cd5c9e1e1f084ca16ebb3edc68ae42bd181d1a4ae0704008902c6d7f5e1a70109aa89f388a8e6bce80f8edac98291bfee1ac0aecbb6cc962fe3e7e9aab807040089040700000000000000000000000000000000000004071996a3f1c10108d7ccd7f4c8fac1ce0f9d8dbd9ba6bff61bb9f0d1c1b8d834b98ae2b4aa6e86bcaef6070400894ca8f1adf74284a0a49d020bced5e7c689b5d6a212e8e492daed9e9420ffcf94c4908c3bbeb4c9899271d2f7c4e807040089000000000000000000000000000000000000000000000000000004d600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨19,1,false⟩],21,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk117 (.cons blk120 (.cons blk121 (.cons blk122 (.nil)))))
      400 493 0x310000850005a889d6c4cda0b6f910cb94ebe8f4a6e139b0ffba97f39501ecf7dcdbcdff0895e4a6bc8307040089001dbac6c9d5dca4b35bfbbd8eca878b02be92f9bce7f70aa1d2afb0dd2da693a4f90704008900000000098aba8cfcd1010ca49ea4e89189e8cb24c892dbdcd6c6ed7293988bd094b5038af2e88cc5d90cdec5b68abb0704008900368ae7b79b90bf9f01a0ffb6eee2cee903f6cfb1c3fbd10dcae5d4eec5388bc4e6cf070400890000000000000000000000000001c6b2a7a296f59d04ebafe4de9be510ded99ae1c9458fa1f2cb02b189ffbf070400890002eca0aa9fe597d908bca4da85aa971ab98bc7f7cf5bbecacbeb02f9e1afe9070400890004cbd68ab5cd8ff00cc0bc91bdc786259c989c9cac7499c8bf840391febff00704008904070407040000000000000000000000000000000000000006f0cdfabbe90107df82829aa2dbcea11895f3c8b985adc953cf9dd18dfddd02d9a1febeb1b70bf3f78fb29b07040089002b8b96f2c69586db0186c28fa486e0f303d1adb1b489bf0f81bbb39d9542a0f8f8910704008900000001efe0929b97c6b105ecbef186e8d9149db083d2ad53c3cec8e702f0d6c98b070400890000000ab19edc8cc3cb20b5e9a2d2e37094929def03cf8cfce50ffc84a10704008900000000000000000000000003ea00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,5,true⟩,⟨7,6,true⟩],31,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 447 0x790ecefcefb82e58b119ccfb1e5abc2ff2ef4899db1f991018bd0cb8d88d303b3f5ac839b0be484d2ff07040089040707cafbfd810120e88fb9f190fae14f9fd884c6addd01d7e9aeb2c2a30582b9d1c5f9070400890cefd1b7fb012f8df6ed90a6d3f36699f0bf98c2b901f6e9fcaeacd505a09b9486ab0704008907ff8fbda70142c788ecc4ee9fe5018bd48a968eb2e902aefe80affcbb05dbde99878f0704008904070000000000000000000000000000000029aafdae9d010fecc39ed9da97c38722b0ef9585ef85b55384c1cdb2b2e101e291de9f83df05a19486d6ad07040089040704000018d5a3d9f7f084b19433e18e88a1a7f8a870a58fa9e4bcc2028f98b8aaf9e605e2c880f4f007040089004cdfb7e5a2c3d9d601a1858ea085a79202ddaffc9a8fe006cbe2f99fcc07040089040700000000000000000000000000000000000000000000040702eebba4ef970112dab693d3d1f997e528cad78eb7d093ef6281d2b1acfdf3028af6edfe9ded069ac9fffad707040089040704000cb39b8681015ace9ad8eab4eec401be919cde89a198039cbfb3bf899207e49bc4e7f60704008900000000000000000000000000000000000003bc00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,5,true⟩,⟨7,6,true⟩,⟨19,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 507 0x689cd0fbab010fe2b2e299cce2b4b0218ba9bda2eac3f447e4bffa8abde601adaf8bfbaefa03d893a8e09c070400890feb99daa2e905a3ddf3b6a3021281e9a1b6e087bafc25e6b99a89fbf6b05280fc8d97e5da01c68795fe849e0704008901b0ecf5f3e7013181f1fe92e1affa66ecf1a3fdb38601df918dd09cfc049af1e28ef80704008900000407018c8ba3c4ab015ce3a4c6f3e1f0fc01a7a0fbcbc5f1a202bfc4daf5ca98059ec0b8bdfc0704008901878ea2badd0490ccc4dd9f0272d4abb0d4dfb59601c985edb0c0b6fe02eab9b6e2a19005b4b89c9b920704008901b4d195d6e304cec8e094a102019485c5ebd497a5c401efef87ec80a5d203a4cbc0cd93da05f69fc7b2d40704008904070000000000000000000000000000000000000000000000000407040728eb8da7d1017ce8c9c7a0f1ffba01daeddc93debf82038ac7cde6a4ec05f1e4c0c986070400890cf6a9f9af0101a1949da487d2a79002858ef9fcedccc603c9ecd0ced3ae06b9b5b5b1e0070400890407000000000000000000000000000000000000040701fcda8c9aed01019ba5a48b85a9dea60290a5a8bdb8d78e03eaf292f2b08007a9e9add2e20704008901ceb5fba6d30101c8c0a3cda283abf402c4eed0afb5c1a204b9d080d392aa0882f6ffaf8407040089000000000000000000000000000000000000000003f800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,5,true⟩,⟨7,6,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],37,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 436 0x7ffaf96d3010cb9b8eed491c9f221f3cbf1b9c8a464f5ede6c68602bb88f681ce070400894a94caa3c38f0105d890d8cbdde796fa0ddec0bbb28998be25b58ef0dce5986faffcd5c0e207040089040705000008c8a4fceea0cb90e212cab1ec969fd2d02cf084bab0f2fc7a9baa8bf7ba070400893794b8ccfd0119bbe995ca91d9c037a093f288fd8a0185b7f689ea8e02ebb3c4a5c807040089000006bce6dab10123fdfc82abedf1fe4bc0fdf8a9d5da01a3e88cf1c2b8038bcff8bdc40704008908a7e0b3e3013385fdf6abebb5e261c2eaebd1ebd801ccd1becefdbc03bbfac6e1be0704008900448efa87fea28cb87ae6d6d2f3ee8601eacddb83d1e403eca59585b807040089040766faf4d995016cd9bfc2b9e6a0e001b08fb1b9b8b0f602b4e890c8d4de04acddfdb5b007040089040703d58ceede870101a8afc8a2cad3cef601f293c18de496ae02f5b8a6dc98ec04dd88cbd9aa0704008903b0b2d1d4d10101df9febe799c38afe02a6cca9fca6fade03a7d899eca6d6058db399fda40704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000003b100
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,5,true⟩,⟨7,7,true⟩,⟨19,1,true⟩],23,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 439 0x582c4e5fac9d5ba9b0fd5fc9f8b94e8b3369bc9bec99aff01dfeddceddbd507dc87cee8d107040089001beab1e4f3e8cb8156f1cdb1d3dca902accadedfd5bd09d98fb8e1d72ae686afbb070400890000058ea294ee9f010bcdaf94abacf8c9c922c5c7f58cf9efe76bebf39fc4c49f02f58a84a7f3fb0c84b9f983d90704008900338ca28cea90c5d501988cd9ccf1c08b03daecaabafba30ceadb8bfcaf34fee7cea5070400890000001480f7af93bdcca49a36beba98f6b5aefc01a29995b5adf28e03faafad818f960dd7e28ab49a0704008923dd9196c90152b7da86979fbdec01e0c0c6f8a9c2ca059ca5afb9c2f810a6affea3f038b1ddadec0704008900000407040743879ac28f31d3989e850202c89abd8aa2bf98a405b0d990faa2cdf80bd68fbcd383b21c98b8d8c1964ce39febc0070400891989d5818b0103fda48ab9ffd7fbec07ccfab6adeca6860ff9cec3f38b8222cda1d8ddb053c98baadc0704008904071ce7baf2bf01089a87b7f3b2fbb1d80eb199a893fe97b019f7abead2f3ce31c5b78ae4fc67facde8b00704008900000000000000000000000000000000000000000000000000000000000003b400
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,5,true⟩,⟨7,6,false⟩],19,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk124 (.cons blk125 (.cons blk126 (.cons blk127 (.nil)))))
      400 700 0x320000853200008500000000000a96d7d6c8c2c08ea31ea5e1a2b790aff55eca96d8e196fd02c798ea97b1810ac6ffa5f5932ecb81a7a7070400890038b4e1b0f5c8deb901a7f6ade4fbdeb7048ca0ab8691ef0e95d0ddc98b3ac0c58ac902829ceed50704008900001dc2b3a18d0119d7d4a7e2909ba19345f9cfe9c9f09ecd01d09cd2e9f3dcf7058a88a1e6dcdf11c8efcef19348c5d58ffd07040089007189e8adbbeba58f02b3fa86b582a4910794d9b9e5a1c316adf1e6afcb4daccbb58f02bfafed810704008900003fdede9ecf0101da91a496b6df87d7048ee8c485eebcbb0b9ade85c994a521aeeba5b5ff6895accfa707040089040745c3ccc5c1010481b19eea89fcb4a808b5a28a90f9d2cc12a18fadecaeee2c8caee09de2788bf1dab40704008900000000000000000000040760b498ad992091b2e4b30204ddfccfd9fddb82aa09f7c6c6dca594f615c6cfa6b984cc3486a9e48c88018de09ad1ee07040089000000000000000000000000000000000000000000000000440000850010bfc4cab2f29f9b8b33c08ea6da99dea301b29592abf9e3af05dfd3968887a519af80e1b0e107040089005be59dcbc3b29a81029ec8c3b3cc93a907dfaee5dc80bd1ffdb0d9d6d7018d93aae8bb0704008900000003fcf4d7dd9799fb0cb4e685b2c2932af8b0ca81df01b1a6dd9cf5068ec9eaf107040089000004070002edecb0b6f89696e407e4accdb6a6ccd21795eff8aac99048aba8b2fec801faa09d86e40704008900000000040704070400019a9faf92a1010a90ddb4e5ead499cd15fd9fa2a2ace8c3358aa085bd9cbf0190c7bee0cfc503aea8948ddb0704008904070400000000000000000000000000000000000000000040010085000887c4bbbbfb9ee317fecee3d0a1b54af2a7f2acbd02838bbab8c108ade4fdd324f1e9e7070400890000040700000000000000000000000005b900
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,5,true⟩,⟨7,3,false⟩],19,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk70 (.cons blk72 (.cons blk73 (.cons blk75 (.cons blk104 (.cons blk109 (.cons blk123 (.cons blk128 (.nil)))))))))
      400 564 0x407000193ae868f94dee903b6d3beeecfc70ad9b9dd9dff2581c7dadb0198e9c4f905a2c4c5070400890002a7b0b984e493ff06a4b7d7a08ba112daccb9a6f33ab3e8b5fb01ca86a3ff06c2a291070400890004999dd3b4d4f9ff0a91bbc4cef1a31bcdc2e995ad5296b289a70280c5f3cf06f7c1a30704008904070008aac2d8f186b8e31289e7bcbf83892bd488b1bee576f2c7ee9b02e1f5e1e10704008904070000000000000000000cf8efa399f68f8b1b94dae79fa8873af6d8c3e4b5018ea8a7f5e10383cab0df0981ddad07040089000000000000000000000000000000000000000000000000000000003c000085000cbc8d9580c38989258f98a6daeea773f0fde99edf0390f28d9cbb0cf7a5cb99398a8fe50704008900000045b18ee9ea818301cec4e7d5e8950584e6b7959d11b6d4c2a147fabbf302bdcd87070400890000000380cbe3a3ad9908f8eabfaad71bf68e848f60ccbeab038eeda90de0b5070400890000330000850027d6c1f6cbb3bae76c86ecde99cdb902c1d2f3a7a5bb07ec95c5d2831b91f0cae77087e1a907040089000001dc83d3b5f3010b84d1a8bf9784ecb31e8796d385f7f7ad59bc87f1a0c7970297a8e3c5bcff07c6a5a4bcb307040089002dc8b4b1b3b4be9d7c8c8186c599e302f1b2d0c38cb909819e87f0d11f95c8ee9d07040089000000000000000000000000000682f2df8b98ef10b3bb9bbcb130e9c88aa30198b6eaab048fa8ef1181a10704008900000000000000000000000000000000000004b100
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,5,true⟩,⟨7,1,false⟩],19,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk15 (.cons blk69 (.cons blk129 (.nil))))
      400 356 0x4070036d1cbd1aa8301a2d290e39503fbe1989d0ddcc9a138d4f301fa8707040089006dc1beb584b102aa9fa4c48f06f7e687bd15d3d4b54af4b102b59f070400890001c796b78caef903e183ba98f50a9e83fafb1ebbd0915f8ea902c8f50704008904070198c48cc3cb010e99c2be89f5cba8f01de5e7eb96f4d2b440d283fe9c81a6019c8ec8b5d4ba03a994cdb2dc0704008900000000000000218cb694ffdfcf9d47e6f195d8b39701adb4ed8ba9fb03d8a3809ee50afdeb95bf07040089040704070407050000000000000000000000000000000407000000038bbbc8cfd79506d9fadcbbff109886c9c32c8b849d01839de7070400894cdc97c4a10116a3d4c998d0dedaee2edfe882c0a3908a65b5eaacbdabc801f4f8aca7e694059b898ebba207040089040700000407000004070407050004070500000000000000000000000000000000000000000000000000000000000000000000000000000002e100
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 5, true), (7, 1, false)]) blk130
