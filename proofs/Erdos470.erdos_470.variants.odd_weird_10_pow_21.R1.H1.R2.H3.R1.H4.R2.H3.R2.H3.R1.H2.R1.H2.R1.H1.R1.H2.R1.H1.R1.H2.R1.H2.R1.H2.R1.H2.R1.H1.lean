import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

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

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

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

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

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

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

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

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems
namespace OddWeirdSubproblems
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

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
  let data := buildCofactorCover8192 pre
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

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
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

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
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
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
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

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block0 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 205 0xae8d38729c1efdb1bfd9fbf032286068a1100050a01068f9d1d9405000b6801076401030401cd01ac008206d78a9523bcac910241ff081400056b010304020300050601077a010682e4ed02d2f207000827014ea980f0ff01d8d288eef35dc9a3f987031ac005cb1500050a0104e1c41ae80500064101000100050401030407000011b704cf040300890594bfd281bd03c9b1e5ced9020bc303e10403008973a787b10192cccfbd01d6d091d90339d308b4040300890000030400003f00140c01010500810400170101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block1 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block0 (.nil))
      13 187 0x1ce505ac0500051f015f9e09dc04000f01b20108d8b0ec02f7ee07000725014aee08cf04000601910163b2c4e502b1f2988101cc97d6dd0302f6a813a21400064901064b010f01850118eb0585040300896ccf9a8515dcd2814e80e3cd0310b7048c04030089019cf299018ae2850187928103529309952e000618010b2c0107bfc4c102e2c50700092c01178304fb0400051f014c94098304030089080005060100030400000006f9bfc102dd8a040300891100110101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block2 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨107,1,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 197 0x23b705bf050005160117b804bb0400093401759809fe04030089080008018601090180010ad8e0d00382a007000719015c8f08ed0403008908000501870103cccb13e605000b4f0140f707b704000766011ef9873a8a05000b6c0102c4d610d0050006240101a5c9f711a9e3eb0eebffef0301b98c0cc71200050c01019adda40181ee0700081901093401018b81e8930af0d5040300890c00052501449107ce0403008903040000030403040016f1e331f9040300890000000003042000090101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block3 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 273 0x269e05d30500051c0118ea04cc0403008908000535019701810082007c930aa40a000e01f4010b01ec010bfec4de038dc8040300890b00071601827300820067a3098e09000a4701030401d0018a0082000484af14b10e000b01920148e607d30403008902c3cdaacb40dca28f57ffcca3032bfb05f91a00050a0122d8e83be3040300890900077d0102ec80118e040300890900056f0180030408000107008101b10201000004a359018e4801b1012604f601a202831d010c2200054701080100062c01ab0201000003042cf5beb29752dcaaa98b298fe7dfaf0301c8b10da61c0007160108130101adbc8a0185d5040300890b00070101000304000000019becfdc70b99b804030089000000001600
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block4 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block2 (.cons rankNineBridge3FiveOnlycomponent_79Block1 (.nil)))
      15 288 0xd8a9bf0c180d3010b8303840c00053c0107928c8c02b8df040400890b000604010700030411879c87108998db02169804b6110006018d01030416dccbc31faee1c7026efb09f20f000c40010901c2010a9089f802fed9040300890b00072801052201019c018300820bd5ffa1088382cd0203b49013cf0403008918000801880105340122b405c1040300892fed8b478e8f021e8005920403008956c5da89d3429bcf80f70205ee9219dd27000538010402000304020600074a0106d5edb709b4b08b0202b3b710bc0e00062e0117c39b87108ad7db19fccfdf0301ac860ca90403008903e7d5999b03d982eddf020192c1d70180d5040300892c0008210103040000000183d1819a0ae3ea04030089000000000105008119000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 285 0x304019d02304f019002019301f823018803ae5642030c05180006019001910100067f01095c0123fa05a904030089460101a70102c002ab1c48039b018d181800052701029302847401eb06029a70700c00062701220c01d5019902a7039d0c0380774603010c000000521802d130019f16019702c310010a24000d0101051b01970401030006019e0101950201000003040800018d0200000304018c040200001a02a00201f601906603da60180c0c03aa0660595b09020101143100076401090003040400064e010189022f3102170f02c60a0801c0653b210c0501830203000007ae9d8904d18ef505d5d0d1030187c50af804030089099cfdfccf08d6ace0a31d86d797870318adb534ba0403008948000f010100030400000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block6 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 360 0x30ce06980403008901c508018401900d018302d759028c080c010c0000004f01cc02a21c03c222512f60210a2d00053201060281010d2503eb1701b71501d80190180d000501800102de03ab039f02bf02c401f12d03080f000a140108008103000601c5010b01c901dd0100067501dc0402000001d70201d4471d2e038b38019002a002a05830090c051b0005540108000d02936a01a908143802ac180c0c362a3001901500055901642501c801b102e51001bc3c08010a0000005b04a01101a1301c01c221081e000601010548010304090300085401c50100065401c4040200000d7001a001f003c8019001d7310c6c301971051800061601721401cd6001c0013f100848164a1e0101011013000506010200000003040900010300810c000a460101bf020000030401be0402000002c4ace502d380a102d5f7ad0301b79f0cdc040300890eec8dcc930686e6b1f70abba5f28b0320f6df3cff040300893c000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block7 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block6 (.nil))
      17 315 0x501a8019077008203b20c04927101b404fc01c001aa16010a00000005e502ba2b2303e90640019060310a2700060101071a01000100062601f904010300050189018003040800010300810900051001db01000a018d01051301d301000a6f0101c7020300055c01c6040200000011b804940a00050901579b09a604030089080016010106320101ef018e00822e9d8ded2fa1a1f92fbbd9950304a4a814e618000a3d01070e01e90100080e010000030401cf0401000003040304020003041081dfef09c8fd830ed386a703458c07e723000a59010a530124e393ab19abc6af0e87e2c3030382c211bb120006330104fba49f17dff8d31bc0eff70301f3880dec0403008913fdffa79f03ffccd4d309c1b4abf70301b899c40188b204030089310007010100030400000001a5bef8900bb6d80403008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block8 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block4 (.cons rankNineBridge3FiveOnlycomponent_79Block3 (.cons rankNineBridge3FiveOnlycomponent_79Block5 (.cons rankNineBridge3FiveOnlycomponent_79Block7 (.nil)))))
      17 270 0x21c505e2050006310126e38dfb78c69eff50c0edf303169804d811000601d301030453bcd8c7018895cbbb1b9df5bf036ef90abe0403008918000a018e010b0186010cddbabc0395d607000a01c80103040104008101a50800060801a404020300052001a22801b401a401c905f01005fa06010a0000000104008100001900070a019704010300063301019304010000030404000304638a8a9527d7b3f907f7f0e50348bf08801d001078010b56013fd3a4ad078b8f07000d56014cb107eb04030089080005330135ec06ca0403008902bfcddbe701e68e828b05c6e38c8f0320c2058e1c00050a0119d4d033b40500081601030402000510013bf8d7d606f8fd040300890b000b0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block9 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 357 0x2000802f0010887020005080108860200072e01800103008102c30700061901c201000619010107008104000601930102ab020005080102aa040200000304080005018b013103bc2201914f300c6e14019f0a0501d311000802930101e5023f03b5191801d31302e6320c019c423618010e0501e3024906bf1e093d0402e0340c0c01d82a1e010e0501df0205000001d82d02e16e2501ae4803af01cd02e731180c010e480005180103ac02e50201d802c87202db01b1125e02010c000015000e018701d70203ab3201ab1d028f620302a218010a0501d3140005410199029c01c80d281e019001f41e0e6c185448018f02101600073e01063801054601cd02453d3e03ab243c018b293c30055c0c0501c702030000018144205704ea2401904808410a002700080c010108008100000304090900070101072101c1021902e3411f1001f50f3c44400c010c0501bf0203000003041a0005010100019b020100000700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block10 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 280 0x304030401c5018c0082000180940a8710000a4b010304039d01a20082000580e616be0403008912000901f5015aab08b804000622011f948adb3983b2bf01a3e59b930342b2079e1200050a012b86f241f80403008909000701c40103c3db12f0040300890900062a01471708a57115019518029739310a000010000a2c01d50100062c01d40402030005018c0180030408004c620302d02f08a1039e0e04010a1300095601029f0203000526019e040200007501d104857e05e603ad06100005100105510107008103000842010291040100000304738cebe762bfccbefb76828cb5ff0302a8dd10971c0009180108130101d7a2bb0193b9040300890b0007010100030400000001c1b3fbb70cada00403008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 242 0x28502bb1201f60199018702f744030f00053e01019c01bf019002eb276c2a0c0c01af02fd1103130005018201310d01f101ca4703d907601201ba02dc190c00000002f46502fc64664c01ed112f020a2300050a01070101050401030409030005018f010d019501ad01000601950107018701a10401000001f80a214404ec018202010800000002cf02c501b6071c6a241201e90191487e12010e28000d3b0102b31346019001aa038a0c0301906502804404010e000000018f01f81901fd3802d324180c01f3081f4e4848491000000001083300080a010107008104000f0101000304019f040100000304000000000f00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 151 0x1e4e104a03a6019101b36d01c70f020f0005120110026003f8220c313770460192010c00000001a70f1d5854277f01c2300c019c028817020e0000001f08028c11019202bf1c3618340006450186210b7d552202912008019801ef020c10000b0101080601010802000e3501562e3b6c01cb03fd623605f4010a00000001071300091401050401030409000106008108000f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block13 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 140 0x3040200053b010800810300071101fd010006018801fc04020300074e018b019a4702f35e6201901e72010a0e000801010504010304090001b101ce70019401e401bd0f240c010a00000058576708605709256b180c3c01840604010101122b000829019a4b35019a02ed6001b804ce120190018f020c13001401010001ed020000030401ec040200000e00
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block14 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],223,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 254 0x3040b01fa03a9068301e85448107e0310000670015b042105eb0501d64a02af0180018f0210000b01c5010501820199040100003801b602a37d019c02811f019048300c5448018a04010101120000005a01fb04b94e42280a2e6926012e0005018701010800810400053f01d0710f01ba7901b5019101d878190a0f00061801f906d21001fe01a201845401cd05070a10000879010700810004001c4a0105a6470181472d03ac29018a0c6c6c6c6c010e0000000105008100001b04af02883903bc0a01f3620c03aa06010c2e00050101081d01028f0200050801028e04030005150109000106008106000701010001fd020000030401fc040200000e00
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block15 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],373,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 206 0x3040304030401820184019e5301853b01be01c201b501c704011a00114a019f0100064a019e0100064a0100807a028602fd01a30303ce72019001d71a1200064701018b24029101c001d9018b01c40c7b213001c10c0000000018000c2a018b0100062a018a0402000522011c018604cd0c02fd035001e91703b10f0005380108340185020200052f0184040200004302d50803015503a7756b1010010c000000433003f402a57f0c2701cf12190a25000719010304030409003702fe37029a01a1657c05081200140101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block16 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],373,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block15 (.nil))
      12 211 0x304019d033902854b02b7019002a060180c6c0201a614020201121b000557010200028101af02a15202c06a0403823010000e7c01b70100067c01b6040200004a03f62302b935019001f604e406130007540101e70c3457029004c001d749029801990a1100070c01080101053d01af0401000003ac4d01aa028002800901d6011908140006150102a601c6059e0201be542c0101ff010a10000c3601ab0100063601aa040200052e01090001d76201eb4a01970901c05801c8010a120014010100039d0200000304039c0402000000001000
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block17 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block14 (.cons rankNineBridge3FiveOnlycomponent_79Block13 (.cons rankNineBridge3FiveOnlycomponent_79Block16 (.nil))))
      14 258 0x30401ff01ed06aa01eb230201a0018008090a13000f028a01048f0200062f0107040180030403000b01ec01d10202000501c101d00402030008500102f502000801db0101fd020300053f01fc04020004000501a2012704971c3a6b5f01903001a82226010c000000019502b402fa384c01038b491f00074901057b010b018b01ed0401000001be01810407421401f801df0c1200053601104001f9095701fb19019c2d040a0000004d0195093301be0c2401081c0009400101d7513b5c01c4601c0401a0010a0000000281410e1109019301844817020a1f000926010304090003040900010700810304090f0014010100030401df040100000304000000000f00
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block18 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block12 (.cons rankNineBridge3FiveOnlycomponent_79Block11 (.cons rankNineBridge3FiveOnlycomponent_79Block17 (.nil))))
      17 279 0x10009019d011ad502000527011ad4040dad02010003040daa04040e000901e401ad040100000103008101fd0b00061101fc0402030006630101e502000601d501e40402000501cd013001af5901ba1101d202be180c0c029e026001bf0101100000002304a4018507018d018f3002530d0a0000001202af4f02c001b80813435002ba1f020c00000019028a5802a9375d285f01010a004e00087001056c01fd02eb1201c8028d0190441a320d00051401018202bf018b01d4484901a502c60c0f000513017b476202f502e671038d02830180010a10000a0101050401030409000107008108000a0101091f01df0401000003040000000001cd020e00050c01cc04020300060c010304019504010600050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 206 0x6301fe191401b901821e018e02a81e06010c0000001c04a27b5d2b4e6801cf24240005120101b2597808018401f11701a702010a000011000d3d016e62018103d2170d01d8721e490a0000003501ac019802a501847336180301f37402861b120602010112000000030404000032000c3301d605324848030c4a01ec02c80c01d802e8010e000000028902fa02e601b90b02b901d84524040a2700080101132d016b0201000002c402cb019a01251b2c2401862e0188029018370e0000000108008121000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block20 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 201 0x52d0180030400800500063a0105d304010400064d0108018f0104e3020005080104e20200061101112301097201f7040100000500071501d70100061501d6010006018d0103040200057801c90100067801c804020000321d02e804fa471d2c42120d0a000000029c03af0f01bf4203c1480121000814010801a5018a03b10181090303080d000f0101052e01b904010000030429092602fc03e45a01d8480f0435010c170009010106150102a3020005080102a204020000030408000501010001d3020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block21 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block20 (.cons rankNineBridge3FiveOnlycomponent_79Block19 (.nil)))
      16 249 0x50a010a10010c0101050701a30100061301a2040203000801ca010283020000030402820402000003c401e501bd029462300c3e02c73847480190010e220008019501d301000801950101c30201f5640e01b001927902fb4602010a0501c1024503ba6f019301dd01e6060501bf02052600051f01b702b402af2464018f2602f2602c1c010c1100073801074201bb01c101c0018e02835402d702e62a4602010c1300072301730403aa6b02c301860c01f0028d440a0000000108008100000304091c00050101070e01bf0201000003040700061b0101b1020d4968019f30074401813c190a0501ad02031500050101050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block22 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block8 (.cons rankNineBridge3FiveOnlycomponent_79Block9 (.nil)))
      18 331 0x1cdf1ddc58308e5dcc8fbeb04baeef7cdaf01c8fb96d98701bcd2e5cb9104a9cfffd3bd02f0d68f99a90715e904882f0006018b01030401030081000001c10209019f01eb01ff02ae018b1301db02d2190a0501bf0203000003042600054001b302010000019b02010900060c01019102010400080194010304090003040600050801050081030409000107008100000d000c01b7010187020104000601a701098e87db12bfb29f07ef83830314fb04971100051b01040100055b0113fa912cf2050007390106db02a604030089038eba8303b98ff701d0d9fb0339df06e00403008902e78edaff0c8683ef930893c19ea70302a0dd0f8c040300893600064b010000000283b3e701a1ee0a00092f010cf403980403008908f4b1cb03eeece7098e87db0304ab9f14f71a00070c0163e2d964b10403008909000b01010504010304070300060101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block23 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 206 0x83d01118da2e910b6ae95026e990bd00d000622010d0801084c010fd0dced03c1c3040300890b00080e010a6f010b6d01095d01065101050801074d010700030404000a7b0108ecc8b2a3e10c98ad91aead022ea80685110008180111c5cd89f915a5c1c2e5020985fe1e9d04030089030402000304021b00053d0106020103040400000019ff829f0599b3d306dda6d70302eeb911800403008902a1dddcd101f0809ddd0201e295d001979104030089320007010100030400000001cb99b7930cd4e404030089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 174 0x1a01c110132f01e10600000b00054c0106040107010005040103040900403e0185029b08023b5b0180110a00000002863f03c301db7502e85c01d23c372400055b018b3701be04c80a4001ad018b0202b212010c12000745010701000951010304090300094e01682e030801cd01d8444c3010019801ba4e10040201021200000074272e01d802e61c7502dd0c010a00000003040304043000060c010801000a0c01010700810400170101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block25 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 120 0xd1c010b600105850200082201071e0105040103040200000500081401a50100061401062401070e01a70100060e01061c0104890200071c018003040304040600090101051901e1040100000304000002ab0b0005080102aa040200000304030403040700030407110006010100030401c1040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block26 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block23 (.nil))
      11 97 0x30402000e6601093201074c0101ec018d008206000b4401063d014e93d0a407ed95040300890b000c24010108008169025e6f03ac0177610801d00185540a05021600060c010304030404050007080109010005080103040403000e0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block27 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 188 0x60a01085c0104000304020007c5080005080107c40200065a0100000200050801af0401030010018e0101f30236554a215a1f47744c010a0501f102273901b31c018a41018b4817020a0501ef0205250006170103040000000002b3080005080102b20403000f420101c50207019801bd3c30074801841d310a0501c102030000010500811c000623017302032d7a012f7a47301b01d530010c050200000304030407000304071d00060101005f0201000500050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 209 0x3fd63019d017c02ee04d40f25010a0f000845010601aa010501a601562405019d02b00f0504fc0e01d66c02a0180d0e0000001e01cb1a3201ca01fb039b481801e46c02be05022b0006420105260107008103000e018d0101850401000002cf4f7c01181101de320800000001a101986b32028b36126a262901af4503010e27000d2901040100092901018501c17e069e02f21f01b6034d0b14010c12000838010530010900030408000007000d1a017d01000507017c04020000030407000c0101000304030407000304070000000d00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block29 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block28 (.nil))
      15 211 0x601010621010201000525014bed02000541014bec0425fd050005260125f6040404000e78010a01c00115e1040af70500051b010af004030400066a0104e3020005270104e20402b3050005270102b10404040012620102a3020005450102a20401950201000304019104040e00061001071801e50100061801062901080100050101051301cd0401000003040700051d0183010006080182040200000304030403040700030407100007210101e3040a0d374701c4243d6f10010a0501000304710403170007010100030465040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block30 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block22 (.cons rankNineBridge3FiveOnlycomponent_79Block21 (.cons rankNineBridge3FiveOnlycomponent_79Block18 (.cons rankNineBridge3FiveOnlycomponent_79Block10 (.nil)))))
      19 153 0x24ab069e0500052001168d058904030089030401ee92ad01ffd8c901cf97e5036ec20bab040300891f000a08010b5d010ef0a78403b6c707000a11010304005ee508d307000a360105320142e907a104000623013182ecf701eae0c7ab03f0ecf1af03318e069c1300050a011fec8d38db05000616010000030404000516014ab1c39507d4d3040300890000010800811100170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 227 0x5103ac029d0401d801bb01da01ab48010a0000003d018c01b84103db01ac0804ae050e0a24000601010701c4016f022503018d2101ad4601cd2a29080410000601a0016f0201b5217c01ec01b902b8600123010a110010018b0101ca750f64025e0190310800000034180e0201cf0253240c028218070c1d000844010542012a036f01ae2c740c1301010a056b0201800b2535602b100180352308010c05040000028a5f018b2201e50802d51201d802a045040c35000527010304090000006d021e58018201fe24127a10781701010c0502001a000504010304080300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 202 0x30402000737010839010000000071020189083c0546018d7901e2212c0801a801c0490e05021c000c01a80177020100000304008003040800010800816f02031c2e50039a31610197018834041701010e050227000a750175020401db5c6e263001aa5620010a0571022202931b1f24018d60600190010a050400007302781524555f0501d001c303c0090a050200370006040104080003bf01a202c3019401d831580e01fb1f0a000000103d019d060504e10a01d801902d1b010c0000000304092e00100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 325 0x1810f3c01b504ea2006c0030c000801bd01077401bb0401000001d501d501e703881f01c001a64220140005018a013d01f702a15c5308140294400e6e0301010e12000b0186013e03fa059d100802c84005293201801c020101011015000523010000000001080600066801076401b30100066401b2040200000500055a01a904010000030408006101a1126101bf0c01a61d5d6001bf18000556011501a503ca02fc150287647a06010e00055701da67018070651c03d811080b000601011148010287020000030402860402000001e45b05de180c4902a0220101b40b020c0000004101dc01c43a02ce03e447019c78190a31000606010510010900010700810600083f01030401fb0401000002cac5e105a59fad02a09de90301b48c0ccd0403008914dfc3d9d718e3b3dbab19caca8eef0320aea83cbc0403008937000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block33 (.nil))
      13 250 0x30403040304018704d34b6301b708038006018a304b1154080801101c00093601070101064301ed0100087c0108002701cb05883203800190304802b902cf0c2301010e170006019f0103008103000501b001b101000601b001b004020300066101053901a10100063901198ff6ed418486e92b819fa50360aa099c11000c57010a018e010b0e01cd0100060e01070c01990100060c01054f018d040100000304040003042885bae31da6c7e730b986bb0343f407df1c00093f0109190101e703d603a402d56b04fb321404010a00110008200102c5020005080102c4040204000513013bf60789040300890800070101000304000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block35 : (⟨[⟨3,1,true⟩,⟨5,4,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 216 0x51101e10100061101e004020300071f01d70100061f01d604020300060101051101af040100040005190105850200050801058404020005000704010800030400000304048704010c00064101000000000400050801f304010300052701040202af6b05901e04c101ad0c06010a00000013000c670103df0200061701de040200050f01008003040400000003cd020000030403cc040200000dcffe8e910681e6b4dd0199faf0f90309c1bd20e40403008926f7effe8f8732b5af9ffcdb26c0b3cf94df0301dae288019d9d040300894c000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block36 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 238 0x5dc02f91f01890287019d577a43190a10000601eb01d4019302d001c910019a03b0018c02030a11000a0101082401a10401000400070801020002000754010504010304020300071d0104890401000001c501c0039e03994c744f112002810a00000019000a570103cf020300051401ce0402000002c50201000002ad0d000636010304008003040400030401e70202c50404b203018d01995601541c10010c0502000001db2400050601d10201000001cb0201000003040d0017010108110101d8d30ed40403008909000701010002aba2d9db02e5f9f49f02f1d89393032be0b446a804030089000000001e00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block37 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block36 (.nil))
      12 198 0xb4b01d90401000005000501aa018001000701b701ff0401000400050196010200030411abfc830bc3a0a702a786bb034cdb089d0403008919000a01010c5901078b02000749010006fd0300062801fc040200001b04a103d87801881008482027052410010e170009140106e7020300051001e604020300060101071001c101000835010625010683020006250108000304030403040000000004d7020f00050a01d604020300071401cd04010000030400800900080e01030404bb040106000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block38 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block35 (.cons rankNineBridge3FiveOnlycomponent_79Block37 (.nil)))
      11 163 0x304020006120108ad0200061201086901030405a104010600057401040200030401adfcd7058a9ccb149fe18f035be709801600107a010620010992acf308cf9eb708c1e8ab030481cb1490120005520109160106930200061601008003040800030400000a00050801a5040100000304040003f70b0005080103f6040200000304159192f1cf049d83e3c319b6aceb870302ffcb12b3040300892100110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block39 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block38 (.nil))
      14 218 0x20dc06d30403008965a783a369b7a487158b879b0313cd05b40403008903042ca4a68f26f6eaa325eddea70362830c8c040300893500080801087c01056a010f8f9ecf03d3d1040300890b0008660101ff019f008206000a18010bd1040100050005080103040800030400800800063c0106b304010400065c01030405cf0401000003040e86b18102e7d6cd0e8ea9c90301829e0adc1c000c30010a2801030409fd01bc00820deac2b50caaebc11f95fcfd0305d8ca17fd040300891e0007010100030400000001dbf398ce0d968a04030089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 266 0x30401fd040006029901fc040200004f02b1038d019448300c0c019a018648530d6c0b021000000001dd5f0902954a01d64c1c48112b00085b010d6b01f10401000003040700075d01db0401000004600404f4028f2803842c484701010c00000001c03401a602b077420c4203fd020a00000001ef7301fa7d01cd01d64a605c050a39000a510105040103040900010600810800080101056e01e30401000005e40183018a01892001a901a449019002d21601d90c00000003fa03fc01c301e7028c3801841908000000030432000619015e0f02ec02a763121202a048019b360601010e130008140107008103040906000c01010001d7030005080101d6040200000304000000000c00
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 168 0x404d90285018d05d3241c2d080d00070801050a0108008103000a018c010c770173020000030472040200002b03a0080b45173c14294008170005270101ed3701b6019c120701ac25147053020c000000211101e802962a67261802d62448010c0000000d181d172702a501b40c600e01fa1936000618010528019a36064243092401d8135926470c0e000801010918010107008100000007000504010304090300080101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block42 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],349,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 187 0x3040304039e7d22600401885a3a0157081100074401019a01e86001f91b4c01da6401c00e00070185010201008104000f5801ab040100000604887502e001eb0194019d1a020206010c1700073901073101b10100065801b00402030006410131503801946001c030180c3c1b452e030e11000d0101052c019d040100001b03c702c9018b01ca01830e111e010a1500081b01081f01910100061f019004020300070e01040902000a010100038102000003040380040200000e00
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block43 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],349,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 127 0x30401a23106e03e01d818303a019a4d0a1100094101049102000508010490040204000d5101fb010006330109005501ef1c1760018d01935e02010a1000050901010402000848010d4201e101000d1e01e30100061001092401d10401000003040700071601c10401000001080081090009010100030403ad040100000900
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block44 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 226 0xa3f011d9b04010400082d010650010e010006018c010ef60407c70202e17630018f4e01d27801a9080507b9020518000725018001000643010ce5040104000566018000000ba905000508010ba8040204000501a501040100061e010af30200060d01f2040200000ad3020800050c01d2040203000814010abf02000e4f01050801e904010300050701f70100061101f6010008110109830200050801098204020400063b0108a1020300050a01a0040203000616010883040104000c010106180107b70403df020100030403db04030000030400000000030403ad040100001e00
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block41 (.cons rankNineBridge3FiveOnlycomponent_79Block40 (.nil)))
      17 249 0x304250386019b01e10701b2036804f0019112000615011904c2028704fc02a801905f2110010a10000e01bc01ad010005080103ac040300053801072501eb01000601a9010f3e3404be1102bb01fd01987e04cc06010c12000c018401f50401000002eb070006018a01ea040200000602dd1a66018f02cf120801f6018501850404010e00000001a97104de2d040c6702f5042900052a013a01f47d05883c02901c513f7818010c10000923015d535f02ec01b703dd542a02010a0000000108008100000304091a00110101051301dd0401000003040000000002b10d00050f0102b00200060f0101c5020000030401c40402000000000f00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block46 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block45 (.cons rankNineBridge3FiveOnlycomponent_79Block44 (.cons rankNineBridge3FiveOnlycomponent_79Block43 (.cons rankNineBridge3FiveOnlycomponent_79Block42 (.nil)))))
      19 175 0x304040005018d0199584701d12b60545517250a0c0006320107008103000e0183010381040104000641014f01930189018e023d02f3761a7e12010c110005090101080081040008380102f7020300055001f60402000002881701bf4f180d3b61081000071e01065801cf36035d01c0480c0c302769010e110008010105040103040903000d01010a120102dd040100000304080007010100030401f1047f0201000304780403000000001300
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 246 0x501fc7201b9049b0e0c04c1080000000d0180019301f803bf175e048802c4010a25001101b101018b0201d201840701f43101c00c0f018d4a305e46010101101900065d0106035c4501b001966a01d801901e2a01d90c000000028501b803e401c22001a3155a01d84925000a59010661010108008104000b49018102530931244601f1030c6c30018a0501010e0502000000001b02da018e190c4d01c4090625000551012501800180018b0b01c701885602bb7610000e3d0101060081000500050401030409005b240f251804a30401d801d7020a00000002aa2103fd018401cc01ca3e01fc24010a2600160101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block47 (.nil))
      14 182 0x30401b63802ce03fa02e602ce60028a16030a13000d01940104a502000601940105018601bf0100050d0103be0402000002c30800061101c20100081101029d0203000563019c04020300066301370201ab6c02a006180c02ac30781204010101101400073501170f02fd01be02de524604c1080d00061801e031028d03b012291f0701d101900190010c12000509010108008104000601010a12010293040100000304080007010100030401f70401000000000b00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block49 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block48 (.nil))
      19 169 0x100080196010b0101050183018fbd0402fdcf020100030402fdc40403000003041400121f01800100063d0107c50200063d01068702000508010686040300056301052201d5040100003202c67d01f04a1601cb5501893104030c16000b10010595040104000d1801ff010006180103040080000000000800061001030404a5040500051c010501010002c3020000030402c2040200000000690201001400050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 272 0x3b01dc01d901973f01840845040d000510011331477a1901990c03862a010c00051201940b0204980a3d029c182001ce0a00000004fe26054d01a602e86a410199010a20000d4c0105af01b07e02b34b4c03cd018d4b01907c01c9130005019601c27302e82e02d74206180c01d801d4019545030e1400094101070194010601001001940105019701990401030006160102c0018d774b0195181801e402dc0d0a10000a53010700810004000504010304090001941a01df03910c0c019048137d361002010e0000003d0203b3019a4701843c01e4486001c0010c00000001f6770193125301f103c8153f6d0a3e0007010108080105120108008103000d010100018f0200000304018e040200000e00
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 234 0x3040cd70600060e01072301c50401030008540100800304000007ab020900050a01aa04020300062701078304010005000b3b0106eb020005080106ea0200083b0106390104ff0402cb05000501af0102bf04030000060006020103040903000701010513019d0202000516019c01000d3901df0100063901030402ca0473029702f101c5481404010a0000001400093601f50100062301f40100083601051501e9040100000304090800061301e50100061301e4040200000500071501d30100061501d2040200050d010501010002a9020000030402a804019502010003040194040400001800
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block52 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],877,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 232 0x60201030401e444580182217301cc180288010a11000e6c010a2b01c90100062b01c801000801c90106ee0d018501cd02880a021953302e030c1100093a010c9d020300050c019c04020300082a010c830401000029362501d802e8018202f01040407e030c1700070c01080101051301930401000003040700050f01bd0100060f01bc0100060f010ba70200050f010ba60402000000000ac30a000537010ac20402000004b34525571701840c0110000610012b4f79048c2102a03908080b000501010a1b0109af020005080109ae04020000030400800a0009010100030408e9040100000900
      (by decide) ⟨438, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block53 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block52 (.nil))
      18 194 0x2000644010cdf020300056c01de0406b504000501af0106af040404000c4201066a011ab102000525011ab00402040008390119bf0401000006000c230115010006630115ec040300055b010704018001000618010a5f010cdd040104000557010400000300071001f304010300053b01800100060a0108950401040006330107e9040100000000080008210106ed020000030406ec0403b70c00051c0103b60404000003040800070101000304039d0401d3020100030401ce040300001300
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block54 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block49 (.cons rankNineBridge3FiveOnlycomponent_79Block46 (.cons rankNineBridge3FiveOnlycomponent_79Block39 (.cons rankNineBridge3FiveOnlycomponent_79Block32 (.cons rankNineBridge3FiveOnlycomponent_79Block31 (.cons rankNineBridge3FiveOnlycomponent_79Block34 (.nil)))))))
      18 129 0x54c9ebf60895d4040300890000730203019c03f80c04010291019b08057102030000030403040800010800812d000c590101ae01f81e632301fd41018b06070a00000001cd5e0186018f0294028b1801c365020a23000b2a017102085736028f1b1b764c0190310a050200006f020100170005040103040803001a0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 228 0x76d01053b010b4b01b104010000048e59018202cf019a1602010800000001c843019501d46a5a01fd01be0d010a25000b01b40103040903000501a0010901001201b401a9040103000633010800030409050005740128130d04de5b0a01f701ad0c010a000000018d01a8053002b501b3019b01b41c090a22000777010401000517015a6a018e03931f290d0d3e5701d84602010e12000945016b029a01da12014802c73006d1030a00000002f201019f03956b01fc01d201be50370a23000506010901000528010304080300070b01010700810400170101000304019b040100000900
      (by decide) ⟨60, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block56 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block55 (.nil))
      14 173 0x20006790105d1ed020000030405d1ec0402e8f70f00062501e8f6040404000d740109400104a50402950500051a0102920200081a0106260112810409810500053601098002000836010632010401000b6b010eb5040300055101085b01088f04048905000522010487040300000304080009350107390102e90401b5020100030401b404030e000901010917017d020100000304030408000304080e0008010100030479040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 271 0x3040002b3810fc8040400890c0006019d017d0100064301008003040805000901a401b3160f5e3b02cb652403b00b01010c0571020313000d01c5010192a7d379c706000801c701790100067301030408000102be6e7f03d701d224060c02c4643044600c01100000003003974c2903cf4804821f170404010c000000029d61253b0402b202a001fe7c02c50a3f000b640171020100000108008109000950016791ba668805000657017502010000730201000900050401030408003401e803b40b2602831d01b424010a0000000257334c018c6c3701c5361202d25806010e0000000304092e000701010712013193a8f7069d91040400890b000601010008eabcadb41deef60404008900000f00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block58 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 189 0x1ebc06df050005230164e40ca104030089030400000c0006160105018b010deab4bf03da9607000a18010304028e01a40082000195e90aef0e000a7901050d0169ce09900403008908000610010660010cc304010400081b01080100051301000006d5040005080106d404020400053d018001000604010200030411f68fc307ceba8711d1b49b03518c08bb0403008919000c01010032aaa747a6040300890a0009060100030400000001e28c898a0dadd404030089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 211 0x1201f9511f4018010808000000386e437102a12745250800000001ba5161019a1f019501970108000000672401937e018e592b1d0190010a38000919010d454603fd1f515b2c6c6c5f0a03010e10000d0199012407144b0190019f38014802940c0e00051401124d02cb01cb3408141a01e001d5030110000d5801065401db70240501840a0501ac442404010c000000015b3301d8038f17504a48010a1f00052d01060a010108008104000618010c312b01b502e701eb04890198700624130c120008010105040103040903000c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 226 0x304028e0e02c001a303f560240c02d701e948490c1500083201990100063201980402030006019d01322001e73703c103f8026e08190a0000000012000f01a601028b0200050801028a04030005380107019901ef04010300052a01ec0f029c03a736029a01f91b0c010a0010000706010b620101f90200061101f8010005110107008101f5020600055601f40402000001993b01c23a1306180c0c67593060180c0603020101141c000818018201a8028c01a102c0018e4b1308000000001200050401030409000108008108000f010100030401e9040100000304000000000f00
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block59 (.nil))
      13 241 0x1e102f7370203f3234d1d080000002a165d01921402d202bf7d0c010a00000001c27a01414e02c41b0403aa2c00050183011535028501d816386203910b000540018c2f018f02ae01bf0c1d7301a50162190c000000692a7d0101e301a51003810820000f6f010401d303f9023902ad3501a408000000019b1502c02b6c01af1506cd09640a00000003a41f55700b029c5404c10800000005de018f01d8610f0287019e0766070a41000801010b120101060081030409000108008100000e00102d017f04010000764801d96b02b70c266801a51204d9300c000000010300811d000d0101000304770401000000000a00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block62 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],403,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 239 0x3040304027503d339028001c84819081000081f01b46d01cd13018301e10418010a0d001001e101ff010006018301fe0402000001cb0701a801cd03852d26038c125a486c20050e19000519013a018f029d018901c10382019002a06c0c18010c1400092f010489020005080104880402040006520102f602ec0403ba04223031080c000966010f6c01ed0100066c01053301d9020200055901d804020000131403af436d41420c01843030010c1400053f01090001913d202d01ff1f4101080d00062b019f30019e3c018424590102010a0d00070b0101080081040011010100030403c104010000030400000d00
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block63 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block62 (.nil))
      19 259 0xa01ef0136d704018f01c17a01bb5c166602800180310a05010003041bab04030000031f00055e0123c904010400067c01066301060c01168b040104000801a90115bb040104000c01900112e9020005080112e8040204000801af010bd30200051b010bd20405ef05000501b10105e9040404000f7501061501061301059b0200050801059a04020400054f0180000004f50500061101f4040200000104008104e10b00063c01e00402000028069e2b32321c018001f40c7010010c1500110101051101cd0100081d0104810200052101048004020400061001030403930401000003040a0005010100028b0200000304028a04018902010003040185040400001800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block64 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block58 (.cons rankNineBridge3FiveOnlycomponent_79Block57 (.nil)))
      18 190 0x3040304006ee809ac09000a01a9010501a5014e8e07ec04000601840101049a290488038304cc74120a240c010c00000001ee01d81526019b03d501a1068718010a25000b0101053001f3040100000304030401bf2601fb05ee028605dd281701010a1900050901010300810400062b0102b5020000030402b40402000001fbdfcfaf02a9e2aef301e0bffbf7033e9707a32100051201082701259d823da805000816010304020005100156fae5fa08a4a4040300890b00070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨89,2,true⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 228 0x3040000030405b50800061001087e01049904010400061301000002bf0400061901be01000619010304010800810600051501b50100061501b40100061501063401029102000508010290040204000635012601cc5246018a04c4038e01b8206d0a0011000806010106008104000740019302010300070101074901018d5502eb01a22a414b02a1080000004d0b5974038c121201d84922491212010e21000d470101890201000003035801019001e42a124801d90a0000000304090000007f01ce02ca3d384601ce1801a0390a000000540b048103c06c274204083a00140101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block66 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block65 (.nil))
      21 144 0x2f1020300093d010b010106680108cb020300051901ca040200000bf70700056f010bf60200066f01057201c90100063e010304008003042b03dc02cf061e310b01a41c01b40c010c0000001a000d1001f3040100000000070008100106cd02000c1001030405b7040500051c010501010002f1020000030402f00402000000006d0201001400050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 202 0x221701c001842f2001e1272c050a00000039054e01904d404f1424066601b40c010e0000003201b501d301867f0610030800000003b33512019f4a150201083f000b6b012f3d0184019a02830f039a01b002030a000000021f018d01e101a301e018019c48476d250c00000001920397019c040a2601d301ac010137000a2801310290028601a93003c701010800000064049801fa3c018001b24e775a020a1f000d2e01078f1c01b870150196019801ad2c6d0a00000001081500080a010107008104000f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 183 0x1900298031e0c2f14280573180d00057301332c01947a018a0c060601b56c0a0000005a5601b5387818701c4c490a1d000a0180010800810300062d015f018e4a02c4480414782b01d23b0802010101100000000301a701c51308028474028801b1282600083e01660381082801d702c202a00190682701010c0000006e1e1629048202d0029802a205020a00000004b302a7019801d34d0501eb1818010a000000003b000d14010107008103040907000c0101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],335,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 167 0x547010402963502b20f02bb140b01f1080e000e4801104401e904010300072801970100060801960402000659010403d90a01be01c42402b8019e0b2f010a1100051401075e010e5c01b10100065c0111019d313b407b1c44040c0c01e26e018c0401101400051701073301a5020200050a01a4040203000724019b0100052401e3201b0f03ae2a0601080a00050e010901000a01010003040385040100000304000000000f00
      (by decide) ⟨167, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block70 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block68 (.cons rankNineBridge3FiveOnlycomponent_79Block67 (.cons rankNineBridge3FiveOnlycomponent_79Block69 (.nil))))
      16 414 0x61401051201f50401000005000602010304000003040bb30401000002a601b22f067202b60198049e021e02010c1e000c1401d7040103001002db010a9d0401000003070005190106cd020005190106cc0403af020100030403a604040000000002cf14000502be0102ce04094001bc018e2732441108050100030401a7040400002c19019604e51d01a73101dc01d402b4102a000501b90102c43202920735019c4206180c01d86c2801906818060401021400000001081f0007080106008103000501bd01ab021d0b01ef5a028e4d02dd3204190a0501a702018e02b0019a130e445002da4e0602010c05040000466717018b02e801c10b5401d83600052401483b018d2e01fa5b6c0c01d8795e020f00053d01c42102c45403a41a2c0202010a00000001ac01a701893401c44f01b801081e000b4401491302ae02bf02e842082c1a3c0c0e0005290101966a0102c2038a15019e028101d8490a0000000c62029c02f801a726029e01d86a0101010c2600070101051e0107008103000e0101050f01a304010000000001970200000304019604021200050101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block71 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block70 (.nil))
      19 246 0xd1a01c70100091a01e30403000005000a640121c10410e90500062601e00403000005000602010632010a300120b30410a105000501a4011099040304000612010822011e99020007140180000000000500070e019b0100050e0104010006410119910401000003890702c84402be0c01a201903e030a0017000a2e0115cb0200050d0115ca0402000011cd020900050c01cc04020300082501119904010000000008000615010fbb02000508010fba040204000b1a01040aa10405930600051f01059004030000030408000501010003eb030005180103ea0401fb020100030401f504040000000077020000030476040200001d00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block72 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 302 0x244e01cb028d02bb4002a03e01b94b2602c51200054601c302b2432848180c01a9171801bc5e721e040101011216000a01c601eb05957105042303f06701050c000560010e1601ec1b03900484012402c401d86d0c110006019a01154d01053701bf020200054801be0402000002b202fe750f01a131060f00076a011d05a42401a102058e3e0222030a000f000a0e01010700810000010800810a000f01a301b50401000001b003330392019c18019c01c018490a00000044018301e101a94470261812018a484371250e2b00083f0105040103040903000e5a01ad04010000356437028e2702cf040908000000401801960d028818331501d80120000619010800000001d301a52901fe4c02a7018b4205020a1400051a010400030409050012010100030401a5040100000900
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block73 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block71 (.cons rankNineBridge3FiveOnlycomponent_79Block66 (.cons rankNineBridge3FiveOnlycomponent_79Block64 (.cons rankNineBridge3FiveOnlycomponent_79Block63 (.cons rankNineBridge3FiveOnlycomponent_79Block61 (.cons rankNineBridge3FiveOnlycomponent_79Block60 (.nil)))))))
      22 188 0x90e01ff0100060e01072801a504010300052001c801d603990191067003dc0501d2410c010c12000e5001b50401000001b302a702a8019e028f02e947018f0101910a1800082e01a50100061701a40402000643010300810300051701a1020200051201a0040203000c5401030403930401000003040000000002d91000050f0102d804020000000001d5020000030401d4046b02442c01aa3525270c681c050a0567020312260c2c3f4e600192410a056502073300110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block74 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 202 0x123d038f6c5b0192080108000000076434019d1302a71602c06b020a0000001f01ac2304d2132e01aa1201c62c00051101029a02be5d4001c05b550c040c000b70010a57039101b51e02e8015c0f010d00053101d601fc0401c2028d2101f31d01b44d0a10000f62012c24019b0c02ae056b01d86c6d0a000000018102ca3e0c019d01a9029b2106010a2100084001ae456c4d02ac4801ef2448010a0d00091d0126018d667e03bc02a8040303e3019c020301010e140014010100019f0200000304019e040200000e00
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block75 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],199,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 196 0x30403040702d47601f901cb066e05a501b9010a1400060c010700810300093001ed0100063001ec040200052801030402b2341501c45f02e501b3049c660204010c14000e018001e9010006018001e80402000002b54e01cd01de0296430b02080000001a19140e02c40a02f701900e1e0423000532017203d45501960a018b0c1a01a602e812070c12000c3301b303b25501ba01920d01a813110a02010c0000000108008100190005040103040903001001010001df020000030401de040200000e00
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block76 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block74 (.cons rankNineBridge3FiveOnlycomponent_79Block75 (.nil)))
      13 267 0x1201e901c6146a7302b801a72401b93102ba40370e150005160102cd2101e01601fc5a73776c02c202010c110006490107008103000d6301db0401000001837f120602c9018418019c232553790c010e0000003108383001ba01cb01bb0f01b101bc02032c000528010801b701d3020200052301d20402000001a161515102bd20070f039d2302010c15000e2801cf0401000034135a01f81b240c3a2630018d040c14000622010d140101c7040104000d0101050401030409003c0201957541355f020800000047018d018d716001d24801081d00093601592159019e028a01ad21126c02c002030c00000017039203a502aa230c270201010a2200070b01010800810400110101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block77 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block76 (.nil))
      19 224 0xa7a01029401b51601b802a1018120080801c001c030602c02031018000727010c01ba0114af020005080114ae0200063a010c01a10112e304335c5367018a01bf12160201ea0198050c0509b10203190006590109ad020300055e01ac0402000005000602010875010bbf02000508010bbe040300050d01062b010af5020300050e01f40100063901070a01b704010300070e01df0100060e010625010aa502000625010900000008c9020700051201c804020000000007000a120108a3040100000304080007010100030405dd0402ef020100030402ee0403000000001500
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block78 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block30 (.cons rankNineBridge3FiveOnlycomponent_79Block29 (.cons rankNineBridge3FiveOnlycomponent_79Block27 (.cons rankNineBridge3FiveOnlycomponent_79Block26 (.cons rankNineBridge3FiveOnlycomponent_79Block25 (.cons rankNineBridge3FiveOnlycomponent_79Block24 (.cons rankNineBridge3FiveOnlycomponent_79Block56 (.cons rankNineBridge3FiveOnlycomponent_79Block54 (.cons rankNineBridge3FiveOnlycomponent_79Block53 (.cons rankNineBridge3FiveOnlycomponent_79Block51 (.cons rankNineBridge3FiveOnlycomponent_79Block50 (.nil))))))))))))
      21 210 0x450410656e3d103a56310a000000323c16051b757a16480e0a190005300132037f01603026019b17190a000000292e0190021a460190042c010a00000001a0090d520c3c2709481206010c2d000d280140028403866201b301c703890e110302020c00130005600108008103000a01010c0f017101000c6601051f01052d010289020300051c018801000a2f010080030403040400000900072b0102810401000003040000000001e9020f00051801e80402000003040304030407000304071000050b01030401a304010600170101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block79 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 222 0x1873f41029c01f52f01fc049c41080f000615011705a92d01a60290018601df4206010f000c018c010515011401890502d30601b63002080c0006160101810205ae740601a04b0a350d05020a057f020314000a6f0179020100007702010800050101082a01a002df3a1c7f0c0190305208362f01010e000000019e6c6601eb03f6312a180c01210008150101a35e032c33541a01fa0c038d0a0e000b42017f01000518017e040200007d0201000900050401030408007702000003047604020000730237311b10362e0e1e10042001c10c0571020323000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block80 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨61,1,true⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 277 0x2901ad02c401ed02a8075a2402831b1402a024010e00000002c13504bf14029a2a030833019a02bd740c2a00056f010901000659018b0202ba01be1c3401a101bf01d72b661434010c050189020300000304008003040822000535010181020c01f001b402d201eb5f472c020301010c057f0203000001030081000000007f02240006019c010862010700810304090000000900067d01018704010000018502018d02a401cd6520064b222f01d8420501010e0502001f00050401030408005801b9039101e146603902af029f12000513013701a504fe01b501f30b04e51a08020a1000071c01018e018c01a601b201d301ec3d02ac02900f01010c15000d19017d02020005090103047b040105000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block81 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block79 (.cons rankNineBridge3FiveOnlycomponent_79Block80 (.nil)))
      14 289 0x304018d025601861f02c530100198381001850b490c05018b02787a028a2001e4014d03ac0805018902052b000c018d010701c801753201d03702c801ae02a01403020a0f000601c7013b03ae02cb02ad02b81c01e01c3c0b01100005019301019001a001ed01e21901fc480e01ae02e066071300067c0103040403000508017f01001101b2010524010187020494775e750201bf0b215a049704010c05018302030000030403040800010800817d020100007b2a000e72015c153501a501d82347020800000061018503bf02d801cb5d039b29160306010c20000b46010183026801c273182b0530434d335d010c057f0203000001810201ba04f411756b4b236406010a0502002a000504010304080079020100007702010c00110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block82 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,3,false⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 266 0x3ff0200063c01fe01000a3c01052c01f904010300066b012c0a01be048501ba06200108000d000f7f01e70100061301e604020300093901d1010005080103d004030005019a01080003044602b40287447b0702fc0308000000787401e62003c35301c56840210a2100050601063301090002ec019802b807028514080a028f6f6020601c0401101800070b010108008100000007000e2401ff0401000001e001c0019b06963202e73602bf0c010a1600090101051701f3040100000304008003040400000002e9020000030402e80402000001c3f38304d8e1e70390f8fb0301c49d0d94040300890997f5cdc51086ecd2810cd88a9acd0323a1a23f8f040300894b000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block83 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block82 (.nil))
      12 186 0x30403040400052501ad04010300066c01050801ab040103000507018f01000657018e040203000801850115d7b78921d7e8952defaad10349fe088a110012018501019f49019807d80303b102831804010a1000092f0104a1020300053e01a004020300052401040190029b0d01840502870c0c04048c1c01a004010e1600070101070a01a3040103000633010387040100000304040003040bc7d7c725fef89b07cccb9f0343ae07db0403008921000f010100030400000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block84 : (⟨[⟨3,1,true⟩,⟨5,5,false⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 269 0x30418ab06000601930106019d0104bcfcfb04f69cdf0d88f7b3035b8908fb0403008915000e01b0014181042ccf02010003042cc904030e0005019e0105770106c8760443105f010298536d08010c0f00070801087a0110a70401000000000ffd0a000513010ffc040204000858010ebb0200052d010eba04020400064e010cbb040100000600060401008003040405000504010304020000000b8108000508010b800402000003040304029c05bc06019a02af050408057b01c0010c1c00050101092e0104089904010000028e9bab01f4a0ef70a0e3032f9b06ec1700050a0101ec870fa605000c200103b8f4b7d15897a4dd02a3c89ff9032fd5f849b20403008918000b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block85 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block84 (.nil))
      14 330 0x1bd406f80403008918b2e5e8e904f0c7c89502118905d20403008957ceba8d01808798e96cc1bbd50355ad0ccf2e000a1e010866010558010e9ae98403e88f040300890b00085001028f01ae0082010003040195ef040100002af713000565012af60415bd020100030415bb0404000003040defe3d302e393f706e3f4eb03018df30b980403008928000e6d0103040b9701d500820dc3ba9f14a594930ceceed70305eda819831a000a3d01050701a701000508011ca6040300060701c3010005080111c20402000003041396f2e50cd684e106f9f7ed03648409b219000c5d010a550119c0f0f911caaee509e0e2a10304a4db1581120008350114b590a71aebc1bb1c8ffebf0303fdbc14860403008905c9c688950794b8f7d10abff295dd03028ad6d101a48e04030089310007010100030400000001efcbeb870ddffa04030089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block86 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 158 0x10600810400065b0104db465301882702c404960b67010a0f00090e0101080081040005100107008103000d7b018f0100067b018e0402000004a0651e02aa541001825d038c250a14000a01010504010304090001b60201914501e2018624180184184b01b122010101101b000720016325084461029e028f029f0101d842070c11000b0e0103040403000e010100018502000003040184040200000e00
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block87 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],257,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 258 0x30402f10400064101f0040200002b0401a10775039c6002ff01840d0a00000017000701930107008103000f01ea01d501000801ea0102ab0200060801aa040200065e01dd480701e9672601c904d31b1a47020c0000000d503502cb3018101601a46e30018804020102100028000801ac0101cc018601d5061002ce01b8180502a14e2c1c6c220101011219000e4801b90100064801b8040200054001090001ad24063804f513018d752e6c1e0711000618011a02d501a601bc01cc01c031414801d701010c13000f300102b5020300052b01b4040200002e451001bb1302cb180c01cc303048120501011019000e010100030402a1040100000304000000000f00
      (by decide) ⟨128, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block88 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block87 (.nil))
      18 215 0x3040080000006f9080005080106f802000601bb0107180187040103000501b8010401000601a9010801b40105b90401000003045f01d401a303dd7801c04001880280010a19000701940101f31f01ac6404fc180201b502d17008090c1200104d01fb0100064d01fa0402000001af30019d01e57e0801d501b3530b1400091501eb251867059e01c2033b120e02010c0f000509010108008104000a010106240104dd020005080104dc040300050b01051101e3020000030403e204020a00050101000304028104018302010003040180040300001300
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block89 : (⟨[⟨3,1,true⟩,⟨5,4,false⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],605,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 240 0x30403040304010500810a00081401079d0200061401080101051101f3040103000601b80106f90200061101f804020300072901d30100062901d20100060181012e79320901bf02a102a001c060010e00084401050f01a70100060f01a6010006019101060100060182010601000501820102eb7d01d220284c018c050800000070019262018142064301dd540d0a1d00050101064d0100000200051501e704010300060101051501cd0100061501cc010006150103040000000005d10800061301d0040200050b010080000005bb0600061101ba040200000108008105870200000304058604021400090101000100
      (by decide) ⟨302, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block90 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block89 (.nil))
      22 216 0x60197010c01c20103c102000501e00103bd040404000507018701000508010c8604020400056d018009d90300064101d8010006790101f20587663e01c2706119791e0d0006130104a93860028a041001ea1204010a00000011000f3801c90100063801c8040200003002e3029b01803802881f1108084001922a020201100000001e000a4801081f010981020005080109800403000517010304008003040080080008230106fb020000030406fa04020b0008120104dd040100000304080007010100030402d50401ad020100030401aa040300001300
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block91 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block90 (.cons rankNineBridge3FiveOnlycomponent_79Block88 (.cons rankNineBridge3FiveOnlycomponent_79Block86 (.nil))))
      14 227 0x2102b230324652408080190310c000000132305341d01b21038304810091e000501b1019840481904574b02080000002a01cd35060c03090957610a0000005a680e2041018821070825001101a1010a6601b048361204441503304848010e10000801010504010304090017770289560a3e01a85c04190a0000000f064401da343c029c0d0800000002eb216e03c13568100b010d0a0000001e5501d83b565a21070190010a3f000b34013901bf3b01bd0490141046026606010c00000001af345d5401bf0c6c3624512d6c018c3a0c0302021229001c01010003046b040100000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block92 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨89,2,true⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 245 0x501e8013501c47c019504b71801f00288490a0000001602a73f042201ba058905a309010a21000b79010807ed01ac3c02cd0302a4140c010a0f00075801065201074801a70201000001c701ad01942a070202fd200a010a00000039018e02a23401806a361201cd5f0182030c290007170103d44e6301d801bf4f3602e901fd230a10000b76010701010a62019b023b02741a01f01f0101af63120c010c050200001b1a0180029e01fd45061518190a000000019a02ee1b01da0801981e1908330009250102a05f02c4018516042c7901d5040a000000038a03b0225001f54a061c000910010106008103040907000e0101000100
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block93 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block92 (.nil))
      18 198 0x1000845010801e2010948015f9f02000517015f9e042fd50500061701cf040400005eef07000571015eee042fb902010003042fb704040e000a4e0106100119df040104000c1801168302000a2a01000002000a12010ce50200085401084201049104010400071901800100063c0107c9020005080107c80200081301000003b10400060801b004020300050e01040108008105000610010304039d040500051e0106110102e1020000030402e004020b0005010100790201000500050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block94 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 275 0x30401a004bc01bb01d72b5a03e02201010a12000601fc01086301c7010006028801c604020000472d5604853b6a340182018010421300065801e102cd019d5e019611490190480d0005580103df123503e06001b90d01f72060030f000574011001ce01b4463201ae2301fb01020a0f000e01a5019701d801af3a313e104b01d501cc06070c000000018e1902d201ae02a20188084701010a2400084801c55a01ea02ef0287124b018d3e3f174201d9020e0000006901fe01be1103e7485803ce0e0804260005160102935302d70282040190018c4101de2401010c13000a3101080081000002292002ce6b01b601ee21039d01e606030c0000000304091d001201010001bd020000030401bc040200000e00
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block95 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block94 (.nil))
      13 152 0x87a015501db06c6500c18124b018d48240a02ba010e1300080e0107008103000a490101b502030005018201b4040200001d3023617701d801900945410112000523016b02d5221b060c6c1903217d070c0000002f02e018020601800d5311020d010c20000801010f21011902871001f05501a33601ea48662901920c1200060101050401030409030010010100030401ab040100000900
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block96 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],463,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 197 0x3040304030406cd0800061701cc040203000c550106b7020005080106b60403000501a3010701c201e30100084e0102f260392902d3131001920196303061100006160139019e01be37018d380a184c1803e0010c1100071601050101122701a3010006740103046401fd405c01895601a909080e00114d01058f0401000011360190028701d9600901a2153f01e1010c180009220104f1020300052501f0040200003f561103b22b57091c04010a110010010100030404bd040100000304000000000f00
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block97 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block95 (.cons rankNineBridge3FiveOnlycomponent_79Block96 (.nil)))
      14 225 0x72301071b0106b9020005210106b80403a30500052101039c04040400075e0105190115ff020005190115fe040b8105000519010aff04040400053f01cf020000030403ce0401e9020100030401e704040000010500810304090001944506ad4d3a1a01dc02f636010a2d0014018e018d04010000091a264f493701b60d01050a0000000192782d37043b2625080000001b01a251061329300f210529030c0000004860221274018e310112070a3e00143a01fd47131d455602ad2a03010a0c000801010504010606010304090003040907001201010003040183040100000900
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block98 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 232 0x384701f30593018148423e1e01e86a01db0c120006018a010a1601d304010000010500810900050101076a0101c904010000384a050c01c001d30c60302e134d02010e0000003836019102984371117d0225000512010197018301c81d330190362a300d00075401090100052401441e02b60c254769033c1602010c000000184501ac01ec01a828343002030a1f00074101062701751202c1103f01fb270d080000000201cc7e452f018030019001c0010a1d00051901062c012c0187011703d502aa5f03080c00051a0103040304040000002867363b7101038002c30d310a1500140101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block99 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block98 (.nil))
      14 200 0xe01ec010581020000030405800402cb020100030402c004040000030402e14703f401b901b102d9019604022800073601090000000404090003040a00117601e1040100007a03a601ed02cb01b35a02b601f503010a1600077d010400000003b501a102bf15071c01e82401c002c4780d0c0000190005650104040107008106000d2801df0401000002c905de2b0c02a01f5b040c01970a14000b0101090c01d50401030008170101bf0401000003040800080101050e0103040304080003040800000000000e00
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,2,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 261 0xd3b01db018d6a4a240b0901d1018d3f0c0000001c24029a01b108660c01d80d404e3e0c00000001e66b7d14225a1e01e43a019209040c0000003201dd029f20246d01fb1602010a0000003101d601b913030a4018491f01d54a01010e5d000e01b101bb12672e3101d86c481831476c240e01a2020102120000005f0283197c1801b418786c13590466032800082901667802ca136b3c0c4602c6250a0000005302d101b8134818784e1e092e0b0195020e22000910010901000b0101054c01bf040100001b595920280c01d102d1601e6c01d90c1500081601da12028d01f9207b01c5026c510a0e0008120108008103000d01010001b7020000030401b6040200000e00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block101 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],239,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 172 0x19402ba01dd01882d6b3d2e4920040f00052a01485301d53d01e21a02180c019c01c02c03020e00000015028d01b4103648242034018401d8010c27000d3c0102a91b01c503a403e34c406e08000000010700811400054e01080081000005000c100101fb040104000901010504010304090053296701c729240c6038321e390c000000019f27018f4a01b51f0c0c1203220008150101d3038d4701e0302419176c010a0e00100101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block102 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block101 (.nil))
      15 251 0x30403041701ff02a002b401f004100801b12712676f01810e000000028c02a06401ec603046070b018101a72701f9010e00003300102801a5010006018d01008001e7049a0901cd293602f57e4d011000116501a10401000001040081029f0b00062a019e040200000493018425019b54302a11010112001073010291020300052a019004020300062a01028e6a01b402890e01f501d67001fc251000094201072101028d04010000030403040900510184114c03a9018c0c3f010119000619010304090002ea271e01a001c94801dc029c0c3d0a1400110101071101ff0100061101fe040203000501010001ef020000030401ee040200000e00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block103 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block97 (.cons rankNineBridge3FiveOnlycomponent_79Block93 (.cons rankNineBridge3FiveOnlycomponent_79Block91 (.cons rankNineBridge3FiveOnlycomponent_79Block85 (.cons rankNineBridge3FiveOnlycomponent_79Block81 (.cons rankNineBridge3FiveOnlycomponent_79Block83 (.cons rankNineBridge3FiveOnlycomponent_79Block99 (.nil))))))))
      25 215 0x2000a7f010801000544010ce502000519010ce40406b5020100030406b2040d00056601018f0203000526018e04020300064b01030402e101d4038102cf04af02070839570190010c150007250101820801e503ad038101ad02b501826e310a001300125801058d04010005000506010800030403040600060101050801e104010300050701bd010005080103bc04020000030421e18f8f14c4dfd3048ddff70368fa09d004031b0012310103040200051f015c93a99608c3bd04030900050f0109adfb97a41edfb1040400890c00170101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block104 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 156 0x19217044c01880b3e262502a601250c00000062452c028c73653030301d0009019a01750d0902b52a3018563a48460c000531012f019526091a0485287e01e06301010c10000722010617010b691f2a583702a101ab01bc01c610030c110008140107008103040906000d460101bb020000030401ba0402000c00101001080101050401030409002601da0a702739304848010a1000120101000100
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block105 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],261,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 300 0x3040200070a01ab04010300074201a901000542019f4830420d01a5554f28573001d12e030e000000416c1c496d01de01ab4701bb040a220009100103040903000e4d0199040100000101e902a07f02f970029d1e595e022202010e00000001a402872d7402d003d901c5030800000075019901bb02e2018b018301c05a06010a3d00106c01a5040100000f68244903af4801f7375210000512010f2d1b01b801ac1403ec018606010a0000000d620a20019e0202d20e02cc342020000b19010901e53101c0074a6e010e01b002010c10000b10010901000b0101053a0195040100004d33019002ef018a6a683108110005160137301602f7080191018f6101902e02010c11000b250102950200000304029404020000270201fe2c2222105501a20a0a1a000e0101000100
      (by decide) ⟨130, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block106 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block105 (.nil))
      13 166 0x304030403933578019101cd01e27928039c040a00000001050081000003041f000a2a0102cb0200063901ca040200053101008001f06a321201dd028803987847020a1100105901c5040100000104008102c3020c00054801c20402000001800181019c372c0280414f30010a140005180101b303a74059344e01860c0c04ad100201010e13000714010901000b0101090c01af040103000501010003040285040100000900
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block107 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block103 (.cons rankNineBridge3FiveOnlycomponent_79Block102 (.cons rankNineBridge3FiveOnlycomponent_79Block100 (.nil))))
      16 282 0xa250108928103000524010892800404898907000534010489800300085201062d015de302000531015de20402000006000c390143c70421e70500051f0121e304030000030700071b010ecb02000501c6010eca0407a9020100030407a504040e000501010d1f0105885b7a01db6c2f023b01d8130c35444111000552010504010304090300087a01af02019021019f019e0d130201080501ad0269561201ec391a30010805040000223c01833642530d30302a00052501230e087d1a132e263c30230d2e030e0f00072201525134400397374e2301010a0000003a4e4a01a522018301a907081b001801010001a7020000030401a6040f2f0d336010080b1d1b05130d10080402010101140501000304530404000000002c00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block108 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block78 (.cons rankNineBridge3FiveOnlycomponent_79Block73 (.cons rankNineBridge3FiveOnlycomponent_79Block72 (.cons rankNineBridge3FiveOnlycomponent_79Block77 (.nil)))))
      18 231 0x80a010a01ff0112f30409bd050005580109b9040304000501d30193020200063e01040202000849010e01c60105b7020005430105b604710f6a1601053b2718010a0e0005610102db040404000617010192d90449af060005250149ac040304000829010801830130b50200054c0130b40418a50500054c01189a040400000307000948010db7041d031f157701ec080193494202010c050100030406db0403000003041f000c350103a3020300052401a20401d3020100030401d104040d000820010615010183020100000304030408000304080f00090e0103047f040105000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block109 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 180 0x10b0f49d9913daf1d185359f8ca5810312db04b01400097e0110e8a22e04000a018b0156df09d10400050a010fcb952e9b05000832011b938d8538c189d931ce94870301b2b60df50403008916000604010700030403040200000dc0f32cee0e0008350112e4839521f9a6cd24fdc7a503018aed0ce61200060d010700000d9104810403008903040000000be6b42b851500090d010c9503f7040300890800061001010300810000020200810a001d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block110 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block109 (.nil))
      12 282 0x1ad904e205000901920117fe9433900500072b01088902cf040005200145b407d80403008969b0d7911589de9d07d38089e90302db8711981b000e019401b7e88f01b8ad06000920010fc203d1040005090133ab06ce0400050a01059bb617eb0500090e0177f6e872aa05000a01b70102a4b99301e1edd70219a304dc040300891100053f0116db9232040007410103040d90f0fb279ebbff0241dd07cf0403008958c5ac970aa5b685ab04ccb4ecff0302c8d1118427000a140100000002a7a0f201b6d40a0008510103040102008106000947016cbd0aaf0400050a0113bf8d31e00500072c0106c702c6040005210138b407bd040300894783eeab0aa1f5dfaf0790d284c303029a8710dd040300892000150101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block111 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block110 (.nil))
      11 310 0x3bea2b703ce83bb03d196ef031dff058011000601ac01055b011cc6f635d905000801aa01cd02e00300054f0194be9f01bdbac301faf3e70352d108890403008905dffa818b0ba6f3e38f09f095a4b303039d95128729000e019e01f39a8501c1d00600092f0112bd03e80403008901cf9a9bab01de80b18f0186d79fd3033d8f06f81c00050a01069ac6198405000a018f018ee2d0788a0403008909000901a6011df7040300052201053f011af28234d00500072d01098602d904000522014de807f40403008907f4b7aaff0bde99d1f30cc093d9d70303858c11d81d00081401030400000002ddca9e01bde00c0009200111b303de040005090139c706e70400050a0105eca118c40500090f010186ba8b75d7040300890a000717011082ac29b3040400890304070003040710000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block112 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 67 0x70101050401030409007f4c05765901bf3501bc019002a10a1300072a010e24015f4801d82502ba091f2901944901d3010c1100070b01010800810400150101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block113 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 242 0xa1701000004f30400062101f20402000005000704018001000c3d01049d0200050801049c02000601a7010c40011103d27104ac0501f72403f632190a0f00070e01030402000d01a001db04010300066f0101070081040009018a01bf040100000c1005fb02ce01d749018e01a979018f01010c1800083201b30100063201b20402000001ee039a02a47301d24e01d824180c48543c420401010112001e000c360102a7020300053101a60402030005310180440201d802ef4101e31901b40190010a11000620010800810300060101061001030402910401000003040a000501010001cb020000030401ca040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block114 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block113 (.cons rankNineBridge3FiveOnlycomponent_79Block112 (.nil)))
      12 146 0x304008004b34301b7028503c304933001ba05020a00000018000a1801029104010000030400800a000a2701050d01f50401000001cb0700061d01ca04020300063c01061701073c01bb0100063c01ba04020000010700810900052e01b70401000002b601c5371301fd0b604848010a000000010800811a0006010106110101ab020000030401aa04020b00050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block115 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 211 0x61301000003df020500052701de0100084d0102c9620101a845346b244801b424010f000756010701a80103a704010400071501ff0100061501fe010006150106300102810200050801028004020000060006040100800304171a01db4a028103a7026c01c5018a02a7130c17000f600101cf0201000001060081750201000000001605176104985201f2019036130a00000001c902a4019056481101d301f0123000061701061301c903bf256204c3021e3915010a0d0005080103040903000e010100610201000500050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block116 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block111 (.nil))
      20 268 0x3042ecf040100000a00067d0102870200050801028604020400086601030403dc6601f7019001a75d1d4748018a04030c1400090101095301e7026a01b202fb01a3222201dc192f01d90a0501e5024603e1264703d367240401315f010c0501e30205000003042e00071e01b30201000003040080030400800d00050c010200810300092a0199022b03b302ae018a760f1879080501970203fa3b2730240d3e0e02cb0d0a05042100080c01010400810400084b010effac8918d28a8d1594bccb0304c5ed15b60403008902c5cbb9c702a2e3b2b301eec7a7d501cbdfa0c102beb9caeb01e7b5b8f901d681b5af0716dda22ff404030089430007010105040103040700000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block117 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 148 0x3040400074401074a0106a1020005080106a002000629010001000667018b010012370101e7020300053201e60402000003040700084201051801071601029f04010400062801070003040700000700051a0101bd040100000000262864600e484801e801c8010a00000003040304040003040921000718017102044301ec731d01c4791808056d02031100070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block118 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block117 (.nil))
      10 226 0x196dbe90291cb95021ce205c60403008903041300057a011fab903bc005000a340101d1a4910194aebd018896f90365ba08f904030089028a8fbc9502fa93c4e10390c7c6bd0303fba614802a000a140100000003c7e48301d6c70a00082401030402e29ba502b2d6f13daafd034b8507d81200050a0107cfca1bdf0500095f0101afa6bc0185870700064f01030403040304040000001c90f8e92bcda5e122c8d89d3285859528a982932ee0e1c7169fe78b0701a0c50ba0040300895bb4c5af0699a39c8b019ab9f1cd06d8a8c8a904638ace6484040300894d000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block119 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 252 0x6060107019601d1040103001001e70102ff0200063101fe04020000050006020105180107630104b7040104000e01b401029902000003040298040200000000048c086001e901d361134024010a0000003502d801c803b2019e16010518070a2f00064801065801ea4004a56a0e02bb2601b2038c250a0f000933015401b502ab04c06e02054c04a90d0a0000002601b95b02e401fe0c4b6703fa01d86c010c24000508010801000508010304090300060101072601018b02484401820186038225090308050189020300000304030407000304071f00060101006f0276304a30035d075702010a056d025601af0d190801f6040108050400002000
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block120 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block116 (.cons rankNineBridge3FiveOnlycomponent_79Block115 (.cons rankNineBridge3FiveOnlycomponent_79Block114 (.nil))))
      14 214 0x1dc405b40403008903040b00050e0120dcbd3a870500094c010b9d02fd040300895daab57d96914ea4ed0360c908dd040300890ba7a7d6e904e6b1fda50684de8ac10303e2ed13c22f00081401030400000003b1e8ba01d1a90c00092c0115cc04900403008904a69fd901e3fbed038facc10347b607c01900050a0107a0c81b880500094e0101a6ed8c0181e8070006160103046b67008205f6b4f9010298dd0ef110000628012e93e7e12cdcf1b90aabaf8508f4b8dd0cc3b5fb29999f8f089ed383070191b80adb040300892600170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block121 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 209 0x304008042018f5f01ed03a002c80306d607010a14000c2601eb0100083001062c01030402000e0101060a010397040100000600053501ad040100000304008003040900018503a601ae03d85f6c4854018b1d02b2130c20000701010730018d01000630018c01000630013a02ee690403d401d02e0c01ca01b422030c120006540107008100040006220185010005080102840403000542010900074e6d32134901d86e46250d00061601028f356601b901cc018b02d6028e34030a11001601010001eb020000030401ea040200000e00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block122 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block121 (.nil))
      12 177 0x18902f601964d1401ce01b91108000000028901af01824e019801da1721062100057b012701ae3204c02601a502ad02a03b0e0a10000d2e010552068911384718130e100a00000001070081130006650105310108008100000006000d5f017f020100002c7d01902f3c0c44042106018d2301010e160007320101d51d1f6e0802f0021408010c0008180148048101d10601ae019e02920190652c0a110008010105040103040903000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block123 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block122 (.nil))
      15 175 0x639012389020005470123880411cb020100030411c40404000003041200101c01060c0106a104010400084701059904010400091301f50100061301f401000a200104d70200060d01d60402000004c5020800051401c40402000005000d18010404b304010500051d0180030400800000070006150103ed020005080103ec040300050d010501010002af020000030402ae0402000000006702018b1b08081d60131501b0010a0565020300002500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block124 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 151 0x6100110f3040104000625010510010407f1040100000304090006330103b9020005080103b80402000006000604010080030403040000000004920701da01cf04cf01d31d1906010a1a000b0101082b0102b7020005080102b6040300053301090100060a010400810300060a010191020104000701010073023e4101a301c51e1e0c4869301b250c0502001500050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block125 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨83,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 236 0x30409000304090700087a01b1020000030401b0040200004810018c01c801d5018709232319000540013e02b60501b3320183018101db0196070a00000004a1029f01b26001e701b7624d0822000b3d010901cb4301e1019c6701dc0202be030a000000019b482b01ce7203ad02a07a01ca0d0d0802010e27000810010800810300070101065501a1021301f17e01b52d335d2f04010a05019d0203000000001b7f2a01d22401d82128080000004225606b019a01aa126c303c6c0159130e37000b2c0142018f0f6c01a7483315266b0a0d0005140101060200060801010700810304090700100101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block126 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block125 (.nil))
      12 196 0x4000801af01018802000628010188fa0444cb020100030444bd04040f000a600108170118fb020005080118fa040200000600082001053101f3040103000631010548018001000627010e71010acf0401000004f3080005080104f20200083001030400800400074e01f10100060801f0040200060d01040100053901d70100061301d6040200050b010080000003a90600060d01a80402000003a1020800051401a004020300080101060c010304038904010600050101007d020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block127 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 270 0x2000b350106018401f1010005080107f002000801e6010401000520013ad3041db102010003041da904030e000d01cc01067501830401000001c70303e901a202b201e4061401da2b018f030c0000006b02e901a41701b76502d701d8038f220a0000003904a8028c0501f8600c02fe326b3e00082e01090100052e0107d9034301cb267901c40302030a00000001bf048b7d02c701d5390c15028f4601010c002400051a01063401070100062601052f01c504010000030404000304090c000527010900010700810000010800810000000f00081d01b3010005080101b2040200000304030408000304080f0006010100018702055b1a361701f60b0f050301010c050183020300001900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block128 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block127 (.cons rankNineBridge3FiveOnlycomponent_79Block126 (.cons rankNineBridge3FiveOnlycomponent_79Block124 (.cons rankNineBridge3FiveOnlycomponent_79Block123 (.nil)))))
      17 324 0x16d993e8cf2185a6aa9306cdee88b7031a9505e21400061d01050e011e96a53df30500095b010ce2039604030089030401c0018a008266f788a7018fddffbb0197f2cabf036de609a72300061b0107bbd3ec83098df5a69701e997baeb0304a58014e81500081401030400000003ed9f8c01df990c00092b0118c604b30403008902b6d1cb0495e6af6ae1a303519b08801800050a01089fe21cee05000901940101bddadd018ab50700062f010304018271008218dceee3079fbdeb59bdcabf488099c751deaeb92684f48d1da69bd10702bf970fef290006550136fadbc92fdbb5c104cdabbd3deca7a52ee993d33cfa85b7198ba1bb0701bc810c97040300891eab81d8f10ccd83ebd917a486d2d505c688e5bd24e3d9bfeb1ddcdeb9cf14eddfc383076b9d8268880403510007100113a29bbe03f38b040400890b00170101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block129 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨97,1,false⟩],257,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 171 0x52f01d50100055801040080049701d401d601de4c02914601ab3a12000f01a40102ab020300052901aa0402000003041705f1081f1301821e01eb018901903c0d0c1900103c01a104010000039d04b901df01d1034502ac2c101300075101792702d3019001dc01ea018c03e6019c3d11000b3a01051c01028f04010000018b1d2b019f01b474019018302424010c000000030409005d02c85f7403b23a0e4206010a2b00100101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block130 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨97,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 214 0x10600810600061e017b01e6681e3701994101e001ab2e0a00001100050c01087d010108008104000a520101850276091a01946702d95a0701010a0501830203000000000c030298019526221d09018e250a000000694215390401f8244801902d0b110c00000001e62261481e2a0a2462490a48000d64010e17038b13315d376c01fa4205040c0f000601010504010304090002083d03f327450195274501d60212000513013f019a01fd7c03b6191d24126b01010c000000083e01812b039601a31878640801b42301010e2600140101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block131 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block130 (.cons rankNineBridge3FiveOnlycomponent_79Block129 (.nil)))
      17 249 0x63b0115220109810200050f010980020006300106fb020300051001fa01000801a10106340106c1020008460105e90200061301e80402030008270105cd020005080105cc04020400081001055d01dd0401030006018c010901a901d504010300064b0101867a04fe01b101a602dc01d401a00e0b1100065f017c02cb019005811f1810087d02b32e2e0401b10f011016000d4b0104dd020005080104dc04020000060005040104008003db414802881f049c01f4090810000515012b018b3501c50398038101900c06010a10000727010e0101071101e3020000030403e204020a00060c010304028104010600050101006b020100000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block132 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 158 0x51a01062f010ce702000508010ce60200063501081e01030404910401000008000604010080030403040080080008270102e1020005080102e0040200000304008002066f02d9049104de6a6c6d0217000c4201019b02174a3402f703b33101a5030805020000082a02e301d301bb414002cd0620000715014803c501b304c30d01d85b1102c4010a100014010100790201000500050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block133 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨83,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 279 0x5d01a32e0201ea5a02d30291180c01d87975566a031000000001b403b402e701f202e801894f45200829000501d401030100063901029b1d2402bf03e0481801e46e028e10251100054a0185316105b06601fc6c1402a8090a0e0008140108008100000106008109000b01a901bd020200055c01bc040200001d04502d0201d802bc5024444c02a10c00000001a71a0602c5029779234801902125030c000000301103851001b101c059372e030a3a00091001096e010d4801030401ab04010600053e01e1018301812501ac232406010c00051001170821012d03bb10019047020a0000000190410b523703481801e40d17010c000021000b2201010700810005000504010606010304090003040907000a0101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block134 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block133 (.nil))
      14 179 0xe190106b9020005018c0106b804020400080a010a360115ff020008360100800304008001945b4401b201d555028c1002a8028816030c00001b00122d01e3040103000538010420028e01aa01bb01916174028c2e022e030c13000b0101061d0104bd0401000003040080000003fd0e00062101fc040200000500051701ef0401030006010106110103cf020000030403ce04020b00050101000183021905018e383d18121e167604010c057f020300001800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block135 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 232 0x2001001df010ce50200051b010ce404020005000f0194010581020000030405800402000001070081110007019901d5040100003f0501d3019801d101d7166e0198050a00000028018302ad018359701a01851801c046030c2a00092d012a107301d3160286019948019001ba1a050c000000039c01e947018701d17e260a29020a00002600071c01018101f8029d6701e27d1c0d08000e000c2e01062201040003040905000a0101071801030401bf04010000030403040800030408110006010100018f0223276006540c2801ee03020a05018b026d0b019a3565130c0d08050400002200
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block136 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨73,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 187 0x3040080030400800401c63d018701af03921803f83e0b0a18000d01a201029102000501a801029004020000028c01e260043606871e5b018701cf02010c0000001102e303a25d0192244c01c60e02a10a2b000a10010700810300080101056401f904010300062a0103040900018e6103b8240d028a215226100005120101b51001f101b91e02b2260901010a0f00082801c52401d301ba038407487a01a60401d44602010e14001201010001ef020000030401ee040200000e00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block137 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block136 (.nil))
      12 229 0x84a0106a3ab040497a90700051e010497a004030000070006250143d70200057c0143d60421f1020100030421eb0404000010000804010304008004000c019d0103040ecb04010000038d01ef7349038701f313018f01a201a27e251b00085d017f01a8019c02c4376b2e3e244f6539697e01b40c040101011419000863010800810300075901b7020000030401b604020000253b01bd28018001db023b2f250a000000473b1402b20a54301a0a4848492a00081801635901d607018801b37001b4617019130c11001401010001a7022d1201f34b022b03302f020a0501a3020300001700
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block138 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block137 (.cons rankNineBridge3FiveOnlycomponent_79Block135 (.cons rankNineBridge3FiveOnlycomponent_79Block134 (.cons rankNineBridge3FiveOnlycomponent_79Block132 (.cons rankNineBridge3FiveOnlycomponent_79Block131 (.nil))))))
      19 213 0x19ac05ed0500061d01050e011e89ea3ee205000938010d90039b0400073801c0018e0082006ed909b8040300890e0009060100030400000003fb91c601e2a80d00092901199f04bb0400056b010401967a00820053c0088e0b00070c0108bdc11da20500095e0101c386e0018cad07000617010304018974008220f7e3fd0102c896108b11000637012896caf912958f9111b286ad3beeecb50cae8da33687eac70ae7fbdb0701c6e00c2100050f0103d2c3e3df016e9fd269c204030d0007100113e7d7e103fa88040400890b00190101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block139 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨97,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 206 0x3040080040005019f01bb04010000050007040180030403000e01a20106a30200061001093801db01000601920100802101b601b12c01ac03ee018e02be10026c01d90c000000391f6854730f02b601f40380010a2700050101061f010f48018d01000608018c0402030006430101a0084f03cd0c26790181212748018a06010e13000750015d02bf7619039502f24629080c00144501fb040100000304030409000b3101e10401000001e0029301a601f72f2301fb0308130007160109010012010100030402c7040100000900
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block140 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨97,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block139 (.nil))
      11 187 0x302c10f01800c0201f40f03b403bd0a00000002dc029f2f02b903b0018201bc0708000000010300812900086c01066601097201a10201c34379082201ed02d74004050a05019d020300004a5f2802c04801f303423030182400052e010304090010026d0b01a802c2180c3b55029c050c0000004301b201d401b401b84d01af01fc3b01e548010c00002d00072f010510010701000e270101950201000022050389134974080201d601d90a000000010800811b000b0101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block141 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block140 (.nil))
      19 129 0x2000675011ac30200061301c2040200000500064e011abf02000508011abe040204000a3701064901050f01b90100064b010f9302000003040f9204020b000c1a010de30200071a018003040080000007000a120109bf040100000304080007010100030403db0401000000007502271c096f4801c42c3108050200001b00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block142 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 129 0x80a01091e010407ad04010500062301091f01800100081d0103f1020005080103f0040300055b010080030403040600093701b102186e03ee4a0824180c03523b482401a806040102120501ad0203001d00050401030409000108008108000b0101000185020e332f02d608170c4801d1080a0502001400050401030408000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block143 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨83,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 276 0x304008001cb6501b3019b01d42d04fc02a50800000001bc436701a92102f7038b054801d8440301010e00000019029641053604a101d83c01bc4c6b020c0000000401e40606ae5d0345039a015e4e000e01a50105af7c01a3193c7c01ed01be0a030e00057101030081000004040900010700810d000a0101053c01df040100000302c203d8476e02c10801a0244236140005550149038303b105b61f0c1429080c00104601c9020000030401c8040200002e10018102dd01922902c801c70d050a000000010800810000019f06985d3223737601da1902a902010c36000f4001019f0201b57d3e17481201960d0183010a05019d020316000901010504010304090002f02b4304018805060d000e0101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block144 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block142 (.cons rankNineBridge3FiveOnlycomponent_79Block141 (.nil)))
      13 319 0x23ac94b38d21a1a5de890fb0f995950317cb06830403008903041a00050e011c82ea40ce0500093a010cf103a80403008973cfa501b6f19101c4ab8d036eed09db0403008908f29db2c901e3d2d6f50ac19f8df10304aaa115dc040333000801e60103040000000499b4fe01e8fd0c00092c011ae004cc0403008904c8ed8102e0e79d03a8a8b10358be08ad1900050a0108fea81e9005000901940101ced9a60190be0700062f010304019c7a00821a93beb91af0f3b14de7a8cd4ec4ddc50a96d4833deabe970caef2eb0702dbe210c8290006550113f7cab107d0ae8915b4d4c5098db89d2ec2acdb2fffb6ef09ccd7e30701df990da2040300890dbac1c2f311cc99a1ab17e6dceeff1bf8b4cdb70ce1c5a8c1178de0d4cd1996ccc3e90774ea906cd00403510007100114ff88f80488fa040400890b000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block145 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 211 0x2000701c8010762010ad304010400052c01f101e61e029902ad01d92401df01a6062411000731010801000b330102830200050801028204020400051601c45103ca1f01a201ef4731660402010c1000064401000000010700810700095401ef04010000191e693a02e63c019c202030683c0b020e0000006a01ec2e02bd02a0018725081f060a280005060109010005200104010007040103040903000c0101071801030401e30401000003040304080003040811000601010001a1022729583f2c34436518010a05019d020300001600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block146 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 165 0x20226d02c40e5f02c423019e01b801c8029f0c1300071001030402000f2501e1040100007101a501fc25573802a321541602010c15000f6e0101d704010000653f01b84f01c1300b2202010a0000005201902b4c61241831234819284b050e0000004f0801ec6d7e1701880408340009290131117a01cc04180f451101bb0a0d00051101053a02864718490b36500a46030c0e000e010105040103040903000a0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block147 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block145 (.cons rankNineBridge3FiveOnlycomponent_79Block144 (.cons rankNineBridge3FiveOnlycomponent_79Block143 (.nil))))
      17 124 0x60801081d0114a70200051f0114a6040200000600061d0100800304040008240109d7020005080109d6040300050901030408ed0400061301ec0402030008230108c5020005250108c40200062501030406ff04010000030400800c000a1f0105ed020000030405ec04020b00060a01019302010400090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block148 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩,⟨71,1,false⟩],209,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 164 0x1c30102c402c43d651656241213018f018801bc50400c040102141b0005070103040200092e01f70100062e01f6040200052601090002bd01c6542101990189096a01d8010a1200060101084701eb020000030401ea040200000b2f3b2a170601d04f26244801b424010e000000551731103407740d2800082a01040d351e03f5517e1001c86c6c010c0f0007140101866601805703ca029f1201080d00140101000100
      (by decide) ⟨104, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block149 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block147 (.cons rankNineBridge3FiveOnlycomponent_79Block146 (.nil)))
      15 159 0x400060401008003040304000700107901df04010000030400806c02fc5b1b02d001a103f834080406030c1a000e5101bd04010000312203ff1501d54b01a80504ac18481400052b0104de01a7053301c060433f6e310a0e00082001e502a003029d018e2d01ad019011082f010c12000b0101051301b90401030008130102a9020000030402a804020b0009010100030401c10401000000000b00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block150 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block138 (.cons rankNineBridge3FiveOnlycomponent_79Block128 (.cons rankNineBridge3FiveOnlycomponent_79Block120 (.cons rankNineBridge3FiveOnlycomponent_79Block119 (.cons rankNineBridge3FiveOnlycomponent_79Block118 (.nil))))))
      21 154 0x304040009780105510102af04030005640108620101eb0203de2801c043241801e3011236484701010e0501e9022c02e1313a019401b12702b355020a052900051801486703a05602800303d61d5c370a00000003040414000940010104008104000610017f0201000003040304070a000723016702797f275d54480d316436123501010e05020014000504010304080300120101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block151 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 281 0x3043f2e01b103be03a1180601de6c01d40f3d1e070e00000001fc07281501ed5503c804e608000000010800812d000901c801d30202000501a201d20402000003a301f4064923028601cf1d0612000513011302ff028b0401bf01af1101cc24010a0000006d210188019a210596061d000b620109003412590c04dc2418081f754001bc23020e13000632013505d75103431a01de065b7d02c46c010e00000003a71401c030200c041301ad01a9018b1c2c020102102a000916010401000a0101092101030401bd04010000475503d30401d44801902a2c34420d0c180009390101990201aa612f3001f30309018208050197022801a76744714c01a705141503010c05019502050000010700810304093000080101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block152 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩],97,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block151 (.nil))
      14 407 0x4000e4b010b0100054b01087201079d0200050801079c04020400065f0106e10200061301e00402030008170106c9020005080106c80402040006018e010801840104ed04010005000601bb018d0201a901ff050213192a090805018b022401986f307e060b0130010a05018902050000030426000751011881a943dc0500093b010be303bc0403008901f99b9b01d1cd8f01fef7c30365a70a970403008902d8d2fe970ad8d2afab04d6d48eff0303fac516e232000618010b3c0104cea38f01f49507000901bc011db104e804030089030402838ec08701a68791fb5aa9f9af035bde08e01d0008019601030402000501900101e383d40197b60700062a010304379ff9874ea096ff15f1c2db2cf1e0d340b5e49d1f87adf12ac7bced0702fdfd11ae240006560108808a9123a298892bf69c8506da888d23da93fb079283ff35829bf307028da10ec9040300890cf0e5cbed099fffc09513b5f0c8e10fe58abd8907b8dcbdff0dfde7baf31be4becf97070180a98371eb040352000710011787afcb04a1fc040400890b00090101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block153 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩,⟨83,1,false⟩],187,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 197 0x50601800304030405000a2e0102cb020300052c01ca0402000003040c486a01de018d018f01841501d84803e45b01010e1c0010019c01af0401000001b7564e01b0283701a10191029d030a000000019801f35102bc018701b7092400053e01032225330404029302f14206019001e1390303011015000946012b630f0192485402d80d03a3070a000000462901be02b303c8010401081d0007200132165f0d04c23901d82418060601c612028a5206040101011419001401010003040299040100000900
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block154 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block153 (.nil))
      13 175 0x4724038c55210190291d039a020a00000068746f1901d401dc01cb6a02010a2300071b012e02ca01f901ce411801c1019b01ec02ed36010c14000f0101057c01cf040100000e01e829493a6c240108000000236a5d01af01980291092547028e33040c2300093c0119028e194d5f080401862571040d000716011301ba685501c72b076801f801bd01010c1100081c0107008103040906001401010001bb020000030401ba040200000e00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block155 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block154 (.cons rankNineBridge3FiveOnlycomponent_79Block152 (.nil)))
      16 165 0x4000619010ddf02000508010dde0402040005360180030403040500095f01ed0201d34e02c001fe01b101da060501e9024302df1301e570024802a6018a010a050400000304000001b5020189029c01ca6507481806021e242e6c01d204010101120501b3020348000710010800810004000b2f0101a5020601302402ab482418064e01900c36040102100501a30203001c0005040103040803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block156 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],267,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 186 0x3040200075201d30401000001d1324202b60196424e018a0602a60296050c1800085201cb0100065201ca040200000102906c2408019e32019b2a1003010c000017000645010800810300060101052701b7040100006a42018b02029d018d0402c468020214000b530102a1020005080102a0040200000304030409000304090001b76b3d01d73401a6150b301c000711012c3d02fc420f5d724602010a0c00051401541b0b62039e097573019b3501010c0f00180101000100
      (by decide) ⟨133, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block157 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block155 (.nil))
      16 103 0x623010b17019d01000608019c0100084301040100081601f3010006160104040200080101051b01e504010000030400800304040c00071d01020100061d0102d20403000515010304080003040800080006110101d3020000030401d204020b00050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block158 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 205 0x76f010402805102920d05aa33019b01d008010a00000014000e3e0107d30200083e01068b0200050801068a04020400062d0105e3020300050a01e204020300071201a7040100000006000b40010501000d0e01038502000d3201fb0401000002a001dc02a72d0e5101d207081200063901050101070e01e104010000030400000900055801c3040100000c029c0c0601892701be7b0a030a13000801010504010304090001a401b93b482418060648481e4f1d0401021017001801010002ab020000030402aa040200000e00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block159 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 185 0x8700128bb04149f0201000304149d04030e00050186010400000fc90500063001c804020300087b010c9502000515010c94040204000a2f010aeb02000508010aea0402000003040f6b028e01b801d82418060196137d100180771901101e000d680104010005520131018b6e6a630603018d01f5019703010c1100050c010901000c2a01f30401000003040700071c01b9040100001003b40c3654490293010810000c1601b1040103000f0101000304038b040100000900
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block160 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block150 (.cons rankNineBridge3FiveOnlycomponent_79Block149 (.cons rankNineBridge3FiveOnlycomponent_79Block148 (.nil))))
      16 111 0x200062001061c01010400810400080101053501950100062d01008003040400073101e90100063101e8040200063c01070081000000000700051d01e5040100000304030409000b000a280102cf020005130102ce02000a130101d1020000030401d004020b00090101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block161 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,4,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 366 0x886cf8d02dff78906c6c995019ff19107e0b2bf06a0acc703cd80c50701a3cc09a00403008908e88cfd048ec78369a7e703018cc708ea040400890481c58507edc1bf03f684dd0301818008c90404008908ddea87048cc0850395eaeb0373f808ba0404008903046800061701070100090101050601080003040304030408000802920101d2d5d6bb01f4afb7d302a6f689b702c8cfeacf02838caed302d7ace1cf02e899d29b0753e60890040300892c001001bc010ba6aa870ad4bef503e9b3910397c7ff06b3ff8f0ad7deab04bebdd9075ac107f7040300890a928da70490cfaf06ef88cd6dcad50783fbb503e0f6db6097df074db907d44400053801e0be87cf07fcc7bda366d2d78b0582dc8cdf03d8a69cd55ebaec9107acc0c3ed07449f07ab040300890281e3a2a70140a2079804030089030437f2d68d0139aa06fe040300890784fcc749a3e5fb2ec0efe570dfd9990436a406f60403008901010081630027010100030406000500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block162 (hcut07 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut07 (.cons rankNineBridge3FiveOnlycomponent_79Block108 (.cons rankNineBridge3FiveOnlycomponent_79Block107 (.cons rankNineBridge3FiveOnlycomponent_79Block106 (.cons rankNineBridge3FiveOnlycomponent_79Block104 (.nil))))))
      19 203 0xa0a010a560132a704199505000501d701199304030000381f56776b05ba019f02c7028e2e08010c17000a019501d9010006019501d8040200001b7202bb019301d40c01a701f706010a0016000f018201cf040100005830600205019b1e481801b5232b1d010e000000103b113501ab01a3100c48480190010c29000e01010504010304090001d7014a4f073b165348120e706c018e07310c040102141b000501010c170101c5020300051201c4040203000c1a01030401b1045902010003045804030e000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block163 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 247 0x3040600030404eeccb505b6e4f7118d8dfd11d5a6bf1197faef07e2b3f112f0c4b50702f5df12952800071401409307fd040005090118d604f904000901d60137ab07c303ea06000655010c01950103040cd3eed30bd3fc9914fe94e513fea2ab10d49b8103aab8cd0dd4c3d30702baf111d6240006019101067c01010302000b570134b307a903e106000540010301000740012b9c06e6040006150111ead6c2d7139bc9edab0225ba06cd0f000639013fdbf0a4cb379c80b48f5fffa0e4830320dc06aa04030089010200811c00112e0127be06c603ca04030089030403040200001bf105ec03b702cf040300891d001b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block164 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 408 0x30404f602af008200049f01ec0d0005090161d008ee0403008908000502d50125c605bf0403008975c4cee10290cab4c101c9fa95bd35e783c92e89c3b70182bf8a9301d081fd830703e89013e8040330000561010024cfbfe9d2e1ad0104bc01f70d000601a101070000578a08ce07000501c201fbb9c90bedc29106d9f5ab0303b3b213a01100062a0101d7b39c872b8a9f9b0252ba08c40403008905abc09712b2ada30cabd9a303039ca313890404008900000046e208b00403008914f5cceb0696d08b05dc9dc10cd1a9a70dcad9831485b29f0cd5f3ef0702e1ec12de5500051a01001ebfba9add21be81e6f93dbbecd7e5033d8507f3150005670138cb07e40400061401019a919e891ee9ecb502318407c70e0006530109bfc4cb951294b2a3b144d682d8bd032aeb079f040300890f96d6a9b735deee86b30adfe2e7d70327d7078d040300891f85e4e7d117e0adbaed39b0eecaf90325a706fd0403008900239306f204030089030453000c01011630010ea6e49f0bc2fdef13d0d39b0302b19c11d604040089010300811a00150101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block165 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 423 0x18cbfda5d7b49f0107dc02b50c000b01a1019202da008205bea1b106fbcbf103acd9b903799309e316000639010ad5988513bad8b90cc6fbc10304dde015ee04041400065401030404a402d3008208a2d98101d3decd0893ef9903728b09ca19000733012bf005f80403008973b8e5f304b3efd3018d85b5f71e80bfd777ccd7e5019199a7e959d6ecd90704babb15b62c000869011aacc4d2b9ff9f01059d028b0c000801f601030404bb02c9008207b8c3df05b3a28b0384d18b0365e209a71900073401279205e20403008901fdbdf491028397a4957490f0b179eaa0b55ff286e30285ddfad770fe96ef0703fcea14e804032f000527010008fcacf107f8ca950260ae099c0403008908fcacf1138fa9b50203e1e814cf0405220005210152da0987040300890c9cb29513e2c48908a4c2c303039dc314a00404008900000047ab08c50495040300890aa696d514f2e8dd0f91dba3048aa4e50a98d0d30f8495a114aabea50702e4da138d0403008915b2838310908fef089da39102fbaffd0b84f5dd13c49eb110f3a4e70702cad512e80403008903040700010200817f00250101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block166 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨79,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 425 0x87c0107cfc2d903bdbe8102d3bd890378920a8211000801ad0107af87c512e6a1f910e0bf8f0304fcb616b40404008900001800056001c197b5049bb2e906db82c90377ef09e9100006280108ac918f09c8849b0bb1f0ed0ccde3f90cb7eedf0fbdcebd108bc8830704d7ac15fb22000a01c30107000304029fd39f08a386c307c2f9db036af509c515000801a40101fee6fdc90195befc8102a6dbf1a901bdb3efe101b1c0c98701d9b5bce701a4e1bc83070496cc15ab29000840010bafc2950ec8f68102659f09ba040300890504488dd2af63bb8cd302a48bdff310a0a2c301b3e7e2c960ccf8b90285f091b50703fa9b1591040300893c000501a80156f209a4040300890aaad6d50bb682d10d8784cb0e92b0c70cebcd810fc7faf7108dd0f50703b2bb14e12a00061d01030403040200018dc3aabfbb02b1c1c2d9bf021cea05b704030089000010c488fd07d1d0a712ed96f30302dbb413a40404008910a48cc114cabcc5048ef2c10302c7b512ed0404008903c9858104f692eb11e3ebed1390f9d703f2c7ff128daeeb07f9f1bd0702ad8612dc04030089010300817300270101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block167 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨73,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 464 0xcf9dca7cae6e50105f8029d0c000601b2010700030403cd02df008209c49ac503eeb5fd62f1990373da09f61a0006280114a8bbd10b8994af08849ddf14b8ff8309f8a39d13a88df103eeb5fd0704c2c416992200060f0103040304006dc809ea09000801df010bc5e8c906d1fd830ea99e910304a3e815fe040414000501c5015e8409d40403008914dc8ad11191d4870c8bc7b70303d69615cc0404008900005197a0d5109ea091039fd39d03518e098e31000568014b9808fc040006150101aac1aaa109a88e94ad02419408da0f000653012b959b87cd39dfaff5a930b18387f50338f608ad0403008917b0d1eedf2afbb1abdb3bd2ada5bf0334dd08980403008931ee80e5d924bbdb90e53ca494fca10331c9088544000525012eda07f9040300890304049ce383eb05af94ad8f04bbd7d78b032bca07e704ac2000063d012001a10102f8eca5ea8d038bf1ecbae905d09bf98a95031f9905d304030089000011e1918110c5eef70202f7fb14870405008914b9e7c109b880ab03dfa9ed0eb1cb9d14f18d890496cfb509bfe08d0702e2aa13ce0403008911c282c30c959dc30202c5e513bc0405008906a282cf05cae8d10e8e9a870302abf312e704040089010200810181001f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block168 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block167 (.nil))
      18 293 0x508010801000513010b040180030403000601011402b00167c70ba204000733013df506fe0403008961b695db27a997e767e296e32dd598ef01dbbbd8b501e1e7d9bd2d94ded90706a4f319992c001201e1010ba9aee2fe8ba50108e402ca0403008903040700030402fd02f1008203c7bcdb06ca9e9303a2e9f3036dc50ab6040300893100054b018caab9b49306afbb84b5ff01a38be7a4b30334fd06bb0403008901b7b1a6a10295b9f79d028afab4ed39ea8e952f9189cb0182da98971a9284eb0705b0dd17a740000a5901030403a702e9008206a9a4e7039c9eb708bbfbfb03699a0a9b190009360131f206ab040300892c84e6bd01e9b8dccd01d6add69164c8d4cd5aa5ec8b0284cedbdf348fdf93070588ce16ec040300893100130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block169 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block165 (.cons rankNineBridge3FiveOnlycomponent_79Block164 (.cons rankNineBridge3FiveOnlycomponent_79Block163 (.cons rankNineBridge3FiveOnlycomponent_79Block166 (.nil)))))
      19 247 0x30403040800000008000701ad01800304060400073a01028902010000030405f9fabb058d93b70272d80aea04051700061a0111bdd6ab10bee39914cfe7bd0305e7e2189c0404008916001001b20115d099c0e6ed0106ac029e01c70d00061401060020bdb3cca4a6890104a501f20e000546010407000053d008b80403008911f39eb705d2b08113df979907bea8e3038e8b9704fa83f909d3d1810703a29312ef2e0006390103040304040005440143fb089b040300890393a79d0480a69105a3e4bf0690e3b302e0b5c704f0f2e905a7b2a30702d3ea12ae040300890000003ad007df03f304030089010200813f00230101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block170 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨71,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 443 0x502cd018206d89bed05a080c108eff5fd0370d00ac912000901bc01eefb8d0c9e9c850205c49017d104050f00062101030402ff02ee008201d6f9cd069a90dd03999ab5036c950aae1900084c0105cd889912b988bd10d7ba8303059af0179512000601b60144d9b3bbad8b01068e02a104030089030407000304039f02e40082029ce5ff06a88ce70790e1af0372e00a882c000839010cfacc9b04af8afb0d91f1d104c6b0b11081f7d110999d870bf3bcb70704d2ea16c02200060f01030403040070d309fc0900087601118bd4e114b0e6eb0ebebdd711e3cfe113bfc3a110f2ac9707daf0f90704b3a016a62200074c0160d709e50403008907f0f1e70ec982a5079fb5af0303e3b515f304040089000018a388db28cfe5df1a8193930353b3099e31000509014da7098c0400050b0148ee08f204b2040300890a00077a01208905dd040300890bb6f0e52addbef901f1a3f0810290cabe9501a7bd94bb5e919c830285b0fef70703a0ff14d42e00060b01001dde05d204030089000004f3e28f12a79abb0202eca713f10405008903040000030407000ef7c6f707a8dcd90ebacaef0302a4d112f904040089010200813f00290101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block171 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨71,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block170 (.nil))
      16 195 0x636010191cd0401000003040900057001096e010a01db0104b502230a1d02d0173a060502000003041100054d0100028494cf89019cfbc3fd0199e2af9532c9a489029ccba3db01b29983e7029698fa8b0706e5bd1a982900146e010708010801000515010c040103040080040010410166c70bb604000729013fd4078b0403008907e8c9e6e28f0123fd05aa0403008908adc4db990106bbc919c60403008900000029000d20010d8bc6e4aea88b01098302ce0403008903040713000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block172 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 532 0x6c990aae05000628010ae99fed069faae91584c3e910bacee508f1fbcb138d9fc710e8a5850704f6ac179522000613010986a9ad01e7d589026a9b0aa20d00063d014cc7d396cd41f7d1b4f9022df4060e0005018a015e8998a30492ace301acb9839752c297d735d0d699018480c18d57858bad0704d4f016fa040326000701e10166ba0a8a040005330127b406a004030089029ece9b8b06d782ab01c1968cc301d8b7ebb728fff4a501fae0ddb16ee59181070480a416c5040330000601a10150b8e6ff45def7b343ccfad70358b009c1110005680151f609ae040006150105819da9a3079eaacca70246ff098b0f000653011fd0b2d2a71cf1ff9bbb32f49d9bbf033e8208dc04030089218f9d88e51e8a968bc12999c39ddd0339ba08c60403008918e2fbd2ab1190aebb8f03b6bcbf8303368108b244000501970132f208a504000675010391a2c2fd01d5a2ae89022fbd089304bd0405008915002201cb0106e7b9bf05d8da8105bc93db0303b9f215a20404008903c6a8c505b79ba508a0c7b50a91ba9504f99dd709d3bcc70acbf5f7070399d114f8040300890304070001cac8d3f9cb01e9e6b6d5ef021ba7055000052801000010d1d3890cf58a831294a0dd0eb7d7d713e0e7bd15a3b59108cb8cab0702c6e113d1040300890da081870fd2b8c50202b68d13c0040500890890b3cf12f9ddfb158ee6b703029fa3139004040089010200815400230101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block173 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block172 (.nil))
      14 267 0x50a010801000713010804010304008004000c5001058702010000005cdf0be10b0006350111a6b0a303baf08709adb3b70343ba07a50403008911cc94e1eae301269005be040300890aa2b3b3c50106ecfd1aa70403008933001001ba010ce4a1a5daa5ef0109c802d80c00080197012beffd9908e399852aeacfed0365dd0af011000628010df9a1a512bfe5fb0ebfc8d913868daf14fc97a515c2bed90cfbdce10705eeb418aa0403008926000559016aa10ad5040007350136ae06ce0403008901fbcfa5a36dc4ffe7308283b701d190d5cf66f48ebd01cabfe4a5029b878db10705c2d817ec04030089000000001290ebcfbc8def0106bc02a9040300890304074900120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block174 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block169 (.cons rankNineBridge3FiveOnlycomponent_79Block168 (.cons rankNineBridge3FiveOnlycomponent_79Block171 (.nil))))
      17 175 0x60e01067c01008002000a41010abd0201000000559d0c970b0006280111e799a914ac9eab0da9e1cb0feee6cd0b81e7e706c4b08912d0f6ed0707acf81b9f0403240009700107250111ff02785a0191777908080190604010010c0511f902031700060a010801000610010403040080030407080007360103d10201000009c4a5c501f487c10266a40bc60403008900000eead3f30bd0c7b30afec4f30306cdd419ea040400892f00190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block175 : (⟨[⟨3,1,true⟩,⟨5,3,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 190 0x33dad2811c9cf5cd4d97aca903618909fb110005660159fe09e8040006130108b8e8ad0db6b8f1024dfd09c30d000653012ebed1e4d932b986ffc5339eab9ec103448f0992040300891693ebc8d32f99ffff9729c2c387c3033f8d08fb0403008923ef81d4c528bca0d6911ea5b5d8fd033baa08e6440005350137f308d80403008908000602010304002be708900403008903ce9e8eadcf03cc898793e303cbd1d2c1e7032abc088a220005090129980880040300890800330101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block176 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block175 (.nil))
      32 568 0x5aecae8fdfb1010ac102e90b00080198010ec2c5ef02f3dae31bfbd58f035d810bb311000646010bf7c9f39b0982baffd708b7eb9be3033fb3078904030089028d958f85019490b7b5028de2abd10194ddd4810196ebf88b0197b994d75af6e8ef0706b89c19c040000b03cf015fdf0b960400075f01b6bfc50f8a91eb07acb8bd0306889a18fe11000672010d87eaa685cad101078e02b804030e000601bb010063fa0aed050006280114e1cca10d9ff8f30ce7c09105a5ece314e2d3b70ce8c7a713f1e1f30705b4ac18a322000613010af9a18305a1dab30263b80ae10d000649011181c3d314dd94af1191efcd03058fcb1887040414000502b60170c40ac8040300891598deab04bfc8e50bf7f5a510f2e8a510fe85b907dd9cb30a9ad5f30704b2d517d02a00066c01098bf6ef1392b89b0203e5ad16a40405008913a3e99b03edc89f0de1f9fd0303c1f615f8040400890304070030c3cc81b501f4d79f91b1021dfe05f404030089609cb0f7029a9dee9702828792b3018cefd7ff64f3bde90286de9fa534c686a1070385f115a66600060199010304070014cbf0a70fc794a512ea8ec50de5b2c312b9a0cf10d7beed03ab8cc90702d4ce14b8040300890deff58b0fe580a312d4d18714c9dc9f0fd695cb14baf1c715b5b7930702bbc414850403008907c2a0dd10c4d6b108b49ea911b6d3fd14c5cbc715b7c99304a4dbb70702a8d213d60403008905f5a5c10e96d9b70795ad99030297bf13b70404008900148705a503ad040300890197003d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block177 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block176 (.nil))
      15 301 0x3041a9d0ddb0082030412f007d30082028bc0bbc30192c9cea3028cb0a2870193b9b4e70196c0dbd50197b0c2995af58bc90706efdb1ed738000b45012bbe0daa0400084501198805b8008201fcb7b6af029fe3e4b301bd99edcf01e0c69bd3019aeb98ed5bcdd08d0284f0a2f90706ffc21de70403300009018b0132b20d92040006350103041bae04e700820189c3e8f901c0d6afb90293b299991babe8853788ddb701c0f78dd701dcc0b0f70706e6fd1db204033100084701019a93d49103bed281dd0242cb0cd10f00064f0109a882e501eeb3e111d9aae5034caa07eb040300894de0939501c5bbe59d6490f8fd0307e0ae1ca1280014390103044ced04010000004bda0caa04030089000007ddaafd12efc2d110e2ac870307c39f1bc8040400892900190101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block178 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 507 0x488a0bd30500063f010cefe2f50fc8e5db14b89b9703069ced1a861200061c010304000013fec1f908aa8ef30aaa86b30305f2c519e70404180005019d0149e10bab04000628010ba8c0e30efddcbd09d3c1e10da8ddbb12a9a59710d4a69507d4efdf070587cc19ac2200066a014fe19be945cdb59555bad2d1036fdc0ad8110005480167c80ac3040006130101fbf19d0c90d4a10259df0a9c0403008903045af0e8913cd3b1fd618aaad9034eb309e70403008940fbaf8b4f9c9de36892f6b70348d009cf3900050b0144a409b804eb06001b02b3012afc06d00403008902a1f3b69701b1b0978708cba8af01c7a180f30293ebf3ad02a9dcdd9901f1bb8dd10704aecf17f43000060199010d88d8b904e9abad0e8eb0a105ef839509c2f6c10ac8cea906b8f7e3070485eb17c5040300890d8de98506f9fd8f0203e8841782040500890bf7d7ff0b86aecf06c5a4d10303c0dd16ed4a00056101e6dde307d8c7d50ec493bb03039d89168911000577011e93068a040300891afc95ef6d83a7ff01e88e83970afc9dd3029295a8e101b08e9eb501d991e7bd0703888315f62e00064f010986a8cf0abcbedf0ae0f6af0302eb9415c00404008910a586e314cad4ff048ef7b30302d5b5158d0404008904ade4950deee5fb148cceb70302c1d714ec0404008900178a05d703c2040300894d002f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block179 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block178 (.nil))
      21 335 0x30407b704c7008208000602d1011098af9714c890a30ce3a0a30304a68222c0040414000a350101a4eede970295b298a7018efeb7eb01ffc1f1fb01b2f8ebe1019d88c5b501d5aaa2bd0705c08f20f5040300892d00080283010ea7f7830fedd0910205f4d11ffd04051000085c010dc3daa30fd9cab114bbc8f503068d861fc404041400064001030414f90dc60082030410c508b300820292938baf01ccc6e9db01fbe0f38701b694d1b301ffb1b89101e8ff9fe92eccd3950706dad91ea8040300893c0007018d0121a30d9d04000634010dc688a107859cfb0206f1d61dc90e000834015f96b8d5abf9010c8c03830b000954013dce0c9e040006210111b2e8af07e7e3b10206ffb71bad04050089120005360142b80bfe04030089000008e38edd138aa3b10206fdaf1ae70405008900000fb0cb86a8bdf901089702ce040300890304073100260101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block180 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 568 0x69d94d348e498f70ec79ecb037dfe0bad110005480174e50b9704000613010defd5af0ec1b58b02659a0aed0d0006400152938efb10b782ff03a4cdb30358b40a10000502ce013feebc996589e2f52aa5a38d0351f30a9b11000509013cf80a820400071a0148c609f304030089030403040040d809c805840403008917002403cf0108e4a8df0ab5d8af06b593b10304f5f719b204040089059ae2e312af80ff0cab83cf0304c7f9198004040089030402c701c300820304070008a78ee310c8e9df07a7a9d30fc984cf0c89e2d70b89fdc70f9aeb850703fa821859000502c90110d2b2af14d3dddb15bab3970303d1e717b80404008904cdaa9505a0a3df0203ba8817a404050089001fc006aa2d0005019601dbaf9df3019ea288b701da9ae487019d8dcecb01998684910197f1caa50290f7bbb1070399c316eb2800063601001dce069b05000501b401a591d69d5999a0d101ee8a83dd2291ce9102a89ca0ef01f194ceaf02a2e4efb30703818016b42600052801000cf0b7a30ae7babd12c483c710bb86e10ecbc999149f95bd08b0d2e70702eadf169204030089001a84068403d52e00052b01c3c9d3bb71eaf2a302a6b5d89301d4d6f6fb67ebd3f101cad7d8c901a1e8a7fd0702d2b715e02600055701ac8ab88d34b6fa8501b092d4cd38bf96c501dea8b68f01e2b0d2cf01a6c6f3cb0702c3bc15b1040300890295b1c69b02a3b2809f01a0e69bbb01aee6d5bf01ddc4b3ad68f988cd0287c5e1b90702af9315a204030089010500815a002b0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block181 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block180 (.nil))
      20 368 0xae2dec30fc3dbc90beb92ef10cc8ff514a9c78f15b1fbbb0cf8b5db0704aece21be24000c310119a784a50baae281018dfceab5018080c89151c7ba8b01c69da09b27d2d39f0704f4dc209825001102b80182030414b4049400827787f9e10105b9cd1fb413000c0294017dbbceafff83010dd1039b0b00087801030412b90cfe008203040ef50886008201828199c701edb4a3a301f6f4b683338ec88b019d88f4890291fc90c501b08999c9070694d11d863800064501065b011a840cb400820bd88af706d5d0d909ffc6e10306988b1cbc180008390108c8c393b2d48301099d02e304030089030407000023950caf19000643010aeaa4c706bfd5e90ea5c9bf0306839c1bd41200081e010304000009d1d8ab0ef5fd990bd2e9a10305f5891bb4040418000742012aa00c840400063501030416f804e60082029e80d2eb0ffcc9fb01d9a8abfb01fabd9adf01a1d4cec15cfca7d10285939aed0705daa31af5040300893300270101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block182 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block179 (.cons rankNineBridge3FiveOnlycomponent_79Block177 (.cons rankNineBridge3FiveOnlycomponent_79Block174 (.cons rankNineBridge3FiveOnlycomponent_79Block173 (.nil)))))
      22 326 0xdd99ee8890ddff0d4950de9ebb6a70df0bda2b304d5d8d09b04e6a59eb904e9ce94bf0722cf04a00229000501a80103040600030406000043ba0cdc0d0006350107b4e9bb0a92cbdb06ae90ed034daa07f1040300890bfee5ee8ddf012bda05f7040300891080ffbcc90107eda61cb82f000c62010d8de6c4a90dcddba8f51399c9a4a1034af00cc514000642010f9c8ec70385cfdb0dcd9589034cd907e30403008907c796af01eee390cf029ab490ab01d2b792f70286e9d6ed01eabdd9952ef2ded10707e58f1c863c00077d01090a01080100070e0103040080030407070007620108a30201000002c5f5af02b0c5b6a302589a0c8714000643011296bfd703d1a6ab1286dba70346f007bd040300890194fe878501dcd1f0c901b0c3938501f896fcc901c0fcaadf01dcc1b6df68deefd7070799b11afb040300894100250101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block183 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 468 0x3040fe606eb00820183d7fec9019b95b5fd26e58da13ea2c4d501bff5ebc76382fa9f0286ae91e30705b0c31ac52e0008350110f8069800824f8882f101bde39edd01cc9fccd50be1f0ed0192dbbbb7028ff3859b01afd497a70704fea21a91040300890000030404b201f1008203040700069383ef05c7e8f10e8dcda70304a98b19af0404008906cdeb8509fdff9d06aa81c70303fd9118c00404008909c8acf3069fa4a50203e39818ac040500890d95c7d913fae1fd15a8cdd10303bfcf17f0040400890c82bddd06de8e8712d689d30303a4e817b70404008904bfefe3129ce9ff02038cbe179304050089001cba06a703e301c200056601f2d8d4a901a9e8c0dd0202f1f416df040500890297e0abf540ade1bd2cbae9bd0184a196d942dc99a70186cfcec31af6a9a70702e1c716ae040300890292fea0ef01d4ddcacf77acc99f398bf2ff028eacabb972dad3e953caa8d90702cbac169e04030089019be8ffed01f99bcc8d568ec6e901b3c1938901eeddc38f01a9838a8b01d7dcb09b0702b6df15d2040300890eb1fbdf0afed2bb019dbe90af019a8ae78b01c88ffbe5288398e101bdf5fff90702ada415c4040300893da1e0f18b0102a49915a80403008905040105008101d000350101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBridge3FiveOnlycomponent_79Block184 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block183 (.nil))
      33 308 0x181aff78d01cfe5acb5029c8ecf810304eaa51eaf04041b000a620113e9e58708a5fca912fe868d0304f9ce1de204041400087e01069e02d50082030407090009380101c191dfb101e8abdf85018bc6a2d901b2e0a2ad018ee4c9e359998d8b0284b2c8df070590e41cf528000501a3010001000a1c0111e986bb0c9d84db02059db01cd30e000d01ab018208f9b9ad0ab9f5a50205a8ac1c920f0008018f01030418820bdd0082007fd30bd80d0006130111b7fe8b0ba7f5bf026ecf0bac0d00064a011ec2ffbf45e8d2834dd6c8f70360d10af10403008940d5defd0cf7c69902cb8e850359c30ad60403008918f388eb32e7bbbf2189dbfb0354940abd04030089004fa60aad040300894800060201030402e7c8ece501f486b781023e9309d705980405008917003f0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block185 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 595 0xcdaf4b713ef84c30cd1b7c30305d28e1b9704040089030409f907b5008201dfb6a7df01ceb6debb1daaf4db0cababb701f2ce9fe530c2ece101bfcfc3f90704e7bf1ae2440005019201000000030404cd02960082030407001497a8d90cd9bee106efc1bb0304c48919fe040400891491b0e508adf1ef0aaae6ff030495fc198c0404008911b6d19d14e7e3f10203fae118f70405008909a7f8831398859f0203d5ba18b904050089030402da01ef0082040407000c8fcdf70686c9f312cd8cb30cc488af0dc79abb1484d8f7118096f507039fea17da04030089001deb06ba03ea040300894ca5f6bd02809add9947a4c3e501fb99aac15287fda34d86cacb0fb4c28f070383fa17a501c000052b018a8dac8b02a8def8f301e7c0b4bb56f989cf02869fab8d34b9bbe90183e2a29d0702f2e716f32600052b01aa8aa5dd01df8dedbd02aed3998d34bde9993dd7c9c301c2a0bcf301dce2a0e30702dbc116e22600052c01edafc2bf4cbfd88302a1fdabe701818dc1ab01a1d1b68d01d69f9fb5029db3e6810702c5f3169527000501a201f4ab94b901a6e9818501ca929fe17cd08cad0180c5afe356acbb8b01c797ed9b0702bbfd16860403008979b9a9ebc90102b2b915e904030089050402e5d2efc9c701d3f3ffa1ff03efbafcfde302dddc8cd69b02c9f395b5ed03d3dba2ea89038aebead6a50701ffa9158b0403008921fce4afab01f7b9f5c8a32589fdfad701fac78f93cf0285b5a8dba90288c2c2a6d502f3a18af3910701edaa14c1040300890193c4a2fbd70101e78e14aa0403008904040105008101b700430101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block186 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block185 (.nil))
      34 260 0x52a01b781c48701dac2bbe7020495b31ebd04051100084001030405ae02fb00820304070b00052f0101efc4bdc758b0dbbb0d9fc49301a5a4d9db029aee97e138c99ead0184cbe9910704c5e01dcf26000c2e0111fcf8ab0c86e49d0dffcaab0889b69d0fe6dde30be9afe313d8a9ff0704c1871dac22001036010187cbbbd5019ee8b4e92a87aedd41a4a7f101c0dbae8b6397a1930286b299c70704d1f91ce826000a6201060601000000000400060a010fbc0bce00820304030417a60ad300826490ddf756a0c0df53bda1a7035df20af72100060b010053950acd040300890900060201030400419709f40700050b013f9909ee05a3040300890a00410101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block187 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block182 (.cons rankNineBridge3FiveOnlycomponent_79Block181 (.cons rankNineBridge3FiveOnlycomponent_79Block184 (.nil))))
      16 230 0x4f9683e7fd010185f124c60b000610010ec2b291010284d223c00a000a300101edb487e70cb8b5d30181e4adf301d081d3b30186c3d0b11af3f6bd4282c99d0702b7fb238126000c019601118feac114e082c51192b8eb0303b68821d4040414000a780102969ae9995efaec8d0292f0a3f95bd0a6ed01e7c7f0a701e49dab8702a099e8ab0703f29e20eb040300892b00086601069a03ad04000524011501010c1f010304070003fcc1b2cf0101daa724d10f000f1b018204ea9089f10103aa9b220b0011230103040b8f0789008206d8cda7d501048da521fa0403008917001d0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block188 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 778 0x11d2c9ef14edaf9b11958ec90304889a19de040400890ff3f98908c498a91390cfdf0be0eeff0c9b9a890fb7f0df0be080af0703e98719a1040300893c000505c0018201c0c58bdf01ca99eb93418cbeb74ae19deb53c0c2dd0283a0ed8970bee0f90703cce418fa0403008900000498a4b6db028feccbf301dafb83ab03218806e603fb4200052c01d7d3f8e115d7cfad01b9c2c4dd02a6df92fd01bda29cef019f90e8eb01d5df8ffb0703adf218c22700052901dacbc3e701a4f7b3ff54b99ca31ee58cbb01a7d6f1b521c4c9f106dac1fd07039af2188d2400052a0193bfb1ed0287cefca9029e99f0996390c3810299b4a5c774f5ec9f17b195d30703818a17fc2500052b01e6a0d4fb0185f7cbb7018d86b8fb2cddafb701bba780f5628ce4f501c9c4dbfd0702e99117aa26000501ed01f397ac8f30d1bc830202de91179b0405008921f887d5028cafb5dd0dd0cbc101f887f9c901b0fde783019cd6aaef0291f281f30702d3ca16fd04030089050401dbf082fda303df8eadb7eb72dbf3ecff02f5fa9ea7c70280febcba910197eaada9ed1eaeefbbc907029af616996d000501ab01f0c4e2cbe701bc94e3e3bf028098b6fa8303deb489c4db03b18aaaf2fd01c0ddffa19926c5ffed85070286fe15cc040300896dfba0a9f30102808c15b33d0005019f0104030403040290b79eeab972f3a6f9d103c3eac5ad9d02a6a6cdbcb502dcfd8289ab0490b0a8cc8f03c1ceacd3db0701dc8914e3340005100188df9c92db0101ceaf14ad0b00051001a7eb9ee7d90101c4fa148e0b0005018901cceeaff7bf0101bc9613f104030089030402f5e297baf701f9f7b1a18f0382a9d78bd30286bef0f1eb02b2b98fccad02bf80cf9d8904c39ddba1b50701b1ab13cb0403008904efa995a69d02e5f6c8b8d504eaaae984e102e0f89c979902cfbe81a28702cabfd580cb01c5e6aec9e70701ab8413b00403008914f68ca6810101a7b3139e018400053101f9e7eddccb03d4ded7f9f303cce3a2c6d706fee3a5cf48d3b2dac9029bcee7c4d538dcc7f4910701a0c6139504030089010500813400550101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block189 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,4,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block188 (.nil))
      27 409 0x5dfda3d9b55c8fb6a781028fcfedc121e2bb8d1bce86b8ff6e96b7a8ef1684bea1e30708fd01de7e040300892c000a42011ff5f2f52db7868d41d8e2f10adeced53cbdaf9319e4f7db20c5c1a70701e58f20df22000610010a8ec79d01028ed3208b0a000a1a010602b80109da82e30102c4ec1f960a000a30012fb6fbb938d5da8d01de90a3f501e7af82c901ecb5e0f36bf691db028891fcef0702d49a1ef126000c50010f8ffcfd14acecd10cdde5f90302e3f61eab040414000801cc010c06010520018201f299c7c7028fb7d4930295a489ef033fb40a9c05ba040319001001bc0113f7ffef0cd39cff13edbfeb0306a0971cce12000649010287fbe6b301ecf891fb01c4b2d3a701a9aefeef01ec87f3d901a8bee0cd019afcf6b10703b4931c9629000847010d8de1dd13f99ab110fdf0e70305bb8a1bc604040089000001f8e396eb01e3d584eb01c3ffe9eb01aef1d7eb018de2b69558ff89954eb880950703c5f41bad040300894300065001038d029400820304070008e39b85068b878f0204b1c61a9f040500891c0031010100030405000500
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block190 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block187 (.cons rankNineBridge3FiveOnlycomponent_79Block186 (.cons rankNineBridge3FiveOnlycomponent_79Block189 (.nil))))
      24 221 0x3f7a0c19903d1dfb48f73dc80fd4e9af3f303e4b5d0a360f1908702f3f2a985070cba01ff0186040300890304052e000506010d01c7010f01bd0122d5edb79501078801ce7a5d0403008908c4d6ead1e30155e124ad1b00061201018198cadc8d010192c623ed0c000536010501800104010007570101bca08da34db48afb01d6aaff9367befceb2b98cfc945a3c1b90dedc0a50702eccc21d004030089280008420104ec03b70082030407090005170179e5c0eb18adf3af0204869b1f8d040500891200170101091601060601030405000304050700080101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNineBridge3FiveOnlycomponent_79Block191 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBridge3FiveOnlycomponent_79Block190 (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons hcut04 (.cons hcut05 (.cons hcut06 (.cons (rankNineBridge3FiveOnlycomponent_79Block162 hcut07) (.cons rankNineBridge3FiveOnlycomponent_79Block161 (.cons rankNineBridge3FiveOnlycomponent_79Block160 (.cons rankNineBridge3FiveOnlycomponent_79Block159 (.cons rankNineBridge3FiveOnlycomponent_79Block158 (.cons rankNineBridge3FiveOnlycomponent_79Block157 (.cons rankNineBridge3FiveOnlycomponent_79Block156 (.nil)))))))))))))))
      33 111 0x400051a0180030403000a590105c9040100000304030403040c00073001d90100061b01d804020005130100000200050d01bd04010000049d07000615019c01000c150104870200000304048604020b000c1401028b040104000d010105040103040603001a0101000100
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
end

theorem rankNineBridge3FiveOnlycomponent_79_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨41,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNineBridge3FiveOnlycomponent_79Block191 hcut01 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (31, 1, false)] 33 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (37, 1, false)] 39 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false)] 45 5 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (43, 1, false), (47, 1, false)] 49 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (43, 1, false), (53, 1, false)] 55 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (43, 1, false)] 63 4 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false)] 29 5 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05, hraw06, hraw07⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  have hcut06 := box_closedBelow_iff_raw.mpr hraw06
  have hcut07 := box_closedBelow_iff_raw.mpr hraw07
  exact box_closedBelow_iff_raw.mp (rankNineBridge3FiveOnlycomponent_79_closed hcut01 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07)
