import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1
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
  private theorem rankNinePacked7V6component_98Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],339,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 468 0xa06010601000703de010803d8016ce5f389d356cfadf5ff2aa2a3ced7148bdebb8364868be8df4defc6d58b21c2bcade30babf79a8f20d4d0a501a8f596ccd17cc88ca5a966b1c791d501b6abf4bfb101a095afabdd73e8a584b55dd1dff0e101a4eca5fdc9018ed5e0e9f562a8d6c2cd4c9291aef9019c8cbedcd50185f5f9c98159c8efa1d943b2aa8e8538a787c49b2290c2b0c701b4cebf999f019eb7fa85cb2fc7a0a3a719b0db8fd301abeed7f8ab0195d892e4d7018accf09aed74b6ab87994889a0dff131f2dbcc9d26e7b982b310d0f3eedf05c5d1a4f527069eca328203020089030301b6edfbbacf298cee8deb0196e1e094a30980d2e7bf56c9a9c7cb018db3e2cae736bd8ea19f6da7c7a4bb0188dce3e68901bfc79ce9a568d0c8bfdd019fbb81c2f928b891f3855fa2caf6a108abf6ccd93f96afcff52cbab4bcfd63a4edc0990cae9996d14398d299ed0190e1a8f9f903809bcd9570d58dd3cd01a7bfc6d6e901c2f4e398b73593d5ebd301a2e8c7f28b1587bac5a762d091a5b30199bacaa8cf42c3f5ff8779aeaf82a30194e3cbc3f10782be978d74d7b09dc501abc1e9a0e102abbfb2af3995f8b5cb54cb94f7992705e5ec31a30302008903b4001c2401070101030100230101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 1116 0x3031dd00bcc00820303030321e2f78efb25f9b7e2c72ea6b989df32bcf9ddab0380f8aba70797b8fef30fc4baa68b13dafaf9d715e69ba3bd19fcdbf78922a9dd9ea126c09df1ed3bb0e193e93fc7a1e7b503c7debacd07de9f8e994299a8a0c10283a4a08d0ab0a5c7a50ec6e69af123b7a9bced27cdea90b92ffaebb7d13491ac8b9d369cccb5833ab38d88cf42e08eafe702ca8aafb317bacdd1af1bd18ea4fb23fe8fcc932894d09fdf2a9ff0c9c52eb6b19d9136e3b2c4a93af9f397f53d8593c1db419bd495a743a6f4bf8d2709b5b339950302008901d9000501011706010701000501d30102eea58cc52bd3f7d6f931be86dbe10ec2c3969542fcb3ea992080f0a4cd25eaffa9b502efbbe3e93d92f091831a97accbb72081bbd09f48e78e9ad331bfe8ded70ec4a5998b14aeb49df33d9486e8a71a99d9f9ff42ffacc4b348e9bbc99b25edf883cf0ec6d2c7d337aca592873d96b496ef1a9af0d1a308dd8eeebd31c2e1b8f137acf0bdd914b1acf88d48eb9dcc9125efda86c52bd9e98bad08dea5c5e14381d9f2fb208696adaf25f0a5b29702f4e1eccb3d989699e51a9cd2d49908def0f1b3270885db36e303020089000001cf000701010301968898f0d701abafefe69329e9e3dd8b3f91bad2c701a9d7ed9df312ea8a9faf3db9b88aa752e18effe35db4fabac172dcd1affd019dabff9af506be9c9cb17184cee7dd0186aca5dd9904e699d4911a8df0c9cd0198a3f7c29501b694c3d12c85c2aec941ad99a48501abf3cbefb11585e8f0ed3fd596dbe554fcedd1a15fd0d98bff74f8b081bb019fc7ddecb308d9faedef73a0adb99b0188c884aed70781f8a5cf1ca9cf9b8b26fdbad5e93ca591cba566f4bfb69d7c9c96abd90186f081e6b7019c97d8dbf301a6ebc496d12706f5b734d501d6000601d90143d786b2a307ebf7fd8f41c3ce8ee705d8bfd9d33d9cddc7ef01b1cf92db3b89a5a4b301b0cc89eb9f0192d6c2d0d556ebb49bc10190c38aad9954d7fbf885018c9c99e6a150b18bb18d018a88e1c2e54e9dd38dd17fa7c891b943bcb9dca57d948fedfd41a981b8e978ed9fa7853d8290f1f176d9e783c93aeed8ceb51cf991b3eb0192bbf5fad71ae5d990af0190a8bdd79b16bee8c9b7018c81cd90a314abb0a5fb0189ee94ece76bf8cdd29d308dbf9d8969e595aee12dfa86f9cd1084bfdf830185c7a4a5ef67d1dd8ba52706b6c433f101d3000601de014eb4feeecf0189ffa399eb4acdbfeca3018697e497bf42fec1e7cb7ec8e692e73f9782e59f7ae1a790bb0198c6b9a6891dcab1cda50194defaa3dd19e2f2caf9018d8ffc9f851293f4c6a10189a8bd9cd90eacb5c3f576a38290fd01b1eda6bc9972bbc38ed101ae85e7b9ed6aecc589f901a6b6e9b59567858687cd01a2cfaab2e909ee90c4b745b8b4efd30686d1c28b41d0f5eda701b4fdffc1b33a81f7e8cf01b196c0bf87369ab8e6a353ffcafbf1018fc9efa78d50988bf9c5018be2b0a4e101a9c7c2baaf2ecbbae1cb4cb0ccf799270688eb339203020089030301de003d0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block2 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨283,1,false⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 719 0x506010901f30119b90dca0082030303030a000805bc010801d5012f90dae49535e9c5ad8908dfc2baf10fb8ad83e530f4c1f0a937cdacb99d0ac3a9c785119c948ff931e6b5b6b338bf9fffa70bb59d8d8f128e87d68333ca9cc2c73aa3878bbb0d998499a313f1eee2973791eadaef03aefd9fe310e0d2b1cb17b9bcfabf38f5d1e7830592e4abf712c4b9bddf199da486d339e7c5ad8d0684d7f28113b6ad83e91a8f97ccdd018fd4b5a107e8befe95159a948ffd1bf2fed8f10281c7fbab08dab2c49f168c87d6871ce4f29efb02f3bbc1b509cca68aa92a96c7b0e32709b4ae3b9e0302008900000001d000050601070002000601f5011eb185e101088bce38fa0a0006100123f9a4f50107c285388f0303008903031ce0d78dbf6be299f09b6dd195c1d320beceb0af739e88b5fb268bc1a4d727fabcf68f76fbffd8eb02a8d7969951aa99f8f5539995caad0686ceb98958e688bed50bd3c1adb10dc2bcfee95cc3ffe1c569cce19bcd1cba9a8aa91ea995dbe16daad8bebd23f688d08972f7cbb2e574e6c7849d27d3fff2f94f94e1a4a702829a938303f195e4bb52f2d8c79709be88d8e358bfcbbbbf5aaec78cf70d9bfffbd334dce1ad810183dea48fdd0185cd9fe19538bad8cff15ffbba819f12e8f2effb3aa9d4a1a927078ccc37a70302008901df0009010103019b81a095c301a68fc6e9af12eef7e5871dfd9eb8f355c4dfdc8f60d386affb76efd3d7d30181fdfaabbf32e6bfbfb53df4e693a15491b3baf95f9fda8ee50196e79bb28101a1f5c285ed0ed4f381c519e399d5b10bee9abf9916fcc193852d998ebadd38a7b58ec96feef6b1e57afd9d85d1019199eaada9019ca89181954d90d6958b589efce8f76ebbca90cf79c9f0e4bb07d495dbd712e2bcafc328ff89d79b348db0ab87018eb391eafd0199c1b8bee906a0e9bac111af908ead6bd4f1cea376e398a28f27cbddb68527068ec7358b03020089030301d900470101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block3 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block1 (.cons rankNinePacked7V6component_98Block0 (.nil)))
      41 749 0x10e0f0ca9e8145cceaa0c0a524dedaa2fbed59cad3f99e914cdaadd4b7c50181c6a7aad9e960d897ad95b10afe8dd9aed56ad78c99c4a714fd82c5ddcb7ed4f5f2a29328faec9ebbb71c8ac5f9d4eb50f6bfcff78f3088afd2b2d764f4a9a8d4fb09b7bce3fef33ea3b6baa1971db5a6bcdcdf52a1a092ff8345b0f9ee98b77a9cf3c4badb59aee3c6f6a303d4d9f38fc763add8b3a5990dd3cedfbebd77abc28c838521d1b8b89ca914e19293b5dd49cd8be9d88128defbec93c95dcaf5c2b5ed32ddf0d8c2bf67c9eaaee4e346dbdab1a0ab7bc7d487c2cf50dacf9dcfa10185c6c8f3f1c55ad9c489fe972705d803dc039b0302008901f7001a06010601001506010303070003031dc6c8a10107f3b036a40303008914000701010323ccc7bced018297a6bac101908988a7e93fb08b97bd0abad1e1e16985b0dfb576f792ccdd269e95bcb155c3c4fb9b04eac7eaef12dca9d89771a788d5eb3cb1cfa08f019afcae9de301a8ee908b8b589592fadf0a8de3e9f768d8c2e7cb76caa4d4f325f1a7c4c701a09fca9ceb4fc6cd8cbf5db8aef9e70cdfb1e9bb3c84e1a8a5019acfc0a5f901a8c1a293a157e8a582f522f2ebcd990181bdcacaed018fafacb8953ed6afa7e96dfbdee6d31da2e1d6a72b94c3c3cf0189dfa2c1a309e0f5f28d68abd4efe10197d184aecb2706e5d5349901d5000601dd013ff894e7f1669fadded501b2eddfcc9d24cce2a9812fc8c8e0f555efe1d7d901a2be93c5a1149d96a28527b0e2ddb74dd7fbd49b019aa6adc1e30c85b09ec7178196d6bb3da8afcd9f0189f6e1bae701b09dfab1cb01aaea94e2c31cc997bfa76997c9acef018fbee2a3d3019abac8dbc70c99cbb8ab58e7fda5f37f8f969cd70192a2e2d8890481e5b4ed50d097a2b576f7b099990181f396d18d01a89aafc7f140a0cb9bb966c7e4929d79dbb0cdcf01a082c9c4b33888e597fb5eaffe8edf71c3caca910197eae3c0f501aafeaffca72706a7f133b603020089030303edcaa9e30105fb8132d70303008901ec004f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block4 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨277,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 932 0x30317f80ddd008208000803ee010a01010801d5011fbb92989b1a97dce2e70fd0f1f7ff0aadbcc2cb2999fbf1c723f6c6bc9319afdbd1ab148ca69bf72e89b0de9d28e5fba8e91e9f90be8118fbdb88cd37e89ab7c932c4e5829527fdfa97ad22dac4e1f91288a3b0a10ce4edfaed029e83908536989894d11be78d89cd16c3d7d4990bfcece9b106d9b7b3fd20d6c1f6a31bb38cc0ef10eca1d6870bc8eca0d32ab5abcfcf2591f69a9b1acb8bafb315a7d5f9ff2fa4e0bca52a81ab86f11fbac09c891a978ae6d5349495a8fb2ef0dff3c70fd09ffbed2709ceb93bf001c9000705c5010b06010700030303031abec08f0108a28539c910000610011caad1bb0107d6f038dc03030089030325fe8d9fd108b9fefdb5669fc88afd48dbb9e8e14df4d88fd530b0c9edb9018e9692fb8170d284d8e561effdc7d744abefa5bb09a3d2e1830184cdaa90e70189e6c8b7db6ca2ba95bf319a9dd18713d68faeeb40e5f8c5e323a1eaa3c7018187b3b18f63c3a58ef368dcc3b5e74b98b593cb109098cf93018bb9effef77cd7e8ede95f93dacbcd248bbe879506c7afe4f90be0ce8bed01878aa5bbd14c8288f7992ebdfad4fd1fdbf3c3ef0297e5a1d35ffdaeaf9b42b9a08cff33d798fbf116938ad9d507b183c8c72707a0a337f40302008901e3000901010348c28ff98d018392b883e152c0939b89018d90bba5dd66bc99df8101a18cc1e9d570ba9d80fd0597d08dd122bfe492fb5d908c9dcf2cbde7b4f7678e8fbfcb40b9edf8ef7b8a9683c34ab7f19aeb01858899a5bf7cae81c4d7118bb4d1ab0186ac84e6d31b89b7f3a7019aa88baacb2f85beb79f01a4a68eccc73983c1d99b56abd5dec50190fbfde99960a9d980c1019afa818b9574a5dfc4b9098392d18d7ea3e2e6b5138195f38930a9a9f8b36af9d283873aa7ad9aaf74f7d5a58301929fe9aaad26fd9cb78144a5b0bcab27069fc035d4030200890303129face4bb49eab4ae8710f7b6d19f48c2be9aeb0ea7caaae745f2d1f4b30cffd497cb44cadbe19760b09fc5fd0197fba78fc95f88a9b2e10196d3b0fcad5cb8bd8ca9019483c4d5f55b90c6f98d0192dbcec2d954c8f89981018c93ffe2cd53a18285e5018aec89cfb150d195dfad01889c9da8f94fa99fcc910186f4a795dd01a2d9eafac3329be5d48f01a1b1f4e7a730f3efc0f3019ee288c0ef2ea4839abb019dba92add32cfc8d879f48e1d0ec850180acd8b5d147b9dad8e97f84e2a2b5019aeaa6879b2aaca0e0e74691e4c5cd27068b8035a70302008903b500430101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block5 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block4 (.nil))
      25 699 0x30305f80489008208000805d8010602840110de8dfeef0f939ea18b0bfdbee5c30ab2cf87df02bca0b2eb71b0d58736f99bd3bf35aeabf5db17fa8ee9e916af9f8c851399bfd0bd11cecff2d909d8a19de5088db1c08104f7d284b903ace2a6d526b290bfdd24e7a0e1f921d1c1a6b12086d1c8cd1890a2f3d916c5b395f513afd3daad11e4e3fcc92dce91aad72c83a1ccf328edc291ab27a2d2b3c71faca3ded31de1b480ef1acbd4c5a71980e4e7c334ea9295d1339fa2b7ed3089c2fca52ebed39ec1118ab692cf0fbfc6b4eb2ba8f3e2f9270cf9f2449801c800060285010802830105d303f4008206000906011503d00112e90eba04000601df0115c98091ff16d1b288db18e295f69319eac7ecef1f94c1bebb209cf3b59722add7a2cf23b68999ab07abbcf7d908b3eeeeb50ac4d2dbed0bcd84d2c910f6fea49511ffb09af114909488a91598c5ff85248e80fd8d2596b2f3e927a796e1a128afc8d7fd2dd9c2a9c92ee1f4a0a530f2d88ddd31fb8a84b915f0bde2e716f8efd9c31989d3c6fb1a9285bdd71fbbff8fa320c4b185ff22d594f3b723ddc6ea9307d2fac8c108dbacbf9d0aec90acd50bf4c2a3b12987c0bbdf2a8ff2b2bb0e85a690e9270be6813f8601c9000c01df0113f80ea900820303030325bed482a51fdf8eb9d914a083a8c10ec0bddff52b80acaef925a0e6e6ad19e1dbd5951482968cc92de198c5a32881d2fcd71cc2c7ebbf16e382a2f333a2f0f1f72dc3aba9ab2284a098931ca4dacfc70588d7919f38c6dc82d32d87d0f1bb27a88ba8ef0acaafbdf304eae9f5a732c9a99e8f2ce9e3d5c30dab9bd49d07cbd68bd135aa95b4b92fcacfebed12ecf480f10d8daeb8a501cea3a78d358ca898c115cde0979b0fee9acecf04af8fbdb737ed94aeeb18aeccadc512cf86e4f92cae899dd3270ba0b13ebe0302008901d700050101130601030303030705002e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block6 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,false⟩,⟨271,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 713 0x303030335f6a8b6d92bc1cd8add16d896b2e50ca3bb86e9109baf9afd05e6d3ef8128fcda87891ec7fedb8d35adafbd8f2af8d49193168f9db99b0bdac28d9f0fd2b6a1b3059ddaf5b728b3e18dbf1dff85e1c3349bbdc9fb29e6e29dff14fdabc6870ac8d09a8b0ec0c4ae9f048be982a327a1ef9aab1ced93eeaf33d2c4d0b1299de9a4b514b4b2ccbd09ffd7a0c10df7cbb4d503c2f088d926d8f6a0e11ca49af4e53389cbd6e728d4f0aaeb13ebb9d2f309b6dea6f7209c8f88f915e7b3dcfd2ccce4beff2709e9d83cc50302008900000001d4000b06010700030303032ed5dc950108b9bc3a9a10000610011edd81b90107ecd239ac0a0006100139bfc5fd0107b4ea38c3030300890e000901010346978ce6df4f9182cebb6184ee9df369fee485cf0196e0b18c9b019fdaa6f3f70fa5c4f3af189fbadb8b1cdcb5cef925d6abb6d537ca97868d40c48cede96da5d9f4b5769fcfdc91018893bbabc901918db193a56c8fd4efad7589cad7890186fdb6a6c1018ff7ac8e9d1ab0abc4e923aaa1acc5359e8cfbfd3e9882e3d942d4fdd7c74bcef3bfa35dc2df8edb66bcd4f6b701939ea1fd83019c9897e4df0be3b5e49714ddabcbf3199aa6bfe122949ca7bd348887f6f53d81fdded141bef8d2bf4ab8eeba9b4ef5e9ae892706b19a36a001d2000601d60119bf91b5b961ced0acbd4db4e99ac50195c4a891c910e7b3e4dd58f6f2dbe144dd8bc9e9018ceccac0ed0cbbc4fcaf54cb83f3b340b19ce1bb0188c0dbd8bf03e3e7abd34bf3a6a2d737d9bf90df7fe8fe87e30196ed918a9b3ac3eb819f26aa83efa76eb9c2e6ab018e95b3b9bf31ec8db0c31dd2a69ecb65e1e595cf0189e9c4d1912dc09ec89519a6b7b69d61b5f6ada1018191e780b524e8c0f7b910ced9e5c158de98dcc57ce5f8988720bcd28f8b0ca2eafd9354b2a9f49778ba89afd91c90e3a6dd4098c2e29f27069ca035f303020089030301d600430101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block7 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨271,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block6 (.nil))
      30 484 0x30305d703f900820303070b001b03d50111920ece04000601df012bdbf1fce5229a89f0990f96b9d78105d4d1cab50e8b85fbb904c99deeed29c58ac5d52083a2b98937a28ceae32de0a4de971adcd4c4ff119aecb8b319d1a0e9b7108fb8dceb358ba5b3d32bc9bda78716af85d6df0ced9dca9331e98aa0fb28a7a294af30ddd6c5b3279beeb8e714989e9fcf0ad6b6938321f5a0c4dd18b3b8b89105afe89ef933edbd82ad04a4b4c3b132e289a6e51fdeb98dcd169cd181812dbbbbb2db23f9d3a68f10f6838cf707b49b80ab1ed385b28515919da5b92cb087d793270c87b93fdf01c9000c01de0112a30ebe04000601f60132dff0bae720ccc2ace334a5a380db2291f4f2d737b0888cc3259cd9febf75fde2b726e28cc4b31dd8b5bdb10bc587afad1f9de883a50d8ab9f5a122a8cd8f8d10959f818923edffd58111dad1c6fd2bc8fcb2c519b5cea4c12d8eaef8b91afb80eab530999484a11e85e5f69d31dec6ca951fcb98bc9116c1c1b58f04ae93a78b1886f3fb8305f3c5ecff1b91d986eb08feaaf8e71cd78bccdf0ac3ddbedb01ba86b7d927a69599d502ffb8fdcd28ebc7dfc91fe1f0d8c70dcec2cac304c4ebc3c1270bc0a33f960302008901cc0005010115060103030700030316db0df000820c00070101030100390101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block8 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block5 (.cons rankNinePacked7V6component_98Block3 (.cons rankNinePacked7V6component_98Block2 (.nil))))
      23 531 0x3380e3a994e906d6f7e5dead2dbce68a8eb50192fac6d7f922b4ebcc81cd75c4c5b3e8911cf0eeacfb997080c894e1dd1a8eefddb7ff6d9ec9c59ec314caf2beb1cb67dacca6988f09c2f880a4e35cd2d1e88ba703fefae19eaf578ed4c984f367e4cdf19bab3bbae2ade4ef62a0d0d294f735f6e58edebb5798d694888f2aeeead0d1d351d4d8f581db25aaedb1cb9f4ef2daa5bec122c8eee2888549aedd86b88d1d84f1c381d13ea6e2c8aba511fcf784f4e938e2e5a9a4f10cb8f9e5eeb53680e6d9e1d709d6fb96ab9b30bce9badba30492fdf7a4e72ddaeaeb988901b0ffa7e1cd2af8ec9bd4ef270790048403a60302008903030600030305d903ee00820281001506010902850114bf0ea604000601de0129eaf198f10994cbbbd502a3d8859d1c898aac81288cd5e5f507b6b088d945bcd2a11aaaeef98509ffdc8ab723e58eb19b1cf49afae336d9cda1c708a1c0d7bb2286f2fe9f1b95ffc7e734fbb1eecb04e589f1c31ecabc98a717d9c8e1ef31befb88d30386eebec71ceca0e5ab15fbadaef32fe0dfd5d71fb5cce789399aff8ded32aa8bd7b511d3e5fa991dd7b1b48d37bce3daf130cbf0a4b90ff5cac79d3a868fdccf19afe9ffb312bef6c8fb2ca4a8efdf1bf996819135dec8a7f525b3b5b9a7270bc5ff3eb0030201ca000a210115b80e9600820303030305d795a7dd010b81ec3de9030300891900050101070601030303030705002c0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block9 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,false⟩,⟨229,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 1109 0x303030328ccecd3b918e6cfc8bd28c6f39cc518e0d691c928bb80aedd18d4e3a3e128b586f7e918cee9eced28b28a9caf18cbed91b328ac90e5bb18c5f3dabf28a09df7d318ba80ecd7289aa4c0df18b487b5e327fcc5ae9b1896a8a39f27f6cbf7a71890aeecab27ead989bf1884bbfec327e4dfd2cb17fec2c7cf27e1e2f79117fbc5ec9527dbe9c09d17f5ccb5a127cff6d2b517e9d9c7b927c9fd9bc117e3e090c527c780c08717e0e3b58b27c187899317dae9fe9727be8aadd917d7eda2dd27bb8dd29f2709ffe83fa801cd000601e80106150138dcfc878b0109a4f33eb103030d000801d1011c95d9bac156b297a9e51d8af2b4ad379ff9d11ef5a4a88502a1d1eda91feabda1f10396eae7954bdd91f3e72f89bfb98b4cd2aaedd32ffed8b2f74ebcdce1ab31e98aa6cf4fb1f5db9732dea3a0bb53fbf2bcb337a8a081d754f18bb69f389db8fbc356dbbda9f73a87eaef9b60c5f9e33afd83e9872cd39acbd90fffc890fd2dc8b3c5c510f4e18ae92fb2e5b99d12df92fec130a7feb38913d4abf8ad05aac2daff3fc780caa3069fdbd4eb40bc99c48f3292b0a6e115beddec850794f4ced72708e2ed3dbe01c70006059b010801010603ba013c9080fd0107aea53ad103030c000603a6010183bee9acd379e3aa84ff66acabb5d75cd0ec8e832c87afc7df22abf0a08b0ef4f1d0e30599b2a98f2bd2d5a50188efb0a5d175b8b1d6a96bdcf2aed53b93b5e8b131b7f6c0dd1e80f7f1b514a5b8c9e11ec3df96c914e89feef501b1a19fcd0189f4feeff959abc2a9d54fd08382813c9984b2d932bdc58b852dcfe5b79b23f4a68fc710bda7c09f06e1e898cb68b7c8caa75edc89a2d34ba58ad3ab41c9cbabd73cdbebd7ed3380acb0991fc9ade0f115edeeb99d11808ee5b307a4cfbddf02b6efe9f52706d488399501cb000601d3013ba0c9f1c768958f9ec32c92d5bcbb59879ae9b70df6ecd2a33aebb1ff9f0194d4bcd9972bddbdca934297e0a0d16f8ca5cdcd3389ebebc55ffeb198c114ee8381ad41e2c8aea905e08ecca132d4d3f99d50868cfee57cfad2abe140f898c9d96decddf6d522dcafdfc14fd0f58cbd13cebbaab540c380d7b156fda3adef0183f1e8daeb47efaef8e374e3f4a5df29d3c68ecb56c88bbbc71ac5d1d9bf47ba9786bb5df4b9dcf9018ae8ff89f54ee6c5a7ed7bdb8ad4e9019295adaba7299eae9ca33fd8d0f2e12706abde38bd0302008901d1000501010372a7fdbfcf789bbe9eeb018482bfdda30189f680bcbf0ab3b0d4cb10a6f1b3e71c8df2f29f2281b3d1bb24fb9481892aeed4e0a536d5d69edd3cc996fdf95a8adada855ffe9bb9a16be59cf7d971d8ddd6f527a5d4c7fd2d9995a799398096e5d13ef3d7c4ed5cb59ba0f962a8dc80956e8fddbecd74839e9de976fcfecdb77cf0bfacd30188d7c0eb8b018ecb81caa70f88b1e2b314fbf2c1cf20e2f4808726d6b4dfa329d0958ef12fc3d5ee8d3baad7acc5419e988be14497f8bbaf4a8bb99acb4d8599ca992705d08a37950302008901d2004f0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block10 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨229,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block9 (.nil))
      26 480 0xa01f70112dfabb2d52df7fcfbc905cfe4b9b120e8b682a51addb4b0e906c9a88fdd0dcdedb7c528e6bf80b91edcb8eff30ac8accee711ccf1f6cf2ce5c3bfc326dac1ee8712c6b5ccfb19cafaf4e305b6eed3d707a9f680af22c2c7c9a329c78cf18b15b380cfff0fa7fefec32ac0d0c7b70298b8859f1db189ce9313a783bdcd2ebfd586c10697bcc4a921b08e8d9d1ba58cbbe10791809ad50e95c5c2bd29ae978bb11fa490faeb0b9084d9df1294ca81c72dad9bcabb23a395b9f50f8f8998e905858388a3270caac444dc01c9000802ad010f02a9010d029d01060e010601010f080182030303001a01010801d5011ce9beedeb21b4adb2f72aca8abd8f2f94f9829b16dec3f1d71ba9b2b6e324bf8fc0fb2989fe868713d986b3cd18a3f4f8d921b9d282f12684c0c7fd0dce8bb7b91298f9fcc51baed786dd1ff9c5cbe901b895bf91068384849d0f98e18eb513e3cfd3c12ad9f8acfd2fa4e6f289098de692a10dd8d4d7ad27d4baeef32c9fa9b3ff0688a8d4970ad39799a321c9bff2df2694aeb7eb2faa8bc28304c89c9d8f1ec482b4d5238ef0f9e12ca4ce83f901c2dedf851bbec4f6cb2089b3bbd70ad8bbe99d270bd0ae41ed0302008900000001d000090601070c01c903a400820303070003030303070e00260101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block11 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨229,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block10 (.nil))
      26 699 0x803fa01059a04d704000c028301159ba7b5cb08dd8aafd71f8dae8def12cf9187fb03c4ddd4b726b39eb8c30db6e4acdb78c7a6e72a8696cded1dc7f9c7f904cbbfbc9127ba80a09d18afccecd90bf1afe6e522a1d3c4fd15e3b6bf8924af9794b117f0fa8ebd2ea19decd521e380e6e112d8cdb39d069ab0ada91ccad48bc1108cb785cd09eda8c2d32cdbe9a6df13dfaf9af707a192958327c3bccbbf1b859fc5cb0288e5b9e324f7a69def1ed897daf51299fad58128ca9eb3991c8c81ada515ecf2eaab09aed5e4b7038fc7a1bd270b9dc14cd101c8000b0282010729012efe84df87010bb6a54be703030d000d01e5019504bd008205000a01fd0104b5d391ff69ff8adb28ffb4e69325b3e0deef13b9bcbabb0fede8b39708d6c0a4cf058aec9dab03a58299d92f868bfcb527eee3eded24a38fe6c912a8ebc2950edd97baf107c5efaca903fa9ba5850183e0a98d2ce4ea8be925cdc1fda12281edf5fd1087c9d1c90cbbf5caa505a4cdbbdd01d8f9b4b92f9fed9ae72bd49993c324bcf184fb20f19cfdd70ef6f8d9a30baba4d1ff0493fcc3b748a8bc932e8f9ca2c12ac3c89b9d23aca08cd51fe0cc85b11dfae281df1aaf8dfabb18c9a3f6e9270bc6a84aff01c7000901ff01052601059204a600820600150601050801070000000303030316f99b8b8f1fbbad8aab0192f39ee309d5859dff04f381b08b0db593afa71eb9b7addf26fbc9acfb13c6a3b7c91c88b5b6e52d8cd9b59d06a28dcab901c089dcc50a829bdbe11b86bfda9923c8d1d9b50ce0b490bd15a2c68fd926a6ea8e912ee8fc8dad2a86f89fb9039cacb4d514a0d0b38d1ce2e2b2a909adbcbcf711efcebc9322f3f2bacb2bb684b9e726d480cbf32f9692cb8f10edd8dfc719afeadee305fac4e9b10ebcd6e8cd1fc0fae78528838ce6a114cde6f0ef1d8ff8f08b09dad2fad9270caeae45ac0302008901d500330101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block12 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block8 (.cons rankNinePacked7V6component_98Block7 (.cons rankNinePacked7V6component_98Block11 (.nil))))
      25 1236 0xe0601070c019005820300060c010303059904f306000507ff011201010906010a03f70146a3f9d396c152b7aca4c9e50580b4f5edad1193e7c7a0d14df4e4dea1855a8897afd4a90cd1a080f7f118e4d2d2ab951eeeabfb84e72b81deccb88b43a8c3ef9ed34fbbf6c0d1f726bf97868fab32d2c9d7c2cf4af9aefaa997578ce1cbdcbb35e0ed9ca4b341f49fedd7d75a9b8590be9f50db90aec33db1d8a7aef749c58af8e29b61ebf09bc8e308a1c69bb9870eab9fc492d91abed295c5fd32e5b7b8acc53ef8ea89dfe915fc8acf9d9d228fbda0d0c13ab6a2c3b78946c9d594eaad4cd3aebdc3ff58e6e18ef7a30bafe9e09aeb17c39cb1ce8f1dccf5daa7e129e0a8abdb852fea81d4b4d7270afa04df03c701f0000801f9010ab9fbf4c4d923fd97f585dd5783cff687e505f4b3a5e3e91af286d7c3fd34b5a2d8858167bbdad9878916acbe88e38d58b7a8b1b68f07a88be192933aaec3e2949b53f1dfe2d59f68efb394b5b317e096c491b74ae6cec593bf64a9eac5d4c31f8d9089cefb38d0ac8a8fff0184abbaad871ac7c7baee8b2fc59aecce9f4988b6ed8fa311bcb69dacab2affd29dedaf02b883f5dbb11bfb9ff69cb54f81d7f79ebd68c4f3f7dfc112f08ed8dad52cb3aad99bd95fb9e2da9de10eaac689f9e550b5b0b2cce769f8ccb38deb32accbe3aaf34befe7e3ebf723a899bbd9f93cebb5bc9afd14a3e79488ff2709fe04ca03c001f1000801ff0103030303060025cda5cfbdb11eaeaf9183950ff0c2948edd08d1cbd5d4c1599fa7d5c2b55280b197889943c2c49a93e13ca3cddbd9c57388a8d8c4f76be9b29a8adb5dabc59d96a3568ccededc8731f1fea6b8fb2ad387e7fedf1c959aeb8aa714f6a4acd08b24add5fab2831d8edfbbf7e70ed0f2bf83af07b1fc80c99357ffd880b78750e0e1c1fceb42a2f4c588b33b83fe86ce9771e8d983b9c96ac9e2c4ffad5c8bf5c88af554ecff89d0d930d2aed1adcd29b3b892f3b11af5cb95fef913d6d4d7c4dd4abbafd4b08f439cb995f5f334decc9981bb2dbfd5dac79f64a4b0d7b2d15d85ba98f8b51f81e8ddd2e72708cb04a703b30302008903030601fe000b01eb013687d583fb0ee5d2abc730a0c6dadf08fec482ab24d2aa88a735afe49ff31eeb9bdf8b2fc8d5f6d737f7b382bd10d5b0aa893290a4d9a10aeea280ed26c28886e9379fc29eb520daf9ddcd31b8b3f59903d7b28fc114b4eca78d35efe0d6a50ecdddfdf12aa1c483ed02ffc1abb924bab5dad13597eff29d05c7908e8316a4caa5cf37dfbed4e710bdbbfcb32c91a282af04ef9fa9fb26aa93d9933787cdf0df07b6ee8cc51894a8a49101cfdfe3a912ad99faf51adbf786db2bb9b19ea733e88eaa8d270ce7f945d701c9000c01eb01030305ec048f00820303070b000601d80182030303032689b9ccb50cc09d92a911ada18e912fe3c1c4851ff4ad81c906ab90c7bd0b9894c3a529ceb4f9991ce9e6dc9303a0caa287088dce9def26c3eed3e316d4da91a7358afac79b01f8c1d38320aee288f70aaac0fbcf28e0e1b1c32dcde5adab1484c8f39f0495b4b0e322cbd4e6d727b8d8e2bf0defbca8b3018aee8bad1fc18ec1a124ae92bd890ae4f682fd32f59eb0c119ac81f6b51e9985f29d04cfe9b8912fead88b8b16a1bbd0ff1b8ebfcce701c5a392db2ce091e5d51396f5abc906b2a78ec3270cf9d544f80302008901d2002f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block13 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,false⟩,⟨211,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 1299 0x801010601e4015aa7a0ef8b29e3d7bf972781a6c5af54e2befbbb1eda93d7f74cbbac8e8349d8fb949b1995b1e4a773cd8cad2ed4e5c2b92bf2b4c8d159d3ccfedd23cba1db9951acba91a54eca8997bd1e86bfe7c90ad5e992f138b781c8fd35d4d0cf950591879fa12dadbde1dd5b8ed697e958aca59e8127e8dbee8d0fc6f796933da88fcc9f3ac5ded2b70a8295a2c3329ecbe4ff01db82b58b5d9db3a1a32cd9e9f1af14b88599b542999dcfc13fb6ecd5d90ef3a3a5e554f6a0b3eb24b2d783f70c90f2abfd270899cb3dbd01c8000801e5012ac1fccb0107fed63d8a03030c000808a4011deee3a6e530efcf9a9956f1a7818105b6ed9cb564bb88ddb91380cef8ed3982a6dfd54c8392d38923a5f5e0e336a6e1d4975ca8b9baff0aedffd6b305b6f5bfb718b7e1b2eb3eb9b999d351baa58d872e949ad4df419586c89302dbb8d6fb15dca4caaf10a59ab3b323a686a6e749a7de8dcf5ca8ca818333cbad8edd46cc9982910892cb90f91b93b784ad15dcacedb128dd98e0e54edef0c7cd61dfdcbb813982bfc8db4c83abbc8f0dc9ddcaf720cac9beab5ca8d2a4850aee98bfb946cca1a59327079ce03bc701c9000a01d2014aaf9994914981baeff546a5fea7bd44f8a083a13e93c8ce953ce5eaa9f93a8aade1c138dccfbda504c9fff597039ca1d0fb40e588c3668ac7d0a75fa5f09b9b5df891f6ff5b9cd5aec759eef78aab46eecf8fa345c0f0eb8742e5b4a2cf41b7d5feb33ad2fec9a739a5a0a58b36c9e3dcd3359c85b8b70189b5f0a966d398b88d63f7dbefd562c9fdcbb95be5a696ad5ab7c7f29157dc8ba9d956aead85bd229bddbdaf20edff99931e92c2d0db1ce4e4acbf4fc9d5d0b14e9bf7ac951a89a7e4872706f0fd3aeb03020089000001ce000604fd0136c5fbb8c945c181d08d63b78dff9572b29496d92cbaa6d4ad3bb5acebf159abb99af968a6bfb2bd6fe482be9f7edf88d5e30bf688cceb1af18ee4af65d8adda8374d3b3f1c701eab3e8cf10e5ba809351c18491cb60bc8aa98f7eb296d897018dad9cefdb47b5afadaf56b0b5c4f374a6c1f3fb0183a1c88bbf018adf8b97a108fb84f6e526f191a5ed35ec97bdb10180d3b6b385018fcebccac91ce5bcc1d12be0c2d995339e85e4f742998bfcbb608f98abc36f8a9ec38776c7e1cee90185c2e7e6ad018d80aaf28f27068dc139bc030200896b8a96fcbf32a7c9af9b56bdf1a0d31ddba3d3af2da5a5e8fb018a9e9ba7d718d9808d8f75d1f5cbeb0eb2ed9f996babe2ddf5018fc28acfad56dfbd828966a9bf97d52dc6f1cab151dd99bbe918facbeec50180bb9ffccd47d8d2afa96beefaa0e1338cacd3bd42d6aee98909f3e19be52e8a898d9d018b82fecbf923e3f69fa70180dcebde830f97d0c3bb6c90c682977bdac897e342f7facabf678ea2bbf72eabd4eed35ce88fce812485c280dd489be9f2950fb99ca4f13df5d7849f059389b6fb33cfc496a92705eb9c38c1030200891da9bbca81289bc4cda53dffd6d3ed48f1dfd7917fac8ce7c5018a9e95eae908d2d2c9b113c4dbccd518fde08ea723efe991cb39d3fb989344c6849bb77b80b1abeb0185f2baaf8f04a6f78dd70f998090fb10a6a996f31b98b29a9730fcc4a0df3beecda48372a8fab4b77d9b83b7db0192ff95bea306c1c999c70bfacddb9916ecd6debd2cd0e8e58537c2f1e8a96dfd9ef8dd78efa7fc81018ed3ba82c90295eddded07cef29fbf12c0fba2e328a58da9ab339796accf38d09aeea143c2a3f1c548fba8b3972705d5e138990302008904f700050101030100530101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block14 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨211,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block13 (.nil))
      25 497 0x506010d028c01080801070a0182030303001203f4010a01d601069db3d38d21aefff1e12dae97891bbefab5dd209fd8ab810fdeefbdd51aafd2eefd09eeea81d117b7d090fb06f6e7a3cf11c7cad4f70186e1e7cb05e7bfdcef20f98bfbc32bc9efaceb1b8986bfbf0e99d480d729aba09fab08a9cec4d323bb9ae3a7289bf8d8cb17db8feb9f22abf39cc711eb8aaf9b1fb3f0bec50ef387d19919c3eb82c109838295950de3e08ab928f5aca98d07f3daceb52385a6ed8904fbd7f0b3208da48f872ade87c0af1a9d9ed38327e684e2ad17a59bf58124ee8284ab270bdec444cd01c8000601f4010601f2010d1201f003b6008203030708000601da010501d4011fe88dfeef1ceefbc78b16fcd6d7c31483c49fdf05a5e888eb02acd5d187288ce5edbf2593d3b5db0dedefd3e90af4dd9c850582b8acbd0289a5f4d91efdfee9e51c84ecb2811692c7c2b91399b58ad515cbe889dd12d2d5d1f90ce0b0e2b109e79eaacd26dbf79fd923e2e4e7f51df0bff8ad1af7adc0c903d1c9ded758b7a6f326b8c7c3ab23bfb58bc714e1d8f4d311e8c6bcef0bf6a1cda708fd8f95c31da9e0bfd11ab0ce87ed14bea998a511c596e0c125f1e88acf22f8d5d2eb0bd2f1f0f9270aecff41fb030200890000000003030303070021d0deed010a8aa940fe03030089030301e6002f0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block15 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨211,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block14 (.nil))
      25 908 0xe03b7010df4e0f5ad1689d4a58126b3bb84a92ec8aeb3fd1fb1b2b2a127c6a5e1f537f08cc19d0885c380f10c8ffcd8db14a4f088af24ced6e7d72ce3ca97ab1dccce95cf25e1c1c5a3368ba8a4cb06a0dee49f08c6b49fb710dba7cf8b21858eaeb3299a81de871a8385dcab2297f98bff32c1dfeba702d796aafb06e1d082e50ef6c3b2b91fa0aa91e127b59dc1b5189ea1bfd920b394efad30dcfbced572b28ea904fcebe6930d91df95e71dbbc5f58f25d0b9a4e329daf2fccd31efe6aca135faa0848b2709e1c64feb030201ca000c05d10114e8e0dcd70485eeb4931bddd49d8b0afae1f4c729c7bb9df318e4c8f5af30bcaedea71fd9bcb5e333f6e8bec12393f695fd01ce91c4f52a88e9d6b10fb7f8c5dd37f2d0d79916acec869105c9f9ddcd38f5adc8952892bb9fd106ccd6cec92f87aee08514b6bdcfb103d3cba6ed1babb18fe50ac8bee7a11ee5eaefff0e82f8c7bb25dadeb0b314f7ec87ef33c4c5b19b22e1d388d7019beeb7cf29d6c6c98b04d6a897e92d9180a9a50bcb9bd89d3485f3e9d90f85d5b8b737c0adc9f312c08f98d1270a8de74efc0302008901cd000b0487018201000801fa010ef5dcdd9915ed8bfb9d23dbeab7a52ad399d5a912ecade7bd19e3dd85c127d2bbc1c92ec9eadfcd3285c2aecf38fcf1ccd30caff884db13a7a7a2df35fc93b8f302b7ead2f710a6c98eff179df8ad8303adddc9bb0aa58ce7bf1893eba3c71f8b9ac1cb07a4aed3df0e9bddf1e31c8abcadeb2381ebcbef26bdc39af12db4f2b8f567f8f0fd07dfa88f812ab494a59531abc3c39904dec9fba10bd5f999a50f91d0e8a716898086ab23f7dec2b32aef8de0b72eaae5afb935a294cdbd38ddec9cbf270aa5d14e900302008901cc000802810104cf04bd008206001506010601fe010701db010bc2ebad892a91dea6cd108ada81d5038797ef99199ab7aaed0c96f598b11de2a5ffb910dee3ecfd20869da9df1382db97a324ce8bfeab17cac9ebef028bb49bc320daa7958706d3a2f08f25a295e9d31dbacc978b10b78a84cf2282baebd714fef8d99b2b929894ef1e8ed682b30487d1ddbb22d6c4d6ff06abc987e124fabc81a50af3b7dcad29c2aad5f114839585c506ffd2f38918cb83da910bc7c1c7d51aeefb84b70debb8f1fb1fb6e9d98312b3a7c6c721dae183a914d79ef0ed23fed8adcf270bb5e8489f03020089000001cf000c1b0121e5dff495010bc99447cc030300890f00080d01030303030705002c0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block16 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,false⟩,⟨199,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 919 0x30303034aa8d6c10108d8f03fa70e000801f40146b6c6ecf10fb2d5e7d56de38d9d29ace1b88134e1faadf55da0f8d8d94edc85fea117d894f9852bf7d48eb754b6d2b99b45f1dfdee30eedeed9c71aa387cfbb42e285fa9f349d939fe75cdc91cacb56bcde81c31fb8ecfca710f3faa1ef39b2f8ccd344e891c2c70de4a0bdab5ee29d92f327deac8dd73bfdeba38904f9fa9ded55f7f6f3b51ef485ee992aa99ee48d52e89d8ef144a3aab4b90d9fb9af9d21bef8c4cf49fdf6efb33bb98494fb04b5938fdf18d4d2a5914193d0cff555b38fe5a72708bcac3ef2030200890000030303032ae9898f0107d4c23daa01dc00061001228e94930107a68d3ccb030300890e000704f801c881cafd0184e3e3a591728ec1f9b968e3f1a3cd3a8eddf6b130e48da0c51e8eebf4ed14e49b9f81108ef2f48b06e4a29e9f7cd5b3a2c773aae2ccdb44d5cf9fbf3baafec9d328d5dd9dfb1fab8cc88f259cd5c6a71bf284f0bb099ce3c4e30188b8c59ef759e3b1f1db50b8e19bef3de3bff09734b8ef9aab2fe3c6efb526b8f699c913e3d4edf10ab984988564aaa39ae95affd2c4fd48aab199a53effe0c3b93aaab898c330ffe7c2d71eaac696ff14fff5c19310aacd969d06fffcc0b102aad495bb2706bcd23b01c9000501cd0110f4cdc3ab01ae9594b76fc08aaecf5ff9d1ffdb1299b8959702d2ffe6a370e4f580bb619ebcd1c759bba0ba8d49f4e88b992ae7f7adb11ba1befebd5ae08b8bf94b99d2dd852c8ce1ff9d1cc6a9d0a95da9e0afd14de3a880dd2ed6b7a2f51f8ffef4815ececb81bd4f8892d2c92ffba1f4e120b4e9c5ed18d1cdaeb3098b94ffbf779d8a99d767d6d1eae319f6b8809f0aafffd1ab78c1f4ebc368fbbcbccf6198a0a59551d1e7f6a132c4f798b922febee9c51b9ba2d28b0bd4eaa39703f1ce8bdd270698a43a97030200893ffcc6d19515fadaf28950ddfac3f126dc8ee4e572a0e2a9a9489ef6ca9d018382969c855980aabcf9018bb2f095b361b184b6a70dadacf88f7292b8a9832ef094ddc704eea8febb3fd1c8d0a315cfdcf19704d1d4fdef69b6e0aee315b388f0cb7a9894a1bf36f5f0d6830cf484f6f747d7a4c8df1dd5b8e9d35087fec28d268692e38160e9b2b4e936e7c6d5dd0182ac9a9aa158aaaebb9504a6d6fcfd698be2adf10cd7b0f6ab71bcbca79f1db8e4e98701829df099fb25e9bee2b5018aceca93a92e9a98dbe3270681c339ef030200890303030303a300060c01059604ee00820600050101030100590101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨199,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block16 (.nil))
      33 476 0x3030200180281010601d3011be193dc910cdd9283f517eba8cbbd08e7a6f3a10fffd2aa957bd0d1f90c89e799c1269bffb9a50a8ef1d19724a189f0fb069986c0c320ab9ee0a727c3ca979b18bfc8beff23cddf86c714c9ddaeab1080c7b3a37cc5db870c8adca2cf269cf4c2b3049f8681a71eb19ea18b299af0d31abbb390b727c4bfa0a918c0bdc88d23ced48fd514cad2b7b91be2fdeead0cdefc969117ed92ddd908e99185bd15f29d95af06ee9bbd9311fcb284db02f8b0acbf1081bcbcb17dbae4950e86c6f487270af5f646d20302008901c900050101101801da03c300820500140601070003030303279a84bdb702d4e6adf30bf6ddfeeb10c7d9e7a727dcc4f1d30397a6e28f0cb99eb387118a9a9bc327fde58be103b8c6fc9d0cdabecd9511abbab5d128c0a5bffd03fb87b0b90d9cff81b111edfae9ed2f8cb0b505808898f10ea1ffe9e912f2fbd2a571cce4d105c2c8cd8d0ee4c09e8513b5bc86c10192ecfedf05e3e8e79b0f85e0b89313d6dca0cf01d5adb2fb06a6a99bb70fc8a0ecaf14999cd4eb01f6cdcd8906c7c9b5c50fe9c186bd14babceef90297ede79706e8e9cfd31ddcb4bff1270ad89042f5030200890000000003034485bc95010a8c9041fa0303008901e5000501010301003f0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨199,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block17 (.nil))
      31 511 0x90a0110029d010b2c0102c1d292e70108bdc2529b0b0006110103a394d2a50108e78751a8030300890f000801e1010801f90124b1ab8c8d24d7d4bee125a4a7a48925cad0d6dd278a9fd48127b0c986d527fd9bebfd28a3c59ed128b6d9f7fb28dd83aacf29a9d68ff729cfffc2cb2b8fcebfef2bb5f7f2c32c82cad7eb2ca8f48abf30c1b7cfd730e7e182ab31b4b3e7d331dadd9aa7339aac97cb33c0d5ca9f348da8afc734b3d1e29b34c6e6bbc534ed8fee9935b9e2d3c135e08c8695379fdb83b937c684b68d3892d79bb538b980ce8938cc95a7b338f2beda8739bf91bfaf39e5baf28339f8cfcbad3a9ef8fe813ab28dd7ab270990c150b901c9000f029601820100150601050801070100051d01030319c3f7a6fb010acfc84ab103030f000c01d90103033c9cb5c1af24e1bbb7cb3bb699c28323fb9fb89f39e9e1c3ab22aee7b9c73983c5c3ff21c8cbba9b15eb8eb5a943fae6c9c51584f2b5fd4394caca9913b8bab7a541c892cbc112d29eb7f940e1f6cc950ed392bb9d3ce2eacfb90decf6bbf13bfcced08d0ca0bebd993ab096d1b50bbaa2bded39c9fad2892decbdcd9716b1c3c3b32d86a1cdeb15cba7c4872bb9e9cf9313feefc5af2ad3cdcfe71398d3c68307bb96c19135caeed5ad06d4fac1e534e4d2d681298795d18f11cc9bc7ab05eedec2b9270ad6eb49dc0302008901cf003b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block12 (.cons rankNinePacked7V6component_98Block15 (.cons rankNinePacked7V6component_98Block18 (.nil))))
      21 791 0x30301ecef4999008209001002a9017e9a9b97f302c1f5acb99f01efeca4d7f703b3c7b5f9a303d390b7d7ff01bdac9ed5ab6ba396f48302aefea895af01a48c9bd48502e7e7acf5b10295dea5948903d9b9b6b5b51fc38df09101e39e9f91bd01919597b09502d4f0a8d1c101eff09ccca903b3cbadedd502e1c2a68cad4bde8d89d96ba78ee8b502af82a089e101dcf998a8b903a0d4a9c9e50295e29d88bb03d9bdaea9e70387b4a6c8bf71d08dc5eb0191998fa4c702d4f4a0c5f30282eb98e4cb03c6c6aa85f702bbd49dc4cd25f084c1f903ada6a784d10197c28e81fd0cd081c0d301d0ab92e1ff45b986a0d52704d2f459b701e7000e02a6012302c0011102860101d3c3bb8ce75694c096e302d1aaacf4db01d3fbb1fed75784adfac303cfc995cebf01d4eb9fe2b757bca4ecb318e4e7b1b10391a9cf85ad0196cbd999a5199cdea3a1039299bce98d0294eac1f3891a8ccc87810392d1b3dafd01999ba2c4c51beca7cec102978294acb90199d399b6b51cdc95b2a10395a0fd869d019ac3879a951d948ca49103d4b0b1b38f02d781b6bd8b5ca3c0d18303d4e8a8a4ff02d7f1a4a0eb01dac2a9aae703d5d89688df02d8a99b92db0299d1ddd7d9019ca2e2e1d50397b8cfbfcd029a89d4c9c901dbb2978ec75e839c98c31fabdeddc12706c6f656ed030200890001e900090601061a010a0a010910018203030704000528010701001401010f028d0103030303060009e191bbab9120bdea93a3f54df79bc395bd11b4eae9a3a12fe59cef949546c1f5c78cf920dc9dc593c137b8f69d8ca51997ddf093972ff4b6c88bfb0a8edec692c320ebb79e8ba73f9be9a3fc9b02d9b8ca89ff3092e9f9fbc746efc2d1f4ab3884f6d9e3a34ee1cfb1dc8728fbf7afe2cf3fd8d087dbb30ae9f8dbe1a721c6d1b3da8b4f8082e3cbd312bdd289d9b747bbc38ecba90af992b4d98d38b2c3e4cad54f8f9cbcc3b91aa0c590c9ad30fd9de8c2910b97c5e6c8d921f49ebec1bd03d38691c8af1aafdee9c19347e99099b2db0ba6dfbfc0bf40a4d0c4b2b103e29feac09538e090efb2872710fc05c703e70302008903030601fe000e0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,false⟩,⟨193,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 696 0x601e80147fcde90e90107f2ff3ea303030d000801d1013f95f69bc34ccfbaafaf4b81eb870e84c5fef351a49ae28f5edddef5fb12d9a6b1d32092eac5bf5aabad85b56db0ada11be0b8d4f92999fce8e505c290e08112fbd4f3ed2deedd9bc53ba8a1afb129ded9ed9937989e8185528ba6a8dd5fc4eabcc93becfeb3e549a6c2c7d16499caefa90adbce979544f490d78b52add4eaf706a99ca6cf13e2e0babb5782b59dd764bbf9b1c318b7c0ed9b25f18581876089c7c0fd06cbcae8e921bed390c12ef897a4ad029998f8a30fd2dd8c8f49eb9fcc852707c3923dc203020089000001cd000603b2014df59b9d0106d6b33c8b03030089058bd2b2ad7cb0a7d88158f8e3c7a9479d81befd77d2cec3a165f6ecbaf542bfa8aa9d30e3c6a1f127f5d59ddb1699f395af7be2e6b2d76a8784aaab11bc9a80cf0188e0efa6a365a9ab95cb53cdc98d9f6dc9daf4b75bedf8ec8b38b6b4dbb326dad2d38757909fd7ab45b4bdceff21fcf9bea710a197b5fb07b3a6b1e57ed7fbd7b95ba0b7c6e149c4d5beb579faa2c2d9689ec0baad44e6fca9d5338b9aa1a92a9da99d9318c1c794e77e8abab28f6caed8a9e363c0e7a5cd51e5859da148f794998b2706b0f53b8a030200890186d5ebd39378d1b4fdbf5cc8c7d2974ec490fcc308adffd09f0184ec90fecb68e3a3d3a35adeecfdcf53dcd1d2e545d89afd9129cfadd1e91bcaf6fc955ff7add3f151f2f6fe9d35ea89d2f527e5d2fda178ace5d6896aa8af80b54e9fc1d58d409b8affb90184c7c1d79576c38b81c15aba9dd6994cb5e780c545b3cbd5db37af9580871ba6a7d4df0da1f0ff8b51cea7d6e743c9f1819327c183d5eb19bccd809712bab1d5ad04b5faffd972efd5d8b164eb9f82dd5de983d7f34fe4cd829f48e2b1d7b5270699b93ae10302008903ac000b1201e2058e008205000b010103058a04f9008203030900550101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block21 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨193,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block20 (.nil))
      37 525 0x801dd01000003030d93aa93f73cded3deb304b2fad3ab33fea49de73ed3b1e29322bdc59ccf35f382a1c719dd95dc8331c2eac1a115acfdfbdd28e2bb80d50ccccebb9117a1dbffbd46ed85c9f90ec1acbef13e8cd689ad2ec0d58bf512aae8c6b125e0a5cba909cab985e5149fc6ca9143eaf094cd0bbf9789c53b8ac0d481078effa99f36daa8f3db4a8fe5f8d32df9f9b38f38cf86f7bb1cb99ab1f72feed7b6ef13d8eaf1ab2bbebfd6c90fa8d3918522de9095fd06c8a3d0b91eadf8b5d702988bf09319fde0d5b1270ac8cb47de01cd000a01ef010910010602b2018203030704000701d901030337d7b489bd38a8c2e3d139cae097f93a9beef28d3db1b8b4f13e82c78f853fa4e4c3ad3ff5f39dc117a2cdc9cb17f3dca3df1995f9d88719e788b29b1cfcd1f4ff1dcde0cf931eeffe83bb1fc18cddcf28b0dacbe72981e9a5fb2aa486daa32af595b4b72e8adef79b2edbedd1af2ffe8b85d730cf99dfeb07fbf48bf508cd82e68909efa09ab10ac0aef4c50dd5f8b7a90ea78791bd0fc9a4c5e5109ab39ff939bee7ce833a8ff6a8973bb293dcbf3c83a2b6d313affce2dd14818bbcf13da5bfeafb270adec944fc030201cd000652010303030307003480a297010adbb143fa1000063a0103033582b393010ab4a642fd030300891000090101032de0fec70108fbbd40a4030300890303219fee910108de873fef030300891f00470101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block22 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨193,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block21 (.nil))
      34 350 0x90a011002b4010c028901c3fec494d10107d7c253bd0b000602880103a0eda88df56e8de8a9e933e0fafad102ac93cdafc503afecc586897d8d85a1fd42e097f2e502bb92eaa7d901a1e38ab5d3039a95dceac702dfe8efbbaf2d89afd7a301b0e2a7ade703a994f9e2db02eee88cb3c33c88cccfb701cee0e19e8f03c793b3d383038ce6c6a3eb5a8786bfdf01dddffe96a303d692d0cb97039be5e39bff6986a3b7f303fae8d5deed01c88995fae1018ddca8cbc903868efb80bd0489e7f2d78101d788b2f2f5019cdbc5c3dd03958e97f8d101fbdeb886cb03f4918abbbf03b9e49d8ca7018784dda89b0498e78fcf9501e687cfeb894cd7eff9832707ff9152c9030201e9000e1b0101daa7baad0108afe751d8030300890f00075d01820100090601153a012fc5b3dd010a83c94bc4030300890e000629013191de8f010a87f04aee0303008900000011000d060103030303070500400101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block23 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,true⟩,⟨163,1,true⟩],613,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 112 0x3030da2078906000612010c990782008203030b9d06f60c00081a0106140109a306db0082030308f306d10c00081601088a06c30400060a0107c206b7008203030800051201fa06a70300051201ec06a4030006120106c9069d0082030306bd069900820303030312005b0101000100
      (by decide) ⟨306, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block24 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨157,1,false⟩,⟨163,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block23 (.nil))
      44 322 0x30303032ff1e0a2bd50f5909ad133b980daf954bcb0d38d3ac7c1cbf15bcaf1c4853e8ee284ad5f9291fcc11090fac8cb3194aac0df13d89b818734dbcaf99b1ae6dbf1ff3bea8bea931eadfcaabb3fb1aca2cf30929ec4e75195cebcfb33d9befda354dceef5b73ae7ffee9b5bebafe6af3eafa0a6d75fb2d09eeb10b1b8eaf531b4e8e38913f8d9a3b134fc899bc51b879a94a93c8aca8cbd1ecebacce53fd1eac4f95093c2c18311d483899753dae2f9bf159ba3c1d325dcfbbddd46e0abb5f157a283b1fb2708888d45bf03020089000000000303030327a5f3c30109ad8943e101e3000610013fd2a0f70108f4b44209000b35014c95fbff0107f3d341b10a0006210156a3a6e1b90107c7a240a503030089000039fc96870107abbd3ff81b000c160142fe92b50106cd8f3ea0030300890e00090101030100550101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block25 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block24 (.nil))
      39 720 0x506010f03ff0100000303048ce30d080005120106f99c0dba00820303059da50cfe0082030304d6ac0cd917000503b701a6fe0ca5008218abf894df0780bfa8bb39afc9ebf3288490ffcf26b0f0fe9b1585b891f747b4c2d5af368989e98b02f0afa4f946caf2d4d523f480fc8d12c8c88fe910f5a88eb554cfebbe9131f8f9e5c920cdc0f9a52cff99e1ad1bd3e0f5894e82ebb8c13cd7b2cc9d3b8492cae929d8d9dec50781e885fd4adcabb5d917c3d0f1c706989885a338c7a2c8db279be9dcb725c8c9db83149d90eedf46cc9bb29735a0e2c5f302888881e145e2cbb1bd238bd9d8f511e0a0ecd133cdc2c4bf22a289d89b448fabb0892707b8ba4b86030201d1000c01f3012ae19983cb19efb993d74cbfeec9ef3bce8ed9fb3bc9a4c0b72ad7c4d0c308f484f0db4cb69a96e719e3afd3ed08f1cfe3f93bc2859a912ad0a5aa9d2acbbb90d919d9dba0e54caa90d6fd3bb8b0e7894c9bd28ab13ba9f29abd19c6b2bad508d4d2cae108cfe8b19d4c91fdd7a92aaebdf7c119bcde87cd3b9de8dad32aac88eadf08c8c98af74c8adeb1834c85f497bf3b9494a7cb19b0d4c7e308bef4d7ef2a9fffaaf519ae9fbb814bfed4f1993b8cf581a508ba8abeab4bfc9fe4b719a9b5a1bd2707cdaf49f801c9000d01ff01820303070029cfa5910107e3bc48f0030300890014000b060107000200070101031cfcf3bcbb13fa81d88701f49e8f9f57968e90eb2a87d59ae72184e3b6b30efeffedcb05fc8e899730cd8689fd27ca94a5c915c4b0dce10cc1bef8ad3dd7e7e8a934d4f683f522cf92bb8d19cca0d6d957edaba5814eeab9c0cd3ce4d5f7e533e1e493b106d3ab9dad5bf59b9ef949efb7d69140ecc5f1dd0d98dc8cc30495eaa88f50b4e8c5a747b1f6e0f31aa3bdeaef11a0cc86bb5dbfcaa3d354bcd8bf9f20e8eeda8517e5fcf5d105e099ace95b8289aeb527ae9fc99b1eabade4e748fca5e5cd270887ef45f90302008901ce004b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block26 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block19 (.cons rankNinePacked7V6component_98Block22 (.nil)))
      25 741 0x1cd98c9a789019cb2eea9ed3ae7b8afb50a81ddb29936ebd8f4ed0685fdf7d101c5a18ab1f90194bbafb4dd028cbbe390bf01dbd68893a37a8ad298eb49a4f79bcf768ef2dea345a997e1870284c4a49baf01d3dec99e936a9bd4aecb39b5f9b1af01f8d185ebd701c7ebaaeebb01f4d5a6b18f01c3efcbb3f362a495b9bb31bebabc9f01a9beee988178d9939ae5178ddda0ad02878ec4d7f11391fde5e5028392e59da901a1c7afa2f170e1d4a5d501e8e28881b701b7fcad849b56b0f789e325cb9c8cc7019dcbcfe8a96ce5f4eb8d01e4e6a8c6ef27368308d804d601de000801e20145bf9088d101a0fdfaccb5228db2c4dd7dcc9d88c102919894cc9536e8e280d901ede6b788a113b784bce54196b9ded7019cd5a4a2bb1de4dc9ae379a3c6dec7028cefbea29b32c08bd6df01e9bde0dea70f8eae92eb38c58d8ae3019483f7cec71593afc6ef70d29a8ad302849e91cea729eedf82eb01e0ecb48ab306bd81bef7349cb6e0e9018fdba1a4cd10ead99cf56ca9c3e0d901fff5bba4ad25c688d8f101dcc3dde0b90294ab94fd2ff3e0b6ef018bb2cafad30cc282f2fb6880edb6df0195e0a2d8d101f19f8d9cb5029efec2bea727308e089f04c80302008901de000f06010702b101080f0102d1e9328c0082070005028101820303070002a5fea983a50293fec1d1d901effef2eec101ddff8bbcf501848086c4f972809f93ad4e80d0b0953c80e8fec90298d3bcaea30286d3d4fcd701e2d48699bf01d0d49ee7f376d599eff764d5b2beab40d5e3db932ed5fca9c701fdfde3849f01ebfdfbd2d301c7feacefbb01b5fec5bdef5bffc0c5f349ffd994a726808ab18f1480a2ffc301f0d2f6af9d01ded38efdd101bad3c09ab901a8d3d8e8ed4ed4d3f0f13cd4ecbfa518d59ddc8d06d5b6aac101e3a889da9b01d1a8a2a8cf01ada8d3c5b7019ba8ec93eb02f7fbbfc3c502e5fbd891f977a99db0d32703c4be5ae8030200890001ea000c06010520010700000300191e0103030303060500180101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block27 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨131,2,true⟩],309,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 1989 0x30333ccad90f0952284a7bfa7893697a494a5f124cf9ec2dce5048a8aa380a929e58cc9c89d06d581a6b6852cb083ccfdf923cc80e499b31283fb92d0a72696f7e7cf8f14cef29686832bace5eebac719e4e09cf1bb2df7dcf1f0a31cafd7a0a79703cba88aebef29a6aab1b3e306969f8ea1cb2bf1a1b4e9bf0bac8d958d8331878fbbd4f70df78498c2df33d286bf8ad32aee83d6a68d19a5fe84dd812db8fad9dbe91bf0f58892dd32cee8e0c7a12186e38efe953599dfe3fcfd23d1da92b3f11aedd7a9cfab09a5d1d8869f1db8cead85870bf0c8dbbbfb038cc5f2d7b528e7c8999fa92083c5b0bae3270cff05e604ae01f3000603ec0131bee4dff9e71db3e694a3e32fd6badfb5db1bcbbc93dfd72c85e6deadc317fae892d7bf2a9dbcdde9b71692be9293b30c8cfeeca8b132bad28390ad0aa4d4ebe4a530d2a882cca106d480eadc8d2d81d481c48904ebd6ea98812b99aa80fffd369ad6ca81c5228fd7feabc134b2acc9bdb920a7adfde7b530e1d8c8b5a11cd6d9fcdf9d2ef9aec7f1951aeeaffc9b9110e8f0d6b08f3796c3ed988b0f80c6d5ec8335ae99ecd3ff0baff2d4e3eb31ddc5ebcbe709c7c8d49fdf2ff59beb87db25efdcc59cd911e4ddf9c6d52487b2c4d8cd0ffcb3f982c905f6f4d397c72ca4c7e9ffc3229f88c494c1270b8305bb04a403020089138af3cab89d259788ece8b10defc980fbd91ffbdea3abed03b8f3ee82d115c58990b2e539ddb3d5938d10a9dec6f6a1378fdeb0b4eb0ddc89a297ff31f4b3e6f8a708c0ded8dbbb27bdded3ff9f39c9f3f6afb322a2b48ac2db34aec9acf2ef0899df9b94871aa5f4bdc49b02feb4d1d7c3158ac9f487d73487c9efabbb0ad3f4e18ecf2eec9fa5eef705b8ca97d28b2c9eca8190d502eaf4f2f3e927839fb7d491398fb4da84a51ccccaa4db892ed8dfc78b9d17b19fdb9ec529bdb4fdced914e3cab6c0a326efdfd8f0b70fc89fed83df21d4b58fb3f30cfacac8a5bd1f86dfead5d10aacf5a3c79b270aba05ab04a103e6000c01fd0134e7e7eaa5a30896cccea48f30bbe184d1e703eac5e8d0d327e3d3b9aaef3bf69dd4c1db23b7ccd3d7b337ca96eeee9f21a1c9a0edd535b493bc84c11cf5c2bb9a9931888cd6b185149db4eff3a128afff8b8a8d0ff1ae8a9fe52483f8a5b6d13af8f1c596b90ea7d6a995a536cceadfc2fd09fbcfc3c1e92df4dd949c8501a3c1f89af129c8d6aec8c93ddba0c9dfb527b2d2fbdeeb3bc59d96f5d72386cc968baf379996b1a29b1aaebecae4b72ec188e5fba31682b7e590fb2a958280a7e713ecb4b2a79d27fefecdbe890fc0adccd3e123d2f7e7eacd0daaaa99ea8321bcf4b580ef0b94a6e780a527089d04f7049101f1000c05ea013082eadd89a132f7bcdcacc538e0e0daf38d3bd5b2da96b10494ec98e3e50789be9887890cf2e296cdd10fe7b495f0f534a5cdb4b487379a9fb3d7ab3d83c3b29df33ff895b1c19708b7cef08ecb0baca0efb1ef1195c4edf8b7148a96ed9bdb3ceb92e389d33fdfe4e2acf745c988e0f3bf02b5faa2b3e310fd949ee49713f1e69e87bb19db8a9cce831ccfdc9bf1a7418df5bab4b94482c7b9d7dd03e48afabba506d8dcf9dec9159ff6f68efd1894c8f5b2a11dfdecf3f8e920f2bef39c8d45b0d891df9f029dc9d39fc30886edd1e68b0afbbfd189af2fb9d8efccc132aeaaeeefe510e4e3cfcff72706c704c9048401f1000601f6010cfbc0daf8b52fa4c2d3d9a92be0b4eb9a9105f3a589fa8521948bb1dcc943bd8daabdbd3ff8ffc1fea51a8befe0de990795a7f08e9329bea9e8ef8725fa9c80afef0d8c9f8fe31badf2c6f2a73dd6f4bfd39b3a92e6d7948314a5d6f5f3f743df87f4bacf1df1f8939ac31aadeaaadbab3cd6eca3bc9f0fe1c0f19de3328ac2e9fed72ec6b581bfbf08d9a5a09fb33df8ef89d0ad188bdfa8b0a114c7d1bff18936f0d3b8d1fd09fba886b3c12ca4a9ff94b528e09c96d59d02f38cb5b5913892d69ee68b12a5c6bdc5ff0ee1b8d586e7318abacde7db1e93f2dd97d540bcf4d5f8c92dc6ace5a8c32705f504b403ff01f0000601f70126beb2c09ae904dcf7d5bfad0bbec4f6a7b53481cd81eaf91fe3acd8dfcd48a6b4e4a39104e3bf8eec992da6c79aafdd1cb5e9e581ff44f8f1f0c5c301b5fc9b8ecb29f984a6d28f15dae3fdc6e33e9dec898aa744ffb9a9f2af239dfebf96f308a4d8aed0ab30e7e0ba93ef37c9addafbf715e7f2f0a0bb01c9d2c7958f2a8cdad2d8d330eea7f3c0db0f8ced88e59f48c0d2c9d6c126df97defb852dc0e4ffe38d0bdfaa9587d141e5cce29ba5208491f7bfe926e5df98a7f10584a4adccb53eb889eebdd71cd6cf83e29b23b89ca4caa301d6e1b9eee73b8ac6fae08919a98c9084cd08b8aedad6ef2705b704a403fa0302008901f5000901010343c38ca7ccc50cbfbce28cf93fd7caecffe108d3fba7c0953880c7f7e6997cf8b2a6cd349586bd99b54de18dc2d2e9329fa5dff3834bebace5acb72eb3e4a5a69f47ffebaadfd326dce1b08cd740a8e8b5c68b22f19ff5bff33cbda6faf9a70fd7d8d0bfff29a3dfd5f9b30bec9795f39b25b89e9baccf049594a0d9d31de19ba6938729d2e68cef19f5d9ebc6a34f83c8d3dfbd17fff98e9ff14b98879992d91494b7d3d38d43c184a3f9910cbdb4deb9c53fd5c2e9acad08d1f3a3ece13ddfe28c85fb06dc92c6c6af39f4a0d1b99702f0d18bf9cb37febff492e57af0aed3993688df96ecb32704b003fd03ec0302008901f3005b0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block28 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨131,2,true⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block27 (.nil))
      46 1907 0x19d8894c6af0194d5f0c5cb0183f1a8c4837bbf84c39f51c3d0bfab4991acbec738ace4bcff2ffac0bc9b2be1aebbe923af8abb8512cac2b9bd0a989eb8d90198febbc9a50190cc97c8c17fe7cfc6f977b5abc69501f5b3bb9d01b2a4e0cef901a1c098cdb101998df4cccd6f92c0c8d966e09cc7f555fbd4c6ad4dc9b0c5c949b09ec59740fdfac4b33099b2c2eb27e78ec28701b6cdabd2d301ae9b87d1ef019db6bfd0a70195849bcfc30190eb89cf910188b8e5cead77d49dcce56fa1f9cc816b88e7cbcf62d6c3caeb5ebdb1cab9275ad20b8805b601d8000e07a90101a98fc2d7ad68cc818c8101c28ce2cdc90181c9a1829d19bfbde1e101b3c3e0eed532bcddd7fd01ccc180e4f101ac9f9fff9b6bdbdeb3ef01c59cbff5b70184d8feaa8b1ccf9b89cf01b6d3be96c335ccbaffeb01cfd0de8cdf01b2bedacef771fb9983cb01cbbbfac593018af8b8f9e722eed5d9ab01bcf2f8e69f3bebf5cfc701d5f098dcbb01b5ceb7f6e5758af6abb901cecbd7ed81018e8896a1d525feb3819901c082d68e8d3efbd2f7b501d8fff684a901b8de959ed3789ad3d3a701d1dbb594ef019197f3c9c370f692e3ed30b2d198c11090f0b2eb2738b509ae059001e1000603c2012ee4e7a8eb54abf4cdf7019fba8f988f01c5819cbd9b019fbbdcddd701c582ea82e32ee882b3fb54af8fd9876792d6abcd018cd9e3d0d901d7e7fe9af11c8689a6fd01d7e9cbe0b91c87d6ecc56795f1b6dd018cdcfedbe901d7eeb4b1911c8cbfbd9d679ada87b5018ce1e7acc1679ca7ccfd018ce3b4f28901d7f1cfbca11c8fdac8ad2ef3a19af354baaebfff019fc8c98a9701c58fd6afa3019fca96cfdf01c591a3f4eb2ef6bca68354bdc9cb8f67a1909dd5018ce89dc2e101d7f6b88cf91c94c399852ef889ebcb54bf9790d767a2dde39d272dcb08f405890302008912dde4ecbf4dcab5f0db01c3a3d7f9930fa4ebe2ef46d8c3ddbb0181c594e1d708b2f9cfcf439fcad3eb01d88bd1e399248ce5ccf50199e687d5ad01d4d2d8d9c91d9af3b9d55887c4bdf101cde0e6c6a919e1fab085018590b19bcd01bffd829fe946eae78de10181d7b891fd01b98b908cc9058ca3f6a57ae5c5fedd01b5d29782f95bd2e0f7e70196bfb1fc831dad96e9fb5899e7ee97018fcdbfe8e301caba90ecff51a7f5daf7018c94c6df93329590d4816d81e1d89d01e2db83e0d52edc97cab101c3c89ed9df0fc9b2c3bb01a4b5b9d2e92727fb08b504fd03bc000801f80153f9e0ada919e1d1e89eed23bed2c5c2f5148dfb9af5b91897a5aaf08d08e6ce80a2d112c3ceddc6d90392f7b2f99d23f8fb9091bf14c8a3e5c4831ea5a4c2e88b0ef4cd989acf12fdf7a895a303cd9ffdc7e70daaa0daebef26b7f8e2ddb319c69f8adbeb0a95c7e08eaf13f2c8bdb2b704c1f192e4fb08cb9ba2dfcf21d8f3aad19302f7c4d5b69b1c859cdda7df14acf188818104fc99ddb3c50ed99abad7cd27e6f2c2c99103b1eda084e51cbfc5a7f6a9269cc6859ab116ebeedaccf50f93c385a69728a19b8d97db09bfecb7fce322cdc4bfeea71af598eac7c90bc4c1bffa8d03ec95ead3af2721bc07f304ec0302008901f4000d01010324abacbcef8314b6cfefc4ef24bdf2aa98c714c995dceeb324e2fe84ebcf14eea1b7c1bb24f5c3f295931580e7a4eaff24fee6e8e9f5158a8a9bbfe12591acd693b9159cd088e9a525b6b8b0e6c115c1dbe3bcad25c8fe9e908515d4a1d0e5f126a5dbc0dfd916b0fef3b5c526b8a1ae899d16c3c4e0df8926ddad88dca516e8d0bbb29126eff2f685e916fb96a8dbd526f995ecdacb1784b99fb0b7278bdbda848f1796ff8cd9fb27b0e7b4d79717bc8ae7ad8327c3ada280db17ced0d4d6c727ccd098d5bd17d7f3cbaba927df9685ff8117eab9b8d4ed27e8b8fcd3e317f3dcafa9cf27f1dbf3a8c527149e06d504ca0302008927e2c6d2a3b904dcf8bcc2bd20c1c4d7eec52eb3eae5c4c911ffc0e384dd1ff1e6f0dae10adebee8cfe918d0e4f6a5ed078dfdebb5af1580a3f98bb330e4f094b7bb0ddfa1fed6bf22a2ec9fcdd3309592ada3d71b81eaa598df28f490b2eee327d4d4e4c79b04cf86cee69f20b3d2ea92a72ea5f8f7e8ab11f1cef5a8bf1fe3f582fec30ad0ccfaf3cb18c2f388c9cf07808bfdd99114f2b28baf9530d6fea6db9d0dd1b090faa12294fab1f1b53087a0bfc7b91af3f8b7bcc128e69ec592c517a3b7baa2872595ddc7f88b1082b5bfed931df4dbcdc3970cb1f4c2d2d91aa49ad0a8dd08e1b3c5b89f2713b006c504c603e7000601f601059cb592e3d728c8f9ef8f930ba3e9c4da8b2ed0aea185c717b2d2a8c6f308e08a93acaf1dba86dabda70ee7bec5a2e307be9abad5c12aeadf9780fd0dc5ceeccbf530f293c8f7b119d4b7d0b8dd0b81efbb9e991fdbec82af911189a3ed94cd0c81e58ab9952faea9e6e4d1128999bcafc903b6d1a795851e9882a09cb10fc5ba8b81ed249fb6d292e515cceebcf8a10ea3cab2aaff31d08f8ed6bb14aafee4a1b305d8b6cf86ef20b9e7c88e9b11e79fb2f3d726c19bfa84cf17eed3e4ea8b10c5afda9ce901f2e7c582a516cce48c939d07fa9bf6f8d950f7ecabb723fdbcc8d6f31cd498be89d12710e206ab04c1030200890303030301f800590101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block29 (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],133,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons rankNinePacked7V6component_98Block26 (.cons rankNinePacked7V6component_98Block25 (.nil))))
      38 559 0x11060105430105010005010105090187a15b950400050901a3a35aea0082030301f1f942d70d00050901a29036dc0082030302ba8232a700820f000503ff018201001506010703de010488e0bbb299029fcea2b09d02fde3f090a50194d1d78ea967ead9ccbd03af92c0aec1048da88e8ec902a495f58ccd03c7e9e8bdcf01ded7cfbbd302bced9d9bdb53db8499df26f486d7f302ee9bedb9f703ccb1bb99ff01e39fa2988302c5fcc2d4bb5ceaa9d2bf01bafff7b2c70482a7de94cb03d5c0e0d2df01ecaec7d0e302cac495b0eb61b1fcaeef028585efdff11bf3d6ddf57a89a4bdfd03c1b18ba0810394ca8dde9501abb7f4dc990289cdc2bca120bba9baa501c48f9ceba7048bb783cdab3992d1c9b30380bab8abb704a48eabdcb902bafc92dabd03ded0868bbf2705c38b529801e7000701eb018daea5e8e302a5aaabb7cf55a2b6d5a704a7e8f89a931fd594a4af03f29bd5e99b02a293e186f301ba8fe6d5df03a3b387b89502bbaf8d87816ba798a4d903a39df3c535d9f5f3e10488a0b7b8cd02b898c2d6a501d094c8a59103cfbccad6f902e7b8d0a5e50197b0dbc3bd2face192a961e3b992c504b4a9fad7b102e4a285f58901fc9e8bc3f503e5c1aca6ab02fdbdb1f59701adb5bd92ef45b1c2e1db77e89ae1f70fe4a0b0e302faa6e7c4bb0292a2ed93a703fbc68df5dd0393c293c4c901c3ba9ee2a15bb6a4b18d02c4d9c593c301dcd5cae2af03c5f8ebc4e52705e1f951ba030200890000030303030701ef00480101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block30 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩],411,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 956 0x801010503d401f9b99cc7d701f7e2e99d9301f4b682c88b01f2dfcf9dc701eaafcec8f301e8d99b9eaf01e5acb4c9a701e3d6819ee301e2eae7c9c101e194b49efd01dde7cdc9f501dc919a9fb101d3e199cadd01d28ae6a09901ceddffcb9101cd87cca0cd01b5cdfdcd9501b3f7caa2d101b0cae3cdc901aef4b0a38501a6c4afceb101a4edfca3ed01a1c195cee5019feae2a4a1019effc8ceff019da995a4bb0199fcaecfb30198a5fba4ef018ff5fad09b018e9fc7a5d7018af2e0d0cf01899cada68b0188b193d0e90186dae0a6a50183adf9d19d0181d7c6a6d90180ecacd1b77f95f9a6f37eaadfd1d127058aa630b201ed000601de0101c2e2d8c08101cd8d93bba501e1e289b1ed01ec8cc4ad9120d0a1a5c52afadca0e93fcfd297b149fa8d92d501ced7cfc8a701d9828ac3cb01edd780ba9301f881bbb5b72cc598adeb36efd3a98f4bc4c99fd755ef849afb01e6c1bdd8f301f0ebf8d49706b0a4dadf10dadfd68344af86beb74ed9c1b9db63aeb7b0a36dd8f2abc701f2b6b4e19901fce0efdcbd12a59be3851ccfd6dea950a3fdc6dd5aceb8c2816fa3aeb8c979cde9b3ed01feababe9bf09c59cf4e31e9a92ebab28c4cde6cf01ada2909ca101b7cccb97c53d99c3dd972704f9d0308a01d8000603f9010303019ef9e38fd92edeab8fdd5ad19687e501f6dfb8ffe901dea9d6effd6e8e9ef081019a8189e88929e5d1e88d77ece3a48f07d1aba49333c4969c9b01cfd2b9949f01b79cd784b347819f84b772f489fcbf02d8d1fcc329d2e3ccfb01c5e186c4ff01f1d3f1bd870181b8b9bd8b6982d7ad9f028590faa5a324da8aa5ab01c0e8ad9daf02c5e3e1b1019ed486d9b501cac6f1d1bd5aabb9d1c141f5d7c1d501de83fab9d90289f6e5b1e10199dbadb1e501e7e2beede777c786edeb01a3b9f1e5f3339eb9e5f70181a5cba1f9118a93a1fd5f91a4ddff2704bcfa2ef003020089000001e4002602a3010b01010351a1f6cdfd01a1e9b3b4912e85f3f0b97ecdb0d6cd01fcc0a7c5b13895ab9bc501d9a4a4e7ed14f9a8be8101c7d6a3b98b03aba78f9f01a4baa0dbc701f581ddc1db5e829ba0bf01aec9d886d33ae698c2fb018badd5a98f019fccc3ffa701f09480e5bb7cb0c1a1e301ccf7fe87f735f8bbe6db0186bff8ccef12dcb9899763a3f5efab018eb7dab551d5f4c0c901f2e4ee8cf12eb9f1e38501acace8d1e901fcf4a5b7fd018990e5f4a501d9d8a2dab977c2e4c5c301c88aa1abd754a6e1e7ff01a4ee9ece9342d8e0b99d0193a09d9fb1318adf8abb2704c7db2e920302008901e2000c0e01030303030400250101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block31 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨397,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 1362 0x30330e6cdd3ef7395c3c68b23a4b8e4c365d3aed6df08a08f85eb4acf84f88701cfacf0dcbf3d8cf088db01c8cbe6a4e936abe5d18501bb89d1b5bd28e9d0e1d901a085a7d6e50de5a783810192c392e7b9239293d54ef8aabadd0191a7a0acf941b695cbb10183e58bbdcd26b1ebecd968e0e1def518efd6fdad5b9eccefc9128eccc5d754bdc2b7f304ccb7d6ab46fbadc8c701be9784bdd32bf783e9ef01b0d4efcea71eb4eefac301a9f3e596d117d3e4c2ed019cb1d0a7a50a91cfd3c10195d0c5efcf03b0c59beb018eefbbb7f92706cfe434d701d7000601df013c98e9d9cb2293f4ffd701c8f5c6c5ef01aef0d1ebfb2cd88aaab712d395d0c301b9b4e796db019faff2bce70192adb88fed78a8c3b5f9449eda82912a99e5a89d0182ecd8e0d968e7e486e534ddfad2fd1ad985f98963eb9a82b149e6a5a8bd15dcbbf4d501d6c38294e154aabad39d3aa5c5f9a9069bdcc5c101c782a2e5cd01b9ffe8b8d3019ffaf3dedf6bf18aaaf751ec95d18301aabf8989bf0190ba94afcb5cb0aafbe342abb6a1ef35a8fbf4f51ba4879b8101c285d8e19901a880e487a5019afea9daab0180f9b580b773f6fad3bd2706a0d833f60302008901dd00090101030bd2bcfb9f01a2ecc0bcfb01e3dfbfaab3018db8bad68f01b8f7b3dcdb62d0af88b701a3c3adf5ef4d9ca9a1cb0198e9ab82b942c2a6ae950183b5a59bcd2d8ea0c7a958cd99cdf502a694f9d1439993e78901dab397a8e501c5d5fefaed6faefaa6c901b0a1f9948159faf4bfdd0185b9edc6a92f92e8f2857085e7dfbd19dee38b9965abe4ec870f84e097e34ff7df859b01e791e2c6f7258fd3b7c301bca9d6f99f0fdbcdd0d701a6f5d192b30581cadda1019c9bce9efd01dd8ecd8cb50186e7c8b89101d2b4ca98ff7c8dc5c4db01c7dac7a5c92705b1ce31eb01dd000601dd0101d3efd7ccf901cabcdcd1fd01b7d6e6dc8501aea3ebe1897fa584fa9d75f289ffa1638c9489a959d9998ead54ffdbd0ef4bcce0d5f338e6eadffb2fb3efe4ff3588fe9301e7d1b8b39701d4ebc2bd9f01cbb8c7c2a347ef8e88db3ebc938ddf2bd69d97e722a3a29ceb01e3f3e5e5ff01dac0eaeb8301c7daf4f58b01bea7f9fa8f01b9cebcbcd101b09bc1c1d5019db5cbcbdd019482d0d0e16583e9e9f55bd0eeeef948eaf8f9813fb7fdfe853adec0c0c731abc5c5cb1ec5cfcfd31592d4d4d710b997979907869c9c9d02acdededf27059ff731c101d7000601e601030301bcf8d5df9101af9da3f2f50193e6c09abd01868b8eaea141c295919533e6e3a4f918afffccc10ad4cde0a50182ab8eb69774cfdcc9fb5998f8f1c34bbdc785a706f4cde89b01f6a1cf93ff01daeaebbbc701cd8fb9cfab0d8fffe4a301fcbd81908701e1869db7cf01d3aaebcbb3018ee1f2aea7018186c0c28b65cfdce9d357f4aafdb701cfcaebd3a901c1efb9e78d01a6b8d68ed50198dda4a2b95494ab85ad46b8f999912b8295c0d91da6e3d4bd0194fda4aaaf0187a1f2be936beb8ee5db5e8fdcf9bf01d5e69dcfb101c88aebe39542d8f9a1872704dfcc30a30302008903032da984c98d01b0c68dd7e101b3dba8a98933d3b9ebdd01bd9af89d813d9389dfd540a8a4b0fd01c3c5adbfd101eefabafb01858c83c9cf0188a19e9af70899afddcb0191e0ee8eef11d8ffd1c314ee9aa2eb01988ba3b1bf01ae9fddead72e97efadab31ad89fed301b4ca938da73aecd9f2cb01be89e3819f01c19efdd2c741978f959b0182e5d3dcc502dde59f9905f2fff0c101899088ff950fb2cfe4b90192cfd8f38d0195e4f3c4b515dd85878957abc9ceb301dac8d2dd8701ddddedaeaf5dd5fef183019fa4c3b8ad1f9cd4fb8160eb99c2ab2704c2ea2fd80302008903c6003d0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block32 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨367,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 1577 0x805a2014bf2a19e997ecee9f09d259cf484a557f9bcd6a90196dda0e0bd0acee2a2c17087f3c6c901a2e4bc98cd01bc92e0c1cf3084a283d30195bdb3a7db09aef4e9df4892d8f3f37aefa1c5f721bdabd9ff5499f4ac831efdd0e8bb51da99babf01b793aadec72b84eca0cb69e8d0aadf019cc598fce34393a390eb75efebe2ef018f9e908bf1038fd1cdf568c8e2f1fd019ba5abc4811b9e88be954dfad1909901b3b3e2b4a127a5a3f6a540d3c89fa773b090f1ab19fe9b85b34cdae3d7b766898880b90198e5d0d2bd01b293f4fbbf2707db9c37ce01d4000601df017bf1e7fa8d01809abf84e10188ebed9a89018d94c4a4dd01a2dff7da8101a788cee4d501afd9fcf9fd01b482d484d153f19cb1fb5899f3bccf60eba1d1f76593f8dccb7adfac91ef7f88839cc30187d9b1b1eb018c8288bcbf03f085a1d70898dcacab10ea8ac1d31592e1cca72ade9581cb2f86ec8c9f37d89aa1c73c80f1ac9b01a0bb8089c501a4e3d7949901adb585a9c101b1dddcb49502ddc9b9b90786a0c48d0fd7ced9b51480a5e48978bab4c1b37ce38bcc870185b4b9e1af0189dd90ec8329cbd999ad2df4b0a4810192aebf81ab2707958b36e501d9000703c801bfad83aba101c5d6a39bc507fcddac8d0ea5fd9cb12df49ccde5349dbcbe8940effc9ed147999c8ef501afc3eeef8701b5ed8edfab01c2bfcebff301c8e8eeb0971e8b8891cb24b4a881ef3186e7e2b737b087d2db018ff1c5f6d301969ae5e6f701a2eda5c7bf01a996c5b7e301c8e4e4e99704e1ff89bb11b4beea8317dddedaa7018088b1bab90186b1d1aadd019384918ba50199adb0fbc901b8fbd0acfd01bfa4f09da101cbaaade907f4ca9e8d709f9cfe9f76c8bceec301839afccf8b0189c49cbfaf27c2e9cfc12dec89bfe5019696dc9ff72706e29236800302008901e000090101030abcf4ac9d6593d7c3b13ef3dac1d90199cabdd8ed01a7e1a6ecd126eac6d3e54ac9d28d5ba1ace9a10188ccdeb4eb07d5fe9bff01bd83c4caa73c8ce4b1bb4aa3cdc59f01a4fab0dcb37edab3dadb01d9b196f1ef01a99eef968728a88efd9b028891fbc35cdef592d76af5dea6bb01c5ccc1bdcf019facc4bbf71eb5e4a38b4be195eed501a6b7f985e9018097fc849101daeedf9ba50db884ff89688ee8969d41eeeb94c5019cc5ceabd901c9f0fff7a348fa9fdeb722daa2dcdf7db185f3f301aadcb7bfbd29e5d7a6d1579188f29b2705e9fe33ea01d8000601e401018ce6d9e8ab01be96d8edb742b8f3f7cf73e8f2fcdb018c9b8b969701bdcb8a9ba341eda5a5bb739da4aac7018bf5a3ed8d01bda5a2f29941c7bdfcb172f7bd81bd018ba9d59af901bcd9d4a08540fbefaa9d72abeeafa9018a92b7f6d101bbc2b6fbdd3fe4d285f57194d18b810189c6e9a4bd01baf6e8a9c93f9983b3e170c982b8ed0189a181fbb301bad18180bf3ef39c8ad770a39b8fe30188d5b3a99f01ba85b2aeab3ea7cdb8c36fd7ccbdcf0188afcc809501b9dfcb85a13e81e68fb96fb1e594c5018889e4d78b01b9b9e3dc9701d291e39edd2705d6ee33bf01de000803b601019cb884d2f34db0a7ac9f01999fce9ef74a97f0f8a30192eee1b6ff43e78490ab018fd6ab838340cecddcaf018e8a8fe9853f82b2c2b1018af1d9b5893be9fc8eb50184c0eccd9135b98fa6bd0181a8b6999532a0d8f2c171aea695a922a6c8eed56e95efe1ad1f8e92bad967e582f9b518dda5d2e164ccccc5b915c4ef9ee56380b1abbb13f8d484e75fe7faf7bf10e09dd0eb59b78e8fc70aafb0e8f3569ed7dbcb0796fab4f754d2bcc1cd05cadf9af951ba868dd102b2a8e6fd4fedeaf3d3668dccff4ea1cfd9d5270591a1329b01d0000601de01108ac196e76fe1bff8e33fb09cdcdb019f879bbed7019dfbd3e8c30df3b1eabf01cda1afaeb73d998db0b36d84cce1b101ccdbcbc3ad019caaa8a7a50ca286a9a10b96bed38d6aedbdb5893abc9a9981019a9398fafd3799c396c50196f0c1f8c166bf9edcb901c6969dbeb501c58ad5e8a13582b3ea9d04d190ce9564a88fb091019493cee18f048bace38b01c3b9aaa78333b188a8ff32a5c0d2eb0191fcbfb4e761cb9c98df01c1a29afadb01aeb9cbd96185b8add530d49591cd0190ab93f3c901c096d3a4c7308eb1a6c35ff9f0d7c12704f29331cd030200890303030301e000590101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block33 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],355,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block32 (.cons rankNinePacked7V6component_98Block31 (.cons rankNinePacked7V6component_98Block30 (.nil))))
      45 948 0x30303030600030308000607a40103030000030306000a01e701438bff83a7019d8cada35ef7aabf9b1d88b7e9970196ce81b78354df8ee0ff01b2b9acf2f770caba9cf301c0af82d0f17ec08ffaed01dc9aae8ce5019aabbbb6e132b981c6cd01d28292aec94ea4ad82c10cb5baacbd01d9bd86ae850197ce93d88113f0aeabf901b3b9bf93f54bc785a3e109d892cddd67b2b0dfd525c3be89d175a886bdcf33b993e7cb019193b1f9c34fa4bfa3bf01c8ea88f1ab0186fb969ba7039db0ef9f01a2e6c1d79b119386cd9901b0dc97b5952cfeb2898d01ccc7c2f1893af487e78701dabd98cf8348e9ddc5812706899933940302008901dd000601010503c401a4d8b1a48b209f96aa970c82b7a8af7c9ef3a0bb01c481f194f73fc8d69b832babf7999b019bc8b391a701d3d6d18dad4f9db693b93b80d791d101ab9d9389dd01f38090fe996ec6f684a55aaa9782bd01cac6d2fac93cfdb9edf101ad99f5e5fd0198fd96e49514c3fbeaa15ca6f9dedd01ccc3b5d6e901b8a6d6d58133edbbdb8d6bfbd9d79301dc9895cf9f01c7fbb6cdb743c29bd3c3018ba599c7ff06ebfece8b01e7a4f6bea362ebdbc4af019af9f9c0b516c0dec6c102a3ffc4d972c0bbbce501aaced9b8eb2695bebef75ea3dcbafd27059db0318c01d9000601e20153b584ffed2488f199c101bda0c3dce9018df4aff6bd019987c786e169dbb3a0b50b838bd3dd01d3c6f1fdb13ff8eb829b10ccd79bef01a9e4a9df977ab895f8eb0185cbad898f569f99a2e301efb6ebe68b01c08ad7ffdf1980b786f701e1c49db0cb0182ebf5e3f353bfe1fdc75ed2f98deb2fa6e5a7bf01c8beb7eae7019992a484bb05c49d89a501ce8883b2f96fafdbe6a14083c7fff54b96df90991beacba9ed01b5829ded950185d68a86e901e9f7fd9bd301bacbe9b5a75bf3c1e8cf2cc7ae82a30190e9a1978d61bd8db0e101c5df80c5cb27058c9b30e301dc000601e701030301868bb9d5e50deda0ed992289f6a48101aec4e4c3b55edff6c8b901eb9ae4e7ed01ffb7ba9ed5018799a1b6894b8a9581e301d7c583a19701ebe1d8d7ff73c3bfefb323ded1f4b701b099c093eb01c4b695cad34c97fce28701d9e0d2e1df61c2b9f99375df8faffb028299fdcfaf01b2b58fd4b33a96f6ebe74eb3cca2cf01daeebac283019edfae8ddd26c195a5913addeadbf901c798d8fbad77b3eb80b10283eed99fe513b2a7cecd019fed95ee8163de89b9db01f098f7d98f0284b5cd8ff7018c97b4a7ab5088a7f38501dcc39692b901a0b489de932704cde22fc803020089030301e700570101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block34 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨337,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 2014 0x30303035ca7fdeba740a9af95a308ac91e99b019bd19fa1970fd895f38301a2fda3aaff6b8085fef74f81b7a8f30198d3fe84f17cd5afaeed44d89282e528d9c3ace14c84968ccd3085c7b6c901a7ac8698c1018badb7c2bd6288a2aa854689d3d4810e8cb6a7f901a1b1c3dff515b8bab1e101a8ddc7e9dd70e0aabdd554e1dbe7d1019eb4a2c3cf0182b5d3edcb4ab8b6c1c32eb9e7ebbf51e4bacbab35e5ebf5a701ad8caad79f01918ddc819b2bbcc6cf990fbdf7f9950186e4b6db8d6ae5e885890594d2d3870198b9e08b8332e8cad9812708b38d3a8401da000601d9010191eee0b7b35dd998a6df01a9f69e9fb775e0d68ee325bd83d5bf01a5efd1deeb3dc4c1bdc309aef9acef01a3ecabbec56fd6e3adf107abd38cc90187dea195f537bacedcd103a586cbfd4fc28cc4d51bacc4b481139fabb2e90193d1f9bc952ba6e99aed01abd9b7a4995bb5e4eaf527a09cdaa173bda2d2f93fa7dac2a5259cf6b9fb01a5cfc4c3a73da4b4a1ff098eec91ab6db3aff287399de7e1b30185baedda8b51a5a5c9b7379ac1c18d0384f9b0b94fa1ffa9911b8cb798bd0181d390930181b4a199bf67a9bd91952707e6dd399601d3000601db013bfab69e9f5ad2aae7fb01988293fbb301b6da88c58f0196a4ff8fdb01b4fcf3d9b738c08cc6ef57988190cb66c3fbb5b901859befff9508df88eccd27b6fdb6a90781f480f525d9e8cad16389d1de890181e1c6a7e501eab5bded20c2aa87c95df2939b817cca87e4dd5c94feafa97aecf2f98501b89cdc8cbd1d8880b0992cb3fad5874b8bef9ee30188bbd8b29b01a793ccfbf70186dec3c6c301a5b6b8909f28f9d0fdd747d1c5c7b356fdbfeca175d5b4b5fd01b3859dc9b517f0c1ed91279cbc91ff45f4b0dbdb55a0ab80c92707af9f38ad01d5000803bd010606fb0158d6b0e5a348b788e08f27f8b8d5e717d990d0d3019096c780ef7ff79efbdb5fb8cef1b34f99a6ec9f4789d2e9d536eaaae4c116abdada99068cb2d5857ec9e985a16eaac1808d4debf0f5e53dccc8f0d123f096f2b913d0eeeda501bcec9dacfd01acccf5a7e95bb0ad8e854b918588f12ad2b4fec91ab38cf9b512a3b8f6eb028490f1d701ab9fbfb1af019b8097ac9b49e3cf92b739c4a78da31985d782fb08e6aefde756dafb9d01ba91b1c0890199d2e1b5e10189b3b9b0cd0181a3e5ae837184bda8ef68f4e9a6a52706acb2368b01d1000601de0130cb81ac9501c28fb9896fdcc7a2f140d3d5afe521d3b7c0a901bef6e19d9d60e4fdb78531dc8bc3f90180ade0b2b351a4eebfa701bfbfa6a98f0190b6b4b68371b696c6c742ada4d3bb01b0c7dcbda30181beeaca9753c782eeef24be90fbe30192d8c8e5cb63cfd6f2bf44cfb9838315c6c78ff70183e0fef9df54d88d86d301a3a9e1f58d74a0f08281168f8c9be901b3b2b5f8dd0194b29889a165a9a696950797c2affd01a4baec8cf126e0a5abab01c483cf889f65f1eba28736e8f9aefb0185bace9db556b1dcaaa901a583b198e3270697c835de01d8000803c2010df0f99dcd38d6d6dea1018ea291dfc901b987efa09d01b88fb2fbc10c8080d49561cbbbd5bd018cb199969136a9c082bb618f9dc38f01b6dad8c4b70acba69d8b09d2e9f8af34b8c7b983018a8482baab01b4e9dffaff01879acdcc9701b280ab8ceb30d6d6a6935bbcb3e6e75ac3f7c28b0185a9d582df0480809c872ee5dddcdb01afd394b18503c3e289d9598f9d8b810183f4facbd50182fcbea6f901ade29be7cd2cb8c780f5579ea4c1c90196cbadf32bfca8eec70181c7e3efef01acadc1b0c356a5e89ced01818bc5ddc12b83ecc9eb2705cbe234b301da000601e00135d8bb9bd94eabe4abdd7fd2b6cbe50198a5dfdbe937ace3b7fd50808cc8810181a6dee8890199fa87f88d01a6a3dcc08f01bef785d09314848dfc9b2cd7b78c9f01a7f884dcb301c0cbadecb715d8b698bf2eabdfa8c301aba0d594fb01c3f3fea4ff198186d18731d4afe18b01acf4fdb19f01c5c8a6c1a31ad5aeedab33a8d7fdaf3fd2acc5b158a5d5d5b50189cca7f5bd01a29fd185c141a6d4e1d559f9fdf1d9018ba0d091e101a3f3f9a1e501b09dcde9e701c8f0f6f9eb1dfdffa5f336d1a8b5f742fafcfdf95bcea68dfd67f7fad5ff2705a9f233e10302008901de000501010301a8e285f3d12bd4d3edb5189cadecfd0181f1b9f2e101c4d5f9f7d547c8c7f1b93490a1f181019de5adf6e501d2cff3f9d755c2c1f3bb428a9bf38301abdfa7f8e707e1a9f1db71b6b5f7bf5dfe8ff78701c7d39bfceb3fc991f9e301a99e9dffc70195e5f7ff8f18d8c5f8f35bbd85fde701c5929283cb01b1d9ec839334ccb9fcf769b6ffffe901d38c8c85cd01bfd3e6859542c6b3fef90185aaf483ed089dc1fdd101dbc7da89995ebaa882fd0193a4ee85ef1697bbffd302df95ff9b6cb4a284ff01a19ee887f12491b681d558fbfc84c72704dcf332c80302008901dbfabad7f70185d0feb4b301c7d79b8bab71addee7e7019f90dbf29348e79fcecf018aedbca5c734c48082830180dbecbfa12ab2b09bdd6cb8ccf2d5168f90cf9143f28dd9bd01dca1e6d3f92fceee8cf101c7fec787ad01b8f7e5abf562cea988b101a4d4c5dfa94eab89bbe57c8e86c69125e4caa2cd67eae6f9c511c1aad6815dd997939f07afdaefdb49b5f7c6d301e1e5d0c18f20efb8adbb01b99f91a7f70ccc98e0ef01a4fbf1dbab02bac8fac9019aeaa1f58501dcf0becbfd0186c782a8b901d2deeee5d77cb5b2c29301c8cd9effb12704c2ae31db0302008903be005b0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block35 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨331,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 2212 0x3032ab1a2dea51bd19db7d940c1c1eac131e1bcc3f52ab1d182f91bd1cbdcad40c1f08f9531e1eae8c90999d0d5a33ce9faaed71fa9efe1bf10c9eabaf30999fef9f73ceaa8d3ab1faa9e869310ca98dfc7099adbc39f3ceb859cd31faafacfbb10caf5a8ef099b89e7f33cebb3c1a71faba8f48f10cba3cdc32ab3b8ba9d1bd3b393d140c3d7c6b931e3d29fed2ab3e6def11bd3e1b8a540c485eb8d31e480c4c1099be6b19b3cec908acf1fac85bdb710cc8096eb2ab49583c51bd48fdcf935bca4c9d32708c6cb3ac701cb00060fcb010303018ea993dc8902dba7fdcd4e9bb6b8d573fbbdd6997fadeeeded01a58df68bb13fa091cab9658098e7fd77f09cb6df019dd0a3d4a337e2bf93ab5dc2c6b0ef68f4f7c8c3018ed4fee68728e79aa58f4ec7a1c2d34afeadec8b70deb589cf0af0d0c8d730d0d7e69b3c8388fdef61e3909bb301ada39ed6bb21d5b2f7ff34c5b6c6e15aa5bde4a501a5e5cc9fad1a97e0c0f125ca91d8c54baa98f6890196eaa7b1910b9cbbd2d51e8cbfa1b743ecc6befb018facd4fa8303dee99bc716ceeceaa93caef487ed4f9ef7d6cf2707f8ea39d801d3000601d7017c9fd7ea8d01a3b3e29ce13b95cafe8962a9d5b0dd6fc7ddaa810196dbe7dcd52ebdd0bdfd55d1daf0d1699be089fb0190afeabccf2891d39df74fa5ddd0cb5cc3e5c9ef0183d7effcc31bb9d8ddeb42cde390bf4393f0c9d76aa7fafcab0289e3ddd3299dee90a736bbf689cb5dd080bc9f01abf895a1c71cc5f3d09b308ff8e9c557a4839c9901a5cc9881c11699f6b09523b7fea9b94acc88dc8d0198f49dc1b509c1fbf0891d8c8189b344a08bbc870192c8a0a1af0395fed08316e083e9ad3df48e9c8151be93b5ab2707c0ac38ee01d1000803c2010606fc0105b9c29fd90196b8c0c7dd2c978edfe501bd968d87e979d2a7dffd44c1ceec8101a0aff4a0896b9f9bac8d01b3dedac08f7ece81cc9314accfe49b01a5abce8c9f61e7e8e4b32cd78ff0b70188c5b5a4bf53b4dcb0c3018489dcc8fb4ef983d4ff01aae7a9898775d6d0958b3292eaed9f01c391e995a358f0b7adab23dfdeb9af6c9f9dcdb1378ec4d9b50192fcea8dbd5dec9199c11aa8abf1d501aba7aa99d94185f8b1e10bf59fbde554b4ded1e71fa485ddeb7b92ab91f34681d29df7018ec191b1f959b0b8bdfd01a1eff7d1ff2706bb8f36ca01d6000601de010590d5b5cf7ce7e8a4eb01a3ba9aa3a352b5b9b2bf4ed5bcbecb01c6accfade724a38dcc9f019bfaa0bbbb0f89f693890186e18982a501adb3bb80dd5caeda8ff958cedd9c8507c9fcaba12e9caea9d901a5f3c198f522fcb7cdfd019ad3cabd9901c1a5fcbbd170a19bcaed6cc19ed6f91bbcbde695428eefe4cd01b9e682d3e92cf5d8abb701a4cceb9ad302c3a9b98b7a9abca8a776babfb4b325b5dec3cf4c8890c28701c3dfa3b1a336eef988f101aec68bf88d0cbcca96c5018493dd85e101bfffa6bdaf6efac5cccb01aae68f84992706a5f4369c01d8000803be0101b5aa80dcf74dfca2bbb352adcbe8ab01be8cd3b6e75fc1c7ef9301cba0cfbdcf01cfd1f8eac768a49ac983019e93deb0a136e6808edd3b97a9bbd501a6f6b18a9148aba5c2bd01b48aad90f901b8bbd6bdf1518df89cad6fe799d6f508b9bbb5b10ceae4e2a978c9ecb0e519fee0e9910185dde8b7cd018a8f91e4c522e1b3c38158d0f7aa9f01c4affef8db01c8e1a8a5d361b3ca848f02e8bebcbb6ec7c68af772f8efb7ef0bcb9196ab41bad4fdc901ad99dccc8501b1cb85f8fd4a9da7d7b901808cebbed718df8d9d934eced184b12705d8df34ef01d8000601de0104b69ecadb1e83a08da7519da392bf6aeaa4d58b12c68daa872c938eecd35fad91f1eb78fa93b4b719ce84d9dd339b869ca966b589a1c10180828ae48d27ddf3b98941aaf4fbd574c4f880ed018e91f9c3b943fdd0f7e15dcad2baad0190e4d5bfc501aab1d78291528dbfd78d6bdac199d9019ef4c49ef101b8c1c5e1bd5995b786e372e2b8c9af01a5fcbbcec701bfc9bd919367a5a5e68f0180f2a7a8db01b48caaadf301cdd9abf0bf6ead9d95e50187fa9ed8b101bb94a1ddc901d4e1a3a09575b594c5bb018f829688872fd687adad2705b6a0349d0302008901dc000501010319b4d5b5c35e9caacdaf0595c3f58749fd998cf301bfadb1fc8f21bef68bfb01ab8ea0bbd30d9fe4cbbf2fd3cf97b574bba4afa11bb4bdd6f9609c92eee501d5ccabde8137ddefeded01c1ad9a9dc523bedeadb15c91c2db9901a0f997f38547f2b19add018cda86b2c91fb48e99e5649be3b1d10b94fcd9a94ffcd1f19572b0bcbd8b01b79891d4f75e91aafccf01a2f98094bb35d387fbd77abadd93c321b3f6bb9b669bcbd3870188cfb69efd01cdb78bb6e974b0a4dec101b997f9f6ad01dbcbe4c2a33ddda8d28f6091939e852704e7ef3382030200894592e3cc95019a85e2f98959b0fafef101aea3faabe50181eda9e4a901d6e0a9919d01968bc1978543d9eff92afd99c6b37ff098f3a73f9bb0f98f01948eb0a68367d7dfdec701bccadf8bbb7bf5f791a301d0e8f6be9701e18cec8eef4bc584e7e30af09cedcb5fe39c9abf33accbd38301889fcafff747cae385df019cbde2b2d301c6f7a2898d31afbae28101db95b9bbe945cdd294dd199781cda16e8a80fa952db598fffd0182a898acf101ace1d883ab1799f0dc9f01c0ffefb6872bb8888efb55f1c7e5b501aae4c792a901d59e86e8e32704ccec3294030200897ff980dbab01a798d884b708d183becf2ff0dae7db07888c9d972ea7e3c6a37ce79298bb01a486e9c1c7419393ca8d68b2eaf39901b6f299c5b101de91f0eebd01b5a9a2a3f901dcc8f9cd853e81a5879d65a0fcb0a901b0cebcbfd101d7ee93e8dd39a6bfa2f560c696cc8137ddc881bd5efd9faac901adbccdfce101d4dca5a5ed71e8cfaeb3019988a6d7bf01e7c7d5a9d721e0a9bae301e5fede889f2097b299ab6ed6e0ebc30195f6b894cf3382e29d955aa2b9c6a101a8e1e898b901d081bfc1c56d8de9ca8b0194adc0f39731b9eafbdd2704bbf731f103020089059600570101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block36 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block35 (.nil))
      21 275 0x61b0126ef8de4870109f0a03fc703030d0006028c010f0288010c01fc01060f01820303030305000e01f2010801d40120febdeeaf11db9ef8cb2ac4978d831ba0f8979f06a093caab2eacaad4c70fe5ece8ff42cdf39b14c8d9b8a905a5bac2c51e8eb2d6fd0eeb93e1993199e594a521f6c69ec103b088b2f92bbc9fbd95338cc6cc9d23e9a7d6b905a2e9eaf12daf80f58d18ae9ca899098afdb2b521f3f5c6ed12d0d6d18926d6e2969717b3c3a0b3309cbbb4eb20f99cbf870bf8b7f2933484cefcaf15be9190e7069af29b831aa0fde0910afddeeaad23e6d6fee514c3b8898128c9c3ce8f19a6a4d8ab2dacb09db92709f8f93cf30302008900000001cf000b06010700030303030600270101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block37 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨313,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 1993 0x30327a0b7b3bb3cc19ff98722d2ac849f37f394c9eb19b695a5e72ed6fdebb314e889f6cb2a88f2bc9734d9a6defd05c9caa4c9308b9bafe17bbef5ad26ef84d1a93c8fed96f522a0f9a28d37c1e1e7d90b9ac0b68120bba8fbcd06ccb586e51bed9dccb141e0e3a8ad12d186edf93d92d7f9910e82fbbedd18d3afe1c32df498a78f1485a4b2a729a68cf7f30ae98dd3ef2089f699bb069b82a4d31bbbeaea9f268c9f8d853bad87d2d121be93dde936defca3b541afb0c69b129fd48be71cf088aecd2708b3a73baa030200890000030369effeb8c764f6e08dc35b84a3b7bb568b858cb73dacedb5a338b3cf8a9f2ec192b49729c7f48993278ba4f3d1229286c8cd189fc9f2c513a6abc7c101a79bd38ead01a2a2b4e3a90198aff88da10193b6d9e29d4e95b187e5499c92dce13fa9d686d93ab0b7dbd521d2a084c11cd981d9bd12e6c583b50deda6d8b10bb0d7c2ef06b7b997eb01a998bbdfe301a49f9db4df018bc185ddcb0186c7e7b2c77cd5aadcbf77dc8cb1bb759fbd9bf970a69ef0f566b3e29aed61bac3efe95efdf4daa75a84d6afa357c88799e12707f7c93abd03a3000803c0010606f50145b88af0ab2997be8bb701ac8785d3cf018fe6b8eedb02c3b8f69701a1d3cda3a36992b3d9bb4cf1e6f4c7019cb9f18b8d018099a4a69947d88adcb12bb7bdf7bd59c59f90f93da4d2ac8504e3b8e29d01a3f3cd8fa9018f8cdcaed172ec8fc9dd3aaaf5fff51e8aa99b814c988ab4bd2ff7bdcfc901b2e78597e10196c6b8b2ed2adde1b7b30ebd94d2bf0191acdc9ad7758c8fb5e301a399f0cf9f0186f9a3eaab4eb88aa0c33297bdbbcf0181dfc7d29565befaeda12cfde1a3b910dd94bec560a59ed58b4484d1f0970193ccdc86dd2706ead8389001d7000601db0101ba868a8fcd018dd995a0a134ffabc1c908d2b6d29d01a6c7e6c5c17a9af1d69521c187f7bd01b2ff8f98913df396d8bb11c6a1e98f76d7b49ab74aaabfab8b2ab4f38eaf01bbf2faaf83639990d0ab36ec9be0ff03b8abfa970194f6b39aeb3c9cc9bc930fefd4cce701ade584c08b0181b88fd0df28dea5f28701ba9cad92db4590b4d38518e3bfe3d97df4d2958151c7dda5d531d29188f905a59c99cd6ab6aecaf53e89b9dbc90186e8bdabf35abbc8bcc701e1deddef01939fe5fec31e93edbeed01afd1f4dfc13ac5fc9feb2706d4a137e101d5000803b90101ac80e6afc52cbbdeddf901bcd99fcae13d9497f99516b6a9f9995ec58aafcd278ee394b56f9dc3cae90193a4f3e68313dfec94b701a3fdad819f24b8a5afd301c5ae9fb7d745e997e68b0eb2f0caf356c1d181a761ed8ed2ff01a9fbef89b372c5c7ee9b01bad4a8a4cf0193f6baa4d314b1b2d38701a4cef3bfef2589ebeea349919c89bd01919ffcbff159e9d5a4d901a1f8b5db8d7b9ac7db9101c3a9a891c5018bf380f6ad0cadf9a4e130b5a9bffb78c489f6af418de2db9701899cc391cb01ada3f3ace52ddeebdb9951e69bf6b3270682d336af01d8000601d9015f98ecedf10199c580a4d541d5898e9d7c819cc58106cdc1cef540f9d585d901b5d1fbf3a123b5f1a68540cbfb81b77af88eb89b238897a1e35db4aad8c701b4c8ede6bb22ace3999f0197858a86e704e8ffb9cb03b297a8c33ddeaadfa701b2b6d1ccef209ac6ffd377af8a8dc701b1db9dc4ab59eba6adf3019497b9e4d701b1adc3c0891f91b8f2ed0193e9dfe0b501cdd5939958e298a18d01938eabd7f13b9eb4c1b975cac7f89d0192e0d1d3cf44c786b3759cedf3fb01afc981aadf16ed82913ac380b8f557d98a94a72705de9635db0302008901d7000501010315cddbbca96aabcfeeed3db6aed7f5019294a38ab9018d87d58f8d0bb4bfc5d101b4f0a8aad9339d92e19d01c8e4d1f8bf4791bcaf831a9c9b988b6efa8fcacf69edc1cfa301becbb681e70191d694eaef1082ffa1b30182b0aaf8eb5d95afaf01aa98fe94b728c5e8cafb23b99acfcf78978f82934ba1edeb9b019fffe29ddf5f9697b98101b3f48bebc50186feead4cd05abd58b911f878fe554fcfbc2a92887daabb17ce5ceddf53bfc83f9970190d9f8abdb63e4d794e301b8c2cbc7a777d980e2c901ccb6f5958d018bcdaab0af27058ba434bb01d7000501de019d94aec4df44cae1d6bb7197a2eff318cdd681cf199d8bc69b019eb399cdf701caffdae7af72b68df98b01b58194fcf95cb7c88ed501898489a88d30babcb9e93189f1feb501b6a0808691058ce6a9c9018aa2f4b1a506fb86f7ad018c9194ff8901b8ddd698c1609489aa9d60e3beeee90899f280c534e6b399fd01b9fcc1a1d91ee7edafc701a3fdfbb7a301d0cabcd0db7880efe2b778d0a5a7832086d8b8df4cd399d29701d1e9a7d9f336d4d3e7e101bbeae1efbd0ad7c892f5018fedd69ad101d2b8dd9ebf79ef90b09b01bcba97b4892704eeda33cb0302008901ddcee1dbe101bad8a9b68574ebb8eacd51f580c4f10183bedcfca560c8a4d6c91adbb48b9101d7fef1d9b501c6c3d5c6c701a3cd9da0eb5de0acd5b33ae9f4afd76cb3d0e78b49bd98c1af03d0a7f5f701c0f3e5c49b0198adbd9c9375b784f6b72fca94aaff0cd3dc85a33e9db8bcd71ba78096fb01b5d485bfc30192ddcd99e70181a2b186f95eabf8e19d18bf8895e501d5e2c5e4892792aca7bd049bf481e1019ec8f9aaa97bd2c184cd6a97a4f1df47a0eccc8301b3fc80cb01bed7b9ceef01ad9c9dbc81018aa5e596a578eac983b72704dce933a6030200890303030303be00570101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block38 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨313,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block37 (.nil))
      25 295 0x601d90104aacdcdd32da480c9ff16b8bcc2d70b82dabf8306a585acdf2f9eb8a98b18b2f4a1e30cfd929e8f07a2a19ca5309bd498d119b09091a90dfaae8dd5099cd8fbb132968bf7dd1baac7f0b50ff4e5ece10d91c8b9c901dbe6b5f51f9fb7aecd13e9d5aaf90f8c8098d503d69e95812199ef8dd915e48d8a8510899c889b04d3ba84c722978afd9f16e1a8f9cb1283d3e7a706cdf1e3d32491c2dcab18dbe0d8d71380efd6ed07cb8dd399258edecbf119d8fcc89d13fe8bc6b308c8a9c2df02edb8c0f52709eeed41ae0302008901cd000701011206010b3d010708018201000c53010a19011583dcb3cb0109f0e33ed0030300890f00050101090601060c01039d038f008203030700030323c8fad9010985c43c9c0303008903031c002f0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block39 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block36 (.cons rankNinePacked7V6component_98Block33 (.cons rankNinePacked7V6component_98Block34 (.nil))))
      23 263 0x502b7010c06011201fd018201000701010301001201fd0121fccfa8b518dcc39ea9069cab8a9135abe08085078ba3cdc9369ad8c3bd23dac0afa51abab4a59915eaaea0930ccaa2968732b9cb81ef2999bef7e333a8c3c5a72a88b7bb9b17c89fa7830ea8939cf735f5ad8fcf2cd5a185c31a9588f1ab10f4fce79f1b8481b4e311e3f5aad737d39e96bf2eb3928cb329e38c87ad20c2fffda10e82e7e98904e2dbdefd0ef1e0acc105d1d4a2b52bc0fd8e9d22a0f184911dd0eaff8b14b0def4ff01f0c6e0e730fffbd6db2caff5d1d5238fe9c7c91ebfe3c2c32709e2a43cae0302008900000001d0000606010522010701001c01010d060103030303060500160101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block40 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨283,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 1772 0x30303032e95c8f1e93bf3eccaad57b0b3fbb5658ed7d3f928ede2cd0e8791bb9129c3d8ec9937a1fcc4dd0192efdcc6ff01a0ce809fc312cdaba4cb20abcefd8f658381b7e372e1a590a7018e9decc1af019bfc9099f309a9cb99ab1787eef1ef32c4b6a2f740a2d9fbbb0184fa8cb68f0192d8b08ed304d7db93db12b5feec9f6e83deeec17be282c78501979ec9f88d01a4fcedd0d1409783dfa54df5a7b7e969b1eee8f1779092c1b529a0d697d736fef9f09b52bbc1a1a36099e4f9e712aaa8d0892088cca8cd7bd6acaaef2707c7b43b8301d4000601da016ca2bad8bf0199aec2ff9b47ed9eecd374f9a793af01aadc9bf4fb2c8eefbbd70186a780898f07d9d3cfeb1e9fd7e3994babe089f501a5c3f0d7ad26f6c49e895cd9b8ffd50189e5c1a6b138a49d93e965b0a5bac52df3c6d8cd5affceffa909beaaece136cab393bd6cada7f5890199b9b09be547f88c899d758494aff9018bca98c3a70cfcec8a836794fcd7bb0194a184fe971eaac4ffe34bb6cda6bf01a5ceddf3f72781b1bad33dc7b5ce816ad3bdf4dd199299e295469ea288f15ce4a69c9f0189f0aec2fb01a0b6b2d6a92707aecd3ad201d4000803b8016aa88d9ce70185d297c6e307dc95eadb2386a094d701abd8d3e6c312b8c7e0bf498cdcb4b764b6e6deb317e6e0dbb13390eb85ad69e4ffd9a501858f8a83a15997a7a58d74c1b1cf8901ab95c6a38111f5ba9cfd27ae9e88c542d8a8b2c179acbd86b90194d6c7b0b568dee4d2a1018488eefc9d0692eda09521bcf7ca910189b787f78f01a4e192a18b26eb90c58342959aeeff169db890eb31c7c2bae7689bd78edf0183c5e1b8db36f5dbb5d9529fe5dfd50188f3fab3cd01a49e84ddc957cdfedac772f88984c326a88381c12706d4ac399701d4000601dc010183b0e8c38b358ad39b9751c0efe3af039adabbbb01a6e3c5bbf758bdb0948374f3ccdc9b26cdb7b4a701b8bcf3f8ad6a96ded0b90186ccfb98d138a6e5f0dd22ed89d999018dc9bbc9a501a9ffd891bd5bd9c2e9c969d2c3caf11bacaea2fd37e2caeb9501a2befcdba1018d85a0c3dd3edf8b9be95b95a7e4810cef92bc8d019edecf809350b8b9d89f6ceed6a0b71ec8c0f8c3098ee4e0ff73eb96d18b0190a1b399a341fb9df1af1ae8939db50185c4c58dc101a1fae1d5d953d4ccade52cc1c1d9eb01979df3c9f7708ae8f5fd2706ac8038be01d6000a05970146acd292f34fa0c5d49f6188acd6f769fca098a30196bfe1deff019fb3d5a0ab01b19bbca38301ba8fafe4af5dcfd5918566c3c8d2b178abafd58901819fa396b501ade2e4dd9101b6d6d89ebd06cb96b9950fbf89fac1018c95db8da9019589ceced501a6f1b5d1ad01afe5a992d91ab5c1f1b523a9b5b2e135919cb5b93e858ff6e501a3b8de8bbb01acacd1cce701be94b8cfbf059583a8eb31d8c4efc73accb8b0f34cb49fb3cb55a892f4f701badbe189cd01dcabe2f913c492e5d11cb886a6fd0181ebd4bbd3018adfc7fcff2e9feda9d52705d0a93796030200890192c5d3bde50197adc5dd9901a0fdaa9c8101a5e59cbbb501bdecd7d8b901c2d4c9f7ed03dcbcb2d508c4aed2890af8a7e1e30fe09a819719affebfff1e97f0dfb3369fabfcb73b879e9beb44d782dad349bef4fa87018cedb4b1df0191d5a6d193019ba58b8ffb01a08cfdafaf01b894b8ccb301bcfcaaebe701c6cc8faacf02ec8fc68305a088d5dd0a87faf59113d7dfb3f918bfd1d3ad30c78cf0b135aeff8fe53efee3cecd43e6d5ee81469acefddb4b82c19d8f54d2a5dbf759ba97fbab5bee918b8560d683aab96389fcba932705b0dc36a0030200896b9891f5db4e9ed1aca714abd099bf01c2969a888b31b6d7998714bd96cfd301a5ae9ff4eb0188b4dfabb779f7ff86dd5cfebebda9238bbdaac10691fce18d4096c4aa89239d83e0d501b48e8d85ed019794ccbcb90197b7d9a8e17abe98dfad40cb97ccc523d1d783915dd69ecc8d40dcde82d906e9dceff101b4d4a6debd01a697c6b9e301899e85f0af4fab84ddc732b1c494936cb68bdd8f4fbccb93db15c9ca80f301c3b493efbf01b4f7b3cae50197fdf381b15e8af1eec94191b1a59532d4d180bb15db90b787079eb092ad27059cf735f9058d000c01e30101d5c2cbafb14b85dfe8950bfd8d95dd57b1a68ac124d499dab57088b2cf9930ffdffce17cb3f8f1c501a28e85abf717d199e4db01aeb9cbcea323fce0878701c790d892fb3cd3eccbdf01d3bc9eb5a748ffb2ee8b3ba4f9a5830186d99299e747d0bfc7af019384d8bc9360a7cc8c8701abdbe580eb6cd392aeb301b887aba39707f0b3a1c953a4cc96ad149bf9c3f55fd092b8d92cf38688cd78a79efdb1399eccaaf90184d2e59fdd01aaacf1da8f1ff08692f301b6d8b7fcbb2c9bccb59f51f5d8efd1019da9f1e4b501c383fe9ee72704d9df34c40302008901db000701010301005b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block41 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨283,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block40 (.nil))
      33 691 0x1106010901dd01000003031e90f9bd9f23c6a6aefb2eb18092b333e6ad848f11c195bcdb16f6c2aeb721e19c91ef2796c983cb29f19fbcb92fa6ccae953a91a691cd0296db83a91da1bbbbf522d6e8add12dc1c2918932f6ef82e50481f3baed09b7a0acc914a1fa908119d7a781dd34e287baa93a97b4ac8507d2968fbd0d87c381990fe299ba871597c6abe32082a08f9b25b7cd80f70392b5b9c308c7e2ab9f13b2bc8ed718e7e980b31bc2bfb9a120f7ecaafd2be2c68eb53197f3809133f2c9b8ff39a7f6aadb3c82cce3c92709bf9841ef01cd00060281010000030304000910010603cd0182030307040005160107003bc1c5830109c99f3faa03030e000801d30101afd1dc9932bf9be69d0bfda5faa53d8cf084a92198ceb6bd0df7d3c0c12be6a2d4c918c5a7decd318d8ce3cf1dec91edd33bdae181db28b9e68bdf0cc5c4bdf33dd58ec7f7179398dbff03f29de68307e6f8f2bb38f6c2fcbf12b4cd90c743c4979acb27cff5ccdf14aefad6e3329dc9eaeb1efccef4ef37c4b3f9f124a3b983f542928897fd2ef18da28112fcebd495448cb5de991dcabff2a10aa9c4fca522f1aa81a70fd0af8bab2dbefe9fb31a9e83a9b732e5e8aeb91fc4edb8bd388cd2bdbf2709a5a63eb201c9000a01d30105f9e392dd389afbb3f10ffbf5f699429d8e97ad24809bbd910ff0d8dea52e82aea0cd19f2ebc1e10feb8a92ab428ca2b3bf19ed9cf5e705ddda96fb2df1c2bcdf19e1ffddf337f3d5a09b23e492c1af23cdd891c70fbe95b2db2dcfeaf58319c0a8969741d490bbfb2dc4cddd8f05a5c89fb737c6e0c0cb2dbeff919519afbcb2a937c191f4d123b1cf95e50594dcbbc937b5f4dcdd0f96ef9f8541b887c09937b0a690e323a0e3b1f741b2b8f49f2da2f695b3239b94e5fd0f8bd287910583f0d7db2708e39d3dbf03020089000001cf000501010301003f0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block42 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨277,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 1789 0x5ca194c6870187ffd48d8339c9de9cfb65a89de3f7019a8de6c8e31ff9b191df77b6b09fd701a394efe6d313919acc913eefda938d0196acd9a1851c98a3ea8150fdecceed7cdcac95e92ea6b6a5e15a84f5ecdd26e49bd6a552c2db9da1048ce5ad992feba4f49564d0edd9810190afad9ffd41f9b7aff56dd7f6f6f10183c796daaf09b2e1a3ab60efe0b1a3018cce9ff89f1bc0f3df8b479fb3a687019edcb2b3ff24c7fcfcfb3ab79ce0b96695dca7b517dfe6b7ad43bea5fea959adc5e1e701858c85a8e3019afba58ca12707dcae3bd401d3000601d9013fca9ea4d1019496e0a6b50195a6d7b9fd41ea8ccbe10198d6bcf4d54599f286b946a9e99a81019af6ab9be51d93bfacd771e081aebb72eff8c2831fb3add3e7769fddfcdb22e3938ebf23f38aa28778bfcca3eb0180af8eace32cf2c3bec72e82bad28f0182cefcd3f331b2a08ce70185fee28ecb01878ed9a29333d28eb3f75df8afb4e90abbe4c6cd0bcbdbda9560989ddbf90efbc194ed63c88396d164d7faaa99119bafbbfd3bc1d0bcef01908e92bed301919e89d29b3de1bee3ff6887dfe4f114cb94f6d53ef1b5f7c72707c3823ba30302008901d7000503bc0198c49bb3a9019dd3ed8ded01a7f390c2f501ad82e29db915ef8eaa8d1afee084d1259e83b9d92aadd5949d2cf5be81bf32858fdc833ca4b3918b41b484ebcf5b829db0a36091ef8ae76ab192bfef6fc0e49ab306b9efd5eb0bc9c1b0af15e8e4e5b71af8b6bffb34c6cf84cf39d6a0df9343f5c4949b498595eedf4bccfedc8150dcd0b6c55afbf3ebcd608bc5c69179d9de8ae57ee9afe5a9018988d39ab1018e98a4f4f50190e08de2970195efdfbcdb01a08f82f1e301a59ed4cca701a7e6bdb9c901acf68f948d01afbdf881af2706e6e739e501d5000601dc0105a3b5ecc50188cb98fef924fea6ebe101a8a689fe9564b488ea9932cdcfe0cd01848ef9e9b552a8c0dfe90193fcb2a9836295f99fb701b3d7a3a89f0181f0ea9ed33dfee98ad70c98b0818b5dd9da89f32bf3a180a74791f2e9ff15abb9e0b366ece3e99b3586aadfcf01a6a2c5e7d374bc8cde8710ef9acaef019496fddda320dcd38abd01a484b69cf140b7c489d90ed18b808d7feda688914e86ecfec5019fc89787ad6de1ddfde101afb5cfc6fb7dcf96bdaf1a82a4aa97019daa87bccb29efdce9e501ad97bffc9939dd95a9b32706bdcc3901d5000507800107059b018ae7f1c3dd76f580b8f14f8f9ea3993b9cad98ad0195c4f3c6910181d282bba559eca0a5cd45f9af9ae13bfff6d5ab288d85cabf27a3b4e701aa9bae8dfb46dcf8d7df32ea87ccf30b84a5b79b01b4f8b090af5c96fcdcc748a48bd1db20bea9bc830ccbb8b19766f3fedefb53818dd48f2b9babbeb717a8bab3cb0daf81ee9501b7a38cc7a9018fbdaab1d17bcab9a6e5188c83f0c9049992e5dd019a9aacb4850186a7bba9997cae82e3e368bb91d8f740d5afc39f2ce2beb8b322e985f2fd0ef694e89104fcdca2db2705dff637e20302008904a2dafecb4a8bdaaad711b495c8ef579d94f4fb2bd78addb771c08a89c338e8c5a7db7ed1c4d3e73fb1a2cced01859aa1f8f94cc2dd97910192abdcc39d66e5d2abd901acced1d7e573f78cf5fd01b9e08ca28901b5ceb1e9b1378deddbbd01c2dfecb3d5449fa8a5e118d99e8e9d5ec29dbaa925ead8d8c16bd3d884cd2cb3b5fdd3729cb5a9df39c4f0c7f77fadeff48353e7e5dcbf0199d0e588cb60f9a0a6e301a6e29fd2ef67c1fdcbf501adaafcf88174d3b8969901babcb7c2a57b9c95bbab01c18594e7b70181e4f2e0bd2705bfd136ea0302008965a2e9bff501a7edfc87e966c4c5ebd101a98fd8b3c56987fec38901abd3918afd6aa9daeee501acf4edb6d96afac984d301adc5dbccc76c9ca5b0af01aee7b7f8a36edfde87e701b1aaf0cfdb7081bab3c301b2ccccfbb776aa888e8f01b8f59ad68377cbe4b9eb01ba96f781df7a8f9d91a301bcdaafd9977bb0f9bcff01bdfc8c84f37c81e7d2ed01beccfa9ae17da3c3fec901bfeed6c6bd7fe6fcd68101c2b28f9df5018188d981dd01c3d3ebc9d10181d9c797cb01c4a4d9dfbf0182fba3c3a701c5c6b68b9b0183cc91d99501c697a4a18901849cffef832705abb636c4058e000c01e7010180bccea7bf0180ee94e89b0181d1a1e9d3018282e8aaaf0183fac8edfb0184ac8faed701858f9cb08f0185c0e2f0eb1d829cde991db3e39ef51e96f0a0ad1ec8b6e18920c097a4d520f1dde5b121d4eae6e92286b1a7c527bc8cb1cd27edd2f2a928d0dff3e12982a6b4bd2afa86f8892babcdb8e52c8edaba9d2cc0a0faf90195b0adcea70195e1f48f830196c58190bb0196f6c7d1970198eea894e301999feed5bf019a82fbd6f7019ab4c297d331f5fc858132a7c2c5dd338acfc79533bc9687f1019caca2db9f019cdde99bfb349fa389a92704e6e4358c0302008901df000b01010304ed04eb008207005b0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block43 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨277,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block42 (.nil))
      38 319 0x69e593990108f68d45bd0a0005029b011206010901dd01000003031dbaaa83f1219be7ead528dee3b89d2cc0a19f8101f7dea0f505d99c87d90d9c97d5a110fdd5bc8512eeb4afb716cff2969b1e92ede3e321f4abcac734dbe0ccbb38bd9eb39f02d0a280e706b1dfe7cb3b86c186c301b886eda708fb82baef0cdcc0a1d31fc3f5a3c723a5b38aab2ae8aed7f32ec9ecbed730bacbb289349c8998ed3bdf84e6b50290cacd9914f7ffcf8d18d9bdb5f1209cb983b923fdf6ea9d25eed5ddcf29d093c4b331938f91fb34f4ccf8df36e5abec913ac6e9d2f53cb7c8c6a72709a0bf42c90302008900000000030301d700091001064b01820303070003030303070029d0dbcd0109c0f7408103030089000003032ac895d10109bf873f88270006100145f0fff50108fbc73e94030300890e00090101030100490101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block44 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block39 (.cons rankNinePacked7V6component_98Block38 (.cons rankNinePacked7V6component_98Block41 (.nil))))
      20 1180 0x6949a95839b01c38ee2dfe75fc0fca7d8ff5aeff0f5b5cb43dab7fa84c73f89acc7e19335e795e39aab31968ab0f6f762bdc6ecc59d5decbbbaa1e954caa4d5db814ff999a3b7cd38e3e0a886c93492d4f5e3952af0be919cad269fb2def8f94cd097c8c9a147ff8c96a5ed3edcf5b1df853a8be9ffbbd122f6b1848acd1ea5a5d1e79915838eeda0b110b283bafcfd41d9bff6cba33d88b4c4a7ef33e69ddfe1872f9592adbdd317ffd9b28ccf13aecdffe99b0a8cb79ba2b305bbabe8feff36e2e8a4cda53291dcf2a9f128efc68de389249ebadbbfd555c5f7978dfb50f4ebe4eac71afca3f6f8ed2708e704be03c501f1000705ea010601fd0182010009060107170102d5b6d7df0108e8c247a9030300890010000905cf0168fdb4c0b306c2f9e7df37a8bc86b74fdb9d95e34eebe6fabf679ec889eb1d96eec0c335c9cfcfef41e38097c55a95e1a6f1108e87ddc928c0e8ecf527d1b2d1d1408493e0fd70e9d5ffd50eaf9ba7816e9bb3ade90be0f8d5953cc6baf3ed54f99c83995489e5e7f56cbcc6f7a122b4edadf93ae7cebda54780ff84fb5fb3e094a715ac86caff2ddee7daab2cefb1bf8745a292ceb37687d4ed8b13cd9a94b71fe6cadc8d3899abebb968feee8a9106c4b3b1bd12dde3f9932b90c588bf37a9f5d095270999aa45ad01c9000701d5010503fc010dcab4e5a113c1c58dc51fafe5de8d25a6f686b10acb86cfe510c296f8891cb0b7c8d122a7c7f0f525a39085872b9aa0adab3788c0fdf304d090a69722a3e1efcb289af297ef348992e8b701d0e290db1ca585c4d3229c95ecf72e8ab6bdbf3481c6e5e319a5d7af971f9ce7d7bb2b8b88a883318298d0a733fde0e4b901c5b08cdd0db3d0dda513aae185c930feb2cefd36f5c2f7a10ab4a2c7e910abb2f08d13a6fb849f199e8bacc3258cabfd8b2b83bca5af2dff84b9c133f694e1e536f1dcf5f72709a49644de01c9002403fc013a88e8f7e4e33ab691e491cf3b90e3bceba73bbe8ca998933da0d8c6f8af3dce81b3a59b3ea8d38bfef33ed5fbf8abdf06dd9ce4e295078ac5d18f8107e597a9e8d90892c09695c509f58cb3f5e10aa2b5a0a2cd0afd86f8fca50baaafe5a99110a4ebd29cf910d294bec9e511ace697a3bd11da8f83d0a913bcdba1b0c513ea848dddb114c4d5e6b78914f1fed2e3f54d9886d2daab4dc5afbf87974ea08197e0ef4ecdaa848ddb50aff6a1edf750dd9f8e9ae351b7f0e6f4bb51e599d3a1a719ecbabfd7dd1a99e3ac84c91af4b584dea11ba1ddf18b8d53c7e5f181c353f58eddaeaf1bfcafc9e4e5270784049103b90302008901f5000e0601060100050801070000000303030334ace4f8e92caea6f9ad1cb1aafab514b2ecfaf920e9cbfdcd18eb8dfe9108ee91ff996fd3ffdd1787ffbfff0f89c1c0c333bbdac1cb2bbd9cc28f03c4e6c4e32ff5bdc5a71ff8c1c6af17fa83c6f310edc9ceab08ef8bceef2da1a4cff725a2e6d0bb31d9c5d38f29db87d3d319de8bd4db11dfcdd59f27f7f995c11ff9bb96850ffcbf978d07fe8197d114b4e09aa50cb6a29ae930e8bb9bf128e9fd9cb50ad393dcd702d4d5dd9b2786eedea31f88b0dee771c79f892da29e9fcd0f8bb4dfef2709d7f641f90302008901d300230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block45 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨271,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 1341 0x30358beb9c48b18edbbd0973e84a4e8af01a2ec8bf4bb098ffbb0f76df7e2bd8301938ecbd59b53bdcde1a733d58ee7ad0198bcf5f3b9199afa8bd17e82e197dd0188dfb5d499498eb7e0a56ea5a0f8bd2ed4a384c9018ebb9eadf14eeaa0b9fd748189d29534b08bdea13f8ce09add01a3f4c7a6e924d2cbbf810189bab2cb8d69d1f3d1932a80f5dd9f4f97def5b70fc6e181c31aa3b5bdff7f8b9cca8b01a4a285e2a364d187eeaf44e8c8f4b50597cb80c12aaeb498d9018f969ba4e56faddcaaeb2fdcdeb6f70ff49fbcfd2707d8ac3bf60302008901d8000506f50182ca9798d377b6efa0ff61909fb1d755fcf7ba831e9cafe3df138987ec8b01a9dbfabce3019ec8d2c58f0198fefec9a5018debd6d1d177c586e2a96cb1deead534d19794b129bdef9cdd13979fadb50883f7b5e118ef8aeac90ddbe2f2f501a4aed5c3cd01999badcbf961bae5f5d556a7bdfe814080ee8ed934edc697852fa3f29b9b2490caa3c70de9fab49f02d6d2bccb77efcda6a76cdca5aed356b5d5bfab4ba2adc7d745d8d9cbed3ac5b1d499249ee1e4f1198bb9ed9d13c1e5f1b308aebdf9df02e4e9fdf52706fa8b3ab701cf000601dc0153b7edd5c7109db2aac33b82acf4bb01a981e2e9b70a97abb2a37896e1a79f01a2fbdbf1975fe1a0c6933e9482f0d101ac93b8e5cd25dec28fc50193ddf884c101a68db1edad62f2f6c2a9018dd7f18ca14abdb5e19d13ccada6e50181cbe39be101acb0dde5d96996a2bad57bc5dca3c138aba0f8bd63909bc2b51ff5e097b101afc2b3e1ef6ca7f8b6eb01978cf380e353f2b7d5df66a1f1becb2387b693c74decb0ddbf0ad1f5b2bb019a9ec8fcf957848dd1f50181e9889bed3ececcf0e91d81af9ba7018b80e590a369b3c7bae12706cffb39dc01d6000a03bd0102c4f6c3cf428af7caeb07bcaaf9a34782ac80bf11ab93e4cb50f194ebe716a2c89a9f55e8c9a1bb18dea2b58958a4a3bca51dd5d6eadd5d9bd7f1f927c4bfd685678ac0dda12cbbf48bd96c81f592f54590fa97fd0184d6fb9f994a88aecdd10189ceafd4ed53f797b8f90193bd98c09558eecbeecd0198b4ccf5e95baaa689b7019af0a790d360a1dabf8b019fe7dbc6a76a90c3aab301a9d6c4b1cf6f87f7e08701aecdf8e7a371c3d1faf101b189d3828d76bb86b0c501b68187b7e178f6e0cbaf01b8bce1d2cb7bb2bae6992705f09c38b101d4000601df0101bd8bd8d0d71b9ab5a6935beec7918b7c98d086c75bcfd0b1f37bf9d9a7af01bccdeb92a71adcc7e7e3018bffa2b2c101aca9aba7fd2ae290f2f54b8c99e8b12ac39a93dd4aeda38999018bc1b4f49101abebbde9cd29e6b5f6954a90beebd1018ae4d0d6c901ab8ed9cc85018ac5d9f7b101aaefe2eced29a8c8b7e549d2d1ada101baf5abf7ff198488cdbb59d89ab8b37a82a3adef59b9a3d99b79e3acced701bab7beb9cf18c69b8f8b0189e8f5d9e901aa92fecfa528cbe49a9d48f5ed8fd901ba98c7dab718a7a4aff30189c9fefad12705bac7379101d9000c01e101019ddfc2eda50190bfcfe2d975ffe9cdc168dff6c2f526c0b78df919a0c483ad01cbccfefe9501bead8bf3c901b7dd92aea301aabd9fa3d7018ffdb98ebf0182ddc683f340be86cef7339e93c4ab18deadaf930bbebaa4c71eec90a09f11cc9d95d301c3f8d890bb01b6d8e585ef74b9a5d0f36799b2c6a74cd9ccb18f3fb9d9a6c338e9dfe19d2bc9ecd6d1118a86c1b903ea93b6ed018eb6f591f10181978287a566d79bf28d59b7a8e7c152e7afa29b45c7bc97cf2b87d682b71de7e2f7eb1797e9b2c509f7f6a7f903a7fce2d32704f4b235d70302008901d9000b010103058e04fb0082030309005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block46 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨271,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block45 (.nil))
      39 313 0x110601091a0100003688cb9d0109a6ea43a70c00082c0109100106029b018203030704000501f801070026f0b59f0109ba9740db03030e000601e20135ccd78b0109d9fa3fe1030300890303030318d3dcb6c146909dabe514a7e996ad41e4aa8bd10bd082d685398cc3cba907a48fb5f134e0d0ab95058e95e5e732cad6db8b62a2c5d32e9ee3baf73ebb9785ab25c6fcfacf3a8fa3e597219b89dabb24b3e3c4b30bbfc9b9d72087f0a49f0793d699c317b089e3f744eccad99b138496c3e340c0d7b98710ee9cf3d93eaadde8fd0cc2a9d3c539feeac8e903eac3939d31a78488c145efaaf3892cfb90e8ad43d9b1a2ff2ae59798a33fadbe82eb26b9a3f88f3d97c4b2e124a3aaa8853b81cae2d7270994fb3eec03020089000001e000090101033fa0e3fb0107f29f3ca8030300890f004b0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block47 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block46 (.nil))
      20 492 0x5ac49fb391329db58ef54492f0f6bd1bec86d2a117b093fd9551ccba88f97ee5c0c13b9b8bcca558a99ed2973082b4adfb41f7f095c319d185f1a71595939c9b4fb1b9a7ff61a6f58fc739808aebab53f39d90a32bccb2ec873dc1eed3cf159b84afb310df91daa74afbb7e68b5cf0f3cdd334ca89a9b751d89cafa929b1b28b8d3ba6edf2d5138083ceb90ec490f9ad48e0b785915ad5f2ecd932af88c8bd4fbd9bceaf2796b1aa93398bed91db10e582edbf2df395f3b105ccabcf9522dabed587270784e34dbd01ca000602aa010c1b0104a9fbf0e90107a1d04cd303030d0009028d01820100090601081701a8f5f3ab0108b5d148f10a0006170103030303070005b58396d90108ea8846f003030089000002dde9b0d504dfc7cbc902e4b18db104e68fa8a502f1c0c6e904f39ee1dd02f888a3c504f9e6beb902fbac91f304fd8aace70381f3eecf0583d289c3038f83a8870590e1c2fb0395cb84e30597a99fd703b6b1d4af05b88fefa303bcf9b18b05bed7cbff03ca88eac305cbe785b703d0d0c79f05d2aee29303d3f4b5cd05d5d2d0c103dabc92a905dc9aad9d03e7cbcbe105e9a9e6d503ee93a8bd05eff1c3b103f1b796eb05f395b1df03f7fef3c705f9dd8ebb03fba2e1f505fd80fce903fec6d0a32708edee469f0302008901e400250101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block48 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨229,1,true⟩],565,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 727 0x30303032e81e7f0cf0181f8d5cbeb7ccaebcca323a693f1bf6cc1adcdcb139cd5f2e70deeebf39f61e5d9cebb018be190bc8932bcb8e1a52d8ecee1dd018185bcbcf91d8590e38570fbfebea16bce94bed912a9bce3f5019a849c9cfd40dfc4c2993bb1dac2d1018fa8c89ded2ba89cc3f97f9f8a9f9579f1a09fcd20ccc8c4e94ac7ffb2b7019ebeed8dd3019991838e8b3fecabb3a7018987c58fb32fe2edb4cf2ab583b5877eabf190a301a8a7a7fdf14f82d0a38d49d4e6a3c5019dcbd3fee11aabc5b6af6ea2b391cb01989de9ff992705e7d23ab20302008901dc000a03c80163e3b8c6e34debcb8dcf21fbf09ba70c8482e29356ad9bc6af40b5ae8d9b14c5d39af301b6cea1e3df4fd28d869539da9fcd810deac4dad901aff393a3c5429bf085e12ca482cccd34a7daa501a2bcf6a39127afb684f911b7c8cbe5019dc8a9dbbd0187d0bca2a919f99984c50481abcbb10190928cdb897a9a9fa1f5139e8ac4ab01b5a6d98d970189b6fe9aef73bf90e1db05e7edc3f701a7f0bc8ce37c80e19abb6688f3e1a701b78d9b85dd01a195adccc975a5d2daa15fade5a18d01b0b28cc5c3019aba9f8caf33be8aaee5270599f738d401d5000601dd011afbd18fed63d4d2a9c13ba084f8e90183f98692bd7be8eccae10adb9e80b5019c8da0b3dd2affd1e9b14fac92b69b01988593cfef6fd0c69f9701b8a9c7b8eb01b099adf18f3f8bdfa6e316d791f68b5fb0938fdf01b88d9582f746ffc6b8cb1ecaf987f367a3faa1c75f93e0d9eb01a7ece1f3bf7fb894c2e70eaac5f8bb32d786c5a57bb087def952fbbaaea1019bd4bbc7f50193c4a2809922b6d3b5ed01b3e8d5e99542db879ee96787c7ebd301afe0c985a70187abfbd4cf169ead8aa33acaedd78d0183a3eef0e101a7d0afbdcb270584ec38b00302008903030890069901e100081a01061401078706830082030306eb05fb00820e000501010306ab05f000820303030305fe05e6008203031300590101000100
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block49 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨229,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block48 (.nil))
      43 1321 0x50aa901820303070065c7c48fa358cdd99c8f3eda83b5e731e098c2d36fbac5c4ef62c0dad1db48cd84ebb33bd399f89f74b4869fd567ba9bacc14dc6c5c69940ccdad3857ea787d5a171ad9ce28d57b9c6fbe54abfdc88d113d1c6feb906d7dc8ba56b9fc9e6fd5ea5def3e91dc4c8b48510caddc0f17592cb9cc96898e0a9b522be898eeb15c49e9bd77a8c8bf7af6d92a1849b2cb18ac4b71fb79fd1a305c3c9eafb7785a2b9e731aacb9f9d24b0e0ac890abd8ac5e17bfee394cd36a48bfa8329aaa186ef628b8daea52707fb9944ae01ce000601df010a01010603bc0143f6b8b3c126b4cfbce538e2a5cfad1ba0bcd8d122ba80878504f89790a917a5eda2f14795acac9511dbe3f0e741cba2fa8b06c7d18cd336b79095f73dd0d3c4ab208eeacdcf32bcc0e09714fad7e9bb48898aebb32ac7a1f4d73cf4f8879f1fb38f90c326ccd2bef7098ae9c89b1bb8bfdae34ba7fee48715eeb6a8d945ddf5b1fd0adaa3c4c53ac9e2cde941e3a5fc9d24a1bd85c136cf939889198daaa1ad318589e5ff13c3a0efa325f0f781eb08af8e8b8f20a6edcfe102e584d9851adce49dd727089492419801c9000601e7010601e5013ecd82bf01089dab3fc803030c000606d90106c8a6a0f5358f81c8e93eeace98d119ffbfc0c508cbca88893792a5affd40edf1ffe51c82e3a7d909cd9bfbd33893f7a3c741efc3f3af1d84b59ba30bd0bfe2e73a979b8adb43f2e7dac31f87d982b70fd787b18f3e9de2d98347f9afa8eb238ea0d0df11daab98a340a186c09749fcd38fff2591c4b7f312dbfd8bed41a2d8b3e14afea583c9269396abbd14dfa0f38143a5fc9af54d81c8eadd2896ba92d115e0f2e6cb44a7ce8ebf4e839adea729988c869b16e2c4da9545a9a0828932f3d8d6832707ebbd3ee503020089000001cf000501010344aebeb58d59a1b5b7e1018387a3bd890197fa9abfdd63b4da898178a7d18bd50589abccfd19fca2cfd172f7e7f2fb0187eadef5cf14ccb9b6f729bfb0b9cb0191fe83c6ef09ece785c333d2d58aeb48c5cc8dbf3386a7aad747f99eadab71df8cb2d30186d283b5a7528cc2fecb66ffba819f0190e5a886c708d48bc59b61cfd0e8c576c2c7eb9903a4a2acc1189799af950180d5ecbcb90195c8e3bf8d22aabe80b5379db58389019098faa6b30887dde58731edcbeaaf46e0c2ed8302d7f4ccad17caebcf8170c6b0f2ab2706fa973dab0302008902aa93a09b55fec7e0e75af0e1f7ff0c8ec7cecb69c7b0bdc71ae59694931fd7b0abab73abe4ebf7019d95ff8c9d4eb3e4e2e953a5fefa8104c3e4d0cd61fccdbfc9139ab39695188ccdadad6be181edf9018e80b990a13f9e9ee6ed4490b8fe850197e4edbed152e787c3cd0484ed9a9908f787b1b15ccbbbf1fd0186b5d692a337d3bbe8ef3cc5d6808701909a8ac0d34b9ca4c5cf019ef0d9869b01aca4b3b35580d8f3ff7eeaf394a53088d8eaf134faf382890188cfa7c2d51082f2f8fb63d7a7b9c7018dc1c1d9ed2706d3903ca70302008954e994a6a501949fdeafd96ef08ff6c10a89f7b3f501a2fe8796f93e97eed4ad18e8a09b95589eeaa4c977fa8fa9a31393f6e6d70192818af9bf2d9af2b6f321f29fcdf761a8e9d7ab3bf99b9e937bafe5a7c719ffa2e39f59b5ececd334869eb3bb73bce8bcef689495d3f303adfd91a701829b91a48f1db4f8e1c33d909de69d7cc6e7efd1579799b6b90196cde3bfed018ba590d6f126bef894a5018fa9db8d40c5f3e4c160a198e99b019fd7e2f2cf7aa894b9b715c1fbf6eb359da0fbc574d3eb84f90194af9089d32706bad63bfd0302008903030303058500530101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block50 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨229,1,false⟩],307,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block49 (.nil))
      36 1380 0xd05dc0181b5ce8f87028fffa1ba832d92c88ffb0495faccfaf704b9899f91e303c7d2f2bcdf01e4e69992d773afecbdd302e7e3eef39101f6adc29e8d13c0e8f48503fca8eddf81049fb7bff5ed03ae8193a0e901cb94b9f6e159de8da1dd02b4c0b0bba501c38a83e6a104babbdbfc9903c985afa79503ec9481be8102faddd4e8fd0197f0fbbef526bacee9f1029aeed19faf01a9b8a4caab04a0e9fce0a303afb3d08b9f03d2c2a2a28b02e18bf5cd877e9f9ca2ff0ce8efcdfb02819cf283b9018fe6c5aeb50487989dc4ad0395e1f0efa92ff7c1e4e70498dfc6cfe301b2f597c5a12705ddc64fa401e7000c03e20104a8869483cd7bd3cdd4a1049cb19af5c96ffed4c69d048587a8d9c158d4e2aa9503f9b2afcbbd4cffe99c9101b5979cc4bb0385c683958f01a9c2a3b6b702f9f18a878b019298b19aaf02e2c797eb830186c3b88cab02d6f29edcff4c9adac697029cc9c196eb40c5e1b8930290f4c888e7299bef9c8b01f9cad5ecdf1dc6f68e8701edf5dcdedb02d68d90878504a6bbf6d7d902cab896f981049ae6fdc9d502b38ea4dcf90483bd8badcd02a7b9abcef503f7e8929fc904dfffc5c7f301b3ccff98c704d4aaccb9ef01a7f8868ac302908fb9b2ed03e0bea083c104c8d5d3abeb2706b38c4d8d01e8000601ee0104bfd9808edf028aea8ff6bb02a9aedb85f304fce296adcf0384fcbcb49b508dcc9bf76ed297abaf03c285d2d38b04ebdfb0a6f902b6f0c08ed502d5b58b9e8d20c69b85e903b182ecccb57c93fcb491019ad8c7c3c903ee8c82eba53bc9e597ad038efda0bf8903adc1ebcec178d2fbb69d04898fccfce901d4a0dce4c501f2e5a7f3fd04c698e39bd967d095afc703bb83d0d7a303d9c89be6db01a4d9abceb704b595fd95830280a78cfcdf029eebd88c9704f29f93b3f30193d6c5c7e103e78a80efbd0485cecbfef501d0dfdbe6d102fab9b9babf45cac9a29b01efa4a6f6892706d49b4cb401e8000501ea011206010901d801000010dcbcfee148c9939d8549feae89cd13c6f2d7f14e9dfecfa517e6c39dc9199bde8a915188b4a8b56cfedfb7c736c7a485eb37fcbef2b301c583c0d73c9c8fb88b05e4d486af0799eef2f73f86c5919b48fb81899312c3c5d7b713f8e0c3ff4be5b6e2a31898b189d7508587a7fb51baa294c31b82e6e2e736f991f1f941d6c09d01f6f1ace539e3c7cb890696c1f2bd3e839890e13fb8b2fda90980f7cbcd24f7a2dadf5ce3f8f9835e9993e5cb27e1d8b3ef43d883c3810da0c891a52996f3a0b72707b081499c01ca000801eb010910010603b2018203030704000701d5013c95bcf28b48a58fb69760c4b4beaf6cd48782bb31ffaf9cf73e8f81e18356aea6e99b62bdf9ada768c5e2cfad74d5b593b915d1e5e1d121e1b8a5dd5eafd4fa996abfa7bea50bbbd88cbd17cbaad0c94a83b9cff156938c93fd6eb2b19c95039f8fa6a13fedabfadd4bfcfebee9649ca3c78170abf68b8d76b3dfad930ba0bdb79f23bfe2bfb72fcfb583c36c9dd1d7ff018aafe28b19a9d4eaa325b9a7aeaf2bc190d0b537d0e394c14ff0889cd95bffdae0e56287c482eb6e9796c6f7749effe8fd2707edb946b301c9000601d40103030303070038e5afb9e70185c4ffe30cb58c89db4fc4bdcdd72ec3e1a7c371d392ebbf0293bdf7b745a2efbbb329b2fa9eb16cc2abe2ad77f1f2eca5409288b2a11f91ac8c8d62a0ddd0896dd0a4da8135f0ba9ffd0ace8fe7c54dddc1abc1598d88b5b921ad9dfbb52cc1d5a143bbf3999d4eebbaa395178bcfe991768af6ca8f3eab8c908b49dad39a8311fae8dfff6be9a8b7eb3489bdfde73fb98587df07d99acddb66d8c1aed92ef8d6f4d53aa89dfecd02c8b3c4c961c7daa5c729e7efebc30df7facec12707f6c445ae0302008901d200450101000100
      (by decide) ⟨153, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block51 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block47 (.cons rankNinePacked7V6component_98Block44 (.cons rankNinePacked7V6component_98Block43 (.nil))))
      32 1209 0x806010a03f8010ed9a6f298a334bf96b6838f2dd5d69798e70186a6b4c3d3199995bad9ef3eff84fec4db3895c4dfdab30bc694fd859f1eb98cdefad5449efca2e5c13db5bc83fb9910e68ca1a68528f8fba7bca14edeeaeba78d47f5aaccbce51ba5fae9e7d13df8d8b8bfb911a9a8d5eaa50abfe8b6fffd30a5d7faeae948b8c78181851be9979eabf114ffd6ffc1c93ae5c6c3acb54dd8bea5a1eb21898ec2ccd71a9fcea3e2af4085bde7cd9b05e38dc7a3b72bc8fd8b8ea324dfbceca3fb4ac5acb08ee70b8384ebc49d30e8f4afaf8929ffb490c4e14fe5a3d4afcd10a2fc8fe5833688ebd3cfef48fbe3b5c5a5270dc505a303e901f1000801f901298a90f4f6eb39c188b8c5f703fcacbaa48f14b3a3fdf39b1093aecabed720caa68e8de341b89595abfb51ef8cd8fb8703d7fdb5a2cd148ef4f8f1d934fce4808ff145b3dbc3defd4193e690aab951caddd3f9c51c8681d5d7dd2cbcf999a6e90fa6a1bbba911fdd98ff899d40cb8886a7b55181ffc9f6c14ce28a96c1fd06e6b6d4d18927d4a5dbefa1388b9d9fbead40a6d981a5f350ddd0c4f4ff1b98f4c6d3972bcfec8aa2a327aff6d6eddf37e6ee9abceb02a2929c9b8312d989dfea8f1af4c5c1d1d52babbd85a0e14c99ac8cbef9069dd8cace850eb994acb5cb1ef08bf084d7278bc7d1ec9d270cab058b03e101f1000701ff010502a401060012a4dfb697f33996c99ee59f28a8f7a0bff74f9ae1898da354b1a6f58fff1cd1eb8e9dab0be4998ff88332d682f8c5af468ef7ecec850eafbc85f9b15c938fd7948924b3d3f0a1b529ca99dca49150bc83c4f1bd3fceb1c6cc9507eef5dfd9c14f92838ad4a917b2c7a3e1d506c4f5a5bcad2db6df8e89d932cda4fa8cb559bf8ee2d9e148d1bce4b4b910f280fdc1e524aaf5f1e8bb4b9cdfdab5e73aaf8ddc90bf02cfd1f59deb07e697e1a0c72ed881c9edf31deaafcbc8cb44dc99b495f758958ea8bccd20b5d2c1c9f90fc880c3a4d136b9eaabf1fd49f2dfa098d31293a3b9a5ff25cc98adccd5270acf04e503d30302008903030601fa000c1b01d7b393cb0107cbfc4be803030c000903b0018201000906010701cb01028dd2f3b704f9d3d4b304f9df98eb028de9fca704fa81e693028e8cc9cf028e988e8704fa98ef8303c49ea0e158a9849d58b4c8d503c4b5a9d158d795fd03c4d7f6f903c4e3bbb158ee9eed59befdf503c5bfdef103c5cba3a959d686e503c5edf0d159f8d48d5a8498c503c684f9c102908aab9f04fc8b8c9b04fc96d0d30290a1b48f04fcb99dfb0290c481b70290cfc5ef04fcd0a6eb03c6d5d8c95ae0bc855aec80bd03c6ece1b90290f2939704fcf2f49303c6f8a5f12708d2f5488b01bf000601d50103030303070005c5969a9d05c5ff95b105c7d18bd905c8ba86ed05ccc6eed105cdafe9e505cf81e08d05cfeadba105d09f98eb05d18893ff05d2da8aa705d3c385bb05d7cfed9f05d8b8e8b305da8adedb05daf3d9ef05e6b1968705e79a919b05e8ec87c305e9d582d705ede1eabb05eecae5cf05f09cdbf705f185d78b05f1ba94d505f2a38fe905f3f5869105f4de81a505f8eae98905f9d3e49d05fba5dac505fc8ed5d905fcc393a305fdac8eb705fefe84df05ffe6fff306809bbdbd068184b8d10681b8f69b2708fe87468d0302008901d3003f0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block52 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨211,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 314 0x5caaf986ff019fddbab7db77f8e8e9930ce1d5e9ef4af3fdbb43fdb5ae971c98e3dfcf5fcba590ab0181a4c5e8d9168db2e9b5019cf2b5caed31dba2cbc925c4c0df9568f7828ff14192b0c1a90184c4f1f2851cce8afc8d6080ccace9389bfadea17bcebc8efd6fb7daa2c904a0c7a3a5018b85ca84dd1feeb785b941c7d7dde70184fa998ec35d95c7bffb01a0c888f0d70194b1a784a3299a9484ff01b5c2b6b744e883e79366c1a4bfc101a9f3e5f09d01828f94a1d516f881a2b138d1a1fadf7c83e3abbb019ddd8483e92705a3eb3a96030200890303030301db000852010acf0784008203030a9006f90c00081601098906ea0400060a0108af06dc008203030800051201d706cb0300051201c506c70300061201079c06c000820303078d06bc00820e000701010306bb06ab008207005b0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block53 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨211,1,false⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block52 (.nil))
      46 1150 0x2ee986e1a730aded9da333b7ba959b34fca0d1973cd4a0fd833e9987b8ff41a2d4b0f742e7baecf303bf82faf10583e9b6ed088db6aee509d29ceae111aa9d96cd12ef83d2c915f8d0cac117bdb786bd2d80d1ce852ec5b88a8131cf8581f93393ebbdf53aebebe9e13cb0d2a5dd3fba9f9dd540ff85d9d101d6cde7cf039bb4a3cb06a5819bc307e9e7d7bf0fc1e883ab1186cebfa714909bb79f15d581f39b56c2a0a199588786dd955b90d3d58d5cd5ba91891dad829f871ef1e8db835fdf8789812707998943f501c9000607b3010303030348c988d90108f799429c0e000610012bc292b50108c18b41b503030c000801f6012bfcc0cd0107c68f3ff3030300893bfaaadb01079bde3eea03030089018d91e2bfe3019783baa0cf13b794baa71da8ec9b934ee1a2ffaf58d2fae09b6cb6aaa1f376a88282df2fc9839f9539badb80814d9e8ac1d9578fe2a2c50188c89986e10192b9f0e7cd0eedcb81a518dfa2e2910be79a85f915d8f1e6e529bca1a8bd33adf989a964e6afedc56ed887ceb10182bbb79089018cad8ef0f545ce908dab4fbfe7ee9763a397afef6d94ef90db079dd0ccf7118fa8ade324f2d7efbb2ee4afd0a77fb58694dd0189a6ddf5c905dab88fa10fcc8ff08d609ce6b4c36a8ebe95af23afbfb1e5270781993ebd01ec000c01e001018ea7eecfc9019ccf92cb8d19c9aa8e9527f0ce89d96fb581f3ad7ddca5eef1019aaaede5f908fde1adbd1091b3ab9f1eb8d7a6e33b879f9deb49aec399af0190f2f78383019f9a9afec71c94b2c1cf2abbd6bd93538d9dcacb61b4c1c68f7e8389bd97018caaadb8db349ab0eeaf42c1d4e9f35f909ce0fb6db7c0dcbf74cb92daa10182f2b6d5e5019fc0fecced0e93f294b155d8a5fe8563ffc9f9c90180ce91f0d1018ef5b5ec9501968987e9f704dbfbb1bb21aac3a8c32fd1e7a48736e5b9a1e9458cdd9dad4ca0af9b8f2706a78a3ceb0302008901d8000a010103e5cbe9d54ebde4f4c93aa0f9aeb10184f992b9a501a797d4b7e948a2cfe6dd3485e4a0c57eddfdabb901a48a89f0f34595859fe730f899d9cf7bd0b2e4c3019deef4e3873ef9f091fb2add84cbe375b59dd6d70191b8cac7af32c3c5f6a31ea6dab08b68fef3baff018b9db5b9c32ca8b0e8b7188bc5a29f62e3dead9301888feaf2cd299ae6a1c114fdfadba95fd693e69d0181f4d5e4e122ffd193d50ee2e5cdbd59bafed8b17ee78b9deb1ff286ccdf0bd59b86c756adb491bb7bd9c0d6f51ce4bc85e94290c8cba32705d2df3b8303020089030334f1e0fcdb0182c5e3e7a772ccb9c4bf14ff8cb78b42e0badc870190b4bdc6d30180bb93a3eb22ede696b7019fa8bfc7dd41db92baa931e1e897c17fb5eb828d01f5e9af894fc9ec99d53fd0c1f6ed018da4c4e1b91dd39cede16ba79fd8ad5badf5b5c501a981f8a0912bc1f6cd8d7995f9b7d9699ccf94f10bcfa287bd018889fbb8e32abcceabaf1ac3a488c76897a6f3930195f8d5988f38aba88adb28b1fde7f3768680d2bf479faa8be50194f3acf6b10184fa82d3c927acd5c69501a3e7aef7bb469a81ea8717b3aba3ad2705bbee3ade0302008903af00590101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block54 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨211,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block53 (.nil))
      41 325 0xe06010c02a7010000030305efce0fb9090005090181800ee7040005120190ea0e9e0082030302dab90df20082030306b2880db400823eeeb682cb0106c4d249ac030300890028000701df014c98f5f3f16684c082d528bba1fc9d42a6ec8b8152a0acb0f56c8bf6bfd92ec2d8b9a148aea2c88555a487cfb76f8fd1de9b31c6b3d7e34bb1fde6c75babbe8cbb03f6d5f79f37cdea94e751b9b4a3cb67baab86c31085c2f1a743dcd78eef5dc8a19dd36dc1e1c3c7168cf9aeab49e48dcbf363cfd7dad770c5bce2891990d4cced4ce7e8eab566d3b2f99905acc0fb8d1f988b89f152ef9fa7b96cdae9b69d08b09c99cf229be6a8b355f2fac5fb6fdec4d4df0bb3f7b891259fc1c6f53295a6cea72706d19f48a10302008901cd00072c018201000806010700020009010103428580d7010a91c244ae03030089030311004f0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block55 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block51 (.cons rankNinePacked7V6component_98Block50 (.nil)))
      24 1015 0x3030303060039c585e0f293069ec3b390bf26c1b3fccd9736d2eca1abc33a90b4839f10cbc8d8e1cb30eeb9a29ea340fff1c6fccf05d0d386ebe515e28babca913684fbf586e902deb9c7a5950ffdd8acbcf1208f90d19b9d40b2819ad7f50d8bbeecf6a124d7e2f7df8934e99b9cbdb511d49193ba8d21e5c9b898b92f84e89db0953f96a0c28ec11c8196b98b992c92cedde9c5349baaf098db74e8c2b7872197d98bf3df31a991b0d28b3ec8b095e9e70ba1ede888932bc4deb1c4eb3bd696d6a39726f89692ad10b8b0baf0d930dba184adb140ecd9a98bdd05bdbae8faf315cef38dd99f1dd7cfa088b52714fd0696048b030200890303060003037f8058c40082030301d6ef479c028b00050901a6ca32e10082030302efaa27e9008216aba8fa8102f497abada51cc0b893ed02faacbac79128ead6c7c50386d6d8fae92effe5e1b1038cebe894d5328aadaea7038ff6afe1cb389fbcc89303968bbefbb744c9dafbeb03a2b5ddaf8f4adeea95d703a8caecc8fb69c8b696f303c7b4b8ca976fddc5b0df03cdc9c7e4837c87e3e4b703d9f3e697db01829cf2fea303e088f5b1c70185a7bacb9903e393bcfebd018bbcc9e58503e9a8cc98a90197e6e898dd03f5d2eacc81019dfbf7b2c903fbe7f9e5ed01a186beffbf03fef2c1b2e301a79bce99ab048587d0cccf01aaa695e6a10488929899c501adb0ddb39727038682559b01f4000601ee0103c5a3b0c3931be7a885bf01f3a08c8a9702defcbe8cc302e4b1fdd89f03d08eafdacb0192aed99fa301fe8b8ba1cf29ad8782e5019589b9859102ecc29d89e903d89ecf8c9503ddd48ed7f13498869a9d028bd0ea9ef502f7ad9ca1a1029bf1a982890387cddb84b549ee84c98d01b5cab6cbb901bafff6979502a6dca899c103fe958c9e9954d983e0c5039593ba81db0480efec848701c39095c8df02aeecc7cb8b02b4a28796e7039ffeb99993629ee2ddeb01cdfb94e097048eb5cb81ad64f9c2c3d902bcb2a6c8b103a88ed8cadd01d3b0d4abf302bf8d86ae9f6aaf828fb52703c5fa54a401e8001001f6015bb8b2b89d02dcd9eadfb102bec3a2add91f8ba1d4ed01e3ffc998d103e5a181bfe503c78ab98e8d01a7d2b8b5a102a8a394c8eb08eb93efff048bae84bea701ebf683e5bb03b0eaaba99f0191b2aad0b3739be29edb02f4bd9ac5ef01a19f9fea8703a2c0d8919b0384aa8fdfc364f28f86d702a9e6b6cabb0aaeb5f1cf048cf1a6bff701edb9a5e78b02ee8a81fad54ed281a1e930bbb8f09102b1dcf197a503f6d198db8901d79998829d01b982cfd0c503baa487f7d91a9bab8ba3029bbce3b2b701fda69b80df03fec7d3a7f35ebef6bbbd02dfe0aee2d103e0b18af69b2703ff9a53b10302008901ea00070b018203030704002e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block56 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨199,1,true⟩],685,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 100 0x3030dc707e60600060a010c8507d404000826010ad507bf008203030ab407b90c0006120109e607b00082030309cb07ab0c000a0e0108b907950400081a01050a01cf06ff0300060a0107b706fb008206000701010306f706eb008207005b0101000100
      (by decide) ⟨342, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block57 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨199,1,false⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block56 (.nil))
      47 942 0x3c9ebdd1010880b141e6030300894af6d6f70107d3b840d90303008952b7bac90107b7a640ab030328000a01db011bf2f589fd37ccffd8916f8194f4b9018adb9fc2cd7ece87c1b103d8c587c53b8cdaa3ed56e6e4f28119ac83d58b35868ea39f6cbaa3bfc7018894ae8ddb7c87968cbf0191d3d2d338c5e8eefb549ff3bd8f149ea0eba72ff8abb9bb67acc0d5e3018386cba3f776f9b3a2db0192d3bdf0ef33b88685974f9290d3ab11d7afb6b52db1ba84c964e5cfa0f10180bfd9ef8574b2c1ede901908cccbbfd30f194d0a54ccb9f9eb90f90be81c32aeac8cfd7629eddebff7df8e8ba9340be879d9d5c9891ebb11eddb0cebb2706d7e03ed201cf000e059201298184fdf96df0a3e6fd57ceada185019cbdcc8a8914e8c9cf9d59d7e8b8a143b5f1f2a90188a590dbad0adcabf7ef4fcbcae0f339a9d49afb7e98f383ff0196c4a4e1933bb38fb297259198ec9f6a80b7d5a36e93ae83db138298d4df019ce0d6a6e741cfc0f7eb59faf2d4ff019eea91be830188c89af88b2db785c98f4feed4fdd10194ddf3e6d57ebbfda0dd23aae7f1e13bd699cef50180c5b8b7f96aa3c1f2810f92acc38531c9fbf7c776b99ae0cb6097a49ad305868eebd727bddea0996cacfd899d018ee4ccbddf2705feaa3ce301d2000603b2010193e99ab7f709fefcb2b339bbcb87ab5199f2b1e726a8f1d6933e879980cf6dc3e7d5c70185a28f808340acfffda1588ba7a7dd0187c7f5fcd5019fa69da79174b59ccbbd018c93c3f5f91a87cd9af131e5f4c5ad3afd90b7f552dbb7e2b101829886b7a90199f6ade1e56f85ad86910186e3d4b0cd14d7ddd5c52cb6858081018989bbad9f01a0e7e2d7db2edbebfcd346ba93a78f1bc992cbbb33a7b9f5f762e488caef7ac2aff5ab35cda0f2c94dabc89d857ce896f1fd0194c6be9cb94fd1af99d767afd6c49322bac7c1b12705e6883cbd030200892391d0fbeb019a9195bef73edecf858f1185abe89b75f8cb97d7489fa7fae30191c5c9a0fb63eca68487019fac88a5cd71d2e588d916a09ecef1018d9fe391fd4dba9ae1b91fe0f7c4c5698798eadd3badf5cde94eafa7b99120d6849c9d69fca5c2b53ca382a5c101a196a1d4fd73bcfeb889188ab7fea1018f89fcc1ad25f0f782f3019cf0bbc5ff41bdf58c9713e4d1efa378d7f19edf4afece81eb0194a4efa88366cbcc8b8f01a28baeacd574b28b8fe118ffc4d5f9018fff89998526e683dacb019de5c89dd734ccc2df9d2705cccc3bf30302008903b0000b01010311a8088800820303108507fa00820303030313005b0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block58 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨199,1,false⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block57 (.nil))
      47 371 0x30304d5a314a40700050901ed9f139c0400051201faab12cc040005120187ac11df0082030304f79f10e10d00050901b18410a90400050901c6e50fc40400050901df8f0ed70400050901dee00ec30400050901f6940de90082030305fba10dd800820303110006028001069be20cb00082030301bafa9cb327c7d08bdf73e0fbeab720f8cb99e366c2f286bf13dac1b5eb5ff3ed94c30d8bbcc3ef5cccaadbc509e3fa8af155fda5e9c90394f598f548df9c85d16eebf1f4fd42909793d5689ced83812184fed9e94791d4c9951ab5f9e7ed40c2cfd7990d97f083f533a4c5f3a106c8eb91f92cd5c181a503a1a8d8fb29adfec8a775c7aaa6ff22def9d6ab68a9a0c38715c0eff2b361da9bd18b0ef1eb80b75eb2d9988d0bcaa8c7b957e3d4a69104fba3d5bd54bc91ed9301d3e19cbf5194cfb49527069bb745f7030200890000030303034a8ae1cd0109bc91449801e6000610014ca7f5d9010982e143ae030300890e000501010301005b0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block59 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨199,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block58 (.nil))
      26 553 0x400050901b8d34ff00400050901dd8041e90082030301eecd3ccc0082030302909934b6008203f3d0abc39701e2a9bbb2d301e9b5f791cb0481e9a3818701fedbaaaeb304978ed69def049e9b91fce7028cf4a1eca30184a0e9e481039cd495d3bd03a3e0d1b2b50192b9e1a1f103b98684cf9d01a7df94bed901aeebd09dd103c79efc8d8d03f8f69ea5d501e7cfae959101eedbe9f48904878f95e3c50284819d90f1049cb4c980ad04a3c184dfa502929a94cee10189c6dcc6bf03a1fa88b5fb03a986c494f30197dfd484af03beabf7b1db01ad8587a19701b491c3808f03ccc4eeefcb02c3f1b6e7a932cac6d6e539d782b5dd02d28aaea59901c9b6f69cf703e1eaa28cb302d996ea84912702f7aa52da0286000601ec010498c8ec86ad61b7b9da8102dacae981a903d794c0d4fd0492a9ecf7a15b98bacaf502d4abe9f29d03d0f5c1c5f101f5ace8afdb02f1f6c083af37aee5aad701b3f8bcfeab01ef8de9a0cf02ebd7c0f4a3318fe69bcb01add9bdef9f01e2cfeb82b702df99c2d68b24d1e7fdb301a19bbfd18701dcb0ebf3ab02d8fac3c6ff1eb2e8eea7019afcc0c1fb03f38ef1abe53bfdbeffb902b590eea6e103b1dac5fab503eceff29cd935debff0ad02aef1ef97d503abbbc6eba901cff2edd59302ccbcc5a8e711f4ead08f018ebec2a3e303e6d0f38dcd2fbfc0e1a10387d1f1cb8b2703a0f351fc030200890001eb001506010303070003030000030304bbf015c000821100310101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block60 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],729,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 104 0x3030dc5088c008203030d9008860e000612010c9607fb008203030bed07f50c000a0e010a9407dc008203030800091801fd07c200820500050e01dc07bd0082050007010103088507ab0500070a01d507a000820303030307c7079d008203031100590101000100
      (by decide) ⟨364, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block61 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨193,1,false⟩],569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block60 (.nil))
      47 1115 0x30303031fa8cabeeb2aa4a4fff7409bda828f4b97b4c39b018281f988d7018cfdd3c9e310e7ed99fb1be3c7db876aa882d4cd75a3dd95d9018b9b9297f10489d1a6fd3af495ecb945eff0adc55be7a5afdd66e2fff0e96e99d7ce917995b28f9d018f8ce791b507fba6a0c13ee5eae5fd49e1c5a7895fd8faa9a16ad4d4eaad278bf4b1f33287cef2ff47ff83f59752fadeb6a30189e5a2fbdf02d3e28aeb18cb978d8323c6f1ce8f728bacc7d57d878788e171a0d8f90becfb9a855ab1b693cb65ad90d4d721e4b09c9d2706f2ad3fce01d1000e04ff016ec0c1fecf6af3adc9eb63d984e0a3608bf0abbf4e8a8aa3cb4abcf5eee743a2cd859f3fd5b8d0bb3deeeeb6893aa1da81a53387b197dd2fba9ce2f91db8b6db8519eba2a6a112d0f9bcd90f83e587f577e5c6dafd7498b2a6996cfe89bcd169b0f587ed57af8efff953e1facb954cc7d1e1cd48fabdace94793f392b743c6deddd33cacb5f48b38dfa1bfa726ddbbb7b32390a782cf1bf5fe998718a8e9e4a316c29fc9f112f58b958d0bdae2abc5088dcdf6e106a783dcaf02d9efa7cb73a58d99270696933ddb01c8000603a90155e485f8c17cbb9991e52d8dafb8ad53e4c2d1d178bc92c48502b795d1a94fe5bc83f176bccf9d953bba90e3e76291a3fd8b12e3baa3d339bacdbcf75e929dafab0184e9b0c8cf35bbc6ef975c92da88bb06e6a6bab32dbdb9d3d77aebe0869f04e6e393c329beb385f75095c69f9b67dcc5e327beefdf87018998c1b1d91393c4befd60c1eaf1c5018798fe8ae90f94bdf19d35ebd18ac1018399f7bd890d94facaad6eeecc9cff0195c5dfb6a34697f5dceb6cef88f68f31eccabce158c3ddd6851dc19f9cd72705fd913db50302008946b58bafed0180beb181c154f0caece9018ef9f0bebd71e7c9e6e10c90be80b50180a389a3dd1acbfdbdb10187c0e9829b21e9dd9bef0195fca8bf9730a59cd8eb1392f6818f4d9c9bd2e321ceb5be8b5bd7db8fdf69f7f2eef704a0e788cb78b3b2abf312dca6c5c70195aab1a5eb2fd3a5bfbf0485bfaae73e8ee4fcbb0ba39f89a545acc4daf919dedec6a153e88497f536d5ddc09970df8391ed45919cfd957f9ac2cee94caefcdbd30186b8a2ada75aeabc98cf0194f3e1eaa362889bf78d019c91c1c8e169a5fbd5cb2705e2ef3cea03a3000601e201030302000601e60147f5c0b9bf7fd5afec9b47ea89ebd37fc9f99eaf47d39ccffb7fb38c82d747c7e6828f7fa7d5b4eb019b97cd8e992bccb7daf5019b8c96c0ad2bc1818d89019af5a9a4d52baa93f1b1019ae9f2d6e92b9edda3c5019ab0e1d1cd2ae5cc9ea9019aa5ab83e12ada95d0bd019a8ebde8892ac3a8b4e5019a83879a9d2ab7f1e6f946a7e9c0a77e87d8f383469cb2f2bb7dfca2a5974685c5d6e37de5b589bf45fa8f88f77dd9febbd30199c9f6958129fee0e1dd0199bebfc79529f3aa93f145e3a1ed9f7dc3919ffb0199b388f9a927059fe63bb703020089030317c808d2008201e0000501010312c908ba0500060a010fec08a50082030303030a005b0101000100
      (by decide) ⟨284, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block62 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨193,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block61 (.nil))
      46 545 0x30304eada12af070005090186d2119904000509018d8610fe0400050901a0c510830082030305a5a90fed008203031100071801d0ff0e8f00820600050d01dcd30de2040008180105f6c50ccb0500060b0102ffc60c8d00820700050101034d86ecb70108a09d42e80303008969c590fde70785ebd9e354888feddb7ac9a1f7d7298e8dcdc34fcf9fd7bf13d18cbdb73a929ec7b34db2e7ccb173f3f9d6ad37f5e6bca55eb6f8c6a10cfbe49c8d33bcf6a6890180bf9aba811dfff595fd158e94e9c53bcfa6f3c10188d1cb87b92692a5e3b55dd7c8e7a1018498daf19d489ac7d7956edbd9e1910181fca2e68f1fbcfdc28b6cbfa1d68309fffcb1ff41c59fb5eb6886b1bfe72c889ea5df52c9b0afdb65e9f9b4d903aad490d550acf8a4cd76ee8aaec9018e9c85c727cfae8fc33aeff794c12706948341d801dc000601d30160d6d7dad93efbdfa2dd018688b6b6e564adbdfee946a9abeafd24ceb3b3816bdb8ac7894a80928f8d7eb3f9f58f5cd981bd9319a390cd9b01828ae0999f6486ce85b342abd5cdb70189b8ace1bf67ddb4a9c32fabf6a5fb0dd0fdedff54ddd582873382dcca8b14fecab69f7de69a82a33ab0a992ab18d5b0daaf4d8998c0b12baea088b572baf79cbd50dffee4c132dbecd0d51180f498d9588dcbace136b2d2f4e56ae6badae7498bc2a2eb05d5d1b2f36ebda0fef718aec0e0f901819690acfd2b87b08eff27069ff641aa0302008900000303030301d700590101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block63 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block62 (.nil))
      35 139 0x4000701850182030361e156ae070005090186b655030005530101f8d438d70500050901a3ff2fb90082030302e4aa25d800820f000c06010303030307000000030303d0c31bad0082030303ecb919b4180005090185df17e2040005090192b916e80400050901aca715c60400050901c880148f0082030304d4d813be00820f00430101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block64 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨163,1,true⟩],1087,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 101 0x3030faf0afb008203030a000a4a010dfc0ae30400050801de0adf008203030d9d0ada0b00070a01d20ac90300060a010c900abd04000a16010bad0aaa008203030b970aa300820e00090101030acf0a95008203030ab50a8f0082030311005b0101000100
      (by decide) ⟨543, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block65 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨163,1,true⟩],909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block64 (.nil))
      48 79 0x30303032ba10cb708000a2a010c220117bb0bd90082030316a10bd20082030315a60bc51400081c0106160112990ba60400060a0111a90b9b00820600050101030ffa0b8b008207005d0101000100
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block66 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨163,1,true⟩],733,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block65 (.nil))
      47 114 0x30303d8e90ff70700050901dac70fe00400071401dbba0fb50400050901deb90fa004000b0f01dfed0ec50400081c01060b01dd0de90300070b01e4c00ddc008206000701010302dccc0d9d0600060a016fdc0cfc0400060a015bc60cf100820303030335f30cc9008210005b0101000100
      (by decide) ⟨366, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block67 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨163,1,false⟩],571,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block66 (.nil))
      47 94 0x303030302f6d019c109000f270199d815f00400071401a0ad15b40400050901a99414c50400081c01071601b9aa12e20400050901c1811297008203030800050b01caba11b30400060b0103cb9210db0082030303030b005b0101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block68 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block63 (.cons rankNinePacked7V6component_98Block59 (.cons rankNinePacked7V6component_98Block55 (.cons rankNinePacked7V6component_98Block54 (.nil)))))
      38 826 0x1d9aab88bed0142e409d505820d0008150101899de4b295013bbd099504f3030300891100150601053b0106000200060601050682018203037ed957e60700050901aed756fc0082030301c5c94ca90082030302af81308b008218000506010701f301049e95ecc6d101d585f2b0b56df3c383fd02cff18dede102e3c9f9fed51ab9ffe8b903deb595bc810195a59ba5e50286a480dad703e8a1cbc4bb03818f9c988337ffa281e74bd88e92db02add5d8fcbf01c6c3a9d08703a8c0f4b9eb0281cdee82e303e3cbb8ecc702fcb989c08f33a98fa9f34781fbbae702a8ffc6a4cb01c1ed96f89303a3eae1e1f70494e9c796e901cbd9cd80cd64c79dd49502c6c4e8bdf902da9dd4ceed118ddab8d103d588f08c99018bf8f5f5fd01fcf7dbaaef03def5a694d302f7e2f6e89b2ed2fcd1ff019fd1e286f10381cfacf0d503f2ce92a5c72703d8ec5201e6000703e2010303030307000381b3b59afb03cbe197aec715c685d5df5ff3e7e9ab03d3d8d2cba7049e86b4def367eba3868b01b2998599d701d7aff6a3bd02a1ddd8b78903b6b99cdea10480e6fef1ed02a9d593d3e902f482f5e7b50488deba8ecd0895c6a29903ce9fceb4c10498cdb0c88d62b29eefa501ace08182f104a0c4ebe4ed1ffbf7f8b901b4d7bc9fd101ff859eb39d02a49c8fbd8302eec9f1d0cf0483a5b5f7e702dcc28bb302f6c1acedaf03c0ef8f80fb0ad3fda8935581dfbbdf7a98d0c5c501c4c6b2d99102d9a1f780a903a3cfd993f503c8e6ca9ddb049394acb1a704b8ab9dbb8d2704cea850a901ec000601f00102c5b9ebe6b902b6f4d2c1bd0299ea9ff7c5028ba586d2c901c2cb8899dd01b485eef4e10196fbbcaae90188b6a385ed03abf5eef3af039db0d5ceb30380a6a384bb02f1e189dfbf02a9878ba6d3029ac1f281d701fdb7bfb7df01eef2a692e323a9c48d9b14e4aae89f04cd9ea99ea704bed98ff9ab03f5ff91c0bf03e7b9f89bc303caafc5d1cb03bbeaacaccf0189e5c79a917ba0adf5955e95fbab9d4fd0e286a106f6e3cdb504cdf5fba8b904b0ebc8dec104a2a6afb9c501f0a1caa78701e1dcb1828b01c4d1feb89301b68ce5939703d9ccb180d903cb8797dbdd019982b2c99f2704efbd4fcd0302008901ee00490101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block69 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],1215,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 79 0xa24010fc50bfe008203030f8e0bf50c00080c010e980bdf04000612010822010dbe0bcf04000814010cff0bc4008203030cc40bc000820e00070101030bce0ba10082030303030b00590101000100
      (by decide) ⟨607, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block70 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],1031,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block69 (.nil))
      47 109 0x6160127ea0dcc0400060a0123ed0dbb04000814011ebb0da4008203031cb00d8e0c0006220108320117fa0cec0082030317a30ce50082030315ef0cdf1400060a0114a70cc70400060a0113800cb6008206000701010311970c9b0082030310e30c9100820f005b0101000100
      (by decide) ⟨515, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block71 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],857,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block70 (.nil))
      48 89 0x50b01938c10be0400070b0196a7108a0400070b0197c00ffa0400070b0198dd0fbd0400070b0199950fa1008206000e0101061c014e9b0e950082030342a40e8b008203033ab70df8008216000501010301005d0101000100
      (by decide) ⟨428, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block72 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨157,1,true⟩],677,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block71 (.nil))
      48 103 0x71801dfee17bf0400072101eb8e16a2008203030800051401f0a114f20400051401f8f314cb040006140102fda414820082030302fc8413e00e000b0f0187a512c900820600060101060b01d111b60300060b01038fcd11a00082030303030b005d0101000100
      (by decide) ⟨338, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block73 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨157,1,false⟩],509,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block72 (.nil))
      47 96 0x723018ced4a890400050901b3843b900082030301befb36f60d000c110101f0c4299705000f27019fff20bd00820600051c01a6a01fb90400051c01b2a21dcf008206000b01010302cd811a890082030302d5e818f9008211005b0101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block74 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block68 (.cons rankNinePacked7V6component_98Block67 (.nil)))
      46 105 0x2001206010560018203035dfb4eba008203037aba4de20f000718018e834da1008203030800050b01d3d335b10400060b0101f2a22dd8008203030900061f0102a58224820500050901c5a01fb50082030302ced41e9800820f00050101030100590101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block75 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩],333,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 79 0x854010cc2bfb4d9012abe0b8406fe0c00061c0105d7ce93f926db8fcfd70cf3dac59d03268b0acf06f3030300891a000a2e0116300107080107070103030303040006060103030200150101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block76 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],315,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block75 (.nil))
      22 95 0x6018601081c010303020012060105080182010020610112d7d4e1012f870bb207890b00072e018cdab0db012ba00b9107840b00061c010bd0a9e7bb188eb6edb522c8eee9e70326e30adb06f8030300891a00050101030100250101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block77 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨283,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 139 0x30303030400050a010a0e010704010000030303030300030306a8b6aa8b0132cc0c8507b41600061c011a8ad5dbeb0df087d78504d082c7d7032dad0bcb07a81600063e01030305b898afd50127e40b8d079b030300890790c4dcef0125ff0af407960303008916f190cfb924b7ddcb9718b5c2c6dd0324910adf07900303008903033e003f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block78 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨277,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xe0e01050a010a0e01070401000003030303030003030984fcfe850133d80c9607bb1600061c010890c4c3e51e89b5afab1590fdd6b9032eab0bdb07ae1600063e01030308ddb09cdb0128d20b9d07a10303008907d0dcb7e10126e90b83079c030300890e97a2a9b70eaeafe2f91ce8a6a2d30324f60aee07960303008903033e00450101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block79 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨271,1,true⟩],277,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 123 0xe18010950010a0e0107040100000200063801030306c2c88fc70134ea0ca707c20e00061c010b86a2ada71bd0dda3891ef99ca183032fae0beb07b5030300891a00080101030007f383c5fb0127d70b9307a30303008905f8aca8cd17898fdfc313b8f89ec10325de0afd079d0303008903032e00470101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block80 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],253,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block78 (.cons rankNinePacked7V6component_98Block77 (.cons rankNinePacked7V6component_98Block76 (.cons rankNinePacked7V6component_98Block79 (.nil)))))
      42 147 0x60c010507010710010a018401067e011cbec4c0bd13d1a2d4d311eecf8bf10328b00b9f07a903030089000021dcd1a4af1fdbd9edc10ac99df9eb0334900bf607a3030300890ab3e0ccc30131e20bdb079a420006120108d0e1d3b1012ddf0bb907950c00061c011fd9c3ac9118d7ffdebf089daaca950329810b820789030300891a000801010300030304004f0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block81 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨229,1,true⟩],293,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 131 0x30302000720010a0e0107040100000200080801064a01030317a7fae8950bdeffe8fb03f4fff8a90338860cf007ec180008480106def5f4ab0131950cac07de030300890488c6ce91012efa0c9007d91c000624010000030300051f0112dae8b89312bfaa8cdd06958e849f0328a70bc107c903030089030303031e00490101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block82 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨211,1,true⟩],311,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 151 0x60801070e0107040100000200060801082801030303031099c888f30fbbea96fd0593f8dcff033cea0db508881a00054401095d01059cf993d70132fb0cd107f403030089148ff5d19117d68080bf07f28080950330bc0cb807ed0303008908aebdb083012df60ca107ea3600051a01d888b6e5059abefaab0b969996b9032bdf0bff07e3030300891900070101030100490101000100
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block83 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],213,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block80 (.cons rankNinePacked7V6component_98Block81 (.nil)))
      26 39 0x30302000c0a010c40010530011737011824010303030300050501030303030400170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block84 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨199,1,true⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 148 0x2000a019901060801084a01030303030bddcaefef0bf6e69dc10bfbebd9eb0340bf0de8089c1a0008240104df8bb5d10138c90d9f088d030300890883dfe3a30136840d8108881c00052201073d0118e9d0cec90df9a4df8716bab3c6ad032eb00cac07f71600061c0112c48688cd0cde9697c316c9b4b6c1032acb0c8007ed030300891a00050101030100490101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block85 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],199,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block83 (.cons rankNinePacked7V6component_98Block82 (.cons rankNinePacked7V6component_98Block84 (.nil))))
      24 36 0xb40010828011f3b01061001050e010910010301000707010303030304002d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block86 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨193,1,true⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 164 0x2000a01a5010608010801930106018e01030303030780c1deb7013aaa0db908981000052a01aaaedcb50137db0d9b08930303008907ddc8a9c30bbac893ed0c99fba98f0334fe0d81088c0303008906b7c1ceb901329a0ce808880303008916c3d6eebf1791b6e1b107db92a0bb032fe90cc508814f00061c0112aa86eedb0cb7d8c09515f699e987032bf50c9807f8030300891a000701010301004d0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block87 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],165,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block85 (.cons rankNinePacked7V6component_98Block86 (.nil)))
      22 37 0xb1401083a01063401090801080c01080101030100151a0103030303050500180101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_98Block88 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block87 (.nil))
      31 141 0x30303030400062f0105b6bddfc70141fc0eb008cf03030089079596d7a102a7e2af078bf7cde5033edf0e9408c82500093c010013ccbfd4b513d7e6cddb06c7f7c4c90338d00dd208bd1700061c010dfb8f86e906d8acf0e709dfa8d6cd0333ff0da108b2030300891a000501010306a6e4b4f9012cf80cd508a0030300890303000003031700390101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block89 (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],127,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNinePacked7V6component_98Block29 hcut02) (.cons rankNinePacked7V6component_98Block28 (.cons rankNinePacked7V6component_98Block74 (.cons rankNinePacked7V6component_98Block73 (.nil)))))
      25 81 0x100050401150601054a01060000000400071201820303030350984bea008203030d001e01011028010701010375e3f6f9870163f00bb505bf030300891100090101070a010303050300060101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block90 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨113,2,true⟩],359,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 1997 0x303018afadab49b129fe0e5cce704a88d9195ff15bcf39caecb0ae2b1fed9c71bf79889f2930dffc4b5bbab1f94aac0d3f70fce8dd0ec9d20e2f3dc84e912eba087ce8124808692e6cd19a5c4f591c92abaab80aa951cc2d7abf3ad2dd7bdb78bf92cd4b3bddca10dc7f9de8ced2ff1c5f4be8510e58c94eed1068acaf799cd179fb182b29909a7ddadfbb11abcc3b993fd0af6a6c9aca31c8b8cd4c4ef0e93b9808e871fa89f8ba6d314cdddedd1cf25e2c3f8ea9b17eaf0a4b3b328ffd6afcbff19b9b9bfe4a52ace9fcafcf11cd6cbf6c6892debb281ded51ea59591f6fb2fb9fb9d8fc71ff3deada7ed270b8705dc04c801f3000c05eb01199195aecec929ccffd9a38d16abeaa48f9526e7d4cee3d910e1948f90ad219cfeb9e4f10dfbe984d0f91eb7d3afa5bd0cc993bfb19f1d84fdea85e309e3e8b4f1eb1a9fd2dfc6af0499929ff38314d4fccac7c701b3e795b3cf11efd1c0889327d1f9ebb3cb03f4fa8bcb8f24eccee0f497018fcf818bdb1fa1f8cbf5af2fdde2f6c9f31cbccdc1b5fb2cf8b7ec8abf1b89f7fc96a12bc5e2a6eae518a4ccf1d6ed28e0b79cabb112d9f6dcd8852395e187acc90ff4cbd298d120b0b5fced950ec1f68cf8f71efde0b7cdbb0bdccb82b9c31c98b5ad8e870aa9f5bd99e91ae5dfe7eead08f79ff7fa8f2708e705a704b901f1000601f70111c9808ba2fd34a9e7b1ad910ea6f39c83b93187dac28dcd07e2d9bdc4b12ac3c0e3cec504c0cccea4ed27a1b3f4af8102efc696d58b25d0adbcdf9f35afdad894c722aea0cdbfdb2eebc0f9d5bf1bea86ef80d32bc9b48ab5fb18c7f9ffe18f1b9ef3de98a7089db9d3c3bb17fce6eef8e304fbace4a3f711b8cd90b9db3499b4b6c3ef0e96c0a19a9730f7a7c7a4ab0cc5b9e9cab52fa6a18fd4c909a3acfaaaf12c8494a0b58502df939bebe925bffac1f5fd359fa7ddaba5229dedd2d6b933cea1a5dbc320cce79b86d730ac94b6bbff1daadaabe7932edb8dfeec9d1bd9d3f497b12d8a87c79cbb2707f9058e04b401f1000601f7010dccb3fc91d136bfc69eb4b519ceb9b4f7fd0b95f38099e131d2c4a6c4d52399fdf1e6b906a8f188aa812f9c83aacce527ffe0909dd719c799dbbfbb3481e5c9848325c99f94a5e714da97e3cfdb06a1d1aef1bf20dc9d9cb68712a3d6e7d7eb25badfe1b4e3178299acd6c731bce59a9b8f23849ee5bcf3129597b4e6e703dcd18088cb1e979cedcd930fded6b8eef708c2b39ebfe931b5c5c0e2cd14c4b8d7a695068bf2a2c7f92cc8c3c8f2ed1e8ffd9494d1019ef0aad8992a9282ccfafd22f5dfb2cbef14bd98fdedd32ef7e4ebb29b20bf9eb6d3ff19a2fb9ca4f10aeab4e7c6d503ce91cd97c72707a604fc04ae0302008901f5000901010334b1cbbcb68d33a2c5d7dee13184ba8eb0892ff5b4a9d8dd2aaa97b2a481299b91cdccd526fd86849dfd25ee809fc6d125a6bdad9afb2497b7c8c3cf21f9abff94f720eaa69abdcb1b9f89a388ef1a9083beb1c317f1f7f582eb16e2f290abbf0790a18ee4d706819baa8dab03e38fe0ded302d489fc87a73990ebceb9cb3881e5e9e29f35e3daa0b3c734d4d4bbdc9b348d91c9b0c532fe8be4d99930e0809baac12fd0fab6d3952a85ddbf9eb928f6d7dac78d26d8cc9198b525c9c6acc189258283ba95b323f2fdd5be8721d4f28c8faf20c5eca7b8831ffea9b58cad1eefa3d0b5811ea7e0de89ab2705f004ce049f01f2000601f60132bfdec9a4bb30febe90ae872dfbfd9ec19f2cbadce5caeb24f4bac8fae723b39a9084b320b0d99e97cb1eefb8e5a1971e8ee8c8e5fd1ccdc88fefc919cb879e82e11889e6e58cad10c3c4c8bca90f82a48fc5f50bffe39dd98d0abec2e4e2d93299d6e4e18130d8b6abeacd2dd5f5b9fde52c94d58187b124ceb2e4b7ad238d92abc0f9208ad1b9d4911ec9b180dddd1de8e0e4a2c31ca7c0abac8f19a4ffb9bfa717e3df80c8f3109dbce3f8ef0edc9cab82bb0bd9dbb995d30a98bb809f9f09b7eae3e48507f6caaaedd104f489b980e903b2e9808ab502d298e3cf9b0190f8aad8e730a88e9dcd2705c404c6049d01f0000601f801030326c582cfba8308ddb9abc7ef0d8defcd9fc72fa5ef92e9b31a9f92b2a6cf3cb791f7f0bb67ffb08c9322fffef5d5ff348bfed8baf516a4b5b4c8e11ad4ebd6a0b93ceceb9beaa527e68ebba7c109fec597b5ad0eaefbb98d8530c6fafed6f10f9aae8180d931b2adc6cac535e2e3e8a29d17fb9ac4b08902f4bde3eda5258cbda9b79129bcf3cb8ee90bd5aaa79cd51ce1aa8a81cb3ef9a9cfcbb703aa9787e78f25c296cdb0fb10bbb9ecee9732d3b9b2b8833783efd48fdb199ca6b09dc72aa8a69382bd0cc0dcef90a910f19390e881338992d6b1ed0495c9cfdae326adc995a4cf37b9c8f889c52704e704aa049401f2000601f601138cebbd95b720ec8bf283f33caaccdbe0eb08c0ed80f1a70bd48ef9bbd319b3afaeaa8f34f1f0988787018890bd97c328dca0dfbde136bbc194ac9d10b181eeab951e90a2a399d121a3c49be3fd2f82e4d0d2b908f8a5aad1b116d7c5dfbfed12b28b94b0b52091abc99ef13bcfecb2fbe907e68cd88ca50af9aed0d6d118d8cf85c58d34978fefa2852db094b2c12881c0b6d8df35e0e0ebc79b0fd6a1c5c6931db5c1fab4cf20c8e3f2fefb2ea884a7edb7089dc581ecaf15fce5b6daeb3dd0f5d9818909e795fe91c525a5d6e7eebd3384f79cdcf9199087afa59726efa7e493d30cfab7f6dbf12704be049c048f03020089030301f6005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block91 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨113,2,true⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_98Block90 (.nil))
      47 1961 0x23a2b4bfa3229caec58f2090a2d0e71f8a9cd6d319ebfef3ef18e5f8f9db16d9ed85b315d3e78b9f6987e9b1d56881e3b7c165f5d7c39964efd1c9855fd1b3e6a15ecbadec8d5cbfa1f7e55bb99bfdd14ce4c8cfb94bdec2d5a549d2b6e0fd48ccb0e6e943ae93848542a88d89f1409c8195c93f95fb9bb50192c9fdc1eb0191c3f7c7d7018fb7ebd3af018eb1e5d99b018993c7f6b701888dc1fca3018681b687fb0184fbb08de730c1a7ed9d2fbba1f3892daf95fee12ca99084cd7fdd92ab837ed78cb0ef2a9d8490a5273da20aaa05cd030200890195bded9ad10135da09e105bf030301e5000601e201018783e3f59101898ffdb9b5018da8b0c1fd018fb4ca86a10199f1c9dbd5019bfde39ff901a09696a8c101a2a2afece501a3a8bccef701a5b4d6939b01a9cd899be301abd9a2e08701b696a2b5bb01b8a2bbf9df01bcbaef82a701bec788c6cb1aeceed7a31cf9889bc72191bba48f239dd4e8b32ddad4bde72fe6ee828b33ffa18ad3368bbacef73791c7b189399de0f5ad3db693fdf53fc2adc29949ffad97cd4c8bc6dbf150a3f9e4b952b093a8dd53b6a08aef55c2b9cf9359daecd7db5be7869bff5ced92fe915ef9acc2b55fffb9a4c7272cfe099505ac0302008901de000801010605e701158dc0889bfb1284f2a5fbc70bf3d6e1badf08eb88ff9aab1d95e9ccd0a71a8d9beaaff313fc80a5ef8b10f3b2c3ced72199feaeeabd1e91b0ccca891880958889a114f7c7a5e8ed05ccc2bac6e902c3f4d8a6b52088beccbdcd1cfff0ea9d9915dd95c3afc112d4c7e18f8d0cc3ac9ccea509badebaadf11de5bf87e3ed1adcf1a5c3b914cbd5e182d111c387fee29d21e9d3e9fe831ee18687ddcf18cfeac39ce715c79ce0fcb3069c97f5daaf0393ca93b9fb20d89487d1931dcfc6a5b0df0aa0acd7f4c50797def5d4910186c3b193a921d3db87caf50ea4c1ba8edb0b9bf3d7eea71bc2bfc38a8d271b9907dd05870302008915fedcbfb1a10d859ffcafc51fcce882958d16d3abbf93b10eaebdfbf3e505b581b8f28917fcc9bed7d10f838cfbd5f50ac6aeda958701ccf29793ab1494ba9cf8f30b9afdd9f79702f69096d7cb1eb794dfbeef0cc49bd9bbb703cadf96b9db1890949bc5d30f96d7d8c3f721de9fdea9bf18e4e39ba7e310bff5d8889707c6b99586bb1a8e819aec831194c4d7eaa70cd7e6b6a9b903dea9f3a7dd16a5f1f98da50dacb5b68bc90587c7f2ebfd20c8ccbbd3a10ed5d3b5cfe905dc96f2ce8d019fb8d18d9f1ce0bd99f4c30aedc493f18b01f487d0efaf21f1eabb97c118f8adf895e514bbcfd6d4f7271a8507cb058203e6000601f7011b888be38eef20e0e7898b8b06f380f689c30ccbdc9c85df03e887faf8eb09c0e3a0f58714f299ecedbf1acaf592e9db1db7a2e5e7e9238ffe8be48509a297f8e2bd0efaf39eded906979efdd1e50beffaa3ce8117a1b0efc6b91cfa8c95c2d52295d0eb99dd02cf8fb29bf90e80c5fe94b113d9a1a490cd0af5cd8383d910cea8a8fff51bffdef4f8ad21d8ba9af4c924c4e7edf2d704fea6b4f4f310afdd80edab1688b8a6e9c70da4e485dcd312fdbfabd8ef1eaef5f7d1a72487d19dcdc301d4e291d1d107adbdb7cded12def483c6a518b7cfa9c2c11ba3fcfcc0cf20fcd8a2bceb23e985f5baf92716c407ad04fd01f1000a05e601048ea9cf9add10f2fbc0d7f101a5b8a583990e8a8a96c0ad24eabccfa39108b8a7c291a52281cba58bcd05cfb697f9e10c81df90d8ab18e6b18295bf0998ede6c0e715fdbfd7fdfb03c78b9291df10abdd83cef35e99e7fa9b0dc2ebd9b7af1be8ca93d3c728cd9c8590db18ffd8e9bc8325e4aadaf99713adf6958cfb2092c886ca8f10c584eaf5b71da9d6dcb2cb23dbffd5919507a9eac7ffa920f38eaaf9d104c0f99de7e51ba1abd6cac92885fdc887dd18b8baacb385259d8c9df09902b8ce97ffe30f9da089bcf728e6c3ecb79f0cb4aedfa5b312e6d7d883fd1fcba9c9c19125fdd2c29fdb2711bb06dc04e801f0000603ec0107f18bf5a1ff01efe0e0aedb21b284aeca931bb0d999d6ef28eefba998bb22edd094a59716eaf9eabecf10e9ced5cbab0de8f98b91d907e7cdf69eb527a9f1c4b9ed21a8c6afc6c903a1eec7869528e5bdaa94f11ce2e780aea916e1bbebbb8519d8d3b6f18d13d7a8a1fde907d4d1f897a101d3a6e3a3fd0f91c8f2e5c909909dddf2a528d2c1ac8ddd22d196979ab91fd0c0cce0e719cf95b7edc30dccbf8e86fb07cb93f993d71589b688d5a30f888af3e1ff0385b4c9fbb728c983ad8a9325c8ade2d0c11fc782cddd9d13c4aca3f6d50dc3818f83b10ac2abc4c9df04c180afd6bb01c0aae59ce9270ee906ab04dd0302008923b5c2ddffa518dc9ca7e8d903a9cfbbbbc124f9fed0b7f51be5948cd9f9118bedd6c3ad2882f6b5a9951da9cfff92c917fcfce487a30da3d6adf0d7249adf8cd6bf19c1b8d6bff310acce92e1f705d3a7dccbab1ccab0bbb19311f18a859ac7018bf0f0979f22dca08593d30da9d398e6bb02d0ace2cfef25e597ea84f31b8bf1b3eea705d9a4c7c18f27a9d3dcbdc321fd80c1b29d17a3da8b9bd101f18d9eeeb923c1bcb3eaed1aacd1f08cf10fd3abb9f6a526cab498dc8d1bf18de2c5c116c4bac7ba9b0beb9491a3cf22e29cf089b71888f6b9f2eb12dca39ee7c50882fce8d0f902d6a9cdc5d3270e87069804d90302008903ea000501010301005b0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block92 (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],115,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNinePacked7V6component_98Block89 hcut02) (.cons rankNinePacked7V6component_98Block88 (.nil)))
      31 93 0x400100a01000003030303050003030597b6ecd70cf285819912e3af87b30335fe0dc108c003030089240007010105210103030bfdbdd0bb16daf1d6f50fb6d8dae7032bbd0cc508a3030300890303030320003b0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_98Block93 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],103,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (rankNinePacked7V6component_98Block92 hcut02) (.cons rankNinePacked7V6component_98Block91 (.nil))))
      33 487 0x50a010704920109048c010b06010600030303034cdcd9999f0101869d0d9d06880303008907ac8888c729a795e6836d9db1a0fb05c5f3e2f725daed9ae347d5faf89f01f9cb97d723f4d8f59379dbc5b1d1128487f3cd55faa3aec577f5b18c810eb7dfa8ad30b2ed85e974a988c0e10cd1cb82dd4b95a9cce56d90b7aaa127b487c9d949af95a79569c48edf8101ecd1a0fd45e2ecdbf567ddfab9b133f29bdaaf55eda9b7eb1090f9d7a3328c87b4df52a180eccb749c8eca872ebfdee9bf50baecc6fb1ccf8de7f93eca9bc5b50182c0b780ad1ae8f9c2a970cfe5fee708f8a8c0e35edf94fda12779e80cea05fe0302008901e60009010103538caca8d545a398ebe929d0f1f2911be7deb5a579c3bd84e96bdaa9c7fd508882cea5429eef91b9018cdf85b2f37ef5f1f68763a3cafcaf55bab7bfc310acd68fa702c3c2d2bb0189dadbd8c37bf1c89bd75d9af7c7cf4fb1e48ae333dfbd918b25f6a9d49f0183d288a3e375e8f4e6f75a96cded9f4cadbab0b30196edd0d1ed018984bd95816db2969ba95fc982debd1abba1aea10cd28df1b50193e9a6f7bd01868093bad12dd6e9dcab1fedd69fbf049bafa5e701999bdbe8db40f2b28ab533899ecdc97dc9b4ef83274be80aed05d403020089030301d9002f010105040103030503000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_98_closed (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],103,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNinePacked7V6component_98Block93 hcut01 hcut02)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,false),(19,1,false),(103,1,false)] 105 4 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,true),(19,1,false)] 159 5 (10^21)) → rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,false),(19,1,false)] 103 5 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  exact box_closedBelow_iff_raw.mp (rankNinePacked7V6component_98_closed hcut01 hcut02)
