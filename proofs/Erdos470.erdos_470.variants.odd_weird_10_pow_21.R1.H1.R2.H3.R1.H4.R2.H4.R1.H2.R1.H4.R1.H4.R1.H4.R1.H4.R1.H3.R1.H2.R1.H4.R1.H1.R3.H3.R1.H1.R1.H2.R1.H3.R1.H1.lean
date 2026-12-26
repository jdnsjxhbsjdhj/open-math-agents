import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H3_R1_H1_R1_H2_R1_H3_R1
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
  private theorem rankNinePacked7V6component_79Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 2500 0x303030307050005058a0100000be79efaeb08f6f299f7039698d88f25ebf79b3df0d2d70c97a8b1e306b6ceeffb03c6a28f8709b2fdfecd06c2d19dd961f7dbf10cbbafbafd0cd3b496b909e387b5c50482adf3dd01928192e904cabc869101da8fa59d0ac39aa3b507d2edc2c107eaf29dfd04fac5bd890de3d0bba10af3a3daad02969b89f30defd2e8ff088ef9a797059eccc6a305b6d1a1df02c6a4c0eb0bafafbf8308bf82de8f0eabdecdd50bbbb1ece105dad8aaf902eaabca8508d787b9cb05e6dad8d70bd3b6c89d274baf09ce01c7000801cd010c82c6cf81088de1c6a52497b4ed0bc2e9fc91078ea8a0c50399c397e90ac3b0d6b106cecbcdd50c9df4f1a708a98fe8cb3fc5d7930bde989eb707a9d6c2eb03b4f1ba8f0adedef8d706e9f9effb0cd4d1b5f308dfecad9776a29bdf0c94f4e38307e0b387b703ebcdfedb0b95bbbda307a0d6b4c70cefffd89908fb9acfbd0191d0be850cb0a385a907fbe1a9dd0486fca1810bb0e9dfc907bc84d6ed0d8badfabf0996c8f1e301acfee0ab0ccbd1a7cf0387c2fba10ea695c2c504e28796972745e809b601c5000801ce01048f84ccbf07a893e39b0ddab290d30196b6c7af01b6f7d8fb04d086efd70b82a59d8f0e9bb4b3eb07f9b6cf990b92c5e5f501e7d9b3ad0580e8ca8905a1a9dbd508bab8f2b10eecd79fe902a8dbd6c50fce9ad4cd038a9f8ba909bcbdb8e10cd5cccfbd0cf68de189329297e506e4b0c59d09fdbfdbf903dbc1f7a706f4d18e830da6efbbbb62f3f2970183b583e3049cc49abf0acee2c7f70de7f1ded307c5f3fa810adf8390dd01b496de9504cda5f4f10e88b2f09f01c4b7a6fb0affc4a2a92741d109a001c6000801ee01030307030005058401140ed70103030303060001e0b7eaf708a48d91b305bfb49eab0c8389c4e70cfdad859303d4feebcf70a5f8c707b3fb9f830ad5e5f2a101adb7d8dd0eb4e2a5d5058cb48c910686d7ccbd0ccaacf2f909e5d3fff13da5e6ad0cd4bec0f503ac90a7b147b7b4a9078b8cdae50885b09b910ec985c1cd0be4accec502bbfeb58105dde9889f0ca1beaedb09bce5bbd314b7a28f018edae2bb07d2b088f704edd795ef0bb1acbcab0ed3978fc905aae8f68502c69082fd0989e5a9b90cabcffcd70383a1e39306a58cb6b12745a6099c01ca000801cd010994b6a9a50ec0ebaed908ddcb89c10e8a808ef507eff4c9f90d9ca9cfad07b989aa950ce5beafc90fbbd8f2a304ac83c7d70f84edd2bf03f598a7f30e979792f70387c1e8ab0de0abf39302d0d6c8c70bce93d49f3ebea9d30b97a8b4bb07d389ef0aa9d1f4f30fd686faa709f2e6d58f0f9f9bdac301b9abed9d06e5e0f2d10182c0cdb906aef5d2ed14ea8df105c19f93a5109a899e8d058ab3f3c107e0ceb69b0d8d83bbcf07a9e396b70cd6989beb0facb2dec5049cddb3f906f2f7f6d3274099098501c5000804f2010ec3deb09b0cb5dfc0e70899e1e1ff068be2f2cb0cd1f9e5c70ac3faf69306a7fd97ab0499fea7f70bd987c09d09cb88d0e905af8af28103a18c82cd09e7a2f5c907d9a4869503bda6a7ad01afa7b7f90683d9e0a103f5daf0ed10e5eeb2850ed7efc2d10491f595cd0283f6a6990ef489e7b10ce68af7fd039982f0a3018b8480ef0dfb97c2870bed98d2d301a79ea5cf10a5b0d69b0c89b2f7b309fbb487ff2eac80a50facbeb0f10b90c0d2890982c1e2d510c1cafafb0eb3cc8bc704e6c483ed273cad08ef01c7000706bb0103008103000a09d30105cf99f8eb1488cea8df30fbb788c70daca2f8bb23c2e0a7ff31fc94d7f31ce6b4f7db2b9fe9a7cf2da1a4c6a709d290b69b26c4f9968302f5e585f7198ca2b5bb27c5d6e5af12aff7859720e9abb58b0f81e1ad851dbb95dcf908a5b5fce116deeaacd52cf5a7dc9909a693cc8d2698fcabf502c9e89be904cba3bac11384d7eab52ff7c0ca9d0ca8acba9122bee9e9d530f89e99c91be2beb9b12a9bf2e9a521e6f095b930a0a4c5ad1b8ac4e59529c3f995890dd1ee84cd1c8ba2b4c106f5c2d4a915aef7849d17b0b2a2f525e9e6d2e910d486f2d11f8dbba2c5039bb0928911d4e4c1fd2ec7cda1e50af8b991d92b99b7c9d307caa3b9c724bd8c99af6df889a31784b5b8e725bde9e8db10a88a88c31ee1beb8b720e2f9d78f2f9cae87831a86cea6eb28c082d6df0ccdf7c6a31b87abf69705f1cc95ff14ab80c5f302c3b6bded10fceaede12defd3cdc90aa0bfbdbd20b6fced812ef0b19cf519dad1bcdd289485ecd116acbbe4cb24e5f094bf0fd090b4a71e89c4e49b0ca1fadc951adbaf8c8908f3e584834f3fac08fd0302008903030000238cbdc5d51285ea8be123f4ba97f912ede6de8525c4b3bcc114bde082cd26acb08ee515a5dcd4f12ab49faa9919adcbf0a52b9c9bfcbd1a95c8c2c92cec95a1851be5c1e7912dd491f3a91ccdbeb9b52e88909cbb1d81bce2c72ef08ceedf1de9b9b4eb30c08693a71fb9b2d9b331a882e5cb20a1afabd701b3fb80ff24a99ec78b029bf7d3a325919b99af03ebf0f7eb26e194bdf704d3edca8f27c991909b1083beca8732f8e2909310ebbb9cab33e0dee2b712bbb4c0f301b4e186ff13a3b19397029cddd9a317aba0aecb06a4ccf4d718939d80ef078cc9c6fb19e396a5b708dcc2ebc31acb92f7db09c4bfbde71aff91a0ed09f8bde6f91be78df3910ae0bab99d1db78797d90cb0b3dde51e9f83e9fd0d98b0b08922a6f385b111a09fcbbd238eefd7d512889c9de124dee8fc9d13d895c2a925c6e5cec114c09294cd25fae3f7d314f490bddf26e2e0c9f715dc8d908328b2d9eebf17ac86b4cb299ad6c0e318948386ef29ced4e9f518c881b0812ab6d1bc9919affe82a52aeacfe5ab19e3fcabb72b9ece8ebd4f3bc608e806a70006039e0101080081040008039801099cbcb2bf11fef9aee323c3f3a7ab2ca6b0a3cf2290a0b1832af2ddada706b596c5ef0f97d3c2931df5a7ce8b26d7e4caaf029a9de2f70afcdadf9b66caeccf09c987e8f31b8e81e1bb23f0bedddf0da0bcebf11682f9e89527c7f3e0dd30aab0dd812694a0eab52ef6dde6d90ab996ffa1139bd3fbc521f9a887bd2adbe583e1069e9e9ca90f80db98cd04eacba6810dcd88a2a51f92829aed27f4bf979115a8bdded51e8afadaf92fcff4d3c102aff0efe52e9ca1dd997c9df9bd12c197f2851ba3d4eea92a81a8faa132e3e5f6c50ea69f8f8d1788dc8bb10cf2cc98e515d5899589279a838dd12ffcc089f519acbe9887228efb94ab33d3f58cf306b3f1a99732a0a296cb05809eb2ef16c598abb71fa7d5a7db2e85a9b3d365a5cff712aa9fc8bf1b8cdcc4e310f6ccd29719d989cebb2b9e83c7833480c0c3a71db0bed1b92692fbcddd01d5b4e6a50ab7f1e2c921e1effd09849eeca11ac998e4e923abd5e18d0cdbd3ef9f15be90ebc327838ae48b2fe5c7e0af1995c5eec121f882eae50ba880f8f74f39a308d203020089039000150101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 472 0xe06010c03b901010302001403f30104e7d5d8b10cb3ced9950cdcfb97dd05baaed5c10dd980d3b506b6b4919906dfe0cfe10eabd9d0c503a390cdf70aef89cedb0b98b68da303f5e9cb870c94bbc8fb04f1ef86df059b9bc5a70ce794c68b1a86b98307e5ffb9e7088fabf8af6cdfb693098bb1b48701e8e4f1eb029291b0b309de8ab1970dc486f1c906a1baafad06cae6edf50e96dfeed907c6eca9cd249fe7b14dcca5f90899c5a6dd0bffc1e78f04dcf5a4f30586a1e3bb0cd29ae49f01c9d1e1d10995cae2b50cfbc7a2e727479809c201c4000801cf010c87e1b88f03cab9c7ab0286cf8fe309808cc8ff0cf1f5938b04b4cda2a702f0e2eadf09eaa0a3fb0da6ff80c904e9d78fe503a5ecd89d0a9faa91b90e9192dbc505d3eaeae1049080b3990b89bdecb52ed4e7bd07a892a0d905e4a7e9910cdde5a2ad0198e8c2b90892a5fbd506cebbc48d0dc7f8fda901cdf2aff708c7afe9930783c5b1cb0dfd82eae702b8868af309b1c3c48f07edd98cc70ee796c5e302ed8ff8b109e6cdb1cd08a2e2fa850f9ca0b3a103a299e5ef0a9bd79f8b0dd8b5fbd92742f709ac030201c9000c2a0112400107b5e4c78b0140af09950303008903031000061401030302000e160103030700010400810800110101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block2 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 652 0x80c011004f10107fbc8c7f309f89a959f01ec96eff703e8e8bda301d2d9ffff03cfabcdab07c8cee88309c5a0b5af04c0f5fc8506bdc7c9b10ab6eae4892e95f1b50a9dadf49114d981bd048dfc9c95068acde9c109d0f7a4a90bcdc8f1d503c1c5ccad05be9799d903a888dcb505a4daa9e1099dfdc4b90b9acf91e50696a4d8bb0892f6a5e706f380bf0283c4cdeb0bf2dcd0c701ea87ddf305e3aaf8cb07dffcc5f702dbd28ccd04d8a3d9f908d1c6f4d10ace98c1fd05c9ee88d307c6bfd5ff02c2959cd5275baf0acb0302008901c9000503b0018f85929905fdd5849d0398e2d8a50887b2caa907ac9de4bd0c9aedd6c109b5fbaac901e2b98ccd0abaea8dcf02e7a7efd302b5c3db04f185b5df0495f0cff30984c0c1f7069fce95ff0b8e9e8883048e8fe4bb08fcdfd6bf0697edaac70b86bd9ccb0aaba8b6df02d7e698e30cb585fceb04e1c3deef77e2cff105e6b2c1f50381c095fd07f09088810794fba2950c83cb9499099ed8e8a101cb96caa50aa3c7cba702d085adab0cada591b304d9e2f3b77081e4b905ded1d6bd01f4f0c7bf2754d20ab001c4000801cb0102dda4dda75af089a309d584c19b07d2cfed970ac5c6a98308c391d4ff04bea8acf702bbf3d8f307fa989ef105f7e3caed01f2faa2e50cefc3aee102e3bc8acd6187b6c909db9beec107d8e79abd05b581c28503b2ccee810cace1a5f90aaaacd1f51ea5ade10b9aeeb9dd07968591d50593d0bdd10ad1f583cf08cfc0afcb04cad787c302c8a2b3bf05bb98efab03b8e49ba70cb2f8d39f0ab0c3ff9b02efeae5996db6919509e7cac98d07e595f58924bcdb870ba185e78303e0accd81274fca0a980302008901c700060c01060a010303000300070401070003030000010300810a00290101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block3 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block2 (.cons rankNinePacked7V6component_79Block1 (.nil)))
      23 49 0x55401061e01170601063001070100052a01000003030700010300810a000b010111160103030303060500100101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block4 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1887 0xcb2dfeaa31999ba8ab70a8ff3d6df16f6cdf6f305ca9bafd712b0f5cfeb03a7af9c93108e89bca720d08daebf04dfecdad31eada19afb02bd80c78f19e7c8f3f326cea3948717c4dce0af24abb780c316b3a6d6cd239a80f6e11490bac38920f794e39d0fcae29c811cb1bcbc950da7f688bd1a8ed0a8d101f9d9a6e90ee0b3c6fd28ade887a50cbdc7b3b923e88fe09d07f7ef8cb121c5a3ccd905d582f8ed01ddb9bba10ec493dbb52891c89bdd0ca1a7c7f123cbeff4d507dbcfa0e921a983e19105b8e38da515fae6ffbd22e1c19fd113d7faebf920bed58c8d0f92a2c4f11bf8fce5850cefb6b1ad19d690d1c10bde80a7cb18c4dac7df09bb94948716a1eeb49b04f5bbecff11dc968d9302d2cfd9bb0fb9a9f9cf1ffbadebe7048b8d97fb1dd8c1d8a301e8a184b71992e9b19b25f9c3d1af16effd9dd723d6d7bdeb15dec793f522c5a1b48913bbdb80b120a2b5a0c50ef682d9a91bdcdcf9bd0cd396c5e519b9f0e5f90bc1e0bc8318a8badc97099ef4a8bf1685cec8d3088dbe9edd14f498bef106fc8894fb4f4e8d09fc0390000803970122e5bee09d14fac6ba8923c1aec5e115d6b69fcd24f98e90e9178e95ead525d4fdf6ad17ea85d09929a0acf2811bb5b4cbed29fc9cd7c51c91a4b1b10197a3cacd1dc983fcb901f393b0911ea4f3e1fd17afb7cef309c4bfa8df188ba7b4b70aa0af8ea319c386ffbf0bd88ed9ab1a9ef6e5830cb3febeef1deaa5e0d70fffadbac31ec695c69b10db9da0871ffdf591a31292fceb8f20d9e4f6e712eeecd0d343a9ac9f1cf589de8b019f9991e31dd0f9c3cf02d6f8dceb1f88d98ed703b2e8c2af1fe4c8f49b06fe97be8323aff7efef07da87a3c7248be7d5b30991e6eecf25c3c7a0bb09edd6d493269fb785ff1fa9faf2f511bf82cce12085ead8b9129af2b2a521bdcaa3c113d2d1fdad2299ba898514aec1e2f125e4e984d917f9f0dec526c0d8ea9d18d5e0c48927f8b8b5a51a8dc08f9128d4a89ae91ae9aff4d513f3f3e1cb0688fbbbb714cfe3c78f06e4eba0fb1687c39297089ccaec8316e3b2f7db08f8bad1c70282febebd1eb4def0a902deeea4811f90ced5ed189b92c2e30ab09a9ccf03bade89c54f49b609e4038f000a01d2010501d001f5e3c4870be89e97830cd5dea0fb05d0e3d7f726e9a2e30899a3f5df0986e3ffd70281e9b6d30db6e1ae9106b1e6e58d079fa6ef851aaca68109e7e78ced02e2ecc3e903d0accde10bc2e7a0dd02c9f2caa50abcad9da10ba9eda79904a4f2de950df2adc58106edb2fbfd07daf385f555f8bcf10c8af0b4af0585f5ebab05f3b5f5a30de5f0c89f08bbf6938b01b6fbca8702a4bbd3ff0a96f6a6fb06d4b982b90ec6f3d5b53cfec3ad08afb996a904ecfbf1e70cdfb6c4e3099cf9a0a12740c509c001c3000c03b90103030703000b07820110058201079ef08a972a81f9ffdb17e484cee30ed589f6a70cfca989fb03edaeb1bf1dc1bdcec714b2c2f68b18b79b89c30fa8a0b18728fcafce8f1fedb4f5d31e94d489a71585d9b0eb02e7e3fff325caedf5b72183b0c99917f4b5f0dd05d6c0bfe528b9cab5a926e0e9c8fd1dd1eef0c10bb3f9bfc902a4fee78d06a9d6fac5298ce0f08916eeebbf910ddff0e6d50c878ffaa902f895a1ed1ccca4bef513bda9e6b928daacf99d1fcbb2a0e10dadbcefe9049ec297ad02c5e1ab8125a8eba0c5138af5efcd09fbfb97910e80d3aac904f1d8d28d1ec5e7ef9515b6ed96d913de8caaad0acf91d1f124a3a0eef91b94a696bd16cce8ea9f0dbdee91e32791fdaeeb1e8382d6af1caaa1ea83139ba791c77db1e0cf23e0bbd69327e593e9cb1ed699918f0cb8a3e09703a9a987db01d0c89baf24b3d290f31295dcdffb0986e287bf04bfa4dba127a2aed0e51584b99fed0bf5bec7b10a9cdddb85018de382c91ae1f29fd111d2f7c7950d8bba9af703fcbfc2bb1dd0cedfc314c1d487870ffa96dae906eb9c82ad02a3ded68f4f46cf09cc038f000c01d30104cdce88d50dd2e5d8c957b792b109dccee2a508adf898e901f0a0f5dd04b7e1a2c50dbcf8f2b90a9e8da0f303e0b5fde706a7f6aacf0fad8dfac30dfeb7b18707c0e08dfb0a88a0bae303cac997d705fc9cdeaf0f81b4aea3028685e88b0b8b9db7ff09dcc6eec3039eefcbb705e6aff89f0eebc7c8930bccdbf6cd058f84d3c107d6c580a90198eddd9d0fad8686e108efaee3d50bb6ef90bd04f997edb101daac9beb0adfc3ebdf0da78498c706e9acf5bb03cac1a3f50ccfd8f3e909b0eda2a3273e8a09a801c7000c01ea01010302001001fa010601d2010581d4baeb06f4d0f1f70adac9e08f0ccdc6979b05fe8be0d707f18897e30bd78185fb0dc9fdbd870ec3bbd8cd288fc5d9048e88b3f1068184eafd0fbff2feb901a4c6ebc5058abfd9dd06fdbc90e901aab98091039db5b79d0783aea5b508f6aadcc102a6f0a5fd0499ecdd8907ffe5cba109f2e282ad0aeca09df30cdf9cd4ff36ecf99702a9e9b0a30be8d7c3df0ddbd3faeb01b3a49f8303a6a0d68f049fdef1d50692dba8e109f8d496f90bebd0ce850ce58ee9cb0ed88ba0d70fd1c9bc9d273be50992030200890303000003030701d1000d1501030306000108008108000d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block5 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 857 0x804f1010501cc01f690bca301cccba78f08d1b4a4e727ef8fd30687fbf5ef09cab0b4db04e39fdeb308a5d49d9f0490f1d2d507d3a691c102ec95bb9906aec9fa8522dd8ca103e591cb8d0ae9fac8e502c0b5b3d104b2add3b907f4e292a5038dd1bbfd06d085fae944998d850486cdcbf10b8bb6c9c902e1f1b4b50ab988bdeb028fc3a8d70994aca6af6ae7919b06caf3f7b70a8da8b6a305a697dffb08e8cc9ee704d3e9d49d08969e938903af8dbce106f1c1fbcd02dcdfb183069f93efef028ab1a5a5275cf60ad601c3000801cd0109d09190a906e9c7deed019cb4fbf50addd0e3b90984c7858d069dfdd3d150eaf0d90a9286d89d08dee1ffbf05f898ce832b85eb8b09eca1d2cf089397f4a305accec2e70c87a0f8ef09a0d7c7b306fc83ddeb0495baacaf0af08ce2b70889c3b0fb06b0b9d2cf03c9f0a1930aa4c2d79b07bdf9a5df068ad4cd8103a48b9bc509feddd1cd079894a09105bf8ac1e502d8c190a909b393c6b106ccca94f50599a5bc9702b2dc8adb098daec0e306a6e58fa704f3c0b6c9028cf7858d59d2acaf27568b0abc0302008901c9000501e401f8c7e29706e4b9bfd302bc9cfacb288ed88702a79889b31389e6ef08cebdffe706baafdda30be290fb8109ce82d8bd05a5e693b50391d7f0f10590e1a29d02fcd2ffd90bb88798d109a3f8f68d04d1d2ced502bdc4ac910af8f8c58908e4eaa2c50ae3f3d3f108cfe5b1ad04a7c8eca50293bac9e107bb9be7bf05a78dc4fb7ef0fff30bceb3bbaf69ec8edb0bb9aeca97079192858f04fd83e2cb0aa4e580a90890d6dde503e8ba98dd01d4abf69906fc8d93f704e7fef1b30a8fe08f912750f70aa30302008901c700060c01060a0103030003000704010700030300000884fc98e501e3fbf49904b0e5e2810d9ecff4b50c97a3abb905f6a386ed08c38cf4d502a28cd0890ea0b6f4e307ffb6d0970acca0bdff04aba099b303a3f3d0b70c91dde2eb0edec7d0d308bdc7ac870bc8c1f5df05a7c1d19307f4abbefb01d3ab9aaf4bfed1b309b9e8e3e70c86d2d1cf05e5d2ad8302d5929add0bc2fcad910e8fe69af907eee5f6ad06e7b9adb146b988e50393a2f6cd0c818d898108f0ccf6db02cfccd28f059cb6bff70e8aa0d2ab0af9e0c08504d8e09bb901c8a089932739f809b80302008900000105008101d600230101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block6 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 2279 0x617010b87eaad017ce60bd203030b000c0b98010a958995a709a5adc1a307c5f6999b06d69ac59702a7d0a18301b7f4ccff0ac489e4f709d4ae90f3099cc0a6f108ace4d2ed06cdadaae505ddd1d6e101af87b2cd3fabdec909cbc0f6c108dbe5a2bd07abaeca8506bbd2f68104dc9bcdf903ecbff9f50aa9c295e109b9e6c1dd07daaf99d506ead3c5d106b2e5dbcf05c38a87cb03e3d2dfc302f3f78bbf09b0f9a7ab08c19dd3a706e1e6ab9f05f28ad79b05ba9ced9904cac1999502eb89f18d01fbae9d8901c3c0b38753e4df831bf6f5812769d00b9401c5000803980113dc938c891adb8af3c507ded4c2bd0eddcca9f910ddfdafa517dcf596e104e0bee5d90bdfb6cd950ae1d1f5dd11e0c9dd991fdeb9ac9105e38b93cd07e3bc98f90ee2b480b51ce0a3cfad02e4f5b6e916e1c4aac71de0bc92830ae485e0fb11e2fdc8b713e3aecde31ae2a6b59f07e5f084970ee4e7ebd30de783949b14e5fafbd701e9c4cacf08e8bcb28b0ae8edb7b711e7e59ef31fe5d4edeb05eaa6d5a71ceca6e7c302f0f8ceff10eee89df717ede085b319ee918adf20ed88f29b0df0d2c19314efcaa8cf13f1e5d1971af0ddb8d307f4a787cb0ef39eef8710f3cff4b317f2c7dbef04f691aae70bf58992a31ff1d8868105f6a9edbd13f499bcb51af391a3f11cf3c2a99d02f89490d910f683dfd117f4fbc78d16f796efd51df68ed7910af9d8a68911f8d08dc513f98192f11af7f8faad07fbc2c9a50efabab0e101fce3a4bf08fbdb8bfb16f9cadaf31df8c2c2af1ff8f3c7db05fdc5af9713fbb4fe8f1afaace5cb0dfcd5d9a914fbcdc0e501ff978fdd08fe8ef7991cfaddeaf702ffafd2b316fbfec6914f649f0b8b0390000803970109f9e2bbdb1adac2a48f19fb9ab4f708bb92ddab17dda2e7af069d9b8fe305bdf3a0cb169ed388ff1183bbfed721e49be78b2184f3f7f30fc4eca0a71ee6fcaaab0da6f4d2df0cc7cce3c71da8accbfb03b7f580951498d4e8c913b9acf9b101f9a5a1e5119bb5abe921fc95949d219ceda5850fdce5cdb90ac1cec3911ba2aeabc51ac386bcad0982fee4e118a58eeee506e58797990685dfa88116e6bf90b518d581c9890794f9f1bd06b5d282a51796b1ead90497dab4dd14f8ba9d91149992adf902d98ad6ad1fdedb8c850e9ed3b4b90dbfabc5a11ea08badd50ba1b3f7d91c8293e08d1ba2ebf0f509e2e499a91293948dc3538cb5f72294cc86df10d4c4af931ff6d4b9970eb6cce1cb0dd7a4f2b31eb884dae7199cedd0bf07dce5f8f306fdbe89db17de9df28f04dfc6bc9315c0a6a4c714e0feb5af03a0f6dde30bd1a6d1fd1cb286bab11bd2decb990a92d6f3cd19b4e6fdd107f4dfa6850795b7b6ed17f6979fa120a6c793bb0ee6bfbbef0e8797ccd71ee7f7b58b04f7bfe9a515d89fd1d91e88cfc5f34f5cee0aef038f000803960104df92cae57b95f8b11cfac5d3c91996c9819506a2d9e59102bedd92dd1ebe8cedf51ada909bc109a9e899e905c5ebc7b521c59ba2cd1de19ed0990aedafb4950789b2e1e12388e2bcf91fa4e5eac51db2e7c1ab19ceeaeef71286f1ca8f0ea2f4f7db1ef6aedbd71b92b289a313cab8e4bb0fe6bc928721fdbd90af1e99c0bdfb16d1c7999312edcac6df23c184aadb1fdd87d8a718958eb3bf14b191e18b07cbbfaeb703e7c2dc831fe6f2b79b1c82f5e4e7098f86c8e305ab89f6af21aab9d1c71dc6bcff930c9694fdbb08b298ab876a9f869f20cdcbb3eb0dd9dc97e709f5dfc5b302ade6a0cb229192ce97209f94a4fd1cbb97d2c914f39eade1118fa1dbad21e2dbbfa91dfedeecf516b6e5c88d12d2e8f5d901a2c0f4812185eda1cd19bdf3fce515d9f7aab102e6888ead22c9b4bbf91b81bb9791179dbec4dd15abc09bc311c7c3c98f09ffcaa4a7069bcdd1f316ef87b5ef138b8ae3bb0bc391bed307df94ec9f05ed96c385028999f0d11e88c9cbe91aa4ccf9b518b2ced09b14ced1fde712dcd3d4cd4f57a70ad6038e000e01d201059081bedf03f9a0a6bb01cbddf5f334fcddcf078ce5a49b05f6848bf703c8c1dbaf02b1e0c38b01e6aff6f94fceded50aebdaee8d09d4f9d5e903e393dcb502ccb2c4911ef093c90bd1ddbba507dcdba7ad06c5fa8f890498b7dec10381d6c69d09d9bf8ce908c2ddf4c506959bc3fd04febaabd904b389dfc7039ca8c7a36ee696db0ca1d3beb706afedc58305998cacdf02ebc9fc9701d4e8e3f30189b897e10cbca5bfbd0a8ee38ef508f881f6d108acd1aabf0795f0929b06cabfc689274cdf0aae01c4000701d90107060103030303070002b3afad8d7aca93e10bf98fe1890ac0aac7dd03a4b0c98101ebcbafd50cea90fcfd0bb1abe3d10ad4f996fb099c93fdcf06aac9caf704f1e4b1cb0bc5fab2ef0a8d9599c3079bcae6eb05e2e5cdbf0da7fcead70bef97d1ab08fdcd9ed307c4e885a728ee86cb0ce098ed9f09eecebac708b5e9a19b07d9b6d4c506a0d1bb9903af8788c101f6a1ef9508cab7f0b90791d2d78d04a088a4b502e7a38b89028af0beb3528ba5870bd0d0f2af0a97ebd98309bbb98cad0882d3f38107a6a1a6ab2740bc09ee01cb000803980122ca9d888f18d6e0b9f304efe79dbb25849b8f9f1dcadcc89313d79ff9f729f8979dbf2084dacfa313cbdbc89b09d89ef9ff1ff9969dc71685d9cfab0ecc9b889f04d8deba831af9d5ddcb1186998faf0c8cbae8a10298fe9a8518b9f5bdcd0ec6b8efb1078cfaa8a527a1ae9a8913bab4fdd109c6f8afb52795e9e8ad1da2ad9a9109bbb3fdd929cfe7efbd2296a9a8b118a2ecda9504bbf3bddd24d0a7afc10998e6e8c529ad9adaa915c6a1bdf10bd2e4efd50499a6a8c924adda9aad10c6e0fdf506d3a4afd924a295e8d11aaed99ab506c7dffdfd26dc93efe11fa2d5a8d515af98dab901c89fbe8121dcd3afe51ce2f588d712efb8babb2990afde831f9cf38fe717e3b4c8db0deff7fabf2490ef9e871a9db2cfeb0de4b3c8e303f0f6fac71a91ee9e8f109eb1cff308e4f388e728f9a6facb1592adde930b9ef18ff706a592e8e926b9c6dacd12d2cdbe9508df90eff901a5d2a8ed21ba869ad10dd38cfe9903dfd0affd28ede2c8ef1efaa5fad30b93acde9b019ff08fff26ae82a8f11cbac5dad517c0e7b3c74f3ec009e7030200890303000001030081039c002b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block7 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 1123 0x3bf81e5010185fa0ce803030089000f00051801000003030ca8029300820a00051001050f011004f00106abfa93eb01829beef71386c98f04cdcfc89b07a9edfbd702808fd6e30190fab0fb05cbc3b08702f6d49dcd07b19d9cd906c287f6f10198a9d1fd03f4c885b908af9184c507bffbdedd02969db9e905f0afd59146d1b09d09bbe3aeb504928589c106eea3bcfd01c4c5988955aff2a1058ff8f1ad02bb89def306f5d2ddff0686bdb8975cdf93a303b8fdc6df07f3c6c5eb0784b1a08301dad2fb8f08ea8b8cd503c0ace7e102d197c1f9078be0c18504b6f1aecb08f1baadd7069ccb9b9d2770d50be001c4000801ce0107b2aab281048b8fb6a507d2b89bed04ab9da0910892d3efc504ebb8f3e908b2e1d9b1058bc6ddd508c2e8cea7059bcdd2cb08e2f6b89305bbdbbcb709a3928beb05fbf7908f09c39ff5d7069c84f9fb4e86a9f307bcca8b976e9493df07dcd7f58301aeafe7b7089cf3c8db01cebdd1a308bd81b2c701dec4c69908cd88a7bd01fed2b08508ed9691a902beee83dd09adb1e58102defbedc909cdbfceed02ef82e2bf09ddc6c3e3038f90ccab09fdd4adcf039f97c1a10a8ddba2c503af9eb6972768af0bc301c6000801ca0108bdc9c3bf029fd0f89b2af5f7d304d493c2af0593fb8bfb09bd98d6d707c8bdd68f01aac58aeb03bf93f09907e8b1baf505f3d6baad0a9cf4858915c5b8d504bee383b102ca8882e906f3a5cdc50489bedfcd08b2dcaaa906be81a9e12088debd5ff0a88905898df2e50394b2f29d07bdd0bcf909d29fa2a703b4a6d78301bfcbd6bb05e8e9a19706a8d0eae30ad89fbf08dd93b4f702bf9ae9d304d3e9cf8108fd8799dd0788ac99956ab3cdf102ff82b39f07a89ffdfb09bceee3a927628f0ba801c2000701e9010c12010906010501d5010301000501cb01ce8ee3dd67d693f107d990a79904f2d7d7ad03b0e7fb914aafaba507bbe9becd04d5b0eee109c1aaa0ab06daf1d0bf018e80b0e70ae5f393fb09a483b7df06bdcae7f370d9c89b0ac8ccabaf08e9b5e6c70682fd96db368bf7830a8dfeda9708cc8efdfb05e5d6ae8f18e58eb709f0d7f1cb029ea5f0950bf698d3a906a9a7b3d103c2eee3e50280ff87c90bd8f1eadd068c80cb8503a5c7fb990891c1ace305ab88dcf70c9cc2f09f09b68aa0b301e3d89efd0bbbcb829103e99980db27469f0ab201c2000801f1010303070003e1e6e4d4fb01e2c4a1c0c701cd96c79fdf03b78bb093ab018d8db8bda702f782a1b0f302e1d4c7908b62b283fbd703cbf88eb9bd01ccd5cba58901b7a7f184a103a19cd9f7ed779ee2a1e902e193cb95b502cbe5f0f4cd4cc3ade09903a09ae282c101a0f89eee8d018bcac4cda502f5bfadc0f14bc1b5eaed02b5b69edeb902a088c4bdd120e681a99d038aac8be783018b89c8d2cf75dbeeb1e702dfd0d7a5b335d2dfcfaf029fc7c8c2fb028a99eea2930af7ab8ddf02f4bdb5cbc5759af2b7915fed9896a902c9e28189f501ca90dfbfdb03b485c8b3a702b4b4a6e98d273fce0a9e03020089030300000103008101f500330101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block8 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block6 (.cons rankNinePacked7V6component_79Block5 (.cons rankNinePacked7V6component_79Block4 (.cons rankNinePacked7V6component_79Block7 (.nil)))))
      29 865 0x50a010701c8010801c20110a6f8db5cc7c7c71e9acdbf6abb9cab3a81f7871aebba8347f5cbeb28df8ee74eefb69d2fd8f9995ce38b813dcccdfd0d93a8d959b3f7c51b86fdbd67a7cca960c9a5b141b2e8ad0385eea54fa6bd911eed97ed6b8de6d92ce0ecd10dcaafcd33dad78314c499ff41ceabe722b7eee35db5d5af3e9f98ab6ba9aa934c92ed8f06ec88d5538cd7c114dfddb96180aca51bd9c7eb67fa96d722d3b29d2701abf40da10302008949e3bff101019fae0d870303008901b4000605a301060e01060000000005000606010504f301060052a6888f05acb7c1ab01f0f7c7e306cb8980ff04ae9ac78b0988ac80a705ccec86df0aa6fdbffb0cd4869cc904beb4e9e50182f4f09d05dd86a9b903c097efc5089aa9a8e104dee9af9909b8fae8b50af880edbd02e2afbad90c96d2ad91048180faad01e492c0b906bea3f9d50382e4808d07dcf5b9a90a89fe95f701f4ace3930ba8cfd5cb0392fea2e7768fe8f305d0a1a28f0294e1a8c706eef2e1e3099bfbbeb10186aa8bcd0abaccfe8502a4fbcba104d284a7ef09ac95e18b0bd99ebdd92755b80a9e01c8000801d00102e8efaced02e9e49bc102ebcdf8e902ecc2e7bd02f18b90e102f1ffffb502f3e9dcdd02f4decbb109cdcd9e9b09cec28cef09d0abea9709d1a0d8eb09d5e9828f09d6ddf0e309d8c7ce8b09d9bcbcdf09e6a0c9f709e795b8cb09e8ff95f309e9f484c709eebcadeb09efb19cbf09f19af9e709f28fe8bb039a9684a5039b8af2f9039cf4d0a1039de9bef503a2b1e89903a3a6d6ed03a590b49503a685a2e909fef3f5d309ffe8e4a70a81d2c1cf0a82c7b0a303aacdcc8d03abc2bae10a84b18dcb274f930a8501c8000801cf0109f9ae98d30790c9e2ff01bf80f7d70cc88ac4830cae82b9df09c59e848b03f3d598e3018af0e38f06cfb5c9a503e6d193d10c86f6aaa9099e91f4d5098489eab1069ba5b4dd49dcc9b50bd2e695e10dedb2acc90b84cdf6f505b3858bcd02caa0d5f902b098cbd50db9a2988107e7d9acd904fef4f7850ac3b9dd9b07dad5a7c702898cbc9f0d929688cb0cf88dfea70a8fa9c8d304bde0ddab01d4fca7d70799c18ded04b0dcd8990cd181eef109e89db99d01baf49db30cc3fde9df0496d4cdf5274ab509ed0302008901cb00060c01060a01030300030005040103030700010300810800350101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block9 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 252 0xaa890939905a1b3b4dd09c0cf91a504b9f2b2e907f1cd8dbd02eaf0af81078a8c8bc90283afad8d06d6abcacf01cfceec9305eeeac8db688dea9f049fe8c4f30dc5e0fff703b8a7c2ff0cde9ffe830ddfb7d2fb08d8daf4bf0cf7f6d18707f199f2cb0ba8f4cd9f06a297eee30ac1b3cbab05bad6ecef0a8dd38ab10586f6abf509a69288bd049fb5aa8107d79084d502d0b3a69906efcf82e101e8f2a4a506bbeec1e701b591e3ab05d4adbff34dd0e1b705a0ccfef919f0a0bd04ececbdff27488209d80302008901c900060c01082401081a01070100110101060a010303030300000303070900111401030306000103008108000b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block10 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block9 (.nil))
      17 449 0x30303030605000f06013403c70105aced918d07bea8cee10be19fca894cb7e6dd0ba3e19b810ef9b7d504b1f0b2fd06c3abf0d178f7fefb038ab3bccf07adaab7f709bee5f5cb06efec88ef0981a7c6c30da49ec1eb028fb6debf05b7b0fbd707c8ecb9ab0bebe3b4d356fbd1a70baea585cb19bda29f04bcb49dc706cdefdb9b0183bbe9c50394f7a79907b7eea2c109c9a9e09506faaff3b9098bebb18d08bf8bb50299fac98909f5e9f8b30c87a5b6870383f990af0595b4ce830cf1a3fdad01dcbc9a8109b8abc9ab274fd30a8901c2000801cd0108b7f28bb30aaae6acdf29d9a1b7029ccdc2e30bdb92e9bf0dce878aeb03ccf9ffc305bfeea0ef0dace398c501b8e1ebf1059ecaaec90791becff502e98ea8d104dc82c9fd08c1eb8cd50ab4dfae8109afcfe4e90ba2c4869501a1b6faed0394ab9c990cd2f0c2f55eef96a104c4d7d8f906b7cbfaa53dcba3fb02b0bfc5a70696a887ff08899ca9ab03e0ec828705d3e0a3b309b9c8e68b0bacbd87b705b2bcb18d07a5b0d2b90b8b9995910cfe8db6bd07848ce09308f78181bf02fd80ab95274af109f10302008901c900060c01060a010303000300050401030307000103008108001d0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block11 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 862 0x617010ba3eeff017fa20be003030b001204ef010a89a5ab870691d186830985affbfb058ddbd6f706fdc59de30385f0f8df05f9cfeed70281fbc9d30691b79106f1c4d28d09e5a3c88505edcfa38107ddb8e9ed03e5e4c4e906d9c3bae102e1ef95dd01c5f8cfa508b1abeaa14283a09907adb6bb95099da0828105a5cbdcfd0899aad2f504a1d6adf102a5ec9baf09919fb6ab01a1f6eca3088daa879f09fd93ce8b0685bfa98708f99e9eff0581c9f9fb0385dfe7b909f19382b50281eab8ad08ed9dd3a906f1b3c0e702f9df9be37df589a127669d0b9901c5000801cc0101dcfdd1d505dd8994c902c3e0eab106c3ecada50491a79be90891b2dedd04f88ab4c508f895f7b90af89bd8f303dee7ebe745bfc1cf04c5cb84c3029385f387069391b5fb02f9e98be306f9f4ced706fbd987af0afbe4caa307e2bca08b4988b2ff09b082d1c30296cee4b70a96e5ea9f02fdb1fd9304fdb7decd08fdc3a1c105e49af7a909e4a6ba9d07b1e1a8e118adbbd50898c4c1bd7f90d4b102ff96b5eb06ffa1f8df03e5f9cec707e68591bb09e68af2f502ccd785e904ccdce7a3275eda0afd01c4000801ca0106ff91ffeb07a0b2f2f707e2f4d98f088495cc9b09aaba8bd709cbdafee30a8e9ce4fb0aafbdd88704d892c1cd04f9b3b4d905bbf59af105dd968dfd0783bacdb907a4dbc0c507e79da6dd0888be99e90a93c5912bb4b89d6df69eb5018f9791c102b5bbd0fd02d6dcc48903999eaaa103babf9dad09b38ba6f309d4ac99ff0a96ee80970ab88ef3a30ebc92df2fdd85eb729eec830193bfdf8f078c8be8d507adacdbe107efeec1f908918fb58502b9e49ecb02db8591d708d3d19b9d2759840ae301c2000701e9010c12010b0601070003030303000007b3cdf3e10582b3b6851ffebacd0bcef2ccf10db8fce8a50b87e2aac906a5adaf9103f492f1b509cbccfac7079ab2bceb02b7fdc1b306e383d701f0ed9f8b0d9fe1b1af08bdacb5f7068c91f89b1bbcb8930bcab0cab706e7fbceff04b6e191a306a0ebacd703efd0eefb0cedaac3c30abc9085e702b3bbbef902a1819d08fffad5e506cee0988908b8eab3bd0687cff5e101a59afaa90cd48f8ccd04cbbac5df029aa088830b97f9dccb08e6df9eef5e8ad8810c8cfeeaa50484aaa3b7273fdf09f30302008903030000030307000103008101db002f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block12 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩,⟨113,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 57 0x303000300051201091001050f0103030003001230011224010c18010c1201060c010506010700030303030000010300810c00330101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block13 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block11 (.cons rankNinePacked7V6component_79Block10 (.cons rankNinePacked7V6component_79Block12 (.nil))))
      30 345 0x802b001060010a3cc9188bcbb0afad68881bca728e9f5f3bbff0f8789cba4c8cb08c1d0fcb9d4c70398daf3b2d4b30cce84bfdce0eb07a58eb6d5e0d70ed49ea1aea6fd09aba898a7a6e912e0d1e4d1b3a10db7dbdbcab38d06f2a38cdfbf8901c9ad83d8bef50afed6d082cbad05d5e0c6fbcb990bb5c2c1f9fc81068cccb8f2fbed0fc1f6859d88a50a98fffc96889103d3c7adab948d12b1e782dca0d907dffaf0cea0b102b784e7c7a09d09e694d29fe6c304bd9ec998e6af0df2c895c2f2e708c9d28cbbf2d3028499bdd0fecf10e2b993828b9b0690cd80f48af367d6f7ed8adf0896e6e2c5d18502edf0d9bed0f10ca39aa5e8dda906faa49ce1dd950ea9b487baa3bb0980bdfeb3a3a710afcde98be9cd2701de01aa019a03020089029c00060e01050000000400061201060100061e01120601090c010c1001060401070003030303000003030000010300811000370101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block14 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩,⟨103,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 1307 0xa04f801030100060a9601b8dae99f078489cefb59eb82b306a599e88f07fcc9c0db04e7ba9ab7079dd9d9ef0488cab3cb02be82e0b90889b1c69501df92f9cd07aac1dfa921b3abf505ece291d108a381d189058df2aae504c8d2ceed01b3c3a8c903e9e2e88154d3c1dd02ac839aa907f7b2808501cd93b3bd0798c2999905cdfac68702b8eb9fe304ef8adf9b01d9fbb8f703b1ab91c31c9beb9f02d2bbaad7089dea90b306d3a2bda103be9396fd05f4b2d6b502dfa3b0910194dbdcff06e08ac2db0595c2efc9277e860cb701c30009039c01ebd6809d0582f7afb107b1ba8dd908c8dbbced05b0a6e9d106c7c898e508f68af78d0180d0e7a101cca1beeb02e3c2edff059285cca706a9a6fbbb0390f2a89f04a893d7b306d6d6b5db07edf7e4ef069a93fb8707b1b5aa9b539cc9c301eabdf8d707dee4e4bb08f68693cf0297edb2f703af8ee28b03fadfb9d5059280e8e907c0c3c79108d7e4f6a505bfb0a38906d6d1d29d098594b0c5018fdaa0d901dbaaf8a302f2cca7b705a18f85df06b8b0b4f30784818cbd089ba2bbd108e6f3939b2774e20c9801c6000801cd0106cae4e3a301d0b98a8f0194dac9e705d3a7e2d3099ab7faef04a08ca1db03e4ade1b308a2fafa9f05e5e58dd56bb9b4c12fdaf49904eea88d8508b5b8a5a103bb8ccc8d02ffae8be507bdfba4d1049be5e2b908dab2fba5089ed4bafd03a4a8e1e906ebb8fa8501f18da0f101b5aee0c905f3fbf9b503b6e68ceb07f5b3a5d707b9d4e5af02bfa98c9b0686b9a4b7018c8dcba350af8afb058efca3e702d1e6b79d0790b3d08906d4d58fe101daa9b6cd08d68cbc8303dbe0e2ef019ecaf6a5276de30bfb0302008901c9000c0c010901dd010601d7010501d101000005e8b3c38907a588d3cd0a9eb2f4d544fc949907f4a5e6ed09b0faf7b1019499a7b902d0eeb7fd08fa9ef8df0ab6f489a3029a92b9ab03d6e7c9ef0b86919cc301acdabc8704a684dd8f05e2d9edd30487e9f38b05c4bf83cf08bde9a4d709fabeb59b0693dc96ef07d0b1a7b30ac9dbc8bb70a4e7ff0799d5a8e108d6aab9a539c8e9ad01f69df9f109a5c7ccc50ae29cdd8902c5bb8d910482909dd50aabc0deb75289fdfb03cbb49f83058889afc71badffa901d8838fed0881b3d0cf274ecc0aff01c5000a03bd010303070001fa8cf5ef06bfb8ba8b0487e69ec308cd91e2df08a398efeb01a69b90870ab0f298bf03b3f4b8db0bb7deece904bae18d8502838ef1bd06c8bab5d9069ec1c2e50ae3ed878108ac9aebb901af9d8bd507aeb092dd31b2b2f909bc89bbb102bf8bdbcd029592e8d906dabeacf504a2ec91ad08e897d5c905a9d8e5d709ef84a9f307b7b28eab3ab4aec710bbbbd304d5e6ffef029e94e4a706e3c0a8c303a581b8d107eaacfced05b2dae1a509f886a5c106b9c7b5cf0afef2f9eb07c0b489f92747950aea0302008901cd000501f201d7bdb596f301b58da3f09f70ad81a2f74dfceffca302f285f4b6ff02cfd5e390ab028af5c0c38301e8c5af9caf01d7ada6c98501b4fd95a2b1709cf2d5894dece1aeb502f1f5e5e99102cfc5d4c2bd028ae5b1f59501e8b5a0cec101d78d89ada901b4dcf886d56ffcd5b9ad4dccc492d902f1d5c8cdb502cfa5b7a6e1028ac594d9b901e89583b2e501d6fcfadfbb01b4cce9b8e76fecc6ebbf4dbcb5c4eb02f1c5b9ffc702cf95a8d8f3028ab5868bcb01e884f4e4f701d6ecec91cd01b4bcdaeaf96fdcb89dd14daca6f6fd3c949ea3d319e48cfcff08cc84a9d5273fc10ac2030200890303000003030700030300000103008101f500350101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block15 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block13 (.cons rankNinePacked7V6component_79Block14 (.nil)))
      17 610 0xe0a010700020006140108280101d901a004000528010704be0102bd89adf1017b980dc70303008900000303120006049e010be002c1008203030709000504a8010300030304000e0491014be8cef34dd9e8bf51bc9bd753adb5a306ee95ef08dfafbb0cc1e2d30eb2fc9f0fabc985119ce2d114ff95e916f0afb520a6afb12297c8fd25f9fc9527eb95e1429bfc89448d95d547efc8ed49e0e2b95396e2b55587fc8102f58fe904e6a9b505def69b07d08fe70bb2c2ff0da3dccb16d9dcc718caf6931cada9ab1e9ec2f71f978fdd2188a9a924eadcc126dbf68d27d4c2f329c5dcbf2abea9a52701d7970eeb0302008920ebbecf10fadbdb478eb5a3379dd2af3ddf839b2deea0a70e8cdabf549196fb219e95e911adb2f547c18cbd37d0a9c93e91dab52ea0f7c10ebfb1d954c3ee952283c49d1292e1a948a6baf138b5d7fd3ef788e92f86a5f50fa4e08d55a99cc922b69bb712c5b8c348d9928b38e8af973fa9e0832fb8fd8f0fd7b7a755dbf3e322e8f2d112f88fdd498be9a5399b86b106a8859f4cacc1db19b9c0c92701c7bd0ece030200892fdabba524a4acc90db88f91028280b51ee8d69913b2c7bd52bbc9b54785bad916afe3d30af9d4f74a82d6ef3eccc89305bdfec74ffd8f9b3990f1e32ddae38739cfd3df2e99c58317ada7cb0bf798ef28ddeed31da7dff706bbc2bf50fad39320a4fc8d14eeedb153f7efa948c1e0cd0fb3978103fd88a543868a9d37cffbc106faa4bb51b9b58f3acd97d72f9788fb54b6d1a54980c2c918aaebc32701bbff0ea40302008903f20009010105040103030503000801010710010303030306000303060900060101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block16 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 2653 0xfa3b0a70b9defd103dfa59b03038ba812ac0303008906b59dc1099892d70388869d0302f6a912960303008903030db204a9008235b5a78531a5e7c92986e8d124f7a99510a9ebe90c9aacad03fbadb542d2d4e91f97c1d31b88829712e9839f0ed9c3e33cf2eda738e3adeb30c4aef32cb4efb735c2dddf31b39ea329949fab2584dfef10b7a2c30ca7e3870488e48f42e08bc31fa4f8ad1b95b8f112f6b9f90ee6fabd3d80a48138f0e4c530d1e5cd2cc2a691098792fb04f7d3bf3fbfbbb73baffbfb17f4e8e513e5a9a93390fd832702c1a211ed01d60006138d0103f6c7bbdf8b66b3dceeff02cdafa39fe703c0ed86b89b03fed0b4a9df6ebcd5b9d302d5b89beabb03c8f5ff82ef0b90e3b6c77ecec6cefb02e5ca8cffe303d987f098971399dc819b0186d7bf99cf02edd385cab703e190e8e2eb029986f9aae5038cc4dcc3996feee0ebc101e3acc483f502a18ff1f5b90394cdd58ded77f7d9b69501ebb5bccec902b1a1e38ae103a4dfc6a395018889cacbbd01fbc7ade3f102b9aadbd5b503ace8beede9019092c396910283d0a6aec502e1d7b6cad903d59599e38d01b8bf9e8bb502abfd81a3e902e9e0af95ad03dd9e92ade101c0c896d68902b485f9eebd02f9f2a0aad503edb083c38901d0da87ebb102c497eb83e50381fb98f5a903f5b8fc8ddd01d8e380b68502cca0e3ceb9018496f496b301f7d4d7aee703ded09ddfcf4ebcbeefc3018c9fece18701ffddcff9bb03e6d996aaa356c5b7ba97019cb1ddf6af028fefc18ee303f6eb87bfcb66d7a8cfbf01a4bad6c1830297f8b9d9b703fef4808a9f6ee0a19a9303aaa7f3eacd1a9494fac102818fdbaba902f4cdbec3dd03b2b0ecb5a1229d8dc595028998d3f5fd02fcd6b78eb101b4ccc7d6ab02a88aaaeedf0bb4af97877ef292afbb03bab9e4fff52aa6868fe902e5edd8e0a34f1998058902f90302008910bf959b23fca6d7088fe2df1bccf49b3a97e4d70aee8fa331e8b29b02bedce72dd0d8fd418deab925a1a6c138deb7fd14c2c1c927ffd3850c938f8d1fd0a0c9258cf9d138ca8b8d1cddc795309ad8d10bfee29d1fbbf3d903cfafe1178cc19d429ebdb312f4e7ff39ef8af70ac5b5c32990a5ff3ccdb7bb20e0f3c3349e84ff1cc99aa53086abe11499e7e927d6f9a510828ecb23bfa0870beab5ad2702959010eb0302008923f0aea72dcab9f340fed18b07f1f5e738b4afe3428ebbaf12dbebd71cb5f7a342d6b0c109c9d59d1cfdecb526d7f88114b3cb8d1e8dd6d931c1edf13b9bf9bd3dbbce8504aef2e117e389f921bd95c50f98e8d118f2f49d2ca78bb53681978119bae9af2394f4fb36c98c9340a397df2dfeeaeb37d8f6b708a6a6df1280b2ab38a0ebc941faf79512c8a7bd1ca2b38942c2eca709b691832fd6caa1270280f210ca030200893c9be0ab0101f28e109b0303008933d4cae90101dece108c030300890ff4edb70101ccf60fc60303008906cb001d0101070601030303030600018d95b3b4f939c0c3c9fd4ecadc85f501b7a9e4ace9018de9a5b9dd3a94b5cee14f9ece8ad901b7fdd6b1cd018e939ebc8f3abeaed1934fc8c78d8b01b8a7cfb3ff018ee790c0f33b92a0d5f7509cb991ef01b8fbc1b8e301908ef4cabb3cba84dfbf51c49d9bb701baa3a5c2ab0190e2e6cf9f3d8df6e4a352988fa09b01baf797c78f01918cdfd1d13db7efe6d552c288a2cd01bba190c9c10191e0d1d6b53e8be1ebb95395faa7b101bbf582cea501928acad8e73eb5daedeb53bff3a9e301bc9efbd0d70192b4c3db993edfd3f09d14f59bfadf2716fb04ec02ed0302008909e0faabd7c3d30dbdfbcdb6e09f05abf489d5a5d70988f5abb4c2a30c8df1ccf0ddbf1ee8e7b086ab07d8ebaaeebfc30bb5eccccddc8f05bea899edb0c5099ba9bbcccd910189a1f7eb92c904e6a399caaf9507eb9fbb86cab10bc8a0dce5e6fd03b6999984acb507939abae3c9810cc58dfdb8fe89568597f8a6f5089087dbb6e08d0bed88fd95fcd90ef2859ed297f50382fcb991c0e10abcfefccff9f90e9a809eaf96c508a2bbebceeafb0bffbd8dae87c703edb5c9ccccff07cab6ebabe9cb0acfb38ce884e70eacb4aec7a1b3069aaceae5e6eb09f7ae8cc583b703ffe9d9e4d7ed07dceafbc3f4b90f96edbf82add103a7e4d9c1d6bd0cfcaaae819ed3018da1c8c0c7bf0ae1e79d808fd527029e01c101a803fd000603dd010601000505c00104a9b89ae9d302ff98a394a72ad8b3e9cf03fb898dbca302a2ba88b9c7789a90e49b039eaaf2e1c301f48afb8c97038f8eb581af01e4eebdac83048aff9fa9ab02e0dfa7d3ff018890a2d1a304d8c0fca3f70284818cf99f59e195a3f302c1f9c28d9d0197d9cab7f103bdeaacb5990293cab4dfed3afbafdd91048bac89afe501b6ec9a858d0ccca2afe101a7cfdca4f904f880b5f7cd02a3c0c6ccf579a0cef7c9049ba29b9ced02f182a3c7c11cc2b49ce903ecf38defbd03edcce1fcb102c3aceaa78504e9bdcca4ad03bf9dd4cf8101e6cecfcca53caed7f6f902e2bfb9f4a101b89fc29ef502d3a2fc948d01a98384bee103cf93e6bc8902a4f3eee6dd4ca4e9e481049cd5c3b6d501c895d48bfd1df5dcb6d102868e899ffb5bee91cacf0381fef3c7f701d7defbf2cb04f9e0c897ef03cfc0d0c2c37b80e197eb04cbb1baeabf6be4a3b7d704bc94fd8aab01e7d58ddfd33db5968aa703dfb6e2afcb02b596eada9f04dba7ccd7c703b187d5829b1ecfb0c3c503ef808a9699019ac09aebc104eaf0f4be950392a1efbbb901e881f7e68d048e92d9e3b502e3f2e28e8904cc8b8ef7b303a1eb97a2874daba7f7af049ddc81ca83018ba3dd8bad04dbd4b6de8101c99c929fab4f12f804c002df03d1000601e20101a4f7a4f8c1019a98bddaf50184daef9fdd79fc88829144a283ee9539c39cd0c92485ce95b119a6e6f7e50185fbf1f7977b9d8ad9cb65dfbc9eb35b80d580e725a6d0eceb1ac7e9cf9f058a9b948701deb4b192eb48858bf4c33da6a4d6f727e8d69bdf1d89eefe9301cbb8e886c701c0da80e8fb01ab9cb2ade301a0bdcb90972989d8f3991eaaf1d5cd08eda39ab501e297b9999901acbdb5859d01a1decde7d1018ca0ffacb90181c2988eed0a8ea5f1ef01e3b8bbf0d301cdfaedb5bb01c39c8697ef4be893faf14189acdda501addeb7dcd7270f9b049a02d6030200890303030301e4000c02e40112c9f78f24b8c6ab05aefdf3179dcd8f2ddff2ab3fcec1c720c4f98f32b3c8ab3baaeff90ab2d8a52e8ff6dd3ffec5f913da84a525c8d3c106bf8b8918addaa5079f93ed198de3893ceb81c10bf2e9ed22b58f8934a3dea5159a95ed2788e58930808cd741eedbf322e593bb34d3e2d708afa1831a9df09f3dfb8ed70d82f78315fa9ed127e8eded08dfa5b51acdf4d123c59c9f35b3ebbb3eab93892701d0ac0ef7030200892fffbfa5408d91f91dc1d0b12dcfa3853bacd9b908d3c59d28eeeac538fcbd994183a6c30eaa92a72ec5b7cf3ed38aa309c9d9e719d7acbb39f2d1e30799bdc720a48e8f30b1e0e30de69f9b1df3f1ef2bd1a8a33bdefaf71993b9af29a18c8331a7f5ad41b5c8811eea86b92ef7d98d3cd58fc109fbfba52a97a0cd3aa4f3a142abdccb0fd2c8af2fededd73ffbc0ab059bc2e515a995b91daffee32701c4ad0ecd0302008902cc00080c01010800810400110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩],91,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block15 (.cons rankNinePacked7V6component_79Block8 (.cons rankNinePacked7V6component_79Block3 (.cons rankNinePacked7V6component_79Block0 (.nil)))))
      25 279 0x303020006040103000200110a010714010a1001000000030005060105010005060106000303030300000303000001030e000801d6010fe7daeed90eb090bedd0bc0fbdee50a89b1aee902f3bdbefd01bbf38f8110cbe8b6890f949e868d0eb8b8ee8f0d80eebe930a91d9de9b08da8fae9f01c49bbeb30cd18eb70f9cc6b5bf0de4fc85c30bd9f4ecfb0aa2aabcff07b395dd8705fbcbad8b10e4e1c49f0fad9794a30cbe82b4ab0b86b884af0aaad2ecb108f388bcb50683f3dcbd04cca9acc10fb5bfc3d50dfdf593d90b8ee0b3e109d79683e508fbb0ebe707c3e6bbeb04d4d1dbf3039d87abf702c1a293f90189d7e3fd2df2cbff273adc08d2030200890001cb0011140103030500010800810800230101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨83,2,true⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 1956 0x606010303030306000180a8aefdf146fe80d99578a8bcdaed3efe8eb69168a8d894e52efea9f08960a8e5f1e126feb7cd850aa9a0bad774fe8ae18b02a9ae97d36cfe98be870196a8e29cdb5cfeb3f7ff018ea8eff9d754fec1d4fb66a9b4cac32cff86a5e75ea9c2a7bf24ff9482e34ea9dde1b714ffafbcdb46a9ebbeb30cffbd99d70194a9bed2b95aff90addd018ca9ccafb552ff9e8ad97ca9e7e9ad42ffb9c4d174a9f5c6a93affc7a1cd1eaab08f9f0188ff9ab5d316aabdec9b0180ffa892cf64aa9180a12affe2dbc50eaacbc997271ab3059902ff030200890d919cbff786ab0782d4f1f6f3d708aefeafff94cf02a0b6e1ff81fb0cb3faea97f7b706a5b39c97e4e307d1dcdaa085db01c3958c9ff38705a0cdd2a48ced0cdbbedeacc0b93eafc2ac9b9107f9a0ceb4cedd04c3abfcc4fdf90bfe9d88cdb1c50daac6c6d5d2bd079bfef8d5bfe90388e8d186e0910ac3d9dd8f93dd0bf0839b97b4d505e1bbcd97a28102abc6fba7d19d09e6b887b084e90b92e1c5b8a5e1058499f7b8938d08e1d2bdbcacf302d38aefbc9a9f03ffb4adc4bb970bbaa5b9cceee30884b0e7dd9dff01f5e999dd8bab03a292d7e5aca30add83e3eddfef7183cfe9b3b508abf4dbf1e78109d89e99fa87f903c9d6cbf9f5a507a78f91fe8f8b0198c7c3fdfcb704f6808a82969d2702c801cf01b00302008903f500080bac0102bdf7da87ab01d7ebe9bd9f0bd488a98703cdfbadf6fb03f7f3919cbf0391e7a0d2b301c5cfbfbe9b5fc3cef48f02c3b6e9aee701ddaaf8e4db119397d0c303d3babd9eb703fdb2a0c3fb0397a6aff9ef01cb8ecee5d76582de9bcb31fce5f6c503f4a48bc4b902a88caab0a101c280b9e69501ebf89d8bd90185ecacc1cd03e287e1c5b502fbfbf0fba937bbf59e8103f9e39aebf502adcbb9d7dd01c7bfc98dd101f1b7acb395018babbbe98903e7c6f0ecf10381bb80a2e542ba93ecf90484e1b9baed02b8c9d8a6d501d2bde7dcc901fcb5cb828d0196a9dab88103f2c58fbbe9038cb99ef1dd47f9a394b5048aa0c8e2a902be88e7ce9101d7fcf784850281f4daa9c9019be8e9dfbd03f8849ee3a50391f8ae999902def2b5f49301f8e6c5aa872ccee495ef03eef689e3e30498eded89a703b2e1fcbf9b01e6ca9bab830180beaae0f702e4b1c59bcf01fea5d4d1c3328df3bdab03f4b5998b9f049eacfcb0e303b8a18be6d701ec89aad2bf0185fdba88b352f7c1e3ad04959ee7b1a102c987869d8901e2fb95d2fd028cf2f8f8c101a6e788aeb5048382bdb29d039cf6cce89102e9f0d4c38b0283e4e3f8ff37cd82e4e703f9f4a8b2db03c6eeb08dd502e0e2bfc3c902addcc79ec34f15e304e902f003d5000601db01148bd886e93691e6b8bd7a9e839be5019ca491cdb9018080a7c98d01a286b5fae11fd0a0e1b941d6af938d01b5facfaa9f11beabdfa355cac8c2cb77d0d6f49f5baceceff37db2fba1c701c1bf9884ef1d82f4b9f36cd3d9f7eb018ed9e8a9bf0ca3d390972ea9e1c1eb1285f7bdbf348c85ef937898a2d2bb019a9eb1848f48809f9ed16a86add0a501ae92cab3cd09d6a6e8d101b3f4eee0f50fb8cb95f953c4e7f9a175caf6aaf523ace4c5b745b2f2f78b0189bf8fdab301abc59e8c8759a78ca6c97bad9ad89d298f88f2df2711bf04c102e701d5000601e20142848be2dd43aaaf96e145f6f5fee9479d99b2ed4ddccab7814f82edeb8551cfb4d38d52f5d8879101bfbae98beb01c0e18cbfef01c3add3a7f701c4d3f6dbfb01cb93a7e08f01ccb9cb949301cf8691fc9b01d0acb5b09f0ae0a6b3a70c86c9e7ab0ed390cfb30ff9b483b716b8e587cb17df88bbcf1aabcfa3d71bd1f2d7db01889783dcb50189bda790b9018c89edf8c1018db091acc50193efc2b0d9019595e5e4dd0197e2accce5019988d080e92de9e2b0932f9085e49731dccccc9f3382f080a3019fc88184fd01a0eea4b98135cfb6e8ab270e86049302dd01dc000502de0103010010048f0116b496c70c86c6f331be95db2790c6872dbfa5f32391d69f0eb6b6f70488e7a31bfbb6c111cde6ed3785b5d52cd7e6813386c5ed28d8f69913fdd6f109d0879d2789f6b51cdca6e1088187b937e6a5f5048297d133e7b68d1f8c96e514dec7912cd196af22a3c6db0dc8a7b3039ad7df09c9b7cb39aed68724d3b6df1aa5e78b3298b6a927eae6d5138fc7ad08e1f7d920d4c6f716a6f7a32e99c6c12701efc710810302008905dcb99d35c5b58120f1d0a916c7ddfd1d8990b112df9e85389ea7bd2df4b59128dfbbfb1eb5c9cf09e1e4f739cae0db05f9a4ff35e2a0e3218ebc8b16e4c9df34d2d3a72aa8e0fb15d4fca30bab89f711ecbcab07c2c9ff2d81d3b722d7e18b1dc2e7f51398f5c938d7ff812eae8cd534efbf892ac5ccdd15f1e8850bc7f5d906b2fcc3369bf8a721c893cf179ea1a31289a88d07dfb5e102cabccb2701e1e30fd4030200890390d18f04d585ab07ddede309a2a1ff10f8a78b12bcdba715c5c3df1789f7fb17ec928919b0c6a51cb9aedd1dfde2f925d3e88527989ca12aa184d92be5b8f50790a5ed08d4da890bddc2c10da1f6dd14f7fbe916bcb08519c598bd1b89ccd91bebe6e71db09b8320b983bb21fdb7d729d3bce32b97f0ff2ea0d9b72fe58dd330c7a7e1328bdbfd3594c4b536d8f8d137bb92df38ffc6fb39e1e1892701cfcb0fc50302008903f2000a0d010303060300140101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨83,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block18 (.nil))
      26 1617 0x4f4d9ee88bfdb02ebe893b5cbe70792b6c986a49f0589c4eeb3b0ab0395be948bad87018cccb9b8b99305b39aef8991cb03aaa994b69dd702a5f0a78ce3dd1cfeccb9efe904c3cd828ac8a102badba7b7d4ad46d4cd8fd18906f694ddb39db502e4b1a88db5cd5bbfcdbac1d905c0cf848bec8103b7dda9b8f88d07deabdf89d0c505d5ba84b6dcd103e1b3aa8ed9ad01d8c1cfbbe5b905ff90858cbdf103f69eaab9c9fd02f1e5bd90908368f3e2bd9c8f058fc2988df4c70386d0bdbb80d30192c9e392fdaf07c289f3b6c9db03b0a6be90e1f301a7b4e3bdedff22fbf694b48506d2bc86b880b102c0d8d19298c937e6f6bfa4d507ebdff48caafb05e2ee99b9b78704deb5ac8ffd8d27078402ad01ce0292000705d3010505e3010600030308a2068c008230a2a9cf0103e1c4149f14000605f901000004e0e1e105c981bf0bc692ed0303cfc413ef14000a09cf0103031fdab3ff2ac1becb05fce5d310e3f09f0cd4b78b17bbc1d72d89d6ef37f0e1bb209aefd92b81faa506bda1ad11a4abf90d94f2e517fbfdb12dca92c938b19d95219be78d2c82f1d907be98e112a5a3ad0e95ea9918fcf4e52ecb89fd39b294c921dca2e72cc3adb307fed4bb12e5df870ed6a5f319bdb0bf2f8bc5d739f2d0a3229cdec12d83e98d08bf909513a69ae135e3978f06b7b3cb28f4aff92702f8db13aa03020089000043cbad96dd508d858ae16990b4f2e975d28ce6ed21bcf8b8d12dfed0acd547828094dd53c3d888e110b5de89cb1cf7b5fdcf35fae5e5d742bcbdd9db018184f59def018dc6cd91f313ecb187cb20ae88fbcf3ce88be1d749a9e3d5db62ad93bde36eeeebb1e71ad9d783cb279baef7cf409ededfd74ce0b6d3db09d2bcd4c5169494c8c92f97c4b0d13bd99ca4d57aa1d3e8e90186e3abdced0d898fd2c519cae7c6c9699ab9b9e375dc91ade7018edfc195ef08c3cd97c358939f8add64d4f6fee121c6fcffcb271dc505bf038d0302008976c783a0b0a303f79786f784cf09f8b78ea4ada7028bc7d5dfaab306a198abf4f8ef09a1e8afcbcd9b04b5c8fadd9ed307b698feb3f2ff08f6c1809f9d950189d1c7da9aa1078af1cf87c2f90a8bc1d2de97a503b3d2ecd88ec106b4a2f0aee2ed01c883bbc0b4a504c8d3bf9788d1039bb681e5c8b9069c8685bc9ce501afe6d0cdee9d04b0b6d4a4c2c908c687aaba91855997f1f58e9106dab7f9a2b6e909db87fcf98b952df0c2c8de8b03aec0c69fb2b709afe0cdccdb8f01c2f19587d89b05d8c1eb9da6d708d991eef3fb8303ecf2ba85ccbb06edc2bddca0e708adeabfc7cafd40fb8782c88906c29b8eaff0e109c2eb9286c58d15d3d7d698830396a3dbacecaf04d6cbdd9896c527039b01e801bd030200890303060596001104e7010604a20108959f990e97d4d309c9badd0303aeb313bf1200060486010bf005cc008204c6a2ab0102f1b2139203030089000003a2bfd782a302838cafeab703858fabbe9f01e5dc84a6b302caaed4b69701aafbad9eab02acfea8f293018dcb81daa7019a8ccf9dff03bbc2f289d37cdca3d9fb039e92c6c5cf41fbccd1f302e3b1efbdc724cba18def02c681c3f9c301f6a7f0adcd56f4c995e101d8f7c4e9c939c49dd1dd019e96ede1c103bfcd90cd950180e6c29dbd03a29ce5899103aedeb2cce9028fab8bb4fd0391ae8788e501f1fadff0f902d6cdb080dd01b79a88e8f102b99d84bcd90199e9dda4ed02dee1ed87e101bfaec5eff502c1b1c1c3dd01a1fe9aabf10286d0eabbd5679dc3a3e901e9a0bef7d149ed97dfe556aee5a3bd02f7e5888f9138feb9dfb902dab4dccb8d03bf87acdaf1029fd485c38503a1d78196ed0282a3d9ff8101b2ca86b38b1396df9b9f019599daef8703b6cffddadb5ab983e6ff02fbefa6d2d33d88d8a2fb02debefb8ecf02eb80c8d2a701cbcda1babb02cdd09d8ea301ae9cf5f6b70292efc6869b73bc9eeeaf01f5bf9ac297568bf3aaab06b29fdeb502a7e8c2ca8903a9ebbe9df1028ab897868502ef8ae795e901cfd7bffdfd02d1dabbd1e501b2a794b9f962cdc0ee83038483e3d9d7459d95a9ff02e6d3b895d30296f9e4c9dd77c6bdb1f127ece9e5fb4f1cfb05b8038b0302008932a59ab50102bed212870303008918e4ccf90102a7b011e30303008903030303070021b38da10101fffb11a1030300892ce8c0ef0101ebcf10d6030300892ec4a2bd0101dfce10c7030300890103008104b8002d0101050401030305000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 503 0x50283010b06010701000501f101000008e4f091c907e9bdc78d05f2d8b29504f7a5e7d90ea8f3ad0de7c292f10bf0dcfdf90af5aab3bd038dab999f0291f8cee31b93b9eb0df4acd9af098bafe583088ffd9ac706999885cf059de5bb9306b2ed92cb05b7bac88f03c0d5b39702c5a2e8db0cb0f1deaf0bb5bf93f309bed9fefb08c3a7b4bf5ba89aa10eb4c1b9e50cbddca4ed0bc2a9dab106d9ace68505ddfa9bc903e79586d102ebe2bc9509d8af8bf708dcfcc1bb06e697acc305eae4e2870cd7b1b1e90bdbfee7ad03f3ffcd8f273be909cc01c7000c029a01030302001702ac010806010303030600039fa093f4eb019bb1c1fbf701fab3d98a8f04dda4c2919b0497ba9eb4d70293cbccbbe302f2cde3c9fb6edf91d18704d3c7a3d4cd02cfd8d1dbd903aedae8e9f101aaec96f0fd6581f394b903c7f2dc9bc504a6f4f3a9dd02a386a1b0e902d5b688949151c7b69b9d01b0c9cda9b50493bab6b0c103cdd092d3fd01c9e1c0db8902a8e3d7e9a124f585f0ad0489dd97f3f30285eec5faff02e4f0dd899761828b90a31b97e7b3df02fe88d0baeb03dd8ae7c98301d99c95d08f57a4ecd3d503ba95d5dae1049997ece8f90295a99af0850193b1f1f3cb03f6a2dafad702f4abb1fe9d273698099003020089030301f300050e010b16010303070300090801010300810400130101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block21 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 2199 0x6039c011ed7d9cfe50688dea9b115e5dcbcc91dd49bc6950481e296910bf0a19fdd1bcd9fb2f502fea48cc10fd0e882e917bfa78cb506deeaefcd0ecda9f99915b8aaf9951da6ea82e10cc6ade5f914b4ecefc5088daf9cab0ffbeea5f71fd8ecb98f0789f192db0df4f292d715e3b19ca30582f4ffbb0cf1b4898719c3f7ffaf74fcd8fb10d1faec9318c0b9f5df1fabbaf5db06dcbfcfa716b9bde2bf1ea7fcec8b1bf3cf95b703a4d3ef831381d2829b1af0918be7019dd7dbe3098c96e5af18e994f8c71a99d2930cecddc8bb14db9cd28703fae0b59f0be99fbeeb12d4a0bee71ac2dfc8b309e2a3abcb11d0e2b59705a9a4e1fd0d97e3ebc91cf4e1fee104a5e6d8ad0b90e7d8a912ffa6e1f5029eeac58d0a8da9ced916dfedc5811eceaccecd0dedf0b1e515dcafbbb11cc7b0bbad03f8b594f913d5b3a8911bc3f2b1dd0f9cb4dec3178af3e88f06aab7cba70e98f6d4f31583f7d4ef1cf2b6debb0c91fac1d31480b9cb9f07d8fbf8850fc7bb81d11fa4b994e906d5bdeeb51aebbacb9b029cbfa4e716b2bc81cd4f5fde0b96038e000e01d30165b9d5df01d6daf1bb03b99da8f304aabec4cf08e0e4cf9b09d285eaf70bb4c8a2af67c0c68b06ffa5cff907f0c6ebd509d389a38d0ac4aabee903bca7d1b504adc8ed9106908ba4c90781acc0a507f4d4ccad08e5f5e8890ac8b89fc10bb9d9bb9d04b1d6cde905a2f7e9c50785baa0fd07f6dbbcd902d097cec703c1b8eaa305a3fba1db06959cbdb70acbc2c8830bbce3e3df01e0fda39702d29ebef308ea83c8e109dba4e4bd0bbde79bf570dfbfd10788c4c9bf07f9e5e59b02d3a1f7892754930aec01c5000d04ea010704e40107e5eeea8d0993a9e4e10bee9fda8945a4d4dd07a8cbba8108d686b4d50bb0fca9fd0881a4d15edee1fb028c99dccf04e78fd1f70694cacccb21bbb1ef01cef6acc304a9eca1eb05d7a79cbf0bfdaad1d754afccab03afa5c1d304dce0bca70bc087a1cb178c9c9f02f28291c7049fbd8c9b04f69ac9c506a3d5c49908fecbb9c10aac86b49504b8f799b905e6b2948d08c1a889b509eee384890ac5c0c1b30bf2fbbc8701f7bbb1af03a4f6ac8303fbd3e9ad05a98ee48105ffeca1ab2746d80aa901c2000803940121dda29f8f21b3dbb4f320e0cde0bb20b786f69f1ee7a4e3931ebdddf8f71dead0a4bf1dc189baa318fba9eb9b18d1e380ff17fed5acc717d58ec2ab1685acaf9f15dbe5c5831588d7f0cb14df9186af14caadd1a114a0e6e78513cdd992cd13a492a8b111d4b095a511aae9ab8910d7dbd6d110ae94ecb50be8b59dad0bbeeeb3910aebe0ded90ac299f4bd08f2b7e1b108c8f0f79507f5e3a2dd07cc9cb8c120dac08dc520b0f9a3a91fddebcef11fb4a4e4d51de4c2d1c91dbafbe7ad1ce7ee92f51cbea7a8d917f8c7d9d117cf80efb516fbf39afd16d2acb0e11582ca9dd514d983b3b91485f5df8113dcaef4e513c7cbbfd7139e84d5bb12caf7818312a1b096e710d1ce83db10a88799bf0fd4f9c5870fabb2daeb0ae5d38be30abc8ca1c709e8fecd8f09bfb7e2f307efd5cfe707c68ee5cb06f381919306c9baa6f706b4d6f1e9068b9087cd05b882b395058ebbc8f903bed9b5ed039592cbd102c284f7990298be8cfd0283dad7ef01da93edd3018786999b5dbfaeff48dbf9f11f958fd50ab1dac74f44c50aa2038c000803e70103030303070005bbef8cf3b9069af5d8b1b507d982efadad08b889baeba93293e7e19501919ab39f9102cfa7ca9b8903aeae95d98501fff3e9fccd02defab5bac9049d87ccb6c104fc8e97f4bd08d7af91aaa909b6b5dce8a50af4c2f3e49d0bd3c9bfa29921f698c1970180fce3ff9302bf89fafb8b039e90c6b98706f9b1bfeef307d8b88bacef0996c5a2a8e709f5cbede6e308c791c28aab09a6988dc8a70ae4a5a4c49f0bc3abf0829b03bdb69cf887049cbce8b68305dac9ffb1fb06b9d0caeff701cf9afc9cd302aea1c7dacf03ecaeded6c704cbb5aa94c308a6d6a3caaf0985dcef88ab0ac3ea8684a30ba2f0d1c29f09f4b6a5e5e70ad3bcf1a3e330b3bbdfdb018fba879dd704eadb80d3c305c9e1cc91bf0787eee38db707e6f5aecbb30896b8d4aab108f5bf9fe8ad0ab3ccb6e4a50b92d382a2a1038cddaf988d03ebe3fad68905a9f191d2810688f7dd8ffd04dabdb1b3c505b9c3fcf1c106f7d193edb907d6d7dfabb50bb1f8d8e1a12fe8d7df9d01edf5eedb9502ccfcba999102fcbfdff88f03dbc6abb68b0599d3c2b28305f8da8defff09d3fb87a5eb0ab381d2e3e70ff89d9fdf6efee8dddb019ec28ebcd901fdc8d9fad503bbd5f0f6cd049adcbcb4c904ca9fe293c705a9a6add1c305d8e9d3b0c14f3e880a8e03df000803df0107c1c3d0f99504cbbf9fc1a10b9af4e9f1b908a4f0b8b9c5069298eec281039c94bd8a8d09ebca87baa506f5c5d682b103b3c3a9d3d93dbef89be5078cf4c2cbfd0496f0919489028498c79cc50bc9d2c384d105ddc9e094e902e7c5aedcf501acc39680fb0af1fd91e9870585f4aef99f028feffdc1ab0cb8d6e0e9e709c2d2afb1f303d6c9ccc28b60c59b8a9709da819bfbbf06e3fceac3cb77f487d3e30abdae83bbef08aad6b9c4ab05b4d2888cb70c8487d2bccf098e83a184db01be80cdb0c70b83bac998d30597b1e6a8eb02a1adb4f0f70ed5eaf9b309d48fe6e1bf03e88783f1d77282d2b9e309ebbed3ab8b06f5baa1f3970189b1bf83af0aceebbaebbb08bc93f0f3f705c68fbfbc830c95c589ec9b099fc0d8b4a707e4bebfd8ad04eeba8ea0b90bbdefd8d0d108c7eba798dd06b593dda19903bf8fabe9a50a8ec4f699bd0798c0c4e1c903d6be98b2f160b9e6fafd07afefb1ab9504b9eafff3a102a793b5fbdd0beccdb1e3e90680c4cef481038ac09dbc8d01cfbe84e0930b94f880c89f05a8ef9dd8b702b2eaeca0c32093a2a8ff09e5cd9e918b03f9c4bba1a30183c089e9af0c83fc9eadb5098df7ecf5c103a1ef8a85d92bead8cde50baca6ed91eb08b6a2bbd9f706fba0a2fdfd4f37b109e903020089030300000102008103e300250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block22 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 936 0x1d7bbc1016fb30bd803030b000c01d4010989d29c8b0881adf09705f0e598af04e8c0ecbb0a96d5f4f7098eb1c98306fde8f19b05f5c4c5a705b1b2afad04a98e83b90298c5abd10190a0ffdd06beb6889905b691dca503a5c984bd029da4d8c908d8bdb9f107d0998dfd05bfd0b69504b7ac8aa109e5c192dd08dd9ce6e906ccd48f8105c4afe38d05809dcd9303f7f9a19f01e7b0c9b75f8c9dc3068da1a5ff0584fcfa8b02f4b4a2a301ec8ff6af01a7fde0b51fd9b4c108e6dbc0d907deb794e5079aa4feeb069280d2f705cdeebcfd2761820ba00302008901ca000c0c010901e0010601da010501d40100000cbba788c10886e29be50befb8e4ad07baf3f7d10ad7dc9c8506a397afa90a8bedf7f105d7a98b9509e5f6e5e705b1b1f98b099a88c1d304e5c3d4f70882abf9ab03cde78ccf07b6bdd5970381f8e8bb04bb96a0b306d1b3d703efa7fc9f0c8cc3b1c302d7cbb3f70af4e6e99b028bdd8fe30aa8f8c58701e5e5fdd90a8381b2fd0199f7d9c509b7938ee9029b919d089fb6c6c10c888d8f8907d3c8a2ad0be295fcff07add190a30b96a7d8eb06e1e2ec8f0af0b0c6e106bbebda850acab9b4d72745bb0aab01c8000a03de01030307001bdfc8aff702ff988bcab367e9b79fab03cba1fab9e701fffd94fe9374a5eae8cf02cc8783edc701c0afd9d88302f28bfba5a101e6b4d18fdd03be95ea94d502b2bebfff916799dac3bd03cad29dddf901b3a3c9b2f127cc9f9dad40c586aff503a3fdc9cab1018ccef59fa977cb89e502a4e2d2fe9101998ba8e8cd02f0ecc1edc501e59597d8810396f1b9a59f028b9a8f8fdb03e2fba894d302d7a3fdff8f018bff98c3bb27eeadf701d88987b2ef4cb1dd9dab01fe8dfeeac972b6d4d58502ca97edd9fd01bec0c3c4b902f09ce591d701e4c5bafc930396a1dcc9b1273ef20a9701e7000801ed0102a2f491ecdb22aac2afa72e81d7acbf02baa2bbe78b518796a48702dda7faded302e8ff8fdbeb68b5c09eb703f4fb8cb7dd01f4b1bcfaa9028088d1f7c1048ca9b6b28d02a38e90ef8922c4c1b1d52e9bd6aeed02babcbae9b9038c9ecdd5e1018bd4fe98ad0197ac9395c503a3ccf7d09101bab1d28d8d03c6d2b6c7d903d2a9cbc4f101d1dffc87bd51bb94a8e302dddbf8e3af02e9b38de0c768e9bea393038cb8ccd88f018beefd9adb0197c69297f303a3e6f6d2bf02a3c28ef3e522f8bfb6b12ecfd4b3c902baf0b8ee9501bacbd18fbb03c6ecb5ca8702c6c7cdebad27389009f10302008903030000030307000103008101f5002b0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block23 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨137,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 1292 0xad99f9b04f5d4e707f8a4bf0294da8b02b6af870b9cc9930e9f98eb08bbceb705c9e99d0eb083a902e8eec10bcf88cd0bf0ddc9068d9395098fe2ed03ac98b909f4e1e1049197ad0793e78501b09cd101d1f1cd0ab88bd90dbadbb107d790fd04e5abe30dcbc5ef0284b1870aeacb930b8ca08f05a8d5db08aba5b302c7daff0e9fdaa508bc8ff10bbedfc905db959502e9affb0bcfca8708dde4ed2779940c9801a1000f01d10194c196ef04a8c8a38b06d0d6bbc307e4ddc7df03deeaa8eb04f2f1b587079affcdbf08af86d9db08f98a9fe922fad08502cb88e8bd03df8ff4d909c3b3b1e56da3e2810395b1fab904a9b986d56deef9dd0281f685f904aa849eb105be8baacd01b8988bd902cc9f97f504f4adb0ad0688b4bcc906d2b882d707e6bf8ef324b6cbab01b8bdd7c7079ce194d308b0e8a0ef6edfdda70282e6e9c302cceaafd103e0f1bbed0688ffd4a5079d86e0c107e78aa6cf08fb91b2eb09c594f8f92769c20bdd01c2000701ea010c12010906010a059a010dafeded08c9f4adc102a2a8b0e90adeecf0bd06cc99b6e103b8b3b8b508e191f9dd05cdabfbb10483b8fc9b6fd2fdef0698b1bf970384cbc0eb0ac2a2c58f07aebcc6e30186f0ca8b09c3b589df1fa0daf708dbe59acb02b4999df30af0ddddc706de8aa3eb03caa4a5bf08f382e6e705df9ce8bb0495a9e9a50181c3eaf906aaa2aca10396bcadf50ad493b29907c0adb3ed0198e1b79509d5a5f6e9088bb2f7d304f7ccf9a70aa0abbacf078cc5bca305c2d2bd8d02aeecbee164f9bfcb274bc50ae401c4000701d6010503c801070005d9d38beb08ead3c6f7038ea6858f069fa6c09b09f5faafd70188ccb2e307aacda8fb0abbcde4870684f6e5cd0995f7a0d903b9c9def106caca99fd0aa19e89b901b3f08cc507d5f182dd0ae6f1bde906dbbe999109ecbed49d04909192b507a191cdc10af7e5bcfd028ab7c08908acb8b6a10bbdb8f1ad0786e1f2f30a97e2adff04bbb4ec9707ccb5a7a30ba38996df02b5db99eb08d7dc90830be8dccb8f07b285ccd50ac38687e104e6d8c5f907f7d9818503c18282cb06d282bdd7029babbf9d2744b40acf01ca000801ee010296c58186ff51cff6a7db01aad1f1f19303c8c8f899ef03b5d7e4cdbb01f0e2d9ee9702c9e4d5b7cf0184efcad8ab22b585a8d902c0ac8bd1b50399ae879aed01d4b8fcbbc901c1c7e8ef9503dfbeef97f155d4d9d9a902f3cbe082851d819ef48d02baf8a59ce90393faa0e6a101cf859686fd01bc9482bac903da8b88e3a550a0f3a4dd02ee97f9cdb9028bddb49de746e8a9bec3019feaa587fb03bde1abb0d703aaf097e4a301e5fb8d84ff02befd88ceb77a87fdef9317cdb8bfc102b5c4bee89d038ec6bab1d501c9d1afd2b16796eaa2df03858df0cbbb02a2d3ab9be9273d850aa801e6000c01f7010303030300003cfa81faa901f4e6e390ed58d4d1e1f50290c1b2f8b9019089f1b18d02c7f6d2c7d101abe4c198d902e3d1a2af9d03bfc7d2fabf6bc8e0b58303dba2a2e28b0187a3b09ccf06ebeed5a301bed8cfebe722c6bebcef01dab39fd3b301ad8bcdc2eb02e4f8aed9af01c8e69daab70380d2fec0fb02809bbcf9cf03b8889e9093029bf68ce19b03d3e2edf7df23edcae78101dbdaabfdc53fc89acecd01f7b4fbe59176fdba9de502aeea9bb4a90192d88a85b102cac4eb9bf503a6bb9be79752bca9a1db03c295ebcee36e96f989a701ca8da9d4c90381fa8aeb8d03ddf0bbb6af2735ea09f30302008903030000030307000103008101fb00350101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block24 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨127,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 2611 0x61f011f83f99117ff89bf16caf3950371ea0c97030313000c01d3010982d4bbf702eac3c6b310b6dbab03cebae5e701d8a59a930596a9a4cf02bc9cb9c705faa0c48307d9a2c9a101c191d3dd08bd99e8d502a588f3912ef3a7bd03ecf7b1f90192eac6f104d0eed1ad0586bee3f508c4c2eeb105eab683a909a8ba8de507b2a4c291019a93cccd08969be1c501fe8aec8103dd8cf19f079b90fbdb04c18490d307ff889b8f0688f2cfbb09c6f6d9f706ece9eeef54d8f9ab02b3dafec905f1df89850397d29dfd06d5d6a8b908b4d8add7029cc7b89303fbc9bdb12764870bea01c5000d04ed010804e701a5babfd507adc2dac967b390b102efbbaba502c1c4b1e904c9ccccdd08d9dd82c50bc59db906bad9aaf308c2e1c5e701fcd1fbcf0484da96c303d6e39d8705deebb7fb09eefbede301a0e488d708e59781af16ff9ca304a78fd28b06af97ecff0681a0f3c30889a98eb701c399c49f03cba1df9309fab5eccd01ac9e87c105bcaebda907c4b6d89d0796bfdee1099ec7f9d502d8b8afbd04e0c0cab139b4d7eb02c1bcf2df06d1cda8c708d9d5c3bb04b2c9d0f506bad1ebe90293c5f9a32754870ba101c300080395016d9794a70494ceffab0ae3bed5b30e8af6c0b71ed08dd7cb01ca8cc2cf0898fc98d70bc0b483db19bb88de931ce2c0c9970383f79f9f06abaf8aa316f0c6a1b71a97fe8cbb39b4e2c303e0eccdc715cba5838918f2dcee8d1fc1ccc49502bbcbaf991380e2c6ad16a89ab1b11cf78a87b9209ec1f2bd0debddccf5119395b7f917e2858e811b89bcf9850ba19b90990ec8d2fb9d1597c2d1a518befabca91eda87e0cd01d486cbd108a2f6a1d90bcaae8cdd1c8fc5a3f11fb6fd8ef505d8b3e4fd08ffebd08116fac0aab91aa1f895bd43aeebc503eae6d6c914affdeddd17d7b5d8e11ea6a5aee901a0a499ed138adccfaf16b294bab31d818490bb20a8bbfbbf10c09a92d313e7d1fdd71ab6c1d3df1dddf9bee30bab95999b0ed2cd849f15a1bcdaa718c8f4c5ab08e0d2dcbf0c888ac7c312d6fa9dcb15feb288cf07bbb1be910ae2e9a99511b1d8ff9d14d990eaa104f0ef81b50898a6ecb90ee796c2c1128eceadc503cbcde38706f385ce8b0dc1f5a49310e9ad8f9702a6acc4d905cde4afdd17b89ce59f4f51bf0b99038d000e06ad0105e09e88e107abb7d7bd0ac1eaf4f50c8d84c3d1148584cd9d15d09e9bf918e6d1b9b11ab1eb888d0fa18dd69510eca7a4f11482dac2a915cdf491851dc5f49ad11f918de9ad79fd86e502c596d5c11481c5bcef15ccdf8bcb18e392a9831aaeabf7df78e881ab02c481d08705dab4edbf07a5cebc9b1dc2b58aa31f8dced8ff76bdf6b702c1d7c5930ab9d7cedf0c84f19dbb0f9ba4baf310e6be89cf0f96d0a58b10e1e9f3e713f89d919f15c3b6dffb1dbbb6e9c71f86d0b8a36fbfd5db02bad9a4b718d7bff2bf1aa2d9c19b1db98cded31f84a6adaf05cee2b6fb0799fc85d70ab0afa38f0bfbc8f1eb1db7f7d9991f8391a7f56c80c5ad02b79a94890aaf9a9dd50bfab3ecb10f90e789e910dc80d8c505cba3a6cd0796bcf5a90aacf092e10bf889e1bd13f089eb8915bba3b9e518d1d6d79d1a9cf0a5f90aabdb8da70bf6f4dc830f8da7f9bb10d8c1c89718d0c1d1e31a9bdba0bf1db28ebdf71efda88cd30f8c92f48110d7acc2dd13eddfe09515b8f9aef105c7e4969f0792fde4fb18cfaccca94f49e50b83038b00080394011f86e9859d0299b2ab890f99f8f6e115da9c9ccd12edf2d9e919ae95ffd5038182cbad09c1a5f1991de9e083817ca9a8ed0dfceff4c514bd939ab111d0e9d7cd18918cfdb901e3f9c99108a49ceefd1d9b9bc1f32de4e7df0daeabb3b713eeced9a31182a596bf17c2c8bcab0195b5888307d5d8adef1bfe92bfd722beb5e5c30c91a2b19b12d1c5d7870fe59c94a316a5bfba8f23a68685e706b8cfabd319c480bb9f2084a3e18b09d790ace31097b3d2cf0dab8a8feb13ebadb5d720ebf481af03febda79b18a6f7b9831ee79adeef08ba87aac70efaaad0b30c8e818dcf12cea4b3bb1fceeaff9302e1b4a4ff17d8b2f7f51e98d69de107ebc2e9b90eabe68fa50bbfbcccc111ffdff2ad1f80a6be850292efe3f116bba9f5d91cfbcd9bc506ceb9e79d0d8edd8d890aa2b3caa510e2d6f0911de39dbbe975e6e1d515ece5b4cb1cad88dab705fff5a68f0cc098cbfb09d3ef8997109492af831d94d8fadb27a2a0c7159ea0f3bd1bdec499a905b1b0e5810bf1d48aed20e8d2dde303fb9c83cf18f29ad6c54f41ed0adb038c000a05cc010303070002f8caf8b6d948d897badd03ac9addc2e57ca7fcc6e931e6a3dafd01e3c7c6df8165b688e789029797abeb8d02f087fdad8f40959cb19303a3d7e2b99b73e581bd9f29a3a8d1b301db84cbd5b75cf38dddbf028ed4b0e1c302df828799fb2f8fa69dff0392d1eca68762df8baa8b189db2be9f01c9fed5c2a34bed97caab01fdcebaceaf02d6bf8c90b126ccab94b5038a8ef19cbd5a9c90a0c10fdab7b4d501c1bbdab8d943aa9cc0e101f58bbfc4e502cdfc9186e71e89b08aeb0381cbf692f351d99596f701aac9e6d8f902dcab89dcfd03b59bdb9eff273bcd0aa901e1000903e101cce3bdbcdb019ed387818f07f484dc89f705c5f4a5ceab0590f4d7a4af02e2e4a0e8e309b895f5f1cb078a85bfb5ff0899978af3d705eb86d4b88b018ee5e7c0f30a92a7f385a709dda8a4dbab07af97ee9fdf02d2f781a8c724e6caecfb04e6c7d0cf9502b8b79a93c9098de8ef9cb106dfd8b8e0e506aad8eab6e903fcc8b3fb9d0ad1fa89848508a3e9d2c8b909b2fb9e86910784eae7cac502a8c9fad3ad0bac8c8697e10af78cb7ede508c8fc81b29903ecdb94bb8101becaddffb5079a8ff6f48904ebffc0b8bd0fded3c1a50993a0df85d908dea190dbdd06b090daa09101d3efeda8f90ad7b1f8edad34f182ab8509b8b38defb904dc92a0f8a102ae81eabcd501f9829c92d90afcc4a7d78d06a0a3badff503f29384a4a908b3f48a86c30685e3d3caf701a9c2e6d3df0aad84f2989309f885a3ee9707c9f4edb2cb02edd480bbb33fc3c9ffe701ced595bdbf0ad297a181f305f5f6b48adb03c7e5fdcf8f0392e6afa59364d5f8e9c707ba87cdf2af058bf797b6e309cdd89d98fd079fc7e6ddb102c3a6f9e6991596c3aacd0b91e9b780d108e3d980c5850487b893cded01d9a7dd92a1069b88e2f4bb03ecf8acb8ef0ac2aa81c1d7089499cb868b01a4a88ee8a50aa7ea9aacd903b7f8de8ef34f3a890aa403d8000d01f101f9cbfff1c5029592cedff902cc9fecbce102e7e6bbab9503f1c7c5d399128da4c1cd499ac29eb564e1918ce972c4b8c483018e8b87b2b701c598a58f9f01e0def3fdd302eabffea5d7038686cd948b03bd93eaf0f303d8dab9dfa702dfb699e8ff02fafce8d7b303b28a86b49b03cdd0d5a2cf5cb0efcad377f7beb98701af84dc95ef01cacbab84a301d8aed2bbbd01f3f5a1a9f102ab82bf86d902c6c98df58d03d0aa989d9103ebf0e78bc527fd94e8ad43c3e3d6e151a78b8dfb6cedd9fcaf01a3faf7d99701bfc1c6c7cb01cda4edfee501e8ebbced9901f6cee4a4b32735e50a880302008903030000030307000103008101f400370101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block25 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block22 (.cons rankNinePacked7V6component_79Block21 (.cons rankNinePacked7V6component_79Block20 (.cons rankNinePacked7V6component_79Block23 (.nil)))))
      27 1805 0x3d1a38fe4bb05b1c1f8eeef0299e3dca4d703fa82c5af8b068380e4848f018b83deafc304cbc1b0c4ab06abe099cedf048ea09de4b705eebf86eeeb02d6e0eaa4d304b6ffd3af8706bffdf2848b01c880ecafbf0588bebec4a710c1b8efdb04acdee4e4b5068cfdcdeee902f59fb1a4d104d5be9aaf8506a0caa58901e6bfb3afbd05a6fd85c4a52effffefd904e9dbf2e4b106c9fadbeee503b29cbfa4cd0592bba8af81439dd8a58502a3bcc1afb905e3fa93c4a16bfd8defd505e3d68ee4a96bd9898fdd04ac96dba4c5068cb5c4aef901bd97f4a4fd039db6ddafb105d8c0e59901e5f7a9efcd06a0d39ce4a501a8d6978fd904e993e9a4c106c9b2d2aef501fa9582a4f903dab3ebafad42d5cee59502a2f4b7efc906bf91e3e4a301c794de8fd70587d2b0a4bf0fd5aacff30298d3c9a4f703f8f2b2afab619495e59302c1b2feefc723f383859f028491ec8fd305c4cfbea4bb4cd2b8cfef02d5d0d7a4f304b5efc0afa7019e91a3e58f02feb08cefc342b1ca859d02a2d0b38fd105e38e85a4b96b90ffcfed02f48f9ea4f104d4ae87afa501bccfeae58d039ceed3efc160f091859b02c18efa8fcf0681cccca4b70189cfc6cfeb05a5ecf2c4c52defeceff904ca8d98e4d34f0d9f03e502be03d1000601f2010601000b01f2010701010b06010601000806c401e0e2f7e309c7d584cf0795b99ea705fcabab930cb198dfaf0b988aec9b08e5ef85f307cce192df6780df950c80a5e08109ce89f9d908b4fc86c502b7b6c6e1019ea8d3cd0b9ebfe1a50a85b1ee9105d8a295f904bf94a2e5028cf8bcbd73eac9a907a8d7fdc5068fca8ab103ddaea48902c4a0b0f50890f2f1ab06f7e4fe9704c5c997ef03acbba4db09e1a8d8f708c89ae5e30695feffbb04fcf18ca70ac9c3ccdd09b0b5d9c906fe99f3a105e58c808d0bb1dec0c30a98d0cdaf03b2f099e5274dfa0ab801c5000d04f0010704ea0108f1cf8cd90b90e9a8dd01f8dce0e50497f6fce901ddb988fd03fcd3a58108bb87dd890adaa1f98d04fecec78f079de8e3930bdc9d9b9b24f6b79f0bc0f9c3b309d2dfb704c88797bf06e7a1b3c30aef8ebbfb0d8ea8d7ff03f69c90870695b6ac8b03daf8b89f05fa92d4a30ab8c78cab0cd7e1a8af06fc8df6b1099ba892b5039bcabd02a2b5e6c10dbeb8f2d50287928ed906c5c6c6e108e4e0e2e503898db0e705a8a7cceb09e6dc84f30c85f6a0f706aaa2eef908c9bd8afd02ede9d8ff2741be09f701c5000803970112abf7dbd321eaf7eea717aedb8fcf26eddba2a321b4a1f7c707b985869b26b785abc30cbbe8ba97168ad9abaf25c9d9be831b8dbcdfab01929fedff259383c7a30b97e6d5f75bc9f79f109aca89f317fa8a939d27b98aa5f11cfcedc7990381d0d5ed2782b4af910d8797bde502cafadf8d1289faf1e11bd8ebe2f901ddcef1cd20dbcf96f506e0b2a5c901a6f8faed10e5f98dc106a9dcaee915e8dcc1bd2396af82b1099b929185289992b6ad0e9df5c58108e4bc9aa518a3bcacf90de79fcea11da69fe0f526f590d28d0cf9f3e0e102bdd7828911fcd794dd0cc39dea811c829dfcd511c6819dfd218581b0d128e4c1b9fb0ee9a4c8cf04ad87e9f713ec87fccb0eb2ced1ef1df1cee4c313b5b285eb22f4b298bf03898685d712c88698ab088be9b9d317cae9cca71291b0a1cb21d0b0b49f179493d5c726d393e89b04f8b6edc514b7b7809909fb9aa1c119ba9ab4951480e189b923bfe19c8d1983c4bdb528c2c4d08906e7e7d5b316a6e7e8870beacb89af1ba9cb9c8323898ba5ad098deeb48110edaebdab4f3fbf09f1038f000803e2010303030307000aa48fe3e4d507c6e297cee1028c86ffa2f90c86da99ed850b8bf783dfc108aec9b7c9cd02f3ee9f9de516c0d387f103c4dcf59909fe97f7bfa504c3bcdf93bd01e68f92fdc96babfcf0850ae5ff97ba9105aba3ff8ea902cdf6b2f8b5019f9fccedbb0b99f2e7b7c705df97cf8bdf0381ea82f5eb028786ece8a70c81da87b2b306c6feef86cb03e9d1a2f0d703d6d5acddff79a7e0c88b0896cdaefca305b99fe2e6af04bebcccd8eb01e18f80c2f708feb4cef78f06a18782e19b08c5c0ecbf8705e893a0a9932db887fdab0aa88ba2c7b709ada88cb9f306cffac0a3ff01959fa7f8970b8ff2c2c2a30afcf6ccafcb089fc98099d702e4ede7edef07c09bd7fb0be4ddecaab70987b0a094c303ccd587e8db6fa7bbd2e70c98d1bca7ed09bba3f091f90480c8d7e69101a39b8bd09d28b7f5c2d90aa38b908ce504e8aff7e0fd028b82abcb8901f886b5b8b10bf2d9d082bd06b7feb7d6d503dad0ebc0e102dfedd5b39d02c0899da9079fe5d7d1c104c2b88bbbcd0393e1a5b0d336b3d99adf07d3d9a7cef704f6abdbb98303fbc8c5abbf019e9af995cb08bbc0c7c9e305de92fbb3ef04afbc95a8f501d28ec9938108efb497c799069286cbb1a504e3afe5a6ab0286829990b757abb385bd4f39bf09de03020089030300000103008103e600310101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block26 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨113,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 879 0xb06fc010d04f10106f2d29ba507fcdbb0d943aee5c101cdb7faf506ffe5e5f90889eefbad50c2b09501dacbc5c9029fd090a303a9d9a5d705bdebd0bf06c7f4e5f302ace3daf703b6ecf0ab05caff9b9306d588b0c702c78af09f03d19485d305e5a6b0bb06efafc5ef02d49ebaf303dea7d0a705f2b9fb8f06fcc390c307c1c7db9d08cbd0f0d10192a4a5b9029cadbaed07cedba5f108d8e4bba5019fb7f08d02a9c185c102eec5d09b03f8cee5cf068ce190b70796eaa5eb07dbeef0c508e5f885f909aafcd0d3275bcb0bef01c6000e039701279bb0f3048c9aaa9f01e2d684f705c7d4fea304d9cbacff08becaa6ab069586818306c2e2af06f2e3ab8564a08cb108ae9dff89029fdae0b501b1d18f910596d088bd02ed8be39506d28adcc122eeefa90487ede8d501dea9c3ad05c3a8bcd904d59eebb508ba9de4e10690d9bfb90296a0e506eeb6e9bb5ff3cae708a9f1bdbf029bae9eeb01ada4cdc70592a3c6f302e8dfa1cb06cdde9af703c6bccbcd07abbbc4f90581f79fd108e6f698fd05dfd4c9d309c4d3c2ff06bdb1f3d52752f70bd801c2000801c701028ae8e7e7639edde308d3d3a5db07ac899bd76696e9c309fe95bbbf07af81a7b70687b79db305b3d298b1048c888ead01bcf3faa515a9f0a1048f809a8d02e7b6908918a1fc8109b0a0cdfd01c5dc9dc51e9293c1088ec6dbb906e6fcd1b5218a9fa109b988f19d06e9f4dd9505c2aad39104eec5ce8f03c6fbc48b77e7b0830a8fe681ff03c9f3cfeb02a2a9c5e70a92de8ddf08eb9483db0897aefed906efe4f4d504a0d0e0cd02f986d6c902a5a1d1c77dd7c7c329f2c2c1274a810bad01bf001401f90101b4c2e1c98109b0c5dca563eacdceed02e9b6f1ae9102f398e5a6c501c886c9b9e902a2c0d1acb177aeb5bfd501fa94c7afa74f82abc2cb01a9bcb3b59303af88d794b7088c8bc0eb028dd8afa08f02e892b792d701bd809ba5fb0385b892fbf301daa5f78f9702b4dfff81df0189cde395830193afd78db70398fbfaecdb42d7c393a302c8a3e6f2c71aabb99699029ff7dcf5bd02fab1e4e88501cf9fc8fba901d981bcf3dd2defa187810188a9a8f9c9038df5ccd8ed5ffd9efcbf02e5c9c2dbe30fa58b82ab0294f1aee1cf0397d7c0d1a101ecc5a4e4c502efabb6d4972741a20af30302008901e900060c010c100106040107000303030300000303010300810e00390101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block27 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block26 (.nil))
      19 994 0x44d0e89b05f5f5b8e7048288d9ff038892aacb04d1ddbdc703d7e78e9301e3faafab6a83fff72d88e89d05deadb8e903eac0da8102f0caaacd04ba95bdc903c09f8e9501ccb2afad52bbfff906a993e8a105af9db8ed03bbb0da8502c1baaad1048b85bdcd03918f8e99019da2afb123abfffd0691cbe8a30597d5b8ef03a3e8da8702a9f2aad303f3bdbdcf02f9c78e9b0185daafb30be3ffff05fa83e8a505808db8f1038ca0da890292aaaad501d5af92fb5bb8e3c71ebdcbed2771e30ed1030201c2000a350109ca03cd008206000c0e010804d00106130107a5e5e50178df0db6090010190108e6aa91017bbf0cf5030300890303000000001300050496010d01011205d90134c4b7c369dc8def68d4aed732b4f99365bd918f2f9ddbcb2e95fcb363add2df12c2b28547da88b146d2a99910b2f3d543bb8bd10d9bd68d0c93f6f541abcda139f5b2f903d5fdb502ce9e9d37e5f4c96aee8cc534ced78133c6f7e968dece9517f3adbb4d8b83e74c83a4cf15e3ef8b48ec878712ccd1c311c4f2ab46dcc8d761a8b3ed2b88fea92a819f915f98f5bd0eadd4e343c5ab8f5e9196a52701e0910f920302008919c1848f3ea7b08b1cbcfc9341a3a88f22b4ec9b479b989725b0e49f4a97909b5ccaa69915f9c6a55fc69e9d18f5bea965be8ea51eedaeb168ba86a921e9a6b50beed2cd30d4fec90eeacad133d0f6cd14e2bad939c8e6d517deb2dd3cc4ded94ef7f4d708a794e351f3ecdb0ba38ce757ebdce3119afcef5ae7d4e71496f4f326ca8af14bb0b6ed29c682f54eacaef160dfc4ef1a8ee4fb2cc1faf92701cfe30ef4030200891d8ca3a5569ee2b95d8cd4f12ae88895069fa0a93fb1dfbd469fd1f513fb859930c4a4e369d6e3f7058dcabf3ea089d319d7a1e752e9e0fb59d7d3b327b386d757b4a7df258fdb832bfdcdbb65908ccf40c7a4e30ea2d8871590cabf4ea389d36aeca99d38c7dcc13fb5cef90d91829d53ffa6a121dad9c528c8cbfd61db8b9112ed9eeb4bffddff52edd0b720c983db3d92a3a50aedd6c927b6f6932701c3e80eca0302008903030303070003037790e589fb34d2f787c72fa0d18fdf6cac999aab1f89dfa8a75c95a7b2f356e381bb8b14a593b8d772cfd2c4bd3091e4c2892adfbecaa167eb86d4ed1ac8cce2e957d494edb552a1eef5cd0fe480f39969cdadb9c1278fbfb78d21dd99bfa55ee8e1c9f111c6a7d7ed4ed1efe2b9499fc9ead106e1dbe89d658c9af48322ceacf1cf1d9c86f9e75aa7cf84b30d859592af4a90dd9cfb44deb7a59302a0c9a2df60cb88aec51e8d9aac9118daf4b4a955e6bcbef534c7c5bddb71d38dc8a750b496c78d27019da50df10302008905c70011010105040103030600000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block28 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block27 (.cons rankNinePacked7V6component_79Block25 (.cons rankNinePacked7V6component_79Block24 (.nil))))
      17 289 0x502ce010702c4010ab302f90082030307000aac8fd30bd9f3ff0292a4d703c089830aa4fedf0bd2e38b028b93e303b8f88f048feaa505bdced1089997a909c6fbd50488d9b105b6bddd089286b509bfeae103fab7c905a89bf50883e4cd09b1c8f903f3a6d505a18b8107fcd3d909aab8850a81aa9b0baf8ec701e7bf9f0395a3cb09fa99a70ba7fdd301e0aeab038e92d703e584ed0592e99907eeb1f1099c969d09f388b30ba0ecdf0bf7def5277eac0da5030201ad00071901075f0104eab5e9017fca0cdf09000a1c0113c1f3a523da8beb26f8c3f9030182d90cd4030300891600055201155e0117dec2fd01019fbc0d88030300890303070012000f06010514010701000e0101050e01060f010303060003030303060900140101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block29 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨103,1,false⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 2881 0x606b00107ccc6e7890eba87c2c5018889d9bd07f5cab4f90f8c8edea515f9cfb9e108c7d1d0d90fb592ac9502fe9facdd09ebe0889917c6e1bf9103a7a2facd0abde7a3f911aba7ffb503f9aa96ad0ae6eaf1e90e9dcb9fc7158b8bfb8307d98e91fb0ec6ceedb715dd9396e301bdd4d29f0f98d68997168696e4d309cfa3e59b10bce4c0d7038ae6d7cf09f8a7b38b118eebdcb717fcacb7f30acaaeceeb11b7efaaa732d4f0c307a095cbff14fb9782f75bd8beb307f29ce7df0edfddc39b01addfda93089ba0b5cf16f1acd69702d1ee91d310acefc8cb179ab0a48703a3f5adb30a91b688ef17ecb7bfe703ccf8fba30783d9a9810df19a84bd3f9c9bb507acdcf6f10ec3a1a09d15b0e1fbd907fee492d10eeca4ee8d02b5b1eed509a2f2ca9116fdf4818902deb5bcc509f4f9e5f110e2bac1ad03b0bcd8a50a9dfdb3e10dd4dde1bf14c29ebcfb0790a0d3f30dfde1afaf1594a5d8db74e794970ecfe8cb8f15bda9a6cb18f489d4a904d4cb8fe512afccc6dd199d8da29901c6eeaff708b4af8bb30beb8fb9914f5afe0c9f038c00080396011c81c9a6a507a6d2a5f117ab86c58902d08fc4d50dfe8182d116809b929d09a7bea1b511a9d8b1810ed481cba916d69bdaf509fdbeea8d11ffd8f9d950b9a7d508d2d3b7a118d787d6b903fc90d68507fd9dddeb0fffb7edb703a6dafccf0ba8f58c9b16d6e6ca9701fbefc9e31280a3e8fb1a82bdf8c717ace792ef02d1f092bb12d6a4b1d31ad8bec19f09a99eef9b11abb8fee704d2dc8dff0cd4f69dcb19aee8ecf704d3f1ecc314d8a68bdb1cdac09ba70baba0c9a313adbad8ef06d4dde8870ed6f7f7d30c81a191fb1483bba1c707aadeb0df0facf8c0ab1adae9fea705fff2fdf31684a79d8b01a9b09cd705aabda4bd0dacd7b48953fac3a108d694d2ed14848690e91c86a0a0b50fadc3afcd17afddbf9914da86d9c11cdca0e98d1083c3f8a51885de87f106d6beb5ed0ed8d8c5b901fffbd4d10a8295e49d0e83a2ec831685bcfbcf09ace08ae711aefa9ab31cdcebd8af0881f4d7fb1886a8f79303abb1f6df07acbefec50faed98e9102d5fc9da90ad896acf50ed9a3b4db16dbbdc4a71adccacc8d4f51990bf2038e000e04e70109e4f9f2c10690d287e5098e9ea2ad05b9f6b7d107e0e78285048cbf97a9078a8bb1f103b5e3c79506deddc9e7038ab5df8b068881f9d302b3da8ef704dacad9ab0186a2eecf0483ef89972fc79ebb52a4f8b307a498fdd70aa1e5989f06cdbdadc308f4adf7f705a0868d9b089dd2a7e304c9aabd8707f2a4bfd9049dfcd4fd079bc8efc503c7a184e905ee91cf9d0299e9e4c10597b5ff8901c38e94ad04ec8896ff0197e0aca30495acc6eb4184dc8f03e9fedee115d6f48503bed0f6d72749bf0bbb01c400080395010badadb19319c4dc95e716de8de78f05e090d3e30eaaa2db871cc1d1bfdb19db83918308dd85fdd714a48daeef03a6909bc33fc1eceb0ed6f0d1bf17a182d8e306a385c5b703bcb796df11d3e5fbb318dfbdaddd07e1c09ab104faf1ebd91392a0d0ad1bdcb2d7d10adeb5c4a507f7e795cd168f95faa102c0f1b3b910d8a0988d0df1d1e9b51c8980ce8905bde6ddad13d595c28110eec793a91f85f5f7fd14aeb1aef103b0b49bc549e5eced0ee194d1c117aba6d8e506ada9c5b903c6db96e111de89fbb51da591accd0ca79499a109c0c5eac917d7f4cf9d018cdadec10fa489c3950cbdbb94bd1ad4e9f99102cb95b3bb10e2c4988f0dfbf5e9b71c93a4ce8b05c88addaf13dfb9c28310f8eb93ab1f9099f7ff0bc1f5b19719d9a495eb16f2d5e79305f4d8d3e70ebeeadb8b1cd699bfdf19efcb918708f1cdfddb0ffda5b0851e94d494d91bae85e6810ab088d2d512fa9ad9f901fc9dc6cd1eaafb8ff50dacfdfcc914b8d5aef303bad89bc75489ecef0eebb8d1c315f79083ed04f992f0c10c84eaa2eb4f47cd0bb5038d000e01e90147bcfecf8d01a2d5eefde102d987cfdb8918a7e589dd44abbbf381019fc4aca1d502d5f68cfefd1596a2add142e2dac4fb019dfbcaf3cf02d4adabd0f713cdc0ffcb3fd197e8ef019aea8897c302d19be8f4eb10bbfea3bf39ae92b0d70194c782dfab02caf8e3bcd30a98f8eba7369ccfd4cb0191b5c0839f02c7e7a0e0c70787b68f9b34d3eea6c5018fecded59902c69ebfb2c105bed4e19531c2abcab9018cdb9bf98d02c38cfcd6b502ad9285892ff9ca9cb3018b92bacb8702c1c49ba8af64b0d7832eb0e8eead0189c9d99d8101b79691b4ab2742aa0b9601db000d01f8010701f20101afa28fe3a30286fae09a8f03b6ac8187e75399a2eed34ee986b0ef01a6c1d6e7db02d5f2f7d5b303adcbc88c9f1eccc1d7d576a5928ec102a5d6b2fc9902fdaf83b38502f8fee6f5a115ec88dc8d01c59da9c9e5029cf5fa80d101b88cd490b9028fe5a4c7a504ab96e4fd5c83e79be957d3cade8501afac9b94f102deddbc82c903b6b68cb9b527b78684eb7f8fd6bbd702aec0f7a9af038699c7e09b0381e9aba2b71ed6cd89a301ce87edf6fb02a5e0beade702d1cce6c99d03a9a5b78089019deba99de101f5c3f9d4cd02a1b0a1f08302f988f2a6ef03a4f59ac2a52738c30ae301e4000a07c90103030700030308f5de89f59106d9dea9e6ad02a1dee9c8e505df89ba810aeafbc6f08d08cefbe6e1a90496fca6c3e101fafcc6b4fd03dce8f1e68501c0e991d7a10881b7a0b9d905e5b7c0aaf505d286aee18103b686ced29d09f6d4ddb4d507dad4fda5f10190aea5debf09ecfc94cfdb05b4fcd4b2930398fcf4a3af0385cbe2d9bb69cc82cad707aa9a91ad8f058e9ab19eab06f086dccfb304d486fcc0cf1c87bca38708f8d5ab94a308e5a499caaf06c9a4b9bbcb0291a4f99e830aedf2e88f9f07b6e9fbb19b059aea9ba2b762eadb84ef09bfb8c9f68b09ac87b8ac97079087d89db302d88897ffeb3c88b7f187029df4e3a28f01f58393ab06c2c391f5e304a6c3b1e6ff049392a09d8b01f792c08ea708b7e0cef0df069be0eee1fb0aca87e69ac908ae88868be503f688c5ee9d01da88e5dfb901c6d7d495c50aa3a5c386e105eba682e99903cfa6a2dab505b192ce8bbd039592edfcd909d5e0fcdf9107b9e19cd0ad07a6b08b86b9058ab0aaf7d552b0eada8d09aefed9cba902e4d88283f748d8a1f5930789a6b0d7cb04eda6d0c8e704d9f5befef302bdf5def08f08fec3edd2c706e2c48dc3e3189db5fcb108f4eba4edcd04bcebe4d08502a0ec84c1a106cf92fbf9ef04b3939beb8b08e1ba93a3d94f32f20abf03dc000803e30109c4aea7f6c30194f2a5c9d706e4fae68fff09ccff86b39301a693e2c2f7048e9882e68b09dea0c3acb301aee4c0ffc70798df9cfbdf0a80e3bd9ef304b9abdb959b07a1affbb8af0a9284fa989301e2c8f7eba707b2d1b8b1cf0a9ad5d8d4e30682f7d7bead08eafbf7e1c103a3c495d7e9068bc8b5fafd08fc9db4dae14ce1b2adf5069ce9f2f49d0984ee9397b103d7a8ccc3c906bfacece6dd77f58add8503dff9ab809906d0cea9dffd09b8d2ca839103f19ae7f9b906d99f889ccd0a97cad99e8101e88ed6f19507b89797b7bd0aa09bb7dad101f9b093eab504e1b4b48dc90ab1bcf4d3f1028280f2a78507ebfbcea39d0ad3ffeec6b1058cc88cbcd907f4ccacdfed0ae5a1abbfd102b5e5a992e50885ede9d98d0aedf289fca106d69488e5eb09be98a988ff03f6e0c6ffa706dee4e7a2bb09cfb9e6829f019ffde3d5b306f086a49bdb09d88ac4beef04aac4fdeb870792c99e8e9b01cb91bc84c304b395dca7d707a3eadb87bb0a8beefbaacf04c4b799a0f707acbbb9c48b0394ddb8add505fce1d8d0e935a9f6c791039dae96eaa5068e8395ca8908f687b5ed9d03aecfd3e3c50696d3f486d901fef5f2f0a304e6fa9393b70ab782d3d9df0287c6d1acf30987a8f2e6bd57ecf0b9d107d7cf91f39b4f318a0ab00302008903030000030302ad02a30082030303030300030300000103008103f900370101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block30 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨103,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block29 (.nil))
      25 2463 0xc91b6828110e4a683dd08ddf287950db0e288f101f6ea91bd06c9da93990fefba96d103969698ad1099fab0b503c0d6b2910ce6b6b5c90d92b7a505ffaebff10ad29ec1cd02cbeac585079edac6e17288c7cf05c4f8c9ab0eead8cce30291b4cebf0883d0d78b0cd6c0d8e704d08cdc9f09a2fcddfb04faccf68309cdbcf7df01c788fb970699f8fcf30c8c9585bf10df85879b08d8d18ad30dabc18caf0d8bd5d2eb32b1d4c709d891d7ff0eab81d9db02f189e2a707c3f9e48310e9d9e7bb0490b5e99711949a819f04baf682fb0de0d686b30187b2888f06f9ce90db0bccbe92b703c68a95ef0898fa97cb01eca898b906bf989a950fe4f89dcd038bd49fa908fdf0a7f50dd0e0a9d105caacad890a9d9caee505f4ecc6ed0ac7dcc8c902c1a8cc81079498cddd0d86b4d6a92d90d88509d2f0dbbd0ea5e0dd9907f98ede870ccbfedfe304c5cae39b0998bae4f70f8ad6edc302b1b2ef9f0bd792f2d710aa82f4b309fdb0f5a10ed0a0f6fd06c9ecfab50b9cdcfc9104f08afcff09c2fafedb0396a8ffc94f61fe0faa038c000d01da01ad04ae03000601da010298c4f9cb04b0dcb3d702c39c8fef04dbb3c9fb0398cabcb705b0e1f6c303c3a1d2db05dbb98ce703d8cd9ded05f0e4d7f90483a4b491069bbbee9d04d8d2e0d952fb82e50583a9f6fd7dd299893aeeceb102d38688bd65c5e4d502fddd9ee101baf4919d03d38bcba901e5cba7c103fde2e1cd01faf6f2d304938eacdf02a5ce88f704bde5c38302fafcb5bf059393efcb03a5d3cbe305bdeb85ef03baff96f505d396d18103e5d6ad9905fdede7a503fb81f8ab069399b2b70490adc3bd276a840ee101c4000c04ed0108bb03fd0082030307000194c2ccd702fdd8d29306d084dd8b01d5fafac70480c9adf305e9dfb3af02d8ebd6a704c281dbe305b6ccdec13cc2fbfd048eef86f505f8858cb101bfb3d7dd03a8c9dd9917d680910280ec85cd34a1b295029db7b7d105efe3c2c975d9e08503a0a893b10589be98ed01f8cabbe503e1e0c1a104d6abc3ff06bfc1c9bb03aecdecb30597e3f1ef5f92bd9b02c8a8c2d7069ad4cdcf01a0caeb8b029595ede903feabf3a56db8969d02d6ce9bd903cb999eb705b4afa3f306a8faa6d12770fa0e9301cc000a0395011186a2bad90d81aa93d504f7b9c5cd72c19ec901a69fbbb511eddef4b109e3eea6a905def5ffa50aff88fced06fa90d5e913bcd7e7e10fb7dfc0dd0febbdddc90be6c5b6c503dcd4e8bd14a494a1b907fbbc9df703f6c3f6f310b98b88eb0cb492e1e70ce7f0fed308e2f8d7cf598889c711a0c7c2c301f4a2e08b12bbe299870ab1f1caff06acf9a3fb06e0d7c0e702dbdf99e30f9ea6abdb0b99ae84d70ab2a7c4b306adaf9daf12eff6afa70eeafe88a30f9edca58f0b99e3fe8b038ff3b08313d7b2e8ff04ab8e86c72695dfc30ce8dcf1bb08e3e4cab70997c2e7a30592cac09f11d591d2970dd099ab9301a7c1a7d111ef80e0cd09e59092c505e097ebc10693f688ad028efde1a90ed1c4f3a10acccccc9d0fecdfc9e50be7e7a2e103ddf6d4d914a5b68dd50cdccac110d49c83bd08caabb5b504c5b38eb10ce992eaef08e49ac3eb5aa9f5e311a1e9aedf11d5c7cbcb0dd0cfa4c705c6ded6bf01c1e6afbb09e5c68bf905e0cde4f512a394f6ed0e9e9ccfe901f5c4cca712bd8485a30694ac81e14f71ba0e87038b0010039c010ea1e8aef50ff9cac88113a98efa991580f193a5079b92c0e108f2f4d9ed0ca2b98c850dfa9ba5910faab0b4b9118292cdc514b1d6ffdd1689b998e908a3dac6a509fbbcdfb10dab8191c90f82e3aad50feed4b79b11c6b6d0a714f5fb82bf3193cbcb08e7fec9870abfe0e2930defa594ab0fc787adb710f79cbcdf12cefed5eb15fec3888301b9dbd18f09f0c6cecb0bc8a8e7d70ef7ed99ef10cfcfb2fb1388acc7e714e08ee0f301f389c38b03caebdc970c81d6d9d30dd9b8f2df1188fda4f712e0dfbe831490f4cdab15e8d6e6b702fbd1c8cf04d3b3e1db0d8a9edf970ee280f8a31291c5aabb13e9a7c3c714d598d08d10b1999903bff5cbb10597d7e4bd0dcec2e1f90fa6a4fb8512d5e9ad9d14adcbc6a915dde0d5d10198f99edd04c8bdd0f506a09fea810ed78ae7bd10aeed80c913deb1b2e115b693cbed05bb88b301dd9da1bf058ce1d3d706e4c3ece30f9baeea9f10f39183ab14a2d5b5c315fab7cecf49df8b9502a1c1a4a105d185d6b907a8e7efc50894d8fc8b09ecbb95970ad8aca1dd4f75e40dc4038c000901d4010801da01f7e9a98f05ea82f6ab07ceb690e352ced5ff058dced88b05ffe8a5a707e49bbfdf68b484fb01a1c0ebc90293dab8e503f88dd39d04eaa7a0b901b7a69ac502a9bfe7e1048df3829905808ccfb501e2f0f8bd02d58ac5d904b9bde09105abd7adad01f8d6a7b902eaeff4d504cfa38f8d05c1bcdca905fac9c2f706ece390936395a2cb01d5aeefe70690aef1f30782c8bf8f78fad1c701eb949ee302a4a185b10396bad2cd04faeded8505ed87baa106a694a0ef0798adee8b07d1bad4d92773cf0d9101c3000904f10107060103030303070004eccbd29d02e887a1b107b588bfd905b0c48eed03eff89ad101ebb3e9e506b8b5888d04b3f0d7a107dcd3beeb05d88f8dff01cf86aca708a0cbfbbb06e080879f04dbbbd6b352b2f4db07a3f8c3ef04e6d9988702e294e79b07af9685c305aad1d4d703ea85e0bb01e5c1afcf06b2c2cdf704adfe9d8b07d6e184d505d29cd3e901c993f291089ad9c1a506da8dcd8904d5c99c9d4cc0bac5079e8689d901f0def1a308c2a4c0b704b99bdedf02b4d7adf305ddba95bd03d8f5e4d10781d8cc9b2767d10cc001cc00080395010fd4a6e0bf13d1ebace301a7fe9dab05a5c2e9cf199999e78302f1e88ba70aecf1a3ef0eeab5f09311fe89cc8b15fbce98af03d1e188f707cfa5d59b019e86aacf059bcaf6f30d96d48fbb119498dbdf0680bfedf109fe84ba9511f98dd2dd15f6d29f810fc5b2f4b513c2f7c0d901998ab1a10596cefdc508aaa2d9bd0ca7e7a5e114a2f0bea918a0b58acd11ef95e08115ecdaaca503c2ed9ced07c0b1e9910cfde8b0d510fbacfcf918f6b695c102cf84b9e516c2dbb7991ba9dbbd0896b2f4850c93f7c0a90fa7cb9ca113a58fe8c57ba2d98d04f8e7a5b118ecbea2e502c58cc7890ac095dfd10ebddaabf503aa81be8707a7c68aab0fa2cfa2f313a093ef970ceef4c4cb10ecb990ef18e7c2a9b702c090cddb05d3e4a9d309d1a8f5f711ccb28ebf15c9f6dae30f98d7b09713969bfcbb6caeed8304e9f3b9a713fb90f3b917f8d5bfdd05cee8b0a509ccacfcc9039b8dd1fd0798d29ea10f93dbb6e91391a0838d07fdc7959f0bfb8be1c313f694fa8b17f3d9c6af0ce080d8c110ddc5a4e505c9ecb6f74f64bd0cb7030200890303039300310101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block31 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨103,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block30 (.nil))
      18 728 0x303030330c6fa870105eefd1bdc0303008912000603d60116a6cc8d0102dfdc12fc0a0006210107a1a88501028de210ce0303008908cedb84830101d98aa601a8d11b000a05920139f085a341b3a4ff50b9e4b757fd84937dcda2df018590c2bb03fce1e30bc081bf57aee1b55ef281916df8c0c975bbe0a50af1dee112b4febd21bbbdf528feddd10291f9c909d599a518dbd8dd209ef8b945ef97854db2b6e15cb8f69963fc95f51fd0d5db2793f5b7369ab4ef3dddd4cb63adf3976af192f379f7d2ab0181baf2873d8fb1ed44d2d1c953d991815b9cb0dd16f0f0c31eb4909f6aa2f0952701c4d00ec00302008901a8000e0a010906010703d2010501010310f8aca9e937e7da8ead3394d6d7b507d2a5bbf9259bccb2cd4c8afa979147b7f6e0991bf5c5c4dd2fad9cb6ff03eaeb9bc351c9c6e4cb268795c98f43d0bcbfe3188e8ba4a713bb87edaf3aaab5d1f319e59dd1ab40d4cbb5ef3c81c7fef710bf96e3bb2e88bdda8f02c68cbed350a4e887db24e2b6ec9f389a8ddec10cd7dcc3850884d98c8d2ef486f0d14cbdade7a520fafccbe91ca7f994f14397a6f9b5049d9eebd72b8cccd09b26b9c999a34da8f6fde70eaeeef089359e9cd4cd48d5f3c6ef27048f8219b6030201cc000a01f3011cc9ff850101f6ea11b30a000601dd010b86f2b9cb0abfbb8bd709b0ccafef08e99581fb0684809cb705bcc8eec304adda92db03e6a2e4e703c2c78ded02fb8fdff901eca1849101a4e9d69d1cccf590d91c85bde2e51af6cf86fd1aaf97d98912c790d6b111ffd9a8bd10f0eaccd510a9b39ee10dc49eb99d0cfce78ba90bedf8afc10ba6c181cd0b82e5aad30abbadfcdf09acbfa0f708e587f38305fff38dbf05b8bbdfcb04a9cd83e303e295d5ef03beb9fef502f782d18101e893f59901a0dcc7a57d80f0ab35c9c2b711edebbd2701bda80f9e030200890b99e3fe8b010198abe0019ad30303008901db000612010303030307000303010500810c00210101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block32 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨101,1,false⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 1124 0x603a30105b8bab08707dedc878303bd93acfb05e3b583f708b4d1aee301ece6fddf06b9aaabd708dfcc82d305bbd6ea9107e1f8c18d03c0afe78505e6d1be8108b7ede8ed01f083b7e906bcc6e5e108e2e8bcdd05c28fdea507e8b1b5a103c6e8db9905ed8ab29508bea6dd8101f6bcabfd06c2ffd9f508e9a1b0f105c5ac98af07ebcdefab03ca8595a305f0a6ec9f08c1c3978b01f9d8e68706c69c93ff08ecbdeafb05c8c8d2b907eeeaa9b503cda1cfad05f3c3a6a902cfce8de704f5efe4e301d1facca1275ce50caf01c8000901cd01f987ecab059191f5b707c1a687cf08d9b090db059fd0ca9706b7dad3a308e7eee5bb4de6fac705f2f4f98d078aff82990981a0b101a18ba9bd0799bdd6f908b1c7e08501afc9fe9d02c7d487a934bd9ed101ccc7a7dd03fcdbb9f50594e5c38101db85fcbd02f39085c905a3a497e106bbaea0ed02aeaaabb303c6b4b4bf05f6c8c6d7078ed2cfe303d4f3899f04ecfd92ab079d91a4c308b59badcf04a897b89505c0a1c1a107f0b5d3b90988bfdcc504fbbbe78b0693c5f0970286c1fadd2752e60c8101c4001501dc0185a5cb9d06a8b7deb102d6c1aed905f9d3c1ed01f8f8f5d1059c8b88e501ca94d98d04eda6eca106beeff5eb09e28288ff06908bd9a709b39decbb05b2c3a09f08d5d5b3b30583df83db08a6f196ef0399e9f58706bcfc889b02eb85d8c3068e97ebd7028dbd9fbb05b0cfb2cf01ded982f70581eb968b06d3b49fd509f6c6b2e906a4d0839109c7e296a505c787ca8908ea99dd9d0598a3adc508bbb5c0d90a8cfecaa30397f687b709de9aaddf02e991eaf304badaf4bd07dded87d109afb6919b2749820bc301c700070296011212010b0c0100010007060103030303070002d7e1b0e2ff01abbbc4c3db029ce1eae59370bbfec5ef01a6e2dee9bb03c4aef1aa976be398ebcf0389afabacab02b39cb59cd90186f6c8fdb501f89cef9eed4bf782ffc901829de3a395039fe9f5e3f1479e9da5a902e4eaafe68501ea92be908d3decd1f0e901af92f892a102ed8bf2fd3993ec96c902d6dffed7a503c886a4f8dd029be0b8d9b901c5cdc2c9e719a7d6aac3018acdfccbfb03a89a8f8cd714cef0d0a302b29b8390ff03a3c1a9b2b701f79bbd939301a188c783c103bed4d9c49d66898185d50383d593c6b102adc29db6df01819cb197bb2b89bb87e92733f30acc01ea000901e701ce82ab8bed03d09ad9c116e9d5bce920b6b2eebd50b685e6e15a82e398b56d9c9dfbdd76e8fbadb17bcfaa869b01859c87b7ef0198b5c29b9701a2829fcceb01d281f2c58f01dbcecff6e301eee88ada8b01f8b4e88bdf02fee783c2f70388b3e0f4cb039bcd9bd7f303a599f989c7019ade9deb0ae7bbcfbf1e80f6b2e727cdd3e4bb2cb482bda53680dfeef9499a9ad2a152e6f883f50182e6cafc99018cb3a8aded019fcce3919501a999c0c2e901adffef9bd301b7cccccda701cae687b0cf01d4b2e4e2a301d99993bb8d01e2e5f0ece101e7cc9fc5cb2732870abd030200890303000003030600030300000103008101f200370101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block33 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨101,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block32 (.nil))
      25 868 0x43e6eae48f0ad2809dab6fe5c18fe336d0d6c8ff01c7e2ede78b018ece83a0a71ca4ae92df01baccd9cbfb32a3d9a8c901d0cc84e1e55ea2afd49d258dc58db901b69fdcabc57d8af1e4e10ae19cd79901a989c890b50f9db6b1bd01adc5e1ead93b9c8cdd910287a296ad019399b9b4b95a84ceedd501bf988fe08d018683a599a901d597baf5f7019c82d0af9329d8fba1cb01c881a6dae70181d6a7f8f348c1bdb28f01add4fea4c774c093dde301c3d4a9bab1018abfbef3cd1895e9e68501b6be959fa12e9594fbef01ccbdc0b58b4494c091d9275cd70fbd01db000c01f001089104b400820600060e011403a90143aceeb74e8ff2f363d5fbeb6eb980a701a4a896d301af8b9b8f01c4d1a48701cfb4a8c301d4e5eae101dfc8ef9d01f58ef89501fff1fcd102b5e192fd02c0c497b902d68aa0b102e0eda4ed03f7d7e3b50482bae7f1049880f0e904a2e3f5a504d8d38bd104e3b6908d04f8fc99850583df9dc1058990dfdf0593f3e49b05a9b9ed9305b49cf1cf05ea8c87fb05f4ef8cb7068ab595af06959899eb069ac9dc8906a5ace0c506baf2e9bd06c5d5edf906cb87b09706d5eab4d306db9bf6f1276ede0e9901c4001001cd01018282cddb01c5ce8ca702cce589bf0390b0c88b05e2aa818706a5f5bfd30b91f8eb4eddb7b770c396dd01b48ed5a902bba5d2c102fef1918d05d0eaca890694b688d5079bcd85ed3d9e80b94dc4a8e101918fe7ad0298a6e4c502dbf2a39105adebdc8d05f1b79ad906f8ce97f11a9f92bd3c84f1e37fd0b0af0286e7adc702cab2ec93059caca58f05dff7e3db06e78ee0f308dfdbbf2ac5bae56e90f9b101f5a7f6c902b8f3b59502dad994bb039ea4d38703c08ab2ad2771a40dd50302008901c1000e0e010501df010b0601070003030303000004ed84a9b105dbf8d69507b9e1afdd08a8d5dcc1048792aab504f686d79906d3efb0e107c2e3ddc507fa9df3f71d898edb01faf1e8a302e9e695870794abf4fb0883a0a1df0194ffe9a70283f4968b05c8c7f78306b7bca3e70895a4fdaf3890989304e2d5f88705d1caa4eb07afb2feb3089ea7ab9709d8afc978ccdcad02d6b5b5f503c5a9e2d907efefc2cd12daddb101f0c3b6f902dfb7e3dd0396f1fa8f0485e6a6f305e3cf80bb06d2c3ad9f0789fdc3d107f8f1f0b508b0ac86e72766bc0cc703020089030301d100310101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block34 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨101,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block33 (.nil))
      24 674 0x301000701cd0147edd18339be8c8f1cdf82a70eafbdb31cb7849f0e87bfab479dd4f338ee8fff31d6adc523a6e8d106c7dee94e8db9a5069fe0e14de5bb9d3186b1b522d6ecc105a7e6c94cedc185308eb79d21def2a92fe6b99521b6f4a104d7eab94c9dc4f54585e2bb36d69dc719f793df0bc7ceeb19cf95d70b9fd0e344b5e6ab3686a1b72eeebefd20befa8903dff0a14ba5cadd448de8a335dea3af2ec6c0f52703918412e80302008901a6000b048d010f0a0107000200061401030302000603e50102f001d1008203030709000703dd012cc2b58d010298c710f80303008930b480d10102848a10d70303008933a6e99b0101f58e10a8030300891094bfff13dd89eb1aee9dc31eb6e7af30a1d8cb33eaa2b73afbb68f3ec3fffb15add59918f69f852087b2dd23cffcc935baede53983b7d14094cba943dd95951fdfffcd23a8c9b92ab9dd912e82a6fd3fed989943b5e2854ac6f5dd4e8fbfc924f994e728c1ded32fd2f2ab339bbc974586adb348cef79f4fe08af753a8d4e32a92aa812ddaf3ed34ec87c538b4d1b10f9ea6cf12e6f0bb3fc5e5892701e1af1099030200892e82ab870101cfbb0fd2030300892db4a8e50101c4f10fc50303008903032cf6d386c71d82afd1836ba484ffbb5bafe1c9f70beab0bea36a80a9a29f4a97e2b7973aa3bf81d369aebbb3d159ba97fe8d39d1d1938529ddadddc148a298ebad38adf5b5e918c5aecae108d18b959d0689d3dae5649fccbee144b785d3d934c2e29e955387cdac814393a9f6bd23aae38bb513b6bfd5f142c1bc87ef32cd98d2ab12e4d1e7a302f0aeb1df21b599bfcb11c0f68a875fe2cbb8bf4feea882fb10ef889bb97ae4e5f54f9cba94ad3fa896dee928f6f7a75ebeefdba31fbfcff3e12701abbc0efa0302008903b9001901010504010303060300100101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block35 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 429 0x303030307000cc7c09d0bf284870f8cbd950304c1ea15c8180006100134ec8bbd0103a9ff15ad030300890000000009fdcfa308dd83c908bcf4b7030483b414f924000565018283c10adb8cd703c9849d0303e885141000057901109fffb90e83c0f70a9f88f10303a2ef14b1030300890196b7f7b1df02d3e9ea83d102f9da9ac79b0320ec05e6039c0303008920aba0b50102e9a8139d0303008903e88db90102cef812f7030300890db382d30102bbd512c103030089349197f10102a29f12b0030300891ad5a7ff01028b9611e0030300890ab1c08d0101fdc811d10303008904bad4f70101eaf211a50303008921cc89cf3bee8bcb2dcba8d30586c3df02e2ffeb1d8581e70ee29eef2984a0eb3695a1e90dd0bcf54294c0ed19cfdbf917ac988531ce9a8123abb7893dcdb9851cc0ebad36e2eda928c08ab142e28cad40bec8b917f9e3c509d780cd23f982c9318a83c708c59ed33d89a2cb14c4bdd712a0f9e32cc2fbdf1ea098e738c29ae302ecb4f11d8eb6ed0eebd3f5298dd5f1369ed6ef0dd9f1fb1aeaf2f92701dcea10fc03020089030303030104008102c300390101050401030306000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block36 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 1045 0x303049102cd0082030307000a95f59106e8fc8f0bfbbbdd0305c1bf17cc1e000610012da294e70103b3f0178f030300890e000607d7012dc296c50103abb516f20a000802f0010cf1e2970ae6d1e50da5adcf0304d0cf16bb030300890cb8e5b507ccaecd0cb89cc107cbe5d90cb78ad907cad3f10cb6c1e507ca8afd0cb3d5a107c79eb90cb38cad07c6d5c50cb1fac507c5c3dd0cb1b1d107c4fae90cb18d9707c4d6af0cb0c4a307c48dbb0cafb2bb07c2fbd30caee9c707c2b2df0cabfd8307bfc69b0cabb48f07befda70caaa2a707bdebbf0ca9d9b307bda2cb0ca1dcdb07b5a5f30ca193e707b4dcff0ca081ff07b3cb970c9fb98b07b382a30c9cccc707b095df0c9c83d307afcceb0c9af1eb07aebb830c9aa8f707adf28f0c9a84bd07adcdd50c99bbc907ad84e10c98a9e107abf2f90c97e0ed07abaa850c94f4a907a8bdc10c94abb507a7f4cd0c9399cd07a6e2e50c92d0d907a699f10c92ac9f07a5f5b70c91e3ab07a5acc30c90d1c307a49adb0c9088cf07a3d1e70c8fe49507a3adad0c8f9ba107a2e4b90c8ef6e707a2bfff0c8ed2ad4f04b19316a00302008900002f938ea30103bebb15ee03030089000000000283b19bdd9b01f0ad978dcf01caa58deeb701b7a1899eeb588cf290ef4588edc1a31f80e4a28b0bfcdfd2bf5ae49ce79747e09897cb21d88ef8b30ed48aa8e70288dff189eb01f5dbecba9f01cfd3e39b8701bccfdecbbb01b38ddca3d501a089d7d4897a81ceb4f166fdc9e5a507e9b2d7a902ce85abf6dd02a7fda2d7c50294f99e87f90ac0ddadd102d0dcd6cd8502aad4cdaded0297d0c8dea101b8bcb1d0a501a5b8ad80d97fb0a3e1c16cac9f91f512c6ddb0c902d8e2d6cffd02b2dacdb0e5029fd6c8e19901c0c2b1d39d01adbead83d10187b6a3e4b974b29f94ed01c399dca9c501b095d7d9f9018a8dcebae17789c9eb9517f5b2dd9904f1ae8dcd02b889a2ddb502a5859e8de9029bc39be6830288bf9796b701e2b78df79f01cfb389a7d3709ef299d75d9aedca8b3792e4aaf3248edfdba772f69cefff5ff298a0b339ea8f819b26e68ab1cf02a0f1f192d3028dedecc38701e7e5e3a3ef01d4e1ded4a301cb9fdcacbd01b89bd7dcf1019293cebdd97f8fc9ee8d1ffbb2e0910cf7ae90c502c08fa2e0ad02ad8b9e90e102a3c99be8fb0290c59799af01eabd8dfa9701d7b989aacb01cdf78782e501baf382b39901b1b1808bb34f25e2069b03af030200892ff3d8bd01039fb814cf030300892fe2f4d10103818f14a606cf000554018db7ab0102eafa13ed0900050e01cefaf90102cddc13da0900050e01e488b70102b3991384030300891ae7f9e50102a3c612f403030089098fbedf01028e8a12c50303008910a3b4d10101fdf41299030300892ec3bfb50101ef9e11fd03030089450005010103010400810500430101050401030306000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block37 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨79,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block36 (.cons rankNinePacked7V6component_79Block35 (.cons rankNinePacked7V6component_79Block34 (.cons rankNinePacked7V6component_79Block28 (.cons rankNinePacked7V6component_79Block31 (.nil))))))
      18 303 0x2b1aacec1012c9c05fb03850c0006028d010300020007029f01070a010606010801f50121b6c0d0d31186ebb8ff01b3fdd2d9d701a3cdfdc28351dfd3cbdf41affeb48b20d0d484e310a0feed8f088994a1a501bbafd0d9d1019ad0a6aaa9018aa0d192d538b2a79cb12882d284dd07a3a7d5b501bac9e48de1019984cd92c90188d4f7faf567f5cdcbcd57c5f8b3f905d7cebdd501b8fe8af68101989ee0c6d90187ef8baf857fd7a0e39b6fa7cbcbc74ec8a19c9f3e98cc84cb01b080b3dea7019fd0dec6d37ef1b497ab6ec1deffd766a9f4b3ed55fa9f9c99359af4ecf124eb9fd59d1cd3b589b30ca3dff1df048bf5a5f5274eb810a0030200890303000000002e97eebd01029d8810e8030300890303070003030701f4000d16010303030306000303060900160101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block38 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨71,2,true⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 2805 0xc168b0160b39891df01248a068903a90303008907d5c38e89cfb307eae1ecb0d0df08959fa8fed3b708aabe87a5d4e30994d7dee8dbbf09a9f6bd8fdceb09d4b3f9dddfc309e9d2d884e0ef09f4a28798a1c50fc1e8fbf9d139ffa5c9fca94f9e83f0fdd501b9b7dbb484b101ced6b9db85dd01f993f6a988b5028eb2d4d089e104b7e0fcf29cc904ccffdb999df504f7bd97e7a0cd058cdbf68ea1f905f6f5cdd1a8d5068c94abf8aa8106b6d1e8c6acd906cbf0c6edae8506d6bff680eedb06ebded4a7f08707969c90f5f2df07abbaef9cf48b0895d4c6dffae708aaf3a586fc9308d5b0e1d4feeb08eacfbffc809708f59eef8fc0ed098abdcdb6c29909b4fb8a84c4f109ca99e8abc69d09d4e997bf86f309ea87f5e6889f09f4d7a4f9c8f52703c101f201c30302008902a9000813de015fb797959302d3d68ad1e71286ecdb8f0286a5e097e3028cacda9f876bc58ba3db01befcafe5831e94e0e9d701d1919dfaef30a9ceffc30183e0f3c0eb02f7ffe6fdbf02fe86e184e301dd9f9289b702b0d6b6cadf018feee7cfb33fbb8091dd02b3d9f3ceb1038791988fd901e6a9c994ad01ecb0c39bd14bc8f4a0a5019f8098e1cd03939f8c9ea101b19586f7b910adb7fc8d63e4dcbdb502d883cffa8902de8aca81ad01bda2fb86810290da9fc7a96ff2d0cbfd0394c994c2f101f3e1c5c7c502c798ea88ed01a6b19b8dc101acb89594e50bd0c699b95f87eadae102d3a6de97b5719cd8f0cd02e5bbccada123ecaeb6c902988ba1f39d029e929bfac17daaccff9501d0e1f1c0bd2ffaa2c59102f4ccfdbfbb01d3e5aec48f02a79cd385b70186b5848a8b018cbbfe91af0380daf1ce833f8bd3d7ab02b3aac793ff51a0c1ed9702c5bfb5a9eb03f097b39301f88f8aefe701fe9684f78b5daeb5fbdf01b0e5dabd870ffe8bc1db02d4d0e6bc8501b3e997c0d90287a0bc828166b8ed86d56cbfe78df902e0dedacacd1f8fbcd3f50293aeb090c901c2fac8d2f32292f9d7c775ca9e98ef02e9e991d5c30299b5aa97ed78cddb9cc12899f3deeb4f1de105d2039803c5000601d3010ffeb3eff17fa4f6d0b53ae1a4b19d18bfbba1d10190a785b3f56e859ca4a929c1ca8591079fe0f5c53ef382a5e71cd199969b69d5f2e79347b489d7c72dd3a7f9db0bb1beea8f58b698bb873694afabbb0b93f3a1c37abab6828735f6e3e2ef13d4fad3a3018bbcc4e5c7699adbd5fb24d789b6e302b5a0a7973a88c1d7b917e6d8c7ed64ebb298e542c9c9899928e8e7abad06c6fe9be153cbd7ecd931a9eedd8d68fd908daf46dba6fde30297d4decb71be97bf8f17c98cffa10186efcfdfe52cfac59ff72717f405a3038e01cd000608e3017bd8dfa1f5429e97a8e96dc5cdb0c1348b85b7b5519fa9cdd917e4e1d4cd438c97dca509d1cfe399018b90f1e0c351d6a9e7b77cfddfef8f43c397f68360d7bc8ca7279cf4939b52c4aa9af31989e2a1e70be4d0e3ef70c6cee4d3019bee84ecab62b3bcf39f7fc7e189c3468d9990b771b4cf988f37fa879f831b9ce3a2bd7ffee1a3a10d89d1b18971ebcfb1ed018efff3c89155c5abcf850180ece1d6dd47b299ddd12ad4f5e18b018fb6f3e1ef1cc1e3efd70181a3e1f0bb64c6bdf3f52b8bf5fae90eaed1fea327139a04ed03830302008965b1cea19b0194c5d4ffcf01f2ede2bcb702a281e99aeb2ce6ac80af5bfab2dee301baa2c09bcb01e9b6c6f9ff039ccfc6b19703cbe3cd8fcb498bfbd9f378a082b8a702e484a490ab039398aaeedf10c0d9b9873fd4e097bb579ee3c6d50186b2eaa58901e4daf7e1f10293eefec0a51ed3c1a5e94de7c8849d01ac8fd5c18501dba3dc9fb9038ebcdbd6d103bdd0e2b5853af990ffad6a8d97dde102d5f1b9b5e5038585c0949902adeedec131c1f5bcf53af98e91c96a8d94effd01c8b5a2ace501f7c9a98b9902adebf0dd31c1f2cf91018fea808bf901befe86eaad02f29786a1c503a1ab8cfff91ed3bbcaa14de7c2a8d502b9cbe480d902e8dfeadf8d03c787f89bf5159ca087e92ce6a3b7835bfaaa95b701baa2b7d29f01e9b6beb0d303d59ae088d723af87f4cb0181d795b1b301b0eb9c8fe702e4849bc6ff039398a2a5b310c0d0efdb3fd4d7ce8f02abb8f9a69302dacd8084c703b8f58dc1af0789b5ada31ed3b8dcbd4de7bfbaf101ac8fccf7d901dba3d3d68d03c787f5ae91159c9d9a8573c4aad6ed01a2d8b1b5a101baa2b4e4bb01e9b6bbc2ef02c7dec8ffd702f6f2cfde8b038ebcd38da503bdd0d9ebd903d59add9af34f11c704dd03810302008901c9b2d6a2c15990f3adbd02eccbb3c4c501fca9d0cfc101befee887bd4edd8592b902e297c5a9c101f1f5e2b4bd01aa978bd1b539f5a8dcb102cdafe8f3b901dd8e85feb5019fe39db6b12fc1bac1ad02c2fbfad8b501d2da97e3b1019ac9a6a8ef2aa7c3b3eb02bde283caf301cdc0a0d5ef019095b88deb1ff3d598e702b3ae95afef01c38cb2baeb7baddbd7e30b8bf8e2df029ec6b8f9e701aea4d684e370f9edbcdf588ac7db029492cadee301a3f0e7e9df3cf6c6b5cb03c0d2e9c1d701e08fa3d7cf6fedc0e2cb32c2d89ac703b69efba6d301d5dbb5bccb65b9d2c7c71ddafbe4bf03a1b79ef0cb01c0f3d986c350d1f691bf13a78dc9bb039783b0d5c701b6bfeaebbf469e87f6bb0e8d96bbf90391e9b9c88501b1a5f3ddfd418490e8f903d9a8a0f50387b5cbad8101a6f285c2f936d0a2cdf503e2efd1ebfd02f2cdeef6f901928aa98cf121e8c697ed03d8bbe3d0f902e89a80dbf50187d6baf1ed17b4d7fce903d3a1ecc3b702e38089ceb30182bcc3e4ab129ae0efa703c8edfea8b302d8cc9bb3af7888d5c9a707e6f2d4a303c3d4879af102d3b2a4a5ed72eedebbe502ccfbc6e103beba908daf02ce98ad98ab029687bbdde94f0fef04c602fc08dd000605cb011605d80110f6d99f0984e88b23f2c9b31c80d89f1f98e68b17a6f4f707c392cf2aa2e58b11818ad9098f99c523fcfaed1c8b89d91fa397c517b1a6b107cdc4892aad96c51195edcd09a3fcb92491dde11c9feccd1fb7fab917c689a507e2a6fd2ac1f9b911a09f8709aeadf3249c8f9b1caa9e871fc2abf317d0badf07ecd8b72accaaf311aad0c109b8dfad24a6c0d51cb4cfc10392f58f25f2c7cb0cd0ed992702c7b112dc030200892793e2e30102b4c512a6030300891ecee9f101029bd812960303008908a6c1b90cc38ddd14fca6a51998f2c903d6acad07f2f8d110ac919914c8ddbd16d783cf1af3cff323ace8bb27c9b4df1286eec316a3bae71edcd3af22f99fd308e6c4ab0d8390cf15bca99719d8f5bb0496af9f08b2fbc310ec948b1588e0af179786c11bb3d2e523ecebad2889b7d112c6f1b516e3bdd91f9cd6a123b9a2c525c7c8d729e494fb07cbe9f30be8b6970df6dca91293a8cd14a1cedf2702859211c6030200891a9ab38d0101f7eb11b70303008909dce7d70101e5cc118c030300890384001402be0108eeb4c6de82fb05ec839dd3e6c70d95acd2b6ccbf0a92fba9acb08b08b590e2f0c0e705b2dfb9e6a4b30cdc88eec98aab09d9d7c5beedf70898bef0f9dfdd05968dc7efc3a90cbfb6fcd2a9a109bd85d3c88ced07df9b8d8c9dc904dce9e48281950c869398e4e78d0983e1efdacad906ecd3c5b199a103eaa29ca6fced0b93cbd189e2e508919aa7ffc6b106b3afe1c3d78d03b0feb8b9bad90adaa7ed9ca0d107d7f6c492849d0696ddefccf6830394acc6c2d9cf0abdd5fba5bfc707bba4d29ba39305ddba8bdfb3ef02db88e2d597bb0a84b297b7fdb3078280eeade0ff05c0e899e8d2e502beb6f0deb6b109e7e0a5c19ca906e5aefcb6fff505a496a7f1f1db02a1e4fee7d5a760ccaaa2c78d2702a401c901b103020089029b000a0601030303030605001a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block39 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨71,2,true⟩],97,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block38 (.nil))
      29 1341 0x303030306000687adbd09ccb9fb0aa789a103059eae17d60303008906e9f0f904edbce708dcdfc50304f9bb179c0303008932000803ed0109f1e4f709ce90830986e69b08e391a707b0e8e3078d93ef06c5ea8706a295931bb98cc11b95b7cd1ace8de51aaab8f118f890ad18d4bbb9188d91d117e9bcdd13f6988513d2c391138b99a912e7c4b511b59bf11191c6fd10ca9d9510a6c8a125bdbfcf2599eadb24d2c0f324aeebff22fcc3bb22d8eec72291c4df21edefeb0cb3a3c90c8fced50bc8a4ed0ba4cff920bbc7a72097f2b30adda691270482e816cc030201a4000602df010189acbeb30128af06b603b90303008951b1aa85948b02eef8e0e8bbb707aa87ceaf8a8f01cce1a69bcb9b04e5d8d995a9d70783a08ff8d18303c3c19ec8b9bb05e188d5abe0e702f2b5c1a281ad058ffcf885a8d901d09e86d5919103ede5bdb8b8bd0786dcf0b296f901a9b6c89ed88505e4c5b5e5a6dd079f8dd1e7e907b4bdefdbdbf101d797c7c89cfd0692a6b58eebd535808cfbace103cdf7bff58b9d05ebbef6d8b2c902abe085a89b8104c9a7bc8bc2ad01dad4a881e2f303f89bdee58a9f38bcedb4f2d702d684a4989a8305eefbd791f8bf11d5aefeb9cb04cce49cc588a306eaabd3a8afcf03fbd8bf9ed09506999ff681f7c102d9c184d1dff904f788bbb587a50288b5a7aba7eb04a5fcde8ecf9701b7a9ca84efdd2704b2028f01d20302008903030602aa001001010706010504810106069c018226d5d4c30103f8e816b003030089000000002bb8b7ec8b0280eccad0bf19baa49ea701eeeeb782db02becba3809f01caf28fe79302accd8fb2bb01b8f3fc99af01d2d6adadc75efd9a94bb01c0d899dfe34cff86c6d7019cdbf2c49b2982dfab8f018adddef6b71784cbddab02a6a5a88ea501b2cc94f5990294a794c0c101a0ce81a7b501f0aaeda4f97cd1da8bed01deacd9d7956ad3c6be890184b5f7d2a110dce4b99572b7e484bd02c7ebf6e8f14ebbbce8f502a3efcfcda93cbda99b910291f1bbffc50189e4bcd7d9168ba9becd77e6a989f5048d95f0e953ea81eead02a99e94d2e141ebeea0c90297a08184fd02b182b2999501bda99f8089029f849ecbb101abab8bb2a501fb87f7afe90187aee496dd01e989e3e28575b0d0c8f93bc486fcb30290f899e0e729c5f3aecf01fefa86938305c9cc938701dafddef7bb02bcd8dec2e301c8ffcba9d701e2e1fcbdef6f88e9a4e301d0e3e8f08b5d8ad5d6ff01ace7c1d4c3398eaebbb7019ae9ae86df27909aedd302b6b0f79ecd01c2d7e485c102a4b2e3d0e901b0d9d0b7dd0280b6bcb5a1018cdda99c9501eeb8a8e7bd7adf95ceb140f2cc81eb0296a6dee69f2ef4b8b4870284a8cb98bb01cabc81cbf556e2eeb2e91cf6a4e6a34f27cb06ae03b60302008912fba4cd0103b3b9158e030300891287c1a1010393d514e403f2000622010303070016ecbbd90102dde51496030300890ff0a2970102c1ff13be1c000601f8010aca98a4f30cc4f992bf03e6a0e3f705e181d1c302f2cbebdf04edacd9ab08e2eeb4c30addcfa28f05b0f2d48507abd3c1d10ba1959ce947dc80d50aadc0a4d10ca8a1929d03c9c8e3d505c4a9d1a107d2c1bc8909cda2a9d56ec9fb8d02e9aae8d90ccf8f8cd501f5d5f0c105eb97cbd907e5f8b9a502b99beb9b04b3fcd8e708a9beb3ff0aa49fa1cb07b5e9bbe709b0caa9b351f1faeb02ccd2e8b709f490a48d0beef191d9039098e391058af9d0dd0cb2b78cb301d8fdf09f0980bbabf52702b1cb13ae030200890000098bfb9f01029b8b12fe0303008908bfd1b101028a9212d1030300890bceb6850101fae012b40303008903030105008101fc00370101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block40 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 831 0x801ce01060e01030303ef02b2060005019a010506a60105cfc5869f03ee8389d103c0f5f0db0333ce07a203df030300890b9dcfe50104b7df188d2400055401c9f1e901048ea617dd0303008915f6cf930103f081179a0303008906caadf10103c88817852500051c0194cabf0103a3e816a003030089109cc69d01038eb6168d0303008914bef2b70102f18c15d70303008925c38dc90102daff15a3330006260101fa01cf0082060006200101e101c70082030307002a83f5890102a3c414a60303008903030303070003030997f9b6bd1ec3eca49108cc89c0991df7fcaded07b4a9d3d11ce09cc1a506e8b9ddad1c94accb8126eaa681eb3c9698efbf269eb68bc73bcaa8f99b2586d69eff3ab2c98cd324bae6a8db39e6d996af21bfb6d9a736eba9c6fb20f3c6e383369fb9d0d71fdbe6f6bb3587d9e48f1f8ff7809734bbe9edeb3f91e3a4d513ee8dd3893ec5f3aeb113a29ddce53dae93c1e9128abdf09d3ce2a3cbc511becdf9f91c94c7b0e331c0ba9eb71bc8d7babf30f4caa8933bcac3defd10a6ee8db11afce7c49b2701f8b613c60302008903032faf9ec09b3efea4c8e71bccff84ff2b9c858dcb36d7f1e3c703d7c6979322f5d2a8ab32c4d8b0f73aac9bb59d07abefe8e926c9fbfa8136998282cd41d4eed8c90ed4c38c952df2cf9dad3dc1d5a5f90dd6e3caa11da5e9d2ed3cc3f5e48509c3ca97d114ffb6edcd24cebcf699019d97b2b110ec9dbafd18d3e0bfa328a2e6c7ef04f1c1848714c0c78cd31ffcb3e2cf2fcbb9eb9b0c9a94a7b31be99aafff23d0ddb4a5339fe3bcf10feebdf9891fbdc481d527a58785fb36f48d8ec73edbd092ed2701e0f913a003020089389f97cdef26fbadaccb04b3d8ea8339def2c99f29fae3a3ab18d6f982873cdea8bfff2bbabe9edb46908b8ea934eca0ed8512a4ccaabd0180e2899937ebd6e3e526c7ecc2c1048097fff939abb1df951ba2ee8edd09ff83edb92e86b3abb11ce2c98a8d0cfeb9e49942a9d3c3b51fe1ff80ed0ebe94dfc92993e1cf9717eff7adf33bf7a6ebeb2ad3bccac71aefada4d309cbc383af2dd2f2c1a71caf88a0833784d58fd125e0eaeead039996abe538c4b08b810ccaf8fa8f41f692d9ab15fcdbc8b92701c8df12d903020089058900450101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block41 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩],73,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block37 (.cons rankNinePacked7V6component_79Block19 (.cons rankNinePacked7V6component_79Block17 (.cons rankNinePacked7V6component_79Block16 (.nil)))))
      23 811 0x42b3af87c2d127ea8d98f4857ef6fccdf5e564addadfa7996bdee4c8bd955195c2d9eec91c82fefcd1b101b9dd8e82e50180b4bfa8fab765eb9dbaabeb30d8d9dd8ed3168fb7eec0871dc0c1d7d68302f79fe987b75a848f9e89973fbaedafbacb7097acd9cb8b55ce8aeafcbf20bbc78ddfa705f2a59f90db0da3af88a6d77ef9c0abf78349e6fcced9eb2f9ddae08b9f21f989e8e3f907afe7fa95ad5ebcd7af978d43f3b5c0c8c14ba4bfa9debd30db9dbb8ff10187e88cf091d16d9eeb81c3855ffa9a8a9bdf45b0f89bcd93109eb4beaffb0181f4c5e280a774cff4ead9815a86d2fc8ab54ce28284e38f2774655f5a01f2000604a7010604010301000804b901051c01060003030ad505d700820303049c01c7008212000503ff010706010303030307000bf18cef0483bb8d0cbcfa970302c7d012830303008907d0a5a8856eb0f7ebf90193a8e7a79151c0849eb559c7808c8917de9d83ad3cd68cbec501a3b6df82b92e9dd2d7e30194fea59bd711acdf8a9f788db1ce93018094adbbe73eabcab38b63a3b9eea321bad6e5c77bb8adb79f39cfcaaec35ec7b9e9db1cded6e0ff24e5d2ced3018bc6a592c707f4df818f6ed5b1c58301a285dae6fd609cf7dea1018594e799b943ac8490dd4bb2fffeb109ca9cf5d52ec28cb0ed0195a2def4e12089d2ca8b0186eaa58dff0398defcc769f9b1c0bb019da9dae2b55bc0f7d9d9018ef1a0fbd32719d8059002fb030200890495de8080d58b01ccec9fb5f70495d5c6e182af01c4b2ffe39b0495c4d4a1dcf701b3c0c0bde30495bc9b828a9b01ab87a0eb870495b7feb2a0ed01a6ead181d90495afc592ce91019eb1b1aefd04959ed2d3a8d9018dbef289c504959699b3d5fd018585d2b6e90494ebfb95b8b15ae7b4999d0494e3c1f5e5d552ae94c6c10494d2cfb6c09d41bbd5a1890494ca9696edc13982b5cead0494c5f9c7849334e5e5e4ff0494bdc0a7b1b72cacc692a30494accde88bff1bba86eceb0494a494c8b9a31380e79a8f04949ff7f8cff50ee497b0e1049497bed8fd9906aaf7de85049493a28993eb028ea7f4d704948f85b9aabd2702e601d801b50302008903030603f60018010105040103030503000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block42 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 514 0x303030304000640012ea5a6dd0101ddc417f703030089169c969501aca6f4bb01caa987a90301d0b117b62200081401000018fea3eb0101bff916f00303008910000642010303019587a0e901c995f3e74387a6cd0301a9e71400064c011803c8010c03a2010303050026aeaabd74e9d09326f8c5b10301bbfc16c9030300892b869cb90101b5c1169f03030089030340a1b7a30101adba16870303008938001202ec010cceed951998b2c932abbdb13ef582e52c869fc938cfe4fd04b1c50ccdf6f912f2d9d31fbc9f8738cfa9ef4598efa332aa8c873ef3d1bb06a89e8312f1e3b71fbab2cf2c83f883459782eb0289ff3ef1e5834bbbaab712eff6ff1fb9bcb325de9f8d32a7e4c14bbaefa906a5f6bd4595d1c158d51993e3bd25dda8f12c828bcb38cbd0ff1dc70cc9e2fb12eec5d51fb88b8925dcede32701b2a316860302008903033d98bfe71ac4fee328b0eccb05ddabc751f4b6832fa0f4ff3d8ce2e71ab9a1e3098fc1a139cef08d47baddf524e79cf11debb7bd4eaae6a90983e4a139c3938d47a3a3f524cfe2f132bbd0d90fe88fd508ecaaa139abd98d4797c6f524c485f1139aa5af43d9d49b51c5c2832ef280ff27f69bcb05a2dac7138ec8af43cdf79b32a496d90fd0d5d51dbcc3bd4dfbf2a93cd291e719fed0e308d4f0a12701aaae15ed0302008902c8000e1201030305000103008108001d0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block43 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 1127 0x30301939bd998b305e5c387dfdf02eebfe2beb701b2fe8fede3179ef3f2bf04e9c6a2b9eb01f2c2fd98c33781aac7ef05e789c2b7c504abc7efe6f101b4c4cac5c90686ebf98cf504eb8cdd91d103afcb8ac0fd38c7e59fd5058aef93e78102f39392c5e901b7d1bff59504ceb79bebed0392f5c99b9901f796ad9ff53bd4dacfa103d2bab6c5f90296f8e3f5a501b997faccfb068bbfa994a70394bc83f2ff01d8fab1a2ab3d9b95a787058fc2c3eeb30298bf9ecd8b5cfdcbfcb7068d85e3ec8d04d1c4919bb901dac0ebfa911eff99a9bd05cf87b199930493c5dec8bf03b5e4f5a095271ce6088f01ea000603f301000003030303189df7cb01028dea19d7030300894c87e4bb57c5e0e559ebe087030288dc19cd030300893785eae10101faaa19b8030300896fb680b9019ef5f7b734fcd2bd0301ebbc18f30303008924badde301bd9e88cd3f8a82ef0301e0ce18d60303008935dac1e70101d8f218a8700006100124f3eaad0101cfa2188e030300890303018294dfc90182a5f4850182c89cfd0182d9b1b90183af97e50183c0aca10183e2d5990183f3e9d50185e4889d0185f59cd9018697c5d10186a8da8d0186fec0b901878fd4f50187b1fded0187c392a91cfa84871d8b98c31dadc1bb1dbed5f71e94bca31ea5d0df1ec7f9d71ed98e9320c9acdb20dac19720fcea8f218dfecb21e3e4f721f4f9b32297a2ab22a8b6e727e7fe8327f992bf289bbbb728accff32982b69f2993cadb29b5f3d329c7888f2bb7a6d72bc8bb932beae48b2bfbf8c72cd1def32ce2f3af2d859ca72d96b0e30197f0d3c1019881e7fd0198a490f50198b5a5b101998b8bdd01999ca0990199bec9910199cfddcd019bbffc95019bd190d1019bf3b9c9019c84ce85019cdab4b1019cebc8ed019d8df1e5019d9f86a132d5f7ff32e78cbb3389b5b3339ac9ef33f0b09b3481c4d734a3edcf34b5828b019f8fa4e9019fa0b9a5019fc2e29d019fd3f6d9358ae8b7359bfcf3019ff69fd14f01bff017d203020089030353c9a7e501ab91fe917e85e0c901d5ceb6f501d2fed2914ea9de9d219dc0d578e6978119ae92a970f6e8d543eacb8d019bb3a1b90198e3bcd5148ec8e101c39ff5b93ecb81c501d8be91eb53e99df726dd80af7ea5d6db7bd5f1f701d39ec8a301a692aadb21bdb6e7019ea2fcaf19ce88bb01c8dfb593448ac19f41badcbb019983b2e76bf7959f01c3bfebcb29ecd1b70181b5a7e354a98a9b01abf1e0c701a9a1fbe324cd87ef01d3deb4c74f89c0d301cbef869b479a92a71a8df4df71d6cb8b6f86e6a701c6cfbcd30199c39f8b14eeab9701aee1bbbd2a8cc7c901d99df4a154c980ad51f99bc901a9c1f1f57cb5d4ad01d3feaad974c6a68101cc8efcad019f82dee51aadeaf117de868d6fa6dcb9429abef10199e3959d57b8dba301af81b1cf0181f5948701d9bdeab301d6ee85cf529991db258cf4937cd5cabf3aab90c50191f3e6f164e7c9a901bcb09fd57a85e5db01d1cebc87018fa4828d4f01b4f917a2030200893bd7faa30101b0a61792030300890103008105f8003d0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block44 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 723 0x129ca3bd10aaadd36ec4d3f10302d8f61bc212000618016da4e69363c681dd2197ab9f0302c3e41b9c1200084f010db7f7a9010293e719fc0a0005058c0194febe89019dd38cc734c6aeed03028ecb19f10303008909dc8cfb0101ffef19dc0303008926d8eee317b4cd8d0185a7d8af0301f0d719963800061c010303000003030303050003033fcd83af0101d3ed18b01600071901bcbea38f4bcceea15ee1828b0301c49017f403030089030301c6e6f2c701ac9be0cb7785bcd35cbaaad701aeffe6eb0194b4d4ef5f9eb0f744d39efb7fb1cfb364e6bdb72fd099bf158587c367cac3d74cffb1db17e98de301d4db91e701c7b5c8e901aceab6ed77d492f55d8980f901afcebd8d019583ab915fed879945a1f59d018080a5d565b593d9309eefe115d3dde5689999f94dce87fd18b7e48501d5a9e88901c8d2f5ad01ae87e3b178f1bfb95ea6adbd01b0ebe9d10196a0d7d5618ab3dd46bfa1e101819dd29966d2c09d31bc9ca516f18aa969b6c6bd4eebb4c119d590c901d6c794cd01c9a1cbcf01aed6b9d379c095db5ef583df01b1babff30196efadf761d989ff478df8830181eca8bb67a196bf328af2c717bfe0cb6a859cdf4fba8ae31aa3e6eb01d795eaef01c9f0a1f101afa58ff57a8eebfd5fc3da8101b28996950197be849962a7e0a147dccea53ab785a71febf3ab01c292e5b301a7c7d3b7019aa28ab97fd6f8bd72b1afbf4f01b8fa17c30302008935859ef710d2d5b310b882ab34cff8e70fe8899333ffffcf33e5acc70fb2e38321bedea145d6d4dd45bc81d52189b89144ec88bd20b9bef9209eebf144b6e2ad42fc9cf51ec9d3b11eaf80a942c6f6e51ddf879141f6fdcd41dcaac51da9e1812fb5dc9f0b8392db0ae8bfd32f80b68f0a98c6bb2eb0bcf72e95e9ef09e3a0ab1bef9bc9408792853fecbefd1bb9f5b92dc5f0d70993a7931b9fa2b12701b49917b30302008947f08ec30101adec179c030300890103008104b400450101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block45 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],241,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block44 (.cons rankNinePacked7V6component_79Block43 (.cons rankNinePacked7V6component_79Block42 (.nil))))
      44 681 0x80a0105000200090101031987cda326f4f08f0585eee712f391d31acbf8ef28b99bdb06ca9ab314b7bd9f1bae8ed5299bb1c107acb0991599d3851cf2baa12adfdd8d08f0dbe516ddfed11ffb91b92de8b4a50bf9b2fd19e6d5e921bfbd852facdff10dbddec91bab81b522a1d2eb308ef5d70e9ff4af1c8d979b23e5feb731d3a1a30fe49ffb1dd1c2e724c8949d32b5b78910c6b5e11eb3d8cd25aaaa833397ccef3a8e9ea52702888e19b401a3000603c401030300003ad5deef0101f5821995030300894e93a8f75dd1c1f960ddfa930301e6bd18d1030300894ae9ed8d6dd0cdc324c5c4c10301dbed18b4030300891ce0cdc90101d4a5188748000610010f9c9bf30101caef17ed0303008903030893a1c757c2d7cb1cb0f9d36be0afd744eca9eb01949bdfef598a81f701a8b9b7fb01be9ebab333dda6b701d2bc92bf47fafec32186f8d770b6aedb35a4d0e30184d486e701acabe1e921eacded01c0c9b9f53688a5f90f94a08d5ec3d69123b1f89972e1ae9d0188c6b0d501d7f5e6d9019ce488e112a2f4e501c59fb8f93adea4fd01d9bd91854efbfd8940fbcead0190ab84b15599a6b901a4c8dcbd7dd4d6d101cd848cd50191f2aedd07b19ae11d969d996cc5d39d31b3f5a50180e3aba959efa5bd01a99edbc16e8cfdc901bdbcb3cd0ba3c4cf5ad2fad31fc19cdb6ef0d2df47fcccf30197ac82f75c9aa4ff01abc9db8301c1aeddbb36edc9bf01d5ccb5c74b8ba1cb24979bdf73c6d1e338b4f3eb0187e4a9ef01afbc84f124faf0f501c3d9dcfd3998c98112a4c39561d3f99926c29ba175f1d1a5019dc9aca7138898ab01b1e784b327a5f0b74efdcbb9019ead81bd01c684dcbf4f01bbe717b20302008903033e9efc8701aa8fcce938dac4a30301b18e1782030300892dfffb8d0101acc716f30303008901030081039f00550101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block46 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨229,1,true⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 307 0x30326c3fdd913aef997619ec79d0302ff951dce14000801810107dce6db0102c6b21ca0030300896aeeb1bb46fea2f57c84bec70302c09b1c940303008911b29dd10102aee61bfd030300890197d3d8a96cbc8ae7249483cd03029cea1bb1030300890fabf3a34eabd0ed1a8ec5cf03028fd91b910303008916b89197010286ad1adf69000610012189aedd0101fadb1ac2030300890e00050101030000030378c1e8d91be7e6f709a2ccfd0301daf019cb030300890a8cd0f30101d5a019ba2500052401f7a0c90101cddd19a10303008949b7fbff3cfe9ea114aa8a8b0301c7c91980030300890db3999d0101c1dc18f00303008940e9f8fb01b5a792c57dfbc8a70301b9b318d1440006190108a9f2d740979c99019ca58d930301af8c18a4030300890303010300811d00570101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block47 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨211,1,true⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 249 0x3031ffe859d0102e29e1db7030300897ffa8c9d72f6eff354c8e0b10302dbc31dab22000501b201a8c8b70102c8d01d93030300890187dfa8df57e1b4914e95839b0302b5901cc3200008630100000de8afe101029cde1bee0c000610011390a1bb0102908c1bd00a0006180173dbb4fb279bb5f579bffba70301fbf21b8b12000627010194b7c0ef3c8bdfc14c81ceab0301edc61ad40303008930b7acc50101e7b91ac2210008410105001deec5897391dec76181da8d0301d8cd1a8603030089319ceccb0101d29f19f5030300891efff79d01aeb5ddf33a91f4d10301c99b19d5030300893d000b010103010300810500570101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block48 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block45 (.cons rankNinePacked7V6component_79Block46 (.nil)))
      22 351 0x6038d0111c4e2af0103f28c21880a000502d9010c02fd010b1e011502ed010b02d10100000003000902c30119d889dd0103d6871f890303008903030303029bf2e2dc9f03a8f99b89fb57c69cc5b301e4ccd4f38f02baacffb7db03c7b3b7e5b77680b9a0ef028386f1cecb13ea9695b901a0f0cec39503bafdbf9ecd04c883f7cca932a4b2f0f501bfaaeb9ed103d9b7dbfa8904e6be94a7e56f98eca7ed01fc9fa4d5c90496ac95b18137f2debedd018dd38983a9029ad9c1b18504b4e6b28cbd56acfb9a9903d2d08f818704dfd6c7aee3028ea3c8ea9b039baa8197f703f18aabdcc312d0f4ea9f02acdde5c5d703b9e49df3b301cac7c2baa102d7cdfae7fd069afca3b50193a1b4d191048fc4c8b7ff318b91c5db03adaea5acc92726bd099003020089030300004ab2848725d6aac938fee8b3030398971df7030300890295001f0101050601060100050601070003030303050700140101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block49 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨199,1,true⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 299 0xcb8bfe10102f7cc1ea70a0005019f01bcb8c17ba2968f298bb2850302f0be1e9a030300892486aaa30102dcb91e820303008949e0f6cb30fbc9a510a998b70302c7e21db003030089589cf9a914ae88a706e4d88d0302b8d31d8e0303008922b7fab50102adf31cd859000610011b82c8b70102a0c01cb90a0006180168dd839776cbc3995ad6bab303028b8b1bf2120006350142f4869b64e0bbd5018b9b80c70301fbf01bb9030300890afeeaa90101f5b31ba70303008921a9fbeb0101ecdf1b8c2f00062601199bfca70101def61ad803030089519bc7a11ff293ef7ccca4a50301d5ac1ab620000618013ad9b8c579e9b6cb63a188d90301c9bf1a86030300891600090101032c93f6b136a0ffdf128afff50301adc5198003030089010300811b005b0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block50 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨199,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block49 (.nil))
      31 597 0x4ffc8e8319a0c0ed43acabcf0303bdb824e512000c2e011ad5dffd0103d09423bc0a000618013bbaf58532cdbdcb30eae5d90303cc8e23a8030300890017000e14010b06010701000508010500000003030303119383f6ed01f780acdcc101a88287a7e9038defb08dbd03d5e08e89e101a0f4bfefb551f69abadd02b7e3c3a0b103aada97d39b75eec9b8ef26f0a48497028cddcce9eb02d4ceaae68f1fe2dccbe303ebbdae978b01b6d1dffcdf01a8b6d18bf7038ea3f9f1cb02bfa5d4bcf30aba86a2c752aae49eeb02b8988d84bf01e999e7cfe703cf8790b5bb27a4ede8a5028d9296cdf901be93f199a103a48199fef503ebf1f7fb9901b786a9e0ed688884ac9502cdf5ad91e903c0ec81c4d3018c80b3aaa73d828df5cf02a2efb6dba30395e68b8e8d60fabcf3e101d3f191a6cb272ca309e40302008901f00006028e0101bad5ef939703e2e185c2d3048cadb8d1cb028deed5b18762c8d8aeb3038ad3eeddef03b4a0a1ece701b5e1becca302c9e789e4814ba8a6c3bd74f4d9d2b5039cfff081f101f1d9f2ff9d0499e589aed91ce7c2edd102c4f2d99d8d41bfc5b5d502e9cadbe5910393978ef4890194d8abd3c5048ffca8a0f10291bdc580ad02bb89f88fa53ccb94eee101d0d0e086bf03f8dbf6b5fb04a2a8a9c4f302a3e9c6a4af78c3c9a1db03a0cedfd19703ca9b92e08f01cbdcafbfcb02dfe1fad7a961a397b6e5018aefcac5dd03b2fae0f59920b6b2bcf702c8c1c8ecb303dcc7948491272ad909d70302008903030000030345e7adfb34c5d2f560bab8a70303b8f71fe20303008903030303028a003b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block51 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨193,1,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 603 0x17dac7850102e7a41ebd0303008972e5e4cd77b9c8a327e8c2e10302d1fa1d1f000501af01118e83af23bfa6b10beab7bb0302c2b01dc812000a570103032c9ba5910102a9bd1cf10c0006180127c79aa142afcdaf47de8ae5030293b11caa030314000503f00186addedd01959cf4f3019899c691030283da1bf00303008927df879f0101fd831bdd2200085a01050055f0d2fb13e8e1f506cdcba70301ece61b9e030300890cb6bdb10101e5ed1b8c030300890180c9e2c70183dbb6e96396e3d30301dbfd1aea3a000618012adaeb8316fe869d79b8e1ff0301cfe11ab9030300891600090101030199a581cb5babd9df0198d6ed975addc5ab0197bac4af59c19cc30196ecaffb58f3888f0193e5c9f755eca28b019397b5c3559e8dd70191fb8cdb5481e4ef0191acf8a753b3d0bb34b6fcc501afdbb7e933e8e89101af8da3b532ccbfa901adf0facd31feaaf501ada2e6992ef7c4f101aa9c80952ea9b0bd01a9cdebe12d8d87d501a8b1c2f92cbef3a101a7e3aec523f8d5c9019f9d90ed23aac195019ecefcb9228e98ad019db2d3d121c083f9019ce4bf9d1eb99df50199ddd9991deb89c101998fc4e51ccee0d90197f39bfd1c80cca50197a587c978a8b3d33aaf8be777da9f9f39e0f7b376bdf6b738c4cecb75efe28337f6ba9772e8fbff34efd493729ae7cb34a1bfdf70febee3338596f770b0aaaf32b782c313baaecd018edee9f112ec9a99018e90d5bd11cff1b1018cf4acd51181dcfd018ca698a16da9c4ab2fb09cbf6cdbaff72ee2888b0fe5b495018b89efb96c8d9bc34f01b2f819b10302008903030103008102ea00590101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block52 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨193,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block51 (.nil))
      35 661 0x3a9c95b932e2a99710f68ddd030395d326bc120006180119eeee951394bdbb22fbe2c90303aab425ae12000c2e011de5868b0103c4c124820a000618012aebbef34390cbfd35b18acf0303cac723ee12000504ce010e14010b06010701000508010501000503ea01030302f2c59ceafb02e9fcd4fec702d8ebc5a5df02d0a2fdb9ab02a5b8969ba7029cefceaef3028bdebed68b028395f6e9d701fef1d2f3bd01f6a98b878901e597fbaea101dccfb3c1ed01b1e4cca3e901a99c84b7b501988af4decd018fc2acf29917cabf84c10f81f7988d0488b5939fa503ffeccbb2f103d581e494ed03ccb99ca8b903bba88ccfd103b2dfc4e39d03aebba0ed8303a5f2d980cf0394e1c9a7e7038c9981bbb302e1ae9a9daf02d8e5d2b0fb02c7d4c2d89302bf8bfaebdf02bae7d6f5c502b29f8f899102a18dffb0a90298c5b7c3f50294a193cddb028bd8cbe1a70287b4a7eb8d272b9409f801ef000b01ef01c0dabaafa1018ca58febc539c298b88d029b94cbc8b102d7a18ff1e522ebe5ae8903e690cbced101b1dba18af502a2c4bad387048496ede3ab03b1b3f6aff37cfecbec9701b98b9095cb039addc3a5ef02c7facbf2b713c5a1aedb03fca098eed301c7eaeeaaf77587f6f7bf02d6daaa87e30392e6eeb1975eb1c3edbb0bceccba8301eda0ffcaa702de8a9992b929d4eecedd03ecf9d4efa501b8c4aaabc901f4d0eed4fd03d6a3a1e5a10383c0aab1e94f8affee8d01bff499b69f03a1c6ccc6c302cee3d5938b1aaeaacfaf018b97c497c102ece9f7a7e503ddd390eff7272c8309ea0302008903030000000003036fd7e4dd57cfc7d369e3f8b10303c6d120a1030300890303030323c6f6e7010383a21ee20303008923d9cbb71280f5c95ad58ba30302fbf81ed60303008902ae00430101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block53 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 96 0xc9aa0df0102faea27a20a00051e010f480115b8dd850103ace925c70a00101a010d9794b30103c5a02486030300890e000a0a010001000b0601070100062401070c01080801060a0100000200050101030000030303030508003c0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block54 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨173,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 75 0x111201085e01101001090a010632010700030304000834010cc293d10103b5c522b80a0008120109eba6bf0103c0fc228903030089000f00050a0106060103030303050500400101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block55 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block53 (.cons rankNinePacked7V6component_79Block50 (.cons rankNinePacked7V6component_79Block48 (.cons rankNinePacked7V6component_79Block47 (.cons rankNinePacked7V6component_79Block52 (.nil))))))
      38 381 0x506010d100100000200063401060100072e0116d2ca890103e5a822b90a000618011ec3bcd13de3ee9f58ae9bf50303e49622a612000c16011dd7a0f50103ecb521c903030089000f000b06010701000506010500030303030cb0dadb43cb9c9566d680870303cbad1fc30303008901ce81a5bafb6ca0e3cec703f0ae91bddf038ecdcfd1ab03edb9b7fba7038bd8f68ef301c897f2b68b66b7b0c9d735c78fd3bd049bb4ffaf8902d7f3fbd6a101f693b9e9ed02d4ffa293e901f39ee0a7b52fdddccecd0495cbccaa9902cca195ccc101eac0d3e08d26ffd087a5048cedbfe2f1248af6c4ed0489f8e6a0b902c6b7e2c7d101e4d7a0db9d01b3e6ffe5835286bdf8cf03d693ebe7e702f4b3a9fbb303d39f92a5af02f1bed0b8fb01adfdcce0934c9d8af3df1bace9fdc504819ad9d99102bdd9d680a901dbf99493f501ab88f39ddb49a8b1b1a718b890bb8d2728a209b30302028200061c01030374b98f8f1aefd2a108fac68b03039fed1eed0303008903031a00490101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block56 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨163,1,true⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 410 0x25d7cb8b0102e09d1fb70a0006180129acd0ab43cea6c516c4e2970302c6891ee912000501f7010702f10116f9f9950102abcc1e96030300892bb2cf8f0102a1841df8030300896ac09b990e8e8ad73287f0bd030298b11dd10303008928e290dd23daf2d119ccb6b914c598ad29899bd12481fdc519f3c1ad14eca3a1299ce18b2495c2ff1a8786e714ffe8db29c3ebff24bccdf31aae91db15a6f3cf2a9281e7258ae3db1afca7c315f589b72ab98cdb25b1eecf1ba3b2b7169c94ab2accd29525c5b4891bb6f7f116afd9e52af3dd8925ecbefd1bde82e516d6e4d92b87a2c3268084b71bf1c89f16eaaa932b9ae7fd2693c9f10cdbedfb270290941dbe0302008944e198cd7bd990830186d7c1c1030284bb1d9901eb0006190159a6c7a162a686cf0180f9f6850301f5ff1ce31300096201055d010189cd94fd07d4fed36af99ab10301d3ef1bcf13000619015ac4facb0182dca6a52bc9b7b70301ceb81bb813000628012e9eecf50101bfac1afd030300890186aba6930185d6b5dd64969a9f0301bad61ae10303008903030303032b00560101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block57 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨163,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block56 (.nil))
      36 511 0x6160119ebd7c50102fcb026990a00121c010f83f18b010392fd24eb0a000502ec010606010503800107005bb5fabf5b9c8ae35ae8abab5acebbcf59cd8d8359b39da758ffbdef58e5ce9355fbb28b55e1c2af55ade2f75593f39b5492c4cf53f8d4f353c4f5bb53ab85df539e8df153849e9552d0bedd52b6cf8151b5a0b5519bb0d950e7d1a150cde1c54de3c5bd4dc9d5e14d95f6a94cfc86cd4bfad8814be0e8a54bad88ed4b93999142eeb4d542d4c4f942a0e5c14286f5e54185c79940ebd7bd40b7f885409e88a93db3eca13d99fcc53ce69d8d3cccadb13bcafee53bb18f893afdafd13ae3bff53ad6c8873abcd8ab3a88f8f339ef899738eddacb38d3eaef38a08bb738869bdb359bffd335828ff734ceb0bf34b4c0e333b392973399a2bb32e5c38332cbd3a732bedbb932a4ebdd31f18ca531d79cc930d5edfd30bbfea130889ee92feeaf8d2fe1b79f2fc7c7c32f93e88b2ef9f8af2eed80c12ed390e52ec698f74f039ef123ef0302008900000ba081f135e39fff51a58d950303a4de23bd02dc00081a0132a9ddbf5de388b13fcff1fb0303a6ee238d030300890000180007010103050003031e8a06d600820b000644012383fcc70103a9b421950a000630011ec9069b00820303000040e7e4b54d979cbb66e2a2a90302fdda20950303008908bbcfb10102f0ca1fd90303008903033000450101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block58 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block57 (.nil))
      22 529 0x30340ae2dd80082030373ab22f1008210000506010903d80100000285bfe2f68d0180dcf0d8e101b29eb5d6892dbbc3b8dd0bdbdb968101c28092b0d501f3c1d7adfd6edee590d101c9f180ddfb458e8ec0cf76cfd3bdf702acf48ad8cb028b94a2b5ef0186b1b098c301b7f2f595eb339082f8bf52d3bcadd70288f7f3c8ab02bab9b8c5d301b5d6c6a8a70193f6de85cb0f93ebe89f40d5b0e5c701f6f9e8809b1784da95c501cda991b09901feead6adc17a87e4909558a7fbedb9028eccb3888d0586cecdb501bbab85e8890296bda1b5b30191daaf988701c39bf495af3eb981f8830199cb9dc5ad14e8aba8816ffac6f5ab2701ef952ac0030201e4000a01e80102bcac93cb05edd7add7048aa591ef07bbd0abfb07a6978eb70291b9d8c32e87bcdb03dfb2d6e705b888a3ed23aaedf9078681a29101f1a3ec9d01dbeaced9058d95e8e503a9e3ccfd06db8ee78902e9b7f4b1069ae38ebd04b7b0f2d507e8dc8ce107d3a2ef9d02bec5b9a95b939dc1048cbeb7cd05e59484d350b6cedf07b38d82f7029eafcd830288f6afbf05baa1c9cb03d6efade307889ac7ef1ae7c4f503cc92df8101e8e0c399059a8bdda506f2e1aaab01de83f4b703b6d9c1bd27028bac29ee0302008900001ad2dde73df3e3c944fab1c30302b8bd28d301dc00052601050601070003030303050000001ff6d8c12bd4d4cf0ec6f1c50302e8a52782030300892000290101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block59 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨157,1,true⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 609 0x26e1b2f50102edd820830a0006180156b88d95559bdefb6d9bc8a90302d2c41fb41200066e016ea9efc179df87cf7c83a6850302bfa11ef40303008919aafdab0102b7861edf030300891dd5dfb10102ac8a1ec00303008917c192f76097c8c92087edc30302a38d1e990303008912add2c501029ac71e86030300897991b7c330ddcd8d3da1a4ff03028eb61de06800061801699590ef78c08c912895aedb0301ffb31da912000903af010503aa0154f8b3a370b88dcd57e285bf0301dbfc1c9212000618015392a1f57cffc29b29d596890301d6aa1bfb12000602f701078785cb0101c6d41bbf03030089018281ced916f7829501829fc88d1794fbc90182dbbaf517d0eeb10182f9b4a917eee7e501848f93ad1984c6e90184ad8ce119a2c09d0184e8ffc919deb385018586f8fd19fcacb934e6bdf76abae0f33584b7ab6ad8daa735c0aa936b94cd8f35dea3c76bb2c6c336f482cb6cc8a5c73791fbff6ce69efb37cdeee76da291e337ebe89b6dc08b973b8f8bf370e3aeef3bad85a77181a8a33be8f88f71bd9b8b3c86f1c371db94bf3d9cd0c772f0f3c33dbac9fb738eecf73df6bce373cadfdf3e94b69773e8d993018ed2ead123c89e8d018ef0e48523e697c1018facd6ed24a28aa9018fcad0a124c083dd0190e0afa525d5e2e10190fea8d925f3dc950191ba9bc126afcefd0191d894f526cdc8b141b7d9ef778bfceb41d5d3a377a9f69f4291c68b77e5e98742afbfbf7883e2bb0192edf3f927e3a7b501938bedad2881a0e942ebb2a778bfd5a30193a9e6e14f01c1e71ba2030200890fd699bf0101bd921b9303030089030303030302fa005a0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block60 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block59 (.nil))
      36 155 0x60e010664010e1c0114b0d8c50102f8ba25c40a00052c010b060107000303040006280145d2a6df2c9fcb914be5e8bb03038db224930303008916000610011a9408ea008206000652010303020008080105010103050062a7ed911f8cdadf53a2d6b503039fb921890303008940f7e5ab4af7c2d56399cbe703038ca520e3030300891cbdc38f0102fed520a60303008903033f00450101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block61 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block60 (.nil))
      22 561 0x504ae0182030339c22dde0082030369a426ab0082030377e721a8008203030000018ec2efbcb301d7d9dbe7df3ac3bcfab70183daa9a5e301c288cfbabf028b9fbbe5eb6e899cf8c301b7a089a3ef4489c3d7c5018da0b082f1029fce88d9c939a0fdc0f577cfa3d5d101c0e69080fd23cff193d56ce6ddbf8101dedae3d1e902a7f1cffd95018adbb18fed01d3f29dbb990292a0c3cff52bf3b8b7a101bea1918df90287b7fdb9a50194a1b7ecfb01ddb8a498a740a285aaff0189b8f1d6ab01c7e797eb870290fe8496b373e7e5a98b01bcfed1d4b749e88c888d0192fef8b3b902a5acd18a913effc5f1bd01fbacf7e99314ffecd0bf01d1ad9ec8952701c28e2ba703020282000a01ff01028a98c2adf50189b58d89e901c0e3e7d1d14080b2adc52dfab2998901e68cc284fd029dbb9ccce5019cd7e7a8d95ca68cd6d30294b89cc2c712f1b1faaf01cb83c1e6a301b8fdc1d1e7389a8caddb6fc8e6f5c302a7daf6e1b739b6e6b88f01f1c8f6a48302a8f7d0ebeb01a8949bc7df01968e9bb3a315aae68f974cd9c0d6ff0284ebd0c2f301c4b9f5f0ed43d6c0cce17b859b94c902b397ab80bd02a191aaec8101a0adf5c7f501d7dcd08fdd56f99aebd116c7c099cb01ced9d085bf028688aacda70185a4f5a99b44f39ad79501fd85aac38901bcd3cff1832701e0912ad30302008900000494aca3b701028fbe29b601f30005260105060107000303030305000000119791df0fcfaef11ebaecab0302c7fe27e1030300892000290101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block62 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨151,1,true⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 262 0x69cfdfc7459ce8e93df984a30302dffe20831200064a011ca9c78b6394e9e571aaa3f70302cbf81fc20303008919eee1f90102c3b41fac030300891896fa9b0102b8801f8d030300891191a2ed51c8ada3459d93a10302aed51ee5440008360105007f97bfb11dace79f09e4a2b5030299951eab1400061a0179a7e5950182edf4fb0184e2aba9030289c61df31400082001061c0150e0b48155cf99cf1cc588c50301e4da1cd9120005520107510103030cdf8cd90101cec71c84030300896bcab0cf3cc1c2e11495ebcb0301c9c11be6030300891d9b85d50101c4d41bd80303008956ab8ed307de9e9d37b295df0301bffc1bbb0303008903030303034f00560101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block63 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨151,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block62 (.nil))
      35 163 0x50e01076601000100060601051e01070016f9aaa747ccae8951a9e2830302ea8f25a2140008220108320124dd9aeb16a98a8525b88bd70302f4c824bc12000a4e01084a0119ef08b60082030300000a00083601148ff9bb3599c9b511ddede7030386a221dc120006180159879fb95ed9e1d71fc8cb9d030385cb21b603030089000003030303050003030d86a3a70102fc9b20d30303008903033000430101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block64 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block63 (.nil))
      24 552 0x504ac0182030339ea2dcc008203037efb1ef600820303018bc61bf800821a000603cd01018afcccd9e778e1bfe7e354aba683db42909991d702948d9b97c30281f28ea5bf01ddbbf4c1b701cba0e7cfb301c293a196b101aff894a4ad018bc1fac0a579a6edcea11e9fad948d0c84a0a2890294d2c8fe810282b7bc8bfd03bc87cfc5029ea5bd9dc101f9efa3b9b901e7d496c7b5018cccd68da17ab1c99b9d55fbafb79543e0a2c5913ad2dc8c8f28b7cf9a8b0481b5b683029eeaeb83ff01c3e3aac9eb01b1c89dd7e7018d9283f3df7af6f781db71e9b0c8d95fcea3d6d53b9889f2cd28fcfd80c91fefb6c7c70dd4a9d5c304c6e39cc12701ad892bbf01db000601e60101d8e0ffcf8b02909db4a7974089e1b7af77c6968fbb4de7e1a7f70185a496808301f49cffb09b02abd9b488a708ab9294ad3fe7c6ecb901aee0b09cd101e69ce4f4dd01bcbeb08d9901f3fae4e5a523e791f5bd5ba3c6cdc901e5d8afdef1029d94e4b6fd4d8191c7950184bdc69fa15adf91b7dd01929bc68fe9028194afc08102b8d0e4988d15a2c2a4934cdef6fc9f01bbd7e0acb701f3949584c301c9b5e09cff0280f294f58b30dec285a3689af6ddaf0183f99189b501bbb5c5e1c102aaaeaf91d922dea7c9e53ebcc1f5eb75f8f6cdf70191d790f9fd2701e2a92a9e030201e200092501051f010500000030ebf19507c2fb30cde5a903029f8628c515000c16010fadd3e90102b7cd27d7030300890000030303030715002c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block65 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨149,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 243 0x1810010001000b06010701000708010a01ea0103030fabd1e70102e89c24db0c000a01d0010601ae010df7ebc30dfc878f0e84bea70e88d9f30e9de3ef0ea1ffbb0eaab6d30eaed29f0eb0e0850eb4fbd10ebdb2e90ec1ceb50ed6d8b10edaf3fd0ee3ab950ee7c6e10fa2c9890fa6e4d50faf9bed0fb3b7b90fc8c1b50fccdd810fd594990fd9afe50fdbbdcb0fdfd9970fe890af0fecabfb1081b5f71085d1c3108e88db1092a4a71094b28d1098cdd910a184f110a5a0bd10a7aea310abc9ef10add7d52702fdb822f4030201a400091e0109180112f5a19d0102fea821d203030089000003030303051500400101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block66 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨137,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 104 0x80a01072001091a01000016d8d8b5010295ba26d90c000a280107000200085801030302000844010ebccfc10102b9d024b40a000c26011b9de4eb0102c6e323b30a000610011ace9f890102c8ff238b03030089000010000e080105010103050200440101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block67 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block64 (.cons rankNinePacked7V6component_79Block61 (.cons rankNinePacked7V6component_79Block58 (.cons rankNinePacked7V6component_79Block55 (.cons rankNinePacked7V6component_79Block54 (.cons rankNinePacked7V6component_79Block65 (.nil)))))))
      24 82 0x663010606010533018203036ac825bd0082030376eb219700820303018eaf1b9200821a00070e010d3c01210101071e01060100060601091201000100080e010506010700030303030507002c0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block68 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨127,1,true⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 512 0x58ffe4f53db1b49b37eec4890302e7ee21c90303008920feacef0102dda721b40303008924000803db0103036bf7f9dd6fc3f8b3709ff8910302bbdd20cd1400082001061c014d90b0e924ccf8e734f895cd03028ff71fa512000518010703990103031ec6dc810101f5cb1ec8030300891000060383012ac989dd0101e9e91e98030300895588d2bf12accee312aad7ab5584e3cf12a4f18354fefda754fd85ef12a182931293be8b54edcaaf54ebd2f7128fcf9b54e5eccf1289e8f31287f1bb54e1fddf33b3fbf1768e8895768c90dd33b08d817686aab533aaa6d933a8afa17682bbc575f4f7bd3398f3e13396fca975f188cd3391968175eba2a575e9aaed338da79175c0ded532e4daf932e2e3c175bcefe532dcfd9975b789bd75b5928532d98ea932cbcaa175a5d6c575a3df8d32c7dbb1759df8e532c1f58932bffdd1759a89f553ec8887119084ab118e8cf353e899971188a6cb53e2b2ef53e0bbb71184b7db10f6f3d353d0fff753cf88bf10f384e353c9a29710ed9ebb10eba78353c5b3a73297b1b974f1bddd74efc6a53293c2c974e9dffd328ddca1328be4e974e5f18d53b7ef9f10dbebc310d9f48b53b480af3285fec174e08ae553b288f74f01e49f1df903020089030320f7dc8b0101d8841dd302e0000618012dfaa3f3208efbfd39a8a3ff0301cabd1da00303008903030303031b00500101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block69 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block68 (.nil))
      38 1030 0x3ab183b0f738b68dafb334c0a1acab32c5abaae728dedda39326e3e7a1cf22edfb9ec720f3859d8301cca6c29ca101caabcc9add01c6b5e097d501c4baea969101bad49c8ebd01b8d9a68cf901b4e3ba89f101b2e8c488ad0197afcff2f50195b4d9f1b10191beedeea9018fc3f7ece50185dda9e5910183e2b3e3cd7fecc7e0c57df1d1df8102a9a58ede9f02a7aa98dcdb02a3b4acd9d302a1b9b6d88f0297d2e8d0bb0295d7f2cef70291e286cbef028fe790caab62b8ddc9c960bde7c8855cc7fbc4fd5acd85c3b9028680c2c2d7028485ccc19356d799c0b12701a9a028d101e1000601e30134cba6c4d501ead0cd93c901f6abf0b1b14c81ed80a50299bdda8ae96f93d6d9dd7aeef9f7c502b0f4a0c6b901dbdf9eedf331b59bbce73d90bedacf01f395e5a9c360a2a8b4870296a7cf82fb02a282f2a0e377d8eeefd701c9d7e5c0af1fade28fa32b8985ad8b01e18eabfbff4e9aef86c30284a095d5b7028ffbb8f39f65d1b5c29310bcb3e9cd01c6c1dab8c101d29cfdd6a927f2faa59d01f5aee7afe14b84e3fed556e0879cbd028ce5adebb101b7d0ac92eb0da6a8e1df1981cbffc701cf86f2cebb79f1f0f5f502aff797c4e901dae295eca32701b3d8289901dd000a01f001070047aceef4fb01f7a8f8b0c701efa4a7a7df37a3cce3ab01d796b48da71f95d9c8f3179188c08b01c78d91fbd76b8ce4d9bd029b88ee95890293849d8ca15b83c2c7ed01faf6a9f1e942f5cfadb53af0fea4cd01eaed87e09901b2ccd0a2c102e2c8d9de8d02dac488d5a501a2c3ae90f102c2b695baed018ab5baf6b90182b0e9edd102b2acf3a99d01d6acc687831eabebc2cf16a79ab9e701c6a3a3f5b302e6968b9faf01ae95b0dafb01a690dfd29302d68ce98ddf01fa8cbbebc5428be1a7913a87909ea901ea8399d9f5018e82ecb7db02bdfef5f3a701e1fec8d18d2701c0fd27e2030201e800061b0109028901e0a7ebd70101ece425e80a000c01ea010192a8decb03d789e4d708e0cbf0ef1beef6fb01ea9695b704aef79bc309b8b9a7db73dcade702968cf0ed04daedf6f909e4b08391019fd3899d02edfaa7d905b2dbade50abc9db9fd01f7c0c089049dd595b106e2b69bbd62baa7d503a79bade104f5c2cc9d07baa3d2a901baa7dec103ff88e4cd05a1b9a7d307e69aaddf01e69eb9f704aaffc08305f9a6debf08be87e4cb02be8bf0e30582ecf6ef06a59db9f508e9fec08102ea82cc9905aee3d2a506d19495ab0995f59bb70ab8a5debd2701fdb424e20302008900003bcbd0a122c8b4af0bc2e6e5030281fb24b801de00062801080801064801030342b7a29f25fef9910cd4fddb030292ac22f61400061a01030345d48a833789cfed3494aacf030297b422ae03030089000021eebba1010380c322970303008903030303052d00480101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block70 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 103 0x4000632013fc3280300051801439a288a008203034ab627e90082030361a71f9a0082030369c01c980082030376b418b7008203032800051201090601091001110a0103030200065001050100460101050e0103030303060003030500000000000e00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block71 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block70 (.cons rankNinePacked7V6component_79Block67 (.cons rankNinePacked7V6component_79Block66 (.cons rankNinePacked7V6component_79Block69 (.nil)))))
      25 338 0xc06010802b90131cd2be90082030349dd2ba20082030351db2b8b0082030373d71edc1c000502a10185dc19fe008206000506012b02ad0101a7f989cf8f019ad1eca5ab018083b1d1e372dc94a7ff309881d78b22f0e4ada708a2a9d9df01a69aa2c2fb49f788e4c93ccfebbae52281b0e79d14da93bdb97db596ffc5708df9d5e155bfbf82994898a1d8b539929da2bd2beafff8d9119cc5a59103f5a7fbad6cd0abbdb95fa98e93d544dad3c08d37b3b696a90186afb2caf7798895a1935eb9dacdcb5192bda3e70eceaad2f301a78da98f0191f7e8e8c70184d0cbbee328adb1e0b11b8694b6cd37d9e385019eafd2cca1428cb8edef34e59bc48b0183e197f8d92716a104f502fa0302008903030601d900062f01820303529d2cab00820303018a9c1af3008203030015000b0a0103030200062c010701001e01010912010303030305000303050900080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_79Block72 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 150 0x3030303319424990800061201087a014a9a20c50400060a014da91edd040006220155cb1af500820303599319b5008203035a8a18df008203035dd717c41c00060a0161c3169b00820303030365e414d600821cbdcead2addbbe35ccaeea10301eed91ff80303008943b8b7936afacedd72eea09f0301e7ec1fe1030300890303033f00050701050003030303030700580101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block73 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block71 (.cons rankNinePacked7V6component_79Block72 (.nil)))
      22 84 0x30337f912fa0600060c01030340e80fd500820303070b00054a01084e01160601070e0182030326c524dc008209000b0101131801050003030505000e0101070a01060601030306000303060700080101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block74 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block73 (.nil))
      29 90 0xd4c01081201073801030303000400067001060100070801050100075a012bea179f0400060c01030335b313ae00820303070000000e000a20010808010513018201000a01011e240103030303060003030509001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block75 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block74 (.nil))
      22 56 0x50601070e010e52010601001810011c32010e0e01082401091001050c01070a010303050000000007000504010303060300200101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_79Block76 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_79Block75 (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons hcut04 (.cons rankNinePacked7V6component_79Block41 (.cons rankNinePacked7V6component_79Block39 (.cons rankNinePacked7V6component_79Block40 (.nil)))))))))
      31 2271 0x1a69dbbb6f201b6c589e3b201d794a6bcb201e7bbf4e8f22a9da7fcbb3ac4f6a8fb5b949381fb6bbbe1aebb4181d5d2c451a9a3ff8471f8c0d8840182a08f84c401d3e696e38401e48de58fc40284dd81e8c4069ffbca8d0eb3e2e0ad1edbb18ced3faacde5ed4fd29c92ad01a198a3f0ed01b1bff29dad01d28f8ef6ad01e2b6dda2ed01b7fcd1c6f601c8a49ff3b601e8f3bcccb601f99b8af8f63bfcbe8cbf4ca48cb8ff6cf3a991ff7d9af7bebf01fca9dac991028cd1a8f5d11ebbf183da2ee3bfb09a0180a9c78eda0190d195bb9a01b1a0b2949a01c1c880c0da01978df4e4e301a7b5c391a301c884dfeaa301d8acae96e31b8de1aaac2bb5afd6ec4c84ccafec5cac9adcac64c081f2cc74e7d09f8c0195b6ecf88c01a5debba4cc01f7a4c3838c0287cc91afcc19b6d9bdd529dea7ea95028e88f0d9950fcbeabade309b8793de40c2d5c09e019288dd9ede01a2b0abcb9e01c2ffc8a49e01d3a796d0de01dbbafde6fe01ebe2cc93be028cb1e8ecbe0df4e2ce875fbaeaacc76fe2b8d9870190b1d5b28701a0d9a3dec701a8ed8af4e701b994d9a1a701d9e3f5faa701ea8bc4a6e701f29fabbd870282c6f9e9c7028adae0ffe74f07be01ed01906c0302008904bcc194aee905efa696d59702c2d8dbb0e203f5bdddd79004e19fa9a5e501ecebdb8202e7b6f0a7de049a9bf2ce8c04f3ceb3e1a3149bf696c002f9e5fae39c04accafd89ca0598acc8d89f38fa8b8dbc039ec48fda9804d1a99280c605e1e8f2c6970182b6b4fbb403e880b9c890059ae5bbeebe0686c787bd9301a794c9f2b0048cdecebf8c05bfc3d0e5ba06ded287c001b9c3d4adee049f8dd8faca05d1f2dba0f82bbce6febc01dea1e9a4ea04c3ebedf1c605f6d0f097f43debf1b9fa01f0d0f3e0a804d69af8ad840688fffad3b2509afbf5b80282fffe9be602dcb2bfaefd270ab3029801a0760302008905b50006060106040103000303050500070cb60103030200080cae01228ebaab8a9b07d8aaa1c2872bf2bbc7fdcf11bcabbeb5bb12f7a5a4febf2584adf89ca31cdba6c1f1f302a596b8a9df21cda790abcd07979786e3b92bb1a8ad9f8110fb98a3d6ed12b6928a9ff124c39addbdd51c9a93a793a501e4839dcb9120cb80daeeb10694f0d1a69d2aaf81f7e1e50ff8f1ee99d111b3ebd4e2d523c0f4a880b91b97ecf1d68961dce88df52089edc08fe305d3ddb6c7cf29edeedd83970fb7ded3bb8310f2d8ba848722ffe18da1eb1ad6d9d6f7bb20c9cdafa71fc8daa5b1950592ca9be98129acdbc2a4c90ef6cbb8dcb501dbc3b3f8ab13e8cc87968f06cdc482b2852715ad03dc028501ef000d0a9f01820303070007ddb8e507c3808709cecba50308c68f1ce5030300890aa3dfe1088ea6cb09e7d8910307c48f1bca2d0006100107e5978f010391af1b83030300890e000809e3010bddb59dfb07cfe386c70c88d8e1bf07fb86ca8b0b85dee708d1cdd19336a9a2ab08fcf194d706f68888fd02e8b5f1c907a1abccc10393d9b58d07f7f2d3c903eaa0bc9508a396978d0495c3ffd909fbc7e8e105edf5d1ad0aa6ebaca506999994f10afdb2b3ad06efe09bf90ba8d5f6f1079b83dfbd05949ad3e30186c8bcaf05bfbe97a701b1ebfff30696859eaf0288b386fb06c1a8e1f302b3d6cabf2cedbee508f3b5b191589182a9099ed8f4d50797efe8fb038a9dd1c70183b4c5ed27039b9d1ae20302008901c90018089f0113ae9aa5f6b72fb28afd9e9367b9ecabedcb0183bddd8395a7639faca6b79b7fa39cfddef70af99a9b89d726fd8af2b1b356cfec96948b72d3dcedbbe701aadbbe9c8b9f1aadcae28ea301a6c0fe96d4ef16938adcd7f34e9aec8ba7ab6a9edce2cf872287e385d0c93e8bd3dcf8a57693b58bc7dd019297a5e2efb971f8f58691ad018dfce5ddb98919d2e2fae3e935d6d3d28bc565a9b4f5ee9d0181ada5cd95f90d83a2eac0d9298793c1e8b508e8e2e58aa924ecd3bcb2855cf4b4eb81bd78f8a5c2a9993fbaf4c584ed5bbee59cacc90193c6c6cafc810398d390ff85018fac86c5c5d101abaff79cedad3785f4ba988d5389e591bfe90182dcc6b5a2c1019ee0b78cca9d2ab6b4a9f4fd46baa5819cd9269bf4a4becd429fe4fbe6a97aa7c6aab5e10196abb781ddbd4e94bda4deff6a98adfc86db01a2a08faad69311f29bf0d997019e85cfa59fe30dd7dbeba2e745dfbd99f29f61e3adf199fb0191b68f94fcd301889bdaffd7398ffd89cf8f5593ede0f6eb34f5bd8498df50f9addbc0bb0189818f8a8ff301a584ffe1b7cf5cee8684b99178f1f6dbe0ed04c7f3f98bcd20cbe4d0b3a92db3f3d59d1cb1a4cafcf954b985f9ccb170bcf6d0f48d28a5fcf3f5cf44a9edcb9dab7cb1cef9ece30198b5bfd194bf509ec5f496816ca2b6cbbddd248bbceebf9f4f0cc5038a01f003f2000803f60144cf9fa299ef4bd4df9deffb59dfdf959c9360e59f90f29f018480defba0db018b869ef6f6e70199919eeea2ff01a096dee9f98b3cdd9fada7cb43e2dfa8fdd751eddfa0a9ef58f39f9bfffb7c8edf86aeb70183949f8284c301919f9ef9b0db0198a4def586e738e49fb2eeb93fe9dfaec4c54df4dfa5f0dd54fa9fa1c6e97895df8bf5a57f9b9f87cbb1018da69efef7c90194abdefacdd530f29fbdfc9537f7dfb9d2a14682dfb0feb94d889facd4c570a3df97838177a99f92d98d0185b49f8a85a5018cb9df85dbb1218e9fd497cd2893dfcfedd9369edfc799f13da49fc2effd60bfdfad9eb967c59fa8f4c575d09fa0a0dd7cd5df9bf6e9199c9fdfa5a920a1dfdafbb52eacdfd2a7cd35b29fcdfdd958cddfb8ac955fd39fb482a16dde9fabaeb974e3dfa784c515a39fe4ec971ca8dfe0c2a32ab3dfd7eebb31b99fd3c4c754d4dfbdf3835bda9fb9c98f69e59fb0f5a770eadfaccbb30db19feff9f314b6dfebcfff22c1dfe2fc9729c79fded2a34ce2dfc980df53e89fc4d6eb61f39fbc838368f8dfb7d98f09b89ff5c0e110bddff196ed1ec8dfe8c38525ce9fe4999148e9dfcec7cd4fef9fca9dd95dfa9fc1c9f164ffdfbd9ffd05bf9ffb87cf0cc4dff6dddb1acfdfee89f321d59fe9dfff01889b9fa7ceb9018fa0dfa3a4c52fe09fe18c974f09ce02e001e50302008903030603f50010010105040103030503001a0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_79_closed (hcut01 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNinePacked7V6component_79Block76 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,6,true),(7,2,false),(11,1,false),(37,1,false)] 53 5 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,false),(37,1,false),(59,1,false)] 61 4 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,false),(37,1,false),(61,1,false)] 63 4 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,false),(37,1,false),(67,1,false)] 69 4 (10^21)) → rawFangClosedBelow [(3,6,true),(7,1,false),(11,1,false),(37,1,false)] 43 5 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankNinePacked7V6component_79_closed hcut01 hcut02 hcut03 hcut04)
