import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
  private theorem rankNinePacked7V6component_35Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 1487 0x21befdd7c1359fdad9dd0ca8eeade52089cbb08132b4f68add4695d38cf91d9ee6e18130ffc3e39d03e8c0c0e517c99dc3813f8ad7c7b902b38e99a514deb8f48128bf95f69d5080cffad513a986ccc11d99b58dcf30fa928feb0883a5e3f31be482e68f2e8fadc0eb41f08ac38718f99e978f2cd9fb99ab4ffb9ea7a313a3d4f98f3ae58efdc74ec5ebffe310b8f0aa8f2499cdacab4bdb87b0e30f83be82cf14cea3f9eb28af80fc874ff0bb80bf1398f1d2ab25c49cad8739a4f9afa310ae8d83ab248eea85c747b08d93bf0ad8c3e5ab3299fde9e345fadaebff07eddf96ab1bcebc98c7438ff69cff06b8aceeeb10a8dbaff92489b8b2954bcaf2b6cd0ef3a988b9219ed3e39534ffb0e5b10c88c4b9b91fe9a1bbd5438ac4c9cd06b2fb9bb92df4b59ff141d592a28d03c896ccb917a8f3ced53eeaadd38d0292e4a4f90c8392e6871fe3efe8a347a5a9ecdb0acde0bec71cf98b99a330d9e89bbf07e2fbefc71bc3d8f1e325b487b2f13994e4b58d109df8899523fed58bb12def83ccbf41cfe0cedb4bc08f8fe94f56810dbf03900006038d010700509fc8cb08d9f581bf05c9baf3a704819dec9b05e9ff88df04a1e281d30191a7f3bb099afdacaf06cbcbc9870583aec1fb01f2f4b3e32ad7acd70293b8c99b4b9bc28f078cd3f3f705c4b6eceb04e0a8a9a503988ba29907d194810891a6ccf52895a9b908b1eae2ad05a1b0d49503d993cd890189e1e9e10993b7a2d50682fd94bd04bae08db106a3c1a9f504dba4a2e901caea94d102cd8dc503aec7aad901e6aaa3cd08a7e2d5b506dfc5cea908c8a6eaed078089e3e103efcfd5c902a7b2cebd09a9f3ab9507e1d6a48904d19c95f10388ff8ee504f1e0aba903a9c3a49d1989968508a2decef907bed08bb305f6b384a702e5f8f68f019ddbef830386bd8bc701bea084bb07ffd8b6a306b7bbaf9703e889cbef029fecc4e308e1a4f6cb079987efbf0981e98c8307b9cc84f704a991f6df02e0f4efd301fce6ac8d34c9a58106f681d6e905ade4cfdd0796c5eca105cea8e59502bdeed6fd75d1cff111c38cab089b98c59f058adeb78703c2c1affb02deb2ecb5019695e5a93287a1e34f33b50ac60387000c520102cf8c81fa9104cb86f8aca11d96cbb08f029991c1e29f059389f3adb701c3d7d2e48b02e194bce3b503df91f7fcbd04fccee1fbe705db8ceeaecd05facc9d94ef0b31cb0ab70302008903034c000604f301040301040400065001059baf8f8aff03e38edaaaef02c1f2ac96e10189d1f7b6d10590b3bbf6b903aa8af9fea502b6f6d9829b01dae6bed29367d29dd68922c689f2830bc283a6810b2ec60aa90302008948000804970101d0bf8c9d910cd9ed92caad0affd08ff8e51688fe96a68105f0f988848d10faa78eb1a90fa08a8bdfe102bcbf82e0fd0eb1ecffd28501cea1f6d3a117e0fe83add90afdb2faaef512d2a6fbb98105eedbf2ba9d0494beefe8d50f9decf695f108ec87b1d6bf13f5b5b883db129b98b5b29305b7cdacb3af0d8cc1adbdbb28f6a4bed716bbd2b1998f09d887a89aab15cdb5a58bb308e9ea9c8ccf078fcd99bb871298fb9fe8a30280f691c6af0d8aa497f3cb0bb08795a28316b9b59bcf9f17a397fcc99b0abfccf3cab708e5aff0f8ef13eeddf7a68b03d6d8e984970ee086efb1b30d85e9ecdfeb229ee3e1870c97cce0d28f17a0fae6ffab15c6dde4ade308e392dbaeff10b886dcb98b03d4bbd3baa701fa9ed0e8df0d83ccd795fb06d1e792d6c911db959983e51080f896b29d039dad8db3b90af2a18ebdc515fbcf94eae114a1b292999907bde7899ab513b395868bbd06cfc9fd8cd904f5acfabb910ffedb80e8ad17d3cf81f2b90af083f8f3d50995e6f6a28d149f94fccfa90dedafb88ff70189e4af9193179cc0bbebcb0ab8f5b2ece7128de9b3f6f305aa9eaaf88f03d081a8a6c70ed9afaed3e308a7c9ea94b113b0f7f0c1cd11d6daedf08504f38fe4f1a116aea3afddef09cad8a6df8b0398f2e29fd94f3fff0cb10302008904030703e4000806010301001706010401000a06010105008104002b0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block0 (.nil))
      13 1580 0x30348cbcddf01fcb991bb01f99fd8f34298dccf01efd3af9b38ccb2f735b2faaf01e9a0be8b018ddcfff902c1cac3d502beb18b8d0187aa8ee902b4e4e1b57ddde5917ac4acc902aeb1f0a50297ffe4ad60f8e8895ddfafc10291ccf39d549385e9028880c9c50284e790fd4de094d902dd9196c701a68a9aa301a2f0e1db02d6dea5b70199a4b88302cd91fbdf02c9f8c3970192f1c6f337ae88e101eb9bccbd01e88293f530fb97d102c0ac99bf0189a59d9b2de1df892743810b9d0302008901c1000601dc0103918c9f9f16b4e79fa30fcdd59fab0c9a8c9faf0ac0a7dfb1078cdedfb525ccdfbd13c9a7dfc102c7badfd515eb95dfd90f8483dfe10bd0badfe509f6d69fe706c38d9feb16b39f9ff312ffd69ff711a5f1dff90df2a8dffd0c98c49fff13518f0cad030200891ef3b6b1cd1be2ded29915c1af93b112b0d7b3fd22e8e8f4a31fd89194ef19b6e1d68716a689f6d306d2d399cf03c1fbba9b21a1c6dbb31e90eefbff0ac885dca507b7adfcf10195febe892286a1bed50ebdb89efb0bace0bfc71be4f1ffed130c85a235ef01cc000603e5010807b7010303010304000a09850105cd92c11fe79fa50da6e4cb0acd8ab71ab3eafd053fe70b970303008904c2ac87848d0494c5e2a0d903b8f998d9f1038b92f3f6bd11b293d5e305a9a78ad0af04cddac189c7049ff49ca69302baf4e4b58f028d8ebfd1db01b1c1f68af30183dbd1a7bf03cfd68ce4e503a1efe881b102c6a39ebac90298bcf9d79504e4b7b594bb04b6d190b18701bcf0b090ad132fab09d10193000605d9010492cdf9ad20bbbbf98114bee1b8a930e7cfb7fd359788b6a10cf1bff5f574e5b59d1d9dd3b4f12bb28ab4db038cc1f4af3bde9df3d713b8d5b3ab17e88eb1cf3490fcb1a32894a1f0cb44bd8ff09f35a2ccebb70cfd84ab8b0180a9eab31da997ea8721d8d0e8ab3e81bee7ff3284e4a7a709df9be6fb17f3d2e6e5349cc0e6b9289fe6a5e144c8d4a5b504a9d6e3d920d2c4e3ad14d5eaa2d530fed8a2a93f938fa29316edc6e1e70af0eca18f2799daa0e335ae91a0cd0d88c8e0a11b9cffe08b274d9e0ca70302008916a3d1db930cb9d7c7c71ce6de80af12fce3ece30e87e6e2fd049deccfb114caf388990ae0f8f4cd21d18bd2d117e791bf8504939d97ed1eaa9de4a119b5a0dabb0fcba6c6ef1ff8acffd7168eb2ec8b1199b5e2a507afbbced902babec4f3130bbbca35d20302008902b4000805b0010401000703d20122d1bfe7e105d1f49cdd11d9caede53ae0ed89f135f0cee0fd18f18395f924f8d9e78107f98e9bfd16a7feeca53fafa188b105b089f2a92eb7ac8eb529c78de5c10cc7c29abd18cf98ebc541d6bb87d13396d5a28f169789d78b229ee0a893059f94dd8f2ef6b49b29b698d0a735bdefa1af18bea3d6ab26ed94a6d309edc8dbcf15f59facd73efcc1c8e33a8ca39fef1d8cd7d4eb2994aea5f30c94e2daef0e9a92afdb37a1b4cbe743a98b9cef26a9bfd1eb21b9a1a8f704b9d5ddf310c1acaefb39c8cecb8701f0d1b49f2af7f3d0ab36ffcaa1b319fffed6af158fe0adbb3e9782c9c70497ebb3bf2d9f8dcfcb1edfa7ea8901dfdc9f850de7b2f08d36eed58c9931feb6e3a514feeb98a12186c1e9a90486f69ea512b5e6eecd3bbd898ad901bdf1f4d12ac59490dd25d4f5e7e908d5aa9ce514dd80eded3de4a389f92fa4bda4b712a4f1d9b31eacc8aabb01acfcdfb742c3cc9dd325c480d2cf31cbd7a3d714cc8bd8d3068ca5f3912f93c88f9d3b9b9ee0a51e9bd395a10fdbedafdf38e38fcbeb2aa3a9e6a94f68960ebb038f000601ff01070002d9d692d102bbabfbb5698ed3e703398d0aea03030089030303031efeb6c316b6c7c1020aa1b533f9030400892f000608010303000004000501ca01d1e08a870286b1e18302efd58efb158d85f7029ca5b8e302d0f78fdf2b80ddd75fd2b4d302c1c8909102f699e78d50a3b5850184f58c81038c8dbeed31c5b5e9019ae8e3e101cfbabadd0191febca501c6d093a102aff3c19902e4c5989501dcc3eb81029195c1fd02fab8eff51ff0e6f10281e6c2af02b6b899ab10c1e7a34593be9f02ccabf18b0380fdc8875b8795ff018fd8ecfb02f1cec8b91786bfb50180a9edad01b4fbc4a907d7bfe73ca996e3029e9ef2a12736c70ada03020089030301c100080801010500810400170101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block2 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block1 (.nil))
      15 2201 0x1da8eacb0cc8add71de7c19904988f9d15b7a2df0552830bfa030300894d95a9c3319ce5af01e9e2c18701cde9fcf3428fa88f2696e3fb01dedcbfd301c2e3fbbf3ccca7b520d3e3a101d999bef901bda0fae531c6a68115cde1ed01ce93bdc501b29af9b11bbaa39901eff8c38501b887badd019c8ef6c910b4a1e501e4f2c1d101ad81b9a9019188f5950af1a18b01dfafc0f701a7beb8cf018bc5f4bb01f0a283d701d4a9bfc3019cb8b79b0180bff38701eadf82fd01cee6bee90196f5b6c17afcf2ad01e59c82a301c9a3be8f438bea85273cee0aa601d8000604b10134b284e78f28a2ce8cab1083e0d6e303f4a9fbff03b4f1b68b33b393dba71b94a6a5df0f84efcafb08fd949dc938fbb6c2e520dcc98d9d14cd92b2b9148dd9ecc507fea391e12bed8edc991fddd881b52aaee58abd1e9faeafd90680c0fa9135fee39fad35bfaad9b929aff3fed5119186c98d0581cfeea93b87cdc0f72ef896e69316d9a9b0cb0ac9f2d5e70a8aba8ff33a88dcb58f21e9eeffc715dab8a4e30fd2dcf7b103c3a69ccd27b291e7851ba2db8ca1159affdeef098bc9848b0383edd6d92763a60d930302008912cfaccab10d83afb3ed01ebb586e520a0b2d0a10bb9f6d4ff05edf9bebb1ed6f9f1b3198afcdaef219085ca9b1bc488b3d710ac8e86cf0ae090f08b19facfd4e914aed2bea50996d8919d03cadafad912e599dfb70d999cc8f31cb3dbadd1130ededb39aa02b1000c06d2010695b8dcd5ef0acea8eeea8b07addeffd4c30be6cf91e8df09deabc5d1eb0284f1c4a8870af6d1e8d0bf039d97e7a6db05b9cff0b0e909f2c082c58506d1f693afbd0b8ae6a5c3d90982c2d9ace501a988d883810a9ae8fcabb902c1aefb81d50481fe97e6dd08baeea9faf9059aa4bae5b109d394ccf9cd07caf180e2d90c83e192f6f508e397a3e1ad0189dda2b7c903a695abc1d707df85bdd5f304bebbcec0ab08f7abe0d4c706ef8894bdd30ba7f8a6d1ef0887aeb7bca72df4b692c302caacbf9cd107839cd1b0ed03e2d2e29ba5089bc2f4afc10ab7fafdb9cf02dec0fc8feb04faf98599f92732a309ad01ee000609b701018ba0e4baa330daaaa6b711efd4bedf4dcbb8eaf34bd1f1c7d70187add5f3eb68c3808c930dfcc5f8a762d6aaa2bf088ff08ed37fc7b8e6fb2580fed38f2387b7aff35ee39bdc873ff8c5f4af7bd4aaa0c34eb18d96cd018a8cf1c2e16ba29bdb8910dbe1c79d0ee29aa4814abdfed0952bd3a8e8bd67af8d94d125e6d2fee961c2b7aafd42d7e1c3a57eb3c5efb97cb9fecc9d21f3c4b8b10388eed0d93ee4d2fced6af3fd8fa110adc2fbb50187e58bd3dd2d9ed1bff12ba58a9cd56780eec8e9489698e1910183f1fd8da542a9c2f7bd7e85a7a3d15f9ad1bbf904d497a88d02dad084f13eb6b4b1851fcbdec9ad5ba7c2f5c12e84a5ebcb69e08a97df4af5b4b0870186d198dc9b0184d7d1b8ff2a9197a5930ba6c1bdbb4782a5e9cf05b9ebd3e74195cffffb22aafa98a35e86dec4b75c8d97a19b01c6dd8daf78fea5e5d71eb7ebd1eb0187b6ed87f52cf0b2f4890e85dd8cb149e1c1b8c547e7fa95a90183c3dec1bd64d988d9e50a92cec5f97391cffc8318cb95e897019082dec0bf35bca4acd3089987a2dd43f4ebcef116d1cec4fb4f43e10aee030200890fb0a7aca52ec18bf0f534dffd82fb1bf1a4d7cb2ecadd86c30fc0aed0a71bfaf5ed990fc3c9d7c11bfe90f4b32ed4ae9c910fc6e4dedb0b0c96cb348d03db000777010706830101fc01ec0082088fce91fd158bc2a9892f83aad7a101abc4e2ad07e9beedf314e5b384ff2edd9bb3970185b5bea3079da0a5df149994bceb2e90fceb833996f68f06f79181d513f38598e12deaedc6f91387d28506d181ddcb13ccf5f4d71a8af0809d130984af2cf169000e06be0101c794c5014c9f0bd00304008903030f000601f801040303030685eff4c710c4cbadb705ef8bef9910ade7a88914e09ebdb105c1c3e4bd14c9bab8830ebd9694bb06ede8e88102a4cdcdab61c4c4b90b3efe0ac80302008926b3e698e101e984b4f119e78bddbf2d9be6e9cf2eab9183e74dd6e6fb21deb6c8c50fb985d6cd30c9e5b89722ede0e2dd1ea4b4c69f0b0ba8dd32d87f000a059c0113e8e3c39906bcf7cdb51797a7b4ed09ebbbbf890395c5c497219be1a1b306c489b5eb24caa593870da19199932ba7acf6af10cfd58ae703a3e9958327fffaed911ad48ef7ad2baebedee51e82d2e98117acdcee8f0a80f0f8ab03aafafdb9130195b510a3030200890403076c000504aa01479ca7d1139991851785f4f14ef5efa922cca0b55abc9aed5ea8fed92aa5e88d459fa381119c8cb51588f0a14cf8ead920cf9be558bf969d5cabfa8928a8e3bd0ea79897469792cf4a83f6bb1680dfef55caa1ff21c78bb325b3ef9f5da3e9d70caa93c7449a8dff4886f1eb1483db9f53cd9daf1fca86e323b6eacf5ba6e58708b08aa740a084df448ce8cb1089d1ff4fd3948f1bcffdc31fbce1af57acdbe706b385d73ea3808f428fe3fb0e8ccdaf4dd68fbf19d2f8f31dbfdcdf55afd7973bae8bf107aaf5a50b97d9914387d3c916de84d54ecdff8d52bae2f91eb7ccad39b187a105adf0d5099ad4c1418acef914e180854cd0fabd50bddea91cbac7dd02b8fcb73aa8f6ef3e95dadb0a92c48f49dc869f15d8efd319c5d3bf51b5cdf737b482d103b0ec85079dcff13f8dcaa9258bff835cfbf9bb42faae954f018ef80ffe030202c400061a0115c6d3d113d8edad12e1fa9b03018a850fed1200061101070001f4dbed0145a70bb00303008903030303070000000303030305da8dd3e10286a1c7dd0d95becfd509c1d2c3d107d7dcbdcf0483f0b1cb0f938db9c30bbfa1adbf0bd2fa91ab07ff8e85a757b5ed9f0fbabf819b0dd0c8fb9909fcdcef9502d584d78d11b88deb890fce97e5870bfaabd9830a90b5d3811339a10aab0302008918fdbfcaa72ce1b09f97228984b1b935ecf586a91bc3a195d134a08dffdd24cee5fce32ec0dea79b1eefb6a4a10aa5928c8b28e1aeced90b0aa4f731cb0302008901c3001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block3 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block2 (.nil))
      9 1794 0x1e8d9b10162ba0caf030300890d000801810104d4a1dd03e9aee90293c98101a8d68d208b9e931fa0ab9f1dcac5b71cdfd2c318c993ff17dea18b1688bba3159dc8af348090b533959dc131bfb7d930d4c4e5118789eb109c96f72efedefd133cac09d751000606a4012fdac4a721b48da34cb1cc8d47cfb9e117efe8cb050eced635f6030300891e000809e6010701000502ee010c8388a719b3e8a316f4b68d11f5d1e10fb69fcb055bf60ca70303008901a9f1e8df48e7d1bb18a2c5e90344990acd03030089030332a8e2cebb2bbe8de0871de8e4839f16fe8f94eb2dc380ece726d8abfeb3198382a1cb1298adb3970ee382fbfd07f8ae8dc932fd9eb0e12c92c9c2ad09fda19aa90392ccabf52e97bccf8d27ace7e0d931ddd78132a1a2e8cd24cbf98be51de1a49db134a695f5ad2dbbc186f91fe697aa9118fbc2bbdd15c69884c30edbc3968f018699b9a732f5decaf310e0b6a2ef09f5e1b4bb34fad1d7d32e8ffce99f2adad2b28523effdc3d1169ad3e6e90faffef8b50bfad4c19b058fffd2e701dad59bcd276fa30dc50302008904808ca1850c80a7cbf11c80dea1c92480f9ccb504808cc1eb0c80a7ecd71c80dec2af2480f9ed9b04808d83b70c80a8aea31c80df83fb2480faaee704808da49d0c80a8cf891c80dfa4e12480facfcd04808dc5830c80a8efef1080b6c5a51310c2a03b8402e5000c0a85010483d084d703b99d9e9b02a4b7d1a301da84eae7039d8ceebb02d2da87ff01bdf4bb8773c1d4cb01d086c2830185d3dbc704a7f492cf03ddc1ac9369c3abe71f90c5ab03c1b0fcb302f6fe95f736a1e0d904a2f4fe9d038e8fb1a502c3dccae90486e4cebd03bcb1e88102a7cc9b8901dd99b4cd02b9dea28501efabbbc95ac5eed11093889501d39b8be90188e8a5ad04ab88dcb503e0d5f5f90289d1a0dd01bf9ebaa12ab8eda904978c8aed01a38e8ac158dba48503fafbdb8d03b0c8f4d1048d8de28903c2dafbcd02adf5aed501e3c2c89903a6cacbed02dc97e5b101c7b298b97cffb1fd02f3a980df02a8f69aa3019490cdab49dde6ef028ce5eac301c2b384872dcdb78f049aa0d4d33fdfbe8b04acb2dbcf0397cd8ed702cd9aa89b0490a2abef03c5efc5b302b189f8bb01e6d791ff03dd80e0e10392cdfaa501fde8adad01b3b5c6f102f6bdcac502ac8ae4890197a597914cf2b0d502c39bffb701f8e998fb6483cc8319d0e5c7028ffab4a901c5c7cded03bbf19ccf4f38ab09d10302008903034bdde1ecdf0ae7d1988316dcf0eecb63c8a199ef3abccff2a30187a8809dc705bbdef48f52a78f9fb317faabfdab64e5dca8cf70dafbff972fe4ebaabb06d99a82ef53c4caae935fb9ea84db1ec3d9afff44f9b1c5d10483a0f0f50ff8c0c7bd5ce3f0f2e133d89fcb950180c3cff6b9018cb8efcd814bc2def8a51195fbd69d5e81ac81c169f6cbd8892980bb83ad018dd6aadbe14ce09a878558d5b9ddcd17dfa988f137b0d0f7b501849c81a2d902afdff9a14f9b90a4c5268fbefcf972faefa89d7ef08efee53df9feaa8903cd9b888150b8cbb3a55cadeb89ed1bb7dab59101808dca8dc53f97b9b8e94b8cd98fb10a96c8bad530cca0d0a77db7d0fbcb0189acf0d29348b6dffdb71fab8ed5eb6c96bf818f788bded7d73795ce82fb018acaabe0f349d49b8c9755c9bae2df14d3aa8e8379a999e6b738b38991db44a8a8e8a303b29893c729e7f0a99976d3a0d4bd0182c8c0ab8541d2afd6a918c6deaedd65b28eda8171a7aeb0c930b19ddbed56e6f5f1bf15f0e59ce321e684f3ab6ed1b59ecf07a5ccb4a15490fcdfc57ac6d4f5974f4bf70b98030200890de2ebe58915deaea6992adaa7db9732d5ea9ca706cfd18dff2cc9e2d7b323c78d848d27c4eea4d51ec298d1af2fc0b0e5e522bff9f1f70b0dd2c735d406e100067901067701030302a401f5008234e9afecc11bd5b295bd248190f3b50aed939cb138f6eebcef1fe2f0e5eb288ecfc3e30efad1ecdf06be91d1cb27fdee86c730a9cce4bf1795cf8dbb0acbd0a1f92c8bacd6f534b78bb4ed1ba38ddde90ed98ef2a73098eba7a323ceecbbe1130a8fea2e9b6d0008029f01030310b8a1bef104d4ee88d5078ec5adc70304d7c81fb8030300890000030301e101d9008201bdcbdda4b301d9e3a9f3df029292c392b702aeaa8fe1e303bba08eeebf03d7b7dbbdeb048fe6f4dcc304abfec1abef04ba8aa7d3c504d6a1f4a2f1058ed18dc1c905aae8da90f506b7ded99dd106d3f6a5ecfd078ca5bf8bd507a8bd8bdb8101c4fbb4b1e901e1938181950299c29a9fed02b5d9e6ef9903c2cfe5fbf503dee7b2cba1049796cbe9f904b3ae98b9a504c1b9fee0fb04ddd1cbb0a7059680e4ceff05b298b19eab06bf8eb0ab8706dba5fcfab30793d596998b07afece2e8b707bdf8c9908d07da9095dfb90892bfaefe9108aed6fbcdbd08bce2e1f59308d8faaec4bf08e78694ec952702b9eaec0281aa03020089029b000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block4 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block3 (.nil))
      9 3085 0x2b4b9ef04f5f38b01d1fbd9035acf0cc80303008900001ad4e48303eebcf71eecaedf088687d320f8948d0a91ed81258fdee90ea9b7dd2dbef4a116d8cd9531d6befd1af097f133e2a4ab1cfbfd9f37f9ef872193c7fb3a85d4b5239fada93c91b9e3134dd70ae9680006038c0102e0f78bcf03b293ea9304d4cda79b05a5ea85df05ceb8b581069fd593c507c28ed0cd0893abaf910ba9bb87e50bfad7e6a90d9d91a3b10deeae81f50e96fcb1970ee8998fdb108ad2cce310dbefaba71184bddac911d5dab98d11fea8e8af137ee00de964000511d101a181fcdd1bcb8ea0e9129fa6e9810dc9b38d8d1d9ef6cf9318c982f39f0f9d9bbbb70ac7a7dfc3179adff3ff12c4ec988b099984e0a304c39184af1498d4c6b50fc2e0eac10696f9b2d901c185d6e51196c998eb0cc0d5bcf71c9698fefd1312e8a03ca164000c06a9017ab9c8c36097dcaf2bd4848711b297f343c39b8f29a1aefb01aa97f6d3018ff68abf0182e594b568c3a8a133ffcff919dde3e54beee78131ccfaed01b2c3c2c50198a1d6b10193bcac99799ac08544d6e7dd2ab4fbc95cc5fee542a492d10de0baa901a8f8ee95019be7f88b0181c68bf74d82b3cf32e0c7bb64f1cad74acfdec3168c869b01b1a4ba8701a493c3fd0189f1d7e955adffc13b8c93ad2dfb9da313d9b18f06c8bb8527409609eb01ad000606cf0128f5f2b3eb27f3e996f725efd6dd8f24edcdc09b1fe39fafd71ee19692e31cdd83d8fb1bdafabc8704c2d1edcd03c0c8d0d901bcb696f13aacf9fd28dec6e9b927dcbdccc525d8ab92dd24d6a1f5e916b9a0e19115b797c49d13b3858ab512b0fbedc10da6cddcfd0ca4c4c0890aa0b286a1099ea8e9ad1fb4c89af31eb2befdff1caeacc4971baca3a7a316a1f596df159febf9eb139bd9c0831299d0a38f28afefd4d527ade6b7e125a9d3fdf924a7cae1850d8fa292cb0c8d98f5d722a3b8a79d2756bf0bb5030200890e8793c0c1338af6d8d11bbee0cddf08c386f5ef08899eea8736adfae89b15c0ebf7a52882ddc3ad0795ced2b7158783ebbd19d7c09ebf0b0fc5b636e20288000f0de201e901fb008225ebae9cb902b5a595d530f0c7a08d0dbabe99a936b393e1f712fd8adb9306e4d2d9cb1e82a3dee71cef84e0f3348cd5e68f27f49de4c704be94dde32db6eaa6b10a80e19fcd38bc83aa851585faa3a103aaf5dfef1ac8c6e58b08edc2a1d9130bc4832f96030200896e00070ceb018cd9898d02e79aebd9029c9eb0f101f6e093bd04b9c984e304948ae7af03c98eacc703a3d08f9301e898fc8f01c2dadedb77dea3f352a086bf039588f7e502efcadab102a4ce9fc901ff90829504c1f8f3bb049cbad68701b493c7ad1305aaf8208b6200080ec201029fd9bfe1e751a4c6afcb1faf93cb9301bbeeda98f754d49dbfe901f193e48dcd01bf9eb1a99502dbddf7f6f929be98fbed01c5fddfc9d1019488ace59902b0c7f3b2fd01c9adb6d9ef02e5ecfda7d302b3f7cac39b65c2d190ff02e99cd4b7f1019ae7db85d533cd9eacc71302e5bce90286d574000e0fbb01108fb2d112d8fdd505afe69b069dd4c714b4daad0565c20cbf030300896aec9df90186bdf0fd01bde1978501d9b2ea890187c99f9d01a39af2a101dabe98a91a8e81ad0195f7dfef01b1c9b2f30ceaeefb28bcc1ff01b2d4e19301cea6b49729c7f09f4599c3a3108cf9db2bdeccdf6381f2e77ed3c5eb2ce9faff48bbce837fdef48b019bb0c78f3b98bbd156ea8ed5018e8db4dd01a9df87e157f5bcf573c78ff901aaeab68101c6bc898566a3fdc70181f5d0cb01b998f6d301d4eac9d774d2be990190a4919d308c85df274ba80ae201d1000605c4011f9086929d179fb1e1b107be88ffd936cdef8eed0f9ac99ad107a9f4e9e52ec986c88d26d8b297a122e087feeb1aefb3cdff0b8e8aeca7039db6bbbb12eacb879f0af9f6d6b3329988b4db2aa8b483ef2a808bd887228fb7a79b12ae8ec5c30abdba94d71a8acee0bb1299faafcf02b8d1cdf731c8b7dd8b2dd08dc4d525dfb993e915fe90b2910e8dbc81a51ddad0cd8915e9fc9c9d0688d3bac53598b9c9d931a08fb1a329afbb80b719ce929edf11ddbdedf30de593d5bd05f4bfa4d101fc958c9b277af10de0030200891cc8b09aa3088ae8ba970390d3d9ff12d486d9f308b5a2e9ed17f8d5e9e112fec189c922c1f489bd049082e98113d3b5e8f50ed9a188dd1e9cd488d113fdf098cb23c1a398bf1ec78eb8a70a89c6d89b23ebddc8950fae95e889058fb1f88313129ef33bf902b1000c0ba50104a3e4bee101d9b3c3bd6ad695f502c6a9e3d102c4c2d69d04a096a3f903b1b8f6b16787fb8d03ac83ce9561d2d2f10498f9eea901cec8f38501cce1e5d103a8b5b3ad02b9d885e50495abd3c102f09395ef25e29acb03dd89b6830192d8badf0190f1adab02ecc4fb8701fde7cdbf03d9bb9b9b01f8b2a5a303d485f2ff02e5a8c5b71af7ca931990bcdf01f4e48abb018686dcf302e1daaacf08f0c48b01e4c491e775e6e49f02d1bab1fb02cfd3a4c705a2a9a303bcc9c4db7298c9b703b7949cbf6ce3a19b04a48abcd301d9d9c1af01d7f2b3fb03b3c681d702c4e8d48f04a0bca1eb02fba3e49930f2e8f503e89a84ad019de98989019c81fbd502f7d5c9b10288f89be903e4cbe9c50283c2f3cd03df96c1a902f0b993e1268898bd24a18b8901fff4d8e5019197ab9d02eceaf8f901c7d2bba703a3a6898302b4c8dbbb04909ca997048eb59be301c484a0bf55a6f2f702b0fac0d3018be2838102e7b5d0dd01f8d8a39503d4abf0f102af93b39f048ae780fb02e5cec3a94f3e9c09e403020089030362cfefe2990aa9accd956cdecae38d14b887ce890180fc80e4f528d5bdcff101c9c9c5e932e498d0e5349390caad65addfd5a93ea1ebcba16fbcbad69d52bfa1cd890183d9f0d8855ccdfccdfd04a7b9b8f961d5aa8eb709aee6f9b36be4858fab13bdc1faa7018081bb919327daf7fc8f4f83f28731e9d2fd833398caf6cb64b39a81c73da7a5f7bf6ec1f582bb51c4dbf9a70182dfab84a35bd3b6fa9b03acf3e5975fe09ee6f307b9dbd1ef69eef9e7e711c8b6d2e37e8cafe9cf25e5ecd4cb01889b8aeac32ff4c7d5bf31a3bfcf8762be8eda833bb29acffb6ccce9daf74fcfd0d1e30180ea9fdcdf59deabd2d701b7e8bdd35ee5d9939106bf95fe8d68f4b4948510cdf0ff817d91ea95ed24eba780e90187a0c596e12efa8281dd30a8f9fba561c3c986a13ab7d4fc996bd2a487954ed58afe817fefda88fd58e3e5fef53da2e9f15deb93bfaf05c4d0aaab67f9eec0a30fd3abab9f7c97a4c28b23f0e1ad870186a5ffc2ff2dffbcadfb01ec9ae3b93386e9eeb50bfaf5e4ad3d95c4efa91182a3a4e7429cf2afe31689d0e5a14f53ee0bae0302008920e2b6b2bf0784cbbaaf2fc1f2afa115e487b7910b9785baf91581adb8e519f6c1b7db2987aab3d32dfcbeb2c90fa9bfbbc3058deabec10b0f88ea36be06de000879010502c2010302d501fa008238a4fcb6c72584d881ab3997e9a2f325f7c4edd71ca7b2d38909878e9ded1d9a9fbfb509f9fb8a991efff9988d0bdfd4e2f11ff2e684b90cd2c1cf9d0382afb4cf2ab5e58bb303f59ca0fb2ba8d1f7df21d8bfdd910eb89ba7f504e8898da7130b97892ef76c000803c20103031089909db708a4c79df308f291deeb018dc8dfa70adaf1a1d302f6a8a28f03c3f2e3870bf686a3c30883e1e3e11f98e49d6ce3a595099ef6e5d102d5c2e7fd0b87d6a8b90bd5a0e9b103f0d7e9ed088fe1b0b52b98b0f178e2f1e909aaf6b2a502e1c2b4d10b93d5f58d0be1a0b68503fcd7b6c10ab2f6df08bcc6b79b098a90f89301a5c7f8cf0af2f0bafb038ea7bbb703dbf1fcaf0c8e85bceb089be0fd893797fdc50184e2bebd09b6f5fef905c4d1bf970df6e4ffd30a84c0bff1270596911ff601c5000601f501030303fec899f3e555feaa939902d0f3dcd28107f4b2fef1b508c1d3f48eb905998a84aded0793ffb6ecd503ebb5c78c89029790cf9be307bacff1bb9769bc91f9ff068cfbb499b306da9ca9b6b703b1d2b9d5eb05acc7ec94d30283fdfcb4870794aacbebdf03ebe0dc8b9305e6d68ec9fb02be8c9ee9af038bad9486b308aeecb6a5e701ddd8d6e4cf078197f9848305acf38193dd0284a991b39103ff9ec3f1f956d4d491ad01a3f5c9aeb106c7b4ebcde508c2aa9e8ccd0599e0aeac8103c5bbb6bbdb1cf1c6db8f0297e6f999f707bba69bb9ab05e781a3c98502beb7b3e8b96a92bbf8932702dacb9b0285a60302008901f3000f0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block5 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block4 (.nil))
      11 1973 0x1cbc2890681bbc30258f10d9903040089000032c0ddd113a1e48d16c7b385398bfbc108cadddf2b8fa69b2eb4f5930f95fbcf38a5e1fb1986e8b71cacb7af3ef0ffeb0eafe28930f4aac53499f9bd14fafff9269da49706feaad318a0cef1135cbd0baf6400060389010a91c798d509c6acd58108aff7cdd907e4dd8a850fdbc8889b0f90adc4c70df9f8bd9f0daeddf9cb0ab6d9a7a709ebbee3d308d589dcab0889ef98d71080da96ed0fb5bfd3990e9f8acbf10dd3f0889d0591eac6b304c6d082df0cbdbb80f5130196f10ec3030200890d91adb4cf1e859d8f931bec81e49b08def6dedf2399abfc81108ca0f6c50df385cbcd1ee6f5a69107a7b3cae5189ba3a5a9168287fab102f4fcf4f51dafb292970aa2a78cdb08898be1e318fcfbbca70fb6b5f9c920aaa5d48d16e3e091af1316b2e33fa801ce000c07ed0150ada4917e8baff5358ee2bd62eceea101a38ac4952cafeaf90187ec82c11191a9a52880af9755debafb0ce1edc33abff9a77addcf9b0482f5ff5fbf8dc7018d9d99ab7bdfaaa30584d18760c0e8cf018e9ef4b32a83e5a757e1f18b0ee5a3d33cc3afb753b2b5a9018190c18d3893f3d565f1ffb901d6f0ad2fb4fc91018af193d91496babd2b85c0af58e3cc930fe6fedb3dc58abf54b490b10182929c95019981a287274cb20aab01a9000607a5010e998b92c919ecd6b28d0885d3d19513d99ef0d924ecfdeead07b2afedf11ed9c6acf9019ef8acbd1bcfeacc9f27a3b5ebe315bcb38aeb218ffeaaaf0995c4888314e98fa7c703828cc6cf0ed5d7e6930daf909fcb1982dbbf8f079bd8de9712efa3fddb248382fbaf06c8b4faf31defcbb9fb34fdb9bf1ae5efd9a126b9baf8e514d2b897ed20a683b7b108abc9958513ff94b4c9029891d3d10debdcf395289ccf92f70ae28192bb228997d1c304cec9d1871effbbf0e901c4edf0ad1bf5e0908f2766fb0bff0302008907e081fedb2fab9cda8b35fda5d28525c983bdb528faaed6bd22b8f398d91f9895b9e732fde2e7bf2fdd8588cd22c9c0d2ef0bc395c6a50b12c09a39c603020089028c000804ae0104fff6d69d09e2fc8ca90985c0d0c103c4ffdecd64dfa5d305c7e4dbdf04eaa99ff709cdaed68302d1f6ecbf07b4fca2cb06d7c0e6e30196fff4ef08daa5e3f50399e4f28102bca9b699079faeeca504bf8eb3ab09a293e9b706c1f3b0bd1338d608f30302008916e58789832b81ddb1f718e7aff7df2d8486a0d319e8c4af8d2e859ad8811beaed9de93087c3c6dd1fefbefba1348c95a49521f1e7e9fd368ebe92f122f2fca1ab378fd2ca9f24f5a590873991fbb8fb25f6b9c7b53a938ff0a926f7cdfee3130ddd8731c801cc000802d20109aae8930a8ce3bf0abde1950306acfb21db030300891ff0cadd04d7e6cbf1029c80ce997e8dcfad3eb7d59104f6add6a502bac7d8cd019cd4d9e14ddb9aab0585d19bbf02c9eb9de701abf89efb6ca2a4df05a498a5f302e8b2a89b01cabfa9af01a9b0b9c70bbdbadb03a5c0bd830287cdbe9701c7f7c3fb2a84c58f03c487c7b702a694c8cb01d79b899539a88aa903d3ab8cd102b5b88de501f5e293c957ef94dd03f1f2978502d3ff9899028585d8e36792d9f7048195dc9f02e3a2ddb30294a99dfd76b69f9127bcdfdb2702baec14fd030200896bc3f8c7dd02b2c48c9fe92ee19fd08101f5e1b3a88d10aff3949301d7b086ec9f029cbee49cb7019acdadf4c301a2f9b2acff2187fc858b6696d9b5a302ad96ed8daf47e5acf9b5028ee5c0d1c10b82d481d901d282e7d9e502b5c2f1c5eb01b3d1bb9df7029791c589fd1303a9c4df0293fe0302008902ce000a05920103030303000502d401060291010ac1c6ab2ddebfff02e3ffa72680f8fb1ba2a8e505e588b913c4e1e136e1dbb50489d3d927a6cdad3586a6d51fc986a914eab6933887afe70d8cef8f30a9e8e325cb98cd108df8a105afa88b1349820a9451000602b40109a8d1fb9301e2eaa7c76de1c0af07bec0ace30ae6efe2fd03a1888fb102abffa89908fcde94cd0de3abb2d1069dc3df8505a8baf7ed0bf999e4a1018b82dabb07dbe1c6ef06e6d8dfd70db7b7cc8b02c9a0c2a50999ffaed90cc2aee4f31362b50be5030200891aa1a2be852db88a9ed5299c9e999b04b3c989eb059686a2e30f92d8dfc7149181fdf901dcd7b6a106db80d4d314f3bf96f12ca692fcfb0b11d7c438c901a4000a028a010403030307000307000702ec010deba5f117f2d3f11999f5bf05a4c8f714afcdf711faba9301e1c2fd06e599fd14c8fdaf10ecc7fd19ccd4af0b6fd30cf431000602af010400030304000602a90116f8fabd068fea8d418fc0e330a6b0b31788d7eb0285a3af419f9e9138ead5f92ea8fbdb2881c5c925f4b3c30b44b70a8d03020089030306f0a1e295028beeb4e504e8cdb98b049a8bdb028987d7d359a4e6f701b3aec906ead4a7f10692e2efc30286a0fac10cfc83e8eb0b5c9d0bdd0302008928c1a5f1e32abb82be932c95c3c0fd2e8fa08dad3185eafff533bdfedfb134da88cf8f35d6f6f5a736f380e58537d0d3c1d737efef8b9d0b10c9a938a10302008901b5000671010892a8a3e11a8cbfdddd04e3a497d516ddbbd1d1038be291cf1585f9cbcb1cabc3a2c311d6f5bfbf15cdbb8aab0af8eda7a7129eb6fe9f07c9e99b9b10c6f4f89905f2a795950d97f0ec8d02c3a389890bc0aee6876be1838309e8ece08113028dc71487030200890403076b000e0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block6 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block5 (.nil))
      9 2164 0x4ccfdbb05a5c5c701c4a9e911a1e0ed0dc0c58f0555be0dcc1900060ba5013d94d2d369f68bff23a7aed5035bfd0bdb030300890303129a8ef4ff25e8cedddb1ec5f1af9303d4d497ef08ddd9a3bb1cac998c971589bbddcf28d7fbc6ab03ffbebad917cdfea3b510aba0f4ed23f9e0ddc92982e5e9950e91c8d1f106eeeba3a91abdab8c851689fac68d29d8baaee922b5dd80a107c4bfe8fd0ccdc4f4c9209c84dda518f9a7aedd2cc7e797b907efaa8be71bbde9f4c3149b8cc5fb27e9ccaed72cf2d1baa31281b4a2ff0aded6f4b71ead96dd932894b6d1c10da399ba9d0680bc8bd519cefbf4b123b69be8df08c4fed1bb12ac9ec5e92701968a0efb030200891feaecb4c122fcff85bd05a0a9c7b508b2bc98b109fbc5c0ef0d8dd891eb13b1fdb3e316c49084df029df2b9cb05b0858ac70bd4aaacbf0ee6bcfdbb10afc6a5f913c1d8f6f519e5fe98ed1cf890e9e91ec19a92a721d3ace3a3239cb68be11316a3be419d02c9000e0ade0101ab91c1eb01ae83cbdf01b3e7dfc701b6d9e9bb01c5949aff01c886a4f301cdeab8db01d0dcc2cf01f999cda701fc8bd79b0281efeb830284e1f4f702939ca6bb02968eb0af029bf2c497029ee4ce8b37df82853ad18bf940b59fe143a7a9d551e1db9954d3e58d5ab7f8f55daa82e90185e78dc10188d997b5018ebdab9d0191afb591019fe9e6d501a2dbf0c901a8c084b101abb28ea502a1f7a4b902a4e9aead02aacdc29502adbfcc8902bbf9fdcd02beec87c102c4d09ba902c7c2a59d02efffaff502f2f1b9e902f8d5cdd102fbc7d7c5038a828989038cf492fd0392d8a6e50395cab0d901aec4e4d301b1b6eec701b79b82af01ba8d8ca301c8c7bde701cbb9c7db01d19ddbc301d48fe5b701fcccf08f01ffbefa830285a38deb02889597df0296cfc9a30299c1d397029fa5e6ff02a297f0f33b92a4ed3e84aee143e8c2c946daccbd5594fe81588787f55deb9bdd60dda5d102cad4fbcb02cdc785bf02d3ab99a702d69da39b6f97d7957289e18902dc81b7834f56f40ad20302008903032efcc98ad3268090c9a714879fc6cf0b8ae785a352bbf4fec749bfbcbd9b37c6cbbac32eca92f997259ba4a6af1c9eebe5830aa5fae2ab01a9c2a0ff48dad09aa33fde97d8f72de5a6d69f24e8ee94f35abaa6949d51bdedd2f13fc4fcd09936c8c48eed09daa9c8915df186e56384a8c48d5a87f082e150d981aff947dcc8eecd35e3d7ebf52ce79faac97498ada3ed6b9bf4e2c159a383dfe950a6cb9ebd3d96b7e7b13499ffa68522a18ea3ad19a4d5e28160d5e3dba557d9ab99f945e0ba97a13ce481d5f533b593838d2ab8dac1e118bfe9bf890fc3b0fddd56f4bef7814df886b5d53bff95b2fd3382dcf1d168d494f0fb5fd7dcafcf4ddeebacf744e2b2ebcb17f498a4ef0ef7dfe3c3719e97a0eb68a1dedfbf5ef2f08cd755f6b7cbab43fdc6c8d33b818e87a70e92f3c0cb0596baff9f67bcf2bcc75ec0b9fb9b1ff2c9bac516f690f99904fd9ff6c170a08ff59543b1f5aeb93ab5bced8d28bccbeab51fc093a9895591cba8b34c9592e7873a9ca1e4af319fe9a38366f1a1a2ad5df4e8e1811fa6f8a0ab4f75910cae030200892792b0a4f510c9d6c3c534e9c4eeab1ea0eb8cfb34b3a1aaf31898b191970a8af984a936e68983d128d8d0f6e3209dafa2a11db4a4868b0b15868d3ba40302008906d80008048001030314afdae8890b84a2adcd15b59bc8d50c89e38e9917c09d89ed0e94e4cfb118c5ddeab90f9aa5affd0ac4c992df019990d8a30bca89f3ab029ed1b8ef0dd58bb4c304a9d2fa870edacc958f05af93dad313f68ff88b0acad7bdcf14fbd0d8d70bd0989e9b1786d299ef6b000502f201188c92fabb0ee0dabfff0a8afea2e15fc5e8a50b90bf83ad01e586c8f10d9bc0c4c503f0888a890ea181a59104f5c8ead51feccdb713fc9ea2fb01a5adae831581df83c710ac82e6a90780caabed02aaee8ecf270fceed3388030200895d000602ad0102e59ddcbd058d9fa7d106a1a08d9b03079ceb22de030317000505a901bea8a59d0594f1ebb105c096cebb0302fc9316a2030300896cba88fa97039093fda5d335cda1fccb02d9a796a88706e9ee9881b301ebcdc8acef06b381b183e701b4e0e1afa30697cafdc5810199aaadf0bd05e0de96c7b562bdc6f2f104f384c8cc9d0796debcf7d904bc97e1ced106dff1d5fa8d02a9f7dedad504cdd1d3869101f38af7dd890496e4ec88c50185b1a9e1f103a98b9e8dad4ec4c2e4a502f29eb78fe1338e8fa5bf02d6e883d0fb079e9beca7f3029ffb9cd3af06b0c29eacdb01b2a1ced89705f9d5b7af8f7bb4e7dacb05de9f83f0a95ffeb49be505a7b29cf2dd2991cd9e99058bfbe9b3f70ddb99dfb304f0c5b5f5912703e48cb6029caa0281000503a1010903a901030311cb02e7008205d4a5a6b908a0cae9a504a7ac88ed06f3d1cbd901cdb9cdd50499df90c120c0b08902ece5f2f502d1cc829d059df1c58901a4d2e4d103f0f8a7bd07dcca8fc9019785eca506afd0f1fd08fbf6b4e905d994a39708a5b9e68304ac9b85cb06f8c0c8b701d2a8cab3049ece8d9f25aface702f1d4efd302d6bafefb05a2e0c1e701a9c1e1af03f5e7a49b07e1b98ca7019bf4e98306b4bfeedb0980e5b1c705e2f29cd308af97dfbf04b5f8ff8707829ec1f301dc86c3ef04a8ac86db2f8da6a302fbb2e98f02e098f8b705acbebba301b39fdaeb03ffc59dd707eb9785e301a5d2e2bf06be9de897098ac3ab8305e7e199b108b486dc9d04bae7fbe507878dbed101e0f5c0cd04ad9b83b933fca3810380a1e5ed02e587f59505b1adb88101b88ed7c90484b49ab507f08682c101aac1df9d06c38ce4f5098fb2a7e105ecd0968f08b8f5d8fb04bfd6f8c3078bfcbbaf01e5e4bdab04b28a809738eb9fdf038590e2cb08f498b78902aed493e507c79f99bd0181daf69906f0e2cad72b9ea7b3069aa5fbf14f02ddcc15de03020089000398000504010403070300080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block7 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block6 (.nil))
      10 1932 0x40303030700030307001182bce5048c87f90d91e99708eaacf311f08e9105508a0ded23000609d6011aadbced01a4f191c136fb85eb035ec10bf703030089030328d5f986c126e0b5fbe522f5afe6ad20ffecdbd117b49da68515beda9ba911d3d485f10fde90fb952596ae95e723a0eb8b8b1fb5e4f5d31dc0a1eaf713f4d2b5ab11ff8faacf0e948995970c9ec68abb1e9798b4b31ca1d5a9d718b6cf949f16c18c89c30cf5bcd3f70afff9c99b0794f3b3e3059fb0a9871ad7cdc3d918e28ab8fd14f784a3c51381c198e909b5f1e39d07c0aed8c103d5a8c38901dfe5b8ad179882d2ff15a2bfc8a311b7b9b2eb0fc1f6a88f24fa93c2e12384d0b8850bd6f092d727019a990f9f030200890da9f5efff0d938bad830ce5b6a78b0ccecbe48f1ec3d3f2d11eace9afd51dff94a9dd1de8a9e6e11cf69597f51cdfaad4f91cb1d5cf811c9aeb8c850a8ef8bac709f88df7cb09cab8f1d309b3ceaed71ba8d6bd991b91ebfa9d0985f9a8df1316f1e442bb02ca000e0c960102daba9cd501e3beafe103b5c2bcf902bec6d08501abd796c134dba9cd0286dfb6e5018fe3c9f1028e8cf19901979184a502e99591bd01f299a4c95fa9eb8503a8a9e59101bab28ba943b69eb501e7f69bbb70faaec702c2febbdf01cc82ceeb399395a70382938fb301949bb5cb1d9fc8d7019bc8efff24cd838b01f6d190a37fd5a3af03ace1d0eb02b5e5e3f747ee8a8f0390ee849b02ee998702cbee93935df6b9ab03a6f6b3b7029486f9f3019d8b8cff02ef8f9a9701f893ada302f6bcd4cb01ffc0e7d711c98def02dac987fb01c7d9ceb750dde1c302a2e1eedb01abe681e702d0a5feed01d9aa91f903abae9f9102b4b2b29d01a1c2f8d92ac78be501fccb98fd0185cfac890283f8d3b1018cfce6bd02df80f3d501e88586e15595cd9d039e95c7a901b09dedc139a280cd01dde1fdd366e690df02b8ea9df701c1eeb1832efef7bf02f7fef1cb018a8797e3138baaef01b7cba7f540cfbb810292d3c899019bd7dba502c097d8ab01c99bebb702eddbe8bd4f5a9d0aec03020089030359f6a9eaed34cdfc869959fc9a9cf134d3ecb89d5a87fb80f934dfcd9ca55a8debb2fd34e5bdcea95aab9dad913582efc8bd5ab18ddf953588dffac15abceec39d3594c0dec95ac2def5a1359ab190cd5ac5d78ea3359da9a9cf5acbc7c0a735a399dbd35ad7a8a4af35aefabfdb5add98d6b335b4eaf1df5afacad0c735d29cebf35b80bb82cb35d88d9df75b8c9be6d335e3ee81ff5b928c98d735e9deb4835be4b1d58f36bc83f0bb5beaa2879336c1f4a2bf5bf682eb9b36cdd586c75bfbf39d9f36d3c5b8cb5c99a597b336f0f7b2df5c9f95c9b736f6e7e4e35caaf6adbf3782c8c8eb5cb0e6dfc33788b8faef5cb3def8c5378bb193f15cb9cfaac93791a1c5f55cc5b08ed1379d82a9fd5ccba0c0d537a2f2dc815ce8d2bae937c0a4d6955ceec2eced37c69588995cfaa3d0f537d1f5eca15d809482f937d7e69ea55d838c9bfb37dadeb7a75d88fccdff37e0cee9ab5d94ddb28737ecafcdb35d9acde48b37f29fffb75d9dc5fd8d37f59898b95da3b6af9137fb88cabd5da6aec89337fe80e3bf5da9a6e1954f79ce0ccc0302008934b4b2d9cb2bcd87d2fb0ef2eb9395068bc08cc514f09dfacd33eed5e6a927ae93a49706fadfa8ef32b9d9d6dd3692f1929f1286a5dbb50b15ed883cb406d3000805b5010621010303168e97829711bcedfed30f9499bcf10310ce953484030319000605900103037889c9a3018da8988f01b7e5b5e701cd8484d302b79d8eef02ccbbdddb02f6f8fbb3038c97ca9f0396e6f1d503ac85c0c103d6c2de9903ebe1ad8504d5fab7a104eb99868d0595d6a3e505aaf4f2d107d4a1c2b907e9c091a50893fdaefd08a99bfde90993b5888509a8d3d6f109d390f4c909e8afc3b509f2feeaeb0a889db9d70ab2dad7af0ac7f9a69b0bb292b0b70bc7b0ffa30bf1ee9cfb0c878cebe70c91dc939d0ca6fae2890cd1b7ffe10ce6d6cecd0cf1a5f6830d86c4c4ef0d9193eca52707d7df23b201ca000603be0105989aa4fd02efaab79103f3b3dbb901cac3edcd01a9e6c8b104d6dfdac504fffeed03b1f991810588b5da8b02dfc5ec9f03e3cf90c701badfa2db019a81fdbf04c6fb8fd305cb84b3fb03a294c68f04e8ecc4a702bffcd6bb03c485fae3019b968cf77ab8e7db04a7b1f9ef05abbb9e970382cbb0ab04d987f9b502b0988bc903b4a1aff1018bb1c2856ad49ce90497cdaefd059bd6d3a502f2e6e5b904c9a3aec302a0b3c0d703a4bce4ff7bccf79302d289c09d2999d2b101ffd69bbb2703a3e8178f0302008904e89cc4ada903a0c48fcfed1193a694f505c9b2bfb7b904e2f085e48d039b97d186d10be6e7cbd905c48680ee9d01a09dffbfbf06d8bd98e28303c98cafa78b0281b3fac9cf019af1c0f6a306d390da98e703c3dff0ddef01fc87bc80b3019098c3e3eb06c8b7dd86af03b986f3cbb701f1aebeedfb018aec859acf06c38b9ebd9303b3dab5829b01ec8280a4df04c891ccf6810380b99898c506f0fffcddcd05a9a7c8809104c2e58eace502fb8cd9cfa906ebd3be94b105a3fb89b6f501809388889706b8b2a1aadb03a981b7efe301e1a98392a704bdb8cfe3c902f5e09b868d05d1efe7d7af270482f79a02a1db0302008903bc000f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block8 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block7 (.nil))
      12 1599 0x30313d1038b00820403040b00050401030307000893f98c8f079ce2d5bf04f0c0f0d103f9aaba8108d6c1bca90ac9c1e29505b389a0eb0b87b6d9e305f0fe98b90a90a0a3930bc5abd1b10b79a10edd40000602b5010400030304000802b3013483e4830f8ebcb30b94f6dd1ef9e98d20a487d52aebd091308fb4af1dd4e0c722f8c4e531b9d2f710bdf0fd0b58970bc3310006048e0128c5abab0caac290db01cab5c9b50dccb2aee503a2a0c6ed048e9685c904c490e4f70ac58f97cf0afb89f6fd08b0c5bcff02e5c1e9d50b76ed0db103020089229c8dc4dd35a3b7b0ad22fa95f8c33681bfe49336cce08dcb24b6a6e08f37aae8c1b124eedeff9937e3a0e0bb37f688eae925a7979ea30b15add640997c000c04df0107b587dbe106888ab5dd03ae8fe9d5028192c3d101aad3f0cf10f1bb89cb0e97c0bdc30ceac397bf0689d0d9ab04dcd3b3a70282d8e79f55dbc19b10f381ad990fc68487950cec89bb8d0bbf8c95890ae8cdc28709bbd09c8308e591c9811304c9f41a8e03020089040307000403076f000703e801718ba8ad018281848101a3ecbba901b4e296fd26c5f9a137bbd4f559a78c9d6a9ce7f172d7d5db0183cdb1af01a5b8e8d701b6aec4ab2892a6cf398882a35af3b9cb6be9959f75f0b0b70186e68c8b01a8d1c3b301b9c79f872bab81ab3ca0dcff5e8c94a76f81effb77bcdde50188b2b9b901aa9df0e101bb93ccb52cf7aed93ded8aad5fd8c1d570ce9da979898b930189fee6e701abea9e8f01bcdff9e301c59ae7cd01d690c3a101decbb18b274ea10e9c030201b5000506a00195d4891fd7b8e52080e89d03e8b2f92eb6b2a7129dfd8312c7acbb2f89919713c3bae330859fbf30aecef7149699d30689ff8122cbe3dd22f5939506dcddf131aadd9f1592a7fb07868da9135b8b0ca050000603880103c7e9bced0ccfc6b0b902b1f397d10bb9d08b9d08f29ba58303e3b1d8cf07dca4ffe702cdbbb3b305b0b8b5af21cee8fb049ac290930da29f83df0adaea9dc505cc80d19109c4f3f8a904b68aabf501eed5c5db0af6b2b9a708aefdd38d130194cf0fd3030200890fbf8e849717e1d8d8bb04a5f3a1830cc8bdf5a710d9e39fb918fcadf3dd05c0c8bca50de39390c9138f8dd5fd1bb1d8aaa107f5f2f2e91098bdc78d14a9e2f19f1cccadc5c30990c88e8b11b392e2af15c4b88cc11de782e0e521f8a88af7131687de449c030201cf000c05d0016888c5c918e7a38d08869f9546c6bdd963c4d4ad14a3b1f103c2adf94282ccbd1ab1fb9f58f299e3489195eb0186d1b4af15ee8a8354aea8c743cda4cf01828dc3930ce6a7cb4ba6c68f3ac5c2977985e0db08a2b6af46e2d4f33681d0fb74c1efbf4cf19ea1018bb1bce57ad0b8ed2baf96b148adad850186edcbc9768cc7d126eba595018cfc94f73ddaf2bb2cf9eec36bba8d8743e9bbe90182a9daad5ad9898f2758d90b910302008903030ed6b1bdc107b1d28ee51ca0c3d1ad14fbe4a2d113fcb7d9850cd7d8aaa921c6c9ecf11aa1eabe9504f3a2d6e72186f3c88b12bdb4ead30b98d5bbf70a99a8f2ab02f4c9c3cf17e3bb869710bedbd7bb14e5b5a9b30dc0d5fad722afc7bd9f1b8ae88ec31a8bbbc4f712e6dc969b049d9db8e320b0eeaa870b82a6c2d903ddc793fd18ccb8d6c511a7d9a7e910a8acde9d0983cdafc11df2bef28916cddfc3ad019f97dbff1db2e8cda30ee9a9efeb07c4cac18f15ceb2f9e10ea9d3cb851cb3bc83d72777c60cf703020089349bdfd7c337aba7dff31089a9939d1398f19bcd17f09da89537e3b5ead12bdda3d3ef2da587d887219ef5c1a530b4cfe0b722e6d9c5bd0b15bdd43e8103020089000003bc00081901030302b082cb8b011295f835b40d000a01f1010303019fcae4870108def824aa0d000601da0103d2c6a0cd02cca485a13fdfcec9058fa6b39d05c5e4aac104bfc28f9502b2fdd8bd01acdbbd9169caafbb05b991948f03acccddb702a6aac28b02dce8b9af01d6c69e83059feae7ab0499c8cbff6dbbcd9705bd82b1eb03b0bdfb9302aa9bdfe702e0d9d78b01dab7bbdf05a3dc8587049db9e9db03daa8dc8502d486c0d947c28a81059788eed505cdc6e5f904c7a4cacd02bae093f501b4bdf8c971aceaf305c0f3cfc703b4af98ef02ae8cfdc301eafbefed64d9d4c121c8c6eb2703f79318ae0302008901f1fcb5afd50104c9d9a302a9b10303008901d800130101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block9 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block8 (.nil))
      10 958 0x3033f8b07a200820cf0e99f0155870d8803030089030369d78ffb05b5f9e18f0291d883b706ddfad4cb09848bfd950193c7cea90aac8cf0d102bbc8c1e53fa7d7c9058bcaa8dd01e7a8cb8506b3cb9c9908d9dcc4e3699895f70a81ddb89f02919989b304b7aab1fd0983cd83910ba9deabdb13018ae410d8030200891985c4cfa10994dfd59d0db490c19521c4a6a79119cbf3ea8f09db8ef08b0dfabfdc83228ad5c1ff1ad8d29feb0ae7eda5e70f879e91df2397b3f7db1b9f81bad90bae9cc0d50fcdcdaccd23dde392c91be5b0d5c70bf4cbdbc303fc999ec11314ccef48e101e2000e05de0139b5d4ff44f3dfdb5beff59367adffef2484afbb2fc2ba9746becfcf51fcdaab19abdcd924e9e7b53be5fced47a487c903fab7950fb8c1f126b4d7a931f2e28555f7f28d61b5fce978b292a1079096fd40c6ccc94c84d7a56380ecdd6ebef7b935edf9e741ac84c358a899fb63e6a4d720bcd4a32bfadeff42f6f4b74eb4ff9315e481c121a28c9d389ea1d543dcacb10b8baedf16c9b9bb5ad8c1e92755cb0bf003020089030311f7e3ccc71a939d9dc30bb28effbb13cdc8d0b71dbee7a5a306c29fb69f16f992d8971f94cca993048aa7d1d10ca5e1a2cd1cdcd4c4c505e08cd5c10fd1abaaad17ece4fba9098bd6dda111a790ae9d07c7b19be50fe2eaece10181dcced9099d969fd5138eb4f4c11ba9eec5bd0cc8e0a7b514e499f8b118f1f6e0ef01f5aef1eb12aca293e31ac7dbe4df05a0f8f9cb0dbcb2cac71df3a5ecbf06f6ddfdbb0b84bae5f9139ff4b6f504bee698ed0cda9fe9e910e7fcd2a71983b6a3a31d91938be12773ad0de5030200892bc9dcced51a979cd9a51ffaebcccb0ec8abd79b10bcaa9f9308dd89c8b704edb99d891893f7dab114a4a7af8306e1b7e58127cae5ecab0b14dd95429103b00006018e01081f01030311c202e900820583f9afcd011290b138fb030315000801ff0103030186e8939102dffcd9cd02bcd2e6c54094ad8101acded09f0385f396db02e2c9a3d3668aea8f01f8cbcabb03d1e090f703aeb69def01b1f7e4ab029ec287c92283ce8503d4acdafd01d7eea1b902c4b8c4d747fa8b9301b4c4aeb11309c88626df63000801920101bbfafcdd01b89f90f104a1a5dafb0304f2851bda030300896ef6d381f301ad9da9f3a730aacbd68f6ed1a2c7c3018de4ce809d01cc8ba4f1d14f98c6d4b9018dbf9dc5ed01cbc0c3fcf110a78eeea5018cf4bcd18d01cb9b93c2c101eaaebefb9b2f9589eccf01abe2b7cfb701ea898ec0eb0fdcadf9c54e8384eaf96d96b0a3d3130580dbd302bd9403020089018e000f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block10 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block9 (.nil))
      12 1985 0x30312ac05eb008201e8d6e79502c9f6d7f94dc7cd876dfcf2d3038ae1a3910505b3cd208f030327000509e401070401070003033896089600820183f5edc719e7e2c367f5ccbb018efcc1b72ff58aa356fbff9f13f4e9973afbde9305f4d8d12cfbcdcd7b89b7c510fbacc14388f5ad6a8feaa92788d4a14e8fc99d2c9caee553a3a3e1109c8dd937a382d569b0cbc10190b7c0bd4db0aab574b79fb13fb099ef66b78eeb23aff8e34ab6eddf7cc4b6cb12b6abc760c495bf0187cb8abb52c484f979caf9f536c3e3ed5dcad8e928c3d3a74fcac8a31ac3c2e12753e90da201af000601cf0122f6eba5a310eeb9e48f1182f6e1e7239fe5a0d311c0addaef23dd9c99db23f1d997b311e9a7d69f1af7def5d508efadb4c10983eab2991ba0d8f18509c1a1aba11bde8fea8d1bf2cce7e509ea9ba6d10af9c696b91d96b4d5a51daaf1d2fd0ba2c091e91de8a8cc850bdff78af10bf4b488c91e91a2c7b502fab9e6eb1597a8a5d715abe5a3af03a3b3e29b15e99c9cb703e0eadba303f5a7d8fb16929697e71fa0cdb79d0d989bf6890dacd8f3e11fc9c7b2cd04b2ded28316cfcd90ef1fde84b0a5270188e210fa01c900060383010a0c8c0101ccbbe7df2adac783528cc5cb029b9fe4ef01c8a2c1a326c1a0c74df39f8f029786beb301bfeff4ab1e8ed3cf45c0d297028ed3f1bb01bbd6cdef19f5ad9341a7abdb028abacaff01b9c9fad117e8d9f53f9ad8bd0288adf7e101b5b0d49513cfb3b93b81b281028494d1a501acfe879d0b9ce6c132cee58901fbe284ad01a8e4e0e10783c0852eb5becd01f7c8ddf10193e6a0b502dcf9bfd919b6fea101e2ca9dc5018fccf9f902d8e0999d159dd7e501deb0f78901879aad8102d0adcca50ceb8aed01d5feaa9101838186c502cc94a5e908d1e4b101d1e583d50180f4b3a702ca87d2cb06c5919301cfd8b0b77cdb8ceb02c5eeac8f02abead701cbbf89fb74a8bff302bdbbdf9702e4eddddf01c38cbd83708f99b702b9a2b8db02e0d4b7a301bef396c76e82c69902b795e5bd02dec7e48501bce6c3a969e99fdd02b2fcbf8102daaebdc901b8cd9ced67dcccbf02b0efebe302d8a1eaab01b6c0c9cf65cff9a102aee398c501ddf2c8974f53c30c8803020089030321eadb9fa768f2feab19c2b2bcb3539dda9bb708f1e0f6cb42cd88d5cf49b893d73aa4dff2db31dcfca59310db94849729b4d3c29f08b2eba1a318e481fcb752bfa9dbbb10bbd999c34a9780f8c739d68ce88918d4a4c78d31ade4859510abfbe49920dd92bfad5ab8ba9eb118b4e9dcb9529091bbbd49c8adedf528c6c5ccf941a0858b81209e9cea8530cfb3c5990fcdcba49d28a78ae2a507a5a2c1a90ecfdff9cd48ab87d8d106a7b796d94082def5dd50b3f5d0f12fb28daff5488bccedfd2789e4cd811ec280ffb9589da8debd1699d89cc54ff4fffbc905c986d6dd3fa4aeb5e157fdedf3e936fc85d2ed26bb91c2af05b9a9a1b31e92e8dfbb57ee90bebf0dc29799d3479dbef8d70599eeb6df3ef59695e336adb2c89b15abcaa79f2e8589e5a70d83a1c4ab1db4b89fbf578fdffec3158c8fbccb4ee7b79bcf3ea6c38b911da4daea9535fe9aa89d14fcb287a125adc8e2b504abe0c1b91d859fffc156e0c7dec5469fd3ce87259debad8b3df7aaeb931cf5c2ca970cb4ceb9d9468ff698dd35cf82889f4f70ca0e800302008921f6bdb08136e4a5d0910a84fcae9f1ef2e4ceaf2297e2c6c712a1b79adb0aa6a1c4e530dcf48ced28e1deb6f70dcb9fbcfd1798f48eff0b149dbb439506c8000601d8010801d6010303109780a1c50e84f0cff909e0d1ace107cec1db9513cb97c39911b987f1cd0d94e8ceb50b82d8fce915a5a39483139393c2b70eeef49f9f0cdce4cdd3028296b5d716c7aae48b12a38bc0f31090fbefa708eac4f8ff06d8b5a7b302b496849b2286b2cf0c9edc9ad30a8cccc98705e8ada5ef03d69dd4a30df8e7ebbd0be6d899f107c2b8f6d905b0a9a58d11acff8d910f9aefbbc50af6d098ad08e4c0c6e113878addfb10f4fb8caf0cd0dbe9970abecc97cb14e196aee512cf86dd99069aacf4b32711c38c39ed01ca000601d5010501d3010307d595998904d9fe82cd09b9efd5d506bed8bf9902ad84ceed0a888db8b10491df8bb90196c7f4fd05848ca9df0288f593a306e8e6e6ab03edcfcfef0ab29bdfc307b784c98701c0d69c8f099bdf85d30ab89acb8b07bd83b4cf01c6d587d709a1ddf19b05908a80ef0294f2eab306f4e4bdbb03f9cda6ff07e791dbe104ebfac5a509cbec98ad06d0d581f102bf8191c50a9a89fb8904a3dbce9101a8c4b7d5059688ecb7029af1d5fb06fae3a98303ffcc92c707ed90c7a904f1f9b0ed08dfbde5cf2709c09027ad01ca000802890103b5929ac501bbacaff93eb9bad3030581ca1cca0303008905c1dacc8fdb1af49baea778f9b9ebbf01a7fc898a8b03938995a38703c28be4c1d304a09182feeb04cf93d29db701fbe0b9ecdd02aae3898ba90388e8a7c8c103b7eaf6e78d05a2f883808905d1fad29ed55a96f0dbed018999bffab945d595a6e174d7e4c5ad01d2dd8382c50281dfd2a19103ececdeba8d049befadd8d904f9f4cc95f105a8f79bb4bd02d5c48383e30384c6d2a2af03e2cbf0dfc70491cebffe9326f2cc978f55f59bb5db01b3fab9f2f301e2fd8991bf04e5b2f0e0e50594b5bfffb11cd1debcc94bd4addb9503ce8a95aabb03fd8ce4c98701a9d9cc98ad2704fcc8e402c28f03020089028500130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block11 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block10 (.nil))
      11 1431 0x3031380059b00820403040b000704010700030315fa10cf0082030325870afc0082030307a3bba4b117f0f6dd9519f3ec8edd0ba9a687c164cae3b511b2869c9913b4fbcde104eab5c6c50d9193a2f71ddecedbdb49c2cda31196fe868706d2a2e1fb179fde9adf19a2d3cca70ad88dc58b18ecc3a0830aa1fd98e70ca4f2caaf1cf2ae839312add2df8703e38cd7eb05e68289b316b3bdc2971eda9b9ec9108fd597ad1292cac8f503c884c1d9189baaddcd09d0e4d6b10bd3da87f91ca195c0dd05aff1dd8f15fdad95f31880a2c7bb09b5dcc09f11dcba9cd10391f495b50bb8d1f1e72766a71201d9000509880104d4d3ea8f18f1b0aed31da9eed7db0dc5d0bc9f05d3c1aec119f09df3851ea8dc9c8d0ec4be80d107d19cb7a51bedf8fbe920a6b7a4f110c29989b508d089fbd71cece6c09b21a5a4e9a311c186cde709cef7c0891debd484cd15f9c4f6ef130f97e64fe265000603aa010a03a80130ab06fb0082030304034a8fe0e29b2bdac0c0cf3cec83ddb71eb6e3bbeb22a4c9d3ef03efa9b2a31580eccf8b44c7d08dbf20ca9f97970294fef5cb13a6c292b342eda5d0e746db8be8eb28a5ebc79f39b7aee4871b828ec2bb32e5c0a1d514b0a0808925c1e39cf1078cc2fba50afaa993a93ac18cd1dd4bd2cfeec52d9dafccf9099ffed6d138e6e2958549f8a5b1ed2bc38590a12fb0eba8a510fbcb86d9228d8ea3c103d7ee81f50490ffa0c933d7e2defd44e9a5fbe526b485da992aa1ebf29d0beccbd0d11cfe8eedb94cc4f2abed28c7c1b5c50a92a193f91ba3e4b0e14aeac7ef955caaa79930a38de5cd41b4d182b522ffb0e0e93ae2e2c0831cadc29eb72dbf85bb9f0f89e599d312f7cbb1d742beaef08b05d3eeacf3359ad1eba7119da0f4ff40e484b3b303f9c3f09b33c0a7aecf37ae8dc6d318f8eda5872a8ab0c1ef0bd590a0a323b8c1ffbd0583a1ddf11694e4fad945dbc8b98d49c9aed1912b948eafc53ca5d1ccad1df0b1aae135d3e389fb179ec2e8af28b086859709fae5e3cb21de97c2e503a8f7a1991b8ca980b34f10f3af48c0039a000601d7010801d501030307a3b2e3c701e9d9a8c30ab5a7aabb04fbcdefb710d990b8a30b9fb6fd9f2c8487970eb1abc49301f4feaad10ffaa5e7cd0586f2f1c5138c9aaec10baadbffad05f182c4a90ebcd0c6a10982f78b9d0ad796b0e5059dbcf5e10de98af7d908afb1bcd54df38dc10ed39acabd03dfe7d4b511e58f91b105a8e1f7ef13ae89b4eb08bad6bee30380fd83df0edebfcccb09a4e691c711f0b493bf0cb6dad8bb13b9aeb6f90dffd4fbf5038ca285ed1191c9c2e904d59ca9a712dac3e6a3069e96cce1270fc4e23eb901c9000601d0010501ce010302919d86f36ea8f09f07bed082f7069bdbeca30983a6baff07e0b2a4ab059ac9f78303f7d5e0af03a69bd5850283a7beb108d3ced18907b0dabab5018295c99108f5b0f2bd06afc8c595058cd4aec105d098f1a904ada4dad501e7bcadad44c896d903ac92e5b502899ecee108d9c5e1b907b6d1cae506e597bfbb05c2a3a8e702fcbafbbf01d9c6e4eb04c191b3c7039e9d9cf358b4efcb08cbd098f707fa968dcd06d7a1f6f90491b9c9d102eec5b2fd029d8ba7d37a9790ff28dd85d52708c6cf2abd030201c7000601ec010391b39bdd039fd280f103bc8fcb9903caaeb0ad0491c8aa91049fe78fa504bca4d9cd04cac3bee104d1d2f1ab04dff1d6bf04fcafa0e7058ace85fb05d1e7ffdf0a9de4f326dbaf9b34fa94af01fca99cc7028ac881db02a785cc8302b5a4b19702fcbeaafb038add908f03a79adab703b5b9bfcb03bcc8f29503cae7d7a903e7a5a1d103f5c486e504bcde80c904cafce5dd04e7bab08504f5d9959904fce8c7e3058b87acf705a7c4f79f05b5e3dcb305bcf38efd05cb91f49105d2a1a6db2705c9b421a60302008901decdf1e0b9049cf8b3f2bd03849dc5fbbf0304dfc1f502dbd90303008901e800110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block12 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block11 (.nil))
      9 1200 0x40100060101034fdc08ed008208b6f187a51bb196b9911da4e6bce90c9e918ed515dba3e7cb04d4ceb9b706c89ebd8f19c2c3eefb0ca38ec8971f9db3fa83219183fddb108aaecfc719c7c1a8bd08c0ebfaa90ab4bbfe811daee1afed02eaf9a8e315e59edacf1fa2b1b3c5130cb994528703026e000c08ba0104030303040343aea2f0a9449c88fee545f7d59bdd46e5bbaa9901aee4f2c5029ccb818103f8979df904e5fdacb510e792f6fd11d4f985b913b0c5a2b1149eabb0ed18c3a9f99919b19087d51b8cdca4cd1bfac2b3891cb1b5baa71d9f9bc8e31efae7e5db1fe8cdf497248dccbcc324fbb2caff26d6fee7f727c4e4f6b333c5fac0fb34b3e0cfb7368facecaf36fd92faeb3ba291c3973c8ff7d1d33debc3eecb3ed9a9fd871893afcea3198195dcdf1adce1f9d71bcac888931fefc6d0bf20ddacdefb22b8f8fbf323a6df8aaf2fa7f4d4f73095dae3b331f1a780ab32df8d8ee737848bd79337f1f1e5cf39cdbe82c73abba491833af29798a13bdffda6dd3dbbc9c3d53ea9afd29142ceae9abd43bc94a8f94597e0c5f14685c6d4ad08ab879ef50998edadb10af4b9caa90be29fd8e510879ea19110f584afcd12d0d0ccc513beb6db8113f5a9e29f14e38ff0db16bedc8dd317acc29c8f1bd1c0e4bb1cbfa6f2f71e9af38fef1f88d99eab1fbfcca5c920adb2b4852288fed0fd22f6e4dfb923add7e6d7249bbdf59324d2b0fcb14f0ef4ed4aca0397000601d9010801d70103030de0e6bf8d0df0f48de10e918fab890ea19cf9dd0ef1e183810f81eed1d50fa289eefd0fb297bdd1069ee3d4fb06aef1a3cf06cf8cc0f706df9a8fcb07afde98ef07bfebe7c307e08784eb07f094d3bf09d1d3a0d709e1e0efab0a81fc8cd30a9289dba70ae2cde4cb0af2dbb39f0b92f6d0c70ba3849f9b028fd0b6c5029fde859902bff9a2c102d086f19503a0cafab903b0d8c98d03d0f3e6b503e181b5890d84c2ecb30d94d0bb870db4ebd8af0dc4f9a78304b1c5bead04c1d38d810de594c4ab270e8af7409e030201cd000803bc01030301bd9fa3f105abb28ad504b1cdd89d089fe0bf8101c4a0c0f505b2b3a7d904b8cef5a108a6e1dc8501c7e18fb705b5f3f69b04bc8fc3e308aaa2aac701cee2acbb05bcf5939f04c390e0e708b1a3c7cb01dce4e6c305caf7cda704d1939aef08bfa681d301e3e683c705d1f8eaab04d894b7f308c6a79ed701e7a6d28905d5b9b8ed04dbd586b508c9e7ed9901eea7ef8d05dcbad5f104e2d6a3b908d0e98a9d01f1e8bdcf05dffba4b304e696f1fb08d4a9d8df01f5a98c9105e3bbf2f507dac5a6a7270899802bd9030201cd000601e7010198f98af539b09ae904d087bad103f0becac512d29a890588f2a9fd03c9e0c9e502ea97d9d902bab3a1d301daeab1c71bd8d1af0591f8e1a301b48cb0e754c3c0db04eb9ae0c3048bd1f0b704fda7cf8f049ddedf8302deccfeeb01ff848edf03f780dea30397b7ee9701d8a68dff78dd9df348f8e5ed05bf98f5e104808795c903a0bea5bd0598baf58104b8f284f502f9e0a4dd029a97b4d101eab2fccb018aea8cbf05a1c1aca704c1f8bc9b049294849503b2cb94890382e6dc832705c8fb239f03020089019ab6dfacf34297bb939f1687e986b50304bddb9d02e5d70303008901e3000d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block13 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block12 (.nil))
      12 813 0x30304000801c20104030303040370e4c9df76ca95cf08b4a4f08108ba8abbf108c2e2edd903cef5fcc506908bb3fb0692fe99f308d493d1a90698e3e5e308d786b7a10b0caab04ced41000d03d801c0e59c9903c48a88b503cad3e0ed03cdf8cd8903cfcb839703d2efefb303d9b9c7eb03dcdeb48703ed96d19303f0bbbdaf03f78595e703faaa828303fbfcb89103ffa1a4ad0485eafce504898fe981048ae29f8f048e878bab048fd9c1b91305b9c525b603020089040307000403076f000f7f01489509f700820296ecd0a718aea0a48b20dc8cebd312f2c5dfb71dfe9fc9a91094d8bd8d18c2c584d50ad8fdf8b90dcb8ffbad23e2c3cf91088fb5b6d91ea6e98abd05b1c894af1bc8fbe89323f6e8afdb168da1a3bf2198fb8db113afb481951ebb8deb87130bd9b152ee6b000601e2010a01e0010501de019406b500820ed1938ae7168ed7bce30cfd8280db14bac6b2d709d4dfecc31192a49ebf0880cee2b70fbe9394b3139cf5adb102cddbbfad11c8e4a3a579cab5a10ea0c28f8d15de86c1890cccb185811489f5b6fd04a7dbd2c50be5a084c102d3cac8b90a918efab517b886d4a106e8ece69d15e3f5ca950594dbdc9108f3bdf58f10b182a78b079faceb830edcf19cff03f78ad6eb0bb4cf88e702a2f9ccdf09e0bdfedb0dbfa097d914fce4c9d50beb8f8dcd13a8d3bfc91787b5d8c706b89beac30a96fe83c1270ea4fc4ba801cd000678010876010303119304e9008201d1c588fb04bec8ae8f0495b7b0b77fa38dcb05b7b0c49502a19ca1a901f88ba3d104e58ec8e57cd8aac903e9dbcfdd03c0cad2852ab6af9904e2c3e5e301ccafc2f701a39ec59f0490a1eab302c597d8fd05b29afe9103e790ecdb130ddae540ef6a000601a4010515010302c3c8a2970107e1882c9003030e0006018d0103a4cad8cd03eba8b8a101a3e2e88b0305c5d323f8030300891ad2fef5e56d83cdadd150fef89da901a3afc6d5950be1fbf18b5e92caa8f7428df598cf0194bec3d0bb01aee5e7e7d740b0c49fc324abef8f9b76dcbdc787019ff4e4e2fd31bfc19ae915baec8ac167ebbac2ad019183e1dea322cebe968f4be6e5b2851304affba002e99a03020089018900130101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block14 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨61,2,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 1489 0x8f4a8c8cd75d9f495a150a5a9aac93dcb83f59d5fc7b9ecc14ced94b79527b8c9ccbd14dea497914b9189fdbb38b6e4c88f138299ddb727f4a88b22a4aa9faf0fca84ea8369d5ab81ab56fb85cbff508adbe5973db0b6afeb17fbebc59305a1c68fe7279dfc878b14c3d6d1df6ecefce9875bf4d7b3db12e7cc98850da6e2d95a98ccfa8147bea7c4d569baddbbf956e0b886cd31abed9bf51ed1c7e6c95584adccf342aa8897c71cf5bdacef0a9b97f7c340cdfddded2df3d8a8c164a6be8eeb272a8508850302008930e7a39310a2b6b102069ee62388030400890001dd0007038c0106abc89d81975f91eda1bb05fdaf86e28330f8d782a701d8bffdb2b904a7ceca92dd01aaa6e793a503f9b5b3f3c94df4bad4fd039d8387b5a11fdba4b5e902eee9f1968d0496b197c69f06e5bfe4a6c303e89881a78b06b7a6ce87af07deedf4b7c10292b7c4d7e503b9feeb87f713268807f50302008914cf9df126f0dd953081bce70305d3a822c301890006029d0101bb9b9380fb05a1cdd6ee8f0493e1f9a8b707fa94bd95cb05c085acbc954be78b89a90898cc92e3d103a4adf1b0e504ef88fa92c908d5bbbdffdd07c7cfe0ba8502d3b1bf879919a2aeade303ffd4f29af702f1e994d59f06d89bd8c2b3049e8cc7e8fd0884bf8bd69105caaffafcdb1321fc07d803020089040319c7eea103a38dbf9d02ecfb979502d1f2839102c4adb98f02a9a4a58b01f391fd8301d888e8ff50db84eb35d1f0e703a48eaddf03898599db02fbc0cfd902e0b7bbd502aaa593cd028f9bffc90281d7b5c701e6cea1c301d989d7c1130585bb21c401dd000601a501053801050c01028d01f7008206000c06010303070003032795add909a396ad14cf80ff03048fa41fc103030089000003030403029fd4fee301d78c86d745fa96bf03a28083b302fddbc7ad02b592cfa101a480df895bb7e6fd019599f3c14cd0fbb502e08df09d0297c4f89101f3a0bc8b01aad7c3ff19c5d3e702f5cbc0db02d1a784d50288de8cc901e4b9d0c31303f6891fb003020089000000000303018d83dcc30103c1ab1eb103030089219cb39518d99da107d2f1b901e6bb86a56ec3e5fb6680d08754faa49f4cb78eab21e7a0e719a48af3089ddf8b01e785f3f76f8ed3cd66cbbdd955c591f14d81fbfd01bcb686b301b3f2f0bf3bfbd0951303ada51e8401f2000604e20104e1a9a7d90193e5d19d058eea95a501c1a6bee91ee5f7fd029ca89a814ca6e5c902c9e987cd03c8ca98cf05c68cbad303f68b869b28c7afdf04d18ce1b30183c98af704fecdceff01b189f8c301978bfabb0394ce9cbf01c4cce88703c28f8a8b029fcec39f049d90e5a302cd8fb0eb04cad1d2ef05c9b2e3f101fbef8db52bedd8fd02a9affb810186efb4950384b1d69901b4b0a1e103b1f2c3e504b0d3d4e7638ffeab04de94c2b30190d0ebf7028fb1fcf9048cf49efd058bd5afff270394cb1dcb030200890196d4edd30281cfe9df03d7c5e1f704c2c0de8302febed7e703e9b9d3f305bfafcc8b4fc1d5bf0184ff93c501effa8fd103c5f087e904b0eb83f502ece8fdd903d7e3f9e505add9f1fd3debfbb161d3dfa901cccedbb503a2c4d3cd048dbfcfd902c9bdc9bd03b4b8c5c9058aaebde11ac0c7954ffe859b01baf981a70390eef9bf03fbe9f5cb02b7e7efaf03a2e2ebbb04f8d8e3d308eaed873ea8ab8d01a9a3a79902ff999fb103ea949bbd049fd1d9c3058accd5cf05c08a93d5270386981da20302008933f7bd8b0102fdf51d8703030089018afd9d8503b6a1c0a902a29e9a8104cdc2bda504d0e093f90191b8caad05e88190f502a8d9c7a94985e2c302f4aa85e701e0a6dfbf048bcb82e3048ee8d9b74fc18feb05a689d6b301e6e28ce705afe2daaf01f0bb90e35cb7eabb0387dc8ddf038af9e4b305b69e87d704a29ae1af62f397e304edeb9fed01aec3d6a11ac0aff902c5e4d39d02c982a9f104f4a6cd9503e0a3a6ed20fbdda104abf3e5ab6ccc9bdf05c394e2a70283ed98db2499b3f502cfbdd7996fe9f2b32702eea31cfa0302008903030102008104e6003f0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block15 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨61,2,true⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block14 (.nil))
      27 449 0x30308bb04a606000802a101199c07e2008203031cfb05c2008202db95a0cd02839190995388efb1039fd3c3fd01a1aa89a349a5f8ef02bdecbd8701e5e8acd301d2a2bfcf7a9eaf9b02eee4f3b30296e0e2ff18b7a8a502e581fcf101b4f9dc895cf5cbd502839af5fb01ab96e5c702d1bc8fed1308b0b22b9c030270000a25011b9606f8008203031eba058b008201e0b5d9b10108cae22ac719000530010e01a20105280121eb04f7008227c4c6db2efeb7e732dbb0ad03099a9d27f3030300891c000c740122df04ba00820d89c3930d8ed0ef27b68e850309a2e526f0030300891c00064c0124ba049600821eaaddbd23c49fe10bec8acb0308dbdc2693030300890000030306a502b40082260006260124e703e800820303249603970082030305d502aa0082030307190005018b010303030307000303040307000fab85e3df17e7d6d1e328e0f8adeb0795d8dbef20b7f9b2f128f4caa0f50fe5fbbcfd18a2ccab8118c9f091952186c0ff9907f7f29ba110b4c389a529d6e3e0a7088bc48eab1984e5eab321c1b6d8b710dbe6efb91998b7ddbd08b2e7f4bf132bae088b030200890b8786dd26de9fff0206b7f2239f03040089018600330101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block16 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankNinePacked7V6component_35Block13 (.nil)))
      19 582 0x90d018201000e04d0010602cd017eba27800082030354dca51ad600820f001004b0010a9c87e1d506d5cd84c90ddf9e8ab10a98e3ada506cf849be90388c9bedd0a929ac4c506cbdfe7b90bf3e5d8f308adaafbe701a0b5c1cf0bf0c1a4c308a6e2938704e0a7b5fb0be9f8bbe308a3bdded7018cdb87af0bdce6eaa304cff1b08b0189b6d2ff0bd69e81c3088fe3a4b70182edea9f0bd2f9cd9302e4b8fecd0db4c4e1c106a7cfa7a902e194ca9d0dadfbf8e109e7c19bd502dacbe1bd0daad7c4b104bc96f5eb75dc98df07ffad9ec704b8f2c1bb09e0f8b2f5069abdd5e90bc2c3c7a327039fd449ad03020089000002f991b9f90589c9e1fd0691e5f5ff0303bb9b31f20303008901e700054101878f0ade008203bc9ed5aaab02bffff2a4b70281f0c0e1bd030288acee0398b50303008924000c0290010303040307000407000501f701000002000501010309fb08bf008202bdcaf2870107e1fc509d0303008916000801db010effdadff512b3d1f2e904abb085d107dfa798c503f2eae48907a6e1f6fd0e8ed09ce511c2c7afd908e4baefd30c98b282c71380a0a8af01c487a8a312c7db86e7018bc286db07f3b0acc30ba7a7bfb7119e8ba28f14d282b58306c9e0c7eb09fdd7dadf06919ba6a309c592b99710ad80deff13e0f7f1f30b82ebb1ed0eb6e2c4e12ec0d7c903e2b7eabd14e68bc98103a9f2c8f50a91e0eedd0dc5d881d104e7cbc1cb089bc2d4bf0f83b0faa712b7a88d9b09d99bcd950d8d92e08904af86a083270583ab28e4030200890303070003030701d3001c0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 71 0x303030304000808010105008104000b0a01092801000100071e010600000300050801040100070c01070100050801040000000303030300000303010300811000270101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block17 (.nil))
      13 432 0x4010006039201a802da008201d18fd0ab0aadc5afff048f81efa70cebb7cefb1199d2bee5029ed99eb913d7c4dde104dccbbdb57bfa9bd909d8affbad03b9ecbad50c96a29aa910c4bd8a9301c9c3e9e71382afa98f0487b688e308b5d0f8cd119286d8a115c0a1c88b133ffe0c8d0302008903036e000812010502b001ba02af008205000802ba0104cd9b8df1e503f38586dd9902bed8f8b48101e4c2f19fb505a3cb86d4b904c9b4ffbfed039588f196d502baf2ea828905cee38385e304f4ccfbf19703c0a0edc7ff02e68ae6b3b306a592fbe8b705cafcf4d3eb0496d0e6aad303bcbadf96874ffcb491df06f7dce6999305c3b0d7effb04e99ad0dbaf01a6acacf4b34c96a5dfe70699e0d0d2cf05bfcac9be8301d1c4a9a5dd77aea2919106c4f8cd83f905eae2c5efad02a7f4a288b101cdde9af3e519b28ccacd06c192bed28102d38c9eb9db01f8f697a58f44ca88fbf706ecaabb83ab02fea49aeb8502a48e93d6b905b7feacda932748d60d990302008904030701f10005120104030703000d1801061601070002000808010612010501010302d202c700820700060a01010400810400130101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block18 (.nil))
      13 982 0x4ddacc0a50fbefde1c90dadf6f0a13b9eddd506fae29ca911dcb3bdcd0fcbaccca502d8d4b9d913f3d1e4a30780f9d1d704eff2e0af0fd1c481d3169187c0a7099eafaddb078da8bcb311eef9ddd702f7c9c4bf0dd99ae5e30bc893f4bb16a9e595df0594ffa0c30ff6d0c1e70de5c9d0bf72f1bdf3128deee8bd059b96d5f1038a8fe4c90debe185ed14aba4c4c107b8ccb1f505a7c5c0cd108996e1f109cfead8cb14b1bbf9ef12a0b588c705addcf5fb16c8daa0c509d6828df9039cd684d32761d60eb001c6000601c401070001e1b796a70286fca6a302d286c69b0cd7969701c8b0e68301edf5f5ff02b98095f702dec5a5f301bbedcdf101e1b2dded02acbcfde502d2828de101a2e79dcd01c8acadc90293b6cdc102b8fbddbd70dabd8501969fcd8101e1a9ecf90286eefcf557d48ce17d999cdd01c8a3bcd501ede8ccd14b90f4cf70d684cb01bbe0a4c301e1a5b4bf328ac4ab57cfd4a701a2d9f49f01c89f849b25c7ac994b8cbc95019696dc8d01bbdbec89198494873ec9a4830286e68c81273ab10b9e01be000902db01f302e4008207a1c6bbe70eb980a1cb0690cfed930da889d2f710f3e6c5e901b3fcabcd0fe2eff7952385dcf90dc182d9ed14d8bcbfd10cb08c8b9913c7c5f0fd3bfee3ef07d3b8c9d31682ac959b06c2c1faff0a8e9eedf111a5d8d3d514f1b5c6c71346d70caf67001302db01e202b603000502db01ca02ad03000602db01050801080081000000000183cd92e50294f6d69901c4d4c58102d5fe88b502c6e3a9b96597d4ed14f5c3d501a69f878935b99ce301c6e2e09776c0ceff0287ea92b301f8cfb3b71783deeb02b9d6e5d3588b9187028c86c8df2abaf49302cd8dfafb6bc2a6af5ca7c7b301edd18ae7019daef9cf02aed8bd8301bdf2d2dd02cf9c969101fefa84f91daeb0ad0e93d1b1019fbd94e54f9b83cd01e0c4c7816fdedcdb028188a08f01b0e68ef702c28fd2ab01d1a9e88502e2d3abb901f1edc1932738a70b8f01c2000901ed01d402df008203ebb3c3a507c0cc85910eeafd88e912c095cad514aae1ebcb68d0edb7089381f18f0be89ab2fb06faebbc970ad083fe8311fab581db15cfcdc3c722f0a4bd03f888e6a90ba2b9ea810ef7d2abed10e29ecce314b7b78ecf16a283afc51344950c9d6700067d0100010009018301030302d202b30082030302bc02a9008210000c770167d0b6951af9bcc17cb6b9992fdfbfc509b482db3a92c1871e9a85df4ef8c48b47e68be778c4ca935ccc8eeb0ff5959766ff90ad1aa896d97be593b12f8e99dd08e2dcf339c19b9f1395deb513378f0b8503020089550007010103070200070f0103030403030304030800170101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block19 (.nil))
      12 375 0x1f7d0e99503eecc90c907dcc2dfb109d3be86e513a6a6cbe94ffa89cd04bdf0d8b506b4ebffe907b0a9d3c309a7a4faf70d959bc9df0f8c96f1930491d7ccc70688d2f3fb09f6c9c2e30bedc4ea9712a1dba89f1498d6cfd303b9a5b4eb05b0a0dc9f0f8389a1a310fa84c8d71ad3adef0291ced5a3038d8ca8fd058487d0b108f1fe9f990ae8f9c6cd14bbe28bd101e5b5c9b505d3ac989d07caa7bfd108c5e593ab0abce0badf0eaad789c710a1d2b0fb119d9084d513948bac89148fc8ffe32776a60fb401c600065901070065cad28d64f8d8d963d4e5f16382ecbd29aaa3e328d8aaaf27b4b7c726e2be9323c8df8f22f6e5db21d2f2f32180f9bf5a87c8e559b5cfb15891dcc957bfe3951de79abb1d95a187569bf0ad1340ec0bc50302550016470117dcaed719d99a9d0209d08f32a80e001847010b9886ab013dfa0bb40303008903030f000a2801061a01040314b8b8b118cd9dbb0209999331de0304008900000000180005010103070200140101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block21 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block20 (.nil))
      9 1023 0x1a49da3014c8c0bfc0303008903030f00070182010904af0104030eb48fe7ef0689dcb5b3068bd7d0bb0eb8869dff01f7bbc4e10aa3ea92a50aa5e5adad01fbb1faf10aabd6fec50281a3cc8902839ee7910aafcdb4d50ec5e4dbb7069bb1a8fb069dacc4830ec9db91c7028990b8a90ab5bf85ed0ecbd6accf133eee0af066000e05980105720106058e01b6b0d7ad01ebfae0f9578ef4910cd8fddd0392b882c302c8828c8f01b3969fa768e0a8f304cac6d8ef048090e2bb02eba4f5d302a0eeff9f05a6ce848504dc988dd103c7aca0e902fcf6aab50682d5af9b05b89fb8e701e88abdcd1304b3d220c961000a01ce01070100090688010197afcdd96ad185dd1193f5e502a7a6b5e947cdcdfd1aef86810284a2fe8901d7c4b68d1fdcce8f02b5ef8e9301dcb1fe9b01afd3b69f0292ebd6b301e68d8eb7018ccffebf5ff1b6c373a7d6fb46c98eff02affd878702839ebf8b23c5d79f02b9d897a301e09b87ab01b3bcbfaf02bec5dfb10291e797b501b8aa87bd018bcbbfc101eee3dfd501c28597d968c887e13be9bfe501c6f2dfe7019a9497eb40d787f313f8bff7019f81dff972a397fd01fdacb7ff2741d40bf50302008901be0006790106d40384008212c4a2e0990fa2f28ab508e090deed05bee0898903ee87de974cd788b30ea0fe9ceb0affcdc7870eefe2da930bceb284af058bd0d8e701eaa0838319c7d891118f9fc2ad0accbe96e507ab8dc18105dab5968f02b984c0ab68ac95b91357db0d8e03020089030300006f000801dd01030303f602ce008211a8e2b19d2895f4fcb123b6c4f2d907ea829ded1598b4d5d12c85c7a0e527a697978d0bd9d4c2a130ad88b7eb14e0c5e2ff108195d9a726eea8a4bb01e385bc9f18d09887b313f0e7fddb2addfac8ef09c2aa858720afbcd09b1bd08cc6c303c9f1d70db1fca9bb249f8ef4cf1fbfdeeaf703f39c968b28c6d08bd50cfa8db6e9089addad911f87eff8a52cb6a2b08910e9dfdb9d0c8aafd1c522f7c29cd91591a0f2a32bfeb3bdb7279f83b3df0bd2c0def330a5f4d4bd14d9b1ffd106f390d59b273bed0aea030200890403000001d700071601e502a60082030302c8029c008203030000000003030287028100820693ace6f711d0bbbdb31cc7eaab0bd9d6c0e708c686b19314839587cf02cfa1b4c70e8cb08b8309dfb396a10185b9acdd03e8ce99d50fa5dcf0910c928ce0bd03b892f6f9069ba7e3f111d8b6baad10f7bff4f5089dc68bb10b80daf8a902a6e18ee513aa99bf910ad09fd5cd0db3b4c2c504d9bad9812cbde49f0be9ccbadb0ecce1a7d305f2e7be8f02df97aebb0e9ca684f710ffbaf1ef08a5c188ab03f8c493c90fb5d2ea851298e7d6fd09beededb90591f0f8d710ceffcf930ca282dab1270498d820b80302008901e6000f0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block22 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block21 (.nil))
      15 1478 0x397969307d6d4ff05c0d995035d930cde0303008930f9ab9711858fbb17f88c833edfa4a70bb7bcb9329ed4dd3991d1a5199db5c9078f92fd2df6aba134e9a7e914f58c8d28a8d89f08b4bcc30fa7b98b368ed1af02e6e9c129ce81e53d81cdf713458e0a650005048f01129bc8a6d6af0bc0aea4c0cb16c3f88fb5830fe8de8d9f9f06dad9f1d2ab18b9bddedcc70b8389dab0ff04a7efd89b9b7aa2d790a912d986c49ac505a2d2bfeefd1781b6acf9990df3b291aca50798988f96c1129be1fa8af90bc0c7f7f5950fabd396c49d08d0b994aeb913d482ffa2f10cf8e8fd8d8d03eae4e1c09915c9c8cecab5089394ca9eed01b7fac8898916c4abb69e970fe991b488b302b2ddafdceb1491c19ce7870b83bd819a9304a8a2ff84af0fabece9f8e708d0d2e7e38305a385e6d8911781e9d3e2ad09cbb5cfb6e502f09bcda18117fcccbbb68f11a1b2b9a0ab0df3e5b895b92724a807fa030200890d81acb9b30c8e828ce70aa7adb3cf09b483878308faadf0dd088783c49106a0aeeaf905ad84bead6cb0dfb111cff3b2e50fe99ed9cd0ef5f4ad810ebc9f96db0dc8f4ea8f0be2a090f70aeef5e4ab0ab5a0ce8509c1f6a1b90988a18b931370e10e8202d5000601b6010805880179bcc3d762ecfb9335cdea8b1efea1c75ed4f8f34885b0af1ae69fa70496d6e351a193c13ad1cafd0db2b9f501a7c7b3b136b9c8dd1fea809901a3afb191018cdfe8cd6ab395019affacd16de09bc95790d3850196e7aab1018097e1ed52f8d0e53ca988a10189b3c4ff72e3fcbb45c4ebb32ef5a2ef6ecbfa9b57fcb1d72adda0cf148dd88b619894e94ac8cca51da9bb9d06d9f2d953e4afb73d94e6f3018a9fa3d127398c09fc01a8000606b50108d102f3008221f1b2b9df2adbc4edbb1096d994f31980ebc8cf18fab78b9b21e4c9bef7079fdde6af1089f09a8b14bef9b3f91da98be7d502e4a08f8d0bceb2c2e90bc7fe85b514b290b9912686b5a0c902d7b794a525f397e8ad02c499dc891498bec3c11d82d0f79d1cfc9cb9e925e6aeedc50ba1c394fd148bd5c8d918c0dee2c721aaf196a306e685bddb0fd097f1b70fc9e3b48318b3f5e7df2a889acf9706d99cc2f30b8ea5dce113f8b890bd25ccdcf7f5029ddeebd106d2e885bf0fbcfab99b13f283d389274cfa0bca01ce00060391010000020006160104c902c30082030303fe02b6008203030011000501f60108eaca88fd0a8bd6ab910ccdeeefb90deefb91cd02bdcbbcb103ded7dec506a0f0a2ed07c1fcc58110fdf9968b4898b89f038ab0fcc704abbd9edb0ad0fac9bf0bf286ebd30eb49faffb0fd5abd28f0fcdeab0a710eef6d2bb01daa296e302fbaeb8f709a0ebe3db0ac1f885ef0d8490ca970ea59cecab068aacbdb507abb8dfc909edd1a3f10b8eddc68511b49af0e97eba92fd03c0d2d7a504e1def9b90e9ddbcac30fbee7ecd72a93b0ff01cb9fd3930b879ca49d0ca8a8c6b1048db897bb2705b1fc22d5030200890000030302bffd8db8cb0102be849a028aa70303008901e0000501010902f3010401000902db0106a702e200820303080008710124bdabf1f11abcf194ad06bbfbd9a527edc8cee10d94a7b6bf0393ecd8fb1ac4fef0f310c4c493af09f4a692db2ba5f3889717a4fdcd8f0da4c2efcb1dfda9aaa913fceecce52bae80e4dd21adc6879906d4a4eef72885f1e4b30dacd0cc911301a9d711ac03020089046a000701e40145d6d5ad3cd8a9b95f94a7e7389993bf5ad591ed0501a2a9118503031c000601aa011bbe91c91d8cc4cd20a9aad521f7ddd905b2dbc907818ecd0a9df4d50beca7d90cd3c19b0ea1f49f11bedaa7138d8dab1b958cbf1ce3bfc32080a5cb21ced8cf13cba1e31599d4e718b6baef1a84edf3228ced8723dba08b02ab84ef03f9b7f304e0d1b506af84b909cbeac10b9a9dc513a29cd914f0cfdd188db5e519dbe8e91ac382ab1c91b5af1fae9bb720fccebb21e3e7fd23b29b812499b4c327019ce110f2030200890303070003030301ad00070c010303030304000a0a0104030303070500160101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block23 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block22 (.nil))
      10 1210 0x100e01060a010706e501030702000503b5010403000017b28be333fffdd72ac0d9bf04b3c3b3348880ad0dfaeaa104bbc6892189b7fd2ad8e1c104cbcbb53de7af9d17da999104d3ce8b21a1bfff17e29be734b08ddb21a9c2d53df7b4c92af0e9c31349a40ba6030200890efdc0f9eedb16f4bff8e9a70fd9d5d69ebf47ecb4d98b1191ff8efe87028095edb8d311ee93ebadeb02dcaac9e8b706d7ea89a5dd0ecee988a0a907b3fee5d5c10faafde4d08d08eca89eb58910e3a79dafd509c8bcfae4ed11bfbbf9dfb90d95a4c8d3e1158ca3c7cead0df1b9a583c515e8b8a3fe910fa9e2dde38d17f9bc9dd91085f7ba92f1748e98cdbd04efcdd88ae30ce6ccd785af05cbe2b4bac70dc2e1b3b59307848bed9a8f0efb8aec94db07e0a0c9c9f30fd79fc8c4bf13d2df8881e504c0f5e6bcb114aef3e4b1c9059d8ac2ec950998ca82a9bb118fc981a487158b88c0e1ad2726c008980302008908a3f3caaf5beecdf302a2c6d4fb0bb1a3d8bf07cda19aa1059c9de501cbf4a4ed0adad1a8b1069ffcba850faed9bdc91ecfc4d109adacc89505c9aa89f70ed8878dbb109edf94c308d6da988704f2d7d9e90e81b4ddad0a9db29f8f1377c80eb703aa000601bd010a05f501018a8cf0a303afb78f43bbece763c287d35cfdb9ef7d83d4db16acb6b336b2d19f46b5ded566bbf9c101a6c8af991feaf68519a6a8a139acc38d79b8f8e50199bf93d165eb8fb90185f1aaa51f9a8bfd3fa0a6e938dbd98558e1f3f10198eea9c91290f0b52293fdeb429a98d70182a6ceaf01a2ace99b019be89bb7158ae2a3559797fb759db2e70185a0c09d01a5a6db893ecfbce15ed5d7cd6ed8e583018edeffef019ee28da5273ffd0aa203020089030315aa0388008228c5bf85cb15cfa287d719bbdd8bef06c5c08dfb25818e98b7128af19ac315f7ac9edb03818fa0e7239ef5e1ed10a8d8e3f9149593e891019ef6ea9d1fdac4f4d90ce4a7f6e510d0e2fafd27b3bafd8918d1e39ab105dbc69cbd09c881a0d520aad9a2e1158db2ad9d029795afa90683d0b3c11ce6a8b5cd13ab99f6d334fcf8df04a1b7fcf71b848fff830fe6e989bf26c9c18bcb5d878fe317bfdf91ef0e84d0d2f524e7a8d58128d3e3d99915ddc6dba50ca2b89cab2385909eb719ca81dfbd27569d0bf6030200890403000003870006160106d702d20082030305c002c40082030300000000030303d002a2008259a8f7c102ce9390e506b7e7c3ad08acd1dcd1019e82db850392ecf4a906fcc1a6f108f1abc09509ebe0cce70be0cae68b0fca9f98d368a7b1f70ab0bab0ab0ca5a4c9cf108ef8fc9701ad8195bb0bb9edf7b30daed890d741cac39f02b6b4dcc30bfec7daf70df3b1f49b0186a4a6e302fb8ec08703f5c3ccd905eaade5fd09d48298c50bc8ecb1e904ba9db09d06af87c9c10a98dbfc890c8dc695ad0d87fba1ff0efce5bba3028fd7edeb0484c2878f04fef793e106f3e1ad8507ee96b9d72706859723d901e200067801030335fa9cdec702a4b8bdd9ab66a6afcef3079da8c9d77ebcb987891fb3b281ed01aee8cbf7b54fdfc4f299028fc0f1d88d01b0b7ead2f102bfed84c8b901e0e3fdc39d0abbe680cf01f8fa86fbb33ae7f8f0fb02a9a699ebdf52fe82a99102c1bca3a3f56b948be1a71302e4b1df02929c0302008976000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block24 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block23 (.nil))
      10 1179 0x30339e706930600060a0123d203eb008206000e02cf0118f686970be592bb26f2cb8319e1d7a713999db90688a9dd2195e2a51484eec907dfcbfd2ffdf8a115dc90e908cb9d8d0282e39f2aa18fc30fffa88b02eeb4af31d59ac124c4a6e51dfbecf71347b20abd0302530005028f01830398008203a0bab69f0198e5daa30ab5a4a2ab08adcfc6af07a9e598b105a290bcb50192e784bd0cb6faa8c10290d2dcd508fe80d909a5bcc8e1079de7ece50699fdbee70492a8e2eb02ffaaf30ba792cef70aa3a8a0f9089bd3c4fd0797e996ff13609d0c956700060485010a01820105720105780104cebacebd02cddaabc903f7a9e5e101f6c9c2ed03cbe1b1b301cb818ebf02f4d0c8d773f0a5e301c6aef79f04f0ded4ab6f9e8ec30499cdebcf43d5da9503ee85b7a10597d4f1b90396f4cec504ec8cbd8b02ebac9a9704c0c488dd1306f0d924b862000805d3010303070000000600080381013ab0068200822081d3d5014a9d0bbc0f000601910123a203e4008202ccb4e1c904949796a507a3dbffdd08ebbeb4b909cfafcee70b979283c30ea6d6ecfb0feeb9a1d707bec8e9a30986ab9dff0c95f087b70dddd2bc930ec1c3d6c11089a68b9d03828eb4d504c9f0e9b105ade283df06f5c4b8bb07d9b5d2e913798e0ed36a000602eb010a05b9015593b69552dbc48951bfcb830346d40ab603030089030322d40394008216b5a6848d06f2c186e110a5deac8962f9aedd0486cefc811cfcd19ed526afeec3fd16ed89c6d123a88ad7fb13e5a5dacf1d98c2fff70dd5de82cb10f9b3cfef01b6ced2c30ae9ebf7eb23dfee9abf14d4ecdfd7059287e2ab0ec5a587d327bba7aaa702a695d7cb1b9c97fa9f24cfb59fc7158cd0a29b21c7d1b3c51284ecb6991bb889dbc10bf5a4de950f98faabb9288efcce8d0989b2d3b521ffb4f6890681cee7b31ef7d18a8728aaeeafaf18e889b28325a38ac3ad15e0a5c681229ba6d7ab275f9d0c8d030200890403000001ec000675010bc202db0082079a90e7b10999d1aced038ab8cfe50589f995a10689d9b7ff088999fdbb01fa81a0b303f9c1e5ef03e8ead99b05e8ab9ed709e7aca9cf01d8d3878b02d8b3a9e904d7f3efa508d6f4fa9d489bd7d901c7fbfab703c7bcbff304c79ce2d11334b608fd030200890303000000000303059b93fbc70fcee8a8c30488d882bb0ebcacafb701e3e090a30c97b4bd9f51a497970b84f8c4930893b4bad102b0aca7cd0780f8c1c5019df0aec104dc80cfad0f8fd4fca903c9c4d6a10dfd99839d0e83f5b8e508a0eda5e10cf1b9bfd9078eb1acd50accc1cdc104e9b9babd09ba85d4b503d6fdc1b165b9b7ef0b998de4eb0fe9d9fee30a86d1ebdf0dc4e28ccb07e1d9f9c70cb2a693bf06cf9e80bb03ddd9f6f90e91aea3f502cb9dfded0cfef2aae90a8daea1a704aaa68ea301b8e284e12706d5ef24a002bc00067d01030301d1c2a4d6f1029fcd94aead789cb9dda501c6a7a9b4e101edace1a0bf02bbb7d0f7fb019486f6a6f301e291e5feaf02a581dab3db2fc6908b9701cbdbefba8f0299e6df91cb02c0ec96fda94bb0ccd4e501e7c6ac83dd02b5d19bdb99199099c6f7679b899eb3018ea0c18a91130389cac80296b9030200897b000f0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block25 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block24 (.nil))
      12 589 0x30332af07e8008208000601010c03b00109c8a7ed1292d1b923a7a4d12bf1ce9d3096e38308b2a3cf19c6f6e72291a0b31cd687af25a0b0fb06869b930ed0c4df12f5d9c51bc083912cd4d6a904f096f50995abdb11dfd5a71684ea8d1345d10b8151000669010aa0bae7c509babc98b107eebefa890788c0aaf54fd3f3ab0bf5afc4970aa9b2a5ef09c3b3d6db05c5bacaf704dfbbfbe30393beddbb02adc08ea70880adf6dd079aafa7c905ceb289a104e8b3ba8d0abba1a2c309d5a2d3af039cb69be5135ded0ce463000603a6011601e801068702c6008201d6f8f3ef0480b791b303e8a98cbb01a6dce9ff02bbbbf8e104e4fa96a504ccec91ad028b9feef10484c282c501c2f5e08901aae7db9103d4a5f8d504e98587b702a7b8e4fb028faae08304b8e8fdc762bdcca9038bfbe9ed04a0daf8cf130898b026a50302008900004cf188890180dde2e512fa989d46e6f2f901cbbbe0a729ebbb830191c4f0bb01c5b1cb971dd790e351c3ebbf01b99da0f717ccfbd3019ca1e98101d08ec3dd62aaf995019697d3f145afc19f799c9bfb28b489a91302e5c516ae0302008901ce00071001080c01090e01030100051e01051001090e010700030300090c010a14010403030322fc03b2008203030c000a76010ecac4f9f902bcf3929506f0b4dfcd17b1c894e90383acd2b713c4c087d317f881d58b0beaafeda708c3e1a0b31984f4d5cf69d1868711aae4bba319cbae95f10dbddcae8d11f19dfbc505e3cc93e10e8495eeaf01f6c486cb0a978de1991302b28e15af03020089040307000403076f000e0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block26 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block25 (.nil))
      9 1067 0x3032bef09bf008203030303218804f5008202ec8ffbe3098999d5d707ecec89bf33b4e3b30aad9a90ad02f3e2eaa101d7b59e8907f4bef7fd0bd8edb9c1049fb693b5038388c79d09a092a19105c3b6ce8b0be0c0a7ff0ac492dbe7038adbb5db0d84c0e2d505cb89bcc901eeade9c3136f8c0ff903020089030300007d000a01e60135d704e30082030322c003f4008206a699f1cf0ed69b90eb1fb69dcfa305cdfcaebf0da5e08acb15d5e1a9e7049dc1a89f0ccdc2c7bb21f1d4b7890889b396a518e9b5d4dd2199b6f3f906d8f890850f88f9afa11fe8fbedd90680daccf514d884c1fd1d8885e1990bcfe5dfd113ffe6feed1bd7cadaf901efa9ba9512cfabf8cd1affad97e90e8b9cc7b716bb9de6d30582fde58b0db2ff84a7158ae2e0b31dbae3ffcf0c82c3fe8714b2c59da307beb4ccf10feeb5ec8d20ceb8aac506e69789e11c8aa8f9af02a287d8cb17c699c899275cf90d9601d6000605c601000002000877011eb903a0008203034be3b78506b188e9f16fc2afc906d4e7e2b50181b1ebeb06e6d79ed701a590e4af078ab6979b01ecced5b707d1f488a30290adcdfb07f5d380e702a29d8a9d0887c2bd8902c5fc82e108aba1b5cd02d7ebbf8308bd90f1ef02e9dafba5130f849b36b56b000a01fb010303078edffbed0386a990c101828ddaeb0308ffa427b9030319000601da014cf9b2a947c9c4853ce9e7bd37b9f999019fc0c287019a90d3e3018fb0f79b018a8188f76f91e1c369e1f39f5f8296d759d2a8b301c1d8f1a101bca982fd01b1c9a6b501ac99b8913ee380ff39b392db01a1b9dbc91303afd917dd0302008945d1be8a9b3d9087d2af2c8d9ae2d723cbe4aaeb1fab898ef516e9d2d78905e6e5e7b1028ee7c3afc501e4a0b398a901dbdefce0bd01cadc8ff0e501c29ad9b8f901bdf9fe9d8301b5b8c7e59701a4b5daf5bf019bf4a4bdd30197d3c9a1dd018f9292e9f1018af1b7cdfb1304a5deb102aeff030200890001d7000902d60111c092c124fba7d111b2dffd24edf58d1197faf524d39085118ac8b124c5ddc110c7cbdd2482e0ed10ba999923f5aea9109fb49123dac9a1109281cd23cd96dd108ba8ab23c6bdbb0ffdf5e723b98af70fe390df239ea5ef0fd5de9b2390f3ab0f92e1c722cdf6d70f85af8322c0c4930eeac9fb22a5df8b0edd97b72298acc70da1d3ff20dce98f0d94a1bb20cfb6cb0cf9bcb320b4d1c30cec89ef20a79eff0ca98d9b1fe4a2ab0c9bdad71fd6efe70c80f5cf1fbc8adf0bf3c38b1faed89b0bece9e91fa7fef90bdfb7a51f9accb50bc4d29d1effe7ad0bb79fd91ef2b4e90af4a3851eafb8950ae6f0c11ea285d10acc8bb91e87a0c90abed8f51df9ee850ab7ffd31df394e30aaacd8f1de5e29f0a8fe8871dcafd970a82b5c31dbdcad309fbdca11db6f1b109eea9dd1da9beed09e7d0bb1da2e5cb09e0f7994f038cff1794030200890403070004030702cd00080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block27 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block26 (.nil))
      11 824 0x40302000604010700030327b00b870082030303031fae05a700820587f981dd09aafcb1e904dac7d28108fdcb828d04c3eefa9308e6f2aa9f0496bdcab708b9c0fac303bbdaeaff07dede9b8b038ea9bba307b1acebaf02f7d0e3b5079ad493c102ca9fb3d906eda2e3e502b3c6dbeb06d6ca8bf7029cee83fd136cd5109f03020089030300000180000a01e60133d905930082030321b6049300820ccfe5d1f11888a1b0d50e81848e9d19b9bfed8110e3c186f51c9bfce5d91294dfc3a11dcd9ba28502b1a4b1b70de9e0909b03e2c2ede30f9afeccc706c4ffe6bb11fdbbc59f07f69ea2e713aeda81cb0eecb6d0c31aa4f2afa7109dd58cef1bd690ebd313809285c71eb8cde4ab14b1b0c1f31fe9eca0d704cdf5b0891086b18eed05ff93ecb511b7cfcb9908e1d0e58d149a8cc3f10a92efa1b915cbab809d1ba7c8efcf05e7efeeb31cd8e7abfb07998eaadf0cf5ac9a9118ade7f8f51e8a85e8a7275bf10db6030200890403000001de000879011df403b60082030306cf95f7bb02adc282cf02889fb0f70684d0d48b0882e9a5d503e195b0e903bbf2df9107b8a482a502cc8aea8906c8bc8d9d06a399bbc50281c5c6d903ffde98a307fc8fbbb707d6ece9df03b598f4f305b3b1c6bd0191ddd1d1038ff6a39b130ec99937b903026f000802cf01030307a302e9008203efb7adf305c1fa939f08e6ffddf70ab9c2c3a305bfd4fdff079297e3ab0ab79dae830c89e093af0cf381c68501af88ebb104d48eb68906a6d19bb501ace3d69102ffa6bbbd06a4ac869507f6eeebc104cd9ef6a9069fe1dbd509c4e7a6ad0b97aa8bd9069dbcc6b507efffabe10b9584f6b90ce7c7dbe53aadcebb028cf0b3e705b1f5febf0784b8e3eb028acb9ec703dd8e83f3078293cecb08d4d6b3f709bdf7e6cd0b90bacbf9019f84d6d102f1c7bbfd03dae8eed305adabd3ff0696cd86d52708f6ba2898030201d20006750164f3e1a932c3b78501a39fe2bd70efb89901c2b5e387019085b8e32ba4e49b01ceb1b9f701a7fce6c375ccbc9f10ebe7d701b3f8bdb33081e8a101d38ebdfd6eade9b53bfdbf91018dc3e9ff5b93bfdb01acd9eac91303c19718d10302008901ececaadbc50104a6f9ea02b4dd030300897100110101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block28 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block27 (.nil))
      13 504 0x403040304050005040103010005018e0105140109029b011da105a80082030308000a760104d8fdbbf90fbdc5b895039f8cb2cd0e83d4aee90afc868db704ece9cad309c295848b03b2f8c1a706ceb2f1b33f96aecf0594c1e8870ff989e4a30cf1bbc2f106e29f808d0bb7cab9c505a8adf6e102a0dfd5af0d85a7d1cb09fdd9b0991303f2971bea64000601930107000403070500091a011fb20ec8008203030800080185010a7501040303cfa4bcdd0aacbfc0e902fabb898109d7d68d8d02d086af9309ada1b39f01fb9cfbb708d8b7ffc351ca93ff07aee5988b0ab2fe80a306d9fbe4af0a88c9a6b506afc78ac109b3dff2d905daddd6e50989ab98eb05b0a8fcf708def6befd1359d60de30302008904030000006e00080c010301000801d001030303d3e2d9b71eaab8db01deeaf7a302bf8b96c764af869901c4cfa5bd03858fe48503e5b083a903b0f8dfdd049198ff8101bc80fdc9029ca19ced41c58cbf01a1e5abe302e2a5eaab03c2c689cf01e7e9f9a102c88a98c56dae88971308f4e229a1030200890000000008fff2b91ed1b3d549f4b68d5fc5f7a96aaed7f7018080999301aba39bcb01c0f4dce757cfa2f36da0e48f0198c3e6c701ae95a7e301b8fe88b101cecfc9cd24b5cc853a878da144efedef5ac1af8b65aa8fd91303dcd519fb0302008903030701cb00140101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block29 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block28 (.nil))
      11 379 0x30303030400080182010a7201040306ffd1cf8b3be8d3df05e0b5dd8708b2dca1db0590e7e48507e38ea8d903f1cbf28106c3f2b6d501b3948df90485bad2cd13f89bf502e69ee0c908dab9e2f30296d0e7c707bb9df0ef77b4f5c306ebcff7ed27e6fcc1069c81feeb134cff0ed80302008904030000006b00070c01030302000801f301030307f503d5008234fbf5a784814bf2f8d4d6fd14a0cea0fcf52b97d1cecff136d393a5b9af4dca96d38cab15f7ec9fb2a32ceeefcd859f3a81cfa2a48b50f8d2cff78719a6a89c9cff309dabc9effb3bd8eda0d9b952cff0ceacb51afdc69ad2ad31f4c9c8a5a93db08b9f8ee754a78ecce1e35fe2d0a3cba11308a7d02c8001800006670106010005670101c49cabe975da97c501ae92eefd5fd0dad938afd0c701bfaabca322a693db01a9a0ffb701cbd09a837d8e85df01b5c6dd976784c8f33fe3bee101c6deaabd29da81f501b0d4edd10189b3e3bf3af1cf9b13d0c5891303f4c21dc30302008903030762000e0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block30 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block29 (.nil))
      12 552 0x30352929bcd0289b4dc9101ceb79cff58bc9edb1dbedfc90503e8cf229d1e00075b01050401030307000000060005010103429a09e90082030300000b000a1c010303198b06f20082030345da06aa0082040300001400081f0118f4058b0082030301f8d590f1010cb0e23dd3030315000803b1010303088203f1008201d1f192f905f1c4effd03daccaa8507faa0878907ec82d89d01b5b6b5a109f4ddefa903be91ccad05cdfbbaef09edcf97f307d6d6d1fb01a08aaeff0191ed809305b1c0dd97039ac8979f07ba9bf4a302eff08adb078fc3e7df04f8cba1e709989efeeb098a81cfff02d3b5ad833cbce78b04dc90c48f06ebfab2d135ae8fd508f4d5c9dd02be89a6e102afebf7f506cfbfd4f904b8c78f8108d89aec8511e4dac704b1b8b7cb029abff1d306ba93ced708c9fdbd990293b19a9d04a39b88df2707fab92cd801ce000801d901019db7e2b101cbe1cbed52f89ee50181a288a10198b6fcff01c6e0e6bb4df7b9b37ca1a2ef018eb5b29b01bcdf9bd743f5eecf729fd88b0189b4cce901b7deb6a53ef5899d6d9ef2d90184b3e7b701b2ddd0f301c9f2c5d11303fdd81eba0302008925e5bfcecf01aabde3a19308f4aac69b018dccce98df659aa0828114b5c3d4c548a98af9cd01cd81aecc910ec6e0e8e501939f84bba901c792cbe0b176adefb2f54dfbc19c9701d2d3e4eedb318aac93e301b5e2cfe6a7018db0a1cfc93ccbc5a28d1499978baf1303f9dacd02d7a10302008901d500130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block31 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block30 (.nil))
      12 1361 0xc90eeccdd0aeed995f108aaaea899078898f1ad5daddf911592b1a8a512ce86bacd11abf183e105ef99e8ab04cd84b1bf0288d9c3e766c48cfb1092f1fadf0ef0dcc3f30cacb1d69b0b8a9c9faf0f83899fc70de0f3e8db0b9cc8fb8309fab3c49703cfc8b1fb02adb2fb8f15c0a18db7149e8bd6cb08e1b4bb9507bf9f84a904faf496d103d8dedfe513858ccdc911e2f796dd0f9ecca9850dfcb6f29902bfdfd6e3019dca9ff714b0b8b29f138ea2fbb307d1cbdffd06afb6a99110c9f88ddb2704c9bd4fbd0302008901cf00061f010cc808f300820303019db0d49901078ea644ba030315000a06ac0106ce04f0008202e8e1a8e10391838f8503e1c6dbcd0489e8c1f105d391c1a505fbb3a7c906cbf6f49106f498dab50788a9cdc707b0cbb3eb08818f80b308a9b0e6d7019ccfe68b01c4f1ccaf0295b598f702bdd6ff9b06f1b097930799d1fdb707ea95c9ff0892b7b0a30185d6afd701adf895fb01febbe2c302a6ddc8e702baeebbf902e390a29d03b3d3eee503dbf5d58905a59ed4bd05cdc0bae1069e8487a906c6a5edcd06dab6e0df0782d8c78307d39c93cb07fbbdf9ef088fceed8108b7f0d3a508cc81c6b72705c7c031cf01cf000801d4014486c5c13f85d2bd3583ecb53082f9b10198a0ffef0193a08ceb01899ea6e301849db3df6b98f4cb669881c75c969bbf5795a8bb01bfb3aef901bab2bbf501b0b0d5ed01abafe2e93e90e9a7398ff6a301a1adfce11303c6e425c70302008936e1a1f7a74bdfd8af8b75dcc59ed3018adafbd6b73ebdb2f2a953bbe9aa8d7db8d699d50192b78cd1b94df5d4e8ad62f48ba091018cf0f88fd901a1efaec7bd55d1e5e3af6ad09c9b930194cd898adb01a9cbbfc2bf5dadf6deb172acad9695268ee4b2871302edfad502fd9401cc001505cb018204030404000504010303070004d48cfcd7010395bc5580030300890000030303030cc70a86008203030bb1cbf0b70fb791dcf34af6d5eb04d0bcc2a701f4f380d305fab8ed8f0e85c4c687128b8ab2c3148deda8e1019c8cb59d09a7988e950dacddfad10ad194b8fd0ed6daa5b916e1e5feb103f0858aed0ecf89b9b512d4cfa5f103e8b49ee907edfa8ba50592b0c9d10997f6b68d11a3828f8515a8c7fbc1348491df04b9c9fe9b0cc4d5d79310ca9bc3cf0deed281fb11f497eeb70387fce7af078dc2d3eb0990a5ca890d95ebb6c515a0f78fbd02af969bf904b1f9929708b7befed30abaa1f4f12707bed24da101e800067701087501118808d3008203037491828b02f0c7eadf018bcbe487038882ccdb04869e818524eb91d9049dd8e3813ca5f3d504cccea6f96b9bb7cd04e48988f50182d699c90280f1cdf303fda8b6c70298acafef0494e398c30592fecced01b1cbddc102afe791eb13098bff42c669000a02ce0103035acdc1c301859499af01daa1c9870284e8a0f303d9c9d88f048490affb04d99ddfd30583e4b7bf4e8083b578c6dba101cdd48af901f89ae2e503ccfc9a8103f7c2f1ed04ccd0a1c504f796f9b134e587995fabdf8501b4b98edd01deffe6c903b3e19de503dea7f5d104b3b5a5a904ddfbfd952897c98b52dea0f701a7ebd0cf01d2b2a8bb03a793dfd703d1dab7c304a6e7e79b04d1aebf871bca8afd4690e2e9019b9e92c101c5e4eaad06a68ff6a306d0d6ce8f029af29a852706bdd3309e01c2000801820177c9d6a90103e78823be030300897dcb9498d501afa0e495815b91ce8dd9018ce79e8a8549f4eb889b7bcabb84c727bba4fd9f5990f4f9cb019a82cee7a7149de8e3d377c988dcab01a99ed8d8d766aca5d6ed019881f5d39943f2dfcbf175c8afc89d32d5fcc6b364abccc2df21b999c0f513039ee2a002f2c3030200897e00130101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block32 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block31 (.nil))
      16 221 0x50901820402000901ae0101d8be11aa0082070007019d0107019901728451f20082048fc7d2f106a0849dad029ff7f9a504b0b4c3e101a8908cbf03b8ccd6fb07d9c5ebf301c8fcfdaf03faa6b8db068ae38397028ad6df8f049b93a9cb0192eef2a903a3abbce507c4a4d1dd01b3dbe39906ccbce4f73bf3f6b305d4d4f891130386de27f003020089046f000b520102ebf7948b0103b9d250a10b00062501030303030400083101030306a004fd008201ed9b94a701059484328e030300890000000067bdedb90103b3d426a6030300890303072c001a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block33 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],403,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 258 0x30309dfcd96c1a113b3a6a0c507f984bbbb8b09b8e6ca80970392f7c3aadd051f890a9d030226000601d0010884d6a2c2e30df882fedccf0cbcc1a796a109c5bdf889c50889fca0c397051cff0a82030200896198d1feff03edb8fda8db02f7a8d3edc9031cac09fc3d000629010b86efdafa9d098dcf9294b10df0c3c388df0890feede1bb0cf3f39ed5e9051ae209e80302008903030cf4d5af81c50ba0f5e592f90d9ac5b8ab9703e0a7a1dbd305d9f6f4f3f1051a8a09e00781030200890000000056001c4e01030302e2b1d9bf03edbf8395021dad09fb06f81300061901020302fcbe9dbd048699f4bf021ab409d006ec03040089020319001b0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block34 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],391,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block33 (.nil))
      24 277 0x2f8bfb1c4e1038fcdabd285018599e3f0d70323b50ad1030200891884beb49901fda5a29d9d08f5fbe2b1b309c2b1aea9df039690ba8df50521f30ac43d000601a5010a8790e28add06a1ddb6c6f103ad85cbae9f0b9ab1ccccfb08a5d9e1b4a90520820ab12300085d0129b7d8c70de7f2ed021def0a950789030411001601a10116e593f509e29ae903a0dea30321c70abd1100061d0101fa90f0a2a904909cf587ed02f4c6fab2cf031fd90aaa1700063e01020303bad2dbddfb02eda6abbac702c6d093a8ed031dc90a8e030200890303020302b19e9b878502b9cbf0feb902bde2dbfa93031ba609f50302008902030396dbe48a8304a0d3aaa8ef04e5cf8db8a5031acc09ec0302008959002d0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block35 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨383,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 183 0x30301ddf5d0f98f01f6ea8e8fab0283a4acdab90325e90af1190006590101c8c3a8afbb01a48b97828703a3b1a2abad0323910adc1700061d0103f9ed9ea2c7049ac4acfcc304aaeff4a9c10321970ac91700063e01020303af8efdd0d504889d91a2c904b4e49b8bc3031efb0aad030200890303020303a6b5a4eaab02e3d0bfe4b702c29e8da1bd031cca0a923800061c0104979efbb3cd01e5b1ebdfa14cbba3f58b031bec0a8a0302008902031c00350101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block36 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨373,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 399 0x20301f5acc5bed703cdca8aad9302c098e0e4b10329c00b9d19000501ab01f2df98a4d502f88bb9b6c97daebde7c30328840b920302008909b3bcb4f68d48bbb89be10b9bc5ee87af08a2c5c4becb06e685afda990526eb0b830302008901b0f7fbf89903c0fbebd19d02c3e4d6f5df0325d90afc0302008907a9fa88b09101add29d96f502b8d3adbadb04ced5ce82a705d9d6dea68d05248a0aef7d00066e0109b7d0d888b5029ac4bf81a90392c5c882e70582c7da85e305fac8e387a10522890adb03020089020302030585d183c49f05fee5998afb0692fdf281b506bbafa3eea906cfc7fce4e3051fe50abe030200890bc5effceb02ced2d290f703f099839afd031f8b0ab868000629010a83dcdcdce10ca2b9a1fa850cd29e82e9cb0db1e7c4c8d70de1cca5b89d051dac0aa3230006280103e9c0bfc38701d1e4e4af8305fe90b296ad45f6f6e58104f2a2c4ccab051ccc0a9b03020089030305cdb0f1c6a909aec3808bed01ef90a5ece30b9f8c87aecf03dfd9ad8fc5051ac00a85079d0302008951003d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block37 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨353,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 266 0x2030203018cd6be8dc902c39482d88d039eb2e4fdaf032e9b0bd91b000801ae01030302a7d1ecc5910396b886eff503cdeb9485a70329850bab1900075601c8c1edabe5018ce5aeee992ef78fcfb30326900b951500061c0101da89ceddd902bbf4f89cdd69a6fdb49f0324800b811600063a01020302d3c2abd08b02f9b9bf99977de8bfdddd0321cc0ae403020089030302030ef4dc84f506b282efe90290d6a5a3031f810ac83400061b0141b680df936dc8e896bf03a18087b295031e9b0abf1500051f0103030302c5fab8f99b02b798c4eae702afe7cae3cd031ba90a9e0302008902bdf3ff95dd03e7d5feadf102c6c798b9fb031ad50a9907ae030200893b00510101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block38 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨347,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 271 0x30303030400057801eedbcca1cb02e8dbf6a0d703a5dc8ba09d032f820be616000801b301030302aaa1eeefa303d7c8feab8f02bdcd9bd9850329e00bb719000656012bd7a1c0df02ae80e389bb03af95c3ede90326e40ba21600071c01bac4e2bffb0186e6cee4c72cf7c4f6ed0324d00b8d1500063d01020301e5af81b4f116a68096d501b8e38187c70322960af0030200890303020301f7c5bdea8f03f5d3c7c4ab02dfe893a1b9031fc60ad43700071d01e9f4ffc1890492c7ca89cd04a6f0efadef031ede0acb030200890203030350aaddfea1029fa88491c55fe2d6db97031be50aa9030200895bb3ccafc703c5dea4ddc301979fb6f4c1031b900aa407b3030200895300570101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block39 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨331,1,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 554 0x4030ad5daa6f707bed496b3108df0a2910336fd0cb51600070384010303b28ac7b1db01ba84c395a70190d8ed90c93e81c1878d14d5eb82af0531a40c8a22000601c40113bc8bcce908ac84fcad02e481d48f032ee20bf514000501aa019bdfa995eb01b9eff2cdf702e9f0ead9fd032d8f0bea030200896de4f790b309cbd0d2b4df07bae9b1f09103999af0e6f50188b3d0a2a7052be20bda0302008910999194a7028ff6eeada3038fe5dcf9e1032abe0bd303020089059085a8d8af4ebbc4f3cb05b3d1c092e503f38e9ef19908d8a49a90b30528d40bc47c00066e0106c8f3de828b09aaf39693970298a6ca80d90adbf2f29bdd03c9a6a6899f0526b30baf030200890203020303d9c995eba108b188c7d2c50599b5e0f98b0adce8a0c69707c595b9ecdd0523ea0b910302008964e1d7d8d5039983988ac902b388cec3c30323830b8a68000629010981aaf3e3df03eea4d698bb0ba18ccd8bf501a4e1c7b2e908d7c9bea6a30521890af42300062901038f93e0e0b904f5ece8f2bd059ca6aaa09305e999acfbbf068fd2eea99505209c0aeb230005430103029be082c3c92ac0eae68d01c6deacf7af031def0ad40302008901a0c0afb6d10889e8af97b504e8b7ca929b0bbebcaf87e7089d8bca82cd051d910ac90302008903ce8cc2d18523f1ac90b90386a9eab093031cb80ac3030200890497befcee9703ab9fe48ad301b2bfd4a4dd08a9a0fad8f106b0c0eaf2fb051be10ab807c2030200890185005b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block40 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],333,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block38 (.cons rankNinePacked7V6component_35Block37 (.cons rankNinePacked7V6component_35Block36 (.cons rankNinePacked7V6component_35Block35 (.cons rankNinePacked7V6component_35Block34 (.nil))))))
      44 293 0x5889efb97088191dbd309bdcb8bf10338c10cb403020089040303bfb9cfad03c1bb828103c1e5f58f03c2bbdbab03c2e6ceb90536800ca707bc030200893e000802a5010000040304000577010302fefc84a8fd0a84f0969102eaf2a3fcdb03259f0ae6170006570101a788c3acc147cce680e517eef7aaf70322cc0ad21500071d019a8681caa501cac8eaa6d903c0e090acf30320d60abe1600063e0102030493b6eef9ef018eca8dab8b01f6a2d4a3d9031ebe0aa203020089030302030283a0bae79103d1e096d9f504b98084d3a7031c920a8803020089020303c8c4fbefd7029dbdd3c2930482aaa9ebb1031bb50a800302008973dcf8fbd901ccbb9da2dd01f8eaafb69f031ac009fa0790030200897500460101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block41 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨317,1,true⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 298 0x50197010302fc8dbac0dd038f84dba4f10398c0abd6fb0333bb0cac18000801b20103034e8998cdc5019f8d9aaef901c7cf9b9fd3032dd90bfb180006560101c6809eaca9029780e399ed5d80a188cf032aba0be41600061c0101b0fdf7cfad099edd9281019ec0bdabab03288c0bcf1600063d010203018186a9a1877ce187858302edd8d0d7810325b40bb01800065b01020302a8d0f1c7f903a0a695a7fd03dc90e797ff0322c40b931900071d0192c884abaf03d1be9092cb03f0f99686990321d30b8a030200890203030301b694d7bcd7019b8cb7a393039b94e5b6b1031eb60ae603020089030321eecab3bb03998fe0f68702c0c3a587ad031cfe0ad60302008901d5fdf1ef810397b2cb9da5029b8fa5b4b7031cb50ad007d00302008972005b0101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block42 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨313,1,true⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 578 0x303020302cdd9a3c2f106cac0e7dcd50487a2ca90fb08c8f4c9e9c70685d6ac9ded05348f0cb627000601c90101fbd98f9ddb01e3c8edb1a701d7c0dcbb8d0331ba0ca103020089019597e1b3a101b9c0e89ac501cbd5abce97032fdb0c950302008908f086d8acf902ace4b4b0fd06acf3fbc9d30496bdefcaff0896cdb6e3d5052ea40c855900056a01c6d1efc9d50289a69dbfc901ead0b4bac3032cf60bfd1600052701c492f9efed07c0cd8394c10895ac84dacf09beea87e6eb0a93c989acf9052aff0bee2200066d0141f5b3c08109bc93b5b2a503e2b0b9e5ab039486bcbbb7089fbfbadebd0528cd0bd8220006029d0102030283f4b2df8307a6a9a8f1ef04b6d791b58109f7c3e3fba50787f1ccbeb70525f10bb925000501b001aaf496b89f02cfdabceefb6ff3befaa90325850bb3150006290107d8b482edfd04fc84f09f9106bbe8d9a9ff09bbb0abbfdb0afb9494cac90522fc0b9c230006290103fb84bbdccb03b2a0dea7d705a39edef49909859ae08d9d0af698e0d9df05228a0b932300051d01030298ebf7b9fb03eeb68086c702d3af9baced031fcb0afb0302008903c2e0da9d930589c4b98cbf05aad588f4b105ecf6a8c495068e86f8ac87051ee80aef3f00054201e792c5bdaf01e6cd818ccb03b2dbfac499031e890ae90302008909e9d4d4c8870684e4c6c8830be69dbcadad0ac4cdb7d88103c1c4bd9dab051dad0ade03020089020303ccd081f3a50380b8b9c3d90199c5aba6b707e8fa9bebf30682878dced1051be40ad107d4030200896c005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block43 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,false⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨311,1,true⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 294 0x203020302d4ede1dd9f02bfebd6e7fb6acec7cda90334ba0cbb1a000901b1010302caf68fe4975097ffd8d301aac690b2f1032eca0c8a170006550148bdf9b7e35ec7cfc5cf02c7ea9aecc5032ba30bf31500061b0151e184a28f64b29fbcab02d2b994e9b90328ef0bdd1500070195010303cea1c5c7ad02ceb2bafa81028ebaf5d3ab0326900bbe1800065a01020302d1ec99dbd303acc0d294ff03d9eaeeb1d50323990ba11900061d0101c5eaacb2e501e4c081f19901f3eaecd0b30322a60b971700063a01030303a396bd8b9d01b3d2e3a9b13bf0f6b8bb031f810af4030200890303019283b9b6e902a6f0edcead62a5cf9a8f031dc50ae303020089020302d7e4c7dbab0193ab8cb9b7318eaee8bd031bfb0ad507d60302008956005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block44 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block40 (.cons rankNinePacked7V6component_35Block39 (.cons rankNinePacked7V6component_35Block41 (.cons rankNinePacked7V6component_35Block42 (.nil)))))
      15 282 0x60f7cbc901f2a4cd20a7eec35d9382af7bc8cca505469c0dbc19000801ac0119fad0f712f1bedb11dad1810facf5cd0e9687f30503ceb322f20303008919a1b28512dd99b51aedefa30fbb8d8d17cbe2fb0503b98a22ca0303008904abc4f9ff0cdaccefdb10f290eac9033cec0cf00302008904030fafa899c50188f4a2f90d9dbfd3d3033a920ce2030200896e0008010114019c01648afae32af2b4cf018397b7a10ea691c566cb949705419c0d8d1a00081c01118ffaa6b1128199ee9512b9e9d287033e9b0cfe03020089020300000303031f0005080110420117b1c8af15b89cbd11c5c4d90fcc98e70403a18c21d0030400890bffade3f5059281aae901dbab8ea30339c40cc303020089000002033600110101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block45 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨283,1,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 597 0x71c1a1aa8b30d2e9db970396f1f298d9109bcdf3dd02f6bad6b19f0539d30d8820000701c801bf9ab1d8f902ab99a0dcfd63dde09eff0336d90cf21500054201bcc6a2e09b02acdbd5cde702e4e6af84cd0334e20ce5160005019101dc88c4dbe303e5e6d4f9cf03fce182a9a104aad5dd88c504c1d08ab8970533980cd422000502c30193cdacaa9701b0ccb3f6d301bf8bf7dcf10331d80ccc0302008907bbfaf8e79f05f4bd91d9fb05d39dc0c2b50590de9e93a904efbeccfbe3052fc70cbd3d00066d0108d0aae6f0bb74adcca78709b0f9acbae906e7cfcea2ad05c2fadf968f052cf40ca6220006029b0102030a8fb7d1e6b105e5a1ddbe9506e1fef8f7bb08dbb9afea8709d896cba3ad0529f30c8525000501f001dac8bad6a502d0a684d2d9708cd6f0f30328fc0bfe150006290106be97efd8cf05e796959ceb0294dda59dc505bbd5a7fef901e99cb7ffd30526d70be6230006280103dd85a4d6c9089c8aa58d019f81e1c7c303cccd908caf04e3b2e7aee50525d80bdd22000601a00101c9d1c2dbd903a8debc82dd02abbba2d69f0322f70bc3030200890599c79fb7e14eeeaae18509a0f8d792cb03fbeac9f5d701a9a3c3a79d05228a0bb73d00051b01ccc2f3e4d5019d818dc6c902f7ffdc97c30321a10bb10302008901a692e9db9d029ad490f9b104a4e2b6b3df08b8ff81a8bb0ac38da6e2e90520bc0ba503020089020330e387e8d35ce5fb95ff02eeb7d89cd5031edd0b97030200890303078ac59d928705d6ebbe9a8302ae9789dbad04fcfecede8101d4aa9a9fab051ce60b8407f6030200890187005b0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block46 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨283,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block45 (.nil))
      26 335 0x20302030403040004bd86f1059be98506cfe89b01decdd70392cced0553dc0ea72100082d0106abb2a70cd6c4ef11cdbdf510b79e89049ceca515ae978f0993e5ab0386ccb90852910ea12500095801c9aaaf9301c1efc1bf01eabbe4b140cfeb95699c8e87054dd50e961b0008340103e5e5b5b503b0ebeea901a1f791e704cafcf38f0396af8ae302bc8896cd0187baaea12d93ba8b0849870def2c0008350101ea89f1d704adddc09304e3d68d9d05abcc9ed505cfc7a7b105e1c4ebdf0685bff4bb0697bdb8e90845d80ddf2d00087101028894abc501bfd9e8f9028f99ad97019bbcc7d301eafc8bf10543a50dc5030200890ef49bb304fc89912990a6db0342930dc003020089088bc98ee77cb8a9e30692d8bba10340a70db70302008903032a8ce0a5f3bd2b9bfe82bad10eb3ffabbe9b030391038202fc030200896d00161601020302001d0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block47 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨281,1,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 291 0x1e5cdcf99912e86d6a3f50189c0a2d1a7033a870d8e16000801b101030301af87f7b5990182dea3e29d02afc7c480df0333c70cda19000756018592f1ad8d029c8bb9dee15ed9939fcb032ff20cc21500061c017c9ea7daa10397d4c8fdc50187f1c2ff97032d9d0cab1600063b0102037cf5d29de301b0dbbcc3cf01caceb1d6c5032a9a0c8a1800065801020378ebb7af9d01f48ec7cdb151afc2c4bb0326fa0bec1700071d019ab9f69dab02b1e783c3b701fdbdca96bd0325fa0be21600093a019ff7f5fff3378c80d29f01b1dff4dbb50322a90bbc03020089030314ae85cfe702a0d6b8c6e303a6ead282a10320d90baa0302008902030303020302e9a18f8ec501d2e8aaf3f902cbc7b8a6d3031d810b8907f80302008958005b0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block48 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block47 (.nil))
      27 184 0x699e18706d182b306da9da506ecd38906f5edfb0562fd0f861900082b01020304030400062701038480fb05d8f08f0691d7fd0783a7d907bc8fc70552dc0ea8190008290103030303040061e5d7af4f8bb5cb20ccc7e501c7eddd990199aeefb30549ca0df521000821011edca1b558eed3a962c786a775f7eca37fd09fa10546970de5030200890203000026c1a1df37bcc9bb12beede90343e30dcc0302008904370005040103030200161601020302001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block49 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨277,1,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 594 0x1d48fbcedc55af4acaef906999c8caf971ea6e48fd305dccec48ff1053af20d9a21000601c4017294808af765f4def2b302999fdaa6910337f10d840302008959b9e7e5b502b3b59bf2a901e485b4e0e30335f50c2e000601fe01e38bc0e8ed06e289dc91c107a1f48badcf08a1c8e9e5eb08e1b39981f90534a60ce6030200891affe2aff97ac1e7cffd01aaa2ea9fff0332e20cde03020089079c8b8eb9f1038c84e1cfd505c087bf8dfb018481cb9ac703b884a8d8ed0530ca0cce6200066e0131e79c919502f2de86d58903a89cc38b87049399bbf78304c8d7f8ad81052df10cb7220007029a010304cfbee0cebf03b3d294869b089796e79a9507e39da3828902cbdf8bd683052ae80c9624000501ef018bb0e0bc8b03a4f6e99597029ba28dd1dd0329ee0c8f160006290106ce8cf282c104a89b91fee5029a84a680eb08acedf5f4f7069ed789f6fd0527c20bf7230006290107b09b9da3a701d4cab4d8a305faf6d6e18d048786b3f2e108adb2d5fbcb0526c00bed230006019f010184f386fc97038490e690d3029bf6b6daf10323d80bd3170005018201fcd6c9b78f01da80c485ab0580f78efd8548d5c1acb903efcc8ca4930522e90bc70302008927fbe7d7db5582c1b3a702d994f7d18d0321fd0bc10302008965d686d09308b6bfa48bbf0484eda2e5b106cabb81f9950298e980d3870521960bb503020089020302b3cb81fdfd0290c9989f9101ff88a3afdb031fb20ba703020089030304daf59ada890798def6a6cd04cbabe79e8308b7d3e48cef05eaa0d584a5051db60b9307fd0302008901ac005b0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block50 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block49 (.nil))
      29 389 0x1b9cebb2f10180b48cdcd52ae6d9c9c70330e80f9b15000a2d01048f8bb1c1ab06adddbad7b701afd990c0b904a1c8bed2bd05dac095dbbf05318e0f94030200890000290005290103020304030400058299a704a6e1f306d8fe9d03f9869906aba2c30555c40ebb2000082d0102ab9df70e80889b0ff8efa103afbe8513eabdad05a8a58b15e3a4b307a18c910853f50eb52500097801a1f696bd01d1e893d101d9e5e8bf01e9e1929b01f1dee789054fad0ea91d0008520110e2ad8314f7889f0dcdd39d1781b5ed0fd880eb05048abf258b0303008902fef18ff9029483ecbd0384e89d9310e983db04e6b0febf0181cdb4b105d795af9501f2b1e5870847990df24a0008720101a4c9a4eb01e0998cf701ea9188f901fe8180fd0287f8fcff0544e00dd803020089649df59d21b4d1df0b91c5f50343ca0dd30302008904b1cb89a9099ac8beed0388edbfcf0341d90dc903020089030312f794d5b3f318c5bab4d69f1baccda4a7b5030399038602fe030200896e0016160102030200230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block51 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨271,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 587 0x20302a2beb9c88d14e798d5e101f8f0889ccb03398f0d961800051b0185c7f2859701d9b485ddd301c3aa8fc9f103378d0d89160005018e01d7e1c1e9ff07b9abfbbfdb72cb95f8d505b5f688eac907d7cbc2a3c30535ba0cf821000502bf01c5a2c8bdc302add29c9aaf02e1ea8688e50333f10cf00302008907f38ca7f1eb6599c1f9f702d1848da5f906a8d9a3fdfd0894c3efa9ff0531d40ce03c00066a01128fc0e2b706deb1c897f3068595cbbd05aea4c6b2d10882b49ee69b052ef30cc8210006029901020302cdaea4a0a506d7dd9fc4d907aee589b5b708dcf4dd96f309b3fcc787d1052be10ca70302008921a7e7e3a90ea3acbced04e18ee9cf032ae40ca03d000628010688e99ecadb02ccf69fb2a708e4d0fdc3c96efcdfe68d0786d7bdf7af0528b20c87220006290109f0958aaa9d049de4bba4b10a92b5f3b8df01b4cc93e1bb07a99dcbf5e90527ae0bfd23000701a201d5dfe299ed0395d7d7e6c103b5d3d2cceb0324bd0be40302008905b8c3e1999502aac1ce9d8905b5affcb38763c0c4df8303eeaef2f5810523cb0bd70302008901e5c3a6bd9901a4e5cc9a9d02ecf5b088df0322de0bd1030200890a9dd2c1f981019c9f878fa5078d8b99a8ab07e594b3dab702ccb1bbf3bd0521f40bc503020089020301e6a0c8f4af01ecb2959fcb01efbafbb59903208b0bb603020089030302a19aa2b97bf8fcbd60b3b69329a8a9bf0de2e395051e8a0ba30302008906c9b98edef306ced4c0cd9f0298bdda9fd1029a9c95c4b506d291b796e7051ce10b8b08840302008901e8005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block52 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block51 (.nil))
      32 476 0x1192d2b707acc7f30ca4a58d12eecc8502b9c2d1048c8caf07b19feb0983e9c9086dab0fbf250009029401c78fb094eb01a1bdf288f7018ed59382fd032f9f0fb016000654010501a40197a5e902e3848d04b2b7a30da1ed8b07d19dcf0ef1a0a109a0d0e510c0d3b70866d10fa92400085401020302030403040018f9cba3a50189888db3d92dd884bbf30332ca0ecf0302008921000602d30113c5e3db11f58ff706c1f6c90693c7c105fcaffd11819aa310ea82df05ce80f50855e20ec9250008230137f084ef5cd1fa8b01b2f4c4a56f82f4d901c5a5bef305518d0ebd1b00084f010dfca18516e5f7d914ac98970fb8d9930cfef9d10504968825bf0303008973fcdb83028cdfb5ef02a69ac58148cddd9902d990e3a56288ecab02f2cbf2b77bc3fbbd0848e30e8547000676010000018c9a83c901acecce8d01de9286c339ceefaf6af4a7e50546a30deb0302008957fbd28f4390828516b080d703458a0de60302008901aaa0e2d322ddd3ff38e0a0f164e5bad57ae887c70543940ddc0302008903030a88e792fea124bbbeb091c531d4e9fedb970303a2038b038103020089020304f4bc9cd0c7028dac8ca2c304b2f9c59aed59e4848bc102ffb1bd83eb053c990dac03020089019c0016180102030200270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block53 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨263,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 294 0x20303030303028ee6fc8ec73ff3ebd8c3018effa4ddc103378a0d911c00075901a69dc1f1d302d580d0c2ff02ecb297ebd50333960cf81600071d01f4fdf387bf028eb9ae839b01db978bc1890330aa0ce01600063e01020301e9938987bd02cac6d2ded102fba0b7ca9b032d8b0cbf1900065801020301d4bbbe8bc3019789a8a0af02cab7cd8ae50329cf0c9f1900061a0155ac9ae5f524c9e6f4e90c98ccfca30328c70c951400093b01de8a82c1ad01d5fdcc9c8102f1dff889ab0324d60bee03020089030303c99fe1bcb940f695bebd02c7b3b6bfbf0322f80bdb3200052001030303020302cbbaf4deb1018e86fb96952facfeb287031eff0bb90302008902b9f982d29b02a3e5f8c7e761a1fdc2cd031dd10ba0088f030200893b005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block54 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨263,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block53 (.nil))
      33 284 0x41fdfdfeb501cebf99ffa90197ffe1ffe3032adf0ff316000b3f01a6a4d902f28ceb0270d40fdd0304008910000601fe01030304030005200101e0eff4f08115f8e7c2a501b4fea5ebb7032de20fc7030200891a000601d401020304030400061f010590ace9039cfb9505f08e970358b00ee503031300062a0103030303040001ccc4a2f17abb88d54496e0fb01cb9ee5c70194fabded054ece0eb122000822010fb5d1ab70f49db70591f0b925d1b4bd01b1f3a5bf054afe0ea11a00063001000034e7fac13b8ee2e513daa0f70348b40e860302008904035193abfb16b4aac724aad6ed0345990df70302008902030303020301cfd283bccf58fecad0eb1dd4ee9af9033e840dc6030200894d0016180102030200290101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block55 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨257,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 292 0x203030303030290a4acf1f1028dccdaf7d559eef3d2c70338af0da51c0006560101808bbe97c536f2d1c0f912a69b95d30334ae0d8b1500061c017abec080b901a0ca94f2bd01b3cfffabbf0331ba0cf31600063e01020302fda9be98ab01dbe2e7cab702d09b89c3bd032e920cd11900075701030288e5ce9cd501ac91acaec902cb8bc1afc3032acc0cb11800061b01018be2b1cdb33bf3a7c5df13fbe2c1f50329c00ca715000839010190c3d7edbb3df8b7f88714d2e7fdad0325c30bff03020089030302dffbc39b8f0196ebe5f9ab32a3f7a8b90323e00bed0302008902030303020320e38be8d702ddc8e79f9302918ce9eab1031fdb0bca0302008901c6a2a0fbbd01eed2dea2d14fc69fb69b031ea90bb108970302008971005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block56 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨257,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block55 (.nil))
      32 264 0x7dd9b9e88935efbdaccd11fabf8eef032ac90ff414000929010b31014e86f0a48745e98f948301c0ffeb9c81032c8d0fde15000a3101020302030403040000000303040d00051f017387f8d9a559c38691d901d9bfada5f30330ec0efb0302008919000601af010303030304006db3e59772f583d373eac8dd75d5d2f176cb97fb0550b90ec61f00082301548ac6ad01aec687811c83c28f01dbe3e7ab49a1a2b9054cde0eb603020089020300004be9aac708dd8ac33aaf95c1034a8d0e9b030200890403169eae9d2de688f10fa282fb0346e80e8b0302008903030303020302a69ffbc4a97e8dd9c1ed2a84c8c0cf033fbd0dda030200896e0016180102030200270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block57 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],253,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block52 (.cons rankNinePacked7V6component_35Block50 (.cons rankNinePacked7V6component_35Block48 (.cons rankNinePacked7V6component_35Block46 (.cons rankNinePacked7V6component_35Block44 (.cons rankNinePacked7V6component_35Block43 (.cons rankNinePacked7V6component_35Block54 (.cons rankNinePacked7V6component_35Block56 (.nil)))))))))
      33 170 0x20325cf0df1008202030a000a1c01020328f70cd0008208000901a501090a0107010007018d010303060002030203040304005fbeae834fe9d2ef7accf88101d093c2a501faf6e7b7054ade0dcd27000c4c01040016fe82a101d7c1c9c507d4d68b01a7e8879701f7f1dfdd0542bd0d9d1e000822017ce28ebb0bcc9f8701ed8190e965c9d0ad21edf08f053fb50d8e030200890203000022000501010b0c0102030200350101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block58 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨241,1,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 640 0x18dbcefb6e9019aa9e0aead01a0e098ea8f033dfb0dee0302008904d0879fc28105ac8199cca5049480f7bbab01e480b399b74c809188bd053c8e0ddc3d000502c1018d9f888ebd3cc495e1d11496dccb9b033aac0dd3140005028101aec8d1aa9505bbba83f28902ba989b8e8704c1f2dd968301c0d0f4b2810537eb0dc222000701bd01effeb4b9c905c79284b48d0695d5a788c307b2dbecb1af08819f8f85e50534de0da92200060296010203038981e8f3db09f08edfa706e6f985a6c902f5a1cbb58d7cb5eebcaf05319a0d8623000501ed01a8a4cba0d7029efdb5f7935fd4bcd2b103308e0cfe15000628010288c5e3f1a504e0c1c989d903d9a4e3c0b701caeb98adf343ceb2e4d1052db60ce5220006290104c6aad189e305ef98e3dfcf01c28e9b83a101fab2f6cac506dfe29aee97052ca10cda230007019f01f7f5c9da93038ac586ddbf028a86909f950329830cbf16000501f401d8a691baeb0685c6f786f708fce1b4e8f9059c97a9ecfd0893b1e7ceff0528820cb1220005190183e0a0a6e738bbc4d9e312e996f3a10327870cab0302008901ecaed0caff65a6a2c4db03f39ae1a3d521e28bc1c903afd6caa0c30526900c9e03020089020301b391e6b7d102ff8aa8acb5028ed1befee703248b0c8f56000529010301d8cfeca1c70299d5bdf7c307b9b4c1f5ed07cf8bdd92c102c583f4b0eb0521e90bfa0302008903e59f96f6b104d6cbeeae9504e9bdfcf7bb058fa29a8a8705a294a8d3ad0520ab0be00302008937c19baf8f17e58bddab12c0b3e58507f783f4b902d2abfc93051fb40bd8030200890784cb80ad8d61d6cfeee104fcc48de4af05c19de0cfcb01eb89f5c599051ec20bca08ad030200890199005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block59 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨241,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block58 (.nil))
      34 420 0x20325c60e880600080c0126b10de00082020300000203020307000203040304000693d3bd0286c6bf0262a70fc02300081d010380d8950dabaac50e99fe9304ddffb10460b90fba03041700072101ced1f504a8bac506a9fcd303d5aeed05d6f0fb055b9a0fad180008600105d8b1a6d18701c0c39e958306a18ecdb0ad02d7aaeaa78172b8f8e2ab052fd00f830302008926000602a00101bec093bd04b8ecfa913fc086bf02ab93daa703a0fdc49b03dbf2b99504d1dca389058cd198830851eb0ef22c0006018a0100004ba5ccb70184cbf6f301b5949fbd2c99a7d15ce1d09b054f820ed60302008963cb96f164bba3fb438fc4e9034dd70ed10302008901df83bfed01c5d1ca814aabeacf41f0c3ab01b4dafbb9054bc20ec60302008927aed1eb33bbc3f71193ebfd0348d10eb70302008905c4c8c2a5df2690a0bfc2bb1db2bed8e0e90303d603a30390018400072701f6c3938bb969d3d1a9bd05c78ff9f993239bf0b8bf0580d89988950543d90e94030200890203018cb385abf30198b696ee9f019eb7dfcfb503409d0dfc0302008941001e200102030200230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block60 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨239,1,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 337 0x30348f2e3a69f4ed3deb4fb01f7bd91bca9033cce0de3170006550138fdefe38b49a1e1989701fcad86b2dd0338a70dc91500061b015cfed0f0d702d5bdf1e79371e9fba2b10335970db01500063e0102030189a3b0ab8502c0f4f492b901e5a3a086930331cf0d8d1900065a01020301cad1e5dffb01c3fbd584c701c0d0ccd6ed032de70cec1900061d0101f3ea93d6fd02fceff2dc9101fff7be9edb032cd00ce11700093a01b8829ec7f54bcb9a9ee901a0ebea8aa30328ad0cb803020089030301fba09edce1029eafb9ba855fbabde8d70326b90ca5310005200103030302030280d8e0b89902a9a3eae19d638bf8f5df03228d0c80030200890298c3cd8def37d4b0cf8b01a99aebefd90320ce0be70302008937fcd5fcd117fec9b5b507ffc391e7031fd60bde030200897bfdf7ce933591b3a1bf11db918b95031ee20bd108b0030200896b005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block61 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨239,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block60 (.nil))
      34 239 0x20324fb0ec20600080c0125b70e9800820203000002030203070002030403041500062a0106490192c5c38dab649af4f3b701cffbc2a6bd032bfd0fc20302008919000801bf010303040300051f0162b1b3b8d951dbcef3dd01d3e7a3d19f032e990f8b030200891900060196010185faa2a359cfc68f77e88ce101b4999a8501d2b1e0d70552c20efa1c00065001000045acf5a907cea6ed3690a7cf034fd70ede03020089040320cac9f33af9949f4890b9b5034c920ece030200890303030302033ddcc5dae701ccd5b8dde3029491f29fa10344a10e9b0302008902030351001f200102030200230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block62 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],241,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block57 (.cons rankNinePacked7V6component_35Block59 (.nil)))
      15 71 0x822011d82118604000a0e011fc710ed0082020308000838010700020322cb0ff8008202030c0006240124bd0edf008202030800130101070c0102030303060500060101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block63 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨233,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 101 0x50181018201000c1601030302000c2a010554010538011eb410f104000a240120e010d90400051601052a01080e0122d50fdc0082020300000000020302030711000606010710010000030304000203000002030303060003030303041500300101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block64 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨223,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 103 0x4030200102a0103010005380118d111a104000a24011b84118904000a4801080e011da110f104000732010506010700020304000c120125d60dda00820600081c010600020328d00bf20082020300000000040304000203000002030403041d00320101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block65 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block62 (.cons rankNinePacked7V6component_35Block61 (.cons rankNinePacked7V6component_35Block63 (.nil))))
      22 79 0x6060102030203060003030800061201060e0113c011d604001022011bcb118f04000a0e011ec610f604000a140103030700020321c710c30a00080e01020323d40f9f008202030a00290101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block66 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨211,1,true⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 542 0x301000502010203058cb1feb2c90297cca3f18d049dc8f8bbc35d99b6d0af02e3968b9ae505389a0df924000501ed0184fdfdfc9d4190babeb10182dd88ffbb0336fa0df11500075101cac3fad4b707f195abd1f303bfc5b3d1bd02d0b1e3f0d10692ee8c909b0533f10dd522000701c6018a96efa102a7ff85e6c505adf6fea58b03b8b9bda29706beb1b5e0dd0532c60dca210006019e0102c1d4cf9fb124eae9fb9501f7fefba987032eed0dad1600053f0196a9f7b4f904998dfaa8fd01b28dfd91d3049abffbe2ff01b3bffecbd5052ddb0d9e0302008935b29eb3cd16f0fadfa107d0a8f58b032cce0d983a0005018f01e5e6e79fd503a4f3c2cdc904bcf3d6cac706ecf3fec4c30884f492c1c1052bc60d8a220006018f013fda8cf19b01f1fc8cc2e702cb8d8cabcd03299b0cf916000501b7010307f0deb9d1ed65bce9fec102d09fbdf0cf06a5e4e5d4eb0890c7b9c6f90526d00ce30302008923d2fdcbbb0fa3c88e87039b8fdce3e9058bedafad0390f882858f0524f70cc80302008904d9aff2818508e2dbe1c0b901c8bad0d5d70689f384809308aacf9dd5b10523f00cbf6e00061c013cbae1b49502c2d498c48901f684b3ac8303228f0ca803020089020307dc9fb7b59d3eb1c0bbb109948bde91df06dfbcb6bebb05c594e2d4e90521960c9d0302008903c1a0bcb8af02bee7fff3cb0195e09492e505b7c786d199048ebf9af0b30520a20c9508de030200896b00590101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block67 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨211,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block66 (.nil))
      39 353 0x2030203070002031da010d50c00090c019c10c80300080c011ef710c10400080c011fdc10b30400080c0122ef0ee00400080c0123e10e0300050c010000020325c50d850800050801870cee0082020326a30cc30082020327b10c890082149dade2ddf51bbba29a8ce90993e0de84a303049903bf03a32e00063301449cc8c1936783f4f4bf16deedc0b112ffd3a1c944e3e8d0952a8290e9bb5be6a698874184ceb1ad084da90f9003020089020312f2f3bad1038692abb506a6a6be9b0ce6cee3e71086e2f6cd0549ae0ef7030200894ef6ab96a321e9c9ae8f0ba398ba850346e30ee80302008904a4dae99fab04e48beeedb703dc899daab901cc83faa4bd4481a8e1bf0544d40ed50302008930d3fee3bf3f93e8ef9b01dabb8ee5890342d20ecb0302008970eabdf28706b8f9bcba8302d3cf9adbad0292fde9be8105b7d6d9ffab053fe40eb90302008901d2001001011e2001020302001d0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block68 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨211,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block67 (.nil))
      27 84 0x2030403040000070007060102030203070003030303040b00050701081a01171e010f120103030703000501010a0e0112c411c604000a0e0114aa11b60400080e010203158c11ae008202030a00330101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block69 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨199,1,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 577 0x2030203019faba6b4fd44a4ebf29102e6efe6e6ff16e1ced0db02b9acc9c5c9053bcc0eae030200896fc4d88be15bf0bb858501eca8f781d7033aa20ea53e000628013b9094de8306cbdfbfccef02d1fd958a8102999feac4a505daa4eac1b70537810e89220006290106dfc18197b501e7f1c29ca907a4dba387e7038fddfcdee301859fa9caa10535cc0dfd230006019f0109c5e9fa85048bd1fdb901aec5ff930331d70ddf0302008907eac3a9b6ed07f2ffc597c105a1a5abe7cf07f79dd387eb05a5c3b9d7f90530bb0dd1030200890197a3c7e6d101d3ae8e87b546ba84d7e7032fa60dca550005019301fff891bbf903de83a9abfd01fffdb0bed306d6a0abe3ff04f89ab2f6d5052e960dbc220007019301b19d9596b701b5b8bbdbf302a8e0809ed1032bda0dab03020089030302ea8b8b81f108c3c2f0b7d578d983d5fb02ebebd092c703e5b4f6b0ed0528fb0d940302008906b6fa89bdd705a3c3ed88930292a8d8bf9d04d9e8deedb101c8cdcaa4bb0527940cf70302008905cd8bdc88e9069cf89ba8ad07e8d3c4d8a30289d2deb88f03d5ae87e8850526840cee018c00061c0102b2ad94aab913a89ba4bd028bdcdde1bf0324960cd71600064e01089bd697f8e16e81cac68505ec85fcfdcb06bfd382ecd702959bd6a49d0523960ccb0302008904e49ea1df9b0286b1c5a8e707efb2d0f58957bb978dcd06c0bca2d9ef05229b0cc303020089020301ec88b7d8db03cac6f0b8a702e4d3c99dc90198ecfae88d32f9d3cdaf0520d00cad08f40302008976005b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block70 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block69 (.nil))
      38 185 0x20315d3118706000a0e0116a21103000542010601cd0117b910f20400080c011b8f10c40400080c011cad10b100820203000002031eb91092008202031ec6108c008202031fcc10800082020320c90fbc00821feaae8ff79907ddd8f2fc9d10aefca9fedf0304ba03cd03ab030200890203020322a00e834f0006120123bc0d990082020324a50ce100820203020325ca0c810082020326910bc900820303020326e90b8100822a001e010116180102030200150101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block71 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block70 (.nil))
      27 58 0x66a01030303030400000700191601081a010836010303070300210c01091b018202030000000002030203070002030403041200320101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block72 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨197,1,false⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 94 0x708010d4001070100070c010a6e010d38010701010a24010203070300060801081601050e0114c2118b00820600062a01020303030600020319a410ce0c00060c0102031af910bb00820203000003030303040002031400330101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block73 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block68 (.cons rankNinePacked7V6component_35Block65 (.cons rankNinePacked7V6component_35Block64 (.cons rankNinePacked7V6component_35Block71 (.nil)))))
      17 62 0x20008420104030403000612010e3a010706010203020307000307000708010403020304000915018202030000000002030303070c001e0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block74 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨193,1,true⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 499 0x203020324ea0bbd00820203258d0ba700820303020325eb0ae20082030301a9a3b286f348c683959f02f198b7d7d11897abdcb502c0e9e09ee70537a20e993f0006019e01028cf6e4e9a301fdf5d6ad8f54d1f28f8503339d0dfa03020089048bb191aafb02eda49b9bc703f7b3decea9068bd2e5b3ed0795e2a8e6cf0531fc0dec030200892f8dbff5b702b0b9d096f365bdf087d10330e30de50302008905e6d586e2cf04df95d28eeb04c8cb89abc5049bb5f7e4f90484ebaf81d3052fce0dd67d000701900180d3cece816dffa1d8a524d58b9db7032d870dc5030200890303059fc9bbb497029fe8d0a8d307a2a3b0a6dd5ff89ae2f105e2b2fae0fb052a9e0dae3c00052701bc8ba0f0e101ed97cdae8503ac84f3f5cb06a9dfc184d707e8cce7cc9d0528b00d9103020089018194b5acdf05b0cba9a5bb2b86e78ef507c8a6e3a1e902c2e2a18ba305279c0d884800076c01b9f1bea88f02a9ba87baab6393ad93b90325a60cf0150006500106b495fba4a705a9fe96bda30894c2b7cc8d04e4f2a489e107cfb6c598cb0524a20ce4230005270198a28787bd029f8bb4ced106e8d1e9e2bf06eaf4f8fa9b02a3d1d2fe890523a40cdc03020089020302030490e4d0f9fd03c9ddb9eb9105cbc1d0fdff03a699eea3db05a7fe85b6c90521980cbd09800302008953005b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block75 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block74 (.nil))
      38 183 0x4000a0e0112a211930082020308000601cc0116a610e40400080c0117ec10d10400067e0102031a8d10b2008202031ac210ac008202031b8d10a0008202031cb6108f00820389fa89a1af01a8eb96a0cb38a3dce0990304cc03d403af03020089020302031ec50fe80082020302031ff70f980082020320e40ecf5600050801970df90082020321fd0dd20082020322e90d8a00820303020323ce0cae00820203210026010112140102030200110101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block76 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block75 (.nil))
      27 56 0x2030303040000070021160108320103030700000006001b0c010f1a0102030203070002030403040b00080b018202030300330101000100
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block77 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨191,1,true⟩],439,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 264 0x20323e20bfa008203030a00050a01df0b9800820203020324e40afb00820f000501c801febff9e4856d898fcfb924addac5930332bf0df503020089030301908fd5b0b1019d88e6f09501a3c5afd08703308d0ddf31000a540101b1fed7a6e901b09499fead01af9efbaa8f032ad60db7030200895dc8fdbc9f01c38881e2fb4182d5f6a90328e60d9a3000051a01d8da81d6a10193ddb7c9c5319f92c3970327d00d9015000638010303020340eabda6d902e2eea5d9dd76a4e1f39f0324d30ced0302008909a388e1c37292b2ceaf01a6ca87c4e50323d30ce4030200890203020303030187cacbcf833a8dd7a1ef13af9d8ba503218c0cc309840302008957005b0101000100
      (by decide) ⟨219, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block78 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨191,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block77 (.nil))
      40 132 0x60c010b7a0182020303000601a60114c310ef0400080c01169010dc008202030000020318ba10bd008204030203199110ab008203030303020302031d980ff228000624011eca0fd7008202031fa90fb30082020320a90ed300820303020321d50dda1e00060a0122d70cf50082020302030a002a010112140102030200110101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block79 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨191,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block78 (.nil))
      28 57 0x30302000610010401001b1601082e0103030703000b08010f0c010f1a0102030203070002030403040b00080b018202030300350101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block80 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block73 (.cons rankNinePacked7V6component_35Block72 (.cons rankNinePacked7V6component_35Block76 (.nil))))
      20 73 0x542010a0801050e010617010403040004000b3601164c010a080105060104000200051401090601020307000205000504010000030303030400000002030303070f00260101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block81 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨181,1,false⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 76 0x40300000403000002030303070d000662010510010f3201064e01050601070002030203060700081401132001060100090c010b1801820100060c0102030403040002030800330101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block82 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block81 (.nil))
      22 70 0x30300001f9e95a70102a1b13c8b0304008900000315000928010c20010001000706010203020307000303000004030000000004030400000002030303071b002a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block83 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨179,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 72 0x303000003030600061601070100060801085a010d1e01082201020307030006080117140102030303060500090c010b1801820100060c0103030303040002030800350101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block84 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨179,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block83 (.nil))
      23 60 0x20370d43eb1008202030a000718010928010820010514010906010203070002030000030300000000030304000000020303030719002a0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block85 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨173,1,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 133 0x203020319820efe008202030c00050a01830ece0082030302031bd00eb80d000a1e011cde0de90400050801af0d8b008202031dbc0cef0082020e00071a011dd50c8d008202031e850bf800820203020303030303020302031ed60b89008203031efbf9a8d101ba80f491b5018eceab85e70322900cfc09aa030200893e005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block86 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block85 (.nil))
      43 111 0xc0c010c2001060801040100070c010303030302030600080e0100000000040007400182020311cd109800820203129e108d0082020313a00ff91700060a01158f0fdc0082020700050c0117820fb2008203030203020318f40f8b008212004001010a0c0102030200090101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block87 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block86 (.nil))
      27 61 0x52401081601070801061c010401000508010303070300112e010303030300091601061001020307000203040304090015080102030200350101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block88 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block87 (.nil))
      22 109 0x56a01820203019cd330d2008270a584a9f740f0c69db363e8d6bf910301b5833dbb03020089230006210154f8a1ee9146f9c79cf53ffa99f4a70301f8a03cc30302008900000000021e0005160104030003000706010203020307000303000000000303040f00280101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block89 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨163,1,true⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 184 0x20310960fb80600062c0111e10f970400050801b30f870082020312d60eff0082020313b70ef0130006240114900edd00820303020314fe0ec30082020315f60ea400820203169e0e9a1e00060a0116f40e80040006120117970df30082020317b00dea0082020f00060c01830dc9008204030203020318af0db50082020318bc0db00082020304a1b794da9f04f0bfa5b8fb0399deecf3b5059883ade8a903c1a2f5a2e30522fd0d9e09c2030200894400590101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block90 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block89 (.nil))
      40 87 0xb08010771010629010c89d2d3b0c513dba7e79df906c98da2b4d30305a203f903c8030200891d000828011206010c1801040100070a010203020300070e010d080182030303002e0101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block91 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block90 (.nil))
      26 44 0x15160113260103030703000e08010f1e0106100102030700020304030409000d080102030200310101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block92 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block88 (.cons rankNinePacked7V6component_35Block84 (.cons rankNinePacked7V6component_35Block82 (.cons rankNinePacked7V6component_35Block80 (.cons rankNinePacked7V6component_35Block79 (.nil))))))
      22 83 0x283e8f9cfdb45c999cfa756cdd39ac978d6c6b18d0189dafffcaf0512d8058e03a4030200890403062900090c0103030200060801061b01020300000000040300090007060102030203070500280101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block93 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨157,1,true⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 162 0x120601060801020302000501940182030302030f9a0ee70900050801b10ec70082020310e80ebd0b00060a0111de0ea20400061201128a0e950082020312990e8c0082020f00060c019a0dea008204030203020313e00dd60082020313e90dd0008202030203149c0dbd0082020314c20daf00827287eaf1a102cb9bcdb0c50281ceadfb8b6eb3ef909724e6cfdadd0523a70dae09d20302008951005b0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block94 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block93 (.nil))
      37 67 0x40304050007160106100102030703000d0801076601073601060801040100070a010203020300070e01150801820302001530011a1c0102030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block95 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block94 (.nil))
      27 51 0x4030200076001095a010303040000050016160113260103030703001708010606010000000002030203070900320101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_35Block96 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨149,1,true⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 74 0x30302001218010d12010b160106100102030203030306000e0a01052901820303020302030186e5b6ff8901ced6ddffcd018ab18cffef0323fc0dcd09e7030200892400590101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block97 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block96 (.nil))
      29 61 0x2030303070500060801172a0106140102030700040306001010010616010401000708010c18010301000612018201000a0c01020302002d0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block98 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block92 (.cons rankNinePacked7V6component_35Block91 (.cons rankNinePacked7V6component_35Block95 (.nil))))
      22 107 0x3030203060002036fd93dd900820e000d5f018202033ff43ed50082020358c13eac008202baa5fe8aa31f93c9f28f01e1c8e898e101fbfeeaa68553ffce8cd70501d7b63cc703020089000000000403040000400007060102030203070000000303040b002a0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block99 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 77 0x2034afb3c8f0082020373833bb4008202030197b22dc1008202030303071e000b0e01030100070e01020302030700020308000b0c010506010f0801050b0104030400020306003b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block100 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 138 0x606010501880182020341dc3ac3008202034c963aa8008202037c8e34f9008203031b000620010183f9bba28161d98ebca550c8f889b70301c9e837bb1600061f010303000005f5fcf88b04dba48197048df7c5dd0301ff9835f7190006250108230113d9c7e7bf01a5d8bae39b379dbea1890318cc0ce60a9f03020089000002031f002b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block101 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block100 (.cons rankNinePacked7V6component_35Block99 (.cons rankNinePacked7V6component_35Block98 (.cons rankNinePacked7V6component_35Block97 (.nil)))))
      28 251 0x501a00182020357c738ef0082020367c738c0008202036eff38a9008202037dea31df008201a6ecffdbdf47c0fff0bb37cefff3f517eafffae907f8fffea30501abd736e34100072801dfbacf99c502a185938af94abe9ab39760acb183d302cce1c0abf10501bcf236a42100062a0101e79cc2cdc303e0a6eeeaaf01fefcabc4c102d1ffe4f8e570d5a1d2f70510bc0bd00aac2400086c01207d0102030403040002030600020345de3dcd0082020369f43d87008202037aff3bfb00820203019b872ece00820303000018c4a0a1af0ac1e9a0cb03c0cde0990301d6983ba203020089000002030303074f000b08010303040300340101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block102 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_35Block32 (.cons (rankNinePacked7V6component_35Block16 hcut01) (.cons rankNinePacked7V6component_35Block15 (.nil))))
      23 893 0x1b849ceba5bcdf1ff89a97919cbb68e9ea8fbbf305dce795fb9bcf1ea0d9f195fa9b2394d79d81d9f70485a6effff9af08f9a49bebd98b0bb3a2f1e1c8f910a7a09dcda8d51a8f9af5a4e88d1f8398a190c7e90ecfdff7d286b513c3dda3bde6911dabd7fb95a5c9229fd5a78185a51588da83b381ad19fcd7af9ee18923e4d286f6a0c128d8cfb2e2809d18a59789a3bee91d9994b58f9ec527818f8ce6ddfd02fde1b3f99dd905b7e089ef8dc70aabddb5daeda31493d88db2acdb1987d5b99e8cb708d49d8fdfcb830dc89abbcbaadf17b09593a2ea971ca492bf8ec9f31ede919584b9e123d28ec0f099bd04c2de93eeb8f509b6dbbfda98d10bf0da95d088bf10e4d7c1bbe89b139ed697b1d8892703fd01b07a03020089228ecfd2cbf89516cfe3b4edfae532d0f7818fdf8b27928ae3b1e1db15f3e8b6e4e5d307c5a191cfa8f726b68fe5a8ccc920d6d9d6b9cdf13fc7c8aa92f1c31597edb8dbd0c139e8929ba3f2eb0b75544b02eb000502be0190df9eb50185cab4e70203e6830f9c04df03030089040304000403041c00090481010b88d3aebaaeff08ddd4d093dfdb0487d793c6c19301dcd8b59ff1ef3dd8acdc8c85bb3badadfde5b69736d7b0c19897cf34acb1e2f1c8ab0fadcbb4c7d0d90d82ccd6a181b508accf99d3e2ed0681d0bbad93c941fda4e299a7953fd2a683f2d7f13afca8c7a5b9a938d1a9e8feea8517f7bbc0e2948d15ccbce2bbc4e910f6bfa5eea6a10ecbc0c7c7d6fd02f4c6f086cac949c891dffba543c698d3bffcdd419b99f599adb91c9cb3c6efb5e719f1b4e8c8e6c3159bb7abfbc7fb12f0b8cdd4f8d70799bef693eca304eec097ed9cff18c2db9ffeb745c091fba6cf9320c1abccfcd7c11e96aceed6889d19c0afb288e9d51795b0d3e29ab139e998a3e5c2df37be99c5bef3bb12bfb39794fbe92701db7c6503020089030301b8f31ef5008202a1000601a101030307000303030333c7acdb3491f5e734b79aad0306919030bc030300891e000601b001040302eee6fbd502e8acf68102dbb8ead902d4fee58502d1e1e29b02cba7dcc702beb3d19f02b7f9cbcb0297d7afa702919da9d30284a99eab01fdef98d701fad295ed01f498909901e7a484f101e0e9ff9d01ddccfcb301d792f6df01d3f5f3f51306b5ad2fff030269000823010403030307050006180182040301e3a2a2ff01078bcd2ed40303008912001f01010504010303060300080101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_35Block103 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNinePacked7V6component_35Block102 hcut01) (.cons rankNinePacked7V6component_35Block101 (.nil)))
      17 49 0x2000632010201000a1e010b16010403040300050401030306030007060100000203000002030609001e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_35_closed (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNinePacked7V6component_35Block103 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,6,true),(7,1,true),(19,1,false),(23,1,false),(31,1,false)] 69 4 (10^21)) → rawFangClosedBelow [(3,6,true),(7,1,false),(19,1,false),(23,1,false),(31,1,false)] 49 4 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankNinePacked7V6component_35_closed hcut01)
