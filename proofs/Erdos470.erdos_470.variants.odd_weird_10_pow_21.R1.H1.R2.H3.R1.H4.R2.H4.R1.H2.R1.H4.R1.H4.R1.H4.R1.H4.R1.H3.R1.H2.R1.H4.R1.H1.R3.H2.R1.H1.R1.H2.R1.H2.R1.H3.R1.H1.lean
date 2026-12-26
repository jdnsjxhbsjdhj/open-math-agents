import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
  private theorem rankNinePacked7V6component_41Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 1328 0x30302000618013454320201974801190629029e47020110000677010501000701940101890200071101070d0100007b02010500055601075201010402000668017b02000003037a0402000002010204081b05042c02020408202f01310529010101020408041c30018f0c21020101220000005e220832570804332d6019291d020e41000718010000174d0197397b4449019131114e010c110005140108000106008106000c02810103036d040100000303776d00820596f6df0101a0b30ba003030089000011b581e71395a4e31485b6a10354a3089303030089429186d702a6abb89302d592af8b019fdef4c747f9a7f302ac93d9af02dafad0a701a5c795e34aedb8c102af87e9fd02ddeee0f501a8bba6b150d5d9dd02b4f08b9902e3d7829101aea3c7cd5ca69c9502c0c0cdd102efa7c4c901b9f48a85628ebdb102c6a8eeed02f58fe5e501bfdcaba16582cdff02c99cffbb02f883f6b301c2d0bbef6aeaef9b02cf85a0d702fdec97cf01c8b8dd8b6ddeffe902d1f9b1a50380e0a89d01cbacedd970d390b702d4edc1f301fa93e4d12726ecc93ed10302008901f5000501010d078d0112d7f4c9a112e19da1ad12f3eed1c512fd97a9d113abe2e28d13b58bba9913c7dceab113d185c2bd14d3bf93e514dce7ebf114efb99c8914f8e1f49515a7adacd115b0d684dd15c3a7b4f515ccd08d8115d1a4b98715dacd919315ed9ec1ab15f6c799b716a592d1f316aebba9ff16c18cda9716cab5b2a317ccef83cb17d697dbd717e8e98bef17f291e3fb18a0dd9cb718aa85f4c318bcd7a4db18c5fffce71bc48498d31bcdacf0df1bdffea0f71be9a6f9831c97f2b1bf1ca19b89cb1cb3ecb9e31cbd9591ef1dbfcee3971dc8f7bba31ddbc8ebbb1de4f1c3c71e93bcfc831e9ce5d48f1eafb784a71eb8dfdcb31ebdb488b91ec6dce0c51ed9ae90dd1ee2d6e8e91f91a2a1a51f9acaf9b11fad9ca9c91fb6c581d520b8fed2fd20c2a7ab8920d4f8dba120dea1b3ad218cecebe9219695c3f521a8e6f48d21b28fcc9921b6e3f89f21c08cd0ab21d2de80c321dc86d8cf228ad2918b2293fae99722a6cc99af22aff4f1bb22b4c99dc122bdf1f5cd22d0c3a5e522d9ebfdf122dec0a9f722e7e9828322ecbdae894f40db06da0390000803e9010303070004e6f7e2d4b511aeccf98ad913a9e6e4a0d908ddabb980b50287a3e48c910ecef8fac2b510ca92e5d8b505fdd7bab89113dc8ca8d291098fd0fdb1ed0b8aeae8c7ed3eafbda7c910fcb8aa89ed06affcfee9c908ab96e9ffc914f2ec80b5ed0fccceaae5db058092ffc5b706fbaceadbb713c3828191db0cecfaac9db702a0bf80fd93049bd8ec939310e3ae82c9b707add2af8cef13f5a7c5c39315f0c1b0d9930ba48685b8ef04cdfeb0c4cb1195d3c6faef1390edb290ef08c4b286f0cb0e83eaf9b1df03b7afce91bb05b2c9b9a7bb11fa9ecfdddf0ba496fae9bb57dbcfc99702d2f5badf970f9acad195bb05e4eefdd8f312acc4948f9714a7ddffa59709dba2d484f303859aff90cf0fccf095c6f311c88a80dcf306fbced5bccf01d5b0ffecbd0e9d8696a2e11098a081b8e105cbe4d698bd1689edc2fae10bbdb297dabd0db8cc82f0bd02ec90d7d09910cac5c5ea9905fe8a9ac9f507f9a485dff514c0f99c96990deaf1c7a1f5039eb69c81d10599d08797d111e1a59dcdf50cbb87c7fde301eecc9cddbf03e9e687f3bf10b1bb9ea9e309dbb3c9b5bf16a388dfebe3018a9289ab9b0dd1e79fe1bf08abc9ca91ad14f39ee0c7d116eeb8cbddd10ca1fda0bdad06fbdfcaed9b13c3b4e1a3bf0e9d978bd3ad4f33d106a00302008903030703e8000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩],55,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block0 (.nil))
      14 2009 0x1aea0cfb70101a3d009c303cf03030f000603a40106060108039a0118f882d59505eff2ebed12f0b5e5d519b0d7a2c906e19c86d50da1bdc3c959cf97950799f0d48915c4b1b68d02bca1cce50fbce4c6cd15fd8683c103adcae7cd09edeca4c116eeaf9ea903e69fb5810786b093bb0dc6d1d0af7ee3a3fb07bf84e0ef0eb7faeb9714f89ca88b08b0adfbd70ef0cfb8cb03d2def4b30a9380b1a71793c3ab8f048bb3c1e70b84a9cc8f11c4cb898304fcdcdccf0bbcfe99c316b3eddcbf03abddf39710aca0ecff16ecc2a9f3049d878dff0adda8caf317ddebc4db04d5dbdbb313809cbdb719c0bdfaab0cf8cfcdf713b8f18aeb69b5eef707a9d7abeb14aa9aa5d301a28abcab04c29b9ae50b82bcd7d91882ffd1c104faefe8990bf3e5f2c112b487afb505ec9983810cacbabff5018ec9fbdd07ceebb8d114cfaeb2b901c79ec99108c094d3b90f80b690ad02b8c7e3f908f8e9a0ed0c98f9ffa712d99bbc9b0691ad8fe70cd1ceccdb13cac4d78342b4eddb0dc2f7e7c3148399a4b717a3aa82f1049b9a99c9119bdd93b117dbfed0a501b3de88c307f3ffc5b70b9490a3f14f63d007eb03a20302008903920005040103060003d6c2e1bde308aee7bccbf711dfb0f2e89f52b4f3aef302a6cbe0ae9706fef0bbbcab10afb9f1d8d31587decce6e715abfeb8d6bf049f82b99d930dcfcbefb9bb12a7f0cac7cf13fc87b7c6f302ef8bb88dc70c9fd4eea9ef10f7f9c9b88313a48bf6ff8d02978ff7c5e10bc7d9ade289109ffe88f09d11f494f5efc16798f6b6950a97e2acd2bd0ef08787e0d10f94a6f3d0a913eccbcedebd07b7f4aab3a50c909985c1b90de4aff2c0dd12bcd4cdcef10687fda9a3d90ae0a284b1ed06f4dcecf2e10bcd81c880f514fdcafe9d9d03f0cefee3f105c4e5ebe3950a9d8ac6f1a913cdd3fd8dd102c0d7fdd4a502e4f7e9c3fd07bd9cc4d29110ede5faeeb915c68ad5fccd01b580e8b4b1068da5c3c2c50fbdeef9deed149693d4ed815d85a7eccb05b5aa82fadf0ee5f3b9978713be9894a59b1592af81a4bf0485b381eb930db5fcb887bb128ea19395cf12b2c0ff85a701a5c4ffcbfb0ad68eb5e8a30faeb390f6b71182c9fdf5db15daeed983ef09a697b4d8d70dfebc8fe6eb10aacebdadf51582f398bc8908ce9bf490f10da6c0cf9f850efad7bc9ea913d2fc97acbd079ea4f381a50bf6c9ce8fb90ea2dbfbd6c312fb80d6e4d706c6a9b2b9bf0b9ece8dc7d30dcae0bb8edd12a385969cf114cf97c3e3fb4f3be606b903df00050582010307000108008107000501010f08c301019cb6e0c50295b5afbd0487b2cdad0580b19ca503b6a390b104afa1dfa906a19efd997396b5c504c399a8a705bc97f79f01878dfec302808ccdbb35fec1c701aefd90bf03a0faaeaf0499f8fda704e9d7a19f05e2d5f09701adcbf7bb02a6cac6b35cbcbabf01d5bb89b703c7b8a7a704c0b6f69f01e9b2d2b502e2b1a1ad04d4aebf9d05cdad8e9504839f82a104fc9dd1994793d8bd01c092a7b50590959a97068993e98f01d489f0b302cd88bfab069d8bb28d6f82eab904bf85dd9b2701849f08d703bc0302008902be8fa9e50399c7c19504d0b7eff505abf087a502ce81e5c903a9b9fcf904e0aaabd905bbe2c38902d5fb83bb03b1b39aeb04e8a3c9cb05c3dbe0fb02e5edbf9f03c1a5d6cf04f89685af05d3ce9cdf0385d2b6e703e18ace970597fafcf705f3b394a70395c4f2cb03f0fd89fb05a7edb8db0683a5d08b039dbe90bd03f8f6a7ed05afe6d6cd068b9eedfd03adb0cca10488e8e3d105bfd992b1069b91a9e103b5a9ea930490e281c305c7d2b0a306a38ac7d303bda388850498db9fb501b2f3dfe727709408a803b30302008901a5d7a2ef01a695f2df01a79392bf01a7d1e2af01aa8af1df01aac9c1cf01abc6e1af01ac85b19f04bfe8a4bd04c0a6f4ad04c1a4948d04c1e2e3fd04c49bf3ad04c4dac39d04c5d7e2fd04c696b2ed04cd83918d04cdc1e0fd04cebf80dd04cefdd0cd04d1b6dffd04d1f5afed04d2f2cfcd04d3b19fbd01c08cfc8f01c0cbcbff01c1c8ebdf01c287bbcf01c4c0caff01c4ff9aef01c5fcbacf01c6bb8abf04da9dfddd04dadccdcd04dbd9edad04dc98bd9d01c8f499ef01c9b2e9df04dd95dcfd275ff807f103af0302008903e7d98e9f014ed907b203a40303008904f6000c01010503a9010703a50108039f0105e5f880830be09ef6d717d4ece3ff0486e2b4b708a1f3dfbf0e9c9ad69348b79d9f06c2de93f30d99eb9eb7139492958b05c0aedc970bbad5d2eb0fd5e6fdf315d08df4c707fcaabbd30df6d1b2a710f3e4edd116ee8be4a5099aa8abb10f94cfa28513afe0cd8d19aa87c3e10bd6a48aed11d0cb81c118a7d88c8504d9cddcbd10ce9bc9e516c8c2c0b9019ba2c5a50795c9bbf9138a97a9a11984be9ff50dc78da2d113c1b499a505edd0e0b10be7f7d785108389828d15fdaff8e108a9ccbfed0ea3f3b6c114fb80c18501acf691bd0da1c3fee5139beaf5b917b6fca0c103e8f1f0f90fddbfdea115d7e6d4f518d4fa909f0586efe0d710fbbdcdff16f5e4c4d301c8c4c9bf07c2ebc09313b7b9adbb19b1e0a48f06c0bc88b70cbae2ff8b18afb0ecb304e1a6bceb08fcb7e7f30ef6dedec701a2fba5d3079da29ca70a9ab5d7d11094dccea502c0f995b108bba08c850cd6b1b78d12d0d8ade104fcf4f4ed0af79bebc10df4afa6eb13eed69dbf069af2e4cb0c9599db9f0f92ad96c9158cd48d9d1889e7c8c74f46e906e30386030200890003960005040103030503000e0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block2 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 412 0x303030306001cbcf0edd5bb2a87f0fba08709befaf9f1e930edb18285ad10a4bb80d78f051c9c05a5030200890203019e018c00820303070000007684e2b393f54bddc4d49ae927aca0e6b1a701a6eaffdda4cf018eca92bedea30182b9dbefbb8d6a98eed0f4e15e88b881d1cb0818ab04fe73000601e00104ca9ed30fee8edf01c3b4f115c086e50795acf70501aab30d9a1a00066601000004a783e3f2d91390e2d7f5dd15cd87eba0f31ac5d291f79f1d81f7a5a2b50516c804f525000501e101dee19101f4e0cc02019dfb0d800303008900003e9381febef335df89d8e59f14dbd5ffbfd111f5839dccb53091e494fee70515a204e73600061b010299a2a280815de0e0d5ab1fa0a09cb90313c704e20302008919000a0191010e018d0103fdc380f5e135e990bad78529ee9b82fccb11f8b093c7d705fdbadbed9d0517bd04f303020089030306000000030301040081000003ace1cd01018fcd0cbe03030089010145000e380141e1a6bd01dda4abd101ac8e85bf49e1b99b18cb9389050187c90c850302008920000808010103008104000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block3 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block2 (.nil))
      24 492 0x4ae08d92f8e12084cee3c68504c0fac0fcbbcb0ad6efcbecd704abcce1e4e29d05059901fd01b327000832010bb7b995cebdd904f398c08facdd0ddc9ff1dccdf301d18895afe49f0aba8fc6fd85b50503fd01e201aa2a000578010537010203060002e8b3ddd089f1019abadefddfd507a7e7878f97fb33be9fd4cac706c0eac7e682ed0502df01c2019d2d0006018c01060003030303070004aadcd5cebd01eddec9a1d102f7ca85b2bf02f0d8ecdba74f9fc38b9b03fac4a8ec9501d98aff9c8948aeaab4830822e505c53b00060198010e92f1ab28e7a2a704dbd0b91de8b7fd2aaeebdf0501f3c90ed41a000801980128fa8791dc8911c6cc99f0cd0dd3ad85f48305eceeddfaef01f9cfc9fea5051dee05b803020089020301ac019200822f00060190010192fcb3d6c38756e1a1c7af8368bad6c296ad0180879d90cae5018bedc0b7e5810191e0d28bb28f019dc6f5b2ccab01a3ba878699b90819e105913b00064b011fa5b69122a0f5851ad2becb0bb5d1d703e79b9d0501b4aa0dca030200890000000022c1ceb2a5d337d38aad86ff1ec98fa4a1f125cef8cd97d50cc4fdc4b2c70517f005870302008903030700000002c8cf8a01019dc50d8a5900050e01ab9295010190ed0cfe0900050e01b19acb010185ac0cc5030300890103008111002d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block4 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 254 0xe9488f1bbf70e8d81a7c7b304dc82fb93fd2a98f4e2ed9120e7f6b6b9db0519b4058c2300056701030192018a0082070008080103030603000501c501060001aa87d101018ef20cf203030089030312000a01a3010c01b50136e781e982ad3cd9cbe9818127fcecb0d68f3fd2f0e980ab2af691b0d5b90514fa04de030200890288d68402aaf4ce01b7d8f101d9f7bb01e5aca902c0d39902cc888702eea6d1080192dc0cc40302008900000392c89fe903b9d9b7ad02a39a98a303cda2838f02b6e2e48505018aa30ca0720005170190fbd7b330a99d910198d2addb037f910c950302008916000e1801030302000808010103008104000b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block5 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 459 0x3030303070001ba8094d1cb02fe8893d89701eeafb7efc92ee3e88ee103e08c939bbd03b0999fa3a302d0b3b7b2ef02a0c0c3bad50825d405e23a0006018f0119fcab9d0497a481298ae7bf11cde39b05efa189050287cc0fa01a0008018f01019beaef8aaf7781a8c0ab70efdcded564ccc59ba95ebaf9b9d30520a805d41f00050193010301d2019e008207000601c6015fc8d6c7aae13ef995cc80850186bca9ebe3cb18cdd5c3bdd37bccbeedaad76090e9e3a1992999bfcf8e9d0dddeac584df081bf005ab3600060186011feee2d730b39c831aeaf88d20acb5f10ae491fb0501c3930e90030200890000000007eeffbcb8b530dcd5c1f1a902cfd59492e7109ef1eba5e31786c096efa10519ec05a1030200890298fea902d9efc50201b4f40df503030089000012ab89fcd0e717d4f0c7e3e32afed5a9ddcd1aa9e3edada12dd3c8cfa78b0518ad0592018000062101070000000b8690dafcbd03d7b09ea9bf099fa3e1ab950316b2058d030200890303000002d1f9af01d9fdac029ba8f2039dfffe03dfabc4050190a70d863d00052a01ad93ef07c3d2bb08c7b29d01e9b0fd0acef1e102ed90df0bd2d1c303f0f0c1080188f90cfa03020089010100812d001d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block6 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 602 0x6038701038fd2b7bcf30393ed889a9f0394c6eaff91018693969ae90395fab0c8f50186ecf8ffdb0396d493ade70187c6dbe4cd08318c06ca350006018a0118d08d9503cdbbd928d1b2e711b595e305e787a10502d7d611b51a0008018a0104c6ebe4871684e7f8e330b1aad78d658ab093e17fb6f2f28b052a9106bb1e000601df0102ce01cc008206000601d9012d9fd8c9c902e5d7cb948d0f8ac898c302dbd0c5d98b02958cc481af0583c2ddc103988dc1f5e5018884c0d1f70824ac068c32000601be01229494ef07d8acdb1bccde9512e3bbb926d7ecf30501feb810911a000652010000018eb1938fbd25e1e7819165dda991ff42edc58d9b0182e9879e890521d806802200055301f89da602f98baf02fffbf70380ea8001ffb3f40383b49b0281fe8f0282ec980801ebee0ff125000602820121f6babb9cbf14cf9088c49b27d6beefe495239edbb49c890bdfc991b483051fe005ef23000c52010d9deec2be8510dfa8eeb4d70bdfe4fbcc9d031d9905ea170005018d01072f010699bdcaa89b2aa6b9cde5e711bdeef1e0890e8ce8c4cccd23c4acf3beef051af005d0230006320103030700000008ffe4bb028fa1db02fff6e9089cfe8d04e1a185098dd39b05d1f69309fea8a90801b2c70ee60302008902030bf4ecbb08edaacb08ac8aa30c84effd07a9c9d30bc3cfd506e8a9ab0b82afad08019bc10e9f03020089030324b9a3fab4f326cec6b9f39f0c938bfe91d10cefc293a6b52887b2e49ce70513c3059c018100061f01030305cbffc1c4bb11f2fcc4a6e905fbd496e2a30311bf058d030200890000010300812300330101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block7 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block5 (.cons rankNinePacked7V6component_41Block4 (.nil)))
      24 505 0x7c6c9d9c497039e9fcaf8d31db2a384fffd40a2a7d2b4b5018a8ac3d2f109e68bd6ffff1b9e8dfdda9b23fa8f9187a90805cf028801b7370008320109ffb7eaa4c19f02a8f49eeb94db07f590c5e1a6d505adcfacce97e90af9ebd3c4a9e30504a701ec01af2a000501b001053701020306000c9ecd9891e7e718d8bcc3faa309fcd98dbfc7ed0bed9c9f89f3a103f9dedfd8d18b0502fc01c901a12d0006310106000303030306001a8799c5da8d18fcf9c191e128f48abeedaf18b7e9beedcb28aefabcc999051ec505c02b00050193010301bd019800820303070000004c82f6b087c309a9b68f8caf19abd29082c1019b9de7d5cad939b08a91eee508b99bb080eb49b2a692e4f718bbb7b0f6fd081aac059803020089030311cef3a50ebfe98926a6aa9725a1a6e30cb5e2a10501b8b40dde630006019501000019c5d2b8d9bf12f8ce95cf9b1b95d4e1fd952bcfe1fad98933ece8c787830518b5058e0302008902e6abb502f8e7fd0201aaf90dc33700063b0122b2ddbdea953096a4abc68932bc9ae8c087378887e2b48339adfe9fae8105178204ff2300054f01fbe0c701b2c3bf0201a18e0d9d03030089000006ca8591c3d70ad684bd979d0c84d9cbdddf03159404fb030200890000029588f201bff1db028783b30395a6e303dcb8bb050188ae0cd7030200890101008152002d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block8 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],63,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block3 (.cons rankNinePacked7V6component_41Block7 (.cons rankNinePacked7V6component_41Block6 (.nil))))
      23 407 0x201000502b80145ffabbdd72ccdd3b0a339b5d09ced06a9f39d855385c9f6811391f089cf5fedc6e2cb1ff9ecf699080a8f02c701cc019d31000901ca010303f402970082030800061201ec0284008203030708000501e1010700020303a201e5008202030700019fe9ba92b17bbbfba79501b5c5cea4bb02b89cb9c302a9d8f49f873cc1efb6e902e3e2c79cad76cbc2b48f0833fa06e23f0006670124b9c7870fcfc3831caec49d059ac18111f9c29b0502ebd911f5030200891e001c01f30105b19791e59f05a1f3ebd7eb0fcca0d8f1950fc794f6ecd90597dca7cef305048801e501ac01912700082f0102bee28afbc707eeb2eaffe310d7dff2ad8d0ac69b9b81f113afc8a2af9b05038601c8019f018c03020089032c000535010203050019b68cc7abff1caff0e0949b1ceeec8efaf51dece2ecc8a91eabde9baf830501fe01a6018f01840302008902030500030303030600068ed3f5a3830ca9c0dda9ef18d789e0f58131b29be88ba53ddfe4ebd6b70515d204d10302008960000a08010103008104000609010303050300240101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block9 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 254 0xc0a010508010901fc013bbb90af01abe2edcb01bebee7e501e3f6dc9901f6d2d6b3050190e70d880302008902dcf6cbdd09edaad7f104fb92d59f0accdedb8707aba483fb05dac6d8b502b98c81a968aed5e3080189b60cfd0302008909cfe2f2d705f784f89307b5f4a19d7de28cd50ab3d2f3b102bcd1b5df0bf2c29cbb03fbc0dee9087fa70cdd0302008908cbde8be901e7b3b5ad079eb093a305ddb4f1eb04fcf7a18f0b94b1cfe10ab3f3ff8503bbfbffd70877d70cbf0302008903030103008101ba0017010107200102929e8201bbc2bd0201a5ee0db5030300891200070a010517010303020008040103030500010100810800110101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block10 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨109,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 290 0x30303030400063501259df8c6e2a109d5fae185c50cb4d2ecf68b11f28384d79714d0db90c7dd0520cc05e303020089020302c501ba0082030305003300051601aaa2cd0292fae40201d3c10f850d000816010289a9cc02d3cdd30201c7ab0edb03030089000014000501010307000000038ec9db0101a8dc0e8d030300890b9185ef089fb9e306e6d3dd0301a08f0e81030300890af2c7ab04d5d5b70c87beaf0587a7e301c79cbd0cb990db08f985b50798ffe2080194aa0ddf0302008908f6f5bfdf08d4accf8f02fcfcbff502f5a598d502f1b9c58508c192acff08bda6d9af02e9e29de508018bb90dbe01810006230125e99fcf03c5da8dcf01b6df9ff301979e84c50386d7d6f3057aca0d8b0302008903030101008127002b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block11 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 328 0x60186017380feeaa931a4ffbfed5680b9e9c310b6ffeacf3592ba94a5052ecb06b41e00063a0105c301e10400123a0130beb3e0eb44a9bfa4f71094e6caf94e9f8586fd1a8aacacff0522bf05f8030200890203038901c400822a00160a01050000000400050101030700000003888db603cccfd203d885ac03eef0e003faa6ba0501b2c60ec10302008908bcf6f508ec85ed02f9accf0301a9b90eb50303008902eeb89d06d2ba86029bbe8203019cfc0e910303008907d3dfff08f3d18102c6cad502ea8eb902fbf0ab09ccbabb09de9cad039fb48f080193c90df0750006230101d58dbfaf01e59acedb4784bfe501eda196b14f8b87bb050181dc0dbc1d000517010372f09bc726a5b3ed0ce1e6cf0374990d95030200890385b2d0ad038b8c858103e4e5b48f0183d9acab01ddb2dbb9056cfc0ce803020089010100813c00370101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block12 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 438 0x62001050100062001bce9c602e89ab70202938411a40d0006200105010103070003000501f801c7efbc029ee6aa0201e8e510c903030f000501e201fae9e2fbeb01d99b85ebf701a8f8cbd3f948b3d7a3fd18919d8bff051fc7069c03020089020303d701eb008203030500000002030684cbd5089aecef02dea4a50301c0b40fec030348000501fa01a18cc0048692d402d181a104b8d5de0383c4ab0501a9910fb0190007028201f69ad4010197c00f840303008904bfcff502d4a989039aaac704a6adc304ecaf8105018e8a0ed10302008904e9b1bf9fdd2bd1ebf4fff101cde5eab59f0ec5f9a6fffb15828385a5a90513d605c003020089709fea9e01aebe9eb70187db89b93a94dfbd13b1cabf050189e00ec7030200890000030302f0b7dbdd02d4e1beb104a5bea9df06bbe4e3c707c6f880bb088cc1cef50997d4ebe909dd9ebaa3087cde0eab0302008911ac888901c9a280ed03ca87a7a302dc95e0cb07cbd1f48f04dcfb878109ccb79ac506dde0adb7086fa70df601d300062801030336cccccbaf01bbd88da28b5eef87efa5018b9dc88c992eb4c2d9b30562940daf030200890303010300812c00430101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block13 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block11 (.cons rankNinePacked7V6component_41Block10 (.cons rankNinePacked7V6component_41Block9 (.nil))))
      26 181 0x109ffe88f09d10a6e8cf97f105b5aa82fadf05b7cdc587fb10abafd3b2a90506fa02a501c50302008929000718010b0601020100070601060100170a0103030200066c01030302fcadd902fcf8c50381cfa503829a910280d8a60383fad50282b8ea028383d60801b0e60eac0302008900000389c3dd0101a2df0ded030300890bfaf7ef0c89c6bb0c8bfe9d0c8f9df50c90ede10c91d5d70c93a5c30c948db908019aba0de1030200890303056900300101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block14 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 442 0x60a010700000300050192010635011bc3ca80c2dd1aeeafccf6f120ce86db869f08fa8feefcfb0ed9e6fd8ca905229306bc23000635010486028c040008350122a1f4e1ddd709bbc6a48a9317ccf7d8e59d0faae899c9b11dbc99cea4bb051fd206ac03020089020303e00283008203030500000007b78f990ad7a3a50ca7adab0301d09c10bd030300894b0008080105010103050003bef4f7010199e10f9c030300890bc7a2af09b1c99d0e99becf0aa2a7fd08a6dcd40f8a9daf0d8ed28604afc682080195890f9237000601b6010784f8c70c94b6d307d6ffa107858cbd0edc95d902c7d58b0a9edea70e8aa2f5080186fe0ef5260005018a01bbf8a7b308bede89b304b6aaf08502a2e9b191068ccce6850881bec0bf028499ccd703f98ba7910878ba0ebe030200891d94fa8348efa0a157b882ab036ffc0e8b4100056d01c98bbaf35697999f01d980e4fd1cdd88b5019fc6d493056d840dfb030200897ad3bfa4f101ccc495eacd6fe6d6f2b3018b8c9eb4a72eaedfbc8d056a9d0df3030200890303030315aad7e9bd01a984feaeb9019cacbcf18f0182fbb9f6bb76a2f8b991055dd90dc703020089010300817000410101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block15 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block14 (.nil))
      26 161 0x12bfc1a485f307f6d2eaf09f069595e1acd102d29bcea5b570dec4e1e7057cac17d6030200890027000a0a0106019e01820302000906010303020300051e0110fd079d0400051e018902d803000e1e010700020313f505e600820203049602ce1000163e0152d4ca95a523b6c4add96abec3c4b70be7c1b9f352efc0d0d10528ce078703020089020304d202b600822a00140c0105010103050200300101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block16 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],55,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block8 (.cons rankNinePacked7V6component_41Block15 (.cons rankNinePacked7V6component_41Block13 (.cons rankNinePacked7V6component_41Block12 (.nil)))))
      30 270 0x3010005060102030203060005e3c6e2feb504e190b9a1e907a0a1eea5a70c9ec4d8aca30eddd68dafe1050e9d02fb01db030200890303063200050101060c01020302d102a1008203090009060103030203070007f0fbb7aedb129e9596a6a70ba5d6d1cfc917b4e285e28d10bca3c18baf0528ca07c42900073801c102cb03000e380107000bfabae4b124c6eccb954da980ecbb30ed85bec759cf99dfed052a8e07a92000063e0104da02c100820600090c01030303030008320103f59797e34ae9a1e5cf01a787dda16ea3a78cc524e18d8497052b8006e403022000055201830294008203030508002e0101071c0114bdd486f30112f203a401e801aa030300890203051500060101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 228 0x30300000400051901c5040103000c190100000281040007019801067701080100057701030303030400066f0101ff0200065801fe04020000026b0b01907710091a181647354f0c48042c1912000000020e2e766176021918624e5601850d0e2c0007170103035e3821023419770502d90901490c1000080101061901df0100061901de010006190105000303080500054f0101cb020005080101ca0402000003030280019000820591f19b0101c9ae0ccd180006270108878aaf0f93f1cb12daa599030184e70a9e030300890285ddf0c50130e2964697030300892500110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 2115 0x18d2b0b88311e9e1a2f30498c2f8d3209edba7cf2182b7828b1a99e7ecfb0cc8c9c2db05dffaadcb0ef3dcd28f088b8dbcff1da8d6d6eb16c087c1db17a3e39c9710bb94878702e9f5dce71ef08e8be30a84b2df95039be3ca8518b9ace3f15f00050faa0112b4b9a99d0bcbea948d20e9b3adf91a80e498e925def9a11cabf7a89d0edad8fdfd07f289e8ed08d5e5c3a901ed96ae99178adfc88510a290b2f50fd79ef1c508eecfdcb51e8c98f6a117a3c9e1911887a5bbcd119ed6a6bd03cdb7fc9d1fd3d0ab9905f8cb8bd121fee3bacd14adc590ad0dc4f5fb9d0ea8d1d5d907c082c0c91cddcbdab515f4fcc5a50189a198d7019000050e9f010fbe9b9db308d5cc88a309b9a7e2df02d0d8cdcf17eea1e7bb1185d2d2ab1a99b4f6ef13b0e5e1df05dfc7b7bf21e5dfe6bb22c9bbc0f71be0ecabe70e8fce81c707a6feecb74600050dd9010ec1bbeee5709dc4c51cf6b5f3c11dda91cdfd16f1c2b8ed09a0a48ecd02b7d4f9bd10bae190fb09d291fbeb1eefdb95d718878c80c7039bb0d3f91fa1c982f50ab5edd6a74f4b88079c4a000703e8010509e50109d0a99fdec714968ca994cb109d978d9c9301debee7edd704b2b7b9b2eb0ef89ac2e8ef0affa5a6f0b715c588b0a6bb12fb8f9bbff304bcb6f691b743c1da98ff0b89a4e3cf830ddd9db5949718a380beca9b14aa8ba2d1e305ebb2fda3a70b8ea4c1fea915d487cbb4ad11db92afbbf5039cba8a8db905f0b2dbd2cd10b695e588d10cbda0c99099178383d2c69d14b98abddfd505fab298b1990281bcfcb8e10cc7a085eee50f9b98d7b3f95cc0b285bd15e886c4f1c507a9ae9fc3890e8a9b86bded18cffe8ff3f114d788f3fbb90698b0ceccfd08eca9a0929113b28ca9c8950fb9978dcfdd7abee8a1a117b581829f9908f6a8dcf0dd04fdb3c0f8a50fc396caaea912978f9bf3bd03d8b6f6c58118e3fd89b1890aa5a4e482cd0fc896a8ddcf0189be83af93169584969b9b07d6abf0ecdf0aaaa4c2b1f314f087cbe7f710f792afefbf02b8ba8ac18318f2fca4befb0ab4a3ff90bf06bbaee39887118191ecce8b13d58abe939f0596b298e4e3019dbcfcecab0be3a086a2af118691cafdb102c7b9a5cef517d2ffb8bafd0994a7938cc10be89fe4d1d516ae82ee87d912b58dd28fa103f6b5ace0e50999a6f1bbe713df89faf1eb0fe694def9b301a7bcb9caf706caadfea5f911909187dbfd16b382ccb6ff4f3bf306de03dc000a04a20108b494d3010197c50af70a0006260114b5dbc711c3d4c305ebf1c10363f908f00303008902b7eaddcd0124d9db3cf10303008924000605ca010ba2c1968daf1eecd481a59305ceb1bdcfdb1998c4a8e7bf1abfb699d6f30df0a4f7ec9714eba6c1999f089c959faec318dffc93e7bb0c90eaf1fcdf138becbba9e706bcdb99bf8b07e3cd8aaebf1baddff5c6a3028fbdb1f0eb15d9d09d88cf1fbed9d2d4c112efc8b0e9e519eac9fa96ed0d9bb8d8ac910ec2aac99bc501f399a7b0e908ee9af0ddf11cb8addbf5d50ce2f0c3ac8d13dfa1c1b1078ee0eaeeb91ad8f3d6869d1bffe5c6f5d10fb0d4a58af516abd5eeb7fd09dcc4cccda107c4c2b1dde51b8ed59cf5c901f0b2d9a09115bac5c4b7f516e1b7b5a7a90a92a693bccd118da7dce9d504be96bafef91581fdafb7f108b2ec8dcd950fadedd6fa9d02dedcb58fc10485cea5fef517cfe19196d91ecae2dac3e111fbd1b8d9851be0daeea4f70f91c9ccba9b168ccb95e7a309bdb9f3fcc70ae4abe4ebfb1eaebed083df05909c8caea718daaef7c68b0984f1defcc31ccf84ca94a703b0e286beef16faf4f1d6d318a1e6e2c6870bd2d5c0dbab12cdd78a88b305fec5e89dd70fe3cf9de9c90394bdfbfeed0a8fbfc5abf51dd9d2b0c3d91f80c4a1b38d12b1b2ffc8b119acb4c8f5b90cdda3a78add16c2acdcd6cf09f39bbaebf310ee9d8498fb049f8be2ae9f0e849597fa9101b583f68fb50b9a8dabdba74f2be605f703de0006058c010700030376700082030302b08cecf303fca0a69f61abc0f702adbefaa303f784c0ff05c397faab02a8a3958303f4b6ceaf01c0f2bf85038d85f8b106a5aceb8901bea4ccb50387ea939104d3fdccbd01b988e79503859ca0c10695d9bba901aed19cd504c6f88fad06938bc8d901a9b5b7b502f5c8f0e1068defe3b901a6e7c4e505a6bf8dbb3fb6eee703d7dde1bf05a3f19aeb3a9b89c70286aec2f3059ed5b5cb37cd96f704b7a4dfcd0683b898f902e8c3b3d104b4d6ecfd028192ddd303cda696ff0199e287d5270186da0ace030200890000000001040081000003030701e0000a01010d03c1011d9db4a8d90dd2d7a19d11ac84d6b101e1a7cef51cb88cf5ed0cedafeeb110c6dda3c57c809c891aedbe90950ba2e188d90efc8ebded22a098fabd1a8896dda90abdb9d5ed0e96e78b8121baf1c7d119d5c383f30a8ae5fcb70de493b1cb21889dee9b18f09bd18709a5bec9cb0cfeebfedf20a2f6bbaf17a5ccebaf07daefe3f30bb49d99871ed8a7d5d716c0a5b8c306f5c8b1870acef5e69b1df380a2eb12c5e0baa702fb83b2eb06d4b0e7ff19f8bba4cf11e0b987bb0295dbffff05ef89b593199393f1e31095eaa1e34b8d9aa704a4bacfbb17c8c58c8b0fb0c2eef722d4cdabc703bf939ccf16e39dd99f0efdef95c122a1f9d291038cbfc39916b0c9ffe90e98c7e2d521bcd29fa502a79890ad15cba2ccfd0ccdf8fcfd1ff283b9cd5cc9aad51480d3e7a50be8d1ca911f8cdc86e122e689bbf5139bacb4b90bb5fdf0db1eda88adab22b3b5e2bf12e8d8db830ad0d6bdef1df4e0fabf21ce8eafd31283b1a8970a9e82e4b91dc28da189219bbad69d11d0ddcee109ebaf8b831d8fb9c7d315aa8b83f54f3d9106e703970302039100061e010dd9fcb8d311a8cce897138ff4fff9032eed068a0384030300890303061d000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 2199 0x19a8aa85e3069281d5ef02d498ba9312acd7ceab1b89c4ab8b07f39bfb9704b5b2dfbb148df1f3d31ecbf8f5db0bb5d0c5e707f7e7aa8b17d0a6bea320ad939b830d96eaeb8f09d981cfb319b1c0e3cb0fe6accbd11fbeebdfe91c8182c48d08eada949911c7c6f0f921a08685911de29ce9b50acbf4b9c11589fbbbc901f3d38bd521a4d1b4850e8ea9849116eb95e0f103d4edb0fd178495a10fefc3a9b91fd1999bb90cbaf0ebc508fd87cfe918d5c6e48121b2b3c0e10e9c8b90ed0adea1f5911ab6e189a9028680c7a511debfdbbd0ea0d6bfe11df995d3f903e79aeccd13bfda80e51081f0e5891fdaaff9a1168f9be1a702f8f3b1b322a9f1d9e30f93c9a9ef17f0b686cf04da8dd6db019ca4baff10f4e3cf971bb2ead19f089cc2a1ab04ded985cf14b79899e71d9484f6c709fddcc6d306bff3aaf71698b2bf8f0ccd9ea7951ca5ddbbad18e7f49fd105d1cbefdd0eaeb8ccbd1e86f7e0d51ac98ec4f907b2e6958520d6b9c1970dc09191a30a82a7f5c719dae789df108fd2f1e51fe89285fd169cfdee834f64c108ae038f000c039a010cc2fdd3db06bcdbd9cb22b7a9fcff1cb18882ef2698f0b7f32092cebde314868ac9c30dffe8cfb309b6b1d0fb03b08fd6eb1faaddfa9f19a4bc808f238ca4b5931d8682bb8310f9bec6e30af39cccd31bf3d4dbb515edb2e1a509e0eeed8503daccf2f50dc2b5a7f907bc93ade923b6e1d19d1db0bfd78d18e788d8d512e0e6dec506d4a2eaa54e80f0950ab5e9a59904afc7ab8920aa95cebd1aa3f3d4ad12cdf0d3950cc7ced9853b8ae4e522bbfb82a9049cd19fd9269dc1bd9d1a90fdc8fd148adbceed0fc1a4d0b509bb82d6a525b5d0f9d91fafaeffc90190859cf92390f5babd1784b1c69d10fe8fcc8d21fec7daef1bf8a5e0df0febe1ecbf09e5bff2af13cda8a7b30dc786ada301bac2b98323bbb2d6c71ef1fbd88f18ebd9ddff0cdf95e9df06d8f3efcf10c0dca4d30ababaaac326b588cdf720aee6d3e709a88ccaf503a1ead0e51f9cb8f499199696fa8922fdffaf8d1cf7ddb4fd10eb99c0dd0ae4f7c6cd1be5afd5af15df8ddb9f09d2c9e6ff03cca7ecef14ccdffbd10ec6be81c11fc6f690a34f509a07e5038e00080588010605840107e4d2870101caf40cd30a000601da010303028a01920082028bd4efe113d4928502d6eeaecd5eedd0f153d3c0a501f5a0cec9019eecff9102c0ba8db501c4b9dec702e686eceb028fd39db317d2bfd70cb8af8b01ae85bdaf57d1edf701f99efc9b3683bc9301d7d0cab701819cfaff02a2ea89a30297cff8d71fcf9afb02e2e9b7c36ae8d9e70388b696f90190b5b99d3a81e9e501dbcef88901d0b4e7bd02f281f5e1029bcea6a923cdc8cd02c19b85df499aa883038cb4c4cb0194b3e6ef18b3b88101ba80c6a53e8097b7270185ea0aa30302008900000180ddd5990131929446b90303008901d8000608fb01298f9fe1b702eeacbd971db0d384df2ad1e6a8c305f3b9cbaf1394ccef932dd6f3b6db07b68092bb26bffaafa71f878b871ae1add2cf2882c0f6b303a494999f10c5a7bd832b87ce84cb04e6dae0ab0bb7a4b29d18d8b7d681339ade9dc90cf9eaf9a91bddc4e49928fed887fd0ffef887c11da08baba508e7ff808d168992a3f130cbb8ebb90aaac5c799198e9fb28926afb2d5ed0dafd2d5b11ad0e5f99503c9b49bed10eac7bfd12bacee8799058bfae2f913efd4cde92190e7f1cd089187f19115b29b94f57a8ee9dd0e9ba28dc128ddc8d58902bcd5b0e911a0af9bd91ec1c2bfbd05c1e2bf8112e2f5e2e519b3bfb4d726d4d2d8bb0dd4f2d7ff1af685fbe329d9dfe6d303b8ecc2b31dfb9389fb2b9ca6addf16e49a82c72485ada6ab0b85cda5ef18a6e0c9d3278abab4c369c790a31babedd7eb28cd80fbcf2f9dcacdc108fcd7a9a123befdf0e930e09194cd0c81e4b7b919a2f7db9d2397dae10dc4aafec51494f4d0b721b687f49b08b6a7f3df15d7bb97c31ca884e9b529c9988d993099e1df8b4f3ad306ef030200890390000640010883d5810101b4af0ca30a000703f201b3a6fd0eb9909112bc84db0376fc09fc0303008902a1ecc99f012bd7c944af1f000a03b80103030700030305c2c5a30101a1b20bf7100006039e0105e68586e90a8180d7a56a8be69d058587b6d908bf85b7850cda8187c103c38c96b907de87e6f50df18697bd3f95d5f908f58cf6f10d9088c7ad10ca86c7d903989686950bce8da78d0fe988f7c929dacde704c4d69ea30cfacdbf9b1195c98fd70382dafe83079dd6cebf0fd3cdefb702a1ddadf308b4dbdebb0ccfd7aef703b8e2bdef07d3de8eab0b8ddc8ed70fa8d7df930691e2ee8b0aacdebec706fdf1ede30b98edbe9f0281f8cd97069cf49dd309d6f29dff0df1edeebb04daf8fdb308f5f4cdef0f88f2feb701d782bcf30a8cf9ddeb0ea7f5aea715879cd304b082ed8f0ce5fa8e871180f5dec301c1c7b4e105dcc3859d0e92baa69560c9e4d1049ac7e4fd08b5c3b5b910ebbad6b103b9ca94ed09ccc8c5b50de7c495f104d0cfa4e908ebcaf5a50ca5c8f5d110c0c4c68d07a9cfd5850bc4cba5c10dd2898ddf2098cc9b08d68fed930cf18bbdcf10ab89bdfb02f998fcb70baf909daf0fca8bedeb0addc48904a5d994c50cdbd0b5bd10f6cc85f901b79ddc9705d299acd307dfd794f14f6ab909d80389000501eb0196d1a4bd01278b9c42ba0a000801eb01030301b6e09701018ac20bdc0c000601d701068e93d103d6abf1b504ecc6d2fd02b2c3d6e102a4f69dd505f593fbb901818e838104d1abe0e52f99f5d703ffb7d3bb0595d2b58302dbcfb8e702ce81ffdb13ff83bf01aa99e58704fab7c2eb0181b1b9e304d1cf97c705e7e9f98f03ade6fcf303a099c3e76696c7cb01fcb1a99305cccf86f701aabd9be904fadaf9cd06d5819503d6f2def903c9a5a5ed018fa2a9d102a5bd8b9905f5dae8fd01d3c8fdef05a3e6dbd32fe0e39b03fffec0ff05e88daff103ae8ab3d5059699a2c7275bae09c203020089019cf3c0890121c68d41a203030089000000000105008101dd001b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block19 (.nil))
      19 980 0x2c181e58b02e5d9ac8303af88b9f303d3e080eb058b95e3c305afedaabb05f99cb8ab069df3ffa3039cdc97b903c1b3deb1048ae2eca104afbab39905e6f095f1068bc7dce92defd48d52c79b8504d490fc9504f8e8c38d05c297d0fd05e6ef97f5779de481019bf5aaf901e5a4b8e90289fbffe105afebaec305d4c2f5bb069df283ab1bc2b3d701d2f896af01f7cfdda702c0feeb9702e5d6b28f068bc5e0f10996919d52c59f8d779ce685049d8c94e704c1e3dbdf01c0cbf3f52701f7970baf01c2000803a70106060108039d01099df5cdbb0b80c0a2f30ec5d5cde310a8a0a39b199595ceb301afaefdcf04f4c4a8bf06d78efdf705f2f383eb07d5bdd9a30b9ad384930cfd9dd9cb15ea9384e317ccddda9b01c9c1deef03ac8cb4a71181cab29112e49587c916a9aab2b9188bf587f107b0b98ced099383e2a50cd8998d950ebae3e2cd0dd6c7e8c10fb992bdf912fea7e8e914e0f2bea10485b6c39d05e88198d509ad96c3c50b8fe198fd0780c2d5a108e38daad90ca8a2d5c90e8aedab8116f7e2d69918daadabd102d791b0a504b9dc85dd03d5c08bd105b88ae18908fda08bf90adfeae1b113cce08cc915afaae28118f4c08cf1018ed9bc8d0ee497b9f710c6e28faf148bf7ba9f15eec28fd705938694d306f5d0ea8b0abae694fb0c9db0eab30bb994f0a70d9bdfc5df10e0f4f0cf12c3bfc68701e883cb8303cacea0bb078fe3cbab08f2aea0e316c7ec9ecd18aab6f48502a79af8d90489e5ce910cf6daf9a90ed9a5cee1129ebaf9d1148185cf89088e92a6d709f0dcfc8f0db5f2a6ff0f98bcfcb703a5c9d485058894a9bd12ddd2a7a74f01a7bb09e20391000602fa0107000303070000000800077401094e010af50405bd020100030305ba0403000f000552010602cc0111dd9ef304d6849f08b196b50301b1ea0bec0303008975988cb10141a694519a0303008924000e02a501061c0103030b93040100070007040108000200070101030802000501f80104bf020005080104be040200000303079d89a90101f9920e820303008900000ee9e5c51287aaf913d68dd30301a4a90bb1030300890193b1b49332fc8abf01b9e9a79759b3fdc30286d98d9f01a6a3e3cb02ad9180a301ccdbd6cf02c0acf9e501dff7d0911f8cfce90286afc3956bfce2f10bc7b99d0192b4d5f531ffaca10af4a58901f296ebb531ac988d0298cedeb97e9bfe951de6d4c101a4d3f199449ec7c501b7efeadb57bac18701dea7dddf7df2b48b02ab97c3e701cae29a9309f7c6eb01f19a8d971d93c0ad0284b686d943cbb3b102aaedf9dd56e7acf302be89f39f6a83a6b5270182f30a940302008903030601ec00220101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block21 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 367 0x983b8b1cb01c785eddb08b492ece50c92cee4d105f5acd69502e6dbcef70ce2b9d59f09d3e8ce810879c40ccb2d0006240105b5c28bc503fad88da505cff6ecd3039da38e9504f2c1edc3056aea0c9c1e00066c012aa6f6ff01e999bdd101bba48a99035fd90bf903020089049d88c68304c2cbbfaf01b4adc28101c0eebfe504dbcdbaf70559df0bd00302008906eee3b9d710d099929908d6aa87d3119db0d6ed0bf6e6cfe909a3c1cca703fcf7c5a301a9d2c1e10857810bc966000e01b0011a01ac01108cc38701e0a983eb0283838ed102c8b7a49d02eb91af830566f30bff1d00076b018e8c8fe72faedacd0181bfd2d3035c960bdd1200055201e2c1e2fd06a6c9cd9101a0eba0ff04a4e0f6db05e6dbe1c90556b80bb5030200890ec0a5feef03aff7f9c7128bd3c68d0b99bff4c507e0b68be10683f197af02cae7aecb6ea2ba990853e70bad030200890303010300815700170101070601030303030500010300810a00150101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block22 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block21 (.nil))
      25 363 0x3030200055a010e6401f3839f03fab8ff02d181c203fe93ef02d4dcb20501b09d0eb50302008906cbfccd09e391d10aa6ffe70b81bdaf0baedc930bc5abc50bf2caa90c8999db0801a79f0ea90302008947000b2201091c01020303030705000e1201060101070601030303030500099cd0d5e30ed6adb1970389c5c7a102cf8ec2f109f2c7afe50683cfb7930da788a48709b890abb5080186b50d8a3400056d01dacb8c850dc9cc85a9078ca4fbc708ec88ddcf09dbfaced302aee1d3ed039ed3c4f10bbbdeb0db087eae0ceb2c000622012389ef9373e584b701f6e595c903fce5b7ed04ffe5c8ff056f8a0cbb1c00076c01d9dfa2f301b1fc97e9028e8cf5d30363bf0c970302008905cebce5810581baada505f6aa88ab01d5e8e4b702cad8bfbd055da80bee030200890cbfd687df0bc6a38b04959cd7f509cce59ead0ca8c9c1c90dd6bbd39710b29ff6b311e0928881085abc0be6030200890303010100816f002f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block23 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block22 (.nil))
      30 466 0x30302d5f29202f29def0201e3f10fcf030300891400080a0105000000040005010103070000000290ecc70399c1c703b0a58703ddec8703f4cfc70501b5e30ed21f000501eb01c394f105b2808106f2c7b704ecbbc309f3d6a306ad82f90bb49dd907edcaaf0801acc20ec5030200890c8aa2a38308e4fad3ef089ededc810bdcb7b7990792a6eca50b969bbfab06cc8af4b70acfffc7bd08019fe80ea20302008907ff99d9bd0af695c0d102d588c8bf0992e590a70cb1d3b49b71d898950490c6bc8905dffdce830801969f0e800188000625010194b28d9303e7ead5bf03bdb5c6b102e8cba89502be969987050184890dcb1f00066a01338af4db1183d1c901b79692c30376a60da40302008904adc3a4e90487e894ad0394a6aca301ada2dc8f39e0f485056ef90cf70302008908d48edb9705f6dab4d30d9de2dddd02a3dceb950ca9a6d0f109cae5949f048de29afb01afa0dea9086bc80cee03020089030304ddc0fbf10dbab1edd506f4c287fb08ecdb938309e8e7d8c702a6ebada903a2f7f2ed0be180e3cf0861b30cd50302008906ffd3b3ed05b5fde2c10dd1eacacf01fdde8db70d8ece84eb0a99caf5c504afc4d6f901bac1c7d30856f50ca7030200890103008101d000390101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block24 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 531 0x71401090a01070000000303030308000635011789bae4cd8d09f1e2ab8ee107d8bea1c4af03a5f68eafcb018cd284e599051cdb05f723000501ab010304a30289008203030500000028e9a29f9ce717d9f78cefe31c8bd4b3f1cd24ef8f81f5a129a0eca8f78b051acc05e8030200890182d5a3d45aa7c7e901cbd593de01be9b9fe53fb3dff70501ba9a0fb303020089000004b1fac703e0e0a509ffecab0301af870f8e03030089030301a6f7f2cd02eb9ac3b937d2d0ef03cdabebef0199e3f9a5050199f00ed5018d00066b0108eb91f9019bbdd9ef33e9f3a5030189eb0eab0302008902f4c5e0d3039184f4bf02b7f5ccb10185d6fc952cc7d487050181a20dfb0302008907dba0819b059affdb85078294d3cf449ccdfb0ad0bec4e302abb1c6c50cb7d3bdad0492c6bf8f087daa0df165000601ca012a80838b0684a6c0bf09a3add5890dcce1f0c10281b7c095038be4c78305a0bed4df06aaebdbcd0871be0dd62c00054601c9bcbfff01faf5addb06b184d7d10ca3eeba9953d1e4c90290ac9d9b0589e18ebf06c6bbc7910865a20da4030200896c999d932488b4b101c7e192fb035e910cf50302008904c7b88e8b04f89cd6e70580adb8a10590cefb950598dfdccf055bd50ce7030200890ca6e6a8bf60cef9a7048cf7b89503a5abdacb0ae5c8b5f106d1d499b90e91f0f4df09fdfcd8a70859a70ce0030200890303030301030081019f00430101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block25 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block23 (.nil))
      20 92 0x150c010f1401020303030705000d0a010a440103030db2ec954aae8d9301a4c9d6c968ebddd201c387a7880501b3ce0f8f03020089000008f0c59b09b6ea8d0392a3af0301a8ee0eeb030300893a0005010103050200240101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block26 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 615 0x30302e7e4ce02f9b2870201f3bd10ea03030089000016000501d50103010006350109dc8bddf88f20b2c1b7eaab039ed99fa88517fcb280a3b922ab9eb0e193051eb1068d230006048f0104c3029e008203030500000011d0b8b0e4ed13a5b786fdc121a1daefe1cf148ff6b289eb228c9a9aedf9051c9305fe0302008901d79cd3e101a0edde8f01e7ecf98d0185d6a3a601ccd5bea40501c5860feb5200064a013db1bad0d312bdbbabbdff1ccb92f79af10694beb994d510a29684f1c7051abb05f00302008936c6dbbd01a5ea80e901b8aff1db01ddbbd3bf01f081c4b10501b9a00fc50302008900000303039c828e0101a2ec0f8b03030089030318c4f0e350a4e68962efb7eb030191ef0ee0030200890cfcc5d103cdfdbeb502e7a8db9b0199ff94e733aab1cd050188e60eae0302008908d995dc9f05c3d4c0a30ba790e7c506b2fdc4850a9ffb88f10c96b9eba703b5a982fb05abe7e5b1080184d00ea401c1000601c80107f4c5ccd901c49d9cbd02d1c1eef30ce3a09bfb04ec8b93df70c0cfd105f9afe69501fde5a28708788c0e890302008946a1aca50c8680cbb904e3b0ba870dbab0a5af04828099930697e093fd0ac3a089d10cd98084bb086b960dd503020089439cf4f116b4a6fb609bf3a90363cf0da5030200897ad184a504d2c79bf903ceb7b29701c697ded34287f4f10561810d960302008904a6dcc1930ab1c4849f01b7c9c0b10eb583cbc10db6f7e5e505bb8987d304bcfda1f70bbae09aad085ec10d8e030200890303030301aaa69aafdf2583ecc7bb01e0c798a1f5609ec1a0e9208a95e0a30553ae0ce40302008902030103008101f400450101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block27 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],97,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block25 (.cons rankNinePacked7V6component_41Block24 (.cons rankNinePacked7V6component_41Block26 (.nil))))
      19 156 0x8060102010007019501070002030fe306c50082020304ab02e110001643012198c8b9cda7219f87a1eaa321a091ddef8d21a2a6d5f8e121a3b191fdcb0522e606d42300077701dc02c703000e7701256b010949010601000d43011bd299e8dad51af7b0f394c9099bb3a2f3c708fd90a6b1c31abaeafa90c10523fc06bc03020089020304f202be00822f00080c01050101030502001e0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block28 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 504 0x303020307000981bff907ce97c107b0a68d0bb89fd706f4c3a50b9aaea306d6d1f10afcbcef0801bf9511e02c000503c8010908010602c5010500048fe1f50101b2ad10b3030300890fb6abfa04b2acb90fbec1e80ee1bc9d06d1d3880aab84ed029b9bd805f4cdbd0801acf610a83600070285018afd850f84ded10581ca9b03019cca10880303008901dfed9abd03e3cd869107d395d1ff09a3d392c704e5bcfbfb02c6b1f0d508d585c7e906b5fabcc308018bdd0fcd0302008920f9add94fa08bf31ab5aed1030181f00f96030200897db4adad01c0dca3c101cbf8a1ef01e2b09ecb01edcc9cf9057ebd0f850302008909c8edcbcb0983e7b7a70782fb8ec9089796cdd10381a2bd8d0696aaa4f30180b694af0495bdfc95087b9c0efd01ab0006530101fcd7d4e901b5b885ad549d9ca30391e8f18f02b0ce88850572920ed40302008904b5829cf70789f7d6a309c4f2a79d5c80e6e502adfd9ce10396fbb7df04e8f7eddb05d1f688d9086cd80ecc030200895100050101030203020301ae9382cbab01a9f9e283b701cea8ecfab938d3a0d6bd5d82abcdbf0554bb0dcf03020089020301c0dd8481853291ec94b901d7db90cdd75cb9abd8931ee8b99db1054fa50dbc030200890cccf4e68710afcf9e8315a29bb7ad05bac58a810aad91a3ab05498b0d9e07b0030200897400530101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block29 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 497 0x6080105010103050003cfb4c30101c18211870d0005019001030cc806b4008201a28ee4aa01edfdfebe01fad0c2ec0293f5cbc802a0c88ff60501aedc10fc030228000603a801030302030cee068b00820194b4eddb3fcdc1a731bca4c91599eb8d0788ceaf0501a9ba10db0302008900000887d79b0d92d6cf08abc4bb0d9ed0af0fd896a908b7be9b0af1849503d0ac870801979b109d030200896ef701018cc70fe40303008902afb4c102e0b29102e8c78902f8f0f9038185f1050188f00fd37b00055201eceeb8b905fceaeb9902a4a4e89307ffed86cd05c4e984c904a7a783c701eca381c34ee180c1080185ac0fca2c0006510144e9c8df01e8bcb1eb16f8c2f54dbee5f902d5c8f7f3057bc30fa00302008906c4f1b9bf0199ffe9d10296fb93950af8d8d0c90490f1e69d5cfeb187058ded8fe101d9f9dacb0875cf0f97030200890303029bc493cf79c1e3eb02889ca2cb28c0cbf901b79b8ad90569a20eda030200890cd4dfff05b6cddb01b1f0a8ed01e7c4c901aea19fdb0564c90ec4018c00062901020301b5cddd92dd6b9ca292d101c5d7d9b7df01acf1f0b7db39d0d092c9055bb40e95230006270101a9e8dbe4b348e3de98df01c4dbcacb9118a19fb2f50194998be5a70555e70e810302008902030d99f58f9d014ac20dba07c90303008937004d0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block30 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block27 (.cons rankNinePacked7V6component_41Block28 (.nil)))
      26 327 0x20339b212b0008208000501ed0182020307000fa2fac5c8e103c9bec2d685058bd3c1edcb088ffdc09cd709d292bfb49d055b8716aa28000a018b0107000eaeb5e2e1c30693f2bcceaf0c8fbefde0c10286d0e9c4e508829daad6f70576c015da2500085c01000004cae5faf905cfcde6fd01c3ccd3d32b889f9b069281dcff02d2a2e3f1028680c9d504f9bda8c70801a8d0148e2f0006250101afa5eced01ec85d4c10198a6baaf028ab5c8ab01b6d6ae990501aba513e6030200892300120801030303030500000002030cbb06fb00820180c6c9b90101c3a012b8030300891f002101010f68010b84a18af2c109dae68eb2e509bec6f9d2eb098688d092f708e9e9bbb2fd0508dd02c901d42500082d01039cba8a8db9049efee1b9bd0189be83af930ee285d384bf0bccc4f4fa950506d802a601cb030200890303062c000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block31 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 252 0x606010501fd018202031dbf14f60082020328f914c0008202032fe5119a0082030300000203030307220007720102f5b6e10101eee812fc030300890cc395d809e6d68a08b8b6a30301e7c512f020000601960108defdc5068491fd0cd6dee70301d1d412cb030300890dffcfc50fd8aee10aa8ecc9039494a910c4deaf0edfc8a70b959c9709b0868f0801bb8c128603023e0008640107320186e1880eb9e4df0da4b5b605cc96bb0af9d6e404b6e79209e4a7bb03a1b7e90801a4ff11aa0302008903032b00062c0103e7f7ce04b391870eafe687030191c410f2120006100104a78db60101829f10ad03030089030303030513004a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block32 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block31 (.cons rankNinePacked7V6component_41Block30 (.cons rankNinePacked7V6component_41Block29 (.nil))))
      36 415 0x2dd4c9e92584adb00cac8f900333b004f9029f1300084101030100050a0103030500020306000203020306000b999498cff90192dd858bfd03dddc889ad308f3da8eb7ff0bbed991c6d50511ee03a901ec030200890303063a000602ca018202031ce5179c0082020333cb148c008203f4be8ea9c507bedeac8af901a6ea84e39709a3eebafbd3038bfa93d3f1053dc316ca34000a280154fcad8f9f4d81bbd1fb1ca9b9dab519d5e99ba947da9ad3e3057ce314f51e000801dd01000001cbbbdf8701f2e8a1db019eccbbcb0286bec38501b2a2dcf5050190d5149221000618015bf7b187468ea5e13eeba1ff030193c213ff120006440101e1d49bb701019bc613a803030089000005e7b986cf3dc29bfb06cfdc9cf5038c9d9bb504ecb4ced9029ac9b4a703fae0e7cb01a8f5cd990801a0e913973e00062c01088cc4ac0ad8e2f80b9092da07bed4b70bfef29e07f684990cb6a28008adb3fb0801a8bc12e82600062c010bafadcd0cafb0a90894f5a90ba6c89d0cefb1d7078c8d9d08d4f6d702f1d29d0801a9ec12bb03020089000003030303073100440101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block33 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block32 (.cons rankNinePacked7V6component_41Block20 (.cons rankNinePacked7V6component_41Block18 (.cons rankNinePacked7V6component_41Block17 (.nil)))))
      26 2193 0x197eda8970102e7d20d8b04a50d000c18014099facf0101cdb40ad603f403030e000603a60106060108039c0107f58fb7cd0a8bffcfc50eb9dfffb510d0d097ad01facfe8e90491c080e108bfa0b0d10ad690c8c90fce81f1bd11e4f289b51692d2b9a518a9c2d19d09d3c2a2d90beab2bad1109892eac112af8382b906d6a2bba708ed92d39f0d9af3838f0fb1e39b875be2ecc302f2d384bb07a0b3b4ab09b7a3cca30eaf94f59710c6858d8f14f3e5bcff178ad5d4f708b4d5a6b30acbc5beab0ef9a5ee9b11909686930498c8c2db06afb8dad30add998ac30cf489a2bb17e6ba9a9334f98bef04e2d9bbdf06f9c9d3d70bf1bafccb0e88ab94c312b68bc4b314ccfbdcab05f6fbade7088debc5df0cbbcbf5cf0ed2bc8dc702f9dbc6b50590cbdead09beac8e9d0bd59ca69516c7cd9ded18debdb5e503c3ecbfb905dadcd7b10ad2ce80a50ce9be989d11979ec88d13ae8ee08504d88eb1c106eefec9b90b9cdef9a90db3cf91a101daeeca8f03f1dee287089fbf91f70ab6afa9ef15a8e0a1c717bfd0b9bf02a4ffc39304bbefdb8b12abc0ba9514c2b0d28d18f09181fd01becff3d90faea0d2e311c590eadb05ecb0a3c94f7d8808e403c303900006039c0106000303060005d3ddbbf51fdae5e88d0e8ba7b8a505a3c8a0b11efabbb1851692dc999104c39de9a91ecaa695c10beaa8938d0382c8fb9914a1f28fbd0bba92f7c902a29ec4911ca9a6f0a90ad9e8c0c101f289a8cd20ad81a0df17c5a288eb05f5e3d9831ffcec859b16e4f7d1e30dfd98b9ef1f9cc1ce9316b4e2b69f03d4e4b3eb1ddbece0830c8caeb09b03a4cf98a71cfbc2a8fb1493e3918702c4a4e19f1ccbad8db71081f9e29b079a9acaa718b9c3decb0fd1e4c6d706b9f0939f20c0f8bfb70ef1ba8fcf0689daf7db1698c4b9b30db0e5a1bf1ed08eb5e315e8af9def0cd0baeab703e8dbd2c3158884e6e70ca0a5cef307ecb682f921f3beaf9110a3ffffa907bca0e7b5219393f88918abb4e09506dbf6b0ad20e2fedcc50e8380da91059ba1c29d16bacad6c10dd2ebbecd04baf78b951ec1ffb7ad0cf2c187c5048ae1efd122c5d9e7e319ddfacfef088ebca0872295c4cc9f18fdd098e71095f180f321b59a959718cdbafda31499cbb1a90bb1ec99b51cd195add913e9b695e50fb5c6c9eb06cde7b1f70299f7e5fd4f519d07c10396000a03990107001ce3c5d9992693efedb110edb1fe8d1a9ddc92a521889cdfc902b1b4dc8d15928984bd1ec2b398d501cab8d4d50afae2e8ed1ddbb7919d278be1a5b505ef8fdb850f9fb9ef9d22808e97cd03a9a694911c8584aa8725b5aebe9f108ef0cefb19bf9ae39320a9dbb0b701d2f3acfb14b3c7d5ab1de3f1e9c36bf7a5c30a9ca1b9db1cfcf5e28b26ad9ff6a30590ceabf30ec0f8c08b21a1cce8bb02cae4e4ff1ac881cbe323f8abdffb0ed1edf0d718829884ef1eecd8d29315f0ced712f6c4f7871ca6ef8b9f27b686def308df9edbb71bbff383e724f09d97ff03d3cbcdcf0d83f5e1e71fe4ca8a97018de286db19e9c09cd12399eab0e90df3acc1c517a3d6d5dd1e8e97a38127bec1b799129883c7f51bc8addc8d26d7c5afe10880ddaca51ae1b1d4d52491dbe8ed02f58a9ebd0ca5b4b2d51f8688db852fa0d7c9198afeedbf22bba981d70d94eb92b316c595a6cb1dafd5f3ef26e080888711b9c298e31ae9ecacfb0bbeb8ab9d14eee2bfb527cfb6e7e508f8cee4a921d4acfa9f02fdc4f6e31bd9a38cd94f40e90781038f000a06cf010583f3f50101a3ff0bb00a000602d60109a9c4df0e86c983038392cb07e096ef0af3eda30fd0f1c704cdbb8f09aabfb30e88beab12e5c2cf07e28c970cbf90bb0fd2e6ef14afeb9309acb4db0e89b8ff06999bd10af69ff514b0a8bd04cfede107e3c4950cc0c8b901bd9281069a96a50af8959d0fd599c104d1e38909aee7ad0cc2bde1119fc285069c8bcd0af98ff114b688b504d5cdd90e8fd6a112ecdac501c2f1f9069ff69d0fd9fee514b7838904d7c38109b4c7a512eecfed038e959106a1ebc50afeefe914b8f8b104d8bdd511a5dfa701c5a4cb0affad930fdcb1b712f087eb038fcd8f0cc9d5d711a6d9fb01c799f306a49e970fdea6df14bbab830391c2b707eec6db11a8cfa301c894c70e95b69912f2babd07ef84850ccc88a90fdfdedd14bce38109b9acc90e96b0ed06a693bf0b8397e314bda0ab04dce5cf11aa87a101c9ccc50e96ee974f6c95099e030200890187bbcaab0127dbea3fab0303008902d4000604ad0106dbcdd5adb108dda8d3a7950ce0decf9add0ee2b9cd94c118eb80c2f5b51aecdbc0ef99018bf9d790b9038dd4d58a9d01c1b6d2e0ed03c391d0dad107c6c7ccce9909c8a2cac7fd13d0e9c0a8f115d2c4bea2d519d5faba969d1bd7d5b890810de6b784a3df0fe892829dc313ebc7fe918b15eda2fc8aef0291d28c99bb0493ad8a939f0896e38686e70a98be8480cb08cca081d79b0acdfaffd0ff0ed1b0fbc4c710d38bf9beab1adbd2ef9f9f1cddaded998302fccc83baa304fea781b4871bfc89e290bb19ccfab7f7049d82f6abbf069eddf4a5a310a7a4ea869712a8ffe7fffb16acb5e3f3c318ae90e1eda716e1f2dfc3f718e3cdddbddb1ce783d9b1a30184c6f1d8df0b8d8de7b9d30d8ee8e5b3b711929ee1a6ff1393f9dfa0e305a2dbabb4c107a4b6a9aea50ba7eca5a1ed0da9c7a39bd117b28e98fcc519b3e996f6a91db79f92e9f101d4e2ab91ad08c4a8e7fd028a9fa6e1e1068dd5a2d5a9088fb0a0cf8d1297f796b0811499d294a9e5189d88909dad1a9ee38e97910cadc4daaaef0eaf9fd8a4d312b2d5d4989b14b4b0d291ff58dfe2a0cb02dabae09aaf06ddf0dc8df708dfcbda87db18d2c58bede11ad4a089e7c573bea088e502f5999e82c912e892cfe8cf14e9edcde2b306f8cf99f6914f2fb306960302008903030700030301877700820194a2e3010191e30b8503f40006260106c9ddd714afde9306e59fb103609308fb03030089028598eafd0123a79b3dbb030300890000000003030303072d00300101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block34 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],79,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 2100 0x6d593c5a317c4f9ab8b16b5ddb2cf04b6dbd4ab138889c99b018987eaf722e8d3b6c710e9d1d8a308ff8e8cff19eef3f2e718dfd7faab06e0d69c8715b28490f703b382b2d302a3e6ba971393cc9fff0a948bb0ed1b83f196d519f4d59e995f00050ec20116c781b4e504c7ffd6c103b8e3de8514a8c9c3ed0cbe85f8c91dadebdeb11c9ecfe5f50a9fce87d118f0fbfcc106f1fa9e9d05e2dea5e116d2c48bc91191fb88812281e0ede920f2c4f5ad0ef3c397891dc4f18bf90bc5efadd50ab6d3b5991ba6b99b8113bbf5cfdd01bcf3f1b92dd7f8fd119dbddee51feeebd3d50defe9f5b10ce0cdfcf51dd0b3e2dd14d0f2f3cb019000050db70101c2d59ceb12b2bb82d32183e8f7c30f84e7999f0df5cba0e31ee5b186cb16faedbba704fbebdd8303eccfe4c714dcb5caaf3efbfb9311aee1e0fb109fc5e8bf218fabce4400060cf2010690e980f10581cd88b515f1b2ee9d01d3f99f8112c3df84e911b4c38cad22a4a8f29519a4e8838307a5e6a4df0696caaca31786b0928b0e86efa2f91ef6d588e115f79499cf4f528607c64b000b07ca010026948c868f12b1ab8fd712f2fbbabb2797acdbd714b7ecbae7558bc4af0196dbef9315bb8d90af1986bfbbeb05a3dec5b305e5aef0971a89e091b307aa9ff0c31bced191df1c90a1bcc308adc0c68b12bfd996d926e48ab7f527a5dae2d913c2f9eca163b9cbb11587eaeccd15c9bb97b101e6daa0f905b28cccb519d6bdedd11a988e98b506b5ada1fd1bdcff98e107fa9ea2a908bbeecd8d1ce09feea9139e85cfc127c2b6f0dd2884879bc114a1a6a58901c1e6849915e697a5b516a7e7d09902c586d9e10690b9859d1ab4eaa6b91af6bad19d0793d9dae51cbbabd1c908d8cadb91099a9b85f51dbecca79127d0e4f7df01f400050ac00114afd4ac8b4cf3b5d315f4c5acb70291e4b5ff02d3b4e0e316f7e681ff1ac398adbb06e0b7b78307a287e1e71bc6b9838308e6f8e2931d8baa83af1dccfaae9309ea99b7db45000509fb0119d191f15ba1bcd514ffd2ddf102a092bd8116c4c3de9d178694898103a3b392c90db5cbe39721d9fd84b3229bcdaf970eb8ecb8df18cb8589ad04e8a492f50efabce3c34f41bc078549000a04b3010fa5958b16d2c3d71aa99afd0301a5d10bb7120006300101edb3df12acdebb068ef4e90377b409da0303008902b184e5f50585d5a4e906affdc4a303288edb3fd32a000a059b011387a58efda30fdfdcc1caf70990cba6e69f05e982d9b3f315bcbbe3bad71294f39688ab0bc5e1fba3d3089e99adf1a71aa6e98cb5bf16ffa0bf839310b08fa49ebb0d88c6d6ec8f1cdbffe0f2f319b4b793c0c712e5a5f8dbef0fbdddaba9c31df6cb8b91cd1acf82bddfa113fff1a2fac910d8a8d5c89d12bdd2ccc11d8499929cd516b587f7b7fd138dbfaa85d104fceafbc7a901d5a2ae94fd1b9fb5a0b2e517f7ecd380b907b281d084dd048ab982d2b11dd4cbf4f0991aad83a7bded13bbf2f6b7e11094aaa985b509c5998ea0dd069dd0c0eeb115f189caf59512c9c0fdc2e90bfaafe2de9108d2e795abe51adbb6f3effd17b3eea6bdd110e4dd8bd8f90dbd94bea6cd1d90cdc8adb119e984fafb851399f3e096ad0ff2ab92e4811eab98f2cc8b1b83d0a599df14b4bf8ab587118cf6bd82db478bba86ff1db8e6f9d79316e9d5def2bb13c28d91c08f05b1b8e381e70289f095cfbb1bd48387eda318acbababaf707e6cfb7bf9b04bf86ea8cef1e8999dcaad71ae1d18ef8ab09819ae1ddf505d9d294abc91fa3e586c9b11bfc9cb997850bb6b1b69ba9088ee8e8e8fd01bfd7ce84a51eb1b38dd4b90cd0fce0ba8309a9b49387d702daa2f8a2ff1fcbfeb7f3930debc88ad8dd0ac3ffbda6b118fced9d8ebb4f2ff0069a03dd000a01980107eba19d07b0f3e1159e80ab0301939e0b8c1200062f01098da3a97cf3ed0793bbcf036a9309b50303008904fd9ce2e30190aeb0cf02dcc081c50323d4b93de2290008690101e4f7d18dc303f5d9b3f8f304bfa1de96dd01bbced081cd04d4e1a4a2d504dfc187a8d1029ad6c0abaf03a387b1e1875e9ceae3e51fb4a3cbf701e6cddc99bd0b28a705ed45000a04bb0105edcf9712cd819318fcda91030183df0ae40303008916001201010b04a801c8f6e3990bd682b2e91bf099d289018ebdddcd06e190a7d10eee9bf7a11f88b396c104a6d7a2850d91c3b0c1159ecf809102c9fedba50ad78aaaf510a9dcf4f918b6e8c4c905e2989fdd0defa3efad3eb5f58f08cbc1c4df18e5d8e3ff20f2e4b3cf03d6cfb9c70be3db89971bfdf2a8b7019c96b3fb0a8782c2b712948e928722aea5b1a707ccc9bceb0d9f9c86ef15aca7d6bf02d7d7b1d30ae4e381a31d989bdd8702b6bfe8cb12d0d787eb1adde2d7bb20b0b5a1bf05ced9ad8315e8f0cca31df5fc9bf303f280e6a30bff8cb5f31c99a3d59301b7c7e0d7078a9aaadb0f97a5faab1fb1bd99cb04cfe1a58f1a8ddaeefd229ae6becd0fc69699e117d3a1e9b11da5f4b3b502c498bef912deafde991aebbbade967bff89908f4cbc7e9198ee2e789219beeb6d903ffd9bcd10c8ce58ca11ca6fcabc101c5a0b78517839a80f31f90a5d0c30cbbd5abd714c8e0fba71a9bb3c5ab22a8bf94fb0fd3eef08f17e0fabfdf0ab08cc5c112bd98959122d7afb4b107f5d3bff51db3cd89e302d1f195a7188feadf954f42e9078e03a303020391000522010501900113d1a7f3a313ee8481a713fcb288a903339b06ad0390030300890303060003b7849e91e501a29f95a7bd04a78fedfceb0292aae592c301dbe1c5eba3368ab1e2bf02cbed95d6a904aa88ff99b16ecf879ce30295a3f6af8902cceaf0dfeb0b26ff05cc030200890303070003030dd28ca311f5919f05fcb0b50377f50a81030300890182000a0d010303060300120101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block35 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 2294 0x1393d193b10b92c79d951dff9af4e915fe90fecd10e7c6f3cd08e6bcfdb11bd390d58513d286dee90c8fb2b485048ea8bde916fafc95bd0ef9f29fa109e3a894a101e29e9e8514cef1f5d90ccde7ffbd08cda384af4c998e9313b8ece5e70bb7e2efcb06a198e4cb218ef6b2bb118ce2c683098bd8cfe701c984a5831cb6e1f2f30cb4ce86bb04b3c4909f228be1c9ab1a8ad7d38f0a88c3e6d70287b9f0bb16afaeaab70eaea4b49b219af88bef1999ee95d31483a48ad30c829a94b71eeeedec8b16ede3f5ef0fab8fcb8b07aa85d4ef1a96d9acc31295cfb6a70cff85aba704fdfbb58b17eacf8cdf0fe9c596c30be9809bb503e7f6a59916d4c9fced0ed3c086d109bcf5fbd101bbec85b514a8bfdd890ca7b5e6ed04e4e1bc891fd2bf89f90fd0ab9dc107cfa1a7a502b8d79ca51da6b4ea950da4a0fddd05a39787c101a2d28cb31c90afdaa30c8e9bedeb048d91f7cf21e5afb0db19e4a5babf09e291ce8701e187d7eb20cfaaa0e918cea0aacd08cc8cbe954b82c7f91fb9a590f717b89b9adb13b7d69fcd4f58e507ed038e000c039c0113ac918cf913acc3badd13ada896a513addac48913afd6a8fd13b088d6e113b0edb2a913b19fe08d13b6e0e18513b7938ee913b7f7eab113b8aa989513baa5fd8913bad8aaed13bbbd86b513bbefb49913bc88cb8b13bcbaf8ef13bd9fd4b713bdd2829b13bfcde78f13c08094f313c0e4f0bb13c1979e9f13c6d89f9713c78accfb13c7efa8c313c8a1d6a713ca9dbb9b13cacfe8ff13cbb4c4c713cbe6f2ab13dbf7c7af13dca9f59313dd8ed0db13ddc0febf13dfbce3b313dfef919713e0d3ecdf13e1869ac313e6c79bbb13e6f9c99f13e7dea4e713e890d2cb13ea8cb7bf13eabee5a313eba3c0eb13ebd5eecf13ebef85c113eca1b3a513ed868eed13edb8bcd113efb4a1c513efe6cfa913f0cbaaf113f0fdd8d513f6bed9cd13f6f187b113f7d5e2f913f88890dd13fa83f5d113fab6a3b513fb9afefd13fbcdace113fbe6c3d313fc98f1b713fcfdccff13fdaffae313ffabdfd713ffde8dbb1480c2e9831480f596e714818eadd91481c0dbbd1482a5b7851482d7e4e91482f0fbdb1483a3a9bf1483bcc0b14f46ed07a90390000806e1010706dd01b1f2cd0acf96d116a88bfb0301b39f0bf211000602de0101c8f9b703b6f2fb0792e6830980dfc712a6bf9b1494b8df03b2ece705a0e6ab0ae6cce30cd4c6a710b0b9af129eb2f30786d3c708f4cd8b0cd0c0930ebeb9d70596d6f90784d0bd0ae0c3c50ccebd8901b6dddd03a4d7a10780caa908eec3ed0eb4aaa510a2a3e913fe96f101aed1b50ad4b1890cc2aacd109e9dd5128c97990cb291fd0ea08bc111fbfec913e9f88d08d298e10ac092a50e9c85ad1089fef10192a6a903809fed06dc92f508ca8cb911efec8d13dde5d102fc99d904ea939d0fffefbf11ede983018c9d8b02fa96cf0c9ff6a30e8defe711e9e2ef13d7dcb304e083eb06cdfdaf0aa9f0b70c97e9fb01808acf02ee849306c9f79b08b7f0df13cdcd817e87c504d9facd06c7f4910fedd3e511dbcda97a81b102e7faf50dfdd7970febd0db13c7c3e377fea70c8ddac90dfbd48d04d3f1af4f01819d0a02be00050594010692ece9c305d3b69aaf01f19288e5032bb4df429b0303008919000608cd0108dcf0e4ffed17b2aec8ebf116f992aaf1d107eab8a98bad15cdbdd182f106bee3cf9ccd0685c7b1a2ad14db85958eb111cabfc3b6d102bbe5c1d0ad0282c9a3d68d10d88787c29156f4c9e7ad0facb2add3b10ef3968fd9911dc8d3f3c5951681a6f2d28306f2ccf0ebdf06b9b0d2f1bf158eeeb6ddc3058ddbf982df13e399dceee313a9fdbef4c3049ba3bd8e9f018addebb6bf0fe09bcfa2c30fa6ffb1a8a318a5afc1ff0dfbaad7b9c31cd0e8bba5c71c97cc9daba70d88f29bc58312e5fba8a48703d7a1a6bde3039e8588c3c311f3c2ecafc701f2b0aed4e310c7ee92c0e7108ed1f4c6c77ff7f2e0a31bd3ca86daeb0cc4f084f4c70c8bd3e6faa71ae191cae6ab0adfff8d8bc719b5bcf0f7cb18fca0d2fdab09edc6d1978702a699d0a3f510fbd7b48ff910c2bb9695d901b3e194afb50f96e6bca6f9088cbac0d51db3888298dd0ea4ae80b2b90b93e8aedad919e9a692c6dd19b089f4ccbd0aa1aff2e6991884b59adddd08f5db98f7b908bcbefafd991791fcdee99d0fcacfddf68b3bf5dc8fe702d9be95c70ed897a281cb1cbb9cc9f98f0dacc2c892eb0cf3a6aa98cb1bc8e48e84cf1481b78d91bd04f2dd8bab9904b9c0edb0f9138efed19cfd0bc7d1d0a9eb1a9d8fb495ef12d5e2b3a2dd4f33e706ba03d9000a0198010f8591ab06b987b7029382bd03019fab0bc5120006300113f9ebef11aa808b05e3aad90372ef09e603030089068881a2a506cfc1bed906f3a1ccf30326cbce40a12a000804960104ad939d99850ae18cd5ed02f4d0bfc4f303b58fa4abe30495edbbc68b03cb849ccf02ddaaddf1f902fdca90a5b174b8f4d0d303be88f58ca10194d8a7848b0b2bcf068c0302008903030700030307bfaec10ba183c50d91ee8703018ec90b9c60000603ae0104879dd8d30ff5b08fa704b7fcd8cf10a68f8fa30599bad8c71187cd8f9b05ca99d8c311b8ac8f9707bdf4d8af01df9afd8307eed3d8ab028ff9fcff08d091d8a302f1b7fcf70980f0d89f03a296fcf30999a0989d03bac6bcf109c9ff989903eba5bced0aabbd989104cce3bce50adc9c988d04fdc2bce10ccff797f906f19dbccd0d80d697f507a1fcbcc90de29497ed0883babcc10e92f397e908b499bcbd01f0b985b10ddecbbc8502a19885ad0e8faabc810382d685a50ef0e8bbf903b3b585a10fa1c7bbf505a790858d1195a2bbe105d7ef858911c681bbdd06b9ad85815ad3a9d506ea8c84fd018bb2a9d10782bbc4fb01a3e1e9cf07b39ac4f701d4c0e9cb0894d8c4ef02b5fee9c308c5b7c4eb02e6dde9bf0ab992c4d7029c00057c010ae9f1c4d3058b97e9a70bcbafc4cb05ecd5e99f0bfc8ec4c7069db4e99b0c94be84c506b5e4a9990cc59d84c106e6c3a9950da6db84b907c881a98d0dd7ba84b507f8e0a9890defe9c4b308918fe9870ea0c8c4af08c1eee9830eb8f884ad08da9ea9810ed1a7c4ab4f66e409c30302008901cc97db8f04dab8e9ab06a1c9b0b90322c3ee3ebb0303008900000000010400810193001d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block36 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],89,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 3098 0x17f7d8b4f31397efd79b09d89e9beb04f8b5be9315a0bc81af10c0d3a3d7078181e8a702a1998acf0ff2839aa70b929abccf01d2c9819f24f9f2bb9b0d9ae6e6e308bafe898b2782bee5af22a2d687d70bef98cd81078fafefa925d6f0cbcd20f787edf50997fc99bd04b893bbe522ffd498891e9febbab103e9c3b2b52790ececb11dd19bb18118f1b2d3a90192a6fef124b9d0b8ed1af9fefdbd169a969fe51be5ab94f11785c2b7990dc5f0fbe908e6889e91198e8ee1ad14aea683d50aeed4c8a5068eebeacd13dfd5faa50effed9ccd05c09be19d60b383c51188b9c6e10ca8d0e98902e8ffadd92690a8e7d50fdcebacff0afd82cfa701bdb193f724e4dacdf30d85cef9bb08a5e69be326eda6f887228dbe9aaf07d79692b302f7adb4db21beee90ff1cdf85b3a704fff9deef209181971ee7d1ddbb1a87e8ffe303d4abc58d26fbd4ff891dbc83c3d918dc9ae6817d8f91c924a4b8cbc51ae4e790951684feb2bd27d8d38fbb22f8eab1e319b998f6b314d9b098db26ad84f5d921cd9c98810b99deddab4f57d50893038d000808ae010708aa01f6dd9f14e399bb19d9b7c90301dde40d9d11000608aa0109b6c2e312d5c9cf0d86adc503019ff10b9d0303008905bfb4b4ad7abb91d905faebf4b101b5f2d1dd06f1daf4b902ace1d1e52880e0bd02e89991e902d196a0d10591aed1fd038ccde0d505cce692810483bce0dd06c3d5928904bef4a0e106ff8cd28d04dcd080e317d6de8f059887c0e7538e9e93068ef6c0ef01c9fd9e9b06caae80f30285b4de9f01eeb1ed8704aeca9eb302a9e9ad8b04ea81deb703a0d8ad9305e0f0debf03dc8fed97069ca89ec303978799cf05d79fcafb03d2bed9d30692d78aff04c9add9db04b4b7870584e599df3febf78b28e985f302e981b79f64a0c5f703a4b8f7a301db8fc5ff049ba7f7ab0296c7868304d6dfb7af02b4a2e68504f4bb97b102efdaa68905aff2d7b503e6c9a69106a6e1d7bd04a280e69506e29997c106cb96a6a902869d83d501bc92ad02c1d4c3d978ab92b503b8c3c3e101b3e2d2b903f3fb83e501d1beb2bb0491d6e3e7028cf5f2bf04cd8ea3eb0383e4f2c705c3fda3f303bf9cb2cb05ffb4e3f703dcf892cd069d90c3f90498afd2d106d8c883fd04b68bb2d306f6a3e3ff04d3e792d54f74c309cb03020089159fc8f0834ce6da81ef2f8e9b95c766d5aca7b362ebbfe0cf0dcbefe2bb7cda92869327bac287ff0189d1bb98f534b1eb9ae116d9acaeb94ea0bdc0a54ab6d0f9c10181fde28bad64a5a39f850f85d3a0f158e7ddcad903c88dccc572d6aff09d1db6dff28919ccf3aba5519484bd9133bbc5d0e96b82d6e2d540b2eee3cb77f9fff5b75aa1c1898f0581f18afb019884c49738df95d6831b86d6e9db52cde7fbc727fdfffcbd5fc5918ea941ecd2a28179b3e3b3ed4ee3fbb4e30186ab8cc6cf5bdba4c7c52735dba549d3030204ee000a10800113e4c0a0cf28a2a3be9f1ddbe3b1bb3299c6cf8b31caa9d39312c686a8df07ffc69bfb1cbda9b9cb0691efa8931acfd2c5e3108992b8ff24c6f5d6cf23f7d8dad704f3b5b0a32deefbebc30eead8c18f32eacdb3f913e6aa89c5099fe9fce11dddcd9ab11d8eb09eb931cc93bc892785d3afa50881b084f12597fcbbbd0693d991892f8f9fcca9108afca1f50fbbdfa5fd23f9c2c3cd19b382b6e92df0e5d4b909f2dacac51eb0bde89513e9fddbb128a7e0f98127d8c3fd8908d4a0d2d531cfe78df512cbc3e3c12fe2909a8d10ddecefd90697ace2f51ad59080c51a85f384cd2ec3d6a29d23fd9695b904f8f2eb8528f8e7ddef09f4c4b3bb32f08aeedb13ebe7c4a7139ccac8af27daade5ff1d93edd99b31d1d0f6eb1ba696e5b32fe3fa8383259db9f69f069996cbeb05c9f9cff31a87dcedc30fc19ce0df23fefffeaf14bceea99528fad1c6e51eb491ba8132f1f4d7d132a2d7dbd9139eb4b1a508d7f4a4c11d95d7c2910dd3c5ecf72291a98ac717cae8fde32c88cc9bb31cc6bac69931849de3e921c28c8ecf4f408d07970390000a018e010a82a0b914b1a3fd19c8e5df0301c5930ceb120006300104f39b850de6e6b912a0cc9303018e910af303030089038b83c1d728c8909302b9f3a1b1032fdfdc4729000904f80101d49fe7a302bbc0cb04e3b399c50391cef2ed56f8b8e902e185afd503e68beb8b02fd99d7df0482a0939501abb5b1870399adffe90b35fc06e33a0005069a010307000303030302a401a3008219f38b9103ebb1fcf502a7f9d7bd01c69dc4e10290ebebd501af8fd8f9049ef2b88103bd96a5a572dad9d710fec6fb0380e1a683029f8593a702e9d3ba9b0287f7a7bf44bf82870495fdf3eb02a4a9f6e301c2cde48704b2b0c38f03d0d4b0b3049ba2d7a703b9c6c4cb01f68e9f930194b28cb702fd91c5a9029bb5b2cd57fd8d9504a9bbfef940efa1ad0492ae939102cef5edd901ed99dafd03d5f993ef02f49d819301b0e4dbdb4f88c8ff02b7e881f101d68bef9503beeba8872701b0b40cbd01cf000809f1010d8cf5d11180c8ed04aab0a5089e83c107a2e4cd0b96b7e912fddea102b3f2bd108c81c513ffd4e107a9bc990b9d8fb50aa1f0c10e95c3dd01bfab9505b2feb107ace7ff0ba0bb9b1387e1d302bdf5ef01c2d6fb05b6aa970d9dd0cf1191a3eb0aabf3f30e9fc78f01c9aec705bd81e304c1e2ef08b5b68b109cdcc31490afdf10aa8bdb149ddef707c7c6af0bbb99cb0abffad70eb3cdf301ddb5ab05d188c713a997cf02dfabeb0ac6d2a30ebaa5bf0dbf86cb11b2d9e704dcc19f08d094bb0ac9fe890ebdd1a501e7b8dd05db8bf904dfed8508d3c0a110bae6d914aeb9f50dc989fd11bcdd9904e6c4d108da97ed07def8f90bd2cc9513b9f2cd02f086e904e9f0b708ddc3d310c4ea8b14b8bda713bd9eb302f3b2cf0adad9870eceaca310c895f114bbe98d07e5d0c50bd9a3e10dd38daf11c6e0cb13c0ca994f7f960acc0302008906fe8fefe5078290f299078491b3b3032adcd245bd02da000801fd0103031c898a9f1489e1db108a8db9030197b30ca014000601e1017eb5abf901a1d1c0fd01e889eb85028ba6808903bbb2e99d03decefea104a587a8a904c8a3bdad04d9f1c7ef04fd8ddcf305c3c686fb05e6e29bff018cceab9301afeac09701f6a2ea9f0299beffa30686c9a5db1fc4e0df65fd8ae70189999feb02b9a688ff02dcc29e8303a2fac88b03c696dd8f03d7e4e7d103fb80fcd504c1b9a6dd04e4d5bbe10ac1caf52ddddff974968a810197b29f8501a980a9c701cc9cbecb0292d4e8d302b5f0fdd702c7bf889902eadb9d9d02fca9a7df276d930ab40302008903bfe59a9105c2eca8f506c4aff0a70324d5c7449e01db000803c00149918ea14e93f1c550d5a397030182cc0bc70303008909eebdfc830fe4c5e997079396c3bf0d899eb0d301dcc7d2b707d2cfbfcb13bedf99f304f7a8878705f699ff9f0beca1ecb3039af2c6db0990fab3ef12a1e2d5d303daabc2e70fc6bb9d8f7f848aa30e98e7c0ed148eefae810bbdc088a911b3c7f5bd0686f197a10bfcf984b503abc9dedd09a1d1cbf10aa0c3c4891096cbb19d07c59c8bc50dbba3f8d9028ecd9abd0884d587d113f0e4e1f905a9adcf8d02affbcac108a683b7d514929391fd05cadbff910edbc4a0f5148d8e890c809ce8b111f6a4d5c512f596cddd04addfbaf11099ef959901d2b882ad0ae3a0a49110d9a891a50887f8ebcd0dfe80d8e106daa58fab0cd0acfcbf03fefdd6e709f585c3fb1385ede5df04beb6d2f310aac6ad9b01e38f9aaf02e28192c708d888ffdb06d9da8305fce1c7970f8dc9e8fb4692d68f0cb2a2b0b712a8aa9dcb0b84ced49510fad6c1a908a9a79bd10e9faf88e502f2d8aac908e8e097dd17b0f285068db8df9913a79c95e304dfe582f710cbf4dd9f0284bdcab30f9ea180fd56e9ee910df0cda4db4f5e9309e80302008905c6d185ff2f8bb3db04e8ba9ec9031fd0d240af03b8000801e3010ea7b9990179880bb10303008919eff2a30591ecb98f77c29ee705efbee5d302b2e6f7ef25d1eadb0390b9a4b30183a4979f0781eba4d504f4d697c15aabfd9905d2a8c4850295d0d6a108bbc98d02f3a382e5668df5d106c7bee1b904baa9d4a51fffb9fd0597fc80e901dba4938506d3a0d9f102b8f6bfc92be1b2b506aaa8bfeb049d93b2d702e998af04fae5df9b01be8df1b706b68ab8a3029be09dfb0ecb90e7068d929e9d03fffd918906eae4cae104ddcfbdcd03d784f78301c9efe9ef43a5a3a52757a409d5030201cc0006110111c2e29b01728c0b90030300890d00230101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block37 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block34 (.cons rankNinePacked7V6component_41Block35 (.nil)))
      23 245 0x488d080e30101e0c10b9404830d00082d0106060108230116928aa3fb10e5c9accf0e8fa8f0f9030188d9099703d103030089030306000303060006eb250005080106ea04020400091201062901fd040100040007040108010005210100000200050f01f5020200050a01f404020000050005080193040100000303030324240c53034549221d3b33121e110101101a00116d0102cd020005080102cc0402000003030fd88b9302d9d68f0aa4def50301dc8b0d961a00071d01030bb081ca8706c8c1cc830a8ac4e88103019ed50b981600061a0103ae81ccad37c7a78102bef2feab0335a6eb49af030300891800230101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block38 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 930 0x75e6b9b333b7929f1a89ff9101ddbcd19901fce6d38968b383e901a18a98e70282e3c1eb35d8ddcd01c0b49ad70197b286d10b03898c0dd73800053901cc86f4917ad983950195d5cde344a7dce74d93effb28f3818716e2c9cd70fccddd5eec96a31fcedce101b9869ab30b02da940dba340005750186fedfcb48d1dbe301d6b3e3ad019886dfc53ac399e96fbbf1d50189f89dcb6ae1dbd701859e87cd2cb4d7ef6687c5d90b02a9b40cec030200892ea395ff4fcdd2db0ace8ab12bf8c78d01e0e99ee501c985ecb101bd9493974af8b4f73f86dbdd6ca2f1d301d2ccf6d90b0290fb0cbd7000053a01dcdb97ed01f2afe89d0285a9eec7159cc5db35dbbea350e5a2df5eaa94fd6994bd9576d9afb37ee98dc50181c3d7cb0b01f5a90ca735000501af019dc7e1e31cbc92df4f8f99ad01d3e5c3c501958589cd01b88081dd46ccc1970188f7d6a317c495dd07ec879f59efaae90b01d7e10bea0302008976b6fb975782c7e73bc4daed1c90a7bd01f2e3d3d101cbc293b501b7f1b3a701a89799cf0194c6b9c10188e2e69f0184ec9fe90b01bfc20bc50302008974a9f9f501a3c0ebfd08bbb4ef37d2a6f77eb4d28336c0a3ff12c68cfd2a91c6810697aeff59a8b8891de2e8830b01a3f00b9201aa00053b01e6efaad501d48bbb992086edf30da2feb773fe93eb019df9e6e701b2f7d0a526d4dbf93bd2c5b713f0ecbd01b591caa70b0190b40ad63600053c01f586d4dd01eae59c9501a0afbcaf01968e83e70186dbeefb01fce384ef3284d6cd2cf3faa967f7c5a322d2c1e162e6e8ff0b0187ff0abb0302008901e185e68f0990c2f301b490cae101e1fda0e120fea8c55aa6948501f9eb86b30affb89701aac4aac538ec8e9701c1bad5c50b0180af0aad03020089688cc2c301ffeff9b37ef5809910f6bded01f4cbd09501acc5fbc505d294cf51c3f08701b0b282ad01e9a7a6f701fca3dde50b79a60a940302008938c7c6813feea1cd66fcb0f36ea38cbf01fc8e92bf01c3e686d724e1849501aba5aec90ca0ac8701b2cc8a950192e4d6bb0b72ee0a8801e8000648015286d4ded34ffae6898301d181b1ec8d01cef5c396bd01cbe3dd968501c994f2eb8144fcc187bf43f6c9dcd701c5c091959541eadb878701c4ba99eaad0b558409aa4200064a01030301eca3b2c1b701969399e1f76ec9f697d918b9ddb89926b580cea10191be8e8eed01c782d4ef930ce7809a8b42abc6fab101d4fdf8859b01a6b782eff90b44a708f5030200890303010400814e00410101050401030306000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block39 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 295 0x701010301d0fead9501da94ead302f1dcb08905a0ebbaf506b8b380ab0556a70bc31f00077b01bb9ce0ff02c2c3c2c30193def5d505d6988ad104a7b3bde3054e930bac030200893c96eaa9c302bbd0dee0cf01f5bee692a1699af4f5c52388fca7970545df0b820302008945001201d2010a01960103033fcacff11598effb0788a5a90352bf0ba21300064c01039781fe9760b2cab69d4fe6a8adbf034ad90b8c0302008918001001850105a8b5a5ab06db9abdb701e2e78cb907b4cd89bd02bc99d8bf054e960afc0302008903037dc98780fd35e8b9ee91019f98d3a2ff11f893a4db7ba8acd9c90546e50ae6030200894700082e01062001029db6b3bd04e28dcb8d03aefffecb0346870adf05d203030089000000000303010300812400170101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block40 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block39 (.nil))
      24 647 0xeb1b7dcdf08bdaa98b70fcbe8828d03bde4f3a50dcfe3c0d50acca2dcfb04c5a195c701c1e0b1ed080184eb0d952e0006240104babdf0a702dd9cfdb901be94d08d04dd9592cf03be8ce5a30574e20ce31e000669014ce7eaab19cda3b901e3d0f78f0368cc0cbf12000501f6019ed8afe74481a6e304d09bb5cd16d5e2a104a2eff18b05628c0c94030200890b88dfe89b07bdbf95b503d89ff8890582d4c5af0fa1fc9ad3019db5a8830bbcdcfda710ccb0e7f9085f8d0c8c4c000701f701a1bac9cf11bc8cabbb0dcb97e8f50effa9a38505e9aee3e90b8eb4e0bf01f8baa1a3079dc09df908568f0bf5030200890c8eddbde30299e3e6830484f4bfa10dbbd4dba507db95f1dd0fa6e5b4c309c6a6cafb1191f68de1084cec0bc90302008970aaa096c7018291ddeeed018889c7e1cf0347b70ba00302008902afd6e9f8e301e0bfe4a8af01d3a6ce85d101b8f4a1c09501abdb8b9db70545c80b93019e003202c401030303a8d0b9f704e8e9e783018dc5bdfd05c8f6bdc901edd294c30570bc0cc52000066c0101ead2c1e302b1d0fee965f0aaa30364df0ca10302008905f9dde6d905aea9ecdd01fdf4ccf301e4e3a49f04fc879bb5055ebe0bf73500053101e9f88f9b0a94ea98b301a3a885890ff8b2f8a103b1ce88910786f0e4f70eb1b69ec31286d8fba9085bcd0bef0302008903030b8d81c4a101ea91feb503d9d5ec8b069985d3d307b8ddc7b70888c9c1a909a8a1b58d09f88daeff0852f90bd8030200890786bd87f39d71cbf8c5f102ace9d7fbdf01e7e0dff0e705a3a596e7bb03a2febfa6d506dec2f69da904de9c9edcc3084a820bad019700051b01879b84f3f9018da4c8a2d3018fa7dedcf10344e70b8503020089010300811e00290101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block41 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 265 0x2adbdc4a70385e496eb02af9583c50181f6dcf92ba7c9d30501a0dc0e851e00052201ca94fbd3339b85a102c0dcedf701e3def19103f1a0d9e7050194f10de20302008902f6c0a89302dbf7bc8704b296c6d902ced3868104a4f290d305018bfc0dc10302008944000901010305abbbf2c501b6878cf701e3e9a69702bfadd8d702ed8ff1f705649b0cb51f00074501e6d9949704a7b9afab05b7c9dfad01b7e8bab902c7f8eabb055adf0c9d030200895081eac30486efddff04d08286c905e2a6d7dd06abb980a70550fd0bf03e00062a01030302978aeda5fd01ff92db86a902afeee999cf55869eace30185e2acc0890547b40bb3030200890303010300812e00350101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block42 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 193 0x30303030600019499f5b931b3a79310bbe2b10301aca40ec4030200892dd1f4f301b7e080893da0808303019fcc0ea00302008901de8d9dd54a84b4c718d6e6ed030196850dfe4700084e010303020303035583cf9301eba3eef94eb6cfd3036bb60ced1800064a0113eaa1e906ce8ba3029a83e10361a20cd41100051701acc2cd9d649699df0192baf1dd0356e60ca6030200890203030320c0e9d9930aeaf8c8b157f99983db034cc60be60302008903030303010300813a003d0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block43 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 299 0x60a010700000004000663010600000001fcc68b04a8f9ef05bf93e10301aee60ed20303008909e2bebd57a097930386f283f303a0dbf6e5018af3fcf70501a1f70eae0302008958fcafcf02ff80e4db01e6eae9b1049282ffa102f9ed83f70501989e0e8b030200895d00090101031bcb909f0489e3a9d1099985b5039bf3d1a104e5a0f797056cfe0cf91d000746018e86f89b02fcf19cd704efae9db902f4a6aef504e6e3afd70562d80ce00302008902acd9b1fb05ae91e4e304ecace3a103e8e2e09d03a6fddedb0558890cb13f0008270158a5a3b39101a2c4b497dd7eb59aaef33696e6dd9f1287ccf4b5054dd50bf1030200890303030308dff58bf5028a93bbd9d968fb8ea4ef58dbe99df301e9d4f1cbe10544c00bcb03020089010300814f00410101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block44 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 303 0x718010b0c010701000502ac010664010600000002b7d29104c2a3cd05c7ccab0301b6e70efc03030089048ab1da8b02afaadbcb01ae90c8d903d7f295e102d6d882ef0501a9ac0ed7030200897dbfcbd502ad98fad103aad8deb764b2fe9b01e1f2e28105019f9a0eb45a00097201056d0102e6b9c7d30581b3c1bb04bedfb8a903b9b7a68502f6e39cf30571fd0d9f1e0006460104cd9e95f1058ee9b19503af8ad3eb05afcefee703cff0a1bd05679b0d851e00052201e2c2d0f505e3eadbc10592abfad703efaeb983039defd899055c8d0cd51d000826010381b0f6ab0298e9b09b059c9a9be104f9ad84b101d38f81bb05519c0c94030200890303030301898988f88710f4e4d0f3018fa6a18dfd679fbfd6a101e5d0fc93ab0547d20bed0302008902034d00490101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block45 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 766 0x6ccd2c796970299c697dcdd06cce68df49f031eea05fe170006029d0103030703000505d7014daa85dec9138ef3cccd8d0eef92e69fc306afd199c4af028ff0b396e5051cb105e422000504ed01030303070000003f899494b28b54ade1c78397158386dc90d946abdd89cdb11c8fa0c2abdd0781829edaf362c69593b99f4db7f6efe8b5081af805df0302008929a3849901d7dd86b50de181b347f4ace764fe82c10501bcc80f9a5b00065b013fa08cd1a4e17eb69ebfa285158ad9c5e1cb13d68fd48bd358bec988e0d735b087b5cb997a98c0eaa09d5789ff978adf0818fa05340005520168998afe2cd3f2b601c2ebe0ec0ef1a69201a58994c80501aed70ef50302008900000589dbb7990296b9bc9d01d8c992b305b5eee9fb5ce8bedf04f7fec0911ef894f504ba8e96a70801a49c0ed14e0006250104a4f8c2f704bed39eb301b6fdc0fd04cbc0cc9101c3eaeedb050190ad0e9a1f000669016fc88a9f259883b56592bce7030181a70df212000501b5019893b2d5419accc903e7d0fbc715de99c303bc94c8c10579a20dc2030200890db7b2ccab05e0f18eb70ee9c483b9018688819101f5d0afbd0a8edaf6930afea3a4bf03d4e18c950875c90db94c000601cb010ddda68abd01a7fcc5d104c9e283bf08f6e9aba70b8dacff9b0c98cee9950eaf92bd890fbab4a783086abb0d9f030200890ae6ee968909bcf5c6cd0ef49e96830aec85c6cb08e7f99eef10a3ae96810e9fa1eea504dfe0cfb7085f800cee0302008901bec8aff53fc2e5a70182b3c78d0358a70cc103020089058af9b9d90296fd98dd05dfe8f9f35cff889f04a5eae9b50555ff0cb3019600052f01a782c78f01b5a5d5ab018d80ed8506e8afd0fd3cb79cb906c08ae8d71492b4930697e680b10853e30cac2a00076001b3c9ceb4c501c5d38791f93bedefbc9741f182b0d301d1d9acfaf1054dce0c8b0302008902ddc3fffe9b028fbf8ccfe705acb590a28902ff8fbcdbe10592b3bf92cd069c85c0ae8301dbbbeab0ef02e58debcca50849f30c84030200890303010300816300450101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block46 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 394 0x1e8adae2ccc523caeed5c9f924c09cd3b49726aaf8cf88d327a0a6ccf2f1051d94068c23000602c80101e701c1008203030609000502d50124d8c5d6e18f1bc2b4dcf3ab27dff79ef78516f7ac9ffcb92394eee28093051c8505fc0302008901b0ceddb64bd8ccce01dafdd1d4199dc49a01a8c2c9a00501c4a90fe70302008900000881f5af0ce79fb50bb5c8d909c8d58908d29ba10896fead07a0c4c506e5a7d10801b8c80fc20302008974000608010600020006010103c9a6cdd902ecbf878902dd8390d102be8ba3e102aecfada9050184920ea11f0006450102e79083c3039ebeb1f777dad6c1018a94e5fd03c3b2d0ef0577d30e851d00057001e794c0eb02d288c3af02cec6c3e502c7c2c4d102c480c587056ae30dd11d0008250104fbaad9bf48c1aad705a5f5e98903eaa88491038cc191d5055e940d8b030200890303030301b1c285cd9503e9a4cef93b9681ef8701a9efbcafa301e19c99cfb10553870ce10302008902030203030302030889d0c0910142f60c8406df0303008962004b0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block47 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block44 (.cons rankNinePacked7V6component_41Block43 (.cons rankNinePacked7V6component_41Block42 (.cons rankNinePacked7V6component_41Block41 (.cons rankNinePacked7V6component_41Block40 (.cons rankNinePacked7V6component_41Block45 (.nil)))))))
      35 549 0x8d284a183ff099e86c781db1cd8ece9d6d51cf298a180c909d0ddb5d5c3051df4069523000602fa0101cc01b500820303070900053e0127eeecc7b0d522b7cca982c91ae490d8e5c70bbd99b8abc303e9dde88ec1051eef068423000502c301c4c8be02eba6e70201d88b0ffb0303008911000c03b3010ceff4cbc707d4dcadeb09a5df8df501bbc7cf9d0cc7e4ce89038ccaafa70e98e7ae9304ddcd8fb1080192f50dd60302008908b4e8f7e103cdbfa1850d98baecab0ab29194e30199eab5d704b2e8f9b90ae4e680fd0dfde4c4df08018a8f0db6600006230105a6839fdf02a2cac4bb05b89a96a560ee96e903f6bde8d30579b40d831d00066c0102a8e98f9762f8afdd01f3e0fdcf036ce00cde1300055301ddd0a78d049a9e92e1019f9ae2af01b3b4dbcb04c2d285990565ff0cb3030200890d9dcef69b05d5eafbe70ac6f3ad810af5fae98101f1f8fecd0fe7839a9b06e381afe702a180bacd0862f10cab03020089030373ded6d510d69bcd890cfbf9838701d8f3c2cf05c7b3ef8310fed791ed01ed91a5810da4b4c7eb0859c50c9303020089020302a101fc008200002cff94b0ad0effdc908f31cb8ec485034aa20bbd0302008953d798eef1519fd1869501efd7d0e3fb01eeefe3c1874fcff6c0ad0548a90bb0030200890793cdef82b706a4b8aed49302b199faabbd04d8fcb2b795028c92e4f1b165ddfe8ebf05daaa83dffb04b3f59cfd890846bb0ba90302008901030081028600430101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block48 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨109,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 734 0x46b1c883debb40a79487f9873fa5b688d2e965e2d6e6a8c13da1fa8a86ad64e0f8e782a33ca09c8ae08f63df9ae7dc85081d89068a3500056001bbc0b28c0194fd86c601dece98c60181dbb0e301cbacc2e30501cbc3108c1e000804ff011ad5e691d8856482dafa97b95bc9ce8abad726fca6f39aff4ad7b4ab81931ec39a83be9d429ea7bba4b1168a8d93e1bb081baa05fc3500056a01dc94b09b01ece6dbff01efc9e3a501f58ff1f101f7f2f9970501bfab0fe61e0006049f0103031fc5f1b5f1cb7eb096ecd70ac1fb91fb991dc99188989d278cdc83a6df05188305e524000671010000030301dec088d54a95adc718dcb9ed030196d40eff17000501b701919ef6b703d0c591b301ec93a8fd02d6cadcd17298f49b05018da50ecc1d00056501a5a795a306a8b9d1ad0ca9a182ed0bb896f3e10affd1ec9b048de0abcf03d59ba4890a8ec7dd8f080188fe0ec22d000601cd01039ea4d7e705a8b5c9d305d4e387a50adacbee9506adbe82c90b86f9abe706d9ebc09b0bb3a6e9b9087c850ea6030200890ae1c1d08f39a9b2d303cb95f08502f58baaa109eeeeeae90686f7e7d30d80dba89b0998e4a585086ed80df10302008901b7e09ab701f8feb4fd028edde8bf0366f20dc10302008902b78abebb25e3ab9302c6d0eecd01ebc3e895048cb1abcf0564990db10302008908d5afe1d905fccc88970894bca7a505e6faf4db0cc49ce5c107feeb93e90edc8d84cf0a96dbb2f70861ce0daa01c7000658016085a3a70584ccf8c32081e18d01d6eefdc102b2a5cbdb055ab60d8603020089319bf596b903b7b5a187dd10b3fcb29301b8bac2e7b304fac1f780af03edc1c08ec101d3c0d2aae546c09bb8f708568d0cff52000828017981f6c0ef59f2a5cbeb28aba7c0a501cfb7cef9b9019df0d0edf30549cf0cb803020089030302031bc3889ac95ee2b8978d0996adb3c358d3c4ca8b1fcbbdb2af0387b9e6c12ae685b1e50ea281e5f70842f50c8f06e9030200895b004b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block49 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block47 (.cons rankNinePacked7V6component_41Block46 (.nil)))
      15 46 0x2030ec306830082020301e101d2008210000f0c010c18010b0c01070100050c01050101030602001a0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block50 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 689 0x4a3bd8d0785dae502acc8f70301bf8e10f112000618010885c8970787c1e106c8bec60301c49010c70303008900000bdcc3f70cc2debb0cd3e2f108bad7ff0cf5ebdd08cbdcb50d86f09308dce0eb0801cabe10a03e000628010186a98499b923ffc182bfbd2ce381b3930bffeb80eabf11e9af80c6950519b605fb22000821010303068fd9d0b29102859df090db0d89baaff5c90316e305ea1900065801000001c7f7ab9d09cedfb101f49285df01b4d9ecbb039f9d92e9050195c30f812000053201f7c183bb0cbfa895f709dbf4c9f90a9c89f3d904958db1fd07b8d6a7db01b1d9e5ff04d5a2dbdd080190fc0ef72d000601cc010ae1cfdee508a9ecc3d90ca0c889b708e9bfa79f078dfaf6930ce09aecfd0b84d6bbf103d6f293fb080183a20eda0302008907d39f9fc101a7d8e8d50792afe0bb05de83d4a30583edce970bc8dacc890aeec4c5fd03cfc1c1ff0875920ea40302008924aa8dbd0c8e84bf5ce4bd95036cf10df20302008904938b8ef12ef8ccf50383e79dab03b599f5870191ddfcad056a840de2030200890e8bc586bf0aa7d9c08b04d9978295029984a1e508b5e3dcf10bc493bab702e7a19efb05f5d0fcc10867a60ddb01c600075501b695c38d03a298caa104a390ebaf018bb2ee8b028cab8f99055fd80db6030200890587c1cedb0db3daa6af06f6ffd8910e83c4a9c109db87f5ad07c6e9dba3039eada78f018a8f8d85085b8f0dae4e0008260144c9b5b5851db1e084b916ede791d709e5f5ac9303a1fcb9b1054df40ce5030200890303020301e7a3ee9eb703b7f086fdd304df9490e3fd02ac91b1e7f50192d082a9f103d3b5bbce9f02b9f48c909b04fad9c5b4c90846e80cbb030200891bf797daa340a2b1f28f27e8d4b4e1079bd7e2f952b7fefe854aa4dfe9cb39fea1c0d731eb82ac9d0845a70cb006fa03020089019200510101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block51 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block49 (.cons rankNinePacked7V6component_41Block48 (.nil)))
      19 282 0x3030303060079e9f085349b8bb928cdfad711b3d99305e6c8b10501afa112fc03022200065d010d9c06e000824a82fbb7738df5b3019ab18dbd26afa7914dd2bf9b0501c2af11f321000801ca0117f885bf01e7c2d1eb028a8f899d02cfa7f88102f1f4afb30501bcb711cf1e000601a40114d90101c786119d03030089000002030fb605a600821600062d01219ab3af9db30e9dccefd5df24a3c481c39104df99cff1f51ae590e1dfa7051cee069f2300063f01000000002a9dddcefea9128cdefda3ed34b2c5a6ece3628fcddea3ab06849fd4b6cf11bbc1e2a4a128aa85fdffc533e1a88bed97081dc0069a0302008903030dcefbcf2fc3cc8b04c4fec50febeed915bfa6e30501cec510b5030200895d00230101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block52 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 635 0x504f901820303070003a59df30101e88812810303008903037bdede8f299fca857cd7cdf703018faa11ce2700064d0104ee948502e8a1d903a9ebf704ad80b304eecad10501c2f911921a000601870107f306b80082019b9e9cb6bb0defc7e7a701aeced3d7c97fbf8ce7ed67f7a9afff050194ac118727000803fc01030304a7b9d10afed2c506e2bfcf06bcfdbb0eaa9eff02a0eac50a8e8c890e84dceb0801ab9310e50302008910a6f1d30ea0e3ad10def4d508dfe7d104e0a18f0b9df8f9079eb2b70ddc8aa1080198dd10a752000602ed010a8905fe00820303000001e3c8f7c961c3ea8d4bedd2c320c1a3af0aeb8be505018a9f0fdd25000502c20195c8b6ff05ede9e5ab5cc2e7d5099ae995cd01f9f8ccb90489c297f708a8d5aef30ab89efab1080186d70fd42c000653010e9dd4d54f9f97c901afb4fec702efe0ccc303cff6b3c1057ce20fa90302008906e5db97fb04d1ffb59702a1f3dda90b99a3e9f109cec6d9fd08e9989283079ebb828f06b98cba950876e60fa14d0008260104878d948d04a0a7afe101ad84b1af04acf4bdcb01b9d1bf990565ca0ece1e00055f0103020302a9d5faafef7fc9b4b98b02af8c8db5e502cda09fb69d2ac391bdd903fce2f8b2f701da85eabab348d7a3be91085ca90e9e0302008901b58cd48ad312c3b8feff01c69e95e5f1019085e28cd574f9c8a087055aaf0e910302008903a0dcd7d5c10497d0ee91e504abb9c79beb04c5efe8d3f304d38af9aff704d9d8c1ddf904e6f3d2b9fd04edc19ae7ff0856d50e8a0302008902032de38492db09c7d6a2a726dce6f3c93692c29da11ad3d7ce8d0cf4a2a6c337e8e89faf2a89b2f7e5084ba20dc207cc0302008901cc004f0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block53 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block51 (.cons rankNinePacked7V6component_41Block50 (.nil)))
      25 387 0x4dd3a2c88d0dfac39bece12094e5a9f8af18bcf3f3d29714d0fb98bf8b2ad79681dde526eb9da6cad90cf989e298f30809c502d801db3600083f012ca3b1fdf3e5039ed2ecd59933bd81aaa8f72aadddfbe99f25e68ca4c9b323c2a3b8f9bd1efad1e1d9d11cd6e8f689db0807a802b301d103020089033c0005380102030600069befabf784dd0a96b4eda5bab10289a58ed2ac9f06f2e0e89fe0fb09a7bed586bba9050586028601c0030200890203060003030303070004d3aedfa701ff9484a303f7c3c7c506c2d8a19d5586d6e101a7ebed9702cdb69a8303a09bb0b9080191dd13f0690007550187eeffab01cbb5d3a757faaab901ad98fda539ddd4b705019ef113c21c000632015f9ea2dd07b9d486f11fdfb69f04c1bff48702bdf1acfb05d0c8efb503ccfaa8a906dfd1eae30801b5cb12b42c00064a0102030be706ec06000b0e01a306d80300080e0102030dc206bb008203030000000003aeebb903dd9cc102baa4a003f4b58502d1bce40501c1d61180030200892c002f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block54 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 615 0x30325f091e8b12ff38fdeab339ee4b0a903709712a91600066c0102c3cfe70101d2fc11ea030300890b958c860bb7ef990e88e1ec079dc7c603e7fab309eeba9906b8ed860cbfacec0801ccc511df34000602800105b897b4fb02aaaecdc704f2de92b108a8c898e963ba99ed01d0f4dbbb03abe9ded70499a4a0a508768811bc2c0006330107dcc8aac708f4ecf2d305ebf09be101dff4d2c909c0ff96d908be80a4b306b882bfe705b583cdc1087de510fc2d000b03af018203030000000002c89dc6bf4cb2c4bf6db4c29501afb8bdc101d0babb97057fae10ae2300060381010aada8c30788baba0ecfd39c030191e010a4030300890303569ef0a302f7a0b0df02d8bea681029afa90c501fc9885e7050187820ff80302008908dad2ae9f44afb5e702f3c68fb502aa9d999b07d1f3c2d104d9b3f2e90a818a9c9f0788caccb7080180c80ff06700082501019f9d88930482e4d18f0390b1e9e101abcc9b853999b3d7056df60f9903020089030302030bf4fec89903a2ba83ff08a0f6d6f90acfd0b1ab05b08ac09b02e0a7c7d30aaec7939507dee49acd0863f50ee7030200892ffba19fc52ff18789814fe0a4ffff018fbee0edfb01afadfee4f90561e50eda03020089049fd0a6fbc70196b5cbacb302f5ee8492bd029ebdb6f2d501f2e590a2e103fdf5efd8df03d29dc988eb019bb4c382f9085de50ed303020089020302031290dbe6db0180daedc1a7019391f0bb8901b7fff6aecd01cab6f9a8af054ff20dfd0302008915f3f896ed1bffa295c11d8193eacf1eaeabb1b71f84f794eb1fb09d86c52086e8e9f920b28edbd3084eb00df707e6030200890290004f0101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block55 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block53 (.cons rankNinePacked7V6component_41Block52 (.nil)))
      22 331 0x502ca0182020316e616a4008233999dfceaa50bf19898f6d91188b4d4a3b717fcdace89df1bb6edcafcf31d93f789b6bd20ce8a86a9d122ab93c4e39b084ae015833e000628010fa9b0adb0c906c8cbcaa78d058de5b9e5c302989998e2af5db388a0e50555ca14d9220006290113edbbc2bbc30fdebce3f0af06cf93ebbec10dd6fdb4cae504c7d4bc98f70560fa149f2300061d010acc989f80f103c4888aaafb04ec83f1eea90366e4148c170006240129b58084af21bba9db8b5791eda1e554bed0bed91c94f094f30575f613b41e0006370101dc90fde7dd2ec8fe8df102a8a8aeb19f02a6f3bdb5877eff81cbfb01d29ee782b52aaaab99a97dca90cfe3087aac13a43100063a0103030203070005b8b08589089896bfed04c5ffeba302b6a6e48b05bba1feef06fddfcca101e98baaa503abc8f7d70801859912c70302008938002b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block56 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 254 0x501f901820203149312ad00820203179312980082020318b5128e17000612011ee611dd008202031ffb11d30c00060c01020329db0dcf00820303020301d3d3edef0398b784b746c6cfa5029cb4edc90387abfcdb057bcf10bc2900064e0102f4dcc5c503a3b3a5d903ab978b8703baded5e303c2c2bb9105748510a60302008902030203030366ffd38fb7018eea94a2b35bf39db5ad01a2dfb4ebf16fe8bdfeeb0560fd0fbf03020089030350d4f2c2cd3cd3ff89c10194cfe7bdaf018dfa96aaab2fa8dce3b90556a10f890302008906b3a9b9ef0ce6bda38b08808799a510808797d90b99d18df30552a40ef708af030200890196004b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block57 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block56 (.cons rankNinePacked7V6component_41Block55 (.cons rankNinePacked7V6component_41Block54 (.nil))))
      30 435 0x16c1e99b3390f7a33cd5fbfb033894059602a71300087a010303060066c7e1f80195c3bae479ddb69e01a8d98f8a758cb5bd6beab3fb389ddaae6799b39a082089049b028d030200890203060002030203060020dfff8eb5a50e84c8e1cdd90af5aaafbcb71e98d9daa9df04d6edcb99f31b89bba898bd01c7cf9988d117fa9cf6879b0813c303bc01f30302008903030679000701f70102031ff315c30082020331a811f80082020336a21082008232ec9ca6f907b88c96fefd118bd4a2e3d30afadc94aaff14cea4a08fd5054bc414983a00063b0105b6be85d79b39c7f9b488e71bcafcd4e5890db2bea8d2e12cfbbb8ef5cd3cdff9c287830efebeafd1ef1ee2fce2e3a5084eef14873500063b013ffebee6849126f48bd28cf54af5cdd58adb45ac97d0d3e342c7bcceb8a718fcc4c783c91697e9c4e88d3cfe86ca81af0858f713d63500063b0126e690fd93af04dad2b0fecb0cf7b0a9dbe533dafeaaeedd1db0ec9b96993bf7dca3cbf725cdca93f3b34494ba9ca991085fce13a735000b2e018203030700389bae8cc15bc4f9bdc561b6c685db6d99df9687738babde9d056ae312de0302008927003b0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block58 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 3014 0x30313d19b8510bafb990eefeba30301a3f90cfa14000603ac010dd893969f0cec80ebc30b93dc968b0aa7c9ebaf068aee95e3059edbeb8703c6b795cf02daa4eaf30bade394eb0ac1d0ea8f08e9ac94d707fd99e9fb03e0be94af02f4abe9d3019c87949b2ff4e9bf14b7aad49113cb98a9b511f2f3d3fd1186e1a9a10cea85d3d50bfdf3a8f90aa5ced3c109b9bca8e5128cfad2dd11a0e8a8810fc8c3d2c90edcb1a7ed0abfd5d2a109d3c3a7c507fb9ed28d078f8ca7b10db89acff50ccc88a5990af3e3cfe10a87d1a58505eaf5cfb904fee3a4dd03a6becfa502baaca4c90b8deacec10aa1d8a3e508c9b3cead07dda1a3d103c0c5ce8502d4b3a3a97c8ecdf10ffca3951497b28de713ab9fe38b11d2fb8dd310e6e8e2f70cca8d8dab0bddfae2cf0a85d68d970999c3e2bb11ed828cb31180efe1d70fa8cb8c9f0ebcb8e1c30a9fdd8bf709b3cae19b07dba68be306ef93e18706b98acbd905ccf8a0fd03f4d3cbc50388c1a0e913a9a4cb9d12bd92a0c110e4edcb890ff8dba0ad0fc2d28aff0ed6bfe0a30cfe9b8aeb0c9288e08f0bdbffcae10aefeda0850ab9e48ad74f76980aff0302008902e39ccacb049ab8b1d701b3bdbb9d0327daab488f03a6000a13ec0114c58ab904e3e88d0afdba9f030197fd0ce012000601e10106c5e0a9bf03a796849b03ef938dd350c8e8af05c78aa9fb02a8c084d702f0bd8e8f06d784bceb0587dfaa9901e99584f502b1928ead0697d9bd89048989aad56abf85b101b2bc8ee9059983bdc5028bddabcd05f2a4daa906baa1e3e1039bd7bebd018d87ac8904f3cedae505bbcbe49d029d81bef94ddcaca704b4a3db8304fca0e4bb01ddd6bf9701890005420103b5cddbbf03fdcae4f75f80bfd30694ed818102f6a2dbdd03be9fe5951fd5bff105d5c2819f02b6f7dbfb67d2c9a9276dc80aea34000502c301ba94d9e706d49880e3029c8880a10324e7ae478114000801f00116cfc8cf01018f9d0cbc0303008906ab9d999504f6fc9489028eba89f15a9984e5018380bda906fcec8a9d0494aa808502e088faf905dcfee1b304a8dddca701c09bd28f0bfacd8334e285c706aecdd2bb03c68bc8a30291eac39704c0c1f1ef038ca0ece323dee2cb069dcaafbf06c6b1e883059290e2f702a9ced8df75add3d303f2a3ba8d02be82b5810783ccfce905cfabf7dd05f893b0a104c3f2ab9501dbb0a0fd278f9bf103a48582ab01efe3fd9f06b5aec58705818dbffb4ff6d4b506c9e2a1a90298cbb5e32767a10acb0302008904c9e9aacd04fda2b6a101d4b6928b0322d89a45b801e8000801900105eeb7af06dea79f07c0999108b0898109d7f0e90ae3dcd50ba9d2cb0be1cac30ca7c0b90cd1bab30cdfb8b10b0183d90cb03200053d019dc48cc318e6c8f33ea1f69d02d3929ecd02d8ecef950299abb5d101f9cad8ef038482ed8702e4a290a501ffa5a9b7558cb8bd0b5ef80ac138000501f60188c6a8bf01bba0d49b059796d489031ff2cd44f814000801f6010cadb8c301799d0bfa09000505c001c4a5f189078bebc4cd069af49dd501e2b7a39903c88ea8ed078fd3fcb1069edcd5b901e69fdafd07ca83ebdf0391c6f1a302a0cfcaab05e8959def07cdeca3c30395afa98702a4b8828f05ebfdd5d307d5bd938b039d8098cf02ac88f1d705f3cec59b07d9a5caef03a0e8d0b302aff1a9bb05f7b6fcff03db98bfe107a2de93a506b1e6ecad01f9a9f1f103df80f7c507a6c6cb8906b5cfa49101fd92a9d507e0f6bab703a8b9bffb02b7c2998305ff87ecc703e2e9afa907aaaf82ed058e90c5cf2757b30a930302008901e699c2a102e48ffdc503a38b9b97031dae9442ca01e0000803c20158b0edad41d68dc136a8ddcb0373860bf00303008905dcc8fbc70dc6a1f9cb04f0d18dd30cdaaa8bd70398e1b1eb0b82baafef02ace9c3f70a96c2c1fb16ba9586b305faeb9cb715ce9d98bf058ef3aec313f6adbcd703b783d2db138ab5cee302cb8be4e712d4b9d7e902958feded11e8c1e9f501a997fff91090d28e8d17faab8c910fa4daa099178eb39e9d0b8982fad512f2dbf8d90a9d8b8ce11286e48ae508c59bb0f910aef4aefd07d9a3c3850fc2fcc189149b98a8ad03dbeebeb113afa0bab902eff6d0bd11d7b0ded1019886f4d510ebb8f0dd2c8f86e10ccfe1cb9914b9bac99d0be3e9dda513cdc2dba90a8bfa81bd11f5d2ffc109a08293c91189db91cd08ea869ccf10d3df9ad307fe8eaedb0fe7e7acdf06a69ed2f30e8ff7d0f705baa6e4ff0da3ffe383019ecfbfbb0988a8bdbf32d7d1c7089cb0cfcb1783eadddf06c4c0f3e31697f2efeb05d8c985ef15e1f6f8f105a2cd8ef514f5ff8afd04b6d5a181139e8faf9502dee5c59912b297c1a101f2edd7a511fc9bcaa701bcf1e0ab1190a3dcb350f9f2b710daa7e5b91afdfbbd10a4abeebf4f52f90a8b03a1000503c601aed5f29303a782e1bf05e5e28395031beed4429214000803c6014fe2c4972297f8d30bb2d2f1036aca0bd3030300890393e19d95058d8ccfa108ffe3b3b90af98ee5c514d7e7e08116d193928d019ff694a50399a1c6b105988da1d90791b8d3e50b848fb7fd0cfdbaea8916dc93e4c518d5bf96d103a4a298e9059dcdcaf512ec9d94fb14e5c8c78718d89fab9f01add6fbab0b8caff5e70d85dba7f310f8b28c8b12f1ddbe9714f0c999bf16e9f4cbcb01b8d7cde303b282ffef0d90dbfaab0f8a87acb712fcde90cf14f689c2db18f9a1a2c701ced8f2d305c1afd6eb07badb88f71199b483b31392dfb5bf1785b699d718fee1cbe301d9d9c58b03d384f79707c5dbdbaf09bf878dbb139de087f715978bba831989e29e9b01df99eea70fade9b8ad11a794eab91599ebced117939780dd07cdfc999909c7a7cba50db9feafbd0fb3a9e1c911b295bcf113abc0eefd179e97d3951997c385a109d2a89ddd0bcbd3cfe90fbeaab48111b7d5e68d05e2b1ce9307dbdd809f0bceb3e4b70dc7df96c317a6b890ff199fe3c38b03eec6c5a305e7f1f7af13b6c1c1b515afecf3c119a2c3d7d901f7fba7e50fc6caf1eb11bff6a3f705ead28bfd4f4ceb09f203a5000505f101abb1d0f904a6acccfd03e3ea8aff0319e88b40ee14000805f10161c8f6971a86f4fb5cf998a315b7978753d9dcbb0c97db9f4f89fec707c7fdab37fba98359b4bad733abcb8f54e4dce32a8c8fa74bc5a0fb25bcb1b346f5c3872394c2b944cdd48d1ec4e4c53ffdf69915a5a8dd36debab110d5cae9328edcbd62c288951b8086f95df2aaa116b0a98554d2eeb90d90ed9d508390c508c18fa90fa6eded30dfffc10ad78ff92c90a1cd01b7d49122f0e5e565e3898d1ea187f14ed4b3c90792b2ad4a84d5d502c2d4b940e599ed629eabc13c95bbf95dcecdcd39edccff5ba6ded3359def8b56d780df2bfeb3a34db7c4f727aed5af48e7e783109fffeb31d991bf0bd0a1f72d89b3cb02b0e68f23e9f7e366dc9b8b1f9a99ef64b4ac911cf2aaf55fe4ce9d18a2cd8156c592b50f83919951f5b4c10ab3b3a54fcdc5c7088bc4ab4afde7d303bbe6b748d5f8d90193f7bd46ae89df4f64990bb70302008906aeebbaab09fbf1c89f1195fde48714e383f1fb0cc5bddbbf1092c3e9b317acd0859b5af1b78f18f2e29de702a183cfdb09bb8febc30d8895f9b704eacfe2fb08b7d5f0ef0fd1e28cd7139ee89acb07f5f8f3c50bc2ff81b912dd8b9da116aa91ab950e8ccb94d911d9d1a2cd18f3ddbeb502a1fef0a91b8afb8103e89188f50b829da4dd0ecfa3b2d106b1dd9c9509fee3aa891198efc5f114e5f5d3e50b8493e5f90ed199f3ed15eba68fd519b8ac9dc9119ae6878d14e7ec958101e393d4e905b099e2dd03a9a5edb506f6abfba90e90b8979111ddbea58509bff88ec90d8cfe9cbd14a78ab8a517f490c6990ccba19f931098a7ad8717b2b3c8ef60d4fae312e1f3c0a716aef9ce9b03aaa18e8306f7a79bf704f0b3a6cf08bdb9b4c30fd7c5d0ab13a4cbde9f0b8785c7e30ed48bd5d715ee97f1bf19bb9dffb30e92aed8ad11dfb4e6a118f9c1828902a7e2b3fd14a980f9c117f68787b504f1aec79d08beb4d59117b4aa8a8b62cbbbff07fcd7d7e70bc9dde5db20eebed503edf4ccc912e3ea81c34f489e09da0302008905f5dfa6c706c7d7c0c306f0d3cdc10318a29e3fd40303008900000000030307000104008100000108008105ff00230101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block59 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block58 (.nil))
      20 1654 0x30312b082a517fbe0991ae1cf930301a3d010b6140008320111e2e7b10dbbf5950ba8bc8703018ff00df8120005078301c8feacbb438f878702c2e09ead0330aae55bb813000a07830102a6cabfd322afd2a8bf1ce492f1ff19feb396df0c81d4cebf099bf4f39f03d0b5bcdf6ad5e1bf1fb7e8ec971cd28990f71786c9dab714a0e9ff9706a48bb6f703beabdbd720e1d3e9a31dfbf48e830b91d0bead08abf0e38d02e0b1accd22e9b995b914ecdacd991286faf1f90cbbbbbbb909d5dbe09905b487a6e502cea7cbc51ff1cfd9911d8beffdf10f8f91b5d10ca9b1dab106ddf2a3f103f892c8d11ce7dcbbe11a81fce0c114b6bdaa8111d0ddcee103d3ff86c16e9faba11e91c7b8ed1babe7ddcd178a93a49914a4b3c8f90ed8f492b90bf394b79920e59db3851dffbdd7e518b3fea1a515ce9ec68502e3faf6af22ed82df9b1da1c3a8db1abbe3cdbb0cbf85859b09d9a5a9fb048de5f3bb01a886989b1ff599a2f31d8fb9c7d317c3fa919314de9ab5f306e1bbedd303fbdc92b3219f849fff1eb9a4c4df0bcf80f58908e9a199e9039de1e3a93882888915aa8b83f512c4aba8d50cf8ebf2950a938c96f51a97d08bab17b1f0b08b11e6b0f9cb0f80d19eab1f859592e11c9fb5b7c109b591e7eb4f0189f409e5038e000c039901128ed6c0e711a299b8b70fc99fa7d70edce29fa70abeb0f5b709d1f3ed8707f8f9dca7078cbcd3f723a4f7f6ab22b8baedfb20dfc0dd9b1ff383d4eb1bd4d2aafb1ae895a2cb198f9b91eb18a2de89bb03e8f6b9b902fcb9b18901a3bfa0a9378297f9249fe385dd23b3a5fdad21daabeccd20edeee49d14ff97eefd1492dae6cd12b9e0d5ed11cda3cdbd0daef2a3cd0cc2b59b9d0ae9bb8abd09fcfe828d0fa4c8c2b10eb88bba810cdf91a9a10bf2d4a0f107d4a2f78106e7e5eed1058eebddf104a2aed5c120bae9f7f51fceacefc51df5b2dee51d88f5d6b518eac4acc517fe87a49516a58d93b515b8d08b857ee8bb8312abb2d326c0c3b9c725d486b19721b5d587a720c997fef71ef09dee971e83e0e5e7129589f0c711a8cce8970fcfd2d7b70ee395cf870ac4e4a59709d8a79ce707ffad8c870792f083d71ae09acba919f3ddc2f9189ae3b29917aea6a9e9138ff4fff912a3b7f7c910cabde6e90fde80deb923ababa68b22beee9ddb20e5f48cfb1ff9b784cb0bbfcfb4c90ad392ac991ea0bcf3eb4f6e860990038d000803e9010603e50107909ddb0b8cea870d8b909d0301bcdc0ee912000832010fa8e3ff09beeadb10e8cdc903019fcf0cca12000505c801dab094d501cba6f6c943e2a7c30335cfe352c313000a03e60107a6a8a69b31b9fbb1af1edd94b7cf15aee0fadf1a88e692b310dab2d5c331bfd2a3e728919ee6f70c8bdba2df02dda7e5ef23c2c7b4931a9493f7a31eee998ef715bfe5d28702e2fed8a72cf6d1e3bb0ebeb4e181059081a49125f5a0f2b51cc6edb5c521a0f2cd9917f2bf90a90595d896c92fa9aba1dd13a3e7ddc509f5b4a0d52adad3eef921aca0b2892686a5c9dd1cd7f28ced09fb8b938d4cd7d69d1ceecdd6cd13c09a99dd63b39ffd2af786ab912fd18bc2e526a2d885f513c5f18c950a97bdcfa521d480d39118a5cd96a105c8e69cc12fdcb9a7d574b7f7a52b888b82b918aba488d90efcf0cbe92486da91b31ad8a6d4c307fbbfdae3328f92e5f703a791b5c72dbae4c0db1addfdc6fb11afca8a8b28ec8d8df71fbdd9d1870ce0f2d7a703b2bf9ab7088cc4b28b32a097bd9f1fc3b0c3bf1694fd86cf2b9ee6cc9921f0b38fa90f93cc95c905e598d8d90abf9df0ad0190eab3bd21f68a81e118c7d6c4f12dd1c08abb24a38ccdcb11c6a5d3eb0897f296fb1da1dbdcc513f3a89fd528fd91e59f4f50bc0886038d000a01940101e595ed08e88ba10ca9c5fb0301ca920eb1120008330105a3e68910f28fcd0cbac4ef030196a90c9b0303008904969dd68302e5d8b0ef05cffec8a50332bff8508a2b000a01e20106bcbf92eb04f8cc8ad706d9b790f90595c488e5078081e3e10793a78d95079cf9e1ef02aad5f6cb02b4a8cba566e2eeb705e2d9aeb50b43e007cc030200890303070003030586bab716a3dde310e88c910301c5840dfd570008330110a1cfbb018f90870e83afad03019fd30bef0303008905cfe397e903b59adfad05eabfad8f0335d0f24dec2b00081c0103031c8693ab0c82d1b70480f0bd0301be870ddd140008320114b38e8f02f286ab0ecf81b9030189820bd40303008903bf8ab4853eefd3b902c1ab8d93032e83f54cba030300892e00230101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block60 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block57 (.cons rankNinePacked7V6component_41Block38 (.cons rankNinePacked7V6component_41Block37 (.cons rankNinePacked7V6component_41Block36 (.nil)))))
      19 1362 0x1b5fac08b02a990b9b3048fbcac830582d2a5ab039bb8eda7048ecee6cf05f4fad99f4189bbfb048e9883f50581adfd9d40d2d9a101b3e8d2c905f3d6b1913fe593ed02a69186bd0399a6ffe50397cbf4fd048ae1eea505f18de0f53d9cc3d104fd8aa29905f0a09bc101afc4f7c502a2daf0ed05efe9b8e73bf89bc302a2a48e930395ba87bb01aea0cfb702a1b6c8df0487e2bbaf04faf8b4d702a0ffe685039495dfad04fac1d1fd05edd7cba50393defcd30486f4f5fb01acfca7a927028e960bf201c4000e03a1010803970114e5d9d2e707a2daecb705e58ec5f311eac185df01aca9d2a70db1dc92930bf48febcf17f9c2abbb0dcaac9ddf07adb7af189292b7870acf93d0d713d9adc3bb0696aedd8b04d8e2b6c710de94f6b316e0ee96a9099defaff907e0a389b513e5d5c9a103a7be95e90facf0d5d50defa4af912ca5c8e10fc5c0e1a10282c1faf144f5d4ad0ccaa8949915d4c286fd0891c3a0cd06d3f6fa8912d9a9b9f5018ee5f7910d9498b6fd0bd6cc90b917dbfed0a5079de79ced13a399dcd911e5cdb69504a2cecfe513bbe9e8a505f8eb81f504bb9edbb110c0d19b9d02b9e7e50c87eca7d10acaa0818d16cfd2c0f90389fabad30f8facfabf0dd1e0d3fb0ee1edcb0998fbe0af159eaea09b13e0e1f9d7069de393a715b6feabe707f3ffc5b706b6b39ef312bbe5dedf01fdceaba70e8380eb930cc5b4c4cf18cae784bb05858efe95118ac1be810fccf597bd0289f6b18d0b9490a3f11799c2e3dd15dbf6bd990898f7d6e90e9bd0f6df58d290af18e3b790870ba0b8a9d711a391c9cd03e092e39d09e2ec83934f01b7850a9b038b000805f1010605ed0117b2a1f70680a9830bb1cff10301eaae0f9f0303008916000601e90102ee01d600820f819fa102d58dabc501ae89ec8d5ac88cb152cd99e50398d9a68901f1d5e6d1019e9486f574b3978720f1b7ab0293bbe3f301bffa849701b7ff91cb64bdb1ef02d787deb70283c5fedb02bf9786d301ebd5a6f744d1e7bf038addf3e30382e3819702afa1a1bb01889de28334dc82a70afb92b902d1879edd01aa83dfa556c1ffc94ec78cfd0394d399a101edcfd9e9019a8dfa8d70ad8a9f1cebaac3028fb5d78b01bbf3f7af01929387c13ed1a7e514f0b7f72701a8fb0cf9030201c200061d0106e1fcfcf901f2b384fd02fd96f2ff033fe5c054f315000a50010303078091b1138be6d51991d1a70301f3b20ed41400083201109edd8d0ce7f0e10b8cbacb0301c4a90cb90303008968b280af06b192a3cb0290b0e1990341f9e851ce030300892e000803a10113c7f2949f0d99b5eac33cbd978b1cfce8b1bb2083a2a4fb19d4e5fb9f0cf7eda7e706c9b0fe8b168b9b82a70fdcded8cb02ffe685931fc0919fc322c6cb93831c988ee9a70fbb9695ef098cd9ec9305f5bbd7a522b5e6f1d515d8ee9e9d0faab1f4c112b0ebe8810c82afbea522949eaef91be5e2859d08b8e4c5ad028aa89bd1189c978ca511eddae2c914f494d6890ec5d8acad01e8dfd8f51ea98af3a50dbfb6a1bd0790f9f7e11da2e8e8b516f4acbed919fae6b29913ccaa88bd06efb1b58540f58ba91082df8fc509d4a2e5e91fe691d6bd19b7d5ace11cbe8fa0a1168fd2f6c509b2daa38d03849df9b122dbe7a8cf1cadaafef30fd0b2abbb09a1f681df0ca8aff59f05f9f3cbc31c8be2bc9715dda692bb02b0a8d2cb1ef0d3ecfb1293db99c30be59eefe70eebd8e3a708bd9cb9cb1ecf8baa9f18a0cf80c31589b0ebd50edaf4c1f901fdfbeec11ebea788f121c4e0fcb11b96a4d2d50eb9abff9d088aefd5c104f3d1c0d321b3fcdb8314d78487cb0ea8c7ddef0b91a9c98104e2ed9fa501cbcf8ab74f6dee08de0302008903030700030307039900200101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block61 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block33 (.cons rankNinePacked7V6component_41Block1 (.cons rankNinePacked7V6component_41Block16 (.nil))))
      20 326 0x1792b78c01248504ab028a0303008902030203030304bfbbb69f06f9eeaad50585d2859703129403b701f701b603020089310018029d0101e3b9bffb0101fca40bbe03fd030300896890bac90101d1d20ae403f71d00051101c8a5a1b30101af9709ff03e803030089019be9d6bb010194c909c903de03030089438af5df01d59c8a9b01f2f6aed57fa5c9f501d7ceac814789ae890181d7ebdb47efb9ab0182bdf6fd01da80cde748d5c4cd0b7f8c098a03da0302008901e6fd95e501b192c1850284f693bf01cf8bbedf7eabbfcf3b8695d7019ca4bda90181af92f901e2cdbacb4bc4be9901c7d8909b0b689f08c103cd0302008976f6b1c94d92eec501cc98ffd301a2b5bccf01e6d194d770fca2cb3691e9c501a49184d169a6cbcb7aadc1cd01d7a5e6d70b54f3088203c60302008901d90017010105040103030503000a0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block62 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 6162 0x196a4e5a503d5d297d905ce80ad02c4fbb2e106b2ffb2d123cde8f105a2a8cdd907e1d6808d089dd5d195028ea487b5078cfeec9d7dcda2bd04ebd1a2ad07aafed4e103dafabdb5069aa7efe907b9fec98301aaccffa306a9a7e48b19f69aab0487fa9a9b06c7a7cccf02f7a3b5a305b6d0e7d705f2d0b8df08b1fdeb9304e1f9d3e707a1a7869b02c0cc89f704fff9bcab01aff5a4ff03efa2d7b302e3f4989705a3a1cacb01d39db39f0492cae5d30880cee5c301f19d9be306eff880cb60c6b6eb019cc687f303dbf3baa70befa2fb02cb9cd5af06b9a0d59f29ef8bbf05a8c9f0a707e7f7a2db38eeffe102f89cb29507f6f796fd01e7c5cd9d05d5c9cd8d0894f6ffc104c4f2e8950784a09ac907c09febd101b0eea1f106afc986d92097bcf9048e9bbce906cdc8ef9d02fdc4d7f105bcf28aa506dcc8e3bf4d9799df05cbf1fec7088b9fb0fb03aac4b4d705e9f1e78b0299edcfdf04d99b829305f8f1dbad08b89f8de104e89af6b507a7c8a8e908c79f828302b7edb8a303d7c491bd4f03a5ca0eed038700050fb701b4e18cb303ccc0a4df01fbfed5b70193ddede305d998e3d304f0f7fbff03a0b6acd702b895c58308a288929307b9e7aabf05e9a5db97058184f3c377e0ed9f0fc085cb078dddb2b706a5bccae305f1ac96f905898bafa503b8c9dffd02d0a8f8a90795e3ee9906adc386c504dd81b79d03f4e0cfc9018ff4a0c527d3b8f107a5f0e5dd0183000508fa0102b4abf7e501cc8b909108caa8bcfd07e287d5a91be3aff10882a1c4b106b1dff58905c9bf8db501c09b879157fa9fbd07d697cca906edf6e4d504898ab5d103a0e9cdfd01d0a7fed56887978105adc28cf104c5a1a59d02f4dfd5f5028cbeeea101d8aebab7708dd2e307eeaaffcf07868a97fb02fce691d7790005098f014483dadb08aac1ef9b05c5d5c09704ddb4d8c3038cf3899b02a4d2a1c706ea8d97b70681ecafe304b1aae0bb03c989f8e70394f9c4fd02acd8dda95c978e8108c2d5a2c104b9b19c9d03d190b4c90280cee5a10198adfdcd649dc9e308cadbdea306fa9a8efb0691f9a7a705dde8f3bd04f5c88be904c1b7d7ff4f02ea990e960180000512c101bfe4f7a33de6bd9b07d7a7c1b302d5a987ab03b7cdd9bf0784ae9bcb05cf90a3cf4d91e9c707f5fe9a8b02f3ffe08301bee1e887058bc2aa9305ede6fca76be8c29f0885a9c6b70383ab8caf04e9dbadb508b6bbefc107819df7c501ff9fbdbd02e1c48fd106aea4d1dd04f986d9e108c5e79bed079ff4d09d029df6969568d89e9904b5b8e0a50597ddb2b915def8b107af9ffcc902ada1c2c103bdc899d9078aa8dbe505d58ae3e9538ca9e101b5b0fbf5058291be8103ccf3c6850799d4889105f3e1bcc171e382b9088ba486d10389a5ccc903ebca9edd07b8aae0e906838ce8ed01818eaee502e7becfeb06b49f91f704ff8199fb08cbe1dc875fa7b28704ac87f49302f6e9fc9706c3cabea3059dd7f2d31bd9b8cb07b59abce302b39c82db0395c0d4ef06e2a196fb05ad839eff2b84e4f70291b585fd05de95c88904a8f7d08d07f5d89299099de89903d5feaaa502a0e0b2a905edc0f4b507d3f195bb02d1f2dbb3019cd4e3b704e9b5a5c306cfe5c6c901cde78cc103b497adc74f02ccb70de203850005038d018792a6c503c4eed9dd078f86bca104cce2efb9508febc506dccb9af101d88481a107e4bfb0cd06ffc8eded04bda5a1850887bd83c905c599b6e101c8c6b2ed07d581e29902d0bac8c90e96fbe10394b4d3b7529186cf049ca8e99301da859cab06ac9194cb03e9edc7e307b485aaa704f1e1ddbf048ceb9adf01cac7cdf70594dfb0bb02d2bbe3d307a4c7dbf304e2a48f8b08acbbf1cf05ea98a4e705fdd8a9af03bbb4dcc70785ccbf8b04c3a8f2a346d5eeaf06d3919ddb01ceca848b07db85b3b706f68ef0d704b3eba3ef07fe8386b305bbdfb9cb01bf8cb5d707cbc7e58302c780cbb304dcfecb038afad6a148d789b90492eeebfd01d0cb9f9506a2d797b503e0b3cacd07aacbad9104e8a7e0a90483b19dc901c18dd0e1058ba5b3a502c981e6bd079b8ddedd04d8ea91f508a381f4b905e0dea7d1189d839306a4d8b2bf01a09198ef07acccc89b03aff9c4a76dd5f7bf04b7edda8301f5ca8d9b04fbe7e4f102b9c498890683dbfacd03c1b8ade506c7d685bb0485b2b8d3078bd090a94f02aae20dca03880005038a01e5e8d5a701ed80e5af4a9081d304a0878def05b09cd2d337b4e2db07e3a2fb9302eabb8b9b02c584cdab069afbd9c704f88af5eb08ce828287018fb8cad704e5afd6f303c2bef3970798b5ffb334d2c9ad048ac9d5c902e7d8f1ed5b000508d20107cde5c2ed02d4fdd2f501b28cef99058883fbb504e2cdbdc508b8c4c9e10795d3e685029cebf68d03ad81baf10782f8c78d05e087e3b1679ff3b904efe4a9e108c5dbb5fd07a2ead2a102aa82e2a903ba98a78d07908fb3a905ed9ecfcd74b6dfd54f80a1e504a4f7ae81038286caa506d7fdd6c107e8939ba502efababad01ccbac7d105a2b1d3ed078dad99fb018e000508f80171d4c6a704c7cbd2c305d7e197a75ef9a7af088ae7bfe70391ffcfef02ecc991ff06c2c09e9b059fcfbabf26e7cac701b6fd8fab058cf49bc703ea83b7eb07bffac4875c978e8104b28e9a9d038f9db6c106e594c2dd07f5aa87c102fcc297c901d9d1b3ed05afc8c089079ac4869702a1dc969f7eebb2c304d4e2bedf06bfde84ed01c6f694f503b1f1db834f0286e20d860302008906d6bca2eb5cdcd1c30686dba79b0cfbd5f304e799affb07bc98dae70497b8b4ab06ecb7df970188d3ca9b03ddd2f58738f2cecb038df1f9b707e88fd3bf01eeb082970798aed7ef019ecf86c702c98edbfd059e8e86e901f9ade0ad04cead8b9959ebe98d03aeeb93f90a8aedbd02df8a98a905ca84ffc1089f84aaad04faa483f107cfa3aedd03dae28cd106afe1b7bd038b81918105e080bbed02fd92cab505d291f5a102adb1cee50582b0f9d1018defd7c503e2ef82b13e8edbf503938e86e105fe88edf904a99cd105aea7f2a90883a79d95048ee5fb8906e3e5a5f503bf84ffb9069484aaa507bec3ffdb01c4e4aeb306eee3848b7583b2e305cfa18ceb08a4a0b7d704ffc0919b07d4bfbc8701f0dba78b04c5dad1f701a0faabbb03f5f9d6a701b8b49b02d6b7df870880b6b4df0286d6e3b703b196b8ed068695e3d902e1b5bd9d05b6b4e88901c1f3c5fd0496f2f0e97292caad03c791f59904f1d1cacf07c6d0f5bb04a1f0ceff06f6eff9eb08a1afcfa102a7cffdf903d28fd3af4f01e99f0cde049d00050fb70198d5c9d562eebc9502c5ff9da907def78bfd07efb1c0e504b9cab3a5069cdb94b902e6f486f906ce8ab2f10398a3a5b104fbb486c501c5ccf98501d687aded06eeff9cc103b181c1059ca8f09507e8e4e7bf04b2fdd9ff06968ebb9302e0a7add302f0e1e2bb0889d9d18f019e8bb68f06b783a4e301cfbad4c706e8b2c39b08cbc3a4af0595dc96ef05a696cbd701f0afbe9703d3c09fab1dd991eb06baa4a6ff0384bd99bf04e7cdfad301b1e6ed9301c2a1a1fb06db9990cf08bea9f1e30588c2e4a320fa948705b9f282db079d82e3ef03e79bd6af03f7d68b9741eefdd702a4ffdeeb07bdf7cdbf01bbd4c8d506d4ccb7a908b7dd98bd0581f68afd0592b0bfe501dcc9b2a503bfda93b909f385f903f189b1f13ba2a4b1029eb385c507b7aaf49907c7e5a9810491fe9bc105f58efcd502bfa7ef95058be3e6bf01d5fcd8ff03b98dba9303a6acd313e0e1bb05acd8d08f078fe9b1a303da82a3e306a6be9b8d02f0d78dcd04d3e7eee1019e80e1a103eabcd8cb34d5cb8b038191c2b54f01c7ca0ca60302008901b9bad7910781efbef9759b96a106bdcffe8908bbbb90d505b590fca907f79bcfe504f0f1bbb905a1fe8bb5029bd3f78904dddecac501d7b4b69903d59fc8e54ef5b4b903918087f50ad5f3c907969fe5c7048ff5d19b06d280a4d703cbd690ab05c9c1a2f702c3978ecb0585a1e28701fef7cddb02b0849dd707f8b985bf01ebe4dce707b499c4cf63a5db8706abdac2ef1f869a9705e7bb81ff01b2ac8a8b06fae0f1f36e8cc99b06b6c1b18308b4acc3cf05ae82afa307f08d82df04e9e2eeb3059aefbeaf0294c5aa8304d6cffdbf01d0a5e99303ce90fbdf47e6e7b30389f1baef03c7a6c3078f9198c10488e7849506caf1d7d103c4c7c3a505c2b2d5f102bc88c1c504fe93958101f7e980d502a8f5d0d107f1aab8b901e4d68fe107ad8af7c95c978e8106a4cbf5e917f7cd9105e0acb4f9049d97aae30196ed96b703d8f7e9f352cdd5c702d0b8e8930898edcffb028c99a7a307d4ce8f8b0691b984f5038b8ef0c905cd99c48502c6efafd90183daa5c306cc8f8dab0588fa83954f01afef0be3030200890587ccc1c904e398cf89049ab0ea8903f5fcf7c902bff9bb89029bc5c8c901d2dde3c901aea9f18905ffb2aa9d05dafeb7dd059296d2dd04ede2e09d03b7dfa3dd0393abb19d02cac3cc9d02a68fd9dd06bba59ec70696f1ac8705ce89c78705a9d5d4c703f3d2988703cf9ea5c70386b6c0c702e282ce8707b38b879b078ed794db06c5efafdb06a1bbbd9b04ebb880db04c7848e9b03fe9ca99b03d9e8b6db53f7dcaf2fc3e9ef08b5bb81830891878ec306db83d28306b6cfdfc305ede7fac305c9b4888301cbddc58301a7a9d2c35ec1edc33a8dfb8307d2e9bad707aeb5c89706e5cde39706c199f0d70287d0b9ad01e39cc6ed019ab4e1ed7680efad088edcaf8107eaa8bcc107a1c0d7c106fd8ce58102ffb6a28102db82afc102929acac101ede6d88137e39bc113afa9810899a6c09507f4f2cdd503bba996ab0396f5a3eb02ce8dbeeb02a9d9ccab73d68feb4fa29dab06bab8ab08b0e5c1ff03f79c8ad503d2e89895038a80b39502e5ccc0d506fae285bf06d6ae92ff029ce4dbd54f01a5d00bc5099b0005038c01cfdccaeb04d7a9c4eb06e6c3b8eb07ee90b2eb04c5b298d705ccff92d707dc9986d7158784c306b0ddb4af07b8aaaeaf78e5a69b0280b2a09b07a6b3829b08adfffc9b01eebaf48702f687ee8707e19de9911a8be6fd02a9a5dafd03b0f2d4fd0894bae9018fe1b4e9039efba8e904a6c8a2e901f3bfd6c102fb8cd0c1058aa6c4c10691f3bec102e995a4ad03f0e29ead05fffc92ad0787c98cad07b5c1a9c908bd8ea3c901fdc99bb503859695b508ab96f7b56484f5a102f39ee9a103faebe3a101c7e396f902cfb090f904deca84f905e696fef902bdb8e4e503c585dee505d49fd2e506dbeccce502f8a3cbdb03fff0c5db068f8ab9db0796d7b3db03edf999c704f5c693c70784e087c7088cad81c705d9a4b59f06e0f1af9f21aca78b01a8f9a18b06cefa838b07d6c6fd8b019781f4f7029eceeef70789e4ea810891b1e48101d1ecdbed02d9b9d5ed07ffbab7ed38a8b5d902c7c2a9d903cf8fa3d908baa59ee373939ccf0382ad90cf0489fa8acf26b189c501adfe83c5069993fecf4f019cab0bb703870005069501beb1d2e704838addff058cbcf4af05d195ffc708a8d3b7bf1ecdc6c301a7ffdcf301ecd8e88b5fd988c701a4b293df02ade4aa8f02f2bdb5a705c9faed9f068ed3f8b70798868ee707dcdf99ff03d7dca1c1049cb5acd905a5e7c38905eac0cea108c1fe869937f8959d01c1aaabcd028683b6e57983d7a101bddce2b902c78ef8e9038be8848105e3a5bbf906a7fec79107b1b0ddc107f689e8d9048ab1bef504cf8aca8d05d8bce0bd069d95ebd525f4a7b96acdb2d101f3ffc98102b8d8d49901abd8f4d501f0b1ffed02f9e4969d03bebda1b50695fad9ad06dad3e4c507e485faf508a8df868d04a3dc8dcf04e8b598e705f1e7af9706b6c0baaf3f9ef6930183f881ab028daa97db02d283a2f301c583c3af0289dccec703938ee4f703d7e7f08f06afa5a88706f3feb39f07fdb0c9cf08c289d4e704bd86dca90581dfe7c1068b91fdf106cfeb898958c9c4ed019da2d08502a6d4e6b502ebadf1cd07b589f5a307f9e380bb34b69ad7798fa5ef05c2eba9c50687c4b4dd0282c1bc9f4f0193dd0b9b0302008904cdf9d8fd06b3a0ece501af9098a10394b7ac8903c09c92fd05a5c3a6e521b2d2a10286d9e68901a4e186fd038a889ae506d4d6c2b508b9fdd69d1783c0fd01fcaad4e505c6f8fcb507aca0909d03f7c49c8705dcebafef58dadbab02be81ef9302e9e6d68704cf8de9ef0899dc91bf01b0a4a9934eabca8702b3d2ddef05fea185bf07e3c899a7088fad809b01a5f597ef04f0c3bfbf06d5ead3a702cad9a29b04b080b68307faceddd3019196f5a701bcfbdc9b03a2a2f08306ecf197d303b9afa707f09fccaf0186e7e48304d1b68bd306b6dd9fbb06e2c286af08c7e99a9703c3d8c5d305a8ffd9bb01f4a3e5a503d9caf98d07a499a0dd3ae1b8b166c69fa502cbedb38d0696bbdadd07fbe2eec50799ea8fb930b2a78d03fb80cedd05e0a7e2c5068c8cc9b907f1b3dda102eda388dd04d2ca9cc5019deea8af038395bc9706cde3e3e708b38af7cf1090e2af01f5b7f69705c0869de707a5adb1cf03f0d1bdb905d5f8d1a151e7fcdd02b78f90c507d19298c367dab0970681ddb8954f018bf10b8e03020089039395c5b507cfd695cd07f9f8b9e903e7da8ded2a80aaa904e6c0fac10590e39edd7ec4f2e103a6b4f0a507e2f5c0bd088d97e4d903faf9b8dd3d9fd59904f9e0a5b105a482c9cd0191e49dd107d7b483e703c595d7eb03efb7fc8708abf8cc9f04ee9ee8db5c80bcdf0186a2e0fb05c2e3b19307ead3aed703d8b582db0482d7a6f708bf97f78f0581be93cb6f9fe7cf0199c28beb05d682dc8308919284b703fef3d8bb04a995fcd716f7d0db05a7fce9ab0195debdaf01c080e1cb05fcc1b1e308a4b1afa704929383ab04bcb5a7c72a96fbcb05bb9c949b01a8fde89f01d3a08cbb068fe0dcd30486d1c6d508c39296ed1ed5bef504db968f8d019dbcabc905d9fcfbe106849f9ffd01f280f4810499f0f1c507d2c5c931f4e9e504eeb5b9fd01b0dbd6b905ed9ca6d10697becaed0285a09ef108caf0858704b8d1d98b04e2f3fda750d5d1ab05e1dae9fb01cfbcbdff01f9dee29b06b69fb2b304ad909cb51af1f0b9459494d50581d4e4ed02f8c5ceef07b5869f8705abf789894f78870af5030200890897bd8590fb04dcf29988af06b6bbbd8b9702fbf0d182cb02f4b8acffcf0888ccbd8b830193b6e4f9eb06a7caf5859f7d8df8f0f70691a288fcab07eaebacff9304b0a0c0f6c704a8e89cf3cb6e9db0eaff02c7e6d4ede707dbfae4f99b01d7a5f0eaf506ebba80f6a908c583a4f991058ab8b8f0c505838094edc901c8b5a8e4fd03a1fecce7e508b692dcf399038bd5e0def1089fe9f0eaa501aad498d98d06bee8a8e4c106b7b084e1c502fce598d8f904d6aebcdbe1019be3d0d39505f4b5c0c6e902b9ead4be9d0493b3f8c18558e98cb8b951b0e8b5bd05e5c4f8c0f107bf8e9cc3d90484c3b0bb8d07a8e5b0bae503ee9ac4b29905c7e3e8b581028d98fcacb50285e0d8a9b90799f4e8b4ed24df90a3d505b8f3a0af890882fda8b4e304c8b2bcac9706a1fbe0aeff02e7b0f4a6b302dff8d0a3b707f48ce0aeeb7ef7889dd306938b98a98768ce9c94df05fce2aca09307d6abd0a2fb049be0e49aaf0494a8c097b359ddd48ee702b3a6f891cf07c7bb889d8301c2e6948edd06d6faa49a9108b0c3c89cf904f5f8dc94ad04eec0b891b101b3f5cc88e5038dbef08bcd08a1d3809781029cfe8c88db07b1929c948f3bfcc482f705d090d48eab089a9adc948504dfcff08bb907a9d9f891934f67c80aa5030200893992fae0db5289a7bde70183f680f7ff019cecadd58b0299bc8da6c702b2b2ba83d302e49f93bdeb028cedc4870ec883f2cd27beb0cfd959ab8a89f172a1b6e6fd01eef196b8b90287e7c395c502b9d49ccfdd02d2cac9ace902b4bae8eda102cdb195caad04959cadd51d8bc98ae10199dba8dc9d01b2d1d5b9a901e4beaef3c101fdb4dbd0cd0289eff1ff9302a2e69edc9f02d4d2f896b702edc9a4f3c36f90b1ee8f018886decb9b01b9f3b885b301d2e9e4e2bf01dfa4fb918501f89ba7ee9102aa8881a8a902c2feae85b502cfb9c4b3fb02e8aff1918702f4eb87bfcd2760800a910302008902b9e087b101a3cfeda9d559d5f79f8501faec84c1a902888ea5cead1cfea2a1b902dfaabce681749ab9b98d01c4e5c08a9f02e5fbcdacc3029c81d7a1f330f1d3f4ff3e93f5828301dfaa82a4a70195b08c99d702b6c699bbfb01bd96efc0e302deacfce3870294b386d8b729a383abc336c5a4b8c701d7dbb1daeb018de1bbd09b02aef7c8f2bf02ffc2cfc3d10194b2cc96dd4ab8d68c8d01ebcee3aeb101f8f184bbb50de1818ec102d08d9bd38964fd98a69501b5c89ef7a702d6deac99cb028ce4b68efb21d4b2e287729fb9b3990293b5c6d5bd02e480cda6cf275abd09f40302008931b5b3c0ff059a8298af34d5bcdeb108ba8bb5e172b7ecebf93b95cf999575d7f689ab5fca9db583019a8cc4a59933aeec8cb30183feebd0f10b539809eb03020089118600390101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block63 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 443 0x303030306000183dfd9af019debc7f95c978e8176a2fccb34cec2d30183a8f3f0063c9c05ce02bb0303008976b1e8a7359eb69901fbede79b01badab58d6dd2878a019a90dc8606328505a202b80303008919bf8d8d34caedfe019fad9dde01bab8fecf11c3cfaa3e92ffc50629e804f102ae0303008903030981f4e5fb0f9fdda2861dc8e18bbc30d4e698843a9ae8dea83efdea81ba48c3ecc7de4da6edeaf0081eab04b702a603020089199df0e5a148acfba29d41ec9eddbb55f1dff4fb34eae5d3f74fb183b0992eaa898f9548f0a6ebb70818f10494029e01db00064301030302030203178aaefeb7d101f297b0ceb507d8e4ffbd9b0fb6f793a6a313a6809d9ae7159dc4e29589198ccdec89cd1b8492b183ef080c8b039a028603020089030315c1e6e4c3930db9dcfccfdf0795f7cc96b112c5aa888d89189d83a688b50ca1c4d7d3db11f99df5cf8705fddfa79aad0809a4038402810302008902fdf5c097e708cb8599b2837fa795b2cd06a2ecd4a3a108f4cfb3dbcb0507dc02e701fe0302008904d5e4b5ae8703bba280c0a304fbe1ddcccd02ee80e689b104aec0c395db0506af02ce01f401cf0302008901d100310101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_41Block64 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block63 (.cons rankNinePacked7V6component_41Block62 (.nil)))
      30 3068 0x5a68ad6d2c4b714c5f39fbaaafb16e0faade2cd8309dc98f3a388c7018dc5d5b4889b10adae9e9beedf12c8b5acc490e705c3d3f284ccab158185d69ebae307fca49bdef6a70a97abaa8798af19b793f2eefef310e8c0d4fffec703e3df9ac0ba8b05fee6a8e8dc93159ecef1d0c2d749f992dd8af90fe9e1dbc4f1bd1284e8e9ed93c5058087afadcf8918d5fe94e5f9dd0bd19cdaa6b5a10deca3e8ced7a967c2ae8f92ed10a4f492a981a503a092d7e9bce905bb99e691def114db82aef9c5b50c8caf918ac5891bac97d9f2abcd01a2d4e4f3a2d510c2bdaddb899913b6a08e99c2fd06b1bed3d9fec108ccc5e282a0c917ecaeaaea878d0f9ddb8cfb86e10298f9d2bbc2a504b480e0e3e4ad13d3e9a9cbcaf106ecd18abe8ea9168cb9d3a5f4ed18a7c0e1ce96f50ba2dfa78ed2b902d48c899fd28d11f3f4d287b8d1148efbe0afdad9078a9aa5f0969d0eda8ecaa489bf01d5ad8fe4c58303f0b49e8ce78b13909ce6f4cdcf0ac1c9c985cda319e1b291edb3e71bfcb9a095d5ef0ef7d7e5d691b30290bfc6c8d4eb11b0a88fb0bbaf13cbaf9dd8ddb706c6cde39998fb1a9cc4c8d1c3cf0d97e38e91ff930fb2ea9cbaa19b02ae88e1fadcdf09fdfd86aed081199de5cf96b6c51bb8ecddbed8cd0eb48ba2ff949105e5b8859093e51585a0cdf7faa917a0a7dca09cb10a9bc6a1e0d7f511ebbac694cb9704e6d98bd586db0781e099fda8e316a1c8e2e58fa701ccf383f1d7c910ecdbccd9be8d18bccff18db1af4f483d383404ac000613b70106a8b6cba30595c4e8a704cc8bf6e90303c8901090059f0303190008139a0107fd96b8ff078ea084bf02afb5ac950304919b10d2058b030300891b000513a701bfea88d502ddbb839506d3d2febf030494f80ff704f2030300890594a1d6a905f3c9b5d101fbede79b0302dea90df804d5310005089501a0b5b38305f1dfb89f07dab4baed0302a4de0cf504c30303008943abad82eeb8d71bf88af3c9829b2395f2c8acf2a351e6fcacb698e738efa9c6d8c2bb11bc87b7b38bff18d9ef8c96fc8747aaf8f0a0a2cb23f7a2ceacd68352c8acb2b5fcc703e1e893eb8fcf32b2f1f7f4b69319bb9f9296dfe7488ca8f6a086ab4faa90cb83f6b327f6eebbdebff7149d9db48be4d942eea798958b9d4a8c8eecf8fba522d8ecddd3c4e909e199f7f5eebd38b2a3dbff95813fd08bb0e38589189ce9a1bdcecd4aedbef2f8df8523ba9ce3d3a8c92ad884b8b798d103a4e2a991e29540b1bbb6e2e8e918fe99a7bdb2ad209c80fca1a2b54eed8ae0aac8f90c85aa89f599dd3ad6b3edfec0a141f49bc2e2b0a91ac0f9b3bcf9ed01c9a6cddfa3c1309ab0b1e8ca8537b89886ccba8d1084f5f7a783d142d5cbc8e294891ba2a9b9bcddcd22c0918ea0cdd551919af2a9f4993899c88ccc9ded10e6a5fda6e7b118848dd28ad7b946d597b693fdfd32fbc6aec1a2df0bc8a49f9beca312e68bf3ffdcab41b795d88982ef28bfc2f2abacc3018ca0e385f68708aa88b7e9e68f36fb929bf38cd313c7bbf9ffc08b4298c5de88e6cf49b6adb2ecd6d722838ba3c7a09b098bb8bde9c9ef37dcc2a1f2f0b33efaa9f6d6e0bb17c787e7b1a9ff03edb6dfdecee132bec0c3e7f5a539dca898cbe5ad12a98689a6aef14fb5df96f7b5c52882bd87d1ff892fa0a4dcb5ef9107ed82cd90b8d54a97ddb8ecbab722e4bba9c783fb2a82a2feaaf48302cf80ef85bdc744f9dbdae1bfa91dc6b9cbbc88ed09ece8c3e9adcf4f03bf01bc018904ca000609f101060007fc81eba905f09bf68504eaa8fbb30301d4b00bde04b20303008904d18ed9e505eebb8ae508a993ece577e1a1d1078abf96d108a7ebc7d10293e5adbd03b191debd03aec1949504cbedc5950786c6a79508a3f2d89505e7f1d18107859e82817197e7ed028ec498ed0784c9efb708a1f6a0b7028df086a303ab9cb7a36f9bb08f028cc7e18f04c7a0c38f05e4ccf48f05e1fca9e706ffa8dae76ba2c0d30288cef1d3089bace6d369fa9bbf03a4d2fdbf04c1ffaebf039ce19ec704ba8dcfc706f4e6b1c7089292e2c705d691dbb306f3be8cb35fb7f29f01fce4a39f01fa93d8f70397c089f705d298ebf706efc59cf704b3c495e305d0f0c6e3088bc9a8e35a96ddcf05d09cb49906edc8e59959c2cb8501f6eefc850889ccf185589aa5f10392f387f104b09fb8f104adceeec905cafb9fc90885d481c954a1b6b506e6ffabb50884abdcb501f0a5c2a1038dd1f3a10883d7c9eb52a4fed7038cfde0d704aaaa91d701eea98ac3038bd5bbc305c6ae9dc306e3dacec3038b81a8f904a8add9f906e386bbf90880b2ecf904a7d9c7af05c585f8af01ecacd2e54f01ae990b8004a40302008904f7b39bbb0784dec0b7088bb492f503018def0aaf049b03c0000506d1018ad7cec10785fbd5e1059c9e9ba70374cb09cb048e030300894bcac6830584ccded305a7f293df019295b09b0691e2b38301fc85cfbf029fab84cb06d8ad9d9b5494db04b9d6adab04dcfbe2b7479efef305c6ec81db01b18f9e9701d4b4d3a3068db6ebf30482c8ba9108bbcad2e110918bd904c993a4a97a81aafd05b383c3cd0181000505b50101c0cc959503b7d288e907f0d4a1b90893f9d6c503fe9cf3812f8af9d504e88d92a5058bb2c7b175d5e3ed02a1e5a69906dae7bee906fe8cf3f502e8b090b107e7fd939903d2a0afd503f5c5e4e108aec7fdb101d6eef4f158000504dd0106b396c2cd029db9df89079d86e1f10387a9fead03aacfb3b907e3d1cc8905d8e39aa701c386b6e301e6abebef069fae84bf02d09c8b9307899ea3e307acc3d8ef0396e6f5ab058dece8ff789085bb019bb5bac705d4b7d39759000504840106bea7f2bb06e1cda7c702cbf0c483418292a104fa84aaf1059da9dffd0187ccfcb9068799ffa101f1bd9bdd0294e2d0e906cde4e9b904c2f6b7d72d99d49350bf899f0589c1a1ef02fed2f08d07b7d588dd05ace6d6fb4f64de09800302008914cad9fd04a2b7b98903efb1fb8d07fd9eda9902d6a1c19906e48ea0a506b188e2a901f096c5a107d9cf8fd10398dcf2c902e5d7b4cd06f3c493d901ccc6fad905dab3d9e505a7ae9be966bbfee102edb2aea706fb9f8db306c899cfb70287a7b2af05af8995c36e96f8bb3b91babf04c8fe99cb01e3d7e7e705f1c4c6f305bebf88f77dccebef04a5aecf8308b39bae8f088095f09303bfa3d38b089f81d6fb03de8fb9f303ab89fbf707b8f6db830291f9c283069fe6a18f05ece0e39301abeec68b0795a790bb02d4b4f3b302a1afb5b706af9c94c301889efbc305968bdacf04e3869cd32293ffcb02a98aaf9106b6f78e9d0683f1d0a101c2ffb39904eae196ad29eef9a508c5c8b7bd0484d69ab5019fafe8d105ad9cc7dd04fa9789e139a4ecd903e186cfed07eef3aef907bbedf0fd02fafbd3f50581f283bb40ffe6b30dfaa8b7049be787c307c3c8ead70382d6cdcf02cfd18fd306ddbdeedf15d5a29104a3c2819d03f0bcc3a107fea9a2ad01b6c0d5df05c4adb4eb07cba3e4b14f5f8b0803e4000503ff01030302000a03fd0105d6a8f8d9068ff18dc10285a5d9eb035ba908de03f90303008902ceae8889c101d7f8f9f89d06eb8bf2c5f505f4d6e4b4d101a4cd9dde9d2e988fccf905c1ab889ad104caf5fa89ad05d188ddf7f504dad3cfe6d102ede9b3c48901f7b4a5b2e504a7a7f3ccd103b0f2e5bbad01c488c998e54dd3bb87c112b8f3feef069c80faddeb04af96debba303b8e1d0a9ff05e8d59ec3eb04f2a090b2c70385b5f48fff028f80e5fedb039593c9eda3029edebbdbff31f49fb9b706bbbca698b301ebb2dfc1ff74fdd1b0db068890c9feb30591dbbbed8f029acbe0d9eb01a496d2c8c706b7a9cb969f05c0f4bd84fb70eaf6aec706fab2fd8dc3058dc8e0eafb049793d2d9d7059da6b6c89f04a6f1a8b6fb02ba878c94b301c3d1fe838f03f3c5cc9cfb02fd90be8bd70190a6a1e98f19f193d7eb06ded3e1bfb905e89ed3ae9503fbb4b78bcd0384ffa8faa905b4f2f7949504bebde982f102d1d3cce0a901db9ebecf8502e1b1a2bdcd01eafc94aca906fe8f8cfa810687d9fee8dd01b7d0b892a9419baa818505d4aea2cedd04ddf994bdb904a2decdb4e703aca9bfa3c301bfbfa380fb498a94efd702f8fde389c30282c8d4f89f15deb8d5d7069fa6bfb4d305e48bf8ac8104edd6ea9add0380eccdf895028ab7bfe6f101cf9cf8de9f58e7eaccfb1dcda3c4a94f54cf08be03f50302008903f300310101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block65 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 443 0x3036cb5caecc570c4ddfff92491eea49772cca7c9d32699b7edf10504f701d3019074030200890203020303031fdfc8db8cef31f2b0e0eb8b34f5c28cbae53afbe4e3da993dfef68fa9f30501fd01967b6e5200052701faf18adaa901d99e96efed01a8fb83c8e348b4dcfacf1891c9d3c50501bf0188766c0302008926000e02c9011402bf015196a6f5edaf03baa8b48d9f7897a5baeeb12abba6f98ea149d5d8fd8f8932b4f2de9fb570d6d7c2908b49e8d8a1a08301888abd8590d9018ff189c690f3619cbde4a0d10b6f564d480302008903030500030317cca3fb8117c8faa4b517c2a6f79d17befda0d117aeacefd517ab83998917a4afebf117a18695a508e5afe49708e2868dcb08dbb2e0b308d88989e708c7b8d8eb08c48f829f08bdbbd58708ba91febb088bcac2930888a0ebc70881cdbeaf07fea3e7e307edd3b6e707eaa9e09b07e3d6b38307e0acdcb71698d9b6f91695afe0ad168edcb395168bb2dcc915fae2abcd15f7b8d58115f0e5a7e915edbbd19d07b1e5a08f07aebbc9c307a7e89cab07a4bec5df15dceba0a115d9c1c9d5079deb98c7271cee0487028b01bd03020089000002a500050101030100130101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block66 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨31,1,false⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block65 (.nil))
      19 3305 0xfb687d2eed74f82a4fbce9b65e4b39e9aa33cfaa49886e741d4b1d78bbb18eaa2d0f7ff2fccb0f3c48706e2a1edb0cb3ddad9b0d28314f0caaabec72bd2d8cd8acf02e8c9c6f79307c2d785fbe7478ef4aedbab5df182d1a7b33586f3cb93f754ed829fc3d92c82f399b09d42e581bbfca519faf2b5e8e91ed4fff4edbd5ea19d9dcd810cccff91a6894c999cba85cd1adba7ceb4855aa7c4f793c908d3a6eaecd1489fc493cc954cf9d1d2d0e9248fc2ccbdad3af1d0ef89b51287c1e8f5f90eee9edb87dd4ebabc83e7a1659ccaa6b3a93cb2bba09fed418cc8dfa4c118a2b9d991852f84c7fbdd8d069ab8f5c9d13d92f0b8eb8914a8e1b2d7cd2b8aefd5a3d502a0e0cf909906faee8e94ed46c78bb6f4b15da999d9c0b934bf8ad3acfd54a599a7dcdf2bbb8aa1c9a3429d98c495ab19b389be81ef1e8d96fd86c35dd9b4a5e6870c859699bf8f4bd1b3c29ed31a93bed6cd8b59dfdbffaccf088bbdf385d747d7db9be59b4cb1e8dae9ef23c7d9d4d6b33aa9e7f7a2bb11bfd8f18eff31a5e7c5bee108bbd8bfaba51f9de6e1f7ad5eea848ad6f163c491c9dbc53ada82c3c88951bc90e6949128d281e080d548b890b4b0b71fce81ae9cfb36b08fd0e9830dc680cad5c72dac8f9f85a904c28098f1ed24a88eeda1cf4f3b383432300302008910e1bbafa6c733d9e2e2c6cb2be19d9ffaa370b0aa8df713f7ccd895ab36eff48bb5af2ef7aec8e9870486c1d2fcdb1aa3efa9f2f33d9c96dd92f735a3d19ac6cf0ab2e4a4daa31dba80d2e1d740b2a88681db38b9e2c3b5b30dc8f5cdc9871f8589a7998941fdb0dab98d3a84eb97ece50f93fea280b9229b9ad087ed4593c283a7f13d9afcc0dbc912aa8fcaef9d28c7bda1e5b54bbfe4d585b943c79f92b99118d6b29ccce52bddcecad4996ce1d4e7ed46ddb0bba7f51becc3c5bbc93bcca596fe8d10dbb8a191e108e2f2dec5b92bdb9a91e5bd3ee2b6bfecf113f1c9ca80c50bf98487b49d2ef1abbad4a1458ed991cab91a9dec9bde8d12a5a6d991e5359dce8cb1e948a4eabab99d1db3fdc4ccf115bbb88280c938b3dfb5a0cd49eff38ef0cf1eff869984a31786c0d6b7fb39fee889d7ff4d8684b7dfb3229597c1f3871a9cd1ffa6df3d94f9b2c6e305c992e0b0cb28c1ba93d0cf20c8f4d184a743c19c84a4ab08dfa4899faf2bd7cbbcbfb323df85f9f38b46d7adad938f0aaaacddd6e12da2d490f6e525aa8eceaabd48a2b681cac10dc0be86c5c530b8e5b9e5c928c09ff799a14bb8c7aab9a50f8bc6dafcf73283ee8e9cfb2a8ba8cbd0d34d83cffef0d710d6cfafb4a933cef6e2d4ad458b8abca4af4f03a40195655107c300060cef0105000c9ef092eb9b0eaab184b4e7048aa5b0f9890fb091bd99cd059085e9ddef050bce02ad01ae27000509c8019ec5aee143f9948516d386d70351a5069c02ce13000808ed010180a9c0e5b501ecd8e686e90c000507810142edd6e28f01a3d8ab8ae301d48dd59f8d36c88eaea166fdb8c2cb080aa6029b01a87d0302008969d886ab019781a0a701add5eda503488b05ee02c10303008929d19c9901b0b59d853ae789d703398305bb02b6030300890186a4d5cb1f8fd8db4885a495032fb1059002b26c000608c401030301f6cfc5af9d08afa794ee8915a0d6b3ebe11bd9ae83aacd1792e899cd891dcbbfe98bf505daf390f1ed0c93cae0b0d91ce99dcaf18123a1f59aafed0bb1a8c295e511ea8091d4d10da3baa7f78d13dc91f7b5f920cdc196b3d102a49ceedadd05c0c8d6ba930bf9a0a5f8ff18eacfc4f6d71fa3a794b5c31adce1aad7ff2195b8fa96eb09a4eca1fce30fddc3f1bbcf20b396dbfbf70289f2b4a3830efba1d3a0db15b3f9a2dfc710edb3b9828317a68b88c0ef2497baa7bec705ee95ffe5d30cd4baf8cfff138d92c88eeb1ffec1e78cc301d59dbfb3cf21f0d3ccedeb03c7afa594f710b8dec492cf16f1b693d1bb02e58d86fa83099de4d6b8ef168f93f5b6c71cc7ebc4f5b31881a5db97ef1eb9fdaad6db06c9b0d2bcd30d8288a1fbbf109eb489daf516d78bd999e123c8baf897b9059f96d0bec558d0e6e1810791a8b69fed1482d7d59dc51abbafa4dcb106af869884f90ce7dde7c3e519d98d86c1bd2091e4d680a91bcb9eeca2e52283f6bbe1d10a93a9e3c7c910cc81b386b513e8ad9ae5eb1aa184eaa4d702b0b8928acf08e98fe1c9bb04a2c9f7ebf70adba1c7aae317ccd0e6a8bb1e85a8b5e7a721a1d49dc6dd02f8aff5ede90fe9df94ebc116a2b6e4aaad19bee2cc89e31ff7ba9bc8cf2393e683a8854f1cdd04a802a0030200890cfb94dcb0cb18acdcc689bf07b0a7f9bda712e1efe3969b23fa92d3d4df07cc969dafd31eafa5f0e1bb0281a9babcaf02b98682a1870deacdebf9fb24cdddbfabe3089fe18986d719b883f9c59b24e9cbe39e8f13ed9796d1f71f9edf80aaeb24f7c2f597a508c9c6bef2991facd692a48102fed9dbfef51496fcccbdb91fc8c4b696ad0ecc8fe9ca9519fdd7d3a3891ab5b49b87e125e6fc84e0d514eac7b894bd209c8fa1edb109d4edf2adf51586b5dc86e9048a818fbad10fbbc8f993c505b196e6e8d910e2ded0c1cd27c5eea3f3b50b97f1edcea91cb094de8ced0298a7e7e116e5a7fb99c92296efe4f2bd22ceccacd79506a0cff6b2891d83dfc9e3f155e393bee511ee8683fda91d9fcdedd69d0ca399a18a8517d4e18ae2f91dadc4ffcfb3068a000501c40117e2d89cdc8f2394a086b5830cccfed6f5c717fec6c0cebb078291f482a312b3d9dddb9712ebb6a5bfef1e9cfe8f98e30da0c9c2cccb18d291aca5bf028aeffce6830dbcb7e6bef7249fc7b9f0df07f1cb83cbd30dcaaef8b88d18fbf6e2918107ffc295c4e913b189ff9ddd24c9acefdca1089bb0b9b7951efec08ce8fd02d0c3d6c3f108a9a7cbb0ab13daefb5899f02debae8bd870e9082d295fb13e8e6c782b51f9aaeb0dba924f392a5c7e34f17c8048602990302008907cfff9ea6db7fc8c9aaa705d0ee8bd28d03139803e8029401cc030301d50020098101239e89d28943fad2f6cd49b4df928354a8f7c8ef59e383e4a50509b6028f01a37b0302008901848f9cd35386c5fb019782a4c10341fa05cd02b80303008903031bc301f5008201b5e2c695718ea08901a0e5e7d55c91c1c976ecaad5329884c961efcc951d9ba68901b28087b96dabe1ad019d83a8f958af82ed7389ebf92eb5c5ed5e8d8db919b8e7ad01b08ee88b6bbac1ff019b9289cb56bde3bf7198cccb2cc4a6bf5c9bee8b17c7c7ff01acaca9af67d883a30197afcaef52dba4e36db68def28e1e7e358b9afaf13e589a301a4e7abf7609385eb018feacdb74b96a7ab65f190b7219ceaab50f4b1f70ca08beb01a184ed9b5cb0c78f018c888edb47b3e8cf628ed1db1dbaabcf4d91f39b08bdcd8f019f93cded5abfa7e1018a96efad45c2c9a1609db2ad1bc98ca14ba0d3ed06ccade1019bb18f9156dce9850186b4b0d141e08ac55cbaf3d117e6cdc547be959102e9ef850199bfefe354ebc9d70184c391a33feeeb975ac9d4a315f5ae9745ccf5e378cfd70197ced0b552faaaa90182d1f1f53dfdcbe91bd3b8e3018fffa6bb6dd593b54f2ce904fe0302008903031497b6cecf198d92ecdb0684c89da30afaa4bbaf06d2eec69b0bc8cae4a715b483a0bf1aa9dfbecb0eaacc87e913a0a8a5f517ddd6bd058db9f4c96683ffb505dbe09dc10fc798d9d914bcf4f7e502d0f6fa9d07c6d398a911b28bd4c116a7e7f2cd1280b1fdb916f68e9bc503edc3cc8d08e39fea9919d88fbf8701d9e8d1c30bc5a18ddb10bafdabe70c93c7b6d31189a3d4df1af4dc90f702f6b5a3b313eba4f8a118e18196ad05d8b6c6f50ace92e5811bc382b9ef03c4dbccab14b9cba1992724fc04e302ad04e9000d03f60105060106000303030308eeefda8ccd0489ff93e4a107efbfbe90c9038acef7e89d05f0df8698c1018beebff09504f1aeea9cbd0cbea3f49104b1d6dc9ebb0cfc87ccf38f03b2a6c0a2b70bfcd7b0f78b01b3c688aaaf09fdf6f8ff833495ecaeab08fec6dd82ff08e6c697bf970481d5d196eb07e795fbc3930382a5b59ae705e8b5c3cb8b0183c4fda2df04e985a7cf870494e1a6db04a9ad99d1850cf3de8aa5d903a9fcfdd5810bf4adeea9d501ab9cc5dcf909f5cdb6b1cd2beca9e0f508f69d9ab5c90d9bb5d2dff308b6c58cb7c70c9c85b6e3ef07b794f0bbc30bdcada8e5ed06f7bce2bdc10b9cd59ae7eb271aa4049002980302008902fdb5bfd8f557e2c390e901f0bd9990d105aeeaebd8c505bacd9b90890394fa9ec7fd04add4f4c7e5028881f7ffd903e798e1a3d301c1c5e4dbc702daa0badbaf34cdbe93a340afedcae703feddc092db0597b89692c302f1e599cab705badfa4b98f03958ca7f18304ade6fdf0eb02889481a8df0293f6b0e0a305d2a483a8970186fe8a97ff04c5abdcdff340c1f6f3ed03feefc9bbe10597ca9fbbc902f1f7a2f3bd02fdd9d2ab815886d5e2f501f0e1abe2dd05af8efeaad101aaa598becb04e8d2eb86bf1dacf1f6a703dbdac4be9b05baf1ade29503959eb19a8904f4b59abe832715c703ef029101c80302008903e8001d010100030303000500
      (by decide) ⟨20, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_41Block67 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_41Block66 (.cons rankNinePacked7V6component_41Block64 (.cons rankNinePacked7V6component_41Block61 (.cons rankNinePacked7V6component_41Block60 (.cons rankNinePacked7V6component_41Block59 (.nil))))))
      21 554 0x504bd010303bbf1e8cf02befcb8eb05c38acaf90311df9a69e8030300891a0008049a012a8008ac008206000603a2013dad04d200820303070004aca396b315d1dbef9f058bead4bf16b1a3adab06caf9d0d717f0b2a9c307aac18ee318cff9e7cf0b88a6c59f02e5adf7ef0be7ee83ab03c4f5b5fb0da6fcffc3058484b2930e86c4bdcf05e3cbf09f0eb6a89cd50693afcfa50f95efdae106f2f78db110d4fed6f908b28689c911b4c695850991cdc7d51592abcbc10cefb2fe9115f1f389cd0dcefabc9d17b18285e50f8e89b8b51890c9c3f10fedd0f6c109828182fd5f88b5cd09e1c8c18901becff3d90ba0d7bda102fddeeff10c809efbad03dda6adfd0fde84b1e907bb8be4b910bdcbeff5089ad3a2c511fcdaec8d09d9e29edd12dca2aa990ab9a9dce9138c86899f0ae98dbbef13ebcdc7ab0bc8d4f9fb15aadcc3c30d87e3f693168aa481cf0de7abb49f1fd891ef11c590eadb7f9fcffb12a4d8a8e702beaecc9313e3e7a4ff039df68a9f14c3aee38b03cdd9e9a514f392c29104ada1a7b115d2da809d05ecb0a3c91791e8fcb506cbf7e1d517f1b0bac106fbdbc0db18a19499c707dba2fee71980dbd7d3088b86dded19b0bfb6d908baeabcf34f01e5e20bb903020089030307000303070024dbfe931da2ab8f19c5c1cd03018af3118a03b60006300110dacaa70a8b84a3118280e1037fd40ec00303008901b9f8958d01d0b682e1059e9de3cb032af1c05f90030300892e002101010504010303030000000600
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_41_closed : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNinePacked7V6component_41Block67

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  change rawFangClosedBelow [(3,6,true),(7,1,false),(17,1,false),(31,1,false)] 39 5 (10^21)
  exact box_closedBelow_iff_raw.mp rankNinePacked7V6component_41_closed
