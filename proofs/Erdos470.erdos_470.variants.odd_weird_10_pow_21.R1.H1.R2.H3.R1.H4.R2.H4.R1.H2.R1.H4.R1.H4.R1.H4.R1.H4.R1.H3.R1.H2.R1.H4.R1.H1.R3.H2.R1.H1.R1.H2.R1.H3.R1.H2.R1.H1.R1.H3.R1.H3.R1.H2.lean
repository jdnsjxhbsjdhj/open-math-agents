import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
  private theorem rankNinePacked7V6component_30Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 734 0x303030302b296a50101999e0ba80e000805d4010dc196bd38dcf3c9199ba5e109babeed1f88adb30fa7c6bf2ae2bcd71b81d5e3079a979f32b5f4ab12f4a6c30393bfcf18e1ae950980c7a124bbbdb914dad6c52aa8c58b1ac7de973095ccdd134afe07f5030200890af5eed9d1b703d18f8d90db06c1b8a3efa310d6c1878ec70d8491a0ee9905dfb1d4adbd08cfdaeb8c8501aafb9ecba911a0d6afa7dd09fbf6e2e7810cec9ff9c5c905c7c0ad84ed01f590c6e4bf0c8a99aa83e30efac2c0e2ab07d5e2f4a1cf0483b38e81a10e98bbf1a0c50ac68c8b80971322f205b30302008901d0000803cc017ecdd5fd0182b1ce910189f9beb9018dddb6cd0d99e5b110fdddc518c5cded1ca9c68167f7978b6bdb8f9f73a2ffc77786f7db0189fad0bf018ddec8d301ef8efb05d3878f3aca99a73eae91bb45f681e349d9f9f75ccdd2db60b1caef67f9bb976bddb3ab23f3dab527d7d2c92f9fc2f13383bb8545f793e949db8bfd51a2fca55586f4b90d9d9bc3118193d718c983ff1cacfc9367facd9d6bdec5b123f4ecbb273df907990302008954a1bf83f702c99beabeb306b390c1b3ab08a88aecede711f0eec6929313e5e8f1cccf17cfddc8c1c719c4d7f3fc8304d6f2ce81a106cbecf9bbdd0ab5e1d0b0d50caadbfbeb9115f3bfd58fbd17e8ba80c9f91bd2aed7bef11dc7a982f9ad0cdc94ebfbf50ed18f97b6b112bb83eeaba914affe99e5e51df8e1f38a911feddc9ec4cd23d7d0f5b9c525cccba0f48110dee5faf99f12d3e0a6b3db16bdd4fda8d318b2cfa8e38f21fbb38287bb23f0adadc1f727daa284b6ef29cf9caff1ab14e1b789f6c916d6b1b5b1851ac0a68ca5fd1cb5a0b7e0b907c7bb91e5d709bcb5bda093209f958ed5b1271ce904f40302008903036e6c0082030303030403a7000920010301000d280107010103060200100101050e01040100050401030307000403040301c7919d010186b90af20303008900000019000b12010103008103030607000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 1382 0xa03e5012283a4e5d51ff283a7811bcfc0a9d919be9eeb8518b5ce8bdb16a4accd871281e9cfdf0ff0c8918b059aa0d7e70388ff999322a58aefab2093e9b0d71f8b98d1ad1cf9f792d918d7b495b116c692d6dd15bdc1f7b313aca0b8df12a3cfd9b5132fce069864000a0195015698c3018cd0af01a7eca5034abc07de030300890286d2cd928902f0f29ba4e504c5b1b7ca9d05afd185dcf905e4e0ece6a706cf80baf98308a3bfd79ebb098ddfa5b1970295b4e282e302ffd4b095bf04d493ccbaf705beb39acdd305f3c381d78106dde2cfe9dd08b2a1ec8f95099cc1baa1f109d1d1a1ab9f0abbf0efbdfb0af180d6c7a91327aa05d0018b000a03b4010e9facdde307d7b3accf0fb7d0dda708efd7ac9311e898dcaf0ba09fab9b1380bcdbf30cb8c3aadf0994c6d29502cccda1810aacead1d903e4f1a0c50cddb2d0e10695b99fcd0df5d6d0a507addd9f9113ef8acdf90da7919ce5179ebabd0ebfb59ca902c7e6b9c510effd9bb103e08ab9891288a19af50ee4a4c2ab089cab91970ffcc8c1ef09b4cf90db12ad90c0f70be5978fe313c5b4c0bb0cfdbb8fa709d9beb6dd0391c585c90af1e2b6a104a9e9858d0185ecacc30fae838eaf0c8a86b5e5270788ca1afd01c8000f05fd01050689010701d201c1cab3a360d7a6ea8f43f4d1abe735c3a6ccd35a93d886ef4be2ada7db2effd7e9b320cead8a9f4fd99ba5d541a7f0c6c124c59b88991693f0a9853ae4a1e3a12cb2f7848d0fd0a1c5e5019ef6e6d110faaedeb902c983ffa552adb5d6fd43fc8af7e968ccbcb2855a9b91d2f13db8bc94c92f8791b5b55e91ffd0eb4fe0d4f1d732fdffb3af24ccd4d49b499d868eb73aebdbafa31e8985f0fb0fd7db91e73ee2c9ad9d30b19ece8913cec98fe1059d9eb0cd34a88ccc8325f6e1ecef5581d088a5272cf8069001c7000a02cc0102fcb1bd04d1cac907fbfce109d195ed0abbe2b30c90fbbf0fbbadd71190c6e319bac49f1b8fddab1eba8fc3208fa8cf20f9f59522cf8ea125f9c0b927ced9c528b9a68b2a8ebf972af98bdd1346a607d5030200895be096eecf20b985dfa1eb1c879cb2a8a319eea7dbebbf0ef1e0abbbcb0cd8ebd4fee708a782a8859f068e8dd1c8bb15fce0b5e28913e3ebdfa5a50fb282b2abdd0d998ddbeef9029cc6abbf8503d1d582a11dc882c6f8d91baf8df0bbf51ec8c6d4d8fd1cafd1fe9c9917fde8d1a2d115e4f3fae5ed0ae8accab5f908cfb7f3f995049dcec6ffcd0284d9f0c2e911f3acd4dcb70fdab7fe9fd30ba8ced1a68b098fd9fae9a72089ace9a9b31df0b892eccf19becee5f38717a5da8fb6a3059e92d4dff103859dfea38d20c9cef099c51eb0da99dce10ca992df86af0a909e88c9cb19fef0ece39927258f05c902c2000a02eb0101e7aef1990cb2f7fd9d0cd9fa82a502b5b2fba90dcf8091bd03aab98ac103d1bb8fc90e9d849bcd13c2e8e1cf099ea1dad309c5a3dfdb1490ecebdf0abaa9eef315e2e7f73ce4ecff0b88adf9830d99bc9cbb02f4f595bf039bf79ac70de7c0a6cb0490fda9df0edcc6b5e30f83c8baeb04df81b3ef0a84e5f9f114d0af85f507a0f7fd0ad2ea84817ca787950bc7f093990beef298a101caab91a506f08fd7a711bbd8e3ab11e2dae8b307be93e1b70ce3f8a7b902bfb1a0bd07e595e6bf2706d5ed1adb01c50008019c010a019801060003030705000701940103030200060180010cb4c48f8d8d09d6f8aae7d9049be0e29cf101be94fdf7bd07a5f4d2a8e304c8a8ee83af0dba9cb2c0c70adcd0ce9b930bb5e0e5e88f08d89581c2db039cfdb8f7f33fb1d4d2bf06a791a983e503c9c5c4deb10cbbb9899bc909ddeda4f6950198c1ec9fbb0ce88195828704a2d5dcabad13289b05fa030200890303067d0005100103030003000504010303070300100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block2 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block0 (.nil))
      13 246 0x301000e28010a16010701f2010701c8010b01d8010801d0012684fba529afd9f524d9e3fb2884c2cb0ed7adc32283b5a70dac96992daee8c118d7c9b330d9c79138da9bdb0b40c007ab0302008908aab694ddfb07a5f3fbe78f059cefc9f9b70498adb182cb0ab0f8daef9509acb6c1f8a907a3b2908ad1069eeff793e50188a4fac1c903e2e1cadd0bb0b79cad850aabf583b699038ee7c0d2e3028aa5a7dbf701a0f5ee9f0cb2b7c9c7b30595aa86e3fd0490e7eded910aa9b397d9db131fa0058e0302008901ae000a1c010403040304050005040103030700040303030403060b00070e01010400810303070700140101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block3 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 630 0x4030403040006000804cd010501010301b3e7a6c52491b3b157d88589029af4c9f529d0b4ab01ececf99702a0b3caef0190ddd7db689587f702abb1cce30c85e6bb01cfa2aba702b0f0cddd01a19adac901d4e1aca1458bb98d01a6d9dbc31783e8af78d28ae51301afa50cb8030260000803bc0103036fccd3d905f2cadd63e7be9f0355e408d9030300890000030313e3e0810101d4990dd703030089030300002d000703c701cf8193a101caaebbfd01c1898db501bcb6b69101a59981dd01a0c6aab90197a0fbf10192cea4cd51c8ded54cf687b143d0d8e93efe81c527e0cd91238df5ed19e8c7a51595f08101caa6faaf01c5d4a38b01bcaef4c301b7dc9d9f01a0bee8eb019bec91c70192c6e2ff018df48bdb4ceec5e3489beebf3ef6bff73aa3e8d32386b49f1eb3dcfb158eaeb310bbd78f01c0f2c8cb01bc9ff1a701b2fac2df01aea7ebbb01978ab7870192b7dfe3018992b19b0184bfd9f743ba93ff3ee7bcdb35c28e9330efb6ef19d282bb14ffab970bd9fccf0787a5ab01bc98afd901b7c5d8b501aea0a9ed01a9cdd2c90192b09e95018dddc6f10184b898a97fe5c1853edffb8d3a8da3e930e7f5a12c959dfd14f7e9c910a592a506ffe3dd02ad8cb901b7be96e701b2ebbfc301a9c690fb01a4f3b9d7018dd685a3018983adff7fddffb77b8ba89302b09cb2c102abc9db9d02a2a4acd5029dd1d5b163edf3df5f9b9cbb0294aca6e94f46ee07f40302008903032ad6b4ff2081f1d5021a82cf369c0304008903820008480118ac86c909fdd5f3088ed7c314ce89e90404c5ea1883030400891a000604010700030303abaeff02c4cfd5020181e30bc3030400891600060a01010400810400130101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block4 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block3 (.nil))
      7 898 0x3030200056d019db0bff75181e59b028b96e7e301bee88d870198d0dfd94ca284fd0286b787c501ba88ace9018f919f9d42e2c4c101fcf7c78901b0c8ecad018ab1beff3e82e4a301f897e6eb01abe98c8f0185d1dee139a38485138bd6d71301c3f40ce65e00066a010768010301c9018b008269eddd9f76fafda3019195bdab019ea2ddaf01a4e9adb108bdb1b522d7f1bd2fe591c171a7b1d57eb4d1d90198cf91e101a5dcb1e502e9e5e70ff785eb2a91c5f3379ee5f73de5b5f94af2d5fd51b9a5ff135fef08f903025f000803b30103dda88b0101ed930e8a0303008903030000000014000603990137a2afeb01a4a3e3df23b3bbc70190b4efbb02d6c8e2ff68d786f302c2d9eedb54e892cf01dfafa9a702ccb0dd9b01cbc0b58302b8c1e8f701a3e2ccbb0290e480af018ff3d89701fcf58c8b02b3b5e68545c489f9029fc6f1e131d595d501f7e9899909f7ad8d01e3fa94f502d0fbc8e90180cfcfc101edd183b56ce0db9d01d9e28f914582f2d501b284a6c93193feb1019e95b2a575f6b2b901e2f7e6ad6287be9501cf88f2893aa9d5cd01a7ab89c126bae1a90193bc959d029e83abf53091cfe9028a94b7d11ca2dbc501e2b6cf8902cfb882fd01cec7dae502bbc98ed91796d8d30184988cc703a7e4af70a998a302b6bd8be748cbafdb02a2ce97c334dcbbb701bfa3d28f02aca5868301abb4ddeb0298b691df0183d6f5a301f0d8a9976fe880ff01dce9b4f30293aa8eed25b8b2e101ffbb9ac911c9bebd01d7ddb28102c4dee5f501c3eebddd02b0eff1d10cbdbbcb79beefbf02d3c1d7a765cffb9b019c90d595028992898902bfd2e3834f4f990891030202f7000636011aa2e8911ac0fef51ad08aa7031d8aa437e412000801fc010303138d84a90fe7e1ed0e9590cf030e9dc52782030316000569010336c2faed01da9bb6b904a1ccadd1019a9fe99d0481cec7837aa282cf03c1d2f9e73aa6b5b302c1dbdfaf03e5b49afb0281e0929303a5b8cddf01e1e2abc50385bae79101a1e6dea902c5bf99f50181e8f7db02a5c1b3a761eb918d1308bbd91e8c03020089000003838ea8e50292a894d130dbeca902eaefd89502b2bcce8b01c1d6b9f7038b8491cf029a9dfdbb01919998d720b384c301e9e0dc9b78fac88740c7bdfd02fadba9e901998f81c128a8edad039aefe3a302aa89cf8f01f1d6c5851306bf981aae030200894ddda3c78301059cecbd028bc20303008901dd000b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block5 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block4 (.nil))
      10 1269 0x30303030400066e010dc6c0d2f7189db6f09b0cc78dc6e3179e83e4870c87b480d916deaa9dfd0b8880f4c515def791e909899adc9d13e090f9c10889e7d08912e0ddedad07ca8e89ff12a184a7a306cadafdeb11a1d19b8f068b81b7e110e1f7d58505cba7f1d71334a006b564000701ba010701d7010bd2cdad05e282fd17fc97f3128bcdc309a2ddfb01f680ff15cca8c112d483a926aaaaeb0ce3b8f923b285d30b598b08b131000806d00107d4d0ba99f308dda2eacba745a0e48e8f01cdf394bfc307a6efe0a89d08afc290d9d117c08a9cb901a092bacded06cbaeacc4f107d480dcf6a509e5a5bdd98d44d186eac1069dcdd2d39b07a6a08384cf09b7c4e3e7b716f0acf8eb05efecf8e1c506f8bfa992f902a8958ddbd3132b9505eb030200897700061901078ab4c3f50107e0ef1bfe03030089040307000403070017000a05b801029fe9a901ac92ed029d8bcf0301cfc60cf6030300891600060195017feca563c5b70265c8098503040089000005dce891868f0bff97a9fad30b8dcce8a3db03f9d38dd89f2fd6a0b2c106d285b9a78505e0baf7d08d0c82ea90c4d1038bdbb2cba509ae8acbbfe908bcc089e8f101a8c6af9db50b94f2b5b7d70480f8daec9b038fae9995a309b1ddb289e705e7e0c4e4890c8a8fddd8cd08c092f0b2ef132fa106950187000705f801070485012bcfbfc501f2c1f91fecfae167c4b19508a7f1994fffa7cd6df9e0b5449ce2e96888be833eabc0b75ca5f99f32c8fbd344e0efd71b83f28b38feaaf30fa1ada76fc686ff45e989b363e3c29b3a86c4cf4c9eb8d322c1bb8740bbf3ef16def6a33acad1bd10edd3f12ee88cd9058b8f8d17a383915efab9c50bc0bead5397f4e105cf9bfb4da6d2af6ba18b9741c48dcb65afe8e53bd2eb995fbec6b32753f3089b01a1000602d80103030bc895999ccf1383e099e7eb338ffa9ea307eedafae9bf0bd0ebdd81cb138cb6ddcce73be6be839f07f7b1becebb1cb98a8fa48902aceeef8fa511a484f0a5dd18dfcff0f0f91cc1e0d3898502b5c5b2f4a111acdbb48ad918e8a6b4d5f51cd38ddad2fd02c6f2babe9911be88bbd4d118f9d3bc9fed1cdbe49eb7f902cfc8fea39511c6deffb9cd1982aa8084e90bfc9caffab713b7e7b0c5d3679790fc8b08a2e291c7a70c84f2f3dfb313c0bdf4aacf6fedd4e18708abb8d5aca31ced91a681f102e0f685ed8d11d88c8783c51993d787cee10c8dc9b7c4af13c994b88fcb06c386e8859927278505cd030200890ab8c6d7b766f4fedb09f0decda31f8cf4c702c1c7a8990786bc8fbd01f9df9e8506bed485a96a8f89dd05af83f18122a6ffc904e79be6ed0789d69abf0bcecb81e306c1ee90ab0b86e2f7cf0da99daba103d7cbd2c505fa868697131ee7b438aa0302008902d6000601f80103030303018c77008202ffe788df02d3f5c2e301fc92b6eb01d0a0f0ef04fff9ddf104d48897f503fca58bfd03d0b3c68101f4fbe89501c98aa29971a796a145b5d0a503f58ebda703c99cf7ab02f1b9ebb302c5c8a5b705f5a192b905c9afccbd01ede599bf130f89e027b3030200890000000001b0f3a7f49d0382ce8ecaa902f8b9bf86c1019cca88eccd2ed2addfd30280ad94b5df01f698c4f1f71aa98ed88301d7dad6a6bf03a9b5bcfccb039fa0edb8e301c3b1b79eef55b9dc91f502a794c2e881029cfff3a4994190bd8aa50380e2feedab01a4f3c8d3b736fbedc6bd130782801af0030200890303070003030701f2000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block6 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block5 (.nil))
      13 787 0x3030403070004070005060105068801081701c70100061701c6010008170107049b0183010005080102820200061b0104030803000905d60101b10203000501e401b0040200000303030309000601d20118a7d9a5db39d591e8a728efc2a1bf4a9cfae48b49ff94998717ec8c8fd31e000504f20128b3f58bb70faab186dd30d7e9c9a91ff29a82c1419fd2c58d4181ebfa890eeee3f0d551c9d4f5ed1fb6ccecb950f0a194e11edd998bad0df7c9c4c52fa58287912f879bbc8d50b4d3fed93fcf84b7f10dbbfcaebd47f2f8f5e315dff0ecaf04faa1a5c726a7d9e8932689f39d8f47b7abdfdb36d1dc98f304bed48fbf3ef5d0d6e50ce2c8cdb14fbdb9d2c91daab1c99504a0edc4bb25cea687870cc4e282ad273e8906ff01a5000a029701030301d0fb8101d3c5a501d3fcab01d4eab701d5a1bd05618c08e003030089000004eee1d3cee717b087b790e3089aaaced4db4fbc9ab6d70ef1bcc4e0c307a6ce90c2bf129d85bfe6b70ad2978bc8b313f2e9fda9b10ca7fbc98bad179eb2f8afa50fd3c4c491a103e9b0d6db8d16aad6ba9d890794f9d1e18119d69fb5a2fd17eee6b8fec510a3f884e0c1018e9b9ca4b913cfc0ffe6b507e5ad92b0a11abede929d0b90f68db69503c687d998910ce6dacaf98f059bec96db8b1092a3c5ff8308c7b591e0ff16e9b5bc8aeb0f9ec787ece708ea9fb0df12ca9082f2db01decedcf3d9149ff4c0b5d5058a97d7f9cd17cbbdbbbbc906dffc95bcc719a1a1f8fec308b5e0d2ffc12733a306ae030200890291000601d40102cfbdaac10a8b8ae1e5049295bdad0bcde2f4d10797c5e3850ed3939aa908da9df5f11095ebad9513f3d288e706bf8fad8b469a88d30881e7bff703cbcaaeab0b8797e5cf058ea2c1970cc9eff8bb0cdbdb9fb31497a8d6d70e9eb3b29f69f0d6c311a3e3d7f703efa0fc9b12e6bbeae305b1f98f87098fdfead910cbada1fd0ad2b7fdc5128e85b4e90dd7e8a39d23a5c7c10f9ac0b68901e5fddaad05c3e4b5ff0cffb1eda30786bcc8eb0ec28a808f129ff0dbe104ebae808508c994dbd727099bb11ec0030200890303070003030701d100120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block7 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 1053 0x401000507f10101bec382f30ecf84a702a1e1958f71ed96c319f3979d01a3bc9fd17d91a9b90286dab1ed0a90c6f10193d9cfa56daed98d01f6f7e1c1019efde29b02a8c6eacf02829bf4b752a7f5eb02b3eafdc50183f6fef92bfcffd31301bdda0cf85d000601b0010705d20183f1f0df3aa7e4bb2ef4caf36d8bbdcf0cdafe9b4af1f0f73fbed7af7dd5ca8b58f0c3f90fa6b7d503f39e8d428a90e969bad0b51ff0c49114bdaac952d49da502edeaad4184dd8935d1c3c173e8b69d13b7f6e951cee9c5469bcffd0184b2c2d95fcdbcc71683b0a30ad096db48e789b77097c98326cdbcdf1b9aa39759b195f334cc8fe172e382bd67afe8f51de5dcd10180e1d5bf3797c99b12b2c389275cea098601a30007039701030bf68fd70101e5d20e9e030300890303110008059a01040301a0d8deb7029596a1bb01aadeea83029f9cad8701beeb819b02b3a8c49f01c8f18ce702bdaecfeb01fb8fc6e31c9acca7028595d2af26a0d7f30299a1e9c73aacef8b02a3a7f59344b2fad702a8aafaf949b680bd02b2b186c553bc8c8902c6bd9ddd67c8a3a102d0c3a9a971ceaeed2fafa5e501a3ece8e939b5b1b101adf2f4b54dc1c8c901c1ff8bcd57c7d49501cc85979901e49cf6bd05a7fc8101eea382890fae87cd0282af99a123ba9ee5028cb5a4ed2dc0aab102bed3dee95fdee4ad02c8d9eab569e4eff909b3c48d7df1879113b9cfd90187f792dd18bcd5bf018cfa98c322c2e18b019780a48f36cef8a301ab8cbba740d583ef01b592c6f372f3bdeb01e7b180ef7cf9c9b701f1b78cbb019185e0cf0285c3a3d3019b8bec9b028fc9af9f01a08ef2810294ccb58501aa94fdcd029ed2c0d101bea194e502b2ded7e901c8a7a0b102bce4e3b501cdaaa69702c1e7e99b01d7b0b1e302cbedf4e701dcb3b7c902d0f0facd01e1b6bdaf4f4cd8089d02f7000602970103cfaf85c1c107e5e2fb8ebd01c6e4f0b50497fadabdb106a394d5a3ef02b186ca94eb02d5acb4d2e306ebe0aa9fdf03c29df48ccb07d8d1e9d9c707fcf7d497bf048ae9c988bb069683c3eef902a3f5b8dff502c89ba39ded06decf98eae961a792f5a704f7db88c2a30782f583a8e11331af06cd0302008928e0c7a91e8593e3021c94af38b403040089018b000701c801847900820f99c7ad1892c88110a3abab030de3eb27ba16000601bb0102d2fac6d702b2e9b0fb01f2c785c301d2b5efe703e7f194f903c7dfff9d0387bdd3e502e7acbe8901c6d6d1bd01a6c5bbe166a390a94691facd02dbcd9fdf02bbbc8a8301fb99decb01db88c8ef03f0c3ee8103d0b2d8a5019ae69db71308efcf1fd40302008967000a5f0114bad78f12f2dcfd0fe2e8d90e9aeec70404f5d318ff030400891a00060401070003030303040303030a000a1e0100000000030301a5d49d010182980be6030300891400060d01010400810303070700120101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block8 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block7 (.nil))
      7 908 0x403030304030283b9aaf13a89f5ad029aa598a550f5e2e10188fccbbf01f98a9cfb019fe8b8f3028ff68aaf01cdc093db0490de9701e4ac818f1afccbcb5383b4a901c39185e569efa1dd01d9fcf399029283dbf748d4a6b30180db8f911301d4810da864000804e601050585010301fe0196008274ac8ba90167e009a810000805f5011bc88bef7ba9b303a2a4bb04b5e1ff04ffc0e10692fea508b9f9ad09cdb6f10faeeac510c2a88912e9a39113fce0d514c6bfb715d9fcfb1880f8831994b5c719de94a91af1d1ed1bbbb0cf1342e607bc0302008912e0a4bd010280d20ed25e0005270103010009058f0180b2e9018ca7ad01aae6a301e7e48f0286a3850555da08bb0303008903dca9d6eccb72c1b99b9f02ef8a93c8c705a1f5f79b06a0c6fcdec503b6dedf8d9905b3a7b9bac102c9bf9be99503d8e8b2f2b96f8095a18d02ebc8efceb501e0d1fd89069d85d8e4b303b39dbb938705afe695c0af02c5fdf7ef83019189e986ad05f7bae1858104c2c6d29cab13379706e503020089029eb8a0b3a5088392b6819108eba79380e903eee1dab2d501b0befe8bcb07959993d9b707fdadf0d98f0380e8b88afb0ab5ec87d89705b9a6cf8a8306a1bbac89db01a4f5f3bbc709c7f2e5b0bd04cbadace2a905b3c289e28136fcd193ed08d9f9c388e303ddb48abacf019f91ae93c513278d05db030200890f8deafce70aa3f1b6e34ffeaadb23f49384d70be2b3a6c306f8b9e0bf25b2d4f4b720c8dbaeb31e93decbb119a9e585ad0fd5f1f9a50aebf8b3a11ae8a6f58d15feadaf890caabaa38107c0c0dcfd1491b7c8c50fa7be82c105d3caf6b969d1b0b510e5fff2a10bfc86ac9d02a893a09525cca7fa912397ab978f1eadb1d18b14d9bec5830fefc4feff1febf3c0eb1b81f9fae711ae86eedf0cc48da8db0a8f90c5d905a596ffd523dfb293cd1ef5b8cdc91cc0bbeac717d6c2a4c315a1c5c1c1271fbc9c3a83030203d6000801ac01030301997e008215addcef109aa68b0dd0cad9030fb3a128cb1900061301030303d2a7dbdd0109f59520c90d00067601019491afd375ccca8738c2feef19fe99a30adbe6bd02f78ea0f102ba84d5d9029bbff08d0182e7f49164a38ec52799c3ad08d4dde10384a9cafb02e5e4e5af02a8db9a97028a96b4cb01faf481e501dcaf9c9901cd8ce9b3130783c01bb50302008901b7c6f4a8850105d3e98f0296a5030300890000007700071401040304030405000504010303070300060101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block9 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block8 (.nil))
      10 1270 0x40303030400066e011cc4a8f0f11e98cbc0ed02fa89b4a504ceac84a114dc8182bf16b0a3d2bb19d8e8f2b31bad8bc2af058bb1a5db06dfd3f5d70a889995cf0bdcbbe5cb1bea90e3e91dbeb3b3e5029ff1a79d03f493f7991481e8f5b715d68bc5b3079cd997911338c606d764000a01a001040301caedff02b8cedb02caf49502efbf890381e4c30560b508dc03030089000007f6cfb7869504a0b0bba4c106ba8ce9d59902e3ededf3c578deb082db06e8d9da95870982b688c5df05ac978ce48b0689b0ede3e702b391f2829304cceea0b2eb76cfa4d19708d1da8cd4ad04fbbb90f2d9079597bfa3b103bef8c3c1dd01d3e985d0f307c3e4afe39f05d8d4f1f2b5132edb068903020089019a000670010781db8ce301ae94bbd706c9928bbf75cbbab3029caaeead04e9e9d6a101e3e1ed8904b1a0d4fd72cfeac103c08ed2b53a86e99d0387c5d19104aea5858b06fbe3ecff03f5dc83e706c39aebdb07e9fa9fd50296b3cec903bd9382c31308b2bd1d8f0302008904030700040307006e000b058101b5b18b028f8bd90201e0cd0db80304008911000804e70102a80198008263c88db37fe396e71bbae68f37d5efc345e3b49d61febdd1019ab4d0b919f196ad0a9a81f126b58ba55eeb9e8d7b86a7c1018993ec9b08d0b28f4186c4f75da1ceab6baf93850187ca9cb90195d7e193136df409b35b000803fe01018becc59d9904f1d4e0e3b507ec93b7ed03edd4aefe8905e0c8bce19709c6b0d8a7b304dcc88afbeb08c2b0a6c28702d4c7a7b19306baafc2f7af01d0c6f5cbe705b6af91928307a9a39ef5910b8f8bbabbad06a5a2ed8fe50a8b8b88d6810bfdff96b98f03aeaeadc7ab05a1a2bbaab913339206b576000704f0010702fe0102b7fbbf029ec2d101ebd0f501d29887045ae608c603040089000003031086f8c2c2d9118cdbdae6dd1398a28baee5149e85a3d2e919baf59d86fd1ac0d8b5ab811ccc9ee5f3891dd281fe978d1e94f3caa98f158897c19302a0cec8899b03a6b1e0ad9f08c3a1d9e1b309c984f285b70bd4cba2cdbf0cdaaebaf1c31bab9b8ee9fb1cb0fea78dff1ebcc4d7d6873cd9a4ee8b05d9c99ea29f06dfacb6c6a308eaf2e78eab09f0d5ffb2af0ab3c7cbc4b10bb9aae3e8b50dc4f194b0bd0ecad4acd4c113e7c4a688d514eda7beacd916f8edeef4e117fed18798e518c1c2d3aae719c7a5ebceeb1bd2ec9c96f31cd8cfb4baf71d9bc180ccf91ea1a498f0fd1ee495e582ff272aa005ea030200893bb2a7b10596c9b4ed01bebce7e50699d3f5a102808287ff06db9995bb03838cc8b307dea3d5ef0589a1c99b09e4b8d6d7068cac89cf0ae7c3978b06cdf1a9e90ba988b7a507d0fbea9d0cac92f7d90892c18ab70cedd897f308d486aad11321abc23acc0302008902f6000601f7010303030301a57e008203c9cde1c96dfbdea501fdf58bdd05e9c0bcb904bbd7bae701e085b7c302effee4fb14ace1d7069feaeda303c498e9ff04d49297b701f8c094934ad792c104b6a2c39d05c69bf0d502eac9edb101bce0ebdf05a8ac9cbb03fac39ae91310a8ae28ff03020089000000004fd0f68adb02a0f6a390ef0295f6e0ad9739d1f0c3ab01a2a4c786b502f3c9f48cc902e8cab1a8f1018ca5c1bf8502c7cbe8fde96ba6f993fd60a7b6b0a502b1cce3b6b9039a9fb9f9c301bdfaca8fd701b2fb87abff0384a0b4b2933fa8ee859d0290ce9b8bb102f9a0f1cebb1307cbe71bfb030200890303070003030701f1000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block10 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 1461 0x2000c1e010cad04069d0201000303069604030e000632010403080300071e0105b10200061e01008003030505000504010403080004000907c001b30401000005000501010338b389a5019e869ed901a3f0f9c14488bef501b5b189f955c8cfad5bb3aa9501c186bfc9019192a2a331a9e7d73794c2bf019ce7d7f348d4d2f701aea7e8ab01b492c39354aa88c77d95849f1dacc9d32397a4bb0188eab9ef34d7b4f3019aaacaa701a095a58f40aceac310b8cd9d768be2d17bf6bdb91c8e82ed018db6cdf12dce93a533b8ee8d01998c83c16997e69b09afabcf0f9a86b774ed9beb44f8fec501aacc93f97ad7f6d3270285df0f9901b1001002bb013f9388bd53bde3d15dd3919b03018fa70ad1030314000807b10107a8fe870ea3faeb06edb4b30de8b19706cfcfc90dcaccad069485f50d8f82d9059cf2cd0c97efb104e1a8f90bdca5dd04c3c48f0bbec0f30487fabb0b82f79f03ea95d10ae592b503ccb0e7135ca108c451000601be0111e2b8d10aa8e18d0f94fa8507dba2c10dee9adf06b4c39b0ba0dc9303e784cf0685defb12abcfb703b8a0af0fde90eb0291c1890eb7b1c513a3cabd0be9f2f911fceb970ac393d310d68bf11355a008990302008908ac88b1ff0992cc87830adfd3b18b0bc697868f05e3cab0d106ca8e85d5089795afdd08fdd984e152ceadf501b99282f9038699ad8103ecdd82850ab5edacc70b9cb181cb3ddbabd301a49f80d707edafab9908d3f3809d02f1a6aadf1334cfac48f301b8000602fc010803bb0103036d9e92a501c7a189f10184bcb58901debfacd501b2f8fad11691ae9d01ca979db52dafd18147c487a901a1c6fef55ee2aa8d01b8e5a1d9018d9eefd501e7a1e7a101a4bd92b907d5c68534d781eb018ed9f9b74bf5a4cf01a5f89c9b7ab1ea9701d4b4e1e30191d08cfb01ebd384c70efcf6ef68ffeebb269b99d301809e919f54d7df9b01aedad6e76bf681ff01c5f8f9cb01bab3a4f71dcbd8c301d1d1c7db34e9fba709a3c9a363a6c0ef20c1ec877ac4e3d30194d999fb01eedc91c701abf7bcdf0f8ff0ab01dab482a73dccb5f301f1d2a58b54ead8d70181ec94bd01dbef8c8901998ab7a101f38daeed01c7c6fce92adfb0b501dee59fcd41fdd3995c9289c101b695818d73b0aca501cdb3a3f101a1ecf1ed0585a5b901b98b94d11ca3c89d49a5848301a3a7fbcf60c3a6e701bac69eb3018effecaf01e982e3fb01a69e8f9309b6c2df36b7fec50190baf6914dd6a1a901a7d998f501d4dad4db37f388a764f4c48d4f76b009d502ee0008029c014895a350fde1024c9c07e0030400891dda96b113e49a9527c0d6870346b707ba0303008908d8bf949f03dce49afb019ef6dea9032bbbfe42a10303008900003f000701d901c8019a0082030304f9d0a3a70b86f387a307eae4af9b0df88793970dcd8cc78304a3db8aff0187ccb2f70794ef96f30a9bc0c8f1728f8ced0d8cd4d4e503e3a398e103b8a8cccd09c5cbb0c906a9bcd8c10cb6dfbcbd05a8ccf4850bb5efd8810899e0fff90ea783e3f50dfc8997e104d2d7dbdd01b6c983d507c3ebe7d10acabd99cf01a18bddcb0dbbd1a5c304929fe9bf03e7a59dab09f4c881a706d8b9a99f0ce5dc8d9b35d99f9906c2fc839503a6edab8d09b4908f890cbae1c1870391b08583069881b7812715a2e62eac01ce000801ee01030302cb9b9b8539ee9df102ed88a3c95bdba6b501a8c1e7eb02c28eead701caaef0af02e3fbf39b028e8981b703a7d684a302aff689fb1ec98ce76bafce9d0284fcd189018d9cd6e102a6e9d9cd02f3d09b8362a39def01af89dfa5130dd9842598620006018401019ee7a1e3010cd3f223e00303008901c3c8b6b5ed01df909985b91fb59aa4d13afcfcf49d48e0ee9c8364a8d0ebcf019bb8968ae701b6fff8dab349fca1e8af65c484b7fb019cd3c9d79301b89baca6df01c5ff9dcec501e1c7809e9121ec81bda93db3e48cf54b97d5b4db66dfb884a774c3a9ac8d1307e7e3d502bde2030200890182000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block11 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block9 (.nil))
      13 742 0x3030403070004030709000b4601053a01eb0401030005170107320102df0203000501d701de0100061b0104030803000905b00101d7020005080101d604020000030303030a000601aa016dd3faed65b088e154e8a4c94cc4b2bd2390f8811aed85f50aa5a1dd0281afd140d69dbb38b2abaf27eac7971fc6d58b7be0e8af73bcf6a362f5928b5ad19fff6ca8b0b76484beab53bcda934b98e88721e5adcb19c1bbbf08f9d7a755e59b3faad3853786e0f926befce11e9b8ad57ab59df97291abed61c9c7d559a5d5c912acf5d30a8983c77f8eed8f76eafb832ff29b8d27cea98166a396eb27439607a301a0000a02970103030289bbf7029b83d302dfe3bd5eabf101a38bdb05698a098d0303008900000be690f6ad810caff5a3d0a50dc3bdfe96ed0e8da2abba9110fe988deac511c7fcbb8de912dbc595d4b113a5a9c2f7d507c1b2aecba7088b96dbeecb099edfb6b59309e8c3e3d8b70cd9b9c688eb0da39df3ac8f0eb6e6cdf2d70f80cafb95fb1789c7f583f317d3aca2a79755a2a6f1df019f86d49583048ffcb6c5b704d9e0e3e8db05eda9beafa306b78debd2c712e4e9ada29913aecddac5bd14c296b58c85158bfae2afa917fcf0c4dfdd35829c878101c8caf6cdc90292afa3f0ed0ec08ae5c0bf0f89ef92e3e3109db7edaaab10e79c9acdcf0583a586a1a105cd89b3c4c511fae4f594972737bf06ce030200890291000601d60110a3bb9e9701bda0b3d30dd18b84cb13db80ad8708acaad1b30eb69ff9ef05d9fab7e70be3efe0a304b0e2ab810abad7d3bd01deb291b507e8a7b9f111a9e1f19d02c3c786d90ed7b1d7d114e1a7808d01bbc0d7d507c5b6809113d9a0d18904f385e6c50eb4c09df114beb5c6ad0be29084a511ec85ace10ab8f7f7bf10c2ed9ffb07e6c7ddf30df0bd86af02c1e7aadb08cbdcd39714dfc7a48f05f9acb9cb13b6af97a904d094ace510e3fefddd01fde493990fbae6f0f754cc86b30e91cee4912709fca91fde030200890303070003030701d300120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block12 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1022 0x510011307e0013eabc88a892feac3d28d12e8bae29504a7b6aa990586b0afed3fe9bc95b122e7b3a5b914a6aeedbd31d7f4e09f2396f0a8a30694e7b8ab40f7f39def41d6eda3c33395e8ebc71693dffbcf07d2dbc3d318b0ce8ccb09efc9d4cf3691d1829727d0ccca9b28afc6cfef19eec297f34690c9c5bb37cfc58dbf0bdcfae2e146c086c8a529bdfdd8ad1afcf9a0b11bdbf3a6850d9aeeee8939bcf69bd12afbf1e3d548adb7d6b739ecb39ebb1ceaaaaec30ea9a5f6c72bdaebe9a91d99e7b1ad3acbada48f273f9707bb0302008901cc0008068e01018e7d008201f4d0c904bdbba509cf90dd0c97fbb91fe8cfe722b1bac302ead1fb05b3bcd7129fd2a314e8bcff19fa92b71cc2fd930bbb93c10e83fe9d1395d3d515debeb104d6d4df079fbfbb1af093e9134eec08ab560006059e010dec84f0a18d13b3a8c9ffe107cecaf4a1890d95eecdffdd1286fc85bd815afad5ffd50be9c289bcfd11b0e5e39bd11494b7d08afb02e8b6a0cdcf0df6fdd48af713bea1ade9cb01bc89dc8aef0783adb5e9c31291f4e9a6eb65f3b9e9bf09f1f886c2d70fb99be0a1ab03d4be8ac2d3099be1e4a1a70e8cef9bdecb13d492f5bd9f07efb59fdec70db6d8f9bd9b109aaae6acc515e1cec08b9909fcf0eaacc10fc494c48b9514b5a1fbc8b90389a0cc8b8d0e97e7ffc8b513df8bd9a78916c2ddc696b30596dc96d98710a5a3ca96af15ecc7a3f58301dcf487c8ad07a497e1a7810a87e9ce96ab27349906e40302008901f10006220104b2b2b38b01f183a89750abe2dd0309b0c020c7030300890303061b000b039d0146d69bcd51eafd896894c08173a9a1bd01ab9188e901b6a5eaa501cccfad9d01d7e48ed902f486e3a102ff9bc4dd0395c587d503a0d9e99103d8c1d0bd03e3d6b1f903f9fff4f1048594d6ad01fe95a9b30289aa8aef029fd3cde702aae8afa302e2d096cf02ede4f88b03848ebb83038fa39cbf12b2b5d71dc7979333f0da8b3f85bbc776eda2f301828284af0198abc7a701a3c0a8e3548089cf5f94eb8b75beae830180d38fbf01b8baf6eb01c3cfd8a701d9f99b9f01e58dfcdb0381b0d1a3038cc5b2df03a2eef5d703ae83d79303e5ebbebf03f1809ffb0487a9e2f30492bec4af028bbf97b50296d3f8f102acfdbbe902b8929da502effa84d102fb8ee68d0391b8a985039ccd8ac11fdca3d92af18595419ac88d4cafa9c901849790f5018fabf2b101a5d5b5a901b0ea96e503c2fea59b03ce9386d703e4bcc9cf03efd1ab8b0ea5d78719bab8c32fe3fbbb3af8dcf702cd8cebad02d8a1cce902eecb8fe102f9dff19d72e0c4a37df5a5df039089b4954f0587b119ac0302008900038000070401070003030400081001080a01030303030605000511010103008103030700010500810c00190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block13 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block12 (.nil))
      11 1050 0x3030303000c24010a04d701b2018500820500083801040100091a010403070300061a010c02cf010702c5010501000702b7010401000502b801070000000987b8c906aca9a5768add14f29fb913c4d7e710e9c8c30bb3a9fb08d89ad711e7f2a30f8ce2ff09d6c4b706fbb59305cdedc102f2de9d1493e3d511b8d4b1108b8cdf0daffdbb0c82b5e9133de6078654000a05bb0108c5ccb7a303bae9fc8f06cee296e701c3ffdbd302e18dd5ef0affe8abdb6aa3b5b30988fe8b9f06c3ccedd501b8eab2c104cce2cd990cebbda3855f8e8ca108fde8e28d0c91e0fce50786fec1d102bfcddab90adea8b0a548e3b9fd08e7be8fe90a84cc8a8504f9e9cef1088de1e9c90382ffaeb53dce90eb08dca8e6d70bf0a181af06e5bec69b0882ccc0b702f7ea85a3068be29ffb0180ffe4e70be58bd89d06daa99d8909eea1b7e104e3befccd029e8ddf830abce8b4ef07f7b797a5270b8db021e801c5000d01e2010501e001030302000601d60117cbfdb4e333d8ceafcf26cdb2b3a742da83ae9344d09cb0af1bb8afb99b0ead93bcf32ab9e4b7df15ededfc9531fabef78124efa2fad940fbf3f5c542f28cf7e119daa080cd0ccf8484a528dbd4ff9112b1cf8af92ebea085e521b38489bd3dbfd584a93fb5ee86c5169e818fb10992e59389259fb68df510d3bfd2ab2ce090cd971fd4f4d0ef3be1c5cbdb3dd7decdf714bff1d6e307b4d5dabb23c1a6d5a70ef5b099dd2b828194c91df6e598a13a83b6938d25b7bfd7c341c490d2af2cf89a96e52746ce07d701c8000e03d8010303019e01810082030303030400000002cce3de888f08f099d9f1ab15b785d1c3e3068788a1dcff0fe4e2e19b8b34e5b1b4a70cfbd1a986df139f87a4effb5daef794c90780e4f2fde513c7d0ead09d0497d3bae9b90df5adfaa7c51498e3f690e10b8c9cc2939911afd2bdfcb512d1f8d4fdbd03a1fba596d90fe8e79ce99138e9ed82ad0a96c4acc0b910b9faa8a9d507adb2f4ac8d0dd0e8f095a910e2c3ee89f701b2c6bea3930df9b2b5f5cb149ce8b1dee708a78fc5ccf30ecac5c1b68f05bdfe8db8c70be1b489a1e30ef38f8796b11596c582ffcd0c89fdcf828512adb3caeba115bf8ec8dfef068f9198f98b09a0ec96edd9273aaa06fd030200890280000601d20105f5e19cd90495c9f5dd559ba7e50c9ec191e903bdcccefd01ddb5a8810bc6c3eb8909e6acc48d02a1c2a88f41ab81930aaab9c49b08caa29d9f0d92eaebb30bb2d3c4b707f2a4f6bf06928dcfc308a2c1cffb06c2aaa8ff0381fbdb8701a1e4b48b05eaad829f048a95dba349e78dab0c938cf7af04cea2dbb102ee8bb4b50cd799f7bd0af782d0c102968e8dd535f6e6d90a9f85a9e108beee82e57a83e6e70cc3a9d0eb0982fb82f307a2e3dbf70d87b6d0f90ba79fa9fd03e2b58dff270abdd621be030200890303060003030601cf000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block14 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 531 0x679010403080300072c010a380132f50419bb050005380119ba02000638010080030300094d01070a01fd0401000000000700051e010739011eff040fc302010003030fbf04030e000c2f0107a7020005080107a60402000003030403080b000803b8010501c30102db040104000601bb010803a20102fc93bb30cd83c736cbdcbf0ef9c5ab48c7e7a720f5d09326f4a98b54c59997168ac9fd43dbba8949da93812287fbed06b396c9348486d53a82dfcd12b0c8b93ca7b78114d59fed1ad3f8e548a4e8f12cd083cd04fdecb90afcc5b138cdb5bd4fb5edc327e3d6af2de2afa7069098933fdeba8f188ca2fb1e8afbf34bdbebff0da19ce53af28cf140f0e5e9199eced5308786db08b4efc71f9da7cd2761c408e201a1000e01f101050101030400000046fa8350ca810250c907fc0304008914000601d2010be28aed81019bfc82a506e2d8ceed09c686f5910a8db1a3c50cf0dfc9e9058dff85b107f1adabd502cea5f6a705b1d49ccb0af8b0e99332a1feb779ccaceb03dcfad38f09a3d79fd70c8785c5fb0af9d6aaf333c7c09705faa48cdf08ddd2b38309a4fce1b70c88ab87db04a5cac3a30788f8e9c701e5f1b49904c99fdabd0a8ffca7850cf3aacda91197eadd02f4c6918108bba2ddc90b9ed183ed05fbc9cebf08def7f4e37c97b0ab03dfc5d6cf0be5fbb2a1019fecc7c509a6a2a397270ebd98269e030200890303060003030601cf00120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block15 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 706 0x4030805000702920100800303000b380108ad020005120108ac040200000600060801950202000501eb01b494045a9d02010003035a8a04040e00051301030802000901ca01049d0200050801049c04020000030303030a000801b10112b396ad2ff6a1a115d9afe9339cbadd1ca5e2e139e8edd51fcbfc9d3d8f8791219f88fb3ee293ef24c5a2b74288adab2b91d5af48d4e0a32eb7eeeb4bfaf9df3ef6ee970796f1eb429d87d30abd8ba748e9bacb1189be9f4c8fd48714afd7db4de2e0e51682e4b95188faa119a8fdf502b2a5f91ff5b0ed05d8bfb5239bcaa907abcc9324eed7870ad1e5cf2894f0c30ca4f2ad29e7fda10df7ff8b2763d1099001a1001003be01030301e00199008203030303040000000aa8a1b3c109dcc5f6e508c58efdad07f9b3c0d104feea918504b38ed4a9039bd7daf102cffc9e950fd3cbd0e70f87f0948b0df0b99ad30da4ddddf70aaa94aeab09deb8f1cf08c781f89707fba6bbbb1aaaa08bb319dec4ced718c78dd59f17fbb298c31580e8e8f714b58dac9b139dd6b2e312d1faf6870582d086d904b6f4c9fd039fbdd0c502d3e293e91aac93869d19e0b7c9c118c980d08917fda593ad0aadfaa3ff09e29ee7a308cae7edeb07ff8cb18f1582dbe3e114b780a78506e7d5b7d727579908a501d8000e01d6010adcf0ffd70ab8f69c9309f180d58b09cd85f1c708999ffff307f5a59caf07adafd5a70789b4f1e322d8f7c10da89ba4fd0ce0a5ddf50cbcaafab10b88c588dd0ae4caa5990a9cd4de9109f8d9facd0681a3899505dda8a5d10595b2dec904f1b7fb8503bdd289b10399d7a5ed02d1e1dee502ade6fba108f0c891ff08cccdaebb0884d7e7b307e0dd83ef06acf7929b0688fcaed705c186e7cf059d8c848b0bdfed9ae90bbbf2b7a50af3fcf09d0ad0828cd903e9a692b703c5abaef30a888cc5d1270fd5c027e3030200890303060003030601d300120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block16 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block6 (.cons rankNinePacked7V6component_30Block2 (.cons rankNinePacked7V6component_30Block1 (.cons rankNinePacked7V6component_30Block11 (.cons rankNinePacked7V6component_30Block10 (.nil))))))
      17 135 0x3030403080004030800000b000762010801000722010ed10407a9020100030307a80403000003030080030303030019000a1601c30401000400050401030308030009140103ab040104000b01010732010600040306000600050101030602000d1601716a0082030303030700000004030e00060c010303040307000303060900180101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 1275 0x1b6e5f2cbb701acca8bcff3019892bdd8eb018df6d6dda75aebd3f3d350cfecf88f3c989f818731fcb885c32ceec4c7e122d2ddcc9d0e9b8fd59503ffa8d9d101b599af8dfd01aafdc892b90196c5fa9bb1018caa939fed01e1c9fafcb501d7ae9480f101c2f6c689e901b8dadf8ea50185cfdca4d17bb3f5a98d66fca7b2855ce0c0b6c157d2ccf8df4db6e5fd9b38ff9886932ee3b18acf01dffdb7befb01d5e1d0c3b701c1aa82ccaf01b78e9bd0eb01b280a8938901a7e4c197c50193acf3a0bd0189918ca4f901848398e79779e7b1ebd374d9beadf127248d05fe01de000507db018381d8f902cfa0ca8501cecaf0ed039ae9e1f902e5dda0d518e8d6b103b1a6b8c964b1eea5029280f4dd03de9fe5e902ddca8cd110d5c2ad03f4dcbcb901a7e7f295279298fd01f3b18a894cf6e4f7029995d6830198bffceb02e4deedf702afd2acd303fbf19ddf02fb9bc4c72ea6faa301dbf680db03a894f1e702a7bf98cf03f3de89db03bed1c8b771dcfe93048a9ae0ab01bda6968703f9f4b8a301acffedff2caa94e701f8c985f301c3bcc4cf038fdbb5db028f85dcc303dba4cdcf6fe098d702bbff89e301bba9b0cb0387c8a1d702d2bbe0b305c7968f039e84f8a75190ae8303c3e9c4a176f4f9fd048fb2dc9501c2be91f1018db1d0cd02d9d0c1d901d8fae8c103a599d9cd39d5a4d50285f495e101859ebcc902d1bdadd5029cb0ecb103e8cfddbd02e7fa84a51b85ba81038dded09f40ea85fb03d9a7e893018cb39def57a6dccb02a3c5cdd701a2eff4bf02ef8ee5cb01c8d4c0b90394f3b1c502949dd8ad03e0bcc9b902ba82a4a70486a195b302dfe6f0a14f05ae851a8b0380000501c301070401070002000504d80103030303000804c8010acd81a72ab8dda36a90959b0189fbf19706ecbd8326d898ff66afd0f701869bacf34dc6daf16db2b6ed1bf4eee53be0cae149e696cd69d1f2c91894aac1388086bd42a58e856290ea8110d3a1f930befdf53ec4c9e15eb0a5dd0cf2ddd52cdeb9d101859ee7cf13f5c3cb53ccfbc373b8d7bf0181bea3ab1094ffa74fecb79f6fd8939b3783c19956ef9d9505b1d58d259db1897ddddf870cb4bb8364f4e981274af108e0030200890000030311a9f8df0101b99e0de201b7000603a2010803c0016cab91bf02a4e391e302aaded2ab78a292cf02bcd19483018a94d4a701909094ef02c8c8959307b4998b01bfec99af01c5e7d9f713ab9a9b01d7da9bcf259ddbf32b999cbb01e3d19cdf018ab2fcf102c2eafd9502c8e6bddd0196a9fe8102dad8ffb501a89cbfd901ae9880a102e6d080c525bc84bd01ddf484e101e3efc5a931b385cd01f5e2878143a5c7a549a187ed0281d9889101c6c2d3d5148693f91a81d4c101d2b9d4e52bf4969901e4ac96bd01eaa7d78537eb97a961cbdba1029a83dbc5029fff9c8d6dc2dcb102b1f1dde57fb59e890185b0ded102bde8def501e4cabf87328dffab3889bff301f0c1c09749fc81cb0282b481ef0288afc2b755f382db7fd3c6d302b88bc6f702be8787bf018bcac7e302cff9c997019dbd89bb01a3b8ca8302dbf0caa70282d2aab95095eadd5691aba5028ec9abc96883ecfd02a0bbeda102a6b7ade973faee8d1adcce9f01d394cec301d9908f8b26d3cfaf02b8a9efc10185edafe52ccf8ff74f3dee07fa0302008902f7000a3d0105010103040000002390b6ff0145b508cf03030089030307000017000612010300810303070004030403050c00050901010500810400170101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block17 (.nil))
      9 879 0x40304030405000504010303070004030303040301c78ebcd90189b9a8f50e8f81ad01f0c1c3c901d1d6f9d7019481e5f318d7beab01fb8a80c701e6e7f3d301a992dfef2de8b8a702909afac301f1b0b0d101b3db9ced38b0f5a5029ae3b7c101fbf8edcf01bea3d9eb019fb98ff91301ced80dc16b000c02b20162c1a0bd2a9bfbd10e89a99b03659209b90303008900001aaaa1b50146fa07f50303008904efea850101fa9a0eee2e00062701000002000701f4018bbcb103a58af50183e9bb018caea703b694cd0553c708cb03030089030303030edd8bf4bf0ea1d9eb9b0daaf5d8d30cefc3cfaf0ac6c9a0fb0a8b9797d70994b3858f08d980fbeb08bba7f79907fff5edf5078991dbad06cddfd28904a4e5a3d503e9b39ab102f2cf87e902b79cfec522f5e1eccd22baafe3a921c3cbd0e1218899c7bd1edf9f99891ea3ed8fe51dad88fd9d1cf1d6f3f91cd3fdefa71c98cbe6831ba1e7d3bb1ae6b5ca9718bdbb9be318828992bf178ba4fff716cff2f6d316b299f28115f6e7e8dd158083d69514c4d1ccf114a6f8c89f13ebc6befb13cdedbaa9271ed7933af001e9000601d7010601d5010303029dbc87a709bbf8aba304b9effb9b0bd8ac9f9708f2d7e38310919486ff0b8f8bd6f712adc7faf302bde594f109dca1b8ed04da9988e50bf8d5ace1099380f0cd10b1bd94c90bafb4e4c112cdf188bd02feb7b0850a9cf3d481059aeba3f90cb9a7c7f509d3d38be110f28fafdd0bf086ffd5138ec3a3d1039ee0bdcf0abd9ce1cb05bb94b1c30cd9d0d5bf09f3fc99ab1192b8bda70c90b08d9f13aeecb19b03bf89cb990addc5ef9505dbbdbf8d0cf9f9e38910c997f58704a8d3a18307f7f1b381270f81e6299801cb000801ee01030323a5ae8f03f3eda2d301feedcbdb0184ade09f478deac10497d5df8502a2d6888d01a8969cd1018edee3a5149ef7e902eaa780f101efe795b501b2c79fd73887b49b038e8fbda30293cfd1e701d6afdc895beff0cd1ecffaef130ac49022bf610006018501018bd4fca10106bcd51b860303008902a18990b1ed17938691b973878fd0d101a18194b09d01b7fe96e08301e5f89bbfcf09fc95fee737f69adeb3029dd8b2bcaf13e2a89bfb6fd6b1db93019dd0b6badf01b4cdb8eac501e2c7bdca9106cbb889a934c5bce8f54bc2bf98db79bcc3f8a70190b9c6a88d1305c1d4bc029ab0030200890183000f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block18 (.nil))
      7 1386 0x403030301c98db30284cb910201e6ff0df2030414000808dd015fe59f0190defb60d1a903718509dc0f000608c40113c3cce715a68ecb18eb92931acdd3f70dcee4e90fb1a6cd12f6aa9514d8ebf901e594ed03c7d6d1078cda9908ef9bfd17d0ccef19b38ed30197f29b02fab3ff11dbe4f113bea6d506bfb7c7134fa608920302008905e38fd706a4b5fb07a782c307e8a8e70888fbf908caa29d09cceee50a8e95890cd4d4bd0d95fae10e98c7a90ed9edcd0efac0df0fbbe78310beb3cb10ffd9ef11a0ad8111e1d3a51282a6b7130297d00fa403020089030301ad0008098a0104030403018089d1970ab598db45fafbe301f79597a701f8cca4fb0182f7ecbf01bebdcfc748e9978b01c2e2f8c34d8ec0870188d4a38f12ffead314b6f8a701c5d193eb028196f6f3018bc2beb701e48fcc996ebb93dd01aa80f6e534acbea935e3cbfd01e6fde7c102a2c3cac901acef928d02a6e8f3c501b194bb8901ecda9e917785e5d578bcf3a902e8baed3eae9df501efc8b9b90185acee9d0fd8b5e14b9e98e901fcb8b4ad01fdefc28101889b89c501c3e0eccd4e8cb49101c88695c952b1dd8d018df7c09518a387d919da95ad01caf4b0f10286ba93f90190e5dbbd01e9b2e99f73deb0e301afa493eb39cfdbaf3b86e98301eca184c77893cf01b292af93059dbccb01b6b7d88f01f1fdbb977ca982db7de090af088bd7f343d1bafb01f4ebd6bf26ca90a101d7e4abe50293aa8eed019dd5d6b1019f8ce48529b8abc964fe8ed1029698aa9547f6e3f701f990ffbb0de88ec301bf82aa870297cfb7e901a1faffad01fac88d8f4f5db008ea02f2000803ee013b8ac7a740b2dba305d2b39b0afac79725c3ab832aebbeff35bbe6f73ae3faf33db884f142e098ed07fff0e50da884e127f0e8cd2d98fcc937e9a4c13d91b8bd42938085028ac4810cdaebf91282fff52ccbe3e131f3f7dd3cc49fd541ecb3d144c0bdcf04b881cb0f88a9c314b0bdbf2ef9a1ab34a1b5a73ef1dd9f4499f19b01bdab9906e5bf9511b5e78d16ddfb8919b285871eda998321aea3812741c007b30302008909c5c6ccd6ef078e9dff88b3029fcce3ebbb09d9ee98f4ff08be99f28de10686f1a4bfa50198a089a2ad08d2c1beabf106afc0bcfbc503f897efad8908fb90d6e89106c3e88999d505a893e2b2b702f0eb94e3fb07f3e3fc9f8305bcbbaed0c704a0e787e9a901e9beba9aed4dea93b3cf132ace05fb0302008916a0b9a9b517f9dac3a91bac9cf7911d85be918555f9d2c902af9aecbd05e1dda0a507bafeba9908a7cf87930a80f0a1870db3b2d4ef0f8cd3eee317caf9f0a719a49b8a9b1cd6ddbe831eaffed7f711a3e582cf12fd869cc316afc8d0ab1888e9ea9f20c78febe322a0b185d76588f9bf02beaa93b303aafae0ad05849bfaa108b6deae890a8fffc7fd12cea5c9c114a7c6e3b517da89979d19b3aab1911a9ffafe8b1bf99c97ff1fabdecbe72184ffe5db21f1d0b2d523caf1ccc924b7c299c32722a4fa3cc903e60006029e010727010301b90187008205cdaddfcd1299aefba10688baa98b0310e3e42aaf03031e000601f501030303acd7ffc5010be2d423be0303008900000285e29df90291b5f19502a8dd97cd02b4b0eae902ba9ad4b702c5eea7d302dd95ce8b02e8e9a1a7389781b343ead4cf5b91fb8766e5cea36ccfb7f178a38b8d018fcab1c5019b9e84e101a187eeaf01acdbc1cb01b2c5ab991307d4871ccf0302008901db92e3ccaf01bceaacc7f3018099bebefb61f187babf01e69495f8a101c7ebdef3e5018b9af0eaed6cf2b9e6b101fc96fad08501ddeec3cbc901a19dd5c2d10182f59ebe95028798acfbf701e8eff5f7bb01ac9f87eec3018df6d0ea87029299dfa7e901f3f1a8a3ad51a5e2e18f130694d28702a2be0302008901f1000b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block19 (.nil))
      10 1265 0x40303030400065b0115e5cff30da297e73188b0ef28c4f8e324a39cdd1bdfe4d10ad8f4b90295bcad0cb1ad9103edf58527d48e8d1f90d6811aeef9fb12abc1ef01a4d1d72dcea2eb29acc6e520e98ed91cc7b2d3133dce06fc51000a01bc0104030403249adde11ffaeaf117a3eabf1383f7cf20c0bae7258ee2fb13c9c7c525a5fdcd13e0e29721868add25bd989f0b6986098d35000802de01029cccc2ffbf04bdf3aaaec31db394c4cb02bed9fbf3cf03cfadafcb9105f0d496fa9501d09481909d03f1bae8bfa106b4ef88e2b508d695f091b904b5d5daa7c106d6fcc1d6c507e7cff5ae8701a5e8f8958b05e8b6c6f3930889ddaea29737a2fdb1d902d8c9e4e0dd03e99d98b89f1332f306ab03020089790006710105a6ac9ca9039ad0e08507a49fa0bd0598c3e4990492d686870286fac9e30690c98a9b0484edcdf701eba9d9c30880d3d69f03e99cddd701ddc1a1b357d3c3a106ecfdbffd02d5c6c7b549eb8b9107e582e5ff05d9a7a9db04d3b9cbc9130992d91eb20302008904030700040307006f00076c01056b01018496a58101a8a6a7fd01f0c6adf50294d6b0f106d6dcaf2ae6dfab7386e5a3019796e89f2bdfa18b4fefa48701988fa9ff01bc9facfb01cea7aeb901f2b7b1b51acfe1ad3edfe4a950e7e5e774f7e8e30186ffeaa11301f4dc0e8403025e000a04e101030303cd01a800822b9db39967e7dfb550f8cced018dc2f9891be4a49758aed0b341bfbdeb7e89ea87018cf5f19339bcb2af22cd9fe75f97cc837dbce2912a83a3ad139490e54fdebd816e83d38f1aca94ab38efaab91377e009e803025d000603fa0108f585fb94cb0591a9f3d39f08febafa80c7059adef2bf9b098395b9b6c5059fb9b1f599098ccab8a2c105a8eeb0e195099fb4b5fab905bbd8aeb98d09a8e9b4e6b505c58dada58909adc3f49cb305c9e7ecdb8709b6f8f388af05d39cebc78309bbd3b2bead05d7f7aafd8109c0adf1f4ab1337dd06d97700070492010702f901018084b902ba8bfd029ccf9301e1d5bf01c498d50562f608f619000602d40112c38cf1079eb8ad07acb3a512df82e101e186bf0d93d5fb0da1d0f301fcfcaf0dcbc1db02a6ed9702b4e88f0de7b7cb13c0dfa9089c8ae508aa85dd13dcd59902ded8f70e91a8b313ead0911345b207bc030200890fe1e1ef8d8b0fc6b3ecdd970f8fd7e7fdaf0ef4a9e5cdbb0debc3d9ddf70dd095d7ae830d99b9d2ce9b0cfe8bd09ea70cf0b4cf86ad0cd586ccd6b90c9eaac7f6d10c82fcc5c6dd0afa96b9d7990adee8b7a7a50aa88cb2c7bd0a8cdeb097c9078dda8ef8f106f2ac8cc8fd06bbd087e99506a0a285b9a10597bbf9c9dd04fc8df799e904c5b1f2ba8104aa83f08a8d049caceef2930480feecc29f03caa2e7e2b703aef4e5b2c302a68ed9c2ff028ae0d7938b01d484d2b3a301b8d6d083af01aaffceebb5018fd1ccbbc158f5c7dbd93dc7c5abe52ff0c493eb14c2c1e3f706ebc0cbfd272e84068b030200890af4ede4f30124a9d83d950303008902d20006019e0103030ec088df16b59dbb0f8495e90311e3b02ae50303008900001d87c1c79102a193ae8dcd02fbe0eaaac501d2a2ba81817dc3a1ec9f0381cf8eb2db2ed2addfd302b2de9aa68f02bebae2b6bb0194fcb28cf701efc9eea9ef468bbe80ab039ef6c2dbc901f5b892b28502d085cecefd01a6c79ea5b951e88690d702d5f3f2d793028194dac2b11308a2eb1d9803020089030307000303070198000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block21 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 1584 0x60a01040308030007280120af0410a1020100030310970403000003030080030305170005040104030803000a2f01e70401030008470101b0c2d4cf01b3abc8eb01b4e082f90301fddf0fee0303008919000c01f4012fe39ab748a8eff354cbdad1030190d60b8c12000a07b2010501010301000601c4010aaaf6f311b294a70dadff8f02a2ccc305e69b9d0cedb8d108e9a3b90ff0c0ed0eefb3f103e481a511f2bc8d06e789c10aaad89b11b1f5cf0dade0b702a2adeb05e5fcc50ced99f910b0e8d3135b8b08c70302008909f69180fd05e2eed48908e7fbfaa104d4d9cdad02cb88b6f309e3b889ff01bcf3b09708d5a383a30acc9ba2df06b8f8f5eb09be869c8305aae3ef8f03a192d8d50ab9c2abe10292fdd1f909abada58507a1dc8ecb038eb9e1d70184e8cb9d13389c824c8c01ba000802f7010a05de012dc4c7ef01bf81fad31cab909b01ade8c2ff01dce188f3018bb5d3d701cbc7d19f7a9c9c8375c8bafb249d85df64af83a71383ce8b41fc93ff01d3b9c6e330e2dcab01c2a08f8f0199cab4c1489effa50188b0fced3785c7d165fe8dc514d2d8a954e4d5f103b9a0d501e1cea7cd0190a2f2b101d0b4eff97f89badd01ae8280d15cd6cbb5019ce8c8fd4bbd93e1018eeda5e53dc1f0c97dd3ee912ca8b8f55ba0fee909f5c9cd4a87c79501dbc4f9f901d6f198f10185c5e3d501c5d7e19d74acac8101a3a4f1f551f9bcd901928bbaa140e08585188aaab701a9c7dd9b06f0f2e30198aea5c701c7a6ebbb75fbb69f01b68db3e764e1fecb608e9dc30ee2e8a74ef4e5ef01e0b298d32cc1f6c701bdffa9ab1ba8bef301ace5f1d7018490978932e4e1ed72f6dfb521cbaa9950c3f08d01e281a2f13faab8b901d0e7eb9d01a89290cf56e6dbb30196f8d8fb45cda3df1cf7c99101aeb4fbf50185dfa1a74f0180fd0a8b02e5000a04c10132fa9eff1edcefdb2bd1b19317b481ef1cffd5bb08e2a69715d6e7cf01b9b8ab2cda80d918bcd1b525b192ed1193e3c916dfb79502c287f10fb6c9a930c8ba852099c48d0bfc94e918f0d6a104d3a6fd0a9efac92bb0eba502f68cdd2487fdb919f9a5e705dbf6c312d0b7fb33e2a8d703fedca32590ccff32858eb71de7df9313d987c134eaf89d0cb099d52dc28ab123b3b2df0f9683bb0587abe9275abd08b901a1000603960103fbc3b3209aaedf2ba9bdb71a99e0e31fa8a1bf0e98c4eb19a7d3c30897f6ef16a7acc50597cff110a6dec92cc5c9f504a5c2d120c4adfd2bd3bcd51ac3e0810dd0b6e929efa29507cfe8ed23eed49928fd94f517edb8a122fcc6f911eceaa51ffc9ffb0eecc3a719fbd1ff08ebf5ab0dfab6872a99a1b307f9e88b2498d3b704f9c18d2198acb92ca7bb911b97debd29a794931897b7bf26a6ed95274cde07e40302008911d99587dd17e4c7a7f11aeaa0b7fb032faea0459403030089000001c0000601d40103030ba4dabcf506b6a8d4e90af08bc4d10681d9dcc50a86edd4890598bbebfd09d29edbe504e3ecf3d902acd3ffd30bd4e8d7c701f88587af0ba099dfa3018ee796e70ab6fbeedb5a989ec30a82acf6b70ce9d4858f07fba29d830cb5858ceb07c6d3a4df0bcbe79ca306ddb5b4970b9798a3ff06a8e6bbf303f1cdc7ed0d99e29fe103bcfecfc90ce593a7bd02d3e0df810bfbf5b6f5029f91e6dd0bc7a6bed109908dcacb04a1dbe2bf08dbbed2a703ed8cea9b01b5f3f6950ade88ce8908a6efda83271796d130b001ca000802c201030301e2aee9ad6fb2aaf902b4b3ae9101c1b6efdd0187f8d0c314fc928f01d9fd95a76780d6f302fe869eef028b89e0bb2590e3d302dd8ea59f02a3d0868501b0d3c7d102f5d4cae90282d88cb501c999ed9b569daee71cdf8fcd1310a18928c261000601d901029f8ce3893aa1d1e502c6b4af9d61c99df902da8895a7759d848316bba1bb019cc4d097658ab9e301eb93e8bf018cb285f70292bbb4d301a085ec8102a68f9add01c7adb89502cdb6e6f101db819e9f02e18accfb01eed584a9130de4fa25a8030200890183eaa992c762aae4bdab1fabdb92f301e0d4febdd701cff59c938901aeb5d7bded6bb6ce93b549f789be990185a29a948d63e2d5bef120e3cc94b901e28cefbf9d01d1ad8d94cf01afedc8bfb36ceebf94fb4baefabfdf3acf989591198fd3bff508aff195a71308c1a7e902cbd80302008901d7000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block22 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block20 (.nil))
      13 700 0x30304030700040700060283010b1e0109b70404df020100030304db04030e00050c01072c01050801df01000618010403080300080588010501c30102a104010000030303030a000804f20127daffc776b78ca308d48a9b57b096f75093eda319a2ac9f318cf7f77fe984d364b0a4912dbee38d45a9aee50eb7ede1079bc48d55f7d0e96de29cc136f0dbbd588d9fc5219bdec13986aa990294e9950180c68da149d4cc9d61bf97f52acdd6f10f94f6af5df1838b75dbcee33eea8ddf37cde48b5ca38718c6eedf67a2fbbb4bea9af914f8d9f52ce3a5cd7bbfb2a96086d1e7299590e30ddcb0a127499807cc01a1000e03c10103036fe4b97fa297019e9dd301addbb10472be09c00304008900000c8791c28310b5f6ebef1993c1bfc71dc2a6e9b309cc8194cf0dfae6bebb16d8b192931b8796bbff1d9ec990f521cdaebae14ad8e8b904f9be92a51ae3b8e3c11f929e8dad27efe8e18502beade4f115ed9888d91a9bfdb2c522f9c8869d27a8adb08913b287dba517e0ed859120beb7d8e924ed9d82d52784cfd7cb01d394dbb70ab0dfaf8f0edfc4d8fb24c9bfaa9728f8a4d48307f5cf81db0ca4b4abc70ebbe780bd12eaccaaa91bc896fe811ff6fca7ed228eaefce326bd94a6cf28d4c6fbc5273cbb06f40302008901e6000601d50105f2c0f7c501f68adaf90eedaeb4e10af0f898950bf2f99c9907f6c2ffcd14ede6d9b510f1b0bce904bb8da5833ed788b70db5fae29f09b9c4c5d30abbc5c9d706bf8fad8b13b6b386f30fb9fceaa701cca5ffff12bffff6b30ac793bd9b06cadda0cf07ccdea4d303d0a8888710c7cbe1ef0ccb95c5a314f2adbd1188cca3f1098fdfead90593a9ce8d0695aad2910298f4b5c50f90988fad0b93e1f2e113cdceedfb0fd198d1af07d8ac989703dbf5fbcb0c95e2f6e50899acda9910d399d5b3270aeecf2190030200890303070003030701d200120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block23 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 1588 0x6470100800303050500050401040308030005300107d1020000030307d0040200000403030303035b95aed90186fdf1dd019cf2939f0301ea8710c027000e078001030344c3f4912f8f93f504a5d3bd42e785a12bd5b69516a0d5f93fada7c129f8c7a51f9e979709e9b6fb32f688c31dc1a8a706afd99b44f18aff1a87cac704d2eaab28c8efa313948f873ca0e0cf26ec80b30fdab1a74e9be38b23b2a2d30dfdc2b703a392a941e4c48d16fb83d501c6a3b93eaae6ad28f686915282d7d93ccdf7bd31f3c7af1cbee79345cbb8db3096d8bf25bca8b11087c89505ad9887270186b00bc501a4000c03ef010895ed89015ea209d50900086701088bbca304e1d49710a0d3ff0cf6ebf30ba1f7ed07f88fe101a4bfc9108da7bd11ceef810ea586f507d1b6dd04a7ced102d2dacb11bbc2bf0ae7f2a707be8a9b05e9969502bfae896aba831356c209a10302008909eaa8abdb0131abe94f94030361000c09d701040304030dedddb949848ab501bfb0e4ad28dfe4a97ee8989501b9fec5915ec3f2890199da9f85018ef5e0cd01ca8c8dc96ed1bac101a9e7e7bd2e88eea9699f9ba50de4c89d48faf59901cfb9e29738e8e29301af95bc8b18c4bc876ecceff301a9e39cef4ea8c9e70189bef6e37edab8ab01b9f0e5a75eb6929f0199ccbf9b1dedc6875983f38301cfb0ccfb38dfccf701af8391d318b291cf018edeebc701c9f598c34e969faf0189acccab2df1f9a36988a69f5ea3e7e70199ba94e33dffc1db7995eed701cf9ea2c338cda2bf01aef9fcb718a8fcb3019ee7e9b10896e9ad7ec3c3a501b9d9f0a13dfaf78d7991a4891dd6d18158ecfdfd4e88bfc501899eecc12de499b968fac6b501bf82faa128b1fa9d019eded495088dd491018eccc18f01c9e2ee8b6ea89b8301a9bec7ff2ddfceeb68f5fbe70dbba8df48d1d5db01cf90c2d938bfc2d501aeec9ccd189b9cc9019eda89c7088989c3018ec7f6c14f7ce10abf0302008902e9000801e10111f2d3c915e38e8d17dbabaf035add08e511000801c201149cb0e323bda5cf14d0c7a723f1bc9315b8f4af24d9e99b15ed8af3258dffdf1687969525a88b8116bbacd925dca1c517a3d9e126c4cecd17d7f0a526f8e59119dce0f928fdd5e51a90f7bd29b1eca91af9a4c52a9a99b11badbb892aceaff51bc7c6ab2ae8bb971bfbdcef2b9cd1db1ce489f72c84fee31d98a0bb2cb995a71db2abdd2cd3a0c91de6c2a12d87b78d1e80cdc32da1c2af1e9ad8e52754ea08b501a10005019501ad9ffb9b05ceb0e4e713adb481cd0330b0d247f9030316000602c4010602c001028b86c6f7b74b8ac6c2db0aa4cf9da30189bad8acc701c985dcf4990989dcbfbd0287b5eede8547b9eea9a9458488eddd01c49a91fd810183b49ad7c90282caa3e6ed03839eeabf018299a7f9e341b3b0d4ab01c0c9b9e3cf028094beaba14098bdf6c57fe3c2be97132bfd05f20302008904f6d98ec30c9ed18aaf51cbb28707f9c3adf30595eae18f0cbde2dcfb70dd84d30898d580bf0becd0feb506868e92a107c7c3a1f901e180b5e50c8be2d18106a59fe4ed07e6d4f4c502809288b10cca85f69906e3c38a8508a4f899dd02beb5adc90ce997c8e50782d4dcd108c489eca902ddc7809506b1c2fe8b4b8091f7028cb5a1cf09b4ad9dbb06d0d4d0d76a91e4c302abc6f49b09d3bef087198085fd07c0f881e90982ad91c1039beaa5ad06efe6a3a30189a3b78f04dd9fb58527198abb32aa02b6000802c1010303339df8cb01dc8fd79f01a2fbf4c702cbedd39b15afa2c501bea1819901858d9ec102adfefd9502e4c996b90182c3d58d49aff2b501f2a1d18902c6dac0b364d4ff872bc19caf01d4b2fb8302a8ebeaad46e6a981019b9f98ab1311cc8f2a9361000601d8012cea9999369a9fb548faabed52aab289028cbcd5970295ecdbb302a8cce7eb02b1fcee8702e0ed8d9302ea9d93af1288dfe71bb8e68301d5cb899101defb8fad01f1db9be501fb8ba2814aa9858f53d98bab028debaeb91310938128b1030200890bb281efa113c9a9f59d23f7fa81952c8fa28791309af68a8f38b29e908b48e0ee9c8350f896a1ff79ecdebfeb01828486c5e70192b2d6d1df019ac9fed7db019ed5d2dad901a6ecfae0d501b79bcaeccd01bfb2f2f2c901c3bec6f5c701cbd5eefbc301cfe1c2fec113099aebfc02d9870302008901d6000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block24 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 660 0x6100104030803000601d1010701cf010c910406930201000303068804030e000601bd010801b10137d7cd872f8ff9e31e80d39b15b8fff73ff5e6e337ae93bf269eecf71dd799d34484f3d13bbda0ad2aadf9e521e6a6c14ca38dad43dbba8932cc93c12a84c09d07bcb9c55497edc14388c6f93ac0f3d50fdad3a10792fffd4ba6e0d542df8db113e9e08f0ba28ceb4fb5edc346ee9a9f1c87f9eb13c0a6c702b0ffff4f8cb3fb209786d917cfb3b506c08ced539bc0e924a693c71bdec0a3428c9aa1275bbb09c301a1001001f2010303030301cd01a000820a858aa70172910ad20303008917000603ad0107d4a789c30583a1b9af1ab490bb8717e38aeaf30acdeeda8f07fce989fb02dadde9d309d899bf19b48fd3b516e38a83a111c0fee2f90eeff992e501dadd828119dcd1d3ed14bac6b3c511e9c0e3b107cdeca39904fce6d3851aadd5d4dd17dcd084c90ac7b3f3e507f6aea3d102d4a383a9039db39519add4ed8b16dccf9cf711bac3fccf0ee9beacbb01d4a29bd719d696edc314b48bcd9b11e385fd8710bac394fd0de9bdc4e908c7b2a4c105f6acd4ad04cde9eca301fce49c8f54a1b4852754f508d401c5001001d70102f7e7fe8508ff989fb907e4bbd1a142aee1d50494a5e6d90a9bd6888d0980f9b9f501deeccaa90bb7a3a3c3049596b3f702fab9e5df0981ea87930cd3e18c9705b1d49ccb0496f7ceb30a9ea7efe701e39fccbf07eacfedf306cff39fdb0cd7a3c18f02ffddb59309878dd6c707ecb188af4aa498e30aa2daf1fd0380ce82b101e5f1b49907eda1d5cd0bbf98dad1049d8beb850382af9ced0989dfbea105b8d986bb0bc089a7ef0aa5acd9d703839fea8b0cdbd6c3a505b9c9d3d901e8c39bf32711898d29c2030200890303070003030701d2000c0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block25 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block16 (.cons rankNinePacked7V6component_30Block15 (.cons rankNinePacked7V6component_30Block14 (.cons rankNinePacked7V6component_30Block13 (.nil)))))
      18 94 0x303040307000407000a6101072f0104db02000f2f019501000608019404020000030307000b4601063001e904010000030307000a1e010a240105010103070200050801061201030301e4018c0082030307000303060f001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block26 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 502 0x303030302848fa901aef8e302019be70cf40304008916000603bc01030305000f88d1f89fc50c8dc69bb8b10697aee1ea89039ca38582f50abca8cfcbab07c19cf2e49701cb85b995ef108b90cea6db01a3d5fea2f70fe3e193b3e309edc9d9e5bb06f2bdfcfea70e92c3c7c6dd0b97b7eadfc905a1a0b191a102a694d4aa8d09c69a9ef2c306cb8ec28baf0deb948cd3e5131bad05b47b000501ad010702b3010c88d7a1139db8c521c6fb8d28dbdcb14cc3c2e553d8a4896281e6d16996c7f533f1b2873b8693ab49afd5f350c4b79702cd90cb09e1f1ef188bb4b71fa095db11e3dad318f8bbf727a1febf2eb6dfe3529ec69759b3a7bb67dcea836ef1cba739ccb5b940e196dd4f8ad9a5569fbac908a893fd0fbcf5a11de6b7e924fb998d61b5909f68c9f1c30594a78b0ca988af48e2ffc14ff7e0e51ad2caf7273efe089a0302008903030dd6b1b78d0bad88a1d906dab5f6f104b18ce1bd039cb896e3738f81af0abcaea6c708938591930ae0a8f68f08b6ffe0db03e4adb5f301bb84a0bf26afd5e50c98f890b107c6a5e5c9059cfcd0950488a885bb01defef0874aaaa5ad130180da0bde030200890403028f000a4501040304030007040107000303040305000403070b00051401030301bfc7cf017ca40c8d030300890f000612010103008103030700010400810c00170101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block27 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      6 1227 0x3030303040354a098a70199f1938b1ec0e3d36491deb703d189a949a2848d01d4c3f9d513c2cfb9698590ad01aed68b9133a5dbd978f6d6bd18b681af5e86fc9301e9a8f1db28a7c7bf01ceb997b10db7ed9501b3c9bd871301e3820e945e000c06ea0174a2ef7effa5026f8c09f303040089000013b5df95048c81c102e5de9910e998c50994a9db1797e48715f1c0df06c7e38b11fed6e702d4f99301aed5eb0fb2909707dda1ad15e0dbd914bab8b10590dadd1ae983f30bbfa69f03eab7b51355cc08d8030200890bf0cefb010292e80fc9030300890303000078000805ea0173bbb09b449fa5cf028294f0f701d2f8e6ab02839a91ef01d3fe87a375c5f28b46a9e7bf0286a9f4d701d78dea8b78d5d4f349b9caa779daf5eb4abeeb9f0288b4b6c701d998abfb01c1caa6d50192ae9c8933f686f104d9fca534fba7e905df9d9d01c3d4e8c50194b8ddf9388b8ad108ef808501c6e4cbad0197c8c0e101c7e9eca50198cde1d93a95ccc10af9c1f541bab389129ea8bd01d093f3e501a0f7e99901d19994dd01a1fd8a9143c4f4f914a8eaad01d4a8f7c501a58cecf946d4d7e117b8cd9547d9f8d918bdee8d01d6b3b9b501a797aee9018fc9a9c360ad9ef701f589df01ef86dfd302faaad701f08c80cb0191d3ebb362b7e0e7068a8dbf01f39be3b30194e3ce9b65c7c3cf0195e8ef9366cce4c70894cfaf01f5a6a5a301ddd89ffd01aebc95b15084809920e7f5cd5189a19121ed96c501dfe2e1ed01b0c6d7a10198f8d1fb69dcc7af0ba4b29701f8b6888b01e0e882e501b1cbf8990199fdf2f34f5be3098002ea000602f4013ca08ed55d95c91cb99bb12aa79ea5269cb0e9348ab3dd06b5bdc514a3c0b93ff2fff304b086e7208c8ccf2dfa8fc329efa28737dda4fb0a88aee317f6b1d74798e2af0bd5e9a327b1ef8b359ff1ff319584c33f8387b711ae919f1f9c949301bad7cd0fa8dac12b84e0a938f2e39d34e7f5e142d5f8d5158182bd22ef85b1058dc8eb12fbcbdf2ed7d1c73cc5d4bb1ee497f52cd29ae90ef0dea32746db07f303020089030312b2b5c6c10fa0acbbe508fc9aa6ad05ea919bd119d5bfee8516c3b6e3a9109fa4cdf10d8d9bc3950bc496fde708b28df38b028dfbddd322c1cedaf712e7a1a5ab0fd5989acf09b1868597069efcfabb21adb5f4b31e9bace9d717f79ad49f14e591c9c3058ae493f701f8db899b1f9aa4fbe31c889bf1871abf97abd917ad8ea0fd1188fc8bc50df6f380e921e2a1d39d1ed098c8c118ac86b3891599fda8ad13d0f8e2ff10beefd8a30a9addc2eb0788d4b88f05bfcff2e102adc6e88564c2a2d72721d9b63dda02ee0006018d010721010303b990c5f9098bffb1fd0383ffe5ff0310bee92b9516000801df01030303c984d88f01a5ebe4d301aac1dddb03d2b0ca9f1ba0a0c102c38f8d8502c7e5868d24cc92d102d5e6f1a532cdfde937a3f6f102df92e3b503f38a99d701cff1a69b01d4c79fa303fcb68be745a5e28902ed94cecd04818c84ef130cdaaf25f203020089000001eef6ffff019db8bd8302c5ad978b01f3eed48f25d6c2d1029f89dfd57c8cd9dd2ace96e102a8f987f501d7bac4f934bdbf8102adf0dc855fd8cac70e9a87cb01b68ee1d364d09ed701e1a9ed99018febaa9d028cc4f8df13078e961cac030200897da394e8f301068788ec02a7f80303008901db00090101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block28 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      7 1254 0x303030304032ba1adad019b99b0f974b7939101e4af96dd15d8f3c30185d0f78f5eeed9a701cee6dcf301f19aa4ef5ac083bb33dde5d301a3d5e99f01dbd1eb8544f7c9d11e95abe9018e8dafb501c689b19b2faf8fe767ab91cd1301fddc0ec80302008965000c7b013ca4dfe50ebd9fd13697b1e908aff1d574e5a48b46fde3f76ed7f68f40f0b5fb62bd9a9734d5da835cafec9b2ec8ac8717d4cbfd6d969ea911c79e816788f0ad509590a322add08f0bb9f085137c940a98030200895500081e0100000ae784c90102b3911082030300890303000014000b05ad01f682ebe901fbc8e0a50286d4c99d028c9abdd91b8bce8520d1c2c12bddabb931a39ff57ef5febd0184bbf2f9018fc7dbf101958dd0ad01b0eb96d901b6b18b9501c1bcf48d01c782e8c901c9e5e2e701cfabd7a301dab7c09b01dffdb4d701fbdafb830281a0efbf028cacd8b7058696f352d8f5bb589ee9f763aad2ef68f0c7ab0184ce8dd7018a94829301959feb8b019ae5dfc771abd0e376f1c59f0181fdae970187c3a2d301a3a0e8ff01a8e6ddbb01b3f2c6b301b9b8baef02878b99b7028cd18df30af0c0eb10b6b5a72c93fbd331d9f08f3ce5d98742abcdc3458ec7e14ad4bc9d55e0a5955ba699d17783dffd7cc9d4b90187d5bdb1018d9bb1ed01daee90b501e0b484f101ebbfede901f185e2a5028ce3a8d105bce78d10c8d085168ec4c118f1bedf1eb7b39b29c39c932f8990cf4ae6d6fb50accbb75bb8b4af60fea8eb63e1a38969a797c574b380bd79f8f4f97cdbef970182a1e3d3018584ddf14f66c809a102e70008048e0115d4d1a730b4fda320c5859b3ba5b19736a5ed830bd5c8ff4196a0f716c5fcf3019deaf11bfe96ed0c8e9ee526eecae121ef86cd3ccfb2c92cdfbac1028f96bd1de0ee8538c19a8128d1a1f943b1cdf53eb289e113e1e5dd03f1edd51ed299d109aa87cf248ab3cb149abbc32efae7bf29fba3ab44dbcfa734ebd79f0a9bb39b3aa3f1990fd3cd954594a58d1ac48189059bef871ffc9b830ad48981274f8308900302008915e8caf09107918ee59ecd0383f2abd3c57da48eee8108fbf1b7cf9f06f5a39ae9db02e886e19ed361b8c4b98f08c49aa2e5bb06bdcc85fff702b0afccb4ef29e1afcfab08a8aed8b0c906a1e0bbcb850294c481fffd0df5e59ab9088cc38dfbd70685f4f196930582cde2e3b1132ee606a0030200896e9286ab13c99df0b71cf6e3e5bd0325d4d43fbd02af000601ec010701d50103018ca4b8d310d886e0ff0ea284d1d70d8783ca8306fffea3df05e4fd9c8b03aefb8ce30293fa858f09f9eb99a508deea91d106a8e882a9058de6fad50fedc584b10ed2c3fcdd0c9cc1edb50b81c0e5e10aee95aac909d394a2f5079d9293cd0682918bf910e1ef95d50fc6ee8e810d90ebfed90bf5eaf78502f4f8db9b01d9f7d3c7108ad8f49f0eefd7eccb08e8d2c6a707cdd1bed30597cfafab03fccea7d70be2bfbbed0ac7beb4990891bca4f106f6bb9d9d0edcacb1b30dc1aba9df04c0b98df52712b7852cb4030201cc0006018a01030303c9e6adc5010e99d026fd0d000675014eb4ef8702c0e4e7eb018fe199b3379fb29701b0b7aec957f5c7ad01f1e3d8f50199a1f1d929cacdcd029bfac6b16af6f7f912b590dd018bcd8d8f338ba5f301ccf9b7bb74b7d09f01edcfccd101958de5b5028ea5e1e71308b4ba1dff0302008901f8c386d9f10106e29b9602b0b8030300897300090101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block29 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block28 (.cons rankNinePacked7V6component_30Block27 (.cons rankNinePacked7V6component_30Block26 (.nil))))
      15 597 0x1afadf0b101a8b1dff90187cee3e70180d2d3af0bbf83d73890cad301b992e5954afba5f501cbfdc0b743ff95bd5de681970b2ac9068203020089040304003f000826010d9faecb09c1d8fb0daf85ed1589dfd118f78cc30505f1c21b19000502d5010604010701000501b801040302000802a00103036884b1d93383c1dd4dafa1e518aeb1e9188581fd67b1d2810181ddb2894cdcc28d74b2ea8f3fb1fa9359ddda9b24dcea9f24b3bab373e08ab709deaabf598afac308e29afb588eeaff72bacb873db9db8b3d90ab9f088fbba322bb9bab71e7ebaf1590d3b164bda3b57ee983bd49e893c149bee3d514bdf3d92ee9d3e17e96a3e521bf8be770ebdbeb06e9fbf35696cbf77decf3f948ec83fd70c2abff27529f099601a400086e0103030ea8f58b81098fefc1fd0fa3bcaff50a8ab6e6f10fe0e082af0ac7dab9ab15cfa7a30bc2a1de9f028addf18b0db7b0a8870385a595ff0eb1f7ccfb03c2c8e8b90eef9b9fb504bd908dad0fe9e2c4a904fab3dfe710a78696e305b7d7b2a11301cbba0eb703020089000003036e000801c2010588e0bd03d99bd1059fd5bf0381b99b04c7f3890543f808ab03030089029ea1a083eb02b592cad5bf02e2f59ff8e702f9e6cacabb03859f9ff3a5039c90cac4f903c9f39fe8a103e0e4cab9f504d39b9fd29904ea8ccaa3ed0597ef9fc79505aee0ca98e905ba999fc1d305d18aca93a705feed9fb6cf0695deca88a306a1979fb18d06b888ca82e106c3c19fabcb1334ac07a803020089169ff2c50fb8ebf920dcb6d303018aeb0bf503030089040301b000060a01010500810400150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block30 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block29 (.nil))
      11 1366 0x303030304000802dc01169a9acd03a7bdf912af8df134a9babd10b9c7c332b3f48f0ccebae72ec8e7b304f8a1af26f2cdfb018d94d32387c19f3484d7c52191faf13099cae91da6ee952ea484bb1bb1a7e72caebe8d1343d607a7510007018e010502830102c6f7a301ead3cf01dba38101bcc1e501ad91970573b009c50303008900000bc0f6bbc109c084aebd05bea094b503bdae87b10addfab9ef08dd88aceb04dba492e302dab285df099882b6cb079790a9c70395ac8fbf0194ba82bb08b586b4f906b494a7f502b2b08ded31be80e907d28ab3a705d198a6a30cf1e4d8e11337f406d20302008901860006710133f6b8d703e5d6e2fb02a891fec305d9f2a8e707b2e2bdf902c3bdaf9d0185f8cae504b7d8f58904eeafd6bd08a09080e106e2cb9ca901f3a68dcd03cc96a2df06fdf6cd8305c0b1e8cb518cd9ef02a9fcef8105dbdd99a507b4cdaeb7130a85ec1fed0302008904030700046c000907fe01050101030aa7f2ff0191a2be830198c5af8b18edd58f5caafad101e3a5c5d501eac8b6dd6af0dce10280b189f50180d9aff90187fca18108a4c7854be1ecc701d2dcb7cb01d9ffa8d35aa7ced7019de4f4991e8d9a9d61cabfdf1301fdff0eda5d000663010a059f017d98bea779b0fccb71e1f9936dfab7b72ab28da926cacbcd1efbc8951b9486b9088ebded04a6fc910180818b997c99c9bd38d19faf34e9ddd32d9ada9b29b398bf699480f165acbf9521e49587130183c40aa453000804be01089a81d2b505b6f7e3e115ae8bf2b912cb8283e506bae996bb03d7dfa7e713cef3b6bf10ebe9c7eb02fcb89ec719aeaff31090c2becb0dadb8cff7019d9fe2cd13f7bddff90eb1aa82d10bcea093fd14fbaf92d31298a5a3ff06888cb6d5133d9a078263000705bc010703d10101cdda8301e9c2ed02a194c102bcfdab046cd409ac0304008900000d87b2f114da86ad0da889a514fadce10db8b4bf158b87fb0dd98af315abdeaf0e9ab7db15ed8b970ebb8e8f168de1cb0ecbb9a9169e8ce50eec8fdd16bee3990efcbaf716cf8eb30f8ce6911353dc089a6c000501f201bab6a3a9f516e6cab185e919bdd3acd9d10de8c89ad1c507c1cefff18915ede38dccfd18c4ec89a0e50cefe0f798d91485eafe86d308b0dfebfec70b87e8e7d2af19b3fcf5aea3138d83dacde707b7f8c8c5db0a8f81c499c318bb95d1f5b7119bb593dc8f05c6aa81d483089db2fda7eb16c9c78b83df10a2cdf0a3a304cdc2de9b9707a4cbd9eeff15d0dfe7caf302e5caced4ed1191dedcb0e113e8e7d884c90893dcc5fcbd01ece3ab9c811098f7b8f7f512f080b4cbdd079af5a2c3d10eb0ffa9b1cb02dbf497a9bf05b2fd92fda713df91a0d99b73fc87e3950fa09095bf8916b69a9cad832732c806b00302008908c3b1f3ed04c6bacbb907caefb2d103cdf88a9d01cfbcb68308d0e8c5cf56f9f4e707d8a684b309e498aaaf05e7a181fb08ebd5e99304eedec0df02f0a2ecc509f1cefc9101f7e0aba908f98cbaf506fad0e6db02fdd9bea77f9dea8d1327f384408d0302008902d8000601f0010303030302f1c2c9a501b4a7d39103f983c2e902bbe8ccd501dd9b91cb20809bb702e4dc8b8f01a7c194fb04f3ddfe9703b6c388833c8d9bdb04be8481c703dfb6c6bd02a29bd0a904e6f7c08103a9dcc9ed02cb8f8ee3018df498cf2fa6ddc51313c3982cec030200890000000002c7d8ddfdef02a8bbcab3b301ea81a39ebb01cae48fd3ff01bb95c5eee1019bf8b2a4a55dbe8b8fad3ea0f7c4f102cfd9b2c0c502b0bc9ef68901f281f7e19101d2e4e496d501c3969ab1b701a3f986e6fb65bedfd28346a1cc87c736d382a2a917b5eed7ed07e7a4f2cf13098afe1ecb030200890303070003030701ea000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block31 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 1441 0x801e50105010005040104030803000501d0010cf30203000507d301f20406bb020100030306b9040400000f00050101034392b6910ba2edf540fccdbd098d85a13cd0fc9504e1b3f93abb93c102cbcba5018c8cd797549d8efb0189f6eec35287a6a70185cb9d9b4ddbd4ff0183b5b4c74bc5ecab78c8a9a340d8e18776b2c0cf3ec2f8b37286efa73a97a78b6ff186d33881beb71c89daa90189d3828d19f3f1d50187bd99b915c8a0ad018391c89113b2b7d90180fbdfbd6583fbaf2d94b39362ee92db2afecabf0f86e6b17cd08e9560d8aa872701e1b91001aa000501b2010c02f8014b8cd2a948b2f8ed42ffc5f540a5ecb932e5ad8d308bd3d12ad8a0d927fec79d26d1dabf23f881831ec4ce8b1beaf4cf0eaab5a30bd0dbe7069da8ef03c3cfb330b8a2eb2ddec9af28ab96b725d1bcfb1890fdcf15b7a4931083f19b0daa97df0bfdab8109a3d1c503f09ecd0196c59146b2bde543d8e4a93ea5b1b13bcbd7f53a9eeb9737c591db3291dee32fb885a72e8b98c92bb1bf8d2a84d2af2701849c0bd001a2000c04ba0107c9cabf0aabfdc30ff0e3cb12d396cf1484b09101baa39506ff899d09e1bca102a0fbb50583aeb90ac894c10daac7c50edbe18711be948b01d6ba9304b8ed9705ea86d908ccb9dd09fdd39f13698a0a9b51000803dd010bef908d7cded90ca3abf101b0fabd049acde309edf4af04cee9c70aa2909305b7a18f0b8ac7db05ebbcf30bbee3bf0ea8b6e503b685b10edcd2c903eaa19506d3f4bb0ca79b870f90eead13519208fc0302008905cbcf95e301328a984fe05f00080393010802f201030301868ed79101c8c180ad7ebec6e501c0f0f0816f9ea68d01b1d0cfa967ce95e101aa80befd41bdc4850183efeda139edb3d97c9fdcf52acd93816cffbc9d22fd82d565afabf10186c8c0bf01c8fae9db7ef8b09301c1aad9af6fd88fbb01b28ab8d76887ff8f01aabaa8ab41f7adb30184a9d6cf3aa79d877cd9c6a32b86fcaf6db9a5cb23b6ec8365e9959f0187bc939b01c9eebcb77fec82ef01c29eac8b70cbe29701b2fe8bb368fbd1eb01abadfb8742eb808f01859da9ab3b9aefe37dcd98ff2bfacf8b6eacf8a724aabedf66dce7fb0187f5fcc901caa8a5e50180a5ec9d01c2d895b97185cbc501b3b7f4e169b5bb9901abe7e4b543a4e9bd0185d792d93bd4d9917e8782ad2cb4b8b96ee6e1d524e4a88d6796d1a90188afe5f701cae28f930180dfd5cb01c391fee771bfb4f301b3f1de8f69efa4c701aca1cde301cdbae2b14185ffcd01c5ead28539b5efa15acf83ef019d81ad8b01be9ac1d94f70d50ac902e6000603b501061b012a919cdf21a795bb1cf291e90356e709a303031300080398010cc9c899a301d98edd8f0997aadf85032ebfb848be15000c03b00118c3d7e70681ede316adb9db03ebcfd71280fdc31a96e3bf0feadfb71880c5b301b3e8b109c9cead19f59aa507b3b0a115c8de8d0386f48913b2c08170d5fd08c3a9c510d98fc106ad8bb90ec2f1b50280cfa10a96b59d1ac28195088097910c8b8a8f14a0f08b09f4ec83128ad1ff05c8afeb0dde95e703b291df0bc7f7db0fd2ead917e8d0d50dbccccd15d2b2c919dda5c7079bbbc30ba6aec12735b506bf03020089030308c7febc8b0c8580e8970688cce0af09c5cf8cbb0189e9a8f704c6ebd5830bc0f0ad9b0287b9f9a703e5fb8fad07a2fdbbb901a6c9b3d104e3cbdfdd099e9edc990cdba188a506deed80bd0a9befacc90798ad95f10ad5afc1fd04d8fbba950895fde6a10cd0d0e2dd03979aaee90a919f878157e8d38d02b6a9e99305f3ac959f0cedb0edb703b3fab9c307eecdb5ff0babcfe28b05af9bdaa308ec9e86af0acadf9cb50191a8e8c1088badc0d90bc8afece530b8a2eb03edbacef705cbfbe4fd2719bab732da030202ef00063701030302d38aedcd0113cecc2cc10d00062201018acd98d7010f92c7278e0303008940eec49dd90109acbab602dbcf030300892000110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block32 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 1672 0x501010371ac80c7698887c358c095bb509c9cb726e8bfa31ec4c69f0dfcd49705d8db934e8985d145e58ccd359d9ac52cf9a1c103c5c4ad0194a699a90183dea7a17bbaae9d07c38fe50198a3e4e10187dbf2d97fb7f9d556849cc14de0a3bd3d98b1b534f4b8b17da4e2ef7580e9eb64b8f7e35c94fedf32e1a1cb2abda8c719f5b6bf11d1bdbb5a81e7f951ddeef54195fced38f283e90181a2aea778feb5a328aa91e12701c8c611a60302008901ac000a02f801030309f0e0ef0cabcf8b11a1abc313dc99df2082c0eb22bdaf8727b38bbf29edf9db2b8bb0e92dc69f8532bbfbbd34f6e9d9419d90e543d7ff8148cddbb94b88c9d520fea9dd23b997f928aef4b12ae9e2cd379089d939caf7f53ec0d4ad40fbc2c94298f9d744d3e7f349c9c4ab4c84b2c70be8b2d30ea3a0ef1398fda715d3ebc316f1a2d119ac90ed1ea1eda520dcdbc121fa92cf24b580eb25d2b7f9277de60c8c030201a5000a08c40107fca1e912b79dc513cdccfd0aa980d905d6dac71091d6a311a885db0883b9b7018bcc830bc6c7df0cdcf79703b8aaf312c5cce109a180bd0ab7aff50192e3d110a085bf06fbb99b02a993891360f70acf51000802b701088ee2dd03ede6e90bf1c78107d0cb8d0de2f99309c1fd9f018085b70da4e1c308c5cdff04a4d28b0ca8b2a30887b6af0e99e4b509f8e8c101b6f0d90ddbcce503a8a2eb0fccfef70599d4fd1356e909da510005088901b58d9ba50131c29652fb0a000806ff010806fb0179b6b701f1c0b90196e2dd028eecdf0471830aff0304008918000606dd010da5a3a910bacded16e5a2f519facdb929e5a28d2cfaccd101f6add9058bd89d06d6adbf09ebd8831096ad8b13abd7cf2396aca326abd6e72cd6abef2febd6b32ae7b5eb2dfce0af02f8c1b7068debfb15f8c0cf198deb931fb8c09b22cdeadf2498c08127adeac52dd8bfcd30edea910fa9cae512bef5a918e9cab11bfef4f51dc9ca9720def4db2789c9e32a9ef4a72be9c9c92efef48d30c9c9af275b8909d301a1000802f60128cdc29d05fe85b113bbc3d91a9aa2ed12c5e2d119a4c1e526e2808d0492c3a107c1f2eb0ea0d1ff1bde90a722bcefbb1ae8af9f21c78eb305d6b0db0cb58fef18878c871ee5eb9b02f58dc309d3ecd701ffacbb08de8bcf169bc9f71cfaa98b20a9d8d52788b7e90b97da9111f6b9a50aa1f9891180d89d1ebe96c5259cf5d928cca5a305fce8b713baa6df1a9985f31dc8b5bd24a794d127d6c49b274ec008e9030200890eb7baeec50eb394c0f90eaac7e5e10ea6a1b8950e90e1d4990e8cbba6cd0e83eecbb50dffc89de90dfdb587830df98ed9b70df0c1fe9f0dec9bd0d30dd6dbecd70dd2b5bf8b0dc9e8e3f30dc5c2b6a70d89a9b7ff0d85838ab30cfcb6af9b0cf89081cf0ce2d09dd30cdea9f0870cd5dd94ef0cd1b6e7a30ccfa3d0bd0ccafda2f10cc2b0c7d90cbe8a9a8d0ca8cab6910ca4a488c50c9bd7adad0c97b0ffe10c959de8fb0c90f7bbaf0c88aae0970c8484b2cb0c81f19be50bfdcaee990bfbb7d7b3272ce2ce4bb302ee000c04a90117a7d481098daba505b093ed0feda59112f087c504d5dee978c7b10bb5d8d504a8c4a70ee5d5cb0b88be9315c5cfb718c8b1eb0aae898f06d0f1d7118e82fb0fd998f301bef09716b992df089eea830ba1ccb715dedddb1281c6a303e79dc715b1c39907979abd03ba83850df794a910f9f6dd02dfce8117d9f0c909bfc7ed02b2b3bf0cefc4e30992adab13cfbecf0cc2aaa116ffbbc50ff2a7972736c806e00302008947a3868dc9019eaa8ed6a529bacbe9dd0180c1d4b2b901ac8598d6e702838ca19fc3018e9cdeb2fb01e5a3e6fbd752cbe9eba301a9d2f2b3ff34e3afc7b7018beab8909301b7adfcb4c1028eb584fd9d0199c5c290d501f0cccad9b1029c908efddf5099c3c8bb7bdd87ece9132dcc06960302008903ec8c93dd0a9881c7f107b0e59bfb031a80c234df030302b0000801ef0103032c8deaab011484cc2ea603030e000601d90101dcafb3e717d599cb02a484a5935faa8af701a2b5ede902a8cdb3cd01ea8adf9525b0c4f92ec2e1ed01b4daa7d17697d39901fcaf98fd02bfbafbef7ae0e1d33c9e8d9b01c2b5d2ff0285c1b5f140e79bd50183f2fec71311b29e2aa90302008901bbdcaec5df29f7aeebe30184f8f2b7eb01b2b9d49def69c794b0f1019787f696f532e3d8a2fd60a4ba89810184c2c1c79501b283a3ad994ddf85b9a17b9fe79fa532ada7b2a75fee8998ab01baefcce4b3298acd8ab7019fbdeeddb90dd8ef83bd01848c90d6bf1309f5d3d502e9d00302008901d5000b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block33 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block32 (.cons rankNinePacked7V6component_30Block31 (.cons rankNinePacked7V6component_30Block30 (.nil))))
      17 519 0x30304030700040700072d0104010007390126e5020000030326e40413c7020100030313b20404000003030403081c000901ca01050801f1040100000303030309000801b4013af9b8d907b6a8dd25fdd6c5788894a90181d3dffd4e90d0816cd7fde93994eded1fb3a5ef71bde3d30ab7c3db5cc281bf668dcd9332cabd975191eaff1dcedb836df4cdfb3ab1bdff58f8ebe725b5dbeb2f81a7bf01818be5a31a85c5ab6c90838f52aebb911eebab953db2d8fd09efc98113bb94d565c5d2b901848d80a150c9f0a536e8a8a703a598ab21ecc69373f783f75a95bbf926d2abfd0cf0e3ff274bf007fb030201a6000e02910103036b84877881c90191fccd019efa8f047de009fb03040089000001cdc4fefd27f89bef91218d8983b91dd7bfcdcd0ccbd0c0b10996878ac502aaf49eed28d5cb8f8126fae6b48b23c59cfe9f1cda8a92c719a4c0dcdb0898d1cfbf04e38899d327d895d3fb24a2cc9e8f1e94e8d2a71adf9f9cbb13f48cb0e310bec2faf72992f493db25ddaaddef1ef297f2971bbccebcab19e1e9e1b516aca0abc90fc18dbff10c8bc48a8524dff5a2e921aaabecfd1abf9981a51789cfcbb915aeeaf0c311f9a1bad70b8e8eceff07d8c5999305fde0be9d02c89788b16db2adbb2742b4079e0302008901e6000623010cabcaa59b119bf29ae713d48695cd030bf7b322db03030089030307000303072000180101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block34 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 1403 0x301000523015d97f5f53c83b8e971e1b0a30301aecf12870303008916000a02b201030303d5a7cd08b190a111e8e1c916c4ca9d2e8fd5c132ebbe953ca38fbd40fef89143acecbb01e0bf8f0b9890b70ff3f98b27bf84af2c9aed8335d2beab3aaea6ff368bca973ae7b2eb449f849302d2d6e71a9de28b1ef9cadf28b19c872d8d84db2fbaf9853496e1d93dceb38142aa9bd513cd90f918a8f9cd21e0caf526bcb3c928eaa7f32dc690c736fde1ef3bd9cac33e87beed42e3a7c145919beb2770eb0cd001a3000a7f0108f9c69b0157f40b8b09000601aa01030304dcfdbe8f05c3ceb2d30790f09bdb07f7c1909f03f8a89ac104def98f8506ac9af88d0792ebecd102aefdd3a50395cec7e904e2f0b0f105c9c1a5b501caa8afd702b0f9a49b03fe9b8da304e4ec81e765d38c8901cca480cd06b28deaef132cf3f556cc66000803b0010805f0010184a6a5018bd58b019ab2d701a1e1bd046bbb0bbd0304170006038b010593d5db22cea1a71ad4a38d0352e60a8903030089000004b5da8503d4a6b90291bfa101b08bd526f7a5d92695f28d24d38af523f1d7a90ee9efc30e88bbf70cc5d4df0be4a19307fd9f97079bebcb05d984b304f7d0e723d29abf22f0e6f321adffdb20cccc8f1ce5ca931c8496c71ac1afaf19dffbe304d893fd03f6e0b102b3f99901d2c5cd2799dfd126b8ac8524f5c4ed249491a10f8ca9bb0eaaf5ef0ce88ed70c86db8b20ad8fa51fcbdbd90ac3f3f3274fb709ce0302008904c9d1d4cf109181dfeb11a39b86a306ee84a1bf14d9e6f9cb0aa4d094e70bb6e9bb9f0181d2d6bb06e5aadc8912acdae7a513bef48ddd0989dda8f978f991850cc0a99ca10dd2c2c2d9039dabddf50b9cdceafd67c6869901f9dfacd10dc18fb7ed05b0ab9ff910f7dbab951289f4d1cd07d4ddece90db8b5f2b703839f8dd30495b8b48b0fdce8bfa707cc84a7b31393b4b2cf14a5cdd98709f0b6f4a30fd48ef9f1059ef8958d06b191bbc511f8c1c6e101dfd2dcaf0da782e7cb138adaed992729c9f24eda0383000802c4010503aa01bba485f6ef01dd8388f0b34187a18fbb62e6a488ff73d5e5c5e10195b4e8bfa501d8f2eeb2ad1b9883d7f101c3f392b7c50698a7dd8949d6add0916bb5b0c9d57ca4f286b7019e83f4fffb02888d9f8323e79098c734d6d1d5a956b5d4ceed67a5968bcf13328b078603020089030308e4afbab7058bbecef308d880afeb04ff8fc4a708bfa29ad304e6b1af8f08b2f3908704da82a4c302edc9eee10a92fcbb9d02e19ae4950a86cdb0d102c8bccefd09edef9bb902bc8dc4b109e1c090ed01fea28fb509a3d4dbf101f1f384e90997a5d1a501d994efd108fec7bc8d01cce5e58508f298b1c10785dffbdf03acef909b06f9b0f19303a0c085cf06e0d2dbfb0387e1f0b706d4a3d1af02fbb2e5eb018efab08908b4acfcc50182cba5bd08a7fdf1f906bbc5bc9702e2d4d0d3769c9af12717efbc378702b7000a02c701030302c6bb86e101e2f9aedd1bf5fed502a3a8e6d13c8ddacf02c3c0c2cb7cbd92c318fbbabf01fd9c82ab0199daaaa702bdcbba9f01da89e29b02dde3969901faa1be95339e8e8d02bad0f68953b5ea8702dae8d28373cdc6811312b29c30aa60000801dd0101f9cbe49f02c195d0a30185b7c8ab01cd81b4af01f0e6aab102b8b096b57cd28ebd01c49bfac101df9bb6d502a6e5a2d96b879ae101b2d186e501d6b5fce7029dffe8eb62a1e0f301a9ebccf701cdd0c2f902959aaefd02b8ffa4ff1310dfb22e8e0302008913beba9c9d19f7b8e2a926e9b5eec12da2b4b4cd30bef3d7d336f7f29ddf43e9efa9f74aa2edf0836abfe6cebf70f8e594cb7deae2a0e30184a3e0e6ef0187c0a089f5018df99ed081019aeb9bdc9901a1a49aa2a501a4c0d9c5ab01aaf9d88bb701ae9697aebd1308e1f7b202f9bc0302008901d9000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block35 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 285 0x303030304000901a3010706010303030306050006019301a2dfe301d2e6a102418f08ac0304008901fa8284ba9704bec7eaf6bb039bd0aef78305e09695b3a756b5ffd9b9039afbe695dd01f884aa96a504bcca90d2c904bba0ff8ffd53e3dcd4a105dcefa9cce901f5b287918d0397d4faaf9f05dc9ae0ebc304b9a3a4ec8b51e682b0af01f488f5cec104b8cedc8ae505daf1cfa8f71333f007b9030200890303030307018d00067501080100087501058cfed30103e4a116f7030400890e000604010701000506010500030304030707000b4701030301a5bec9010180bf0ca7030300891000062d0105250103008103030700030303baf38d02fec6e102e0b0cb0370fc0bff030300891e00060a010104008104001b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block36 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block35 (.nil))
      10 791 0x3bd2a4f4bb378dd591cf2e84b5cbf729bfe5e98b05d4a29cd5018fd2b9e93b98eaaa9136d49ac7a51ffd8bd9891bb8bbf69d12af9cb0c50deacccdd92d91c0b7a328ccf0d4b71fc3d18edf1aff81abf33aa5f595bd35e1a5b2d111f5e1e69b13298006b00302008901a8bbddbd4899ccd13893f4bf1888c49b0882ec8905068b881be6030300890001880007040107000303030306000c038f0116a5a8eb1ecee6bf04c8e1e70cf29fbb26b3bea50483fbf914d6f7a11d80b4f51bf6e99924a0a6ed0a9aa29512c3dfe901abfed309d5bca71aa8b7cf22d1f5a311ba948d19e3d1e108cbf0cb13558409aa03020089000008efc3ff0143de08a903030089640008048f0101db988b04c5f19702ace2d903a5d5dd018cc79f05469f08bd0303008904c1ccc9f1df1283b68d85bb0892c8dfacf3039a9288c0cf0fb4c18aa39b0abc8ab3b6f74b9d85deaf0e8d86c8f28b0bd0eb9dbbf906d8b4c6cfd50fa1e7b2f78d0aa9b0dc8ae90489bfc3edb511cba987819107dabbd9a8c902e28582bca507b588aad0ad02bcd1d3e4890b8684c08bc1068dcde99f9d12a7fceb81e90dafc69495c503bed8e6bcfd1180c2a9d0d90ec4a6fe9ac709cbf0a7aea31295a393d5db0d9cecbce9b706fcfba4cc830284c4cddfdf0acdf7ba879705d5c0e39af30399a5b7e4e110db8efaf8bd06eaa1cd9ff501f1eaf6b3d111efefe4fdbf0cf7b98e919b0abb9de2db892737fa07c8028b000601830101b30197008203030303040b000501ee0103030194018b00822882d8cff149c4faa7ad16f8dba2a538bafcf9e10eb3dccbbf2ff5fea2fb72fac1d1f31eec80f5af50e6c6f6db72a8e8ce973fdcc9c98f619eeba0cb3797caf2a958d9ecc9e5268dcdc4dd47cfef9c991dc8ceedf73f8af0c5b31583d09791130ccfd928d56d000671010500000043d9e4cdcd0183f0dd9e9970ccccefb11d91c3effd3d9d8098a37db3f8e8ef6a8fe8ba8716d4dfbad330a3b7adcf70baaffe9b5d969fcfb309db96cfff29e6d2f8a569fdcbc8f156d9bb9a89039eb29ad523a9eec2fb63c0e793c70183cca3bbed130a878a24a5030200890303060003030676000e0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block37 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block36 (.nil))
      9 599 0x403040304050007040107000303030306000d02d501f901a6008202db9c81c95ca6dfa502cfa7c3dd50b2a1b902c9ada4e74ab882c302bdb8e6fb3ec3c4d702a5cfeba326dac8ff0299dbadb71ae68b930293e18ec114ebec9d0287ecd0d508f7aeb10281f2b1df02fd8fbb01fbf892e91372ee0a8860000a02df0115b8b9e5015bc008fe030300890d000803c40102abebe904a3eacd63f9a302faa68f0485bcc5055ef10993030300892ba1b1853092e5b939f5cea13ee782d50ded8cd912dec18d1cc1a9f521b2dea923ebb8c328dcecf732bfd5df37b18a9306b794970ba8c8cb158bb1b319fce5e714ffc7bf19f0fbf323d3e4db28c5998f40fc9f9345edd3c7069fc0af0b90f4e30dc9cefd12bb83b11c9dec99218fa0cd39c6a6d13eb7db85489ac3ed03dafca10693d6bb0b858aef14e7f3d719d9a88b1c9282a52183b6d923bc90f3274bcb089501bd000601830102c601a7008203030303040b000501f101030301ec0198008239b5ffc6eb30fee488bf2090ad8be717d991cdbb4ea5f588a545eed9c9f93580a2cda12cc9878ef502b4fdd7996fcec4cced5ee08dd09556a8f291e917a4f398d30eedd7daa773d08391cf6b98e7d3a32c94e8da8d23ddcd9be15aaab0d6cb131186b02bf26d00067401050000002bd586b99f0192f1bee1a33a86ac91ab0dd0e2e9af018b87ffe5b15ed2b6bdb505e7a3edbd6d83dc95c122c9ef9dd50189e6a7c5d930fb94f5e104c5cbcde50181fce8c9e755c79fa1eb0190ae8ea1f363f8c4f9f74ddde0a5f921a896fdfd0b8db2a9ff130dcac02796030200890303060003030679000c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block38 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block37 (.nil))
      8 927 0x303030304000703c3010701e701029601ab008202898f87a305c0aafd974d8c96ff0484a88cf305dff687ed03a6a6d4e104a3f397c901eaa3e4bd01abedb78104e389acf505e0d5efdd03a786bcd10582d4b7cb02c98584bf03c6d1c7a7018d82949b02e8d08f952f80dc89028aced783130180af0aad69000a05b00101a5fbb0f703fde7829b01fccb80e304d4b6d2870680acbad901a7a4e7fd06d6fc8ac501fdf4b7e953a8869d03ab93d7c101a9f7d6890481e3a7ad05add98fff54d1bda30684a8dfeb01aba18d8f02d796f5e105af82c78506daf8afd71366a1099f62001005b601030301e6019b008203031cf4e7c34aab98af35d7fee5036a8509b5030300890000000006e097b743ab9ff331e090eb28fac9a742afb3d339c9ec8f27fedd871f9995c33dbed9e134d9929d238e83951aa8bbd133dda5fd2af7deb919accfb110c787ed209abeb517b4f6f105e9e7e942b4f0a516b98ad10dd3c38d41b9848538d3bcc111c8b0df08e2e99b3cc8aa9333e2e2cf07e6fcfb44b285b732e6f6af2a81aeeb02f6a3893fc1abc52df69cbd2590d4f943b699973ad0d1d313c5c5f12754bc08b301c4000602800103ea01af008203030303040b000503dc0105f4c49bd0df01eee5a2a0bb01a2fcba87f304dcf2cb9fcf06ff978c869b02f9b892d5f702adcfaabdaf05e7c5bbd58b03e4d5fefcf9079ecc9094d506d2e3a7fc8d02cd84aecbe904efa8efb2b569c9f682911de18de9c903d7d79f81a50784ced09dad02feefd6ed8902b386eed4c105ecfcffec9d4fccb68ae90489c2c7a2c503bdd9df89fd06f7cff0a1d904f4e0b3c9c76f81ba99a32398d280db03dd8ee398b705ffb3a3ff8301f9d4aacedf01adebc2b69704e7e1d3cdf302e4f296f5e1069ee8a88dbd05d2ffbff4f501cda0c6c4d1078a8694b4bf0384a79b849b0181b7deac892729ab05f001ea00067001018d79008244e1b6d79962d5c5a1b528ed8081ed46e18ecc891af2e4d79738e6f3a1b374cf90b5eb1cf2bccc873ce6a38b935adab1d5af20f1ecb5e73ee5fb808312f7d18b9130ebdfd5ad6cd3fce9e514f7a980815ed9e1bf8f06fd8dd5ab50dfc694b9131387812d936a00067201050000004ca7cf9dd5099e97e68116ddaac6d967a5f4df8545e199839b02d7e1cbc71096f4ac9f60dfbec4cb38d4accea701899cf6e6d3038a87f7ab53d2d28fd7328df6b3ed0182d6c0cc99019095d3acf14d8c9bf59d2bc7c099b37c908ab1df5acbaed5f5130f96f828a603020089030306000303067700080101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block39 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block38 (.nil))
      11 741 0x303030304000802cb011ac599fb34d8a1cf3491a7d719b7a68b26c0e9f50be6e8a90b9feeb125b2f68509cb80c923de889d23978ea508bd8cd915c6d0c32fd9d8972f92de9f14b8dcd321c2a0bd06e89ef113f1e2db1345fc07b75100057d0108058b018201a0008203030700066d0102b0c8e8a709a1cbde8b06c1c6d7d30db2c9cdb708ca85cfa90fbb88c58d0cdb83bed50389fbc2b904baf4abad0babf7a19108cbf29ad90fbcf590bd0ad4b192af0183a996930ee5af81db0594a785bf2be387b1079ce5fd9502b4a1ff871339e606e00302008967000671010596ea898106cac5e2fd0190f7ddf502c4d3b7f107af8481af41daa2ab03a991d6a304dcedb09f03beb2b98b04f28e938707d9c5c6ff6c9be7fb05d6ccb1b9078aa88bb501d0da86ad0384b5e0a907eee6a9e70181bccae305ebed94a1130ab1b820b10302008904030700046c000f100107028a01070a010802ff0108038501065d01040304f8a39513f7d9c115c9b999089be2c50fdbbddb02ade78703ffc6df12fefd8b08f4e5e717f49c9319c5fbeb0c98a59713d880ad06aaa9d907fc89b116fbbfdd028e8df3118dc49f18cd9fb51370ab09c1030200890000000004030799e1810159bf08be03030089000005a4d5dcfabf0180b38085c369e78eb3cb04f7bdf9d6cf06fea9afa89102da86d2b39502c3bae0e19d06d191cc84a101ffd78bebb5068dadf78eb905f6e285bcc101d2bfa8c7c503d9aade998707e781c9bc8b07d0b5d7ea9303ac92faf59705b2feb0c6d9018edbd3d1dd0395c789a39f1334a306be01e200067b010701000501950150c3eeb8f901d586f5a49501a4aedfc0cd02a8f1e6abe931b586a7b701b5f88d92d301859ff7af8b0289e2fe9aa702acf5d9beb377dabcefcf4782a78c8701cbc5adf7a3028de6f1acf158cbd4de8d27f3befac501acb6c5e5e101eed8899baf39bceccccb7bdeb08299132be505f703020089030302df019f7900060e010000030302cc019d00820303070003030611000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block40 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 750 0x63001040308000005000504fb01dd02000003030183dc0441ef020100030341ee040415000601f8010503c6010901e801028401c4008204f7c68ddb0393db9def05bcf0e79703d985f7ab02e790bfb50183a5cfc903acbb98f101c8d0a98504b790cbe902d3a5dbfd04fcbba5a50398d0b5b902a6dafdc342f08dd702ec85d6ff01889ae79316a5af9d04a3a5e8b103b1b0b0bb130180eb0bea69000703dd01056f0107a683e1cf12e6c0934e92c59b6be8c7df04d38d9b8104f0e39dc505ac8fa2cd05c9e5a59106de93b1e506fbe9b4a906a295b123f897f5048b9ceb9704a8f2eddb04e49ef2e30581f4f5a701b8a6a4c901d5fca78d05bda0faaf136cf30ac75f000c03e4010801af0103033890cf9b37e98be7379a84ff36f2c1cb35acf0c73585ad9334b6a6ab348ee2f733fb819d33d3bde93384b78132dcf3cd3197a2c930efdf9530a0d8ad2ff994f92bcfe5a12ba8a1ed2ad99b852ab1d7d128ec86cd28c4c39927f5bcb127cdf8fd27ba97a32792d3ef26c3cd87269c89d324d6b8cf24aef59b23dfeeb323b8aaff23a4c9a522fd85f122adff892286bbd521f2d9fb21cb96c721b7b4ed2774be0ae003020089000001a900061b012982f3ef02aacd8b24add9d9035ce509cc030300890000000003030aac01ec0082030303030426000702860101f487d713f0aa930fc2d3b103398c06db03030089030301c3018b008240ab9bb7c12aa483bcbd73e6b5fab55ddf9dffb152dbd281ef3cd4ba86eb10c68a90e3708fd4c9df01ebdce2cb61b5a79bc735a6f7a5bf1f9fdfaabb149c93acf973e5dde5f547d7adefed31d095f4e926ccc9f7a710c5b1fca305c1e5fee1131aa8f133c7018200067201050000000183a1d49add0a968ee6e93fa3879f8159e9c3bb8d1da3e0e19337ea9cfd9f6cf795b5b70187bdd1d1c378cbfd8dff019392b9aa8b34cdb092a34f93ecaeaf12ce89d4b52d94c5f0c162a1bea8d97ce7fac4e540a297eaeb5ae8d486f71ea2f1acfd1314fbd82e82030200890303060003030677000c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block41 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 1078 0x303030304000504dd010a01e901f301cc008204ba81eaed019eb9a4b95893c0d103adb6a39d01dfd2808304b4f4e2cf03eecefee75386b8b3029bddd3af04f180b5fb04aadad293018f928bdf05b29991c50296d0cb9101d0aae7a904a5cdc9f502d7e9a6db05ad8c89a703dfa7e68d1376f20ca767000c06cf014eebe5d907b3bdf506a9b692ad05e1fdeac901e5e884d7019eafdcf30fbf8dab06f8fa89c70493e0c2d303cca89aef02bdb7cba701f5ffa3c305aadce1d104e3a4b9ed03d4b3eaa5038cfbc2c106c1d980cf05faa0d8eb01fe8af2f913669e0afd61000c06d4010801b50101e901b90082030332a6dbad02fcca811fddc9a92e8e88fd38a5f6a108fbe4f525dce49d348da3f13ba5c3db0bfbb2af28dcb1d7378cf1ab03ca8dcf11facda32edbcccb3d8c8c9f0fc8c3b71df9838b3ada82b30baff18715c7deab23f89dff02fecca711af8bfb18c7abe526f7ebb905fe99e114aed9b51ec6c6d92cf786ad0bfdb4d51aadf4a921c694932ff6d3e70efd828f1dadc1e324c5e1cd32f6a1a13a8ec18b276bb90b9701a9000601ad010601ab011fbfaf9930e79d9d228885a50280ffa92799b1bd0792abc129e287c909db81cd12aef8cf23d6e6d314f7cedb269fbcdf1a88faf32bb0e8f71cd1d0ff2df9bf8329bcffbb09b5f9bf2c85d5c70bfecfcb319781df118ffbe302b0e3eb13d8d1ef1cacc8f12dd4b6f51ef59efd309d8d812486cb9503ffc59926cfa1a106c89ba50f9c92a720c480ab11e4e8b3238cd6b72be0cdb90bd9c7bd14adbebf275be00901a00005028701051401030ab0028d008203030303040c000703e00103db8dad96f115f6a1bbd503e19ed9899d1c87cdae8103edc1b0edf528aaa592d903f3d2dce0a12ebbd1858501a1a5def8b70386f9fadf9b01a7b78aeae3038d8ba6d1c701b3d9e2cfbb0399adfeb69f01b9eb8ec1e7039fbfaaa8cb01d8c1e9fdc303be9685e4a701ded395efef03c4a7b1d6d301eaf5edd4c703d0ca89bbab01f18799c6f303d6dbb5add704c9c5c3a1890184aeb7c5ed04cfd6ef93b5018abfe3b89904dbf9c6f88d0196e2bb9cf104e28af2eab9019cf3e78f9d028fddf582cf03f5b290e9b30295efa0f4fb03fbc3bcdbdf04eeadcacf9101a996bef3f5029c80cce7a727379d06fd01eb0006710101bc0191008248eccc9c975e8cc8a0bb12fbddf583289bd9f9a732ebd7fbb9488bd3ffdd72cbcc88a5129ae5d8c906e9efb9fd1c89ebbea146c9e3c6e95be9dfcb8d66b9ddcd9f0688f79dc330c8efa68b45e8ebaaaf50b8e9acc165d8e5b0e570a8e3b2f71319bacf35d16b000672010501000576016bd5dae09b2db285f0af44bcdde0d7069988f0eb7ad9a088f53cb5cb998953c0a389b1159cce99c5058ea98aa95abcd5eabd71c7addae533a3d8eaf91491eeb38369c09b93970180caf383bf42a79e93d32395b3dbdd78c3e0bbf159b1f683fb1315838e2fef03020089030306000303067100080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block42 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block41 (.cons rankNinePacked7V6component_30Block40 (.cons rankNinePacked7V6component_30Block39 (.nil))))
      19 1235 0xc059701388186cf14a2e98b2289b5a353ce9eff4bbd99eb27defca735c5c8bf11e7aafb2ac9dfe906ebc2a514d28ebd4696f8993e85f3851aa7d5c1288ea1d904b084950fdb929d419ffbf94f86c8912ba8aacd2397a5b954dc8f950d9fd48d3ee4bde902a3ebb733e8d59341cfa1ab1df183e715dffed347a4e8af558bb4c731ad97834a8fcbf126b1aead3497fac510b9dd81299c91ef05bdf4ab1ea0a9992750f60a9301a1001805970107abe5898b0cf7bebb97188ef19faf0387d0afbb04af9587f709faeeba831592a19e9b0b80aea7109aaa98ad15e683cab906aabc8cd10bf695bedd0d9dda979912e9b3c9a503adec8bbd08f9c5bdc907a4ba94f10cf093c6fd1887c6ab950380a5bba104a7ea93dd09f3c3c5e9158af6aa8103d5ba8d1092ffa49315ded8d69f06a39198b70beeeacac30d96afa2ff12e288d58b03a6c197a308f29ac9af1981c4b3b503faa3c3c10f91d6a7d914ddafd9e50a99dfa1eb0fe5b8d3f705a1e89bfd274990099c01c6000c03b90108fdb784fd04abdbdb9108b1e298b903e086eecd079ab8bfb102c8dd95c506cee3d2ed01fd88a9810cfdd7e58b08abfcbb9f0cb282f8c707e0a7cedb0b9ad99fbf06c8fdf5d30acf84b2fb05fda9898f07d4dc94a7038380eabb078987a7e302b7abfdf705f1ddcedb01a082a4ef05a688e29754adb8ab0bd4fcf4b50783a1cac90b89a887f106b7ccde8509f1feaee905a0a384fd09a6a9c2a504d4ce98b902abe0c3c30b83c2aad701e08bd6ff0ab7edbe93088effe99d03bda4bfb10194b6eabb2711a9f02c9f01c8000d059801090e0107000403000b01d1010801000604fa010701c10105ab0401000003030309000901b9013693d2ef62a0ebeb34edd08360fae8ff32a1caab5eaee3a730fbc7bf5d88e0bb30a8c6895cb5df852f82c39d5b8fdc992cb6bdc558c3d6c12b90bad9579dd3d524d2acbd50dfc5b923aca9d14fb9c2cd20e0a3f94cedbcf51fbaa18d4bc7ba891ee79fd74af4b8d31dc19ceb49ceb5e71af597934782b08f19cf94a745dcada318fc92f14589abed17d6908543e3a98117838ecf4390a7cb16b08d99274aa4088c0302008901a500080c010303040304000803ab010a93bcc5cb0bc990d5d70eb4b8f5ef0fea8d85fb16f6b1d6b718ac85e6c31b97ae86db1ccd8296e708b7dc8bed09edb09bf90cd8d8bc910e8eaccc9d159ad19cd916d0a5ace519bbcdccfd1af1a1dd8905809b98b106b5efa8bd09a197c8d50ad6ebd8e111e390a99d1398e4b9a916848cd9c117b9e0e9cd03a4baded304da8eeedf07c5b78ef708fb8b9f831087afefbf11bd83ffcb14a8ac9fe315de80afef01c8daa4f502feaeb58105e9d6d599079faae5a51ceaa580ab1e9ff990b70a8ad385bd2744d407ae0302008901cc000601d70103eebeefbd0fd0bdced112a4aaf9f9099699c68d05afe2e8f11191e1c88513e5cef3ad0ad7bdbfc10690b4e5cb11f2b3c4df14c6a0f0870bb88fbc9b07d1d8deff13b3d7be930197b4d6bb0cf9b3b5cf0ad4a0d1e701c68f9dfb0499fcc9a30ffbfba8b70c95c4cb9b0387b397af05dba0c2d711bd9fa1eb0cf696c7f503e885948906bbf2bfb1129df19ec50eb7bac1a905a9a98dbd07fd96b8e513df9597f90f988cbe830689fb8a9708dde8b5bf14bfe794d30ff8debadd06eacd86f102a3c4acfb270cab9723a6030200890303070003030701d4001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block43 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block42 (.nil))
      11 620 0x303030304000c02ed0102d2e6a70164890cec0303008900000ffe9c828b03b7d781dadf029b8e8eec8701cce9d5b4db03a0d688a18502d2b1cee9d901b5e8dbfb8167c4a2c3d501d68ba2bef90187e6e987cd03e19b95a8f50392f6dbf1c970e5efcdf322c1b696c702fbf5e2b7ef02add1a980c30bc0bcdced03b399a2b5c1019188b691eb1358880bbb0181000703d5010901de0101d101c10082030335f7e68716a0f7830fcdb2fb28d0ddf734ad80e314d691df0e82cdd72785f8d333c7ce9113f0df8d0d9d9b8526a0c68131fce8ed12a5f9e90bd2b5e124d5e0dd2ee79ea50f90afa108bceb9921c096952d9cb9810dc5c9fd06f285f51ff5b0f12cb786af0ce097ab068cd3a31f8ffe9f2aeca18b0b95b28704c1edff1dc598fb2a86eeb90aafffb503dcbbad1cdfe6a929a1bbe709cacce3168ca2a12764ea0bd60302008901ad0006280109b5c9ab0ac297b721dfe2bd03559f0ab503030089030309c102c20082030303030422000701fb01030331d1028f0082030301b1019700824dcef3fbc507dbf090b16797ada28921a4a9b6f5399398dbab68f0f7a49752dbd281ef0ce8ce96db109be29af73ff9c0e3e329e49bc1bb59c1fa8aa771b0e9aedd2bbde5c3c915a8c0a1a145869eea8d5cf58e8ec317828aa3af2ef0f9c7e51317f6cb37fe750006740105010005780125fdde97d173c892cc8d7b8af9e5853583acc9c15be8c6e3df15e0f9c89b1da3e0e1936aee9595cf33ec96abfb0181b6cae0b70188f9b1f9af42f1e4ddeb69d6fef88923cfb1dcc52b9298f5bd78dccda9f90befe5f49759ba9aa8d301809fb4c2f11313d4c431fb030200890303060003030673000c0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block44 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block25 (.cons rankNinePacked7V6component_30Block24 (.cons rankNinePacked7V6component_30Block22 (.cons rankNinePacked7V6component_30Block21 (.cons rankNinePacked7V6component_30Block23 (.cons rankNinePacked7V6component_30Block34 (.cons rankNinePacked7V6component_30Block33 (.nil))))))))
      22 548 0x303030304000801b10114cfc6d928c9e39d50be9ca50f95b1c91dd5b8fd31cfd5c104a187a9189ba3ed2298b28f3692ced308e480bb1cde9cff2b9ea4b33f98c0f711e9f2df25e48fa33daa88fb51a4a5bf23f5d7a737eff3eb46affb9f058790c32cfbc9cb40f5e68f4af2f4b109ca89d531bec2dd45b8dfa153f8e6d512cffbf93ac4b5814ebed1c50398d8c71792f58b3f87ae935381cad707dbd1d91bd5ee9d25d2fcbf2755cf09fd01a1000b028f0107029f0101b0ace50288d49901a98a9702b4e7f301d59df10572c50b93030300890000000053bef154e0fb0250b909890304008930000801d5010d86f5abfb01ae84aac704cf9cc9df069fe8d9ab0189a896a702d9f4a5f305fb8cc58b07cbd8d4d708b3fedcbd0a84caec890da5e38ba101ccf289ed09dfeed7e90bb0bae7b501a895f5cd02f8e285990cb7cecec15eddcd8d03fff5eca505d0c1fbf13a81b8ed028acdc8b905abe5e7d106fcb1f79d07e4d7ff8309b5a48ecf0cd6bcade77dcbacb30990c7faaf0ae19489fb58ef989302a9bba7df0391e1afc504e2adbf910883c5dea909d491edf50abcb7f5db0c8d8485a70cf5aa8d8d2711d9b92bc2030200890303070003030701d0001401010d5b0148c70401851d04460b02083f0911070716030e050100030324a304031c000837010403080004030807000729010080030303030600061a0107df020005080107de04020005000504010303080300070d01030306f104010600190101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block45 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 95 0x2030403000510010c470104000203000002c183f103ccecd503e493bb0492e18704aa87ed057d950fac03020089022400072801110101050401020307000303020300000403000d00121a01050401020306000102008108000d0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block46 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 50 0x60a010610010303040004000914010704010700020300070601020300000303040002030000010200811000190101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block47 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 216 0x5018901083601c390a5eb36deb4970184b9b8d901a8d492d155d3bdbd2c9392f301a3aec1ff79ee97b50801bbdb11cb290006370106019b01019588dcff01baafe49b7991f7c501b18897dd01cd83a7e96feaab87018be5bb932eccbeb10801a7c1118a2b00054201070a010401000612010704010700020303030407000626010349a5998313edb6af33b2a2c121caaca5418f98b7050188eb10860302008900000203000002a6b0c90bbcb7d104ec8fc103e9bd9b09b79385050182a60ffe030300890203000003030700010200814f00210101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block48 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 183 0x20326d880f335c7af9f0cf2d5d13cff86b514aaace70501d1bc11fa1c000b01940107520134b1a9b53cc996a911bb8de740d58ce315c784a10501bdd611d71a000526010742013ca2c1a10fdd94c5439de38b1ce8989709cdb2dd0501a9a111961a000a4201040302030005000504010203070003030600062e01040100052601020330ae8fe30998efcf2b83bba11dfcb0c53fe6fc97050183d410880302008900000203000003030700010200812e00230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block49 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 71 0x401000710010a3c01100a0104030400040006060102030003000504010203070003050007060102030000040304000203000003030700040300000102008118002b0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block50 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨179,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 67 0x744011110010a0a0106100103030400040009140107040107000203020300070009120104000200060a01070003030203000003030000010200811000310101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block51 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨173,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 152 0x860010ca4be9730b9b8b3048c94dd24a6d3f134b3f3bb0501d1b512ca1a00062601073a01bd91eb0ad2cde716c2d4a92ea2e1ad3a92e7ef0501baf0128519000a440104030203000500050401020100053a01060a0108320102032aa291b93bf5a29d3eede58344deeacf47d7adb5050191ae10f1030200890021000814010b080104000203000003030700010200810e002d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block52 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],173,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block50 (.cons rankNinePacked7V6component_30Block49 (.cons rankNinePacked7V6component_30Block48 (.cons rankNinePacked7V6component_30Block47 (.cons rankNinePacked7V6component_30Block46 (.cons rankNinePacked7V6component_30Block45 (.cons rankNinePacked7V6component_30Block51 (.nil))))))))
      24 226 0x203020302030303070000000c0006360104030200060a010301000970012e91d0a913e2fded22f6d59b06cbd4cf15dfabfd0501e7a212ee1a000840010e01af0103037ae4d4e90193aa90ed72cbb7e30190ccb1eb318e85cf6fedd8e110afacc54f8effd70801a2ba10e903020089002f00070a0104010006100105040102030700030304000203000002c5b6a502a3f9d903d0a2b702939bb303bfc491050184db0fe72600082d01038bbc8b0aaad28f059dfb9102d1eea107d382bd0a93cccb02c6abbf0586f5cd087eaf0fde03020089020300000102008131002b0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block53 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨163,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 226 0x30313c1c7f501a3d793a942f3f7877789eecf36c7dbe316a6d2ad018afedce16addd3ab0801c6ab12cb2a000c78010401000612010604010540010303040300075c0126e886e12495f2853ac385cb22ece7d73999fb9d0501a28311bb1a000c5c010403000004000a5001020325e7e1af3a9adf8b3dcdf48544b49df947e7b2f305018a8910eb1c000a260102032fcfbcf91f93dfbd0fefe9d33cc3e3bf2d9fedd5050183f510d303020089000002030000030307000ad9d6b704b9a9d903c8c7bd08f891ff047ca910b303040089020345000806010102008104002b0101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block54 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 263 0x20304030006120106040105620103030403000772010bd082df3484e7fb03f080f527a785e93982c8a30501a89c11e51a000a720104fbe1e904fcef8104fd86c504fda5f504fdb5cd04fdbdb904fdcd9104fdd4fd0801a09611dc030200892a00084401020333bdf2b728e29bb502018fac1194030412000a018101309eaf8729b0a8c340b1e9ed25f9a5a13cfae6cb050188fa10fb1a00065b01062601070007e3d3b506c4a3c90a87c68705f4cbd309b7ee910501818910db03030089020300000303018f94ab955e87aae17c83c6ff57d789af01b7fbffbb75d3a5cd01d5f89bd90193cfc1eb087cbd10c303020089000002030000020307000102008161002d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block55 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block54 (.nil))
      18 234 0x18cdeee2e2c757f3d88fa8c31da6c8858dc1030e8704ad030200890403071e0007460105d8029f0082020301e701ca00820e000514010f12010301000d120105520103070003000c4201020303af028a00820303050000000e00086a010403059dc6f10882bfb50791b6bb05afa4c704be9bcd0501feeb13e61c000642010640010203030304050007360101919c9ae7019cacc6e367a780ed57bd9bc501a1f4dce122b7d5cf6cef96eb01928af7b90801e6e013c003022c0008280103031ca9858901a1e381ad43d0f39335f6ab8f0186adf1a50501cdf512f8030300890000020326001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block56 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block52 (.cons rankNinePacked7V6component_30Block53 (.nil)))
      18 254 0x1989eecc5d5f926bdcafbf5fd4ba3d6cde9ff030dc504a318000601fd01070100073e0104ee02960082020301de01c600820e000514010b120102030303030307000000000b00070a0104030400040008460102030387028200820303050000000e00066c0107def6e308878dff088de7990896de91089b99cd089db7ab08a1f2e708a490c50801f5ba13b7030200890203000002030303043300053401030356feceb90cee88fd018efb8d930191bde69b3da2bcbf68d1bdf114b694953fe595c70801dea11392030200890000020332001301010b29010182f6aaa78b4d8083fa977b93bf94dd030caa049302ed030200890403061e000a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block57 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨149,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 139 0x20307030005018601030302030005000f320102d2e9e7a94991e9ad01c0c694cf0301a8e312981400065001000100081801060a01071a01030304030005100103010006360103008103000826010e8dbb9510b2bbf104d9e98735e1b58b2a88e2a10501839510fc0302008900000203000002030700020301042c000608010102008104002b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block58 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨149,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block57 (.nil))
      16 166 0x5180105140106000003000b12010522010f1201020304030705000b1201020303030303050008000c2a0105f292b90792ebbd07adcfd307e397ff07fdfc9505028cc214aa1a00063201083001030304030007260126ecb3bf2eb78e9b2fd8f2d5329cbbc933bea0830501f39214821a000a260102032dabe4e31ba9c4ff0f8ecca12df88fb521dd96d70501d8fd13b803020089000002030000040302032a001d0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block59 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨139,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 68 0x20302000c3c010301000a1a01071e01071001070601040302030000030700050e010b1001050c0104030403000508010203070002030000010200810c00350101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block60 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨139,1,false⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block59 (.nil))
      17 91 0x3030403070500152401065c010701001f1201020100083a010928010680eba107b2c2cb02029feb15860304008912000a1c01030306030007120102030303040306000000000b00050a01020304030400020308001f0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block61 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block56 (.cons rankNinePacked7V6component_30Block55 (.cons rankNinePacked7V6component_30Block58 (.nil))))
      13 130 0x2030203070500071c0108a402cb0400121c0102030303020307fd02bf0082030303030611000a6201051c010701000901010a48010203060003030403020307c902ae008270c0d599cd09d0e3fda15d9f8d9f8b0332ec089203020089718d839b0aacfce75cb389cd0302e3f915c6030200893e00080a01020302000f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block62 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨131,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 195 0x2033296c19f25ae879b35dcbad51ef9ea992fa89dd30501bffb13b31c00054201081801060a0107340103030400040005780105440134fec4e10de69d853b9fc3cb19b28ad708bbae9d05019ad812a51a000c440109a3a4852dcbedb702019597128c030410000c2a01020312eec79d11b1da911bffcdbf319bb49b3be9a7c905018c8511f31c00052d0105120102030700040302030000030304000203000039b6c4e70893c2e3298fbfa10375841183030200890000010200812d002b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block63 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨131,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block62 (.nil))
      20 131 0x203020300050101122201020306b302bd0082020302aa01f100820303061300077101095e0109220103e8c1f30482aa9f048f9eb5030294c715ac03031400061e0108320106d3dde3059586e10201f6e514de030400890000001500051e01040302030005000504010203070003030203000002030303040002031200230101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block64 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨131,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block63 (.nil))
      17 108 0x2030203070500082401fe03870082020302fa028b0b000724010d40010303020307f702f6008202030384028600821200051e010b1c0103010005320102030203000601010306000004000f12010301000b1201020302030203040307090005070102030200190101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block65 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 302 0x3010005019c012387e5f327cecc9f31f7d4d10d9a99b517c3a1e70501b19b138a1a000c01ac01030301f0bebdb501eda09aa901ebd188e30301a9a712ee170006018901000002000601de01070003a1ef9f03fef1fb048eb2b504adb3a904bcf3e305019fc812ca0303008920000627010fd2e8cd569884a10180edaaef1cddac8b47b2d2d9050199f112b003031d000c3a0102033090bc890180f1f0cd018eace48321fed8cb01a9a2caef2fb9cc8101b6ddbea53cf4bfb7080190ba12972c00053101070c0107000403040500052501020332d6d2a515dbfed910f29bb7079ed4f302b4f1d1057b8611ac030200890000020300000190b1a58b019dd1e297019fecc1d901a4a280dd01a6bce09f0578dc11a503020089020300000303040000000102008155002b0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block66 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block65 (.nil))
      19 249 0x67c0106d902ca008259c6ae93f513f1f39ae931e2c7dea3032d8008a90302008901c1beabb306d79bdf01b48ff3f50302bb8416823200063801096001067201092a01079bb0f505bcd9e90597cba704cdaea304a89fe105029da215d7030200891e000c2c01020303f002b3008232c6d0e13e89ae8543eadcd70301fec815871a00064601000002000842010401000612010704010700020303030407000726010e80babd159ffdd1289fd3bf18efdf9b2befb5890501cffa13e41a000a33010203018db086a30ebba68f64f898e16cceaef970b9ba8521d2ddcb25bde8d7788fd09d0801c68113da03020089000002033100230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block67 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block66 (.nil))
      17 176 0x2030403020307f70387008266c4cec3c71ca8a0c1c32df48dc0c10339ff09870302008901adb7f8f10288f7cad501b1a1a3c7030395ff17fa0302008900000040000b41015acac2b0c3f565bedfd18ae921ea9ff0aea30311b004ec030200890403071e0007460107db02ee00820203029e01e100820e000514010f12010301000d1201020303030403070700091c0102030303020306f402cd00820303030307110007090102030200170101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block68 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block61 (.cons rankNinePacked7V6component_30Block60 (.cons rankNinePacked7V6component_30Block64 (.nil))))
      17 74 0x3030203070500093c010701000e3c0106010106260113500104030203060500051401020100131a010701000c14010912010203020303030403060900050701020302001b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block69 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block68 (.cons rankNinePacked7V6component_30Block67 (.nil)))
      19 144 0x742018203f20082020302e302a9008203030710000f018b0105420105340103030403070500092001061a010303020307d503b9008203030303070f000d4f0102030203070002030403020307d8039a008240d2a8fbf90cd2dfebfd27ace9a3ff033988099d0302008919b2e3cf3180d3eb01c29ddbf903038fb818b40302008941000a0c0102030200190101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block70 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 330 0x6eae5fd0699dde504f7cdb504a6c59d0401b3a613eb030400891a00083601030371e581e35fa4cfaf5c99f1d121e8d8f95684b6951eddfb9b52f9d8b71bd39dbd0801a8a713d028000d69010002030403040600075b010a86f4a72ef2e7c303acfc8d23c0eee133cae88b05018faf12dc1a000a350103030195df93b9018da9d8b56df5e19b0885929b2f8df2e7019cd3ab990fd9fbcd7d9fb3ff08018cd312d42b000a260102030796c78d3794ffd12af3f1bf12b1d59b0690c7890501858012c50302008920000601870158aeecc33bcfecef509b8b8179b1c7a5018dfce5b7057d8e12931a0008210141e0a79148bca8b515f5b7db4beaa98719a3b8ad0577ac11fe030200890203000026c096f3188cf5df2bc09ef503739e11dc0302008904030fe2efe11dfa8aa509fe83b7036e9011c903020089030303500011120102030200270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block71 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block70 (.nil))
      21 185 0x203040300091401060401070100050a010401000a6c010304ed02db0082030305000b000a2a010403069396910489eed505b4f3bb088afd8709b681ed0501e6db15a21c00104e0102030be3d0990c8bd7b503f6c5b324f394d71cde82d50501cebd14cc0302008920000624010203030302c0ddc09702b6b6f6d367bcfcf10301c5a214ae03020089000000000203000003030700069983b905d7d88704d581a30493d5f10401b9f514870304008902034400270101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block72 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block71 (.nil))
      14 193 0x614010301000d1401067c0104030703000d66010303020306fc03a80082030b00085e010d5a01020307a503a40082238ac58bd74ecbbfee9364abfd9fb10334b708fd0302008927b0e9e101a9ae9b8501eaacf3d70302ef8717e23400074001091201020302030203030307000a000c2a0106a1d6d707b9c19307d2e89d0885b6b1089eddbb0502ccaf17b41a000c2a010303040305eecfbb08e9edc707ecbee905f1e1ad04f4b2cf0502a8cd16dd030200890000000002032800150101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block73 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block72 (.nil))
      19 228 0x20304030405000820010701d90106b403f80082030308000e01df01064d010203070300084b01dd03eb008250b2c6d4c33caaf7ddaf32a790a1e50332cb09fa1900054b01fcafafd501b8b39dc90196b594c30302e2931aad140012490103030403020306f603e100823e8ed88dfd5de3d79f913ecce7afdb03339609e30302008901b1ccb1eb4c8eb9f719afbdfd0302e69f19ee03020089003c000d430112dec599dfd761e5a89686934abe92a68bb103149f059d0302008904030700020303030203078f03d300820203028b01f300820303073600090b01020302001b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block74 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 325 0x2030700030375b397b11ca9b0d55ab982fb46d3a5833ce0b6870184e2f7a97af088ad28fad88f0801b28e14982d000c670107000203040304070007590110f28ced27b9e1c105d0d9cf32ddcbeb10f4c3f9050197dc13a11a000c590170c292e3309caccf5e9ebd812a90bad91089b9c55892cb8b3e8bc9f7018694dbbd080194ec139927000a260102033886a7c707cdbe8312d7b7ed28ebabc133f5a5ab05018ce0138a1c000a35010303568fcca1728495851cdac48b019af0c2932681b1d745c6f1990184d1f09d01a497afdf080184b312d5030200892f00066e0156db9ffb78f580c74de198a9018a81f0ed5eee88cf057ea512c003020089020300000ce299b10cd4939525e0ad870379fa129e03020089040328deaacb2ed9a1d731d6dd9d0374c5128a0302008903030303020301030081580012140102030200230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block75 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block74 (.nil))
      20 216 0x2030203000753010400020300050007490105ba02fe04000d49010571010203059802fc00822c9ccd9b019daab6e734b8e7cd0301f49315f01b000642010b4001051801020304c602ea0082030305000c000824010203030301ef9f8dfd3082c791018f99ffdb0301d0e114f918000e330107000303040305ebb4b2e50197e9c1990582a580f703bbe1b0b307a69cf0910501c4df14d1250006350106330103032cdb93df0194a981fb0ef3dbf55894808d31b8aba969b6a7e742dad3837ad8cfc10801bddf14b403020089000002033100230101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block76 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block75 (.nil))
      14 206 0x2030303020306e903c90082030d00065f01125d01e703c700821ce98fb0bd0cad86cbd1048f82999b033182099e03020089399c93ab3ed2b1b701c6e3d0bd0302d79318b930000d5d0109018901020303030705000f4901020306f203c000821fc19bee9b6ab69bd3e723bcdec6cd03329f098c0302008901d5dce3bd5bccaad11ec48e9b0302dfde188a030200893700060101082201030304030694b1c307d8b4af08bab5e50302b9f017b1030300890000001d00070a01040304000203000002030203070d00180101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block77 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block76 (.nil))
      18 163 0x20302030705000830018503f9008241eea8a70d95cda327c38de10302c1871b8e17000530010d01910103030403020306a303ef00825990ec9945bad59d3bcfc9df0302d0ea1acd030200890023000b39010baae3bbb0bd26e6eab9abd134c4edf8a99b0315b605b0030200890403070002030303020306c703e100820303052e001114010301000d1401020302030303040307090007090102030200190101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block78 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block69 (.cons rankNinePacked7V6component_30Block73 (.nil)))
      19 309 0x20304030400030306004ae7c2a30189c9aaad028f90e1a74ff5a4b601a8fa9eb201d5bcdbb002aec1d5ac02db8492aa083c9e07dd35000601a101070100064b01a4d3e3df7db698bb61c6cbf529e7b2e90df7e6a3050294e61da6030200891e000801e60106180109e5ac9d0bd687cf0202a2a41cec0304008912000601c80100000000040302030709001101a501159fa6d4c5098db591f92af290ec970384bcb0d324e9988af105329007940302008909e7a0e3a906ebcdbdcd0ecbc1edaf032ebb07863600061c0104030588d492ff0595d6c4eb0fdb88b29903258806ce160005240103088de6aad716b5d0c2f32ef3f7d4fd1dc9c5cf813687ece18b0520cb06b803020089029ceff1fb01b7bd938702dbd1fbad031ed106a903da030200893d000d01010b0e0102030603000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block79 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨101,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 208 0x301000544012aaee1a10e8fcb8b0201c8d114eb0e000c7e012c9c9ac504f09ba90edede9722bbe3f32caaa6e10501c1c014ce1a000e2a0102031b89d3bb19fde0a709839be919b7e6dd08bda29f0501b5d214b203021e000a2e0107000403040010240120cc98a72ffae6fd020197e613b1030410000a28010303040300071e012891cb9919cdcbed2fe0e4ef0301878312ed03031400082601020335b9bf8905e5d2dd25e3fedb29ee99cf0dfa88c5050180e612d703020089002100050a01030303030400020308002b0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block80 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨101,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block79 (.nil))
      21 122 0x53801f0e1d10792a4b508a385e70302c08c17ce0303008915000a32010401000a16010753010701000a5f01174301020305a6038a008209f7c19960c19e9d018be68cdf0301f8fe168c0302008900200009160103030700020302030303030305000000001100050a0102030303040002030800270101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block81 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨101,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block80 (.nil))
      18 101 0x3030403070500092c010501001954010401000b4801020100050101142401020306ce03cc0082020303af02b9008203030613000601010b0c01040100072001020303030684e49907c997b30202d3b218a8030400891600060801020302001b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block82 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨101,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block81 (.nil))
      22 174 0x6edbd7f4508882b64afa89c140de97d73bd09ee2054181088403020089020307000000118b96910da0e8db0201d4f51eb80304008935000e6a01040100092601030100052601040302000c1601030303030505000f36010203070300053001020305e403fe008249b6dedd5bd9caf164eb80fb0302b8be1bb0030200890000200008260106200103030687efa106c0d4c506dd87970302c6c11aef03030089180006080102030200230101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block83 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block78 (.cons rankNinePacked7V6component_30Block77 (.nil)))
      22 229 0x1be595951896e9cb25f1e8a10352eb08b303020089030307002dabfdb9b70af5958af317c1d3a3d1035f9b20c40302008931000901a2019484c3ad02bde8a0d15c81c18f0280bccac702d2da8fa31ed5eb8570f3afe1019a82928f083fe007fa030200890203070000003db4819510b3f5892bcc9b8721cc98af1ccc97833ce4bead37e4bd8112cc94ab0801e7991e92030200895d000c560103032bb0b0f9498d9cfd57fbd2ff0301fb8b1dd60302008918000c300104030203070002030403040b000506010616010303020305d3048600820303050d0007090102030200210101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block84 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 75 0x2030303070500081801c702ac03000e18010502010302bb02a80082030306000000000e00080e010d2a0107000303040014100103030200180a01020303030400020308002b0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block85 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block84 (.nil))
      22 92 0x71a018502de03000b1a010c44018d02d403000544010601010e20010b0601070002030205000c320107180102030203039602be0082030306000000001100051001020303030705000b0a0103030303060002030800290101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block86 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block85 (.nil))
      21 87 0x2030203070500110e010303040004000a10010403070003030600060e010528010e0e010b3401030303030605000b1a010203038002e30082030900051001000100070c01020302030600000002030a00230101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block87 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block86 (.nil))
      24 74 0x50e01820202000a1c010b14010ef409830082030307000a000a240111fe088600820600061e0140d620b000820600050a010d10010203070300090a01060401020302002b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block88 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 435 0x203049aa5990fcfc09d21d2d2b315aa8ddf27ad9ff505019f8014e91c000828010403040002030fdca58322ed81ef15d1f9c12cb5b0a51f9aa7f7050197f914d220000602e4010203030304000303020310fbddb0f707a2def0b305d3f4bafd02b69fd09167b59adb0501889b148a28000601b1010392a6d49d02a6b3b6b1059bb3e7bb0301819f13e8030200895194ffc7068a91fdc30283b0d4c1037cd713d5030200894bf7adaf0f8986e4cb0e83b1c9e50bf88794990af2b1f9b30578fa13bb4d0005180190ec9bb30598cfa3df01ddc58bf50375b413af030200890580c9a0db0eadbe80a708e59fcdc91383f8b08d0dbbd9fdaf0570ae13963500066201079ffdd8e715fae0c3e309dfde85cd07a8f5c1a1118d8fbb8b056a8f12f3030200890203040314efff9bb51686bab0a90ecd8cd3e716d1d7fae30f98aa9ea105638112c10302008907a8a980f906b8b5f4fd0292e7a6ff0360e712b65c0006240116d1edc7cb02f0fcaed707c5f9ed9910eff4ea9d15c4f2a8df055bb3129203020089030310b29ea0ad0eebd78105bbb4e08f1094c6f2ab15c18ffbb905598712830302008945004f010100020300000500
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block89 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block88 (.nil))
      20 286 0x303020308ece5d70ab5a59306e893bd0b99c4f107ccb39b0501e2b717a60302008922001036010301000640019603ad008201aaf3c2d9019ab8bddd33bdbf9f0301ddd11787030200891d00070101091001070002030403040700074a0102030203049a0399008203030500000010000850013985bfbb2b9399c76aa5e2e93bc8d08165d580ed7adb99a321f1d5cf36f7ee850801c28815f626000a5101020315e4c5f50fd3a0a922d795e30301b7c215e4030316000a33016bc6fbc97d99828d23ecfec30981a98b01868285af3a8becc12cd681e56b96aff70801acd015a827000a330103030186cdc0f325c78ddf2cef95d165cc96a93bbfa5b56cf49e9b42e7ada7749ca68d0801a4d5159003020089000002033100250101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block90 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block89 (.nil))
      22 177 0x203020300077201070100056601040100075c011df8ddcd0888d5a109fdc9ef0de7b38b0fdca7d90501dbc4198b1a000c3401030334e784d32585e3bf54ef9df151aefa894fcee8951ca589fb1ac4f8874c8ec4ad0801d9da18fd030200892c000d3a01081a018c03c20300121a0102030203049603bd0082030305000e000a2a010203030307000303020306af8bcf04acd9eb0981a9f90301e4bc17c703030089200006080102030200250101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block91 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block90 (.nil))
      20 176 0x20310bf04c800820403070003030e00124801040100073e01063201040100095f013ce2daa323a5808f29e9eee136f3cc853db8bad70501aedd1bf5030200891e00080a01030302000a2f010992b28d8506f2e6fcb9038690d9d705e381b49301f6ab91b10501b2ed1bbf030200892300060801082901029bc886b102c3c8ce955ec2d7bb02d7c8f28772c2fbad0501c7d81ad9030200892100050101050a0102030403040002030800230101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block92 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block87 (.cons rankNinePacked7V6component_30Block83 (.cons rankNinePacked7V6component_30Block82 (.nil))))
      24 162 0x2030403060004070005018e0113f308dd0082020315cb07f200820203020307000de583a239e8dabe22f095874feac68c38f280d5055bf109802d0006330133faa1a552d5cfd911a8e0b76283a6f320d6b7d105448308ac0302008905e4e49902bdbd9d69e9df033f87089b030200890203020303030438001c01010504010203060000000600061401040303030700020346f21eb00082020310001b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block93 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 426 0x203059ee3badb05e2e9e2a70684ecf68d03018bef14ce0302008905cefbd7a103a6dda9c505a3dba197030186f714ba030200890bb7b0bcf90294a7b3fd0a9aba82d3078ee1d4ff0f94f4a3d5050182f214a05300053a01fb9fe9d506a883b4c904a0fcaec3037f871493030200890cf0d496ed0dfeeef4c10af0f2dacf04d4faa6eb01c6fe8cf90579cc13f9350006620106c8adb1810eb899aba502988f90ab12b08fa8b70690858dbd0572eb13d51e000601d201040305e4b2c48305c198beef1088f3b4810ffd95b2a505a9dcbbb7056b9313a00302008901a1c4eb9f01c7d9bbfb05a3b5d5a90368e11395380006240102b7f389fd0499b5c2910fc48fa3ff108fa5b6db05afe1e7c90562f412ef1e0006240109e1ec91cb07b0d7c8d703a0cedb9911afddc89d0d9fd4dadf0560b012e01e0006320101df84b6fb01ecd187c705e18cb7ed0359aa12b7030200894ca1e5e29371aca2a5bf25e48bb79503579212a40302008903037edf89a9871ae2c8fd834999f7af8103538212870302008902030303020304d5d8cb8f1eefcaf9ab019182c5c8b90349d311d20302008969005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block94 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block93 (.nil))
      25 314 0x502820107500106ffc4851d89a0970201b3d116f0030410000c5c0161fadecd18d7a7a94982cd87618da79730cc8ffb18abc4ad60f7b5d948d6ea8b0801b2be16e726000e01920110e4b6e912efed9d05cc92a313f5c8b706d1edbd0501b38f16d41a000e34017ebefdbf7fb0c1db2a94ff9538cba5fd7fe9a3e963b5b8a72acde1a30e99f5e10801b4b1169626000c360103030181e5978d6fbf82a9018295d19f18dba1bf259580e32bb1f0b537ebcfd93e88bfab0801b29915fd030200892e000801820102032085bfd919cc80a30201ac8915d41000081c010403040002030e99daa313f3d3890201a4b715bc0304008900000203030304000303020318c199a171c4b4ad68aab7db018c9293eb55f6beb70182f897994cdcc1e579de9ac7080193b414f203020089500016180102030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block95 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block94 (.nil))
      25 263 0x801ee0103030403000701aa010896e4ab0783fcb712e6a5bd030194c41a8c12000a24013189acb53fd9aca94291aca74781aca349b9aca1050197b719fe1a00103e010b82e88513f1b8b918a8e0d30301a2bf199512000a1c0111e1f3f30fafc09f0e96a6b50301a5b518f0030200891600085e01030307002addff8b12a8a4972a9c85d9068db6dd1e81989f0501a8a118c1030200892200063401000065f9bbf90d87c2ed69bb89a30e9db1fb4beab69f6ad0f8b13d828cdd5be8ceef0801abae189f030200892c00103601040321e2cbbf038681ae9b04d3b6cb95018280ba8902cfb5d7830501aaec17fe030200892400060f0102030000020302030709002c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block96 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block95 (.nil))
      23 167 0x1000901ba010cbd06b100820407000701b4010a0e0125b81e9304000a0e012c901dfd008206000801860149a217a200820600062001109ab886e53cb1e9cd992d88fcbcb3034e971d8514000e4c01030100094c0114a8e8c1b334e4c289df4582aeedf5035afd1ccd14000c200124dceab2a73ebb84c3a34baa91cbe10372fc1be303020089000002031c000615010403040002030000000002030203070f002a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block97 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block92 (.cons rankNinePacked7V6component_30Block91 (.nil)))
      25 114 0x2030198ab63990082218d85e2e921ebeceaad0ba3f9ce8f0302e6c562a50302008922000828010b1601090e01040100051a010d3e01820100063201030302030700020310c2059200820203070014a8db90c12681d6f4e50cd5f2a6f7035eca1eb003020089000002032e002d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block98 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 63 0xd4e010522010001000c2e010d060102030203070500060a010a1201070801000100050a0103030303060500190a0102030303040002030800310101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block99 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block98 (.nil))
      24 87 0x20320c31dcc06000a0e01269e1db804000a0e0130cf1d9204000a0e0135ee1cff00820600093a011224010b060107000203020500080c010b1c0105040107120102030303070003030303060002030e002b0101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block100 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block99 (.nil))
      25 59 0x20301cbf65abb0700064c01030100051601020303030605000d16010201000f160106100104030703000b08010b0c018202030300310101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block101 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨47,1,true⟩,⟨67,1,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 259 0x18e3c8c4fb5cf8cccdc71efdc499ed034cdc128d0302008910c3c6f7c5078ad5a0f902ae9cb5d3034ac212802c000538010501910114ea8297dd25f1b997f10193e399c7fb0344f411d0030200897aace1c8af018c9d8193cb2edf80b19903438411c4030200893200085b0102036cf0bdffc3018bf5f794af2ed1fd86e5033c831181170006360101d4c8d9c78d01b9a2d690e13de0f285cb033a9010f60302008901b8bb8ffcc901af8693e38d3aacdbf6af03389110e23000083e0102030303030301c2c3a0d2f301d9b7c9d19f01e4f1de90b503338410b0030200891bc8e2cd8f2df89ba3ab01aec7c396b90331ea109e03020089030302033e00590101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block102 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block101 (.nil))
      47 443 0x20325fbaf9109e589f51be3a7db12b19ba724afb98d050198b215c21c000501ab01a7fd89e304a8beb9cf01b894e8c50301938215ad030200890ff7a188eb10f3cc94f71188a8d6f911b1e1dafd11c6be9cff05018ecf159137000649010afcb2b5c711d6c2d9c309db8c9fed0bf991d6c103fddb9ceb050184be14e91f000662010ce49cc68308938b8eef0abf86f4810f96febea511c2faa3b7057d9014c31e000601f20104030cb4dbd3890af1deb3cd1190f4c1830a909fe3ef10afb5f1a50574df148c0302008904c2d682dd02eff29af105aa8f80fb037292148138000624010d93fca3f702ded8b9b311f4dac7fd07d6cbb19102c7c3e5db056be213d91e000624010eefbbf3e10c9fc1ed8512d4c786cb0af7c4e9d711acca839d05698013c903020089030304ee95bbf1048deed9d503dddba8c70361aa139f030200890a9d95edb913e9d1cbbd11e997bf930de8a3a6bf0be7e99a95055ef9138a5a00053001b48a868d07a191f3e102b5dba6cb035cd513800302008947cadafe9505aecdd6893cedbfd283035aba12ed03020089020303030203019cf0f6fcad78a5dbe38166808e96ab03509f12b5030200894e005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block103 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block102 (.nil))
      29 258 0x6240117e989bfbd528d8e96d13cf5bcd29b035bbd1984140007360105140102030700000004030409000d260104c8babce70194deabe3029efde5a1036be417e714000a2b01030302000623010d8d83ed56a68ec123df9bcf1ce284eb48abe0f9057291179319000a230140bdd2bf52b2d09b55b0e5955bad8f895eaba4830572e316f8030200891d00060183011e9981fd11d1ea911be78edb0375bc16cd1100081d01040304000fd880cf1587eeab0782cfb90376f116b51500063701020303030400030302037d84f2b335cb9edf55eea8a10180f2b4f911eeb4f51ccfb88b3291beb73cf2c1cd0801a0cd15e703020089350016180102030200210101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block104 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block103 (.nil))
      26 130 0xc01a8010a200108b304f30082060006060102030700020326f71bca0a000a0e0130931b9e04000a0e0133801b8f008206000b1a010b0a01030302000826010203030307002a9d899aa11fef959dc54af1d7df9703538419ca1a000c20014ddfbaa7f30595ddba9f43b3ffb3b503589d19a703020089000002031c00310101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block105 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block104 (.nil))
      25 40 0x62401000003030400000003030203070d00164201820403070400330801020302002f0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block106 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨47,1,true⟩,⟨61,1,true⟩],607,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 306 0x203628a97a7bd46b0a996d1019bdd9fa29b0341f711e917000636010185a09fe9f301c89aefd49f0185c29fe1b5033fec11de0302008901a8d8fac0b72b8fe7cdf352b9aba4d1033dd311c93000083b01020303030303018fd1b9f48d3dc7bdb1e114c2bf90cb033887119503020089729ef095f130faf99bd510a8fddec70336dd11813300086d0161eaff8dab09fe94a3b74deed6c6bd0333bd10e51400061b010192dffdd4dd3ef2a3c8f114fbb6c2fb0330f510c9030200890203030301d787ddccc501c1e8ced1f940cdc4f0d3032e8410a6030200892689e1d3fb54d1d5e8c76bf5cff2ed032db5109e4b00061e0102031d86f081ad01bbb3f0948101908ec3a9ab032ba5108503020089030360ebf8cf913bfc84e1f56a94a6cba70329f90ff50bc00302008938005b0101000100
      (by decide) ⟨303, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block107 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨47,1,true⟩,⟨61,1,true⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block106 (.nil))
      48 331 0x203379f0ff00082030305d8f18089058ad3c9cd01f2fb80830e83bfefef0aebe7a6a50576af14d2280006240104c19ef99f04ce8c9bfb07e087f0b50e83ff99a91195faede30573aa14c103020089030301bfd5c98f04aaebdfab05e0b6eab9036af3149538000701a001b28cbaf303eec98f9f01a4eddab50365e413f50302008910a0bb9aeb0fcfc1d4f712f0eeecf9059ac0c6fd08bbeddeff0563ad13e13500061901038682dca529cbdbd902b2eba4f3035e8413c81300064b017e82d284d37ec9d391ff2a98c6b0d503589113a6030200892aef81aa8501a8bee0bdb93894f5bf930354a212fd2d000518019280c1bb33c1b2bc874c998bb9ad0351ec12ef130008380102036af7e8c9a313b6b59d8f448afe8f85034bd812bc0302008901b8e0e2c2d119e8d9c3b501858fafbbe70349d012b00302008902030203030303033c005d0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block108 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block107 (.nil))
      40 138 0x140c01097c0182020303000601aa0119f017d7008202031af217cf008202031cf817be008202031fc417a41c00063601020325bf16ec00820203020328e216c5008202032af816af008202032cf315ce008202032dd814f10082020330b613ce00820303020332f71284008202030403020336d6109b008248002e0101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block109 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block108 (.nil))
      27 37 0x2816010301000a1601140e010508010203070000000600170c018202030300330101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block110 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block109 (.nil))
      22 66 0x20301a69c57a30082020301def243ad008212000f10010630010d0801020302000609010401000a1801820203070003030203070000000303041000280101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block111 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 57 0x50e010b360102030700020304030409001f08010c4a0108080102030200120601050b0182030303030406001d1f0102030200210101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_30Block112 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block111 (.nil))
      31 75 0x5340182020378bf54cc0082020301a5b4549500821200081801040300000305000506010203020300051e010303040000050023160106100103030703000b0801020302003d0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block113 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block112 (.cons rankNinePacked7V6component_30Block110 (.cons rankNinePacked7V6component_30Block105 (.cons rankNinePacked7V6component_30Block100 (.cons rankNinePacked7V6component_30Block97 (.cons rankNinePacked7V6component_30Block96 (.nil)))))))
      25 49 0x20304030500040304090005040103030603000d16010510010c1601090e01030302030700000002030a002f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_30Block114 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_30Block113 (.cons rankNinePacked7V6component_30Block44 (.cons rankNinePacked7V6component_30Block43 (.nil))))
      14 705 0x11cac9c2cda5eb03e3abc4fa8fbf118c9acead82e703a4fcd0d9ecbb10ed83949cf1a50385e596c9daf910aed49ffccea102c7b6a2a9b7f50fb1f6b7bc889901cad8b9e8f1ed0ef3c7c39be595018ca9c5c8cee90ed4b0898bd3d36d928bb8bda70e968194ebb0cf2ee397989aa30df6e9dadb9f8d0fcbdd8888e10dd7d2a0cb8dcb1302cf018f6a0302008906e8a2acd2858b03dbfb91f7d5fb068adee5e79fa502feb7cb8cf09508bf88d9c2cecd04cfd7d891d3d907e1c592d7e8e7069bb1c5aad19f09ad9efff0e6ad038f8aaad0a28f07e78bb2c3cee50b06e901e6019203020089040305000403040001ec000803cc010dac97c10167da139f030300890000030373abc684f501d1d5ebc8a1038eaab6cef922fcf0daa502b6fdf997fb0395a89edba70188a4fea9ff01e6cfa3edab01f4caf4868702d2f599c9b345f1f9988b01a49c9edbb703b89da7998d4cefe1a4b90289c4acab9102e7eed1eebd01b297eef4930290c294b7bf5aebb1bd951349cd0c81030200890187000a02c10123b2cc9916c78a9d29fe9adf035ae60c9e110005029e01bfb2c1e4b501ccdd93c6a906dfce83d69104ecf8d5b88504a7e9baedc902b5948ccfbd07c884fcdfa505d5afcec1991ff7918c9307a5bdafba8703c092d2fdef01cdbda4dfe30188ae8a95a7088df4a8c39b04a8c9cc878302b5f49de8f702d99bfca7cf66c6ce89c305f9b7be99ab0486e28ffb9f03c1d2f5b0e301cefdc792d706e1eeb7a2bf04ef998984b308b1fc989bad06bfa6e9fda102d9fc8dc18967a6dfa2fd2297c4d8c107a7dde386b503c2b386ca9d01cfddd8ac910592c0e7c38b039febb9a4ff08b2dca9b4e706c086fb96db018acebde1d5089094dc8fc902dadc9edac32748aa0af5030200890303088803a50082030303030401fb0007290105010103050200051b0174d480e28f011294de34af03030089030306000303061600140101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_30_closed : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNinePacked7V6component_30Block114

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3,6,true),(7,1,false),(19,1,false),(23,1,false),(47,1,false)] 49 4 (10^21)
  exact box_closedBelow_iff_raw.mp rankNinePacked7V6component_30_closed
